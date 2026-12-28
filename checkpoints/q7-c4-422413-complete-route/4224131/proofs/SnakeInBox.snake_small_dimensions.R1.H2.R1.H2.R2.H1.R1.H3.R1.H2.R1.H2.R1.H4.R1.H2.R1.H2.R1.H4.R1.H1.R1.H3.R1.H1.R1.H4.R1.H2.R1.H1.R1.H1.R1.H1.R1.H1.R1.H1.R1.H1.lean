import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2569732 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 3457387) (lf 141838208024582) (lf 141838208024582)) (lf 58827831877675) (lf 5436416071) (lf 13429788193594314162220)) (node (node (lf 95118293082253) (lf 117658213859356) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 1522279351851835410) (lf 68727329415253)) (node (node (lf 3691192343) (lf 136355683172466) (lf 3691192343) (lf 3691192343)) (lf 3825639445) (lf 136903761928345) (lf 1056881)) (node (lf 8117414157133615939724) (lf 68723839311931) (lf 131407143526599) (lf 3277113))) (node (node (node (lf 11208302727) (lf 3309941) (lf 11208302727) (lf 11208302727)) (lf 129204361715851) (lf 14564270217) (lf 16175194343)) (node (node (lf 95667176464518) (lf 117659958689846) (lf 95667176464518) (lf 95667176464518)) (lf 97318524493969) (lf 7852499029) (lf 1135043461982863540)) (node (lf 118209782145159) (lf 1396146674501828630) (lf 122060556353690) (lf 3178761)) (node (lf 160532187676712) (lf 139100906021045) (lf 66528037642281) (lf 3178821))) (node (node (node (lf 110511187435657) (lf 3506559) (lf 110511187435657) (lf 110511187435657)) (lf 11879686315) (lf 7315628109) (lf 132507192107217)) (node (node (lf 7674638256168252850316) (lf 117660629778496) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8855301943827497287824) (lf 48934106488855) (lf 16712106200)) (node (lf 972861642219094152) (lf 66524279136281) (lf 139103053717661) (lf 3408159)) (node (lf 100617059377319) (lf 35738222010417) (lf 1925227) (lf 3211601))) (node (node (node (lf 11476770955) (lf 85772107743256) (lf 11476770955) (lf 11476770955)) (lf 11142049619144025096206) (lf 7583965257) (lf 1666395641519816786)) (node (node (lf 12013723795) (lf 131955757547606) (lf 12013723795) (lf 12013723795)) (lf 133602945179827) (lf 5973401685) (lf 139104597410012)) (node (lf 837755303000948874) (lf 1414163272302936090) (lf 16242229475) (lf 3309867)) (node (lf 7046766631) (lf 1745101) (lf 1071986469458690250) (lf 3408225)))) (node (node (node (node (lf 9799024774) (lf 3342701) (lf 9799024774) (lf 9799024774)) (lf 58827831861259) (lf 7047094345) (lf 139104127639757)) (node (node (lf 1171471) (lf 133051376877596) (lf 1171471) (lf 1171471)) (lf 35737416622097) (lf 14295916691) (lf 13724918087124272185396)) (node (lf 5838659603) (lf 12685058227) (lf 1117012018962432152) (lf 3187075)) (node (lf 19193348118) (lf 68723570860061) (lf 1071984270166999206) (lf 3440955))) (node (node (node (lf 13355835527) (lf 3424633) (lf 13355835527) (lf 13355835527)) (lf 1053937981860438154) (lf 181424519471114) (lf 16040911023)) (node (node (lf 10035244958226898321416) (lf 136351656640566) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 132503030849681) (lf 16443416787) (lf 2039929)) (node (lf 1253401) (lf 100617260679318) (lf 1810525) (lf 3457297)) (node (lf 12081004712) (lf 106115557138589) (lf 136905372803303) (lf 3293509))) (node (node (node (lf 900812294115631238) (lf 95667175669776) (lf 900812294115631238) (lf 900812294115631238)) (lf 12685025453) (lf 14832738507) (lf 132507057856721)) (node (node (lf 1812111379) (lf 133053792796736) (lf 1812111379) (lf 1812111379)) (lf 63225610018867) (lf 1540279456911376406) (lf 68727329366109)) (node (lf 1946378259) (lf 66524816023593) (lf 6241853521) (lf 3522847)) (node (lf 127005875314855) (lf 1441222253865271344) (lf 1630362445917274154) (lf 3227987))) (node (node (node (lf 13624270987) (lf 1245208) (lf 13624270987) (lf 13624270987)) (lf 1360112928808026126) (lf 12396716465226405969936) (lf 134706483716307)) (node (node (lf 14161436819) (lf 128658296356966) (lf 14161436819) (lf 14161436819)) (lf 133603213631667) (lf 66526426882073) (lf 1139544861982818492)) (node (lf 10478164998020038606868) (lf 103916399583387) (lf 57731273482279) (lf 3457327)) (node (lf 3825541129) (lf 56629748359175) (lf 1071985919098699946) (lf 3539297)))) (node (node (node (node (lf 1543626759) (lf 3482023) (lf 1543626759) (lf 1543626759)) (lf 102816082665643) (lf 14027399367) (lf 139104396091565)) (node (node (lf 3154239499) (lf 105564793733166) (lf 3154239499) (lf 3154239499)) (lf 62126769446957) (lf 16309182611) (lf 136905641320661)) (node (lf 5838921751) (lf 16443220149) (lf 14967087259) (lf 3293443)) (node (lf 88521223381137) (lf 68723839311917) (lf 1071983720075411622) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009387) (lf 15772246155) (lf 62129722695729)) (node (node (lf 97316510998665) (lf 117660227125306) (lf 97316510998665) (lf 97316510998665)) (lf 106114751733905) (lf 14564368533) (lf 66527500640313)) (node (lf 119307280507029) (lf 12282282134) (lf 6241755165) (lf 3490073)) (node (lf 56628540153895) (lf 139101174472861) (lf 136904835915945) (lf 3293511))) (node (node (node (lf 2885787659) (lf 1179664) (lf 2885787659) (lf 2885787659)) (lf 15906349229) (lf 15906513101) (lf 8892402629997261095088)) (node (node (lf 3422773267) (lf 1884262) (lf 3422773267) (lf 3422773267)) (lf 63225878470707) (lf 119311441649815) (lf 14020102025498824900700)) (node (lf 3959644171) (lf 94300641436780481642561560) (lf 193522637144144) (lf 3260709)) (node (lf 127005875298439) (lf 12953551008) (lf 131407546245291) (lf 3359063))) (node (node (node (lf 7453250302387237781643) (lf 131951596797976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 131403519221927) (lf 114912656949392) (lf 134156727894226)) (node (node (lf 86321931657363) (lf 138553901154406) (lf 86321931657363) (lf 86321931657363)) (lf 1089971177462849682) (lf 5973286937) (lf 1949918)) (node (lf 103914386186389) (lf 103366643826842) (lf 1612345848116068390) (lf 3277107)) (node (lf 15637749927) (lf 127008023060679) (lf 62129722712109) (lf 3424615)))) (node (node (node (node (lf 4764917767) (lf 3424627) (lf 4764917767) (lf 4764917767)) (lf 129205167038635) (lf 14564335817) (lf 1080994218401956012)) (node (node (lf 96216999387271) (lf 136351119769646) (lf 96216999387271) (lf 96216999387271)) (lf 106114751783085) (lf 7852433491) (lf 139104933028053)) (node (lf 100615582834823) (lf 31339772796967) (lf 14967005387) (lf 3482023)) (node (lf 88521156264080) (lf 106115557187757) (lf 62129454243881) (lf 3473729))) (node (node (node (lf 84122371432583) (lf 3383707) (lf 84122371432583) (lf 84122371432583)) (lf 7315267629) (lf 7315497035) (lf 13577380161132188991536)) (node (node (lf 114910844690577) (lf 133053390143546) (lf 114910844690577) (lf 114910844690577)) (lf 7084346957107568115856) (lf 9003002018649834406036) (lf 13872528070709319761976)) (node (lf 119307817394325) (lf 35737953558569) (lf 14832803997) (lf 3391773)) (node (lf 56628540137479) (lf 9298023808194401697964) (lf 136904835670185) (lf 3244363))) (node (node (node (lf 2885902347) (lf 131951059927056) (lf 2885902347) (lf 2885902347)) (lf 26941189349415) (lf 8707854109071898132620) (lf 1990771)) (node (node (lf 10403094675) (lf 2031736) (lf 10403094675) (lf 10403094675)) (lf 11289920813158069854226) (lf 972895731106496662) (lf 139104664527069)) (node (lf 10537361547) (lf 33539064422427) (lf 194621209362531) (lf 3211559)) (node (lf 1035927981531652230) (lf 696397) (lf 131407411962059) (lf 3244381))) (node (node (node (lf 112709673787531) (lf 100066027552796) (lf 112709673787531) (lf 112709673787531)) (lf 1071953480082866318) (lf 63227757764691) (lf 2007157)) (node (node (lf 954862087519248530) (lf 138554169589866) (lf 954862087519248530) (lf 954862087519248530)) (lf 4094074931) (lf 136903762043081) (lf 8658067521)) (node (lf 121508719730837) (lf 1548349) (lf 128108608643239) (lf 3506487)) (node (lf 1044931881915957384) (lf 117661167575174) (lf 68727060930605) (lf 3211625))))) (node (node (node (node (node (lf 1138823) (lf 3539307) (lf 1138823) (lf 1138823)) (lf 32438747488267) (lf 5973286983) (lf 139104396091627)) (node (node (lf 112710479126669) (lf 126454307012636) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688749) (lf 14430150867) (lf 68727329415221)) (node (node (lf 5838675991) (lf 138554706460786) (lf 5838675991) (lf 5838675991)) (lf 7852204085) (lf 1117012018962530504) (lf 8657969217)) (node (lf 8117414155484147122316) (lf 33539064504349) (lf 131407143526567) (lf 3309881))) (node (node (node (lf 13355786375) (lf 3342709) (lf 13355786375) (lf 13355786375)) (lf 129205167022219) (lf 15638012041) (lf 16175194287)) (node (node (lf 95667109314694) (lf 126456051843126) (lf 95667109314694) (lf 95667109314694)) (lf 132503030849705) (lf 7852433429) (lf 1117027414004367540)) (node (lf 819738705199775878) (lf 1396146674501730326) (lf 122060556288154) (lf 3211529)) (node (lf 1417385) (lf 103916399599773) (lf 13282160193960348811304) (lf 3195205))) (node (node (node (lf 110512261177481) (lf 3539327) (lf 110512261177481) (lf 110512261177481)) (lf 12684992683) (lf 6241755149) (lf 132507192107185)) (node (node (lf 7674638256168252850312) (lf 126456722931776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8855301943827363070096) (lf 47834326425623) (lf 16712007896)) (node (lf 972865490711134344) (lf 35737953542169) (lf 139103053652125) (lf 3440927)) (node (lf 96218610196615) (lf 11806492703664571351088) (lf 59930565173291) (lf 3260753))) (node (node (node (lf 13624254603) (lf 100065759117336) (lf 13624254603) (lf 13624254603)) (lf 1360113478899417126) (lf 5436416017) (lf 1666395641519816754)) (node (node (lf 14161207443) (lf 133055269191766) (lf 14161207443) (lf 14161207443)) (lf 102816485367955) (lf 5973401673) (lf 139104597409980)) (node (lf 1286173) (lf 1414162721943142426) (lf 16242262243) (lf 3326251)) (node (lf 3825606697) (lf 14228750536) (lf 1071986469458690218) (lf 3440993)))) (node (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (lf 10994520702001000833034) (lf 7047159881) (lf 139104127639725)) (node (node (lf 1140973579) (lf 136349911810076) (lf 1140973579) (lf 1140973579)) (lf 62126769446959) (lf 16309215443) (lf 13724936101522781667380)) (node (lf 47832446984211) (lf 12148170901) (lf 1117012018828214424) (lf 3195139)) (node (lf 19193348110) (lf 35738221977629) (lf 8781695141208057757862) (lf 3506491))) (node (node (node (lf 11208417415) (lf 3449251) (lf 11208417415) (lf 11208417415)) (lf 1053944578930204810) (lf 15772262603) (lf 1080995317913796782)) (node (node (lf 10035389090457605750796) (lf 138550679928886) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 106114751766673) (lf 14295916693) (lf 66528306077785)) (node (lf 10330573028832560988180) (lf 12282380454) (lf 8389369941) (lf 3490065)) (node (lf 1368103) (lf 139101174472885) (lf 132506789404873) (lf 3342661))) (node (node (node (lf 900812294652502150) (lf 100065222246416) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686285) (lf 15906480331) (lf 132507057856689)) (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (lf 63225878454323) (lf 1540278906820018198) (lf 68727329366077)) (node (lf 1946378251) (lf 66524816023577) (lf 1585337443753328720) (lf 3178789)) (node (lf 100617059360903) (lf 106115557105825) (lf 1630361895557480490) (lf 3277139))) (node (node (node (lf 11476885643) (lf 117657945423896) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 132505178579089) (lf 134706483716275)) (node (node (lf 7748434236364146507923) (lf 131956831289446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133602945163411) (lf 8120901717) (lf 1139544861982818492)) (node (lf 10478164998020038606860) (lf 102816351084699) (lf 56631493189671) (lf 3506479)) (node (lf 7046897705) (lf 56630687883271) (lf 1941613) (lf 3162467)))) (node (node (node (node (lf 2617368583) (lf 3506545) (lf 2617368583) (lf 2617368583)) (lf 96218878664843) (lf 14564270279) (lf 132507057627309)) (node (node (lf 3154239495) (lf 1425454) (lf 3154239495) (lf 3154239495)) (lf 35737416572945) (lf 1089988771796639890) (lf 136905641320629)) (node (lf 47832446984199) (lf 16443154581) (lf 14832787659) (lf 3326211)) (node (lf 106113677893785) (lf 68723839311901) (lf 1908841) (lf 3375425))) (node (node (node (lf 40133852274697) (lf 3391869) (lf 40133852274697) (lf 40133852274697)) (lf 7315234859) (lf 128656552321162) (lf 62129722499121)) (node (node (lf 97317584773261) (lf 126456320278586) (lf 97317584773261) (lf 97317584773261)) (lf 132504104607913) (lf 16443482325) (lf 13872528070710125199448)) (node (lf 88520954929289) (lf 100617260679318) (lf 8389369885) (lf 3244315)) (node (lf 30239724199943) (lf 139100905971869) (lf 136905372803273) (lf 3342663))) (node (node (node (lf 1812062219) (lf 117657408552976) (lf 1812062219) (lf 1812062219)) (lf 15906218125) (lf 15906611405) (lf 1085498367919390896)) (node (node (lf 5570256915) (lf 1917034) (lf 5570256915) (lf 5570256915)) (lf 63225610002451) (lf 118211661586583) (lf 14020102025498824900668)) (node (lf 10404224881745549475850) (lf 1531963) (lf 1859683) (lf 3309861)) (node (lf 819750800968704134) (lf 106115489988768) (lf 130307900334283) (lf 3424599))) (node (node (node (lf 9887797121270329483274) (lf 133051108442136) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 131403384971431) (lf 131955422757008) (lf 134156727894194)) (node (node (lf 99516339658901) (lf 131957099724906) (lf 99516339658901) (lf 99516339658901)) (lf 1089973376486105234) (lf 8120901657) (lf 8658067577)) (node (lf 103914654638221) (lf 103366643761306) (lf 1612345298024710182) (lf 3309875)) (node (lf 11879653513) (lf 118210990497927) (lf 68726792478797) (lf 3457383)))) (node (node (node (node (lf 4765048839) (lf 3473779) (lf 4765048839) (lf 4765048839)) (lf 129204227498123) (lf 15638077641) (lf 1135037413930401964)) (node (node (lf 783705509597364358) (lf 102266795671606) (lf 783705509597364358) (lf 783705509597364358)) (lf 97318524526737) (lf 5704933397) (lf 139104933028021)) (node (lf 118207768879239) (lf 31339772796951) (lf 14967005339) (lf 3514795)) (node (lf 105563922071704) (lf 106115557187741) (lf 66527500755017) (lf 3506497))) (node (node (node (lf 92918464454791) (lf 3408255) (lf 92918464454791) (lf 92918464454791)) (lf 4094009357) (lf 6241787981) (lf 13577380161132188794928)) (node (node (lf 6493974569610265067656) (lf 136351925076026) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320616) (lf 1761367) (lf 136905641238745)) (node (lf 119307817394313) (lf 35737953558553) (lf 16980353229) (lf 3490077)) (node (lf 10846928735012546469894) (lf 9298010295745849426076) (lf 1080992019110232232) (lf 3260747))) (node (node (node (lf 5033385995) (lf 133050571571216) (lf 5033385995) (lf 5033385995)) (lf 26941189349391) (lf 1712209) (lf 64329148555315)) (node (node (lf 12013707411) (lf 2064508) (lf 12013707411) (lf 12013707411)) (lf 11289920815357093109778) (lf 999917878962077846) (lf 139104664527037)) (node (lf 12550643867) (lf 32439015923739) (lf 194621209395299) (lf 3309863)) (node (lf 1384489) (lf 178126521466952) (lf 131407411962027) (lf 3342685))) (node (node (node (lf 95118293049483) (lf 102265050841116) (lf 95118293049483) (lf 95118293049483)) (lf 1071953480082833550) (lf 63227623530515) (lf 68727597867123)) (node (node (lf 1237015) (lf 133057014022256) (lf 1237015) (lf 1237015)) (lf 3557187605) (lf 119311441666201) (lf 8658034801)) (node (lf 6936696433977169445004) (lf 35738222026805) (lf 131407277777095) (lf 3522871)) (node (lf 1400875) (lf 126457260597382) (lf 62129722466349) (lf 3309929))))) (node (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (lf 58827831894059) (lf 7047028807) (lf 132507057873101)) (node (node (lf 918828891648401546) (lf 128653330300956) (lf 918828891648401546) (lf 918828891648401546)) (lf 35737416622121) (lf 133605092925651) (lf 68727597867093)) (node (node (lf 47832447000599) (lf 138555109113976) (lf 47832447000599) (lf 47832447000599)) (lf 4094074901) (lf 977398781112287384) (lf 1056833)) (node (lf 8117414157133615890572) (lf 68723570860085) (lf 131407143297191) (lf 3359035))) (node (node (node (lf 10134610055) (lf 3252619) (lf 10134610055) (lf 10134610055)) (lf 837765199746654346) (lf 8560262142083443769480) (lf 16040943847)) (node (node (lf 1187857) (lf 128655075131446) (lf 1187857) (lf 1187857)) (lf 106114751783057) (lf 14564368595) (lf 1135041812513849524)) (node (lf 963853893275631750) (lf 1396146124410372118) (lf 120960373571738) (lf 3244301)) (node (lf 1482921) (lf 139100906021037) (lf 13282196222757367775272) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 83572547584016) (lf 110512261243017) (lf 110512261243017)) (lf 11611234445) (lf 7315496973) (lf 132507192074449)) (node (node (lf 7674638256168252833928) (lf 128655746220096) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 1540279456911474758) (lf 136905574121688)) (node (lf 972865490711117960) (lf 66524816023605) (lf 1135028616360984732) (lf 3473695)) (node (lf 127005338443943) (lf 1441222253865304120) (lf 1630362445917470794) (lf 3342673))) (node (node (node (lf 10403045515) (lf 102264782405656) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417102) (lf 62127843385361) (lf 1666395641519685682)) (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (lf 133603213615283) (lf 8120901719) (lf 139104597278908)) (node (lf 33537051025421) (lf 103916399648939) (lf 1892455) (lf 3359023)) (node (lf 3288670217) (lf 1630279) (lf 1071986469458493610) (lf 3490145)))) (node (node (node (node (lf 1006706695) (lf 3375473) (lf 1006706695) (lf 1006706695)) (lf 10994736874783114616842) (lf 5973286921) (lf 130307900154029)) (node (node (lf 1140973575) (lf 138548935098396) (lf 1140973575) (lf 1140973575)) (lf 62125695688721) (lf 14430134419) (lf 13724936103172250435636)) (node (lf 3691175943) (lf 16443154611) (lf 14967087315) (lf 3227907)) (node (lf 19193315342) (lf 68723839311925) (lf 1044962122311188646) (lf 3522875))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 13758980235) (lf 1974385)) (node (node (lf 10035389090457605750792) (lf 105565599039546) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 132504104607917) (lf 14832836821) (lf 66528306077753)) (node (lf 10330573028832560988168) (lf 12282380438) (lf 6241820701) (lf 3178773)) (node (lf 30239724216359) (lf 106115557073053) (lf 132506789404841) (lf 3162439))) (node (node (node (lf 1138699) (lf 102264245534736) (lf 1138699) (lf 1138699)) (lf 15906250925) (lf 13758980237) (lf 1085498367919587536)) (node (node (lf 3422740499) (lf 138551351017536) (lf 3422740499) (lf 3422740499)) (lf 63225475784723) (lf 119311441748119) (lf 68727329235005)) (node (lf 3959660571) (lf 94298575369917379513745432) (lf 193522637176920) (lf 3195173)) (node (lf 127005875364007) (lf 106115489988768) (lf 131407546245347) (lf 3293523))) (node (node (node (lf 13624369291) (lf 126454038577176) (lf 13624369291) (lf 13624369291)) (lf 97318524510351) (lf 132505178546321) (lf 134706483585203)) (node (node (lf 1220629) (lf 133056342933606) (lf 1220629) (lf 1220629)) (lf 133603213598867) (lf 5973385241) (lf 3129472)) (node (lf 103914654638235) (lf 846779546229620890) (lf 1612345848116297798) (lf 3522863)) (node (lf 11879653543) (lf 1468220762355195910) (lf 68727060930667) (lf 3309923)))) (node (node (node (node (lf 4764852231) (lf 3539313) (lf 4764852231) (lf 4764852231)) (lf 129204361732267) (lf 15638012103) (lf 139104127393965)) (node (node (lf 9961448974183116652550) (lf 117659421818926) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 62126769446953) (lf 5973385299) (lf 139104664576213)) (node (lf 100615582834835) (lf 1098981675319574676) (lf 14832787611) (lf 3350935)) (node (lf 106113677893777) (lf 95507501207548606221221916) (lf 66528037642343) (lf 3408193))) (node (node (node (lf 9740061028098951421958) (lf 3416479) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 4094042157) (lf 5436448843) (lf 62129454063665)) (node (node (lf 97317584773257) (lf 128655343566906) (lf 97317584773257) (lf 97317584773257)) (lf 132503030800529) (lf 14832803989) (lf 13872528070710125199416)) (node (lf 119307817394327) (lf 35737953558581) (lf 12839492372788570325020) (lf 3277083)) (node (lf 56628540203047) (lf 139100905906333) (lf 136905372803241) (lf 3424585))) (node (node (node (lf 2885804043) (lf 126453501706256) (lf 2885804043) (lf 2885804043)) (lf 8707709976289488486540) (lf 14832738445) (lf 1085498367650955440)) (node (node (lf 5570453523) (lf 1966192) (lf 5570453523) (lf 5570453523)) (lf 63225878437907) (lf 999917878962176198) (lf 14020102025498824769596)) (node (lf 10537361555) (lf 33539064487979) (lf 63229100089443) (lf 3326245)) (node (lf 1035923583082487942) (lf 12953452704) (lf 130307900334251) (lf 3490135))) (node (node (node (lf 86321394720907) (lf 136349643374616) (lf 86321394720907) (lf 86321394720907)) (lf 792729753094504590) (lf 131955422724240) (lf 134156727763122)) (node (node (lf 117108525703317) (lf 133056611369066) (lf 117108525703317) (lf 117108525703317)) (lf 1482805) (lf 136903762043093) (lf 8658067569)) (node (lf 121508719763613) (lf 846779546229620890) (lf 131407277777123) (lf 3359031)) (node (lf 15637815465) (lf 127007083520135) (lf 68726792478765) (lf 3539303)))) (node (node (node (node (lf 9597689991) (lf 3178869) (lf 9597689991) (lf 9597689991)) (lf 102816082649227) (lf 14027399305) (lf 1135039063399170220)) (node (node (lf 79174434898054) (lf 105565330604086) (lf 79174434898054) (lf 79174434898054)) (lf 132503030849709) (lf 7852466261) (lf 136905641074869)) (node (lf 118209782161559) (lf 31339772698647) (lf 14966939803) (lf 3547567)) (node (lf 105563922071696) (lf 139101174472891) (lf 66527500754985) (lf 3522881))) (node (node (node (lf 110511187370119) (lf 3441023) (lf 110511187370119) (lf 110511187370119)) (lf 7315365933) (lf 7315529805) (lf 13577380161131920359472)) (node (node (lf 7674566190327676371080) (lf 138550948364346) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855234388183685070992) (lf 48934106587207) (lf 136905574121688)) (node (lf 720660063086346376) (lf 66524816023607) (lf 14832738461) (lf 3522845)) (node (lf 10847144907794660253702) (lf 9298023808193998979228) (lf 1117020816129196200) (lf 3342667))) (node (node (node (lf 9597722763) (lf 136349106503696) (lf 9597722763) (lf 9597722763)) (lf 26941189316623) (lf 7583965261) (lf 64329148424243)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 102816619602099) (lf 999917328870719638) (lf 139104664395965)) (node (lf 12550627475) (lf 1414163272303001642) (lf 133606435250403) (lf 3162411)) (node (lf 3288670247) (lf 1679561) (lf 131407411765419) (lf 3318163))) (node (node (node (lf 112710479093899) (lf 105563585773596) (lf 112710479093899) (lf 112710479093899)) (lf 1071952929991475342) (lf 63227757748243) (lf 66528306159701)) (node (node (lf 1677910035) (lf 136355548954736) (lf 1677910035) (lf 1677910035)) (lf 7852171315) (lf 136903762043033) (lf 1056889)) (node (lf 8117288054694580748428) (lf 35738222026797) (lf 131407277777063) (lf 3178809)) (node (lf 32438747504683) (lf 126458200121478) (lf 13429734148749316948012) (lf 3342697))))) (node (node (node (node (node (lf 1204363) (lf 3244397) (lf 1204363) (lf 1204363)) (lf 58827026554891) (lf 5973352521) (lf 132507057873069)) (node (node (lf 918828892453707914) (lf 131951865233436) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688745) (lf 16309199059) (lf 68727597867061)) (node (lf 3691175955) (lf 7852236853) (lf 1117012018962530456) (lf 3162371)) (node (lf 1812127759) (lf 68723570860077) (lf 1071984270166999238) (lf 3391803))) (node (node (node (lf 11208351879) (lf 3375481) (lf 11208351879) (lf 11208351879)) (lf 1053944579064430763) (lf 1663051) (lf 16040943791)) (node (node (lf 44533509398543) (lf 131953610063926) (lf 44533509398543) (lf 44533509398543)) (lf 132504104607919) (lf 14832804051) (lf 1135043461982617780)) (node (lf 963870385950048390) (lf 100617327796375) (lf 122059885199514) (lf 3244303)) (node (lf 1482925) (lf 139100906021021) (lf 13282196226605859799080) (lf 3260741))) (node (node (node (lf 900803498022609030) (lf 85771570872336) (lf 900803498022609030) (lf 900803498022609030)) (lf 15906218155) (lf 14027432139) (lf 132507192074417)) (node (node (lf 1543675923) (lf 131954281152576) (lf 1543675923) (lf 1543675923)) (lf 32439284441139) (lf 1540279456911474710) (lf 2072701)) (node (lf 1269787) (lf 35737953443865) (lf 1827031) (lf 3490079)) (node (lf 100616656707719) (lf 1441222253865304112) (lf 1630362445917470762) (lf 3162451))) (node (node (node (lf 11476787339) (lf 105563317338136) (lf 11476787339) (lf 11476787339)) (lf 1360113478899384334) (lf 7583965201) (lf 1666395090623021106)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 102816619585683) (lf 5973401625) (lf 139104060407996)) (node (lf 51131384569883) (lf 103916399648923) (lf 57731273482311) (lf 3408175)) (node (lf 7046832169) (lf 56630687899719) (lf 1062978719843958954) (lf 3514795)))) (node (node (node (node (lf 4764803079) (lf 3457393) (lf 4764803079) (lf 4764803079)) (lf 10994736881380184383498) (lf 99135754527527676485877768) (lf 139104396091597)) (node (node (lf 3154255887) (lf 100067235512366) (lf 3154255887) (lf 3154255887)) (lf 35737416605713) (lf 133605092909203) (lf 139104933028083)) (node (lf 5838659591) (lf 12685058197) (lf 14967087307) (lf 3260675)) (node (lf 157231907782670) (lf 35738221912093) (lf 1071984270166769830) (lf 3326269))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 129206375243915) (lf 62129722695761)) (node (node (lf 88520417992841) (lf 1523770) (lf 88520417992841) (lf 88520417992841)) (lf 132503030833297) (lf 16443449557) (lf 66528305946681)) (node (lf 84122774184073) (lf 100617260679318) (lf 8389369933) (lf 3424537)) (node (lf 56628003282983) (lf 139101174472877) (lf 136904835915977) (lf 3211591))) (node (node (node (lf 1006739467) (lf 105562780467216) (lf 1006739467) (lf 1006739467)) (lf 12684992653) (lf 14832771277) (lf 1085498367919587504)) (node (node (lf 5570224147) (lf 1753174) (lf 5570224147) (lf 5570224147)) (lf 32439284424723) (lf 122610110881943) (lf 68726792364093)) (node (lf 3959644179) (lf 94300641405253634983526424) (lf 193522637176912) (lf 3227941)) (node (lf 127005338427527) (lf 12953551024) (lf 131407546245323) (lf 3342675))) (node (node (node (lf 13624500363) (lf 128653061865496) (lf 13624500363) (lf 13624500363)) (lf 131403519221931) (lf 131955422757064) (lf 133605898215603)) (node (node (lf 10182981059645553156114) (lf 136354877866086) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 837769598330101906) (lf 8120901705) (lf 1958111)) (node (lf 121506840682651) (lf 103366643826858) (lf 1612345848116297766) (lf 3162419)) (node (lf 11342766217) (lf 1468229558448218118) (lf 62129722712141) (lf 3342691)))) (node (node (node (node (lf 2617434119) (lf 3391859) (lf 2617434119) (lf 2617434119)) (lf 102815948431499) (lf 13490512009) (lf 1135039063399415980)) (node (node (lf 96216999387275) (lf 131953073193006) (lf 96216999387275) (lf 96216999387275)) (lf 62126769446929) (lf 6241820755) (lf 139104664576181)) (node (lf 118207768879251) (lf 1499191) (lf 14832722075) (lf 3449251)) (node (lf 106113677861009) (lf 106115557187765) (lf 62129454243913) (lf 3440961))) (node (node (node (lf 9740205152083657170950) (lf 3359103) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 3288702989) (lf 6241755211) (lf 13577380161132188991568)) (node (node (lf 114910844559497) (lf 131953878499386) (lf 114910844559497) (lf 114910844559497)) (lf 132504104607889) (lf 16443416725) (lf 13872528070710125068344)) (node (lf 119307280507017) (lf 66524279136309) (lf 16980353237) (lf 3326235)) (node (lf 56628003266567) (lf 7084401006900703232156) (lf 132506789159081) (lf 3195211))) (node (node (node (lf 5033287691) (lf 128652524994576) (lf 5033287691) (lf 5033287691)) (lf 1433647) (lf 15906480269) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 1982578) (lf 10134659219) (lf 10134659219)) (lf 11289668611578937106450) (lf 999917878962176150) (lf 14020102025498287898684)) (node (lf 102814874558603) (lf 33539064487963) (lf 194620672491619) (lf 3162407)) (node (lf 1035927981128999046) (lf 696393) (lf 130307900137643) (lf 3539287))) (node (node (node (lf 95117487743115) (lf 138548666662936) (lf 95117487743115) (lf 95117487743115)) (lf 1071953480082866342) (lf 1728595) (lf 133605831098546)) (node (node (lf 954862087250813074) (lf 136355146301546) (lf 954862087250813074) (lf 954862087250813074)) (lf 3825639475) (lf 119311441764505) (lf 1056893)) (node (lf 103914386137229) (lf 102816283967642) (lf 128108608643271) (lf 3424567)) (node (lf 15637749897) (lf 127008023044231) (lf 68727060930637) (lf 3178857)))) (node (node (node (node (lf 10134560903) (lf 3277173) (lf 10134560903) (lf 10134560903)) (lf 129205167055019) (lf 15638143177) (lf 16175194347)) (node (node (lf 95667176464522) (lf 1490998) (lf 95667176464522) (lf 95667176464522)) (lf 106114751783081) (lf 5973385237) (lf 139104664330421)) (node (lf 118209782145171) (lf 1396146674501828646) (lf 122060556353738) (lf 3383707)) (node (lf 368681) (lf 103916399665309) (lf 66528037642313) (lf 3547567))) (node (node (node (lf 92919001391241) (lf 3473791) (lf 92919001391241) (lf 92919001391241)) (lf 7315234829) (lf 5436448781) (lf 132507192107241)) (node (node (lf 7674638247921714299016) (lf 1572928) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827497320592) (lf 48934106587159) (lf 16712106216)) (node (lf 972865490711134356) (lf 66524279136297) (lf 16980353181) (lf 3359007)) (node (lf 10847144912192706764806) (lf 1581121) (lf 1117024664621220008) (lf 3178833))) (node (node (node (lf 10403029131) (lf 138548129792016) (lf 10403029131) (lf 10403029131)) (lf 25841409253391) (lf 5436448785) (lf 63228563054643)) (node (node (lf 10403111059) (lf 128657222615126) (lf 10403111059) (lf 10403111059)) (lf 100617462112403) (lf 1777753) (lf 139104127525053)) (node (lf 12550627467) (lf 1414163272303001626) (lf 15705358563) (lf 3244331)) (node (lf 3825541159) (lf 1745097) (lf 129207851638955) (lf 3375457))) (node (node (node (lf 112711552835723) (lf 1277980) (lf 112711552835723) (lf 112711552835723)) (lf 1450033) (lf 1522263958689046546) (lf 66528306159669)) (node (node (lf 1677910023) (lf 138554572243056) (lf 1677910023) (lf 1677910023)) (lf 4094107701) (lf 136903762026649) (lf 8658034753)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 128108608413863) (lf 3211577)) (node (lf 58827026571307) (lf 1646665) (lf 13429788191944845393964) (lf 3391851))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2242483c48b09a9 0x213a448c28d052e 0x224644888490516 0x992484c41907c5) (w 0x20e439f490b811e 0x21b2487c793121b 0x244e2ca891189e6 0x21c248ac8390f25)) (q (w 0x26a48bc8fd09e6 0x1c743ce491980ce 0x244648888ee8f3b 0x1d1c1e4871b0f35) (w 0x247641588289237 0x1064285491f8f2e 0x248e2ae85869243 0x1d92492c4fb07c5))) (q (q (w 0x20ac3f149279072 0x165435948299052 0x24ae48687de9253 0x20dc376492d831a) (w 0x20e4413492f8e3e 0x24ce41c87de9263 0x1f7c49ac839106d 0x24e62a889378dda)) (q (w 0x21523c2c8390f09 0x1fca49dc8eb08ce 0x24f62b987f38e32 0x1bb449ac935104d) (w 0x24c64988774927f 0x20324a0c4471211 0x1d224a1c8371072 0x209440349458e3a)))) (q (q (q (w 0x25262ff874f128f 0xf6c2ff89470f49 0x1cae3f3872a8bff 0x98a4a3c21f04f9) (w 0x7ec1b9494b836a 0x62c132894d828e 0x1c7e38f873f0eca 0x1cfe08c81cb0661)) (q (w 0x20323b2c6690bc1 0x51c1b9494f924e 0x254e174836e92a3 0x1bb24aac28b0791) (w 0x1c7442149579082 0x1d123a4c7490dda 0x221a4acc7691022 0x3ec196495b86fe))) (q (q (w 0x257e08d84da92bb 0x18f24b0c20504c9 0xf242a889638d62 0x25963c987df101a) (w 0x1dba4b3c2ed0011 0xb643a5876f905a 0xcf418f42d98342 0xf0e1c083c292d3)) (q (w 0x1bcc34383850da5 0xa1c2d0863892d7 0xbc1f881d492db 0x9e403485e492df) (w 0x25c610a829d0c0e 0x25ce378858509b5 0x6324bac9590315 0x91c37149778202))))) (q (q (q (q (w 0x180c32649798486 0x25f60e6858892f7 0x17824bfc4fd0d85 0x243c0c649818c06) (w 0x20d43f04983878e 0x16cc35e49859066 0x26263f387e4930f 0x1c5c3bb498b8f36)) (q (w 0x1dde495854e8e2f 0x263641988350f29 0x263e0aa81590011 0x1d044c8c8350f0d) (w 0xf6c38a87aa9327 0x20f437649958eaa 0x249627b8924907b 0x1da24cbc98b078d))) (q (q (w 0x20e43ba49998e32 0x267649883229337 0x1e4a4cfc91f0d6d 0x268e19189a19336) (w 0x1de24d2c2c506bd 0x269e3a383230e36 0x1d0c3e9c82b0fa5 0x1f424d5c4c91353)) (q (w 0x1c5c3a147d19072 0x26b606f81269073 0x1bb43b48811107d 0x1db24d7c2670ed3) (w 0x84c13c476d8e3a 0xebc14c83d29363 0x26d629d83e29367 0x26de45084e51151)))) (q (q (q (w 0x20ca4dcc7d10fbd 0x1c6c3a349bb906a 0x26fe27e86c0937b 0x1d324e0c1f10351) (w 0x1dfe0d0877f105e 0x1c6e38d87e50a9d 0xf6a4e1c2990351 0x1c543aa49c58f42)) (q (w 0xc043d587158342 0x19413e430187b6 0x271e34786c08eab 0x270a4e4c15f06e5) (w 0x9041b749c3853e 0x27024e5c399079e 0x273636086c30d26 0xdba4e7c39d06e1))) (q (q (w 0x1f7a4e8c37100d6 0x123426b49d3924e 0x275e10f827693ab 0xf3a4ecc21f0bc9) (w 0x25240d049db854e 0x277634786729293 0x1af24efc55d0bc5 0x1bf446549e18d1e)) (q (w 0x5e407c49e38e0a 0xcaa0bcc30f096a 0x270c13889e58612 0x27a64d5818c93cf) (w 0x270a4f5c0d702f1 0x163a4f6c1cd13ca 0x9f24f7c1cd0c52 0xdfc44649f1839a)))))) (q (q (q (q (q (w 0x245441b49f38702 0xe4c41bc6ed078e 0x27d62ca8570922b 0xd3a48dc91b0319) (w 0x1d541b949f78efe 0x3e23aac6ef043a 0x14f40be49f98616 0x27f64ac818c93f7)) (q (w 0x106c2de49ff84ce 0x220a500c6530c9e 0x2102501c8b3029a 0x1d1e3a388418fce) (w 0x23f2502c7490319 0xdba503c7010dfa 0xcb2504c39705ba 0x1952505c11505ce))) (q (q (w 0x203a506c419083e 0x139444c4a0f8e32 0x9442f24895912a 0x8141b048998486) (w 0xa241e44a118712 0x206641588189427 0x6623c4c6630f12 0x19c05d4a1582b6)) (q (w 0x120c1f14a1780c2 0x286e41386b89433 0x1c1a50ec7930789 0x43a58a1f905a) (w 0x7fc1038a218342 0x205e41a88169447 0x122512c20504d1 0xb141944a278842)))) (q (q (q (w 0x1c2438380009453 0x1c2633c86d28e0f 0x1ae2515c67b0cc9 0x8aa498c3231262) (w 0x20d43b34a2d8482 0x129c2a247878f0e 0xcec19e8874945f 0x1c7638e878c9463)) (q (w 0x20c23c6c1b50ae5 0x106c2384a338f0a 0xf2251ac64f0ca6 0x180c2f14a37867a) (w 0x1c6638c87989473 0x203a51dc6790dc1 0xde437247198e32 0x119c31e480f8cf2))) (q (q (w 0x1b8251fc595147b 0x14dc4da4a418c06 0x149a521c51f136b 0xc82522c15d091a) (w 0xc343724a479342 0x19842f58a3a9493 0x14a433c86e49477 0x29360ae85209497)) (q (w 0x9e2400c8111001 0x1a8a527c2430492 0x294637386e10622 0x1ffa529c2d106bd) (w 0x12a424947ff906a 0x295e2aa85ca94ab 0x193252cc71d06b9 0x253c1324a5b8b56))))) (q (q (q (q (w 0x297625986e6929f 0x236a3e3c82d0f8d 0xe743724a5f8cf6 0x298e13f863a94c3) (w 0x224444b828910b1 0x29962f686d69123 0x232a533c1fb06ed 0x122c2934a698682)) (q (w 0x29b62f6863a94d7 0xd8a3f8c82b0fe1 0xe2443e4a6f8f0e 0x26764ce86b494e3) (w 0x29ce015802f09b9 0x16f253ac4ad07c5 0x29de326865303ea 0x29e6257842107c5))) (q (q (w 0x10ca53dc44b0865 0x68c15f4a7d80da 0x155446242bf8582 0x28ec2e242c19186) (w 0x164c33c86bc94ff 0x2a0e2c986c29503 0x1e82542c99904c9 0x1e861ed8001143e)) (q (w 0x157a50fc30907a1 0x2882543c6290c4e 0x1a9a544c2c7059e 0xcca545c6dd0622) (w 0x164c35f4a8d85d2 0xdda548c56f151f 0xe641b94a9385d2 0x26564ca81a0952b)))) (q (q (q (w 0x2a5e1ea824907a1 0x1af254cc4af0dc1 0xc441de4a9b8b72 0x10c1f14a9d8dba) (w 0x1bdc38288cc8087 0x2a8620983f8953f 0x15424cbc9970a99 0x1f9c4094aa388ce)) (q (w 0x2a9e24584d6954b 0x2aa629d842b0a45 0x19c24afc92512bd 0x121c2908aab8966) (w 0x137420984d6955b 0x223c047884a955f 0x113c22a80be911f 0x277e31289de88ab))) (q (q (w 0x14a40c4892b0a99 0x1482558c51f028e 0x582559c5270892 0x62255ac0e506ce) (w 0xba433b4ab78206 0x2aee16f832c9573 0xd7c55ec9930315 0x24d435b4abf8702)) (q (w 0x2b0633d89358dda 0x163a561c9370a99 0xd82562c41b0822 0x29f428f4ac79326) (w 0x20e40c64a7d8a42 0xe4c1e24ac98642 0x19b43514acb8df2 0x267c1e24acd861a))))))) (q (q (q (q (q (q (w 0xd6c333499f8dfe 0x19e43594acf8b96 0xacc3274ad18b26 0x2b562f685c495a7) (w 0x2b5e01184170095 0xf4256cc5a90ca9 0xc441b74adb8326 0x24ac2a84add861a)) (q (w 0x2b860a6818895bf 0x314060801d0095 0x1bb43a3818a95c7 0x2b9630485e08e8f) (w 0x19ca3f2caa50fc9 0x118431b4aa585d2 0x10c42f44ae78b2e 0x62441c832095d3))) (q (q (w 0x131c4d4818c9073 0x2bb656f818895d7 0x1c24d5c9ab0311 0x88c5494aef80ea) (w 0x7242d6858895e3 0x2bd615883d495e7 0x75257bc5291585 0x21043ea4af983da)) (q (w 0x2bee26488418dda 0x2b0a57ec83b0dd9 0x71c1984aff8a66 0x2c0e1cd8ada9603) (w 0x20ce41988351075 0x2c16368883b8dda 0xcaa3d5c7ab07b5 0xec456d4b078056)))) (q (q (q (w 0x2c2e0888afa9613 0xc842a689330ee9 0x24ce044818c8eeb 0x1b5a3eac7e70fa9) (w 0x210a419c6ed1066 0x1bb41b18b0d8e3a 0x2c461fd84d4961f 0x2b2e3f4879d1595)) (q (w 0x210c3bdc79f0ef5 0x135a589c6ed0642 0xf3a58ac4d5005a 0x2c545884b178566) (w 0x2c66495818a9623 0xcac196802b03a9 0x2c7608881889637 0x15b24a1c9430dd9))) (q (q (w 0x1f4c2634b1f8b2a 0x38c19647e38fc6 0x2c8e2d886c29643 0x2c9634982e10ce5) (w 0xf6a593c4a50d81 0xbc1fc47a58f4a 0x1af2594c5870b12 0x1a3c3704b2b8b52)) (q (w 0x16ea597c9b5165b 0x19e436a4b3183e2 0x1a4c17086749667 0x1ea63d483da966b) (w 0x1a9a59bc42b0a3d 0x2ce63388677061a 0x17fa59dca730661 0x20a435945ff8472))))) (q (q (q (q (w 0x15cc0f085a6967b 0x20fc37641e18ada 0x2cfe30f86f0907f 0x2c425a0c15f0a4d) (w 0x2c343764b4389ea 0x2d1625686c0961b 0x12e25a3c1110641 0x14dc37044b981ea)) (q (w 0x2b2e565854c9693 0xdc2586cb0d06bd 0x16a43264b4b8736 0x2d3e0d5856e969b) (w 0xcb25a8c33b0791 0x36c4fc4b07960e 0x29ae2a38a6a93f3 0x2a2a448c3bf1121))) (q (q (w 0x1bec4944a8b8966 0x2d4e38285509253 0x25c2580c1191601 0x1bec4b649718c46) (w 0x2a8e3808aa292db 0x24524cbc705132d 0x1bfc4b249158df2 0x1c46388800092cb)) (q (w 0x2389c7130001 0x1c34000470b8e16 0x638780008e1b 0x682387c74b0341) (w 0x1d3c0d0474b8e9a 0x1d3e3a881a08e9b 0xf6a0d0c7530341 0x1e9c1ed47518f46)))) (q (q (q (w 0x103e3da840e87b7 0x1ce2376c8430dd9 0x20ac3974739906a 0x103e415840e8e5f) (w 0x1cc2394c8110e51 0x1f9c39d47318fce 0x1cf63cf873c8e77 0x1eb23a9c82d0fd5)) (q (w 0x20b43ab479f905a 0x1d76416875c8eaf 0x1c2a3d1c82f0f6d 0x20bc3a5470b905e) (w 0x1d4641787508e97 0x1c323d3c8250f91 0x20943a6470d904a 0x1e9641287a48e9b))) (q (q (w 0x1f0a3d6c80b0f75 0x202c00047b59016 0x1d3e405874e8003 0x1ec21edc80b07b5) (w 0x1f743e647b18fba 0x1c463ee87108f6f 0x1cda3d4c7dd0f51 0x1e443b147378f22)) (q (w 0x1e3e3c8878e8ec7 0x2b32389c7910e25 0x1be41e147918952 0x68c2de86548787) (w 0x1ad22dec61b049a 0x209c31c86d30782 0x2bf44978a0f1376 0xdfc1e247bb907e)))))) (q (q (q (q (q (w 0x1f2622986528f87 0x26523e6c4071329 0x8a23eec59b0b3a 0x90c11447e780d6) (w 0x39c1bb87eb86e2 0x24bc3c9480b800e 0x20963ce83c69023 0x1dca415c9430c75)) (q (w 0x247435c482d8e22 0x129c555482f8e86 0x19cc2548676906b 0x2aae31086f09087) (w 0x193432a824d0c35 0x1b941288618959b 0x43c084871296ab 0xe4438a4b57831a))) (q (q (w 0x2d6e38987ee96b3 0xf225aec0670451 0x247c35c4b5f9022 0xb141964b618792) (w 0x2d961ce86e696c7 0xcaa5b3c5ed1055 0x11dc2904b6983da 0x2db6263814716d7)) (q (w 0x1fae17487eb1525 0x6225b7c3f709b9 0xf125b8c957137a 0x17ac53148119022) (w 0x2dce25486e494c7 0x25725bac0270011 0x19e43304b77858a 0x13a40818aea96f3)))) (q (q (q (w 0x17e42fb899495d7 0xf4412482bc96f7 0xde41e84b7d87aa 0x2e06162866296ff) (w 0x1b025c1c9430c6d 0x2d543704b858d32 0x1b825c3c69916ab 0x51c58e4b898d32)) (q (w 0x2e3633c86c09717 0x1b9a5c7c0e91641 0xb141b84b918622 0x2e561f284dc9727) (w 0xf8a5cbc02909b9 0x12e25ccc5410a86 0x1c4a25cc695090a 0x1c544044b9b81a6))) (q (q (w 0x2a662568a98973b 0x168431e81e30d69 0x2e862f686d0973f 0x161a2fec8070bf9) (w 0x2e8e1f886210b56 0x193a5d2c3f10b0d 0x248a5d3c6530836 0x15742f049238c4a)) (q (w 0xc0c3454ba98c4a 0x1214338468b8d72 0x1a2c3594bab8d2a 0x2eb608e84da8d17) (w 0xcc25d7c6970ce5 0x33c2404bb18392 0x14925d9c4c50992 0x26242a84bb58ba6))))) (q (q (q (q (w 0x1e943ec8534976f 0x198406a847e8fb3 0x10ac2f04bb98cc6 0xea40d44bbb8c0a) (w 0x2efe15b83d4977b 0x187c4bd4bc1832a 0x2dbe0908b6e92f7 0x18dc31e84410bfd)) (q (w 0xf9426d45ff8b2a 0x10dc2e24bc38ada 0x1c543fe44378882 0x2f1e2a38aaa978b) (w 0x2e825e4c5470de1 0x5645354ba18cf6 0x1c6e38d89569797 0x1bc25e6c11d154d))) (q (q (w 0x10c42914bcf8c4a 0x10c42924bd182be 0x27e40a04bd382be 0x164420a858897ab) (w 0xddc1d2822897af 0x2f6e1ce837297b3 0xdc25eec7e30a99 0x1d945204bdf82b6)) (q (w 0x136a3b2c61f0c06 0xc241784be187ee 0x2f961bb837317c7 0x6225f3c3f309b5) (w 0x107c4bd47778eee 0x55c1b94be98832 0x3ae07880ea97d7 0x2fb629180e70925)))) (q (q (q (w 0x1b525f7c381106d 0x3a44054bf18d5e 0x50c4f581449017 0x8641b949eb87a2) (w 0x17dc31b4bf38732 0x18842d58acc97eb 0x11dc33245ab87ba 0x148a5fbc2c5159b)) (q (w 0x1c0738bf98866 0xcaa5fdca7d0926 0x35c07c4bfd85d2 0xf1206bc143028a) (w 0xf8a407c935101e 0x8325ffc53d0a72 0x1992600c74d0ebe 0xbc0e94c0385aa))) (q (q (w 0x301e30786e0980b 0x148c23b842714fd 0x30142c34a7f8a42 0x137c3604c058b12) (w 0x1b0a605cac31813 0x4242654c0d8b66 0x16cc1f14c0f88fa 0x13e427a83e29823)) (q (w 0x305603582249827 0x2f825d2c5af1749 0x16a43614be18242 0x30665c68660982f) (w 0x104c5944c1b88ee 0x13fc1f14c1d8b0e 0xc343524c1f8a02 0x308e26f8ac29843)))))))) (q (q (q (q (q (q (q (w 0x113c4844c258d86 0x1a943604909895a 0x2fb65f6851e984f 0xf12614c5af0d85) (w 0x5542904c2b8702 0x30be1c083c6985b 0x1b9a618ca830ad9 0x1a6c35f4c338762)) (q (w 0x2b962158ae4986b 0x30de30583a50dcd 0x30e634d83a10dc9 0x182437383690bcd) (w 0xbc261dc42b1552 0xdbc61ec37301ca 0x254636d8950987f 0x30ee57286ef1875))) (q (q (w 0x1982620c6250ac1 0x1554621c83d1032 0x1af42c98570988b 0xe7c16e8370988f) (w 0x312e18886a49893 0x1b9a626c14716e1 0x31463058c4f876a 0x6a2629c5b50d85)) (q (w 0x6943524c558d36 0x116c32a4c578b76 0x316e0168aa098b3 0x195a62ec6930d81) (w 0x31863098c5f855e 0x622631c2510dc9 0x112c28f4c658202 0x14ec5964c6788a6)))) (q (q (q (w 0x4640e8833098d3 0x151c6338c1298d7 0xba41b84c6d8916 0x304c6368c6898df) (w 0x31b61c683c498d3 0x1b8a638c0810175 0x183c5964c738c22 0x31d624389b507c6)) (q (w 0x2c6a63bc399079d 0xc0914c7985d2 0x31f60fa85ba98f7 0x75263fc60507c5) (w 0x1a32640c5b50b52 0xbf6330866705fa 0xf8a641c60b0dc5 0x2e241f14b87970e))) (q (q (w 0x52c5ab4b89936a 0xc441b84c858316 0x18ea644c30d190f 0x2ffc2914c8b8fca) (w 0x2fa454c8502991b 0x1e443744c8f8c06 0x324e33d86d49923 0x1eba414c8290a99)) (q (w 0xeac0d44c958ea2 0x1c5264cc3af192f 0x15ba64dc291052a 0xc8264ec59d0362) (w 0x4440c6465d8cba 0x328617b82d8993f 0xf42651c3e50ad9 0x20843444ca5832a))))) (q (q (q (q (w 0x112453a4ca78f52 0x32ae07285209953 0x329a656c39d07a1 0x2bc2657c307093a) (w 0x47c26b4cb182be 0x1a443384cb3891e 0x1b4265bc485196b 0x19c2657c6d7195e)) (q (w 0x2a641f14cb9890e 0x194254cc60317d2 0x112c2de46518bd6 0x32ee18482ee8b7b) (w 0xdda2dec5bd14ed 0x1dc416b4a7785da 0x20863d48820997b 0x1aca616c4911859))) (q (q (w 0x2cf42a84cbf904e 0xf843078a50967b 0x330e2d886be9983 0xf22662c3e10c31) (w 0x1e4c2a886b90c6a 0x20f44978989123a 0x1f9431e463592ae 0x267a35cc4671546)) (q (w 0xb141954cc78cf6 0x332e34d86c09993 0x333637089090d79 0xd82667c1011591) (w 0x1dec1914cd18e3a 0x3356074849299a7 0xf3a66bc24d0dc5 0x12bc3524cd984fe)))) (q (q (q (w 0x2a8a66ec6bf19b7 0x171a645c4671916 0x11340424cdf83f6 0x283c2c9863c889b) (w 0x1c3c3ae820e99c3 0x21e429988aa99c7 0x339e10e837299cb 0x8dc21f849f0601)) (q (w 0x8de0b5816903c6 0x2b2a180c1fb04c9 0xd2c454449f8a66 0x33a610f83769597) (w 0x33ae2cf85a116f5 0x2b0a38cc71914d9 0x5443894ced89e6 0xd146364cef829e))) (q (q (w 0xf1418186d498db 0xa143874cf1871a 0xd0c1e24cf38502 0xa140d0434386f6) (w 0xc241bb4cf58502 0x56c1b94cf786e6 0x12bc252867099f3 0x33f604c827a99f7)) (q (w 0x33ea67fc21f06e5 0xa7413c4d018aba 0x209641287d69a07 0x2d4a682c3090dc9) (w 0x28b413e49b99372 0x39c28f4a2d84f6 0x40c4f44d078a46 0x34260e2858893d3)))))) (q (q (q (q (q (w 0x1422685c2e506dd 0x1a2a283c50707be 0xea41e845099042 0x208638289568d17) (w 0x2d82686c3ad1779 0x2b8a5b0c28b0b2a 0x2b8e06281f70846 0x19ca687c41f07c5)) (q (w 0x9da688c2e50d26 0xe5c0d44d13838a 0x3941b74d158732 0x9243294d1786e6) (w 0x346e3ef854c9a33 0xe245088a3314c9 0x347e4da85209a3b 0x1b02690c1ab04cd))) (q (q (w 0x348262bc6c318ae 0xc341784d238eda 0x68c14e8a009a4b 0x34a63b682649a4f) (w 0x253e5368205129d 0x1482695c44708e1 0xef2696c3e3095a 0x34c61248d2f8612)) (q (w 0xf22699c32706ed 0x38400449a39346 0x19c418682ee9a6b 0x17d43694d378cee) (w 0x135c20983fa9a73 0x34f62468d3b89ba 0x19da69fc48b0ced 0x35062458671061a)))) (q (q (q (w 0x19da6a1c2311441 0x35162458d4105de 0x34b26a3c21d17c9 0x1c646174d2d9566) (w 0x7341984719852e 0x352e123864e9a93 0x74a4d1c33b1345 0x35362c3859103e2)) (q (w 0xdcc1bb839705e1 0x3546229861c9a9f 0xf8a6a9c78706b9 0xbcc1964d5587e2) (w 0xcc40ea81a51aaf 0x6dc0d78a209ab3 0x356e2aa8660835f 0x21326aec5331a39))) (q (q (w 0x1d743874d5f851a 0x325664a83ec9ac3 0x98a6b1c8170cc9 0xb4418f4d658eda) (w 0x35a618686e29acf 0x31da5a8c28b16a1 0x109c2e54d6b855a 0x107c20a84da9adb)) (q (w 0x1c3439280729adf 0x1c9605f885080e7 0x179a6b8c6dd1895 0x35ce215852308a6) (w 0x16426a9cd5304d1 0x1ad26bac0270052 0xfc426d4d778cf6 0x2f665ec83709af3))))) (q (q (q (q (w 0x2d0424984a70a45 0x33260d58cc89af7 0x1db438e826306ba 0x35fe25384929afb) (w 0xf7c29b8b731a3d 0x36062d4858896e7 0x360e163838506b9 0x31fa6c2c3351441)) (q (w 0x6ac5144c7f941a 0x361e2f686d29453 0x2a926c4c5550cc5 0x16cc3264d8b8d1e) (w 0x343e68786be9b1b 0xc242f3836505dd 0x182437086e30892 0x19cc33880e91a1e))) (q (q (w 0x1a3c3608cfb0d1e 0x178c22585e89a1f 0x364604788509b1f 0x221a6c9c28b117d) (w 0x131a6cac8ff15fe 0x53443f4d978222 0x5344434d99915e 0x14cc2a64d9b916e)) (q (w 0x187c30385e29b3b 0x36860888ac89b3f 0x19c26d1c6f50c6d 0x364c31c4da58916) (w 0x296652c86ec9b4f 0x88413e4da98702 0x1c443b04dab8c4e 0x2d926d7c20b1b5b)))) (q (q (q (w 0x2dd26d8c5eb0a52 0x2dd613c827700ca 0x8446d9c3731a2e 0x36de0ae8b749b6b) (w 0x1b9c37184b30d45 0x188c14e8b749b73 0x72c08c83329b77 0x36fe31182769b7b)) (q (w 0x19546e0c4510c35 0x20a435b4dc38c9e 0x37165eb83f89053 0x16226e3c55d0b21) (w 0xe9461f4dc98aba 0x297652e86a29b97 0x8a422986230c31 0x37364bc86e50dc6))) (q (q (w 0x91c30c86230451 0x37341f084b30dce 0x318e63186e09b9b 0x28b26e7c7910a2a) (w 0x349a6e8c27d042a 0x374e3088d278c46 0x8546eac60b0bc5 0x293c1b94dd78c4e)) (q (w 0x29743504dd98422 0x297623388d48d43 0x21826edca870ce5 0x28326eec88b09e6) (w 0x180c3274ddf8c42 0x1c543f785589bc3 0x37962478d3a9bc7 0x379e2938ab30865))))))) (q (q (q (q (q (q (w 0x163a6f4c1cb0665 0x297c46b4deb8c4a 0x37be33d88f49bdb 0x37c642f867b10b5) (w 0x37ce30f86210abd 0x228a6fac68f0dc5 0x1a45354df78aaa 0x37ee1cb83d09bf3)) (q (w 0x87c6fec4530c31 0xdba6ffc6e50dc6 0x189c4a34e018742 0x380e10f85e8928f) (w 0x37f63718dfd0dc9 0x381626b8b150245 0x2267ec1c319f9 0x9d2703c099012e))) (q (q (w 0xa840e18e098132 0x106c324846e9c17 0xac13d464988a2 0x383e3778e0d804a) (w 0x3846198832b1a6a 0x367a709c9b50dcd 0x107c5984e15842a 0x1b0a70bc6bf0d82)) (q (w 0x1a9425783df1662 0x10ec3e64e199c2e 0x18dc11a81e305fe 0x1bd431c86d30da2) (w 0x10c40ac85228f9b 0xf7c1f084709c37 0x11cc1ee84749c3b 0x2b74035837088e7)))) (q (q (q (w 0x9da23ac30d0622 0x387e3778247049a 0x388613d80670455 0xa2c711c5950c71) (w 0x389e33585609c4b 0xf3a714c3a719f1 0x2e445204e2b873a 0x188452d4b918c06)) (q (w 0x16a4310864e94b7 0x38be29f81989c5b 0x1b8a718c06d02c1 0x26d2719c69b0742) (w 0x116c38d4e358b66 0x38e62da86be9c6f 0x1b9271dc2b31c55 0x180c3714e3d936a))) (q (q (w 0x390623683e29c7f 0x2e0a721c15b0a41 0x1b925c1c6f50bda 0x8142e34e458766) (w 0x107c20989229c8f 0x392629486e69247 0x241265cc6911971 0x20fa725c6f70dfa)) (q (w 0x21d249ec555127a 0x21aa726c4e509ce 0xa7c1ea4e4f89e6 0x19b407482f29ca3) (w 0x393c4724e53861a 0x139c4674e559c9a 0xc341954e5790d2 0x135420a8b109cb3))))) (q (q (q (q (w 0x206c3f9856e9cb7 0xa641d783ce9037 0x397e03382769cbb 0xcc419580e105e5) (w 0x1bae30c86ea9cc3 0x136a731c6270de1 0x397c13d4e658a8e 0x1afc2578c7e9cbf)) (q (w 0x9ea63fc6c31b86 0x370a733c1f503e2 0x10543614e698b6a 0x1b0c72a4e6b89aa) (w 0x7140d44e6d89be 0x18a43784e6f8abe 0x39ce29485209ce3 0x50c01784170091))) (q (q (w 0xe6c1774e7589b6 0x2b7273bc0db13f2 0x24fc4944e79843e 0x39ee15681a8927f) (w 0x10ac2f24e7d8566 0x1a741f14e7f8c0a 0x3a0615881a88d3b 0x3cc0a24e838556)) (q (w 0xb1433c83149d0b 0x5a41af86d501da 0xe2439c89911376 0xc5634f83e281db) (w 0x141239ccc1f1d09 0x35c2743c3dd07c2 0x18c2264d718966 0x241e2a38906889b)))) (q (q (q (w 0x27625ddc61f1775 0x18845a649d98c4e 0x3a260c9868a969b 0x393a745c19715e9) (w 0x1a545a44e4f89ca 0x30be37c8c2e9693 0x29b2630c46b18c1 0x1bcc6494a6d8dea)) (q (w 0x299637a8a649927 0x3782689c6291a25 0x4846f44de18c3e 0x39de1858e769bd3) (w 0x31b225cc4f70971 0x1bec71244f78de6 0x389638283c498db 0x3472735c4f91cd5))) (q (q (w 0x1c0c38c4d1d8dea 0x35763808d5c8e33 0x24fa734c1a31cd1 0x1bcc560493f8df6) (w 0x2e7e37d8b9e9583 0x33c2645c7011915 0x1c046d34cf18df2 0x2cf637e8b3c9b4f)) (q (w 0x2823ddc6f30f75 0x2b9a04fc09f0006 0x150425c40a18e02 0x2b9e37d8ba08973) (w 0x351a5d0c53b1875 0x1c0c5a84c3b800e 0x2fbe37c8bee96a3 0x2d826a3c6f91b51)))))) (q (q (q (q (q (w 0x1bd44a74b618e06 0x17fe37d85fe929f 0x18626d4c37f106d 0x1c9c04a4e8d848e) (w 0x1a9c3394e8f8e1a 0x945cb48439086 0xc0028160972f 0x27c631489f09d23)) (q (w 0x6a2749c23d1329 0x15542b74e959cce 0x2240d5827a9d2f 0xbcc00281d49d33) (w 0x3a7601283309d37 0x3a7e3f089bb14c9 0xcc4750c1cd1c2d 0x16245eb85be9d47))) (q (q (w 0x23c42ca89049d4b 0x178403782249d4f 0x1d640dd4ea98bc6 0x1bc12082248377) (w 0x16924efc9df1752 0x160c3394ba9978a 0x3aae0f68e60978b 0x3ab635f830d0659)) (q (w 0x3abe2f18d8f0c39 0x3ac647685951201 0x1642759c3b70dc9 0x19ec4734dc59b8a) (w 0x37c0914eb591c6 0x3ae610a8dbe9d6f 0x21a75dc16f0331 0x133c2824ebd88ae)))) (q (q (q (w 0x3b0606f83709d7f 0x28243f3c7e706e1 0xcb2761c397034e 0x17543274ec5823a) (w 0x3b2630886e69d8f 0x3b2e42181c90abd 0x31ce30886a118e5 0x2ff2766c24706dd)) (q (w 0x6a2767cc7903da 0xa6463b4ed185ba 0x3b5625486a49da7 0x3b5e47f867b11f5) (w 0xe5c504826b079d 0x3b6e14f83ce9db3 0x1ad262bc4b318ad 0x189c6d94edd8b2a))) (q (q (w 0xe6c67c4edf843e 0x3b8e2458b149dc3 0x3b960a581490e25 0x1582773c15b0a45) (w 0x57c1bb4ee98392 0x3bb62188b409dd7 0xdca777cb330d81 0x9e2778ced10746)) (q (w 0xdda779c6230552 0xb741b64ef19de2 0x31042f34ef5873e 0xac47684c418bca) (w 0x37c1bb4ef78556 0xcc277dc32d1df3 0xac1964efd805a 0xcb277fc2e917fa))))) (q (q (q (q (w 0xac0e38f019da2 0x1f963f28a6c9e07 0x492782cc9b0f55 0x151c26e4f0789a2) (w 0x1e4428a86e49e13 0x13742098a749e17 0x104c2854a7589ae 0x3c3622585228827)) (q (w 0x37f46dc8cc50d45 0x2d1634c8b44998b 0x1b0a74ec0271d39 0x1a9220dc41b0832) (w 0x9f2787c2e905ba 0x55c77a4f118396 0x3c561248e5e9e27 0x3bea78bced11dd5))) (q (q (w 0x189c2f44efb85ce 0x33141268db89e33 0x178a78ece2b1e37 0x6ea78fceaf049a) (w 0x109c29341bb8e96 0x3c8e08f832c9e43 0x39ca792c1cd0655 0x7247684f2788ee)) (q (w 0x29b2794c32d0662 0x7246e24f2b901a 0x4d426781249e5b 0x7d40f686c30662) (w 0xdc41e783d11da2 0x1bcc41d8c929e5f 0x337666e86c29927 0x4841984f318b6a)))) (q (q (q (w 0x3cd614f8d129e67 0x3cd279bc5b119b9 0x4144984f35843e 0xc82082c34109d2) (w 0x12a458a493185a2 0x8a279cccdb0d4a 0x3cee12386290ba2 0x2a9279ec3a106e1)) (q (w 0x1bc5354c87990e 0x13844ca4f3f80d6 0x110c11d81e9081a 0xf1c1e48b530a9e) (w 0x1e4c3ef80ab015a 0x1c143a2890d0e52 0x8ee0e08330815b 0x193c32a860f08e1))) (q (q (w 0x23440da889e881b 0xf8c3078e128887 0xb7c19547298d32 0xcc408c819885bf) (w 0x307c71786e49e83 0x1b8c307864b0d8a 0x31541e782b707a2 0x2c5e1e782ad162e)) (q (w 0x1bbc6834c559932 0x1a6456986571282 0x1afc36186dd0db6 0x31541598b170b6a) (w 0x341e34786be9283 0x13f452a86ef1485 0x195c20d8d2b0d86 0x250435f86db15a6))))))))) (q (q (q (q (q (q (q (q (w 0x16d41ea81991a0e 0x2c5c1d88c550566 0x106c23583e29283 0x2c5c36d86990cae) (w 0x2c5e62a85b50566 0x250458b8e3918a9 0x2c5e3108c049283 0x28e262ac39d06dd)) (q (w 0xe743714a398c3e 0x3d0e2d48b169c73 0x21ae088810110d5 0x33b27a2c6fd0e35) (w 0x24e2676c8730dfa 0x40c4584f478dfa 0x40c4504f4990ca 0x992435c86b10c6))) (q (q (w 0xeac1e848a193a6 0x17ac21385c893a7 0x3d361628b1a9e97 0x23ba6b2cd650dd9) (w 0x16227a7c8a9036a 0x29d42904f518c42 0x3d4e2a3848b1566 0x3d5620a841f120d)) (q (w 0x3d5e2088419120d 0x20d448385771cb5 0x29ac7aa83e31952 0x122c2a385211566) (w 0x3d6e37a883e9eb3 0x350a7aec1110645 0x3d7e133826300aa 0x37527b0c14d18c9)))) (q (q (q (w 0xa2c1e34dd58432 0x3d9678183309ec7 0x8327b3c2cf0649 0x3da61ae835f00b2) (w 0x6827b5c4570c39 0x227b6c1df0606 0x227b7c1170236 0xac18884751d82)) (q (w 0x3dc6186832b065a 0x246e144808f1235 0x1b542a686791811 0x3dd60a68b0c9ee7) (w 0x258445281b511d1 0x17b47234f7784ce 0x3dee19e8b5e9ef3 0x254a7bec2a507a5))) (q (q (w 0x30527bfc399042e 0x17842f38ba10c4e 0x3e061748674982b 0x3e0e54385db0451) (w 0x387a1e9c2ab07a5 0x23c0c54f85839a 0x3e2629587a89f0f 0x2d627c5c34b1c49)) (q (w 0x11745fa4b59871a 0x3e3664d882297eb 0x3e3e14d82a10351 0x3e46297852b0f55) (w 0x3e361818f8d0d11 0x39827c4c52f1f11 0x2ab41f14f938cb2 0x99400981be9f2b))))) (q (q (q (q (w 0x7ec67c41bf84c6 0x3e5e00b81bc99f3 0x3e6619f83370e29 0x6a27cdc4310011) (w 0x1d5c0df4f9d8382 0x3ec0c441bf8e1e 0x3e861a48b7a9f3f 0x35b27d1c2231391)) (q (w 0x88413c4d6d83f6 0x16446ba83f89f4b 0x2c8433b4fa797ae 0x20042e34b2185d6) (w 0x3eae3898f909f53 0x3eb627584ef16f5 0x24bc4188bf11585 0x148a50ec92f143a))) (q (q (w 0x1c1a5f8c3771ada 0x16a435f4d6d82a2 0x17f63a685fc9f5f 0x22023a6c0fb1409) (w 0x91c6e14fb1829a 0x33443764fb39c5a 0x3ed614e81a899a3 0x194a7dbc7dd0add)) (q (w 0x20ec3694fb9888e 0x3eee1d681a89077 0xf5251fca3f10a5 0x22413d4fbd8326) (w 0x3f0631186f09f7f 0x344a7e1c19507a9 0x3a244e14fc59c42 0x6ac13a4fbd9f7a)))) (q (q (q (w 0x3f26299871a9f8f 0x1c1a7e5c6f508ce 0x101c3d04fcd821a 0x13c25180c70022) (w 0x15342a786d5087e 0x5ac0b4818b0312 0x1cec4de89891062 0x14cc1af878b0f0a)) (q (w 0x13e37b8389029a 0x6a2063c30913b5 0x10fe1d98169876a 0x18443738ba71731) (w 0x39262f58e488947 0x1076211841d0ca9 0x3c127e7c4670c75 0x845134fd188ba))) (q (q (w 0x289e187813f027a 0x19d26d4c7051b51 0xde44084fd38a1a 0x2c4a7ebc7051fab) (w 0x1c1441b4fd986ae 0x1a3624c868c9fb7 0x1b923abc7570e1d 0x307c3614fdd887e)) (q (w 0x183c7f0c5b51fbf 0x3f960a6835e9fc7 0x307a566c6791599 0x3c40bf4fe78a76) (w 0x3fae34786e49fd3 0x294a7f6c6fb1db9 0xa2c5f74fef9322 0x15cc20285a69fe3)))))) (q (q (q (q (q (w 0x114c1f14ff38ade 0x2c5a7fac653141a 0x277e2ae89df0c96 0x2c5e19f81ad063d) (w 0x3fde0a782cf161d 0x9a47fcc1870649 0x6cc0d68a209ff7 0xd740a883871ff6)) (q (w 0x1db46c18ff7161e 0x3fde376871d0ef6 0x1c3c6b6c14f1ad9 0x3ffe30e8c409ffb) (w 0x3fca7e6c1071f99 0x156e3f787fd0ab6 0x2962800c1b50649 0x1a343334a59840a))) (q (q (w 0x208c2ab868d8cc6 0x1c3c38a87532007 0x343e2ae8d0ea00b 0x3faa803c0cf08fd) (w 0x2b1452d50098a7e 0x19fc331500b8c42 0x40363f681a10aae 0x1c42807c27f04cd)) (q (w 0x684808c0930122 0x40560fe8262a027 0x1fb280bc0e905dd 0x400a80cc5592022) (w 0x10242d250038fde 0x8d411e863b0c72 0x406e30f86528b4b 0x12b47fa501d8c06)))) (q (q (q (w 0x407e52c88de9feb 0x37ae6f585630b19 0x2042810c95904c9 0x15746e250238e0a) (w 0x409e7c48cf4a04b 0x1792814c5b50351 0x9342f2502b842a 0x184c608502d8482)) (q (w 0x3902608c6530caa 0x30466088e4188d6 0xcc2563cac70315 0x1e4c07d89271a42) (w 0xd72817c3c71306 0xb8458d5031840a 0xad415781a8a067 0xd740688ca0a06b))) (q (q (w 0x9fc41b4ca186c2 0x1c145998c0aa06f 0x326c1658f689667 0x383469a47638ec6) (w 0x7346a4832b1cbe 0x24bc4188b329c1b 0x385c1868e189667 0x384672f8e109ed3)) (q (w 0x199a81cc53f0dcd 0x2e9c709503b8aaa 0x40fe5dd8b88a07b 0x22820c379106d) (w 0x107c63e5043822a 0x1b0263ec9c71a0e 0x30d434d85bb083e 0xb845d75045834a))))) (q (q (q (q (w 0x41260d58570a08f 0x18025cecb9d0c01 0x3ec4458504b8872 0x413614588369f63) (w 0x413e14587052081 0x3982828c28b1fb5 0x140436150538356 0x1ffc2e550558b5e)) (q (w 0x41662aa905795fa 0x1c5482dc7fd1fe5 0x2a0e541863ca0bb 0x33d282fc08f12c1) (w 0x5b42905061a022 0x41960e08e60a0c7 0xcc2833c69b1cc1 0x173c5f6506981f6))) (q (q (w 0x1e1c1b0506b8d32 0xee23c3c20512c2 0x289c194506d81e6 0x193a513c309034a) (w 0x8fc0394c7f98fe 0x3f407f844500a2 0x2b840b583610dae 0x251439e871d1376)) (q (w 0x5341c487e90fc2 0x222433d888c80a3 0xa5c19e88a680e7 0x1fa43ce8997078a) (w 0xcf443c416b8a9a 0x5ac74a8dc2847f 0x84410f8379073e 0x20b416d416b84f2)))) (q (q (q (w 0x5ac5c98968888b 0x1fa43bd827b0356 0xdc20b5c8bf0a9a 0x1b3435b473d9faa) (w 0x1e4c416c827078a 0x1cf416289691336 0x22fc13d81ab067a 0x236444f816b11b6)) (q (w 0xa5c41b416b82b6 0x399c6e188fd0e7b 0x8441bc839f0352 0x1bb25c9c279043e) (w 0xb147eac3250ef6 0x31341b8506f8356 0x232c0888b9320de 0x9ec0b584e5136e))) (q (q (w 0x5ae0ce8a9f0976 0x25145c9cc9f113d 0x164c41750718fd2 0x227c32a833d193e) (w 0x154422d8a5d117e 0x23640448a9f20e2 0x41c627288d8905f 0x28da417c16b105e)) (q (w 0x243464f4a378512 0x28dc45f50738f26 0x2a7c44f8d9120e6 0x20be417889311b2) (w 0x23458e8b9b1b2d 0x14bc23187ab0116 0x1adc2a685510942 0x24343e8891d1312))))))) (q (q (q (q (q (q (w 0x1e4c3cb879b20e6 0x154251bc33d0792 0x28dc45f4b9b925a 0x236446d827f113e) (w 0x2a7c4178a37a0e2 0x7ec0d58260905f 0x51c07d83730662 0xf1c0c5818d06f2)) (q (w 0x41ce3ce876d128a 0x3bc483ac21d0011 0x282c70881c10396 0x41cc376507782b6) (w 0x41de83b88930512 0x9ec13c81cb20e9 0x41dc0448d911126 0x384283bc8bf1416))) (q (q (w 0x2a7c83b50798396 0x2fae10e8beaa0ef 0xa8c10e8f130351 0x2a8c46a8009053a) (w 0x22789c73f1416 0x1cfc5058beb97d6 0x3ec499827ca0f7 0x240f6823b043a)) (q (w 0x41ec1cf82490352 0x282c78987e9128a 0x90477849338e7e 0x1d3419842b98572) (w 0x23c0ad82b903da 0x2a7c83b89331126 0x24ce0ab8ef08573 0x67441790710571)))) (q (q (q (w 0xf14366854c905f 0x1e4c3ef86cd8d6e 0x3c4e3a1890d123a 0x26243c988270d99) (w 0x3d72366c7791336 0xb6a74ccc9f1d32 0x1dc4663899f0d0e 0x3441b8800106f2)) (q (w 0x51c0298013058a 0x327c58e8f5d0642 0xcf478986cd0222 0x217c54f83531096) (w 0x214216dc4e5109e 0xb6c42e482f905e 0x267e0ad8ef085b7 0xe8c77882450305))) (q (q (w 0x41de838854c998f 0xf1283dcaff10f1 0x1e4c58e854d02ce 0x1de44cd89bd1312) (w 0x139419e907aa0fb 0xb148208370a0ff 0x3a64088827f0642 0x13943668f1320f6)) (q (w 0x3c4c24f88791716 0x3a662728a9f20fe 0xdc41bb82430779 0x3a6674c88daa083) (w 0x281283dcaff1209 0x41bc13d907f8112 0x41be0d282a12082 0x2469a80db0281))))) (q (q (q (q (w 0x376404c8097015e 0x2be0c890410352 0x20bc0c88e9911b1 0x21f42728afea103) (w 0x54a841c8cd1196 0x344399c70d0e66 0x6340c481b30122 0x127c842cf5d0642)) (q (w 0xcf40888f130d9a 0x236c24fc4e5113e 0x224c46c908786a6 0x64454f90832102) (w 0xa6c78b5081905e 0x25c13e82790382 0xdda78bc009043a 0x282c78b5089a0ea))) (q (q (w 0x25641344f178e7e 0x1c4467a4959831a 0x423657f887ea117 0xdca847c4e5153e) (w 0x424e1289091848e 0x27da847d08f11b5 0x20c4142828119e2 0x24bc48a88110f26)) (q (w 0x224c18b8a9f0252 0x222c1c985331e2e 0x420c0c8908f120a 0x3c5e54f908119e3) (w 0x229a417c82f0322 0x1f3a840c1a90b6a 0x34c24081530e6e 0x212c14b90808e6f)))) (q (q (q (w 0x42567c481a0a103 0x420611c9081066a 0x1f7c3a089bb1ee5 0x26f44104f73921a) (w 0x327c0538850a12f 0x1f7c1e38551113e 0x4202053c92f0f26 0x20c41e386d303c6)) (q (w 0x1b0c33c892f0f26 0x29c26f84e30d82 0x29e40890971666 0x6ac12e827b1125) (w 0x1112840c27f0112 0xe8c053444581a2 0x425e1b88379073e 0x149284cc5b50ca9))) (q (q (w 0x113427f909b8926 0xc3417181830d82 0xe7c84ec0f305ca 0x87c469509f834e) (w 0x327a850cd911126 0x42047fd50a3a042 0x1db40888b71140a 0xa2442586ed0ef6)) (q (w 0x7ec1088893106e 0xb1405383a306e6 0x12ec84f8191212e 0x2a7c4178191212e) (w 0x427e2268524814f 0x60a852c1111409 0x336c09c866d213e 0x224c73386bf0d86)))))) (q (q (q (q (q (w 0x64485280891b22 0x137c68d466d8352 0x20bc54f866c9a37 0x64441784bb213a) (w 0x3644502466d86f2 0x84484fc893213b 0x64484b81110cda 0xde41b98a9f105e)) (q (w 0x87c73440a7814e 0xa5c50988a71126 0x24bc3c983c904fe 0x76c3a78781069e) (w 0x1bb2336c6a90252 0x227a509c2891a52 0x10f436840a7814e 0x13847c887ab0a9e))) (q (q (w 0xa4c1e44d2989c6 0x29e0ad80a6a12f 0x23fa694cb591a51 0x29c46d50a788ce) (w 0x7c46638ed0814f 0x1afc09a81390662 0x331c0d441398d82 0x1840c14cc79602)) (q (w 0x36444c150a986e6 0x3ec13b88931122 0x7c40fa85b50662 0xde41d183651da2) (w 0x1b0c66380092152 0x4e47878cdb01ea 0x282c0c882e905ba 0x4d44e086c28273)))) (q (q (q (w 0xcb4195839f0746 0x2a7c0ad813906e2 0x260a053c0a7105e 0x18342f24139811e) (w 0x260e19a8cf4873f 0x2cca663c39310fd 0x16d463f50a98726 0x42b601f8140a157)) (q (w 0x21fa857c3350e1d 0x34bc1bb50a9a152 0x131a697c21f06e6 0x14cc43f48419082) (w 0x29c54f90a92163 0x14cc59940a7905e 0x42ce43c882f8726 0x1b0a85acc1f0d81))) (q (q (w 0x38b285bc3e30b72 0x236a85cc2510492 0x4d436040a7814e 0xdc419683112177) (w 0x16413450bda082 0x42c459950bf8356 0xabe1578c10a183 0x22fa861c15f0011)) (q (w 0xa2409c40a7814e 0x4316088889e8273 0x43266c890c7940a 0xf2c13c50cb9126) (w 0xde476d50cd86e6 0x19e418686d50352 0x2b0c41884df0d82 0x34c26350cf925e))))) (q (q (q (q (w 0x1df426f870721a3 0xbd418683510d82 0x77c009827b1386 0xc8404480530356) (w 0x44464f8b1d064a 0x434e35482c5077e 0x21e44558533219d 0x26f43ea877b21a6)) (q (w 0x432c76989570dda 0x433e0cb81930252 0x433c869c6f711b5 0x1f7c2999076a19f) (w 0x4356486887f11b6 0x435e6c8889f193e 0x436643f853311b5 0x437649b90dba0ee))) (q (q (w 0x433e8678e4b0326 0xdc468a8e671849 0x327c58e8089028e 0x432c86c8749113e) (w 0x309686781970326 0x3092855c2b32155 0x108c0244c25a1a6 0x433e72590dca197)) (q (w 0x2142612c193184a 0x433444950df94ba 0x2246c890a1028e 0x3b42850cc9f163a) (w 0x1b0c866cd6b0b6a 0x31dc1208a94a1c3 0x11d623a81a8a1c7 0x153486f84df21c1)))) (q (q (q (w 0x7c419850e18a9e 0x19e436086bf026a 0x2c0479783790daa 0x439650590e31da2) (w 0x3644873c9c31125 0x51c1b3818b079e 0x1f844a289bb21ca 0xb740cb90e10fd2)) (q (w 0x236c0c990b10dee 0x7c423a80088fc3 0x4d408c86c30d82 0x1f84196832b1396) (w 0x11d60538c251416 0x36440a390891125 0x1fa44a2818d0312 0x1f8619680fb21b6))) (q (q (w 0x29c0c98475219d 0x11d6233871a814f 0x119c844c4e511f9 0x284a858c54f0a9a) (w 0x8444498a13811e 0x7ec50950e183f6 0x365c06987329427 0x251444f8b1d21cb)) (q (w 0x15343ef87d10fd2 0x22c73386c309be 0x19b2874c089011a 0x2ccc8528391071a) (w 0x6a4509889321d2 0x19b6870835305ca 0x308c36084b31841 0x21440b185290cda)))))))) (q (q (q (q (q (q (q (w 0xdcc54f88bf11b6 0x29c0ce817502de 0x284e0478a048cdb 0x5aa599d081193d) (w 0x5ae54f8089146e 0x368451bc33d11b1 0x30820b5c16b1843 0x22fc0b58893011e)) (q (w 0x5ac4db8ac282d7 0xb1454f85290976 0x1dd20b5c66d014e 0x241408884e5067a) (w 0xb6a3bac8cd1156 0x22fa0b5c66d02d6 0x227216dc1912152 0x14a416d466da166))) (q (q (w 0x236c053816b153e 0x50481b8e0e85b7 0xb8c61d80090072 0x137c05782e50616) (w 0x222c837839320f6 0x64484185111d32 0xb1416d877502d6 0x4440538529153e)) (q (w 0x224c24f88d8815f 0x6448418353015e 0xb1416d877502d6 0x2be0538529153e) (w 0xd4c24f8e991125 0x22a224fca9f2106 0xb6c3ba849f015e 0x29c294816b0322)))) (q (q (q (w 0xdc2057c2c5153e 0x22fa0b5c17502de 0x22422a827f132e 0x15343f48945193e) (w 0x151446d866d0a52 0x1b0426f84ad0276 0x2a741bc819d153e 0x144482081a706e2)) (q (w 0xb6e05380af02d6 0x224a24fc49f11b1 0x127c4828e99210e 0x5ac54f82db2106) (w 0x3c3a057c0a7015e 0x14a460542db8966 0x29c05782db153e 0x19b639f8bea893f))) (q (q (w 0xa2483987e920ed 0x1dd6272885d011e 0x64405782b910a1 0x13943ba88ca8573) (w 0x224c54f85290572 0x2bc0ba81910cda 0x2bc173849f014e 0xae478b819c8573)) (q (w 0x42f467842b9893e 0xae40b5819d0a22 0x2be0578a9f014e 0x43341988f291661) (w 0x1b0435f81350a02 0x144487182db219e 0x2bc61280a70326 0x27346b886c082d7))))) (q (q (q (q (w 0xae472587e08573 0xcac1b881350232 0x282c871816b065a 0x64c0cb8c250a22) (w 0x1412053c0a7015e 0x1b0435f84ad083e 0x5ae14d8278815f 0x2b2c43142b98422)) (q (w 0x29a4433449f9462 0x8646cf466d9462 0xa840e0827a8eeb 0x60c30480848fc3) (w 0x91c00380f10452 0x218e7f586e705e2 0xbc44fc80e10281 0xfc36089c70d32))) (q (q (w 0x29a666581a91996 0x26ba54ecee50f55 0x7b46024a9f836a 0x1adc525854c9597) (w 0x1e5c3cd891d1312 0xd141c781a097d7 0xa2c4aa83c70692 0x308614490729817)) (q (w 0x1d4460587c108d1 0x19e435984090f52 0x14a429685310dca 0x2b0c49c879d123a) (w 0x28123a8c6ed107a 0x1f063778f7b2102 0x1e744a28b330791 0xe947664b338dde)))) (q (q (q (w 0x30e443183709817 0x38a429f83a702b6 0xde47f54863833a 0x20543ce89b5078e) (w 0x271c2c985010c72 0x205634785eb0d7e 0x91c631851106e5 0xa2c40a4c23874a)) (q (w 0x365c4d48c9e902b 0x2fc0448815114e 0x1864338845708ee 0x16c42da81f50abe) (w 0x137c09d86bf0c92 0xb946118a690352 0x30f222bc1910d1e 0x345a4d4c1a7048e))) (q (q (w 0x1a6c17880070452 0x14924d4c9a91bfa 0x1864178844b01d2 0xe941d083670dbe) (w 0x307c53449a99352 0x26a43078611184b 0x29c449819108ae 0x182461244578dde)) (q (w 0x29c0c884570c16 0x14ec61244578dde 0x26a66fa8b2d074a 0x9140208e37017d) (w 0xdcc29489b50482 0x7e2612c3a50dce 0x35341bc81d9206e 0x1bbc2b182291a2e)))))) (q (q (q (q (q (w 0x1aec2158007000a 0x307c4da86e10a4a 0x140409d8aa10352 0x3a40518c2514d2) (w 0xbc4002800702ba 0x64422b8e331352 0x1bbc05384bb10c6 0x7663f3836e8277)) (q (w 0x1e645078a8f1b4d 0x42d222bc28b078e 0x1b6c22b88d50c1e 0x17ac44981d906f2) (w 0x7d405f44579816 0x1b0c4d680250c92 0x3e460f803f215a 0x30e437281a90d32))) (q (q (w 0x2744288815d1d7a 0x182460584bb06e2 0x192436d90b48c93 0x218c0c884570c12) (w 0x115e09d86ef014e 0x1926373851106e1 0x1f9e3478fd31659 0x1bbc2da82b50c9d)) (q (w 0x413446a81a91353 0x19241bc83a5135b 0x218c09d84571c66 0x22fc37780a71126) (w 0x115e1d290908277 0x14a40fd88a10a9d 0x40f2450c6e706e6 0xe9422b83730482)))) (q (q (q (w 0xe947644a698dde 0x26a67f189a8951f 0x29a65348511151d 0x6a461c8fe71995) (w 0x231c605c9a914d2 0x218c612c7050e02 0x4ee37780a70276 0x218e42e833d1095)) (q (w 0x149403785d70451 0xdc4373879108ae 0x14fc1d3815b0dca 0x1f0419144579c52) (w 0x44419e84e520fa 0x30f644f88d910fe 0x24d4525ca4b1585 0x22fc22b8c3c99e3))) (q (q (w 0x1bbc053813b13c6 0x1bc2eb8a7a8277 0x1b9c52a852514f7 0xe9c0ad86e51fd6) (w 0x18e2707ce290a7e 0x17ac36185931286 0x240af85249d33 0x112c16e81a9038e)) (q (w 0xcc44da84930c2a 0x140427f8c1f065a 0xa2c40a8e99026a 0x76274cca0b0976) (w 0x26a453486031da2 0x29a64498e9911aa 0xcc274cca550a49 0x1b0435f81351382))))) (q (q (q (q (w 0x29a41d283a10db6 0x46410b8d349383 0x1042dc81411da2 0x3e460f83e30d86) (w 0x144429d84b306e6 0x383c37386e30c92 0x29a671984bb1416 0x26b2766c4310bc9)) (q (w 0x1bbc76649ad9c66 0xde41d289ac9e2f 0x26b644989c114d2 0x22fa4e0c1191ec9) (w 0x282c707819d135a 0x1bbc05384bb0276 0x12ec707819d184a 0x4ec50586ef014e))) (q (q (w 0x29a67818008935b 0x1d42612c0fb16e1 0x224c46c887f09ca 0x223a8c0a508ae) (w 0x57c1b38f65960e 0x154423b87e29fa7 0x2fc2af845b1572 0x724111806100ce)) (q (w 0x6a400484e503da 0xddc07d813311b2 0xba45fe8eff065a 0x14b47db47e39416) (w 0x1fc414083450876 0x20dc4088f471586 0x235c4698555107a 0x15844688ae91fc7)))) (q (q (q (w 0x1bbc1988f290356 0x23448408fe29fcf 0x158c7968837140a 0x20942634f2d8dde) (w 0x2f4c46a84770516 0x3cb478b86df0c06 0x2c040048fe701f6 0x236443f81a909ca)) (q (w 0xe941bc8a0b0976 0x29c1b288258742 0x88c7964fe38dde 0x21fc0d4800909ca) (w 0x3ec796c4bb11b2 0x3f8c1968b0706ee 0xe941d08fd30fc6 0x115c449875106f2))) (q (q (w 0x22fc50586ef014e 0x26b422b819d13c6 0x4ee09d86ef014e 0x3e23f1c4e519e1) (w 0x17a206cc0d9096e 0x12dc4fc49ad8cd6 0x3f4e383880493c7 0x4ec7f1c547119d)) (q (w 0xf2438f87928277 0x14c429687aa8e3f 0x14c631e88d48a5b 0x4322691cd230661) (w 0x3f9e44988cf0e0a 0x40f64f990c111b5 0x444826cd9916e1 0x1c140c8906f913e))))))) (q (q (q (q (q (q (w 0x22fc09d88cf1fce 0x1bb407d8d229fcf 0x4ec4574d23940a 0xe3c0ef89f6a0e7) (w 0xf1c1e482670716 0x1ca24fbc76b0f36 0x332c2d985b502d2 0x236a0b4c6c30d82)) (q (w 0x1ca66c8902f0702 0x1ca483dc28910a1 0x1ca40c8903c8e53 0x364469147299126) (w 0x16d435d8fdca07b 0x22440b48501081a 0x67429f903d04fe 0x41cc39488930dde))) (q (q (w 0x269419641699fce 0x1e1457080fb081b 0xdfc1e38793121a 0x3342394c87f1b32) (w 0x96c43f8d9906fe 0x22466cc87468f0b 0x644394c7290f0a 0x3f9c09d889302d2)) (q (w 0xed47644169a0e6 0x26960e48e608f0b 0x3342764c4011765 0x24b42a64fdd840a) (w 0x1c54198852d01f6 0xe2c1c783490356 0x24b61e383c904ce 0x3f9c839d07b2079)))) (q (q (q (w 0xdfc43f4fe79126 0x41f65f788daa0f7 0x222a83dd07b106d 0x27cc1bf83c10fc6) (w 0x366466847e386f2 0x62a843c25b2107 0x407446950919b32 0x421c44850a591aa)) (q (w 0x3f9c0c8907b0fc6 0x4ec4678893115e 0x3204361413b82d2 0xcb41958b07026a) (w 0x22fc382813a82d3 0x1f8e7748e608277 0x179480e8ba71a55 0xcc2448c6ef0c06))) (q (q (w 0x96c1b04ee98356 0x3f9e3cd878b078e 0x4ea83dc2c51d89 0x1c14817413b8a8e) (w 0xdca817c08f0512 0x1d141bc89990602 0x227c0888c9f0272 0x21441448d910e0a)) (q (w 0xa243828d228603 0x21440ad83011126 0xc0644988cf1b22 0x14b43d484e10a99) (w 0x1c540d0845f08c6 0xe2c1c78339015a 0x243409c891b0fbe 0x227c64f82890222))))) (q (q (q (q (w 0x233c6c8885110fe 0x2b618088930e0a 0x1c8c23181e9006d 0x43c38580ab0152) (w 0x1c7c0a481650296 0x26f41bc818b031a 0x1aa44fb902f0e56 0xa2446783170252)) (q (w 0x24b201bc8930e0a 0x1d1448689990f26 0x2d4c231852d190a 0xdc46c907709ca) (w 0x21fc1448c210fd2 0x2b44678d9110a2 0xde38288930602 0x2dc46b283791299))) (q (q (w 0x3fea054c705106e 0x1dec39980d104b6 0x1bb45b880a90eda 0x24404983530e0a) (w 0x137c2a48a828157 0x2dc43e990e4815b 0xb940ec414b907a 0x2a44c18f5c82cb)) (q (w 0x1c14376877b0222 0xcd41c7870e8153 0x420459981ad106e 0x52480887070152) (w 0x1c1437786ed16e2 0x2a608880910126 0xfbc3448c0f0e21 0xe443d988230342)))) (q (q (q (w 0x1f0466941e996b2 0x34a2180c7050dda 0x42040da83c703d2 0x26ec3ef84e309c2) (w 0x52c055879d0fa6 0x1bb441e8afd125e 0x4441a987050dde 0xce419a80910126)) (q (w 0x52e46d81630d52 0x1c143768b330155 0x28140b1814b0222 0x2ae46781110e0a) (w 0xe9c29f8fe91c1d 0x236a055c15b0156 0x52e43f8705105e 0x227c05580a910fd))) (q (q (w 0x2814467813b1126 0x227c46781110e0a 0x3c4c36690848153 0xcf40b1845711b6) (w 0x2a446c8c3d09ca 0x224c467889f0222 0x2ea054c3530e0a 0xdca055c03f03da)) (q (w 0xe2e1d281e9842e 0x602366ced11635 0x12c44fc471f8102 0x4645838143027a) (w 0x3b4479e47238072 0x90405d472b8352 0x3a744e08ef10102 0x2aa3e0c0391602)))))) (q (q (q (q (q (w 0xddc1d181a900ce 0x31241748bfd06e2 0x85c0d440ab80ea 0x312417cc491de2) (w 0x7d449c891b88b6 0x24b636086bf09be 0x336c35284b70289 0x2ac417803f125a)) (q (w 0x1c143e0800900ea 0x2ae505815b1892 0x6040628379206d 0x2b0c49c852908b6) (w 0x2403a882f007e 0x2ac46c84e50f82 0x56c46787051416 0xdc41738e0e8157))) (q (q (w 0x56c05583a708ae 0x1f060ae80088157 0xaec05d482f82be 0x3c0458d8faf026e) (w 0x18403381a50d82 0x69c16e8f7106ee 0xba440a87e68577 0x10b474c47e78e0a)) (q (w 0x7d44da846f0d7e 0x205605e80bb0836 0x24b638280891a45 0x1e460f8b8501ad) (w 0xfc3f3892d102a 0xe2c46a81a90516 0x20bc15d814b1816 0x2ac3918a0b0012)))) (q (q (q (w 0x4ec44980370152 0xddc0f68a1680f3 0x3cb206bc2e917fa 0x35c412836512ba) (w 0xde41d081a9007e 0x236484787510716 0x1c14505800900f2 0x233c0558723105e)) (q (w 0x4ec44980370152 0x1e61d181e8806f 0x194a054cb591f21 0x1b02055cba71a56) (w 0x1ce460f80410d3a 0x2440a78d8481af 0x204414082850126 0x2fbc1c08a0516e2))) (q (q (w 0x22bc44f88db0222 0xdc46787051126 0x35c2a186e48297 0x6a20f4c69b0766) (w 0x1c8e1f182bb8b72 0x1ce636186c10d32 0xed438f4751983e 0x60404187508e3f)) (q (w 0x23541458fdb06f2 0x313438f81a91352 0x14fc86481e90222 0x224c09d814b113e) (w 0x307a0a5c8cf0e0a 0x94126814308b2 0x31601c80bd018a 0x307c38fcc0d07c5))))) (q (q (q (q (w 0x604836817c8ea3 0x205660f81448fcf 0x6a40be803f0106 0x12cc0bf482581e2) (w 0x1b0415d83e301ea 0x35c60f83b90d86 0x224c81788508577 0x12ce46d88af0702)) (q (w 0x116c496c4df1271 0x46401c80c50286 0x554288851d0012 0x2352062c08102b2) (w 0x253645788931fe2 0x257629c80f502f9 0x25323a8c7511299 0x14f40c082491822))) (q (q (w 0x204062895d0ea2 0x22062c7050dde 0x5640aa87519602 0x35e06b82bb0352) (w 0xe40d480f30279 0x55400481191602 0x14f404187e702b2 0x236c25980c501ae)) (q (w 0x3160a580370276 0x108c58d83270285 0x1b0434c83e320aa 0x1b9a06bcc1f0d86) (w 0xaee1da85430c2a 0x12ce60f8ccb0e71 0x1b0c4e381f11cc1 0x341a3f3c1a90e73)))) (q (q (q (w 0xcb419882f303e2 0x2403e817d0262 0x150c3f381a91602 0xecc0bf407d904a) (w 0x4024730413181e6 0x68c1da82bb01ae 0x1c1483940d7834e 0x2c044c7807c82fb)) (q (w 0x12cc0be81e90352 0x4ec062853f01ae 0x1f60a580371126 0x41ba062c1ef0661) (w 0x1f401b88cf0e0a 0x35c39488ae81af 0xdc382889300fa 0x236419e830080fb))) (q (q (w 0x35e467889f0222 0x4ee3828beb0791 0x42419890bf0e21 0x62c0c680fb021e) (w 0x2dc20a5c76d128a 0x24c8088d6d0212 0x1c3c0d08d230e0a 0xdf41bd813b0692)) (q (w 0x20dc272870506f2 0x4ee449870520fa 0xe041e08cf111b5 0x2eca0bec70506f2) (w 0x3e2436984010cf6 0x194c67a85eb0f6e 0x20c422d852b068a 0x24e450e88110faa)))))))))) (q (q (q (q (q (q (w 0x1c143778821125e 0x40420f4c27f09ca 0x29640a58cd101a2 0xd148528cf5040a) (w 0x1bb449c881108b6 0xa2c13f84e50e0a 0x23540be81e911b6 0x236409d828b09ca)) (q (w 0x233c03e80d7115e 0xde2a38893006e 0x1f637f828b1ef5 0x9a206bc9d11ec9) (w 0x1db41028a591992 0x19bc292413b8dda 0xcac69a84310bd2 0x1b020a5c6ef0662))) (q (q (w 0xb44586417d9e1e 0xc0660e8c1683d3 0x3e9a259c03f0279 0x35a46dc45438dde) (w 0x234c2f688d48e53 0x8fe11f888a8fcf 0x4fa412ca37113d 0x3aa24a6c4ff01ea)) (q (w 0x257637785e30486 0x260e33890170ce5 0xc024d4c6931f5d 0x50a180c5a90dde) (w 0x9442f140c5818a 0x27de5c290b69383 0xd4201bc037117d 0xb14192477f8efe)))) (q (q (q (w 0x28de34986be942f 0x149250bca1706dd 0x13f460b4a8388ee 0x11e43d043018602) (w 0x2d4e33586be9667 0x25745d9c50f0dcd 0x6a25f5c6ef0bc2 0x325c1e84c0b8482)) (q (w 0x1b0c86f892c981f 0x4242496c1f50562 0x25140c981971b22 0x6d474b4c118dda) (w 0x36447bb88ae9843 0xebc13f8c0f0562 0x1bb43b683d107aa 0x33268648fe2987b))) (q (q (w 0x30f661e8cf1832e 0x30fc18685110dc9 0x9940fd8bdb18aa 0xf4413f81971b22) (w 0x1db461e839d1c56 0x30f644980370dda 0x34a6380894111a9 0x34a46b4c6fd11b1)) (q (w 0x30f661e8d29806e 0x233a6c2c3af18e5 0xb442a383250222 0x2b6c4414e0f916a) (w 0xb4452c83790712 0x228c47488ed11e2 0x1c5c7074e999166 0x3fe45874e0f907a))))) (q (q (q (q (w 0x1c5c10282d104d2 0x22bc376876d107a 0x235c44f81b51c1e 0xc340ec4e0f9d32) (w 0x13fc66d8c4b034e 0x234a27fc6c30d7e 0x20f43f881b51d2e 0x164c46b88d1113e)) (q (w 0x233a625c89309fe 0x2c0c2a38e99a1ba 0xdc61e8e0f1896 0xe640d44c4b9126) (w 0x30f48698c4a9c1f 0x9fc6c88960987b 0xde41e883cf032e 0x62a625c2d114b2))) (q (q (w 0x312c44f4f01829a 0x234c376876d115e 0x3a02625c0371126 0x3a2456d83d50492) (w 0x33641324e818326 0x3c4e1ce8bdb03f6 0x3c4c796c1470315 0x3644376876d128a)) (q (w 0x224c01b8cad032e 0x3cdc0d44f139896 0x13941cb839911b2 0x14cc0538ac307a2) (w 0x151c46d887f119e 0x3c4c01b8b030dde 0x312e46b8c3d1896 0x23e4479894111ed)))) (q (q (q (w 0x34a66948c4a9e27 0x1c04725830111fd 0x30f42b18d290dee 0x6942dd43019896) (w 0x1a3c68385011306 0x303a61ec941138e 0xf441ea83af0566 0x151c83788ce981f)) (q (w 0x30f46b480371612 0x30f618080370abe 0x3322625cd91135d 0x33c464c83d50562) (w 0x33c41e88893006e 0x1622694c0371126 0xf427b2c1f503da 0xeac6fe4f719932))) (q (q (w 0x3faa7d3c1a71eef 0x16c460f8c990a76 0x1bf446c8d07138e 0xc0401b8c3d1a52) (w 0xab40b28e7c987b 0x99a0b2c39d1c56 0x9fc376876d0886 0x65c4498d911c56)) (q (w 0x34a601b8c3d195a 0x438c126851116c9 0x37d46118dfc9fd3 0x19ac7b24c238d1e) (w 0x1bbc0ec8dfd057a 0xe747158d291fd2 0x30f4656819702ca 0x62a694c0370602)))))) (q (q (q (q (w 0x308c5034f65928a 0x30f41ce8d2902ca 0x19ca0b2c301006e 0x332444946738622) (w 0x308e01b83d5056e 0x2414445814d1421 0x423446d4a119176 0x332636084df187b)) (q (w 0x224c01b8cf11845 0x6a2611c16521a6 0x3a24124892d925a 0xdc61183d107aa) (w 0x2dc05884589a53 0x4f407d88408163 0x307c28c850d0162 0x19d446784df08ee))) (q (q (w 0xc3c5be89bf0d82 0xeec0d286930612 0x92430b83011a52 0x308c01b83d107aa) (w 0x1bdc47f40b182ca 0x12bc0a240b78e02 0x234a187c6a7096e 0x4f2694c8af12c2)) (q (w 0x227f4c14518b6 0x116403883e307ea 0x5dc73b86750a32 0x3d4078817102f2) (w 0x260c2af858f1fd2 0xc3c1e88e890dde 0x7d40f68473013e 0x185c7dd82b103e6)))) (q (q (q (w 0x3a241e883ad044e 0x420a187c03707aa 0x224c46988af040a 0xc3c1e88379016e) (w 0x2dc0588301006e 0x23ca058c1651846 0x34a2180c8b7040a 0x2c2187c6ed0eda)) (q (w 0x437c49c40b18a8e 0x364405b90c687eb 0x2c40cb8547119e 0x59444980371846) (w 0x3fa60538fe28163 0xf546fd80b71259 0x233a496c3d10732 0x2c0c0d482b121ae))) (w 0x24b41ea8dfb016e 0x224c0b280b11846 0x496c547006e 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(27,122608432824473),(33,954875282531164297),(39,68723436568605),(40,874024357973806524243017670672),(57,9298248970029465772060),(60,842268248611438731),(62,544997681681326127),(79,11678122127),(80,1657386792527913033),(83,76171108290306255799656535),(84,4612104892779514535976),(85,8892402629995314675856),(86,111230362459617472381919280),(87,1121530462466654360),(88,8634080631479770398873),(91,16913399937),(98,7969817691493806317718),(99,1085473625216540847),(107,846779546565230738),(108,1103480875222524053),(117,63475173277808086433841299),(118,8458230324886134136814740573495322),(130,38690090808156164995727385),(152,76472675473257231524511897),(156,4722659249833927426065),(157,55313079095770303825305614),(165,4929207432911551876908594781962374),(178,9335106466217599549593),(180,75264524425910794151272601),(181,8781438404139701903502),(188,121508719665298),(190,76171514087164425658622131),(208,222104838832168),(215,31131758528153741401669642),(221,16322417233370934451429382),(223,6125540256393235927987932551790632),(236,8633923006042299809964),(240,891425031574052344718489616454),(244,4722884429816101527578),(283,47189460052425859839010432891090083866),(285,100617059377302),(287,9150404801458388541468),(343,9187564047073665196177),(348,8781492448434943303822),(349,139101979648157),(351,1080969475564880016),(352,8634112159971199967296),(364,34456378341592113233592338),(365,9298262516566905512115),(367,100617462005907),(382,921139219441970303187357958226),(384,8855491099955487432747),(391,8633913966398726856718),(394,1139545409590984885),(417,11806492703664504217625),(453,1139513521673027723),(463,8781708637711677890730),(481,11806479192865622130736),(489,869298093786661009),(493,220457719136328),(506,131951060058200),(518,11585379519488806314010),(519,127243279833567804797796360),(521,1117012018828206232),(525,16711819465),(526,1085498365570318473),(539,1630361895557636173),(543,139100905865373),(545,126456051392551),(546,34456525915544701768908806),(550,111611974123661),(554,8154384215269987958920),(555,1139547057717362845),(569,16107839632),(570,70376328232977),(591,1116992773347090489),(593,76473450493228900523810973),(601,6235720156976914792593),(604,9335146994218279608473),(635,1441220608355999797),(639,623997044361380770759411351705),(643,136354006220952),(644,62476312257366017395436919340032163912),(662,224306613780509),(664,13577884572536523063344),(673,8523413698179507732623),(685,8276109519629990815796426610901030),(722,7464818089662154145019176805572648),(725,9298244509318174605513),(734,5111781311226268831380321414504648),(766,33853944816841031007174696),(767,61147003124512628533347499552801423432),(794,4722911480552870125624),(804,9335115473417257050290),(808,8892402627796626964589),(814,93696068076206599713513494),(822,1116998270905163831),(825,1094498966950027442),(837,106115020095645),(838,921139219441970303187357696050),(846,1121531011081502901),(848,9150688575525389566132),(860,4722875446808048697361),(870,8486344547653704319144),(885,626471413208890030131974209708),(886,3539072),(899,213856219643910),(900,14020628948305098670140),(901,216055242899462),(902,218254266155014),(903,213308745809960),(904,222652312666118),(905,224851335921670),(906,224853617901608),(907,3449143),(908,37783101309046965024546833),(909,8590688336),(910,3547451),(911,1121528812863652044),(913,9187528003982458257580),(914,7674638246272312606736),(916,9335169527061367193779),(917,9334894775044209442970),(919,3449113),(920,3514649),(921,2139948428184489377798),(923,34457485285851971472023562),(924,76473745542053789032677545),(925,3514653),(926,576522879072960529),(927,100617059246215),(931,8590147598),(932,2351232),(933,216057524879400),(934,10134487054),(935,220455571390504),(936,824251650810200202),(937,3187043),(938,8228094636420488282251),(939,162181455118376),(942,3186987),(945,556754126814246795081845493647221792817196),(946,76473524293741835720483018),(948,2482304),(950,3547439),(951,3186995),(954,1085496717980688557),(955,576511335207223318),(957,3547447),(959,36270136028414079079350296),(962,1139543211641249949),(963,32340979549718945017839630),(964,1418697662014439474),(966,13208332681418425950255),(967,3350845),(968,136355885244595),(974,3547457),(975,3187015),(976,3099395317538511470598),(977,3219787),(978,218258695880776),(979,3252563),(980,222656742391880),(981,224306009833544),(982,3285323),(984,3318087),(986,3285329),(987,3318099),(989,37783396497502685851615297),(992,102814740201606),(993,11806492703664504242205),(995,3187027),(996,8892402621749313249456),(998,63145794036037720617211347521329856569),(1000,3383639),(1001,3449175),(1002,3514711),(1004,4575211411229903487004),(1006,36573880323514957748928556),(1008,8781474434036165386382),(1009,8929246551057699864745),(1010,13023964328121953026096),(1011,131957099831405),(1013,73450877460088965743984778),(1016,3449191),(1017,3481959),(1023,3416427),(1024,3481963),(1029,1053958323832209555),(1031,792358097817877920941605396536),(1032,70373106745400),(1034,9187397371002539376776),(1035,3416435),(1036,3449203),(1037,1670892643272114214),(1040,3506241),(1042,136351656190009),(1044,4722911482202406191160),(1045,576522881958805552),(1046,8357145077019869316715452056477752),(1047,12550627462),(1049,576529479028670524),(1050,133605831188693),(1051,70373106745392),(1052,252231819058167830),(1053,576529479565672508),(1054,3440768),(1055,3473536),(1056,576509136654188566),(1057,9298276039463032750258),(1073,9150404794861318774800),(1077,117659959230487),(1095,819750799357165583),(1096,76473450479737343095160976),(1098,1117010367009726510),(1100,1071985917487980717),(1104,42041622480886404010346596547189661710),(1155,133605160050886),(1156,14832836817),(1157,1360113478899417105),(1158,3383583),(1159,2629919),(1160,1117019161626460249),(1161,8486186887577791701081),(1162,68723839205405),(1163,1117024659184681049),(1164,783720353071489158),(1165,6493974569610130817105),(1166,3449209),(1167,3088705),(1168,1117012018828288152),(1169,1094503917571219657),(1170,119311441690777),(1171,3383599),(1172,13872496542763753201752),(1173,2892063),(1174,70730388515063482417414297),(1175,3383424),(1176,11437499272096421175318),(1177,6899906535768945041547),(1178,576527280542253112),(1179,2891904),(1180,8590655568),(1181,1080990364070625361),(1182,4722884455657577693222),(1183,544999334170386520),(1184,139104932995265),(1185,3022976),(1186,3547423),(1187,1058448728514674830),(1188,37480722275684918531293224),(1189,11142297321521979711530),(1190,9187437903399454187670),(1191,309519165923712734181814820878),(1192,9335156013510417530907),(1193,1094478076094898346),(1194,11806492730053185962031),(1195,3506304),(1196,211692274780913678),(1197,8855139778499468304443),(1198,71335294344913888814252206),(1199,8191322754810400415879),(1200,11142315338119512449038),(1201,911162559004888571988586995760),(1202,15200662114419358572592),(1203,1094477525801844870),(1204,11437526296992653131814),(1205,14020088512500382261301),(1206,13577348635934796931113),(1207,7933005284633293947047),(1208,1085496714558021771),(1209,8523395679932774670486),(1210,20334198798),(1211,157233853964302),(1212,139104596893867),(1213,1139543212648366288),(1214,8781695141208057634991),(1215,136904768675993),(1216,9335137999664885547210),(1217,9003105606937009897652),(1218,3121505),(1219,1121530463808848073),(1220,3514721),(1221,2892097),(1222,3121473),(1223,10537361542),(1224,3416379),(1225,2580767),(1226,3099395317540793450536),(1227,414379548592275504),(1228,3481903),(1229,3383607),(1230,316949224343213723158590046230),(1231,842273747042107549),(1232,2629943),(1233,38688024552122086167093270),(1234,8929264565456209346729),(1235,1292563883072208918),(1236,1121529914053157045),(1237,396364600662245398),(1238,74055672641001777280737450),(1239,576487143736918030),(1240,8781442908839042203787),(1241,1139516820342284448),(1242,16980353224),(1243,1117010367546597430),(1244,188572150399041),(1245,3416445),(1246,3514655),(1247,136905573982361),(1248,8781708649255677567146),(1249,106114953126063),(1250,213310893555784),(1251,139104933011672),(1252,103366643761291),(1253,106115422896301),(1254,1121529912374952103),(1255,1139516821147631770),(1256,103366643826827),(1257,139101174407328),(1258,999917878961684627),(1259,8781708627814328426662),(1260,1062978718233223343),(1261,132504104698031),(1262,1139547611231699122),(1263,4929222291819206602202799395946664),(1264,1139547611231748312),(1265,134702188167317),(1266,103916131229862),(1267,8818412965877379375279),(1268,396364600662237198),(1269,8154433764212744593544),(1270,8523265060698026549423),(1271,1044962120432017583),(1272,1040432130981970062),(1273,1134992872366907451),(1274,13208413754460270542886),(1275,1139547609419579561),(1276,116560246309013),(1277,7563885732483294199948),(1278,20334166030),(1279,216198623187353614),(1280,74962293218737005958398120),(1281,1035930179346415643),(1282,8590114830),(1283,16644964481),(1284,869297544702107818),(1285,102816619372691),(1286,1085498366644265136),(1287,3481969),(1288,777502516148277350135245922351),(1289,70371898474513),(1290,842261651407437968),(1291,93698687838172068329078806),(1292,118211661627592),(1293,15200693644016407478328),(1294,4722929499349694554172),(1295,106115020251296),(1296,1918659564040838266886),(1297,32340684347767820887670790),(1298,11142315338119445266446),(1299,57128497300361709953925264),(1300,100615380688935),(1301,13651153631026661179442),(1302,71939720181062681064751242),(1303,1135028616293875868),(1304,1116976274834137143),(1305,3121467),(1306,8892402629995381784720),(1307,136905507012789),(1308,1139543212648317098),(1309,111834973357709642949214290),(1310,13577380161131920097297),(1311,7464456616006681276377449464774704),(1312,1139544862318485724),(1313,1139532765609935048),(1314,999917328333758611),(1315,1445686270402904086),(1316,1139531664621740211),(1317,1139514068408639576),(1318,999920077649698963),(1319,1071960626908471438),(1320,9335169527061367455956),(1321,11585073225236054728730),(1322,1103514963975757970),(1323,13355960682153647882282),(1324,4722848401019082522671),(1325,1085497268072218825),(1326,16106790929),(1327,138546586230899),(1328,1139544860908855483),(1329,13577871088677286715472),(1330,14020088508102268911676),(1331,102816283836459),(1332,6899906536868389470346),(1333,133605092835482),(1334,13577366650333239574576),(1335,1364623126042066970),(1336,7084252354570109820987),(1337,999917328870465671),(1338,8191349782456284315798),(1339,1094477525197996179),(1340,134704738697353),(1341,15906463915),(1342,1053964373361049804),(1343,7505387898412310108050120418091106),(1344,136903694131305),(1345,120959836307539),(1346,1914056233065988110),(1347,16040878255),(1348,17833685210871661313736710),(1349,136355885326525),(1350,1094477526070509718),(1351,1139543211641364653),(1352,13208990287230585815078),(1353,1094477526070542490),(1354,869297544030929050),(1355,12953428128),(1356,1139543212648243404),(1357,1121530462131003561),(1358,3099395317539249807366),(1359,4722830383871055749134),(1360,119311374540934),(1361,193521630511121),(1362,1099011914909311159),(1363,1094496769738989718),(1364,1139539913240846490),(1365,16175128798),(1366,1094498969164882074),(1367,999917328870744214),(1368,67103131530935222678519830),(1369,122059885224090),(1370,851278746333962378),(1371,157236001456153),(1372,1094498968359362743),(1373,100617461874835),(1374,21139505166),(1375,4611978784842115661838),(1376,563016481593032760),(1377,8590688344),(1378,1071983718934585510),(1379,270248416054034446),(1380,252231819058135054),(1381,589329584920792334981152489639),(1382,1666466566462398514),(1383,7505387856700126030729720984199195),(1384,13873055053439984148568),(1385,8892402629997260972201),(1386,13356005721448725102666),(1387,109412682498185),(1388,9187564047074940551344),(1389,106115489833113),(1390,134702725243050),(1391,157788509241424),(1392,157234122432534),(1393,70427603630808318149271692),(1394,1139541563380875469),(1395,114852565094406983399596124),(1396,1071985919098437771),(1397,544983389170769934),(1398,576509136183967766),(1399,61057026490673648194666635),(1400,8966176068551893532811),(1401,8892402627248079167657),(1402,106114214789265),(1403,14832107608),(1404,1035925232752582790),(1405,576509136654090262),(1406,3408000),(1407,70377133506589),(1408,100616656593031),(1409,106115422724249),(1410,576529479565672540),(1411,12282380423),(1412,139101174210713),(1413,576509136654090295),(1414,576493741612089370),(1415,576493191252230170),(1416,8486502191785355919560),(1417,576491542320398358),(1418,999917878962176135),(1419,11437526291494759424041),(1420,23689641998),(1421,1035928531555958952),(1422,157236001693722),(1423,13208413754460270772294),(1424,133605830877331),(1425,136904701575337),(1426,1121529913046130869),(1427,136905573966035),(1428,8781695141208057888968),(1429,1121530463808970968),(1430,1139547611231781084),(1431,1139547611231781064),(1432,1080992019110232231),(1433,284752506234715910802440798214),(1434,1121529911972389045),(1435,1058467972988420301),(1436,9298276039463033012434),(1437,8191322758107928641671),(1438,544999333566283856),(1439,16175161566),(1440,999914579554689163),(1441,75264118773201901591347400),(1442,139104932831445),(1443,1396163716999209010),(1444,139104530301141),(1445,869297544366366874),(1446,1121528814205984976),(1447,1612380482799722594),(1448,11806425149669825175577),(1449,1121529913449144499),(1450,9335151511563212128460),(1451,1842129483595890698),(1452,1842040971433844776),(1453,195164521971718),(1454,1053937981860438159),(1455,70373106712624),(1456,36574175471422335386845231),(1457,12282150963),(1458,1139540462862344379),(1459,4722929494952654798896),(1460,100617260769449),(1461,122060555894867),(1462,103371348922259823850119190),(1463,8523395679382683443335),(1464,8590147606),(1465,1139532765811146906),(1466,8781442908838840983698),(1467,12281339927),(1468,1666466560019808338),(1469,37783101318056363772248104),(1470,8855306445777454497936),(1471,12953321533),(1472,1666430276203339874),(1473,563012083009781840),(1474,139104932790485),(1475,76473745650166570851860680),(1476,1139547610761756872),(1477,157240565358647),(1478,16711876725),(1479,14161469587),(1480,1139543212648267957),(1481,157242377297934),(1482,999917328870326343),(1483,999917328870269063),(1484,139103053611165),(1485,576509136183934990),(1486,37480832969660159670714408),(1487,113652604392412726822567977),(1488,1139539913509281979),(1489,1085494518957662409),(1490,9187550532427432255689),(1491,1085498367919333552),(1492,36271648864101102147436584),(1493,1139544311555875029),(1494,8191327264457341984921),(1495,1139544311555596466),(1496,127005875314838),(1497,1139540463063752892),(1498,8744815161660094955674),(1499,235853834813520),(1500,111838108835827811588161620),(1501,132506923581645),(1502,869298643475431581),(1503,132504104468625),(1504,132504104444049),(1505,886432171481282684979732340834),(1506,9003105614086855344295),(1507,16175128791),(1508,1949911),(1509,1094492920508293259),(1510,8966117537701804040345),(1511,15772475614),(1512,1058467972988231819),(1513,1058466872805515403),(1514,65289816484907333759189128),(1515,1071983720075436198),(1516,76473192009122789901680778),(1517,1139516821147566234),(1518,4722780862419714064406),(1519,103366643826845),(1520,8523395679932774801543),(1521,1089975025887764626),(1522,8929066404872709161106),(1523,8191327264457543041159),(1524,1139543212648243401),(1525,76473266012298258421334190),(1526,8929224051753341321418),(1527,68723839295536),(1528,896335691943013594375553638498),(1529,1058452027854921882),(1530,13577380167729594302541),(1531,1666447872617250931),(1532,8634076146573316931722),(1533,73148646162831639058219212),(1534,133603213631654),(1535,14832697501),(1536,32038452888361113923944458),(1537,13651113095329265180691),(1538,71939646596776408078729384),(1539,1139544862318362829),(1540,16712106073),(1541,98967926169768),(1542,136905372664009),(1543,139104395731104),(1544,7121280970503532576815),(1545,136903762043084),(1546,626468995172747323093038760091),(1547,136905372786904),(1548,13651712129607257571410),(1549,13651712129613700161634),(1550,8781695141208057913558),(1551,136903761952921),(1552,108203104088588605979025455),(1553,8892384608448570310809),(1554,10134487066),(1555,9298280542512233480372),(1556,136904701575369),(1557,11806492736650255753272),(1558,1094496770006950035),(1559,1441220604597854256),(1560,13208990271837423026246),(1561,1139540462862344349),(1562,139104932921525),(1563,1139539913106481325),(1564,1139547609687875765),(1565,8929066404873044705419),(1566,138548935131224),(1567,8929070911221921120426),(1568,1090000867967975594),(1569,576524531696156754),(1570,4722888963655520280658),(1571,108208048433055081739894822),(1572,842273747780214938),(1573,648588718307139622),(1574,10402922518),(1575,1139540462862180509),(1576,1139539913106366621),(1577,136905372663977),(1578,1139516821147631786),(1579,5111783788315420822729688700616904),(1580,1085498367650693201),(1581,119311374540951),(1582,136905506881717),(1583,8892393620597372199057),(1584,1085495067303846033),(1585,139104597278893),(1586,157233853972505),(1587,130307027779789),(1588,1139547611231625431),(1589,127005875183751),(1590,111225640025577860217970735),(1591,1094478076094898330),(1592,53199119357155448965939336),(1593,76473708765689468830515373),(1594,9335174031211086110920),(1595,106115422879917),(1596,8966153550553756844200),(1597,819738705199775883),(1598,9335174031211019157681),(1599,76171514199768713013887148),(1600,9187564044322335940742),(1601,1139544861915447469),(1602,1842129483596013582),(1603,73450582312183786861117594),(1604,134702725243034),(1605,508966137426739217),(1606,999910181373714586),(1607,9335169526511544508630),(1608,76473708738656327737770163),(1609,563016481593065532),(1610,3173218324833016274950),(1611,1139516821281800360),(1612,139101174472872),(1613,1842034374364004401),(1614,13208413748962376736809),(1615,157236001693710),(1616,6368958884011645846577117779017768),(1617,1612398074985767010),(1618,106115489833105),(1619,36272091640008665385730100),(1620,121510599155912),(1621,999920077649633427),(1622,139101174456480),(1623,63140926257734053179022696360545189960),(1624,1094503914618151051),(1625,8966117537701804040339),(1626,1121529913046376658),(1627,1121529913046393045),(1628,136905506963669),(1629,851282596369686674),(1630,14757656497436332810258),(1631,15200693644017212915800),(1632,9335169527061703000269),(1633,136905574113449),(1634,626472622208523650349258932396),(1635,85770296107069),(1636,1135044011670864000),(1637,139104932790453),(1638,9335174031760506552529),(1639,252231819058159630),(1640,576493741612023834),(1641,1950089428668301334),(1642,1089988771796639923),(1643,1139544858761240749),(1644,12953550897),(1645,1135041812513890484),(1646,1135044011537268916),(1647,1630397080600928354),(1648,15680781871742624333872),(1649,32038674276311596202786826),(1650,1135007172125237302),(1651,846779546028163211),(1652,1058448728716075162),(1653,37783396483989687744757812),(1654,1089954680828477532),(1655,224854087524358),(1656,67404735706471681512964143),(1657,1747432393037717551),(1658,1819489987075645487),(1659,102816485294234),(1660,103366643654699),(1661,133605831155925),(1662,8781442908838773792903),(1663,1058449279075868826),(1664,1094503917571219669),(1665,8892402596458196713614),(1666,1139544860908757171),(1667,139104933011688),(1668,8781695141208057569449),(1669,1094478076094881962),(1670,106115557032093),(1671,9335174031210683621558),(1672,1121529913046163637),(1673,1040428282691272873),(1674,106115557187752),(1675,103366643761299),(1676,8892402629995650326701),(1677,226513958994012),(1678,309519165923766777377276010522),(1679,1139532765609918618),(1680,1360178899908419598),(1681,824229103774588942),(1682,1103514961828012178),(1683,9150670557827942441133),(1684,11142887365091176865806),(1685,114912589840528),(1686,999918428382363802),(1687,623992811276126011666770133146),(1688,9298023808193931911324),(1689,6899906535768877908119),(1690,98416425255046),(1691,8966135548799832473746),(1692,114852675792886373519163437),(1693,8486502191235264069766),(1694,8486502191231237513350),(1695,133605831139506),(1696,133605831139509),(1697,18438037404183536125165574),(1698,8966135551548611543186),(1699,562985691509047338),(1700,127005875363990),(1701,8892402627794479456427),(1702,71939609680754869359984774),(1703,73147133372170714242826386),(1704,1135039063399309484),(1705,18136064235225958058344462),(1706,1040449725651321031),(1707,8929061901823508660370),(1708,599232499111764944048062873734),(1709,13651113095330943262802),(1710,37783101309035418944249882),(1711,6862837375892594237487),(1712,164380478373928),(1713,1878064824006098994),(1714,576487143736950822),(1715,11437499272096421175334),(1716,2031745),(1717,132504104689837),(1718,213858971246598),(1719,1049460773398061206),(1720,134706416558269),(1721,8670987650218824384666),(1722,1071983720074961031),(1723,113643749973274493660758072),(1724,8523395679932774949014),(1725,599230082293228958457462407307),(1726,130872971751863002314694698),(1727,1089992620221554834),(1728,9187564047074940698790),(1729,11585118260682304167978),(1730,76473708765689469166059693),(1731,114852675792886373922201660),(1732,13651113095330943262770),(1733,9335174031210079281335),(1734,9187564047075276095689),(1735,1071985919098724522),(1736,9664061455),(1737,105560699969583),(1738,9298239962830680752216),(1739,1540279456911474743),(1740,12483526683),(1741,1080966175620202523),(1742,1585337445967921181),(1743,1085496717980573866),(1744,391843957598208014),(1745,13577366650333306880080),(1746,134156727894231),(1747,13577668391508340703279),(1748,35738087718941),(1749,1058442130840731787),(1750,164378196393990),(1751,17531121683048928624328710),(1752,1139516821147066461),(1753,8781496958631842013354),(1754,8781496958631842013357),(1755,8781492448984833540251),(1756,9335169527061367193780),(1757,8892118868581959295122),(1758,824256600088977543),(1759,1085464278964977830),(1760,1135037413930442924),(1761,76171219038350535755694252),(1762,8781690634858845749382),(1763,8966189605742276296870),(1764,8966189605742343676070),(1765,76473487157030168680571050),(1766,76473376688251951876759690),(1767,9335169510015111635099),(1768,71937949244090909535092874),(1769,9335169526511208620205),(1770,9335124487216131694765),(1771,1139539913509036205),(1772,8781492448434943377550),(1773,1099011915781652655),(1774,1116978479696125980),(1775,1085494518353567920),(1776,1139543212648366256),(1777,4206317070397085155368),(1778,73450730043779953600913542),(1779,1053964372689502346),(1780,968374537145409671),(1781,1089998668676251814),(1782,138554706436213),(1783,8929278042715825545322),(1784,9298248963432396005392),(1785,16175194339),(1786,1139547611231781052),(1787,8486321992267675230262),(1788,1094492917286953099),(1789,106115422920864),(1790,9335151511563211866284),(1791,626471413208682846405227020459),(1792,1139513522210095274),(1793,8781708649256550097071),(1794,67103352950441142543122578),(1795,96217066512527),(1796,6494042137350181625991),(1797,788223404620783751),(1798,1071983717189550255),(1799,869298644482162856),(1800,8781654582419776725158),(1801,139104060244156),(1802,1085496717980590253),(1803,1121530463741853863),(1804,76171514204273412018700455),(1805,1058467972987986059),(1806,14295900304),(1807,1067475718978773158),(1808,589330187723269991831885406374),(1809,111225898316026438285582384),(1810,175926223011896),(1811,134705611301043),(1812,139100771664029),(1813,139101174456496),(1814,1121528814205984944),(1815,1139532212565377168),(1816,914332989407846546),(1817,1139547610761617589),(1818,1139547611097538781),(1819,14026801244),(1820,1139544861982597307),(1821,1139543209829425321),(1822,139104597115068),(1823,1139544862318485692),(1824,132505379938449),(1825,999920077649698973),(1826,1139544860908757149),(1827,13355929156955920621615),(1828,139100838273117),(1829,16913465473),(1830,136349643120727),(1831,117657945710681),(1832,106114617516192),(1833,134704335896755),(1834,136353804386393),(1835,14362542169),(1836,134702456807590),(1837,8597218688323234226386),(1838,139101174358189),(1839,1071953480082833547),(1840,1089973376687440038),(1841,15772401839),(1842,118761685827734),(1843,1071984816164249742),(1844,76171514199768713148104873),(1845,1121518367436062921),(1846,127557711364185),(1847,8634098642579275219111),(1848,15503966383),(1849,122059884806237),(1850,4503229787093603780879239726940304),(1851,7822288785896996495509),(1852,1103511113872875695),(1853,1085473625149415592),(1854,132504104632497),(1855,1085498367852257450),(1856,106113409425553),(1857,106114953126033),(1858,7969808679346547925128),(1859,119311374590104),(1860,106115020071065),(1861,106114214731921),(1862,1080994218401956011),(1863,1697181528371671154694),(1864,102265051635847),(1865,32946327979816186408239144),(1866,8781699616766715854990),(1867,13208386729564038815782),(1868,1135043459901784192),(1869,599232499111751435999570624679),(1870,12282093703),(1871,13023964328121953124412),(1872,9187577558970112794791),(1873,9187577558970112794774),(1874,74962256325246109491724454),(1875,9298276032309361516649),(1876,71939794188743396533059756),(1877,8929061901823508881577),(1878,1121523862846480534),(1879,76171182144862937689718954),(1880,9150675058121249792105),(1881,626471412470831097305934168220),(1882,9298249001915302977622),(1883,819740354534367366),(1884,8892389086209204658342),(1885,995384038738034832),(1886,1067447680156934282),(1887,8228225254555254980759),(1888,846779546229465235),(1889,70729281732942006387622062),(1890,118209782366361),(1891,72846562340433964538658987),(1892,846853145309211557603643629641),(1893,5111781311830583937523975525310631),(1894,1071986469458231435),(1895,8966153550553756868782),(1896,842273747646120104),(1897,106115422871725),(1898,1135041812513841332),(1899,9298249016208954138736),(1900,7121285486199667286183),(1901,106115489980585),(1902,113643749955257346237980728),(1903,1058449279075877039),(1904,106115422830749),(1905,1094496769738989703),(1906,224852074258438),(1907,999920077112828061),(1908,12282150951),(1909,102816283967627),(1910,1058467972317143179),(1911,114857140314786375599358012),(1912,6899906535768945041562),(1913,1085463728873414798),(1914,6899906541816393212058),(1915,7121285486199533084817),(1916,842270998262898835),(1917,102816619511955),(1918,109413689245831),(1919,133603213631623),(1920,157234122432526),(1921,842273747176317063),(1922,34155253799430815851380785),(1923,8006783227888810475654),(1924,118211594469526),(1925,9335169510015715664027),(1926,1067475172243120282),(1927,9298262511619103187123),(1928,8781474434036232470663),(1929,8633945489401927565418),(1930,8781501455634198216843),(1931,1062978719642370187),(1932,1058470170803429546),(1933,626472622208523650349258932401),(1934,5132063721132225743663878490251444),(1935,76171182144862937689759914),(1936,122059884806219),(1937,118209782366355),(1938,127005875388591),(1939,122056126210131),(1940,1040434330542112918),(1941,15200680128819680116784),(1942,19194404878),(1943,41376744824048802444220745538052702342),(1944,9298280542513910939817),(1945,118209782268039),(1946,8671010152272834715817),(1947,9298280542513239851177),(1948,76171366630310925731004551),(1949,1076490618572988554),(1950,1139513522210095258),(1951,133605092581515),(1952,6752256017036995592327),(1953,75264524642109965081100456),(1954,8120926288),(1955,8120893520),(1956,963872585039691799),(1957,1630433370859986986),(1958,1035928531287474227),(1959,9150620988537844391975),(1960,1085495069049110694),(1961,133605092442262),(1962,133606300901577),(1963,133605092892873),(1964,133606300901530),(1965,28455182449),(1966,1396163716999208998),(1967,6125438744705404038538038238920710),(1968,1288061932712206361),(1969,11806492730053185994799),(1970,29058351118),(1971,11437247068317056942099),(1972,76171514204273412018692263),(1973,1135039063398908045),(1974,1819518574713471015),(1975,118207768879242),(1976,139101174300832),(1977,10589552564993631420476),(1978,576493741612089373),(1979,76473561182725831944216748),(1980,109412398870107956040917039),(1981,576527277119430704),(1982,869298093920878737),(1983,8965986917367544127627),(1984,1099011913835569335),(1985,1076485117055426698),(1986,8744797145060078903469),(1987,157233317101585),(1988,222659493994568),(1989,1441218405574606873),(1990,297140974715081595626671513649),(1991,98967926202513),(1992,224308761436232),(1993,837770148085809267),(1994,8966135555398110347418),(1995,10847144907794660253719),(1996,1842038771873669164),(1997,129206240559238),(1998,824257699600760999),(1999,19194372122),(2000,2535600816102142037683230346780724),(2001,129205234262155),(2002,8781708621766947094667),(2003,9335151511563211907253),(2004,1914089222441812010),(2005,4612104892776360001542),(2006,37783396483989686670753832),(2007,136905574195431),(2008,963872585308356635),(2009,5111783787106347402141972267663531),(2010,1085466478122492072),(2011,7261402250730260869058943500255270),(2012,8892402629995449114800),(2013,869298644012302493),(2014,106114617417881),(2015,1071953480082833423),(2016,16175055023),(2017,106114684526737),(2018,4827792911429812183138106617438374),(2019,792729753094307879),(2020,70377133441053),(2021,68727060275217),(2022,213858702778378),(2023,13577380161132188532753),(2024,34155253821948813988233265),(2025,200662080110598),(2026,576490992228941846),(2027,12684107832),(2028,38687876996188294187540502),(2029,4362567728),(2030,4722848401019082498074),(2031,136904768585881),(2032,1121528812057993369),(2033,1826902),(2034,1414163272303001629),(2035,1059715361652860161445872222223),(2036,9298230992469025366169),(2037,1139547611231649980),(2038,13872496542763753201720),(2039,15385102504420222361626),(2040,563012080190840879),(2041,891425031574052344718489354278),(2042,8892402621749917253808),(2043,38690238179429178918953002),(2045,767614100285683728870908674075),(2046,2176950012070290743302),(2047,623994928667413957070988607658),(2048,11437445226701466755094),(2049,8276139231400080858977336694308914),(2050,61479310120983581885907971940762877992),(2051,1522263958689046551),(2052,1139547611231387805),(2053,1085497268072161446),(2054,8195009592078595304595239553302568),(2055,1360184397399375886),(2056,222654258888719),(2057,1918673077040220094479),(2058,11142099159290017587238),(2060,4206317070396749398031),(2061,1085497268340654256),(2062,1139543212648169648),(2063,579420620639661176740544659503),(2064,1292559484488859662),(2065,4362567736),(2066,73451025250240728497700998),(2067,37782363281649782474809391),(2068,1121528814004240556),(2069,8781713157803979694253),(2070,1071985917487882413),(2072,11585037196439035723823),(2073,8966153548354599370920),(2074,132503232192657),(2075,97315369525308),(2076,139104060145821),(2077,13651108587333000773682),(2078,824237905236328495),(2079,76473745654671270997672136),(2080,76169411027718040785748122),(2081,824242854582894726),(2082,1139547611030405301),(2083,1139544311555612853),(2084,1612380482799722566),(2085,13429788193594314154028),(2086,102265051414550),(2087,103911432658991),(2088,62126769537071),(2089,1089973376687439911),(2090,136904701452441),(2091,576519582752784426),(2092,4722884455657577725994),(2093,1010267275345448851108805279782),(2094,7261399777570449922909246547361830),(2095,11142315338119512449041),(2096,2398310943704054120463),(2097,8191345276106468237469),(2098,8929061901823508865193),(2099,76473745672688964753350822),(2100,12282282007),(2101,42041886293353041827052630464945422550),(2104,16643727447),(2106,842269349062525062),(2108,8781654582419776725127),(2109,118209782161459),(2111,9597616150),(2112,130845172359183),(2116,1117024656500138071),(2117,19646963250823611354791942),(2120,157242646298638),(2121,130304678666394),(2122,4612104892778641981480),(2123,11806492703664302792721),(2124,9187564047073396785321),(2125,73148129617964379319517330),(2126,79173427519510),(2127,95667176341526),(2128,5801358464440648186107902860910647),(2129,3209981193196400885774),(2130,1139525066746101866),(2131,1135039055814860817),(2133,76171514199768710396608681),(2134,7969754632302258978961),(2135,14314966166514163875880),(2136,106394622792082212799569937),(2139,1121515068699803817),(2140,1121528813870096557),(2141,1121530458439622807),(2145,102814740267142),(2146,12214525975),(2149,1049431081818857606),(2151,138555109376087),(2152,12617969311015109836819),(2153,2064513),(2154,10589566141765291868247),(2156,16912711773),(2157,12987642871347533578327),(2159,16107307089),(2161,106115422855322),(2163,106114953125934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569732,get4 s2569732 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569732 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdcc0a380b70e8d 0xe6415582411b22 0x224c01b83d5125a 0x3fa40b28c230162) (w 0x2c637781650162 0x341c6c88a07061d 0x2bd40fa81ed1cc2 0x274c13f8c0f1ee2)) (q (w 0x4ec457416587aa 0x2f54762413b9126 0x35a409d430f823a 0x65c6c8894111a6) (w 0xf3c1bc889302ca 0x224a496c0b1006e 0x5344ba4bd59a46 0x1bf445d888b12c2))) (q (q (w 0x234c496827f17aa 0x65c6c88b091282 0xdc44980b102ca 0x6344c9835c925b) (w 0xde409d88d29847 0x5940cb8d910277 0x3dc605880371126 0x22dc1808d9b158d)) (q (w 0x36441bc8f710e02 0x2c240b28197125a 0x2b1e44980370162 0x3dc60d281a70579) (w 0x3fe61e7827f17a9 0x5940cb8d91158e 0x405e44980b1006e 0x22dc6cd897512c1)))) (q (q (q (w 0xf3c13f90170e02 0x364449688d3158e 0x224c5848165032e 0x2efa0b2c0370162) (w 0x4ec1e7492d832e 0xdc058892d1b22 0x2af41ae413b9126 0x5a4102814d058a)) (q (w 0x392c78988bd111a 0x364409d86fd0dee 0xf541e7819306f2 0x24b431681651126) (w 0x27fa09dc0370162 0x6ac07d8abd9b22 0x224c1e589e5144e 0xab449681a904fe))) (q (q (w 0xdc058813b0566 0x224c6c88bd4944f 0x5341628a6e958f 0x22340b4820512c2) (w 0x1bdc7258f13117a 0xf446c88ac70dfa 0xacc0d48e89144e 0x24b409d827f055a)) (q (w 0xdc05888930c5a 0x36641b0413b82ca 0x81413187671322 0x27940d588d3115e) (w 0x92413f8e810776 0x65c1e883d506f2 0x59401b80b11126 0x289e1028d528ecf))))) (q (q (q (q (w 0x6ac5138d5f116d 0x1d341968331058a 0x3cac45b4a6f9b22 0x99c5138927117a) (w 0xcb419882c50356 0x437c05b8a6f0e9a 0xde47fc4a6f9b22 0x2dc4698d9114de)) (q (w 0x4ec3b380370162 0x76209dc89302ca 0x38ac1568e7d05ba 0x4744674165873a) (w 0x6a40f883310ecf 0xf3c0538dc3072e 0x29be37783d518ee 0x2b1e7688ec30351))) (q (q (w 0x59453782ad0566 0x59609d80370162 0x34d40af838b1e5d 0x282c1ce80d70232) (w 0x29be5db876a8717 0x35c1c582e91e35 0x35e715839d1416 0x1dac87189bd1e59)) (q (w 0x7b41338ed10717 0x35c19683310356 0x9fc0cb8f711b22 0x224c1ce8e2b07a2) (w 0x59409d80370162 0x37ec70783d081af 0x21425dbc19715ea 0xf525dfc8d5051a)))) (q (q (q (w 0x1d9a5eac6ef1fd2 0x2ff419884ff219e 0xe6415e81f503da 0x35c5ea8b03176e) (w 0xdc058813b02ca 0x99c1c582bc89ff 0x1d9c19881ab03da 0x9fc27f83d1014e)) (q (w 0x35c5db8d9117aa 0x224c377813b02ca 0x3432058c0370162 0x277c46840d78566) (w 0x1bdc1688a9f11ae 0x227c46d887f009e 0x35c13f8893115e 0x36441ea82b307a2))) (q (q (w 0x2c46078893125a 0x3a0c1ea40d7806e 0xdc1e883ab0277 0x23ec7f7874082cb) (w 0x229c6cd8d070316 0xe2e3808a07116e 0x1f7c68390710aa1 0x151c48688d7119e)) (q (w 0x227c6cc818b03d2 0x36440fa838b115e 0xf540b28b7d21be 0x224c06b83d106f2) (w 0x327a0b2c0371612 0x3a240d48af51b22 0x255c4de8ae110fe 0x22bc44f8fe30222)))))) (q (q (q (q (q (w 0xf541e88249016e 0x59401b889301ae 0x1ac334852481af 0x11c41128a411982) (w 0x2e9c2ef8243136a 0x1bbc448901d079e 0x5963018beb1282 0x296c00181d31589)) (q (w 0x1a5c2f28561044a 0x1b8c0d4850f136a 0xf2c15982ad0dce 0x180c5f586ef02ca) (w 0x181c055889883a7 0x33c444940ab8dde 0x74c869803701ae 0xdc06b81970162))) (q (q (w 0xdc608889283a7 0x17ac31d88d4844b 0x153c29486e70717 0x1d144868a0f0fbe) (w 0xf2c13f819721be 0x224638088d489ff 0x35e06b81d3044a 0x42aa056c0ad11a9)) (q (w 0x38ac5ea41d38dde 0x226605388ce844b 0x1b8c0d4830d0c91 0xacc156839d0c06) (w 0xdc05880d7044a 0x34547f483d093bf 0x89415986ef13be 0x40b2112c03701ae)))) (q (q (q (w 0xaf44efcbf30a3a 0x34541e883cf032e 0x35c01b80b10dde 0x19ac1bb4a5b844a) (w 0x51c13281fb1d5e 0x15443f48b190eda 0x1b0c35f84df19b6 0x694377827f03ea)) (q (w 0x437c05b8d910346 0x22641ea4ac59d16 0x39da562c6ef158a 0xddc09e81430962) (w 0x62c0c6814701f6 0x99426f8a6e9613 0x2c2407d81fb0286 0x29be1ea827f031a))) (q (q (w 0x24343ef90db119d 0x2c0c1ea81f314de 0x3a2c86f839d016e 0x36443778ac51132) (w 0x2c42a3839d1d16 0x296c06b82251126 0x13fc8504899806e 0x170437788a711c2)) (q (w 0x14744d686e489ff 0x2f6c61f836f0a22 0x17ac45049ad8dde 0x13fc0c5863b028e) (w 0x26f486f854707a2 0x994493880d0ed6 0x224c6c889ad03f6 0x238227fc3cf04fe))))) (q (q (q (q (w 0x13fc38088a72142 0x7ec132876b137a 0x36442e086ef135a 0xf3c13f83d11126) (w 0x3f2c42944ff8a8e 0x238444088e71143 0x1bbc27f80a7135b 0x151c1e88b03034a)) (q (w 0x89452d8e8b1132 0x35e01b80b101ae 0x6a2055c0ab0351 0x2ae18480ab0492) (w 0x632112c76904d1 0x392c84e44ffa1aa 0x326444983d502d2 0x24b4055832d01f6))) (q (q (w 0x5a601b80b101ae 0x5a413f892d1579 0xcb419580fb0356 0x35c449892d0156) (w 0x4132055c0370162 0xc2419680fb016e 0x35c64b81a91d12 0x5a612480ab006e)) (q (w 0x4d43b386c109fd 0xc44184832d01f6 0x224c0cb8d910326 0x2c1c82144ff816e) (w 0x3d0469a4769865a 0x53442348998662 0x296e6cd828d109a 0x1d044c8835f115d)))) (q (q (q (w 0xb146cc8d910316 0x9441218f170ed2 0x2ac1bc84ff0352 0x5a41ea81970326) (w 0x2c406b8c991126 0x13c43f40ab806e 0x27f4130416991b6 0xcac0fd80fb0356)) (q (w 0x143c18685e5065a 0x180c37386e30352 0xab413f88930dde 0x6ac4ff4261879e) (w 0x9fc196832b01f6 0xf440cb8d91079e 0xdc06b80ab1126 0x1b0c72586ec89ff))) (q (q (w 0x9940fd8f170c96 0x1d144a2899904fe 0x4d40cb8d91031a 0x65c198889901f6) (w 0x307c2b08bba8c97 0xc341708faf0d82 0x436c7d849fd8352 0x29be4de89890316)) (q (w 0x3644537876b04cd 0x192c0d589fd1c96 0x2b6c156826109fe 0x65c6c883cf04fe) (w 0x2c406b80ab07a2 0x9862a38893006e 0x153c2a880ad14dd 0x65c6c890df016e))))))) (q (q (q (q (q (q (w 0x1dac493880d1312 0x226437381ab04ce 0x40b478b850f0ed2 0x98415e8241049a) (w 0x65c13f8d910a8e 0x2ac1e88adb079e 0x35c05886ef1126 0x20bc1b840ab806e)) (q (w 0x277c76840ad960e 0x2ac68a83cf015a 0xdc06b80b10dde 0x5140b8814a8157) (w 0x15440fd852909be 0x26643ef82650a9e 0x437c0c68745121a 0xcc473080fb016e))) (q (q (w 0x9fc15981f303da 0x6940c983b107aa 0x52e7458d911602 0x1d145078bbf0a61) (w 0x7e45038593031a 0x3ec09a81330e72 0x437c6c881a50662 0x1dac4de90908267)) (q (w 0x4cc0d58bbf04ce 0x6940d183bb1b22 0xeec74583d502ca 0x2c406b88930296) (w 0x2ac0d281a3006e 0x7ec1c585e48267 0x1d14507899904ca 0x364437790df031a)))) (q (q (q (w 0x341c7cd8165940e 0xcc473080fb022a 0x9fc15981f503da 0x2c40a583bb0266) (w 0x3a2c58081a3034a 0xdc06b88930156 0x3e6c36181648267 0xcc407d8115026a)) (q (w 0x9fc15981f503da 0x224c09983d1079e 0x2ac7458b010162 0xc3a099c03701ae) (w 0x2494695814b87be 0x3abc2f48d8f0caa 0x158471583cf06ca 0xba40f681f103de))) (q (q (w 0x47476283311762 0x2c0c74581a30dde 0x2bc464988e282cb 0x74c299815f11ca) (w 0x29c44088e70012 0x68c37782b307aa 0x5945818a0b1602 0x1c20e9c39d06f2)) (q (w 0x57c1118f171ed6 0x68c1ce81d30012 0x74e5808a0b1f36 0x1544130d08911c1) (w 0x243450787df0c76 0x437c6c8818d0e8a 0x225c44a8c8a8717 0x17ac503838b1092))))) (q (q (q (q (w 0x29c3b3438b8e52 0x3ec09a86c30716 0x7b40568bfd0662 0xf3c13f82b303ea) (w 0x4cc0b281d307a2 0x35c0558e8b013e 0xde01b86ef0162 0x1b92053c2ad079d)) (q (w 0x2c634d80ab815e 0x398206bc4671271 0x4ce0e485b11a0e 0xf441e782b70331) (w 0x21a4081904c82cb 0x233c12b803703a7 0x3bdc056438b873a 0x74c46744ff879e))) (q (q (w 0xe2c1e8819909fe 0x23620e9c257006e 0x14c6434838b89e6 0x2c20e9c54703a5) (w 0x6541e940b18a8e 0x192e27988ba87a7 0x40f2394c16f0dcd 0xf441e7819504fe)) (q (w 0x22fc0e9876b8762 0x212686f855083a7 0x225643b84f31209 0x3952325c64b10c9) (w 0x366455b48978a8e 0x14cc445489990d2 0x27f686c854c93bf 0x281255bc08f0319)))) (q (q (q (w 0x95c01b88690206 0xf440ca8d911fc6 0x23fc2998886957b 0x2c2672b89fc958b) (w 0x3f8c25d8257006e 0xdc4a288989763 0x2ec43f48fe304ae 0x6a255ecabd1763)) (q (w 0x2efe156815b1892 0x2efc15e815b21c5 0x13fc12b80370332 0x13fe1e783d1157a) (w 0x2efe43b84e711cd 0x214a4efc9df1209 0x40c7f14bd59f0e 0x9925f5c18910d2))) (q (q (w 0x15443f4876d19f2 0x437c12b8037112e 0x6645fe8cdd1b22 0xac415981ed03ea) (w 0x6941e883cf04fe 0x2af412b803709fe 0x1494754843289ff 0x129400380df0c3a)) (q (w 0x141409280af07c2 0x15e47d785af099e 0x2c6c58386c10d7e 0xc2418889e5065a) (w 0x2ec2219c6ef034e 0x10cc0d484ff075a 0x10ce27f8257006e 0x95c01b889713f9)))))) (q (q (q (q (q (w 0x13fc1d48579926e 0x6a41d68578957b 0x345427f8433157a 0xacc84c443389fe) (w 0x2af61588fc28af3 0x1544424845b0af1 0x289c46945798dde 0x151c2928f491f36)) (q (w 0xf5472982eb02ea 0x7b416286bf19ba 0xcb40d581f1038e 0x6340a380fb0662) (w 0xde412b803717d6 0x2af46c8839b034a 0x13fc2bc87e9128a 0x395a2bcc433157a))) (q (q (w 0x95c01b8a278a8e 0x1c2433845798af2 0x11dc29285bd0ba6 0x1d0c4dd87d3098e) (w 0x236c07d818d0e82 0xcc47308d911fc6 0x16b42db816d032a 0x19541ea85eb03e2)) (q (w 0xde437782b30ca6 0x13fc1cd8433034a 0x1534294855108b6 0x95c01b8579112e) (w 0x225c2198abd1092 0x24dc12b80370af2 0x7d45fe8cdc8867 0xcc227fc1a503da)))) (q (q (q (w 0x24dc58445799ed2 0x151c2198257006e 0x16de298854c8867 0x39822dec7e711b5) (w 0x1f9c36b470993ca 0x10cc45f484991b6 0x1d047cf41d383a6 0x3b60a680ed065a)) (q (w 0x244049814f1f55 0x23545028b7108c2 0x2dc43e98b6c8867 0x2e6a584c103107a) (w 0x32925b6cd9121be 0x318c64b4b9b8762 0x14125d8c68f1fd6 0x341c4e38cfb0b72))) (q (q (w 0x2ae42ed87ea97d7 0x1c5c780df14ee 0x1bc419687eb824a 0x2ec253bc2e91dfe) (w 0x41325d8c68f015e 0x2c22607cb6d1736 0x2c262738ac30a52 0x662624c3bf03a6)) (q (w 0xf3c155824d2072 0x1422652c3d1192f 0x69c6c245098942 0x187c3018ea899e3) (w 0x354e0128a8c99f3 0x5926afcef71635 0x3b0c5c883d102de 0x33c476883710352))))) (q (q (q (q (w 0x1f8a5c8c39d1282 0x2dcc66a47e3834a 0x56c29f8e4306e2 0xac41598b6c96e7) (w 0xf3c1d6888099ab 0x239c45882ad009e 0x1aec6304d858352 0x39ac65b8b1107c6)) (q (w 0x2a2c1f08a7c98c3 0xeb40cc8c610d4e 0x6a41568a97079e 0xb846c28da50916) (w 0x2aac2af8b1b058a 0x39ac2db4c61967e 0x243405f87df0096 0x3ec3bb818908b6))) (q (q (w 0xaac03b80651a76 0x5bc0cc81611d22 0x149c28f81470a52 0x240908b3a80ef) (w 0x6a454b80770862 0xbc69d40778916 0x16da0b0c33109ba 0x51c29481891256)) (q (w 0x160c33b492b8a3e 0x15d45a94b3b8656 0x1b0c2bd89068aeb 0xcc42c284dc96a7) (w 0xc9c268858c8b0b 0x15d46d28b530d76 0x149a2bac48b1676 0x12b42a2492b9256)))) (q (q (q (w 0x2d4e26f8b6d032a 0x241c1f885811f29 0x10b40368a7d16a6 0x6a469a8a971256) (w 0x3ec2ba8b3b05c2 0x233c2458b6f0b0a 0x74c12b86f10c56 0x36640c44b53877e)) (q (w 0x33ee67d8b38996f 0xb841758077119d 0x31845a98bcf1636 0xefc0e981291892) (w 0x122c467407784ae 0xeec0b681750a42 0x69415983d5079e 0x2c642a74b538346))) (q (q (w 0x147c630c1470a52 0x31244674e0f8a4e 0x243468d89069cef 0x14a4735818907f6) (w 0x29ac28f892b028e 0x3ec090811f1f36 0x346e2458bcf02c2 0x6246c88abd1b31)) (q (w 0x16dc3f48945031a 0x34d403685210a52 0x2cec07d85751256 0x1bc43158b6f0b0a) (w 0x74c68d848b04ae 0x1dc5a98e77077e 0x312409483bf03a6 0x119c146894e80ef)))))))) (q (q (q (q (q (q (q (w 0xac40cc494f811e 0x6941dd83d1079e 0x9341e74b538346 0x86e10d85e704a2) (w 0xeb41e7824b0305 0x2fc12783ce96df 0x2dbc0cc4e778556 0x1b0c2bd84d496df)) (q (w 0xf4e1d683d28af7 0x6644ff83ad19b1 0x336612b8b7d1b22 0x2d4a754ce530d7d) (w 0x2172789c2b11f86 0x13cc48b88f7129e 0x377278bc64b112a 0xf42795c64b15c2))) (q (q (w 0xf4c0ca8f2d977a 0x3d261f0850a9e5f 0x3b2e0d28ecb0655 0x233a7b5cd1b14ed) (w 0xdc406f80090242 0x3b0c0d483991efe 0xcb27bfc2e91ed6 0x3dfe7bf8f9585d2)) (q (w 0x157c55c848b14ed 0x3dac7bf832b0392 0x74c12b807705d2 0x1de6248129077e) (w 0xaf40cc83a9079d 0x2f3a53bc1a716fa 0x21fa7b5c3bf03a6 0x22bc46d90d901da)))) (q (q (q (w 0x1afc53b83111e5e 0x1bc4555857d19ba 0x95c58d83bf03a6 0x53468e4f7f8656) (w 0x4a47bf4d1d8a66 0x284c4294f7f80ee 0x22c40278881032a 0x10b45584a1391ce)) (q (w 0x74c0048c131566 0x2ac636084df077e 0x6343a289991a51 0x13345584d299b22) (w 0xf443608a130242 0x3841798309061a 0x1dc6248f7f058a 0x34340cc4a1381f6))) (q (q (w 0x27fc13f83cf07aa 0x284447b49ff9b22 0x27fc5e0904c9423 0x27fe0d580fb0252) (w 0x95c53b8cd90351 0x3cbc8264ab18252 0x27fc0d580fb1562 0x4a478b49ff8656)) (q (w 0x1f7c86c85b69563 0x6540948cb7121a 0x74c12b8b3f14ee 0x284c07d8129077e) (w 0xbcc19389e507a2 0x284e4ff807701c2 0x9fc15b80fb1a51 0xbcc19389e5079e))))) (q (q (q (q (w 0x413266cc07701c2 0x284c66c8a77032a 0xc9c17989e507a2 0x95c07d89ff01c2) (w 0x33724ffc0770252 0xadc6254a139d5a 0xbcc18483cf04fe 0x6ac12b8c81000a)) (q (w 0x3da42be86f09897 0xcb41988a131896 0x2cfa640c3bf03a6 0x26ba66cc3bf03a6) (w 0xcb418483cf04fe 0x26be6c883310356 0x1c24680e51bcd 0x74c4d782f31b0a))) (q (q (w 0xcb41628c49077e 0x26be03b8cd913fe 0x13742c2857f0c9d 0x14074825103aa) (w 0xc241798d850776 0x26bc15b8bc1079e 0x95c1968331058a 0x1dc4ff83bf03a6)) (q (w 0x74c555457f9892 0x13c44549af877e 0xcc2694c8bb120a 0x11bc73b4d8593fe) (w 0x25bc28583e10352 0x28c26e84d715ae 0xcb4179800701d2 0x237475a893e92df)))) (q (q (q (w 0x2b5e4728e5511c2 0x39de47f8ac111f5 0x6540b4c169115d 0xcb4162830907a2) (w 0x355c53bc25714ee 0x36147b581d5000a 0x4a403b89ff04ae 0x2ac41fa4d578afe)) (q (w 0x27fc640857f1aae 0x29dc4b74ab180ee 0xefc0e9833103a2 0x32042bf8257119e) (w 0x4a4624807713fe 0x253c47e4a779562 0x22ec482885d11ee 0x1cc49488829b0b))) (q (q (w 0x22f410288f880e7 0xc0403985331e2f 0x153441e8d65123a 0x65413f89371a52) (w 0xc2426f83d1079e 0x1401782f309b6 0xcc416281ab03aa 0x95c1df81d3065a)) (q (w 0x355c4678a771562 0x31244ff8c810afe 0x10cc46d457f80ee 0x24dc2a68551115e) (w 0x118427687aa8867 0x3eac46d493788ba 0x62a4ffc8d508c2 0x26f43b6826900b2)))))) (q (q (q (q (q (w 0x3ba404889570dda 0x2b0c07e80ff13fe 0x269207fc4331272 0x3c3430d4433834a) (w 0x116c32a86570c3e 0x63448687df0aa2 0x2e3c0b088ce8c37 0x364430d80fb1ab2)) (q (w 0x31241df81d304ae 0x5b478984330346 0xacc1e783d502ea 0x7c40e3812916a6) (w 0x1dc2bf81a51cc2 0x269607d909c8c37 0x186c0948f1301fe 0x2e3c26b40ff8afe))) (q (q (w 0x23c50280fb1ab2 0x7c473686c310ba 0x69412b8e61038e 0x13cc78984df0866) (w 0xefc0e9857f01fe 0x1b3207fc0770252 0x37b449a457f9ad6 0x3fc4d7857e8c37)) (q (w 0xb7476146cd84ae 0x3b4477b8c7693ff 0x27fc2be8cdc94ef 0x6a2558cbcf0de2) (w 0x320653b8b539396 0x3ec5b6825713fe 0x74c07f8bcf0d9a 0x403c1e74d57877e)))) (q (q (q (w 0x6643f4839b0eda 0x364486f8b7d0aa2 0x6ac53b8ec384ae 0x355c1968f0d8662) (w 0x355e366812901fe 0x23f27bfc15f1529 0x29dc1954e779cee 0x95c53b8b1a9f3f)) (q (w 0x355c07f80fb16da 0x15e458d4fc38d9a 0x95c7868b1a8af3 0x1b346ab80ff0252) (w 0x107c6134d579f86 0xb7466e85bb07be 0x37c44944c279636 0x3c3642e893b10b2))) (q (q (w 0x30f27e1c1a51e61 0xacc7e5c3cf0736 0x2db41588fca9fd3 0x3ca47f7c0fb1f97) (w 0x3e6c7ff4ff98346 0x3a7c2a64fff9ae6 0x240c47a88890a66 0x3a7e7f48fee9113)) (q (w 0xd9c3788fff0c55 0x7b417383cf06ca 0x3a7c198832d038e 0x15840d183bf03a6) (w 0x355c7f48ff904ae 0x395a6abc07701fe 0x27fc35284a90af6 0x2f3c36082570de2))))) (q (q (q (q (w 0x14c426f83bf03a6 0x355c07f80770252 0x15ec613838a8af7 0x3fc03b82570d9a) (w 0x3f0c1c5457b9aae 0x1b362bd8d5700ee 0x3a7e26f8b2311b1 0x35c41b384a90a41)) (q (w 0x38641e786a50656 0xefc0e984ff0d82 0x3a7c1c581a509be 0x355c279857b0d9a) (w 0x29a03bc07701fe 0x411c0d480a7875e 0xefc0e986f11be6 0xe2e07d904c81ff))) (q (q (w 0x5822bdd01f1161 0xefc0e9857b0916 0xec41c5832d058a 0x3fc15983cf06f2) (w 0x74c3788621167e 0x14545b240ff877e 0xdc403582290c22 0xba41ce8ab918aa)) (q (w 0x95c3788df301fe 0x3fe1df81d3167e 0x29221c5c92f1435 0x1a96179857b8756) (w 0xec482646cd81c2 0x95c58d82b3079e 0x1b3629480fb0d9a 0x15ec1798b8f1955)))) (q (q (q (w 0x2b0c29486cd065a 0x3fc1df81d3135e 0x2e422bdcc4900ee 0x95c07f857b1c76) (w 0x3fe03b8c490252 0x4a407f89410a61 0x15d419840ff80ee 0x341c2d8857d1762)) (q (w 0x14840368d348aeb 0x3ec2458b3b1256 0x1f7c2a685290242 0x2db45cd8cb7121a) (w 0x1bc42ba80fb119e 0x6a22bac3bf03a6 0xcb41708c99194a 0x4a42ba83310392))) (q (q (w 0x15d603b80ff1892 0x233c3788d1b0c55 0x15ee1df81d304ae 0x15ea366ccd71bf9) (w 0x15d407f8c490252 0x15ee1d78c828aeb 0x104e26b841309b9 0xe2a495c68f1c2d)) (q (w 0x271c2984a1b8b2a 0x7b41e74a4989be 0x15d259dc32b1636 0x15d603b81291492) (w 0x1b0c360857d20cd 0x1dc07d8c0e9493 0x15f47544b9181fe 0x74c46786f10b0a))))))) (q (q (q (q (q (q (w 0xcc41968c49077e 0xeac37545859722 0x2dbc5be46eb834e 0xbcc0d4896f01ca) (w 0x12bc25884ad0dd6 0x2f3c26b841307c2 0xcc40e8832d0866 0x394c7d382f28963)) (q (w 0xcb42c284b101d2 0x2e442ba812904ae 0x74c03b8bcf119e 0x12c662480ff077e) (w 0x14c426f8a490de1 0xefc0e984b10252 0x1bc2258c57500ee 0x17c05f45858c56))) (q (q (w 0x247cd852300ca 0xcac58d81ef03da 0x1544294845b0d4a 0x32dc48687df0a9a) (w 0x48408f8b6d1736 0xefc0e9825701f6 0x2e3c57b86a480bf 0x74c02f832d02c2)) (q (w 0x74c12b8585077e 0x1a842bd405f877e 0x233a2bdc3af0c16 0x14179405f80be) (w 0x39840f881d51636 0x14c436186c10d36 0x4a412b805f09be 0x15d407f80771892)))) (q (q (q (w 0x202c209405f8962 0x2a3446781d10012 0x1fa44a2818901f6 0x2d946fa85290a9a) (w 0x95c5e78f3b1b9a 0x51c1df81d30de2 0x254c174837100d6 0x3bfc00444b1873a)) (q (w 0x18ac2ed8ab9171e 0x254c174837100d6 0x2f840044575873a 0x37d426f8e551966) (w 0x95c2ba8f3b0962 0xefc0e986f10252 0x254c174837100d6 0x17c07f8c49073a))) (q (q (w 0xac464044b180ee 0x2f3c4ff80fb16da 0x15d612b83bf03a6 0xf3c2ba8ca51e51) (w 0x5bc5b24575873a 0x664120824d1de2 0x15f41958f9f1da2 0xf3c1e88b230d86)) (q (w 0x15d426f8f1d073a 0x95c5e786f113fe 0x15d61ce83bf03a6 0x3bdc0d581ed1d85) (w 0x357a2c2c32d0662 0x161407d8b6d0562 0x16162ba82571c56 0x66461b816f17e5))))) (q (q (q (q (w 0x7d458d8ef71da2 0xe741e783d10d86 0xcc40f68ed08bb7 0x14c2350ce2b065a) (w 0x137c378862b0bb6 0x74c12b85750b0a 0x17c07f8129077e 0x370a02fc4b100ee)) (q (w 0x1de0d182b30b5a 0x142207fc2830341 0x24fc413845d08c2 0x16544978f471586) (w 0x14267e1857e8963 0x21641c4808f0f0d 0x22dc4798d9b110e 0x2c64551457591fe))) (q (q (w 0x221442b814d011e 0x34744234585916a 0x176e2f68c8b109a 0x211a352ce891f75) (w 0xa3452d884d1aba 0x134455045db8bb6 0x65443046eb805a 0x21c44a78d1d108a)) (q (w 0x2f3c43783d11556 0x25be02f88688f0f 0x176c3b689611179 0x27f46c885850fd2) (w 0x65c13f8aab0aea 0x2f3c56d83d1079e 0x30f22bac3bf03a6 0x16164b785750d4a)))) (q (q (q (w 0x21141bc808f1845 0x21bc78982050f0e 0x3ec5e7886510ee 0x72419582c50662) (w 0x64c66a83d48bb7 0x3ec2ed85750776 0x6940d181c90662 0xefc0e9805f0b0a)) (q (w 0x161612682bc8aeb 0x23fc45b804f110d 0x23dc68e888a8bb7 0xeec1e6478791fa) (w 0x29267d88bd493fb 0x284c188813507a1 0x16a47d786c319ba 0x3a247dd8ada9427))) (q (q (w 0x221482f887a94b7 0x2b0c3b68533108e 0x23c3a34a8d8dda 0x22f4446885f029a) (w 0x21823a3c27f151a 0x34744228a8d9e5e 0x21dc438886f129e 0x45455d4aa190ca)) (q (w 0x2c6608e8e749577 0x2dbe7b88311079d 0x277c23ac47510b9 0xc2c0a04b9191fa) (w 0x27e25cdc2f30092 0x3b1426b813f0956 0x15f48344bb1823a 0x296c36186f1209a)))))) (q (q (q (q (q (w 0x15d426f8b231542 0x74c02f8f6b135e 0x253c4584bd5877e 0x253c4224c0f91ce) (w 0x219443b887110de 0x214c60788e09847 0x1241874c0f91be 0x72458c83f10326)) (q (w 0x135c19884db090a 0x308c607811d17c2 0x2c6626f8d8509ca 0x2c64550cf131541) (w 0xefc0e9857517aa 0x312602f89af1ed6 0x1e1e48287871175 0x22044738d1d1161))) (q (q (w 0x1e1c27288df11c2 0x65c74087879762 0xefc0e98b191892 0x26bc2ba84df00be) (w 0x2e6a58ccbd51ed6 0x136c26b83f101d2 0x303c08e8ec517c2 0x137c6c28c2309ca)) (q (w 0x10cc52d4b9b8866 0x2e6c55081970f0e 0x26bc7b58bd51632 0xefc0e9857509be) (w 0x3ec5b6457580be 0x1e1e1ea81ed0662 0x5a24d7c19314b6 0x2db407d832d058a)))) (q (q (q (w 0xf524d7c9af02d3 0x2a860c98a5b03ea 0x1b43ef8e730a9d 0x34d465b821b121a) (w 0x108c0a080fb0232 0x16ec7298e2713c6 0x1b0486f8b1b0352 0x137c3618aa118ba)) (q (w 0xefc0e98b3f135e 0x86e2ba896f04ae 0x68c0fa83bb079d 0x1b0c62e8aa10436) (w 0x25bc59f89af09be 0x398210dc3bf03a6 0x42ec5be44239c32 0x108c0d28b6f0af2))) (q (q (w 0x95c4b78b3f0436 0x86e2ba83bf03a6 0x2c6c162804f1519 0x15e643288771e26) (w 0x1a941dd83091635 0xf541e882b10556 0x95c10d8579032e 0x18f210dc57500be)) (q (w 0x15e62ca8467051a 0x20342bc8b3f10e1 0x21d4422886d125e 0x1a9602f83bf03a6) (w 0xcc401780e91ab1 0x47476284db09ae 0x95c3c38b7c935f 0x86c352819319b2))))) (q (q (q (q (w 0x174403847878aea 0x10941f1842f08b2 0x3d40bb817107fa 0x27ac0a2811d1a6a) (w 0x7b40f983310656 0x11cc04f8b0103ea 0x1bc456d8b7d07aa 0x74c3c384df0326)) (q (w 0x15d466c86a5077e 0x5a2038c21b04ae 0x15e207ac07119b2 0x29bc42988dd1026) (w 0x1d9c19881d51dc6 0xb142ed8d2909ca 0xefc0e982571636 0x5a66c884df0aea))) (q (q (w 0x1d9c16284e51a51 0xf3c0f683310656 0x5a40d281a30776 0x33642ba821b0d4a) (w 0xf52038c0f500e2 0x64c7448b7d1d56 0x29242728b9082d3 0x3d426f89af02d2)) (q (w 0x33640388957137a 0x1a941df81d304ae 0x3c02038c5750436 0x22ec42e888b011e) (w 0x6a207aca4909ca 0x2820b4cb1b05c2 0x1e043a783db0bf2 0xe2c3428687069a)))) (q (q (q (w 0x16545fa88271252 0x2b820bbc92f101a 0x7ce430804f16ee 0x6541e98f131e59) (w 0x21dc4ab89bd03e6 0x7ce038805f10ca 0x2a5c15890330775 0x27f210dc3d107aa)) (q (w 0xd360d281a30562 0x15d412b8e810435 0x86e03881f3032e 0xf6e58d8e9b1cc1) (w 0xff60cb8e8915ea 0xd3458d8a1f07b5 0x65c10d83fd0bb7 0x1c42ba825703e6))) (q (q (w 0x23a44a7885480e3 0x7ce47588b311e2 0x215c42c85ed1c45 0x296442b421b90be) (w 0x26f455b83fd909a 0xcac07d82c512ae 0xf541bc81ed0662 0x1d32352c19315b6)) (q (w 0x1a9452d474d811e 0x5a612b81688d4b 0x25bc0388e810d49 0xff404790908d4b) (w 0x26f415683cf06f2 0x30445be478192ae 0x25bc03881a90f02 0x95c58d82c505c2))))))))) (q (q (q (q (q (q (q (q (w 0x86a3c0c5750d4a 0x24bc502880d011e 0x4d416286c31a52 0x7cc198832b01f6) (w 0x9fc15981f503da 0x68c1dd83d1079e 0x1c43c081f3834a 0x1e06352896f0aea)) (q (w 0xf441ea824902d1 0x1e040cb834d032e 0x5a64b785750d4a 0x23ec4798ed71b11) (w 0x1e062f68dee869b 0x23b4474867b1b0d 0xcc23c3c8eb11e2 0xf4409a82bd1896))) (q (q (w 0xc2436086bf079e 0x2c6c1ed830d034e 0x1c42ba825703e6 0x204e352816912de) (w 0x1d1c26f89af01e9 0x2c6c1ed8309079e 0x204c4ab89bd03e6 0x1c41df81d304ae)) (q (w 0x1a940b4896f0aea 0x1c40cb85da80e3 0x95c4b781690d4a 0x3d63b580718aea) (w 0x2a5c1d581ed0351 0xcc460883d107aa 0x25bc07a904d01f6 0x155453f407180e2)))) (q (q (q (w 0x2f3c4e58ac681eb 0x5a65fe81c905d2 0x24b4794874d10b9 0x95c0b48d6b1426) (w 0x3e7c4d2833083e7 0x74c03882571562 0x30f426f8b23077e 0x2c121edc0711606)) (q (w 0x65c5bf45758bda 0x2c0c4ef8b9114ca 0x23f447b892f1062 0x2f3c0f983db120a) (w 0x74c038896f02d2 0x220b4c257077e 0x4d43618ecb1962 0x282c19681f107aa))) (q (q (w 0x2ff477f8c791d9e 0x25bc0b4825705d2 0xb6c29041f380e2 0x4d408e86c114aa) (w 0xf54195833106ce 0x69427f8e19079e 0x95c2848a0b184e 0x236403883bf03a6)) (q (w 0x5a60b4896f03e6 0x21140f9c08f1a45 0xf441e7819504fe 0x3b2c0d443db8736) (w 0x142617489ff1396 0x15d41bc816510e1 0x1424439867b1926 0x21bc1ed88610a66))))) (q (q (q (q (w 0xefc0e98257179e 0x21dc0b486a900e2 0x11f4399416580be 0x11dc2948e4287b7) (w 0xacc77a81a88a13 0x21c40a381fb1ad6 0x1db42bc818b04ca 0x255c376880d137a)) (q (w 0x9fc422808f125e 0xe6c1e883cf032a 0x15e602f886d00e2 0x176e49787df0b6d) (w 0x1aa42bc88610a66 0x5a402f816510ee 0xcc44b988ce82cb 0x30f426f84e50ece))) (q (q (w 0x1c40b481651606 0x3f2a2bcc3bf03a6 0x13945b646a589ca 0x3ec30f81970ece) (w 0x1bc41968ecb07aa 0x95c1748c791d9e 0x5a435483bf03a6 0x1d1e03881650af2)) (q (w 0x34823a6cd6b0351 0x243a28f411332 0x51c6c8806d0316 0x29dc13f824d1882) (w 0x2a5c63b821917e6 0xb745058b030352 0x1d1c2bc82571636 0x21523a2c07102ca)))) (q (q (q (w 0x51c0c5808f0436 0x29dc13f8241152a 0x20344de81a918ee 0x1d343a2892f12ae) (w 0x1c412b8b1b05ba 0xfea3a2c1690af2 0xcc426d81ef0296 0x137c27280fb119e)) (q (w 0x24b46c88fe9140a 0x5a42bc80711606 0x1d1458083bf03a6 0x35cc30e414b82ca) (w 0xf3c1b283670bce 0x68c196833103da 0x3ec35287668bcf 0xefc0e98f9b0bce))) (q (q (w 0x15e43a3856102d2 0x1d1458080711416 0x95c315814b02ca 0xefc0e986f10af2) (w 0x25d4132414b8296 0x3c342338ac482cb 0x24bc4138ac31272 0x5a427289ac82d3)) (q (w 0x24ec53641698d52 0x160c5d78b528af3 0x1bc41748bfd1d9e 0x31845ed45839c56) (w 0x437c6c8824116ca 0x95c55582bd0b0a 0x52c71583bf03a6 0x310431545e780e2)))))) (q (q (q (q (q (w 0x2d945ed86f10a2e 0x15fc15e85850482 0x74c12b85830bce 0x1c40a58e2b077e) (w 0x36447858e0e857b 0x17442e78bdb21be 0x4d43618db91e36 0xf4437886a10656)) (q (w 0x7d40d181a5073a 0x74c4b781ed17fa 0x38ac15e82b3077e 0x23f215ec14b00e2) (w 0x21a22c1c85d1f9e 0x17c1e882bd032e 0x17e0a58071073a 0xf4436181350d41))) (q (q (w 0x139c4704071873a 0x119c443414b90e2 0x139c44042bd908e 0x14cc15e45d190c2) (w 0x217a2f3cac31272 0x179e2f38939214e 0x3af2352c67b127d 0xc4c06c474584a6)) (q (w 0x1d1e2a38ee281b3 0x1e23a6c62115e5 0x18a44be407982ae 0x1d9e377907882af) (w 0x15ea3b5c94119e1 0x384760457b834e 0x211e0d28f369027 0x2552429c2dd190d)))) (q (q (q (w 0x1bd45fa492d8e06 0x25563148e0c929f 0x38424b7c6fb1c45 0x25047e149738dde) (w 0x25f60d38c7292eb 0x169235cc7010d71 0xe9c5b9419f833e 0x269628b83728b4b)) (q (w 0x42aa4d6c6f71585 0x1bdc7b949af9282 0x1ce60d2873893c7 0x3dea099c1a50265) (w 0x1bd45b349eb8dfe 0x284e3048c1493fb 0x35ea251c3b50945 0x28240d44a1f80d2))) (q (q (w 0x23446f689289493 0xd344754a5b91aa 0xf845fc434d91fa 0x29b66f38493094e) (w 0x18e423385ed10ad 0x91c0d44a6f8c7a 0x2a36120822894ef 0x38c2550c65f0b95)) (q (w 0x19dc290851f05d6 0x2b160818ae09563 0x3a9a563ca0f12dd 0x6a2579c38b1582) (w 0x13fe124839709fe 0x3de44b6896b1bc5 0x944757496b8bda 0x2bd614f889292db))))) (q (q (q (q (w 0x4940cb8a1f0139 0xd941b382751d3a 0x3984195833105ce 0xf3c0d288930382) (w 0x379a57ac05f15ea 0x189c4eb4b1981c6 0xb9c0044b538382 0x42c423387e496cf)) (q (w 0x241447e88f710ba 0x39541fa47e591ca 0x5a25b7c2a516db 0xf3c1528b6f15b6) (w 0x393256dc05f1126 0x17b44ef8c8b0326 0x23f447b885d0fca 0xa9456d88e5120a))) (q (q (w 0x17c44983cf04fe 0x7343148ea48fcb 0x2bd42b187e515b7 0x29223f2c05f1126) (w 0x13944584a49843e 0x24e40c98e4e9163 0x1f925b7d0df1d32 0x1f9602f88931cc6)) (q (w 0x3ac25b9c0011979 0x1e1a579c38b15e6 0x22f25bfc8f10712 0x222433d8877158a) (w 0x2b5c6ca8073127e 0x255c4de88271caa 0x222649788310f0e 0x5a25c8c7cd0d69)))) (q (q (q (w 0x34546868889032e 0x277c419488986f2 0x23dc2f68d0d120a 0xde4444890511fa) (w 0xe6410f8eae9113 0x2b1443b4b9b8c4e 0x209c4de807315fe 0x1532039c92f12ae)) (q (w 0x21c4443853300a2 0x294457807311fe 0x14672a8ad716de 0x146028819716dd) (w 0x2364028819516dd 0x39c42b088891736 0x1f9457a805f1126 0x21c4562888680a3))) (q (q (w 0x1f967e0889280e7 0x146028888980be 0x2362024c41d0091 0xf420b4c2a502d2) (w 0x178a0b4c16913da 0x5a41ea441d8c4e 0xf5414c829f1e5a 0x5a6028805f1126)) (q (w 0xf52562caf31ced 0x5a456bc893054e 0x2ff2028c05f00a2 0x224c54388431db2) (w 0x1bc20b4c6f105d2 0xa945b7427184e2 0x2172579c05f1126 0x395457988fd01ae))))))) (q (q (q (q (q (q (w 0x35e02f8893054a 0x277c44582e101d9 0x2bcc48288bb0352 0xa6414f80d70326) (w 0x17c02881691126 0x65444140518796 0x35e49c8aff1276 0x1ce4708073116d)) (q (w 0x2142028c051079d 0x65449787df1546 0x21c2076ce55187a 0x23c20b4c8e11612) (w 0x3b40b440d781ae 0x1394450888081db 0x228627288e682d3 0x64c0cb85e702d2))) (q (q (w 0x238427285e682d3 0x5a60c9819702d2 0x23f447b89df14c9 0x24bc4188169120a) (w 0x1441bc80ed0326 0x14602f88931cc6 0x2ef2076c4b111e1 0xf541e8829f0532)) (q (w 0xf444f386f082d3 0x17c449805107aa 0x2d3c19540519112 0x277e02f88928bcf) (w 0x279e2b7801b1929 0xcb419882dd1f39 0xdb257aced315e7 0x3ec1358397189a)))) (q (q (q (w 0x270c16e832d0656 0x87404b827486db 0x48408f81c10012 0x3b4c0cc8af50352) (w 0xf3c1cd839707aa 0x41fc13a436d86da 0x277c1b6805095eb 0x277c7698f9c86db)) (q (w 0x3b1408e833105ba 0x35a1b6c05106da 0x165453740d79222 0x35e497880d01ae) (w 0x29be4598b7f1105 0x1194009867d1929 0x198c58f856f0bde 0x15544b7863d140a))) (q (q (w 0x23e44788ea710be 0x12ec07d80d71206 0x20f43f8892f101a 0x119657e8817069a) (w 0x23e44788ea71d2d 0x6ac06bc0d71206 0xb141a684650662 0x205c152827f00a2)) (q (w 0x119641e87f115fa 0x15bc20287b307d9 0x155449e808d19de 0x23cc4758859116e) (w 0x281441e87f111f6 0x6ac06b8b0996e2 0x1194196832b01f6 0x1fc44ef82a50976))))) (q (q (q (q (w 0xdb4028827f107a 0x11963f3896e81af 0x15bc481855511f1 0x2c24232c59508ca) (w 0x1e1c19681ab01f6 0xf441bc830913ca 0x203441887f101ae 0x12ec4e1892f107a)) (q (w 0xdb44ef82a504fe 0x15c206bc8d900a2 0x6ac19380e9172a 0x2c261848e6105e6) (w 0x6a457083ad1109 0x1a1464a4b4f916a 0x2e0c369843b0802 0x1a1600a85ed14ca))) (q (q (w 0x2d3c57083a91109 0x15c45028685116a 0xcac07d81ab0382 0x12ec2ca8b09065a) (w 0x24bc41886ed128a 0x1a161bc883d0fe2 0xcac24b81ab1f6d 0x155416282cb1886)) (q (w 0x324c36985f30bea 0x3b5c479834d116e 0x1fc43c3868511f6 0x2bf441e8831102e) (w 0x179a342c379125e 0x155441e87f11612 0x23fc47c88f11d4e 0x165c4ca45e79206)))) (q (q (q (w 0x1c240d5856f0b32 0x1a0c34084370402 0x200436986d70b8e 0x17b42aa88310fe6) (w 0x22ec47b892f1eb6 0x1a1448088fd11de 0x277c1e783790bce 0xd322f3c05106da)) (q (w 0x205c3f88a6f08ca 0x2bf441e880d1062 0x9fc4e18e89125e 0xcc40d58ec5058a) (w 0x179c4ef80d7023a 0x34a2232c36d00a2 0xb1423281a91d12 0xa7c14c80d71d8a))) (q (q (w 0xdb402889df0bce 0x1b4c33c8da481af 0x179e1e7837908cb 0x1442f6896f04fe) (w 0x1b5e6a089c28d0b 0xb147ba47878abe 0x22542584a6f9d8a 0x2c22537ca6f1613)) (q (w 0xde4537888d0326 0x22f43c383d5079e 0x13cc57f4a6f8cb2 0x3b14162804e9613) (w 0x2a8a027cb0910de 0x654437885709e6 0xf5402788850326 0x29bc34288b50f0e)))))) (q (q (q (q (q (w 0x2034418805f1126 0x157c028892f0fbe 0x35f2027c0d706da 0x1a16102896b070e) (w 0x9fc34286d71125 0x200441885e70cb2 0x17b4376892f141e 0x23c445988e91eb6)) (q (w 0xdb42af8051009e 0xe24232404f81ae 0x224c1028d7c88cb 0x1a163c389de8bcf) (w 0x245c38d819721bd 0x221c47f8aff0a66 0x216452e8f468daf 0x1b5c0c98195122e))) (q (q (w 0x144027868507aa 0x119c422404f81ae 0x1194445468589e6 0x122c294906288cb) (w 0x119c13f871b079e 0x23f40ca885d0b06 0xde413f85e68b07 0x160c1e883d502d2)) (q (w 0x3d6c50786ed0bda 0x20c423288bb11fa 0x17b445d8051125e 0x13c48288fd11ee) (w 0x13e1b6855f01ae 0xf3a028c1a520c9 0x1f3206bc3ad0532 0x398c4ef416996f6)))) (q (q (q (w 0x122c28f404f809e 0xeb61c48fe486db 0x13c232ce7113bd 0x2ac441a8b38809f) (w 0x222402745838916 0x3c6c1378a08809f 0xa7c5a9426f873a 0x38aa2bdc57b1492)) (q (w 0x277c2bd86f104de 0x9cc195426f809e 0x9bc37882e912a6 0x13c1ce89df13b6) (w 0x15ee5b48b1a84df 0x9da2f3c3ab079d 0xa941e746d79c42 0x1440d48b6d0756))) (q (q (w 0x9bc4ef804f1cba 0x139451f88dc8f0f 0x14b40458712908b 0x42c40c5810f0212) (w 0x2174271814d15c2 0x22e47288bb1116 0x22c272884511c1 0x6a41d583cf04fe)) (q (w 0x1e1c0cb819307ea 0x283c4ab8989137a 0x13c72e8051107e 0xfd2045c26f13be) (w 0x270c1e74787832e 0x255c4de88990762 0x12c446e47878f0e 0x1964363878711ca))))) (q (q (q (q (w 0x1ca3c3c55f208e 0x437c4de8195032e 0x1ce3c3893912ae 0x2c323c3c8b11175) (w 0xb141bc87871b32 0xa7c0e0832b079e 0x39540c98e5d0352 0x398c2af904700e6)) (q (w 0x277c137804f0116 0x26cc72881a880e7 0x1cc4e989df0117 0x39740d44073809e) (w 0x179c15283f48f0f 0x9bc0288e5d0352 0x2ac21fac04f13be 0x14a486f81950916))) (q (q (w 0x9bc1fa8ac31272 0x277c0398e630abe 0x22e4e9808a87eb 0xfd602789df07ea) (w 0x11dc0d5881b0ccd 0x3b1426b8331058a 0x21942aa8595023a 0x206e45c88b3116a)) (q (w 0x2b842aa80fb1785 0x137c6ee887310de 0xf940d589f4908b 0x474442c4db0662) (w 0x3d1421b8c949163 0x15b42b786850036 0x21bc4228555032a 0x12ec2ca88b110e6)))) (q (q (q (w 0x13bc27584f309be 0x2bf43ff8957137a 0x6a225dc83d0fe2 0x135c72e87911eee) (w 0x12ec488811d1d8a 0xfd426f84f31036 0x277c0398e6300a2 0x29fa25dc26f009e)) (q (w 0x15ca342c1470a7e 0x11dc1f286671452 0x3caa40dc4d709b6 0x3ec08e8b710d0a) (w 0x1ffc40b87f11036 0x255c57e883d137a 0x23bc48088f70aaa 0x1cc731826f0976))) (q (q (w 0xfd426f804f13be 0x270c0fc81a884df 0xfec72e8f55082e 0x1d1c48384d7064e) (w 0x9bc823848b1a7e 0x277c0398e630abe 0x9be1fa84df009e 0x24f40d4904711f5)) (q (w 0xcc41f281ab0382 0x245c08e84db1cba 0x137c2af88eb11e6 0xfec137808a87f7) (w 0x277c0398e6307ea 0x13e2328889009e 0xdba039c2e71e45 0x22e768832b04d6)))))))) (q (q (q (q (q (w 0x86e2ca8a3d0435 0x86c478857911d1 0x9be2aa881a8437 0x3cfc13c8b751bf1) (w 0xfee04b8fa487eb 0x209c43985951aed 0x13cc4888895122e 0x104a232cac5125e)) (q (w 0xbac08f8675095e 0x275225dc48f1966 0x47c69e4579823e 0x21161a58b608d0b) (w 0x2322444c1ef03a9 0x98a458c8cd0d4a 0x22c446348e19b26 0x1a9443948b19186))) (q (q (w 0xd2c438887710da 0x19ec49446a59162 0x21c443b886d10e6 0x1194497834b104e) (w 0x13c72a88b11caa 0x2ff41398adc9163 0xba45438ddb1086 0x157c429884284e7)) (q (w 0x3e52421c2e915e2 0x22c437882730fd6 0x21a41c08f8a84e7 0x1e4c45f88af11b6) (w 0x13c13987eb925e 0x1a96352846484e7 0x11943dd82ff1f41 0x21cc433867b20a2)))) (q (q (q (w 0x13bc44a89171226 0x224c35284f309d6 0x17b43e64853809e 0x13ac44a891710de) (w 0x20c435886af09e6 0x24bc23286a5101a 0x1194731885288cb 0x57c4214465809e)) (q (w 0x119425d86a58012 0x13c3f5427384e6 0x209c52d427384e6 0x33d441b4465925e) (w 0x2b0c7c88f8916b2 0xcb23e6c59b0977 0x1fae08e84d717ee 0x233446488c10cf6))) (q (q (w 0xd24749863890a7 0x24b417f845d0d62 0x214c145905112ca 0x13bc27584e509be) (w 0x24bc40687931126 0x214a458cafd102e 0x22c2429c4e509be 0x1fac13048b1809e)) (q (w 0x205c4588ed711f6 0x119426f827315fa 0x19ec2f68b908fd7 0x233446488c50b2a) (w 0x3c144b748b19186 0x19ec3c0894f11da 0x1e0627784eb0d56 0x16543ddc5ed0f75))))) (q (q (q (q (w 0x23d2472c8dd11be 0x19923ddceb10f76 0x135c23b87bb20f6 0x13dc3c088e5023a) (w 0x20343c984e509be 0x1e0657e8817125e 0x23e4137c11d04dd 0x1e0447889031142)) (q (w 0x137c0278e631162 0x20c4413880d09d6 0x1fc457e8817125e 0x11dc6224781907a) (w 0x398c08e84d711e6 0x23ac76b88fb04c2 0x119426f87eb0f02 0x282c352426184e6))) (q (q (w 0x22e2232c27304c2 0x1abc33d83c50702 0x1b3c63688b28d4b 0x2b0c40680ed1fe2) (w 0x22fc32c892f20a2 0x11941308893009e 0x17b40f18ac68d9f 0x23140bb8a1b1eb6)) (q (w 0x42520bbc8c3119a 0x118414a829109ee 0x2b0c7a38bef0f26 0x5dc07688af125e) (w 0x4a418b86cf1cc6 0x9cc23282610cb2 0x56464640ed809e 0x241ff83010862)))) (q (q (q (w 0xa0461684bb1942 0xf142948887050a 0x2b0c57f8bef09ee 0x24bc3c983810cb2) (w 0x224c45b86ed0e3a 0x1d40604177862e 0x2486f8191012e 0x116c443827f185a)) (q (w 0x3d1c57f8bef0a52 0x23fc45b81771586 0x9cc02780ed118e 0x233a03ac26108ca) (w 0x1d426f84e5179a 0x148a03ac27304c2 0x157c0378aa50dba 0x306578837106ee))) (w 0x3b61b983a50e55 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(27,14966702233),(33,954875282531164297),(36,72846562074686396581355654),(39,1117014766332076160),(40,1089973376687399081),(47,106115154051119),(56,626472924070831977511016300697),(57,118210050842771),(58,5111781310923742174502445749633145),(59,76171219038350535688724649),(60,102815948316811),(62,544997681681326127),(69,56826413428427188916813992),(79,11678122127),(80,1657386792527913033),(83,139104395731117),(84,4612104892779514535976),(85,9335174031759029797016),(86,103366643867826),(87,1121530462466654360),(88,9335174020212412817560),(91,16913399937),(96,5132051338104391136555907715121291),(98,7969817691493806317718),(99,1085473625216540847),(107,106114617548957),(108,134700644655253),(117,63475173277808086433841299),(118,9334894775044075225242),(122,7505387898412310108050120418091111),(127,14905478146905801613352),(130,38690090808156164995727385),(152,76472675473257231524511897),(153,9335174024610325127337),(156,4722659249833927426065),(157,106114952986769),(165,1080981568514555993),(171,1044962122311065775),(176,8486502191235264340118),(178,216198623455821838),(180,4237642504136466491769222900821201007961079848),(181,8781438404139701903502),(188,121508719665298),(190,76171514087164425658622131),(207,911232676960712175905661231149),(208,222104838832168),(215,31131758528153741401669642),(221,16322417233370934451429382),(223,6125540256393235927987932551790632),(233,1004403330808021039),(236,8633923006042299809964),(240,891425031574052344718489616454),(244,4722884429816101527578),(249,824229103774588945),(269,61149599567608199878102809868120236080),(274,576486593645559822),(283,47189460052425859839010432891090083866),(285,100617059377302),(287,9150404801458388541468),(311,61484056457401133789705076231845535847),(312,122057670385831),(343,9187564047073665196177),(348,8781492448434943303822),(349,139101979648157),(350,1080949682140225564),(351,1080969475564880016),(352,8634112159971199967296),(364,34456378341592113233592338),(365,9298262516566905512115),(367,100617462005907),(382,921139219441970303187357958226),(384,8855491099955487432747),(391,65289927314005407328051336),(394,1139545409590984885),(417,11806492703664504217625),(422,7505115550093248009750285254524978),(438,1094496770007425226),(453,576527279736946744),(463,8781708637711677890730),(470,1414199006430904349),(481,11806479192865622130736),(489,106114483200145),(493,284752506234634821820496297990),(506,73451025160138496763117707),(509,8781708621766947119243),(510,579412158749408835878772924432),(518,11585379519488806314010),(519,127243279833567804797796360),(521,74961592138866218084008086),(525,16711819465),(526,1062978719843737770),(529,623997044361407791257596911796),(537,1089998115900416169),(539,1630361895557636173),(543,139100905865373),(545,126456051392551),(546,34456525915544701768908806),(550,111611974123661),(554,8154384215269987958920),(555,1139547057717362845),(569,16107839632),(570,9150233649283077120092),(591,1116992773347090489),(593,9335137999660925690013),(600,38690201565196648218157144),(601,6235720156976914792593),(604,9335146994218279608473),(605,316950432235871559419555078184),(635,1441220608355999797),(639,76171513983568989845381297),(643,136354006220952),(644,999901932150300755),(662,224306613780509),(664,16644243545),(673,8523413698179507732623),(685,8276109519629990815796426610901030),(698,4722929496602325114972),(700,999917878961954963),(701,1035928531555983534),(703,72846267003352858871840936),(705,5111781311830288965278423630405788),(706,8855504605810728960144),(722,9335142494467010289821),(725,9298244509318174605513),(731,1585403418477854812),(734,138554573144173),(744,963856092365529116),(749,136349643440220),(755,139101174407344),(766,33853944816841031007174696),(767,61147003124512628533347499552801423432),(781,9298248954636302745656),(794,4722911480552870125624),(804,9335115473417257050290),(805,1116994972370542650),(808,8892402627796626964589),(814,93696068076206599713513494),(822,1116998270905163831),(825,1094498966950027442),(834,8486502191233452105862),(837,106115020095645),(838,921139219441970303187357696050),(846,1121531011081502901),(848,9334921798841735151766),(850,6490970292367322201295779583959105),(860,508963938403483665),(870,9335151511563211866289),(875,71939720181063231424790694),(885,14564253847),(886,3539072),(899,213856219643910),(900,1089975026156232870),(901,216055242899462),(902,218254266155014),(903,213308745809960),(904,222652312666118),(905,224851335921670),(906,224853617901608),(907,3449143),(908,37783101309046965024546833),(909,8590688336),(910,3547451),(911,1121528812863652044),(913,9187528003982458257580),(914,7674638246272312606736),(916,9335115454173991379099),(917,9334894775044209442970),(919,3449113),(920,3514649),(921,2139948428184489377798),(923,34457485285851971472023562),(924,9335174016363987919017),(925,3514653),(926,576522879072960529),(927,100617059246215),(930,130302598029450),(931,133605160050823),(932,2351232),(933,216057524879400),(934,1085494518957400233),(935,220455571390504),(936,824251650810200202),(937,3187043),(938,8228094636420488282251),(939,162181455118376),(942,3186987),(945,556754126814246795081845493647221792817196),(946,76473524293741835720483018),(947,1004403334030155911),(948,100617260572810),(949,1139543762806513837),(950,3547439),(951,3186995),(954,1085496717980688557),(955,576511335207223318),(957,3547447),(959,36270136028414079079350296),(962,1139543211641249949),(963,1139516820677845160),(964,1418697662014439474),(966,13208332681418425950255),(967,3350845),(968,136355885244595),(974,3547457),(975,3187015),(976,3099395317538511470598),(977,3219787),(978,218258695880776),(979,3252563),(980,222656742391880),(981,224306009833544),(982,3285323),(984,3318087),(986,3285329),(987,3318099),(992,102814740201606),(993,11806492703664504242205),(995,3187027),(996,8892402621749313249456),(998,21270183533372338035516448601314549800),(1000,3383639),(1001,3449175),(1002,3514711),(1004,4575211411229903487004),(1006,36573880323514957748928556),(1008,8781474434036165386382),(1009,1089995916877160617),(1010,16175054894),(1011,131957099831405),(1016,3449191),(1017,3481959),(1023,3416427),(1024,3481963),(1029,1053958323832209555),(1031,792358097817877920941605396536),(1032,70373106745400),(1033,103366643605651),(1034,9187397371002539376776),(1035,3416435),(1036,3449203),(1037,61484056457401133789705074582578061410),(1040,3506241),(1042,136351656190009),(1044,4722911482202406191160),(1045,576522881958805552),(1046,8357145077019869316715452056477752),(1047,12550627462),(1049,576529479028670524),(1050,133605831188693),(1051,70373106745392),(1052,252231819058167830),(1053,576529479565672508),(1054,3440768),(1055,3473536),(1056,576509136654188566),(1057,623996742166801316111747072139),(1058,36574175471422335386771481),(1059,1135044011537260713),(1060,114857251103395483231158332),(1065,61481906571502560824234543372699377728),(1073,9150404794861318774800),(1077,117659959230487),(1090,7261652348774667903998045014859879),(1092,1035923583015133318),(1095,819750799357165583),(1096,1966209),(1098,1135043455740772441),(1099,136354408366169),(1100,1288131758479573079),(1104,1135024762164027481),(1136,11142698173774585741350),(1155,133605160050886),(1156,14832836817),(1157,1360113478899417105),(1158,3383583),(1159,2629919),(1160,1117019161626460249),(1162,68723839205405),(1164,783720353071489158),(1165,6493974569610130817105),(1166,3449209),(1167,3088705),(1168,1117012018828288152),(1169,1094503917571219657),(1170,119311441690777),(1171,3383599),(1172,13872496542763753201752),(1173,9335174031211019157671),(1174,1441214007528063023),(1175,3383424),(1176,11437499272096421175318),(1177,6899906535768945041547),(1178,576527280542253112),(1179,1837530776347484185),(1180,8590655568),(1181,1080990364070625361),(1182,4722884455657577693222),(1183,544999334170386520),(1184,139104932995265),(1185,3022976),(1186,3547423),(1187,1058448728514674830),(1188,37480722275684918531293224),(1189,11142297321521979711530),(1190,9187437903399454187670),(1192,9335156013510417530907),(1193,1094478076094898346),(1194,127005875372207),(1195,3506304),(1196,211692274780913678),(1197,8855139778499468304443),(1198,71335294344913888814252206),(1199,8191322754810400415879),(1200,11142315338119512449038),(1201,911162559004888571988586995760),(1202,15200662114419358572592),(1203,1094477525801844870),(1204,11437526296992653131814),(1206,623994324130726197704858771626),(1207,13577348635934797389872),(1208,1085496714558021771),(1209,1004403334030155942),(1210,1121529364297031849),(1211,157233853964302),(1212,139104596893867),(1213,1139543212648366288),(1214,9335169527061702738093),(1215,136904768675993),(1216,9335137999664885547210),(1217,9003105606937009897652),(1218,3121505),(1219,1121530463808848073),(1220,3514721),(1221,2892097),(1222,3121473),(1223,10537361542),(1224,3416379),(1225,2580767),(1226,3099395317540793450536),(1227,414379548592275504),(1228,3481903),(1229,3383607),(1230,316949224343213723158590046230),(1231,842273747042107549),(1232,2629943),(1233,38688024552122086167093270),(1234,995407130697097386),(1235,1292563883072208918),(1236,1121529914053157045),(1237,396364600662245398),(1238,8389361752),(1239,9187564047072390119593),(1240,8781442908839042203787),(1242,16980353224),(1243,1117010367546597430),(1244,188572150399041),(1245,3416445),(1246,3514655),(1247,136905573982361),(1248,8781708649255677567146),(1249,106114953126063),(1250,213310893555784),(1251,139104933011672),(1252,103366643761291),(1253,106115422896301),(1254,1121529912374952103),(1255,1139516821147631770),(1256,103366643826827),(1258,999917878961684627),(1259,8781708627814328426662),(1260,1062978718233223343),(1261,132504104698031),(1262,1139547611231699122),(1263,106115154428032),(1264,1139547611231748312),(1265,1292669990642352188),(1266,103916131229862),(1267,7261360160768925175141195842125895),(1268,396364600662237198),(1269,66524816007216),(1270,8523265060698026549423),(1271,1044962120432017583),(1272,1040432130981970062),(1273,1134992872366907451),(1274,13208413754460270542886),(1275,1139547609419579561),(1276,116560246309013),(1277,7563885732483294199948),(1278,563012083009585200),(1279,8633945524040772264110),(1280,74962293218737005958398120),(1281,1035930179346415643),(1282,8590114830),(1283,16644964481),(1284,869297544702107818),(1285,102816619372691),(1286,1085498366644265136),(1287,3481969),(1288,777502516148493539412450148399),(1289,76473229078266168074403995),(1290,842261651407437968),(1291,93698687838172068329078806),(1292,118211661627592),(1293,4722911480553876947000),(1294,4722929499349694554172),(1295,599230082293161386320573096075),(1296,1918659564040838266886),(1297,32340684347767820887670790),(1298,11142315338119445266446),(1299,14966521945),(1300,100615380688935),(1301,13651153631026661179442),(1302,71939720181062681064751242),(1303,1135028616293875868),(1304,1116976274834137143),(1305,3121467),(1306,8892402629995381784720),(1307,136905507012789),(1308,1139543212648317098),(1309,111834973357709642949214290),(1312,1139544862318485724),(1313,1139532765609935048),(1314,999917328333758611),(1315,1445686270402904086),(1317,1139514068408639576),(1318,999920077649698963),(1319,1071960626908471438),(1320,9335169527061367455956),(1321,11585073225236054728730),(1322,1103514963975757970),(1323,13355960682153647882282),(1324,4722848401019082522671),(1327,138546586230899),(1328,1139544860908855483),(1329,13577871088677286715472),(1330,14020088508102268911676),(1331,102816283836459),(1332,6899906536868389470346),(1333,133605092835482),(1334,73148646162828336496263306),(1336,7084252354570109820987),(1337,999917328870465671),(1338,8191349782456284315798),(1339,130304208887976),(1340,134704738697353),(1341,15906463915),(1342,1053964373361049804),(1344,136903694131305),(1345,120959836307539),(1346,1914056233065988110),(1347,16040878255),(1348,17833685210871661313736710),(1349,136355885326525),(1350,1053939631262097546),(1351,1139543211641364653),(1352,13208990287230585815078),(1353,1094477526070542490),(1354,869297544030929050),(1355,12953428128),(1356,1139543212648243404),(1357,1121530462131003561),(1358,3099395317539249807366),(1359,4722830383871055749134),(1360,109412029908191688335450154),(1363,1094496769738989718),(1364,1139539913240846490),(1365,16175128798),(1366,1094498969164882074),(1367,999917328870744214),(1369,122059885224090),(1370,851278746333962378),(1371,157233317068817),(1372,1094498968359362743),(1373,100617461899411),(1374,106114214764689),(1375,4611978784842115661838),(1376,563016481593032760),(1377,8590688344),(1380,252231819058135054),(1381,589329584920792334981152489639),(1382,1666466566462398514),(1383,7505387856700126030729720984199195),(1384,13873055053439984148568),(1385,8892402629997260972201),(1386,13356005721448725102666),(1387,132504104468526),(1388,9187564047074940551344),(1389,74962256293718160435437736),(1390,134702725243050),(1391,157788509241424),(1392,157234122432534),(1393,70427603630808318149271692),(1394,1139541563380875469),(1395,114852565094406983399596124),(1396,1071985919098437771),(1397,544983389170769934),(1398,576509136183967766),(1399,61057026490673648194666635),(1400,8966176068551893532811),(1401,842273747377684630),(1402,6494042137350181486614),(1403,14832107608),(1404,1035925232752582790),(1405,576509136654090262),(1406,3408000),(1407,70377133506589),(1408,100616656593031),(1409,106115422724249),(1410,576529479565672540),(1411,12282380423),(1413,576509136654090295),(1414,576493741612089370),(1415,576493191252230170),(1416,8486502191785355919560),(1417,576491542320398358),(1418,999917878962176135),(1419,11437526291494759424041),(1420,8634076110285876387978),(1421,1035928531555958952),(1422,157236001693722),(1423,13208413754460270772294),(1424,133605830877331),(1425,136904701575337),(1426,1121529913046130869),(1427,136905573966035),(1428,8781695141208057888968),(1429,1121530463808970968),(1430,1139547611231781084),(1431,1139547611231781064),(1432,1080992019110232231),(1433,284752506234715910802440798214),(1434,1121529911972389045),(1435,1058467972988420301),(1436,9298276039463033012434),(1437,8486371572000851640494),(1438,544999333566283856),(1439,16175161566),(1440,999914579554689163),(1441,75264118773201901591347400),(1442,139104932831445),(1443,1396163716999209010),(1444,139104530301141),(1445,869297544366366874),(1446,1121528814205984976),(1448,11806425149669825175577),(1450,9335151511563212128460),(1451,1842129483595890698),(1452,1842040971433844776),(1453,195164521971718),(1454,1053937981860438159),(1455,70373106712624),(1457,12282150963),(1458,1139540462862344379),(1459,842273747645841542),(1461,122060555894867),(1464,8590147606),(1465,17531416866987303042629638),(1466,8781442908838840983698),(1467,12281339927),(1468,1666466560019808338),(1469,37783101318056363772248104),(1470,8855306445777454497936),(1472,1666430276203339874),(1473,563012083009781840),(1474,139104932790485),(1475,76473745650166570851860680),(1476,1139547610761756872),(1477,157240565358647),(1478,16711876725),(1479,14161469587),(1481,157242377297934),(1483,999917328870269063),(1484,139103053611165),(1486,37480832969660159670714408),(1487,113652604392412726822567977),(1488,1139539913509281979),(1489,1085494518957662409),(1490,9187550532427432255689),(1491,1085498367919333552),(1492,36271648864101102147436584),(1493,1139544311555875029),(1494,8191327264457341984921),(1497,1139540463063752892),(1498,8744815161660094955674),(1499,106115422691473),(1500,111838108835827811588161620),(1501,132506923581645),(1503,1135024764043100249),(1504,132504104444049),(1506,9003105614086855344295),(1507,16175128791),(1508,1949911),(1509,1094492920508293259),(1511,15772475614),(1512,1058467972988231819),(1513,1058466872805515403),(1515,1071983720075436198),(1516,76473192009122789901680778),(1517,1139516821147566234),(1518,4722780862419714064406),(1519,103366643826845),(1521,1089975025887764626),(1522,8929066404872709161106),(1523,8191327264457543041159),(1524,1139543212648243401),(1525,76473745663672971284521112),(1526,8929224051753341321418),(1527,68723839295536),(1528,896335691943013594375553638498),(1529,1058452027854921882),(1533,73148646162831639058219212),(1534,133603213631654),(1535,14832697501),(1536,32038452888361113923944458),(1537,13651113095329265180691),(1538,71939646596776408078729384),(1539,1139544862318362829),(1540,16712106073),(1541,98967926169768),(1542,136905372664009),(1545,136903762043084),(1547,136905372786904),(1548,13651712129607257571410),(1549,13651712129613700161634),(1550,8781695141208057913558),(1551,136903761952921),(1552,108203104088588605979025455),(1554,10134487066),(1556,136904701575369),(1557,11806492736650255753272),(1558,1094496770006950035),(1559,1441220604597854256),(1560,13208990271837423026246),(1561,1139540462862344349),(1562,139104932921525),(1563,1139539913106481325),(1564,1139547609687875765),(1565,8929066404873044705419),(1566,138548935131224),(1567,8929070911221921120426),(1568,1090000867967975594),(1569,576524531696156754),(1570,4722888963655520280658),(1571,108208048433055081739894822),(1574,10402922518),(1575,1139540462862180509),(1576,1139539913106366621),(1577,136905372663977),(1578,1139516821147631786),(1579,5111783788315420822729688700616904),(1580,1085498367650693201),(1581,119311374540951),(1582,136905506881717),(1583,8892393620597372199057),(1585,139104597278893),(1586,157233853972505),(1587,130307027779789),(1588,1139547611231625431),(1589,127005875183751),(1590,111225640025577860217970735),(1591,1094478076094898330),(1592,53199119357155448965939336),(1594,9335174031211086110920),(1595,106115422879917),(1597,819738705199775883),(1598,9335174031211019157681),(1599,76171514199768713013887148),(1602,1842129483596013582),(1604,134702725243034),(1605,508966137426739217),(1606,999910181373714586),(1607,9335169526511544508630),(1608,76473708738656327737770163),(1609,563016481593065532),(1611,9334921799390819786904),(1613,1842034374364004401),(1614,13208413748962376736809),(1615,157236001693710),(1616,6368958884011645846577117779017768),(1617,1612398074985767010),(1619,36272091640008665385730100),(1620,121510599155912),(1622,139101174456480),(1623,63140926257734053179022696360545189960),(1624,1094503914618151051),(1626,1121529913046376658),(1627,157242646298646),(1628,136905506963669),(1629,851282596369686674),(1631,15200693644017212915800),(1632,9335169527061703000269),(1633,136905574113449),(1634,626472622208523650349258932396),(1635,85770296107069),(1636,1135044011670864000),(1637,139104932790453),(1638,9335174031760506552529),(1639,252231819058159630),(1640,576493741612023834),(1641,1950089428668301334),(1645,1135041812513890484),(1646,1135044011537268916),(1647,1630397080600928354),(1648,15680781871742624333872),(1649,32038674276311596202786826),(1650,1135007172125237302),(1651,846779546028163211),(1652,1058448728716075162),(1653,37783396483989687744757812),(1654,1089954680828477532),(1655,224854087524358),(1657,1747432393037717551),(1658,1819489987075645487),(1659,102816485294234),(1660,76473450479738993033724076),(1661,9298276039463033053394),(1662,8781442908838773792903),(1663,1058449279075868826),(1664,1094503917571219669),(1665,8892402596458196713614),(1666,1139544860908757171),(1667,139104933011688),(1668,8781695141208057569449),(1669,1094478076094881962),(1671,9335174031210683621558),(1672,1121529913046163637),(1673,1040428282691272873),(1674,106115557187752),(1675,103366643761299),(1676,8892402629995650326701),(1679,1139532765609918618),(1682,1103514961828012178),(1683,9150670557827942441133),(1685,114912589840528),(1686,999918428382363802),(1687,623992811276126011666770133146),(1688,9298023808193931911324),(1689,6899906535768877908119),(1690,98416425255046),(1691,8966135548799832473746),(1692,114852675792886373519163437),(1693,8486502191235264069766),(1695,133605831139506),(1696,133605831139509),(1697,18438037404183536125165574),(1698,8966135551548611543186),(1699,562985691509047338),(1700,127005875363990),(1701,8892402627794479456427),(1702,71939609680754869359984774),(1703,73147133372170714242826386),(1704,1135039063399309484),(1705,8965959893569615552647),(1706,1040449725651321031),(1708,599232499111764944048062873734),(1709,13651113095330943262802),(1712,164380478373928),(1713,1878064824006098994),(1714,576487143736950822),(1715,11437499272096421175334),(1716,2031745),(1717,132504104689837),(1718,213858971246598),(1719,1049460773398061206),(1720,134706416558269),(1722,1071983720074961031),(1724,8523395679932774949014),(1725,599230082293228958457462407307),(1727,1089992620221554834),(1728,9187564047074940698790),(1729,11585118260682304167978),(1732,13651113095330943262770),(1733,9335174031210079281335),(1734,9187564047075276095689),(1735,1071985919098724522),(1736,9664061455),(1737,105560699969583),(1739,1540279456911474743),(1740,12483526683),(1741,1080966175620202523),(1742,1585337445967921181),(1743,1085496717980573866),(1744,391843957598208014),(1745,13577366650333306880080),(1746,134156727894231),(1747,13577668391508340703279),(1748,35738087718941),(1749,1058442130840731787),(1750,164378196393990),(1751,17531121683048928624328710),(1752,1139516821147066461),(1753,8781496958631842013354),(1754,8781496958631842013357),(1755,8781492448984833540251),(1756,9335169527061367193780),(1757,8892118868581959295122),(1758,824256600088977543),(1759,1085464278964977830),(1760,1135037413930442924),(1762,8781690634858845749382),(1763,8966189605742276296870),(1764,8966189605742343676070),(1765,76473487157030168680571050),(1767,9335169510015111635099),(1768,71937949244090909535092874),(1769,9335169526511208620205),(1770,9335124487216131694765),(1771,1139539913509036205),(1772,8781492448434943377550),(1773,1099011915781652655),(1774,1116978479696125980),(1775,1085494518353567920),(1776,1139543212648366256),(1778,73450730043779953600913542),(1779,1053964372689502346),(1780,968374537145409671),(1781,1089998668676251814),(1782,138554706436213),(1784,9298248963432396005392),(1785,16175194339),(1786,1139547611231781052),(1787,8486321992267675230262),(1789,106115422920864),(1790,9335151511563211866284),(1791,626471413208682846405227020459),(1792,1139513522210095274),(1793,8781708649256550097071),(1794,67103352950441142543122578),(1795,96217066512527),(1796,6494042137350181625991),(1797,788223404620783751),(1801,139104060244156),(1802,1085496717980590253),(1803,1121530463741853863),(1804,76171514204273412018700455),(1805,1058467972987986059),(1806,14295900304),(1807,1067475718978773158),(1810,175926223011896),(1812,139100771664029),(1813,139101174456496),(1814,1121528814205984944),(1815,1139532212565377168),(1816,914332989407846546),(1817,1139547610761617589),(1818,1139547611097538781),(1819,14026801244),(1820,1139544861982597307),(1822,139104597115068),(1823,1139544862318485692),(1824,132505379938449),(1825,999920077649698973),(1826,1139544860908757149),(1827,13355929156955920621615),(1828,139100838273117),(1829,16913465473),(1832,106114617516192),(1834,136353804386393),(1835,14362542169),(1836,134702456807590),(1837,8597218688323234226386),(1838,139101174358189),(1839,1071953480082833547),(1840,1089973376687440038),(1841,15772401839),(1842,118761685827734),(1843,1071984816164249742),(1844,76171514199768713148104873),(1845,1121518367436062921),(1846,127557711364185),(1847,8634098642579275219111),(1848,15503966383),(1849,122059884806237),(1852,1103511113872875695),(1853,1085473625149415592),(1854,132504104632497),(1855,1085498367852257450),(1857,106114953126033),(1858,7969808679346547925128),(1859,119311374590104),(1860,106115020071065),(1861,106114214731921),(1862,1080994218401956011),(1863,1697181528371671154694),(1864,102265051635847),(1865,32946327979816186408239144),(1866,8781699616766715854990),(1867,13208386729564038815782),(1870,12282093703),(1872,9187577558970112794791),(1873,9187577558970112794774),(1874,74962256325246109491724454),(1875,9298276032309361516649),(1878,1121523862846480534),(1879,76171182144862937689718954),(1881,626471412470831097305934168220),(1882,9298249001915302977622),(1883,819740354534367366),(1884,8892389086209204658342),(1885,995384038738034832),(1887,8228225254555254980759),(1890,118209782366361),(1891,72846562340433964538658987),(1892,846853145309211557603643629641),(1894,1071986469458231435),(1896,842273747646120104),(1897,106115422871725),(1898,1135041812513841332),(1899,9298249016208954138736),(1901,106115489980585),(1902,113643749955257346237980728),(1903,1058449279075877039),(1904,106115422830749),(1906,224852074258438),(1907,999920077112828061),(1908,12282150951),(1909,102816283967627),(1910,1058467972317143179),(1911,114857140314786375599358012),(1913,1085463728873414798),(1915,7121285486199533084817),(1916,842270998262898835),(1917,102816619511955),(1918,109413689245831),(1919,133603213631623),(1920,157234122432526),(1921,842273747176317063),(1923,8006783227888810475654),(1924,118211594469526),(1927,9298262511619103187123),(1928,8781474434036232470663),(1930,8781501455634198216843),(1931,9298212957725321977899),(1932,1058470170803429546),(1933,626472622208523650349258932401),(1935,76171182144862937689759914),(1936,122059884806219),(1938,127005875388591),(1939,122056126210131),(1940,1040434330542112918),(1941,86447346525261848728248342),(1944,9298280542513910939817),(1945,118209782268039),(1946,8671010152272834715817),(1948,76171366630310925731004551),(1950,1139513522210095258),(1951,133605092581515),(1953,75264524642109965081100456),(1954,8120926288),(1955,8120893520),(1956,1117012018358452376),(1957,1630433370859986986),(1958,1035928531287474227),(1959,9150620988537844391975),(1960,1085495069049110694),(1961,133605092442262),(1962,133606300901577),(1963,133605092892873),(1964,133606300901530),(1965,28455182449),(1966,1396163716999208998),(1967,6125438744705404038538038238920710),(1968,1288061932712206361),(1969,11806492730053185994799),(1970,29058351118),(1971,11437247068317056942099),(1972,76171514204273412018692263),(1974,1819518574713471015),(1975,118207768879242),(1976,1080963428250927248),(1980,109412398870107956040917039),(1982,869298093920878737),(1983,869297544030929035),(1984,1099011913835569335),(1985,1076485117055426698),(1986,8744797145060078903469),(1987,157233317101585),(1988,222659493994568),(1989,1441218405574606873),(1990,297140974715081595626671513649),(1991,98967926202513),(1992,224308761436232),(1993,837770148085809267),(1994,133603213631638),(1995,10847144907794660253719),(1996,1842038771873669164),(1997,129206240559238),(1998,824257699600760999),(2001,129205234262155),(2003,9335151511563211907253),(2004,1914089222441812010),(2005,4612104892776360001542),(2006,37783396483989686670753832),(2007,136905574195431),(2008,963872585308356635),(2009,5111783787106347402141972267663531),(2010,1085466478122492072),(2012,8892402629995449114800),(2014,106114617417881),(2015,1071953480082833423),(2016,16175055023),(2018,4827792911429812183138106617438374),(2019,792729753094307879),(2020,70377133441053),(2022,213858702778378),(2024,34155253821948813988233265),(2025,200662080110598),(2026,576490992228941846),(2027,12684107832),(2028,38687876996188294187540502),(2029,4362567728),(2030,4722848401019082498074),(2031,136904768585881),(2032,1121528812057993369),(2033,1826902),(2034,1414163272303001629),(2035,1059715361652860161445872222223),(2037,1139547611231649980),(2038,13872496542763753201720),(2040,563012080190840879),(2041,891425031574052344718489354278),(2042,8892402621749917253808),(2043,38690238179429178918953002),(2045,767614100285683728870908674075),(2046,2176950012070290743302),(2048,11437445226701466755094),(2049,8276139231400080858977336694308914),(2050,61479310120983581885907971940762877992),(2051,1522263958689046551),(2052,1139547611231387805),(2053,1085497268072161446),(2054,8195009592078595304595239553302568),(2056,222654258888719),(2057,1918673077040220094479),(2058,11142099159290017587238),(2060,4206317070396749398031),(2061,1085497268340654256),(2062,1139543212648169648),(2064,1292559484488859662),(2065,4362567736),(2066,73451025250240728497700998),(2067,37782363281649782474809391),(2068,1121528814004240556),(2069,8781713157803979694253),(2070,1071985917487882413),(2072,11585037196439035723823),(2074,132503232192657),(2075,97315369525308),(2077,13651108587333000773682),(2079,76473745654671270997672136),(2080,76169411027718040785748122),(2082,1139547611030405301),(2083,1139544311555612853),(2084,1612380482799722566),(2085,13429788193594314154028),(2086,102265051414550),(2087,103911432658991),(2088,62126769537071),(2089,1089973376687439911),(2090,136904701452441),(2091,576519582752784426),(2092,4722884455657577725994),(2093,1010267275345448851108805279782),(2094,7261399777570449922909246547361830),(2096,2398310943704054120463),(2101,42041886293353041827052630464945422550),(2104,16643727447),(2106,842269349062525062),(2112,130845172359183),(2117,19646963250823611354791942),(2121,130304678666394),(2122,4612104892778641981480),(2123,11806492703664302792721),(2125,73148129617964379319517330),(2126,79173427519510),(2127,95667176341526),(2129,3209981193196400885774),(2130,1139525066746101866),(2134,7969754632302258978961),(2135,14314966166514163875880),(2139,1121515068699803817),(2140,1121528813870096557),(2145,102814740267142),(2146,12214525975),(2149,1049431081818857606),(2151,138555109376087),(2152,12617969311015109836819),(2153,2064513),(2156,16912711773),(2157,12987642871347533578327),(2159,16107307089),(2161,106115422855322),(2163,106114953125934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569732 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3020bbc21d1dd5 0x85c39540c185d2 0x17ac37440ed81da 0x2d9c1b8426198da) (w 0x19e4294826084e7 0x24bc49f8ac3101a 0x114187426186f2 0x672022c0ed136a)) (q (w 0x4142062c0c5215a 0x14a45ee426184c2 0xc3e293852308ee 0x11741a483451d25) (w 0x20344b2892d18da 0xa2c49790510f26 0x224c13084eb09de 0x1d402788bf11a2))) (q (q (w 0x3c40c8813c84c3 0x139426b88ce88cb 0x222405f46cf89be 0x131c467472b95f2) (w 0x98613088d48f03 0x1eee07d832715e9 0x9fc3dd8f9d0661 0xe9445f821d106e)) (q (w 0xdcc1bb83790742 0x25ba3ddc04f043a 0x326c38a8837047a 0xd241a284a10f56) (w 0x24bc4068a1b127e 0x3ec08e8f2a8fd7 0x22c677489f49113 0x117423087eb11a1)))) (q (q (q (w 0x2b3a472cf471586 0x122c43788730aaa 0x1484213843108ee 0x192c29f8b710a46) (w 0x26f407d811d1112 0x2bf440b87ff12ae 0x20f43f8888511db 0x139446784f309be)) (q (w 0x13c45f88e511a2 0x88457447bb8f76 0x1eec03a48e58c4e 0x1fc4458407584c2) (w 0x11843f54261907a 0x1eee7a38ac308ba 0x309426d83e504c1 0x1eec26f84e5119e))) (q (q (w 0x51c02788bf11a2 0x1cc004407580ea 0x2408f888480e7 0x1eec26f84e5119e) (w 0x234441e87f1117e 0xdda03ac075009e 0x1482130c21f05ce 0xfc23247bb8a7e)) (q (w 0x236403a88d488cb 0x1fae08f8f5280eb 0x2c321fdc62707f5 0x7ca442cb7116ee) (w 0x25c77941f38512 0x9e40e08fb49163 0x3ec502808904fa 0x214c43349018c46))))) (q (q (q (q (w 0xfc05f485389e6 0x9861308008807f 0x13dc35983490f99 0x20f448e867b1582) (w 0x425a3e6c92f0f26 0x2b444bd49138692 0x2474294845b1482 0x245e41e8ac31e8e)) (q (w 0x33e451c824312f9 0x25ae0e08276929f 0x349a4d9c6230546 0x13bc81349d38c0e) (w 0x1f345f784f71926 0x28f649787930702 0x33d425d87b71d91 0x2fbc29584f7050a))) (q (q (w 0x1e4c27289391586 0x28fe4ab87d5125e 0x203e4978793101d 0x33d43578f890da9) (w 0xe045f784f7078a 0x13bc49788310f26 0x296e59f88c49493 0x297651c824319f1)) (q (w 0x29be03780071af5 0x21f253fcce704e5 0x2bfc5618c430a12 0x230c46285550a13) (w 0x1312551c04f1192 0x390c35984770ace 0x21f429488270faa 0x2b0c49789570a12)))) (q (q (q (w 0x232433d88c115fe 0x1d4551861f1792 0x13c464867b1186 0x230c62288c48a13) (w 0x47426b8477167e 0x139427988c110ce 0x233433d850909be 0x142603a804f1192)) (q (w 0x237447187cd11cd 0x102425d48e7898e 0x209c49c8ded0d66 0xf141a28837050a) (w 0x236c25dc92f0f26 0x24037837306f2 0x14a429085231016 0x9e2551c8931586))) (q (q (w 0x1a40378aa5a06e 0x2ac631180071af6 0x1acc36985930ca1 0x17241738a668ca3) (w 0x19ec36488f50012 0x20c43ff827f0ca2 0x2bf441b845b104e 0x109c5618939125e)) (q (w 0x1d431185090a46 0x1b2657b8a7f06f2 0x155429487ff17e1 0x23e45618afd05ce) (w 0x1b2400488f11206 0x2a8c53f83791562 0xdca364c50900ea 0x1942139c27314de)))))) (q (q (q (q (q (w 0x209c418827f1bda 0x24e4497883708b6 0x9cc1bc88db0c3e 0x194628480750d92) (w 0x23c4481903b11f1 0xddc1bc82c50976 0x148c23b806f06e6 0x20f429488190a42)) (q (w 0x142403988931586 0x1a455244bb8ca2 0x148c2468009043a 0xde456185290a42) (w 0x1d425d862314fe 0x1d459f86510a12 0x1b5481388368977 0x9cc75a84f706f2))) (q (q (w 0x1e4c27784e51142 0xfa328c92f1062 0x216c67686c9856a 0x1b2444a48f58352) (w 0x199451581a91be2 0x1c6c22d81f311ea 0x149c29184770a52 0x18403382c505ba)) (q (w 0xdcc1b8821700de 0x12ec41e881900ea 0x199446b41f38a12 0x11dc0378377058a) (w 0x1b5429485210a46 0x24bc41e88191062 0x23e413788948d93 0x1abc36488f11206)))) (q (q (q (w 0x1cc0f98379078a 0x1e4c3f888190ca2 0x1424449892f107a 0x310a0f9c4bb09be) (w 0x324c2aa852916d6 0x23744718eb511be 0x324c46b426f9142 0x2a9403485230a52)) (q (w 0x206a364c623043a 0x206e2aa87f11032 0x23e416e883d1202 0x1b241bb88f11206) (w 0x9bc2bc8009043a 0x1d40f98a7f06f2 0x12ec27284df0a12 0x224c5e4865083e7))) (q (q (w 0x12ec03a81f30c3e 0x10c478c426f8a12 0x7cc1378261043e 0x3d446241f38ac2) (w 0x245c29488190ffe 0x2324561883d15fa 0x1554852426f9186 0xb1446888d70cce)) (q (w 0x12ee23b806f06ee 0xfe42d803f10e5 0xde441b827f0975 0x202c004806f06e6) (w 0x116c40c85210a46 0x2b0c49c883d0a52 0x1d40f9826f0c5a 0x7cc03a8917009e))))) (q (q (q (q (w 0x47440d883c8977 0x2324460886714b6 0x237a284c4df1186 0x1c6c2aa845b203a) (w 0x1c543e3852d1772 0xf14357834519e6 0xa0414287931032 0x20dc497883d04fe)) (q (w 0x2374471888106f2 0x13ac27282730b4a 0x474062427389de 0x3b44333855510de) (w 0xdc44be82c513f2 0xb14762886e818b 0x1abc62186650aaa 0x137c0628379078a))) (q (q (w 0x20f440c892f0f26 0x3140228910818b 0x11dc253853f11ae 0x137c02785270a46) (w 0xfa022cb3f09e6 0x3b43328a510c82 0x1bc429084770906 0x396c22d8656807f)) (q (w 0x14a428986df0e36 0x9fc14486af007e 0xde41628837078a 0x1bc031837306ee) (w 0x1e4c40c804500d2 0x9cc039892f107a 0x139427988930a12 0x7cc02784bb09be)))) (q (q (q (w 0xfe03a8fc100ea 0x233c022c48d0011 0x159c46284c50862 0x148c23b8c430aaa) (w 0x2b0c35985290a42 0x1f5449788270cf6 0x2324466885312ae 0x1ce461883d1032)) (q (w 0x1f5447380fb1ab1 0x31623b889312ae 0x21ca0f9c34b0c35 0x219443b886d147a) (w 0x3146ac811d03e6 0xfc4498073000e 0x416447c40c5809e 0x409a0f9c7cd1e2e))) (q (q (w 0x22cc4788c2f09ee 0x22e451f890284e7 0x1314200827303e6 0x1e4c49c8ac3119e) (w 0x11449789570faa 0x148c23b8427018a 0x224c56185290a42 0x116027803f00e6)) (q (w 0x100413987cd11ad 0x148423b84c511b6 0x24e43c987d50a52 0x233c49789571586) (w 0x12347cd40c59126 0x31457b85210a46 0x13c01f8073008a 0x22e46ad88b4808b))))))) (q (q (q (q (q (q (w 0x1a9436a83811166 0x136c3558ca2818b 0x21dc2aa811d1886 0x314478890311f2) (w 0x149c29184770a52 0x24bc418879309be 0x7ce41e88190fe2 0x19842aa8a3d1169)) (q (w 0x12ee52488b8891b 0x31425d848d04e5 0x20c43c984ef0d4a 0x31641e8819125e) (w 0x240c78b8a5711f1 0xe04325427391e2 0x1b3c294811d1926 0x12ec06284770a42))) (q (q (w 0x1ffc0f9842704e6 0x139446784f315fa 0x15e47cd8526818b 0x7ce26f84e5119e) (w 0x20c43c986a50da1 0x148c2f5852911b6 0x10c4497861f0bc2 0x233c2bc80c50012)) (q (w 0x158402284df09ca 0x1d401f80731126 0x11603a8fc1009e 0x9e413f8bef115d) (w 0x1ce311806900de 0x21b443980f510dd 0x3ec08e8780818b 0x9ce5c78d5881eb)))) (q (q (q (w 0x9ca246c30d1a09 0x11dc1a580c501ea 0x2b0c2948521101e 0x20644ab87d504de) (w 0x253c57e87ff107a 0xfc03a80450ac2 0x23b448840c5809e 0x15e40048d59023a)) (q (w 0x14fc44440f589be 0x139446785210d9e 0x13cc07a88ce84df 0x11401f80c509ca) (w 0x2201fc0751f82 0x28fc45740459086 0x224c46788db117e 0x236c03988be818b))) (q (q (w 0x13c03a80450012 0x12442458045018a 0x196402785210a46 0x2a2c7c04073807e) (w 0xba402283710922 0x157c29c8b38808b 0x122c26b81f31112 0x137c27289bd119e)) (q (w 0xfc0228ac312ae 0x2f62022c0730a52 0x1ce1748b3f0182 0x99c1bc828907f9) (w 0xb143c88d910dca 0xcc419681ab0e56 0x1bb43b685211126 0x148c0348063117e))))) (q (q (q (q (w 0x1f5446784c701f6 0x13c039848b12ae 0x116c004852108ee 0x233c2728939122e) (w 0x11429084910916 0x9ba062c075007e 0x26f427288cf0916 0x31429489571586)) (q (w 0xfc022807500e6 0x324a01fc0751f82 0x56461e40458a66 0x31611782d880e7) (w 0x356207ac82f007d 0x7ce7e08147184a 0x7cc07280df0659 0x3d603a80f5007e))) (q (q (w 0x220f9d0c3007d 0x3aca039c4e500e6 0x3ec19687911b9e 0x56428f8477098e) (w 0x1f4c294800900da 0x411c272883d1586 0x3d4027803f00e6 0x1ce0f988cf0abe)) (q (w 0x39e07280e70ced 0x192c6ee8da910cd 0x47413f8ac309e6 0x29d47aa8f570cae) (w 0x14a429d89b50db2 0x1b40ac851f0b06 0x122c6d28ab90012 0x39c03a804f00e6)))) (q (q (q (w 0xfe01f80f50abe 0x1d2036c4ad1621 0x2cca01fc03f167e 0x1e2c206407388fa) (w 0x7ce0128a2c81eb 0x3102137c15b0305 0x6a2139c2190c1a 0x3dc0c142d99362)) (q (w 0x1c0af8d7a87fb 0x11f6216851e881b 0x12ee1f0844b17d9 0x1426216815f0a45) (w 0x22ba23ec47d14f9 0x1b02289c87f075a 0x92c043457998ae 0x16961c98a648b07))) (q (q (w 0x39a2306cd55120d 0x3d0c2d48f5103da 0x37606e80f68c37 0x136a320c66d1139) (w 0x892325c029004a 0x113c3e44225836a 0x19c2227c449205a 0x257a328c6bd0aee)) (q (w 0xaa413d43f387e6 0x1a964d381888cdb 0x1aae301861f174d 0x2f9a357c3450e1d) (w 0x6ac01846c98242 0x1b3e15686568063 0x3df236fce8505dd 0x256c463472b832a)))))) (q (q (q (q (q (w 0x1e4624f83c88f17 0x236a367c6110d9d 0x26347b147c9998e 0x21540da884a8f9b) (w 0x234c3f385c69037 0x1f34532483791b6 0x210e03c81a88f9b 0x229a036c4a700d9)) (q (w 0x113a253c8eb036a 0x2514401444f8c3e 0x37f43668c769007 0x180c70946cd873a) (w 0x21966f688d890a7 0x1d52439c0251e21 0x240a3aac6ef1e2a 0x1c0437b88fb1282))) (q (q (w 0xbe0178efc9103 0x228a444c6910d81 0x22ca45cc8dd1b42 0x75a1c4c8830712) (w 0xe5c40948c1804e 0xcac78181250352 0x35ac4ba8ed1065a 0x237e0d58ff291bb)) (q (w 0x1eaa471c5471ce1 0x224a473c4ed09e2 0xf1c7b1827f12aa 0x23d672c86c091db) (w 0x66a47dc90f0315 0x18ea480c0bf0102 0x1f7c406854f0882 0x34cc13a490388ba)))) (q (q (q (w 0x2992488c21d02be 0x57c07649178a52 0x257e2a384d692b7 0x60a4c6cd6f0b75) (w 0x151c342425384a6 0x269e3118d028d0b 0x4924d8d0210319 0x1e8251ec003000e)) (q (w 0x98a51fc49701a6 0x77c6a14a4983be 0x9940658059002e 0x1db40c6818b04ce) (w 0x2b6252bc2ff128a 0x184468c4a5b8c42 0x30e48080c294cf 0x24065a6824d14b5))) (q (q (w 0x6fa537c1eb1751 0x295c1e341bf9492 0x62252bc79d0792 0x32607e812b0192) (w 0x1b0c20a8b310661 0x105601b84fd09b6 0x3d8a551c205161d 0x1c5c7ae4aa58726)) (q (w 0xa344854ab18e86 0x2b1611a87149217 0x182c81682491765 0x25c15c460b8dde) (w 0x2b1e1738ef88573 0x29b2568c8730249 0x2c6256cc2e706d6 0xde448b4ae982ba))))) (q (q (q (q (w 0xcb40e58b66922f 0x19ec4664af58662 0xef40ba852295ef 0x1642060cc6f0182) (w 0x31a44e34af9839a 0x2c6601b8ebe9613 0x23da598ccdf187d 0x3f4c3004b338aaa)) (q (w 0x6a410a89a6969b 0xa746a589a6969f 0x2d8638288be96a7 0x2da6114806f0819) (w 0xc92320c49f0c81 0x396c35e4b6b85a2 0x89a5b7cb2b16db 0x14dc38f422796d2))) (q (q (w 0x180c81f4b698a76 0x2dfe626852096ef 0x184435e8e350dc1 0x2e466298ccb0352) (w 0x2e56311829d1b69 0x20f440c8f4d0cc5 0x113c12186e69737 0x15ba227c6111472)) (q (w 0x155441e87f120a6 0x206441e4ba991ae 0x2e545cd4baf8cc6 0x234c2aa8ba9074a) (w 0x164c2d983e3089e 0x332c0d488d10d86 0x158434c867918a6 0x305c5c8868f11ae)))) (q (q (q (w 0x2e34331444f96c2 0x227c41e881905a2 0x26d25c6cb61089e 0x314c0d44b91930e) (w 0x2cc25cdc6e7074a 0x1ffc5cd85eb0db6 0x1a6c5c688af15fa 0x2cc646b844f16c2)) (q (w 0x26d45cdce371b19 0x2cc436c852916c2 0x5402b908a9753 0x8942e58263127a) (w 0x30fc44981fb0886 0x2cc436e8ba90c46 0x1a6c33182d30592 0x20f440c88d10cf2))) (q (q (w 0x20fc4cc8afd0ffe 0x113c45f889f16c2 0x235c5c688af182e 0x271c46b85550d82) (w 0x2902598cc1711a2 0x290659888d31722 0x14a42248b9b07c5 0x40dc6f04b8d96c2)) (q (w 0xde412181a90b6a 0x1a6c34c8b8d0dce 0x22fc51c85e11482 0x234c30f860316c2) (w 0x271c2b04a419662 0x268a520cc171482 0x7044b949a38202 0x2ca420885869663)))))))) (q (q (q (q (q (q (q (w 0x209641288be8b0f 0x20fc5af8a0f12c5 0x150c733858892c7 0x5aa2a1c6ef1d4a) (w 0x270c13d416b842a 0x1f542654b298dde 0x2e466b18afc971b 0x2e6e18883090ce9)) (q (w 0x270637782151381 0x3b4c76d808b079d 0x1b0a5d4c3970117 0x19525d8c33118b6) (w 0x3e25d9c5ad0c42 0x15dc35e40f9896a 0xe6414c8db28aef 0xa41fc4bbd8422))) (q (q (w 0x2f0e01b85048053 0x20ea5e6cc1d1645 0x19e441dc5ed0dea 0x271c60f80ae97ab) (w 0x93476f4bd98d1e 0x230413b4bdd84a2 0xa2c4d148c184f2 0x3a607482f09347)) (q (w 0x2d7a5f0c4670a9d 0x27625f3c7030516 0x18ea4ecc6090856 0x2fc62338be11b62) (w 0x37f25fac5291505 0x1b8a5fbc1a70d36 0x28e25fcc3a115ba 0x10440144c0f843e)))) (q (q (q (w 0x7145d9827b0b16 0x276a014c6230b5a 0xc647f944119a2a 0x30461a089348b17) (w 0x30567d78cdb182d 0x19d260ec5a918fd 0x1a5c79e8a610a2a 0x390432b4c2385ca)) (q (w 0x30be01b86f0984f 0x187c6f9867303b1 0x2882339c2e5034e 0xd8402a80110402) (w 0x255c4de8b710316 0x1eaa622cafd1322 0x3f22624c4e109c6 0xc145104c4b8dee))) (q (q (w 0x4ac0f2800d046a 0x63409683c90192 0x3261c08832801b 0x1aba0f2c67b1609) (w 0xf1c1e2828f0526 0x117c23189c4860b 0x20ce54b8b608d5f 0x147e28f8e310a41)) (q (w 0x2a5e001815f14fd 0x2dc2006c00d0789 0x2d845024b0596c2 0x316e5b08afc98af) (w 0x318645d833d1159 0x31b60d186111401 0x2c3a639c8c11125 0xa2c1314b0f85a2))))) (q (q (q (q (w 0xf4427f83d484c7 0x31e61518d1289ff 0xeb40a68993031d 0xeb654c8a40831f) (w 0x264e49889a11855 0x132426584950901 0x1b4c25086888903 0x24bc41883810192)) (q (w 0x10c20c80be892b 0xdec387404387c6 0x10660c38fcd06be 0x2dc45898d6d215d) (w 0x1bb438e8a890832 0xf1a20cc3bf16c2 0x202c6f344cb91f6 0x8a247dc00702ba))) (q (q (w 0x26861b98a8d18ee 0x50263fc53f1dcd 0x7d44bd403d807a 0xf741f9497ba03a) (w 0x1b9456e8c3e87e7 0x32062f58c8a95bb 0x3102641c33b0645 0x1d163a280870856)) (q (w 0x28be2918a2f0a4d 0x7040c98bfd0775 0x3fd2643c1a91ca2 0x304c85b49099212) (w 0x11cc092806908b2 0x9404e86171972 0x9dc13a8e63150e 0x321c0b981751662)))) (q (q (q (w 0x398455e8e511386 0x3844d983bb0772 0x5ce0d481c10662 0x148c29384cd0af1) (w 0x1a466e85b91af6 0xba407080251a6a 0x9dc13a86ef06ce 0x5cc1748cdd03ea)) (q (w 0x6a40e083311366 0xee6034852482e7 0x15e476a83671a6a 0x7d42dc8e2b079e) (w 0xb7417489751646 0x15e636086c3004a 0x31dc7698ef7013d 0x27e16e85790352))) (q (q (w 0x3bdc04d80651529 0x6a463b8ed30482 0x37aa2bcc02505ba 0x211c2d880711e0e) (w 0x1945ed40718346 0x38ac77b89190136 0x26c05b8a048137 0x15e44ba808901f6)) (q (w 0x5ca04dc2e9004a 0xa7c76d8e2b06ca 0x15e40d180710136 0xb7417382e9013e) (w 0x315a038c025064e 0x1c6038808901f6 0x16ec1ef841f02f9 0x26e16e82e919ba)))))) (q (q (q (q (q (w 0xb744d98fb51b7d 0x5ce3138e02813f 0x15fa0bec555175d 0x2d84561457992ea) (w 0xf7474686e70a52 0x337426f84af0a0a 0x7d415186c30d7e 0x2ca44398c0b06ca)) (q (w 0xb7417489470ece 0x48408c8e9d064e 0x5fa2bfc6ef16ce 0x160c1d3853f02b6) (w 0x14fc1374583817a 0x160c0cd80b3074e 0x8a44a840b38562 0xafc5f48d8d16e2))) (q (q (w 0x7ec714426f96c2 0x6644498d911362 0x1bbc137839d07a2 0x68c0fc80b304fe) (w 0x1afc20d83dd1d3a 0x5bc0cd40b3883e 0x92c1b986e7017a 0xe940618c0b049a)) (q (w 0x2f477b8e2a817b 0x1ca40cc40bd85ba 0x438c7158b7d0b0a 0x2c12061c3a51282) (w 0x2d8484f416f828e 0x2f60d480bd0186 0xba420f8cdd0166 0x7c74e832701f6)))) (q (q (q (w 0xf7c07b841b0afe 0xb741738b670232 0x3c3c2dc80bc8167 0x3ec05986c10d86) (w 0x106c2bf801f1d3a 0xb745b3811907be 0xf4477b8a148167 0x2f61ce8e2b1342)) (q (w 0x199c26483e7147d 0x205c3e984370122 0x2b0c5028b710ffe 0x2f45b08c5b107a) (w 0x234c46d8e570aaa 0xb147f188d711a2 0x4642bf800b01f6 0x2f61748b670242))) (q (q (w 0x2443e990d10e65 0x2dc472b8aff107a 0x1b1c7f190d3140a 0x2c07d8353017a) (w 0x2f65b381210232 0x1f4c04883db098d 0x2bfc41e8a0516e2 0x1d1439240c38dee)) (q (w 0xd941d381f50272 0x38f435f81d306f2 0x235423786990e02 0x2b945bb81a907c6) (w 0x395c06188db1baa 0xb741a98fe311ae 0x7c74e800b01f6 0x158408c80b30dde))))) (q (q (q (q (w 0x2f45b382e90242 0x30da00fc57f1126 0xb6c05740bd936a 0x198c33c8cc88187) (w 0x267c41e881911ae 0x16a410c80bd016e 0x16c42a985630352 0x2cc00f85911bd6)) (q (w 0xb7417482c50dde 0x7e5b3802d064e 0x2ce76a8b270925 0x2dc205ed0df0c79) (w 0x14840a380fb016e 0xba417382dd0166 0x2d9c08c81210186 0x237458240f7803e))) (q (q (w 0x2cc290814701ee 0xb7417382e90186 0x2d9c08c812101f6 0x5bc53640c3803e) (w 0x18aa07bcb3f11ba 0x173c370416f84ae 0x74e290852314aa 0x124c1b985dd0a4d)) (q (w 0x74c5a280af0dba 0x1b6428b8c4083a7 0x41ac372424b815e 0xd9c1b5824b0dce) (w 0x12ec37341d383a6 0x29b44da8367170e 0x5bc2b1858d0b5e 0x1bc406180f703a6)))) (q (q (q (w 0xc9c07d82e705d2 0x7c01681210232 0x3c9c26340c396ce 0x3de41e87d31586) (w 0x2b6413a41d39cae 0xb7417489471386 0x48474e83271126 0x92e061801f16ce)) (q (w 0xb9c1748c4d14d9 0x2d8400f812101f6 0x30c1258893128e 0x7e5b38e9d064e) (w 0x30e05f82450451 0x2152122c1a312b5 0x23c42b885b02fa 0x25045b082b518ae))) (q (q (w 0x183c23586568497 0x108409b8a79008e 0x92c449404783f2 0x1afc33c80470546) (w 0x9140d485b518a6 0x3ec16e82e9058a 0x11e00f8003064e 0x360204fc21d013d)) (q (w 0x158c02381378c42 0x305a023c32705d2 0x31042b0842f1532 0x11c1118a390c06) (w 0x492023c01f05d2 0x42720fccc13183e 0x2d8407d819b15c6 0x39cc56142459126))))))) (q (q (q (q (q (q (w 0xe8c122811d0166 0x30542bc8b6106ce 0x16d40d4807f09be 0x2c6437886470c8a) (w 0x27c2d981f907c2 0xb9c00f8003064e 0xb74174804719ba 0x2cc30982548167)) (q (w 0x1fc58c86f10c8e 0xc17381f907c2 0x85c2d98327013e 0x11c66e85b50352) (w 0x1fe00f82dd05d2 0x3ec092803716fd 0x362442a40b396c2 0x93c05d885710b6))) (q (q (w 0x224047814706e6 0x316c5028b71102e 0x474025819b16c2 0x16d42d980fb0166) (w 0x15846cf85791126 0x2722025c6c10cf2 0xb6c499804b1a62 0xb1403f86c11daa)) (q (w 0x6a410b800305ce 0x30542bc8cdd0b6a 0x27c17482dd008e 0x255a023c327003e) (w 0xf845c3404b96c2 0x1fe35d8bc3015e 0x1afc0fc8d710a11 0x9240d481f50d86)))) (q (q (q (w 0x151c53f80711222 0xb7417382e902be 0xc092801f0006 0x27e44982e7003e) (w 0x2ce4498a97003d 0x27c413a81f50135 0xb741748cdd00e2 0x7c10e8047064e)) (q (w 0x9f43778ab280e3 0xc9c00f8367043a 0x1a402e84588137 0x29546b886db0136) (w 0x1b0c35f847303f2 0xb9c17481f50542 0x27c08e80470006 0x2cc00f836701da))) (q (q (w 0x9d202ec89300e2 0x3b402e8b31143e 0xb9c17480b306ce 0x87404f811d064e) (w 0x1764498071003e 0x1aec3048deb0c55 0x1bc429d86e50dce 0x1bac1ee83e11632)) (q (w 0x492038c00303f2 0x1bc404dc0370a8e 0x6a4591809f8c56 0xc16e82e70c2a) (w 0x11c02e8257003e 0x2cc74689c88167 0x11c02e825700e2 0xba41738327003e))))) (q (q (q (q (w 0x30dc30487228167 0x1a6436186e70166 0x95c16e80710d82 0xc9c00f804700ba) (w 0x7a059c2e905ce 0x16e44da419b9392 0x2cc0cd836b01da 0xb9c17480710d86)) (q (w 0x17412b801f064e 0x13345a04071808e 0xb9c2d8809e8167 0x17412b801f0006) (w 0x1c416e8cdd008e 0x85c4e4407185d2 0x7c16e80710352 0x22fa038c01f1f46))) (q (q (w 0x235443f88db154a 0x66e6c988d4813f 0x112458c80b30819 0x1afc0fc84ad083e) (w 0x2ce0018d710d82 0x2c8c36080ed1da9 0x2f44290862b03f2 0xc04d86f10a12)) (q (w 0x1c41b380b305ba 0x7c023805d04ae 0x75200fc2e905ce 0xc00f8331182a) (w 0x11e17482dd1e62 0x1b0409e85470a09 0x67470e8f0f13f2 0x1242d98653003e)))) (q (q (q (w 0x36ec14e8cdd2126 0x22c457988431ad6 0xba47988047043a 0x1bbc00f82dd05ce) (w 0x73470c40478006 0xb741748af30eaa 0x7c1984049803e 0x1747948f6880bb)) (q (w 0x26e00f82e900e3 0x2d844978793013d 0x1e410b8f7f1126 0x11e02380490136) (w 0xba40d48f3100e1 0x662024c01f05ba 0xf446058ef7133e 0xe640d182dd18ee))) (q (q (w 0x662038ced3006e 0x3bdc00f807988ae 0xdc1e883cf0d42 0xb741ce81a91db6) (w 0x392c02f409b80e2 0x22c449409f8136 0xa7c4b5408b813e 0x277c16e86ef0352)) (q (w 0x392c038808b06ca 0x87c20e408b8136 0x26c024808a813f 0x2ea47ce407180e2) (w 0x26e40980088117 0x28241cb89ff0446 0x2562059c08b0352 0x21c0fd80430112)))))) (q (q (q (q (q (w 0x28f40cc83dd1df6 0x1a441cd8505024a 0x1b0c35f8b3b099e 0x7c40e481ed19ba) (w 0x13fc44980b3034a 0xcb407d81ab160e 0xcac4e5808b006e 0x274404d40ed80e2)) (q (w 0xcb458380ed073a 0x1c4056409b80e2 0xe7472589de815b 0x272c04d808b015a) (w 0x3d12038c0710656 0x179c4ed82a521be 0x20a204dc6e70a52 0x26c3c340ad8dfa))) (q (q (w 0x1434338409b9db6 0x6a414f8b3081db 0x6761d783ab027b 0x437c415409b8136) (w 0x179c152827f0dfa 0x17ac76d81a913b6 0x276c46a809b033a 0x23f204dce5d033a)) (q (w 0x276c1528a0708ea 0x26c76d81a90bce 0x309419641f19cba 0x281c0f88529091a) (w 0x67476d81a913b6 0x320437341f19cba 0x7d6744853f112e 0x7d4445814d03e1)))) (q (q (q (w 0x9fc15288fd10ba 0x3b6c0d485e713b6 0x26c45d8e5d033a 0xb84196409b80e2) (w 0x39748698748833b 0x293c0448f0083e3 0x35c43f88af0dde 0x7c414c8071079e)) (q (w 0xb842b18ada83e3 0x73479288f51b56 0x206410d834c83eb 0x3abc41f883d141e) (w 0x281c13f82a504d6 0xf3c2b0809b11b2 0xc3418482e11d46 0xcb46a482c5018e))) (q (q (w 0x31e0f886ef0662 0x283c46a85950179 0x236450388d1107e 0x2f615282a704fe) (w 0x52c7368ce11eb5 0x1c6a0a5c0b7177e 0x52c74490df21b2 0x9fc2a390df1272)) (q (w 0x52e15380b7054a 0x1a6c26781350155 0xf2c05e814b1996 0x367443f40ab818e) (w 0x139465b890d0fbe 0x85e7d88b708297 0x392c10b814b11b5 0xf3c1d4807111b2))))) (q (q (q (q (w 0x31c07d80ab0bce 0x236c86c89e28297 0x4d486982171132 0x3ec038814b0d82) (w 0xea41bc85e7018e 0x151c05583cf0622 0xf84229909a8157 0x1a42b185e50c3a)) (q (w 0x19404d8adb04da 0x4d400488f503ea 0x6940f8873f023a 0x255415382df018e) (w 0x3c9417081cd0dde 0x1ae476b40658156 0x395486f8b3d1be2 0x22ba04dc59311b2))) (q (q (w 0x15443f4871d06c6 0x2140c190df028e 0x16bc26f850507c2 0x2dc04d86c1015e) (w 0x27bc2c885d50dc6 0x3a740168a2d03f6 0x1c40928a3d15a2 0x9fc16f89ed03e2)) (q (w 0xc2c18682c5054e 0x1940cc8f2505c2 0x1bbc4aa82a5018e 0xb62a380ab039a) (w 0xc444f68e170179 0x2b5c1ea83d113ca 0x4f2016c257005a 0x17a016c02d03e2)))) (q (q (q (w 0x224c37789af016e 0x3982032c02d0352 0x21609981ed18fa 0x2ad43378bb51659) (w 0x2fac05785b900fe 0x133c3478d07147a 0xdc19583311cc2 0xf3c1d88739005a)) (q (w 0x1c40d48941010a 0x28c021407f80ca 0xf5451e8199010e 0x14141ee83cf0762) (w 0xb401b80710e72 0xd742aa87888087 0x22dc475830111e6 0xb1402f87011102))) (q (q (w 0xb44498043065a 0xf3c1bc81331282 0x1f8c4ae854700e2 0x24ac33c86990db6) (w 0xf3c03f81c71c2e 0x1944a08133010a 0x10e038802d0352 0x17c37b80a711b5)) (q (w 0x196021802d1126 0x19405b83af192d 0x224c02f8833006e 0x17a021c043005a) (w 0x10c01688931ad2 0x19601689de8087 0x1fe6b4894121a5 0xeac058406580ca))))))))) (q (q (q (q (q (q (q (q (w 0xb401b8a07016e 0x3eba021c0650086 0x19631082af0d22 0x3742042c40914dd) (w 0x18a46e280031aea 0x2834282409b839a 0x18847d78c17095e 0x2ae07280088147)) (q (w 0xe7462a89a50919 0x236c41d88d28163 0xf3c1bc8e6311aa 0xc340d482991cba) (w 0xcb475181c10cf2 0x63a05ec04f0662 0xb1419382750112 0x2f5475040c781f6))) (q (q (w 0x398c46980c70656 0x236c43f83790486 0xa6472e80d7079e 0x235445780bd009e) (w 0xc4413883ce818f 0x13c0e08ea10352 0x39c42dd40d7818e 0x23d418686bf083e)) (q (w 0x13c195829f1386 0x122c0e988ce81cb 0x64c0b681750a42 0x11dc42041258776) (w 0x1a3c46784df0ce2 0x157c0928b09138e 0xf3c4f287091cc6 0x35c07283d512aa)))) (q (q (q (w 0x2f407d804f018e 0x3e9a05ec89113be 0x39740d480c78d36 0x396725804e81af) (w 0x2f4449807f00bd 0x277a02fc0bd1f82 0xb602f802d0086 0x1c040278edb01ad)) (q (w 0xe7403888d51cc6 0x10e44889df005a 0x17e02180b713bd 0x3b4c024808b0655) (w 0x1c402180e500be 0x1741954043805a 0x233c03f80f680bb 0x37cc55c84cd105e))) (q (q (w 0xcb407d8f030dde 0x273426f89410092 0xb40218d6b00ba 0x17c03886f080bf) (w 0x25d4059405f805a 0x124781832d00be 0xb44a0805d1ad6 0x1fc02140498086)) (q (w 0xb40388049009e 0x2aac0d18b1a805b 0x233a021c2e91f82 0x1334736882f01ee) (w 0xcb42da8c5301f6 0x1e4c7c588d91dfe 0x7641bc8b61125e 0x19cc02181a9167e))))) (q (q (q (q (w 0xba46f98ab91f82 0x1bc401688bf0252 0x214406080ba8093 0x4e45ae806100de) (w 0x7bc07d815f1526 0x2ff4196857b0012 0xde402488691602 0x22fc02181d90352)) (q (w 0x37cc44986731642 0x1bc459f8fc11556 0x10e174802d16c2 0x204a013c0271aa5) (w 0x2ae2024cac70486 0x2b1c07180491f06 0x20ba024cf95000e 0xba41d190411dfe))) (q (q (w 0x13e01681a7074a 0x27946ed8bc503a9 0x2202fc1a50622 0x186378815f0092) (w 0x24578821d0c55 0x10c02480611526 0x7245fe40438de2 0xba402f80430352)) (q (w 0x10e77f86f1009e 0x51c07d802d1609 0x10e7ca804318de 0x2314461817d1191) (w 0x112c373404f96c2 0x1860d38dca80bf 0x24a2038c53b1981 0x1a6471e408b89ca)))) (q (q (q (w 0x13942a640b387be 0x23cc61388568177 0x347a05ec28b0512 0xca2060c3df0906) (w 0x1b2206bc119038e 0x172072c3e31826 0x72c4494125838e 0x4d62a384128267)) (q (w 0xf3209ccf25006d 0xe9c5ef413d8562 0x5f62a3836c8297 0x29020c7c68f0ce1) (w 0x18946e441d39282 0x7c6311867283ab 0x4f203fc07f16c1 0x1bdc6ce41f5832e))) (q (q (w 0x1de3108076842f 0x30aa10dc0050d09 0x1c0c7b142458df2 0x93e3808be08497) (w 0x342212ac61f1cfd 0x1bf401f426b8c52 0x9b622984ba807f 0x2ba2137c7011205)) (q (w 0x1bfc4894271800e 0x27e5ee809e855f 0x1b215fc42b1425 0x1bd43e6406d87be) (w 0xb9e38189a285b7 0xeb2193c6f91325 0x2dc42443639282 0xdb637a8574816f)))))) (q (q (q (q (q (w 0x23b21d1c6f715fd 0xa8c01443a98e06 0xeae38286348053 0x287205ec27f0179) (w 0x1bfc40743ad8e0a 0xefc5b083c68777 0x6344868793078f 0x163437586c287b7)) (q (w 0x10362d881c90662 0x104e10f862704f1 0x30201fc6a9007d 0x1bec50d40c18a8e) (w 0x79637981e48837 0xfd2064c6f90191 0x188430d43f5800e 0x47608e8414883b))) (q (q (w 0x105604782890995 0x3702210c4fd0e8d 0x1967168a5b00ca 0x2b2217c5b10abd) (w 0x10944da445389ca 0x115e7388892884b 0x34e222cc27f1f7d 0x704449446b870e)) (q (w 0x2efc62585d08383 0x42e460e446f9272 0x1a4432844738c42 0x124e78f827888eb) (w 0x19da256c2151181 0x9f2176c48f05da 0x2d4a109ca2d0426 0x1bbc109448f8dde)))) (q (q (q (w 0x14003809c8427 0x111617b84448977 0x3fac59682510351 0x1336630889a8997) (w 0x229c463833d11f9 0x1b9c53183ce899f 0x3fac1288b2c89ff 0x142619a8c9a8a0b)) (q (w 0xfea286c33d0489 0x1bbc67e45758536 0x2b7c0c545798542 0x236429888448af7) (w 0x15fe46888d510d2 0x1bbc2af8e6f1f89 0xe4c45e45838346 0x39122c8c9f310f6))) (q (q (w 0x16f431c45cf8d2e 0x148c6bf85268ba3 0x179e3cf87f68bcb 0x17862f08a770bd1) (w 0x17a655d873f0011 0x2f2a309c1111145 0x13f426b46178862 0x18762c990488c37)) (q (w 0x3002315cd97113d 0xd7c1ae8059045e 0x8de20382368c6b 0x233a322c2a31661) (w 0x191e26f84e50e8e 0x194604c803918e1 0x22fa339c5ed1b45 0x2dc2342c87f06fe))))) (q (q (q (q (w 0x7142a146a1a18a 0xfbc3cf872c8a87 0x126c17d803301de 0x354397812b025a) (w 0x13a40c68aeb0e86 0x3c397812c8067 0x333c0c680330e86 0x3e1a084e90202)) (q (w 0x21f2019c9e70ad9 0xd041a58879005a 0xb45b0888481df 0xb4465837f0257) (w 0x4b644588bb029a 0x4b44548b1d1fc5 0x4b644588bb029a 0xbee00285471bc9))) (q (q (w 0x1c3a077c0ef10c1 0xcd419c8cf3202a 0x42e0858f668937 0x10d621a843d0b89) (w 0x13a60f581df0add 0x1146716845114b5 0x22ca03bc0771cf5 0x229235cc8b50aaa)) (q (w 0x139449c46bb9bee 0x1bbc46080368d93 0x1bce102894a8dd7 0x371a2d3c7fd0b4d) (w 0x1d8410746f58c4a 0x151c2458b968def 0x1bfe4b38ce88df3 0x4dc71681ed1e85)))) (q (q (q (w 0x7b61cb8d0a826f 0x432a381cc7d1c55 0x248c1f141f783ee 0x250c31e47059a02) (w 0xa240478a568e13 0x30e54680c28e47 0x21622d2c5330b49 0x1c8c3764725811e)) (q (w 0x1ca63ea84c68e47 0xede3728c63076d 0x2fbc38d86330191 0xa2c4b18f468e5b) (w 0x1cce67d8b148e5f 0x1f5c3e8879d1059 0xd2435881688e73 0x11dc5154169868a))) (q (q (w 0x152c31781e48d63 0x21ea2a5c92f0fbe 0x21f438a8bb7070e 0x18bc3698b5905fe) (w 0xaf60f5862d057a 0x1b4c31d82ff1589 0x33ac17b900c8e8b 0xaf43a285ed0bf2)) (q (w 0x7ac2cf8f911f12 0x14ac33d893f0d66 0x20c4413880d01de 0x1bec41e8819125e) (w 0xb47cc887881df 0x1d1443e85f9057b 0x15247c88169173e 0x209c41880ef09de))))))) (q (q (q (q (q (q (w 0x19ec37d892f101a 0xaf443e40ef8a56 0x1b1c43d8591070e 0xe1e560888a857b) (w 0x21e451590070641 0x21f438a802d05f2 0x20ec4fe8b59046a 0x1dec40c8bb90aae)) (q (w 0x3b742d086ed107a 0x1f1c49788270d6a 0x3e447c489c50fda 0xe1c27284ef0a92) (w 0x1bec295852f01de 0x4032077c88b0cf6 0x3b742d08ceb05f2 0x17e433d86fb0d6a))) (q (q (w 0xaf41a98394870f 0x1e3c1c3816905fe 0x17e42fb87ab0f52 0x79440688311032) (w 0x1bec497883d1926 0x24bc413867b06da 0x222c37d84eb09de 0x152c65f42bd81de)) (q (w 0x1bec07782bd125e 0x178a077c88b0cf6 0x252c80c42bd92da 0x15621c3c20512c2) (w 0x6843a99011044a 0xe1c14182870e1e 0x19d21c3c2051ef2 0x2c421caccbb1516)))) (q (q (q (w 0x151c1ef84f5090a 0x15262bb84d489eb 0x304c1f1847509a9 0x18a457c44758a8e) (w 0x152e0fb86c489ab 0x270c24981ed0ac1 0x87c3138413054e 0x326c41184948927)) (q (w 0x6240468d6c892b 0x72c7994559831a 0x18cc7d68b3c8aef 0x151c59f459f8c62) (w 0xd0e1a18ffc8bef 0x189c15e8f1f1dbd 0x139410b42bd843e 0xc61f280308bf3))) (q (q (w 0x204411bc73b046d 0x14cc4ab83a31896 0x5cc0588c3e8c53 0x2522058c02d043e) (w 0x29ec37346c5887a 0x19b6311866c8df7 0x251a1edc27f07b5 0x1b9a39dc02b004a)) (q (w 0x1aac42945178a2e 0x1d4e29483ba8e8b 0xa463c85ad1d8d 0x16a42c347558dde) (w 0xa8c3aa45879202 0x20ec18188108eab 0x3eca3b3cc9b16b2 0x12dc12947878b52))))) (q (q (q (q (w 0x13ac183899484a7 0xe2c35a8235080e 0x1e4c41e891d078a 0x13ac5614307925e) (w 0x117c0d08f890f52 0x13dc157828f08c6 0xfa147c92f0f26 0x2042157c1cb039a)) (q (w 0xefc5b08b711fb2 0xf1601688be8717 0x2b3a203c6252049 0x14fc23b8523084e) (w 0x245c1b9445f8f76 0x171c21381fb0a46 0x199a231c5ed15aa 0x1c1c3d282cd08f6))) (q (q (w 0x18045ce8805100e 0x5411c81e70c62 0x9a46b2840500ae 0x1fcc376876d1d2e) (w 0x10e457e8817107e 0x20ea166c55520ae 0xa5c5f7447b8cf6 0x18061c08eee896f)) (q (w 0xf8a37ac6f511ad 0xd723c4cc131112 0x1e3e1688d6704b2 0xe1a3cfc2051fed) (w 0x200416882c7059e 0x1bb441f879f0eda 0x14e4609860c870f 0x34fc46b47cd8a7a)))) (q (q (q (w 0x20343ef8bf08fa3 0x7b434b8dfe8faf 0xa9c14f82990352 0x2c20f6c39d1c56) (w 0x14445e740b1873a 0x37f467f80b10ac2 0xa9c0f6839d14c2 0x233c50386a08163)) (q (w 0xdc40a3869b005a 0x2c4153839d061a 0xe741e7829f0352 0x2c410880608163) (w 0xf3a058c02d03da 0xe7403081ed8482 0xe740f64299805a 0x2d942c283ce83db))) (q (q (w 0x62a2c2c1a3073a 0x281c3a44697911e 0x1d2458e86968e93 0x2a546fa8147005a) (w 0x38ac0538241049a 0xe744678cad032e 0x1612126c2990162 0x38ac05382ab1d76)) (q (w 0x7b454a8cad0162 0x343c38140a7849a 0xe74016868f1bfa 0x38ba0f6c941014e) (w 0x29c0d48e2b0562 0x2bc34d839d07a2 0xf4450a8370815f 0x6a471582b1073a)))))) (q (q (q (q (q (w 0x93605380af1872 0x1c11485d70a49 0x93469280e906d6 0x29845b28c39187e) (w 0xe7401681ed015e 0x285a057c0a70162 0x25643a181fb0e2e 0xf3a126c1b5031a)) (q (w 0xb443542998562 0x2624296854c8b0b 0xc8c35287791dca 0xd04049887f0b36) (w 0x23641268195020a 0x110c4288d6911a2 0x39546568893073a 0x2c401688cf015e))) (q (q (w 0x23c126452d8b0a 0x23c00789e88baf 0x6640b185d711de 0x224c1ce852d014a) (w 0x233c0578e55195a 0x227c43485850162 0xc346fe400f805a 0x227a296c1d9198a)) (q (w 0x1bf42a84585805a 0x1a5e15b83ce8baf 0x236214cc39d0531 0x2f5c0d58869020a) (w 0x2b72082c6250baa 0x2f3c08283730a22 0x308c1ce852d140e 0xa642df85930352)))) (q (q (q (w 0x29c057800f0b0a 0x41601688cf0162 0x1b8c1868649179d 0x6a4611852d020a) (w 0x2c405380af0532 0x1092082c00f073a 0xdc40a389ab07ca 0x233c5b286e3061a)) (q (w 0x17546024425873a 0x1894058802d17b6 0x141c72a8425189a 0x6a4611852d140e) (w 0xe7405880a7015e 0x2d405c8105001e 0xb443582991c56 0x2c403c839d0d2e))) (q (q (w 0x3e1ce83d1015e 0x1e600780b1185d 0x243446a87d710a1 0x7b45038d910316) (w 0x9fc0168893187e 0xf440cb8f71028e 0x3c71580b1073a 0x7ec6c88164815f)) (q (w 0x9fc0588893015e 0xe741e881971c56 0x2fe2057c147001e 0x190c0d481d906d6) (w 0x2bc1ce82b30c3e 0x2c40538e2b00f2 0x242c49387d680f3 0x36444d840af8e02))))) (q (q (q (q (w 0xb4057884b0222 0x2be5ed81fb1126 0x2bc45387252145 0x2f6c0fd8893005a) (w 0x38fc11340af84fe 0x2bc73e8c23061a 0xdc03c8bdb139e 0x3c71583d1032e)) (q (w 0x233c1ce80b1014e 0xb4c1648a22801f 0x107451b856280f3 0x235a053c02d0b52) (w 0xe740ec40af8cee 0x2d65e4800e8163 0x2ba05cca8906b9 0x41623b85530cbe))) (q (q (w 0x99440d828d094d 0x1fc448416584d2 0x7b6565858880ff 0x89e1c182cb06bd) (w 0x2aa2146c4770e51 0x304c4fb4299857e 0xafe6098cca8567 0x235a1c1ce670d85)) (q (w 0x11ec46342fb85f6 0x2ef2212c8cd118a 0xa941ea45078dde 0x14b603f87088a23) (w 0x18d22c4c2390bf9 0x16fe0f182d1066a 0x2bba2eac29d1d71 0x3a0c6c84643812e)))) (q (q (q (w 0xb4412f8fd48c93 0x233a32fc07f161e 0x21a4088869b137e 0x144c7b0865f11b6) (w 0x22bc168887f1b32 0x26f438e868b113e 0xb46fd89570dda 0x182415f451380fe)) (q (w 0x31e0638e33001e 0x13b4278826f1539 0xe8c4978b71057f 0x31c82644ed80fe) (w 0x21a408084ed11b6 0x65c04988d510fe 0xadc44f8513032a 0x1fc46b827f005a))) (q (q (w 0x292c60844ed9b22 0x2b2278c07f09e6 0xd04278886521b2 0x227c46c853110d2) (w 0xf2c0ca8197005a 0x235a056cd9109da 0x196417943cb8916 0xb8617088d685e7)) (q (w 0x235a172c2e511ad 0x19c446b448b8d26 0x13ce33a88d689e3 0x1a8a289c55d11ad) (w 0x259c46b45318cb2 0x158e32c85628abb 0x235a32fc66b11ad 0x19a446b466b8cde)))))))) (q (q (q (q (q (q (q (w 0xf2603f83c88cd3 0x1542178c65905e1 0x1fc2a6455180fe 0x19be34788d68a9b) (w 0x1ada338c69511ad 0x1fc359467580fe 0x1a2e03f86b48cef 0x235a242c48511ad)) (q (w 0x124446b4487890e 0x18ee03f863a8923 0x1b4231bc07f0c6d 0x1fc31c468f80fe) (w 0x1a4e03f86d28c73 0x1b522a7c07f0a9d 0xba446b469580fe 0x1a4634888d685d3))) (q (q (w 0x18f2175c2eb11ad 0x1fc502463d80fe 0x1a8e53588d68d2f 0x2b0a2b0c6590ac1) (w 0x2ab446b46b380fe 0x1ade59c88d68d6b 0x235a368c07f1625 0x1fc57646d3965a)) (q (w 0x1bf659a88d68dab 0x2942380c07f1615 0x2eac46b47038cb2 0x1c9603f892e8e13) (w 0x235a394c07f1269 0x1fc37644b98972 0x1d0e03f883c8ddb 0x255a3a4c07f15f9)))) (q (q (q (w 0x1fc41f47d780fe 0x1fb641a88d68fc7 0x2dc2402cb4911ad 0x1fc657480780fe) (w 0x204648388d6901f 0x235a409c65917f5 0x19645f6481b98d2 0x1d963b288d69053)) (q (w 0x235a415cc7511ad 0x30b446b482d98ba 0x20ce6a288d6905f 0x235a41acd4111ad) (w 0x1fc49c483d9b16 0x210668888d6907f 0x30ea421c6591a9d 0x19646b848458cb2))) (q (q (w 0x214e03f893c9093 0x235a42cc07f1885 0x376c46b485b93ba 0x1d1e3a388d690c3) (w 0x1c6a439cda511ad 0x1fc3bb471b80fe 0x220632c897c8eef 0x235a442c95311ad)) (q (w 0x196479c48899bea 0x224632c8db8911f 0x3c6a44bc6591989 0x196442348998cb2) (w 0x232668388d6908f 0x235a46ecd3711ad 0x2cbc46b48ed9e7e 0x240e03f8b0c9203))))) (q (q (q (q (w 0x235a483cf5911ad 0x3d4c46b49119eae 0x245e32c8c409227 0x296248ccf5511ad) (w 0x3fac46b492380fe 0x24ae4e388d6924f 0x235a497d00911ad 0x19647b44933964a)) (q (w 0x24e603f8ff6926b 0x35920cfc07f033d 0x1fc7f3493d80fe 0x252603f8a9e9287) (w 0x436a4a8c07f19a1 0x1fc2db495380fe 0x255e32c8c3e8b6f 0x7a24acc98311ad))) (q (q (w 0x1fc25841e980fe 0x108e32c84228963 0xd323b5c6590ed5 0x2fac46b434d8cb2) (w 0x258603f904c92bb 0x235a028c65900a1 0x1fc03a49639f2a 0x259e59088d680eb)) (q (w 0xc3a4a7c659129d 0x1964136430f80fe 0x1c632c807084db 0x235a1fac3f511ad) (w 0x196421947eb8fd6 0x9ce32c82728867 0x892073c0e711ad 0x1fc3c8422580fe)))) (q (q (q (w 0x5f60be88d68f23 0x235a4b5c65917c5 0x1964432460d8c1a 0x25b632c897490cb) (w 0x29b24bac07f14ad 0x1fc5af497d8cb2 0x63e0c788d69307 0x3b524c9c9e111ad)) (q (w 0x1fc3e149a18cb2 0x268e03f8b0e8f87 0x324d2c07f1889 0x75446b400d80fe) (w 0xc1603f830483ab 0x415a4cec07f1339 0x7c446b49ab80fe 0x26be5cd88d683e3))) (q (q (w 0x3da05dc07f0175 0x1fc57d40f780fe 0x10e02188d69363 0x235a4d4c9a911ad) (w 0x3b446b406580ca 0x13e32c804e81db 0x2f92237c07f08dd 0x108446b49b38cb2)) (q (w 0x271e03f8c3c8843 0x2e42024c04911ad 0x1fc20a49c980fe 0x9e01388d6882b) (w 0x182235c07f08d5 0x32d446b40618cb2 0x179632c85e49397 0x235a2bdc07f0af5)))))) (q (q (q (q (q (w 0x1fc35045058a0a 0x176e03f85da8d43 0x235a2e7c5cf11ad 0x1fc39e44cb8996) (w 0x273603f8aa28e7b 0x235a323c64711ad 0xbb446b46178c2e 0x174603f85d085db)) (q (w 0x1c8a27fc07f09fd 0x2f6446b472380fe 0x277603f8fdc93a3 0x235a382c70511ad) (w 0x1fc3964395872a 0x11d623a88d68e5b 0x235a397c07f0e5d 0x32c446b46ff8dfe))) (q (q (w 0x278655388d693bf 0x3a21a1c07f0685 0x1ccc46b40e98cb2 0x125603f84948e67) (w 0x235a314c07f0c51 0x1fc39c44f589ea 0x1be637c88d68e73 0xc1a3b3c07f0ecd)) (q (w 0x1fc147430780fe 0x1b2603f86c8851f 0xb32203c40711ad 0x1fc30042cd80fe) (w 0x1e263c488d68c03 0xe1a3cfc07f0f3d 0x1f3446b407f80fe 0x6760ce88d6870f)))) (q (q (q (w 0x2b2276c65909d9 0x218c42740ad8cb2 0x1e2e3c588b68cb3 0x27ea2bec57d0d85) (w 0x11cc4ed47cd8322 0x379a239c941054e 0x26cc37f484f8796 0x183c18a46ff843e)) (q (w 0x3ea218ac6e70dca 0x234c431c7e30aaa 0x196c34948d791a2 0x276e51986928cb7) (w 0x3a5a4f1c3810d25 0x21431c49e58b2a 0x308444d40858c76 0x3f4231dc8b51166))) (q (q (w 0xb4402749e788c2 0x308444e49e9913a 0x27324f6c8c3118a 0xf747a449ef85a2) (w 0x27de26f86b293e7 0x5f24fcc2c509e5 0x244432649fb8856 0x2094229464d9232)) (q (w 0x19e432688cf11b2 0x2e9c15682490dc6 0x14a430883171be6 0x1fcc3f142ad936a) (w 0x236427286b288a7 0x1e42326c529119e 0x241f98a31148e 0x302c1b9815f117e))))) (q (q (q (q (w 0x2a2c16288dd04fe 0x3ec07086cf0cae 0x246448888730fa2 0x19342a383cb14ea) (w 0x69c18b89b5055a 0xab629d86110346 0x193646e80e70a41 0x1394394833d117d)) (q (w 0x19341e588d9119e 0xebc63686ef1be6 0xc5c5478c630cf2 0x184415686e70492) (w 0x233c5c585228c9b 0x299c7208d2b02fa 0x9243268621174e 0x184440282ad0dce))) (q (q (w 0xcf4096464d928a 0x251432688bf1c4a 0x2a3c1bc86ed0f3a 0xab437383af0f0a) (w 0x333432b42ad8c22 0x14ec1248b890b66 0xab4282866f1112 0x137c2a642ad8c22)) (q (w 0x1c943ef852916d2 0x11b62368c5e875f 0x3a5c81183190cc5 0x22cc45688b50d72) (w 0x19363a188190fe2 0x1994367c1471505 0x111c32682d103d2 0x1d0c40c867914ce)))) (q (q (q (w 0x16cc5c485930ed6 0x42e412185611472 0x2a3c30886e706f2 0x111e1d78c63055a) (w 0x19940a384771a3d 0x224c31d82d103d2 0x16cc22386ef0c46 0x1fc433c83170b26)) (q (w 0x158451c87431032 0xde463190b90486 0xebc54786110dce 0x248c05e4447855a) (w 0xc5c16889e9078e 0x21341448fda817b 0x188c44980bd115a 0x111c32b864f1c82))) (q (q (w 0x158451c86ed0f3a 0x92412186790d32 0x2a3c63183792172 0x1dac30883af0dce) (w 0x133481140bd855a 0x3f5c4404243915a 0x8fa144c2ad017a 0xc5c0f48289029a)) (q (w 0x2f444083b506f2 0x5340f44289855a 0xde43b5828910fa 0xab405e8881076a) (w 0xde43b583170486 0xab405e8881074a 0x90e2d9846c817b 0x18441218b990f09))))))) (q (q (q (q (q (w 0xa260fb81408487 0x207c3fe858b0d19 0xcd419c874f0e2a 0xebe142905c855b) (w 0x68c31182111181 0x1a2c48f8e24876b 0x111e41288d9117e 0x1c6c507852909fd)) (q (w 0x3e5c18f446d8fc6 0x16bc4c9458b8642 0x1936272841a8c77 0xa2c3cc8a0f0c71) (w 0x38448946658496 0x20cc073c7d101ce 0x1b8e07d88068d33 0x261a3a7c67913f1))) (q (q (w 0x180c480866f17d2 0x11e425088588f23 0x10241f3856c88f3 0xc2c06d82f08813) (w 0xa240fc37102fe 0x158a3aac7550ac6 0x20ce0048dc50442 0x3874281845107c5)) (q (w 0x3892228cddf14b6 0x10944654503867a 0x164453888cc884b 0x29944dd8748909b) (w 0x140c4c580ba9223 0x247e2f688629233 0xeaa4c3c233041d 0x1c6a4c5c33d09ca)))) (q (q (q (w 0x3fc4449499393ce 0x37606e818293d3 0x215a4fccb8d0fad 0x228448249ff956e) (w 0x21342c888ac9143 0x21364dc84c68b23 0x3cc35386df09e5 0x6040bd84b5025e)) (q (w 0x5ee221893c825f 0x408c7ed84a11f19 0x24aa25ac83b1222 0x3c0c02e46df89be) (w 0x260a4dcc1a71223 0x29c03b431d863a 0x3b1c13540779c5a 0x29e31085ad1a26))) (q (q (w 0x140c13f83790e89 0x3b7a135c33d0792 0x8c467145ad9a2a 0x14de29b8b86940b) (w 0x3f92503c6072055 0x11640c64a0986fe 0x11663ce89450792 0x72c47287c104c1)) (q (w 0x1f062a28a7c84c3 0x54c21487ad0e69 0x218c4d5843900b6 0x1cd6720865282a7) (w 0x12be25785410dd1 0x15060c4890f1c49 0x1362374c29b1c11 0x15b433383e508ee))))) (q (q (q (w 0x88c10c8a6889b3 0x120c03685208f5b 0x5cc0e7856080db 0x12b2487c9470012) (w 0x14c22244ad8346 0x2c7464f83251eba 0x7524a3c9450ef6 0x1bbc4eb41d58b62)) (q (w 0x28362898bcc93af 0x163a1c1c0890705 0x16c437781c91762 0x257421788c88393) (w 0x163e4c2868e885f 0x8e414582851739 0xf8c3828d788d1f 0xf2c26e495d8a8e))) (q (q (w 0x135a4c2c54707ee 0x151c382895d090a 0x244c05587d0890b 0x26142428d8f11da) (w 0x2f9a055c5130c4a 0xefc242c8d5104a 0x24c12e894692bb 0x44434b86ed1306)) (q (w 0x28560dc8a909427 0x166c2b684030ced 0x107c654839e8b37 0x24ac4bc89d10abe) (w 0x19bc28280ed1192 0xed8dde 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,220453289410566),(6,6491079259499060065926141603659786),(7,139102583791803),(15,1121499123834839191),(19,842273745229897842),(20,8892371099301103132841),(22,1581239),(23,13356163207),(24,5534662808035803062311),(25,886396504000112936418603008072),(27,14966702233),(30,7969898747490334834823),(31,1035949972367917177),(33,122058341539954),(34,563016481592803357),(35,76171514118675878886400139),(36,1076463127560872050),(37,3506368),(39,70730646814484620961644594),(40,837770147750289523),(46,136901748514982),(47,1139531665762771132),(48,9334894774494520754291),(50,623997044324487282061497999474),(54,1035949974516048026),(56,1139547061341495411),(57,34759827421229969580310534),(58,9150666050929243381894),(59,623997044324496290913711562926),(60,284758549830683712087677796358),(62,544997681681326127),(63,4612194984013112729647),(66,7464223873909382567510261274902572),(69,13872496542763753201751),(77,69823804974938738677637293),(79,1058470169796796589),(80,1657386792527913033),(81,9187564043225508741272),(83,8892389116445841547433),(84,4612104892779514535976),(85,1058472920454709362),(86,58337349314986192985776143),(87,124258908258418),(88,76473192036149335736828076),(89,139104932765884),(90,139104194404539),(91,14020660535082456154172),(92,6368825186185023938097789209231366),(93,193522167414871),(94,139104395567159),(96,139102651064474),(97,579418808948415062281202778248),(98,282266651374322594358569009170),(99,9335174029558597247157),(100,563009333223759931),(107,824256599686324359),(108,134700644655253),(110,4462655063157798265682611194232972),(114,75263823593769874975285383),(115,124259243548786),(116,950359589014364275),(117,63475173277808086433841299),(118,76473745605124526861295730),(119,9150287690829002579996),(122,15791237168294584082458),(123,999883785577881622),(124,995394484165582994),(127,14905478146905801613352),(130,97863179329587),(133,11437373171306787553299),(142,75264487744112170787782809),(146,1121499123834757255),(149,100609340956698),(150,10552654625477481431160),(151,1544941100557331636090438912874897083627605042037095759986),(152,76472675473257231524511897),(153,100616522227758),(154,9150553451042148909206),(155,75264524664630714949877934),(156,1040454121751462041),(157,106114952986769),(158,869298093518225553),(165,139100771729565),(169,2332742054721804848279780642218002),(171,1044962122311065775),(176,8486502191235264340118),(178,747788327763868571996120236046),(180,517290344743233387603466977292448157933625),(181,8781708621217057087630),(183,1080995317913796655),(185,1058470170803527855),(187,102816284008587),(188,121508719665298),(189,1035927973074952234),(190,120960709116018),(199,1139547610090717298),(205,131954280636463),(206,100617461874802),(207,111234457600773039487164461),(208,222104838832168),(215,31131758528153741401669642),(221,16322417233370934451429382),(223,6125540257300004097690147737665578),(224,100616656707630),(228,9187519002831188582569),(233,139104932995288),(234,9187537021624724537458),(236,8633923006042299809964),(240,891425031574052344718489616454),(242,563016481593196636),(244,517946946456313882),(246,71939646596776408078753966),(248,1085498914386649202),(249,589330187723265483283046154375),(250,869298093518168209),(251,128102769434758),(252,9187455941986816770182),(265,70730388533078430749868174),(267,193522435817501),(269,126458267099283),(274,463901001343385614),(275,11585073224685896048666),(283,8701381527835383251056709337325594),(285,100617059377302),(287,9150404801458388541468),(289,9335174030107010637969),(290,1441220604597854264),(293,1441214007528095791),(294,56826413068072139926716430),(295,193521630543889),(297,606662256222175263997708968090),(298,132506923409578),(304,8670987630975894544551),(305,11142342363015744405542),(309,96723400707168341942870071),(310,1067475171840467059),(311,226506979254320),(312,1053964371145973907),(313,8670893063630325391475),(324,70427898675125208245993606),(326,1932160244524965910),(327,4612230998516883136529),(332,9335110971469178970284),(342,4126125166683064173642484422395012804478689324),(343,999899734335611001),(345,1139547609352470697),(348,8781492448434943303819),(349,139101979648157),(350,9298240006267967332527),(351,1020096747809294093638208528390),(352,8634112159971199967296),(358,2515303550009019421672902249234470),(364,71937727887666724293689483),(365,37783101309053562094321711),(367,100617462005907),(368,100617462112370),(370,102816485367922),(371,4169256924873861939225),(372,102816619585650),(373,100617327632498),(374,1017931725836279922),(376,819754100241612915),(377,837768498751094899),(381,1035946121862733938),(382,921139219441970303187357958226),(384,8855491099955487432747),(386,14316114619604186660881),(387,299612924567086856134644342824),(391,8191264180520071389206),(394,9335137989766931775669),(398,292764215570391063),(403,37783174906860530037088278),(417,792301272364126094732904570886),(422,7505115550093174195750185911320626),(433,1139547611097555148),(438,563013732679901276),(449,9187550524177672118287),(451,9187519001731743850610),(452,8486340029207381065789),(453,292766415130648598),(458,614085060385566118166249226354),(465,8389328925),(468,11806956639300933394492),(469,544997683224911928),(470,563016480049340476),(471,487304290122605574295806762269036482232358),(474,72846266976328511858794669),(475,76473561092630749182853276),(476,990907377078362251),(477,9335043359741414219832),(481,11806479192865622130736),(482,1499200),(483,175926223011888),(484,175926222979120),(485,14430134386),(489,106114483200145),(493,797172872199192590),(505,999917328266371207),(506,8781618549774399660146),(509,1058442681200550027),(510,4462655056206179551408873255616652),(515,8671010163816297185394),(516,13208332681419567013961),(518,1121523315976364201),(519,127243279833567804797796360),(520,1085473625619161256),(521,1058448728581857422),(522,292766964282245137),(524,160950038792278780000107315206),(525,544997684231733304),(526,623997044324487282064853745838),(528,1121514514984001650),(529,623997044287575754777027838067),(530,623996742056138868812214173756),(535,76473745623133974548381810),(537,1040433780786274419),(538,1630361895557537869),(539,1630361895557636173),(543,139100905865373),(545,126456051392551),(546,34456525938062699905761286),(547,9150449851751736344636),(550,111611974123661),(551,9335174030109896605879),(552,75264524642105019426275472),(553,359),(554,8154384215269987958920),(555,15503966254),(556,130875001411683892525989910),(559,503678055741797515926379177390889671024667),(561,7708211985078360140937538699092066),(562,6235706646178032672913),(565,14020088509751536082989),(566,1139516821214208080),(567,1135024764311765072),(569,1121528813870129327),(570,75264155635162102235725938),(572,517967839459205205),(573,4612231017211802509372),(574,1053964373361049739),(576,103375628089502813068115986),(578,9150666030035837132847),(579,14295916658),(581,136905640812658),(582,139102986346675),(583,8892375601248845799566),(584,14161174642),(585,76170997641370311213834382),(586,2535598340524442603861469882122289),(589,960732746783178471124440047654),(591,1116992773347090489),(593,9335137999660925690013),(595,8855473083357954695207),(598,71939757272713061050212525),(599,9335115470120399896733),(600,4575337528514627559512),(601,6235720156976914792593),(602,37783359595007339110342716),(603,563012080190840849),(604,9335020892325443477618),(605,9866182799),(613,9335174018562608398450),(614,9150449853955188408377),(615,9150666030035837517881),(618,1040455772025577647),(620,61484056442545548688442607980019204146),(628,1612345298024603689),(630,75262753529471965063405583),(632,134155586912370),(633,134154512908402),(634,1121522765482598514),(635,1441220608355999797),(639,111230510447945214617067600),(641,1441218405574606903),(642,1139547609687761010),(643,1004408832326492333),(644,15089945594790259646513),(646,11806479223652350386231),(648,106114617442449),(649,129208120270962),(651,1139540461721452699),(655,8191345276106266869906),(662,62129386946608),(664,1117027411990839411),(667,76473745650166570382098632),(672,292766964886224918),(673,614090803558139192279955792041),(676,616567892562534070508934848722),(677,9187577545773355704454),(678,23623073880),(679,23623073872),(680,23623041104),(684,1752057489169498129),(685,8276109519629990815796426610901030),(686,842271545871089778),(688,15436898419),(689,15705333875),(698,1058442131310518411),(699,118209782341767),(700,1004398935513636999),(701,48383880544270),(702,1121527714358689959),(703,9150666050924544794671),(705,579424553153906724231464738985),(706,1581110),(707,75264524673637914204881069),(708,33853944816841031007215656),(709,767611684168065468537604784168),(711,1589839395724034140),(712,1135012671697158205),(717,113652235457531251960594505),(719,309521584107542003042698534952),(722,14020088508102268690461),(723,15053083657681976754216),(725,9298244509318174605513),(726,8670839012187721556136),(731,193530690732124),(734,138554573144173),(735,52174531574125303540517569615538561070),(743,1139531664151781490),(744,111230473644551594700505136),(746,1085496714558021798),(747,193522167382096),(749,16644243548),(752,8781708649256550039720),(754,8191318250108308570227),(755,2957639),(756,824258249356419210),(763,16175161559),(764,1585335796432035869),(766,33853944816841031007174696),(767,61147003124512628533347499552801423432),(768,114857140314784724117102651),(773,1139539913307725997),(774,8523368657785053610098),(777,1035927976699158551),(779,1058464120469282930),(781,9187478466036227055766),(782,1612416770911297606),(788,4611978785391804391450),(789,1540331134025130066),(794,6368939076971017257972522568499240),(795,1657386792527921232),(796,1657386792527921200),(797,9335174024612338540658),(798,1657386792259289136),(800,1116998272919207993),(801,61057211016662830317445259),(802,1085490118025142441),(803,74225155981401),(804,869293696007659535),(805,999917878961627271),(806,544997684231725112),(808,435807790716356108556700885127),(812,9150449851753615007760),(813,114852565067381536404766771),(814,93696068076206599713513494),(815,134705409581170),(818,4169450606597081890863),(820,134705409843314),(821,124808731189362),(822,1085463728604979342),(823,139104933027954),(824,139104664330354),(825,13577366650333239771216),(826,1693419988130136120),(827,1693419988130267224),(834,105563585749051),(837,1693419988130267192),(838,921139219441970303187357696050),(839,37480722140570882396266543),(840,136905641074802),(841,1711436585663037500),(842,1711436585662906428),(843,180238),(844,1017931725769457778),(846,1121531011081502901),(848,12214525978),(849,118211057238130),(850,252231818252861462),(853,1139543212648112304),(855,213310893596689),(856,13651540942794041221170),(857,753752),(858,1017935575871864946),(859,9298276030116244635762),(860,8634112156672665083962),(861,8634112154473641828406),(866,37480722275687667310362664),(868,8120885328),(870,9335151511563211907259),(871,120959835725851),(872,30790016974870),(873,1139547610761887858),(874,48383880544278),(875,71939720181063231424790694),(879,139104931954777),(881,1237018),(884,6457139642003507781767),(885,69521462695449952620183705),(886,432),(889,91277847448039477437923375),(890,1058472919313989746),(891,14905446625006609326090),(892,118207097659506),(893,1139531665628430507),(894,1121511768218574962),(895,581888342461598770553766887558),(896,48384350666807),(897,9335169523761758765171),(898,1058472920589369458),(899,213856219643910),(900,1139534964968824946),(901,216055242899462),(902,218254266155014),(903,213308745809960),(904,222652312666118),(905,224851335921670),(906,224853617901608),(907,3449143),(908,37783101309046965024546833),(909,753744),(910,3547451),(911,1121528812863652044),(913,4362461201),(914,413),(916,66528238829624),(917,869298093920854161),(918,563012082002829371),(919,544997682688041007),(920,3514649),(921,623996741539576004203577925746),(922,8892402629995918655633),(923,34457485285851971472023562),(924,103670001262959567227592760),(925,1058448728514551943),(926,62126769537041),(927,100617059246215),(929,420),(930,1139543212648005808),(931,118761685311602),(932,416),(933,216057524879400),(934,1085494518957400233),(935,115456573587507),(936,824251650810200202),(937,9334597487985141751864),(938,72846304031963837982122099),(939,162181455118376),(942,3186987),(945,556754126814246795081845493647221792817196),(946,76473450479735696176791666),(947,123617277250579846629040168),(948,100617260572810),(949,1139543209829310579),(950,3547439),(951,3186995),(954,1085496717980688557),(955,50582903799830),(957,3547447),(959,36270136028414079079350296),(960,1540348726211133462),(962,1139543211641249949),(963,623997044324505298112966164651),(964,1121514518407086194),(965,8855301948774091194429),(966,13208332681418425950255),(967,6369444173129812637842476311650351),(968,1139547611097555058),(974,3547457),(975,4612167936026800963631),(976,3099395317538511470598),(977,3219787),(978,218258695880776),(979,3252563),(980,222656742391880),(981,224306009833544),(982,8670811988390598467730),(984,3318087),(986,3285329),(987,3318099),(989,1139532765609566362),(992,76170960711863813679972508),(993,1441187618846343197),(995,3187027),(996,138548934615101),(998,61963241226527355190780044),(1000,124259243802738),(1001,3449175),(1002,3514711),(1003,428),(1004,4575211411229903487004),(1006,36573880323514957748928556),(1008,8781474434036165386382),(1009,424),(1010,16175054894),(1011,131957099831405),(1013,968374535534567538),(1014,124259646742642),(1016,3449191),(1017,3481959),(1023,3416427),(1024,3481963),(1025,2973983),(1026,139104060350578),(1027,213014),(1029,1053958323832209555),(1031,7707625170669437038695704552898632),(1032,118761685827698),(1033,70730351792734113755660403),(1034,9187397371002539376776),(1035,3416435),(1036,3449203),(1037,1139547609486778482),(1039,544750443698991235197847158899),(1040,3506241),(1042,136352328237113),(1044,8191345278307035332723),(1045,9335174030109561127026),(1046,136903694655602),(1047,999920074092601458),(1049,4827785478651235886601713935761523),(1050,124259243827314),(1051,13356577748428912345130),(1052,252231819058167830),(1053,563013732679901244),(1054,9335174021861613166706),(1055,720976),(1056,1121520564580032626),(1057,58337570698438026057629811),(1058,6899902034917157068915),(1059,1135044010798555251),(1060,134705007009907),(1062,3247018815225808298006),(1063,8634076143821182287986),(1065,517972787932479526),(1068,63779392733266),(1069,1139547610090455154),(1072,1099009712664731762),(1073,517973337956999210),(1074,138555109056627),(1077,117659959230487),(1081,134155586953330),(1088,9335169526508390031475),(1090,846779546565165170),(1092,1139547610761625714),(1095,76171366540235082543718515),(1096,9335169523759611019379),(1098,1135043455740772441),(1099,626472622134709627167352127603),(1100,626472622134709627167352168563),(1104,1135043459901522009),(1112,1085463728873414795),(1116,69521130654015936266649614),(1120,71939572589096243238879400),(1124,139104932921458),(1131,1053968764360294442),(1134,8338874179505261527154),(1135,891425033308082321392344514600),(1136,11142698173774585741350),(1137,15503909039),(1138,129207784300683),(1139,224306345377817),(1142,118208976740466),(1146,1121515066753458342),(1149,1053964371146162323),(1152,1139547610761724018),(1153,32989308665882),(1155,128107534303346),(1156,1085498366912831664),(1157,1360149213027319825),(1158,3383583),(1159,581892876117889761751952605299),(1160,1121499123834781831),(1161,118207835979890),(1162,68723839205405),(1163,1062978718233084019),(1164,4464526444836547952695),(1165,6493974569610130817105),(1166,3449209),(1167,4612203994514123972650),(1168,1117012018828288152),(1169,481918149437308975),(1170,119311441690777),(1171,1139547609687883890),(1172,13872496542763753201752),(1173,139104932790386),(1174,1441214007528063023),(1175,1139547607540146290),(1176,11437499272096421175318),(1177,1121520564311597170),(1178,76171514195260711783161971),(1179,1837530776347484185),(1180,4611951761045328355370),(1181,1080990364070625361),(1182,26391433527334),(1183,544999334170386520),(1184,139104932995265),(1185,129357461045743320324849679),(1186,3547423),(1187,1072090531616993042837090254854),(1188,463901001410535438),(1189,11142297321521979711530),(1190,9187437903399454187670),(1191,626472622171607639805522198643),(1192,32989308600346),(1193,1585405623943790679),(1194,127005875372207),(1195,6936818044912748806259),(1196,9003029023752843591794),(1197,1139513522344231051),(1198,1117024661197561903),(1199,118761685926038),(1200,12483526678),(1201,102816619348082),(1202,15200662114419358572592),(1203,124257096065138),(1204,11437526296992653131814),(1205,851280397144834163),(1206,1121528811319795827),(1207,13577348635934797389872),(1208,1085496714558021771),(1209,1004403334030155942),(1210,1950094376000937998),(1211,157233853964302),(1213,1139543212648169641),(1214,70730351765679526212878451),(1215,136904768675993),(1216,9335137999664885547210),(1217,4362534960),(1218,1040449721490006130),(1219,10994750418568285085706),(1220,3514721),(1221,544997683157803063),(1222,72544146395566073649102998),(1223,10537361542),(1224,3416379),(1225,4169378538007927619633),(1226,3099395317540793450536),(1227,414379548592275504),(1228,3481903),(1229,3383607),(1230,36574286156372784414244886),(1231,842273747042107549),(1232,1135041810433212531),(1233,517946396431958042),(1234,32340979549721143571333138),(1235,1085463729074946190),(1236,1121528813870030962),(1237,58830449360938),(1238,8389361752),(1239,115461405974642),(1240,48384350666774),(1241,6899902032168378056819),(1242,16980353224),(1243,1117010367546597430),(1244,1121499123834855559),(1245,3416445),(1246,3514655),(1247,136905573982361),(1248,8670987650767506497709),(1249,106114953126063),(1250,213310893555784),(1251,16912711768),(1252,63779392602162),(1253,1121520566325100658),(1254,481917599077490714),(1255,1139516821147631770),(1256,9335174019114646208626),(1257,9150670557278186627245),(1258,999917878961684627),(1259,8670974120176542671014),(1260,1139539912099848367),(1261,1418702609883955260),(1262,481918149437284378),(1263,1058448729051324530),(1264,999917878961684594),(1265,14020088509751603241019),(1266,108203325485551235583762470),(1267,4169342507561641214001),(1268,783695062223036475),(1269,66524816007216),(1270,7261682063566002567025611843829807),(1271,4243233054552609906714),(1272,1040432130981970062),(1273,136354006147224),(1274,13208413754460270542886),(1275,1777756),(1276,47834259308566),(1277,1058466873141207154),(1278,563012083009585200),(1279,10552591531646619344918),(1280,74962293218737005958398120),(1281,1035930179346415643),(1282,32038784983802034270830602),(1283,8892402629445491744941),(1284,1414166021082071069),(1285,102816619372691),(1286,616566079321401124100653785202),(1287,3481969),(1288,777502516148493539412450148399),(1289,34457595885251622315941935),(1290,108208048432992958997258247),(1292,118211661627592),(1296,1918659564040838266886),(1297,32340684347767820887670790),(1298,11142315338119445266446),(1299,14966521945),(1300,100615380688935),(1301,13651153631026661179442),(1302,71939720181062681064751242),(1303,9298158924430633566362),(1305,3121467),(1306,8892402629995381784720),(1308,1139543212648317098),(1309,111834973357709642949214290),(1311,28110587807869520008265734),(1313,1139532765609935048),(1314,999917328333758611),(1315,1445686270402904086),(1316,11142090152090762821673),(1318,999920077649698963),(1319,1071960626908471438),(1321,11585073225236054728730),(1326,76473450479738993235148974),(1327,138546586230899),(1330,14020088508102268911676),(1337,999917328870465671),(1338,8191349782456284315798),(1339,130304208887976),(1340,134704738697353),(1341,15906463915),(1342,1053964373361049804),(1343,6936818045462168944774),(1344,136903694131305),(1346,1914056233065988110),(1347,16040878255),(1348,17833685210871661313736710),(1351,1139543211641364653),(1354,869297544030929050),(1357,1121530462131003561),(1360,109412029908191688335450154),(1365,16175128798),(1367,999917328870744214),(1368,1292580925569687590),(1369,122059885224090),(1373,100617461899411),(1375,4611978784842115661838),(1376,563016481593032760),(1380,252231819058135054),(1382,1666466566462398514),(1385,8892402629997260972201),(1389,74962256293718160435437736),(1392,157234122432534),(1394,1139541563380875469),(1395,114852565094406983399596124),(1401,842273747377684630),(1402,842273747377504394),(1403,9298023770806375309376),(1408,100616656593031),(1409,106115422724249),(1416,8486502191785355919560),(1419,11437526291494759424041),(1422,157236001693722),(1423,13208413754460270772294),(1425,136904701575337),(1429,1121530463808970968),(1432,1004403334030155945),(1433,9150638968851158327395),(1435,1058467972988420301),(1439,16175161566),(1440,999914579554689163),(1441,75264118773201901591347400),(1443,1396163716999209010),(1445,869297544366366874),(1446,307042983687456023622700843014),(1447,8892389088408227872910),(1448,11806425149669825175577),(1450,9335151511563212128460),(1451,1842129483595890698),(1452,1842040971433844776),(1453,195164521971718),(1457,12282150963),(1461,11437499272096353927190),(1462,75264635318068610969821394),(1463,75264635367608206870896850),(1465,17531416866987303042629638),(1466,8781442908838840983698),(1468,1666466560019808338),(1469,37783101318056363772248104),(1472,1666430276203339874),(1473,563012083009781840),(1474,139104932790485),(1475,76473745650166570851860680),(1479,14161469587),(1481,157242377297934),(1482,1085470876840091821),(1484,139103053611165),(1488,1139539913509281979),(1489,1085494518957662409),(1490,9187550532427432255689),(1491,1085498367919333552),(1494,8191327264457341984921),(1497,1085494517749383337),(1501,132506923581645),(1502,1071962826737049773),(1504,132504104444049),(1507,16175128791),(1508,1949911),(1512,1058467972988231819),(1513,1058466872805515403),(1517,1139516821147566234),(1523,62126769504303),(1527,68723839295536),(1529,1058452027854921882),(1530,111061009932371),(1531,9335174029561348718773),(1532,1139540460647653546),(1535,14832697501),(1536,32038452888361113923944458),(1537,13651113095329265180691),(1539,1139544862318362829),(1540,16712106073),(1541,98967926169768),(1542,136905372664009),(1543,9335137998015013806255),(1545,136903762043084),(1548,13651712129607257571410),(1549,13651712129613700161634),(1551,136903761952921),(1552,108203104088588605979025455),(1556,136904701575369),(1560,13208990271837423026246),(1561,1139540462862344349),(1562,139104932921525),(1564,1139547609687875765),(1571,108208048433055081739894822),(1572,224306345467980),(1573,8389263389),(1575,1139540462862180509),(1576,1139539913106366621),(1577,136905372663977),(1578,1139516821147631786),(1580,1085498367650693201),(1581,3408064),(1585,139104597278893),(1586,157233853972505),(1587,130307027779789),(1589,127005875183751),(1593,71939572589096242903318574),(1597,819738705199775883),(1599,1139532765072941213),(1601,11437274089914821189654),(1602,1842129483596013582),(1604,134702725243034),(1606,999910181373714586),(1607,9335169526511544508630),(1608,76473708738656327737770163),(1609,563016481593065532),(1614,13208413748962376736809),(1615,157236001693710),(1616,6368958884011645846577117779017768),(1619,36272091640008665385730100),(1622,139101174456480),(1633,136905574113449),(1637,139104932790453),(1641,1950089428668301334),(1650,1135007172125237302),(1652,1058448728716075162),(1655,224854087524358),(1657,1747432393037717551),(1658,1819489987075645487),(1659,102816485294234),(1660,76473450479738993033724076),(1675,103366643761299),(1679,1139532765609918618),(1683,9150670557827942441133),(1685,114912589840528),(1686,999918428382363802),(1687,623992811276126011666770133146),(1693,8486502191235264069766),(1699,562985691509047338),(1700,127005875363990),(1702,71939609680754869359984774),(1704,1135039063399309484),(1712,164380478373928),(1715,11437499272096421175334),(1718,213858971246598),(1729,11585118260682304167978),(1732,13651113095330943262770),(1735,1071985919098724522),(1736,9664061455),(1739,1540279456911474743),(1740,12483526683),(1741,1080966175620202523),(1743,1085496717980573866),(1747,13577668391508340703279),(1750,164378196393990),(1751,17531121683048928624328710),(1755,8781492448984833540251),(1758,824256600088977543),(1769,9335169526511208620205),(1771,1139539913509036205),(1772,8781492448434943377550),(1776,1139543212648366256),(1779,1053964372689502346),(1780,968374537145409671),(1789,106115422920864),(1790,9335151511563211866284),(1792,1139513522210095274),(1794,67103352950441142543122578),(1795,96217066512527),(1797,788223404620783751),(1802,1085496717980590253),(1803,1121530463741853863),(1805,1058467972987986059),(1807,1067475718978773158),(1810,175926223011896),(1812,139100771664029),(1813,139101174456496),(1817,1139547610761617589),(1820,1139544861982597307),(1824,132505379938449),(1825,999920077649698973),(1827,13355929156955920621615),(1828,139100838273117),(1834,136353804386393),(1835,14362542169),(1838,139101174358189),(1839,1071953480082833547),(1841,15772401839),(1842,118761685827734),(1844,76171514199768713148104873),(1845,1121518367436062921),(1848,15503966383),(1849,122059884806237),(1852,1103511113872875695),(1854,132504104632497),(1859,119311374590104),(1860,106115020071065),(1861,106114214731921),(1863,1697181528371671154694),(1864,102265051635847),(1866,8781699616766715854990),(1867,13208386729564038815782),(1870,12282093703),(1873,9187577558970112794774),(1875,9298276032309361516649),(1878,1121523862846480534),(1883,819740354534367366),(1890,118209782366361),(1892,846853145309211557603643629641),(1894,1071986469458231435),(1896,842273747646120104),(1897,106115422871725),(1901,106115489980585),(1904,106115422830749),(1906,224852074258438),(1910,1058467972317143179),(1924,118211594469526),(1935,76171182144862937689759914),(1936,122059884806219),(1945,118209782268039),(1946,8671010152272834715817),(1953,75264524642109965081100456),(1957,1630433370859986986),(1959,9150620988537844391975),(1966,1396163716999208998),(1967,6125438744705404038538038238920710),(1970,29058351118),(1974,1819518574713471015),(1975,118207768879242),(1976,1080963428250927248),(1986,8744797145060078903469),(1987,157233317101585),(1988,222659493994568),(1991,98967926202513),(1992,224308761436232),(1993,837770148085809267),(1997,129206240559238),(2003,9335151511563211907253),(2005,4612104892776360001542),(2012,8892402629995449114800),(2014,106114617417881),(2016,16175055023),(2019,792729753094307879),(2022,213858702778378),(2029,4362567728),(2031,136904768585881),(2032,1121528812057993369),(2033,1826902),(2038,13872496542763753201720),(2040,563012080190840879),(2041,891425031574052344718489354278),(2045,767614100285683728870908674075),(2046,2176950012070290743302),(2048,11437445226701466755094),(2049,8276139231400080858977336694308914),(2050,61479310120983581885907971940762877992),(2053,1085497268072161446),(2054,8195009592078595304595239553302568),(2056,222654258888719),(2057,1918673077040220094479),(2061,1085497268340654256),(2065,4362567736),(2068,1121528814004240556),(2070,1071985917487882413),(2072,11585037196439035723823),(2074,132503232192657),(2082,1139547611030405301),(2085,13429788193594314154028),(2087,103911432658991),(2088,62126769537071),(2090,136904701452441),(2093,1010267275345448851108805279782),(2094,7261399777570449922909246547361830),(2096,2398310943704054120463),(2104,16643727447),(2106,842269349062525062),(2112,130845172359183),(2117,19646963250823611354791942),(2122,4612104892778641981480),(2139,1121515068699803817),(2146,12214525975),(2151,138555109376087),(2156,16912711773),(2159,16107307089),(2163,106114953125934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569732 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x194a1cfc3a506e5 0x1bbc14e89a714ee 0x269e78f84ac92f3 0x18f419c80a911fd) (w 0x3f6c3618593113e 0x283c86f871b1306 0xa7445f8a178fc6 0x12b413f860b0536)) (q (w 0x2c7d54a1b8dde 0x22bc0eb8601029e 0x51c0298dd90426 0x236c64f8b1d0112) (w 0x68c37788bf113e 0x1bb44a287491376 0x233c27180371436 0x137c495854709be))) (q (q (w 0x6a41c18c9e9437 0x251450ec6ef113e 0xdc4168a1b0dda 0x286e26f8547119e) (w 0x13ca50fcc2907c5 0x158417583e30d22 0x72c0048a01174e 0xa742158519039a)) (q (w 0x25c45038e150baa 0x72e37786070346 0x23622eac4e50bad 0x282445f46078d92) (w 0x227c196802d058a 0x1c745708b1d01f6 0x21fc6cc86ed128a 0x1a462a388cf115e)))) (q (q (q (w 0x2752288c1970a21 0x25c608b84fd0a8e 0x27560d48ed11c01 0x261401583f70de9) (w 0x231c3c590228deb 0x186e2a3861a930b 0x240a06fc0df05f5 0x22dc40389850636)) (q (w 0x78c65049858f16 0x1e7438e83c71c4a 0x213e2a3884e9403 0x1c42503cea3006d) (w 0x2d1c1928f6d0372 0x418449e4a318222 0x28de3f18999144a 0x28f619d8101064d))) (q (q (w 0x1bc2520c55511e5 0x334c37640498092 0x129e4538893094e 0x1d3e394874f0da1) (w 0x113a4f0c54713c1 0x189c0b5444f805a 0x29162a38a4482d7 0x160a421c02d1085)) (q (w 0x18843c34583834a 0x12b631384ac8f0f 0x1b22c3c6210b0d 0x24c389406d8a8e) (w 0xf1c1ac82649497 0x1e743b6818b14a3 0x295602586ed137a 0x226c45587191095))))) (q (q (q (q (w 0x212e45388a5113a 0xb8252bc2d30649 0x4e408a8c0b1066 0x7246358d4912aa) (w 0x151c37789f1039a 0x11c0bb41c9806e 0xdc39f8a0b0012 0x29661e58520808f)) (q (w 0x3a5a176c2ed0d31 0x10ec51f445388a6 0x197433a4a5b8802 0xd24387465d867a) (w 0x13dc7ed89830722 0x28a233ac7250f26 0xdec0d74a2981f6 0x28a44e689230196))) (q (q (w 0xd7402c835e9453 0x240c18d880694c3 0x40b432182c294c7 0xd0443442c38442) (w 0xb34431434191b2 0xe4c3148fda8c87 0x18a61108ecc8727 0x1c6c81182371fb5)) (q (w 0xc5211bc8210d66 0x1c4218ac3b31732 0x1c2c3d740fd81fa 0x223407788868767) (w 0x136c01181f681df 0x32320a1c5470286 0x2ffc4fd41f7885a 0xf2c6338924885b)))) (q (q (q (w 0x1ada26dc54713c2 0x2abc1f146b78abe 0x151c5d647af8a8e 0x299e13a889293f7) (w 0xbea534c1b91d1d 0x25fc4344a6b822e 0xa2c4ba86ec94db 0x1a1e343909494df)) (q (w 0x1542538c33f0d15 0x3e4462484c90802 0xa7c1e645518a5e 0x24343ef821694ef) (w 0x4c00a8852842f 0x1acc60488d89507 0x149c2948fe30176 0x1a5a545c4270a4a))) (q (q (w 0x1d7c3d3847f021e 0x8cc6d7820b1506 0x26240a38a8b0b8a 0x126423b87ff0fae) (w 0x198c33c866701a6 0x82e2aa8749102e 0x43c1f584e30991 0x1ee47f1870d0f4a)) (q (w 0x10e421384290a4e 0x51c10588631356 0x126423b87d70faa 0x155433380d30cc6) (w 0x26aa105c749102e 0x233a3d2c05900b6 0x2a0c83a8a45190a 0x1ee43de870d0016)))))) (q (q (q (q (q (w 0x54c21c84270852 0xddc0fd88631356 0x1e9410582c501a2 0x51c2aa87d7137a) (w 0x29220a9c8af1126 0x276485b420b83c6 0x84610888928f4f 0x51c3dccc890d81)) (q (w 0x41616281048f7b 0x6fa3a9c7530d65 0x53c53441bf86fa 0xa343a749d982a2) (w 0x1974263428d8fae 0x197648e87170fa6 0x543598a5b107d 0x131c403869700a6))) (q (q (w 0x26c4263c7d70faa 0x289c7f181030e9f 0x1c144e58a1e8fa7 0x272a382c42b0a32) (w 0x16c45064487890e 0x322d8c5470dde 0x3639889bd0f26 0x116622c81ab0645)) (q (w 0x16c428987050bc1 0x187475645b18dde 0x1cc63e988688e0b 0x31ac6a481151065) (w 0x1bbc0c6808913e2 0x1f4e0e687310a8e 0x1f4c419c0fb1a91 0x3f8a3e9c731006e)))) (q (q (q (w 0x26f43e9491da0e2 0x43143a747d38fae 0x3f8c48e87d31363 0x6f4388875a923b) (w 0xc9419c80130eb7 0x22bc168814f1262 0x1dec2b28257113e 0x201c34b80530dda)) (q (w 0x37640d449cb917e 0x2244e587b98f72 0x1bbc4038697028e 0x151c46790c51646) (w 0x24743e9803709be 0x1bbc3dc491d8e62 0x151c3a788ce8f73 0x1f4c46790c5123a))) (q (q (w 0xf042df47d38a8e 0x213248ec9310b7f 0x236a367c6d50d9e 0x1974193879704d6) (w 0x10ce2198ada864f 0x8ea053c2a3014d 0x17a40048b4f022a 0x1cc439f809d0e62)) (q (w 0x13943a7465d91ca 0x61c3cbc8d90dab 0x1f5c4de86a11726 0x15847f1865d109b) (w 0x197639880370fa6 0x437c4e5c607119d 0x19762a3865d13e3 0x1bfc46080e108c9))))) (q (q (q (q (w 0x2641308ce91a5e 0x303c20989d71b6e 0x239439886ef043e 0x6a204cc9d30552) (w 0x98639885e90c8a 0x4445b5441391ca 0x1394088832688cb 0x22fc46c889f104a)) (q (w 0x26420988af1fc6 0x1f4c2b0865d13a6 0x6a204cc731006e 0x19e4432823b18c6) (w 0x2ec04581150a52 0x234446c80090bd2 0x1cfc46a8731006e 0x1cc401b856111ca))) (q (q (w 0x227c4c588d4864f 0x209c19388bf11b2 0x26446787250fbe 0x1a7204cc5470fa6) (w 0x6a47ef86c10b66 0x2eec3988fe1183e 0x1cc401b80991c2a 0x6a2193c7d30ac2)) (q (w 0x17a402884231bae 0x285a209c5610e62 0x138c14b8a1d1996 0x22fc42888d509be) (w 0x26f446790df107e 0x26419384130fae 0x1f4c2b0854711ca 0x1192211c731006e)))) (q (q (q (w 0x227c58e8c9f13b2 0x108c05288af11a2 0x1f5c4de88cf04ae 0xc9c20986ed0ef6) (w 0x15842a388e50132 0x29639880370fa6 0x29410a8dd7134d 0x239404c86ef0826)) (q (w 0xc9c2b08731006e 0x1e9c0d440a58fa6 0x143c61c8c1f170a 0x27c0b982bd1b1e) (w 0x26419380a5043e 0x158439880370dde 0x43c38340998fa6 0x2714026874f0212))) (q (q (w 0x139405d840908f2 0x23642aa84350bd2 0x234446986070352 0x1cc401b8051119e) (w 0x1d243ff87250fbe 0x2642a387430fe2 0x187447a409f8fa6 0x1c1419840a58d86)) (q (w 0x29426f874f01f6 0x3062052c7430fe2 0x1e820b9c4df097a 0x1acc084843708f2) (w 0x155402681730e9e 0xf9c1f588d30012 0x6a455d88d1014a 0x14439f88cf013e))))))) (q (q (q (q (q (q (w 0x205c3ff8731006e 0x1f4c04c85470e92 0x2963e988d0813f 0x22bc45f886513c5) (w 0x374c69388db0bd6 0x27c3e987251062 0x20fa193c731006e 0x3a5c0b9859318b2)) (q (w 0x294469855510a6 0xa741938f930356 0xdc377809f034e 0x1d2440b88cf0e62) (w 0x2642a387430fe2 0x7c0bb8008814b 0x4643a784e511b2 0xdc57980fb022a))) (q (q (w 0x11c69341738e62 0x1cc45ca83a504a2 0x1cc401b8fe302e6 0xa22023c7d3014a) (w 0x1b04361866d0626 0x236462981a903ae 0x1cc401b84df09ca 0x1c09388cf0fa6)) (q (w 0x19c2a38003008e 0x1acc5fa862a80cf 0x233c035806f00ce 0x151c3eb87d5008e) (w 0x3cc14486c280cf 0x139446c8c530352 0x1c09388cf09be 0x1a442a38003008e)))) (q (q (q (w 0x1cc401b80671162 0x9f415181d680d7 0x11dc292806904f2 0x1ac359862b0a52) (w 0xc033869102b2 0x233c39880370dde 0x1f4c3eb87d5008e 0x27451640678a8e)) (q (w 0x7ca035c6ef03ae 0x9f2015c6ef0056 0xac0a0801d0042 0x1a4403581a901e6) (w 0x236462988c10552 0xdc37784df09ca 0x11c46787d30e62 0x264033822b0a8e))) (q (q (w 0xae42688ce8043 0x1d3c2a390c5119d 0x151c02388cf0042 0x19e22988d28043) (w 0x224035d0c50d2d 0x234403381ab04f6 0x91c3278593119e 0x840d1829d0dd6)) (q (w 0x2643778731006e 0x8602385470fa6 0x228c0d487bd1639 0x1ee2037c547119e) (w 0x62434b81470112 0x30c2052c7d7137a 0x29426081110d76 0x151c3a187f1119e))))) (q (q (q (q (w 0x2364629806f09be 0x1cc401b84df09ca 0x151c3eb89bd119e 0x151c4d888ce80df) (w 0x2643e9806f008e 0xed2037c021008e 0x1cc401b806f053a 0x863e98021008e)) (q (w 0x19a023cf9111b5 0x1b0c7c981ab0b26 0x1f4c26f88d120e2 0x3db2033c1a70132) (w 0x193449f84790f52 0x23542aa89e508c2 0x23443a187f111a6 0x1be359883f0876))) (q (q (w 0xb14331855511a5 0x2364751832d0cf2 0x1d3c46880fb00de 0x3f8c3a4881700ce) (w 0xdc3e980990042 0x19e04f822d0e62 0x17436184c10c39 0xdc26f9071014a)) (q (w 0x1be3a187f10e62 0x3ec86f82b915e9 0x2344037874f107e 0x3f8c03381730346) (w 0x8439880370dde 0x9bc03940678fa6 0x6e4333908100a6 0xb4464f8b1d08ca)))) (q (q (q (w 0x234c44f88af0aaa 0x23444d884e311aa 0x1f5c4de87250dde 0x1bb43bd8749102e) (w 0x233c04c87d30042 0x20fa010c54700ce 0x54c58e406f88c2 0x95c46888d3113e)) (q (w 0x1f5c4de8731006e 0x19c46780990fa6 0x8601083530a8e 0x44464f83830149) (w 0x19e3eb89bd0dde 0x91204cc70109be 0x1c943c98bef0b7e 0x3fc404fc7491322))) (q (q (w 0x29c2d68690814b 0x843988fbd054e 0x54e7de8730814f 0x740a084df0af5) (w 0xc2c487873b0112 0x14740af90df0012 0xa9468b836f028e 0x6a42d6839719ee)) (q (w 0x1a4410f8bbd1e6a 0x1cc437780a702a6 0x3b4c010401d8042 0x840a98690814f) (w 0x842a387550822 0x27f4625888682e7 0xf3c0cb827f21be 0x8439883971bf6)))))) (q (q (q (q (q (w 0x6a4423854283af 0x3c05388db03ae 0x151c0a981730d22 0x7401088d30ac6) (w 0x1a4200ec731006e 0xdc01081739f7a 0x25b442641f38e62 0xdc01688cf0822)) (q (w 0x151c01081f30e62 0x1cc474481d68457 0x29c0d441d78042 0x158415e88d303ae) (w 0x236c1158731006e 0x740f98547001e 0x2c0c43c401d8042 0x437c4268c4b00ce))) (q (q (w 0x26c426f801d1d16 0x7cc00788db0456 0xb44678731006e 0xcaa00ec5470042) (w 0x8600e81cd05c2 0x313a053c01d1351 0x139425841d79f0a 0x8ae3bd845883e7)) (q (w 0x175c200801b147d 0x26242648d970646 0x1ce429781511336 0x24642a087930f36) (w 0x9ee19e83810a1a 0x22a2115c6ef0455 0x18ea144c8a30962 0x141415d8b99183e)))) (q (q (q (w 0x12d2153c01d0e62 0x160c01442b98702 0x20fa014c5470546 0xaa439a42bba1be) (w 0x209481142bd8dde 0x25ca185c8bf05c3 0xc4e0e681a90536 0x184415ec8050579)) (q (w 0xc9e3988037003a 0x1e2c4de898b0259 0x22fc44f830b0fae 0x192096c547119e) (w 0xdc14d801d064e 0x101c36b40658e62 0x68c0e282a10af2 0xdc00e85470dde))) (q (q (w 0x14fc2e7430b8e62 0xcae2a3802a864f 0x8639880370042 0x1f340c2851b135d) (w 0x2ffc15d81910106 0x29c26f8501183e 0x1a440798021105a 0x1a9a010c01d0e62)) (q (w 0x178c28e850f04a6 0x26c4ac89c11bae 0x1bbc28985e1042a 0x1cc401b801d0a8e) (w 0x2afc45d40a78352 0x19ac29281470d92 0x236c04e8dbd058a 0x397c29e845b1a56))))) (q (q (q (q (w 0x28d4329900b0946 0xf14467801d053a 0x1bbc7c285470136 0xdc0e682130112) (w 0x14fc0eb40f38e62 0x21720c2c731006e 0x22ec47e88f70e32 0x437c0c288db0d92)) (q (w 0xdc1e2831301e6 0x6a42a388cf0e62 0x29e3488021014e 0x16aa035c06b119d) (w 0x14a45ff854f08b6 0x29e053832a81e7 0x24335898f0771 0x72409c8bff05d6))) (q (q (w 0x151c63590550136 0x26e3988037003a 0x1494294858f01e5 0x19e4334809d00d2) (w 0x387c5958b75039e 0x11443c384bb0bd6 0x16a414e848f0c9e 0xdc2a386ef0b0e)) (q (w 0xa9c00e88db0e62 0x78c19a899480d3 0xdc50b81110456 0x1c6c29786ed0e62) (w 0x138c45f88db21be 0xaec42584df09c2 0x151c467806921be 0x26c15385b1045a)))) (q (q (q (w 0x840d48691003a 0xae44534069814e 0x3ce44e889b114a 0x2ffc2a780411235) (w 0x602020c1910a52 0x327c0a38089149e 0x3cc02086ef163a 0x1943eb89bd1312)) (q (w 0x1a40c880810536 0x16c43548547119e 0xa9c46d8731006e 0x6a4348801d0136) (w 0x1b82010c0a70042 0x437c30340418a7e 0x151c467864500cb 0xac1858731006e))) (q (q (w 0xaea034c0210a8e 0x754591802909be 0x840e2830b00d2 0x863988037003a) (w 0xa600482eb0ed1 0x14fc2e78c510351 0x22034c01d0d22 0x1cc401b82a107f6)) (q (w 0x437c83886ce8103 0x1a4429f809b917e 0x3ec08a8f9b0102 0x1a411d8b010c8a) (w 0x151c4678731006e 0xaa41fd826080d3 0x1e5c46740a793a6 0x67407d80f38a8e)))))))) (q (q (q (q (q (q (q (w 0x274c0324139803a 0x1cc401b81390352 0x1960108547119e 0x263c21882c307f5) (w 0xdc37785e90e7e 0x55407541398e62 0x2424882eb022a 0x6a414d85750ca2)) (q (w 0x1940c880a70272 0x8439880370d22 0x354404d4065803a 0x247cd80810c52) (w 0x2c0432280fb022a 0x1a403281a30476 0x233c39880370dde 0x5c409f40658a8e))) (q (q (w 0x274292802502da 0x18a46958e950eca 0x25ec3558de10e8a 0x1bbc64782a30c06) (w 0x6a439880370a8e 0x1a4429f85cf18a2 0xa5c32c4025803a 0x2362034c3c71c4a)) (q (w 0x2063cd89890baa 0xde40408069117d 0x113446a80f10306 0x431404d851d1f36) (w 0x1942a388cf0e62 0x22fa034d0df0d22 0x9dc1bc808907b6 0x174c2ef86e704fa)))) (q (q (q (w 0x140e1851911ba 0x1bbc86280690136 0x151c4678731006e 0x173c62881a900ca) (w 0x9400e86910a7e 0x7430182bc804b 0x12b2034c731006e 0x20639880370c16)) (q (w 0x19401280690259 0x740d483270137 0x20601080650102 0x111a053c0bb11b1) (w 0x3ae46888d90b2a 0x7436d85d312b1 0x8407588d4825b 0x10433c837900d2))) (q (q (w 0x5fc2488525025a 0x240aa80f10322 0x15e400e82a107f6 0x14fc3988037004a) (w 0x26c0328081034a 0x2364272827a804b 0x236c2a388cf115e 0x233c862889f117e)) (q (w 0x9601280650a8e 0x140460f86091201 0x10600e87311256 0x2244168c53169d) (w 0x12dc34b84df11aa 0x1cc401b801d0e9e 0x151c46788af10a2 0x9445f804111b6))))) (q (q (q (q (w 0x1afc12a85ba8083 0x122c2808c1f0442 0x740d2882d0bd2 0xa2032c731006e) (w 0x1cc439f801d0aea 0x6a41508b308053 0x1cc401b80650052 0x281c32f88e48053)) (q (w 0x6a417581cb0012 0x1cfc00e823b065a 0x102034c731006e 0x194014806901f6) (w 0x1d3a014c0250042 0x8401287311436 0x151c4678029218a 0xa3c5f74025803a))) (q (q (w 0x21440d48dd311b6 0x437c45f88af11b2 0x233c39880370c0e 0x8ec0ce80210a8e) (w 0xdc00e879701f6 0xa62a388cf0e62 0x25e2020c02111a1 0xd2434340659c0e)) (q (w 0x24fc1d584610962 0x2ec22d806511aa 0x22fc46c860709ca 0x262402081a9045a) (w 0x259c2a388cf0fae 0xdc11d80290abe 0x9407980fb033a 0xcac00e87310042)))) (q (q (q (w 0x3e3c3f082d88053 0x1c6a020c6ef012e 0x33bc357892b008e 0x137c27084e3011a) (w 0x1d3c34b88070ab2 0x11e3eb89bd003a 0x3fcc2e183030d25 0xae46a38293069e)) (q (w 0x236c5f782450702 0x6ac3c187fb01da 0xcc438881a9058a 0x424087823b065a) (w 0x104428804701f6 0x22bc4698009009a 0x20c43f888bf11a2 0x1bb439287430f3a))) (q (q (w 0x1aa42a388cf0252 0x157c4b38933062e 0x1cfc00e8021004a 0x9639880370052) (w 0x1d3c2618701113d 0x743988a1b0c56 0x943eb87d5119e 0x8601480210a8e)) (q (w 0x36f4004811512c5 0xdc00e82e902ee 0x44414640258e62 0x236444f882509ca) (w 0x942a388cf003a 0x1d5c2c540298042 0x1cc403380368083 0x262023c547119e)))))) (q (q (q (q (q (w 0x4443988037098e 0x11c26f8547119e 0x840148025113e 0x33dc28d84f28043) (w 0x87c00e82e51cf2 0x327a012c731006e 0x144401b40299562 0x433a032c0210e62)) (q (w 0xdc0a98691001e 0x842a388cf0e62 0x137c023887880cf 0x3c46d89c71896) (w 0x1444239869121be 0x1cc401b815300ce 0x11e2a38021005a 0x843988173006d))) (q (q (w 0x3544484814080d3 0x18a43358bd301f2 0x33a404e812711ca 0x275c6db81c303de) (w 0x124c581829f0976 0x1bbc012821f0352 0x3c023802d003a 0xdc01085070a8e)) (q (w 0x9603480650e62 0x271c4de84df1439 0x942af88410fae 0x3c28380671606) (w 0xdc00e804700d2 0x8401688cf0e62 0x13dc679401d8a8e 0x9641988068043)))) (q (q (q (w 0x294a01bc01d1cc5 0x232c45489050702 0x44405588ce808f 0x38c093406581f6) (w 0x19e0a2813f0072 0x236444f850d11b5 0x22f2034c8bf115e 0x20645d84cd1582)) (q (w 0x6fa046c01d167d 0x119c4b24097868a 0x747e04099852e 0x21ec2c880448137) (w 0x845f74045917a 0x8604988db1ada 0x224a04ecdad0419 0x19f460140ab806e))) (q (q (w 0x1c1c3d58807019e 0x205c38787151ada 0x1184049809106fa 0x316c1a2834908ba) (w 0x2f9c3978a6f20a2 0x3ae00e86f081c7 0xa5402040ed8c4a 0x3e22078c37d06f6)) (q (w 0x33cc67a87c71d92 0xeb41a287d50a56 0x1b24811882117de 0xe2a079c4e50702) (w 0x324c46d40f9867a 0x25544498a11022b 0x1bb47ed871d04fe 0x36643428236824f))))) (q (q (q (q (w 0x4a629488af10fe 0x294c0238c931155 0x408c38e823f029a 0x1e4c03440478dda) (w 0x13ec4fd412d8e4a 0x233a09cc3f10b6e 0x1c943ef8139014e 0x4a429f8bff025a)) (q (w 0x13451041298a52 0x74400482850502 0x424087832f1fb6 0xbd4246837901f6) (w 0x233c1db86e512c2 0x4e624184890952 0x4e44098ba307c5 0x1c47e08a7d1126))) (q (q (w 0x4e600e80ed0ac6 0x4e42c890d9024d 0x6a2093c12901da 0x2e8c4094139862a) (w 0x1e1409c813f87be 0x4e600e856300e2 0x51c29084d30661 0x158c01284d5055e)) (q (w 0x5c34b4025803a 0xb540108d6d146e 0x13dc6a3895119e6 0x236c102838117de) (w 0x5e392879311a6 0x236400b80251125 0x158c3a681270272 0xfe2010c0ed0252)))) (q (q (q (w 0x5c44984d5005e 0x1d3409c802111b2 0x4a409388af0ac6 0xf7409f401781da) (w 0x4a40768563002e 0xb445044017803a 0x8645d88a91116 0x740388a1914f9)) (q (w 0x11c2818ce4804b 0x1c943c98591008a 0xbe376871d0042 0x962b18ba30049) (w 0x233c27288250775 0x4a4010802f004a 0x3b400b86ed0e3a 0x4a401280688043))) (q (q (w 0x3b400b87250f26 0x11c40c88066804b 0x127c0d4827f1766 0x1b941bc90231fb6) (w 0x12ac25284a9062a 0x1e1453e881307be 0x94034801d00e2 0x5c39287930042)) (q (w 0x235200bc12901da 0x224c46c88af01c6 0x5c07685630866 0xf2416880f08043) (w 0x209444f84852046 0x1d0c38b87250f26 0x140a012c56511aa 0x94457402f81e2))))))) (q (q (q (q (q (q (w 0x5e45f80170042 0x404a010c20106b9 0x967ed8975071e 0x51c2138aa11399) (w 0x11dc1028d1f1486 0x745554045803a 0xdfc53187c2808f 0x19e3928793029a)) (q (w 0x201c294814714b1 0x329a034c01d0d66 0x1c6c0648695087a 0x32639288310702) (w 0x1544653846b0e29 0x138c27080c90a5e 0x51c19c833501ee 0xe2c3ef88310faa))) (q (q (w 0x44439287d7100e 0x11f400440c9803a 0x224a093c82f01e3 0x74738412993ba) (w 0xf2c29f81268273 0x25c5f34127803a 0x1db4102828b20a2 0x224c37688d311aa)) (q (w 0x236407685650272 0x25e02388af062e 0x3e209fc1391125 0x25c09640f98222) (w 0x51648988ce825b 0xfdc1d581271309 0x244c26e84df028e 0xf2c1c580fb13c2)))) (q (q (q (w 0x49e44f801d067a 0x49c46780f9113d 0x25c46c8017115e 0x22fc09680ed008e) (w 0x25e6b68cf2802f 0x236a07cc18b14a2 0x2772093c8d51fe2 0x398c4a7412d8d0a)) (q (w 0x54e00e80170ac2 0x4b64698d990259 0x740a988af0fca 0x155451d886282ab) (w 0x206446988d1040a 0x7453e84770e86 0x55429f809b1126 0x5c0388153115e))) (q (q (w 0x224c0fd827480e3 0x5567e3889282a7 0x5b600e8577007d 0x1d3c081873f10d1) (w 0xfc0b688cf09ca 0x279c2ff4171803a 0xdec27584ef1326 0x20944f585030756)) (q (w 0x224c0b888d1113e 0x170436388d501c6 0x20343c9807111b2 0x5c600b88af0e4a) (w 0x24a40b1867d0fb1 0x3a4421d846111a2 0x25f405386c909ca 0x38c449816d119e))))) (q (q (q (q (w 0x1445788d911aa 0x1f7c36380750006 0x5c0b88725104e 0x1362053c01d00e2) (w 0x3ec26f88d30aaa 0x262c19083ab119e 0x165444f82d1067a 0x22bc46c88d511a2)) (q (w 0x20643f88717014e 0x5c03881710e86 0xcf403e802e80e3 0x23ac45182d113d6) (w 0x1d0c38b87250f26 0x29e2c48692805f 0x1a4c1a4852f0b11 0x9145f784f70d2a))) (q (q (w 0x236446d88650702 0x20c43c9862d0b82 0x38e03888af0e4a 0x13ac27781690d15) (w 0x24fc40688271062 0x22cc2ca867b0e4a 0x5c645d88b7117a 0x1a4c0b686331395)) (q (w 0x2fbc7f888311126 0x19ec1c088d50e4a 0x5c0b888db11b2 0x5a20b6c07101c6) (w 0x14ac267893f09de 0x408c017880d1062 0x19ec1c08725075a 0x5c446d88d902da)))) (q (q (q (w 0xbe0718071002e 0x1c6c2f9828f08d1 0x1ed47c4867503ca 0x38e3b887730ede) (w 0x13ac3ee84350e35 0x20434583910152 0xc5c19e8503193a 0x198c06a80e305ae)) (q (w 0x20643ff84f70b36 0x18b43ce88270fe2 0x2164392874318b6 0x1ae40b886ed0cf6) (w 0x22ec45a88bd1166 0x38e03888da8103 0x5a610085f50b8d 0x14bc1a28349014d))) (q (q (w 0x2fbc1d690231062 0x1b5a053c3810e4a 0x7431182af1a4e 0x224c7fe89dc82db) (w 0x17ac11c80a702da 0x9fc1a283490d26 0x1c945f790231062 0xe04316803f0016)) (q (w 0x166c4ca416d803a 0xd2423586bb1146 0x14bc295833d068a 0x29c41388310fe2) (w 0x1c943a183ad2046 0x19ec0b6867b0702 0x20431680e311b2 0x29e00b8071005e)))))) (q (q (q (q (q (w 0x1d9c2f680a11f21 0x23bc47b88fd14ca 0x38e3928831101a 0x166a0b6c59f11e5) (w 0x11ec47589950aaa 0x14bc295823902da 0x19ec27b83ad0d26 0x2fbc12281e301c6)) (q (w 0x20c43f888db0702 0x1c943a18793104e 0x1c400b8081014e 0x412c4d5402f805e) (w 0x208c34683550b8e 0xdec1be87151012 0x114a038c7431032 0x260c03881e703ba))) (q (q (w 0x1b12040c5552046 0x25bc31e80a7847a 0x16541a283490782 0x10d42f7863681c7) (w 0xbe01788be82db 0x240c06682cb1349 0x117c43e4171900e 0x20644568147029a)) (q (w 0x7462d87ff0e86 0x54e13f815282e7 0x14a41ab86b10a41 0x51c33d81e50d26) (w 0x188c449417f803a 0x60e04d88928303 0x29640c384770f01 0xd1429480f90a42)))) (q (q (q (w 0x2c32387530a9a 0x51c04d803f1126 0x26f439287df0f26 0x1bb43b687d70faa) (w 0x61c45c4185803a 0x14fc1c5835714b2 0x228c501833d0a06 0x743928793028e)) (q (w 0x1a64135855e833b 0xc1423441a5913e 0x1c3c262837d07ce 0x14846b684770f7e) (w 0x10ec08783450692 0x2ec07b87530a52 0x69446784e50d92 0x1e4c0a38185033a))) (q (q (w 0x1f5c3ea87250fbe 0xbc00b801d0c5a 0x67630b8008830b 0x22bc46c818511b5) (w 0xf2c3dd887e830b 0xabc19841bf803a 0xa2426741c3803a 0xd1407c88930386)) (q (w 0x10043ec84a10e52 0x43c2908477098a 0x10ec07d81870222 0x1b2405d80f70a52) (w 0x5340df88cf09ca 0x26f439287df0f26 0x1bb43b687d70faa 0xbc0a388af11b2))))) (q (q (q (q (w 0x6fe00e8185002e 0x6441ca8063025d 0x1a8c08b80750012 0x217c1e58a591226) (w 0x137c45088950c8e 0x23fc47884b10132 0x6140df888d003a 0x22bc0a688d90e4a)) (q (w 0x18e0a3802f002e 0x26600e8121007d 0x46443441179226 0x512097c34b0386) (w 0x5820a2c0fb0222 0x14d20c2c01d0796 0x11a467a802507ae 0x1d4c21d83450692))) (q (q (w 0xfc32386c90176 0x404438987c50fb6 0x2440c288cf0212 0x23640c58f870022) (w 0x201c3ef89bd01f6 0x18b439287d70dda 0x9600e8fc11126 0x1d2078c01d01e1)) (q (w 0x12c446a4075803a 0x236403a864711a2 0xbc00b88db004a 0x137c20d402580c6) (w 0x233c0d289e1116e 0x22cc44d84cd0222 0x3ec01780171176 0x1ebc215855e830b)))) (q (q (q (w 0x12e41e5869902fa 0x222c46788750a7e 0x22a403381110202 0x20943a9417d81f6) (w 0x6944678b1d136e 0x6140be87d7137a 0x18c40387250f26 0x69600b802f004a)) (q (w 0x10ac2e984af0f5d 0x26d452183790a3e 0x2abc06f85030abe 0x227c34c891313c2) (w 0x229a06fc01d0796 0x233c58e861303e6 0x6140be81a501be 0x3ec3928793005e))) (q (q (w 0x9440387d7137a 0x249206fc063002e 0x2784557855f085a 0x233c43b83cb0d32) (w 0x19c0888101111a 0x3ec06f88bd1156 0xbc00b8025100e 0x290a012c01d00c6)) (q (w 0x26f407a40638856 0x22a4531902281bf 0x1c1c67a867481eb 0x1e4c27b80912022) (w 0x10c435b417d8e4a 0x45c44580090a72 0x244c3518a590242 0x740a383cb0fd6))))))))) (q (q (q (q (q (q (q (q (w 0x3cc0978892822f 0x741c09023007e 0x53408b88d9119e 0x22bc01780170d8e) (w 0x334062403f804a 0x25440f180c5868a 0x2fbc81188071206 0xfc1c0831711b2)) (q (w 0xfe012802f115e 0x51c30b8f6f1225 0x19c531855f047e 0xe04811889f0d32) (w 0x3e4420084c481e7 0x61c2908b5708ee 0x2ec36480f70a52 0x54446c850d136e))) (q (q (w 0x26f43ef8793028e 0x233c39287d70faa 0xe04811864101e6 0xbc012803f115e) (w 0x201a00bc01d002e 0x298c4818951018a 0x408c0f1801701ea 0xfc457838117de)) (q (w 0x5e45f802f004a 0x962f7843b0c6d 0xbe19c82950791 0x204274807102e1) (w 0x316c2aa87f10ffe 0x1aa446888d30e86 0x16cc3c4403f802e 0x187c80d86550c0a)))) (q (q (q (w 0x5440a781ae8177 0x3ce08f82fa818b 0xe045c18a811075 0x5ac3f081a881eb) (w 0x47e27c86c2822f 0x2fdc37386150351 0x26d45c3904f025f 0x5ae2b1840d11aa)) (q (w 0x5ac08fc5af023d 0x5ae00e8e711126 0x1744295868313cd 0x164c05b86930ce6) (w 0x1e640ab89bb141e 0x17b41d488930f2a 0x5ac46d83811fe2 0x2354076856311a6))) (q (q (w 0x174c20681a882af 0x1a6c136881318a2 0x2cc37286e71052 0xe0434288db0a7e) (w 0x1c943c983a906f2 0x5c02388d502ae 0x24aa0abc01d115e 0x13e4306416b9036)) (q (w 0x7da0b8c3dd07be 0x265a0acc01d02b2 0x616294853f0d0a 0x17ac61a85930cc9) (w 0x249c36981a906f2 0x224c14581850a0a 0x24ac661813909be 0xae446d41398cde))))) (q (q (q (q (w 0x234c02388d50272 0x1aa4457815701da 0x304c38f4139802e 0x1b62b08bbb00da) (w 0x28e467c82410e89 0x13e4606415794ba 0x742418b42830b 0x234c5148a24834b)) (q (w 0x1bb43b688af02ae 0xb2c06241bf9126 0xe044698923144a 0x5440df88db00da) (w 0x29540c58281028e 0x26f445785610d2e 0x224c376876d0fae 0x1b600b88d10136))) (q (q (w 0x301c2aa804516f1 0x13e460988d3136a 0x224c45781d302ae 0x25441658096808b) (w 0xe045f7825b1a8e 0x24c022809791b6 0x158404d889300da 0x1d0c40c88af11a2)) (q (w 0x1b600b8c5b0ffe 0x3ec3fe88df0661 0x1f5c4de869716ae 0x1952062c7430fe2) (w 0x390430f8d9f2052 0xd744a688d303f6 0xb2c1bd81912062 0x366407c886905ea)))) (q (q (q (w 0x3ec087810304fe 0x22bc34b8a550316 0x1c743b687d7137a 0x5c39188510dda) (w 0xfc0c3874e81f3 0x1b1c0e9815709be 0x18b44578561002e 0x224c07c8093012e)) (q (w 0x158403688cf0136 0xfe45787250f26 0x34ec23b8b630ccd 0x1d0c40c869701f6) (w 0x1ec06e406d803a 0x1eec060853f087e 0x740d481471b32 0x14fc03d83fc812f))) (q (q (w 0xde434280b3131e 0x6a476280970256 0x144457904505e6 0x86c2bb8009002e) (w 0x4ac0a78e8e80f7 0x1ec46d8381096e 0x234c2aa806d1506 0x15dc004804d11ca)) (q (w 0x22bc468856104ae 0x201a026c21b11aa 0xdf41a181a101fa 0x24c048834706f6) (w 0x29bc5f3905110d2 0x5c0268893023a 0x235445787250f26 0x2e3c179404d807e)))))) (q (q (q (q (q (w 0x1b600e90450f76 0xf9c2cb8461081d 0x14bc7c880351892 0x2fbc25b872d052a) (w 0x1c84196806d11b6 0x51c6cc8d6d19de 0x62c07d810f0206 0x1d0c45788d10d2e)) (q (w 0xd646a87d7137a 0x207423b84e105f9 0x61c6b687bb0e9e 0x206445781471b32) (w 0x1b600e86c70e86 0x2cc29f812f1025 0x1b409583790d0a 0xdc46985551506))) (q (q (w 0x14445788d10d52 0xfc02688cf006a 0x14600e80170272 0x3a3c2a88a830ec5) (w 0xa440a8814f030e 0x2fbc25b872d0256 0xd402888db0702 0x234439287df04ae)) (q (w 0x1c743eb87d5115e 0xfc46a80170dda 0xd609c804d119e 0x16644e482d51441) (w 0x19e40508da700e6 0x14fc37386e50bd6 0xde41bd837d0d0a 0x49c049809104de)))) (q (q (q (w 0x224c537828b20a2 0x235402688cf006a 0x22bc392880d007e 0x157a01ac13911a2) (w 0x45a01fc18f006e 0x39ac5ff404d8c4e 0x13d42908ab30a8a 0x14600e83cb007e)) (q (w 0x19e40a389db06bd 0x2bc2788521058a 0x7e43614073803a 0x244c4838ab30242) (w 0x2dba03dc01d0796 0x741e5866f1036 0x1ee079807a812f 0x81413f80bb11a5))) (q (q (w 0x26443c98361078e 0x2ce4578741121a 0x8c0419035017d 0x34ec26e87af1d22) (w 0x6240c580fb0112 0x10544288e410166 0x236c1c0807b028e 0x22bc04d80971126)) (q (w 0x741e586fd09ea 0x19bc40d8b6c8047 0x2da03dc01d0796 0x243a086171376) (w 0x3ec0908529031a 0x51c6cc891314b2 0x2a1c1fa4083803a 0xb1413f88930fa2))))) (q (q (q (q (w 0xd7c1e3824b0012 0x37c4c887930242 0x20c0c58741121a 0x22bc46d838111aa) (w 0x51c02889e88107 0x14603d88db115e 0x437c07d90d90eed 0x15dc0268d3b033a)) (q (w 0x7404480f30796 0x1a54519835e809b 0x1cc33c82c50a52 0x157c3f38873015e) (w 0x1ce03d88db0796 0x26f40c480fb02c1 0x1cc02688931286 0x236c1c0808300a2))) (q (q (w 0x1bf401188d500f6 0x22bc00b83cb01e6 0x14042174023803a 0x63c121882b0352) (w 0x74c2af812d1266 0x26c44988af0f22 0x2d5c2ad404d802e 0x814101825b04b2)) (q (w 0x2fbc14282811402 0x214402688db0702 0x18b404d88930e46 0x1bb445783170d52) (w 0x1d0c3f887d7137a 0x234401a8023119e 0x1d42026c0170272 0x132c1ee8e8702b2)))) (q (q (q (w 0x21fc29f892b16aa 0x124443082c51412 0x19bc01f80370de2 0x1a1201fc01d208a) (w 0x224c8288379125e 0x23544578017007e 0x7ec74e8278807f 0x280441786270012)) (q (w 0x14a486c88931c36 0x3fc4469827f0522 0xe0415c8bef0e5a 0x13446a803f11b6) (w 0x22bc01186ed0e3a 0xc5c3548139006a 0x2342011c01d002e 0x1d0c40c809b008a))) (q (q (w 0x137c4d840358ac2 0x1ffc01a88cf03a6 0x5c011804718b6 0xfe04f88f8806b) (w 0x26fa022cd4711e1 0x28f433188690cf2 0x227c46d855505a2 0xf8c5dd88d311a2)) (q (w 0x20640c281a5115e 0x54a026c5610e86 0x351c04481ab0886 0xb4464f846517de) (w 0x233c457889f11b6 0x26f438b8035009a 0x5c02387d70e86 0x2e141f140358046))))))) (q (q (q (q (q (q (w 0x18945728ba5009b 0x1ce00e854880a3 0x1cc27c80631825 0x198c333867908ee) (w 0x18e00e85530ac6 0x18945728c1300a1 0x24c1be841880a3 0x27bc537905102a2)) (q (w 0x1ce3928793005e 0x14446a88d308ae 0x206444f82d100c6 0xd401188af0e86) (w 0x6f2028c01d002e 0x1d6480188d500e6 0x4c19a870b0e26 0x11941c5814f03be))) (q (q (w 0x2c7402988af05a2 0x206444f8111193e 0x1f5c3a189bd0e2e 0x1aa42b28051119e) (w 0x1b1c01a8023002e 0x7460d8b1080a3 0x332c15981a880c7 0x14fc62882991826)) (q (w 0x1ce00e806710fe 0x11dc5aa8c670dc1 0x155433186670cf2 0x21fc29f807311a6) (w 0x22bc03382d111a2 0x1d0c40c8035113e 0x5c02885610046 0x17ec31c4067803a)))) (q (q (q (w 0x15a45108c49123a 0x234446a84430aaa 0x4c19a871300da 0xe2c029814f03be) (w 0x44464f8b1d08ca 0x233c4d888af113e 0x26f438b871d00ce 0x1f5c3a186ed101a)) (q (w 0x5c35480510e4a 0x227a028c0350046 0x279c07a40678046 0x14ac434833509fa) (w 0x2943968bef048a 0x22bc46d88d5147a 0xd403387250f26 0x3a3a033c01700a2))) (q (q (w 0x53c1c0873d0026 0x236c46a8465024e 0x327c58e8053115e 0x1d0c4de8717113e) (w 0x8c03388cf0fae 0x3a3a028c051006a 0xae446940678e7a 0x11c45788db11aa)) (q (w 0x1aa434c816b0a26 0x1b600b80510046 0x2fbc39685090aa1 0x22bc46d88d50716) (w 0x137c3ef87d51256 0x4443a787250fae 0x1b44678047113e 0x1b600b80510046))))) (q (q (q (q (w 0x2cda039c1df0eb5 0x80c5ad4083803a 0x1e7c49c86630aae 0x206416888db10ca) (w 0x404480640978e86 0x268c0c589ef03fa 0x2c5c40c87d7137a 0x26e16887430e2e)) (q (w 0x14fc37281310a61 0x366406083b10326 0x224c04b809b028e 0x404467886911c6) (w 0x15940888107021a 0x6a204dc8af11b2 0xec429f81f50262 0x8b40de80971b22))) (q (q (w 0x1c2c0c9870f0eb2 0xcdc1a080130e0e 0x51c0a78d99067e 0x201c368832500a6) (w 0x1d0c38b809b0d2e 0x159446c88af05a2 0x39c41bc8128812f 0x136c29490d90dce)) (q (w 0x234c434898f0d66 0x51c26f83f7115e 0xf2c48989e109ba 0x1940888101119e) (w 0x19600e809701f6 0x2acc26f85390c19 0x233c1e5806914b2 0x201c0a38d990daa)))) (q (q (q (w 0x25c03288d9003a 0x26fc56684d680cb 0x1cc192406989fa 0x1ce1688931029e) (w 0x404467806910d1 0x22bc16880fb0222 0x13b40d44069803a 0xd741bc83cd027a)) (q (w 0x364412f83d3032a 0x14c6cc801300e6 0x1a434b8807064a 0x206438e88af05a2) (w 0x15943a186ed0e2e 0x13f44f0409780ca 0x44408088cf10d2 0x200c41b409b81f6))) (q (q (w 0x51c03b82050312 0x144c5598c6711a6 0x5ac0b884750aa6 0x224c01683cb0d32) (w 0x1de00e88af1ce2 0x20b459183d30351 0x1a5c4b084df1b22 0x26c03b88cf0e9e)) (q (w 0x19404b8e711126 0x196016889f003a 0x3fea03bc53f1865 0x161416889ef0886) (w 0x1db43a18717040a 0xb403288d30dda 0x216c24882ee812f 0x1fc478409b831e)))))) (q (q (q (q (q (w 0xa0c544832480ff 0x1fc37981b5050e 0x139c1a8407f82a2 0x82c6c18783013f) (w 0x23fc80880f70daa 0xb41df807f094e 0x1d0c38b88d3040a 0x444376871d0eda)) (q (w 0x24c58e814f028e 0x224c3eb89bd193e 0x3d2c291407f803a 0x29600e853f00ee) (w 0x2be14382831511 0x1bcc0da83251b36 0x24c03f80a51106 0x327c570814702a2))) (q (q (w 0x8142c28111163a 0x25c34c88cf11a6 0x1c5c3eb89bd1126 0x1ffc376876d0e86) (w 0x194016855f0e92 0x13f40a1897e80ff 0x64c0bf88ef0a22 0x23c4501886d0bda)) (q (w 0x2064392883100ca 0x11fa04bc8cf0e86 0x2ce33386630932 0x33bc3e780970aaa) (w 0x3ec088810d0202 0xb440a787431032 0x17c41008862812f 0x1cc2aa86631eda)))) (q (q (q (w 0x24c419280130e22 0x1c5c12b80970d2e 0x53c0a887431032 0x2854000407385a2) (w 0x19e424c847f0f96 0x5a433386631462 0x23ac47f834d0aaa 0x1fc438b82d100e6)) (q (w 0x1d243ff87431032 0x1ce0a7815100ca 0x64c41689c307a9 0x194501886d11de) (w 0x1c6c22e880e812f 0x172421385230a52 0x1d243ff87251062 0x20ea05bc01d0bda))) (q (q (w 0xd6c1ac82011462 0x5443a18717016e 0x3dc27186d5029e 0x236c00e81470222) (w 0x139c04b88d511a6 0x44436a80f709be 0xb40398699119e 0x161403f88d30abe)) (q (w 0x1ce00e814700ca 0x74477898d12fd 0x19ec2d08a70812f 0x64c3878a77012e) (w 0x23c41c4886d070a 0x15544758379119e 0x1c1c00087cb0166 0xb444d182310412))))) (q (q (q (q (w 0x209c016869903d2 0x233c3a188190e4a 0x3e441278094816f 0x25638687130e4e) (w 0x41c0868101016d 0x1cc58e880701f6 0x26f403f88d30abe 0x1ce03285850fae)) (q (w 0x14fc395893b09fd 0x20344758a030762 0xca05bc0650e4a 0x80421e862f1462) (w 0x14a42e585c50e36 0x149c29083ff084e 0x198c23b84991a3e 0x1c5c16885550cce))) (q (q (w 0x1ffc3a188190fe2 0x92019c01d0e92 0x120429a84370ace 0x3a3c3e787db049e) (w 0x1c9440687df19de 0x1d243ff87d70faa 0x960a78151029a 0xc942b9810513f1)) (q (w 0x1fc438b81b907d6 0x138401240bb8e86 0x44464f80f70176 0xb40198699119e) (w 0x54436387d7137a 0x9600e8147029e 0x148c2258e5d0c31 0x946cd853f00ee)))) (q (q (q (w 0x19412b855f016e 0x25a012c01d028e 0x77431c40339db6 0x1c3c19f85a11ace) (w 0xcc7de8883044e 0x15542e188eb10da 0x1c1c00087cb0166 0x268c1bc82310412)) (q (w 0xb434c81e905a2 0x206438b8725101a 0x233c376871d0e86 0x43e580b28067) (w 0xb444d185550412 0x26f458e87431032 0x201c08681070fae 0x43408080328003))) (q (q (w 0x2c7440380fb020e 0x1f5c4de8073004a 0x234c032855f0b0a 0xce01b802580fe) (w 0x41c02a82310139 0xde00881e91346 0x1a63a1881900d1 0x2362039c4430649)) (q (w 0x7f40f18a21066e 0x6d411289491ace 0x1fbc3e780b30aae 0x53c0c38cef00d2) (w 0x43440c85c102a2 0xb4401280730222 0xcc44987430e2e 0x2362034c02d00ca)))))))) (q (q (q (q (w 0xaac58b81a909da 0x7d417f83cd0e1e 0x7f47e68d67032e 0x21a4428809106f2) (w 0x62c0f489a30886 0x1cc08080691f0e 0x1f5c4de8893005a 0x19401987430e2e)) (q (w 0x2bc4a5406985a2 0x1cc46888d506b6 0x5440a286970126 0x1db43a18717028e) (w 0x249443440778dda 0x137c35985290106 0x40446789e10796 0x1dc4038b1d01f6))) (q (q (w 0x1a403bc7d7137a 0xcc4498025005a 0x13bc037402580ca 0x9601285848067) (w 0x92034c1470289 0x23c2037c01d1f82 0x6d4501879f014a 0x27bc16881471ff6)) (q (w 0x1db43a18717040a 0x1943a487ff0dda 0x1b543be809e80ff 0x35b40f188cf0e9e) (w 0x1bcc34c82c70646 0xefc46880730886 0x1db43a18717005a 0x1a434b80930dda)))) (w 0x34c06500fe 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4243233078742134218778),(6,1062277076313196304405106966538),(7,139102583791803),(11,16644571322),(14,223),(15,1121499123834839191),(16,11585037196439035723821),(17,105565600014401),(18,131954348867643),(19,842273745229897842),(20,391843957598109710),(21,16644751542),(22,1581239),(23,1441214007528054825),(24,5534662808035803062311),(25,8121098313),(26,1085473075795746881),(27,284758247746820774867673210895),(30,7969898747490334834823),(31,623992506203507668607664840750),(32,6287799533827022899667315317899304),(33,122058341539954),(34,76170812597398444479758378),(35,1974503),(36,999901933895573618),(37,3506368),(38,1139547609419579592),(39,70730646814484620961644594),(40,105565599457345),(46,136901748514982),(47,1139531665762771132),(48,9334894774494520754291),(49,916150893189927583728305856610),(50,15503728826),(51,279794096136881144175907651590),(52,559607235290459003131449958427),(53,14362787854),(54,127006479433793),(55,106115355762747),(56,492749472769627473792103522737424108576808),(57,93700237342093039540494358),(58,1117024664419754118),(59,594282251735206883130291445807),(60,284758549830683712087677796358),(61,1139547610359193714),(62,544997681681326127),(63,58337533503174062612340783),(64,60150082125198666234387639801687269432),(65,129207381934285),(66,7464223873909382567510261274902572),(69,13872496542763753201751),(70,1974507),(74,7139717699650020276733525065023494),(76,1035946124077359225),(77,76473745587089785239273586),(80,1657386792527913033),(81,9187564043225508741272),(83,37480722275687667914407976),(84,4612104892779514535976),(85,1925166),(86,58337349314986192985776143),(88,76473192036149335736828076),(89,111838108831314865306353682),(90,139104194404539),(92,6368825186185023938097789209231366),(94,139104395567159),(97,579418808948415062281202778248),(98,3711978096931407598737718757146634),(99,9335174029558597247157),(100,309521281802273089399047020599),(107,824256599686324359),(108,134700644655253),(113,7464233779847732975262144062267449),(114,75263823593769874975285383),(115,124259243548786),(116,950359589014364275),(117,238),(118,1925351),(119,9298276037809067155484),(120,1053963273177809030),(123,999883785577881622),(127,14905478146905801613352),(133,11437373171306787553299),(138,1134973634269118524),(143,136904701567177),(146,1121499123834757255),(153,100616522227758),(154,9150553451042148909206),(155,75264524664630714949877934),(157,106114952986769),(159,1892398),(162,84670046199831),(165,139100771729565),(170,792727002435403815),(178,747788327763868571996120236046),(180,13356005718149585920045),(181,139104932782194),(182,111234531356220838533414989),(183,1080995317913796655),(185,626455695180450689506892840987),(187,102816284008587),(188,121508719665298),(189,1035927973074952234),(190,37783396267782814931476486),(192,16175194158),(193,1974318),(199,1139547610090717298),(205,131954280636463),(207,111234457600773039487164461),(208,222104838832168),(215,31131758528153741401669642),(221,16322417233370934451429382),(224,100616656707630),(236,8633923006042299809964),(240,891425031574052344718489616454),(242,563016481593196636),(246,71939646596776408078753966),(248,1085498914386649202),(261,1360118426701742121),(264,102815948431406),(267,157788307914781),(269,126458267099283),(274,463901001343385614),(290,1441220604597854264),(293,1441214007528095791),(294,56826413068072139926716430),(305,11142342363015744405542),(311,226506979254320),(312,1053964371145973907),(313,8670893063630325391475),(342,4126125166683064173642484422395012804478689324),(345,1139547609352470697),(348,37783359595007339110342715),(349,16107307096),(351,1020096747809294093638208528390),(352,8634112159971199967296),(358,2515303550009019421672902249234470),(365,37783101309053562094321711),(367,100617462005907),(368,1116998272918495292),(371,4169256924873861939225),(372,102816619585650),(374,1017931725500735602),(376,819754100241612915),(384,8855491099955487432747),(387,299612924567086856134644342824),(391,8191264180520071389206),(398,292764215570391063),(422,7505115550093174195750185911320626),(433,1139547611097555148),(438,563013732679901276),(451,9187519001731743850610),(453,292766415130648598),(457,68723839049754),(463,1139513521673158810),(465,8389328925),(471,487304290122605574295806762269036482232358),(473,179771359182854),(481,11806479192865622130736),(482,1499200),(483,175926223011888),(484,175926222979120),(485,14430134386),(505,999917328266371207),(518,1121523315976364201),(526,623997044324487282064853745838),(528,1121514514984001650),(530,623996742056138868812214173756),(545,126456051392551),(546,34456525938062699905761286),(551,1139547611097399479),(553,517972787999858726),(554,8154384215269987958920),(561,7708211985078360140937538699092066),(562,11437499287489785290790),(566,1139516821214208080),(567,1135024764311765072),(574,1053964373361049739),(579,136904366006386),(582,139102986346675),(586,2535598340524442603861469882122289),(589,960732746783178471124440047654),(601,6235720156976914792593),(602,37783359595007339110342716),(603,563012080190840849),(613,9335174018562608398450),(628,1612345298024603689),(630,75262753529471965063405583),(635,1441220608355999797),(641,1441218405574606903),(649,129208120270962),(651,1139540461721452699),(662,62129386946608),(667,76473745650166570382098632),(677,9187577545773355704454),(678,23623073880),(679,23623073872),(686,842271545871089778),(688,15436898419),(689,15705333875),(702,1121527714358689959),(703,9150666050924544794671),(706,1581110),(717,113652235457531251960594505),(722,14020088508102268690461),(723,15053083657681976754216),(734,138554573144173),(744,111230473644551594700505136),(749,16644243548),(754,8191318250108308570227),(755,2957639),(763,16175161559),(764,1585335796432035869),(766,33853944816841031007174696),(768,114857140314784724117102651),(781,1121514518809354390),(789,1540331134025130066),(794,6368939076971017257972522568499240),(795,1657386792527921232),(796,1657386792527921200),(801,307043890308155370335036063782),(804,869293696007659535),(805,999917878961627271),(813,114852565067381536404766771),(815,134705409581170),(823,139104933027954),(824,139104664330354),(827,1693419988130267224),(837,1693419988130267192),(839,37480722140570882396266543),(841,1711436585663037500),(843,180238),(844,1017931725769457778),(848,12214525978),(849,118211057238130),(850,252231818252861462),(857,753752),(858,1017935575871864946),(860,8634112156672665083962),(861,8634112154473641828406),(870,9335151511563211907259),(874,8120885270),(879,139104931954777),(881,1237018),(884,6457139642003507781767),(886,432),(889,91277847448039477437923375),(890,1058472920454586482),(891,14905446625006609326090),(892,118207097659506),(893,1139531665628430507),(897,9335169523761758765171),(899,213856219643910),(900,1139534964968824946),(902,218254266155014),(903,213308745809960),(904,222652312666118),(905,224851335921670),(907,3449143),(909,753744),(910,3547451),(913,4362461201),(914,413),(918,563012082002829371),(921,623996741539576004203577925746),(923,34457485285851971472023562),(929,420),(930,1139543212648005808),(931,118761685311602),(932,416),(933,216057524879400),(935,5906292758),(937,1139477232084328504),(942,3186987),(949,1139543209829310579),(950,3547439),(951,3186995),(954,1085496717980688557),(957,3547447),(959,36270136028414079079350296),(966,13208332681418425950255),(967,6369444173129812637842476311650351),(974,3547457),(977,3219787),(978,58830448975883),(980,222656742391880),(981,224306009833544),(982,8670811988390598467730),(983,968390482211733654),(984,3318087),(987,3318099),(989,1139532765609566362),(992,76170960711863813679972508),(996,138548934615101),(1000,124259243802738),(1002,3514711),(1003,428),(1009,424),(1014,124259646742642),(1016,3449191),(1017,3481959),(1023,3416427),(1024,3481963),(1027,213014),(1029,1053958323832209555),(1032,118761685827698),(1034,9187397371002539376776),(1036,3449203),(1039,544750443698991235197847158899),(1042,136352328237113),(1044,8191345278307035332723),(1045,9335174030109561127026),(1050,124259243827314),(1051,13356577748428912345130),(1052,252231819058167830),(1054,9335174021861613166706),(1055,720976),(1056,1121520564580032626),(1057,7121285479051029528691),(1058,6899902034917157068915),(1060,134705007009907),(1063,1053960520640577650),(1065,517972787932479526),(1068,63779392733266),(1069,1139547610090455154),(1073,517973337956999210),(1074,138555109056627),(1077,117659959230487),(1081,134155586953330),(1088,9335169526508390031475),(1090,846779546565165170),(1092,1139547610761625714),(1095,76171366540235082543718515),(1096,9335169523759611019379),(1099,626472622134709627167352127603),(1100,626472622134709627167352168563),(1104,1135043459901522009),(1124,139104932921458),(1131,1053968764360294442),(1135,891425033308082321392344514600),(1136,11142698173774585741350),(1139,224306345377817),(1142,118208976740466),(1149,1053964371146162323),(1157,1360149213027319825),(1158,3383583),(1160,1121499123834781831),(1161,118207835979890),(1162,68723839205405),(1163,1062978718233084019),(1167,4612203994514123972650),(1168,1117012018828288152),(1169,481918149437308975),(1170,119311441690777),(1171,1139547609687883890),(1173,139104932790386),(1174,1441214007528063023),(1176,11437499272096421175318),(1177,1121520564311597170),(1178,76171514195260711783161971),(1179,1837530776347484185),(1182,26391433527334),(1183,544999334170386520),(1184,139104932995265),(1186,3547423),(1187,1072090531616993042837090254854),(1188,463901001410535438),(1189,11142297321521979711530),(1193,1585405623943790679),(1195,6936818044912748806259),(1197,1139513522344231051),(1198,1117024661197561903),(1199,118761685926038),(1203,124257096065138),(1204,11437526296992653131814),(1205,851280397144834163),(1207,13577348635934797389872),(1208,136903627317395),(1210,1950094376000937998),(1211,157233853964302),(1214,70730351765679526212878451),(1216,9335137999664885547210),(1217,4362534960),(1219,10994750418568285085706),(1220,3514721),(1222,72544146395566073649102998),(1223,10537361542),(1228,3481903),(1229,3383607),(1230,36574286156372784414244886),(1231,842273747042107549),(1232,1135041810433212531),(1237,58830449360938),(1238,8389361752),(1240,12214534231),(1241,6899902032168378056819),(1242,16980353224),(1243,1117010367546597430),(1244,1121499123834855559),(1246,3514655),(1251,16912711768),(1252,63779392602162),(1255,1139516821147631770),(1256,9335174019114646208626),(1258,9334894775044209459368),(1263,1058448729051324530),(1264,118761685434482),(1266,108203325485551235583762470),(1269,66524816007216),(1270,7261682063566002567025611843829807),(1272,136355549724816),(1273,136354006147224),(1274,13208413754460270542886),(1275,1777756),(1276,47834259308566),(1278,563012083009585200),(1279,10552591531646619344918),(1282,32038784983802034270830602),(1285,102816619372691),(1289,34457595885251622315941935),(1296,1918659564040838266886),(1297,32340684347767820887670790),(1301,13651153631026661179442),(1303,9298158924430633566362),(1307,264938815628590130272194052114),(1308,1139543212648317098),(1311,28110587807869520008265734),(1312,8855491060922825105507),(1313,1139532765609935048),(1314,118211057508499),(1315,1445686270402904086),(1317,1841998087325868042),(1318,999920077649698963),(1323,11437499269896189689875),(1324,999920077984972914),(1327,138546586230899),(1328,1414163272303001611),(1329,270248417060904986),(1330,14020088508102268911676),(1331,792727004046802990),(1333,1035946122064060530),(1334,136904768675864),(1335,62126769430542),(1337,999917328870465671),(1338,8191349782456284315798),(1340,134704738697353),(1341,15906463915),(1343,6936818045462168944774),(1344,136903694131305),(1345,517972787932028935),(1346,1914056233065988110),(1351,1139543211641364653),(1354,869297544030929050),(1357,1121530462131003561),(1367,999917328870744214),(1369,122059885224090),(1380,252231819058135054),(1385,8892402629997260972201),(1395,114852565094406983399596124),(1402,842273747377504394),(1403,9298023770806375309376),(1409,106115422724249),(1422,157236001693722),(1423,13208413754460270772294),(1425,136904701575337),(1433,9150638968851158327395),(1439,16175161566),(1440,999914579554689163),(1443,1396163716999209010),(1445,869297544366366874),(1446,307042983687456023622700843014),(1448,11806425149669825175577),(1452,1842040971433844776),(1465,17531416866987303042629638),(1469,37783101318056363772248104),(1472,1666430276203339874),(1473,563012083009781840),(1474,139104932790485),(1488,1139539913509281979),(1501,132506923581645),(1504,132504104444049),(1507,16175128791),(1508,1949911),(1512,1058467972988231819),(1517,1139516821147566234),(1523,62126769504303),(1527,68723839295536),(1529,1058452027854921882),(1531,9335174029561348718773),(1532,1139540460647653546),(1536,32038452888361113923944458),(1545,136903762043084),(1551,136903761952921),(1552,108203104088588605979025455),(1564,1139547609687875765),(1571,108208048433055081739894822),(1573,8389263389),(1578,1139516821147631786),(1586,157233853972505),(1589,127005875183751),(1593,71939572589096242903318574),(1597,819738705199775883),(1599,1139532765072941213),(1601,11437274089914821189654),(1608,76473708738656327737770163),(1609,563016481593065532),(1614,13208413748962376736809),(1615,157236001693710),(1622,139101174456480),(1633,136905574113449),(1657,1747432393037717551),(1658,1819489987075645487),(1659,102816485294234),(1679,1139532765609918618),(1686,999918428382363802),(1693,8486502191235264069766),(1699,562985691509047338),(1702,71939609680754869359984774),(1704,1135039063399309484),(1712,164380478373928),(1715,11437499272096421175334),(1718,213858971246598),(1729,11585118260682304167978),(1732,13651113095330943262770),(1735,1071985919098724522),(1736,9664061455),(1751,17531121683048928624328710),(1758,824256600088977543),(1779,1053964372689502346),(1780,968374537145409671),(1789,106115422920864),(1790,9335151511563211866284),(1794,67103352950441142543122578),(1797,788223404620783751),(1803,1121530463741853863),(1810,175926223011896),(1812,139100771664029),(1813,139101174456496),(1817,1139547610761617589),(1820,1139544861982597307),(1824,132505379938449),(1825,999920077649698973),(1827,13355929156955920621615),(1828,139100838273117),(1834,136353804386393),(1835,14362542169),(1842,118761685827734),(1844,76171514199768713148104873),(1849,122059884806237),(1854,132504104632497),(1861,106114214731921),(1863,1697181528371671154694),(1867,13208386729564038815782),(1870,12282093703),(1875,9298276032309361516649),(1883,819740354534367366),(1896,842273747646120104),(1901,106115489980585),(1904,106115422830749),(1906,224852074258438),(1910,1058467972317143179),(1924,118211594469526),(1936,122059884806219),(1945,118209782268039),(1953,75264524642109965081100456),(1959,9150620988537844391975),(1966,1396163716999208998),(1967,6125438744705404038538038238920710),(1970,29058351118),(1975,118207768879242),(1976,1080963428250927248),(1987,157233317101585),(1988,222659493994568),(1992,224308761436232),(2003,9335151511563211907253),(2012,8892402629995449114800),(2022,213858702778378),(2029,4362567728),(2038,13872496542763753201720),(2040,563012080190840879),(2041,891425031574052344718489354278),(2046,2176950012070290743302),(2048,11437445226701466755094),(2050,61479310120983581885907971940762877992),(2056,222654258888719),(2057,1918673077040220094479),(2065,4362567736),(2074,132503232192657),(2088,62126769537071),(2093,1010267275345448851108805279782),(2094,7261399777570449922909246547361830),(2106,842269349062525062),(2117,19646963250823611354791942),(2156,16912711773),(2159,16107307089),(2163,106114953125934)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569732 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c7404bc699119d 0x1f5c4de807f00d2 0x224c032855f005a 0x2cfc469806f0b0a) (w 0x62a012c01d004a 0x944574037806e 0x41c1d983ec804b 0x1e2032c111021a)) (q (w 0x1c5c34b83250126 0x111419140698e86 0x14c0da8093064a 0x8bc38886f680df) (w 0x61c112894900b2 0x63203cc107021a 0x25143bd818900de 0x1fe166878c80df))) (q (q (w 0x234446c8a5f1b11 0x1fe03f8e46813b 0x26aa04fc5811021 0x206433384771e42) (w 0x148a052c01d0e86 0x7429340af803a 0x2ee00e8a72816f 0x1ad2060c01d1565)) (q (w 0x745e840dd803a 0x3ce00e8a4c81bf 0x34b207ac01d1681 0x7452140f9803a) (w 0x40e00e8d1e81fb 0x34ea082c01d1c09 0x74721410f803a 0x47600e8de6822f)))) (q (q (q (w 0x39ca093c01d1dd9 0x744474129803a 0x4b600e830e8257 0x11f2097c01d0f75) (w 0x743254131803a 0x4f600e83f28273 0x26320a1c01d12f9 0x74138414d803a)) (q (w 0x55e00e88fa82a7 0x28ba07bc01d01ed 0x740214159803a 0x39600e80e48087) (w 0x20a20b0c01d0bc9 0x743994171803a 0x61600e846282ff 0x31fa0c3c01d0f81))) (q (q (w 0x74557418d803a 0x67600e8a748323 0x2962024c01d0091 0xa94449401d803a) (w 0x6f612b8228834b 0x202a0dfc21d1125 0x211444941c384ae 0x72612b8d4c838b)) (q (w 0x224a0e5ce0b1125 0x37a444941cd9b7a 0x74676d8892839f 0x3dc20e9c2571e85) (w 0x29fc44941d584ae 0x77e12b841c83af 0x7620f4caf51125 0x95c0ab41d984ae))))) (q (q (q (q (w 0x5de0bb889282af 0x30a09bc257026d 0x95c0f640c384ae 0x2c612b80b083db) (w 0x224a0f7d0751125 0x16bc02641f38dd2 0x5e0128016809b 0xc9408581131ebd)) (q (w 0x7de1aa81f5836a 0x25244a580551409 0x7d480241f99166 0xbfc0fc82d106fa) (w 0xa2c828802f17ce 0x1dec3b687250f26 0x7d63a188190dda 0x41441bc89d1124d))) (q (q (w 0x7f601288be83f3 0x164c29680a70c71 0x1c9440686c714da 0x233a053c2ff0516) (w 0xbc5f380a703ea 0x1b1c3548b5120a2 0x23540fe87250f26 0xde43048888814f)) (q (w 0x7f446a905103f2 0x2ac2e080a700f6 0x4c7fe40a7802e 0x4e64f8465163a) (w 0x11dc2b88a811391 0x3ec732895f07ca 0x1fc4376877b064a 0x14445641f58e86)))) (q (q (q (w 0x35b401b41f9804a 0x8d41bd810d0e1e 0x251481189830716 0x1440fe40378dda) (w 0x13f40fa4201804a 0x234400a85708407 0x12dc24a8e8f0c62 0xcd45f787430fe2)) (q (w 0x91453181510d2e 0x23541c087250f26 0x18d4167831b0632 0x78c376871d066a) (w 0x1c943c9824517de 0x1aa42e088db0702 0x7f41008017014e 0x1dc45740a7915e))) (q (q (w 0x1de1008317014e 0x252c17f833903ed 0x1dec3b68fdb1306 0xd445640a78dda) (w 0x23403b4035804a 0x774020407781da 0x260c6b3837d06f6 0xb44376877b2046)) (q (w 0x1c743c783c28083 0x7761c0879d0ef6 0x13660f804d0d85 0x78e012806d1159) (w 0x20fbc3df0a6d 0x230c46282c102e6 0x940288077004a 0x2904475400183f2)))))) (q (q (q (q (q (w 0x1bcc1e08d6680a3 0x5ce1688923036a 0x1161688205008a 0x7e62f683910109) (w 0x216c04d830917ed 0x8261008077062e 0x5c10481e30abd 0x127434441e380ee)) (q (w 0x2e0a106c36d0d66 0x2a4230883f0816 0xe345ac8823041a 0x22b400b86a9096a) (w 0x1c943c9802f004a 0x22f401288ad0402 0x1dc45a88b703c6 0xe44406808483c7))) (q (q (w 0x2f9c8288725066a 0x1b2106c07d0516 0x8242af806d804a 0x8260fe801700ee) (w 0xfa42b8421391b6 0x2dec31888e90372 0xae42958c010172 0x1c743968291092a)) (q (w 0x2fbc3a187f10dda 0x91419c83350702 0x25a05cc7250f26 0x54405c88f30192) (w 0x84c1c0824514c6 0x1aa40f18201062e 0x1e4c2af81fd002e 0x7f403680770e4a)))) (q (q (q (w 0x23e437988f0812f 0x404205cc28b1fe2 0x8946a38cf5059e 0x23fc1808bef1b06) (w 0x1db438e80b911d6 0x7f410481e30dda 0x7f40368077012e 0x252a04bc18300db)) (q (w 0x28a05cc1ff0502 0x183c591804d1826 0x188409b81d303da 0x158c464404d8b52) (w 0xda051c5a9009a 0x359c02081b10102 0x1d243ff86ed0ef6 0x1c401082ac806f))) (q (q (w 0x1fc4376871d0aaa 0x206416887490ffe 0x1fa010c3390e86 0x230c1608205036a) (w 0x1d243ff87f1118a 0xf0453040418e86 0x44c08580a70e0e 0x21bc24d8203119e)) (q (w 0x1db40da8173064a 0xb44376871d0ef6 0x18fc46440718676 0x26c18480eb1112) (w 0xc5c2af800110b6 0x28c00b806d00ee 0x1b403b8317012e 0x2bdc0274001802e))))) (q (q (q (q (w 0xd4036407f9196 0x233c30d8866806b 0x24c45a380fb0202 0x53c23f408185a2) (w 0x68408087b7100e 0x204274877f0026 0x1a0c0b4866708ee 0x230c16088cd0d02)) (q (w 0x1dec4a288c5009e 0x1d243ff87f10dda 0x1d0c40c82d10d52 0x1e4c12280368027) (w 0x8447840378e4a 0x7ec7348c728043 0x845f78d4704fe 0xc5c009803f006e))) (q (q (w 0xb440c086a90c5a 0x40368025006a 0xeba009c01700ee 0x1e4c7128983071a) (w 0x863a187f10e4a 0xcd401ac33920b9 0x22f40da80b90042 0x22d445686b91166)) (q (w 0x1db4036862d004a 0x43a187f10dda 0x1b2c723403780ee 0x13c16080411246) (w 0xb443a487ff118a 0x23a403881dc807f 0xdc01f804511f2 0x1dec00b86a90026)))) (q (q (q (w 0x401286ed0eda 0x446d401380ee 0xf8c2258fb88003 0x1b0c29485b3015e) (w 0x233c3a784df0c02 0xc5c34c80dd028a 0x1b40c088310abe 0x51c5f7827f0026)) (q (w 0x1e4c122838114c6 0x445780770e4a 0x28da009c1fd002e 0x81449182cf0632) (w 0xcd41c0801311a6 0x1c943c98001048a 0x11c0fe88af00ee 0xf840fb400180da))) (q (q (w 0x5e17f81f88027 0x7f2000c001113d 0x601280010046 0x2011c3450d1d) (w 0x2d4000402586a6 0x437c23688d4806f 0x41ce8e2b034a 0x14fc2468896807f)) (q (w 0x10600083a70296 0xb141b8837905c1 0x23440008555014a 0x3dbc492803c808b) (w 0x3f4294853b0bb6 0x17ac21384770e06 0x155443189ab0cc2 0x23440fd87431032))))))) (q (q (q (q (q (q (w 0x2433c869f01b2 0xda40ae8dfd112e 0x40fd8041008a 0xf646988bf0056) (w 0x14fc0978a7b1921 0x56c1d3818d0296 0xfc01e40418002 0x40df82110156)) (q (w 0xa541a281ba807b 0xde47ed90230a06 0x17ac2f88bf912ae 0x11600087250f26) (w 0x25bc14a8825060d 0x5b400d80450c6e 0x20342ca89e5163e 0x1f8c40087f30e4a))) (q (q (w 0x235446c88d10aaa 0xfc01e88d3117e 0x155441b403d8156 0xfe46887e31002) (w 0x1b60fd804591a6 0x36ba038cee10001 0x62c34b80cb0f4a 0x9fc1178a670112)) (q (w 0x2c7c2e881ab0036 0x20342aa859513ca 0x1fcc37689450e4a 0xfc46880250fc6) (w 0x1b446988d911aa 0x6a200dc0ab007a 0x4063839d03a2 0x236c48f88d0807b)))) (q (q (q (w 0xf446a81fb007f 0x6c05588d30422 0x18401e406d8002 0x3a408e403d8002) (w 0x467b8377038a 0x227c083809480c3 0x312c44140778022 0x17b403b80a108c2)) (q (w 0x20343ef803f00aa 0x201c46d88d50e4a 0xf403081470316 0x2514469806d00e2) (w 0xf600d80ab0dda 0x2036c2dd0001 0xe5c000407185c6 0x2061d0800080ef))) (q (q (w 0x204ac2190001 0x157400040978446 0x2860af80008137 0x2051c15d0001) (w 0xdac00040a582b6 0x2d61b38000814f 0x2063c39b0001 0xdcc00040c986de)) (q (w 0x3761ba800081b3 0x2085c3710001 0xddc0004113874e 0x4de012820e825f) (w 0x20a5c02505ad 0x844000414f85d2 0x56e0df800082a3 0x20aec39d0001))))) (q (q (q (q (w 0xd94000415f8732 0x5b61d2800082d3 0x20b9c3690001 0x37c00041819416) (w 0x6960e1800081bf 0x20d8cba10001 0x30e400041b997e6 0x3ce07980008377)) (q (w 0x20dfc83d0001 0x210400040f581ea 0x71642180008387 0x36ba0e8cbdb0001) (w 0x38ac00041d3804a 0x78e54a800083bb 0x20f6ce330001 0x38a40004117822e))) (q (q (w 0x7e6768800083ef 0x2093c1270001 0x221400041fd9606 0x80e71c80008403) (w 0x1cda102cc550001 0x75c0004209804a 0x83e139800083af 0x2108c6cd0001)) (q (w 0x255c00041e983d2 0x54e0a980008427 0x210ac99f0001 0x76400042199696) (w 0x55e0ab800083b3 0x20f8c1f10001 0x5dc00040438086 0x496092800082ef)))) (q (q (q (w 0x202ec05d0001 0x26cc000401f803e 0x87e3ba8000843b 0x2013c0270001) (w 0x277c0004221939e 0x89e0128b728447 0x2114ca8f0001 0x614000400f801e)) (q (w 0x8ae6fd8000830b 0x211accf70001 0x93400040b18162 0x7be0f78000846f) (w 0x261a11dc81f0001 0x32b4000423d804a 0x9064dc8000847f 0x2121c9110001))) (q (q (w 0x291400042458f5a 0x6360c68000849b 0x284a127c025128d 0xe7c0004253804a) (w 0x95e4ea800084ab 0x2024c0490001 0x9403c400192b6 0x96012806e80f3)) (q (w 0x1bea037c0ab11a5 0x44e089818d0a7e 0x26d436e8c131535 0x636057810b0a76) (w 0x3ec29d85150339 0x51c0b988070dce 0x7b412682f1031a 0x68419a8982831b)))))) (q (q (q (q (q (w 0x1ea445f889f0c66 0x14a427184e10e36 0x63446781711362 0x109c0f681a903b6) (w 0x26ac2f585ef0be2 0x23440fd855510c6 0x4c0378151007a 0x4e46a801b0156)) (q (w 0x1bc009803f11a9 0x19c45f401383f6 0x15c0f6821306f2 0x155443189ab0bd6) (w 0x1bb44a2818b0022 0x1840a38807020e 0x22fa033c89f11a2 0x1be11782311fb6))) (q (q (w 0x33406786bb0ccd 0x1bc0e94171820e 0x234c033806f80aa 0x1bb44a2818b0022) (w 0x1840a3880702e2 0x18a033c7431032 0x233c43884fd027a 0x1440048b1d0202)) (q (w 0x25144038067114e 0x51c3a188190dda 0x18e03080a30142 0x18c469806f007d) (w 0x1bb44a2818b0022 0x1840a3880702e2 0x221a01fc7431032 0xfc46388ff0726)))) (q (q (q (w 0x18c0308147014a 0x2ac00d803d0026 0x1f44053884e8027 0x4c0ad802b0037) (w 0x37f201ec0ab0abe 0xfe337885b02d2 0x234c0c2856b11a1 0x235446d8015049e)) (q (w 0x51c08e847713f2 0x20c40888b1d193e 0x200437689450e4a 0x6c467889f0fc6) (w 0x157c0a8803f02b6 0x5600980ab007a 0xf2c176817f0011 0x209487381dc8037))) (q (q (w 0x209c46888d91fda 0x20d403d86790e4a 0xf62af88d510e6 0x1f5423b86df0c55) (w 0x233c01587d7031e 0x4c055855f007a 0x26d402f80fc807b 0x55201fc1910f5e)) (q (w 0x1fb4098405f8112 0x21cc1e5801b0d4e 0x105c40a4061906a 0x304c1f181751022) (w 0xc0918179030e 0x213c489801d0182 0x271a031c3cb01b2 0x28404d874709be))))) (q (q (q (q (w 0x1842438063014a 0x2ac2af82ed0fa2 0x19e01e80150026 0x44464f805f0649) (w 0x227c02fc77b128a 0x22fa037c2c521ce 0x3f61bc827f078e 0x22ac45284b51139)) (q (w 0x1bc07e805f114e 0x3640978379058a 0x1a84467405f8d52 0x1e4c467805f028e) (w 0xac0e186ed0e4a 0x157c00a803d00ce 0x50a009c0130156 0x4cc002815b1e66))) (q (q (w 0x1b8c194401580ea 0x4cc00a8147014e 0x4c055804300ea 0x72c72a82ba802b) (w 0xae03a81cf01ae 0x228201ec16d04ad 0x3bc4e388d30b4a 0x294015803d084a)) (q (w 0x32409781cf06f2 0x1c9441888d5005a 0x264198402b80ea 0x299a02fc8d90286) (w 0x245445040679132 0x3bc4e3807f0242 0x299c033833104fe 0x17c05280b51d3a)))) (q (q (q (w 0x4cc01582c500da 0xb403a8003000a 0x2ac00980150086 0x560e0805c8007) (w 0x6a416f83111c2d 0x90c0f780a303ae 0x4c001801502a2 0x7cc86f846e8057)) (q (w 0x4cc0e781cd007a 0x28c00a80090486 0x854064812f02ee 0x4c001802b002a) (w 0x95449a805c807b 0x7a202fc01503f2 0x7c015805f0142 0x7e0098003007a))) (q (q (w 0x924099802714cd 0x24cc0bb83bd0012 0x53c0df89670402 0x540158215003e) (w 0xb4055855f0006 0x23ba001c1830026 0x1fdc0f040139666 0x50200acfcd00ca)) (q (w 0x25ac1e7401f8a96 0x62c0088806804f 0xa008c7d7137a 0x36440b24003827e) (w 0x43a015c7e31332 0xbc407480e1000a 0x115201ec221001e 0x56405789f30272)))))))) (q (q (q (q (q (q (q (w 0x2410c803b02c2 0xac42ee809705e2 0x7ec01e802b1d16 0x3ac04a81a90006) (w 0x3954435812c8077 0x3a2c01d824d119e 0x2542ee81a90056 0x5bc07581fb0006)) (q (w 0x1d3a01dc00301d6 0x233c435805f9cae 0x1b02033ce8b1792 0x2bc4d0852913ee) (w 0xac03385dd016e 0x7ec00180950352 0xf4022803b007a 0x14a408a402b83f6))) (q (q (w 0xde407480f311b2 0x744109821d025e 0x65c259403b8056 0x23e47538c20807b) (w 0x3e2022c8ab11e2 0x212435f86c10b72 0x4bc0d480e901e6 0x19e0dc8213043a)) (q (w 0x22ac478886b2001 0x3cc0608a65033a 0x234c094806f91aa 0x1c5c3928831007a) (w 0xf60d283790e86 0x27fa00fcc1f003d 0x67400f806f10d6 0x3cc06085291092)))) (q (q (q (w 0x1c9441887d7137a 0xde400187430e2e 0x36c070803d000a 0x4bc0d481a5058a) (w 0x7440f18213043a 0xc015803b00ce 0x7e4ae88be800b 0x91c44b402b8006)) (q (w 0x110c131403b9122 0x1a5c03c818a807b 0x1600288be80cf 0x362037c03d0005) (w 0x41441bc806f03f6 0xc00287e31332 0x8cc6b0823c800b 0x1e67af8fda80df))) (q (q (w 0xf2002c00511a9 0x4da01ec7e31332 0x1f3c059407f8eba 0x44451187130592) (w 0x81c0348171021a 0xb040da891f0b32 0x230c46688c513da 0x23c204ac7e30fe6)) (q (w 0xc7a04cc8e9002e 0x82051c2c9066a 0x14447980b9006a 0x82c80880fe8043) (w 0x1f8c4cc8225127a 0x1c0de4035836a 0x1dac73e82f10e8a 0x1e0e8822102ba))))) (q (q (q (q (w 0x13a053c08d0009 0x43451182c90cfe 0x214c321806902e2 0x23144f681b50b3a) (w 0x1fcc46188cb113a 0x13e3a188190fc6 0x1fdc33f85a30d15 0x1d4c7e68a2109de)) (q (w 0x17ac0b885c900b6 0x96444886970316 0x23a41bc828104ba 0x6b419e850313d6) (w 0x26f47a781b50366 0x1c9441387930fae 0x1d0c40c87e31002 0xb4c808405b8006))) (q (q (w 0x2ae47b8cf512d2 0x2ac059c64310a5 0x1f8c4cc82251296 0x2ae3a187170146) (w 0x5c408682851445 0x26f434b894900ce 0x1c5c05188190fae 0x4c15640b78e86)) (q (w 0x260c7ed89eb0462 0x18b405580b704b6 0x1d0c40c87e30fe6 0x288c80882688027) (w 0xc8c1698cf5021a 0xcf44b489eb03b6 0x4c47788e90352 0x18b405e805b0146)))) (q (q (q (w 0x1c5c3f189990d8e 0x389202dc0030e86 0x22441bc8fdb0046 0x218c4d585eb0872) (w 0x8e39287930d8e 0x2ae12f825912e9 0x29c027805b113d 0xc00280070d8e)) (q (w 0x3265dd836280b7 0x81c7f98fcd0fed 0x6a432181db00d2 0xb040da80bd0f1a) (w 0x18b4461889d118a 0x35e3f187f30d8e 0x36e0da80b311a5 0x260c2aa80b90559))) (q (q (w 0x36c05b825b11a6 0x2664354862d036a 0x1d0c40c87e30fe6 0x2d3205cc6c711a2) (w 0x218c4d581b70872 0x36e3f1899904d2 0x32406b80b9113d 0xc003805b0d52)) (q (w 0x19a003c0050ac2 0xc8a02dc7d7137a 0x28c4f58cf31f9a 0x1d0c38b88bf104a) (w 0xcdc18f40678122 0x32740d040b98592 0x81c0ff85550e22 0x89402d8171021a)))))) (q (q (q (q (q (w 0x20643f187f30d2e 0x1d0c38b81b50172 0x24f411c90128193 0xb4c64e8a2310c6) (w 0x24c469809d0aaa 0x1f8c3f980b90192 0x6d43a188190e2e 0x1c4c82d409d8006)) (q (w 0x5c408681e7040e 0x206434b8949044a 0x1fcc0da856f0e86 0x27446c40b98fc6) (w 0x15c510409d91a2 0x218c4d58a830bea 0x110451f4057844a 0x89c17c8c930d26))) (q (q (w 0x6442940d581aa 0x62c3d280d5036e 0x20c43eb89bd0d2e 0x166c3a188190cc6) (w 0x1c9441387e30fe6 0x29c04e889e81ab 0x17ac32d40a7800e 0x82c2da8ad31fe6)) (q (w 0x1fec1bc81fb0352 0xb14808810b025e 0x2c747ae832501a2 0x18b45e488cf0222) (w 0x1f5c4de81b50d52 0x1fcc4cc87251062 0x35e3a187170fc6 0x4444678c1303e9)))) (q (q (q (w 0x1d0c38b81b5064a 0x7ac7ae40e18006 0x15bc7f9840507da 0x311a077c1b50f1a) (w 0x257c73289a107ca 0x3ec08888cf1826 0x1e2079c003036a 0x1c1c45f833919e6)) (q (w 0x244049861f01ae 0x170402d88db1332 0xc8c07082c905a6 0x1c5c3f187f301e6) (w 0x234400181b50e86 0x29c5dd821f000e 0x2e203cc561000a 0x15a05cc05b0aaa))) (q (q (w 0xbdc27480579446 0x201c191832501a2 0x30844298405002a 0x24446988db0aaa) (w 0x18b40da80b90126 0x1c5c3f187f30d52 0x1e446880030e86 0x1600280a7000e)) (q (w 0x169a003c15f0215 0x6420281e70e26 0x56429845304ce 0x992002c005113d) (w 0x77413f83d1015a 0x235203cc1fb00ee 0xc7c1928107006a 0xd63a18717036a))))) (q (q (q (q (w 0x220c63282bf0745 0x65c0ca827f10da 0x242c42a822b079e 0xbd401a88eb11e2) (w 0x26643eb89bd0e4a 0x1e400580770fc6 0x25c16280710012 0x1dc11a810b03f6)) (q (w 0xc3f18999000a 0x235401e88be8017 0xc002823503f6 0x1fc387400b8016) (w 0x2e005889e806b 0x69c058830d1f4d 0x1fe48f88d280f3 0x1fc053c1fb0469))) (q (q (w 0x1e43f187f3008a 0xb4c0498056808b 0x23cc1a680c9193a 0x11447e88ff00a2) (w 0x20643f187f305ea 0x2ba022c0790e86 0x1f8c40085c9084e 0x23a457385290bda)) (q (w 0x1c9441888eb11e2 0x1e402288ef014e 0x9fc2768948808b 0x239a028c077079e) (w 0x25dc02981491496 0x220c63283a304de 0x14447588f110da 0x9fc0ea8197032a)))) (q (q (q (w 0x1e4022822b079e 0x1f5c4de872500ee 0x1462028064808b 0x2045fb895d009d) (w 0x19403440578d8e 0x308420282070b32 0x6d442987e30fe6 0x1a4048803480d3)) (q (w 0xce413180b70462 0x1e4c04a9051125a 0x20643f189990e4a 0x231a01ac1b50e86) (w 0x1aa401a88ff0042 0xbd40da8057003e 0x7e3f187f31332 0xde404c8bf711dd))) (q (q (w 0xa2c828892d067a 0x11400f88eb1186 0x227c392880d0f26 0x2e00280030016) (w 0x1f8a00fc1b51279 0x9fc0bd4021950a 0x42c0fd8071004e 0x14001807701b2)) (q (w 0x3bc32d88cc806b 0xde43d987fd078e 0xb1416980dd0e26 0x178c6c785eb01c2) (w 0x1e4c2b0801f03f6 0x1f8c3f987251062 0x24404987430e2e 0x1aa400185c100b6))))))) (q (q (q (q (q (q (w 0x3f341698072808b 0x22fc67a8cf32022 0x18b400282f5008a 0x1c5c01a800b0c3e) (w 0x234402d80910e86 0x295a022c0030b82 0x19c46c4057820e 0xd42e0805b008a)) (q (w 0xd600188d1036a 0x1d140fd827f003d 0x234401a80811472 0x2c00285610006) (w 0x11603b83ce806b 0x11201ac035113d 0xf1c462405b856e 0x215c09b805b0462))) (q (q (w 0x1ecc3fe80ef0aaa 0x23c38687130ebe 0x6d431680570126 0x252402ac0550d52) (w 0x1c943c98005003e 0x1d0c38b87e30fe6 0xd404e800311a2 0x422c45f405b8016)) (q (w 0x15c05c80930122 0x1d0c38b862d05ea 0x16c13f8045036a 0x2c002809d0d52) (w 0x15e00188d1006a 0x154009c013009d 0x7c4a481fb03a2 0x1f8c3f987250f26)))) (q (q (q (w 0x1b1c0da87430e2e 0x17ac12d88d6803f 0xc35481ed0172 0x9fc02280130c5a) (w 0x6d402b86c7003e 0xd4005800511a2 0xf3a002c89f0006 0x192005c07709da)) (q (w 0x236449f89f50806 0x6d400588d510ca 0x201c3f187f311a2 0x1f5c4de818b0122) (w 0xc0028147011a 0x65c09d400b913e 0x2c080885110d2 0x1f5c4de8f87100e))) (q (q (w 0x227c0018005028e 0xbc1c6806e8017 0x23ac828820d007a 0x1e4c2e088f11186) (w 0xbc7af40138e4a 0x2354051824b0516 0x24400981b5117e 0x201c008818b020e)) (q (w 0x12c4de8005028e 0x266439287930016 0x2343a187170fc6 0x145a005c89f0006) (w 0x28e4301898102e6 0x8fa008c5610c3e 0x8c409b4013832e 0x4c45f88e10496))))) (q (q (q (q (w 0x214443490110ec2 0x62c048844311aa 0x266408081071f0e 0x1f8c40389bd0f26) (w 0xc00887d70e4a 0x2c2e08005028e 0x144429400b913e 0x23440da88d31842)) (q (w 0x24440387e30fe6 0x2c3eb89bd0316 0x227c0018005028e 0xc7419a8f5e800b) (w 0x66c4969051005e 0x201c08388bf11aa 0x1db439287930126 0x67c0d0400b8dda))) (q (q (w 0x44c43f40118ff6 0x44808814901b2 0x4144017833506f2 0x22fc46a892d00fa) (w 0x51c392880d0f26 0xc00285650016 0x19c12e89ea8017 0x134009c8bf11b2)) (q (w 0x158c00280030016 0x1e432483ce8017 0x2c075815d0c42 0x25d2005c0050006) (w 0xc37688bf0336 0x3a408f8102803f 0x1e40e882210076 0x233c0a3801f02ba)))) (q (q (q (w 0x1a5c4a281110316 0x2c02380030dda 0xb140ec400b800a 0x3b4005889e803f) (w 0x25c48b400b800a 0x3b4002402f8862 0xee2fc88ce806b 0x11401380070351)) (q (w 0x7140fd802104fe 0x13f445f8b2302ae 0x51c46a886914de 0x327c0c58101119e) (w 0xc3eb89bd0d2e 0x4ea003c005006a 0x24dc62540218456 0x21fc4e38c651dca))) (q (q (w 0x840cb819510d2 0x236c2de820d117e 0x1c6c8809311aa 0x26f400580050aca) (w 0x1e01a80030fae 0xde443f81930475 0x794349852902ce 0x219446c88bf10d2)) (q (w 0x4040a388db0b7a 0x1f5c4de86970316 0xc4ae87251062 0x21fc0ca823a804f) (w 0xc6c8814702ce 0x3e4201ec3790a52 0x201c08387130066 0x23540498091007a)))))) (q (q (q (q (q (w 0x20c443286930026 0x23642de81e50e4a 0x2c003802711b6 0x233a003c003006a) (w 0x1f5c4de8c9f178e 0x21fc5e3803a804f 0x4c5e088db11b2 0x1c0ef80271b22)) (q (w 0x26242b1800b000a 0x227c01a80030fae 0x1e02081f6800b 0xbc06c82511aa1) (w 0x2e06f80a1012e 0x39400482b30001 0x15840d88c13170a 0x4e00280ed0436))) (q (q (w 0x1af4609842b041d 0x90c090812b029a 0x2c00481250482 0x1407680130436) (w 0x234407188d88017 0x1c945f39051101a 0xc01688bf0027 0x3b400580050b82)) (q (w 0x852013c8d50d8e 0x3ccc3e48245038e 0x22fc10d905100ea 0x9c46a8003005a) (w 0x2e00280ed0016 0x51c3868109100d 0x8c409b80d90ebe 0x244049893d03f6)))) (q (q (q (w 0x1744678a6f0356 0x1704828828b06f2 0xc01688bf11aa 0x2352013c00b000a) (w 0xb436388bf0026 0x3b42e08003000a 0x21940454013804e 0x209c46888d9119e)) (q (w 0x9c00988d50e4a 0x212005c0ed0016 0x137c11686b31c92 0x1745fb857d0352) (w 0x4144406837905fe 0x10342b2872517ce 0x158c35480eb02de 0x1400583c50516))) (q (q (w 0x68c00040138006 0x76403688968003 0x31ac0c080090002 0x41441a5837910d2) (w 0x15b2000c8d917ce 0x165408c80390062 0x2246c8855513ca 0x29bc46888d90afe)) (q (w 0x234c3a187f100ea 0x141e280130002 0x646a800b0006 0x2f9c828880d002d) (w 0x22fc0cd88d30e4a 0x14016856511b6 0x1aa4000800b0006 0xdb434087aa8027))))) (q (q (q (q (w 0x118427480a916b2 0x27f42aa826f0fe2 0x1c943a18be720a2 0xa2c46888db11a6) (w 0x140168013117e 0x4e000800b0006 0xcc1b683490151 0x21944698be720a2)) (q (w 0xb445f88db11b2 0x2c00180050026 0x2162000c8d50002 0x2045fb400b81aa) (w 0x5e0b780ea8027 0x198a013c0470001 0x195c33c86db003e 0x6a42da82b50d7e))) (q (q (w 0x116c29482290376 0x206441f86b310a2 0x1d0c26f85550e46 0xf1422788d111a6) (w 0xc0008005011a 0x179c1f6401f804e 0x214c74b8ff3080a 0xbe2aa809304ba)) (q (w 0x6bc19986831701 0x32c3d280150356 0xbc34b818b01f6 0x26f42aa8281050a) (w 0x1fc4376876d0fae 0x237a00ac7431032 0x13a43a5805d0ff2 0x3f6c4c18391071a)))) (q (q (q (w 0xbe3a187f10d52 0x1aa40c587a50189 0x1fe2018c7d7137a 0x3fcc2f984290f46) (w 0x96c12e88631356 0xa1400a80310122 0x1d0c2aa87f1005e 0xf1446888d311b6)) (q (w 0x7c04686a90c5a 0x40028003004e 0x7e09b8268802b 0x5f406980d11455) (w 0x206440386970126 0x33c4e4402f8e86 0x24c0be4031819a 0xd61e280048067))) (q (q (w 0x288a01cc08d0001 0xb1400c86630cfe 0x7ec12c812f10a6 0x1e94140828501b6) (w 0x62c4ba81470196 0x1f5c4de86ed0d2e 0x662aa87431032 0xee12d825d0165)) (q (w 0x8c35680ab1d2d 0x764162806d0cc6 0x3f6c4c183791102 0x234c2aa80190076) (w 0x206446888d911b6 0xe437687430fe2 0xc000862d000a 0x6601a8015004e))))))))) (q (q (q (q (q (q (w 0xf6424b85fd03c9 0x1dbc0a58a2b08fe 0xa1467a8cf30f6e 0x1e7427b89750502) (w 0x6bc3ae801e8047 0x1db44ba828119e6 0x12fc2b48676803f 0x9a40a58a2b0cc6)) (q (w 0x33cc02c876f0046 0x26f40c58975003e 0x1c94413876d0fae 0x1e7427b87431032) (w 0x7e01780310dda 0x19ec00f85550015 0xbc01880328017 0x234446c88650016))) (q (q (w 0x9c01a80190d8e 0x1418b8003002a 0x21a2000c0010c5a 0x722002c4431906) (w 0xc312851307e2 0x110c173400b8002 0x660008042802b 0x7e434833b113d)) (q (w 0x22fc4348015113d 0x23446a800301da 0x11c46a40158032 0x22fc001801f17ce) (w 0x9e000816a8047 0x244c427815318f5 0x4043528147005f 0x21a444f8443003e)))) (q (q (q (w 0x22fc00180150002 0x24400640158046 0x1401487791336 0x227c221801f1cae) (w 0x54467886b10d2 0x6445f80030046 0x3601286ec800b 0xdc10185cd10e5)) (q (w 0x3ec0124015801e 0x544688671026a 0x1bb400183cb113e 0xb4312800f00f6) (w 0x560028001006e 0x30c2c6865f0409 0x107c09186f90176 0x142c49084d114f2))) (q (q (w 0x4140cc813513e6 0x55c00383cb0142 0xc1e8802d005e 0x57401382110ce2) (w 0x1401b8621001e 0x2fa00fc0150002 0x27cc53c80870df2 0x2f481a809b1c82)) (q (w 0x1f440508199020a 0x1c1e5889f10e6 0x1c24073802d005e 0x5744a083d1001e) (w 0x4002803703e2 0xc00f816f0abe 0x1e00a8005006e 0x3adc35185d901cd))))) (q (q (q (q (w 0xb44f08747020a 0x5600083cb000a 0x40401287e90a99 0x14a443480030002) (w 0x5426f8c130106 0x3ac07683cb11a2 0x9446840158002 0x7e00180010dda)) (q (w 0x140168015113d 0x15bc2ca88d8802b 0x408080250fea 0x154c4348003036a) (w 0xf2c09388d10036 0x23540768007005a 0x540008005011a 0x56002802d113e))) (q (q (w 0x54435801f113d 0x560768005005a 0x62443f84df042d 0xf2c0a380a5020a) (w 0x4001802f02ae 0x236c00a8005005a 0x17c4674007800e 0x227c4348101000e)) (q (w 0xa002c005005a 0x22003c001001a 0x10841e58971024e 0x7a006c001000a) (w 0x34467811101da 0x464004400d913e 0x53c19682230092 0x340008015800a)))) (q (q (q (w 0x49c3a38008801b 0xaa011c0010796 0x44400f4025801a 0x942fb801f919e) (w 0x400a889f01da 0x249429d8082802b 0x41e58a6b0046 0x25c6c74025800a)) (q (w 0x1c24005800907c6 0x428986f501ce 0x14ec265400b8c4a 0x24ac3378c1f1986) (w 0x4e00280010026 0x29400083870039 0x24ac280882a804f 0xa60008005031e))) (q (q (w 0x1f2486c82db11b5 0x4c00188d511a6 0xc652383c8805f 0x23fa017c047005d) (w 0x1ec47ed8b590022 0x93c1f7825d0f66 0x824406809313f2 0x138419c833500a6)) (q (w 0x1c94376869709c6 0x407b8253100e 0x2940b185650d52 0x2940a280130006) (w 0xbc01388cf0002 0x5c0014011808e 0x3d422485448027 0x44009401781e2)))))) (q (q (q (q (q (w 0x1f4400b809a8027 0x1421083cb12e2 0x18a00bc001090e 0x5c4c7809b11da) (w 0x1421089710fa2 0x7c000855f090e 0x442af80130052 0x4644f8015117e)) (q (w 0x232a009c0470056 0x2d401f40278daa 0x195a014c0fb028a 0x164c720801d0db2) (w 0x26746c8814704fe 0x236456488390062 0x1c2400188250886 0x1f4416288730cf2))) (q (q (w 0xa400a855f0002 0x43e887090796 0x22fc4ae80150abe 0x7c00980030022) (w 0x23ba00ec89f0026 0x9c0038253067a 0x1e00180010222 0x33d426283e71f11)) (q (w 0xcc08b897508ee 0x424294887909ee 0x26b41d187d50f26 0x1f5c39286d50dda) (w 0x22a445588a3136e 0x1844678007113a 0xc2af8001003a 0x640088013002a)))) (q (q (q (w 0x28447681d0800f 0x46003800f0002 0x4e08d83f71e11 0x55c1e580110012) (w 0x400580050006 0x2e003800f005a 0x2c0038025001d 0xfc08d809a802b)) (q (w 0x141e580110fa2 0x3c000870902ba 0x2c00a855f000e 0x13f404f80168017) (w 0x1400081fd01d6 0x82007c00b000e 0x460028007032e 0x3b4016800f00d5))) (q (q (w 0x1c00880031b22 0x4c4294871a801f 0x141e580130012 0x437c00180ed02ae) (w 0x27c400080470022 0x3e0238011001e 0x1f7c43f85330a9d 0x4e6c88c9f121a)) (q (w 0xf947b287f50f19 0x46c0608f09028e 0x6c00489250aa6 0x29ac09388d10046) (w 0x14000889f0796 0xc0088d910016 0x1c016800f001a 0x31c11b88d08013))))) (q (q (q (w 0x437c6c880130222 0x3c00380030022 0x233c00588db113e 0x26003802d0012) (w 0x4e3f48945193d 0x5600381fd0009 0x3644005801312a5 0x17dc46780030022)) (q (w 0x227c0048015001a 0x1aa004c007005a 0xb400281fd002e 0xc0088d910016) (w 0x1c004800f0abe 0x1f7c00a89528007 0xc03088cf0e4a 0x24000800f0abe))) (w 0x3802d0016 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h16 h31 h39 h55 h59 h61 h79 h92 h95 h97 h103 h109 h112 h123 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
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
  have good : Claims4 f s2569732 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3806,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1032,(R u34 Z1800 34),(R Z2779 u50 50)⟩,⟨⟨Z287,Z3950,Z287,Z287⟩,Z1184,(R (R Z2089 u33 33) u45 45),Z2971⟩,⟨⟨(R u15 Z518 15),Z4165,(R u15 Z518 15),(R u15 Z518 15)⟩,(R u18 Z1302 18),Z2269,(R u63 (R u48 Z3272 48) 63)⟩,⟨Z721,Z1504,Z2632,Z3585⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3848,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1065,(R u98 Z1840 98),(R u127 Z2837 127)⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4039,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1214,(R u34 Z2134 34),(R Z3013 u114 114)⟩,⟨Z558,(R (R Z1364 u31 31) u59 59),(R (R u109 Z2325 109) u125 125),Z3351⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1533,Z2665,Z3632⟩⟩,⟨⟨⟨Z185,Z3885,Z185,Z185⟩,(R u82 Z1103 82),(R u34 Z1922 34),Z2888⟩,⟨⟨Z403,Z4068,Z403,Z403⟩,Z1233,Z2179,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨(R Z615 u92 92),Z1404,Z2374,Z3462⟩,⟨Z948,Z1617,Z2700,Z3690⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3918,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1150 u31 31),(R u48 Z2028 48),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z446 65),Z4120,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1265,(R u48 Z2224 48),(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z665 u79 79),(R (R Z1471 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3524⟩,⟨(R u18 Z974 18),(R u98 Z1739 98),(R Z2747 u125 125),Z3759⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3817,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1043,(R u34 Z1811 34),Z2787⟩,⟨⟨Z300,Z3958,Z300,Z300⟩,Z1190,(R u109 Z2097 109),(R Z2989 u50 50)⟩,⟨(R u15 Z525 15),(R u82 Z1319 82),(R Z2274 u112 112),Z3318⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1510,(R Z2642 u123 123),Z3593⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3860,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1072 u81 81),(R (R (R Z1874 u33 33) u39 39) u45 45),(R u127 Z2850 127)⟩,⟨⟨(R Z374 u16 16),Z4048,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1218,(R u98 Z2151 98),Z3071⟩,⟨Z565,(R (R Z1388 u92 92) u95 95),Z2329,Z3395⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1538,Z2678,Z3639⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3900,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1113 82),(R u98 Z1936 98),Z2897⟩,⟨⟨(R u1 Z411 1),Z4076,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1239,(R (R Z2195 u47 47) u59 59),Z3194⟩,⟨(R u15 Z619 15),Z1412,(R u48 Z2446 48),Z3467⟩,⟨Z952,(R (R Z1631 u16 16) u31 31),(R (R Z2724 u55 55) u61 61),Z3701⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3928 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2034 u39 39),Z2946⟩,⟨⟨(R u65 Z452 65),Z4153,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1274,Z2233,(R Z3228 u125 125)⟩,⟨(R Z694 u16 16),Z1481,Z2598,Z3540⟩,⟨(R u18 Z984 18),Z1756,(R Z2752 u125 125),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3830,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1051,(R u98 Z1826 98),Z2794⟩,⟨⟨(R u15 Z314 15),Z4019,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1197,(R u109 Z2109 109),Z2994⟩,⟨(R u15 Z531 15),(R u82 Z1332 82),(R u109 Z2306 109),Z3325⟩,⟨Z814,Z1515,(R Z2646 u123 123),Z3613⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,(R u18 Z1081 18),(R u109 Z1898 109),Z2872⟩,⟨⟨Z391,Z4054,Z391,Z391⟩,Z1225,(R u98 Z2158 98),Z3091⟩,⟨Z595,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u48 Z2344 48),Z3437⟩,⟨Z926,Z1542,Z2682,Z3649⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z3906 u39 39) u103 103),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1120 82),(R u98 Z1943 98),Z2908⟩,⟨⟨(R u1 Z423 1),(R (R Z4108 u39 39) u103 103),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1248,Z2205,(R Z3198 u61 61)⟩,⟨(R u15 Z632 15),Z1420,(R u48 (R (R Z2460 u16 16) u47 47) 48),Z3493⟩,⟨Z963,(R (R (R Z1655 u92 92) u95 95) u128 128),Z2730,Z3716⟩⟩,⟨⟨⟨Z244,Z3936,Z244,Z244⟩,Z1162,(R (R Z2059 u103 103) u112 112),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z486,Z4157,Z486,Z486⟩,(R Z1285 u81 81),(R u48 Z2241 48),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z703,(R (R Z1496 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3559⟩,⟨(R u82 Z1000 82),Z1780,Z2757,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3837,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1058,(R u98 Z1836 98),(R Z2802 u114 114)⟩,⟨⟨Z332,Z4032,Z332,Z332⟩,Z1210,(R u34 Z2125 34),Z3003⟩,⟨Z546,Z1343,(R u109 Z2313 109),Z3335⟩,⟨(R (R Z825 u79 79) u112 112),Z1528,Z2654,Z3617⟩⟩,⟨⟨⟨Z172,Z3881,Z172,Z172⟩,(R u18 Z1089 18),(R u34 Z1911 34),(R Z2881 u55 55)⟩,⟨⟨Z399,Z4062,Z399,Z399⟩,Z1229,Z2166,(R Z3096 u59 59)⟩,⟨Z604,Z1399,(R u109 Z2362 109),Z3452⟩,⟨Z937,Z1548,Z2693,Z3665⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3914,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1130,Z1955,Z2912⟩,⟨⟨(R u65 Z437 65),(R (R Z4112 u39 39) u103 103),(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1259 u17 17),(R Z2220 u123 123),Z3220⟩,⟨(R u109 Z653 109),Z1455,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3500⟩,⟨(R Z969 u81 81),(R u34 Z1723 34),Z2738,Z3745⟩⟩,⟨⟨⟨Z277,Z3944,Z277,Z277⟩,(R Z1179 u95 95),Z2067,Z2965⟩,⟨⟨(R Z510 u66 66),Z4161,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1293 18),Z2257,(R u63 Z3268 63)⟩,⟨Z716,Z1500,Z2624,Z3578⟩,⟨(R Z1021 u92 92),(R (R Z1794 u97 97) u103 103),Z2768,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3809,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1037,(R u34 Z1801 34),Z2781⟩,⟨⟨Z288,Z3955,Z288,Z288⟩,Z1186,(R u109 Z2091 109),Z2972⟩,⟨⟨(R u15 Z519 15),Z4166,(R u15 Z519 15),(R u15 Z519 15)⟩,(R u18 Z1303 18),(R Z2270 u112 112),(R u63 Z3273 63)⟩,⟨Z722,Z1506,Z2633,Z3586⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3849,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1069,(R u98 Z1841 98),(R u127 Z2841 127)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4044,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1215,(R u34 Z2137 34),(R Z3015 u114 114)⟩,⟨(R Z559 u79 79),(R (R Z1366 u31 31) u59 59),(R (R u109 Z2326 109) u125 125),Z3352⟩,⟨(R u82 Z906 82),Z1534,(R Z2670 u50 50),Z3633⟩⟩,⟨⟨⟨Z186,Z3886,Z186,Z186⟩,(R u82 Z1107 82),(R u34 Z1923 34),Z2889⟩,⟨⟨Z404,Z4073,Z404,Z404⟩,Z1234,Z2185,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R Z616 u92 92),Z1406,Z2375,Z3463⟩,⟨Z949,(R Z1628 u31 31),Z2707,Z3692⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3923,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1151 u31 31) u55 55),(R u48 Z2029 48),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4121,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1267,(R u48 Z2228 48),(R (R Z3225 u125 125) u128 128)⟩,⟨Z671,(R (R Z1473 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3525⟩,⟨(R u18 Z981 18),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2748 u125 125),Z3760⟩⟩⟩,⟨⟨⟨⟨Z88,Z3823,Z88,Z88⟩,(R Z1044 u17 17),(R u34 Z1813 34),Z2788⟩,⟨⟨(R u15 Z302 15),Z3959,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1191,(R u109 Z2102 109),(R Z2990 u50 50)⟩,⟨Z528,(R u82 Z1322 82),(R Z2275 u112 112),Z3319⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z1512,Z2643,Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1074 u81 81),(R u109 Z1886 109),(R Z2855 u103 103)⟩,⟨⟨(R Z377 u16 16),Z4049,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1222,(R u98 Z2152 98),Z3085⟩,⟨(R Z588 u16 16),(R (R (R Z1389 u92 92) u95 95) u123 123),(R u48 Z2341 48),Z3397⟩,⟨Z917,Z1539,Z2679,Z3641⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3901,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1114 82),(R u98 Z1937 98),Z2898⟩,⟨⟨(R u1 Z417 1),Z4077,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1242,(R (R Z2196 u47 47) u59 59),Z3195⟩,⟨(R u15 Z620 15),Z1413,(R u48 (R Z2456 u47 47) 48),Z3488⟩,⟨Z960,Z1646,(R (R Z2726 u55 55) u61 61),Z3703⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3929,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,Z2053,Z2947⟩,⟨⟨Z455,Z4154,Z455,Z455⟩,Z1277,(R u48 Z2235 48),(R Z3229 u128 128)⟩,⟨(R Z695 u16 16),Z1490,Z2610,Z3542⟩,⟨(R u18 Z985 18),Z1766,Z2753,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3831,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1052,(R u98 Z1827 98),Z2795⟩,⟨⟨(R u15 Z317 15),(R (R Z4022 u39 39) u103 103),(R u15 Z317 15),(R u15 Z317 15)⟩,Z1199,(R Z2114 u97 97),Z2995⟩,⟨Z532,(R u82 Z1334 82),(R u109 Z2307 109),Z3327⟩,⟨Z815,Z1516,Z2647,Z3614⟩⟩,⟨⟨⟨Z159,Z3874,Z159,Z159⟩,(R u18 Z1083 18),(R (R Z1901 u97 97) u103 103),Z2875⟩,⟨⟨Z393,Z4059,Z393,Z393⟩,Z1226,(R u98 Z2160 98),(R Z3092 u59 59)⟩,⟨Z596,(R (R Z1393 u95 95) u123 123),(R u48 Z2345 48),Z3445⟩,⟨Z934,Z1545,Z2690,Z3651⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3907,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1121 82),(R u98 Z1948 98),(R Z2909 u128 128)⟩,⟨⟨(R u1 Z424 1),(R (R Z4109 u39 39) u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1251,Z2211,(R Z3199 u61 61)⟩,⟨(R Z643 u45 45),Z1447,Z2488,Z3495⟩,⟨(R Z964 u81 81),(R (R Z1656 u95 95) u128 128),Z2732,Z3719⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3937,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1168,(R (R Z2061 u103 103) u112 112),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z497,Z4158,Z497,Z497⟩,(R Z1286 u81 81),(R u48 Z2242 48),(R u63 Z3265 63)⟩,⟨Z711,(R (R Z1497 u95 95) u125 125),(R (R Z2620 u55 55) u59 59),Z3560⟩,⟨(R u82 Z1008 82),Z1781,Z2761,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3839,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1059,(R u98 Z1837 98),(R Z2804 u114 114)⟩,⟨⟨(R Z347 u79 79),Z4034,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1211,(R u34 Z2126 34),Z3004⟩,⟨Z547,Z1344,(R u109 Z2315 109),Z3337⟩,⟨(R (R Z826 u79 79) u112 112),Z1529,Z2655,Z3618⟩⟩,⟨⟨⟨Z173,Z3882,Z173,Z173⟩,(R u18 Z1093 18),(R u34 Z1916 34),(R Z2883 u55 55)⟩,⟨⟨Z400,Z4063,Z400,Z400⟩,Z1230,Z2170,Z3111⟩,⟨Z609,Z1400,(R u109 Z2363 109),Z3456⟩,⟨(R Z938 u17 17),Z1551,(R Z2696 u114 114),Z3666⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3915,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1132,Z2011,Z2921⟩,⟨⟨(R u65 Z440 65),(R (R Z4113 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1260 u17 17),(R Z2221 u123 123),Z3221⟩,⟨(R u109 Z654 109),Z1464,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3505⟩,⟨Z970,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2739,Z3749⟩⟩,⟨⟨⟨Z281,Z3945,Z281,Z281⟩,(R Z1180 u95 95),Z2074,Z2966⟩,⟨⟨Z512,Z4162,Z512,Z512⟩,(R u18 Z1296 18),Z2258,(R u63 Z3269 63)⟩,⟨Z718,Z1501,Z2626,Z3579⟩,⟨Z1023,(R (R Z1795 u97 97) u103 103),Z2769,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R u34 Z1802 34),Z2782⟩,⟨⟨(R Z296 u66 66),Z3956,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1187,Z2093,Z2977⟩,⟨⟨Z522,Z4167,Z522,Z522⟩,(R u18 Z1305 18),(R Z2271 u112 112),(R u63 (R u48 Z3274 48) 63)⟩,⟨Z723,Z1507,Z2639,Z3589⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3854,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1070 u81 81),Z1850,(R u127 Z2843 127)⟩,⟨⟨Z353,Z4045,Z353,Z353⟩,Z1216,(R u98 Z2145 98),(R Z3016 u114 114)⟩,⟨(R Z560 u79 79),(R (R Z1367 u31 31) u59 59),(R (R u109 Z2327 109) u125 125),Z3375⟩,⟨(R u82 Z907 82),Z1535,(R Z2671 u50 50),Z3635⟩⟩,⟨⟨⟨Z187,Z3895,Z187,Z187⟩,(R u82 Z1108 82),(R u34 Z1924 34),Z2891⟩,⟨⟨Z405,Z4074,Z405,Z405⟩,Z1235,(R (R Z2191 u47 47) u59 59),(R (R Z3123 u92 92) u128 128)⟩,⟨(R Z617 u92 92),Z1407,(R Z2381 u112 112),Z3464⟩,⟨Z950,(R (R Z1629 u16 16) u31 31),(R (R Z2721 u55 55) u61 61),Z3696⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3924,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1153 u31 31) u55 55),Z2030,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4122,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1268,(R u48 Z2229 48),(R (R Z3226 u125 125) u128 128)⟩,⟨Z679,Z1478,Z2594,Z3536⟩,⟨(R u18 Z982 18),Z1746,(R Z2750 u125 125),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3826,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1046 u17 17),(R u34 Z1814 34),Z2789⟩,⟨⟨(R u15 Z305 15),Z3960,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1192,(R u109 Z2103 109),(R Z2991 u50 50)⟩,⟨(R u15 Z529 15),(R u82 Z1323 82),(R u109 Z2303 109),Z3321⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1513,(R Z2644 u123 123),Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u109 Z1887 109),Z2859⟩,⟨⟨(R Z378 u16 16),Z4050,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1223,(R u98 Z2154 98),Z3086⟩,⟨(R Z590 u16 16),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u48 Z2342 48),Z3412⟩,⟨Z922,Z1540,Z2680,Z3642⟩⟩,⟨⟨⟨Z194,Z3902,Z194,Z194⟩,(R u82 Z1115 82),(R u98 Z1938 98),(R Z2906 u128 128)⟩,⟨⟨(R u1 Z420 1),Z4078,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1245,Z2200,Z3196⟩,⟨(R u15 Z621 15),Z1415,(R u48 (R (R Z2458 u16 16) u47 47) 48),Z3489⟩,⟨Z961,(R (R Z1653 u92 92) u95 95),Z2727,Z3704⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3934,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1158,Z2056,Z2948⟩,⟨⟨Z459,Z4155,Z459,Z459⟩,Z1280,(R u48 Z2236 48),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z700,(R Z1494 u95 95),(R (R Z2615 u55 55) u59 59),Z3543⟩,⟨(R u82 Z997 82),(R (R Z1768 u33 33) u39 39),Z2755,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3832,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1053,(R u98 Z1828 98),Z2799⟩,⟨⟨(R Z323 u39 39),Z4023,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1200,(R u34 Z2119 34),Z2997⟩,⟨Z541,(R Z1337 u92 92),(R u109 Z2309 109),Z3328⟩,⟨Z817,Z1521,Z2652,Z3615⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3875,(R Z162 u2 2),(R Z162 u2 2)⟩,(R u18 Z1087 18),(R u34 Z1906 34),Z2878⟩,⟨⟨Z396,Z4060,Z396,Z396⟩,Z1227,(R u98 Z2161 98),(R Z3093 u59 59)⟩,⟨Z598,Z1395,(R Z2354 u45 45),Z3446⟩,⟨Z935,Z1546,Z2691,Z3654⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3912,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1126,(R u98 Z1949 98),(R Z2910 u128 128)⟩,⟨⟨(R u1 Z426 1),(R (R Z4110 u39 39) u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1254,(R Z2217 u123 123),(R Z3200 u61 61)⟩,⟨(R u109 Z651 109),Z1452,Z2499,Z3496⟩,⟨(R Z966 u81 81),(R (R (R Z1657 u92 92) u95 95) u128 128),Z2733,Z3722⟩⟩,⟨⟨⟨Z275,Z3938,Z275,Z275⟩,(R Z1176 u95 95),(R (R Z2062 u103 103) u112 112),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z498,Z4159,Z498,Z498⟩,Z1288,Z2252,(R u63 Z3266 63)⟩,⟨Z713,(R Z1498 u125 125),Z2621,Z3572⟩,⟨(R u82 Z1009 82),Z1782,Z2762,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3842,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1063,(R u98 Z1838 98),(R Z2805 u114 114)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4035,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1212,(R u34 Z2131 34),Z3007⟩,⟨Z548,Z1349,(R u109 Z2317 109),Z3339⟩,⟨(R (R Z827 u79 79) u112 112),Z1530,Z2656,Z3619⟩⟩,⟨⟨⟨Z176,Z3883,Z176,Z176⟩,(R u18 Z1094 18),(R u34 Z1917 34),(R Z2884 u55 55)⟩,⟨⟨Z401,Z4064,Z401,Z401⟩,Z1231,Z2172,(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z612 u92 92),Z1401,(R u109 Z2364 109),Z3458⟩,⟨(R Z940 u17 17),Z1552,(R Z2697 u114 114),Z3670⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3916,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1135,(R u48 Z2025 48),Z2922⟩,⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1262,(R Z2222 u123 123),Z3222⟩,⟨(R u109 Z663 109),(R (R Z1469 u31 31) u61 61),Z2525,Z3517⟩,⟨(R u18 Z971 18),(R u98 Z1735 98),Z2742,Z3756⟩⟩,⟨⟨⟨Z282,Z3946,Z282,Z282⟩,(R Z1181 u95 95),Z2080,Z2968⟩,⟨⟨(R u15 Z513 15),Z4163,(R u15 Z513 15),(R u15 Z513 15)⟩,(R u18 Z1297 18),Z2259,(R u63 (R u48 Z3270 48) 63)⟩,⟨Z719,Z1502,Z2627,Z3581⟩,⟨Z1025,(R (R Z1798 u97 97) u103 103),(R Z2776 u50 50),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3813,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1039,(R u34 Z1810 34),Z2783⟩,⟨⟨(R Z298 u66 66),Z3957,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1189,(R u109 Z2096 109),Z2978⟩,⟨(R u15 Z524 15),(R u18 Z1306 18),(R Z2272 u112 112),Z3317⟩,⟨(R u15 Z735 15),Z1509,(R Z2641 u123 123),Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1071 u81 81),Z1852,(R u127 Z2847 127)⟩,⟨⟨Z363,Z4046,Z363,Z363⟩,Z1217,(R u98 Z2148 98),(R Z3017 u114 114)⟩,⟨(R Z564 u79 79),Z1381,(R (R u109 Z2328 109) u125 125),Z3385⟩,⟨(R u82 Z910 82),Z1536,(R Z2673 u50 50),Z3637⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3896,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u82 Z1109 82),(R u98 Z1932 98),Z2892⟩,⟨⟨(R u1 Z408 1),Z4075,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1236,(R (R Z2193 u47 47) u59 59),Z3177⟩,⟨Z618,Z1411,(R u127 (R u109 Z2420 109) 127),Z3465⟩,⟨Z951,(R (R Z1630 u16 16) u31 31),(R (R Z2722 u55 55) u61 61),Z3697⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3925,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1154 u31 31) u55 55),(R u48 Z2031 48),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4123,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1273,(R u48 Z2230 48),(R (R Z3227 u125 125) u128 128)⟩,⟨Z681,Z1479,Z2597,Z3538⟩,⟨(R u18 Z983 18),Z1754,(R Z2751 u125 125),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3829,(R u1 Z92 1),(R u1 Z92 1)⟩,(R Z1048 u17 17),Z1824,Z2793⟩,⟨⟨(R u15 Z308 15),Z4017,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1196,Z2106,Z2992⟩,⟨(R u15 Z530 15),(R u82 Z1331 82),(R u109 Z2304 109),Z3323⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1514,(R Z2645 u123 123),Z3604⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),Z1888,Z2871⟩,⟨⟨Z384,(R (R Z4053 u39 39) u103 103),Z384,Z384⟩,Z1224,(R u98 Z2157 98),Z3087⟩,⟨Z593,(R (R Z1391 u92 92) u123 123),(R u48 Z2343 48),Z3434⟩,⟨Z924,Z1541,Z2681,Z3644⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3903,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1119 82),(R u98 Z1942 98),(R Z2907 u128 128)⟩,⟨⟨(R u1 Z421 1),(R (R Z4103 u39 39) u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1247,Z2203,Z3197⟩,⟨(R u15 Z630 15),Z1418,(R u48 (R (R Z2459 u16 16) u47 47) 48),Z3491⟩,⟨Z962,(R (R (R Z1654 u92 92) u95 95) u128 128),Z2729,Z3706⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3935,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1159,(R (R Z2058 u103 103) u112 112),Z2958⟩,⟨⟨(R Z484 u2 2),Z4156,(R Z484 u2 2),(R Z484 u2 2)⟩,(R Z1282 u81 81),(R u48 Z2240 48),(R u127 Z3260 127)⟩,⟨Z701,(R (R Z1495 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3553⟩,⟨(R u82 Z999 82),(R (R Z1769 u33 33) u39 39),Z2756,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3835,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1057,(R u98 Z1829 98),(R Z2801 u114 114)⟩,⟨⟨Z329,Z4030,Z329,Z329⟩,Z1202,(R u34 Z2122 34),Z2998⟩,⟨Z542,Z1341,(R u109 Z2311 109),Z3333⟩,⟨Z820,Z1527,Z2653,Z3616⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3880,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1088 18),(R u34 Z1910 34),(R Z2880 u55 55)⟩,⟨⟨Z398,Z4061,Z398,Z398⟩,Z1228,(R u98 Z2163 98),(R Z3094 u59 59)⟩,⟨Z600,Z1398,(R u109 Z2361 109),Z3449⟩,⟨Z936,Z1547,Z2692,Z3663⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3913,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1129,(R u98 Z1950 98),(R Z2911 u128 128)⟩,⟨⟨(R u65 Z434 65),(R (R Z4111 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1256 u17 17),(R Z2219 u123 123),(R Z3201 u61 61)⟩,⟨Z652,Z1453,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3498⟩,⟨(R Z967 u81 81),(R u34 Z1720 34),Z2736,Z3724⟩⟩,⟨⟨⟨Z276,Z3939,Z276,Z276⟩,(R Z1177 u95 95),Z2064,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z509 u66 66),Z4160,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1290 18),Z2253,(R u63 (R u48 Z3267 48) 63)⟩,⟨Z714,(R (R Z1499 u95 95) u125 125),Z2623,Z3575⟩,⟨(R u82 Z1012 82),Z1792,Z2767,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3847,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1064,(R u98 Z1839 98),(R u127 Z2834 127)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4038 u39 39) u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1213,(R u34 Z2132 34),Z3010⟩,⟨Z554,(R (R Z1363 u31 31) u59 59),(R (R u109 Z2323 109) u125 125),Z3341⟩,⟨(R u18 Z890 18),Z1532,Z2664,Z3620⟩⟩,⟨⟨⟨Z184,Z3884,Z184,Z184⟩,(R u18 Z1095 18),(R u34 Z1918 34),Z2886⟩,⟨⟨Z402,(R (R Z4067 u39 39) u103 103),Z402,Z402⟩,Z1232,Z2174,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨(R Z614 u92 92),Z1403,(R u109 Z2365 109),Z3460⟩,⟨(R Z941 u17 17),Z1606,(R Z2699 u114 114),Z3689⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3917,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1141,(R u48 Z2026 48),Z2932⟩,⟨⟨(R u65 Z443 65),Z4119,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1264,Z2223,Z3223⟩,⟨(R u109 Z664 109),(R (R Z1470 u31 31) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3521⟩,⟨(R u18 Z972 18),(R u98 Z1736 98),Z2745,Z3758⟩⟩,⟨⟨⟨Z283,(R (R Z3949 u39 39) u103 103),Z283,Z283⟩,Z1182,(R (R Z2086 u33 33) u45 45),Z2969⟩,⟨⟨(R u15 Z517 15),Z4164,(R u15 Z517 15),(R u15 Z517 15)⟩,(R u18 Z1299 18),Z2265,(R u63 Z3271 63)⟩,⟨Z720,Z1503,Z2630,Z3582⟩,⟨Z1027,Z1799,(R Z2778 u50 50),Z3803⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
