import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2561602 : Store4 := (node (node (node (node (node (lf 155655) (lf 1499191) (lf 3227941) (lf 155655)) (node (lf 10134659219) (lf 1646665) (lf 10134659219) (lf 10134659219)) (node (lf 1812127759) (lf 14564368533) (lf 1812127759) (lf 1812127759)) (node (lf 129205167055019) (lf 1908841) (lf 129205167055019) (lf 129205167055019))) (node (node (lf 11208417415) (lf 3825655849) (lf 3342663) (lf 11208417415)) (node (lf 3691175955) (lf 15772262603) (lf 3691175955) (lf 3691175955)) (node (lf 1482921) (lf 5973401685) (lf 1482921) (lf 1482921)) (node (lf 26391433527310) (lf 1941613) (lf 26391433527310) (lf 26391433527310))) (node (node (lf 11476885643) (lf 102816351084699) (lf 1179664) (lf 11476885643)) (node (lf 3246879176145877778452) (lf 5436399631) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 100617059360903) (lf 120960373571738) (lf 100617059360903) (lf 100617059360903)) (node (lf 11879686289) (lf 63228495937586) (lf 11879686289) (lf 11879686289))) (node (node (lf 1187857) (lf 1679561) (lf 1884262) (lf 1187857)) (node (lf 10537361547) (lf 14430150867) (lf 10537361547) (lf 10537361547)) (node (lf 12416589993) (lf 194620672491619) (lf 12416589993) (lf 12416589993)) (node (lf 133603213631667) (lf 6980042808) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 1204363) (lf 30790016974870) (lf 3309863) (lf 1204363)) (node (lf 12013756563) (lf 7047159881) (lf 12013756563) (lf 12013756563)) (node (lf 1745010702) (lf 47834326425623) (lf 1745010702) (lf 1745010702)) (node (lf 1053937981860438154) (lf 15638257865) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 84122371432583) (lf 101717107875993) (lf 3342691) (lf 84122371432583)) (node (lf 5838921751) (lf 5436448843) (lf 5838921751) (lf 5838921751)) (node (lf 30239724216359) (lf 5973401625) (lf 30239724216359) (lf 30239724216359)) (node (lf 97318524477583) (lf 15906726093) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 95118293082253) (lf 102816283967642) (lf 1245208) (lf 95118293082253)) (node (lf 7969714099905612644488) (lf 1712209) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 819750800968704134) (lf 761933) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 63225610018867) (lf 134156727763122) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 114908697043081) (lf 1630279) (lf 114908697043081) (lf 114908697043081)) (node (lf 837755303000948874) (lf 16309215443) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1400875) (lf 16242262243) (lf 1400875) (lf 1400875)) (node (lf 1089971177462849682) (lf 3162371) (lf 1089971177462849682) (lf 1089971177462849682)))) (node (node (node (lf 2617368583) (lf 101717107957911) (lf 3162419) (lf 2617368583)) (node (lf 86321931657363) (lf 14564335817) (lf 86321931657363) (lf 86321931657363)) (node (lf 2214797329) (lf 47834259308566) (lf 2214797329) (lf 2214797329)) (node (lf 7315365933) (lf 59930564976683) (lf 7315365933) (lf 7315365933))) (node (node (lf 900812294115631238) (lf 33539064487963) (lf 3342697) (lf 900812294115631238)) (node (lf 100615582834823) (lf 7315628109) (lf 100615582834823) (lf 100615582834823)) (node (lf 56628003266567) (lf 119311441764505) (lf 56628003266567) (lf 56628003266567)) (node (lf 96218677297294) (lf 1908945) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 3154239499) (lf 4094124061) (lf 102266795671606) (lf 3154239499)) (node (lf 1269787) (lf 14027432081) (lf 1269787) (lf 1269787)) (node (lf 3825541159) (lf 121510263619740) (lf 3825541159) (lf 3825541159)) (node (lf 11289668611578937106450) (lf 7852679253) (lf 11289668611578937106450) (lf 11289668611578937106450))) (node (node (lf 7674638256168252850312) (lf 12027736550504451858438) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 121508719730837) (lf 5973385299) (lf 121508719730837) (lf 121508719730837)) (node (lf 58827831861259) (lf 57181517660198) (lf 58827831861259) (lf 58827831861259)) (node (lf 12685058227) (lf 3260675) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 13355786375) (lf 101167352037526) (lf 3178821) (lf 13355786375)) (node (lf 954862087519248530) (lf 1663051) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 88521223381137) (lf 118761685827734) (lf 88521223381137) (lf 88521223381137)) (node (lf 12685025453) (lf 129758144512202) (lf 12685025453) (lf 12685025453))) (node (node (lf 11476770955) (lf 32989308600346) (lf 3187075) (lf 11476770955)) (node (lf 118209782145159) (lf 14832771277) (lf 118209782145159) (lf 118209782145159)) (node (lf 96218610196615) (lf 14161633435) (lf 96218610196615) (lf 96218610196615)) (node (lf 11879702701) (lf 1990771) (lf 11879702701) (lf 11879702701))) (node (node (lf 96216999387275) (lf 103915929829532) (lf 128655075131446) (lf 96216999387275)) (node (lf 10404224881745549475850) (lf 63227757764691) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 7046897705) (lf 6174670880) (lf 7046897705) (lf 7046897705)) (node (lf 133602945179827) (lf 16443408564) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 3422740499) (lf 127008023044231) (lf 3422740499) (lf 3422740499)) (node (lf 8117414157133615939732) (lf 14832804051) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 127558852821190) (lf 129204361732267) (lf 129204361732267)) (node (lf 12416622741) (lf 3326231) (lf 12416622741) (lf 12416622741))))) (node (node (node (node (lf 141838208024582) (lf 31339772698647) (lf 3309861) (lf 141838208024582)) (node (lf 10403111059) (lf 5973286983) (lf 10403111059) (lf 10403111059)) (node (lf 2147696662) (lf 16443482325) (lf 2147696662) (lf 2147696662)) (node (lf 129204361715851) (lf 7047274569) (lf 129204361715851) (lf 129204361715851))) (node (node (lf 13355901063) (lf 3825655833) (lf 3244363) (lf 13355901063)) (node (lf 5838659603) (lf 13758980235) (lf 5838659603) (lf 5838659603)) (node (lf 1482925) (lf 5973401673) (lf 1482925) (lf 1482925)) (node (lf 26391433494542) (lf 7315742797) (lf 26391433494542) (lf 26391433494542))) (node (node (lf 13624369291) (lf 103366643826858) (lf 85772107743256) (lf 13624369291)) (node (lf 3246879176145877778440) (lf 5369315342) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 127005875364007) (lf 14094516378) (lf 127005875364007) (lf 127005875364007)) (node (lf 11879653521) (lf 133605898215603) (lf 11879653521) (lf 11879653521))) (node (node (lf 97316511015053) (lf 1745097) (lf 1917034) (lf 97316511015053)) (node (lf 12550643867) (lf 118211795902611) (lf 12550643867) (lf 12550643867)) (node (lf 15637815465) (lf 133606435250403) (lf 15637815465) (lf 15637815465)) (node (lf 133602945163411) (lf 7785513052) (lf 133602945163411) (lf 133602945163411)))) (node (node (node (lf 9799024774) (lf 30790016876566) (lf 3326247) (lf 9799024774)) (node (lf 14161240211) (lf 14027399367) (lf 14161240211) (lf 14161240211)) (node (lf 1318945) (lf 48384350765126) (lf 1318945) (lf 1318945)) (node (lf 1053944578930204810) (lf 15638257833) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 92919001325703) (lf 101717040857256) (lf 3178857) (lf 92919001325703)) (node (lf 84023517546404981246148614) (lf 6241755211) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 56628540153895) (lf 729173) (lf 56628540153895) (lf 56628540153895)) (node (lf 96768768688294) (lf 15906726061) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 112710479126669) (lf 1548349) (lf 117657945423896) (lf 112710479126669)) (node (lf 7969822190145161576596) (lf 663629) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1035923583082487942) (lf 761885) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 63225878454323) (lf 133605831098546) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 6493974569610265067656) (lf 5839069255) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 121506572230805) (lf 14430134419) (lf 121506572230805) (lf 121506572230805)) (node (lf 58827026571307) (lf 1892455) (lf 58827026571307) (lf 58827026571307)) (node (lf 1089973376486105234) (lf 3187075) (lf 1089973376486105234) (lf 1089973376486105234)))) (node (node (node (lf 2617434119) (lf 828762948696850582) (lf 3277107) (lf 2617434119)) (node (lf 117108257235091) (lf 15638143177) (lf 117108257235091) (lf 117108257235091)) (node (lf 270361) (lf 118211661586583) (lf 270361) (lf 270361)) (node (lf 11879686315) (lf 59380809351242) (lf 11879686315) (lf 11879686315))) (node (node (lf 1138699) (lf 32439015923739) (lf 3309933) (lf 1138699)) (node (lf 118207768879239) (lf 14027432139) (lf 118207768879239) (lf 118207768879239)) (node (lf 10847144907794660253702) (lf 119311441666201) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1450033) (lf 1908913) (lf 1450033) (lf 1450033))) (node (node (lf 122891) (lf 103916399665309) (lf 1490998) (lf 122891)) (node (lf 3959660571) (lf 14027399313) (lf 3959660571) (lf 3959660571)) (node (lf 7046766631) (lf 5973352481) (lf 7046766631) (lf 7046766631)) (node (lf 11289920813158069854226) (lf 958549) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 7674638256168252833928) (lf 127008023060679) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 121508719730829) (lf 6241820755) (lf 121508719730829) (lf 121508719730829)) (node (lf 10994736881380184383498) (lf 57181517430822) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 12148170901) (lf 3293443) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 10134610055) (lf 100617260679318) (lf 3195205) (lf 10134610055)) (node (lf 1237015) (lf 7181279307) (lf 1237015) (lf 1237015)) (node (lf 10805805200) (lf 118211594469526) (lf 10805805200) (lf 10805805200)) (node (lf 15906250925) (lf 129758144512170) (lf 15906250925) (lf 15906250925))) (node (node (lf 10403045515) (lf 32438948806682) (lf 3219847) (lf 10403045515)) (node (lf 963853893275631750) (lf 8707854109071898132620) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 127005338443943) (lf 14765670602) (lf 127005338443943) (lf 127005338443943)) (node (lf 97318524493969) (lf 63779392733266) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 96216999387271) (lf 630857) (lf 1523770) (lf 96216999387271)) (node (lf 102814874558611) (lf 63227757748243) (lf 102814874558611) (lf 102814874558611)) (node (lf 11879653543) (lf 5906235424) (lf 11879653543) (lf 11879653543)) (node (lf 102816485367955) (lf 7785480280) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 5570224147) (lf 126458200129735) (lf 5570224147) (lf 5570224147)) (node (lf 8117414157133615939724) (lf 16443416787) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 102815948431499) (lf 127558852821158) (lf 102815948431499) (lf 102815948431499)) (node (lf 16443187381) (lf 3326235) (lf 16443187381) (lf 16443187381))))) (node (node (node (node (lf 1138823) (lf 30239992635415) (lf 3326245) (lf 1138823)) (node (lf 12013723795) (lf 7047028807) (lf 12013723795) (lf 12013723795)) (node (lf 2147696654) (lf 14832803989) (lf 2147696654) (lf 2147696654)) (node (lf 129205167022219) (lf 7047274537) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 13356032135) (lf 11511025036863824265240) (lf 3162451) (lf 13356032135)) (node (lf 3691175943) (lf 15772246155) (lf 3691175943) (lf 3691175943)) (node (lf 12081004712) (lf 729175) (lf 12081004712) (lf 12081004712)) (node (lf 25841342136334) (lf 7315742765) (lf 25841342136334) (lf 25841342136334))) (node (node (lf 13624500363) (lf 103366643826842) (lf 100065759117336) (lf 13624500363)) (node (lf 101715094462601) (lf 5369282574) (lf 101715094462601) (lf 101715094462601)) (node (lf 127005338427527) (lf 1810525) (lf 127005338427527) (lf 127005338427527)) (node (lf 1466419) (lf 134156727894226) (lf 1466419) (lf 1466419))) (node (node (lf 97317584773263) (lf 1745101) (lf 1982578) (lf 97317584773263)) (node (lf 12550627475) (lf 16309199059) (lf 12550627475) (lf 12550627475)) (node (lf 15637881001) (lf 15705358563) (lf 15637881001) (lf 15637881001)) (node (lf 133603213598867) (lf 7785513020) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 1105927) (lf 30239925518358) (lf 3309867) (lf 1105927)) (node (lf 14161436819) (lf 14564270279) (lf 14161436819) (lf 14161436819)) (node (lf 2214830105) (lf 48384350765078) (lf 2214830105) (lf 2214830105)) (node (lf 3288703019) (lf 128108541313192) (lf 3288703019) (lf 3288703019))) (node (node (lf 92919001391241) (lf 101716906541208) (lf 3211625) (lf 92919001391241)) (node (lf 100615582834835) (lf 6241787981) (lf 100615582834835) (lf 100615582834835)) (node (lf 30239724199943) (lf 729161) (lf 30239724199943) (lf 30239724199943)) (node (lf 96768768688270) (lf 15906709681) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 1171471) (lf 4094124085) (lf 1277980) (lf 1171471)) (node (lf 7969822190145161576584) (lf 663625) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1035927981128999046) (lf 14832803997) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 63225878470707) (lf 2007157) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 7674566190327676371080) (lf 6912925767) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 121506572230797) (lf 16309182611) (lf 121506572230797) (lf 121506572230797)) (node (lf 58827831894059) (lf 57731273482311) (lf 58827831894059) (lf 58827831894059)) (node (lf 4094074931) (lf 3195139) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 4764917767) (lf 101167352135846) (lf 3211577) (lf 4764917767)) (node (lf 99516339658901) (lf 14564270217) (lf 99516339658901) (lf 99516339658901)) (node (lf 270353) (lf 118761685926086) (lf 270353) (lf 270353)) (node (lf 12684992683) (lf 58830449360938) (lf 12684992683) (lf 12684992683))) (node (node (lf 2885902347) (lf 32989308665898) (lf 3285391) (lf 2885902347)) (node (lf 118209782161559) (lf 14832738507) (lf 118209782161559) (lf 118209782161559)) (node (lf 10847144912192706764806) (lf 119311374647496) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1369121227708629008) (lf 1712305) (lf 1369121227708629008) (lf 1369121227708629008))) (node (node (lf 122887) (lf 103916399599773) (lf 117659958689846) (lf 122887)) (node (lf 3959644179) (lf 114912656949392) (lf 3959644179) (lf 3959644179)) (node (lf 3825606697) (lf 6174736464) (lf 3825606697) (lf 3825606697)) (node (lf 102816619602099) (lf 958517) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 1812111379) (lf 118210990497927) (lf 1812111379) (lf 1812111379)) (node (lf 6936696433977169445004) (lf 6241820693) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 102816082665643) (lf 56631426072614) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443154611) (lf 3326211) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 11208351879) (lf 1515577) (lf 3293509) (lf 11208351879)) (node (lf 3691192343) (lf 7181262859) (lf 3691192343) (lf 3691192343)) (node (lf 160532187676712) (lf 1777753) (lf 160532187676712) (lf 160532187676712)) (node (lf 12684992653) (lf 129758144315562) (lf 12684992653) (lf 12684992653))) (node (node (lf 11476787339) (lf 103916399648939) (lf 83572547584016) (lf 11476787339)) (node (lf 963870385950048390) (lf 5436432455) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100616656707719) (lf 14765670554) (lf 100616656707719) (lf 100616656707719)) (node (lf 11879702697) (lf 63779392733234) (lf 11879702697) (lf 11879702697))) (node (node (lf 79174434898054) (lf 696397) (lf 126456320278586) (lf 79174434898054)) (node (lf 10537361555) (lf 1522263958689046546) (lf 10537361555) (lf 10537361555)) (node (lf 12416524455) (lf 1859683) (lf 12416524455) (lf 12416524455)) (node (lf 133603213615283) (lf 7785480248) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 5570256915) (lf 117661167575174) (lf 5570256915) (lf 5570256915)) (node (lf 2214813719) (lf 14832836821) (lf 2214813719) (lf 2214813719)) (node (lf 129205167038635) (lf 127558852591782) (lf 129205167038635) (lf 129205167038635)) (node (lf 12685058197) (lf 3178789) (lf 12685058197) (lf 12685058197))))) (node (node (node (node (lf 1204359) (lf 30790016974886) (lf 3211559) (lf 1204359)) (node (lf 14161207443) (lf 5436416009) (lf 14161207443) (lf 14161207443)) (node (lf 2147663886) (lf 1761367) (lf 2147663886) (lf 2147663886)) (node (lf 837765199746654346) (lf 1621353597059530792) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 7305658333200028598407) (lf 101717107974297) (lf 3318163) (lf 7305658333200028598407)) (node (lf 5838659591) (lf 128656552321162) (lf 5838659591) (lf 5838659591)) (node (lf 1368103) (lf 5973401673) (lf 1368103) (lf 1368103)) (node (lf 97318524510351) (lf 1639370194860736556) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 86321394720907) (lf 103366643761306) (lf 102264782405656) (lf 86321394720907)) (node (lf 6789122479188201341064) (lf 4966629390) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 127005875298439) (lf 761941) (lf 127005875298439) (lf 127005875298439)) (node (lf 32439284441139) (lf 134156727894194) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 97316510998665) (lf 14228750536) (lf 128658296356966) (lf 97316510998665)) (node (lf 12550627467) (lf 14295916691) (lf 12550627467) (lf 12550627467)) (node (lf 8560118009301034123400) (lf 16242229475) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 837769598330101906) (lf 7785381948) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 1543626759) (lf 101717107957927) (lf 3244337) (lf 1543626759)) (node (lf 7748434236364146507923) (lf 15638012103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 270365) (lf 48384350666774) (lf 270365) (lf 270365)) (node (lf 4094042157) (lf 1925227) (lf 4094042157) (lf 4094042157))) (node (node (lf 110511187435657) (lf 1531963) (lf 3309929) (lf 110511187435657)) (node (lf 118207768879251) (lf 7315529805) (lf 118207768879251) (lf 118207768879251)) (node (lf 56628540203047) (lf 729113) (lf 56628540203047) (lf 56628540203047)) (node (lf 96768768655502) (lf 1941681) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 139279) (lf 4094124077) (lf 1425454) (lf 139279)) (node (lf 7969822190145161560200) (lf 663569) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3288670247) (lf 14832738461) (lf 3288670247) (lf 3288670247)) (node (lf 63225878437907) (lf 958579) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 7674638256168252850316) (lf 5839052807) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 121508719763613) (lf 1089988771796639890) (lf 121508719763613) (lf 121508719763613)) (node (lf 58827026554891) (lf 57181517660230) (lf 58827026554891) (lf 58827026554891)) (node (lf 12416622771) (lf 3227907) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 9597689991) (lf 101167352135830) (lf 3350935) (lf 9597689991)) (node (lf 117108525703317) (lf 8560262142083443769480) (lf 117108525703317) (lf 117108525703317)) (node (lf 2214797329) (lf 118761685926038) (lf 2214797329) (lf 2214797329)) (node (lf 15906218155) (lf 129207851638955) (lf 15906218155) (lf 15906218155))) (node (node (lf 5033385995) (lf 32989308665882) (lf 3252619) (lf 5033385995)) (node (lf 118209782145171) (lf 13758980237) (lf 118209782145171) (lf 118209782145171)) (node (lf 100617059377319) (lf 14832787659) (lf 100617059377319) (lf 100617059377319)) (node (lf 97318524526737) (lf 129757943038128) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 385039) (lf 103916332548268) (lf 126456051843126) (lf 385039)) (node (lf 3959644171) (lf 1728595) (lf 3959644171) (lf 3959644171)) (node (lf 7046832169) (lf 6174736416) (lf 7046832169) (lf 7046832169)) (node (lf 100617462112403) (lf 134706483601589) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 1812127763) (lf 127007083520135) (lf 1812127763) (lf 1812127763)) (node (lf 8117288054694580748428) (lf 14564368595) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96218878664843) (lf 128108608643271) (lf 96218878664843) (lf 96218878664843)) (node (lf 12685090997) (lf 3350935) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 13355835527) (lf 3825655861) (lf 3342661) (lf 13355835527)) (node (lf 5838675991) (lf 1486246156249423882) (lf 5838675991) (lf 5838675991)) (node (lf 1417385) (lf 5973401685) (lf 1417385) (lf 1417385)) (node (lf 1433647) (lf 129207784521898) (lf 1433647) (lf 1433647))) (node (node (lf 13624270987) (lf 103916399583387) (lf 100065222246416) (lf 13624270987)) (node (lf 1253401) (lf 5436432399) (lf 1253401) (lf 1253401)) (node (lf 127005875314855) (lf 14765605018) (lf 127005875314855) (lf 127005875314855)) (node (lf 11879702673) (lf 63779392602162) (lf 11879702673) (lf 11879702673))) (node (node (lf 95667109314694) (lf 178126521466952) (lf 1753174) (lf 95667109314694)) (node (lf 102814874558603) (lf 1522279351851835410) (lf 102814874558603) (lf 102814874558603)) (node (lf 11342766217) (lf 63229100089443) (lf 11342766217) (lf 11342766217)) (node (lf 102816619585683) (lf 7785349176) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 5570453523) (lf 126457260597382) (lf 5570453523) (lf 5570453523)) (node (lf 2214780943) (lf 16443449557) (lf 2214780943) (lf 2214780943)) (node (lf 102816082649227) (lf 127008761233574) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443220149) (lf 3195173) (lf 16443220149) (lf 16443220149))))))
set_option maxRecDepth 65536 in
private def p2561602 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde2234c29104cd 0xccc133446b86c6 0x11be10e821688db 0x90a238c1810361) (w 0x2cc18c447383c2 0x11de0b681a088eb 0x2a23cc14506f9 0x10e4208447b83ca)) (q (w 0x74e08e81d307fa 0xf92208c1fb07b1 0xc621eac3d5049a 0xe7223ec28b0522) (w 0x6e41d581ad007e 0x274083447f82f2 0x7bc0f344818226 0x12160a1837a8907))) (q (q (w 0x2a243c229018d 0x122e06e848981c2 0x101412f83f7083d 0x11b6198846c891b) (w 0x86a247c2e90629 0xc9422a44918286 0x125620c825e8927 0xfde08e83f70809)) (q (w 0xe6a202c2eb062d 0xe2c1be449786c6 0x3c404c44998276 0xdf204cc1fd060a) (w 0x50c0d840f18286 0xc161a780f683fb 0x126e19882e3062d 0x1aa24ec389052d)))) (q (q (q (w 0x8aa01cc039007a 0x99a24fc11f0246 0x59414b44a185c2 0x7bc0fb8244852f) (w 0x129621c83e88947 0x5bc08e800307fa 0x5b40d244a782d6 0xc614a80308953)) (q (w 0xfa61f583e90005 0x62a1f5c3cf077d 0xd2c1f144ab8326 0x104021839e895b) (w 0xf401f839e895f 0x12ce01281ae8963 0x6b225ac0e50679 0x109225bc1950332))) (q (q (w 0xba41a144258872 0x84012831a8873 0x12ee17e82668973 0x86a25ec043054d) (w 0x47c11644bf838a 0x11841af84628983 0x85c0ae814a8987 0x129420c414b8436)) (q (w 0xf6220cc25f0006 0x78410d44a583fe 0x131e0f08248898b 0x11d2246c48d0239) (w 0xc0c1e2447588da 0x132e172833d0993 0x133618d828d062d 0x133e1a182b50679))))) (q (q (q (q (w 0xf7a268c1e10795 0x12f419d44d3879e 0x13c08244bd867a 0x135e069810289ab) (w 0xe7a26cc1e1078d 0x61426344db854a 0x4fc1c5837a89bb 0x1386166835a89bf)) (q (w 0x862271c34b06ad 0x97a272c13d0452 0x2a4187441f883e 0x13a613f831489cf) (w 0x13ae18a8023062d 0x2a408144e989d2 0x13be0b0821889db 0x9f2278c13f06f5))) (q (q (w 0xde4012c37b004a 0x107620e825e89e7 0xf141e581f507b1 0x13de073834289eb) (w 0x126a27cc3030949 0x2c4272449b815e 0xfce1f9800289cb 0xa1fac3f50005)) (q (w 0xfbc00143ed87da 0xe1f8800287df 0x4721f8c3fd0239 0x100408e43fd87fe) (w 0x476201811c87ff 0xfb212fc41b04bd 0x10ec1fe43ed8876 0x97e21d825e87fb)))) (q (q (q (w 0xffa1f7c43707dd 0x10d400143ff886e 0xfce21383f28007 0xfe2200c4270839) (w 0x105c1fd43f9882e 0x100e20b840a87f7 0x120a1fac41707e9 0xe1424642118422)) (q (w 0x6540c4440b8706 0x240458249048a 0x105e17c84c88313 0xbee1e382fb0795) (w 0x41c05380a307e9 0x9bc13584188837 0x107613c831a84d7 0x10ca213c01d0015))) (q (q (w 0x6460c883a70802 0xc6a1d3c0830015 0x5641c34433803e 0xde221ac3df07b6) (w 0x10de1b182730712 0xe6221dc36309e9 0x2d418c448386c6 0x1326139837c891b)) (q (w 0xc2c187807b05bd 0xea4150839885bf 0xcfc175848889f7 0xadc03644fd8676) (w 0x107605c841c856f 0x13d227fc2eb0015 0xb40b34501882e 0xdfc147837a8a07)))))) (q (q (q (q (q (w 0x141e13c83188a0b 0x92412381f103d1 0x142e048808e8a13 0x143619f808b05dd) (w 0x622287c2d70615 0xb5c1df4189811a 0xcfa289c1c50a23 0x78410a4515854e)) (q (w 0xd3c1a682668a2f 0x8640f781ea8a33 0x28c188451b8436 0xa34279451d85b6) (w 0xae4234437986f2 0x143419d446985fa 0x147e06e833c8a1b 0x90c123808903d1))) (q (q (w 0x148e01680cc8a43 0x14960f0817d0485 0x99a293c2ed0795 0x78412242b98572) (w 0x1ae024806a8a53 0x9120c3c197030d 0x146419f419783fe 0x24e049808e83ff)) (q (w 0xdc2295c3cf07cd 0x41a095c3850256 0xad425d43718152 0xe1607384dc856b) (w 0x14b617680e50685 0xcd2297c3a1076d 0x79412443358526 0x74620981d08a63)))) (q (q (q (w 0xe52209c32506b5 0xbb428f417182e2 0x5260ad81488a67 0x14d601080870015) (w 0x6040d7814506c9 0x14e60c082488a6f 0x14ee06a80d707e9 0x14f612381f10491)) (q (w 0x52229fc3cf0775 0xf120a4c01d0352 0x6ba0d4c2ff05ee 0x60412342ff80b6) (w 0x150e1b181a88a83 0x6c22a2c3cf07b5 0xcea255c1af0956 0x41a2a3c33f0116))) (q (q (w 0x4ec1bd4549813e 0xde414982668a97 0x6aa1bcc3630a86 0xbf419e454d8276) (w 0x7c412c454f84ce 0x154e042800a8aa3 0xd0c19f82f90571 0xf140fa81e68573)) (q (w 0xe941f245558796 0x9fe146827e874b 0x155e175831b062e 0xf2a2acc2e90795) (w 0x7d617483c503ea 0xba40fa81e70795 0x7d60bf850883cf 0x8622a7c4cf0a9d))))) (q (q (q (q (w 0x61c1cc455b8286 0x7341034187873e 0xc5c00f827e8733 0x7c1bf427f8636) (w 0x9cc2a7455d803a 0xcfa2a7c31b062e 0x157e27b82ef05f2 0x8d22b0c2f905dd)) (q (w 0x12fa0e3c1c7049a 0x9b416244bf824e 0x159602b81068ac7 0x11022b3c0a90619) (w 0xeac1cd4569822a 0x42c03985688ad7 0x15be17483c48adb 0x6b40d5803b084d))) (q (q (w 0x4922b8c0e5084f 0xbec208457382ea 0x83c1154411878e 0x9f2107c15d03de) (w 0xd8c1bf45758a0a 0x1184136845e8aef 0x15ee1b1837a8af3 0x6aa2bec1f70485)) (q (w 0x91a2bfc16102ba 0x15f225bc175096e 0xcbc221457d83de 0xd0c26782a68887) (w 0x16060a0821a854f 0x10e22c1c35f08ad 0xf242324585807e 0xd0c04682448b0f)))) (q (q (q (w 0x5140d7458981ca 0x4e417f458b8aba 0x6c01081ae8b1b 0x5e60bc856a8b1f) (w 0x164615280e1067d 0x15fc0d7803d0315 0x164e0b0815d023e 0x3a22cac02f0191)) (q (w 0xb4c13340e98086 0x1666071833c8b2f 0x166e149828d08d5 0x16761d4838904cd) (w 0x112a2cfc35f06e9 0x13a22d0c325065e 0x6aa2d1c315051e 0x2140f545a5807a))) (q (q (w 0x6ba2d3c219042a 0x5fc2a945a58b4a 0xe722d4c245048e 0x33a2d5c3a90542) (w 0x2e42c040cf812a 0x7d600481f48b03 0xf6617d83d9078d 0x146a219c01b0865)) (q (w 0xd8c01245ad8282 0x5dc005402588d6 0x5de0ec81e3024a 0xd9a2d7c041084d) (w 0x15d41bf45b18786 0x16ce04182448aeb 0x492208c1e10821 0xba427545b583aa))))))) (q (q (q (q (q (q (w 0x16e6071833e8b6f 0x91a2ddc0e70491 0x6b22dec5b504aa 0x16f412445bf837e) (w 0x145c01082168b7b 0x16d410b45c183c2 0x12ea2e1c021027a 0xa3618b831b051a)) (q (w 0xc6e00e801b0431 0x8222e2c1430429 0x65c26c45c7839a 0x1040228438832f) (w 0xcfc068823a8b93 0x173616882668b97 0x112e054809d0895 0x112c222809f08a9))) (q (q (w 0x133c146833c813f 0xa4c247444585d2 0xa44247428f851e 0xddc2d1428b8516) (w 0x99c15a8417091e 0xcf42678439051e 0x16c4124428f85d2 0x13dc0738185073e)) (q (w 0x9241cb84d08523 0xa4e072852d05da 0xba421984b908e1 0xdde2e18218856b) (w 0x11dc22c812f08cd 0x7841e444178346 0x23404283168897 0x123e09184c088ab)))) (q (q (q (w 0x107a200c3470801 0x138225cc349068e 0xd2420044c1865a 0x13461c5854a8803) (w 0xfda270c0130265 0x3d21fbc221043e 0xb5c1dd452d808e 0xdfc2ae827c8a97)) (q (w 0xa94148427d8a0a 0xfa606b83e88523 0x8de12880d3046d 0x9460d281010419) (w 0x4a41f880d507d1 0x71c128824f025a 0x165a096c23b046a 0x163c2a941c785a2))) (q (q (w 0x50c2ad82150b4a 0x9460a18364846b 0x13c21f4c0ad0015 0x7dc10a43f182ca) (w 0x78c293421583e2 0x149e09b85a689e3 0x16f2067c227019d 0xc941ab459781c6)) (q (w 0x16c616b85668b47 0x60412385510491 0x170e09384708aa3 0x11222e7c04f020d) (w 0x5f42b542238446 0x174609781a28ad7 0x7042e9c1c30249 0x8e60b682388bab))))) (q (q (q (q (w 0xf8c1f382af0321 0xf9e0bd82468323 0x175e1a6809701ed 0x148a2ecc095018d) (w 0x11c03645238452 0x95c0ce80f68bb7 0x95e087844c833b 0x3222eec1930249)) (q (w 0x43c26b45df8042 0x135e0898448821f 0x10f2223c32f088d 0x13d2089c1150226) (w 0x43c22141158352 0x6141cf410f888e 0x4fc0b1837a8353 0x10f604285b2873f))) (q (q (w 0xa4a0cbc1d5032d 0xd8c1e2429383ca 0xbe41328514878b 0x3a217cc2a705de) (w 0xf2c19e833b03c6 0xe00181d081d3 0x149a0e8c3450a55 0xba419d41218242)) (q (w 0xba428080e88887 0x101c000813481d3 0xdd2000c3fd03a6 0xb5c13483c1097e) (w 0x16a20e9c3170632 0xd7c0e943758106 0xff609b85a483a7 0x17240d684270b09)))) (q (q (q (w 0x12fe05b8404888f 0xf62280c0b70aad 0x78426e8365032e 0xc5c289814a89bb) (w 0x119422f83cf016a 0x74a289c325063a 0x23428d41d3816a 0x5fc2dd45158436)) (q (w 0x9140ef800a8a4f 0x112405a84048aaf 0xc74192832f08be 0x24408c80c6880b) (w 0xc9418b845e8b0b 0x2d408745b3863a 0x60c26d410f8136 0x6040ef824889b7))) (q (q (w 0x42c29682568b77 0x7ce0f581f103e6 0xc60658031018d 0x16fa296c0dd0015) (w 0x74c22445c980b2 0x74e230846508c6 0x144e19785130891 0xff22ddc5bb0015)) (q (w 0x4dc0d543fd837a 0x242af4137837a 0xd7c1dd45e1808a 0x14ba2f1c46108c6) (w 0x14be1ed83e50702 0x155e2ab85e1048d 0xc2c15284ff08bd 0xeec1af836d08c6)))))) (q (q (q (q (q (w 0xd1419e833f05ae 0xdb61e7835707b6 0x144e23084650a26 0x12fc1a182a50015) (w 0x178618e832508be 0x178a1b6c36d08c1 0x2d42d982d709b6 0x101422f84490016)) (q (w 0xf3c1b68325065e 0xdb6289836708ca 0xc2a26ec4dd0015 0x117c19285138af2) (w 0x144e289845e8bc7 0x178e16b82e90bc5 0x112a2f2c36d067a 0x137412282ed09f2))) (q (q (w 0xd3427a44dd83c2 0xc5c2f0810f06ca 0xc74192845f05d2 0xd141b684dd06ae) (w 0x39c005410f8bca 0xd2e1a5844c86db 0x13e607084dd86ae 0x37600580dd09b9)) (q (w 0xc740e944dd89f2 0x1374192845f065e 0x39400541d3821e 0xd9c25780dc89bb) (w 0x117c25f800a81bb 0x12bc06e831d064a 0x3761b3810f03a6 0x74e044808b0795)))) (q (q (q (w 0x117c19284f90015 0x374087836503a6 0x2c07080e8895f 0xd940e9836d095e) (w 0xf7a074c0dd021e 0x15e4287436d88de 0xc941ab83450676 0xbf4274446f88be)) (q (w 0xba419d835104c6 0x3841ce83a908de 0x43c00580430082 0xdb2021c0dd01d2) (w 0x22c1e485b3079a 0x43c02180890106 0x92c0e8404381ba 0x22e17785570b32))) (q (q (w 0xccc23682a303fd 0x4940bd85bc81bb 0x52c0ea80dd0a46 0x175c232808b016a) (w 0x135c2b4800b008e 0x14aa045c2570216 0xe0c11284b9049a 0xf3c26983db02b2)) (q (w 0x29c1f683f5082a 0xc942bc830f0a3a 0x116c232803308be 0x3a405a814a81d3) (w 0x135c23080bf0402 0x15a4005808b03e6 0x19c297408b8086 0x3e407b824b00d2))))) (q (q (q (q (w 0x8742c2802f0a32 0x119420283cf09a6 0x24405685690216 0x10c045825709ae) (w 0xa941b284f480cf 0x11c2eb85e30686 0x95c2b484d70216 0x78c056850a80d3)) (q (w 0x19c034800b05da 0x122c021825709ae 0x1732033c04304ae 0xe42eb806f005e) (w 0x6fc2e4804700b2 0xb40bc812480d3 0x8741af858508c6 0x7141e784d3077a))) (q (q (w 0x244056808f03ae 0xb5c17585128117 0xd9c20284650116 0x118408580690016) (w 0x19c26b856904ae 0x78c047408b8086 0x2b4048808b05da 0x19c08580690016)) (q (w 0x10c12b856909ae 0x10e02182570916 0x19e00480e70abd 0xcea045c3130685) (w 0x12f2074c4bd0546 0x114a087c26505ca 0x6c18c414b8446 0x4342244159803e)))) (q (q (q (w 0x4bc0d2410d889a 0x746042821082f3 0x6ba0f9c27508e9 0x2bc0644211837e) (w 0x16400542238122 0x9140ee8572844b 0x51417f424d848e 0xbf613c847885df)) (q (w 0xbfe13c814506fd 0x11ca189c17f0015 0x2a1a8c5290082 0x2de10d8581016e) (w 0xb120a6c01d0299 0x15c162436d84d2 0x34e06981048753 0x2ea090c1610241))) (q (q (w 0x106205dc0050012 0x106203ec2f300fa 0x140a03ac2f500ea 0xbce09f838b0452) (w 0x1ca17ac32506a9 0x16ba1e4c0c908d2 0x5b411d44058012 0x10660888448882b)) (q (w 0xdfa05cc0b90015 0x89c10b44698286 0x11742e8845088df 0xc241634417882e) (w 0x15c08443098212 0x16c014807088a3 0xac058848680e3 0x6b40a681aa8057)))))))) (q (q (q (q (q (q (q (w 0x7a604681e8829b 0x107a22ec2a10b71 0xc3a191c31f0646 0xf3c1f1447384da) (w 0x121e2ae81fc87c7 0xada257c1bd0a99 0xdb418c42b38566 0x3940c482a6856f)) (q (w 0x4642ca41898012 0x12f601480c886db 0x6040d6815b08e1 0xfa605883e8897f) (w 0x31c06582950975 0x12ee06d80f4852b 0x492274c057058d 0x4dc0d584f98372))) (q (q (w 0xd7c1de41d583aa 0x142e0c0839a8a07 0x6540ae84a30249 0x10f40054195898e) (w 0x86c0ca8528887b 0x11920cac1e1042e 0x140e23184610a06 0x62211fc23f0ae1)) (q (w 0xd4421e4189833e 0x10f605f84d686a3 0xbca280c0070a01 0x9840f942f38386) (w 0x1a608c806883e7 0x1a2130c009088d 0x93c1d2406981c2 0xffc20781b4874b)))) (q (q (q (w 0xffe1e683de836b 0x13ba0cec19d01f1 0x2402e440f82b6 0xb3c1ac4447800e) (w 0x143e057858489df 0x23a111c46d0445 0x6f427c408f815e 0x50421981ae89f3)) (q (w 0x49423f82508a27 0x144c00585a507fa 0x9460ec81e309f2 0xd0a23fc26d0615) (w 0x115a289c33f0ac2 0xe9c19e451d8152 0xba427582a5062e 0x9b428e45298886))) (q (q (w 0x12e228ec30d0616 0xb361ab835b059a 0x12ea185c2690615 0xa403544bb8122) (w 0x7e4064452f80b6 0x135421f41f9819a 0xe4a26ac1030152 0x1242157c2a9055e)) (q (w 0x74a1c9c1e30106 0x160c22c454d86c6 0x1342e1845a8aaf 0x274240820b0b8e) (w 0x157e224814b08a6 0x44028828700e9 0x40c06180c10416 0xd6c1ab82ad0902))))) (q (q (q (q (w 0x113c04e843d065e 0x52c22984490abe 0x2bc059800a8023 0x1d62bc82c680a3) (w 0x10ca060c40d02e5 0x13408240c385d2 0xa1e191847e8297 0x14ec14382cb0ac5)) (q (w 0xdc422984c508b6 0xd0c14c82c6850f 0x52c068828705ae 0x117c00d800d009a) (w 0x15dc061857908c2 0x11fa0a5c01d003e 0xcec2b182d706a6 0x118422f80750532))) (q (q (w 0x7400f85770186 0x11fa143c14b009a 0x89c0924481864a 0x15b414a802b0382) (w 0x158c07680eb0592 0x117c03a82990686 0x3ae1a7810b08c2 0x2a418783530ac5)) (q (w 0x120416b80eb08a6 0x95c26b8579050e 0x30c22f814b0ad2 0x5c00f857708c2) (w 0x5e026801b003a 0x14e2075c03b0a59 0x13403a40ed88f6 0x3ac03ac3430532)))) (q (q (q (w 0x106c19140eb802e 0x158c23f82cb06a6 0xbb40058033009a 0xc1c00b80eb05ae) (w 0x95c06940eb86d6 0x95c1b8414b889a 0x52c22d84c708a6 0x52e075804d007a)) (q (w 0x52c00582ed00e9 0x1d61b58307002e 0x13412b80d308b5 0xec00580e5089a) (w 0x1d600b80eb00ea 0x71405481270419 0x13c41e584530aea 0xd8c258800b05da))) (q (q (w 0x5c183807508c2 0x2142a6844480eb 0xd8c25885590016 0x3ae03a845f002e) (w 0xfc02884d7020d 0x13422284390136 0x9fa0a5c07508be 0x52c01d800b0106)) (q (w 0x1d422f82e9002e 0x166c133401781d6 0x15a420940758a86 0x134c2c340eb8592) (w 0x87410781fb05ee 0x31c01380c9024a 0x163c02d852f04f6 0x25c17780290b1a)))))) (q (q (q (q (q (w 0xb9c28c851e804f 0xb4c0e38257018f 0x1a4005414b81d6 0x135c013814b03f7) (w 0xc1c1da810b04ae 0x3ac0e382d3064a 0x9e164832506b6 0x11d2075c2c906b5)) (q (w 0xae20a5c05b0966 0x2c20285c9008a 0xcbc224849b0296 0xb4c0e382d101d6) (w 0x3ae013845f076a 0xb5423e809b0b9d 0xd1419f82a30882 0xed4164840506b2))) (q (q (w 0x83e075802708be 0xc64134804f0589 0xc74197844900a2 0x83c164844106b6) (w 0x3ae013845f01d6 0x135c24d814b03f5 0x15a40e382d104ae 0xed4013845f01d6)) (q (w 0x11c07085d6804f 0x14425e800a81c3 0x25c198849b01c2 0x3ae01485de81c3) (w 0xbdc07580c70911 0xa641be82b90676 0xea416182690af2 0x135c04b80e1069a)))) (q (q (q (w 0x42c164805704ae 0x113c1d882d3038e 0xada063c569004e 0x159404d835b063a) (w 0x31c02b841308be 0x9e1648027089e 0x41a063c11706b5 0x38604d80b10832)) (q (w 0x86410d81650b69 0x45e00385ac81d7 0xdea0a5c2270bb1 0x5142ae81af0766) (w 0xbb426584f483f7 0x454275420f83a6 0x45e0588116822b 0x9ee1368325061d))) (q (q (w 0x9fe010801b08e1 0x10a143c1ef0921 0x49214ac1410286 0x12bc0dc85c50afa) (w 0x6040a181ab03aa 0xae601d83a6856f 0x50c0d583af0739 0xb1600581fd007e)) (q (w 0xb4600481b700b9 0x19407a810d020d 0x49410a805d00c6 0x24056808105a2) (w 0x15fc02682b9058a 0x17140a181fd0356 0x168a031c4910136 0xe5c1a0834509ae))))) (q (q (q (q (w 0x50c05b845f0aea 0x2c0568083010e 0x18e24880630306 0x117c1c0832907c1) (w 0x2c42c0837d0892 0x171410e80630046 0x382031c1430922 0x163c0df8441009e)) (q (w 0xadc0a1851b0016 0x13421e8548809f 0x169c116840f035e 0xadc0a181d7010a) (w 0x13a032c0bf00c6 0x50c032851b0176 0x13e05f845f056e 0x15d41ae83cf0779))) (q (q (w 0x119403181c50286 0xadc0278449022e 0x5940bb404f889e 0x50c11a81ab0b16) (w 0x4940cd849680cb 0x76403281630bba 0x18c0a1857b06c6 0x110408881068103)) (q (w 0x154c05a80590892 0x7bc28d831b0136 0x18c0a1812503ae 0x16602682b70102) (w 0x48c0db844703d5 0x48403181fd00b2 0x146a02cc2b70102 0x60c2ee81d70172)))) (q (q (q (w 0xadc0a1812100b2 0x153a02cc08100c6 0x74428a851b0112 0x2040278059046a) (w 0x113c0a182b700c6 0xf8418e8454809f 0x12141c081430aea 0x87402783690aba)) (q (w 0x1574005844f046a 0x13c1b481a7007a 0x22c2ba403d889e 0x13c1b484690286) (w 0x173a02cc005089e 0x16428d40638222 0x12ac0048041008a 0x113c0278143007a))) (q (q (w 0x16a41cf858e807b 0x8f412085b501d6 0x12140a1803d02ea 0xf6227804f06d2) (w 0x15cc005821506e9 0x2b4247404182fe 0x1122022c18b0016 0x6fc113844100c6)) (q (w 0x26c02285a50bba 0x171401183f10082 0xda4234803d0922 0x8e2278143009e) (w 0x15d42e780b50225 0x6fc220809b090e 0x8c0d5804f06d2 0x13e201ec44f0286))))))) (q (q (q (q (q (q (w 0xf42ad849103de 0x113c0a180230356 0x89c14780ba8047 0x1742d281b9024a) (w 0x107a00dc01b0572 0x14ec19383210536 0x117c11d83e1072a 0xd741e1800d04a2)) (q (w 0x6ac032816902ee 0x116c0e281ef09f2 0x59400d84c50922 0x8c02784630702) (w 0x6e10e844f0286 0x89c24884390175 0xec0dc812503b2 0x1741fe85a5007e))) (q (q (w 0x8c00d80f1003e 0x13e200dc44f0286 0xee2e2823503b2 0x6e011844f0036) (w 0x1104167832f018d 0x49401d82270892 0x6bc0fe8193037a 0x113c01181430036)) (q (w 0xee0df844e8037 0x128c116403d8036 0x13c1c98235008a 0x2c0f18491015a) (w 0x50c0d585a50046 0x113c00d803d05de 0x112c19483fe8083 0x117c22480410b26)))) (q (q (q (w 0x124405b8087015a 0xbbc10e800b03c6 0x6c01e82350b4a 0x113c0a1804f0046) (w 0xd8c27d83788037 0x1060b6812c807b 0x14a2022c55908c9 0xf2c232404f80ea)) (q (w 0x176298846480b3 0x492031c0570209 0xf5c1e2406584a6 0xba423240758876) (w 0x20e0ec84648103 0x1192043c1dd08c9 0xd8c2324089878e 0x2b623d84648117))) (q (q (w 0x119205bc3b906d1 0xbb423240b985ca 0x2fe0f084648177 0x1192063c1e508c9) (w 0xee41b340e18872 0x3c6265846481d7 0x1192086c4f508c9 0x10ec2324111898a)) (q (w 0x45e21b84648227 0x1192090c46b08c9 0x120c232412d85f6 0x5961dc850c82c7) (w 0x11920bbc53308c9 0xee40fa418383ce 0x64e20884648317 0x11920d3c3d908c9))))) (q (q (q (q (w 0x16dc2324025804a 0x7462b78464836f 0x11920ebc5c108c9 0x145c23241d989b2) (w 0x786225846483bb 0x11920f1c55508c9 0x65c23241e5856a 0x79e2928464832f)) (q (w 0x11920f5c28b08c9 0xa4c23241ef888a 0x7f61dc852083eb 0x19a10ac26108c9) (w 0x74c23240678772 0x43e087846483a7 0x1192116c44308c9 0x131c2324235849a))) (q (q (w 0x9461dc82f8849b 0x1192130c3b90a05 0xd442324195832a 0xa3e1dc85088517) (w 0x1192149c3b90a25 0x3b42324017802e 0xa6e1c2846481db 0x11920f4c3b903d1)) (q (w 0x83c2324115822a 0x30e0618464841f 0x1192011c3b90045 0x13c232403d807a) (w 0x1d603a8464809f 0xa9a08cc1190609 0x73413042b58102 0xbdc0b242b788a6)))) (q (q (q (w 0x7dc11542b98676 0x8ae0e2858683ef 0x47e08f81750299 0x53610484e1040d) (w 0x7060e0804900e5 0x1140e9808503dd 0xf3411540858306 0x125421282de8307)) (q (w 0x13041ad82ad068e 0x10bc21a41d38b46 0x99415081648457 0x99c181804e82cb) (w 0x22c08b84fb03a2 0x45e0de81ae809f 0x50426d84dd0b75 0x45e09d811683a3))) (q (q (w 0xdf2032c0650469 0x141c29a84a10712 0x49209dc4eb04f2 0x60425f84b70a7a) (w 0xab60f9826684cb 0xf6a049c2e30125 0xa0e1c1836f0506 0x7f612a817d03f9)) (q (w 0xb1618782c106b5 0x932146c0af0519 0x60c10442d181c6 0x48c0fe418387be) (w 0x7f616b83108247 0xcf2069c0d30899 0xa415942098102 0x75c14582168567)))))) (q (q (q (q (q (w 0x1144227428b817e 0x84602d821085ab 0x78a0b8c29d02e1 0x16c11241e38116) (w 0x1c4023800a844b 0x95c26b810b00de 0x15a40e38569044a 0x1c6068810480df)) (q (w 0x156a112c26d058d 0xaac1ac4287850e 0xdfa14ec2cb0586 0x7e20a3c14704f2) (w 0x1ba13cc0b30052 0x7cc28c406f837e 0x15a4159846c837f 0x6dc085822d09ae))) (q (q (w 0xccc26b41f38186 0x95c0db81f30a32 0x135c0df8256836f 0x7ce0a58124837f) (w 0x3ac0c381c3082e 0x74059800506fa 0xce415d819b003e 0x113c07181b70866)) (q (w 0x1b402681b300b6 0x11b40258073037e 0x135c014810b04ae 0xce415d83ad0ad2) (w 0x1b403981bf0866 0x42c12b846d0096 0x162b484d70052 0x3ec04a81990ba5)))) (q (q (q (w 0x12c03980050232 0x95c0df810b08da 0x1626b85690052 0x99c0928275052d) (w 0x1b200ec04b0092 0x33404b801d02b2 0xa400282790192 0x135c12b85690166)) (q (w 0xa426b40058216 0x5842ee401d8ad2 0x71a07dc1af0362 0x1408580c9012e) (w 0x2cc2b48257003a 0xcc40e3401d89ae 0x135c00e80050ad2 0x7612b84fd000b))) (q (q (w 0x174423083890991 0x113c02681b30292 0x71c037806d00e6 0x1400580470216) (w 0x15a426b802f04ae 0x70409240b38402 0x2d40a5852308fa 0xd3408580b308a6)) (q (w 0x1464017834f08da 0x95c00e856909ae 0x1464236836c8167 0xd3c05980af0122) (w 0x15a412b84d7003a 0xbc0e3806c803b 0xfc15185d704ce 0x95c26b810b008e))))) (q (q (q (q (w 0xbc11140b38ad2 0x672064c34f0a32 0x23c06480f903e2 0x2cc005809105d6) (w 0x95c26b80050216 0x95c00e848b0ad2 0x1724227401d800a 0x7ac01f85da811f)) (q (w 0xa3428c800b005e 0x20410480e1099e 0x135c002810b01c6 0x2ce00e856904ae) (w 0x25604a825301e9 0x12ec00580df07cd 0x14085804904aa 0x15a412b84d7003a))) (q (q (w 0x135c06f80dc8093 0x2ca064c257003a 0x95c06f8009051e 0x2d42914009803a) (w 0x15a402481250012 0x254064810b09ae 0x7426b825701be 0x70c01c40098216)) (q (w 0x254092802d0012 0x135c00e810b01be 0x26024856904ae 0xb428781610791) (w 0x24404a80f7024a 0x2400580db015e 0x135c00e80050216 0x26024856904ae)))) (q (q (q (w 0x99c09281db0125 0x2bc048836d005a 0x2c236822301b6 0x12400480470096) (w 0x42c26b82570ad2 0xa7a002c01d000a 0xc32004c3ef0846 0x83200ec2d9063e)) (q (w 0x15429d402d838a 0x1260408114808f 0x12e01a80370729 0x113a048c1b9089d) (w 0x12dc227409382ea 0x2be1628106812b 0x8d2059c265089d 0x1022032c06504aa))) (q (q (w 0x35c08440b587e6 0x4cc20383ed00a6 0x7342e3820d0442 0x36e0dc811e8193) (w 0xc206ec0fb0ab5 0x2a422940318236 0x3860d6844e81bf 0x1340a1828701b9)) (q (w 0x113c08181050136 0xd241ac40dd80c6 0xfcc20640f58596 0x3e6200822a81ef) (w 0xd6419583cf0321 0xcfc260834506ae 0x4561c7806301a2 0xccc13985110629))))))))) (q (q (q (q (q (q (q (q (w 0xf3c11b844d0a32 0x46622d8453039a 0x16442d582ad0015 0x8dc2e5844d02d2) (w 0x4642a3833b05c2 0x46622d8453039a 0x117c19280a9015d 0x114c00881190237)) (q (w 0xeea08ac1150046 0xd8413883d105b2 0x14ec2148421083e 0xa7426084e9002a) (w 0x46602b80630aca 0x14409d84ff062d 0x114c008811b08da 0xa8415281190046))) (q (q (w 0xe3c1b581150532 0xd1c135401188b6 0xd5c0e980d701aa 0x14602b8063053a) (w 0x14400d80df015d 0x44027845f064a 0xc84135401188b6 0xcf416b8311061a)) (q (w 0x114406880d701aa 0x37e13b849c815f 0x64404d82d90619 0xbcc09282f50296) (w 0xbd208ac3cf064a 0x7408cc3cf0322 0x70408a84530152 0x1464140802f05a6)))) (q (q (q (w 0x15a426b810b068a 0x46200ec00508be 0x45612d825d0692 0xeec15c82990611) (w 0x13cc04b835d0196 0xb4c0e0409784ce 0x25c017814b024a 0x454057809b01fa)) (q (w 0x134c1ed821d0702 0x8c1798057079e 0xc942b484d70216 0x95c00e816508be) (w 0x44002838f08b6 0xb6c05780c8812f 0x139c1df811504de 0xf3c0e680a9064a))) (q (q (w 0x117c1b5809708a6 0x116c12b801d000a 0x48200ec38f0022 0xcdc0b1859d0616) (w 0xc941a6811305ae 0x49204bc00508be 0xbcc06785d500d6 0x114c2d881e2815f)) (q (w 0xc94085803d015e 0xa400b800508be 0x25c0bb85910016 0x135c2b4801d04ae) (w 0x2d409a40118022 0x12a40a78013003b 0x159406b80d508ee 0x80401180dd00ae))))) (q (q (q (q (w 0xcac166409786d6 0x2be07a84c1083e 0xf741cc81530299 0x104057840307ee) (w 0x114c0e683cf074a 0x4422d8463012e 0x1ac0f9409786d6 0x15d413e80b10032)) (q (w 0x12a40d9812706fe 0x8c26f805708ee 0x66231845b016e 0xb6c13780410191) (w 0x734054856709ce 0x114a011c00508be 0x15a419280230032 0x1422f84d704ae))) (q (q (w 0x116c23180970216 0x2a00cc01106d6 0x1592011c17701d2 0x8c28c84cd0136) (w 0x117a011c081083a 0x8c069404183de 0x15c008845b0032 0xc9402840238036)) (q (w 0x116c00c802308be 0x9bc00e40238036 0x114418780d701aa 0x63c0f68000803b) (w 0x7407e8239082a 0xc940d081a5029e 0x15c011800508be 0x5b4100801906d6)))) (q (q (q (w 0x44231845b0036 0x41c02381028003 0x29405083f4803b 0x8e057801d803a) (w 0x116c042835d02e2 0x114c08d845308c6 0x49c119820c808f 0xdf41ae8309072a)) (q (w 0xe2408682bd0582 0xd1428c834d06aa 0x9a42b382d70152 0x34416a405189ce) (w 0x43c0bb833d00de 0x95c231845b00a2 0x159c16b80a90ad2 0x1422f832508a6))) (q (q (w 0x4400c8001008e 0x4627784408003 0x74006804308a5 0x35c06a80af07ea) (w 0x11e000801988b6 0x114c1b982690919 0x112408e83f702a2 0xcbc22f84010972)) (q (w 0xf6c18e8325065a 0xd1c127840b07ba 0xf8c1f283d50692 0xfd2028c3cf08b6) (w 0x8ec0578053039e 0x1441d0839b02d2 0x11c0818105001e 0x4230845b01d6)))))) (q (q (q (q (q (w 0x8c403e852a801f 0xd1c205404781ae 0x26c2d9835707b6 0xe8c00680470206) (w 0xe9423080510086 0xb5c22d81cb079e 0x11841418463056e 0x3c13084c30776)) (q (w 0x3e000845b079e 0x102023c2950431 0x3ea020c09b0152 0x86a023c047052a) (w 0x11e14a80470106 0x9ea028c08308dd 0x16c227406b8152 0xaa401b800880b7))) (q (q (w 0x260538563058e 0x14c023802308a5 0x18c082809b089e 0x422d80190206) (w 0x117a00bc00f002e 0x114c05180430092 0x14c057801d07ea 0x64081810500aa)) (q (w 0x5c1b2800f08b6 0xcd40b3400f8002 0x8a409e85230602 0x52c092802b0386) (w 0x10c16480290382 0x26c07f84530ac6 0x1184085847309ce 0x117c192856909ae)))) (q (q (q (w 0x412b80050af2 0x8542274001801e 0x6341f980c0801f 0x4040bc85d1006a) (w 0x113a00bc0a1014a 0x50422740198302 0x8e0a2844e803b 0x113a015c139089d)) (q (w 0x6ac227403788f2 0x1260de844e808f 0x113a029c1b1089d 0x67c02f405582fe) (w 0x1be0dd844e80bf 0x113a040c499089d 0x62c22740838a6e 0x25e213844e810b))) (q (q (w 0x113a053c581089d 0x163c22740b58b7e 0x3260f2844e8183 0x113a065c4d1089d) (w 0x4dc22740cf8ae2 0x1a6034844e81a7 0x113a06ac235089d 0xbf422740d785fe)) (q (w 0x3a62a0844e81bb 0x113a07ac539089d 0x12bc22740fb8a16 0x3fe293844e81fb) (w 0x113a080c23f089d 0x13e4227410383aa 0x44e2c6844e821f 0x113a076c0ed089d))))) (q (q (q (q (w 0x7ec22741158aa2 0x47e13f844e8233 0x113a090c295089d 0x36c22741338626) (w 0x4d60e8844e81b7 0x113a08bc117089d 0x844227406580ca 0x4e6002845e826f)) (q (w 0x492008c34b0021 0x7e424f813b82ba 0x8bc00040cd819a 0x2140f482a6827b) (w 0x216000853d0492 0x20a0c1db0001 0x94c0004087810e 0x5160be80008287))) (q (q (w 0x20a4c1850001 0x2b400040198032 0x39e0738000815b 0x2072c0e50001) (w 0x90400040e381c6 0x53612180008297 0x20a7c2470001 0x9240004151848a)) (q (w 0x56609e817282a7 0x206cc13d01b1 0x24c00040bf817e 0x15602a80008127) (w 0x2063c0c70001 0x8f4000415d83be 0x58e0bd800082c3 0x20b2c2550001)))) (q (q (q (w 0x20c00041118222 0x59e25a80008107 0x202ec05d0001 0x254000416d89ee) (w 0x5c62cc8000812b 0x20b9c4a30001 0x64c00041758afa 0x5ee2da800082ef)) (q (w 0x20bec1d90001 0x1624000417f83ba 0x6160f080008303 0x20c3c2910001) (w 0x324000418b86ee 0x63e0cb80008193 0x20c8c1e70001 0x33c000419383ea))) (q (q (w 0x19e0338000819f 0x206ac0d50001 0x93400041978352 0x3a607480008337) (w 0x207ac0f50001 0x3ec000419d8b2e 0x6260c4800081f7 0x207fc0ff0001)) (q (w 0x40c00041018202 0x6560ca80008207 0x20cfc28f0001 0x3b400041a98ad6) (w 0x6ae14d800081db 0x2001c13d0005 0x47c0004115822a 0x6b629e8000823f))))))) (q (q (q (q (q (q (w 0x20d7c1d70001 0x36c00041338266 0x6c622e800081b7 0x209ac1350001) (w 0xb44000406580ca 0x2ce0598000836f 0x2091c1230001 0x4f400b40018516)) (q (w 0x1ec2ab83c0802f 0xad209ec0a100f2 0x44a0dcc0450296 0xc9428e406f80de) (w 0x130c29f411388be 0x15400c82a705ae 0x4601d80108377 0x14fa01dc34b0a55))) (q (q (w 0x92c01d41bd8aae 0x41415f8358837f 0x130c231834b072a 0x6406880e302d2) (w 0xb5c08941bb8376 0x6ec02280590227 0xfaa0ddc01906ca 0x15400c82a705ae)) (q (w 0x7060dd814b038a 0x70415381b90225 0x1541b281bb0296 0xebc08041b98032) (w 0x3ac07d814d02a6 0x3cc07780728203 0xd3408a407384b2 0x11c0af8073038e)))) (q (q (q (w 0x234087812502ce 0x3a40cf81ad088e 0xebc06740738166 0x3ac07d810100e6) (w 0x114a046c1b901b6 0x324059c45f09da 0x3fc06880e50016 0x61c07640c982a6)) (q (w 0x49402380970056 0x32404380c7021e 0x2360dc80db011a 0x21406780e30021) (w 0x2ca064c1b9011a 0xd940a9804501a2 0xfc089816c808b 0x384015800b001e))) (q (q (w 0x31c0878125008e 0x2340648045010e 0x3b2015c0db0372 0x2d402d80f500e6) (w 0x95c2b480e300d2 0x11606d801909ae 0xd7c1e7854b054d 0xa9c13681fc80b7)) (q (w 0x118407180690152 0x11426b82570ad2 0xae015813908a6 0x66c08180eb0269) (w 0x84a022c01901ea 0x5d4005811f003a 0x2440bd814d04b2 0x11407380e5019e))))) (q (q (q (q (w 0x11600c80d3033a 0x4cc05381c507d5 0x15415382d70a02 0x1c0214073808a) (w 0x11402a807304a2 0x1cc090804680e7 0x2fc0c781a680e7 0x17740a18010810f)) (q (w 0x1240bd815302a2 0xd9404380730122 0x1a402d4049808a 0x135c12b856908c2) (w 0xd94043804908c6 0x86a022c02b008a 0x52c099801d0182 0xac02280e5012e))) (q (q (w 0x11407182570022 0x114c03584608023 0x50c0b28124803b 0x14c0ad81248057) (w 0x1160d6809501c2 0x1260b084a50111 0x24c099806f0249 0x4cc06b825080b7)) (q (w 0x1a605b80550022 0x1a2035c0bb054d 0x50c0df40698032 0x6405b80cb024a) (w 0x1be0a880110126 0x32c092814100d1 0x2dc049801100de 0x48c01d40698032)))) (q (q (q (w 0x3a40d6824b024a 0xee034801101fa 0xee01d80690109 0xecc01b82690621) (w 0x2a41b8804d0106 0x13424984e2809b 0x13622f8065089a 0x19608b801f0101)) (q (w 0x2e40998049009a 0xa9c15a806b05ae 0x54400c80550022 0x19406a40498076) (w 0x1540088161015a 0x50c035805a809b 0x54402482570ad2 0xec00c8055009a))) (q (q (w 0x27c2d0830c8093 0x2f416b80990062 0x3c1a1833f08be 0x2b4047803f03ee) (w 0x43c0b280470046 0x6b40a98045024a 0x12407e805d029e 0x95a007c0110076)) (q (w 0x464099403181c6 0x6405b800f01ca 0xecc04140198022 0xee08c80c301ba) (w 0x4dc01d84d508bd 0x34407281330046 0x660088019001e 0x6600c8031001d)))))) (q (q (q (q (q (w 0x14c00f83b3006d 0x39c067800b0046 0x4400c800f01ca 0x412007c0110036) (w 0x15c008c107002e 0x114c230838f001e 0x72410f8206802f 0xfcc095811c8033)) (q (w 0x2940b7816b06be 0x41c0bc8011027a 0x3c02b812f0032 0x10ac21282dc8023) (w 0xefc1788289070e 0x80c10284d307ba 0xf7200dc3cf0252 0x694253822102ae))) (q (q (w 0x6600d80190346 0x41c1b8813d014a 0x4402b83cf08ce 0xac403e4011801e) (w 0xc0f6852b07ca 0x542cf400380fe 0x41402580030262 0xe14183bd020e)) (q (w 0x155c1e7845900ae 0x5c0088457037a 0x6340da4011801e 0x1842e8817902aa) (w 0x8340e480570ad2 0x114c054812f0416 0x44230800f0272 0xd407b81588023)))) (q (q (q (w 0x6c0d181a5031a 0x159403b80a9014a 0xe3c1b5800f00c6 0x15c007401b8022) (w 0xf3c00c401b8036 0xdac05280a108c6 0x15c1b88107001e 0x114c00d800f0022)) (q (w 0x4fc0a281248033 0x85c10d815302e6 0x18c05180088037 0x15c22f85650af2) (w 0xc1dd400988c2 0xfac16b854e8007 0x168a00dc01b038a 0x6c22f832501f2))) (q (q (w 0x18c04d80d10982 0x3c1b583cf0aca 0x13a41c881a48037 0x36400a8013095a) (w 0x624005803307ea 0x15940318077028e 0x4e1fd846300ae 0x106c0c4803304a1)) (q (w 0x2bc1e7801308be 0x15c03180d1016e 0x4e00780190036 0x5603c807b077d) (w 0xfe41ef832f0155 0x340c580af043a 0x6a400483070086 0x540758201071e))))) (q (q (q (q (w 0x262b2809b079e 0x2423184c30005 0x80402b8461079e 0xe009800f0032) (w 0xd1412f82cb05e9 0xb641c3833d085a 0x1514142822105ae 0xc9427384d30ace)) (q (w 0x3c02b810901a2 0xdac00181390152 0x942004c01108a6 0x5740bd814502c6) (w 0xbcc015819d02a2 0x1412b84d701c6 0x2600480030ad2 0xbc02f80f300d9))) (q (q (w 0x19c0ff80070302 0xb2414c833f0526 0x135c07183a9044a 0x9b4002810b04ae) (w 0x118400780570272 0xe00185690012 0x41404d80d10329 0x15c001800f0aca)) (q (w 0xe2c0124007801e 0x43403a8263024a 0x3a004c08b0352 0x1294000400d8aca) (w 0x22c0be8177025a 0x32000c003017e 0x135c2248453013a 0x13a006c4d7000e)))) (q (q (q (w 0xd3c0d840118006 0x56008811a8027 0x99a00cc2a5032d 0x2401480b901be) (w 0xb3c21f80190016 0x117c00a84130592 0x4401e820f09f6 0x5c00680030116)) (q (w 0xe3401383b68013 0xce40c284a504c6 0xeac0c8839d0332 0x89c0ca8125028a) (w 0x40d780b109ca 0x240c981ab0016 0x332000c00d0006 0x2c282802f0042))) (q (q (w 0x64078820f04ce 0x42c00680e30026 0xf4045856904ae 0x160018001000a) (w 0x14000801d0271 0x261f4800c800b 0x44410b80510275 0x6dc0a481450012)) (q (w 0x140068003017e 0x102000c00104ae 0xc2b2805700e2 0x160038453001e) (w 0x10c420f83d30869 0xe54157816b07ee 0xdac0c1810d06ba 0xb2003c003001e)))))))) (q (q (w 0xd942308059025e 0xa6417a8281000e 0xd0c1a2834d0a32 0xc942b382d702e2) (w 0x400780a908c6 0x95c071813908a6 0x22000c0050006 0x4440bf80c50072)) (q (w 0x6940d081270366 0x5a40068003001e 0x15a400081b700ae 0x3c002810b04ae) (w 0x6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2561602 : (runProg 5 (evenMask 217) (s2561602,get4 s2561602 0) p2561602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  intro h31 h32 h55 h56 h59 h61 h79 h95 h96 h97 h103 h109 h112 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3966 u32 32) u79 79) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u39 := (R (R (R Z4067 u32 32) u96 96) u103 103)
  have u48 := (R (R (R Z4070 u32 32) u96 96) u112 112)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u120 := (R (R (R Z4075 u32 32) u56 56) u96 96)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u60 := (R (R (R Z4077 u32 32) u96 96) u124 124)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3432 u206 206)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u167 := (R Z3684 u211 211)
  have u171 := (R Z3719 u209 209)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u181 := (R Z3803 u207 207)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2561602 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1341,Z3491,(R u1 Z9 1)⟩,⟨(R u65 Z434 65),Z1799,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u15 Z735 15),(R u98 Z2158 98),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1064,Z2647,Z1064,Z1064⟩⟩,⟨⟨(R u65 Z128 65),(R u60 Z1403 60),Z3651,(R u65 Z128 65)⟩,⟨(R u15 Z524 15),(R u109 Z1886 109),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u82 Z907 82),(R u60 Z2226 60),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2753,(R (R (R Z1153 u31 31) u55 55) u151 151),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z237 65),Z1490,(R (R Z3903 u32 32) u96 96),(R u65 Z237 65)⟩,⟨(R Z588 u140 140),(R u39 Z1965 39),(R Z588 u140 140),(R Z588 u140 140)⟩,⟨Z960,(R (R u109 Z2327 109) u125 125),Z960,Z960⟩,⟨(R u120 Z1224 120),(R (R (R Z2938 u59 59) u61 61) u185 185),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z353,(R u98 Z1735 98),(R (R Z4073 u32 32) u96 96),Z353⟩,⟨(R u109 Z653 109),(R u109 Z2091 109),(R u109 Z653 109),(R u109 Z653 109)⟩,⟨(R u82 Z1007 82),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1274,(R (R (R u60 (R Z3096 u59 59) 60) u64 64) u188 188),Z1274,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1364 u31 31) u59 59) u155 155),Z3505,(R u65 Z28 65)⟩,⟨(R u65 Z449 65),(R u34 Z1813 34),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),Z2185,(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1072 u81 81),(R u120 Z2679 120),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨Z172,Z1428,Z3774,Z172⟩,⟨(R u15 Z531 15),(R u34 Z1906 34),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z922,(R u60 Z2233 60),Z922,Z922⟩,⟨Z1161,(R u120 Z2782 120),Z1161,Z1161⟩⟩,⟨⟨Z287,(R (R Z1499 u95 95) u125 125),(R (R Z3925 u32 32) u96 96),Z287⟩,⟨Z613,Z2011,Z613,Z613⟩,⟨(R Z964 u81 81),(R u62 (R u48 Z2343 48) 62),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1239,(R (R Z2961 u123 123) u125 125),Z1239,Z1239⟩⟩,⟨⟨Z392,Z1746,Z392,Z392⟩,⟨(R Z665 u79 79),(R u109 Z2102 109),(R Z665 u79 79),(R Z665 u79 79)⟩,⟨Z1023,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1023,Z1023⟩,⟨(R Z1285 u81 81),Z3317,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1370,Z3553,(R u1 Z100 1)⟩,⟨Z486,(R u98 Z1836 98),Z486,Z486⟩,⟨(R u15 Z782 15),(R (R (R Z2196 u47 47) u59 59) u171 171),(R u15 Z782 15),(R u15 Z782 15)⟩,⟨(R u18 Z1094 18),Z2710,(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨(R Z190 u66 66),Z1453,Z3800,(R Z190 u66 66)⟩,⟨Z546,(R u34 Z1922 34),Z546,Z546⟩,⟨Z936,Z2253,Z936,Z936⟩,⟨(R (R Z1181 u95 95) u119 119),(R u128 (R u120 Z2902 120) 128),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z314 15),(R u62 Z1510 62),Z4034,(R u15 Z314 15)⟩,⟨Z618,(R u120 Z2053 120),Z618,Z618⟩,⟨(R u18 Z972 18),(R (R Z2381 u112 112) u126 126),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1256 u17 17),(R u60 Z2968 60),(R Z1256 u17 17),(R Z1256 u17 17)⟩⟩,⟨⟨Z404,(R Z1770 u33 33),Z404,Z404⟩,⟨Z716,(R u34 Z2119 34),Z716,Z716⟩,⟨Z1043,(R (R (R Z2616 u55 55) u59 59) u179 179),Z1043,Z1043⟩,⟨(R u82 Z1319 82),Z3323,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1392 u95 95) u123 123),Z3632,(R u65 Z118 65)⟩,⟨(R Z510 u66 66),Z1852,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z814,(R (R Z2221 u111 111) u123 123),Z814,Z814⟩,⟨(R u82 Z1113 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1471 u31 31) u61 61) u157 157),Z3866,(R u65 Z226 65)⟩,⟨Z558,(R u98 Z1942 98),Z558,Z558⟩,⟨Z949,(R u109 Z2320 109),Z949,Z949⟩,⟨(R u120 Z1212 120),Z2912,(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨Z329,(R (R Z1552 u96 96) u126 126),Z4045,Z329⟩,⟨(R Z643 u45 45),Z2067,(R Z643 u45 45),(R Z643 u45 45)⟩,⟨(R u18 Z985 18),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1265,(R (R (R Z3017 u114 114) u124 124) u126 126),Z1265,Z1265⟩⟩,⟨⟨(R u1 Z420 1),Z1792,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z720,(R u98 Z2148 98),Z720,Z720⟩,⟨Z1053,(R (R Z2641 u119 119) u123 123),Z1053,Z1053⟩,⟨(R u82 Z1328 82),Z3430,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1349,Z3495,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z443 65),(R u34 Z1801 34),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R u98 Z2160 98),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨Z1065,(R u60 Z2655 60),Z1065,Z1065⟩⟩,⟨⟨(R u65 Z129 65),(R u60 Z1404 60),Z3665,(R u65 Z129 65)⟩,⟨(R u15 Z525 15),(R u109 Z1887 109),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u82 Z910 82),(R u48 Z2228 48),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),(R u62 Z2761 62),(R (R (R Z1154 u31 31) u55 55) u151 151),(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1495 u95 95) u125 125),Z3918,(R u65 Z238 65)⟩,⟨(R Z590 u140 140),(R (R (R (R u39 Z1982 39) u47 47) u55 55) u167 167),(R Z590 u140 140),(R Z590 u140 140)⟩,⟨Z961,(R (R (R u109 Z2328 109) u111 111) u125 125),Z961,Z961⟩,⟨(R u120 Z1227 120),Z2958,(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨Z382,(R u98 Z1736 98),(R (R Z4074 u32 32) u96 96),Z382⟩,⟨(R u109 Z654 109),Z2094,(R u109 Z654 109),(R u109 Z654 109)⟩,⟨(R u82 Z1009 82),Z2525,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1277,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z1277,Z1277⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R Z1366 u31 31) u59 59) u155 155),Z3506,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z450 65),(R u98 Z1826 98),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z777,(R (R (R Z2191 u47 47) u59 59) u171 171),Z777,Z777⟩,⟨(R Z1074 u81 81),(R u120 Z2680 120),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨Z175,(R (R Z1442 u96 96) u124 124),Z3793,Z175⟩,⟨Z536,(R u34 Z1910 34),Z536,Z536⟩,⟨Z926,(R u60 (R u48 Z2235 48) 60),Z926,Z926⟩,⟨(R (R Z1177 u95 95) u119 119),(R u120 Z2783 120),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z288,Z1500,Z3929,Z288⟩,⟨Z614,(R u48 (R u39 Z2013 39) 48),Z614,Z614⟩,⟨(R Z966 u81 81),(R u62 (R u48 Z2345 48) 62),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1242,(R (R Z2964 u123 123) u125 125),Z1242,Z1242⟩⟩,⟨⟨Z400,(R u39 Z1751 39),Z400,Z400⟩,⟨Z704,(R u109 Z2103 109),Z704,Z704⟩,⟨Z1027,Z2594,Z1027,Z1027⟩,⟨(R Z1286 u81 81),Z3318,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1388 u95 95),Z3559,(R u1 Z102 1)⟩,⟨Z489,(R u98 Z1839 98),Z489,Z489⟩,⟨(R u48 (R u15 Z784 15) 48),Z2211,(R u48 (R u15 Z784 15) 48),(R u48 (R u15 Z784 15) 48)⟩,⟨(R u82 Z1103 82),(R (R (R Z2721 u55 55) u61 61) u181 181),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨Z194,Z1464,Z3816,Z194⟩,⟨Z547,(R u98 Z1932 98),Z547,Z547⟩,⟨(R Z940 u17 17),Z2258,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1182,(R u128 (R u120 Z2903 120) 128),Z1182,Z1182⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1532,(R (R Z4035 u32 32) u96 96),(R u39 (R u15 Z315 15) 39)⟩,⟨(R u15 Z621 15),(R u120 Z2056 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u18 Z974 18),(R u48 Z2453 48),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R Z1259 u17 17),(R u62 (R u60 Z2977 60) 62),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z405,Z1780,Z405,Z405⟩,⟨Z717,(R u34 Z2122 34),Z717,Z717⟩,⟨(R Z1048 u17 17),(R (R (R Z2619 u55 55) u59 59) u179 179),(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u82 Z1322 82),Z3325,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1393 u95 95) u123 123),Z3633,(R u65 Z125 65)⟩,⟨Z512,(R u39 Z1855 39),Z512,Z512⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R (R Z2222 u111 111) u123 123),(R (R (R Z827 u79 79) u96 96) u112 112),(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u82 Z1115 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z1473 u31 31) u61 61) u157 157),Z3868,(R u65 Z231 65)⟩,⟨(R Z560 u79 79),Z1955,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z950,(R (R (R u109 Z2323 109) u111 111) u125 125),Z950,Z950⟩,⟨Z1214,(R (R (R Z2933 u59 59) u61 61) u185 185),Z1214,Z1214⟩⟩,⟨⟨Z332,(R u34 Z1719 34),(R (R Z4050 u32 32) u96 96),Z332⟩,⟨Z650,Z2080,Z650,Z650⟩,⟨(R u82 Z997 82),(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1267,(R (R (R u60 (R Z3092 u59 59) 60) u64 64) u188 188),Z1267,Z1267⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1793 u97 97) u103 103),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z721,(R u98 Z2151 98),Z721,Z721⟩,⟨Z1057,(R (R Z2642 u119 119) u123 123),Z1057,Z1057⟩,⟨(R u82 Z1329 82),Z3449,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1355,Z3496,(R u65 Z24 65)⟩,⟨(R u65 Z446 65),(R u34 Z1802 34),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R u98 Z2161 98),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨Z1069,(R u60 Z2656 60),Z1069,Z1069⟩⟩,⟨⟨(R u65 Z130 65),(R Z1415 u32 32),Z3697,(R u65 Z130 65)⟩,⟨(R u15 Z529 15),(R u109 Z1898 109),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u60 (R u48 Z2229 48) 60),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R u62 Z2762 62),(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1496 u95 95) u125 125),Z3923,(R u65 Z239 65)⟩,⟨Z599,(R (R (R (R u39 Z1983 39) u47 47) u55 55) u167 167),Z599,Z599⟩,⟨Z962,Z2329,Z962,Z962⟩,⟨Z1235,(R (R Z2959 u123 123) u125 125),Z1235,Z1235⟩⟩,⟨⟨Z387,(R u98 Z1739 98),(R (R Z4076 u32 32) u96 96),Z387⟩,⟨(R u109 Z663 109),(R u109 Z2096 109),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u82 Z1011 82),(R (R (R Z2537 u81 81) u97 97) u114 114),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1280,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z1280,Z1280⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z1367 u31 31) u59 59) u155 155),Z3524,Z88⟩,⟨(R u65 Z452 65),(R u98 Z1827 98),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u15 Z778 15),(R (R (R Z2193 u47 47) u59 59) u171 171),(R u15 Z778 15),(R u15 Z778 15)⟩,⟨(R u18 Z1077 18),(R (R Z2697 u114 114) u124 124),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨Z184,(R (R Z1446 u96 96) u124 124),Z3794,Z184⟩,⟨Z541,(R u34 Z1916 34),Z541,Z541⟩,⟨Z934,(R u60 (R u48 Z2240 48) 60),Z934,Z934⟩,⟨(R (R Z1179 u95 95) u119 119),(R u120 Z2898 120),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R u62 Z1507 62),(R (R Z3946 u32 32) u96 96),Z300⟩,⟨Z616,(R u48 (R u39 Z2016 39) 48),Z616,Z616⟩,⟨(R Z967 u81 81),(R u109 Z2362 109),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1248,Z2965,Z1248,Z1248⟩⟩,⟨⟨Z401,(R u39 Z1763 39),Z401,Z401⟩,⟨Z706,(R u109 Z2109 109),Z706,Z706⟩,⟨Z1038,Z2597,Z1038,Z1038⟩,⟨(R u18 Z1293 18),Z3319,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1389 u95 95) u123 123),Z3582,(R u1 Z103 1)⟩,⟨Z497,(R u98 Z1840 98),Z497,Z497⟩,⟨(R u48 (R u15 Z786 15) 48),(R (R Z2217 u111 111) u123 123),(R u48 (R u15 Z786 15) 48),(R u48 (R u15 Z786 15) 48)⟩,⟨(R u82 Z1107 82),(R (R (R Z2726 u55 55) u61 61) u181 181),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1469 u31 31) u61 61) u157 157),Z3823,(R u1 Z211 1)⟩,⟨Z548,(R u98 Z1936 98),Z548,Z548⟩,⟨(R Z941 u17 17),(R (R Z2270 u112 112) u124 124),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z1208 u32 32) u56 56),(R u128 (R u120 Z2905 120) 128),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1534,Z4039,(R u39 (R u15 Z318 15) 39)⟩,⟨(R u15 Z630 15),(R (R Z2059 u103 103) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u18 Z981 18),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1262,(R u62 (R u60 Z2978 60) 62),Z1262,Z1262⟩⟩,⟨⟨(R u1 Z411 1),Z1781,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z718,(R u34 Z2135 34),Z718,Z718⟩,⟨Z1051,(R (R (R Z2620 u55 55) u59 59) u179 179),Z1051,Z1051⟩,⟨(R u82 Z1323 82),Z3327,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1394,Z3639,(R u65 Z126 65)⟩,⟨(R u15 Z518 15),(R u39 Z1868 39),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2223,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1119 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1478,Z3895,(R u65 Z232 65)⟩,⟨(R Z564 u79 79),(R u39 Z1959 39),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z951,(R (R (R u109 Z2325 109) u111 111) u125 125),Z951,Z951⟩,⟨(R u120 Z1215 120),(R (R (R Z2934 u59 59) u61 61) u185 185),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u34 Z1723 34),Z4059,(R (R Z348 u79 79) u103 103)⟩,⟨(R u109 Z651 109),(R (R Z2086 u33 33) u45 45),(R u109 Z651 109),(R u109 Z651 109)⟩,⟨(R u82 Z998 82),Z2488,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1268,(R (R (R u60 (R Z3093 u59 59) 60) u64 64) u188 188),Z1268,Z1268⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1794 u97 97) u103 103),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u15 Z725 15),(R u98 Z2154 98),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1058,(R (R Z2645 u119 119) u123 123),Z1058,Z1058⟩,⟨(R u82 Z1331 82),Z3488,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1363 u31 31) u59 59) u155 155),Z3500,(R u65 Z25 65)⟩,⟨(R u65 Z447 65),(R u34 Z1812 34),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),Z2170,(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R Z1070 u81 81),(R (R Z2670 u50 50) u56 56),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨Z139,Z1423,Z3756,Z139⟩,⟨(R u15 Z530 15),(R (R Z1901 u97 97) u103 103),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z917,(R u60 Z2231 60),Z917,Z917⟩,⟨Z1158,(R (R Z2776 u50 50) u56 56),Z1158,Z1158⟩⟩,⟨⟨Z275,(R (R Z1497 u95 95) u125 125),Z3924,Z275⟩,⟨Z612,(R (R (R (R u39 Z1984 39) u47 47) u55 55) u167 167),Z612,Z612⟩,⟨Z963,(R u62 (R u48 Z2341 48) 62),Z963,Z963⟩,⟨Z1236,(R (R Z2960 u123 123) u125 125),Z1236,Z1236⟩⟩,⟨⟨Z391,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z4153,Z391⟩,⟨(R u109 Z664 109),(R u109 Z2097 109),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1021,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1021,Z1021⟩,⟨(R Z1282 u81 81),(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1369,Z3547,(R u1 Z99 1)⟩,⟨Z455,(R u98 Z1828 98),Z455,Z455⟩,⟨(R u48 (R u15 Z781 15) 48),(R (R (R Z2195 u47 47) u59 59) u171 171),(R u48 (R u15 Z781 15) 48),(R u48 (R u15 Z781 15) 48)⟩,⟨(R u18 Z1087 18),Z2700,(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨Z185,Z1447,Z3799,Z185⟩,⟨Z542,(R u34 Z1917 34),Z542,Z542⟩,⟨Z935,(R u60 (R u48 Z2242 48) 60),Z935,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),(R u128 (R u120 Z2900 120) 128),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u62 Z1509 62),(R (R Z4019 u32 32) u96 96),(R u39 (R u15 Z309 15) 39)⟩,⟨Z617,(R u48 (R u39 Z2020 39) 48),Z617,Z617⟩,⟨(R u18 Z971 18),(R u109 Z2364 109),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1254,(R u62 (R u60 Z2966 60) 62),Z1254,Z1254⟩⟩,⟨⟨Z403,(R u39 Z1764 39),Z403,Z403⟩,⟨Z713,(R Z2114 u97 97),Z713,Z713⟩,⟨Z1039,(R (R (R Z2615 u55 55) u59 59) u179 179),Z1039,Z1039⟩,⟨(R u82 Z1316 82),Z3321,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1390 u95 95) u123 123),Z3613,(R u65 Z115 65)⟩,⟨Z498,Z1850,Z498,Z498⟩,⟨(R u48 Z795 48),(R (R Z2219 u111 111) u123 123),(R u48 Z795 48),(R u48 Z795 48)⟩,⟨(R u82 Z1109 82),Z2745,(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1470 u31 31) u61 61) u157 157),Z3854,(R u1 Z212 1)⟩,⟨Z554,(R u98 Z1938 98),Z554,Z554⟩,⟨Z948,(R u109 Z2307 109),Z948,Z948⟩,⟨Z1211,(R u120 (R Z2908 u119 119) 120),Z1211,Z1211⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1548 u96 96) u126 126),Z4044,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u15 Z632 15),Z2064,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u18 Z983 18),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1264,Z3001,Z1264,Z1264⟩⟩,⟨⟨(R u1 Z417 1),Z1782,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z719,(R u98 Z2145 98),Z719,Z719⟩,⟨Z1052,Z2623,Z1052,Z1052⟩,⟨(R u82 Z1325 82),Z3328,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u60 Z1398 60),Z3641,(R u65 Z127 65)⟩,⟨(R u15 Z519 15),(R (R Z1877 u33 33) u45 45),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u82 Z906 82),(R u48 Z2224 48),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1129,(R (R Z2752 u119 119) u125 125),Z1129,Z1129⟩⟩,⟨⟨(R u65 Z233 65),Z1481,Z3901,(R u65 Z233 65)⟩,⟨Z565,(R u39 Z1962 39),Z565,Z565⟩,⟨Z952,(R (R (R u109 Z2326 109) u111 111) u125 125),Z952,Z952⟩,⟨(R u120 Z1218 120),(R (R (R Z2935 u59 59) u61 61) u185 185),(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z4068 u32 32) u96 96),(R (R Z352 u79 79) u103 103)⟩,⟨Z652,(R (R Z2089 u33 33) u45 45),Z652,Z652⟩,⟨(R u82 Z999 82),Z2499,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1273,(R (R (R u60 (R Z3094 u59 59) 60) u64 64) u188 188),Z1273,Z1273⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1795 u97 97) u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u15 Z729 15),(R u98 Z2157 98),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1063,(R (R Z2646 u119 119) u123 123),Z1063,Z1063⟩,⟨(R u82 Z1332 82),Z3489,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2561602 ok2561602)
