import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2576589 : Store4 := (node (node (node (node (node (lf 155655) (lf 133053390684339) (lf 12987084341976316444752) (lf 3440961)) (node (lf 82814444134824463330082835) (lf 68723570860085) (lf 1941613) (lf 3375473)) (node (lf 123708011454621) (lf 5436448781) (lf 136355885498548) (lf 117658213859356)) (node (lf 1433647) (lf 66526963769431) (lf 3350935) (lf 133055269191766))) (node (node (lf 5033287691) (lf 170427993702438) (lf 1013431976446263456) (lf 3440975)) (node (lf 5838921751) (lf 103916399599773) (lf 16175194347) (lf 3219847)) (node (lf 56628540203047) (lf 7584096337) (lf 16980598971) (lf 138550143057966)) (node (lf 35737416622121) (lf 136354006220952) (lf 3490077) (lf 128658296356966))) (node (node (lf 3154255887) (lf 16711606441) (lf 130857454854310) (lf 3490139)) (node (lf 50031738724379) (lf 12953559217) (lf 132507057856721) (lf 102264245534736)) (node (lf 3288670217) (lf 63228026183699) (lf 139105067049149) (lf 119859250413626)) (node (lf 132503030849705) (lf 137453719216282) (lf 3326247) (lf 132503030849705))) (node (node (lf 114908697059469) (lf 32439015923739) (lf 131957033582760) (lf 3424615)) (node (lf 6936696433977169445004) (lf 7047094345) (lf 16779215091) (lf 105563317338136)) (node (lf 10994736874783114616842) (lf 47834326425623) (lf 8658067553) (lf 136352327729216)) (node (lf 32439284441139) (lf 68725718491165) (lf 3408183) (lf 32439284441139)))) (node (node (node (lf 2617368583) (lf 7852171315) (lf 123710025212121) (lf 3547567)) (node (lf 12080840853) (lf 68723839311925) (lf 68727060930605) (lf 3482023)) (node (lf 123708011454609) (lf 5436432399) (lf 13872528070710125199448) (lf 128653330300956)) (node (lf 1360113478899417102) (lf 66526426882073) (lf 3547567) (lf 126458467762266))) (node (node (lf 15944059559947) (lf 12282388647) (lf 194621209362531) (lf 3162451)) (node (lf 1253401) (lf 139101174472885) (lf 16040943791) (lf 3539325)) (node (lf 10847144907794660253702) (lf 62127843418129) (lf 16846250203) (lf 117659958689846)) (node (lf 62126769446959) (lf 51133398278171) (lf 3473695) (lf 138553901154406))) (node (node (lf 3154239495) (lf 16711590041) (lf 62129454243913) (lf 3318163)) (node (lf 6107127819) (lf 178126521466952) (lf 1085498367919587536) (lf 119856431841296)) (node (lf 15637749927) (lf 5973385299) (lf 1139548161054703836) (lf 131953878499386)) (node (lf 106114751766673) (lf 53332555817037) (lf 3359023) (lf 106114751766673))) (node (node (lf 6493974569610265067656) (lf 1414162721943142426) (lf 59930565173323) (lf 3211625)) (node (lf 8117414157133615890572) (lf 7181279307) (lf 16779206834) (lf 123155503644696)) (node (lf 4094009387) (lf 1540278906820018198) (lf 8658034753) (lf 1835104)) (node (lf 63225878470707) (lf 139103053766813) (lf 3522871) (lf 63225878470707)))) (node (node (node (lf 4765048839) (lf 12685058227) (lf 123710025113761) (lf 3293509)) (node (lf 1677910023) (lf 95509714816837451367415836) (lf 139104396091627) (lf 3424627)) (node (lf 1417385) (lf 183623811153934) (lf 136905641238745) (lf 138548935098396)) (node (lf 130853696299174) (lf 66526963769417) (lf 3244301) (lf 136354072559706))) (node (node (lf 10470162573) (lf 100617260679318) (lf 56631493189671) (lf 3424599)) (node (lf 14563877015) (lf 139100905971869) (lf 70926084186217) (lf 3441023)) (node (lf 127005875314855) (lf 15034097808) (lf 2072701) (lf 128655075131446)) (node (lf 62126769446929) (lf 1558296054712647706) (lf 3195173) (lf 138554169589866))) (node (node (lf 1179791) (lf 16711491737) (lf 66528037642281) (lf 3473761)) (node (lf 12483526811) (lf 6912925767) (lf 1085497268139327664) (lf 131951059927056)) (node (lf 1908905) (lf 7852466261) (lf 1139544861982818492) (lf 1572928)) (node (lf 132504104607913) (lf 68725718605901) (lf 3506479) (lf 132504104607913))) (node (node (lf 7674638256168252833928) (lf 137451571470490) (lf 1630362445917274154) (lf 3441003)) (node (lf 19193348110) (lf 7181262859) (lf 66528306159669) (lf 133051108442136)) (node (lf 7315365933) (lf 14497276054) (lf 3162371) (lf 1982578)) (node (lf 11289920813158069854226) (lf 138553297944732) (lf 3473723) (lf 11289920813158069854226)))) (node (node (node (lf 11275534473) (lf 2007221) (lf 123709622460577) (lf 3293515)) (node (lf 3691175955) (lf 106115557187741) (lf 138554573168874) (lf 3375481)) (node (lf 1368103) (lf 6510223437) (lf 136905574121688) (lf 123156980039726)) (node (lf 1450033) (lf 136904298930391) (lf 3211543) (lf 131956428636256))) (node (node (lf 1140973579) (lf 12953510057) (lf 1612345298024710182) (lf 3359067)) (node (lf 1946378259) (lf 1581121) (lf 13577380161132188991536) (lf 83572547584016)) (node (lf 126456052383911) (lf 63228026200147) (lf 14020102025498287898684) (lf 138550679928886)) (node (lf 97318524526737) (lf 137453853442267) (lf 3326245) (lf 136355683172466))) (node (node (lf 44533509398543) (lf 1531963) (lf 136905372803303) (lf 3162467)) (node (lf 51131384569883) (lf 5436416071) (lf 1666395641519816786) (lf 85772107743256)) (node (lf 58827831894059) (lf 1761367) (lf 1958111) (lf 126456722931776)) (node (lf 8855301943827497320592) (lf 53332555767837) (lf 3162419) (lf 8855301943827497320592))) (node (node (lf 3422740499) (lf 35738222026797) (lf 15973843179) (lf 3244397)) (node (lf 106113677893785) (lf 6241755211) (lf 139104933028083) (lf 100066027552796)) (node (lf 12684992653) (lf 53332287348821) (lf 3260675) (lf 123159664394326)) (node (lf 133603213615283) (lf 14967070935) (lf 3277117) (lf 133603213615283))))) (node (node (node (node (lf 141838208024582) (lf 133053390700723) (lf 1585337444088905816) (lf 3473729)) (node (lf 29138736029715) (lf 68723570860077) (lf 68727060930667) (lf 3408241)) (node (lf 106113677861009) (lf 7315628109) (lf 138554908754100) (lf 119857237147676)) (node (lf 26941189316623) (lf 53332287348761) (lf 3449251) (lf 136353804124246))) (node (node (lf 2885902347) (lf 170427993702422) (lf 1013430876934635680) (lf 3457359)) (node (lf 84023517546404981246148614) (lf 139100906021037) (lf 16175194343) (lf 3375485)) (node (lf 56628003266567) (lf 6510223377) (lf 16846315755) (lf 102266795671606)) (node (lf 26941189333009) (lf 136354476007576) (lf 3359007) (lf 131956831289446))) (node (node (lf 3154239499) (lf 16711606425) (lf 15973802150) (lf 3539291)) (node (lf 3959644179) (lf 12953559201) (lf 132507057856689) (lf 105562780467216)) (node (lf 7046832169) (lf 12470404365078758055954) (lf 139104664527069) (lf 123157785346106)) (node (lf 106114751783057) (lf 137453853434010) (lf 3162411) (lf 106114751783057))) (node (node (lf 114909770817677) (lf 1414163272303001642) (lf 136355080093864) (lf 3457383)) (node (lf 8117414157133615939732) (lf 5436416009) (lf 137455330025650) (lf 1245208)) (node (lf 10994736881380184383498) (lf 1540279456911474758) (lf 8658067521) (lf 138551351017536)) (node (lf 63225610018867) (lf 105181121517887267174711324) (lf 3424567) (lf 63225610018867)))) (node (node (node (lf 4764852231) (lf 4094074901) (lf 123710025212113) (lf 3178821)) (node (lf 12080873621) (lf 68723839311917) (lf 13429734148749316948012) (lf 3506545)) (node (lf 1008911880453030032) (lf 5436399631) (lf 1693423836756607080) (lf 131951865233436)) (node (lf 1360113478899384334) (lf 66526963769429) (lf 3383707) (lf 128657491050586))) (node (node (lf 24740957921293) (lf 12282388631) (lf 194621209395299) (lf 3277139)) (node (lf 48929945346057) (lf 106115557073053) (lf 16040911023) (lf 3359103)) (node (lf 10847144912192706764806) (lf 62128917192777) (lf 16846250171) (lf 119858981978166)) (node (lf 62125695688721) (lf 51133398212635) (lf 3490079) (lf 131957099724906))) (node (node (lf 122887) (lf 12953395353) (lf 66527500755017) (lf 3375457)) (node (lf 6107389979) (lf 5839069255) (lf 1085498367919587504) (lf 123154966773776)) (node (lf 1450153) (lf 6241820755) (lf 1139548161054703804) (lf 133053390143546)) (node (lf 132504104607917) (lf 68725987057755) (lf 3408175) (lf 132504104607917))) (node (node (lf 7674566190327676371080) (lf 103366643826842) (lf 59930565173291) (lf 3309929)) (node (lf 1812127759) (lf 58829040082955) (lf 2007157) (lf 126454038577176)) (node (lf 7315234859) (lf 14899937495) (lf 8657969249) (lf 1884262)) (node (lf 63225610002451) (lf 139103322218653) (lf 3359035) (lf 63225610002451)))) (node (node (node (lf 9740205152083657170950) (lf 16443154611) (lf 123709890961617) (lf 3342661)) (node (lf 3691192343) (lf 95509714830349899516968988) (lf 132507057873069) (lf 3178869)) (node (lf 1482921) (lf 183623811121166) (lf 16712114409) (lf 1425454)) (node (lf 130853696299150) (lf 53332287234073) (lf 3522833) (lf 138553095848026))) (node (node (lf 11543904397) (lf 12953510069) (lf 1612345848116297798) (lf 3473751)) (node (lf 119307817394325) (lf 139100905906333) (lf 70926084186161) (lf 3473791)) (node (lf 127005875364007) (lf 16107839632) (lf 14020102025498824900700) (lf 131953610063926)) (node (lf 91882494582086001678942224) (lf 1558296054712582170) (lf 3227941) (lf 133057014022256))) (node (node (lf 1425551) (lf 864791196094234776) (lf 13282160193960348811304) (lf 3490145)) (node (lf 14631010459) (lf 5839052807) (lf 1990771) (lf 133050571571216)) (node (lf 15637749897) (lf 7852499029) (lf 3129472) (lf 117660629778496)) (node (lf 132503030800529) (lf 51133398229021) (lf 3522863) (lf 132503030800529))) (node (node (lf 1543675923) (lf 137451504287898) (lf 1630361895557480490) (lf 3457387)) (node (lf 19193315342) (lf 58829979607051) (lf 68727597867093) (lf 136349643374616)) (node (lf 12685025453) (lf 122060287959190) (lf 3187075) (lf 2031736)) (node (lf 11289920815357093109778) (lf 138553499295900) (lf 3506491) (lf 11289920815357093109778)))) (node (node (node (lf 1006739467) (lf 16443220149) (lf 1013431976714764496) (lf 3342667)) (node (lf 5838659603) (lf 139101174472891) (lf 131957302050988) (lf 3424633)) (node (lf 30239724216359) (lf 7583965261) (lf 16980599027) (lf 131953073193006)) (node (lf 35737416622125) (lf 123709622509721) (lf 3490073) (lf 133055940280416))) (node (node (lf 1140973575) (lf 12953510041) (lf 15973810407) (lf 3391835)) (node (lf 1946378251) (lf 175930450911292) (lf 13577380161132188794928) (lf 85771570872336)) (node (lf 1384489) (lf 63228026216531) (lf 139105067245789) (lf 105565599039546)) (node (lf 132503030849709) (lf 122060556427418) (lf 3162407) (lf 138554706460786))) (node (node (lf 10035389073414974177288) (lf 33539064487979) (lf 132506789404841) (lf 3309923)) (node (lf 10478164998020038606868) (lf 5973286983) (lf 1666395641519816754) (lf 95667712540696)) (node (lf 58827026554891) (lf 48934106587207) (lf 16779165918) (lf 128655746220096)) (node (lf 8855301943827497287824) (lf 68725987057741) (lf 3277107) (lf 8855301943827497287824))) (node (node (lf 5570224147) (lf 35738222026781) (lf 137454927315179) (lf 3309933)) (node (lf 123705863938201) (lf 7315497035) (lf 136905641320629) (lf 102265050841116)) (node (lf 15906349229) (lf 66526426882133) (lf 3285391) (lf 126458199326806)) (node (lf 133603213631667) (lf 123160269373654) (lf 3309885) (lf 133603213631667))))) (node (node (node (node (lf 1006706695) (lf 1482805) (lf 1585337444088905808) (lf 3506497)) (node (lf 10182981059645284720658) (lf 68723570860061) (lf 68726792478797) (lf 3441009)) (node (lf 123705863905425) (lf 6241755149) (lf 138555110105268) (lf 123155772080156)) (node (lf 25841409253391) (lf 66526426882121) (lf 3482023) (lf 138552827412566))) (node (node (lf 5033385995) (lf 170427993604118) (lf 63229100089443) (lf 3490127)) (node (lf 118209782161559) (lf 139100906021021) (lf 16175194287) (lf 3391869)) (node (lf 56628540137479) (lf 7583965201) (lf 16846315739) (lf 105565330604086)) (node (lf 62125695688745) (lf 1794139) (lf 3408159) (lf 133056342933606))) (node (node (lf 122891) (lf 12953493657) (lf 1908841) (lf 3244381)) (node (lf 6107127827) (lf 12953460897) (lf 132507057660081) (lf 1179664)) (node (lf 11879653543) (lf 12470512451469814947858) (lf 139104664527037) (lf 126456320278586)) (node (lf 132504104607919) (lf 1810525) (lf 3244331) (lf 132504104607919))) (node (node (lf 114910844559501) (lf 1414163272303001626) (lf 136355549880488) (lf 3506535)) (node (lf 8117414157133615939724) (lf 7047159881) (lf 137455330025650) (lf 117657945423896)) (node (lf 1417261) (lf 1540279456911474710) (lf 8658034801) (lf 1753174)) (node (lf 63225878454323) (lf 139103322218715) (lf 3473719) (lf 63225878454323)))) (node (node (node (lf 2617434119) (lf 7852236853) (lf 123710025212065) (lf 3195205)) (node (lf 1237015) (lf 68723839311901) (lf 13429788191944845393964) (lf 3539313)) (node (lf 368681) (lf 5033746447) (lf 1693423836756607064) (lf 133051376877596)) (node (lf 1360112928808026126) (lf 53332287332377) (lf 3211529) (lf 131956025983066))) (node (node (lf 9887797121270329483274) (lf 12282290327) (lf 1892455) (lf 3293523)) (node (lf 1261056275853262868) (lf 139101174472877) (lf 1080995317913796782) (lf 3383707)) (node (lf 100617059377319) (lf 62128917192721) (lf 16846119099) (lf 123157516910646)) (node (lf 62126769446957) (lf 50033349713947) (lf 3522847) (lf 133056611369066))) (node (node (lf 3154239495) (lf 16711688361) (lf 66527500754985) (lf 3408225)) (node (lf 85232590957988797898440714) (lf 6912811079) (lf 1085498367919390896) (lf 126453501706256)) (node (lf 15637815465) (lf 7852433491) (lf 1139548161054572732) (lf 136351925076026)) (node (lf 132503030833297) (lf 53332555816989) (lf 3440943) (lf 132503030833297))) (node (node (lf 7674638256168252850316) (lf 137451571470514) (lf 1630362445917470794) (lf 3342697)) (node (lf 157231907782670) (lf 7181393995) (lf 68727597867123) (lf 128653061865496)) (node (lf 4094042157) (lf 122060287959190) (lf 8657969217) (lf 1917034)) (node (lf 63225878437907) (lf 138553499295962) (lf 3391803) (lf 63225878437907)))) (node (node (node (lf 92919001391241) (lf 1548469) (lf 123709890961569) (lf 3162439)) (node (lf 5838675991) (lf 106115557187765) (lf 139104127639725) (lf 3342709)) (node (lf 1482925) (lf 183623408467982) (lf 16712114393) (lf 117659421818926)) (node (lf 1071953480082833550) (lf 66526963769369) (lf 3424531) (lf 126458870415456))) (node (node (lf 11544002701) (lf 12282405017) (lf 1612345848116297766) (lf 3490135)) (node (lf 7969714099905612644488) (lf 9298010295745849426076) (lf 70926084153393) (lf 3506559)) (node (lf 100067236446375) (lf 50033618231379) (lf 14020102025498824900668) (lf 133053121708086)) (node (lf 91882494649641645356941328) (lf 1558295504352788506) (lf 3260709) (lf 136355548954736))) (node (node (lf 1187857) (lf 1116992775226982552) (lf 13282196222757367775272) (lf 3514795)) (node (lf 14631256219) (lf 6912794631) (lf 64329148424243) (lf 136349106503696)) (node (lf 58827026571307) (lf 6241820693) (lf 2056431) (lf 119859653066816)) (node (lf 132504104607889) (lf 68725718605853) (lf 3178801) (lf 132504104607889))) (node (node (lf 1812111379) (lf 1548349) (lf 137454927315179) (lf 3506539)) (node (lf 157231907782670) (lf 12175328519691929477130) (lf 68727597867061) (lf 138548666662936)) (node (lf 11879686285) (lf 14899929238) (lf 3195139) (lf 2064508)) (node (lf 102816619602099) (lf 15101321435) (lf 3522875) (lf 102816619602099)))) (node (node (node (lf 1812062219) (lf 1499191) (lf 1013431976714764448) (lf 3359055)) (node (lf 3691175943) (lf 103916399665309) (lf 138554371817644) (lf 3449251)) (node (lf 56628540153895) (lf 6510223433) (lf 16980599019) (lf 133052584837166)) (node (lf 26941189365777) (lf 136903762043033) (lf 3244315) (lf 136354475212896))) (node (node (lf 3154255887) (lf 16711688375) (lf 130857454854310) (lf 3440987)) (node (lf 3959660571) (lf 1441222253865304112) (lf 13577380161131920359472) (lf 95667175669776)) (node (lf 3288670247) (lf 50033618214931) (lf 139105067180253) (lf 1523770)) (node (lf 106114751783081) (lf 1126021967399051418) (lf 3211559) (lf 138555109113976))) (node (node (lf 10035389090457605750796) (lf 33539064487963) (lf 136904835915945) (lf 3342691)) (node (lf 10478164998020038606860) (lf 7047028807) (lf 1666395641519685682) (lf 100065759117336)) (node (lf 58827831861259) (lf 48934106587159) (lf 8658067577) (lf 131954281152576)) (node (lf 8855301943827363070096) (lf 53332555702301) (lf 3309875) (lf 8855301943827363070096))) (node (node (lf 3422773267) (lf 68723839311931) (lf 16779149547) (lf 3342701)) (node (lf 106113677893777) (lf 6241787981) (lf 139104664576181) (lf 105563585773596)) (node (lf 15906218125) (lf 48934106603545) (lf 3293443) (lf 128657222615126)) (node (lf 102266796671155) (lf 1843297) (lf 3350935) (lf 102266796671155))))) (node (node (node (node (lf 1543626759) (lf 4094074931) (lf 1585337444088873040) (lf 3522881)) (node (lf 99516339658901) (lf 35738221977629) (lf 68727060930637) (lf 3457393)) (node (lf 123708011454617) (lf 5436432455) (lf 2039929) (lf 126454307012636)) (node (lf 1360113478899417126) (lf 48934106505241) (lf 3514795) (lf 123159932829786))) (node (node (lf 80396297311661228071944203) (lf 1396146124410372118) (lf 194620672491619) (lf 3539279)) (node (lf 12215058583) (lf 106115557138589) (lf 16040943847) (lf 3416479)) (node (lf 10846928735012546469894) (lf 53331750395921) (lf 16846315707) (lf 1490998)) (node (lf 35737416622097) (lf 51133398278219) (lf 3440927) (lf 136354877866086))) (node (node (lf 3154239499) (lf 16711688373) (lf 66528037642343) (lf 3342685)) (node (lf 3959644171) (lf 106115489988768) (lf 132506789224625) (lf 117657408552976)) (node (lf 1384615) (lf 12470512453668838203410) (lf 139104664395965) (lf 128655343566906)) (node (lf 132503030849681) (lf 53332555817045) (lf 3309867) (lf 132503030849681))) (node (node (lf 114910844690577) (lf 1414163272302936090) (lf 1925227) (lf 3539303)) (node (lf 8117414155484147122316) (lf 6107537483) (lf 16376553650) (lf 119856968712216)) (node (lf 3288703019) (lf 1540279456911376406) (lf 8658034785) (lf 1785946)) (node (lf 32439284424723) (lf 123709890977949) (lf 3506487) (lf 32439284424723)))) (node (node (node (lf 4764917767) (lf 1482931) (lf 123710025179345) (lf 3227973)) (node (lf 1677910035) (lf 68723570810909) (lf 13429788193594314162220) (lf 3391859)) (node (lf 160532187676712) (lf 183623811153990) (lf 1693423836756508760) (lf 136349911810076)) (node (lf 96768768655502) (lf 66526426865689) (lf 3391755) (lf 133055537627226))) (node (node (lf 95118293082253) (lf 100617327796375) (lf 57731273482279) (lf 3342675)) (node (lf 1261056275853262856) (lf 139101174472861) (lf 1974385) (lf 3408255)) (node (lf 127005338443943) (lf 132506252353681) (lf 9298289549712696230074) (lf 126456051843126)) (node (lf 62126769446953) (lf 1558296054712647754) (lf 3178789) (lf 136355146301546))) (node (node (lf 385039) (lf 16711688345) (lf 66528037642313) (lf 3440993)) (node (lf 120409073885339) (lf 56630687899719) (lf 1085498367650955440) (lf 128652524994576)) (node (lf 1384585) (lf 6241853525) (lf 1139548160517701820) (lf 138550948364346)) (node (lf 106114751733905) (lf 68725718605909) (lf 3457327) (lf 106114751733905))) (node (node (lf 7674638256168252850312) (lf 1126003273486450842) (lf 1630362445917470762) (lf 3391851)) (node (lf 19193348118) (lf 6107521035) (lf 66528306159701) (lf 131951596797976)) (node (lf 7315267629) (lf 122060287959190) (lf 8657838145) (lf 1966192)) (node (lf 11289668611578937106450) (lf 123160135155868) (lf 3440955) (lf 11289668611578937106450)))) (node (node (node (lf 11275468937) (lf 1482901) (lf 123709890896033) (lf 3211591)) (node (lf 47832447000599) (lf 106115557187757) (lf 139104396091565) (lf 3252619)) (node (lf 12081004712) (lf 1712209) (lf 16712016089) (lf 119858445107246)) (node (lf 130853629116558) (lf 66526426767385) (lf 3227925) (lf 128657893703776))) (node (node (lf 1171471) (lf 16711606453) (lf 1612345848116068390) (lf 3539287)) (node (lf 1269787) (lf 9298023808193998979228) (lf 13577380161132188991568) (lf 3539327)) (node (lf 126455515512999) (lf 63227757764691) (lf 14020102025498824769596) (lf 136351656640566)) (node (lf 106114751783085) (lf 122610379350171) (lf 3309861) (lf 138554572243056))) (node (node (lf 26939175854093) (lf 1116998272785121432) (lf 13282196226605859799080) (lf 3539297)) (node (lf 1286173) (lf 12027736550504451858438) (lf 63228563054643) (lf 138548129792016)) (node (lf 58827831877675) (lf 7852433429) (lf 2056415) (lf 123158187999296)) (node (lf 8855234388183685070992) (lf 68725987057749) (lf 3211569) (lf 8855234388183685070992))) (node (node (lf 1812127763) (lf 35738222026805) (lf 137454927315179) (lf 3178861)) (node (lf 88521223381137) (lf 5436448843) (lf 13724936103172250435636) (lf 95667980976156)) (node (lf 15906250925) (lf 1777753) (lf 3227907) (lf 119861129461846)) (node (lf 133602945179827) (lf 15101321431) (lf 3178813) (lf 133602945179827)))) (node (node (node (lf 2885804043) (lf 30239992635415) (lf 1013431976714698912) (lf 3408207)) (node (lf 5838659591) (lf 139100906021045) (lf 138554573168812) (lf 3187075)) (node (lf 30239724199943) (lf 7583965257) (lf 16980599003) (lf 136351119769646)) (node (lf 62125695688749) (lf 136904298930329) (lf 3375389) (lf 138553498501216))) (node (node (lf 139279) (lf 12282306713) (lf 15571148966) (lf 3473755)) (node (lf 6107144219) (lf 175930450911280) (lf 132507191877809) (lf 100065222246416)) (node (lf 7046766631) (lf 63227757748243) (lf 139105067180221) (lf 117660227125306)) (node (lf 97318524493969) (lf 1126021967399051418) (lf 3309863) (lf 97318524493969))) (node (node (lf 10035389090457605750792) (lf 33539064422427) (lf 136905372803241) (lf 3408231)) (node (lf 121506840682637) (lf 5973352521) (lf 1666395090623021106) (lf 102264782405656)) (node (lf 10994520702001000833034) (lf 48934106488855) (lf 8658067569) (lf 133053792796736)) (node (lf 1466419) (lf 68725987057693) (lf 3326259) (lf 1466419))) (node (node (lf 5570256915) (lf 33539064504349) (lf 16779165931) (lf 3285391)) (node (lf 123705863938193) (lf 7315529805) (lf 139104933028021) (lf 1277980)) (node (lf 1062952877965025420) (lf 53332287348809) (lf 3326211) (lf 131955757547606)) (node (lf 133053122248883) (lf 53332555800657) (lf 3375425) (lf 133053122248883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6223dfc321061d 0x1ab42d147c1807a 0x3bc3e2c5ff0f87 0x1f2634e85cc8f8f) (w 0x111c3ce47cb8cc2 0x1ab42ff47cd8f2a 0x1e641ca86ee8f9f 0x162430347d18f6a)) (q (w 0x198434e85a68c0f 0xafc2c386048fa7 0x1a7434d47d58b56 0x1a12300c6010faf) (w 0x1d0a342c69b0d3a 0x1ab42e447d98196 0x1a6c34e864e8b93 0x142234dc4070c9f))) (q (q (w 0x32c3a247db888e 0x1f0c32547dd8f12 0x162c35585528fbf 0x1f86356864a8b17) (w 0x192c3f1c6ad0d55 0x101c3f3c5530fcb 0x17ae35685ea8fd3 0x1fae3d1832d0d99)) (q (w 0x10e4331c5850cc5 0x1fbe0a382308fdb 0x154c3f1c7e30d31 0x1fce0a484648fe3) (w 0x1aac3fac6ad0d01 0x16b62c485ac8fef 0x123430786970cf1 0x4840c3448d8592)))) (q (q (q (w 0x1fee2e486808ff3 0x154a3fec1a9057d 0x16ac2c387ff8d6a 0x173c34485a89003) (w 0x201613d870a9007 0x622403c0cb01e1 0x1a7c2ec480982b2 0x7c608781f10b5e)) (q (w 0x14d22ecc2190a09 0x202e2ae84f50502 0x20360d284510971 0x111c28786850971) (w 0x3c2342c55d0906 0x24c079480f9006 0x204e10781fc9023 0x1d5a40ac5eb0bfd))) (q (q (w 0x132240bc0f901f6 0x1a5c2cb48198922 0x13e427245918b22 0x206e24884748b2f) (w 0x20763b182990e9d 0x1cea40fc245022d 0x207640e82af054a 0x208635286a70c99)) (q (w 0x1814411c6550ca5 0x1a243114825880a 0x1892413c6b30c47 0x160c2f146258caa) (w 0x20a63ef84048b07 0x192c31cc6ad0c71 0x20b606787669057 0x17b2417c5870be5))))) (q (q (q (q (w 0x20ce2d288318d4e 0x1d52417c82f0c81 0x1cf241ac7870ade 0x1604309482d905a) (w 0x20e62dc82c9106f 0xb1a358c6b10aa5 0x20ee156854f02ee 0x64241ec24b103d)) (q (w 0x16142e7483f8266 0x210e0ef82649083 0x894422c5870bcd 0x1a7431848478b56) (w 0xd9c424c5a70c63 0x168e3fa85a29097 0x1aca3fac5830b4d 0x173e2a985cf0d12))) (q (q (w 0x16242e9484d8316 0x213e31886208ba7 0xab4428c1b7058d 0x2156099823090a7) (w 0x1cb439483810e6d 0x216635386a490af 0x20f22c3c5870b55 0x6dc08b485b852e)) (q (w 0x176a42fc72110bb 0x15ee2da81f30af6 0x1c8642f81bd0e41 0xb1a42fc60b0591) (w 0x16042dc4861855a 0x6f442e4581821e 0x217614b826c8b73 0x156a431c29b04dd)))) (q (q (q (w 0x1ab430e48658a3e 0xc4c356c64b0c3b 0x21a6353863a90cf 0xc4c435c6230b51) (w 0x15842ae879c90db 0x15942b5879c90df 0x1d5c2b3876090e3 0x15bc2b4879c90e7)) (q (w 0x116c220487390e6 0x159c39b4875825e 0x16e443048778e5a 0x1f242f14861822e) (w 0x1f260e582c68bc7 0x212c0794879855a 0x21f634e862090f7 0x110609984ab0881))) (q (q (w 0x1e2243fc133032d 0x1c42440c7a50676 0x1aaa441c27d04f6 0x1f3e2a982bd0f9e) (w 0x22163a2827b0e0d 0x1d7e3aa833b0ebd 0x3ca443c447086d 0x10943cb47d58faa)) (q (w 0x1c1405f87869113 0x1e542b387a69117 0x223e23184ca911b 0x224609681bd0329) (w 0x224e3a280bd0e0d 0x16ac35ac6550d69 0x225640080f28b57 0x21c43cc85670f69)))))) (q (q (q (q (q (w 0xa540fa826c912f 0x16162c286869133 0x1c143cf83d50f0d 0x11ee0bd847a8d0f) (w 0x226e142815904cd 0x2276088811504a9 0x1a4244fc1a7057d 0x228e2f788a18d3a)) (q (w 0x132a452c49d0995 0x4843c448a78902 0x1a9c2f048a98e56 0x143a456c68f1157) (w 0x85413748af8d32 0x17fc15d48b1841e 0xaec40a82649167 0x22de2f1818c916b))) (q (q (w 0x16bc45cc69f0ae1 0x56c45dc10f0006 0x13bc286415582aa 0x1a3e353868e917b) (w 0x632456c8ad0445 0x15c400148bf82b2 0x20c432f45718ae6 0x197e42c86828ae7)) (q (w 0x172a341c4ed09b9 0xaea2f6c5ed0d4e 0x230613785ff04ea 0x230e3a681590e3d) (w 0x17d2462c27504e1 0x48421c45898b12 0x231e2f586a28beb 0x11da464c3df0a65)))) (q (q (q (w 0xcc426648cb8902 0x233e08c8196919b 0x234627582750a99 0x234e1e284eb0a99) (w 0x17c4339c6890ce5 0x1a260b981928be3 0x153c2a4821b0a01 0x235e0f4826491ab)) (q (w 0x99a46cc15908e1 0x19ba2f8c4710be2 0x236e2f0866f8d4e 0x19c246ec4c50935) (w 0x136423686910d3a 0x237e2c482628d23 0x13223fdc7fb0311 0x1a7c31448e18902))) (q (q (w 0xa6c2a646298c16 0x1c6c0d386d091c7 0x892472c1810352 0x120c29c48e78232) (w 0x23ae24184ba91d3 0x1bf2476c69d0cc1 0x53423148ef850a 0x18ea0a6c4c9099a)) (q (w 0x44412b48ab9156 0x146410c850284af 0x23c61c4850c8a07 0x7660ed811103b1) (w 0x76e28c815108c1 0x12e2230c67308e1 0x854163442f885e 0xc45c860a91e7))))) (q (q (q (q (w 0x79c45d460b8592 0x86c28248b983c2 0x52c08b48f58a8e 0xa6c14c83f091ef) (w 0x23ee1cc837291f3 0x23f6163814b04a9 0x9ca47fc39906d5 0xa5c138490183f6)) (q (w 0x20e641c810e9207 0x1c02482c3e50771 0x101a483c7770182 0x19543454909865a) (w 0x242e1f2854c8d17 0x43a486c1510a31 0x129c23b457b8af6 0x244604a80ee921f))) (q (q (w 0x149c489c1fb09d1 0x245e35385a4922b 0x143248cc1330885 0x13b43f1c5530fc6) (w 0x24763f384029237 0xebc48fc8690d5d 0x22ac11149218aa6 0x22ae19d81e90762)) (q (w 0x248e17382ef0c15 0x2444492c83304cd 0x1fd40794927817a 0xaea495c2231253) (w 0x132a496c563051a 0x120c236492f83a2 0x24ce22c84ce9263 0x18ea49ac0cb01dd)))) (q (q (q (w 0xecc49a863b922e 0xcd430549178196 0x2fc1d94937867a 0x5dc24e493985da) (w 0x9b249dc4cf0992 0x101a10dc2130436 0x24fe078893d8fbe 0x3ba4a0c03f0646)) (q (w 0x1a6c2874943817a 0x152234dc447072a 0x6403849458a36 0x25264158402928f) (w 0x16ac078494b8762 0x253602785ab8aa6 0x12da329c68b0ca5 0x1392195c4490656))) (q (q (w 0x211431a444983be 0x21163fa82228d17 0x253e1b2884901e5 0x12da4a8c93d01dd) (w 0x212c07749538642 0x101a4aac0a11097 0x10ac2194957863a 0x1ad431a442b8cb6)) (q (w 0x25661b386b58aa6 0x24724adc6af0aa5 0xf2c48e495d87be 0x1a9435386ae92bf) (w 0x1abe29986a58aa6 0x14d2309c6130591 0x1f8420049618d46 0x195431a46ab8d56))))))) (q (q (q (q (q (q (w 0x1f8605089588c6b 0x9a44b1c5890d6d 0x18242f449658aa6 0x154c11186b70bd3) (w 0x9924b4c09712cf 0x17a4113496b850a 0x25be1bb836a92db 0x3ba3efc7df01e1)) (q (w 0x1fdc2a949718142 0x25ce22384328fef 0x25d622e81470879 0x7de27d81f709c5) (w 0x14ca307c60f0591 0x110a32fc4b70cbe 0x14623f9c43b0fe6 0x13e44a2497788b2))) (q (q (w 0x25e60658268928b 0xe8a4bdc0cb0765 0x25f61b58375014a 0x1412308c6110591) (w 0x25fe27084e90426 0x170616488370b81 0x115a41bc16f0919 0x4fe2198439027e)) (q (w 0xb22355c6ab0aa5 0x195432046298c52 0x258e4b185528c83 0x9924c0c0a10445) (w 0x21f4330496392c6 0x21f604683708cc3 0x1f962a987e50809 0x247c1d849838796)))) (q (q (q (w 0xb44187491f8aa6 0x1efe16887be930b 0x1322463c8c70a6d 0x209c2a9498788b2) (w 0x262605b8272904f 0x3c24c5c03f01e1 0x243a4c6c03f10da 0x15943ed490f8a46)) (q (w 0x263e2b784068fb7 0x2032485c51f1215 0x15ac484480d8aca 0x1a6e2b3869a9213) (w 0xa2bec57d0005 0x15d4001457f8afe 0x15de2bb80028aeb 0x9a001c5790005))) (q (q (w 0x165404040278b1e 0x15e62d7810e8103 0x43a2c7c5b1021d 0x16d408745958b66) (w 0x43e2db810e8b5f 0x154a164c60d0591 0x1acc2a945b18d6e 0x9e35380268aa7)) (q (w 0x166a040c69d0101 0x19542d0459b8caa 0x164e30485928b43 0x18522d9c69f0cb1) (w 0x1a7c2dd45b58d3e 0x16ee34f85c28b6f 0x163a2bac6a10ae9 0x1a84164458f8d42))))) (q (q (q (q (w 0x15de34b85768593 0x183a2cac6970b29 0x19fc00145c38d2e 0x16be33f85ae8007) (w 0x18b2304c6490c31 0x19242be460d8c92 0x183e32486108afb 0x15fa2efc5fd0bbd)) (q (w 0x15844af457f8bfa 0x18462b089828bfb 0xed41b480eb0629 0x154c43486310c46) (w 0x261230ac95b0d62 0x3044b5461985da 0x192613d82ba8c5b 0x1956225844d1071))) (q (q (w 0x12ea32cc58b0bfd 0x18ec078467f8fee 0x1a762be85dc8d2f 0x25c234fc84f0629) (w 0x21ac07846a1817e 0x156a359c3150d4f 0x19cc2a946b78946 0x27c04d857e92bf)) (q (w 0xa2c2c0496b81e6 0xb4c165860a9307 0x264615582c6930b 0x24e24c9c86912b5) (w 0x1414272499587aa 0x266632c82be932f 0x24da4cdc57f0c5d 0xd9c02580450596)))) (q (q (q (w 0xc424cec0f306ca 0x2fc48846a78d4e 0x268614d854e933f 0xdba33fc4830cfd) (w 0x2dc1de49a3814a 0x1ffc2c380ee934b 0x66413a82c6934f 0x136445086209353)) (q (w 0x26b61a089229357 0x10cc1d786410cc9 0xaea4d7c2ed05a2 0x11a429949b18cb2) (w 0x11a642c83af09b2 0x14dc31684d50761 0x26ce26a85368c5b 0x3b24dac095134d))) (q (q (w 0x2341b949b79092 0xb4c16589229373 0x26f6307866a9377 0x19ea4dfc57f0cd9) (w 0x19ee0b8848b0c1e 0x27062c7866908a5 0xd8c23686730c65 0xcec17682d1084a)) (q (w 0x122424388389387 0x72c14b82c68913 0x1fde3fb84b6938b 0x18b61ea80c10c59) (w 0x271e05f83d50761 0x3a231ec8a10c79 0x111426449c98112 0x273630b82d69397)))))) (q (q (q (q (q (w 0x273e236816b091d 0x24824e8c6290689 0xc84355492185da 0x274e212846c8d57) (w 0x14ca33ec5810cf9 0x19e424549d58906 0x275e025857e8cf3 0xc524ecc1d5058d)) (q (w 0x276e1698367000e 0xc3a4eec4fd09c5 0x15fa4efc2fd05f2 0xc4c1878021000e) (w 0xd9c03d834693c3 0x18a631489e386c6 0x170e2e1864507c5 0xbd2322c65b084d))) (q (q (w 0x2796189830f0042 0x20da40cc4a11031 0xbe423648378606 0x13b44ea49e78606) (w 0x27a6253847e93ab 0x9c24f5c4eb09c5 0x272c21949ed8536 0x27be41480ee9397)) (q (w 0x1f3a4f8c1f909c5 0x148c4f449f384fa 0x27d6168836293d3 0x12da4fbc0951129) (w 0x1f8a4fcc31b090e 0x234415d49fb89d6 0x21ac18849fd8fc6 0x229e0cc88a693ff)))) (q (q (q (w 0x13322e2c5c502c1 0x147c1de4a0183aa 0x8c410782009407 0x2816253855a8403) (w 0x281e19f809b06d1 0x3ca504c4a10ab5 0xaea02fc05f0156 0x9f415e40ab84fa)) (q (w 0xd7c04d89e09417 0x283e157854e941b 0x284624a82a30a9d 0x284e27f829f0a99) (w 0x186a50ac1ff04d9 0x2794022804b0afe 0x27961688a070626 0x285e35888a109b1))) (q (q (w 0x9ba50cc03f0fa9 0x153a14ec29d03ea 0x52c2654a1b8566 0x12442508a1d88be) (w 0x26b619c89ac943f 0x133a510c52b0ab5 0xcec4fa4a23862e 0x153235ac6b5144b)) (q (w 0x24c0774a2782f6 0x27c627d89f09453 0x175a316c2850c59 0x13da0d9c1b30b1e) (w 0x136626c84df0412 0x25aa2ebc4950a95 0x14da515c0f10176 0x193c2014a2d89da))))) (q (q (q (q (w 0x185e16486168c9f 0x28be0d681af0b01 0x28c6226811d0869 0x3ca519c0b701e1) (w 0x28449a4a358142 0x28e610881fc946f 0x72c266817b058d 0x176e2ed81ee9477)) (q (w 0x156451ec4590875 0x17162bb85c4947f 0x194e25b8653080d 0x11ca520c381080d) (w 0xcec1b24a4382ba 0x291e19d8362948b 0x253e04a833b129d 0x184a417c82f04cd))) (q (q (w 0x22aa2efc1ef0bbe 0x24aa455c0970182 0x13f42a54a498126 0x1a5e34b89949497) (w 0x152a526c58904cd 0x149c1364a4f8432 0x294e06083b094a3 0x5fa52ac3210809)) (q (w 0xa9437c40318062 0x295e1e583cd0e72 0x20961e588251415 0x1222505c2850a71) (w 0x7c2244c44f08a2 0x31c2bf4a5980fa 0xa2415d4a5b8186 0x66c0d0857894bb)))) (q (q (q (w 0x314064857c94bf 0x298e29386b694c3 0x43a532c2770575 0x642533c19b0342) (w 0x32c4a04a69838a 0x29ae0dd81929283 0x21ea536c2110a99 0x1a7c512487b812a)) (q (w 0x7244c8469f85a2 0x29be2b787fe9323 0x29c60388153128d 0x1332539c1490271) (w 0x30444d4a7582e6 0x29e617683b294ef 0x272a53dc0bf01e1 0x46422149cb8cc6))) (q (q (w 0x4440dd888e94fb 0x2a062e9818894ff 0x1fea541c6810979 0xada3fdc8eb02b2) (w 0x156a15bc1730422 0x84c0fe4a858a52 0x13a20fec4e909c2 0x52409a4a878426)) (q (w 0x1e5a544c43b0886 0x9ec15e4a8b82b2 0x2a2e5458742951b 0x7f22f6c5ed04c5) (w 0x51c09b4a8f8a4a 0x146c2ad41378402 0x2a4e28e855a9523 0x137254ac1ab0d81)))))))) (q (q (q (q (q (q (q (w 0x1a3c26e4a9783d2 0x2a6e2e981869533 0x11fa54ec1e90441 0x17b40c64a9f8942) (w 0x152c0bb849a8bdb 0x2a8e09087949543 0x2a960f0828104c5 0x2a9e2ba85bd0255)) (q (w 0xa6014802b1175 0x9b2015c42509b5 0x13e42704aa98a42 0x15ac19086529557) (w 0x2ab602788948ca7 0xd92551caa30e59 0x2f43854aaf8142 0x2844954ab18e92))) (q (q (w 0x2ad619083109567 0x16c24a9c56b12a5 0x15f42e348df91be 0x268255cc15f156f) (w 0x14b413949a18a42 0x2af611d87269577 0x7fa55fc52b08fd 0x9ae138826b0a4e)) (q (w 0x138a560c5010a95 0x12940c845d98bb2 0x193e327850c9587 0x642562c21504d9) (w 0x2b02563c14b028e 0x2b0615184950a3a 0x29fa564c2a31429 0x11da53fc497094a)))) (q (q (q (w 0x1a241384acb892a 0x2b12567c117159b 0xf343884ac5841e 0x12a455f4ad18796) (w 0x2b4e249888e957f 0x1b6256ac321080d 0x1b9a56bc70f072a 0x1bea56cc791072a)) (q (w 0x4e256dc743079a 0x19742144add828e 0xbb41874adf8b02 0x2b8e176831095c3) (w 0x45a572c323080d 0xf2c4a54ae7852e 0x1c0c1ef879295d3 0x13b43694aeb95a2))) (q (q (w 0x13b43c74aed8dae 0x2bc627c854a95df 0x1a2579c4250e5d 0xb9c49b4af5806a) (w 0xa5408b4af785de 0x2bee23f876c95f3 0x2bea57ec4a9032d 0x45a57dc5590aae)) (q (w 0x2bac3434aff958e 0x2c0624d854a8d0f 0xf14581c3770839 0x2c1e053836e960b) (w 0x2c262ac81770321 0x132a585c4470971 0xc42586c4590946 0x2c3e17687ff0c4a))))) (q (q (q (q (w 0x133426884a308c5 0x13fc14f854a9623 0x8542a84b138a42 0x14b41de4b1589fe) (w 0x120c3fb43bd819e 0xac42a647f78abe 0x145c0a88464962f 0x2c6e0ac846e9633)) (q (w 0x1ef258ec45d0879 0x21be437879f0ace 0x154a2cbc51b0b2d 0x1b7a3f6c4250fda) (w 0x1dca58fc74d0712 0xe2436e4b218712 0xe243744b238e6e 0xe0c3ce4b258702))) (q (q (w 0x1b92593cb250de6 0x1e0c594c779072a 0xbb43d84b27964e 0x2cb61ba87649657) (w 0xeea597c2d1086d 0x5ec08b4b31878a 0x2cd618b841a9667 0x223a549c4a91525)) (q (w 0x4440bd81910266 0xce01980e8966f 0x2bc259cc45f1149 0x7d408b4af18a36) (w 0x2cee255855a83eb 0x1cca3f8c7f10fb5 0xc8449f4b3d8642 0x23760bb88dc967f)))) (q (q (q (w 0x261a509c5211425 0x2c9459449878946 0x284628e8a10964b 0x23aa43ac4a310e9) (w 0x149c4f848eb8abe 0x2aae28d8aaa93e3 0x23a2516c55d1459 0x157452e4b298abe)) (q (w 0x29562b58a549683 0xaea560c1151581 0x128c51e4b438ade 0x2b4e0888ad2968b) (w 0x1fc259cc1111671 0x157448d47f18aca 0x197e2af865e9237 0x2972355c56b0d55))) (q (q (w 0x14844f64a5d8ac6 0xcae2b5832a93db 0x27524fcc55f13f1 0x128456949d58aca) (w 0x20962b7882495a7 0x1fea4f9c56313e5 0x9ec3e747fb8abe 0x2d26255887e968f)) (q (w 0x6425a5c4250869 0x8cc08b4b4d825a 0x2d4619186d6969f 0x2d3a5a9c3230d75) (w 0x4b408b4b558472 0x4640ca4b578322 0xbb434f4b59806e 0x2d7616887a896b7)))))) (q (q (q (q (q (w 0x2cda5afc4eb09cd 0x4b44474b37894a 0x12940c884a50266 0x193442c8b2896c3) (w 0x2d96156811696c7 0x10f25b3c22f09d1 0xbc0bf4b6988ca 0x1ea422387bc96d7)) (q (w 0xa9c155811696db 0x2dc61d0842096df 0xc843b74b738666 0x2dde292855a96eb) (w 0x2462093c5bd024d 0xa145164b798956 0x2df624f847696f7 0x2dfe3d284470f71))) (q (q (w 0x2e063d084470f5d 0x1e6c3c38a450ef1 0x2e1617683b49707 0x1e125c3c4470ed5) (w 0x2e2e3c08b8989da 0x2e363b884ed0ee9 0x27725c7c2ed08e5 0xc5c30c4b918a36)) (q (w 0x2e5621d81389727 0x14840a88ac5022d 0x2e660288194972f 0x27fa5cdc49d111d) (w 0x64a076c0ed05da 0xa5c57c49ff80a2 0x2e7e2508474973b 0x13925d0c1fb0bb1)))) (q (q (q (w 0x125c2a74ba383f6 0x2e9e1fa83b8974b 0x265a5d4c3c50771 0x149c5d04bab9132) (w 0x1dca5d6c23d1743 0x13b43d94b8d971a 0xf543c84baf8f6e 0x16bc2fc4bb18e1e)) (q (w 0x17e604a8a448b5f 0x11fa591cb230e51 0x111c2854bb38952 0x2ede0698270976b) (w 0x2e605d80b90afd 0x29525dcc08d06e9 0x2442bf4b6396c6 0x2ef619684049777))) (q (q (w 0x2efe25281c70325 0x65a5e0c1fb14a1 0x14842a54bc380a2 0x2b025e3c501178b) (w 0xdd2560c2971782 0xe245224bc9845a 0x65c0dc80509797 0x2f3e24d8bc6979b)) (q (w 0x2f1a5e8c47f0935 0x26ba5e9cbcf02ee 0x4c422149af8676 0x15743528a2c8263) (w 0x27ae4f5853697ab 0x28b25ebc58b0d46 0x156a410c4031042 0x155451e4a2d87f2))))) (q (q (q (q (w 0x2f6e0f4822297b3 0x2f763ff86250629 0x201a5efc5230ab5 0x2f8e01f8be19002) (w 0x45a5f2c23d132d 0x2f43814be7892e 0x2fae078880717d3 0x206a5f6c425135d)) (q (w 0xaa45b24bef8a3a 0x1d045ad873e97e3 0x2d6e3a3874b0e8a 0x1e1a2f8c1590be1) (w 0x32c5f44bf385da 0x9341238be697d3 0x9341238b6497eb 0x10944d7876497ef))) (q (q (w 0x1dc41b5876b0ece 0x155c28e83c50eda 0x145c2a5890b0aa2 0x2bc4222851308b2) (w 0x155420984c8935f 0x2fe628c854b0aa2 0x14ec26582c50839 0x156a5fdc5570aaa)) (q (w 0x10825fec4c90816 0x12fe2ac82c5097e 0x12fc163841709a1 0x14545fd854f17fa) (w 0x2f9c5fb89af17f2 0x88225fc24d048e 0x236e0908b1b11b6 0x236a48bc2ed122d)))) (q (q (q (w 0x10ea46dc1e9084a 0xa6c55449af8946 0xbec1a689bc9553 0x136c16e814308ae) (w 0x10d421c847309be 0x10940ac88db030e 0x179433986631082 0x7a411085e10d1e)) (q (w 0x12845f742fb8242 0x1786126811688af 0xa6c5e249bd848e 0x2fde08c819097df) (w 0x1b92031c06302fd 0xcc25fcc0a10126 0x144c26882c700c6 0xab40e584bf0a96))) (q (q (w 0x5fa031cbf5137a 0x56439840df81be 0xfba5fdc7230663 0x18c28f82c701be) (w 0x26f415681cb097e 0x144c265406397ea 0x18c2a785510aaa 0x2fd44de81cb055a)) (q (w 0x154410c850080c7 0x1f9206fc51b00c6 0x21dc4af44bf8ace 0x257e21288db1636) (w 0x2fd62b383951239 0x1cf43b8895f0ed5 0x257e38989af0eda 0x8ec3718bf50ed1))))))) (q (q (q (q (q (q (w 0x1d9a4afc77312be 0x26be37f8769079a 0x1d043c488db0e55 0x257a46dc78b0f1e) (w 0x85c08b4bf5935e 0x237420f8bf50066 0x52c16281d5038a 0x159c3f440338902)) (q (w 0x1b8c3b4839517eb 0x257c3b989af01f2 0x2b1c5ca819092bf 0x12042aa895f16aa) (w 0x2e5605f86fa92bf 0x210411283310319 0x2fac2d385a90b06 0x1c8c49482248663))) (q (q (w 0x25439f43318662 0x25439449298dbe 0xdbc394cbf90dba 0xcc61988bf9811a) (w 0x2ff609080930dd5 0x1e925ffcae30e61 0x484495874503d2 0x3cc2d4862317fe)) (q (w 0x13c46d833117f2 0x10ec56e81910e26 0x10645aa83170902 0xc5c4af81070202) (w 0x125c01984cf058e 0x15542ab806301be 0x146c28f85210a3a 0xb0429f84ca8067)))) (q (q (q (w 0x159c20040df8aaa 0x24bc5a74331872a 0xcc29e84cb0396 0x2a72200c55501be) (w 0x1b74375853f8242 0x208c19886df0de2 0x159c2d887ff0bd2 0x2a72198c7130ee6)) (q (w 0x56409081870bc6 0x1cb43a187970f2a 0x22ac39e45e38f36 0xdac3b387710eca) (w 0xfac39386e30dfe 0x147c29085570826 0x1c6246dc3c50a36 0x91419888db0bc6))) (q (q (w 0xc5c200843b022e 0x13240cc81c50396 0xf1429e892f0996 0x155403180df0066) (w 0xce28d851d0a42 0x253a06fc1590e79 0x2a6c2d843318712 0x178e01e88088803)) (q (w 0xdd238cc03d100d 0x157c2a948db87f2 0x257e0278314925f 0x2841124a9b85a2) (w 0x2fe605e8a2895bb 0x2e42224c4eb0891 0x13c0784b9183f2 0x2e0e31a8b8297ff))))) (q (q (q (q (w 0x69e0d3803d0fa9 0x1f561fc80a10ef1 0x1e8254bc33b152d 0xc4c18882d105da) (w 0x300e2418b1a9803 0x424602c1c3058d 0x30261148190980f 0x7241634c0b84da)) (q (w 0x303e1688312981b 0x280212bc11504ad 0xeca608c4a10922 0x4cc584482f905e) (w 0x304e01e80f09613 0x260a60ac3d70c1d 0xf5c30949838512 0xe444ab4c1787b6))) (q (q (w 0x30561ed8c1492af 0x2b7a60cc65b0851 0x4aa60dc4ed09ea 0x260c381890012) (w 0x180c2c2832111d5 0x180e0068128830f 0x183a60ec131022d 0x61c15e4c1f8716)) (q (w 0x1236181848c830f 0x1c02610c67308dd 0x31c2b84c2387be 0x2c760978b1c984b) (w 0x1c022cac5950cf1 0x30844974679817a 0xcbc2664c278906 0x293652685b09853)))) (q (q (q (w 0x30ae0e081bb022d 0x1f92616c0b70785 0x21644f54c2f8646 0x30c601b819293d7) (w 0xdc0ca4c3381e2 0x30de2c2892e986b 0xcb461cc3df0fc9 0x15c261dc55f0ef2)) (q (w 0xb7c3054c3d813a 0x6c1ab8073000e 0x100c20285370602 0x37406d80f101de) (w 0x16842c388230d46 0xf7c13285f30bd6 0x1ce2b08285017a 0x24e2180c20f022d))) (q (q (w 0x16864c583578c76 0x13da2f5c3cd14a5 0x16dc2bc44f7869a 0x30fe59387e28be7) (w 0x310628d84f90a99 0x2372621c251022d 0x107c2a685510a3a 0x311e2558190988b)) (q (w 0x262a624c5651769 0x2f44c54c4b9002 0x195c2d6898a989b 0x2740794c4f880a) (w 0x29c653884d098a3 0x314e0c680eb044d 0x15e4612c0c31849 0xa0c08f811b18ab)))))) (q (q (q (q (q (w 0x25941318aa518a6 0x16c42c485e90ba6 0x2a9604c8c3c8507 0x14da61ec247022d) (w 0x56446f4c578796 0x136c27b84de91bf 0x109c27884da89ef 0x15f262cc65b021e)) (q (w 0x115262dc0490086 0x5c425d84b905c2 0x12842664c5d82da 0x1072630c49118bf) (w 0x147c1dc4c638a2a 0x319e401818898cb 0x26c24f5c3cb13d5 0x31ae13e8c698ade))) (q (q (w 0x210e065884313d5 0x61a4f5c2ed12f5 0x61e2b7827d0352 0x31b610c82150a95) (w 0x123a637c42509bd 0x19bc239467d8cfa 0x31ce2128c7192b6 0x236263ac04f100d)) (q (w 0x13b438848d985da 0x1a740f94c778e1a 0x1ef41e5879083e7 0x31e601f8a348d3b) (w 0x2acc3e181df1181 0x64c38948c1946a 0x31f619187e898f7 0x101263fc3810ee5)))) (q (q (q (w 0x155c1394c818646 0x15dc2ce80cc9907 0x3cc401818c819b 0x16762be8a668aef) (w 0x9c2401c55712fd 0xc744334c8582f6 0x3c2433c2cb12ae 0x161c5374c878f8a)) (q (w 0x322e0ca87129913 0x66401b81190306 0x7ce03e81f28307 0x16c2646c2a104e1) (w 0x155c2744a819502 0x32462ab826c991f 0x2116050884512e1 0x81c148c5af0521))) (q (q (w 0x17d616885f48b5f 0x2312649c1df09d1 0x2b3438948c58aae 0x325e0278712992b) (w 0x3266022804b0199 0x2c360bd81731619 0x30c264dc55708fd 0x2845564c9d8332)) (q (w 0x100c1c086d4993f 0x2d4c5204c819902 0x2d445204ca18e1e 0x320465083df0f7a) (w 0x320601f88949483 0x328619183210da1 0x240a651c45d022d 0xd7c1894ca58aae))))) (q (q (q (q (w 0x1ffc3f488950c4a 0x226644c8116994f 0x32a609681bd0321 0x29ec19d8a990b49) (w 0x32b62af87989957 0x110a657c1b90325 0xd643944cb1826a 0x32d602780f29967)) (q (w 0x6a43e74cb7812a 0x32ee1a585c29973 0xec265ec0b90c25 0x213265fc64106ba) (w 0x15d42cc484d8242 0x124436740a38146 0x8d408b45998da2 0xa8c1364cc1847e))) (q (q (w 0x269a662c5571987 0x32fe48e87ff197e 0x1fb2663c11503fd 0x1c9a664c12105a2) (w 0x155c23b4c9f993e 0x327c3894ccb8ab2 0x155c1518270993f 0x1da42b78750999b)) (q (w 0x155c1518ba4999f 0x1f8c469891c974b 0x2dc42248d38aae 0x11145114cd183be) (w 0x334e2ab84e09447 0x8d4666cccd022d 0x2345564cd5847e 0x3366151811699af)))) (q (q (q (w 0x1b2264dc5591935 0x323266dc6d70796 0x155c6424c8d8aae 0x33761fc8764990b) (w 0x1eda44fc659113d 0x1e3266fc70b051a 0x19da670c70b017e 0xc8c3084ce38ae2)) (q (w 0x3c41e6835699cb 0x33843c687ab009e 0xfbc5d24ce78e16 0x33ae1ab8a7a99d3) (w 0xf661ee83d90c25 0x33b6046837706e1 0xdc2677c38b10bd 0x33c61ce80a5814a))) (q (q (w 0x269a65fc0cb197d 0x32240784cf38196 0x22ce3e188b299eb 0x258a0b1cab702c5) (w 0xb644f14ab783be 0x33de1c087e293c7 0x33e60788c2514bd 0x3224078825f1501)) (q (w 0x15642ab881a9503 0x97e12f81889037 0x307a644c2430e45 0x255c4bd840305ce) (w 0xf241e3860e983f 0x244a60fc957183e 0x28439549138aae 0x3143054cfb8eee))))))))) (q (q (q (q (q (q (q (q (w 0x14dc17f867a99fb 0x331c08b467b8a66 0x7e46484cc79922 0x21a417b83b299ff) (w 0x34061e4895b0fca 0x39214ec5570539 0x299c15f402f805e 0xaec3fe8cde9a07)) (q (w 0x33c646811699bf 0x155c46087269a0b 0x1c4c3b2804f0ade 0x3412460c3fb019e) (w 0x305a14ec0cf053a 0x8fc14e4d059306 0x33d214ec3fb1182 0x1c9a460c04f016e))) (q (q (w 0x15bc64f4cf58142 0x341e0ff8c90993f 0x3362684c49108f9 0x327c3b24cd9853e) (w 0x342e1098116993f 0x327a1e0c3f30781 0x23043894d0d8486 0xfec14e83c11183)) (q (w 0x327c4608cd50aae 0xf060658722853b 0x38a017c2b3005d 0x16aa043c0870562) (w 0x342c2a640e3817a 0x327e46187ae9183 0x170a540c56f1501 0x24743f1831906a6)))) (q (q (q (w 0x9f44338381194e 0x13c1d2856f04f6 0xfec39e877318d2 0x1c4c14e87651a1a) (w 0x26c405b88c4853b 0x15bc537858701e2 0xc42433c713009e 0x11ea462c7e50756)) (q (w 0x1d9a653c5590aae 0x12443b64cd587f2 0x133464281f49a17 0x161c04e8cf89a1b) (w 0x15bc5378aad1502 0x1d043898277009e 0x1cac2b789b107f2 0x1e441ce80a507f2))) (q (q (w 0x122c2994a8187f2 0x206c3a7448b8516 0xd2449087470916 0x19dc1e3891d06a2) (w 0xc74552874910be 0x1c8c06483210632 0x1a8c63a80f1118a 0x162c55685870c4a)) (q (w 0xd46027856f14de 0x2a02245c27b0d75 0x1c4c14e886706a2 0x33c43b9435198d2) (w 0x340a1a8c29d06a2 0x21a42ff864b183e 0x31d413b85a50f86 0xd4466a856f0e7a))))) (q (q (q (q (w 0xd46389829d10ce 0xd4439e88b318e9 0x219c2b7871319aa 0x6a44cc429d853a) (w 0x12f2299c56906a3 0x22dc11344898912 0x219e2b68cb89037 0x258a45bc5590fe5)) (q (w 0x2fcc3cb48c583d2 0xa7614e876894df 0xec2540c5590885 0x2cba4d6c3b3135a) (w 0x124c23c4c1f8242 0x32e60ac8b8e88f3 0x33e6570835b1241 0x340e0f4833b09bd))) (q (q (w 0x343e3d883cb0f15 0x1bf2688c5591511 0xa743a8481d903a 0xcde19b860a853b) (w 0xbc4174831d0246 0x303c50387ed06c6 0x188c16883811536 0xba635886310aa6)) (q (w 0x24e24bcc15912f1 0x5ec2654d13879a 0x32417983b49a2b 0x345e0f4897885e7) (w 0x1eb40278121117d 0x34663a587350f4a 0x346e3a38d130df5 0x1e8268ec1211695)))) (q (q (q (w 0x14fc3d04d1f944a 0x11ca690c7470e62 0x3c22682ed02aa 0x10d40f581e30e9a) (w 0x1fb41108a9d044a 0x1ac447685830242 0x348e212895b0cde 0x10946918cb90e45)) (q (w 0x1cba65cc95b0cde 0x348465c87451a2e 0x20c435885831a32 0x32e62d885d312b6) (w 0x1d0466ec0a119b9 0x345e0908a9d044a 0x13c1fc82e90ec9 0xba668b872b0e6e))) (q (q (w 0x1cbc3c48cdd17b5 0x346469082e90e8a 0x16c42c185d31972 0xa6c66342e98d62) (w 0x1d0c2c1853e9973 0x1ac4396879b0f2a 0xbec3a642e985d2 0x1da2663c7af0f72)) (q (w 0x21c44468cc70ace 0x91465c82e910ee 0x1c4c14e824f0496 0x11cc1d684de90e3) (w 0x22840ac81e912ca 0x32e64ad866f0d62 0x1c42663c04f0319 0x15fc30984851a26)))))) (q (q (q (q (q (w 0x11b403f833902b6 0xbb449083b308e6 0x256c337886905aa 0x21320adcad1084a) (w 0x13c464877f114e 0x1c045c58785088e 0x229e22285590f06 0xa3c0c681eb02a9)) (q (w 0x13b429b804f09b6 0x1e4c3818aeb089a 0xb5445383f90f22 0x22842c586a31992) (w 0x10942d885d30d62 0x341a453c1210fda 0xb740ad48c98532 0x23b409084350fda))) (q (q (w 0x232445384250d62 0x1ac44768121086a 0x914174876d084a 0xa743898871049e) (w 0x1e8a0adc29d157a 0x2ad4357831711c2 0x13c17683cb161e 0x11143bd83f90f12)) (q (w 0x13b448d850b0702 0x1db40ad87a70f52 0x162c2a986990c46 0x1c4c12788710ab2) (w 0x2843c0415b853a 0x2dc53c878f07f2 0x232438683df1906 0x21a4110822503be)))) (q (q (q (w 0x484358895b0b06 0x1cd43d287ad0f76 0x93c12282e902b6 0x56e4388713053a) (w 0x1c1414c82451a0d 0x1e1c65c89950e86 0x1de44ad83f910d2 0x1e543cf8cc9084a)) (q (w 0x56c3cb872d0f36 0x56e4388713053a 0x21c40ad824f10dd 0x3c20adcd11053a) (w 0x18c3d742dd817a 0x1dd2174c7b10f56 0x72c08b48718ac2 0x23262ab81fc914f))) (q (q (w 0x13c16e48e182b6 0x1d040278bea957b 0x1eac5da87ae961f 0x159c3b94bb58f42) (w 0x3326232843a9973 0x20a61e6882914f5 0x8840908a790f11 0x337453c872a99bb)) (q (w 0x1a642c18869176a 0x33242c586b112b6 0x2dc1db81df09d6 0x240c1e28aa917de) (w 0x20f44e2883b02ee 0x155c163824f0496 0x2ed614d87130ab2 0x332667f81d1114d))))) (q (q (q (q (w 0x332441e84971199 0x321266ec29b0ab2 0x16b41e289a11466 0x328402785b10fca) (w 0x15341db8c8499ff 0xede14d855717de 0x40c66e8cff1079 0x23840ad8713176a)) (q (w 0x40c1634bb5853a 0x2fbe14d8cc919ba 0x2ed45f7824f112d 0x23860ad829d11c2) (w 0x1ef43878a770f21 0x226a53bc74d0f5e 0x1ef4387889b817a 0x29ec5874bb58e9a))) (q (q (w 0x3326127829c97df 0x33762b585610f6d 0x2384664880302b5 0x1d240ac87aa82b7) (w 0x3326403874e91c3 0x1da242dc85b058d 0x2f4407415b82b6 0x17b60ac85ec99ff)) (q (w 0x56a54aca950e91 0x56e64d829d0476 0xa762ac855716f9 0x2fac5f7cbef0df5) (w 0x1b0405e86ba9a23 0x1cfa68bcab10356 0xa5c60646798cf2 0x155c5d288c09a33)))) (q (q (q (w 0x1b9c63a86de9183 0x348e2ac843a9a43 0x24f2692c0950de5 0x2ffa49eccb70642) (w 0x2545564bff8cf2 0x34a627584e09a4f 0x13c44a88d31a49 0x2c9c1fe818102b6)) (q (w 0x2fc41fe818102b6 0xeda469c23d0472 0xede08b878313f6 0xc842a784970efd) (w 0x192c2018407078a 0xedc33c80f10f86 0x2fc44698117009e 0x8cc11e8239164e))) (q (q (w 0x6040ad855707f6 0x2cfc67343b787fa 0x2b62469c3f9009e 0x1f4402783211052) (w 0x2dc67488d315ae 0x56c66681171582 0xff41db83f90302 0x100a469c2390466)) (q (w 0x34443e1864b135e 0x26be1fe83f9009e 0xe543768c110d71 0xc5c19187d10ee6) (w 0xf34689882914aa 0x1f0c434864b15b2 0x2b5c0278d110b4a 0x6040ad88d3135e))))))) (q (q (q (q (q (q (w 0x8f41db83f907fa 0x1b8c49e876e876f 0x6040ad8b270eca 0xfa42a78be707fa) (w 0xabc2ab83fd07f6 0x20ec07e8ca09053 0xf1464881f51182 0x1f0c3258403080e)) (q (w 0x2dc2ab804f01e2 0xdc2460c2af199a 0x23041bb8c910456 0x230611c8233055e) (w 0x1d9a469c0fd1819 0x101c32b85ad18ea 0xfe439e876f0642 0x72c46649af9052))) (q (q (w 0xabc2ac88d3092e 0x23361fe89af022e 0x31d44d7c3950e99 0x1dca4fdcad91a42) (w 0x2334560c6e3072a 0x8f411c88291182 0xff40c0815b0466 0xe5435c43b7876e)) (q (w 0x100c20283230daa 0x16b42c9805e9053 0xede1db875080bf 0x2aa2460cca1080d) (w 0x32843f448cd83ea 0x16b463a873c967f 0x234c08b4c118cae 0x101c201832319b6)))) (q (q (q (w 0x30466088ccd874a 0x339e37a83950f79 0x2b02674c3950dc5 0x56c6088ac1847a) (w 0x304611983fd0302 0x344e32b85ad18e9 0xe94689804f17dd 0x100c5f7c6570b5a)) (q (w 0x344e1d283fd0d0e 0x14e435485ad13f5 0x1aa656b83a5050a 0x1f424d7c9af0dbd) (w 0x295424083171402 0x2fbc3548829080a 0x6040ad89af0ab2 0x6040ad8ce707fa))) (q (q (w 0x344c1d283fd0d0e 0x26be11e8c110d53 0xfe408b88d30d8d 0x27ee63e88d38ece) (w 0x1b8a500ccb70de9 0x8cc4d789fb1a4e 0x27ee1fe818102b6 0xff459383f915b1)) (q (w 0x2c3c1fc8bfe97df 0xfe46118784961f 0x2c3a5ffc3fd0d0e 0x2ffc20186570b5a) (w 0x304665b86d8961f 0x6040ad8a0107be 0xf7c3874c2387fa 0x308e4008c2298fb))))) (q (q (q (q (w 0x2c3c3f38d138806 0x56c4d78bef13f6 0x26be11e83fd0302 0x101c20183cb16a1) (w 0x2d4601e80f293f7 0xc8c36483f90d8d 0x1edc1ef870a9a43 0x26be11c89ae9a4b)) (q (w 0x34ae41483cb19cd 0x9bc45385591a19 0xd6452083fb019e 0x155c1fe88c11a42) (w 0x101c18b823d0466 0x24f40ea876e9183 0x3f437188d3058e 0x1541fe818102b6))) (q (q (w 0x234e63e87bc80ab 0x230402a8c2317fd 0x6040ad8bef0806 0x8f411989af07fa) (w 0x230669589fa80ab 0x2b042018ccd15a1 0xff40c0815b00aa 0x2545a840558466)) (q (w 0x244401e86b8927b 0x304c36349af81e2 0x8e43f3805493f7 0x2fbc6898b0e80ab) (w 0xff40c0815b0fce 0x2b9c08b82ab0d52 0x8e402a8233047a 0x1aa6500878480ab)))) (q (q (q (w 0x1f9e388804f14f5 0x100c20283210fa1 0x2c9c48e47d187fa 0x2b0602086c89403) (w 0x1e143c18b8b0a6d 0xedc02a875095a3 0x38604480e080ab 0x2541dbc9a5134d)) (q (w 0x26961c1891d078a 0x2882573c29b1781 0x14944bf4a21894e 0x149411e897e961f) (w 0x304e19087e896a3 0x2dc1e287df0809 0x28223efc3c30772 0x2b645724a098a46))) (q (q (w 0x20a641488c119b6 0x1e4a460ccc90f25 0x264256cc74f0196 0x8cc5f2499181fa) (w 0x308e29384e897cb 0x1eba63ec991022d 0xf444a4bb5976a 0x110a666c6c71993)) (q (w 0x1545964d0d8946 0x335e66b8d270572 0x1dfc3bd8b8b0fe1 0x1eca689c783164e) (w 0x62a690c7b71236 0xf7c5b64d2b809e 0x1f5c3f1850f18ee 0x5643d84d2d8d62)))))) (q (q (q (q (q (w 0x34b46904d2f8e9e 0xdca696c40311a6 0x17f43c84d3186ee 0x34d669087b49a67) (w 0x1fac3688aed0fb5 0x162c45747db8daa 0x34de28d84e8915f 0x22ba2ebc2ad0bad)) (q (w 0x14745024d39888e 0x147428085d6940b 0x34ee56d87408baf 0x229269ec239022d) (w 0x34fe08881d108b6 0x27ea6a0c17703ad 0x23465a4d438cf2 0x13c6884d458b5a))) (q (q (w 0x351e05f87409a23 0x3c45f58d498df6 0x34462d68d109a97 0x1db2244c4890975) (w 0x148c4bf40df81be 0x353e11d86e29a9b 0x1c0a071c04f01c5 0x1aba6a8c943126a)) (q (w 0x234c52a4d538906 0x355e1bb89b89aab 0x2eae29381fb1755 0x3492407c80f0311) (w 0x24743f487db065a 0x1e12692c58b0d32 0x1b1c3bf87011876 0x141c1fe8d250702)))) (q (q (q (w 0x335e66b8d4e9877 0x1fc2500c6871401 0x23643844d2589da 0x34541634d4f8e06) (w 0x640344d158396 0x1dcc69c876e8033 0x18b43c840698ed6 0x1d343de870f0f72)) (q (w 0x356624981168c5b 0x1f8a3e4c2ab0f91 0x10436a4d5b872a 0x357e0be80349abb) (w 0x2e8a6b0c52509c1 0xfd43ea4ba38a4e 0x32ce10e8cb28fab 0x28b26b1c2a50e79))) (q (q (w 0x4542eb4a2d8a4a 0x1ff62b687fc8baf 0x9ca585c5651615 0x43462e42738a42) (w 0x12262ae848898bb 0x315a4abc56712ad 0x15a44cc4c578ac2 0x19fe2af867e9acb)) (q (w 0xc42421c5611085 0xc8c6074d678646 0x1f6e19687da9ad3 0x1ed43bf8baf11e1) (w 0xe043b24baf8dde 0x35b62808aa09ad7 0x24726b7c4250ed5 0x12b25d4c51f1752))))) (q (q (q (q (w 0xc8c3624d718302 0x35d643c8d3c9ae7 0x1da26bbc4830f2d 0x1a3c2344d7999ae) (w 0x205c382446990d2 0x205e04a80bd0dd2 0x1bd20f7c28f03dd 0x2bb4276803d13ee)) (q (w 0x1bbc49e86d0851f 0x35ee01e89f695db 0x14d26bec6bb0db2 0x36624189d501b2) (w 0x27563678d7b0dd9 0x35f44ea80d90d51 0x16b41478aed135e 0x3662c585b10d46))) (q (q (w 0x1aa63668d7b0dd5 0x28842538a850e81 0x35f405f80bd0d52 0x16b457687f1135e) (w 0x36606c85b1051e 0x3643698d7b0de1 0x1e1448d878081b3 0x35ec3c140d981b2)) (q (w 0x364354c6d50de6 0x77c55d8b1e81b3 0x137405b80bd0dce 0x22841ae89af14f6) (w 0x16c435888950b5a 0x1bd435c84ed007a 0xd761c486d90de2 0x2441948cbd13f5)))) (q (q (q (w 0x16c4666805f0b5a 0xe3c1cb803d0356 0x1b9438086c70efe 0x17e35480d906ba) (w 0x1e9206cc28f0fc5 0x349c37846d385a2 0x2b4206cc35d01b2 0xd0c1f084dd03de)) (q (w 0x15f431786130bba 0x29ec05d80bd0172 0x22841c7839713f6 0x24404785870d46) (w 0x1ffc2c586b11236 0x1e04363803d112a 0x1b943c28b8b0e02 0x1e0a05cc21d01b2))) (q (q (w 0x41c05c86f31a4e 0x2ee6bc81010212 0x2e8c06cc8f504dd 0x14941db874303f6) (w 0x269c05b888b017a 0x3f436541ef8e0a 0x25444a81ef007a 0x335c05d87790dd2)) (q (w 0x7ec06c41ef8476 0x1b045d18525076e 0x161c079803d0d92 0xb0c13740d98ffe) (w 0x36449481fb0a4e 0x26bc05b80bf017a 0x41c3ff8d7d0b0e 0x2ec0f781010212)))))))) (q (q (q (q (q (q (q (w 0x9be1c486f481b3 0x1ffc2c38bad1a85 0x42408080bb01b2 0x147c48240bb83de) (w 0x7be69487f081b3 0x27ea1aec5211209 0x2dc3ff8587135e 0x35e4083810913da)) (q (w 0x332436040bb8176 0x35f41dbc0bd1252 0x1ffc2c38d43135e 0x42408380bb07c3) (w 0x3c205dcd790202 0x1ffc2c38895102e 0x1e96280890a8bbb 0x35f42c383b7135d))) (q (q (w 0x2544a143b78ffe 0x26be1e28b34902f 0x1e2a05dc23d0175 0xe8420e49d59a3e) (w 0x2f54582891a8743 0x2a1658f873e93f7 0x2dbc38083d517a9 0x9d43c287830eee)) (q (w 0x1d041ea86fa9577 0x24bc2c2848895db 0xcec4c98a52960b 0x2cd63c88bb10e9a) (w 0x229e1638233114d 0xf141d04ba38472 0x1c3c59a87bc997b 0xe861f383a0966b)))) (q (q (q (w 0x1ba404a8b830ffd 0x2db2664c779164e 0x1bd2666c8af1236 0x349e48d8d1f9222) (w 0x349c6a1c9110de1 0x38405b87e31716 0x108420f837707e2 0xccc3ff85870466)) (q (w 0x6040eb81750d52 0x335c66482c70472 0x2545e540e18176 0x349e0e481169993) (w 0x8cc11c82c701c2 0xc5c24440e18176 0xdec14084211af7 0x246c4fd8377163e))) (q (q (w 0x1cfc38c87769afb 0xaac69e47198d8e 0x32f665e8bd49aff 0x18c43b38cc90dc5) (w 0x1dc455d87730d62 0x38611d80e10472 0x75c48180cf00bd 0x2ec0c082c70472)) (q (w 0x17a55dc0e10a5a 0x349a02fcabb0532 0x2aee11c82c70466 0x2ec02f8239173a) (w 0xef61f383bc80bf 0x35ea02fc23b00bd 0x1cfc210838f0502 0x246c6be83770dca))))) (q (q (q (q (w 0xa3c4784cc993f6 0x2ebc66487850dea 0x1a6434082c70332 0xf82147c6a90b16) (w 0xa3c1198d3d0556 0xa3e05d805f1af2 0x1c421f0c2751979 0x45c04a82a71286)) (q (w 0xf843c286f50e9e 0xa9e3ff858702e6 0x1bd43a788170e21 0x34f44fd89910f0a) (w 0x2aec13a82a711e6 0x17c6bc87ff0b0e 0x1dcc05d828f0472 0x250c1d0870c851f))) (q (q (w 0x1bc43c0874b012a 0x2ec66b828f0f36 0x17c3ff858701c2 0x27145a7405f8476) (w 0x38605d805f0472 0x75411c8b6f0171 0x2e8c0ea86a900be 0x1e0a147c0bb00be)) (q (w 0x2dc419780b9076e 0xa3c4798d3d0f92 0x2ec66b876901c2 0x2dc202fc23b00be) (w 0x8f402f40b9865e 0x1bac5c986e680bf 0xddc1c484210dda 0x2d6c40489d481c3)))) (q (q (q (w 0x13c0c48c9f01c2 0x161c5f540e18302 0x1254466428f8ffe 0x1bfa153cbc717a6) (w 0x140462243a187d6 0x1ac431880e0876f 0x1c642a986231082 0x3861f287ff0b0e)) (q (w 0x3845b481191a55 0x21042808aa10aaa 0x45c2eb81c90aa6 0x8ec0cc8769076e) (w 0x8e416382a719ae 0x1dc402f80bb0466 0x35d402f823917e2 0x8f405d805f0466))) (q (q (w 0x2417b85c080bf 0x120c0ac88eb08e2 0x113c19488388013 0x19fc27a84f308a2) (w 0x1b043a388f10a1e 0x1d343a78749163e 0x162c34c873f0dbe 0x113c279800881c3)) (q (w 0x1f8c5b68451088e 0x19bc2c58681115e 0xa9e2a9884112b6 0x108437a83170cfd) (w 0xf8615383770712 0x1e9c241842f1805 0x56420083e10f7a 0x256c337858b0d02)))))) (q (q (q (q (q (w 0x1e841c48d3887c3 0xf861f087af0dda 0x1df4217c4831615 0xf843c287830ef6) (w 0x2b7a1f0c58b0d02 0x120c601880d1016 0x125402086d6892b 0x19bc2c586a30d02)) (q (w 0x2104404842d12b6 0x20246ae85c18aa6 0x183a354c5531082 0x113c08784890652) (w 0x22bc27a84f308a2 0x1b3c376838911e2 0x1aa43d787b10efa 0x1a64340821d07c2))) (q (q (w 0x178c3d544898b16 0x210407084890da2 0xc9460740e18aa6 0x2d3c0e48b728913) (w 0x2ec163823b0ed2 0x1fea2f1ccd70472 0x229c2f146a9864a 0x1cf238cc0bb0472)) (q (w 0x1c623fdc05f1756 0x170415348a78582 0x3843ce8797164a 0x2c9434240e1843a) (w 0xf843ca879d0f2e 0x170618b894687c3 0x23c427a84f3160a 0x1a0424a877d0dda)))) (q (q (q (w 0x19bc2c586a30d32 0x2d4453b44f392b6 0xf8421684f28d0b 0x1bd4493871087c3) (w 0x1a12279c7851a5e 0x335c10e80e107c2 0x13cc0bc816509a6 0x20c411c8b4f0556)) (q (w 0x17c5d687fb12b6 0x1c6413a88a70476 0x2ac413340e18176 0x2d3c15580e111c2) (w 0x256c418823904ea 0x17c38c8bad0ff6 0x99c4058a5881c3 0x1db424188df02b2))) (q (q (w 0x256c418858b0d46 0x99c1048a5887c3 0x34bc37a88f111be 0x1dcc1f087850f62) (w 0x134c10e81a5033e 0x162c34c823b04ea 0x1c645d6895b1062 0x1fec070876f00be)) (q (w 0x2c943e688ae81c3 0x17c6a680e087c3 0x77c2aa8be481c3 0x1db424e88df111e) (w 0x223c2aa897e893b 0x282413a849d02f6 0x1fec070823900be 0x241a160c7190582))))) (q (q (q (q (w 0x20245268ac119f2 0x154c311884102b2 0x1df41c486ec893b 0xe240d186b889e7) (w 0x293403e890703e2 0x237c0ac849d0412 0xddc20e83c509e6 0x29dc22288af0a16)) (q (w 0x45c0b287c91a2a 0x1da405c8b71062e 0xb0435b84a30a4a 0x162c4ad86991062) (w 0x9d42698cd7043a 0x282405d82391742 0x8cc3fd805f01c2 0x178a02fc7190476))) (q (q (w 0x17c119823916ca 0x2ec02f82331aea 0x2e6255871280bf 0x64205dc0bf136d) (w 0x1f6a070c12d0952 0x162c3f48d210d32 0x192c69641a3964e 0x2c9c0d180fd0b16)) (q (w 0x68e3b987690476 0x82609984ab16d1 0x17c38982390346 0xb0629588988347) (w 0x1e6c3cc8d250f29 0xe043a1449d8f3e 0x246c3cd45e38e7e 0xc2ed46858f3e)))) (q (q (q (w 0x1dfc1c486ee8bb7 0x22bc6668b7e8e33 0x1dec1c486ea8f37 0x1bc427686f48f9b) (w 0x111c2858b8b0712 0x1a645d7879b0f9a 0x1dcc0d181070b16 0x9be13787848347)) (q (w 0x1dfc3778ab11221 0x25405e89a68fb7 0x1e0c379874d0e1e 0x202e55f87128ff7) (w 0x1b643788b7b0de9 0x68c10487129133 0x1ed20d1c23900be 0x229e2c5864b1aaa))) (q (q (w 0x250c212835f12e5 0x23361c486d90de2 0x1b64483c0bd1895 0x1c4a4a3c3890d72) (w 0x1fa434249b796f2 0x22bc22284cf062e 0x1e0c4fb86f28d0b 0x12940c980370d0a)) (q (w 0x8ec5938713038a 0x29a2342c05f0346 0x275625187130266 0x714252810913fd) (w 0xe2414286d893ef 0xa1439f49fb963e 0x1c4a4fdc9fb0e02 0x68c342805f13ee))))))) (q (q (q (q (q (q (w 0x14d41ea8c768347 0x1a1629a8aef0a72 0x1bd45ae803f10f5 0x27de1c487850dae) (w 0x29660db81bd169d 0x23cc16382971a79 0x17c0d1871314b2 0x29de61d849c94d3)) (q (w 0x70c53b88a70f39 0x6f410448a7964e 0x29dc11d88a694ef 0x1ebc46988e8914f) (w 0x1a8c3cd879d0f7a 0x1272474c58b1a6a 0x1ee224ecb271402 0x11dc294849d166a))) (q (q (w 0x9d468988e90952 0x311a24ecb2702f6 0x8ec24e88e98266 0x229c47982c7056a) (w 0x1dac1c087f0893b 0x1dbc3b48773171a 0xb1a3f8ca770eca 0x12743f888f31afe)) (q (w 0x68c02f871314d2 0x1fc602f8712893b 0x229e02f8a590e25 0x22623cdc79b1a69) (w 0x1a945688b1f0712 0x1e6c1bb841d078a 0x34f4155877304ea 0xb1c4798a69093a)))) (q (q (q (w 0x8240d188a70476 0x127602f87130472 0x714352c8f3022d 0x1c4a44cc2390e26) (w 0x22640e582c7166e 0x68e02f81a3093a 0x1c1a24ec5b90e25 0x1fa44ae87eb01fa)) (q (w 0x22bc22383e116da 0x1b523f5c76f164e 0x247448488d301fa 0x192c3f5879d0f6a) (w 0x2ca23f5cb270b16 0x2f7a453c7f7135e 0x27ec45348d38952 0x111c279826f06ee))) (q (q (w 0x205c383426f9a72 0x25763bd87450dd6 0x1bcc3a688170e1d 0x1f6c13789af8f06) (w 0x1ffc351858712ba 0x8ec3f581010b16 0x17c5d5871311a6 0x2424360426f8346)) (q (w 0x14944d247eb8e86 0x1bbc3cc85fd0f1a 0x1e124d2c7b70efe 0x9ba4fdc79f0702) (w 0x9be02f871316f2 0x305408b8165021d 0x13d4228844f123a 0x8e461f850f07c2))))) (q (q (q (q (w 0x2c9c2c586990466 0x113c609879c889f 0x34e43d4444f964e 0x2694593844f0f7a) (w 0x1fda227cb270346 0xddc2798421062e 0x13d63b584471a72 0x1bd45b68389115d)) (q (w 0x234c3b984f50f0a 0x9bc0d1805f0e26 0xaac428426f889e 0x1dba27ac117089f) (w 0x29dc474426f84de 0x143c11d826e8a1f 0x1f8a137c05f0e26 0x2fac542485196be))) (q (q (w 0x1ffc2c389af10a2 0x6440c98229006e 0x2b0a428c4a5038a 0x12944528b9b0292) (w 0x26965af8c3e91d3 0x23044d28d330f39 0x2c9c11487ff0b0e 0x64442887c90202)) (q (w 0x7144748193006e 0x1c4c2528b77094a 0x9bc504805f1742 0x9bc02f89d50346) (w 0x2ee444a41a38476 0x1c4c0d1826f809e 0x3b605f80ec90a3 0x1dac3b6842f0edd)))) (q (q (q (w 0x2e1c285442f8332 0x162c34c876f171a 0x23a65e481909183 0x23065d588c10ee5) (w 0x1c843b78c37085d 0xdac0d1442f8302 0x1dcc390c79b06ee 0x10846bb879e934b)) (q (w 0x2c2c25e8377062e 0x162c34084471a72 0xe3c086800893ab 0x1bac1538495072e) (w 0x27543d487450f42 0x174c34086a30cde 0x335c2d8858b12b6 0x230410e842f0e26))) (q (q (w 0x8ec11989a509a6 0x1cf2004c2c50332 0x2b5c38242a79182 0xe5419686b8885f) (w 0x16602c8806865b 0x3f419687870d96 0x1a1c505842e865b 0x16435d432d865a)) (q (w 0x42408082850e06 0x1fdc241832d114e 0xffc3b4405986ee 0xb1c21082751652) (w 0x142c2758d6100b2 0x1a8c1bb83170972 0x1fdc2c285ad0d32 0x24bc2d8858b1a72)))))) (q (q (q (q (q (w 0x8ec4d28483054e 0x1dd43b684470012 0x263b9876f0ed6 0x1c8202ccd4506e9) (w 0x263b980091a9a 0x260048b7910a1 0x992153c1ab0d51 0xf4407432d817a)) (q (w 0x12e6027828e892b 0x1d3c36b8be30f25 0x1d2c44d87ac8d53 0x2af438847218e1a) (w 0x4095489b8e9e 0x4f42c781f10b7a 0x99c0c6816d040e 0x60ac880912f2))) (q (q (w 0x16942d488311082 0x190453c412b8196 0x129447441f18ffe 0x68c0048851038a) (w 0x68e11583748013 0x243f885bd9552 0x1da422386528fe3 0x2c9c3b7876b0ee6)) (q (w 0x4043d280d28ca7 0x2f1c4f684810ca6 0x2414d82330476 0xb040de80e08ca7) (w 0x8cc5e940e18bae 0xa6c2de8653058e 0x38600487f101c2 0x6f611c8a7f169d)))) (q (q (q (w 0x1fc40de8bc101c1 0x2592070c0090536 0x9bc02f42c182b2 0x38c37f426f8e26) (w 0x194e28d890481c7 0x10943d2c2d112e5 0x26bc69c895c8fe3 0x242436648518fb6)) (q (w 0x1ffc41183e11a72 0xc9c41c43e1964e 0x113445e84f10fd2 0x1ecc3cc86d10896) (w 0x30fc45783e10f46 0xc9e59386b10fae 0x112e3ce89090da9 0x214407e83270f6a))) (q (q (w 0x161c593811702ca 0x312a193c7ff1046 0x233441cc6c70cf2 0x25744288a8509e6) (w 0x40408487db135e 0x8cc11d8239064e 0x1ffc358858711da 0x2c9c034432781c2)) (q (w 0xca425e40698476 0x15c4443885f0306 0x1c01c835f0136 0x1dfc1c087988653) (w 0x2ec5e548878f6a 0x1ffc2c388508177 0x1a407081070202 0x269c19480f090a3))))) (q (q (q (q (w 0x2f42c388ed0b0a 0x1ae43ff86b10aa6 0x1f341c484470db2 0x2d3a194c38506f6) (w 0x161c07880371122 0x1fec19486790ffe 0x1c643da4329950a 0x41c08488510652)) (q (w 0x175c25480690202 0x9bc0708009064e 0x1fec0f7895c80d3 0x3f41f0844a83df) (w 0x208c2c3851b03de 0xfc2ee41ef8ffe 0x40c3f58b3f0d96 0x1ffc41182b903de))) (q (q (w 0x1e0c69c877a83df 0x40c3ed41ef83de 0x1ffc650858701fa 0x7be0f787990fd2) (w 0x2c9a193c5e30e99 0x1fea0f7c1ef0476 0x214441c8a85128e 0x7bc08081070212)) (q (w 0x1a6070800900d2 0x8e40048853169d 0x280a034c26f00d2 0x25bc45740e187d2) (w 0x1a43b58773088e 0x35e438940698ede 0x1a40de826e83df 0x4ac63a40698012)))) (q (q (q (w 0x2b9c5e941bd809e 0xca6119829b058e 0x1c5c04a803f0175 0x1c7437b86db0d7a) (w 0x17c38a835d0e3e 0x4040048ae70b7a 0x17e0f78109020e 0x174c0788d170311)) (q (w 0x5643ff85b10b0e 0x1b3a1aec713009e 0x1cf41ae8709120e 0x4240808069140a) (w 0x17e02f81ef0012 0xfac15783b7058d 0xede1568c0c86bb 0x7bc39e835d01c5))) (q (q (w 0x17c19487130466 0x38e0048069140a 0x107c16388dd0a9d 0x2faa1aec3eb055e) (w 0x1db43b3804f0256 0x146c39e835d0ca6 0xca438980e309a6 0x10b410e81ef00be)) (q (w 0x143c0048069140a 0x2464137400980d2 0x2603480090946 0x1d4a02fc321181d) (w 0x299c3e740699346 0x247460b8c151306 0xe041bb806881c7 0x4ae4be876480d3)))))))))) (q (q (q (q (q (q (w 0x3dc017426f8702 0xff41378d38805f 0x14745d940f78ed6 0x1d6c5c2875487c3) (w 0x3de07b876e883f 0x248a225c5271201 0x3dc3b945bd8096 0xd0417f85de81ef)) (q (w 0xa2423486af09b6 0x256c56889fb1716 0x162c35186b11142 0x1a437042ff8f02) (w 0x1a63b185fd072a 0x1f921cac5fd0ee9 0x1df41e5842505fe 0xe444fd877b0f02))) (q (q (w 0x1a41ca83810716 0x1a61fe8009043a 0x1dac17fc33b18dd 0x1d943b6877103be) (w 0x25f412c806904e6 0x1a635888a107fa 0x2e2c1e5867b0fc9 0xe041c5839113f6)) (q (w 0x162c35183fd072a 0x12bc034846708ae 0x112c1fe897d01ee 0x1b4c1b340698ece) (w 0x161c63a4273948a 0x1a438987ff0e7a 0x1dac35a877080d3 0xff44be87650702)))) (q (q (q (w 0x1294548839488d3 0x1a423480f7072b 0xff44be87650702 0x14d40b7865480d3) (w 0x9f44f98b410a12 0x1a642ff83d709da 0x247417e858b0d46 0x7045a644698fd2)) (q (w 0x1a43b34509894a 0x38c30689e280d3 0xf5c5a081a114ce 0xe043f4891d13e6) (w 0x1ffc31a858b0bfe 0x15342758cf681c7 0x17fc4fe45d784ea 0x2cc448e45dd8b16))) (q (q (w 0x1a61fe826f00d2 0x21922efc21314d9 0xcec57445e3894a 0x1d9c3b887750eca) (w 0xff44be8d6b016e 0xe04410460d80d2 0x1d443b2828d07be 0x1bfc4be87710eea)) (q (w 0xff4004860d019e 0x11a43b540cf80d2 0x1cf43b887750ea2 0xff400480cf04de) (w 0xe041fe812a819f 0x1dac35a812a88d3 0x11a41fe87670ee2 0x5642eb8a4c8257))))) (q (q (q (q (w 0x4aa234c76d0e7a 0xff413780cf1752 0x11a2095c915019f 0x2dc2fe87750a36) (w 0x1c4c3b3891d078a 0xe041ca87650702 0x1a407b87670eca 0xff44be812b019e)) (q (w 0x1cf4071875084df 0x11a2071c3a50eea 0x149405b891d078a 0x1c4c3b280e30702) (w 0x33c269826f0256 0xff44be800900d2 0x1a42f18b0e80d3 0x1a607b826f019e))) (q (q (w 0x1a42918a9f01ed 0x33e3b98069819e 0xaea071c33f066d 0x52c0ee412b8c0a) (w 0x9be080835c83bb 0xcde15d848b0d81 0x1dca19fc8a311ad 0x104153435d8732)) (q (w 0xd60ba8034854f 0x2a721cac28d1651 0x85c04544698232 0x1eda10bc0b50117) (w 0x1e4a245c5650aba 0x1aea2ebc7b114f2 0x245c3b34605807e 0x1ed2306c08d0eda)))) (q (q (q (w 0x1b22329c55d0abe 0x19566798895007e 0x1b5a33cc0cb0761 0x24c50c467b807e) (w 0x1cec36f86c10362 0x6c608080fb01fe 0x1af649a863b0cf1 0x20ba365c9a91651)) (q (w 0x1b4e17680c1050a 0x204236dc9eb0f19 0x1b2c47546f7807e 0xdd4306873c8d97) (w 0xf142ab85230a4e 0x1c5e55b8bd68e2b 0x1f1a38cc4a50ab5 0x25da38ec2bb0126))) (q (q (w 0x18ec53c471f89f6 0x4842e7818c8f03 0x1f1e1918c4e8b9f 0x112613284490a6d) (w 0x14de14280c10e2d 0x210a38bc11d0449 0x1fae2d287cd9062 0x1b123fdc48b0f79)) (q (w 0xc843c648218082 0x1b6e36d87aa9073 0x1e1a421c2ed1261 0x25244bd485198ea) (w 0x228e0e381949123 0x9a2423c84701dd 0x15943d548339066 0x15943c648a78f5e)))))) (q (q (q (w 0x32e43b448bd8f22 0x327c2b387969183 0x233612c871302b2 0x30123e8c8970fa1) (w 0x20143ae48e981fa 0xfbc1fb81a2900b 0xfbe1fb88fe8347 0x22421f6c97f07da)) (q (w 0x21cc306837106ee 0x1d9c3b682ed0ed2 0x1f440e28b608c1b 0x192c66b823b0e26) (w 0x29e431c860d0ace 0x1da42ac84750eda 0x13e41f5877312fa 0x32c0d183ed0a86))) (w 0x1d9c0fe84e909c2 0x68e38a83c504b2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,427444833521999235499864098696168592326670),(1,220453289410566),(4,1117014766332076160),(12,53198934889711963091353740),(19,126033247002113479417102347),(20,15717511525130361974661126),(21,13651113095330943262770),(23,76472675437226785036771473),(24,8707709976289488371856),(25,1139548710609158337),(26,11879547021),(42,8228072085981523083311),(44,238059167342639),(47,12322934004627232448526),(49,139104932995265),(52,74961887318280646406643809),(57,563003283695091741),(64,127242468005662085500534803),(67,76472675473257231524511897),(69,1278101),(81,25993897478173524536410118),(82,118761685704857),(85,1441222257891876923),(92,16040910894),(93,299616249482075197641676996622),(102,27202970889757340920266758),(103,9150621010532305469537),(108,139103322226907),(111,128655343083563),(112,1139532766213546138),(113,34759827421229969580310534),(118,3948013103322346209294),(123,74962256289212361784426593),(135,222104838832168),(147,14462490573459618586630),(149,235304078811196),(152,130857387352233),(155,8929260061856581927062),(159,891425031574052344718489616454),(166,9150670558927857172688),(170,32340684347767820887670790),(173,123160269013145),(177,32038674240282247750041606),(193,130845172359183),(195,37783101309056310873382959),(209,1094496220117393467),(211,576496489585623057),(216,557129238669591931213530480695),(217,33851841631294956146851856),(222,34458333921665899053891631),(236,1080969475564880016),(237,1121530463741853912),(238,1080969475564863632),(247,1008912431685419136),(248,576519582350270490),(249,34456525915544701768908806),(250,842273747646120104),(251,1126036812349235381),(254,137455262449846),(256,1089973376687325334),(260,9150666051476381884584),(267,7969714101555081429128),(269,137455396675765),(299,136352328163480),(303,91276150149420264703877134),(309,846779546498138266),(311,76473782516628172838543517),(313,103372086837060417840930838),(321,38690238179429178918953002),(327,981870489264152590),(328,37478951172067865624117276),(334,1135039063265108140),(339,4612194984013112664081),(347,9298023808193931911324),(352,4722848400468722704410),(356,216059672625224),(366,157234122432526),(372,8633945489401927565418),(377,1558304301049856011),(381,297140370178357800864439525423),(383,111829881547431942942285874),(384,12013895848),(403,9150593984536695742522),(404,626472622134709629916601049248),(405,13577312604388663763017),(406,1414163272303001629),(408,4464630029828476837902),(411,96720928460606469227159568),(415,13688002049638943612954),(424,70376328011823),(427,1292591923102179357),(430,123709622509688),(458,114852565058373786924490781),(464,139103322218524),(475,1139516820207960209),(478,1013431976647418013),(480,837769592356388891),(492,1837521980522823709),(496,16980467887),(502,9298285046661952258263),(503,16711950551),(512,576487143736950822),(527,104580717454782197068726298),(533,122114716163302961300955206),(535,9150593952648576835612),(544,127558852468911),(548,63144699095442517196605164376774107162),(549,133603213631642),(551,869290946961080477),(555,16980517099),(560,1914089222441615402),(564,1396207701423775799),(572,132507124981933),(573,1126030764498460845),(580,12322934004626560786446),(581,138554572284025),(582,37480722275694266527842348),(586,216198623455821841),(590,106114953125934),(604,981870489264152623),(607,66526963794000),(620,921139219441970303187357958226),(633,8634040080387332194393),(634,7121253956603356643485),(635,921139219441970303187357696050),(641,1135044011537268952),(644,132503433502889),(647,9150666051477053038767),(665,66528037314607),(667,619043466609161209578634305565),(671,11437499296285878313007),(681,3473536),(696,213856219643910),(697,2941243),(698,216055242899462),(699,211692274780913678),(700,213308745809960),(701,34456525915544702910005266),(702,222652312666118),(703,224851335921670),(704,224853617901608),(705,3449143),(706,3481969),(707,3514655),(708,3547451),(709,3383424),(711,216057524879400),(712,2269453),(713,3547409),(714,33853944816841031007174696),(715,139104933011634),(716,9335119933581074186256),(717,3514649),(718,19646963250823611354791942),(720,3948017612969287565329),(721,3023135),(725,8590147598),(726,3547423),(727,37478951172067315868303388),(728,3539072),(729,3187043),(730,3187015),(731,3186983),(732,106114953126063),(733,3186987),(734,3357685765020355543055),(736,53198934889711963091337297),(737,37480131907821365445066780),(738,32038231518424478720802822),(740,3383599),(743,4722830383870988599310),(745,3547439),(747,104581381609640741120475162),(748,1135044561695826098),(749,17531416866987303042629638),(750,76473782453524444962553921),(751,1139548159443640499),(752,136902151143596),(753,1139543211775844527),(756,3547447),(757,12765583798204147130397),(758,32340979549720044529565710),(760,32644945066126123295170586),(761,162181455118376),(762,13208332681419566800943),(764,12618090910408166268953),(766,68725987041368),(768,3088705),(769,10847144907794660253719),(770,85771570872335),(771,3547457),(772,3318091),(773,3099395317538511470598),(775,222656742391880),(776,68725987041360),(777,224306009833544),(778,4722776358269995270214),(779,179775788908616),(780,12322906983029065572432),(782,3383631),(785,3481935),(786,3514703),(788,6936866361981906311838118422577222),(790,517286693199944774364586859855298941681784),(792,3449175),(794,3514711),(796,3383643),(797,2842911),(798,3039579),(800,3514715),(802,222108463186019),(804,1441222253865295901),(807,4722911482202741768280),(809,136355549028477),(810,981863892194385942),(812,2629760),(815,37783212016548400826384464),(816,2941263),(817,3481959),(823,3416427),(825,3481963),(828,1558296054712647739),(829,138548129792015),(830,37480832969660159670714408),(831,563012083009585200),(833,13651153631026661179442),(834,63143441566232495411131400889119375420),(835,1135030266030686301),(836,1071960626908471438),(837,2810167),(839,3416435),(840,35063092006408789468790858),(843,4612167953617241980942),(845,4464621029226963402777),(846,9298276025712023183453),(847,34760417753075723381850126),(848,1288079527045947421),(850,869291496649851040),(851,43985431379982),(852,9298140900132626890876),(853,62128917282904),(854,2892111),(855,576529479565672540),(856,3440768),(857,40686628061198),(858,4722884453457749278807),(859,137455128600798),(862,414381199000559638),(869,7708226831593123118503808989888592),(873,37782879880570133010530333),(877,104580938887782971285930043),(891,157233853964305),(906,1130537111965614295),(907,1396172513025007638),(908,137455128527023),(910,4722659249834464329753),(911,9187573055923462799541),(912,777499493317219479498777313327),(916,117659959230487),(943,8929206021953145167936),(960,1292591923102179354),(973,623996742129952887596410413144),(978,13208413754460270772311),(991,12322934004627232448586),(992,1360113478899417105),(993,3383583),(994,2629919),(995,576514084791599121),(996,1085473624679514269),(997,2941231),(998,1032517559593413686697973481531),(999,70373106745392),(1001,2941215),(1002,1004423119869763607),(1003,3449209),(1004,1008908577555570715),(1005,86447051503473951885164656),(1006,1035947773545725979),(1007,75566055066641744108584974),(1008,576509136654090295),(1009,70376865300568),(1010,70375254491216),(1011,10552672603038190100527),(1012,70375254458448),(1013,710653149379214815224201183291),(1014,4722884455657577693222),(1015,100617260703894),(1016,108203325485551235583762519),(1017,136355549921511),(1018,2547999),(1019,563012083009781840),(1020,11142297321521979711530),(1021,1135043461646393468),(1022,175929444278319),(1023,3506304),(1024,2351232),(1025,138555110088927),(1026,8855301932278463569979),(1027,157236270161934),(1028,11142315338119512449038),(1029,15772114990),(1030,13577348635934796931113),(1031,216198623455821838),(1032,157233853964302),(1033,12483739827),(1034,2629947),(1035,1288077326143430681),(1036,1139543212648366288),(1037,16624574905800796888285198),(1038,7084400972808057208860),(1039,106114416181401),(1040,9664061455),(1041,3514721),(1042,37782510941179012280967216),(1043,2744448),(1044,871585959134110364018242748513),(1045,2892123),(1046,86322065391674),(1047,27808651491857247890653210),(1048,3416379),(1049,1292565532004139034),(1050,1008926176184377434),(1051,37480722275694266527842353),(1052,1080983763846643793),(1053,9335178522163108225184),(1054,12953419929),(1055,1071983717189550255),(1056,3481903),(1057,13356005721448725102683),(1058,47832447205402),(1059,30239120113686),(1060,2810143),(1061,396364600662245398),(1062,4722830383871055749134),(1063,2810191),(1064,10552546536331604877359),(1065,1139516820342284448),(1066,1040432131183337622),(1067,9150593984536427307062),(1068,3416445),(1069,869297544232173721),(1070,1126006022265520301),(1071,213310893555784),(1072,9334921794992907550880),(1073,9335178507319298637978),(1074,139104194642139),(1075,62126769537071),(1076,3416411),(1077,2744607),(1078,157785287868430),(1079,138555109933185),(1080,16912490593),(1082,132506654728361),(1083,1117015865105063990),(1084,1139543209829310624),(1085,396364600662237198),(1086,14497275927),(1087,1071983717189542030),(1088,8929260079443331440723),(1089,1134992872366907451),(1090,8486340029205837258813),(1091,9150666047630171045977),(1092,8634085096041432768608),(1093,1008926173768187931),(1094,1117019166458519654),(1095,74962293218737005958398120),(1097,1035930179346415643),(1098,8590114830),(1099,136355549806721),(1100,8892199938872944361518),(1101,10552672619533012271151),(1102,136351657074840),(1103,70373106638865),(1104,3449203),(1105,8892402596457726746766),(1106,76171219038350535755694252),(1107,1117024664687747178),(1108,8486484158686758821927),(1109,284754017687187866719820685337),(1110,203963098349590),(1111,70376865202264),(1112,137451504312474),(1113,157788509052988),(1114,4722659249834732961818),(1115,136355549864159),(1116,17833685210871661313736710),(1117,1918659564040838266886),(1118,1117024663614005338),(1119,11142315338119445266446),(1120,16644833409),(1121,9150422825756194070571),(1122,4722884429816101527578),(1123,11622025295916583059516),(1124,133605629575350),(1125,137454927306861),(1126,74962034901235487602073643),(1127,130853628919847),(1128,1139548159443116093),(1129,133606435176623),(1130,9335178537559559864540),(1131,11585073225236054728730),(1132,13355929156955450859567),(1133,14698602646),(1134,130307833077937),(1135,4722848401019082522671),(1136,8855491099955487432747),(1137,9335178535359059861691),(1138,1080943079768596527),(1139,170435509936150),(1140,869298093920854161),(1142,3449191),(1143,7084252354570109820987),(1144,13872528070710125060121),(1145,106115020226720),(1146,136355885326525),(1147,12081045676),(1148,995415377369866427),(1149,1121520017173307542),(1150,74960522106096258303393944),(1151,136904298971351),(1153,1126006022265479322),(1154,1139548159779520731),(1156,1585329197751664657),(1157,1139544861244612796),(1158,136905573990569),(1159,133606502392039),(1160,157236001456153),(1161,133605629583543),(1162,16308986039),(1163,481935743770910742),(1164,130857387352239),(1165,68727597850712),(1166,70375254491224),(1167,576511335945879578),(1168,576519582350270546),(1169,3357685765020355543046),(1170,1292566082363932698),(1171,3210003717241516040217),(1172,963872585039691799),(1173,30239925387278),(1174,175930249584669),(1175,28455182449),(1176,13356005721448725102666),(1177,9187564047074940551344),(1178,157236270161942),(1179,27506272503542194532073478),(1180,1558304301117038621),(1181,9298244511517399384272),(1182,1288077325338091537),(1183,4722803380417380696078),(1184,4722803382067185278993),(1185,157234122432534),(1186,1139547611231781084),(1189,38689205310399632647012378),(1190,8590319642),(1191,4243161012903637884942),(1192,4722803380417380696086),(1193,1657386792527921249),(1194,396364600662482970),(1195,193522167455817),(1196,576509136654090262),(1197,3408000),(1198,86446682568592477694132326),(1199,183623408468015),(1200,15200693646216236204092),(1201,576493741612089370),(1202,576493191252230170),(1203,70372435574806),(1204,576508584750628889),(1205,1842129483595890698),(1206,1950088878576943126),(1207,14899929177),(1208,157236001693722),(1209,13208413754460270772294),(1210,136905171460265),(1212,11585037213481465954351),(1213,1558296054712582203),(1215,138555244347635),(1216,170430141227058),(1217,1842040971433844776),(1218,3210111812980367835146),(1219,1121528814205984976),(1220,137451504287771),(1221,19193348113),(1222,43985162944529),(1223,1585320401054597185),(1224,106114483200145),(1225,2842752),(1226,1558314197728321565),(1227,9298285049412207411378),(1228,8590467120),(1229,186368428949510),(1230,103373709524536906742333462),(1231,1288079527045734425),(1232,1139540462862344379),(1235,8590147606),(1237,1508769654561849426),(1238,104576326562183575138156550),(1240,8590467132),(1241,940873120095320660024565923891),(1242,70374582861849),(1243,15503646766),(1244,122060287959063),(1245,3357699280767241740306),(1246,16711688364),(1247,198463056855046),(1248,33853797224871843798024232),(1249,34760602292582301121052759),(1250,1085473625619144864),(1251,1558314196654506013),(1252,66497856865312223794495628),(1253,1052321879954918158025959948358),(1254,14462706768234112671750),(1255,7383693401798483610300883088785451),(1256,34457559077345613054541842),(1257,13355960682703672369226),(1259,224851335962634),(1260,1085473625686147217),(1261,12619077197077225750535),(1262,1139548160987144370),(1263,183624683593798),(1264,15090940898555117887506),(1266,6937411063155642406598053234081868),(1267,1630361895557636173),(1268,16309379303),(1270,139101174456474),(1271,4722803382616403951638),(1272,136905506644149),(1273,68723839295536),(1274,1540287703315832914),(1275,5111736737221432029928753654849561),(1276,1657393389933232205),(1279,130853696299152),(1283,1540294300318351379),(1284,133606837936350),(1286,15090940903504061530135),(1287,9335178530961013350557),(1288,1139539913106481325),(1289,1139547609687875765),(1290,9224462011331243327668),(1291,576524531696156754),(1293,9335178530961013186717),(1294,1121528814340243625),(1295,1139547611097555113),(1296,129208120230075),(1297,1085498363892015185),(1298,12618090917005437370455),(1299,9335178535360200933549),(1300,157233853972505),(1301,1842129483596013582),(1302,133606636478679),(1303,1842034374364004401),(1304,13208413748962376736809),(1305,19194404878),(1306,157236001693710),(1307,1288079527045980215),(1308,103916332564659),(1309,8892402614601480773792),(1310,136905372844263),(1311,136905372786911),(1312,871585959133831136442225270871),(1313,13355924648406880313355),(1314,12618090910408166268950),(1315,12618090910408166268998),(1316,30239925411854),(1317,9335178534810377748661),(1318,576493741612023834),(1319,1139548160517439669),(1320,133603280773298),(1321,12765561280206010277917),(1322,193521630584924),(1323,57128644878783260614418486),(1325,224854087524358),(1326,175930249584693),(1327,1747432393037717551),(1328,222657211752454),(1329,1094507216106143931),(1330,1441222253865295925),(1333,1085498363825463438),(1335,1053965472737525835),(1336,596758433233548811791408177292),(1337,128108541165735),(1338,8892402629995650326701),(1340,1558304301117038618),(1341,157236269916174),(1342,15973802023),(1344,15503974566),(1345,15200693639618360901680),(1346,9150548933144977547322),(1347,137455397134517),(1348,130857387344046),(1349,8634085135073625366571),(1350,11806492703664504176669),(1351,133605361139894),(1352,139104530317534),(1353,139103993315503),(1354,8855274904080005603375),(1355,111829918476942290041921591),(1356,1878064824006098994),(1357,1504258906229653551),(1358,1396179110363324454),(1359,16779190507),(1360,76473782561672416254722225),(1361,8486511180284925698087),(1362,213858702778378),(1363,30829600828698431366184966),(1364,139101174456498),(1365,16980582643),(1366,8590319638),(1367,1540279456911474743),(1369,47832447205390),(1370,1504264404458881038),(1371,806214706070511642),(1372,17531121683048928624328710),(1375,15772115119),(1377,132502963740838),(1378,16778748085),(1379,15973343401),(1380,76473782552636076452118701),(1381,1139548160652042413),(1382,75566645218362758362513550),(1383,619041957628850235604299104398),(1385,9150670557278186635437),(1386,1585337445162688600),(1388,1135026965348057115),(1389,8264979100320718872634),(1390,170430141227046),(1392,1504261105521393734),(1393,1504261105521393678),(1394,1585337444088872977),(1397,1135026963334570077),(1398,8043618171438351753274),(1400,1139547611231781052),(1401,8486321992267675230262),(1402,53199082463666751791022216),(1403,3357699280217485934598),(1404,869298644482097320),(1405,1826922),(1406,129204361674894),(1407,130853964734636),(1408,76473782561672416254722220),(1409,1013431976714305625),(1411,999917878961946776),(1412,8744797145060078903469),(1414,1121528813870096557),(1416,9150670557826466054312),(1417,1139547610761617589),(1418,1139547610761887925),(1419,9335178535359059763357),(1420,16108036313),(1421,13355929156955920621615),(1422,1121527164602540201),(1423,9150422813659485626426),(1424,136345415245849),(1425,9150548930945954291766),(1427,1117015867252736089),(1428,14020088508102268911676),(1429,1135035757280059467),(1430,14899396694),(1431,1612345848116207654),(1432,122060488786013),(1433,130304812941480),(1435,74962292998031483535220909),(1436,76171514199768713148104873),(1437,137454457438383),(1438,1080963972637270070),(1440,1441220608355999797),(1441,175928370536508),(1442,16712081639),(1443,576496490391142429),(1444,127005875363982),(1445,13208386729564038815782),(1447,106115154411688),(1449,702640713217220636),(1450,12953510060),(1451,8781474436785414463660),(1452,1071953480081793039),(1454,1135033558256771143),(1457,4612194984015663169596),(1459,1126033509787689111),(1460,9150666055327893749926),(1461,8707709976289488380049),(1466,16106922065),(1468,15503646895),(1470,9298285045013825806508),(1472,9150639029324163661929),(1473,1062225701984066208323351543830),(1474,1558304301049856026),(1476,9298122849998177460310),(1479,1630361895557619754),(1480,139104529899701),(1482,837755298705260571),(1483,139103858811052),(1484,1071953480082833552),(1486,106115557187752),(1487,137455128641771),(1490,9335137991417541386413),(1491,137454054768859),(1495,7626810007715158032282968411603056),(1496,9150566931049000927325),(1497,16779141295),(1498,777502516148493539412450148399),(1499,1126019766228050076),(1500,14899929111),(1501,1841985993033531402),(1502,12987084350772745043985),(1503,132502896386190),(1504,133603280773303),(1505,130853629116560),(1506,1139544861982556347),(1507,76473708765686720051503284),(1509,103367622207080622914215958),(1510,1071954029838704806),(1511,5132063721132225743661129644015788),(1512,1126031864211808428),(1514,563016481593065532),(1516,138005421367527),(1517,1396179110363324438),(1518,70373710807054),(1519,133606636609758),(1520,70374851567630),(1521,70374851567633),(1523,1139543212782157992),(1524,119857236893723),(1525,1288149350664855566),(1526,34760565385583354886971479),(1527,9150589446846235230297),(1528,139101174472872),(1529,1008926170479853643),(1530,66526963761232),(1531,130853696299047),(1532,1288061932712206361),(1533,8633913996085943459883),(1534,8486186851289478258711),(1535,9298163401634934923350),(1536,100953940049925980071526414),(1537,109412398870107956040917039),(1538,869298093920878737),(1539,1013416031648342161),(1540,1071957328642048175),(1541,75566645222872955730919599),(1543,1504258906229702670),(1544,10552240255272455888924),(1545,70376328274008),(1547,1837537373954220104),(1548,222109000056931),(1549,37783396502000237560561704),(1550,1071983717189583020),(1551,13208337187767973240879),(1552,1914089222441812010),(1553,16308986034),(1554,213858971246598),(1555,563012083009732650),(1556,8892402629996791070865),(1557,132503232192687),(1558,137453853433883),(1559,70375254491153),(1560,130853696299023),(1561,1288160347124260890),(1562,1071953480082833423),(1564,576529478290374685),(1566,136902151078056),(1568,1139547611231649980),(1569,136901278662809),(1572,1693419988130340967),(1573,8590147601),(1574,157234122432529),(1576,157233853874183),(1577,767614100285683728870908674075),(1578,2176950012070290743302),(1579,14020088509750865256508),(1580,8195009592078595304595239553302568),(1581,222654258888719),(1582,911232676960712175905661231149),(1583,1085497268340654256),(1584,1139543212648169648),(1585,9187582054326020571296),(1586,139103120883931),(1587,1292559484488859662),(1588,6510092348),(1589,68725986828347),(1590,139105000063157),(1592,576519582752784426),(1593,4722884455657577725994),(1594,157236270161967),(1596,157236001693713),(1597,130853696028718),(1598,869293695404581009),(1599,136345952133207),(1600,8590114833),(1601,122608097312922),(1602,1067475719784079514),(1603,21542158350),(1604,1121498572064768054),(1605,1071953479478657070),(1606,1004405532851937434),(1607,16309280946),(1608,122608164495538),(1609,16779206707),(1610,75566645218361657575718958),(1611,1425423),(1612,3320675157441081655311),(1613,1925343),(1614,130853628157967),(1615,9150639005139001606187),(1616,131951059804241),(1617,1121524415823511724),(1618,1004408832326475930),(1619,129207583088813),(1620,1071962826468614313),(1621,35063091929836597465554958),(1622,1080987064529297504),(1623,1071952930192629902),(1624,1071983717122425000),(1625,83568722632727),(1626,19193520150),(1627,157236001628185),(1629,37480131907820815689252892),(1631,4722803382617142648891),(1632,12282331289),(1633,1139548157229023405),(1634,1139533313822048429),(1635,166029410254886),(1637,15839617247),(1639,15033958529),(1640,98416693272631),(1641,16376553695),(1642,14967038042),(1643,869295341987176495),(1644,139100906021032),(1645,9298140877039728304144),(1646,138554572284001),(1647,96723363809133164656861231),(1648,1080983767806246939),(1649,200662080110598),(1650,68725987041297),(1651,9298275989428407902297),(1652,83571004678233),(1653,481935743770664974),(1654,14429134871),(1655,14315218390085811142728),(1656,136903627563161),(1657,70374851567638),(1658,12214525975),(1661,981902378725490711),(1662,27506161791550352840015878),(1663,166579971268622),(1664,576514084724908058),(1665,111829881506892948957519927),(1666,37782510950181813489213480),(1667,8929228537758970462388),(1668,139105000104171),(1669,139104396091498),(1670,16175128742),(1671,9298212975316300472413),(1672,1950178497902379055),(1674,8892402627795620307104),(1676,869297544030847121),(1677,104580717310647218790424634),(1678,108203104088588605979025455),(1679,10552672600839166812186),(1681,15571149023),(1684,16779206773),(1687,9298212957725321977899),(1688,122060220317785),(1691,16980533426),(1692,576527280341049432),(1693,8265123232005697019962),(1694,106115154477228),(1695,76171219038350535688724649),(1696,8855504605810728960144),(1697,10552627564842222018586),(1699,981886977240703003),(1700,981886983817609243),(1701,1288149352678916110),(1703,896339318646545811890508259356),(1704,1288149350664855574),(1705,4722929496602325114972),(1707,122060219818007),(1708,1085497818096238760),(1709,576527280542326809),(1711,15906078861),(1713,139100905775162),(1714,8120705072),(1715,1504255606821888014),(1716,12322888965331752198158),(1718,5132068674705845428627354439549105),(1719,126451555590243),(1720,1080995317913796655),(1721,9664471121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576589,get4 s2576589 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576589 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b042d0c0bf0b41 0x1f9a306c7470df6 0xd5e38887b106ae 0x1f46588815109a1) (w 0x28a23f3c6530ff5 0x1c3c39b87fb817e 0x271c38448738de6 0x1a5a448c3af05da)) (q (w 0x1afa34bc7ab19c2 0x3c2475c6cd0242 0x12ac58e47818f02 0x241e1fb855a9203) (w 0x251e3d181210e65 0x252666e8cad0f3d 0x2c024bbc0990afd 0xdc24bec29b113a))) (q (q (w 0x33b43f149a38746 0x1d442b489a592ce 0x13a40ef89150e4e 0x26a63b984e109d6) (w 0x26be1cd841511f9 0xdd44d780b10745 0x159c4d240b186d6 0x26a405883f70ed2)) (q (w 0x13ac2a384f90ee6 0x13a4270872703be 0x1cf41f68b91122a 0x22d2058c7150346) (w 0x68e099823103be 0xfb62b189931329 0x199a38ac1970e25 0x18d41b3466792da)))) (q (q (q (w 0x204c27346658cca 0x22d62708527047a 0x25b63ba85630ea1 0x25b240dc1211035) (w 0x22d628a8aab116a 0x138423a84fb1ab1 0x26a612684a10a46 0x26be03185131275)) (q (w 0x156c20885131a29 0x138427d8117135e 0x263436244fb849a 0x42418b80cb05a2) (w 0x1d9c39e876b0eca 0x2f641b5841d0836 0x13ec2ab85250a4e 0x3b227dc8b51352))) (q (q (w 0x1d9437186ff012a 0x41c0808317009e 0x1c4c3b6836b0ece 0x12941dc841d0836) (w 0x26a427d85590aaa 0x2aac4b640ed916a 0x12c0f940ed81da 0x3b6076877089f7)) (q (w 0xda245ac0c1105d 0xb441b448499092 0x1dec559872e931b 0x1c1c14287449353) (w 0x2aac08083f0850b 0x26bc3e483f0935f 0x25b4123824d022e 0xfc63b880ed1556))))) (q (q (q (q (w 0xfc429283f50ab5 0x13c55943f18ee2 0x13a40ef823d0e4e 0x1f224d7c36b0eca) (w 0x33ac37d49d58202 0x1c4a4f1c7410e8e 0x15642aa84a5135e 0x1dc4555896d07e2)) (q (w 0x1dc428a84e087e3 0x145c49d49af87e2 0x2aac4d785550a46 0x3b41f884130ee2) (w 0x145c0bd84d087e3 0x104c61e81cb058e 0x32da49dc24d082a 0xb4421284330fa6))) (q (q (w 0x1d943b686e30ed6 0x24ec281844506d6 0x18c12784a30942 0x1c4c1f884d307ea) (w 0xf0a3e9cba7094a 0xee41f380d181a2 0x1f4c2ad493b87ea 0x21ac07947d387ea)) (q (w 0x1e840ac892690d7 0x21ac60749278e8a 0x1c1c142892690d7 0x1ca443587a90dd6) (w 0x199c2fa42858eca 0x25c21281e90242 0x1cf43b6876b0e4e 0xfd41b587650dc6)))) (q (q (q (w 0xb4433285f48ccf 0x1dac3938097084a 0xe643b286e30eda 0x14b45a2866706ee) (w 0xfc43e98529049e 0x2e62332c23d0e26 0x7a44d446678272 0x4e2435c72f0e8a)) (q (w 0x7141268191047a 0x28f43e985550cca 0x4e2332c7d30aaa 0x6440318b39147a) (w 0x249e26084748fa7 0x26a62d288690761 0x132c4d7ca731585 0x28f43e989bd0926))) (q (q (w 0x27ae14b80308fa7 0x241c127804f0509 0xcbc4f5852f062e 0x1c4c3328063099a) (w 0x134c23c8b4513aa 0x1df2142c7d307e2 0x140a297c2ed1802 0xfc426984c10832)) (q (w 0x307c39549eb80c6 0x1df24fdc7890eee 0x224419d8701132a 0xbb4398435786ae) (w 0x1d944358a9b183e 0xd5c1e2841b1a0e 0x23b431189fb09a6 0x16942d385a910d2)))))) (q (q (q (q (q (w 0xdaa1abc72901e6 0x13c1ab886b87ee 0x1c4c332806307e2 0x133c2228517049e) (w 0xa140bd82c713d6 0x4544ea8479168a 0x19943b342858fa6 0x3bc49a8b9486af)) (q (w 0xb444e3870688f3 0x18c41b4833b16ba 0x11e42d285a710d2 0xfc4031833b168a) (w 0x8f439446658202 0x41c1ac83570cca 0x1996435876486af 0xe643b247d386ae))) (q (q (w 0x45a1abc3570fa6 0xb0c50a8555050a 0x8f41268247058a 0xa161f884d306ae) (w 0x148414d82471429 0x1f4e01f80f286af 0x2b22448c55f0edd 0xe4c30949d58a42)) (q (w 0x1f1405549eb871a 0x321c54649fb900e 0x13c18949fd817a 0xc641e484049403) (w 0x2816047857e9407 0xc4460b80250afd 0x12945354a0b880a 0xf463380f29433)))) (q (q (q (w 0xd2c03f860a94b3 0xd5403a860a94cf 0x24ce251893286ab 0x24ca534c49714e9) (w 0x1ada535c98702ee 0x181c15f4a6d8a42 0x2b403a80ee94e7 0xe741b94075811e)) (q (w 0x3d253ac15b06e7 0x6ac3e04a779002 0x29fe43483b48f83 0x213e607884f1449) (w 0x23c202ac0550ead 0x212407a4a8d89da 0x29f653e82269093 0x1332558c5590b06))) (q (q (w 0x15642ab84cb124e 0xdc0278714924f 0x133a559c5590e2b 0x2aee2ac845f0296) (w 0x21160f480bd1089 0x207606580bf1039 0x31b255ec33b0769 0x16b44cf4ac18aae)) (q (w 0x1d442b6876e9593 0x155c2a78be715a3 0x35ba56bcccf07d6 0xcec17686910876) (w 0x3b43b287670eda 0xfd41fb855908be 0x12042b484910ee6 0x155c2a684eb0a9e))))) (q (q (q (q (w 0x1d442b68ad70ede 0x2a5a076cccf07d6 0x103c486433f867e 0x2b443b981171576) (w 0x2aee66787510ad2 0x287256bc3f50ecd 0xacc08b8a1d8ab2 0x2b4455d87730a8a)) (q (w 0x1d442b480ed0566 0x153427f877281db 0x155c1f580ed0562 0x3b63a88569199e) (w 0x99c1da815d126d 0xb2c1e9883110d2 0x1acc3c085a505a6 0xbb405f803f1316))) (q (q (w 0x2aee2b487728563 0x65c35f81330d99 0x19cc2368425177e 0xcec35083b50c7e) (w 0x262c17680370ab2 0x2b7e078804f0e26 0x2b7c573c63b0769 0x1db456fc33b05da)) (q (w 0x1204248876515ae 0x1d4455d83f107ee 0x2b0408b4ae9999e 0x1db415886c495df) (w 0x249c3b287670e7a 0x29a41518173065e 0xfdc2ac8a1d15de 0x333c3a88abb07ea)))) (q (q (q (w 0x2fc56b42b184ea 0x1bfc66782b115d2 0x2fb43b642b181da 0x1d943b38ccb0ed6) (w 0x102c4c384c9088a 0xfdc2ac854f078a 0x2b7a264c55707ea 0x120437f876d017e)) (q (w 0x2aec1f884c90922 0x249e1fb87648993 0xac449384c90ecd 0x3b43a88ccf07ea) (w 0x25b43a8856d0ede 0xac6671848e81db 0x123e01f886d0fa5 0x1ebc3dc89d30f4d))) (q (q (w 0x1e5c2b7875a8993 0x21b65628a148adb 0x15be396856f0e49 0x1a824c3c1e90e91) (w 0x1d424e9c0bf15ce 0x18ca50ec7730ad2 0x270c51284811396 0xac24e5c42505a2)) (q (w 0x1a420abc15d02ae 0x22841d484d906a6 0x10d2158c46d0ce2 0xdc08c83110cc2) (w 0x109425281931586 0x1db43b8876705da 0x25b428e851f0a36 0x144455d4353862e))))))) (q (q (q (q (q (q (w 0x104c4b685490ea2 0x116450e4435999e 0x111421a83530ed6 0x45a1a9c4a50996) (w 0x6ec0e08a1d162a 0x333c209896d06a6 0x10d621d876a86a7 0x1d9463287671386)) (q (w 0xddc07683f10732 0x130424084a50826 0xd4c4b684910eda 0x1d9a1a9ca1d199e) (w 0x2d143b5884f18ca 0xddc3b286c50082 0xd4c389832f062e 0x1d442b48a1d06ba))) (q (q (w 0x333c20980ed12da 0xfc450e43538ee2 0x333c1a9835d89a6 0x1b0c6b286d486a7) (w 0x5c40b582668827 0x10e40c28b8e82e3 0x129433186730e26 0x272c16884250c66)) (q (w 0x1dac1768a250d3e 0x1db43b28b450ece 0xe643b8835306ee 0x24141a9cccf143a) (w 0x3424667896d01da 0x147c1a9443992da 0xd744b684390a3a 0x10721a9cad1199e)))) (q (q (q (w 0x89a1aec3eb01fe 0x10944d5443983d2 0x123a265c33b0c32 0xdac3b2448f812a) (w 0x19861a980ed0c67 0x147c348c3e5174d 0xb5400e85708d3f 0x106c18b8ae10622)) (q (w 0x1f415883c50d26 0x190426f83b5075e 0x19c433a88a10c4a 0xbb4283842508da) (w 0x1db428e8b9e8563 0x137431e83b08ce3 0x9c426ec1df016e 0x267c371467584da))) (q (q (w 0x16b436286ff020a 0xcec17683af0c86 0xf145688a1d07e2 0xfc3b3896d07d6) (w 0xed40758368820b 0x187c31088690c62 0x187e17682d10c32 0xcec30f8a3d0d99)) (q (w 0x1c4c252803f0d92 0x106c18b832f009e 0xfc41a980ed020a 0x11d2082cad1143a) (w 0x166636785990a3a 0x13c38984a5007e 0x187e257841b065e 0x1db22ccc4af0b31))))) (q (q (q (q (w 0x12942cc81c718c2 0x105c027803f0e26 0x25b407681050c3e 0x1b12082cad106a6) (w 0x10841978599807e 0x2b441a980ed020a 0xd4c0768633199e 0x36606c8cce820b)) (q (w 0x4164b680ed020a 0x286a247c2d1091d 0x3b406c461f892e 0x3ec37c40d992da) (w 0x1ca42b780bf083a 0x3cc51a80f119f6 0x90406c810501da 0x15b22b7ca1d06a6))) (q (q (w 0x106c40c883505da 0x188c6078315062e 0x3b4168856f0b52 0x364082835312da) (w 0x15b650e8ad108be 0x1daa2b7c4a312e9 0x28742b786610ada 0xd4c076836b15a2)) (q (w 0xc4429787668adb 0x3cc2d486230a5f 0x9442688729062e 0x287c48685430296) (w 0x15bc120845f020a 0x287406c856d06d6 0x3b44b6835315a2 0xfac67586fe88bf)))) (q (q (q (w 0x1e04065860c8adb 0x153c30f832f0546 0xd4c076856d0836 0x25b424b8ccf020a) (w 0x1daa2b7c46715a2 0x2c3427586330996 0x106c2a78549062e 0xd4c076856f078a)) (q (w 0x125c50e8ccf07e2 0x1cf2265cad112da 0xc4431385ad100e 0xd4c076841b062e) (w 0x14841768ccf020a 0x15b2265c96d0996 0x4144b684cb078a 0x25b424b8671199e))) (q (q (w 0x342c33844cb95a2 0x1dac19d82b08adb 0x14c42408b450c66 0x287466783f10ada) (w 0x3b44b6835315a2 0x1acc065873c8563 0x1dac08b82d11626 0xbb41588b450c66)) (q (w 0x25b407684cb0ada 0x287422f810506a6 0x36606c876715a2 0x1c12076c33b06d1) (w 0x3643ab87430c92 0x354423c8740820b 0x1ba4445871c8563 0xd4e06c87570e5a)))))) (q (q (q (q (q (w 0x65222fc3d50a6d 0xda2265c5590b72 0xd8418a45378c6a 0x1e4a2b6c62501ea) (w 0x217406c456f9986 0xcec1da886912b6 0x1e143d887bb05da 0x320c05b83f70aae)) (q (w 0x155c2b78913198a 0x40441d456f87ea 0x1322306c55707d6 0x1ffc2b288a705da) (w 0x2da42d285870cde 0x8f405b80f10452 0x155c2a78481190a 0xca2264c2a30ab2))) (q (q (w 0x13c2644329847a 0x1326194840d0e26 0x1c2c3d9804f1955 0xfdc264871b0efe) (w 0x238c275860d03be 0x30242ab8329081a 0xca4206854f02ee 0x15bc48985590aae)) (q (w 0x1bfa194cad70546 0x256a264c76d1272 0x1dc419d856f9532 0x364275861f8eca) (w 0xa8c1948ad70a9a 0x4441fb85570a62 0xed41798cfc8653 0xb2c43483d1079e)))) (q (q (q (w 0x18544ad892105a6 0x1f4a310c33b05da 0x41c35d86d9012a 0xc341b446618212) (w 0x154a361c3b501ea 0x128c267446188c2 0x34ec4f1471b88b6 0x157c2c589608e3b)) (q (w 0x4e40c848198906 0x5dc578886c906b 0x81c2bd484f8a42 0x45427f8b008af7) (w 0xa7c10d8bc489ff 0x50c4e0485d8a42 0x24162908ac49117 0x107a230c2ed08c1))) (q (q (w 0xcec5c2441f8ebe 0x244e39587310ebf 0x2845ed49618e6a 0x26ae32185e912db) (w 0x1be2338c4910ce1 0x42408086bf189a 0xd24010860a9383 0x3404529897b00f6)) (q (w 0x161c07880070c82 0xb7c05e89a70ffe 0x184a4e1c7e5123a 0x18624e5c37906fe) (w 0xc6c3094619904e 0x29143954a1b863e 0x287e0b6888a943b 0x2562512c5611871))))) (q (q (q (q (w 0x82c45d4a5385a2 0x2b40a0800502da 0x3cc05782bf00ea 0x15f4170842a800b) (w 0xcf417682ef15ee 0x82e1f283be80eb 0x11fa091c123086d 0xbbe25382e18a52)) (q (w 0x256a002c0050575 0xf54384442b81b2 0x32c3a44a698f62 0xc0c2ca4a998f1a) (w 0x17d633185f48b2b 0x82a331c1e912c9 0xa5c605420b8a5a 0x2aee2ac8557036e))) (q (q (w 0x25c1b3868b17b5 0x9dc2bc4ad18712 0x259c0758aa504ca 0x3642d885891172) (w 0x1140258adf8572 0xae406c899895cf 0x88412d82ba9333 0x96e15c80d9027a)) (q (w 0x15743d983f10f71 0x12ac4324ae98abe 0x2c060498cf295df 0x2bf2582c109058d) (w 0x5162548193028a 0x2bf62a6821b1a0d 0x65a34dc3210d35 0x2e941944b0b8ab2)))) (q (q (q (w 0x1a5c3c643299422 0x222644487948d2f 0x3b2587c57f1395 0x20743aa40ed85a2) (w 0xae015878a903b 0x2c463668a530d8d 0x1d8a589c0d90ffd 0x15258ac7b70352)) (q (w 0x2c7606c875307ee 0x2c962ac8ca9022d 0x1c4c3b9856719ad 0x2aec5a74b358ed2) (w 0x2aee11e8b350472 0x28b62ac8a2d0161 0x2c9c27585670c9d 0x2b04280823b145a))) (q (q (w 0x155c2a5854f078a 0xab41548b248c9f 0x155c5e8464f8c9e 0x1a6c3b74ac18ab2) (w 0x2c2411d876b0dc6 0x1dcc3278b55092e 0x8e411984f48c9f 0x247234dc71309eb)) (q (w 0x193c3b9886f19d2 0x2c263898d3d046a 0x3f467389410dad 0xf2c343869b048a) (w 0x21bc69e83a51612 0x2aec39e87130c9e 0x250655d873c8d37 0x2c260db85590325)))))))) (q (q (q (q (q (q (q (w 0x193c437803717c1 0x25fc3b84b099612 0x1a6c5848940964f 0x8ec5f7469b8e26) (w 0x2506327886f123a 0x1ffa48cc5591231 0x8f4584c64f10de 0xb743884b3f8b0e)) (q (w 0x26444144b4d8e9e 0x27fa414c86f0d0e 0x1b624ffc1b70ab2 0x2d3416883df10f6) (w 0x27fc4c88bff12ba 0x2c24411882907f2 0x250448c823b17de 0x1a6c55d8b3f0c9e))) (q (q (w 0x1564618823d0302 0x8cc5928769036e 0x1a6e11e8b350c9f 0x327c46685670e85) (w 0x1c2c02786969053 0x267c3a946978f6e 0x337c3aa86e10dfa 0x162c3ff85ff0b0e)) (q (w 0x32fa37ec0d90e26 0x1444273487b8796 0x146c27c8aa089cf 0x1b6449e8700919b) (w 0x15943b9493d8d76 0xb7449e49418ede 0x257657487ba927b 0x24a6079893d1251)))) (q (q (q (w 0x230249ec86f0011 0x2f424a49ff80c6 0x19e426a8c56892b 0x20c4434885904ca) (w 0xf2c40380cb0b4a 0x1e1401e83308cf3 0x1ef436b86f50f26 0x275608a89d48663)) (q (w 0x86447e4abb8936 0x2c2634d80d895d3 0x362471c52111c5 0x128c69f4285850a) (w 0x2ae2b180aa964b 0x15259ac56b1779 0x27fc06c40559612 0x2b562b58ad4967f))) (q (q (w 0x9c2034c56700d1 0xf543694b518a4e 0x2a362ae8a8c8da7 0x2b92105c3f50415) (w 0x158c4fd4ae58ac2 0x213e0b9884e8ac7 0x2eba4fdcabb0931 0x157c6a94abb8fce)) (q (w 0x2ee04a80ba96b7 0x1a124bec52112f9 0x122c3cd46858aba 0x15a62b485dc8917) (w 0x282a03ac30700e9 0x36415e43078ac2 0x141c03445dd8572 0x1e6e57c80d880d3))))) (q (q (q (q (w 0x304a505c5651a71 0x148457e4af98ad6 0x122e283848a95fb 0x28d2000c0cb0001) (w 0x2632066c0cd003a 0x66461a498d8142 0x2d86080841c96bf 0x1a6c49e8b3f0011)) (q (w 0x2432781ee8d37 0x7bc34d889683df 0x1bd44fb878483df 0x15743ba464f8aba) (w 0xfd400483e50d37 0x193a49ec77303de 0x1dca327c1070212 0x2cfe00489f78d36))) (q (q (w 0x1b425b2c1ef07ea 0x2d925b4c6d50aca 0x7bc1fa893d18ca 0x2d962188b8e927b) (w 0x1c022f8c0c10be1 0x19861fb81010cc2 0x1b1c35d8ac90b61 0x25464046c78d72)) (q (w 0x2b263bb86e70d92 0x2004330ca7b0cc1 0x2b24363803f16db 0x4240808107127a) (w 0x1b1e0f7800907ee 0x7bc1fb864f0ee5 0x2d3a5b7cb790d8e 0x7bc20887e70e36)))) (q (q (q (w 0x48c03a4b718d8e 0x212435988ed0676 0x2fc24782d10b4e 0x1e0c3c88095196e) (w 0x1bcc38786d50f4e 0x133c5b884450c9e 0x404083893d058a 0xfdc2ac87e70212)) (q (w 0x1c4c02781ef0822 0x1eba03ac6c716de 0x1ef43878791132a 0x23645e0874e8247) (w 0x1e4c19887b112ba 0x21a433781230aba 0x24a405b89028247 0x5ec09185a501e2))) (q (q (w 0x72c26684810926 0x2dbc389804f00ea 0x155c2ac83f70822 0x4240808107127a) (w 0x1d636387e703de 0x1e445d885a10f5d 0x1a6c3de870f0daa 0x7bc0848101127a)) (q (w 0x2ec3c241238d8e 0x2ee3de86f50e22 0x1d3404a833b0d79 0x157437987831762) (w 0x15743c943318176 0x13c63d448f8f22 0xdac19845a1806e 0x317c51084190b42)))))) (q (q (q (q (q (w 0x2f7c2498ad312ba 0x41c0e581230942 0x1d43f381ef0202 0x2d5449e86c7091e) (w 0x1b5c2ae86d480eb 0x2d3c24b80308247 0x7bc0848101058a 0x1dbc161823900ea)) (q (w 0x11da018c7730aca 0x25437340758ab2 0x200408380f30cc2 0xc400481ef127a) (w 0x10645b687768833 0xc400483f7127a 0x7bc084859903de 0x23cc0bc81168063))) (q (q (w 0xcbc0ea89d900da 0xc40f789410472 0x1b4410889880db 0x1c4a20cc031006e) (w 0x21e409180411432 0xdc03680310832 0x1a24163406d9282 0xe245054419836e)) (q (w 0x70c20c86a488ef 0x1b40048559006e 0x325c01885990472 0x7544798d3c80db) (w 0x5ec53844198062 0x8ec20c849382f2 0x7bc19781d513b2 0x5ec3e844198062)))) (q (q (q (w 0x22d22ccc1cb058e 0x1c443d88d2f05da 0x1ebc46186d28c9f 0x604327855d0e1e) (w 0x1d342ae874e8c9f 0x72c59b82c68cc3 0xcc4247469b8062 0xc443c8b3e8663)) (q (w 0x27a4534864e8d4b 0x198419881bd12ba 0x22ba198c42d091e 0xbb423d87af09e6) (w 0xcc441383111592 0xfdc68a888f088a 0x1a9438985570ab2 0x5ec2cc83170d36))) (q (q (w 0x72c163823b04ea 0x8743e48879138a 0x8e4036893d03de 0xcc65aa84190062) (w 0x1a0c176847d0f5d 0x1b9a20cc33b076a 0x347c20c8791151a 0x1f5c2c387651a86)) (q (w 0x1ac43ff88690d1e 0x9b405b81df12b6 0x242ab83f704e2 0x5dc11d8bc70fce) (w 0x7bc14b82c71782 0xc41198331127a 0x225220cc2331a7a 0x12ea247c0950ca6))))) (q (q (q (q (w 0xa9c2c286ed1196 0x1b7c19281ab125e 0x194c24786b90dde 0xc962448788854f) (w 0x1b43b2823b054d 0x7bc1fb85590aae 0x13d2153c4190662 0xcc4287448f8062)) (q (w 0x1b24192878c89eb 0x188c2c38a7b0eee 0x1c1a192c5530ffe 0x1c0438586bb0912) (w 0x13d42a983250c46 0xcc432983f700da 0xa9c389848f127a 0x120c27942a783de))) (q (q (w 0x18b465386850916 0x2164434883104ea 0x265c298865312b6 0x8a43ff85870fb6) (w 0xad411d81910266 0x70c602848f11e6 0x7bc1fb85590aae 0x106429883310ca6)) (q (w 0x8a601882a7127a 0xc960e4847b058d 0xb1c29781790b81 0x8ec08b81c9064a) (w 0x155c036893d0466 0x8e40f783f70ab2 0x31f223dc031054e 0x122e15382390466)))) (q (q (q (w 0x1e2c3a3845f0e11 0x306c601445f8aae 0x2ca440c880d15da 0x2ed413a845f0906) (w 0x72419287db058e 0x8cc08b823b02ca 0x188c2c3847b085a 0x20c433788590b0a)) (q (w 0x155c4ad85530ffe 0x194c0f783f70ab2 0x8e449e85310662 0x8a43898031054e) (w 0x13ca0b2c48b0832 0x9d4276891b1032 0xc9455d82c70e42 0x8cc08b823b0392))) (q (q (w 0x21a442c87d70c5a 0x5944ad86b11062 0x8e411487130916 0x24f42988653054e) (w 0x155c20c83310062 0x5960f783f70ab2 0x8a61568d6d058d 0x1e4c3dd823b0175)) (q (w 0x7bc1fb806d127a 0x8a408b40bb82ca 0x155c19880310176 0x8e457d823308ce) (w 0x188c54d80008177 0x154c17688311082 0x1e4c3c287b112b6 0x632114c7e70e9e))))))) (q (q (q (q (q (q (w 0x60ac800116ca 0x2fc07a83610769 0xbb4000873f0df6 0x1b9a000c2ed062a) (w 0x1d0438188170476 0x24f410e80010eee 0x134c1fb841900da 0x19bc43488310176)) (q (w 0x154c311884112b6 0x60f787ff0b0e 0xa9e11c83b7022d 0x1d1c5f48c4b0d9e) (w 0x8a411980310002 0xcc420c816509a6 0xfdc10e893d00da 0x1c2a000c0bb03de))) (q (q (w 0xa9a036c70f0aca 0x250400040bb8062 0x2fa46a340018662 0x664d80008453) (w 0x1edc3c284770de9 0x13d405d87a90f7a 0x8ec0b283f70662 0xc40e188f303de)) (q (w 0x1aa205dc0010e26 0x8cc430823b8fce 0x438982390176 0x10641988031127a) (w 0x23dc163400182ca 0x24f411d82af0c1a 0x59420c83310062 0xc60f780010466)))) (q (q (q (w 0x8cc018823918f9 0x250400440018002 0x1d32000c3310002 0x1da2004c7490aca) (w 0x4b438940318ad6 0x4b608c843e8177 0x2d9a000c23d0001 0xcec4d441658aae)) (q (w 0x1ffc312852e83df 0x112468787968467 0x21641338d2f02b2 0x2fa407885a51062) (w 0x155c34389e31106 0x2c741fc83f71612 0x8e6000871306b2 0x2c741fb8b090255))) (q (q (w 0x353a11dc00106b2 0x9d413d854f0902 0x16942c3866f0476 0xfe42ab871d17d6) (w 0xd6458e83f7145a 0x8e638982390002 0x1c2c382842f15a9 0x8ee13a827b1882)) (q (w 0x155c11d8c9304c9 0x175a11dc3f7145a 0x8ec34388830892 0x21a442c864b0ea2) (w 0x2fac2d287c31062 0x2c242ab871d17d2 0x8ee1fc83f70002 0x8f613e87eb100d))))) (q (q (q (q (w 0x99637380930e55 0x8e2153cad90bad 0x113a192c713009e 0x4bc22140f981f2) (w 0x29c1fb89a28663 0x14441b8436183f6 0x155c1dbc43b09c2 0x7ec05383610ab2)) (q (w 0xc841e5865e86c3 0x1d9c3ba876f0906 0x13ac69184450eda 0x2afc1fc84e11556) (w 0xfdc1b0815b168a 0x2e943f944198aae 0x15642ab811712fe 0x56c1988419145a))) (q (q (w 0x1da41fb855906c2 0xcc62ab84e907ee 0x15221b0c0cb1709 0x125c3f94419944e) (w 0x20fc192442f8ab2 0x153c1598173121e 0x15642ab84f9085e 0x8bc1db442f945a)) (q (w 0xede2ab85591502 0xedc282842f1839 0x138464783310ab2 0x155c19881fd0aae) (w 0x2ad43568a548663 0x10be0498576876f 0x10fe2ab822b09d1 0x13844bf851506e1)))) (q (q (q (w 0x3a411c44498aae 0x734389810b009e 0xfdc0dd817502e6 0x56c0448001145a) (w 0x1122074c3f70376 0xcc409c410b887e 0x23220bac1110216 0x3643f241cd8216)) (q (w 0xc8434b423986a6 0x1c4c11c8317099a 0x9d415b8353106a 0x32343438ca504d6) (w 0xfdc2ac8c83190a 0x42c1fc8c9b0662 0x16aa0e6c1cd0222 0x1e4a11cc5590e2a))) (q (q (w 0x1584537426b9656 0x2acc35342b784d6 0x133c28984e086a7 0x72c15b8353062e) (w 0x155c06c894910de 0x73405b82390ab2 0x5d41fc8c9b07ee 0x56c5e68834839b)) (q (w 0x15640888175039a 0x5d6085833107ee 0x5d4401824f03b9 0xfdc0ad85590322) (w 0x1e2416a8306839b 0x1844189807705b6 0xfc4c58c8115ca 0x1ffc41186250b0e)))))) (q (q (q (q (q (w 0x336c3f241dd8ac2 0x154a0eec56103ba 0x359c59c862310de 0x9ac36b803f0382) (w 0x35cc0ee4239822e 0x1da411cc5590472 0xfe464d8331039a 0x7361fb815b02ea)) (q (w 0x25fc44a839d10f9 0x92c0ca80d9006e 0x56c2ac8557037e 0x5d40e6811707ee) (w 0x15840498894839b 0xdc3ba86e30e4e 0x25fa15bc1bf032a 0xbb455a86ef1672))) (q (q (w 0x1ffc31286e70dda 0x21340cc88110ac2 0x1ffc2c385590aae 0xc1e02783f90ac2) (w 0x161c1a9c04f1021 0x158418387ff0dd6 0x74c59c43078eea 0xf2c1db873312fe)) (q (w 0x1cc439c804f05da 0x15642ab83070e56 0x45c15b871307f2 0x326c0858175039a) (w 0x1afa0e9c5590662 0xade395873919ca 0xadc0ee86f70de9 0x1ffc3f2858719b6)))) (q (q (q (w 0x1c4c11c89491942 0x45c0e982b7060e 0xfe464d833107ee 0x1da40e681750216) (w 0x51c08b410b87ee 0x223a085c1750216 0x44424b80e9128a 0x42c1988a2d0ab2)) (q (w 0x1b8c6ad877281d3 0x15645ab815b0ed2 0x232407483f71612 0x2aac46480e911ee) (w 0x3a62ab8d290216 0x181c4338b430f31 0x458480550b62 0x1c4c0a58b5680ab))) (q (q (w 0x156088855900aa 0x458985871969 0x73624d854e82eb 0x42c516805504ea) (w 0x155c08883f701d2 0x3104599894480ab 0x1d444598d4a83a7 0x5cc1928193006e)) (q (w 0xfe42ac82750566 0x77600083f71612 0x5f404480e70475 0x45c07481dd0a9e) (w 0xdc0858055145a 0x2262ab83f901aa 0x39c07280b306e1 0x20046a540b3945a))))) (q (q (q (q (w 0xdc06a80890166 0x155c2a7817d1612 0x42c02a811703ba 0x2261fc83f7145a) (w 0x2240c9815b04ad 0x5dc00083f70ab2 0x45c2ab81dd0a9e 0x42c02a8a2d03a6)) (q (w 0x6440ba87128113 0x5dc044808d02ca 0x15408b81dd0a9e 0x42c51685590aae) (w 0xf344e140559192 0x15664d80548113 0x24aa059caab0215 0x13a40ef87271566))) (q (q (w 0x23402a89150aae 0x2922073c14706e2 0x269439340e9809e 0x15448a80b30ee6) (w 0x138427584e903be 0x1ed20b2c0d90aae 0x44441e417595f2 0x2cc1fb83a302ca)) (q (w 0x7ec12a40e781ce 0x594662811682cb 0x5dc41a416582b6 0x331415181fb0a9e) (w 0x2cc0738165022e 0x155c198810b00aa 0x15651683f70ab2 0x2ce620817b1289)))) (q (q (q (w 0x3cc38980370289 0x225406484fa81cf 0x24c58089a712ce 0x155c5438cd28217) (w 0xa343a7405580aa 0x2c5a0b2c8830df6 0x1d421041d389fa 0x89c345836880eb)) (q (w 0x8e6050872e83bb 0x1d2211dc3210eb9 0xb4411c42578642 0x305a15bc36506c6) (w 0xc1e2018407063a 0x1542192c63b133d 0x36450b433198c6 0x10ec3b582c5084a))) (q (q (w 0x131c19943638eda 0x1dc4319833b06c6 0x106c20e80670ece 0x155428d851d0a3e) (w 0x15442a784eb0aae 0x190a033c17302ee 0xbb41d786751a22 0x14ec2ad84ab0e26)) (q (w 0x1d9c1f583c509d6 0xd8e206876d07ca 0x1cf406c8b470ea1 0x5dc0cc8bc5058a) (w 0x18cc19d836302e6 0x1dc41f28767081a 0xfac37f817315e2 0x152a1b1c06702ee))))))))) (q (q (q (q (q (q (q (q (w 0xcca1d1c5570a26 0x2a0a1dbc0d90392 0xc5c1db843f8b16 0x1dbc1b183a30842) (w 0x5dc2228199168a 0x2fb43b5436382e6 0x1d9c3b8876d0cca 0x148413843a3888a)) (q (w 0xede05b80c10e8e 0x2bc41e283630745 0x19c1f2817302ee 0xd8c28e847c86c7) (w 0x2bc43b8436382ee 0x2a5a1d1c17302ee 0x1be404b81e9115a 0x1b8a210c6d90e06))) (q (q (w 0x11263b387271156 0x93c28c84eb0842 0x19c1f283eb078a 0x1caa210c00106c6) (w 0x10841d1445f908a 0x9ec0cc87ce8843 0xfac37f80d90ea2 0x1d9a210c42100ce)) (q (w 0xeda23bc06707ca 0xec41d782ed08fa 0x406c895b10d2 0x14ec1e284770676) (w 0x5cc0bb80670a32 0xcec26e43b786c6 0x1bec381827104da 0xf941f583c5076e)))) (q (q (q (w 0xd8c28c853b09d6 0x1cf2033c17300ce 0xe8c2108067109e 0x20ea033c86b0eca) (w 0x1ba1b1c557020e 0x85a01ac06b006a 0x1bfc05f80ef011a 0x2b5c204840d07d6)) (q (w 0x3364138406b8f86 0x2fc06586fb00df 0x85e0a58557016e 0x17fc06c82bf0ea1) (w 0x1db2035c19900d6 0x1bfc23a80bf0f02 0xdc03580711abe 0xfac1e285590aae))) (q (q (w 0xd456b840d0816 0xd6206840b07d6 0x1db455f845703b1 0xfc4fe87810e7a) (w 0x66406c87510d8a 0xfac0454071817e 0x1c9432487228117 0x4641168add0df2)) (q (w 0x69c19b41d981b2 0x7640ca87130ea2 0x169c3e185830bfe 0x22c05a808d08f2) (w 0x10341fb85590eca 0xd456b80d90812 0x2e5a045c06b07d6 0x239426684cf092e))))) (q (q (q (q (w 0x1c4c06c8559057e 0x36420587510cb2 0x1564035808b0326 0xd601a8051006a) (w 0x14605f80cb0df5 0x18e4035c47f0991 0x15642ab86490bfe 0x1cf41d083eb078a)) (q (w 0x22e56b80d90ea2 0xf142ac8071099d 0x1c4a038c3a10816 0x34c03740b5977e) (w 0xfac1fa8557002a 0x122200ac0350116 0x16a43b5876f0c46 0x262c01f843b00e2))) (q (q (w 0x1d9400b86c502a6 0xe8405f83f70ab2 0x5601a8ad7002a 0x1aa00bcbe91a91) (w 0x2fc4b885a510d2 0x155c3b386ff0e4e 0xfac1e283f50ab2 0xfdc00a80010eca)) (q (w 0xb1c03388fc802b 0xd60008115055a 0xec432185ad01dd 0x439483c500d7) (w 0x2bda037c3f7002a 0x21a416983b30596 0x25c41c485a512aa 0x1bc19d87350de2)))) (q (q (q (w 0x540008765078a 0x7bc439406f87ee 0x1d941e2806f0f72 0x5410b82470002) (w 0xfac20688f307ee 0x22e35e874c80e3 0x83c2ab84e500e1 0x24143a040718432)) (q (w 0x1c0c272878f08be 0x155c107821900e2 0xfd41f580010eca 0x151c270407187ee) (w 0x408b824d11fa 0x102400a803500e2 0x22a069c557081a 0x14403787b90676))) (q (q (w 0xf1412688fd11f2 0x1d9c00087290eca 0xfac206801500e2 0x45c06983f707ea) (w 0x1024206803500e2 0x2fc37f4035802a 0x1d943b8833b00d6 0x1461f583c507ee)) (q (w 0x14449380950dc5 0x1461fa8767002a 0x13c53d8c110e01 0x2540ef896680df) (w 0x1b8c48a8c230e4e 0x24e4376407181b2 0x25432086e70db2 0xfdc3b289a70ffe)))))) (q (q (q (q (q (w 0x3641e283f5002e 0x22e1f58015006a 0x142069c4f91219 0x1c43b2415399a6) (w 0xd400a83f70116 0x150c03a401580a2 0x1024206855702a6 0x39a00ac40b002a)) (q (w 0x42c3784035996e 0x1d92028c7350f1e 0xaf2038c3f7136a 0x181c13d828f193a) (w 0x12e438940758b62 0x1cf42ac86ff00ea 0x107a03ac3f501b2 0x1d42045c0d91326))) (q (q (w 0x161c2b6407580ea 0x1e243d2879081cf 0x54e2ac85a08217 0x44c0e08b5703f9) (w 0x56423041a78222 0x1c4c3b3873d0eda 0x262c35f41a7834e 0x269c3ff80a10b0e)) (q (w 0x7be0ac8a4c83b3 0x7f2097c12f1501 0x155c03a82178002 0x169c2c18bda845b) (w 0x1cac5e58736851f 0x169c3188001051e 0x2b7422d812c857b 0x1cd43dc838904e6)))) (q (q (q (w 0x160c31882bd0f1e 0x9ce00089430b4e 0x2b441da830d01e9 0x1be419d82bd1356) (w 0x9cc381870d0e1e 0xa3c15842738002 0x9cc36e86f1066f 0xfd411680170eca)) (q (w 0x92c1fb80010e52 0x274a139c07500c6 0xcec4a78955061a 0x1d2c37d8b1f0e46) (w 0x18c13986df0e82 0x5c00083f70eca 0x1d412583f5045a 0x1c4126800884e7))) (q (q (w 0x92c1fa80170dbe 0x25a2038c27300ea 0x205c03686f903d2 0xfd43b2824d057a) (w 0xfdc000824b0e52 0x159412687b8857b 0x92c39487b3134e 0x1b721d0c3f70002)) (q (w 0x1c41d082bd066e 0x4125872904e6 0x8b41fa801700ea 0x18f41b0407187ee) (w 0x45a139c33b05fe 0x1d400a824506c6 0x9cc3b3407180e2 0x7a41fb876507ea))))) (q (q (q (q (w 0x28a431d836084e7 0xaf637588810f12 0xe1c022804b126d 0x212c35989d307a6) (w 0x1e3c38682ed122e 0x5c16882730de2 0x1ca43b2822d07ea 0x1c41fb80750002)) (q (w 0x9cc22182bc84e7 0xfd400b87650ab2 0x9ce116807107ee 0x2ac41b482d10f41) (w 0x7a419d85a70c62 0x1bb43d6878b1452 0x1d941fa801704e6 0xfdc03a80010e52))) (q (q (w 0x2582139c22d00e2 0x1b7439586f9064a 0x41fb876504e6 0x8b41fa801700ea) (w 0x9ce39e8c9b00e2 0x1ca41fa8017108d 0x1c41fb80750002 0x2582139c2730232)) (q (w 0x1be464d89430c76 0x1c4394873d04e6 0x1d40008017045a 0x1c61fb876507ea) (w 0x258403ac0011625 0x161c1fb876507ea 0x8b664d85a510d2 0x8b406580750e55)))) (q (q (q (w 0x1d9a03ac3f50b0e 0x9ce1fa822d8196 0x244215ec0010e4d 0x1d9403a827384e6) (w 0x23f203ac6e307ee 0x1d9217fc001055e 0x161c37183f704e6 0x310417f42738ffe)) (q (w 0x155c0e982af0202 0x36413941d3802a 0x1d6038807503a6 0x74e03a821d1191) (w 0x259c0f481e100a1 0x32cc1fa80d9043a 0x74c1fb876500ea 0x404574854c80a3))) (q (q (w 0x542ab8051055e 0x1d603a821d00e2 0x145464d88dd0845 0x404163854f0a9a) (w 0x14400a8557055e 0x14639e807500e2 0x20f203acc9b0e8d 0x74e03880510c1a)) (q (w 0x3960be80d501c9 0x1c402880fb07ea 0x5f62ab80150a9e 0x126a139c4911581) (w 0x45c1398481034e 0x153c2a6850102fa 0x155c00a83f50ab2 0x2ada0bec1d301b2))))))) (q (q (q (q (q (q (w 0x1d9c39e84e90196 0x74c06c855707ea 0x1db20d3c17d04ea 0x358c3b880cb0ebe) (w 0x10ac43487671936 0xfd4038817d03a6 0x5f61fb8765034e 0x25820d3c49b11a9)) (q (w 0x74e04680a10fde 0x21a139c3c10e55 0x3ec00a83f501aa 0x142043c07100a2) (w 0x394043817d1886 0x541fa85570a9e 0x356038805101f6 0x1c9a072c0d3022d))) (q (q (w 0x90406584eb067e 0x45c3b8873d121a 0x35413a82b301ca 0x21c0be839f0ece) (w 0xfdc3b2807100a2 0xcec4c6405187ea 0x364559889480e3 0xfdc1208729028e)) (q (w 0x144509811704a2 0x284c08b824d002a 0x269a043c051002a 0x326c0d340d583a6) (w 0x3962ab8015010e 0x5f62ab826d00a1 0x15340be85df0a01 0x21e0438557002a)))) (q (q (q (w 0x1ddc3c888f10dcd 0x8fc037417d81b2 0x142438987ff0b0e 0x1be0ff80d907ee) (w 0x155c037898901a9 0xfd4215886901b2 0x45c3b383f70eca 0x21c14f829b054a)) (q (w 0x115c07283f500a2 0x2844b3406f81ca 0x2454274872703be 0xfdc043c0d90eca) (w 0x14414d806f0aae 0x29ec51a86f881ab 0x1c4c0a384ca81cb 0x24aa0d3c037009e))) (q (q (w 0x45c0d38c9103be 0x155c06a854d09fa 0x28400a805100de 0x439383f70eca) (w 0x2c4c0738a7e81ab 0x39e02782ed0856 0xfdc03780d5010d 0xca2037c0510aae)) (q (w 0x1bc66281df03f6 0x27ea06ac01500a2 0x2edc30680d5010e 0x28445d283f507ee) (w 0x5402882a30a9e 0x1d9a00ac06f0aae 0x406c81df0c3e 0x8ac20c84eb11f6))))) (q (q (q (q (w 0x148400a82a304da 0x140429080150772 0x1462908419022a 0xfac1518521176d) (w 0x1e22028c05107ca 0x1e443c587770fe2 0x142043c78f00df 0x1dfa028c2a31782)) (q (w 0x1ecc3c687ab0c42 0x35606c8b150352 0xf620bac1750f39 0x69e202898f06fe) (w 0x45a0e9c2db0c25 0x34e62080d3042a 0x1d120fdc0551521 0x1cc2115c747084a))) (q (q (w 0xe043f4429f95e6 0x156441a815a8547 0xace0ac87f8854b 0x99a171c2e306a9) (w 0x25ac4e54267918e 0x34e05980d285ff 0xed2192c4eb16b5 0x1ea2194c33b0196)) (q (w 0xcde2388c730906 0xcfe3ff87e91705 0x7d6118815103e9 0x1ee43c885f90de5) (w 0x18d41b242318f06 0x2ac3e2893486ab 0x1bd456c891086c7 0x159c2b082e88743)))) (q (q (q (w 0x316c60c42e981b2 0xe8e0ac88090ff2 0x16cc62d85cf0851 0x67c0d28579021e) (w 0xe8e0ac8c030746 0xec63b8852303f9 0x1dbc3b681870ea1 0x24043d041878eea)) (q (w 0x7c60f88796876f 0x3cc077803b1849 0x2b8c0cc81528077 0xcd449043c18cfe) (w 0x299462a43d3879e 0x107e29088628813 0x184a210c1ab14b1 0x24743f483c7063a))) (q (q (w 0x1ffc4118a0313d6 0x269c03d83b488b7 0x1ee3ff8641018a 0x117e168838106cd) (w 0x289223bc4a51145 0x5240c8447b8642 0xcf404d86c28293 0x11f61078854867b)) (q (w 0x114025807b0afd 0x154c31182ed15c6 0x154c3118ae103a6 0x122650289ea83a7) (w 0x259a245c9831361 0x3644d389b104ba 0xf14365448f8572 0x12e626189ae8923)))))) (q (q (q (q (q (w 0x3ba261c0010ea1 0x209c57040cd819a 0x132e21288428993 0x236226ec9b90fa5) (w 0x9d4339854b0902 0xbb453c882f0c7e 0xf2442f44e582b2 0x2aac3b844f3878e)) (q (w 0xa0e0ac828289eb 0x7a40f081e70745 0x154c14185d30ce6 0x18c37743a38b62) (w 0x13e62b3856b0de6 0x1bd227dc8f315fd 0x1dc227cc56109f2 0xfc35f44fd8f9a))) (q (q (w 0x142601f86d48a0b 0x1c9c5a88cd104d9 0xa6c29087650002 0x1484000886c8a1f) (w 0x1cb2287c50f0536 0x1ba2288c7330ad6 0x108436444f989f2 0x213c47e44218f1a)) (q (w 0x45414d8001058e 0x4620889c8a2b 0x2aac50a453b8536 0x1e342b587868a8f) (w 0x159e2b384068adb 0xcec37383890f21 0x12522ccc36706d2 0x1afc398872302b2)))) (q (q (q (w 0x2a2a2d5c7130df2 0x20a403188e10ad6 0x15ac17445c18e26 0x1d0c2b08d2e85d3) (w 0x5640c080d90b82 0xe6c43545c18eda 0x52c08b85150baf 0x2aa4163886d03f2)) (q (w 0x37c290829b0a1e 0x27da0fcc0d90002 0x1dd228ac1f90732 0x17d42f245df9122) (w 0x48421285f5844a 0x1c9c5a280970ed6 0x36400083f10dc6 0x1db44fb85df073e))) (q (q (w 0xe7e0fc85150eca 0x17d228ac24d13ed 0x1b8c2128121012e 0x412787270ed6) (w 0x27dc5a283f101b2 0xe7c33281f90eda 0x1b5c2af86d0873f 0x7ac0f181548beb)) (q (w 0x894111811b023e 0x1ce42af873282ab 0x177a0f1c0d90002 0x26f20fcc1f9073e) (w 0x23da1cfc0d9138a 0x148414d82c7158a 0x3644e2839f10de 0xb1c4668a14873f))))) (q (q (q (q (w 0x225c290829b09fe 0x7e42e0839f1292 0x151a0fcc0d90002 0x225c290829b09fe) (w 0xe7e06c80011292 0x143a2a3c3990c65 0x3642afc01511fe 0x77c52887708bf3)) (q (w 0x149c3b8415582aa 0x183604986e28a4f 0x17e61cf85f90bbd 0x439985650e6d) (w 0x14ec24d461f81b2 0x7fc58384151342 0x14842878aa90436 0x17e43f3897d002a))) (q (q (w 0x364000839f020e 0x1db40ac873d03f2 0x1e542b087a88437 0x1bd42ae86f2873f) (w 0x105606c886f020e 0x88a29dc1070dc5 0x1db42c182c302aa 0x37e0fc80df01b2)) (q (w 0x37e06f85a71969 0x1bd20aac2bd01b1 0x1ba2161c86f14ea 0x21bc161856114ea) (w 0x8843fa80f08587 0x298c4468121009e 0x77c05b886d00aa 0xa6c55489ed00c6)))) (q (q (q (w 0x23429d82c30a42 0x37c05087650126 0x6040fc821b02aa 0x1b7a10dc0d90002) (w 0x24c10d85c1020e 0x7e40aa80d901be 0x36206fc76d02b2 0x13e406c41f9973a)) (q (w 0xba617487968437 0x13e63fc87cb1a39 0x439685610e71 0x72c18045c181b2) (w 0x1cda180c0d903a2 0x88a2fcc7390aba 0x6242e685830c1a 0xc042ef462d807a))) (q (q (w 0x36400088128c73 0x42eb88fc8c77 0x2da22ebc0d90a1e 0x41c084860d14b2) (w 0x66406c861f0bae 0x93c1cc8b068baf 0x143c55082130bae 0x364000863b0a42)) (q (w 0x18e400a830101be 0x148427f8a148427 0x80c46680d90002 0x41098897119a) (w 0x80e31c830101b2 0x84e00b88331a95 0x83c06c800103fd 0x17944208cc68603)))))))) (q (q (q (q (q (q (w 0x128c44681210442 0x13fe06c800110ee 0x13fc0fd850f1025 0x37c00080630602) (w 0x225a180c0d903be 0x418081ff1556 0x1bba180c0d9041e 0x18b401e81ab1492)) (q (w 0x1cac05b820a89ff 0x270453d898b0e46 0x40437c81090d7e 0x1c9a105c0d90002) (w 0x41c02786e31492 0x36400082c70602 0x17e2180c20303be 0x48c20a803d1492))) (q (q (w 0x175e06c81090002 0xa140f184ff0be9 0x36408381090bae 0x86c07485c083c7) (w 0xb1c0f1886f049e 0x77c18080d90406 0xa6c51c40e981be 0x80e06c800103c7)) (q (w 0x36400081e30bbd 0x134c0ff430181d2 0x84406c800107e2 0x7fe4fb830101d2) (w 0xc0606c80010bf1 0x36400081e303fd 0x80c07441ff81d2 0x484586839e8407)))) (q (q (q (w 0x9d412c85ed056a 0x1d3a27fc5c110de 0x1d922b0c7430ac2 0x24c05082c38586) (w 0x2c941cf881b011a 0x37c0c080d903f2 0x7fc2e080e903be 0xe7c592811683f3)) (q (w 0x17b427f81210556 0x80c2e081f90ac2 0x9d40ef80d9009e 0x7fc17480e90422) (w 0x40f1894883f3 0x3a40ff81f901b2 0x17bc2c18a9c81d3 0x78e09081e904c6))) (q (q (w 0xe7c090804f0aed 0x24c06f886f168a 0xb0a0fcc5c10436 0x161c2bb8a35011a) (w 0x2a4027818d0ba2 0x2d141cf812103f2 0x37c0c0886f0b82 0x7fe2aa85d883f3)) (q (w 0x5ec0f1888f0ee2 0x23cc18081170cc2 0x364083824b049e 0x9d40fc80e901be) (w 0x7fc4524203885a 0x22740f181510ee2 0x364000830104aa 0x1c9a0ffc0e901be))))) (q (q (q (q (w 0x40ff83f103c6 0x36413a81f901be 0x78e101873d042a 0x48c090803d085d) (w 0x7fe14284150602 0x78c14a82970bc1 0x1834112420381b2 0x1040c685cd0b06)) (q (w 0x1e6c09181210496 0x78c14b82030602 0x1e9a020c0df01b2 0x1daa0f1c7a90aba) (w 0x1064fb8041168a 0xf405e892505b9 0x36408488f28407 0x128c12784628423))) (q (q (w 0x5ec2498c2909a2 0xcbc06c8109022e 0x1060fc80410422 0x106020851501b1) (w 0x24c2bb81191a19 0x7fc18081e3007a 0x42414284150246 0x7e406f80d9058e)) (q (w 0x24c36f40418082 0x45c12380d88247 0x36402081cb03a2 0x72e27487708083) (w 0x3ba020c04113ed 0x15cc13141e3851e 0x143a0fcc1e91696 0x292a0fdc0d903f6)))) (q (q (q (w 0x27fc02041ff8a36 0x41c12a421181b2 0x85606c8001058e 0x7fe0ff80d900c6) (w 0x1b1437f84950e79 0x143c0ff819903aa 0x153c1f283eb0162 0x45a0eac51b01b2)) (q (w 0x125c28d80e913ba 0x10406f821103aa 0x7fe5f3804083ab 0x86e02082190a99) (w 0x2aa439e80c109c9 0x3643b687670dfe 0x150c060c04101d2 0x86c1e283e507d6))) (q (q (w 0x118a10dc2110082 0x86c2aa80331962 0x18c0c0800103fe 0x14020ffc04101b2) (w 0x154210dc54b149e 0xb1c10a84170432 0x18c10d8033098e 0x7fc0ea804101b2)) (q (w 0x18c10d42558422 0x53210dc0d90082 0x155403180011962 0x75406c81810436) (w 0x2fc40ff804104aa 0x3020a6c0d90082 0xf141f288f50a82 0x104157821100c6)))))) (q (q (q (q (q (w 0xbb42f840c181b2 0x1db43b3873d0dfe 0xa6c13a85490902 0x30406c8041055e) (w 0x40fe88d483ab 0x7542a280d900c6 0x30406c80410536 0x7540a8803283ab)) (q (w 0x75606c8041029a 0x161c37183530415 0x364083818d0ba2 0x82e1a986e283ff) (w 0x540608c6503a9 0xb1a060c0410422 0x9a0e8c0d903a2 0x79c45c802905e2))) (q (q (w 0x224c0ce822303c2 0x2ff43d087450e0e 0x48409d800111d6 0x160c2d281ff023e) (w 0x16a442081890b4e 0x544019826d0416 0x404084810701d2 0x3040aa81d101b2)) (q (w 0x13c1088041029a 0x54401986b701be 0x5340208211002a 0xbac33e402781b2) (w 0x10a42be8b1b08e6 0xa3c0f38121023e 0x24c524818d0b66 0x19bc420810f0af2)))) (q (q (q (w 0x6ac2d285a90dde 0x125416e816d04fe 0x4240368b690406 0x187c453800904de) (w 0x934125826d112e 0x9c07480df0276 0xb1c29885550ab2 0x7a4109402981b2)) (q (w 0x37c00b880f152a 0x12cc3994041804e 0x2aa400b8041101e 0xf9410a8aab0ee2) (w 0x4240854f18da 0xa401380e901be 0x4242ac855504de 0x107a014c0d9058e))) (q (q (w 0x6ac40785ab016e 0x36400087330d7e 0x9c07480df0302 0x47e55480d88183) (w 0x634176821f0841 0x19bc420821308e2 0x203c2d285a9152a 0x9c06f80171a96)) (q (w 0x155413780d08277 0x1b3a0a6c55901b2 0x210409d87ab0f82 0xa40608d4b0b52) (w 0x15642aa826f01be 0xb1c08f814d0212 0xc401380e901b2 0xa4013876e8053))))) (q (q (w 0x3062cb87708053 0x47e3a4856b0e85 0x384385856b0e09 0x2dc4bc80bd0ada) (w 0x1dc408f81e904d2 0xba444b8511119a 0x20c401385590002 0x37c0cc81890b96)) (w 0x36407480291552 0x1c3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1581239),(1,220453289410566),(2,6491079259500535909039777599635466),(4,1117024661466521658),(10,16980386015),(11,119859250954267),(12,53198934889711963091353740),(19,132506855677999),(20,626469901830047393183842033678),(21,916146359274931756155043266610),(23,76472675437226785036771473),(24,15033442417),(25,1139548710609158337),(26,10552596048988866813974),(29,1752057489169498129),(32,38884340902563233380958530620159811598),(40,1139534413333717165),(42,16309280983),(44,238059167342639),(47,12322934004627232448526),(49,139104932995265),(51,9335174021313803460781),(52,1035949972367810657),(53,414381199000289302),(54,1117024659453255708),(55,7261716727097430492021553269448794),(56,12618090917005437362231),(57,563003283695091741),(58,122608029614138),(61,70374851690515),(64,127242468005662085500534803),(67,7261716729515429759248802490753114),(68,576514084724760605),(69,73148646144801838861910042),(81,25993897478173524536410118),(82,118761685704857),(85,175930249584699),(88,133605495619799),(89,1139547611231649965),(90,132500883095598),(92,16040910894),(93,100616656707630),(96,139104932479090),(102,5800992002147725756342504712716294),(103,9150621010532305469537),(104,1126021967331672220),(105,1139547611231650008),(106,41875590804630882761886797407042543663),(108,1572993),(111,128651517878315),(112,626469901830209529367497138190),(113,34759827421229969580310534),(114,10552357351062059540494),(115,7084031659498214383642),(116,128654873993263),(118,12618090917005437362198),(123,74962256289212361784426593),(124,869290946961055897),(130,11806925119056243818592),(133,886440030015632504590749614167),(135,222104838832168),(143,1080987068354535482),(145,837753097467387927),(147,14462490573459618586630),(149,235304078811196),(150,15571148839),(151,127008559718569),(152,130857387352233),(155,8929260061856581927062),(159,891425031574052344718489616454),(162,129204361699470),(164,1071984816231407785),(169,14966718479),(170,1056822),(171,2515296122368783587787465577086982),(173,123160269013145),(177,32038674240282247750041606),(178,1135009371148263485),(184,1414190210337841178),(186,1117024664016584792),(190,931005870987166365753912754266),(193,130845172359183),(195,76171182126824891022270511),(209,4685689757393953524971057843757082),(211,1010265462251799771552684711965),(216,557129238669591931213530480695),(217,33851841631294956146851856),(222,34458333921665899053891631),(229,16778674290),(230,76473782543654718270832812),(233,38689574240776407430594636),(236,819734305609277466),(237,1121530463741853912),(238,26297162157928486757777430),(241,517946396431826966),(247,4722848401019082498074),(248,70730425165314363635752986),(249,34456525915544701768908806),(250,8597025012095827361942),(251,1126036812349235381),(252,2332742055024220779640721947050022),(253,1139544312360951937),(254,137455262449846),(256,1089973376687325334),(260,9150666051476381884584),(266,74961702697715875934699649),(267,137455262507194),(276,981886983817371675),(277,8634112156672665083962),(278,14630215707),(280,846825949201222249091968204888),(281,70730646931632088215584782),(284,1035927976699158551),(285,1080969470195408960),(286,619043466498354643795309977614),(299,1080966171660525626),(301,792375319292005981896594251817),(303,91276150149420264703877134),(306,981884784526180375),(307,316950433268979296791528030234),(309,1135035763588563019),(311,76473782516628172838543517),(313,981886985562406939),(321,38690238395604160391561263),(322,1121528813467213953),(327,1292596318933803030),(328,37478951172067865624117276),(334,1135039063265108140),(335,8634112154473641828406),(337,576527279267176528),(338,69521499773588983699013785),(339,104581381609640745281486940),(344,1288149352678916118),(345,91277847448039477437923375),(347,12618608874393092939858),(350,1581110),(352,4722848400468722704410),(356,216059672625224),(366,157234122432526),(368,15973834971),(369,230281330858954635311359008774),(375,15772475611),(377,1558304301049856011),(381,297140370178357800864439525423),(383,86441775171664486336675850),(387,15054128501592962113624),(402,1103450635766685788),(403,9150593984536695742522),(404,12765664862997775466555),(405,13577312604388663763017),(406,1414163272303001629),(408,626472924218550064532705214624),(411,7342856267819662037427588050796586),(414,104584702257691367991099411),(415,599230686903766729117231874070),(424,70376328011823),(425,157233854144537),(426,1932092624492707862),(427,9335174030658108874934),(430,9335065933273478963345),(432,1558304301049856059),(433,562999985562935318),(441,1121518367435595926),(458,114852565058373786924490781),(464,86447494243346119155220567),(465,38690238422652146703327279),(472,129205100003442),(475,9187532487238771097702),(478,1013431976647418013),(480,100953533748690493557661776),(489,4722929491653046231125),(492,1837521980522823709),(496,16980467887),(502,563008783400837149),(503,16711950551),(512,576487143736950822),(516,792320313167213510221227057158),(521,1116998270368219152),(524,1139548161054572717),(533,3408064),(538,15973810278),(540,11437499272096353927190),(543,576522881690370096),(544,127558852468911),(548,539796868861546428431692423197),(549,133603213631642),(551,869290946961080477),(555,16980517099),(557,1837539023221645337),(559,12618117938603604238358),(560,576520133112717354),(564,1396207701423775799),(571,1085463728604979342),(572,1288131758479073302),(573,68727060832285),(574,1040432131384664214),(580,29319734988387194905903110),(581,1842042624727851048),(582,37480722275694266527842348),(583,35738087776278),(584,7708226840056821498547662473748560),(590,106114953125934),(604,8892398124748231852207),(607,66526963794000),(609,1499200),(612,576519582283071558),(613,109412398879118454434881627),(620,921139219441970303187357958226),(622,1288151553715920913),(627,1121529913516171442),(633,1747449987975569480),(634,16980582514),(635,921139219441970303187357696050),(636,284758551638698822890219233322),(637,8781519470582597779616),(638,1032517555239932545706618224699),(641,1135044011537268952),(642,100065222246415),(644,136349106503695),(647,139102583791803),(659,16845856882),(663,100953940049995807582715918),(665,66528037314607),(667,1932092074401251350),(669,123708011454488),(671,11437499296285878313007),(675,1121520017173307478),(681,3473536),(687,1139547610023469243),(689,562999985562935310),(691,1585333595798175824),(692,9335178522158275690561),(695,576524531696025650),(696,213856219643910),(698,216055242899462),(700,213308745809960),(701,34456636623030742931537938),(702,222652312666118),(703,224851335921670),(704,224853617901608),(705,3449143),(706,3481969),(707,3514655),(708,3547451),(709,3383424),(711,216057524879400),(712,2269453),(713,3547409),(714,33853944816850376856010792),(715,139104933011634),(716,846825948315481241548315213846),(717,3514649),(718,19646963250823611354791942),(720,15973351439),(721,3023135),(726,3547423),(727,37478951172067315868303388),(728,3539072),(730,3187015),(731,3186983),(732,106114953126063),(733,3186987),(734,3357685765020355543055),(737,37480131907821365445066780),(738,32038231518424478720802822),(740,3383599),(743,4722830383870988599310),(745,3547439),(749,17531416866987303042629638),(750,175926223011888),(751,16913399937),(753,1139543211775844527),(756,3547447),(757,12765583798204147130397),(761,162181455118376),(766,68725987041368),(768,3088705),(769,10847144907794660253719),(770,85771570872335),(771,3547457),(772,3318091),(773,3099395317538511470598),(774,10200997911),(775,222656742391880),(776,68725987041360),(777,224306009833544),(778,4722776358269995270214),(779,179775788908616),(780,4722848424660730306640),(782,3383631),(783,136355549028406),(784,4722929496052166516823),(785,3481935),(786,3514703),(788,6936866361981906311838118422577222),(792,3449175),(793,14899937366),(794,3514711),(800,3514715),(802,222108463186019),(810,981863892194385942),(817,4722884429266077171738),(818,15101263958),(819,71939572589096243238862992),(823,3416427),(824,139104396075114),(825,3481963),(828,37783175050993310567456782),(829,138548129792015),(836,1071960626908471438),(839,3416435),(840,139104999973083),(846,9298276025712023183453),(847,16980386011),(848,1288079527045947421),(853,62128917282904),(855,576529479565672540),(856,3440768),(858,4722884453457749278807),(877,104580938887782971285930043),(894,623994323392752828322057257112),(907,1396172513025007638),(908,137455128527023),(909,1085494517749383337),(911,9187573055923462799541),(916,117659959230487),(991,12322934004627232448586),(993,3383583),(994,2629919),(995,576514084791599121),(999,70373106745392),(1001,19193315345),(1002,1004423119869763607),(1004,1008908577555570715),(1006,1035947773545725979),(1007,75566055066641744108584974),(1008,576509136654090295),(1009,70376865300568),(1010,70375254491216),(1012,70375254458448),(1014,4722884455657577693222),(1016,108203325485551235583762519),(1017,136355549921511),(1019,563012083009781840),(1020,11142297321521979711530),(1021,1288079524898250777),(1022,175929444278319),(1023,3506304),(1026,8855301932278463569979),(1027,157236270161934),(1028,11142315338119512449038),(1029,15772114990),(1032,157233853964302),(1033,12483739827),(1034,2629947),(1038,8043645211177990488091),(1039,106114416181401),(1041,3514721),(1042,37782510941179012280967216),(1043,2744448),(1045,2892123),(1046,86322065391674),(1048,3416379),(1050,8781686107067412504744),(1051,37480722275694266527842353),(1052,1080983763846643793),(1055,1071983717189550255),(1056,3481903),(1058,517961789863288861),(1059,30239120113686),(1062,4722830383871055749134),(1064,10552546536331604877359),(1065,1139516820342284448),(1067,9150593984536427307062),(1068,3416445),(1069,869297544232173721),(1070,139104060137653),(1071,213310893555784),(1074,139104194642139),(1076,3416411),(1078,1126032960367583414),(1080,16912490593),(1081,86447346507247450219020379),(1082,132506654728361),(1085,4722929486155488092219),(1086,14497275927),(1087,1071983717189542030),(1090,8486340029205837258813),(1091,9150666047630171045977),(1092,8634112177563386011744),(1093,33853797224871843798065196),(1097,1035930179346415643),(1098,8590114830),(1101,10552672619533012271151),(1102,136351657074840),(1103,70373106638865),(1104,3449203),(1108,8486484158686758821927),(1111,70376865202264),(1112,137451504312474),(1115,136355549864159),(1116,17833685210871661313736710),(1117,1918659564040838266886),(1118,1117024663614005338),(1119,11142315338119445266446),(1120,16644833409),(1122,4722884429816101527578),(1126,76473745663680669208248497),(1127,130853628919847),(1128,1139548159443116093),(1129,133606435176623),(1131,11585073225236054728730),(1133,14698602646),(1135,4722848401019082522671),(1137,1139544860908855483),(1138,1080943079768596527),(1139,170435509936150),(1140,869298093920854161),(1142,3449191),(1143,7084252354570109820987),(1145,106115020226720),(1152,136904701239465),(1155,137454927225047),(1156,1585329197751664657),(1157,1139544861244612796),(1160,157236001456153),(1161,856725237389530740534217719834),(1162,16308986039),(1164,127008559784111),(1165,68727597850712),(1166,70375254491224),(1167,576511335945879578),(1168,576519582350270546),(1169,3357685765020355543046),(1171,15101321302),(1174,175930249584669),(1176,13356005721448725102666),(1177,1121528813870252208),(1178,157236270161942),(1179,27506272503542194532073478),(1181,137454054760634),(1183,4722803380417380696078),(1184,16644964481),(1185,157234122432534),(1187,8855473083357954695207),(1189,38689205310399632647012378),(1190,8590319642),(1192,4722803380417380696086),(1193,1657386792527921249),(1195,193522167455817),(1196,576509136654090262),(1197,3408000),(1199,183623408468015),(1201,576493741612089370),(1202,576493191252230170),(1203,70372435574806),(1206,1396179112242405431),(1207,14899929177),(1208,157236001693722),(1209,13208413754460270772294),(1210,136905171460265),(1211,1842002485707882502),(1212,11585037213481465954351),(1213,1558296054712582203),(1216,170430141227058),(1218,3210111812980367835146),(1219,8855274888140710928435),(1221,19193348113),(1223,1585320401054597185),(1224,106114483200145),(1228,532528),(1229,186368428949510),(1230,103373709524536906742333462),(1231,1288079527045734425),(1232,1139540462862344379),(1235,8590147606),(1238,104576326562183575138156550),(1239,8892380108697233653935),(1240,8590467132),(1241,940873120095320660024565923891),(1243,15503646766),(1244,122060287959063),(1245,3357699280767241740306),(1246,16711688364),(1247,198463056855046),(1251,1558314196654506013),(1252,66497856865312223794495628),(1253,1837521980254511180),(1254,14462706768234112671750),(1255,7383693401798483610300883088785451),(1256,34457559077345613054541842),(1258,1139543759182545069),(1259,224851335962634),(1260,1085473625686147217),(1261,12619077197077225750535),(1263,183624683593798),(1264,15090940898555117887506),(1266,6937411063155642406598053234081868),(1267,1630361895557636173),(1268,16309379303),(1269,1837521980254421017),(1271,4722803382616403951638),(1272,136905506644149),(1273,68723839295536),(1274,1540287703315832914),(1275,16913465473),(1276,1657393389933232205),(1280,183623811121199),(1281,1585337444088897613),(1283,1540294300318351379),(1284,133606837936350),(1285,66528037625944),(1286,15090940903504061530135),(1287,9335178530961013350557),(1290,9224462011331243327668),(1291,576524531696156754),(1292,132502896615566),(1293,224307956056145),(1294,846816880043501910492797386774),(1295,33853797224871844402069553),(1297,1085498363892015185),(1301,1842129483596013582),(1303,1842034374364004401),(1304,13208413748962376736809),(1305,19194404878),(1306,157236001693710),(1307,1288079527045980215),(1309,8892402614601480773792),(1310,136905372844263),(1311,136905372786911),(1312,871585959133831136442225270871),(1313,13355924648406880313355),(1314,12618090910408166268950),(1315,12618090910408166268998),(1321,576517383058546710),(1322,193521630584924),(1323,57128644878783260614418486),(1325,224854087524358),(1326,175930249584693),(1327,1747432393037717551),(1328,222657211752454),(1331,28110587807869520008265734),(1333,1121528813870252205),(1334,1139543212379848891),(1337,238052857880624),(1339,70370489188366),(1340,1558304301117038618),(1341,157236269916174),(1342,11438053309408520585238),(1346,9150548933144977547322),(1348,130857387344046),(1351,133605361139894),(1352,139104530317534),(1353,139103993315503),(1355,111829918476942290041921591),(1356,1080983769819512859),(1358,1396179110363324454),(1359,16779190507),(1361,8486511180284925698087),(1362,213858702778378),(1363,30829600828698431366184966),(1364,139101174456498),(1365,16980582643),(1366,8590319638),(1367,1540279456911474743),(1370,1504264404458881038),(1372,17531121683048928624328710),(1373,931007081019916751987667042416),(1374,12765664862997775466522),(1375,15772115119),(1377,132502963740838),(1379,15973343401),(1381,1139548160652042413),(1382,75566645218362758362513550),(1383,619041957628850235604299104398),(1386,193521630584920),(1387,15101321306),(1388,1135026965348057115),(1389,8264979100320718872634),(1390,170430141227046),(1391,160950038792278780000107315206),(1392,1504261105521393734),(1393,1504261105521393678),(1395,2398342472199779450895),(1397,1135026963334570077),(1399,1139537714217705647),(1402,53199082463666751791022216),(1404,7584096344),(1406,76473487319180646523822262),(1408,576510784042360857),(1409,1013431976714305625),(1410,1013416031648350353),(1413,122607291908238),(1414,1121528813870096557),(1415,29319735037954828017942534),(1416,69521130482893446224986128),(1417,3506368),(1418,9298239982621621100591),(1420,16108036313),(1424,136345415245849),(1425,9150548930945954291766),(1427,138555244347506),(1428,14020088508102268911676),(1430,14899396694),(1431,1612345848116207654),(1432,122060488786013),(1434,1585329197751697425),(1437,137454457438383),(1438,1080963972637270070),(1440,1441220608355999797),(1442,16712081639),(1444,127005875363982),(1445,13208386729564038815782),(1446,10552672619533012271118),(1449,702640713217220636),(1451,8781474436785414463660),(1452,1071953480081793039),(1454,1135033558256771143),(1455,1071952929722081295),(1456,8302034753247350628509),(1457,4612194984015663169596),(1461,8707709976289488380049),(1466,16106922065),(1468,15503646895),(1470,9298285045013825806508),(1472,9150639029324163661929),(1476,9298122849998177460310),(1479,1630361895557619754),(1497,16779141295),(1498,777502516148493539412450148399),(1500,14899929111),(1501,1841985993033531402),(1503,132502896386190),(1505,130853629116560),(1511,5132063721132225743661129644015788),(1514,563016481593065532),(1517,1396179110363324438),(1518,70373710807054),(1520,70374851567630),(1521,70374851567633),(1524,119857236893723),(1528,139101174472872),(1529,1008926170479853643),(1530,66526963761232),(1531,130853696299047),(1532,1288061932712206361),(1533,8633913996085943459883),(1538,869298093920878737),(1539,1013416031648342161),(1543,1504258906229702670),(1547,1837537373954220104),(1552,1914089222441812010),(1554,213858971246598),(1555,563012083009732650),(1557,132503232192687),(1558,137453853433883),(1559,70375254491153),(1561,1288160347124260890),(1566,136902151078056),(1572,1693419988130340967),(1573,8590147601),(1576,157233853874183),(1577,767614100285683728870908674075),(1578,2176950012070290743302),(1580,8195009592078595304595239553302568),(1582,911232676960712175905661231149),(1586,139103120883931),(1588,6510092348),(1589,68725986828347),(1592,576519582752784426),(1594,157236270161967),(1596,157236001693713),(1599,136345952133207),(1601,122608097312922),(1602,1067475719784079514),(1604,1121498572064768054),(1605,1071953479478657070),(1609,16779206707),(1610,75566645218361657575718958),(1611,1425423),(1612,3320675157441081655311),(1613,1925343),(1615,9150639005139001606187),(1617,1121524415823511724),(1619,129207583088813),(1623,1071952930192629902),(1626,19193520150),(1627,157236001628185),(1629,37480131907820815689252892),(1631,4722803382617142648891),(1632,12282331289),(1641,16376553695),(1642,14967038042),(1645,9298140877039728304144),(1655,14315218390085811142728),(1656,136903627563161),(1657,70374851567638),(1658,12214525975),(1661,981902378725490711),(1663,166579971268622),(1664,576514084724908058),(1665,111829881506892948957519927),(1666,37782510950181813489213480),(1676,869297544030847121),(1677,104580717310647218790424634),(1688,122060220317785),(1691,16980533426),(1696,8855504605810728960144),(1701,1288149352678916110),(1707,122060219818007),(1714,8120705072),(1716,12322888965331752198158),(1720,1080995317913796655),(1721,9664471121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576589 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be412788110db1 0x4ee06c800100da 0x24391824f0245 0x622091c0d90002) (w 0x48c06f819919fe 0x161c013813b01e6 0x37c0cc81890ba2 0x9bc07480291552)) (q (w 0x156406c855501c2 0x72a014c0270bbe 0x9c2ef40e189ae 0xc6018876e8247) (w 0x552096c12d0319 0x1cf43b8826303d2 0x165c09685cb1062 0xa6c13a80e901be))) (q (q (w 0x12b406c80290246 0x35c2096c0270302 0xab40968ca3004e 0x36401481230552) (w 0xa602780271282 0x19bc23784b105f5 0x1fe421284f90b96 0x15ac3d141238a0e)) (q (w 0x409a412d8f2a 0x1174221818101b2 0x48c09680290876 0x3640748aa9023e) (w 0x37c0cc88cd0ee2 0x112439e411f804e 0xfac1cc86ff0eca 0xcc403383c507ca)))) (q (q (q (w 0xb140a58d4103ae 0x1dc400a80d90002 0x3a45548027119a 0x36408f824f0302) (w 0x7240e78c3c80cf 0x102033c0d900ce 0x540148865009e 0x19c16381010212)) (q (w 0x54548404181b2 0x19c020877080cf 0x241c28740418052 0xa406c80410a42) (w 0x1d92020c0270062 0x1043b640678a8e 0x10606c80010e4e 0x48409184b503f1))) (q (q (w 0x1dbc3b6873d0ed6 0xa6c13a802701be 0x2a240aa80d90082 0xa40c080d90002) (w 0x9c4a080e90182 0x772013c0270bbe 0xa604b82d10676 0x7a4090876700ce)) (q (w 0x177c3b8876b0d22 0x2a7c2748559094e 0x9c39e881308fe 0x10606c80010e4e) (w 0x10454f855f0bbd 0x1d92020c02701b2 0x7a409083ef0052 0x1cf43b387710ed6))))) (q (q (q (q (w 0x14ac29485231512 0x1c9c37180410aaa 0x9c0c080d90002 0x1062b286ee8053) (w 0x27dc2b286710edd 0x1bca033c4670ee6 0xa403340418082 0x19c0134029804e)) (q (w 0x9e06c8029049e 0x18c014c8710ed1 0x9c018802701b2 0x1402013c0271182) (w 0x364471821903f6 0x12a4252849a80cf 0x41c44e89a100ce 0x1c4c00088c1058e))) (q (q (w 0x732033c0d9004e 0x22742aa84a9094a 0x446082c7020e 0x30606c80270e26) (w 0x9c3898ac70429 0x211a06fc0c11182 0x400b87270c1a 0x242c0c8811901b2)) (q (w 0x19c06080df0432 0x1c4c1638101020e 0x19e46080d9004e 0x1294266853d0ab5) (w 0x1c4c1638417002a 0x230403380d9004e 0x7a469b87708183 0x160c11181df0012)))) (q (q (q (w 0xf9445e87fb0b4e 0x24c080806d00ce 0x36416381070082 0x2aa446080c10c3e) (w 0x169c2c1822303be 0x1b445e80930ff6 0xf94060861f0082 0xb1c083810100ce)) (q (w 0x2502004c8c101b2 0x9c3898009038a 0x6dc4de400981b2 0x36401387130012) (w 0x19e03180308083 0x22060c0d90012 0xa3c39e40df9556 0x1dc4127860d08f2))) (q (q (w 0x2400080df06ae 0x10416380c10202 0x364000872701b2 0x1b9c1478bf88083) (w 0x1cac38182650e82 0x1dc434880d90002 0x10400080df06ae 0x3641378009049e)) (q (w 0x1043b340c1802a 0x1d9a020c0c10a3e 0x10401840c18a3e 0xc606c800900c6) (w 0x2b2c06c89bd0011 0x1c4c01884a90a3a 0x9c24e4009804e 0xc606c80090552)))))) (q (q (q (q (q (w 0x10606c8bf10011 0x85a031c0d9049a 0x146c06c80090536 0x524019871881bf) (w 0x540138713094a 0xc606c80310082 0x1b430680bd03c5 0x92c00482af0062)) (q (w 0x1dc406c80630082 0x19c460803181be 0x439380d90062 0x2414d873d01b2) (w 0xc64fb800981b2 0x9c38981c50bbd 0x177a019c00901b2 0x2c3441a40418012))) (q (q (w 0x4163824d137a 0x1294019803101b2 0x9e01387130082 0x10401382850051) (w 0x1dc2004c0310012 0x24c29d40279926 0x247c35189b28053 0xc6004858b12c6)) (q (w 0xce535871f022d 0x108c1e2832519a5 0x154c31183c1062e 0x32bc66040418012) (w 0x164401640638ab2 0x5bc00d8057010a 0x36c29c8a5d066a 0xf544e387cf01ba)))) (q (q (q (w 0x1a8c2cf85ff051a 0x29ec4ad88690b16 0x26c3ff8587133e 0x6e00480bf134e) (w 0x1b6438980630d75 0x39c4c586f9006e 0x161c4b880f11222 0x392016c0090ffe)) (q (w 0x243ff85870896 0x74c16f861280af 0x6c17383b280c7 0x1e2c3d883d5017e) (w 0x256c43487090efa 0xfb43ba401b8012 0x19c496879280cf 0x162c2ff801507ea))) (q (q (w 0x18c4ce40678012 0x1ffc2c386b10c62 0xa2c0af40638012 0x18c24282bb08c2) (w 0x12c530857f0b8e 0x32402b80eb009e 0x2dc0658017018a 0x1c0c388802d07a6)) (q (w 0x17fc00d80670e02 0xfd402a87510b16 0x1c4a00dc009002a 0xb601b804f1692) (w 0x253200dcc9b0035 0x6e408b40578012 0x18643b64063837e 0x19943b38475086a))))) (q (q (q (q (w 0x15642ab84c7098a 0x24207831707ea 0x18643b540678666 0x13043b384750eda) (w 0xfd42ac855708b2 0xccc036c009062e 0x1d9420780150a06 0x2d14199408587ee)) (q (w 0x13c3338712817f 0x15643ff86250a5e 0x326c00483f707ea 0x90c12880bf062e) (w 0x11fc297406780ce 0xfd42ac8557006e 0x1db205fc31707ee 0x1d9c3ba847f0c42))) (q (q (w 0x541fa85590aae 0x1dc41fb87650012 0x326c020876c81b3 0xfd43b787670eea) (w 0x19c1978411002a 0x20fa033c40f01b2 0x186421a40d98ab2 0x1d9c270876d0a26)) (q (w 0xfd42ac85570cca 0x326c004840f062e 0xa8414b801a81b7 0x21606d80848037) (w 0x42ab829710d9 0x1ca41fa82b081bb 0x1ffc2c383f70002 0x93408b80dd1322)))) (q (q (q (w 0x2404280db00ce 0x2fc06c805281b7 0x5cc08882530c4a 0x37600487fe817f) (w 0x5cc06e80bf0031 0x66088841102f2 0x1bf205fc559195d 0xfdc1fa80bf16d6)) (q (w 0x2fe19780150932 0x126405f806102fd 0x21406d8019065e 0x2722030c067002a) (w 0x1bf403384110816 0x6403080650372 0xcbc00a83f707ea 0x11fc03380db010a))) (q (q (w 0x322a00cc5590aae 0x18942978037009e 0x52c5be89750ffe 0xcbc00c8117028e) (w 0xfd42ac8557010a 0x2418b801507ee 0x1edc310878c8033 0x1cc2030c0090f56)) (q (w 0x89439587390c42 0x1ac42c184430232 0x1ca43b285590ee2 0x2400a83f507ee) (w 0x2162ab84e280cb 0x19205fc009087d 0x127c0ed808508ea 0x542ac8557065e))))))) (q (q (q (q (q (q (w 0x19c11b820f022a 0xccc20780190432 0x86428c876500da 0x6620783f70032) (w 0x1d9c3628be30e79 0x1dc2032c00907ea 0xdec3b940678082 0xeb406283651246)) (q (w 0xb2c3588a770c62 0xc4467a800905a6 0xc5c3b287ff0c4a 0xc441d683690012) (w 0x18c42c3862501ea 0xfc67a86b10ffe 0xfdc3b280190d8a 0x1dc2036c009062e))) (q (q (w 0x1b456b408593d2 0x2afc44f871280db 0x188403286c50eda 0x543ba80090ee2) (w 0x1b448a806481b7 0x19406d8ad680cb 0x1b426183f70eca 0x155c23f823280cb)) (q (w 0xc5c1fb83f50ab2 0x1043d1406d8012 0xc5c00a86190f52 0x1941978411081e) (w 0x2e043d540418012 0x10ec0208c9b01b7 0xcbc00c8559088a 0x60c21b40df80ca)))) (q (q (q (w 0x1ac405f82d111da 0x326c11987ab0f42 0xfdc1fa85590082 0x37c032832f062e) (w 0x642ac87f30012 0x1e2a06fc065065e 0x11943fb8111053a 0x1e4c00c8317088a)) (q (w 0x194197878d002a 0x11fc3c540e587ea 0x10ec3c484470fee 0x1e443c9878d01ca) (w 0xfd42ac855701be 0xcbc00c8317002a 0x2cbc3d040df80ca 0xbb419b40e781b6))) (q (q (w 0x60c05f40e98012 0x21c07480db01ce 0xc5c1fb855900da 0x19cc35888ed0032) (w 0x1dc464d80610aa6 0xfd400a8065065e 0x6445b40878012 0x2e0206dc065065e)) (q (w 0x66425d80bf08d6 0x36c036808702a6 0x162c3408c9b00c2 0x541fa80df0ee2) (w 0x1941978019062e 0x1b61fb87650012 0x2419d84ed142d 0x1e9c3d48771010f))))) (q (q (q (q (w 0x6fc232843b0082 0x2b8c027871302a6 0x6418b85590c32 0x249c0368065065e) (w 0x2464d876d002a 0x39421d810a8083 0x1ac447680410f1a 0xcbc00c83f50ab2)) (q (w 0x24493806d00ca 0x1aba00cc009104e 0x10600483d1090e 0xc42032c0c50679) (w 0x1b60278a011376 0x2fe3b8851b03f9 0x1dc206dc5250ee1 0x13843b840df89c6))) (q (q (w 0x39e291877081cb 0xafa074c4d30a01 0x2420340f58012 0x47e00484028217) (w 0x142a091c51b0ee1 0x2425d412d8012 0x4ee00484b6826b 0x10120a4c0090a69)) (q (w 0x2415d414b8012 0x54600484bc829b 0x140a0aac0091129 0x2448e416f89a6) (w 0x5e648a877082e7 0x25420bfc00912cd 0x7dc3b8419d8012 0x726004894a837f)))) (q (q (q (w 0x18520e5c0090fc1 0x242c541cd8012 0x74600487e2839f 0x16c20e9c0090a19) (w 0x2435841d58012 0x76e004895a83af 0x24820eec0090aa5 0x244b241e18012)) (q (w 0x7de00489a683cf 0x1dc20fcc0090d69 0x134c09b41fb951e 0x7fe2698200826f) (w 0x1dc2100c0090fd1 0x243f6420393e2 0x83e00487e48417 0x2f3a108c00913dd))) (q (q (w 0x7f43b8421389a6 0x856004896283fb 0x237a10bc00917b9 0x243e742198012) (w 0x8ce0048c5c8437 0x32fa126c0090801 0x2442642538012 0x98e0048aac84ab)) (q (w 0x2902134c0091a01 0x24462426d8012 0x9fe2698aba84df 0x1dc2142ca090ee1) (w 0x24457428d91a6 0x3de00480f6851f 0x33ca095c0090255 0x2406742958012)))))) (q (q (q (q (q (w 0x68e00481a2819f 0x1dc214dc0090f8d 0x242e740b18162 0xa860048654853b) (w 0x280a0d8c0090361 0x2453942a98012 0xab6269886c8557 0x2bf215dc4d31429)) (q (w 0x2433142bf89a6 0xb160048c4a8587 0x1216fc0091601 0x2452940058012) (w 0xbae004862085d3 0x22217dc00918e1 0x2430c40898012 0xc960048a768603))) (q (q (w 0x2c42197c00912b1 0x2443d43318012 0xcd6004856e8667 0x275219bc4e70ee1) (w 0x2449f433d89a6 0x2ce059877086af 0x22a0ecc00903b1 0x244d8408b89a6)) (q (w 0x35626980d486d3 0x2f82160c0090581 0x1543b843998012 0xc1e004830680ab) (w 0x1dc20d3c009034d 0x240f7423d847a 0x7c600481f083df 0x30ba1a8c00906a1)))) (q (q (q (w 0x24133439f8012 0xeb6004845a84cf 0x1dc2118c4d30461 0x2420440d381a6) (w 0x24269833e8783 0xf4e00487de867f 0x122a03dc00900f5 0x2415143d58012)) (q (w 0xfb600484c88547 0xe8a141c0090505 0xcc3b840098012 0x6e00d87708067) (w 0x2e3a1d1c8050e91 0x109461043f1884a 0xe043c8440183ba 0x111c5a544038f0e))) (q (q (w 0x101e0fc8744880b 0x340c54e84310ed5 0x291c0eb88a10b06 0xddc09180dd0c6a) (w 0x7e439744098eca 0x30420384090246 0x48c290876506ee 0x18d41b2808d03fe)) (q (w 0x1d9419d837701ba 0x2c6421e80c10a42 0xa520ffc1230aaa 0x3042ab84079772) (w 0x7fe290873d03fe 0x10263a48af90e85 0x75a205c1e90581 0x37a207ca450c62))))) (q (q (q (q (w 0xf412a40df83be 0x1d34422870e807b 0x4b4300814c8823 0x105e325814a882b) (w 0x107e11186030441 0x108639183990e55 0x37a217c39b06e1 0x3e408b40df89d6)) (q (w 0x10c61bf892281f3 0x10d63c38a970e59 0x1bd221dc1cf0c95 0x1a743ce443d8bfa) (w 0x112619d8334887f 0x65a225c8b1022d 0x23bc3b141978956 0x21640ed445982ca))) (q (q (w 0x1134096445b9652 0x4ee18b813a88bb 0xf21dec3f50779 0xa64163403d8356) (w 0xa6629b80dc8357 0x59622c81650e75 0x56a163c1590539 0x266c1a3445987ee)) (q (w 0xba414c834900fe 0x7dc00e804b05a2 0xb8c057434782aa 0x13ea056c2fd015a) (w 0x9744c040af889e 0x3e212ec14d1222 0xcb207cc24b048a 0x2d7c07942e384f6)))) (q (q (q (w 0xcb630385ad01ea 0x3c2230c00103f5 0x2eea232c0450192 0x3144eb446b811e) (w 0x54c458806288df 0x24c0fb44738aae 0x1541fd44758dd2 0x11fe3e280f488f3)) (q (w 0xc640a5448581e2 0x514566844a890f 0xa543c341458952 0xd92225c1730e86) (w 0x17a456e448b94ce 0x12562ac8ac68927 0x1c9a0a3c1470329 0x9c1114497946a))) (q (q (w 0x155c12087290e4e 0x94402a81d70b06 0x126613187128447 0xdd224ec55703f9) (w 0x11c2b8449f80aa 0x8c5524047809a 0x297c023818d00ae 0x8846b28079040e)) (q (w 0x1ccc4a387b5044a 0x21040eb858306a2 0x1d92023c36903ba 0x5ac55c404d8706) (w 0x12b64d784ce8707 0xed400e89df0c15 0xdec4918217075e 0x2c2a1bdc33b070a)))))))) (q (q (q (q (q (q (q (w 0x2840aa80370272 0x4441fe815b0eca 0x45a02ac72700aa 0x56c1248055092a) (w 0xfd43b4405587fa 0xe161c085668223 0x1d943b982a30221 0xed60888d7307f2)) (q (w 0xff633d83df0c09 0xb744b882430a09 0xc8c3608495817a 0xbfc08544b196a6) (w 0xf6c37d80f1018e 0x52c1fe8b4d07be 0x4441fc87650962 0xbfe0ea85ad076a))) (q (q (w 0x15d40a0858d0025 0x31c04f805d00b6 0x262c3e9830500ee 0x1bec35d85c3007e) (w 0x164c2d680a9074a 0x52c17f853103aa 0x444085837906fe 0x2c3a009c3f90eca)) (q (w 0xb7404f809b008a 0xfc515405b9286 0xf7402d86c11396 0x1d94085814b0026) (w 0x7542d6811107f2 0x1aea009c1111ae6 0x322202dc6c1092a 0x16c01f8a3505ba)))) (q (q (q (w 0xed400986570b5a 0x1be202ec3f90eca 0x17401f8a350486 0x4c32b85ad00b6) (w 0x4e1fc8765076a 0xda202dc5ad03a9 0x54c16e405d84f6 0x37410d85870332)) (q (w 0x2a9427940a984f6 0xc740a0c4650223 0x37410081730b0e 0x13cc16d83ec85ff) (w 0xd2442f430587fe 0xc140a581e1063a 0x161c1548465154a 0x73c06e82ff0c96))) (q (q (w 0x1e243ca8abf0f42 0x1d941fc83f708b2 0x1ea21a4c72f0472 0xfec1dac01505d6) (w 0xf763d087890ef6 0xf7e02784730e25 0xc542ba831d1399 0x554312809d0622)) (q (w 0xde449143fd81ba 0x326c59d43ff86fe 0x1d741d1836888b3 0xcbc1858200892b) (w 0xb444ef820e8963 0x16fc4e581290632 0x12c258857d0afe 0x98c0fb8155018e))))) (q (q (q (q (w 0x72a094c0dd0c4a 0xf44211898506ee 0x2e3a1e7c3c5079e 0x5fa259c2ed139e) (w 0xd7206fc1d101be 0x35c114435d802a 0x51629581448453 0xd225ac5271675)) (q (w 0x97c2ee4035812a 0x181c2e980f104bf 0x12de58981d50b0e 0x301447980af0569) (w 0x2ac3a340af8386 0x105a15ac7b10eb6 0xde42e144178f86 0x83c4c789df06fe))) (q (q (w 0x73c32581dd0c46 0xc741068a1e8977 0x7441478c691332 0xe0c236428f8546) (w 0x272a1c1c2ed171e 0xd5225ec9e113be 0x7440bf80dd09aa 0xa543c841d1812e)) (q (w 0x26141e883ae8983 0xb445038c9887a3 0xbc452144c581da 0x57412d8ade898f) (w 0xb0c1cc85ff0bd2 0x1eac4cc81cf03aa 0x13cc022857084b7 0xf4e19083d28993)))) (q (q (q (w 0x201a268c39b014d 0x73220bc3cb082e 0x7e419d806507fe 0x190431a858705a2) (w 0xfa406841f981ba 0xb4410b43ff8772 0x134e4c38732842f 0x53226ac5ff01e9)) (q (w 0x44226bc8d7102a 0x161c411846512ae 0xce41c8860a8223 0x47c0a582f70042) (w 0x208c078897b0bd6 0x47e1e685870c82 0x179c0c881190441 0x222c096419183d2))) (q (q (w 0x13861e2856885ef 0x11ac0aa846f03ed 0x3742c38465075a 0x83a237c3f90ece) (w 0x189418c831105f2 0x12c2ed44e381ba 0x161c2328155052a 0x12c4d644e581ba)) (q (w 0xf2424444e781e2 0xb9c30b44e98122 0x1874189831105ae 0x244274814b0c96) (w 0xe342d6846501e6 0x254a173c3210726 0x6bc0d68455091a 0x19a407887c309aa)))))) (q (q (q (q (q (w 0x52c16483cb0756 0x1a341888ae30552 0xe3417386270cae 0x4d2173c3210726) (w 0x189c3468ae1091a 0x168c07741358556 0x15fc22a80c502a2 0xb5c09a810d08d6)) (q (w 0x27ac16485b50cd2 0xe341e583c909e6 0x12c02283210726 0x20ac4d6410d85ce) (w 0x2042d341358296 0x11ac07740818106 0x33c4371408388ca 0x32c39d415188de))) (q (q (w 0x133c3b742c98eaa 0x155c20c8cdb0372 0x45c1e2815b0ab2 0xc5c191823501d2) (w 0x118c1008af902e6 0x8fc052837716f2 0xfdc1fc847902b6 0x3a623786e302a2)) (q (w 0x5060fb814109cd 0x2c16d857109e5 0x3141d5830f0622 0x189466a815188ca) (w 0x83c10080dd0b0e 0x26640c182268373 0xb5e0ea85e903d2 0x136421388cf086d)))) (q (q (q (w 0xb6c172830f074e 0x1844279830512ae 0x15c432e869519aa 0x26401b80450afe) (w 0x6e40fb80f1013a 0x11bc371815b0ab2 0x192c1fb83f908f2 0x3743128587039e)) (q (w 0xd3c0eb88a111da 0xafa0dcc201041e 0xcd215fc3c514ae 0x1e41a0821511a2) (w 0x12c15f87230146 0x54439c81f701e2 0x6e4395861108ca 0x11e423780e90aae))) (q (q (w 0x8041fb835907f2 0xf1406e86250b0e 0x3a439341b9841e 0x54c1cc873c857f) (w 0x4540bd81770576 0x1c6c08b41158aae 0x5ee0e386c482ef 0xc5c0ad876f02ee)) (q (w 0x15640e084ac82ef 0x5dc3b78117062e 0xc8408a832302b6 0x44c2ac883482ef) (w 0x44e1fb815b038e 0x17a422184690e79 0x5dc2ac811303aa 0x11bc37182bf0372))))) (q (q (q (q (w 0x3a41fc83f708f2 0x54c03d83fc8577 0x161c232876d05da 0xe2c0b9415381ba) (w 0x54a172c85f05b7 0x44c21682bb157e 0xafc0bb815b038e 0xd6423786e30372)) (q (w 0xfe41fb847901d2 0x44e0dc83230d8a 0x11e407481150935 0x45608983f707f2) (w 0x1b8c0ad855708b1 0x45608a83f708de 0x54e5528cef05fd 0x35940b681b30e2e))) (q (q (w 0x4543ae87a3029a 0x81408987b5048a 0x1b8c0ad818102ee 0xc74190846f01d2) (w 0x17fc0dc83230632 0x11940ea85e9039e 0x11e415f80dd0b0e 0x54a089c3f707f2)) (q (w 0x45606e858708ca 0x15fc26482db0c25 0x5540fb804b018a 0xc7419087b5022a) (w 0x3742c384650632 0x71c0e2841282a7 0x44c0a984cd0332 0x11bc371815b0ab2)))) (q (q (q (w 0xafc0dc8323062e 0x5ec0ad411387ee 0x11bc37181b90646 0x24cc25c415387ee) (w 0x15640a984cd099e 0x44c0dc831702b6 0xfdc23780e90dc6 0x161c18e814081d3)) (q (w 0x1dba089c0dd0c82 0x3a60dc832101d2 0x9dc13c813d0365 0x5060a68d650442) (w 0x1da41fc80e90ecd 0x6a438940e987ee 0x5de049826282a7 0xdd20bdc0e906d5))) (q (q (w 0xf9c1dd41b981d2 0xafe1cd836c8577 0x63a16dc18f0e25 0xda2188c1990232) (w 0x26e40fb433584fa 0x4521b6c37701d2 0x73c32582950552 0xeae1bb8af8874f)) (q (w 0x272c1b382d90215 0x296a1fbc3db182e 0x233c11343f98096 0x7540aa85e9006e) (w 0x106606281f68827 0x4aa22ac0e907f5 0x3a43b244598c82 0x1b8c074804c88c7))))))) (q (q (q (q (q (q (w 0x77c0bf404d8ed2 0x25c23a80b71906 0x3252235c0e90ef2 0x55413180b7006e) (w 0x11be2ac855703ee 0x11e60748b210ec9 0x1124272809f0bb5 0x11e623c86e28893)) (q (w 0x12361c480950981 0x1ca400083350dc1 0xe8424686e7052a 0xfd40748a850eca) (w 0x3742c3804d002a 0x184c020827e891b 0x50c2228581099e 0xda4096819902da))) (q (q (w 0xe3c5c48b411332 0x1ddc3c28753072e 0x642ac87830dca 0x73c34c85ff002a) (w 0x106074804d07ea 0x55405b83df0a11 0x161c1c480951222 0x2d04224414381ba)) (q (w 0x1b84276806508ca 0x50c37986e70dea 0x5410e80010082 0x37432086350b0e) (w 0x123412c81cf0bfe 0xeba020c04d07ea 0xc3407f8143879e 0x1ef4439850900ca)))) (q (q (q (w 0x190431a85870f22 0xbac322427f81ba 0x1bd4530808701da 0x2c13f83890dce) (w 0x7dc2cc801d06b6 0x2c8c3b2872902aa 0x6406e86350082 0x3a402683f5002a)) (q (w 0x1d2043c2370083 0x1d0203ac29505d6 0xb2403a827f8156 0x161c0008911012a) (w 0xfd40e785ff01ba 0x3742c380150742 0x1d6231804d07ea 0x2541adc46f022d))) (q (q (w 0x10404380750482 0xf4203ac6e308c6 0xcec03282991246 0x244400e86410c6a) (w 0x55402580dd0b0e 0x21c5ed8740810f 0xfd40ea85e90e4e 0x541d080e90eca)) (q (w 0xfd406e85870e52 0x1d941be8387009a 0x22c2043c0e900ea 0x161c48843898aae) (w 0xe3e074876501ba 0x5dc1ad89010e25 0x1d9400a873916ba 0xd41db439781d2))))) (q (q (q (q (w 0xd6c07682eb0e26 0x37431a8587196e 0x1d9419d8299072e 0x51a01ac38901d2) (w 0xd6c38986c900c6 0xd439583530fa6 0x161c2ac8155006e 0x2dc1c483f501ba)) (q (w 0x1ca40208087071e 0xd602680e900ea 0x2dc38981450dd9 0x32d417586df006e) (w 0x1b7451b815503ee 0x161c01a86e70dea 0x1d43b2872901ba 0x1341fa801501d2))) (q (q (w 0xfc65786c0806b 0x98c0aa8713006e 0x8dc08b8559052a 0x118c04a80350446) (w 0xd1c3c4404188f2 0xfd4020876680c7 0x19c3a34041809a 0xa5400a874f0e92)) (q (w 0x7da033c377081a 0x1c8c3a481b1002e 0x2140338423052a 0x88c00c83770066) (w 0x286c3a4406787ea 0x15fc08c830f08ee 0xb4436084931246 0x1c4c01b803f0096)))) (q (q (q (w 0x18943a287230192 0x7dc20c826302aa 0x19c06e81d5052a 0x1244164406788c6) (w 0x97452d84231436 0x12c07f878d0f16 0x1a0435185e917d2 0xcc04285870bfe)) (q (w 0x7540fb81550542 0x1d0403180dd039e 0x10403387930e56 0x5400c8377012a) (w 0x88c231837d070e 0x11e4026803507ea 0x45c05b83888067 0x118c04a846f03ee))) (q (q (w 0x77c07040418446 0x11e40208032809b 0x2872019c6e3006a 0x18d4118872903a2) (w 0x74002403581ba 0x19e27081728083 0x1e7403ac4b102a9 0x161c2cd8004810f)) (q (w 0x130c0e785ff01ba 0x2544888155003a 0xcc23180dd0b0e 0x74403a872c81c3) (w 0x3843b28729010e 0x37a043c0e90066 0x21c01987730aae 0x37e2ab8b26810f)))))) (q (q (q (q (q (w 0x1d943938097010d 0x5f2043c0e901c2 0x43c9869909da 0x5401a840f039e) (w 0x21c1fa84630ee6 0x118c04a80e90066 0x25e174872e806b 0x542ab8035164d)) (q (w 0xbac3de4035810e 0x1b8a043c7910f5e 0x60c56e4035806a 0xa54214838281c3) (w 0x76c337807b05d2 0x18944ed858708ca 0x3fe17680dd0c6a 0x2c00e82fd0915))) (q (q (w 0x5540b9863505b2 0x1e1c06e832f03ee 0x1d5a0a2c40f067e 0x17fc00e8075000a) (w 0x7dc0aa859b0b0e 0x102002c0dd039e 0x5542cd85870bfe 0x1d5406e81cf03ee)) (q (w 0x51c1fa8004828f 0xcc2318095081e 0x51e2ab81be800b 0xfda0bec1870e25) (w 0x2b641d487870afe 0x1fc00e88230896 0xd9c00581f706ca 0x1fe0aa80dd0c6a)))) (q (q (q (w 0xb43898caf0661 0x55401b804f007e 0x51c08b80330ab2 0xb601a822301d2) (w 0x51e17480750f29 0x1423180950059 0x61e05b81f6805b 0x12c12e81f302fd)) (q (w 0x17fc2f482c9003a 0x7540fb81550b0e 0x1c9c04a80dd039e 0x1401a82050406) (w 0x2ca0d8c02d08c6 0x1fe225807f078a 0x802059c46b0e59 0x2c0598173015a))) (q (q (w 0x166c31a801d06ce 0xb406e81f702aa 0x88c0d8811700fe 0xd40028463012a) (w 0x104164400b8066 0x5542cd85870bfe 0xcc06e81cf03ee 0x9c2016c463012a)) (q (w 0x2c016801b030e 0x155c11181b1022e 0x118c04a8005006a 0x2e03a8768800b) (w 0x25400283f50066 0x239c196400588c6 0xf5c18e86288037 0x804318862313be))))) (q (q (q (q (w 0xb60eb81dd02e6 0x1d94394803300e9 0x143b480e90002 0x301c34489bc8083) (w 0x1f4c38980370d92 0x1cac2d6817702aa 0xcc2ac840f03aa 0x1ca41fa8765006a)) (q (w 0x1400080e90082 0x1d1c32d80fe80ff 0x98c0fb846f14c2 0x18c41b382d3052a) (w 0x13453e40ad83ae 0x24c2026c5590aae 0x1e2c0aa878d061a 0x1c9c02680ad0f26))) (q (q (w 0xd941238117168a 0x19bc2f4863106ce 0x2140ed81d503ae 0x1ca400a87650066) (w 0x88c002800101d2 0xd402083f500fe 0x11bc14a8744809b 0x91c08b82d100c6)) (q (w 0xd403f82230396 0x3a43948765012e 0x41fa804d0066 0x28ea002c041000a) (w 0x1437140338ab2 0x3c40128216800b 0xc744fa80e3008a 0x16b4318862313be)))) (q (q (q (w 0x7740b98201013e 0xb4417481d503ae 0x10601b8b48806b 0x30ac06c404d81e6) (w 0x23411f847d0412 0x136002815b009a 0x2662031cc7f08c5 0x17a42ac875701c2)) (q (w 0x3742c38a3503aa 0x13442b806300ff 0x3a423180dd0b0e 0x1448c815a809b) (w 0x18c67a807480c7 0x1fe03f872c812f 0x118c0268063012e 0x30944fc885e809b))) (q (q (w 0x1cf204bc7230e66 0x332056c19913e6 0x7a40f584d308f6 0x2b40ca8119044e) (w 0x15640b78445012e 0x3742c381cf0d02 0x7dc1d281d50bd2 0x1d940aa804b006e)) (q (w 0x16fa04bc77501d2 0xf1401740ad8afa 0x1ccc0548a550df2 0x192c00287230a0a) (w 0x7dc05b8155039e 0x45c585811915ba 0x7542f480050492 0x3a43b28155006e))))))))) (q (q (q (q (q (q (q (q (w 0x28fc0028251012e 0x1c945ed873a805f 0xbe0ea85e9005e 0xbc04bc389159d) (w 0x7dc0aa80b7006e 0x1412885590aae 0xc8425e8a54805f 0x28404d8a3f0e66)) (q (w 0xde41bf802f06be 0x37431281cf0c96 0x1da41bb80e90eca 0x3a4031815b07f6) (w 0x25a017c005009a 0x1e1a04bc5590aae 0x2c3b240b38fb2 0x1d9467a802f01d2))) (q (q (w 0x2f6a005c0e900c6 0x18e0ea802f8bd2 0x822066c4570ee9 0x215c01a40d98262) (w 0x55451a823901c3 0x10e207fc0dd0b0e 0x38439741318142 0x17a423b81190262)) (q (w 0x56c07f81d5006e 0x38600580e9000a 0x3fe3978c790d99 0x5be35f85051ad1) (w 0x284098811d0251 0x18942f480ff02de 0x3740ea80c30b0e 0xb5c51a40ff83b2)))) (q (q (q (w 0x15643ac872f0472 0x2792094c0dd0b0e 0x1efc52a832105f2 0x1d0c4b6872c8263) (w 0xd20b7c1d50bd2 0xd20bbc765064e 0x3a43b287730702 0x120c3c00b0ed6)) (q (w 0x61e0c381b18486 0xb446078a23086d 0xdc50c41bf8ab2 0x1da20e8c1bb037e) (w 0x4a43a24187830e 0x3fa094c0e90eca 0x3a43b2817701c2 0x38600581870252))) (q (q (w 0x71c2ac81391785 0x15640708251106a 0x61c005800502b6 0x3fe16b815481c3) (w 0x4e668187870faa 0x1cb444481db0d1e 0x156407087570e86 0x61c3b28c9b0016)) (q (w 0xdc04b40e181d2 0x161c0778155016e 0x1d9467a809781ba 0xe043b9825101d2) (w 0x3a43b2800502b6 0x51c01a834882ef 0x1d94005800502ee 0x38607480e1030e))))) (q (q (q (q (w 0x3a40c3807f0ec9 0x2be43d140e181c2 0x3fa0eec03502ef 0x1d743a487330142) (w 0x77e07487650ab2 0xbc4607804b0c15 0xc8409889df140e 0x4c652a82d10f7e)) (q (w 0xd41bc837f03be 0x192c0948455074a 0x37431a8625039e 0x61c3b2800b01c2) (w 0x4e43a1412981d2 0x4a43ab872d1112 0x2c0ed868f0ab2 0x3a40c387651936))) (q (q (w 0x4e612880968253 0x77e00283490f4e 0x4fc0928045137d 0x1ccc212820b146a) (w 0xb440988a070f56 0xe041bc837f03be 0x73c325800502b6 0x37431a86250b0e)) (q (w 0x23b422a83a50252 0x1d9464d80e103ae 0x77400580e9030e 0x3a43b2800b01c2) (w 0x140508138827f 0x56c3f8879d0273 0x1d940eb88ed000a 0x326c3cb812901d2)))) (q (q (q (w 0x3843cc800b0f2a 0x2e0c3813f0e5a 0x3860028c851981 0xb2404f8b410b39) (w 0x3843b28c9f15b2 0x6340cc8023099a 0x32d405b80770316 0x3a42ac8057009e)) (q (w 0x161c0e785ff0e26 0x4cc0ea85d301ba 0x15642218a3d0232 0x2c1fa80150032) (w 0xcec0e640e19936 0x1d1a094c79304d6 0x17fc13f82eb066a 0xb24045413f839e))) (q (q (w 0xf741688129027e 0xfd400a8c9b01d2 0x2fdc0e8408b8016 0x118c66081bb027f) (w 0x326c1ee80050ab2 0x75c47680dd0c4a 0x2c1fa80e901c2 0x321408c81f4830f)) (q (w 0x133c231808b037e 0x2341558199099a 0x13c65a80b70ea2 0x23b40c3871300ae) (w 0x7540eb85870c4a 0x156407083dd01ba 0x2c1fa801901d2 0xbac3ad408b9936)))))) (q (q (q (q (q (w 0x35458a87530eaa 0x7542e9804f0316 0x110c08c81330e26 0xfd400a80e90ab2) (w 0x356005808b1936 0x1ddc3c284cb0efd 0x90c03740e18efa 0x1bc265876c80df)) (q (w 0x3a40708061000a 0x75c47683f5002a 0x19bc07082d10252 0x35404583dd03b6) (w 0xfd400a8c9b01d2 0xd443a840618016 0x9cc017873c80df 0x2c1fa81d503ee))) (q (q (w 0x1843b28cf500c2 0x125a017cabf01d2 0xbc389808b809e 0x1843b280dd0b0e) (w 0x28dc3a7402f81d2 0x89206ac7930e72 0x28451a8d650306 0x1d942ac87390ec6)) (q (w 0x17a406e858701d2 0xbac39540e183aa 0x1c439c41298e62 0x22c3b240718f26) (w 0x240404b408b81d2 0x35407080a1010e 0x22c38980150e72 0x3a43b280dd0b0e)))) (q (q (q (w 0xbc005806107ea 0xbac51b8746810f 0x25c07f8740812f 0x25c405085590592) (w 0x3742c3802f0252 0x1843b2800b07ea 0x3ec0a1409781d2 0x19414c8709061a)) (q (w 0x1419d86a105d6 0x28432086350032 0x3742c38a35008a 0x6423986c88033) (w 0x25c43e980b7012e 0x1c4c09480a1146a 0xbc06e85870116 0x1843b2800b07ea))) (q (q (w 0x21c1da401981d2 0x643c987b100e2 0x37431a8015005e 0xfd407480610eca) (w 0x329c08b400b8016 0x14081824513b2 0x2bac0e4401990ea 0xcec396885708ae)) (q (w 0x3a400580010eca 0x78c56d806a805f 0x1d9419d802f0142 0x1d02017c01701d2) (w 0xbc3958cfb03c6 0x6455f8013002e 0x1407480f9168a 0x102200cc00b0002))))) (q (q (q (q (w 0x1bfc3938845064e 0x43b28005049e 0x12017c0e90016 0x2afc017406181f2) (w 0x66005801900c2 0x1d9447981c303b1 0x1408380e90002 0x1ae1fa80170016)) (q (w 0x6dc2d0805b1a95 0xfd42ac806b022e 0x2c002824b00c2 0x6655f801900d7) (w 0x42ab82970559 0x104442b40718016 0x10ec18b810b070a 0x93c12281170066))) (q (q (w 0x1d9400280130206 0x2c03087690002 0x207a009c0e910ea 0x21d4009803380e2) (w 0x12009c00b000a 0x45a043c00b048a 0xbc0388087025e 0x2c22a80610026)) (q (w 0x25e4b889128027 0x2c019c24b0065 0x5c04b40e1800a 0x3742c3864101c2) (w 0x6400983f500c2 0x3a400580010eca 0x6602d808a8027 0x4c00587130002)))) (q (q (q (w 0x71400082a48027 0x14125800502b6 0xba009c0130016 0x140ad800b01f2) (w 0x1c408b40138026 0x141258013010e 0x1c4a009c06b0016 0x2c00080130032)) (q (w 0x2e00580050066 0x4e2ac85e90035 0x2c2ab891903f9 0x5e200cc00502b6) (w 0x1f4c36a401b8016 0xbe06e82a30b0e 0x18941af85090625 0x37401782010546))) (q (q (w 0xbe07487651ae6 0x51c1c083470f4d 0x16e00c876a8067 0x15640e3813f16ad) (w 0x12ea035c0e90eca 0x1d84190833500ba 0xe941938381110e 0x16c035876505a2)) (q (w 0x37431281d711da 0x1154017823501d2 0x170a038c00502b6 0x1d241a5802d00ba) (w 0x27d44ab83190476 0x5d4100817315f2 0xe94168806b00e2 0x208c31a86250eca))))))) (q (q (q (q (q (q (w 0x11540eb88ed01ba 0x2c11a805b01d2 0x1da4017800502b6 0x255c18c8cba805f) (w 0x8040b982b7005a 0x215c39b82d10152 0x28411c87250e46 0x37401986351046)) (q (w 0x11543b283a50016 0xb6017801901d2 0x4e009863708bd 0x3a43b2802d00fd) (w 0xbe0d8802d805e 0xce00580550009 0xb60168019005e 0x1e5439687d5068d))) (q (q (w 0x2c017802d00ab 0x11540748765074a 0x17cc20f40198032 0x1409c815a805b) (w 0x1c9a017c0e90eca 0x64017805b8036 0x28344e5402f809a 0x16c00c404d8c4a)) (q (w 0x1d44009876a80b7 0x56c02d80a10ee6 0x3a40178765000a 0xbc01940138ed2) (w 0x15400980190036 0x11541d2800b005e 0x3a400c801b0eca 0x115400584608027)))) (q (q (q (w 0x40c42d40198026 0x4c002815b0386 0xbc21d826c805f 0x56c03080190a1e) (w 0x4c0748765000a 0x4c002824f0ed2 0x5400580de800b 0x12740d88005800a)) (q (w 0x284131400b8016 0x4e00d87650e4e 0x1c9c3b281390009 0x16074800b0036) (w 0x1c4c07480130015 0x32449b4005800a 0x1be4044872a8017 0xc241d940138e46))) (q (q (w 0x4c3964015841e 0x6602b87128027 0x161c078803710fd 0x255c08a401b81ba) (w 0x208c154874d0e46 0x2a94182402f81ba 0x1cdc3d7803385fe 0x15606e858708ca)) (q (w 0xbda02dc1e90281 0x44439c40618516 0x7dc00a843f0796 0x1ae06e858701e2) (w 0x1372038c0ab0f3d 0x9dc20a407f86ee 0x184c52f845309de 0x342bf85710cda))))) (q (q (q (q (w 0x3c4af40878342 0x3164304857d05ea 0x1d0a007c18d04c2 0x1ec2b8402f805e) (w 0x1194398885f05da 0x255c1d380dd0b0e 0xaa400a8055078e 0x3c402581f71046)) (q (w 0x2cb202ac0dd0b0e 0x21fc0658457012e 0x128c389808d006e 0x15c4348587000a) (w 0xa541cc842b01ba 0x1dd2044c73d0196 0x1d440e785ff0156 0x68a044c73d0112))) (q (q (w 0x33d41a2408b811a 0x1ec1a580030c56 0x25e176836114f2 0x1c4c43f80bf056a) (w 0xe6463a80370096 0x119439e80cb052a 0x75443485870c0e 0x214251842b01ba)) (q (w 0x135a044c7670112 0x22c1b140a984fa 0x1d92045c0cb04fa 0x37e04680a1093e) (w 0x3863a6891b0e9d 0x6a074c1c10e35 0x32c02b401b8956 0x1c4a083c71301ff)))) (q (q (q (w 0x15e200dc0570036 0x9dc00f81af154a 0x26641cc829504f2 0x1ed40f4821503ce) (w 0xbfa085c0cb0e6e 0x1dba088c3a70722 0x32c00d40898112 0x11a40cb41158e7a)) (q (w 0xe642f480370e4e 0x32c02b871303aa 0x4a63b381150e7a 0xa5206cc4ab01b1) (w 0x25bc0ce41118222 0x45608a8766825f 0x5fc20f809d0159 0x6b40d7807b0af6))) (q (q (w 0x35940a6853305da 0x181c3a687230e8e 0x7542d684650bd2 0x12c04b876c815b) (w 0x2b40658399052a 0x19040ea85ad08ca 0x21408a876701ba 0x216094842d0112)) (q (w 0x1c94044c0df0529 0x1cec3aa81290986 0x21c0074085810a 0x37431280c70186) (w 0x6840ea85d302aa 0x255c27180570336 0xc641ed814a801f 0x73c325800e812f)))))) (q (q (q (q (q (w 0x7542e9860704be 0x2f542ca8148801f 0x1e7c13e84ed1682 0x97c00781a10336) (w 0x7542e98607009e 0xffa007c1cf0d46 0x45629480ad800a 0x75410085ad00fd)) (q (w 0x1a3c007407f800a 0x182007c0570856 0xda434c83910512 0x1d3c27681cf01c2) (w 0x14a41e140618e9a 0x6bc0164129800a 0xa3a016c27904ee 0x25c4e541398702))) (q (q (w 0x7dc025864b14b6 0x4fe0aa8075039e 0x4e61c08af90271 0x50e25382e10109) (w 0x5540d681af15cd 0x2f5444d41479332 0x16245bc8713176a 0x52606e81d50b0e)) (q (w 0x14068851f07e5 0x1d2419084be81a3 0x2120adc74d0e86 0x31ac3ba40d181a2) (w 0x60e39e876902eb 0x60a070c32701c1 0x34604280d107d2 0x2140c1c51f07fd)))) (q (q (q (w 0x140c14187800a 0x4f40068aa68317 0x22fc06380c31012 0x3c00d804f04c6) (w 0x7542e9821d085a 0x1cf43b98b790e26 0x2140c584af074a 0x1c3c0f482e2801f)) (q (w 0x1ef20c6c74d0e6e 0x17fc3a681978156 0x1846b2419b839e 0xc8c03f40618e86) (w 0x2ac02d873880ff 0x31c061808680b7 0x98c45f805709c6 0x255c03f805b009e))) (q (q (w 0x160c0e7864b0bfe 0x35940ea85d303ae 0xad40cd806100e2 0x12bc042842d0316) (w 0x50c00781cf0bfe 0x38409c8070801f 0x3c3b2818b0336 0x21421681cf0bfe)) (q (w 0x13542e48188801f 0x1ed464f804f0352 0xd443a4405b8e26 0x1eac04388be80c3) (w 0x138c06380c30352 0x6c1318957096e 0x7542e9842d009e 0x1e62043c1cf0c96))))) (q (q (q (q (w 0x18404380e186a2 0x50c06c871300b6 0xa1c517405b801e 0x20b41df408787b2) (w 0x1d3c28f80870df6 0x35940a681af1a0a 0x1d0c3a4815b12ae 0x73c32585ff074a)) (q (w 0x15c20f4087800a 0x4f42bc85b7184a 0x2a7413c8277013a 0x134c6b2814d091e) (w 0x160c0e785ff0e66 0x25bc57c40d983ae 0x2be41c08765000a 0x53209cc42d01b2))) (q (q (w 0x14cc6b281e9005a 0x21c06c81390e5a 0x75c2ff85830ee6 0x10b4007805b039e) (w 0x3192007c0d1010a 0xe2c183402d800a 0x16e04b89570c26 0xb744a180451549)) (q (w 0x1d42043c5c310be 0x6a4155400f801e 0x236c3b240d18e26 0x36c1ff8b2681b3) (w 0x2140078139800a 0x5541fc81f6801f 0x62404e89768313 0xf9c0b281488317)))) (q (q (q (w 0x2140a1800f078a 0xeec05b801a8287 0x1404281870286 0xda20a1c0850272) (w 0x2141f383e502ca 0x2dc0544149801e 0x1a7c39387750776 0x3c04281490e7a)) (q (w 0x2cb2007c0050286 0x4e20a1c08d0142 0x3e3a88085001e 0x2163a08d1b0e85) (w 0x2af20a4c1f10f0d 0x1c8a0b2c78717e6 0x143a6874300d2 0x1e5c03487ae830f))) (q (q (w 0x1a43c3419b800a 0x67600289350f22 0x1ec236804b02ad 0x6e20abc399171e) (w 0x161c0ce81a1811a 0x14067419d81ba 0x5920d1c00f019f 0x19040cd81a30166)) (q (w 0x115c3b2800f01ba 0x1520b2c00f033a 0x594395872d04e6 0x115c06e8641030e) (w 0x5960028183001e 0x63402e81110e05 0x17fc10e8085020a 0x162406e8641039e)))))))) (q (q (q (q (q (q (w 0x59c2d7408583aa 0x5341f88a3102fe 0x1d14115802f1aca 0x8743a0874d0e8e) (w 0x75c47681cf0bfe 0x35c007842b0cde 0x32c02a4085810a 0x21a02ac0dd0c82)) (q (w 0x13bc01f839f09c6 0x1e24015814112ae 0x17fc10e80550f22 0x3742c381cf0c96) (w 0x7a40eb88a10b06 0x1e2c02782c68057 0x87402a802b0f12 0x21444c581408057))) (q (q (w 0x7a401580b30f3a 0x161c0e785ff010a 0x3c0eb858301ba 0x183c1ec84868057) (w 0x156143810f0b02 0xa44278820709b5 0x28c40b6838b00aa 0x35940a6895700ce)) (q (w 0x1d343a187450456 0x73c32585ff0a62 0x1560eb88a111da 0x49426380991175) (w 0x123c13b8279023a 0x1c240a68221084a 0x160c0e785ff0e0e 0xfa402e81e903ae)))) (q (q (q (w 0xac28f8055005a 0x59422b842b0cde 0xae2578531001e 0x11b44bd830302ad) (w 0xf1c41b8998805b 0x1d340ad895312ae 0x1a0432587490e86 0x1d143a08447039e)) (q (w 0x14c4007874d0e92 0x1cda02ac4670056 0x1a202ec00501ee 0xac02e8727000a) (w 0x42c3c8405d801e 0x3c401b818e80cf 0x464006813d18aa 0x664247827704f2))) (q (q (w 0x19c6b2814d0442 0x8740f480470e26 0x73c2ff802b00ba 0x75c2c180dd0b0e) (w 0xb441bd400d801e 0x11e04d833b13ea 0x23402381b90ec9 0x1e541cc82950096)) (q (w 0x189400687870f3a 0x3c06e86410c6a 0x3da023c055001b 0x1140784055800a) (w 0x11e08a804680bb 0x156015800f00a9 0x11c29880850e45 0x217a006c055001a))))) (q (q (q (q (w 0x279c03d85710672 0x2fcc2638361059a 0x1e1c06e86410292 0x25cc20280110f2e) (w 0x1d0c3ce87950f32 0x3444480b30f2e 0x10ac33781d711da 0x60c007802b008e)) (q (w 0x32c035400d800a 0xf52015c0dd0c82 0x1d14276805b08ba 0x1a64325874d0e9e) (w 0x11e007800d039e 0x1560e785ff032d 0x6cc2bc8c251315 0x9e4092813d0242))) (q (q (w 0x7a40a6822104ee 0x359405587a90e72 0x12bc02380cf00aa 0x3742c381cf0bfe) (w 0x3c00681d70b06 0x11c0388742808f 0x11e00681cf0bfe 0x13b40e786990259)) (q (w 0x1d3c3a28055888e 0x3c0ba874d0e92 0x1e7a033c047001a 0x1e743ca879900aa) (w 0x34007804700ce 0x15f401c80f0801b 0xec048808f0782 0xe608785790366)))) (q (q (q (w 0xb201dc60d17b5 0x1db43b3842505da 0x1904257876b0d3e 0x19bc066800d01ba) (w 0x1dd439e800f0856 0x11e5498712805b 0x15600283a30ffa 0x1bbc22688e50071)) (q (w 0xddc624812d06ba 0xfac2a6856909d6 0x1a642ff876b00aa 0x147406e8587039e) (w 0x266413c827704ea 0x3ec58185688073 0x9ec01c86ff07d6 0x4ea01cc0050a3a))) (q (q (w 0xe41b440558902 0x34007802d0ee6 0x4409340398e7a 0x1014212858f0866) (w 0x1c2422387fd035e 0x1542008c3a3110a 0xddc275841b00aa 0x1dac2238a0b1892)) (q (w 0xec00883eb0ede 0x73c34c86810bfe 0x9d40eb88ed0b06 0x266413c827704f6) (w 0x282c3b74011800a 0x3ec20e876b06ee 0x9ec00886ff07d6 0x1cf401c8369000a)))))) (q (q (q (q (w 0x3c0168773001a 0xcd439e400d8eea 0x363a8800d0023 0xc84016c15114a9) (w 0x156116873c8073 0x3402a80db0785 0x36202ac005016e 0x52033c08d0142)) (q (w 0x1a606e8641079a 0x1140d781ad15bd 0x1c6400c406b9332 0x6600680050246) (w 0x3c3b78c490ed5 0x39427581cf0d32 0x1dcc00c800d0246 0xf4a006c77500aa))) (q (q (w 0x44006400f800a 0x461b685fc801b 0x5fc0aa807d1931 0x15606d893a8033) (w 0x1d42038c2f31549 0x1f65a2800d801a 0x804042c0b308e9 0x2a6408940878e4e)) (q (w 0x1c035408f9072 0x1cb40a380918732 0x161c63a80608157 0xc8404740cd81ba) (w 0x2de4067cb3d011f 0x33641c80cd0e26 0x334059801b02dd 0x6e03e817b0eca)))) (q (q (q (w 0x1459d813303fd 0x1e640d4848481b3 0x1c4c5ba804f0166 0x3de00d807d01b2) (w 0x3dc393808f0109 0x6c03e800d073a 0x3428b801a810b 0x1e1c05587988037)) (q (w 0x90c374408f8e86 0x1c4c65a8095019a 0x1d9406e85870882 0x13ac21a8742812b) (w 0x75c4508519019a 0x512055c0950eca 0x2ac1bb87270142 0x6c0428765012a))) (w 0xdc07d001a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1581239),(1,220453289410566),(2,223),(4,4612194984013112729647),(5,27506272503542194532212742),(6,16644571322),(7,1126020310949961742),(8,968342645871697946),(9,8265123232007442366518),(10,12765583798754506653711),(11,119859250954267),(12,3320675172284555812886),(13,5132021625729912006574419873505345),(19,16778149939),(20,1013416029835419671),(21,623996741465770995360704716859),(22,7140235210873996126758907025162267),(23,74961665795221623067328535),(24,37783175028475312430604314),(25,32342344761926426892099594),(26,517970588506718295),(28,871610743514892105317249392667),(29,1396199455086567479),(30,508963386433069073),(32,127005875363855),(35,139103993315374),(38,129660873222887479601365015),(40,1139534413333717165),(42,123709756489842),(43,385050),(44,238059167342639),(45,1837662170403250273),(46,19193348107),(47,12322934004627232448526),(48,1080966169512853551),(49,63225878470678),(50,12766687287315840819219),(51,14697291799),(52,436899193580371983),(53,4169256927073421877254),(54,100948663637102303665053714),(55,12885827631),(56,117580801586356887660978199),(57,563003283695091741),(58,53332220239894),(61,6107512851),(62,132506654867642),(63,14429200401),(64,710602367484690443780088840211),(65,1842129483864424473),(67,67707889516604967598358608),(68,62678270173239),(69,69822218379274472909185083),(71,72543814300109757924245569),(72,4169374023962537156631),(75,193522435891277),(81,25993897478173524536410118),(82,118761685704857),(84,4612203968122623287322),(86,139104999923898),(87,623993718007379707186442928273),(88,121510666362994),(89,1008926175781453851),(90,132500883095598),(92,16040910894),(93,100616656707630),(95,139100704653426),(96,16980598874),(103,72543592795063481814229073),(104,238055945281601),(105,1139547609688113266),(106,86447494243346121168486487),(108,9335133492215759167663),(109,16846119026),(110,428),(111,7650861079),(112,1080987062314213423),(113,34759827421229969580310534),(114,16779214962),(115,16846250098),(116,1085494517749375145),(118,12618090917005437362198),(122,21475369008),(124,106114617417881),(127,6107389999),(131,11677687867),(134,163354313536536892450099339187118911389721),(135,222104838832168),(143,71282305730283684380924218947041116166),(145,16980598898),(148,15772377242),(149,28723126332),(150,206716307144808),(151,8191322695978608443414),(152,479174403896110729694646514368471424991304),(154,284755528881373899098230571014),(155,8486340044054076768371),(156,136354140209266),(159,563003285574213654),(161,14898618391),(163,508942495980642326),(165,193520556802128),(166,21475369020),(169,95665095450673),(170,180238),(177,32038674240282247750041606),(184,1414190210337841178),(185,6510313560),(187,1080990361252012120),(188,12550856818),(189,1769687),(190,76171182126824896189964347),(193,139103120875706),(196,27448008726),(197,224854087753738),(200,129363844141674156842770487),(208,1761303),(211,123323420545417065324355613),(213,869297544232173725),(220,1761430),(222,34458333921665899053891631),(229,48384350666807),(231,413),(233,206716307144792),(234,432),(235,420),(237,416),(238,8855473046523308867671),(240,58830046847058),(247,481918149437284378),(251,213014),(252,4243215061047237599238),(253,120409006981234),(256,6510280784),(263,6510313552),(264,436899746758737942),(265,5132063720527541265758797457358963),(267,56630687907854),(268,481918149437308975),(269,4362567728),(276,119859249913883),(277,8634112156672665083962),(281,111234457600773039487164461),(286,619007802780847642613046009870),(294,26391433527334),(297,436899747497435195),(298,463901001410535438),(299,1080966171660525626),(301,326709954495732064208324822131535488696326),(305,385046),(306,981884784526180375),(307,37783211921946417352228890),(308,53332421484570),(311,517946946456313882),(313,981886985562406939),(321,4612167936026800963631),(322,132506923548786),(326,129207515865202),(330,6107389974),(332,47834259308566),(333,53332488175633),(334,463901001343385614),(335,8634112154473641828406),(336,119856431587350),(339,104581381609640745281486940),(340,193520556793933),(344,1288149352678916118),(345,91277847448039477437923375),(349,1013431976647172250),(350,1581110),(351,1013431976378704022),(352,481917599077490714),(353,517946396431958042),(354,213009),(365,96768164479022),(366,157234122432526),(367,50031738937369),(368,15973834971),(370,14315218390086012469320),(371,19940712101628038555366531845845098510),(373,563013182521303127),(375,15772475611),(381,58830449360938),(383,436899197540032535),(384,481941791085092944),(386,14315155339691296514137),(387,1837662170403053656),(392,96216797290535),(402,1745010702),(403,9150593984536695742522),(404,12765664862997775466555),(405,13577312604388663763017),(409,563003285842878523),(410,8389140539),(411,1121524414883971186),(414,1139513522277163123),(425,157233854144537),(426,1932092624492707862),(427,436897547735482382),(441,1121518367435595926),(449,7342497225312351914061631659786246),(458,114852565058373786924490781),(460,6107389966),(469,14563549281),(470,224306882371609),(472,129205100003442),(478,123709756498077),(496,16980467887),(502,58829979648070),(503,16711950551),(510,252569087638516508125154099210),(511,1139548159578169530),(512,517973337956999210),(513,9150593986729276547159),(515,122060219834427),(516,1080987068354199610),(517,4243233054552609906714),(521,1071952922273005590),(523,4612122917624391098382),(524,6107086867),(528,981886985562406926),(533,3408064),(535,123709487784086),(536,240187873967672310616557764614),(542,9297843613625395904536),(543,9298276029017134923869),(551,869290946961080477),(555,16980517099),(556,23287308348),(557,563012083009683516),(560,120409476776050),(562,19193880587),(573,68727060832285),(575,19260776496),(580,29319734988387194905903110),(586,1080969476168712304),(587,157242377297934),(588,1425430),(601,901329760961728956335557140556),(602,1040453572264058994),(605,307038449514705753352933220380),(610,6936868841790956772222886811451407),(613,109412398879118454434881627),(616,1013429227599872151),(617,8855274924974552252467),(625,6510190606),(633,1747449987975569480),(634,16980582514),(635,921139219441970303187357696050),(638,1032517555239932545706618224699),(671,11437499296285878313007),(689,562999985562935310),(696,213856219643910),(700,213308745809960),(702,222652312666118),(703,224851335921670),(705,3449143),(706,3481969),(707,3514655),(708,3547451),(726,3547423),(732,106114953126063),(733,3186987),(734,3357685765020355543055),(737,37480131907821365445066780),(738,32038231518424478720802822),(745,3547439),(753,1139543211775844527),(766,68725987041368),(771,3547457),(774,10200997911),(776,68725987041360),(777,224306009833544),(786,3514703),(793,14899937366),(794,3514711),(800,3514715),(823,3416427),(828,37783175050993310567456782),(847,16980386011),(853,62128917282904),(877,104580938887782971285930043),(908,137455128527023),(993,3383583),(1001,19193315345),(1006,1035947773545725979),(1016,108203325485551235583762519),(1017,136355549921511),(1020,11142297321521979711530),(1028,11142315338119512449038),(1029,15772114990),(1038,8043645211177990488091),(1039,106114416181401),(1041,3514721),(1042,37782510941179012280967216),(1052,1080983763846643793),(1065,1139516820342284448),(1068,3416445),(1070,139104060137653),(1071,213310893555784),(1086,14497275927),(1097,1035930179346415643),(1104,3449203),(1108,8486484158686758821927),(1112,137451504312474),(1116,17833685210871661313736710),(1119,11142315338119445266446),(1131,11585073225236054728730),(1140,869298093920854161),(1142,3449191),(1145,106115020226720),(1156,1585329197751664657),(1160,157236001456153),(1178,157236270161942),(1179,27506272503542194532073478),(1187,8855473083357954695207),(1195,193522167455817),(1199,183623408468015),(1206,1396179112242405431),(1208,157236001693722),(1212,11585037213481465954351),(1218,3210111812980367835146),(1223,1585320401054597185),(1224,106114483200145),(1228,532528),(1243,15503646766),(1244,122060287959063),(1253,1837521980254511180),(1256,34457559077345613054541842),(1263,183624683593798),(1267,1630361895557636173),(1280,183623811121199),(1283,1540294300318351379),(1285,66528037625944),(1287,9335178530961013350557),(1292,132502896615566),(1303,1842034374364004401),(1304,13208413748962376736809),(1305,19194404878),(1306,157236001693710),(1315,12618090910408166268998),(1322,193521630584924),(1325,224854087524358),(1326,175930249584693),(1328,222657211752454),(1331,28110587807869520008265734),(1334,1139543212379848891),(1348,130857387344046),(1356,1080983769819512859),(1358,1396179110363324454),(1359,16779190507),(1361,8486511180284925698087),(1362,213858702778378),(1367,1540279456911474743),(1370,1504264404458881038),(1374,12765664862997775466522),(1377,132502963740838),(1386,193521630584920),(1388,1135026965348057115),(1393,1504261105521393678),(1399,1139537714217705647),(1402,53199082463666751791022216),(1404,7584096344),(1410,1013416031648350353),(1415,29319735037954828017942534),(1430,14899396694),(1432,122060488786013),(1434,1585329197751697425),(1437,137454457438383),(1442,16712081639),(1452,1071953480081793039),(1456,8302034753247350628509),(1457,4612194984015663169596),(1466,16106922065),(1468,15503646895),(1497,16779141295),(1500,14899929111),(1503,132502896386190),(1517,1396179110363324438),(1530,66526963761232),(1533,8633913996085943459883),(1547,1837537373954220104),(1554,213858971246598),(1555,563012083009732650),(1558,137453853433883),(1561,1288160347124260890),(1572,1693419988130340967),(1576,157233853874183),(1577,767614100285683728870908674075),(1594,157236270161967),(1611,1425423),(1612,3320675157441081655311),(1626,19193520150),(1661,981902378725490711),(1676,869297544030847121),(1688,122060220317785),(1707,122060219818007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576589 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xddc4c780590cad 0x3643898769000a 0xd7c500405982f6 0x161c65a86250402) (w 0x26dc070876501ba 0xf8a02cc059010b 0x3ac04ac64709c6 0x83c0a3818b069e)) (q (w 0x9cc06380cb0402 0x7b404040ab8452 0x15c40418a2f0682 0xf2427986130912) (w 0x1140258135021a 0x2061c982e7071a 0x5ec1bb839d010d 0x3403e801b00b2))) (q (q (w 0x1c8c01c89708107 0xe62043c7410e92 0x1cac03283290b7a 0x37432086350b0e) (w 0x25c40558a98819b 0x73c3258087019a 0xde406e86250b0e 0x1d94047820106fe)) (q (w 0x14c400d80590106 0x325c33c401b80fa 0x1edc3a4827d0116 0x3d202cc8390642) (w 0x2de40684083835e 0x1d241e5814b0cae 0x325a043c7410e9e 0x1e343db84170116)))) (q (q (q (w 0x1060208356819b 0xddc04080a50de9 0x10b4283808b0082 0x31d2020c0cb06b2) (w 0x10438981a908fe 0x21404380cd0ece 0x1cca020c76900b2 0x2a643db87490152)) (q (w 0x206308874e80b3 0x2440fb40858e82 0xcd43c9873915b2 0x23c0678059010a) (w 0x1f4006801b0082 0x8f407387aa8037 0x22c389804f037a 0x10610e842d0f6e))) (q (q (w 0x16641c82570642 0x1dd404581531049 0x1643b3873d0082 0x1f400d84f50ed2) (w 0xcd43db4041801a 0x53202cc2570642 0x2984335810f0466 0x12c628408594ba)) (q (w 0x21406f8210810f 0x16b42c28083010e 0x52c32b86510c0e 0x1d3c3a487230796) (w 0x32c0974083885a 0xdcc37a4085800a 0x1844042808d0126 0x2840a34085800a))))) (q (q (q (q (w 0x18443db80850eca 0x16428380830e4e 0x1f400d876709ea 0x1cb202cc041001a) (w 0x1643a187870112 0x257a00dc01b0082 0x16ec2b8815f05aa 0x11b4259816b0cee)) (q (w 0xbec33782a908ca 0x1ec32585870c4a 0x73c06e82ed0856 0x1063a2822b0e8e) (w 0x8dc1208a19022d 0xe6402b80370e26 0x14c422b80410196 0x18ca02cc00d095e))) (q (q (w 0xddc06e863501da 0x7e2041c0050bfa 0x20c0bd8765013e 0x1d143a785fd06ee) (w 0x9f41e580308107 0x16404180cb0eea 0x16627a87748063 0x18cc1ba822f066d)) (q (w 0x1b140e384cf1586 0x2160028765094a 0x214389804f0ac5 0x2161e580cb0536) (w 0x52c044c8230255 0xccc1e58085062e 0xc439e805904fa 0xc63b3800d0036)))) (q (q (q (w 0x184403080470e9d 0xa52023c00504ae 0x1edc19082011aae 0x295202cc00507c2) (w 0xcd402c40618112 0x16602380ff0e26 0xb5403d84650ae1 0x83c1768587060a)) (q (w 0x1d1c06e820107da 0x24d2042c74504ae 0x22600287c31772 0x1640428005080d) (w 0x291a02cc0310036 0x26c4c2857f1396 0x9a41e38021000e 0x94c19482950732))) (q (q (w 0x190431a80470196 0xb3c523404781ba 0x15fc30989cb02ee 0xf1c01080070136) (w 0xca414a839904d2 0x11c04280cb04a6 0x1d9406e86350c82 0x11e018801b00b2)) (q (w 0x5ec3b2837f0261 0xddc1a786250c6a 0x80410780dd0c96 0x1e2441c878d039e) (w 0x11e018801b008e 0x52a02cc3e10ee9 0x9f41e584fd0c9a 0x41c0738b7500b2)))))) (q (q (q (q (q (w 0xa540268af880b3 0xccc3db832101ba 0x1cf2026c2530792 0x166023803100b2) (w 0x20612b84f50101 0x192c56a837702f5 0x1b6a042c7b70112 0x9f41e5806108b2)) (q (w 0x18604084f5010a 0x1843b284f50099 0xc400680590102 0xc63b48767008e) (w 0x11e18f831b126d 0x882026c0830e81 0x1c4c0f489990622 0xdc00880570e72))) (q (q (w 0x75c2c183990196 0x18619a879280b3 0xcd406a80590ec9 0x161c22b804d00c2) (w 0x26e43b2405981ba 0xe44b8837703ee 0x1d043a487230812 0x18942c381cf0c96)) (q (w 0x2be201cc00501ba 0x23402c876f1a62 0x3c2030c005052a 0x1e34043806b0156) (w 0x161c19a88390e56 0x26c218408181ba 0x1d9455e81dd06f2 0xe640658061000e)))) (q (q (q (w 0x16401c8081052a 0xc400d80dd0c82 0x16401883b080b3 0x104298804c80b3) (w 0xbfa020c4af0e82 0x9e42e38161060a 0x235c04c8aa50afa 0x31d423280150586)) (q (w 0xa541cc80070e4e 0x37432085870196 0x1d9c02081d50b12 0x9e4035825a802b) (w 0x7542c4872711ae 0xe6414a80070196 0x2341b88cfa8083 0x1e34100814706ee))) (q (q (w 0xe402088390e56 0x164018801b002a 0xa9c2328032802b 0x161c32087b10e72) (w 0x13d406e82950022 0x35200dc73d0196 0xccc06e858709ea 0x1d9c39e801b0eca)) (q (w 0xc40068059002a 0x140c180158ed2 0xc617780148037 0x6c0188b7902f9) (w 0x5ca018c07d0e7a 0x296c59880339396 0x554078809f016e 0x1406e858709c6))))) (q (q (q (q (w 0xcc503857e8073 0x18d410783190616 0xce022804b01ba 0xd2020c3350f51) (w 0x281c2bf804d9396 0xcc02082d113be 0x189401c804b008a 0x132019c0dd0c6a)) (q (w 0x554078809f14b6 0xe606e858709c6 0x13406b83190975 0x12ea020c2d1092a) (w 0x192c0208321034e 0x132020c2d1039e 0x1142bf8041012e 0xb4450380390096))) (q (q (w 0x37431a81cf0c96 0x2340c483068073 0x1dd43198b2d06ee 0x73c32585e30066) (w 0x18ca019c0050e7a 0x1cf401c876f0756 0x23409b4039800a 0xe4019871304c6)) (q (w 0xc400a83a50ed6 0xce00287188063 0xf1413e8b630ed9 0xffc3b787751766) (w 0x36c019873d0772 0xce00280150062 0xf140ac827d04cd 0x1db43ba84eb016e)))) (q (q (q (w 0xffc007876f153e 0x1cf407283c30772 0x36c0198713009e 0x1da400280150062) (w 0x6600c81f68063 0x15fc0718319034d 0x281c14c8045098a 0x28d44b8808706fe)) (q (w 0x1c8c01a82d10142 0x161c0e7864b0e8a 0x25b2019c0dd0c6a 0x29a01cc1d70b06) (w 0x141ba836b073a 0x296c02e857e8083 0x4fc4e58a07013e 0x1ce401a82d1012e))) (q (q (w 0x73c32580390e5e 0xcc06e86350b0e 0x1f400d80410eca 0x252019c031001a) (w 0xc40204035869e 0x11ec00c404d801a 0xe4050874f0e92 0xe9402687650e4e)) (q (w 0x6c0198031002a 0xc40fd80148033 0xe6c01d40158032 0xac200cc1d70b06) (w 0x6e20e8b610052 0x660bd80190e79 0x284014c0630e79 0x439380190eca))))))) (q (q (q (q (q (q (w 0x6e002801a8033 0x2ba018c2df0ecd 0x12ac59d86c10246 0x1c4c0808031089e) (w 0x18341a987d30562 0x161c00d839b0dc6 0x1400c80b101ba 0x2bc15086c08037)) (q (w 0x12ac59d844f0246 0x32d408087d30e26 0x3740fb8587002e 0x6400d87650142) (w 0x6e0008727000a 0x6600d801900a9 0x1d9a00dc0410ec9 0x3742c38031926a))) (q (q (w 0x99421e86e88067 0xdbc01cc377073a 0xcc04680930077 0x6400084f50e7a) (w 0xaa4587404d800a 0x1d0403a80870832 0x2cc00e864b0b0e 0x7dc0e780dd0066)) (q (w 0x1343b280a102aa 0xcc39e401d8032 0x62c52d805c809b 0xac3c8879300b6) (w 0x3742c381cf0c96 0x1360d0804c8057 0xa543c3840300e9 0xc9c03a874280ab)))) (q (q (q (w 0x1343b280a100aa 0x7615e8019003a 0x1404680010075 0x16e410282928077) (w 0x2a940c980690bee 0x1c4c0b484ab0ed2 0x31d4161826f006e 0xae4065839908ca)) (q (w 0x13629880dd0b0e 0x401980a10035 0xeb412786de8037 0x161c23284190afe) (w 0x34c43b2403381ba 0xcc04680a105fe 0x6c3a18741010e 0x1406e85870032))) (q (q (w 0x13401587688037 0x207a019c09d0002 0x136081824b10a6 0x184c1c584ef03a5) (w 0x13c02b84e314b6 0x1fc364804d0e26 0x1e1c13289570056 0x2743b280330f22)) (q (w 0x6400080630142 0x740e786990c96 0x13cc172401d8036 0x119401784190ae2) (w 0x1d044ab82a9010e 0x6c00e874d0e86 0x73c06e864b0b0e 0x439380190002))))) (q (q (q (q (w 0x29541a783e28037 0x5b40da800915f2 0x86445f88090236 0x191c2ea83fd05ea) (w 0x296c61280c70c36 0x13c02b84e305ba 0xa40028142803b 0x1ba2014c01b0272)) (q (w 0x2ba015c00506e6 0xbe36280fd1322 0xdcc37a80730db1 0x142558aef005e) (w 0xbc00e8712805f 0xe9421682b903d2 0x7542e981cf0c96 0x1fc06e8587010e))) (q (q (w 0xdcc36f401d8eca 0x24c3b2802b003a 0x6404680a10132 0x7600280290036) (w 0x2d14269847b1931 0x65408c822703d6 0x2f6c360874f0386 0x1c4c2558aef0ed2)) (q (w 0x7dc13187d3006e 0x64000801d02aa 0x3742c3801b074a 0x1401481d70b06) (w 0x64230801a8033 0x3e400b4019857a 0x2abc17c8a668037 0x72c35582cb05a6)))) (q (q (q (w 0xde401280dd0c6a 0x18940628ab500da 0x7605080dd064a 0x1ccc5fd8c270e71) (w 0x1ea2012c29f0e62 0x102c62981210506 0x160c0ac802503d2 0x960ea85d303ae)) (q (w 0x1be428f83e9141d 0x13c20082dd0902 0xa60ac80010e5e 0x5dc52a804f0069) (w 0x2a8c4a381210316 0x102c62980bd018e 0x192c0ac802903d2 0x160c06e8587039e))) (q (q (w 0x14c40ea85d303ae 0x400c876d004a 0x15f42fd4029874a 0x10c03c81e50526) (w 0x25e40f781710092 0x108420080d7052a 0x1cbc009872b04e6 0x7542c481590572)) (q (w 0x314a009c0190002 0x7a420589791152 0x9429880290026 0x7542c185d30b12) (w 0x56400c800103ae 0x67c45c40138eda 0x4c0fd4025834a 0x2b62014c0010e26)))))) (q (q (q (q (q (w 0x932004ca990012 0x1e32015c159004a 0x1e64017c7b70022 0x27410f80430056) (w 0x7dc16080f10eca 0x3742c3800912e2 0x314c02480248013 0x2a641598121053a)) (q (w 0x160c0ac87dd018e 0xae0ea85d303ae 0x48c01580270581 0x1db400c82bd0012) (w 0x2601487130026 0xd0a009c0190ed5 0x9e26f84db069a 0x296c3178013084a))) (q (q (w 0x75c45080a1013a 0x2f6c0f480c30196 0x40fd81d70b06 0x2952009c2bd0eda) (w 0x73c3258029982e 0x296c04e80308057 0x2b64241832b0056 0x1db400987dd1532)) (q (w 0x161c0e786810ed2 0x4e00c82bd01ba 0x4b2015c24f0f4d 0x15e401584ed08a2) (w 0x1e8c3d486eb0502 0xc3158027084a 0xb0c0b4815d0ae2 0xe940fd826f03d2)))) (q (q (q (w 0x22840e786990002 0x443d4402b83ae 0x10fc0b940318f12 0x15e41bb80391462) (w 0x136c552820d10fa 0xb0c212816902ba 0x2284476826f03d2 0xce0fb809303ae)) (q (w 0x11c2014c57f0051 0xcac0148021003e 0x73c340864b0906 0x161c07881db0cde) (w 0x1c442f402181ba 0x282c1c8838b13a2 0x1e4c134803b0f7a 0x1db400080330042))) (q (q (w 0x161c4b886410ed2 0x24c04e809901ba 0xac018802f03ee 0x1d9404c809d0126) (w 0x1db4009897103ee 0xaf406e85870ed2 0x30405640138032 0x109406940218196)) (q (w 0x31242e1879113ce 0x153c27584810656 0xf141a783770a9a 0x23a43648b351212) (w 0x1f7454c8017055e 0x2f406580c10042 0x73c34c86810c96 0x14c400c81db0cde))))) (q (q (q (q (w 0xa4c08f8026802f 0x17dc349862b09ee 0x136c5528003041a 0xb0c212816902ba) (w 0x75c450826f03d2 0x26406e858712e2 0x1dac05f81f7013a 0xaf40098531002e)) (q (w 0x1db400c80010572 0xb82001c0090ed2 0x1d9c004c0030952 0x5a42e240138196) (w 0x9bc1618099003e 0x4439c4017800e 0x12a43b2855b0a3a 0x3c400b872d0e56))) (q (q (w 0x6040fb80dd0b0e 0x7e4002800108ce 0x5c397872d0e56 0x7dc2c380f1000e) (w 0x119c00c800101ba 0x2400981810006 0x1e0028003051a 0x18bc013853f084d)) (q (w 0x30c004ca5b0cba 0x2741d288a108ce 0x7a400182630142 0x1c38981d70b06) (w 0x46003871300ae 0x406588a91539 0x640eb85830e26 0x1c389801100ae)))) (q (q (q (w 0x98401287f88023 0x140738c2c8027 0x984110401780ae 0x75c2c180eb053a) (w 0x400c88a90fba 0x124009401f8196 0x22a400f8155044e 0x32c06387dd1532)) (q (w 0x174c0eb85830002 0x5c02b801903aa 0x1c38980030022 0x1baa001c0010e4e) (w 0x9c212889301f2 0x2740498a5b0c5e 0x32c0f480190142 0x75c45084130186))) (q (q (w 0xc3b681e9094a 0x462c38c32800f 0x71425280070322 0x1e00087270006) (w 0x19c3b2807f0d91 0x36c2ad40138142 0xc25280130542 0x1e00280cb000e)) (q (w 0x19c009c01b04c9 0x4406e40178002 0x1c008c1c5094a 0x2efa003c2bd0006) (w 0x32c00b8155006e 0x400387270022 0xa743c440078006 0x32c13180eb00ce)))))))) (q (q (q (q (q (q (w 0x1c4c02b801902b2 0x6624480a2802f 0x1db400380170579 0x40948012800f) (w 0x4e06580b7000e 0x160c0aa8b59044d 0x12840f4801303ae 0xa1400181c5000e)) (q (w 0x440028003000e 0x22008c2bd0006 0x30c06581e9013a 0x2840eb88a10b06) (w 0x2638984670932 0x160c07881851539 0x3740eb82c30b0e 0x1c00880090e26))) (q (q (w 0x240738a9e8013 0x439380070006 0x58a001c73d0ed2 0xa7412a802302ce) (w 0x1e04c809d01d6 0x2630682bf0ec9 0x2f43b382bb0dfd 0x4600280b70196)) (q (w 0x7dc4b8808d0011 0x1cf400880dd0b0e 0xc3938009800a 0x141dc40038002) (w 0x5e0bd87648027 0x29b200dc0050785 0x1425a401f800a 0x160028b3a8043)))) (q (q (q (w 0x14a011c1c30e25 0x60454440258302 0x860108712804f 0x1c4a002c0050e25) (w 0x2b8c3b3402981d2 0x36001800c8057 0x52017c0030ea1 0xe3b4802f0006)) (q (w 0xa00ac35501b9 0xa004c7270012 0x1b8a017c00d07de 0xc00889110486) (w 0x1d9400481d50b5a 0xe39e800d005e 0x14ac001400984b2 0x462908002801b))) (q (q (w 0xa017c52d0005 0x84c001403182f2 0xd668c80028067 0xa00fc01f0005) (w 0x84001403990ba 0xee19e80028043 0xa021c0510005 0x202c00140499162)) (q (w 0x1461de8002809b 0xe0a001c1ab0005 0x2400340538012 0xc840168af8800f) (w 0x73c32581d50b5a 0x1d92004c0dd0c4a 0xb606e8587092e 0xb6c0cc821b1039))))) (q (q (q (q (w 0x9d407981f7006e 0x2ec0dc8001011a 0xec024811680ab 0x44002403b8022) (w 0x55400380f0800b 0x28a003c0dd0b0e 0x1dc064857f075a 0x9e25180268023)) (q (w 0x3e017800f0ed1 0xbc00d80b700ad 0x2e402087f28093 0x2840fb4059936e) (w 0x26dc39380590eca 0xbc00d80b70092 0x1dcc1bb8bf480b7 0x743b2804102f6))) (q (q (w 0x1ba00ec321043a 0x74000c7270002 0x16c3b3876f0ed2 0x13440bd401d809e) (w 0x410e802d0372 0x763b7804f003a 0x2c0f0834f0029 0xc7c18d82d3130a)) (q (w 0xc9457183150192 0x19431280a105da 0x37432086350b0e 0xbac00287748017) (w 0x14c2bf865d0852 0x19400580450096 0x161c31a86410cde 0x1c9c3b280dd03b6)))) (q (q (q (w 0x1344db80590eda 0x1dbc02d8767003a 0x4402b4005885a 0x2b8c16a8007196a) (w 0x161c312805f1402 0x3c3b3832101ba 0x143b5876f0ed2 0x2bd40a78116800f)) (q (w 0x42401a800311e6 0x1b140cc81a90ea2 0x1c000803d04aa 0x1dac3b7804f004a) (w 0x3c0154001800a 0x83a001c7690642 0x1da40178013078a 0xc145528018800f))) (q (q (w 0xaa400480ef00f6 0xbb41808af9041e 0x11402580070ece 0x161c31288230006) (w 0x1dbc3b4832101ba 0x1343b680050ed6 0x8c58240038002 0xe5436282750ea2)) (q (w 0x1dd41e282c508b6 0x1a7c00980b70dfe 0x1db4017801b00a2 0x10bc3064007809a) (w 0x2c3b28155011a 0x6e426880168013 0x11c14c400b8eca 0x2c05082d10602)))))) (q (q (q (w 0x87400480450096 0x1c3b3804d0eda 0x1d92004c1db10b2 0x1dcc01987f100aa) (w 0x120401c81170482 0x10943ba846d0086 0x2439380310996 0x2164003876705da)) (q (w 0x76c2c388ed0cde 0x1db400180dd03ae 0x1dac3b78001009a 0x2d43624001800a) (w 0x1d940d082628007 0x1e0068a9e800b 0x263b281a102a9 0x401b803f0005))) (q (q (w 0xbc519801a8007 0x7c17587748017 0x4003876d0062 0xbb410b876b004e) (w 0x13c00280490ece 0x1600080070eda 0x2600280030011 0x2af43ba80b70075)) (q (w 0xa44db802105d6 0x2b8c10b83170ed6 0x1904005876705da 0x2406e85870c4a) (w 0x1c3b680050006 0x2 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h16 h31 h55 h59 h61 h67 h79 h85 h92 h95 h97 h101 h103 h105 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u97 (R u65 Z30 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u33 := (R u97 Z1659 97)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u98 (R u97 Z1730 97) 98)
  have u102 := (R u98 (R u97 Z1731 97) 98)
  have u106 := (R u98 (R u97 Z1732 97) 98)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R u97 (R Z3968 u79 79) 97)
  have u17 := (R u97 Z3990 97)
  have u81 := (R u97 Z3992 97)
  have u39 := (R (R u97 Z4080 97) u103 103)
  have u50 := (R u97 Z4089 97)
  have u114 := (R u97 Z4090 97)
  have u99 := (R u98 (R u97 (R u65 Z1689 65) 97) 98)
  have u113 := (R u98 (R u97 (R u65 Z1695 65) 97) 98)
  have u47 := (R u63 (R u39 (R u15 Z2402 15) 39) 63)
  have good : Claims4 f s2576589 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1286 u73 73) u81 81),(R Z2456 u47 47),Z3616⟩,⟨Z429,Z1507,Z2753,Z3826⟩,⟨Z819,(R u34 Z1918 34),(R (R Z3015 u106 106) u114 114),Z3950⟩,⟨Z1129,Z2229,Z3328,Z4121⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2486 u128 128),Z3683⟩,⟨(R u15 Z531 15),Z1534,(R u127 Z2834 127),Z3868⟩,⟨Z935,(R u39 Z2019 39),(R u127 Z3154 127),Z4033⟩,⟨Z1187,(R (R Z2273 u100 100) u106 106),Z3456,Z4153⟩⟩,⟨⟨(R u39 Z310 39),(R u92 Z1429 92),(R (R Z2645 u99 99) u123 123),Z3739⟩,⟨Z628,(R u92 Z1643 92),Z2897,Z3902⟩,⟨(R u18 Z982 18),Z2083,Z3213,Z4055⟩,⟨Z1215,(R (R Z2327 u101 101) u105 105),Z3506,Z1215⟩⟩,⟨⟨Z383,Z1464,(R (R Z2696 u100 100) u114 114),Z3787⟩,⟨Z718,(R u34 Z1811 34),(R (R (R Z2959 u105 105) u113 113) u123 123),Z3925⟩,⟨(R Z1046 u17 17),Z2185,(R u63 Z3267 63),Z4077⟩,⟨Z1236,Z2349,Z3574,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1297 18),Z2462,Z3620⟩,⟨(R (R (R Z509 u66 66) u73 73) u106 106),Z1513,Z2768,Z3830⟩,⟨Z823,(R u39 Z1962 39),(R Z3092 u59 59),Z3956⟩,⟨(R (R Z1153 u31 31) u55 55),Z2233,Z3339,Z4127⟩⟩,⟨⟨Z249,(R u92 Z1369 92),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3697⟩,⟨Z565,Z1539,(R u127 Z2847 127),Z3879⟩,⟨(R Z940 u17 17),Z2027,(R u127 Z3164 127),Z4039⟩,⟨Z1191,Z2283,Z3464,Z4157⟩⟩,⟨⟨(R u15 Z317 15),(R u92 Z1436 92),Z2653,Z3756⟩,⟨(R u15 Z633 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2906 u128 128),Z3908⟩,⟨(R u82 Z1000 82),(R u34 Z2119 34),(R Z3224 u128 128),Z4061⟩,⟨Z1222,Z2331,Z3536,Z1222⟩⟩,⟨⟨Z400,(R (R Z1473 u31 31) u61 61),Z2706,Z3794⟩,⟨Z723,(R u39 Z1855 39),(R (R (R Z2964 u105 105) u113 113) u123 123),Z3931⟩,⟨(R u18 Z1081 18),(R (R Z2196 u47 47) u59 59),(R u63 Z3271 63),(R u97 Z4086 97)⟩,⟨Z1248,Z2365,Z3579,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1319 82),Z2470,Z3639⟩,⟨(R u15 Z517 15),Z1525,Z2781,Z3837⟩,⟨(R u82 Z906 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3111,Z3960⟩,⟨(R (R Z1177 u85 85) u95 95),Z2240,Z3375,Z4131⟩⟩,⟨⟨(R (R (R Z295 u66 66) u69 69) u102 102),(R (R Z1393 u95 95) u123 123),Z2610,Z3719⟩,⟨(R u92 Z601 92),Z1545,Z2870,Z3883⟩,⟨Z952,(R (R (R Z2059 u100 100) u102 102) u103 103),Z3177,Z4045⟩,⟨Z1202,(R (R Z2299 u47 47) u61 61),Z3489,Z4161⟩⟩,⟨⟨(R (R (R (R Z348 u67 67) u69 69) u79 79) u103 103),(R u92 Z1440 92),Z2665,Z3761⟩,⟨(R (R (R Z665 u69 69) u73 73) u79 79),(R u39 Z1763 39),(R Z2911 u128 128),Z3914⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u34 Z2131 34),(R Z3229 u128 128),(R u97 Z4066 97)⟩,⟨Z1226,Z2337,Z3542,Z1226⟩⟩,⟨⟨Z405,(R (R Z1497 u85 85) u95 95),(R (R Z2724 u55 55) u61 61),Z3805⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u39 Z1868 39),Z2969,Z3937⟩,⟨(R u18 Z1094 18),(R (R (R Z2220 u99 99) u105 105) u123 123),Z3317,(R u97 Z4098 97)⟩,⟨(R Z1259 u17 17),(R (R Z2380 u102 102) u106 106),Z3594,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),(R u92 (R u82 Z1329 82) 92),Z2479,Z3668⟩,⟨(R u15 Z524 15),Z1529,(R (R Z2800 u102 102) u114 114),Z3858⟩,⟨Z917,(R u39 Z2013 39),(R (R Z3118 u123 123) u128 128),Z4025⟩,⟨Z1182,Z2255,Z3424,Z4137⟩⟩,⟨⟨(R u15 Z302 15),(R u92 Z1425 92),(R (R Z2620 u55 55) u59 59),Z3733⟩,⟨(R u15 Z619 15),Z1606,(R Z2881 u55 55),Z3895⟩,⟨(R (R Z967 u67 67) u81 81),Z2070,(R Z3201 u61 61),Z4049⟩,⟨Z1211,(R (R Z2323 u101 101) u105 105),Z3496,Z4165⟩⟩,⟨⟨Z363,Z1447,Z2678,Z3765⟩,⟨Z681,(R u34 Z1800 34),(R (R Z2933 u59 59) u61 61),Z3918⟩,⟨Z1038,Z2170,(R u127 Z3260 127),Z4073⟩,⟨Z1232,Z2342,Z3553,Z1232⟩⟩,⟨⟨(R u1 Z420 1),Z1502,(R (R (R Z2749 u85 85) u101 101) u113 113),Z3813⟩,⟨Z815,(R u34 Z1910 34),Z2992,Z3944⟩,⟨(R u82 Z1119 82),Z2224,Z3323,Z4115⟩,⟨Z1268,(R u127 Z2420 127),Z3602,Z1268⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1287 u73 73) u81 81),(R (R Z2458 u16 16) u47 47),Z3617⟩,⟨Z462,Z1509,Z2755,Z3827⟩,⟨Z820,(R u34 Z1922 34),(R (R Z3016 u106 106) u114 114),Z3951⟩,⟨Z1135,Z2230,Z3333,Z4122⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2487 u128 128),Z3684⟩,⟨Z536,Z1535,(R u127 Z2837 127),Z3873⟩,⟨Z936,(R u39 Z2020 39),(R u127 Z3161 127),Z4034⟩,⟨Z1188,(R (R Z2275 u100 100) u106 106),Z3460,Z4154⟩⟩,⟨⟨(R u15 Z314 15),(R u92 Z1430 92),(R (R (R Z2646 u99 99) u113 113) u123 123),Z3741⟩,⟨(R u15 Z630 15),(R u92 Z1644 92),Z2898,Z3903⟩,⟨(R u18 Z983 18),(R Z2086 u33 33),Z3220,Z4056⟩,⟨Z1216,(R (R Z2328 u101 101) u105 105),Z3517,Z1216⟩⟩,⟨⟨Z394,(R (R Z1469 u31 31) u61 61),(R (R Z2697 u100 100) u114 114),Z3789⟩,⟨Z720,(R u34 Z1812 34),(R (R Z2960 u113 113) u123 123),(R u97 Z3927 97)⟩,⟨(R Z1048 u17 17),(R (R Z2191 u47 47) u59 59),(R u63 Z3268 63),Z4078⟩,⟨Z1239,Z2354,Z3575,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1305 18),Z2463,Z3632⟩,⟨(R (R (R Z510 u66 66) u73 73) u106 106),Z1515,(R Z2776 u50 50),Z3831⟩,⟨(R Z828 u79 79),(R u39 Z1965 39),(R (R Z3093 u28 28) u59 59),Z3957⟩,⟨(R (R Z1154 u31 31) u55 55),Z2235,Z3341,Z4128⟩⟩,⟨⟨Z261,(R u92 Z1370 92),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3703⟩,⟨Z574,Z1540,(R u127 Z2850 127),Z3880⟩,⟨(R Z941 u17 17),Z2028,(R u127 Z3165 127),Z4040⟩,⟨Z1192,Z2285,Z3465,Z4158⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R u92 Z1437 92),Z2655,Z3758⟩,⟨(R u15 Z634 15),(R u39 Z1751 39),(R Z2907 u128 128),Z3909⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u34 Z2122 34),(R Z3225 u128 128),Z4062⟩,⟨Z1223,Z2332,Z3538,Z1223⟩⟩,⟨⟨Z401,(R (R Z1494 u85 85) u95 95),Z2707,Z3799⟩,⟨(R u15 Z735 15),Z1862,Z2965,Z3934⟩,⟨(R u18 Z1083 18),(R (R (R Z2217 u99 99) u105 105) u123 123),(R u63 Z3272 63),(R u97 Z4092 97)⟩,⟨Z1251,Z2371,Z3589,Z1251⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R u82 Z1323 82),Z2472,Z3641⟩,⟨(R u15 Z518 15),Z1526,Z2783,Z3842⟩,⟨(R u82 Z907 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u92 Z3112 92),(R u97 Z4021 97)⟩,⟨(R (R Z1179 u85 85) u95 95),Z2241,Z3399,Z4132⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u102 102),(R u92 Z1421 92),(R (R Z2615 u55 55) u59 59),Z3721⟩,⟨Z604,Z1546,Z2874,Z3884⟩,⟨Z961,(R (R (R Z2060 u100 100) u102 102) u103 103),(R Z3198 u61 61),Z4046⟩,⟨Z1205,(R (R Z2300 u47 47) u61 61),Z3491,Z4162⟩⟩,⟨⟨(R (R (R (R Z352 u67 67) u69 69) u79 79) u103 103),(R u92 Z1441 92),(R Z2670 u50 50),Z3762⟩,⟨(R (R (R Z666 u69 69) u73 73) u79 79),(R u39 Z1764 39),Z2912,Z3915⟩,⟨(R u82 Z1012 82),(R u34 Z2134 34),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63),Z4068⟩,⟨Z1227,Z2338,Z3543,Z1227⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1499 u85 85) u95 95),(R (R Z2726 u55 55) u61 61),Z3806⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),Z1872,Z2977,Z3938⟩,⟨(R u82 Z1113 82),(R (R Z2221 u99 99) u123 123),Z3318,(R u97 Z4100 97)⟩,⟨(R Z1260 u17 17),(R (R Z2381 u102 102) u106 106),Z3595,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u82 Z1332 82),(R Z2482 u128 128),Z3670⟩,⟨(R u15 Z525 15),Z1530,(R (R Z2802 u102 102) u114 114),Z3860⟩,⟨Z922,(R u39 Z2014 39),(R u127 Z3151 127),Z4030⟩,⟨Z1184,Z2256,Z3437,Z4138⟩⟩,⟨⟨(R u15 Z305 15),(R u92 Z1426 92),(R (R (R Z2641 u99 99) u113 113) u123 123),Z3735⟩,⟨(R u15 Z620 15),(R (R (R Z1629 u16 16) u28 28) u31 31),(R Z2883 u55 55),Z3896⟩,⟨Z970,Z2076,Z3209,Z4050⟩,⟨Z1212,(R (R Z2324 u101 101) u105 105),Z3498,Z4166⟩⟩,⟨⟨(R Z375 u16 16),Z1452,Z2680,Z3773⟩,⟨(R Z694 u16 16),(R u34 Z1801 34),(R (R Z2934 u59 59) u61 61),Z3922⟩,⟨Z1039,Z2172,(R (R u127 (R (R Z3263 u95 95) u123 123) 127) u128 128),Z4074⟩,⟨Z1233,Z2343,Z3559,Z1233⟩⟩,⟨⟨(R u1 Z421 1),Z1503,(R (R Z2750 u85 85) u101 101),Z3816⟩,⟨Z816,(R u34 Z1911 34),Z2995,Z3945⟩,⟨(R u82 Z1120 82),Z2226,Z3324,Z4118⟩,⟨Z1274,(R (R Z2430 u79 79) u103 103),Z3603,Z1274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1288,(R (R Z2459 u16 16) u47 47),Z3618⟩,⟨(R Z483 u2 2),Z1510,Z2761,Z3828⟩,⟨Z821,(R u34 Z1923 34),(R (R Z3017 u106 106) u114 114),Z3952⟩,⟨Z1141,Z2231,Z3335,Z4123⟩⟩,⟨⟨(R u1 Z212 1),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2499,Z3686⟩,⟨Z548,Z1536,(R u127 Z2841 127),Z3874⟩,⟨Z937,(R u39 Z2021 39),(R u127 Z3162 127),Z4035⟩,⟨Z1189,Z2276,Z3462,Z4155⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R u92 Z1432 92),Z2647,Z3745⟩,⟨(R u15 Z631 15),(R u92 Z1649 92),Z2901,(R u97 Z3905 97)⟩,⟨(R u82 Z997 82),(R Z2088 u33 33),Z3221,Z4059⟩,⟨Z1217,Z2329,Z3521,Z1217⟩⟩,⟨⟨Z395,(R (R Z1470 u31 31) u61 61),(R (R Z2699 u100 100) u114 114),Z3791⟩,⟨Z721,(R u34 Z1813 34),(R (R Z2961 u105 105) u123 123),Z3929⟩,⟨Z1076,(R (R Z2193 u47 47) u59 59),(R u63 Z3269 63),(R u97 Z4082 97)⟩,⟨Z1242,Z2358,Z3577,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u18 Z1306 18),Z2465,Z3633⟩,⟨Z512,Z1516,(R Z2778 u50 50),Z3832⟩,⟨(R u18 Z890 18),(R u39 Z1971 39),(R (R Z3094 u28 28) u59 59),Z3958⟩,⟨(R (R Z1155 u31 31) u55 55),Z2236,Z3352,Z4129⟩⟩,⟨⟨(R Z270 u2 2),(R u92 Z1375 92),Z2594,Z3704⟩,⟨(R (R Z588 u16 16) u28 28),Z1541,(R Z2855 u103 103),Z3881⟩,⟨Z948,Z2031,(R u127 Z3166 127),Z4041⟩,⟨Z1197,Z2294,Z3467,Z4159⟩⟩,⟨⟨(R u39 Z319 39),(R u92 Z1438 92),Z2656,Z3759⟩,⟨Z643,(R u39 Z1752 39),(R Z2909 u128 128),Z3912⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),(R Z3226 u128 128),Z4063⟩,⟨Z1224,Z2333,Z3539,Z1224⟩⟩,⟨⟨Z403,(R (R Z1495 u85 85) u95 95),(R (R Z2721 u55 55) u61 61),Z3800⟩,⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R u39 Z1866 39),Z2966,Z3935⟩,⟨(R u18 Z1087 18),(R (R Z2218 u99 99) u105 105),(R u63 Z3273 63),(R u97 Z4094 97)⟩,⟨Z1254,(R (R Z2376 u102 102) u106 106),Z3591,Z1254⟩⟩⟩,⟨⟨⟨Z184,(R u92 (R u82 Z1325 82) 92),Z2474,Z3642⟩,⟨(R u15 Z519 15),Z1527,Z2788,Z3849⟩,⟨(R u82 Z910 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u92 Z3113 92),Z4023⟩,⟨(R Z1180 u95 95),Z2242,Z3405,Z4135⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u102 102),(R u92 Z1423 92),(R (R Z2616 u55 55) u59 59),Z3722⟩,⟨Z613,Z1551,Z2877,Z3885⟩,⟨(R (R Z964 u67 67) u81 81),Z2065,(R Z3199 u61 61),Z4047⟩,⟨Z1208,(R (R Z2302 u47 47) u61 61),Z3493,Z4163⟩⟩,⟨⟨Z353,(R u92 Z1444 92),(R Z2671 u50 50),Z3763⟩,⟨(R (R (R Z670 u69 69) u73 73) u79 79),(R u39 Z1765 39),Z2922,Z3916⟩,⟨Z1027,(R u34 Z2135 34),(R u127 Z3254 127),Z4069⟩,⟨Z1228,Z2339,Z3545,Z1228⟩⟩,⟨⟨(R u1 Z411 1),Z1500,(R (R Z2747 u101 101) u113 113),Z3808⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z1877 u33 33),Z2978,Z3939⟩,⟨(R u82 Z1114 82),(R (R (R Z2222 u99 99) u105 105) u123 123),Z3319,(R u97 Z4102 97)⟩,⟨Z1262,(R u127 Z2411 127),Z3596,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1341,(R Z2484 u128 128),Z3680⟩,⟨(R u15 Z529 15),Z1532,(R (R Z2804 u102 102) u114 114),Z3861⟩,⟨Z926,(R u39 Z2016 39),(R u127 Z3152 127),Z4031⟩,⟨Z1185,Z2259,Z3445,Z4139⟩⟩,⟨⟨(R u15 Z308 15),(R u92 Z1427 92),(R (R Z2642 u113 113) u123 123),Z3737⟩,⟨(R u15 Z621 15),(R (R Z1630 u16 16) u31 31),(R Z2884 u55 55),Z3900⟩,⟨(R u18 Z971 18),Z2077,Z3211,(R u97 Z4052 97)⟩,⟨Z1213,(R Z2325 u105 105),Z3500,Z4167⟩⟩,⟨⟨(R Z377 u16 16),Z1453,Z2682,Z3774⟩,⟨(R Z695 u16 16),(R u34 Z1802 34),(R (R Z2935 u59 59) u61 61),Z3923⟩,⟨Z1043,Z2174,(R u63 Z3265 63),Z4075⟩,⟨Z1234,Z2344,Z3560,Z1234⟩⟩,⟨⟨(R u1 Z423 1),Z1504,(R (R (R Z2751 u85 85) u101 101) u113 113),Z3817⟩,⟨Z817,(R u34 Z1916 34),Z2998,Z3946⟩,⟨(R u82 Z1121 82),Z2227,Z3325,Z4119⟩,⟨(R (R Z1282 u73 73) u81 81),Z2435,Z3613,(R (R Z1282 u73 73) u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u18 Z1293 18),(R (R Z2460 u16 16) u47 47),Z3619⟩,⟨Z497,Z1512,Z2767,Z3829⟩,⟨Z822,(R u39 Z1959 39),Z3071,Z3955⟩,⟨(R (R Z1151 u31 31) u55 55),Z2232,Z3337,Z4124⟩⟩,⟨⟨Z218,(R (R Z1367 u31 31) u59 59),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3688⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1538,(R u127 Z2843 127),Z3875⟩,⟨(R Z938 u17 17),Z2026,(R u127 Z3163 127),(R u97 Z4037 97)⟩,⟨Z1190,Z2281,Z3463,Z4156⟩⟩,⟨⟨(R u39 Z316 39),(R u92 Z1433 92),Z2652,Z3749⟩,⟨(R u15 Z632 15),(R (R Z1656 u95 95) u128 128),Z2904,Z3907⟩,⟨(R u92 (R u82 Z998 82) 92),(R Z2089 u33 33),Z3222,Z4060⟩,⟨Z1218,Z2330,Z3524,Z1218⟩⟩,⟨⟨Z399,(R (R Z1471 u31 31) u61 61),Z2700,Z3792⟩,⟨Z722,(R u39 Z1854 39),(R (R (R Z2962 u105 105) u113 113) u123 123),Z3930⟩,⟨(R u18 Z1077 18),(R (R Z2195 u47 47) u59 59),(R u63 Z3270 63),(R u97 Z4084 97)⟩,⟨Z1247,Z2359,Z3578,Z1247⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u92 (R u82 Z1316 82) 92),Z2466,Z3635⟩,⟨(R u15 Z513 15),Z1519,(R Z2779 u50 50),Z3835⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R u39 Z1979 39) u47 47) u55 55),(R (R Z3096 u28 28) u59 59),Z3959⟩,⟨(R (R Z1176 u85 85) u95 95),Z2239,Z3363,Z4130⟩⟩,⟨⟨Z287,Z1381,Z2598,Z3706⟩,⟨(R (R Z590 u16 16) u28 28),Z1542,Z2859,Z3882⟩,⟨Z950,Z2057,Z3175,Z4044⟩,⟨Z1200,(R (R Z2297 u47 47) u61 61),Z3488,Z4160⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R u92 Z1439 92),Z2664,Z3760⟩,⟨Z654,Z1754,(R Z2910 u128 128),Z3913⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u34 Z2128 34),(R Z3227 u128 128),Z4064⟩,⟨Z1225,Z2335,Z3540,Z1225⟩⟩,⟨⟨Z404,(R Z1496 u95 95),(R (R Z2722 u55 55) u61 61),Z3803⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u39 Z1867 39),Z2968,Z3936⟩,⟨(R u18 Z1089 18),(R (R Z2219 u105 105) u123 123),(R u63 Z3274 63),(R u97 Z4096 97)⟩,⟨(R Z1256 u17 17),(R (R Z2377 u102 102) u106 106),Z3593,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),(R u92 (R u82 Z1328 82) 92),Z2476,Z3644⟩,⟨Z522,Z1528,Z2794,Z3854⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2011,(R u92 Z3117 92),Z4024⟩,⟨(R (R Z1181 u85 85) u95 95),Z2243,Z3415,Z4136⟩⟩,⟨⟨Z300,(R u92 Z1424 92),(R (R Z2619 u55 55) u59 59),Z3724⟩,⟨Z618,Z1552,(R Z2880 u55 55),Z3886⟩,⟨(R (R Z966 u67 67) u81 81),Z2067,(R Z3200 u61 61),Z4048⟩,⟨Z1210,Z2306,Z3495,Z4164⟩⟩,⟨⟨Z356,(R u92 Z1446 92),(R Z2673 u50 50),Z3764⟩,⟨Z671,(R Z1770 u33 33),Z2932,Z3917⟩,⟨Z1032,(R u34 Z2137 34),(R u127 Z3255 127),Z4070⟩,⟨Z1231,Z2341,Z3546,Z1231⟩⟩,⟨⟨(R u1 Z417 1),Z1501,(R (R Z2748 u85 85) u113 113),Z3810⟩,⟨Z814,(R u34 Z1906 34),(R Z2991 u50 50),Z3943⟩,⟨(R u82 Z1115 82),Z2223,Z3321,Z4114⟩,⟨Z1265,(R u127 Z2414 127),Z3598,Z1265⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1355,(R Z2485 u128 128),Z3682⟩,⟨(R u15 Z530 15),Z1533,(R (R Z2805 u102 102) u114 114),Z3866⟩,⟨Z934,(R u39 Z2017 39),(R u127 Z3153 127),Z4032⟩,⟨Z1186,Z2268,Z3451,Z4140⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R u92 Z1428 92),(R (R (R Z2644 u99 99) u113 113) u123 123),Z3738⟩,⟨(R u15 Z622 15),(R (R (R Z1631 u16 16) u28 28) u31 31),Z2895,Z3901⟩,⟨(R u18 Z974 18),Z2080,Z3212,Z4054⟩,⟨Z1214,(R Z2326 u101 101),Z3505,Z1214⟩⟩,⟨⟨(R Z378 u16 16),Z1455,Z2691,Z3786⟩,⟨Z712,(R u34 Z1810 34),(R (R Z2938 u59 59) u61 61),Z3924⟩,⟨(R Z1044 u17 17),Z2179,(R u63 Z3266 63),Z4076⟩,⟨Z1235,Z2345,Z3561,Z1235⟩⟩,⟨⟨(R u1 Z424 1),Z1506,(R (R (R Z2752 u85 85) u101 101) u113 113),Z3823⟩,⟨Z818,(R u34 Z1917 34),Z3004,(R u97 Z3948 97)⟩,⟨(R Z1126 u85 85),Z2228,Z3327,Z4120⟩,⟨(R (R Z1285 u73 73) u81 81),Z2446,Z3614,(R (R Z1285 u73 73) u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
