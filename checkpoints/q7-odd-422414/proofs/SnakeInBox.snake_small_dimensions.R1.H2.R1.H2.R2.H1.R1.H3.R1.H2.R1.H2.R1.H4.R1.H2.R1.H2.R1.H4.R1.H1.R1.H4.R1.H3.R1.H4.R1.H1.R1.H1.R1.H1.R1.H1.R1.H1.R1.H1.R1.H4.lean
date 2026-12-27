import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 128655746220096) (lf 90119) (lf 90119)) (lf 25841409253391) (lf 12322848423588720623686) (lf 139104664576181)) (node (lf 3422740499) (lf 12685090997) (lf 1777817) (lf 3375389)) (node (lf 102814874558603) (lf 1414162721943142426) (lf 16242262243) (lf 3359067)) (node (lf 100616656707719) (lf 1745101) (lf 130307900154029) (lf 1572928))) (node (node (node (lf 10134610055) (lf 138553095848026) (lf 10134610055) (lf 10134610055)) (lf 62126769446957) (lf 1728595) (lf 136905574121688)) (node (lf 10182981059645284720658) (lf 101717107957911) (lf 121510733439179) (lf 3211559)) (node (lf 103914654638235) (lf 33539064504349) (lf 62129454243913) (lf 3342697)) (node (lf 12416524455) (lf 7047028807) (lf 1892559) (lf 128653061865496))) (node (node (lf 10403029131) (lf 63225878454323) (lf 6241820755) (lf 139104597409980)) (node (lf 12282159251) (lf 35737953542169) (lf 139103053766869) (lf 3359031)) (node (lf 1288081172622163990) (lf 139100906021045) (lf 1117024664621465768) (lf 3359091)) (node (lf 10994736881380184383498) (lf 50033081278475) (lf 16174948529) (lf 102266258800686))) (node (node (lf 1171471) (lf 133602945163411) (lf 14564352151) (lf 3227907)) (node (lf 7969822190145161560200) (lf 136901614280857) (lf 14832836769) (lf 3440961)) (node (lf 1417385) (lf 11806492703664571351072) (lf 130307900137643) (lf 3391869)) (node (lf 7315365933) (lf 6241755211) (lf 134156727763122) (lf 131953610063926)))) (node (node (node (node (lf 1204359) (lf 119860592590926) (lf 1204359) (lf 1204359)) (lf 1360112928808026126) (lf 114912858300615) (lf 1117027414004367540)) (node (lf 5570453523) (lf 16443220149) (lf 16711885013) (lf 3408159)) (node (lf 120409073868939) (lf 102816351084699) (lf 1612345848116068390) (lf 3539291)) (node (lf 127005875298439) (lf 1468216364308684806) (lf 139104127393965) (lf 1917034))) (node (node (node (lf 13355901063) (lf 136354877866086) (lf 13355901063) (lf 13355901063)) (lf 106114751783085) (lf 1522266157712302098) (lf 136904768684216)) (node (lf 954862087250813074) (lf 101167352135846) (lf 120960977617050) (lf 3244331)) (node (lf 121508719763613) (lf 68723570860061) (lf 66528037642313) (lf 3457387)) (node (lf 15637815465) (lf 14564270279) (lf 1974385) (lf 100066027552796))) (node (node (lf 11476787339) (lf 63225610002451) (lf 14564368595) (lf 1139544861982818492)) (node (lf 48929945346069) (lf 94300641405253634983526424) (lf 139103053766813) (lf 3506487)) (node (lf 1318945) (lf 106115557138589) (lf 1925227) (lf 3277173)) (node (lf 102816082649227) (lf 129207314784459) (lf 1085497268139327664) (lf 126455514972206))) (node (node (lf 3154239495) (lf 1089971177462849682) (lf 118761350283414) (lf 3326211)) (node (lf 6107144219) (lf 136901614182553) (lf 120960776274080) (lf 3547567)) (node (lf 1368103) (lf 106115557171361) (lf 1941613) (lf 3359103)) (node (lf 15906218155) (lf 14027432139) (lf 68727597867123) (lf 105565599039546)))) (node (node (node (node (lf 1543626759) (lf 133054732320846) (lf 1543626759) (lf 1543626759)) (lf 11745452199) (lf 62127843434573) (lf 66528306077753)) (node (lf 10403111059) (lf 31339772796951) (lf 16711884953) (lf 3522847)) (node (lf 981886983818403978) (lf 103366643761306) (lf 15638257863) (lf 3309923)) (node (lf 1384489) (lf 13490512007) (lf 1135039063399170220) (lf 2064508))) (node (node (node (lf 109962438189190) (lf 136355146301546) (lf 109962438189190) (lf 109962438189190)) (lf 132504104607913) (lf 14295916691) (lf 14020102025498824900668)) (node (lf 3691192343) (lf 1515577) (lf 68725718605909) (lf 3440943)) (node (lf 6936696433977169445004) (lf 68723839311901) (lf 13282196226605859799080) (lf 3244397)) (node (lf 8560118009301034123400) (lf 15638077641) (lf 70926084153425) (lf 119857237147676))) (node (node (lf 13624500363) (lf 11289920815357093109778) (lf 14832836821) (lf 8658067569)) (node (lf 88520954929289) (lf 106115288719529) (lf 14832738461) (lf 3391803)) (node (lf 35736342732825) (lf 139101174472861) (lf 1630362445917470762) (lf 3375481)) (node (lf 1053944579064430763) (lf 120410416439435) (lf 1666395641519685682) (lf 136351119769646))) (node (node (lf 9961593105863866925062) (lf 4094074931) (lf 14094483606) (lf 3482023)) (node (lf 6107127827) (lf 9150449853405299277976) (lf 120960776274080) (lf 3342661)) (node (lf 30239724199943) (lf 106115490054320) (lf 68727060930637) (lf 3473791)) (node (lf 12684992653) (lf 15906513101) (lf 68727597867093) (lf 128655343566906)))) (node (node (node (node (lf 4764917767) (lf 128657491050586) (lf 4764917767) (lf 4764917767)) (lf 62125695688749) (lf 16174948559) (lf 13872528070709319761976)) (node (lf 14161240211) (lf 1396146674501828630) (lf 104575551798932480008470554) (lf 3260709)) (node (lf 85835946946058649289785356) (lf 35738222026805) (lf 15503777959) (lf 3457383)) (node (lf 3825606697) (lf 1035941177416278150) (lf 1974447) (lf 105563317338136))) (node (node (node (lf 5033287691) (lf 138554572243056) (lf 5033287691) (lf 5033287691)) (lf 1080969475564880040) (lf 16309182611) (lf 139104664527037)) (node (lf 10268893331) (lf 35737953558553) (lf 14832853205) (lf 3211569)) (node (lf 8117414155484147122316) (lf 106115557187757) (lf 136905372803273) (lf 3408241)) (node (lf 58827831894059) (lf 8560262142083443769480) (lf 13577380161131920359472) (lf 133051376877596))) (node (node (lf 112711552966797) (lf 102816485367955) (lf 14832803989) (lf 8657969217)) (node (lf 7969714099905612644488) (lf 136901614297257) (lf 9298154428528259072156) (lf 3277117)) (node (lf 12953329817) (lf 1581121) (lf 15906726091) (lf 3539321)) (node (lf 4094009387) (lf 1053955576194228362) (lf 134706483585203) (lf 113261912113206))) (node (node (lf 113261375774858) (lf 12416622771) (lf 1777877) (lf 3244303)) (node (lf 50031738707987) (lf 33539064422427) (lf 194621209362531) (lf 3457359)) (node (lf 10846928735012546469894) (lf 696397) (lf 13429788193594314162220) (lf 1277980)) (node (lf 1433647) (lf 8707854109071898132620) (lf 139104933028083) (lf 138550948364346))))) (node (node (node (node (node (lf 155655) (lf 131954281152576) (lf 155655) (lf 155655)) (lf 1360113478899417126) (lf 12322848423588720623630) (lf 139104933028053)) (node (lf 5570224147) (lf 12416622741) (lf 16711885001) (lf 3391773)) (node (lf 120407060603019) (lf 103916399648939) (lf 1892455) (lf 3391835)) (node (lf 127005875314855) (lf 14228750536) (lf 139104396091597) (lf 1687630))) (node (node (node (lf 11208351879) (lf 128658296356966) (lf 11208351879) (lf 11208351879)) (lf 62126769446953) (lf 63228026200147) (lf 136905574121656)) (node (lf 86321931657363) (lf 101717107859607) (lf 121510733439131) (lf 3309863)) (node (lf 121506840682651) (lf 68723570860085) (lf 62129454243881) (lf 3359083)) (node (lf 15637749927) (lf 7047094345) (lf 1892527) (lf 131951596797976))) (node (node (lf 11476770955) (lf 63225475784723) (lf 7852433491) (lf 139104597278908)) (node (lf 12282159239) (lf 66524816023605) (lf 121510733455517) (lf 3408183)) (node (lf 1288081172622163982) (lf 103916399599773) (lf 1080992019110232232) (lf 3391859)) (node (lf 102816082665643) (lf 58829174300683) (lf 132507057856721) (lf 105564793733166))) (node (node (lf 3154239499) (lf 133603213598867) (lf 14564253847) (lf 3260675)) (node (lf 1269787) (lf 106115288604825) (lf 14832771233) (lf 3473729)) (node (lf 1482921) (lf 11806492703664571285536) (lf 15772442827) (lf 3416479)) (node (lf 11879686315) (lf 7315497035) (lf 1099011914909499570) (lf 133053121708086)))) (node (node (node (node (lf 1204363) (lf 126457662455886) (lf 1204363) (lf 1204363)) (lf 97318524510375) (lf 14027448519) (lf 1135041812513849524)) (node (lf 10134659219) (lf 16443154581) (lf 14564368537) (lf 3440927)) (node (lf 837755303000948874) (lf 846779546229620890) (lf 1612345298024710182) (lf 3318163)) (node (lf 819750800968704134) (lf 1468229558448218118) (lf 1135039063399416012) (lf 1966192))) (node (node (node (lf 13356032135) (lf 138553901154406) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 1522279351851835410) (lf 2072701)) (node (lf 954862087519248530) (lf 101167352135830) (lf 120960977551514) (lf 3309867)) (node (lf 121506572181645) (lf 35738221977629) (lf 66528037642281) (lf 3506539)) (node (lf 12416524425) (lf 15638012103) (lf 70926084186217) (lf 102265050841116))) (node (node (lf 13624270987) (lf 63225878437907) (lf 14832804051) (lf 1056863)) (node (lf 48930482233367) (lf 106115288719541) (lf 16980353237) (lf 3522871)) (node (lf 2214830105) (lf 139101174472885) (lf 59930565173291) (lf 3309941)) (node (lf 129205167055019) (lf 120410282221707) (lf 1990771) (lf 128654538260526))) (node (node (lf 5301723143) (lf 1089973376486105234) (lf 14497235094) (lf 3350935)) (node (lf 50029725442067) (lf 7084382990303170461848) (lf 14765719712) (lf 3178821)) (node (lf 30239724216359) (lf 106115557105825) (lf 68727060930667) (lf 3383707)) (node (lf 12685025453) (lf 14832738507) (lf 66528306159701) (lf 113262180548666)))) (node (node (node (node (lf 2617368583) (lf 136353267253326) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 62127843434569) (lf 13872528070710125199448)) (node (lf 12013723795) (lf 31339772698647) (lf 1794139) (lf 3178789)) (node (lf 981886983751221386) (lf 846779546229620890) (lf 15638257831) (lf 3342691)) (node (lf 3288670247) (lf 15503843527) (lf 1974507) (lf 85772107743256))) (node (node (node (lf 1138699) (lf 138554169589866) (lf 1138699) (lf 1138699)) (lf 864788446912544936) (lf 133605361361107) (lf 14020102025498824769596)) (node (lf 3691175955) (lf 35737953558581) (lf 51133398229021) (lf 3457327)) (node (lf 8117288054694580748428) (lf 68723570745373) (lf 136905372803303) (lf 3342701)) (node (lf 1400875) (lf 14027399305) (lf 13577380161132188991568) (lf 126454307012636))) (node (node (lf 7453250302387237781643) (lf 102816619602099) (lf 16443449557) (lf 8658067521)) (node (lf 101715631349911) (lf 106115288719513) (lf 16980353181) (lf 3473723)) (node (lf 106113677893785) (lf 139100905906333) (lf 1630362445917274154) (lf 3408249)) (node (lf 1053937981860438154) (lf 129207314768011) (lf 1666395090623021106) (lf 138550143057966))) (node (node (lf 113811198697611) (lf 7852171315) (lf 1777753) (lf 3514795)) (node (lf 3959644171) (lf 1531963) (lf 1859683) (lf 3162439)) (node (lf 56628540203047) (lf 106115490054304) (lf 68727060930605) (lf 3506559)) (node (lf 15906349229) (lf 14027432077) (lf 68727597867061) (lf 131953878499386)))) (node (node (node (node (lf 4765048839) (lf 131956025983066) (lf 4765048839) (lf 4765048839)) (lf 35737416622121) (lf 16174948557) (lf 136905641238713)) (node (lf 14161436819) (lf 1396146674501730326) (lf 12765570287955625000986) (lf 3309861)) (node (lf 85837127663781805736280084) (lf 35738222026797) (lf 1044962122311188646) (lf 3539303)) (node (lf 7046832169) (lf 1646665) (lf 1925351) (lf 113259898847256))) (node (node (node (lf 2885902347) (lf 136355683172466) (lf 2885902347) (lf 2885902347)) (lf 1466419) (lf 133605361344659) (lf 139104664395965)) (node (lf 100615582834823) (lf 66524816023607) (lf 14832853197) (lf 3162419)) (node (lf 8117414157133615890572) (lf 106115557187741) (lf 136905372803241) (lf 3441009)) (node (lf 58827026554891) (lf 1663051) (lf 16175177961) (lf 136349911810076))) (node (node (lf 112160656171146) (lf 133603213615283) (lf 16443416725) (lf 3162371)) (node (lf 7969822190145161576596) (lf 136901614297241) (lf 6376087631) (lf 3350935)) (node (lf 105563922071704) (lf 35738222010417) (lf 15906726059) (lf 3187075)) (node (lf 3020251149) (lf 1053962173263995018) (lf 133605898215603) (lf 119858981978166))) (node (node (lf 113261375774854) (lf 12685058227) (lf 14564368537) (lf 3178773)) (node (lf 50031738707979) (lf 1414163272303001642) (lf 194621209395299) (lf 3490127)) (node (lf 10847144907794660253702) (lf 178126521466952) (lf 139104396091627) (lf 1425454)) (node (lf 26941189349415) (lf 1695823) (lf 136905641320661) (lf 113262583201856))))) (node (node (node (node (node (lf 141838208024582) (lf 136352327729216) (lf 141838208024582) (lf 141838208024582)) (lf 1360113478899417102) (lf 12322848423588720590862) (lf 139104933028021)) (node (lf 3422773267) (lf 16443187381) (lf 14564270233) (lf 3522845)) (node (lf 120409073885339) (lf 103916399648923) (lf 1612345848116297798) (lf 3473755)) (node (lf 100617059360903) (lf 1630279) (lf 139104396091565) (lf 1785946))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 11215908654132681343016) (lf 63227623530515) (lf 136905573990584)) (node (lf 99516339658901) (lf 100617327796375) (lf 121510733373595) (lf 3326247)) (node (lf 103914386186389) (lf 33539064438813) (lf 66527500755017) (lf 3391851)) (node (lf 12416589993) (lf 7047159881) (lf 1695919) (lf 136349643374616))) (node (node (lf 13624254603) (lf 32439284424723) (lf 7852499029) (lf 139104060407996)) (node (lf 819738705199775878) (lf 66524816023593) (lf 139103053766861) (lf 3424567)) (node (lf 1288081172622131214) (lf 139100906021037) (lf 1117020816129196200) (lf 3424627)) (node (lf 102815948431499) (lf 120410416455883) (lf 132507057856689) (lf 113261375242286))) (node (node (lf 5301723147) (lf 837769598330101906) (lf 14161600663) (lf 3285391)) (node (lf 1946378259) (lf 136902151184553) (lf 14564335777) (lf 3506497)) (node (lf 1482925) (lf 11806492703664302850080) (lf 15772442795) (lf 3441021)) (node (lf 12684992683) (lf 7315529805) (lf 133605831098546) (lf 136351656640566)))) (node (node (node (node (lf 9799024774) (lf 128656685744206) (lf 9799024774) (lf 9799024774)) (lf 11879702699) (lf 936862535504150670) (lf 1135043461982617780)) (node (lf 10403094675) (lf 1499191) (lf 16711885001) (lf 3473695)) (node (lf 981870491076804746) (lf 103366643826858) (lf 15638257891) (lf 3514795)) (node (lf 1035923583082487942) (lf 13893181639) (lf 1080994218401956012) (lf 1982578))) (node (node (node (lf 92919001325703) (lf 131957099724906) (lf 92919001325703) (lf 92919001325703)) (lf 132504104607919) (lf 14698586323) (lf 68727329366077)) (node (lf 1237015) (lf 101167352037526) (lf 120410617757850) (lf 3359023)) (node (lf 121508719730837) (lf 68723839311925) (lf 13282160193960348811304) (lf 3539307)) (node (lf 15637881001) (lf 13490512009) (lf 62129722695729) (lf 105563585773596))) (node (node (lf 11476885643) (lf 11289668611578937106450) (lf 16443416787) (lf 25636634718)) (node (lf 88520954929301) (lf 101717107974297) (lf 14832803997) (lf 3211577)) (node (lf 4362346525) (lf 106115557073053) (lf 58830516477995) (lf 3342709)) (node (lf 129205167022219) (lf 129206375243915) (lf 1666395641519816786) (lf 131953073193006))) (node (node (lf 43433863536647) (lf 1482805) (lf 118761350283414) (lf 3416479)) (node (lf 50031738724379) (lf 9150449853405433594024) (lf 14765654176) (lf 3227973)) (node (lf 56628003282983) (lf 106115288670369) (lf 68726792478797) (lf 3408255)) (node (lf 11879686285) (lf 15906480331) (lf 66528306159669) (lf 119859250413626)))) (node (node (node (node (lf 4764852231) (lf 138552290541646) (lf 4764852231) (lf 4764852231)) (lf 1450033) (lf 14027448525) (lf 13872528070710125199416)) (node (lf 14161207443) (lf 30239992635415) (lf 50033349713947) (lf 3195173)) (node (lf 1286173) (lf 102816283967642) (lf 15504007367) (lf 3359079)) (node (lf 3825541159) (lf 13893165191) (lf 1974503) (lf 100065759117336))) (node (node (node (lf 1812062219) (lf 133057014022256) (lf 1812062219) (lf 1812062219)) (lf 1080961229026328744) (lf 16309248211) (lf 14020102025498287898684)) (node (lf 3691175943) (lf 66524279136309) (lf 68725718605853) (lf 3506479)) (node (lf 8117414157133615939732) (lf 95509714816837451367415836) (lf 136904835915977) (lf 3285391)) (node (lf 58827026571307) (lf 15638143177) (lf 13577380161132188991536) (lf 128653330300956))) (node (node (lf 95118293049483) (lf 100617462112403) (lf 14564368533) (lf 8658034801)) (node (lf 101715094462601) (lf 136902151184567) (lf 139103053717661) (lf 3506491)) (node (lf 10805813401) (lf 9298010295745849426076) (lf 1630361895557480490) (lf 3424633)) (node (lf 1417261) (lf 1053962173398221003) (lf 134706483716307) (lf 102266795671606))) (node (node (lf 95667109314694) (lf 4094107701) (lf 66526426865689) (lf 3547567)) (node (lf 6107127819) (lf 33539064487979) (lf 63229100089443) (lf 3342663)) (node (lf 56628003266567) (lf 106115489988768) (lf 13429734148749316948012) (lf 3539327)) (node (lf 15906218125) (lf 15906611405) (lf 13724918087124272185396) (lf 133053390143546)))) (node (node (node (node (lf 10134560903) (lf 133055537627226) (lf 10134560903) (lf 10134560903)) (lf 62125695688745) (lf 16174948553) (lf 136905641107641)) (node (lf 15944596496403) (lf 1396146124410372118) (lf 12765570287955624935450) (lf 3326245)) (node (lf 85837127663781805736280076) (lf 35738222026781) (lf 1908841) (lf 3178857)) (node (lf 7046897705) (lf 5436416071) (lf 1925327) (lf 119856968712216))) (node (node (node (lf 5033385995) (lf 138554706460786) (lf 5033385995) (lf 5033385995)) (lf 32439284441139) (lf 1089990970819895442) (lf 139104127525053)) (node (lf 10268893319) (lf 66524279136297) (lf 16980353243) (lf 3277107)) (node (lf 1812127759) (lf 139101174472891) (lf 132506789159081) (lf 3457393)) (node (lf 10994520702001000833034) (lf 50033081294923) (lf 16175177905) (lf 138548935098396))) (node (node (lf 112161729912970) (lf 102816619585683) (lf 9003002018649834406036) (lf 3187075)) (node (lf 7969822186296669536392) (lf 106115288703129) (lf 778331) (lf 3375425)) (node (lf 368681) (lf 35738222010401) (lf 130307900334283) (lf 3219847)) (node (lf 7315234859) (lf 1679437) (lf 134156727894226) (lf 126456051843126))) (node (node (lf 1204243) (lf 12148170901) (lf 1777865) (lf 3211543)) (node (lf 85232590957988797898440714) (lf 1414163272303001626) (lf 15705358563) (lf 3293523)) (node (lf 10847144912192706764806) (lf 1679561) (lf 139104127639757) (lf 1490998)) (node (lf 26941189349391) (lf 52232104534087) (lf 136905641320629) (lf 119859653066816))))) (node (node (node (node (node (lf 1138823) (lf 138551351017536) (lf 1138823) (lf 1138823)) (lf 1360113478899384334) (lf 12322848423038629232654) (lf 1135043461982863540)) (node (lf 5570256915) (lf 12685058197) (lf 16711884953) (lf 3359007)) (node (lf 120409073868947) (lf 103916399583387) (lf 1612345848116297766) (lf 3490139)) (node (lf 127005875364007) (lf 56630151012359) (lf 132507057627309) (lf 1884262))) (node (node (node (lf 11208417415) (lf 133056342933606) (lf 11208417415) (lf 11208417415)) (lf 11216124826914795126824) (lf 63228026183699) (lf 1121530463204868280)) (node (lf 117108525703317) (lf 828762948696850582) (lf 120960977617098) (lf 3162411)) (node (lf 121508719730843) (lf 68723570860077) (lf 66527500754985) (lf 3441003)) (node (lf 11879653513) (lf 14027399367) (lf 1080992568866095278) (lf 138548666662936))) (node (node (lf 10403045515) (lf 63225878470707) (lf 6241820693) (lf 1139544861982818492)) (node (lf 1253401) (lf 66524816023577) (lf 121510733389981) (lf 3473719)) (node (lf 1288081172219478030) (lf 139100906021021) (lf 1117024664621220008) (lf 3539315)) (node (lf 129205167038635) (lf 113813212455051) (lf 132507057660081) (lf 119858445107246))) (node (node (lf 43433863536651) (lf 1089973376620331187) (lf 14497235142) (lf 3293443)) (node (lf 3959660571) (lf 136902151184537) (lf 14765719760) (lf 3522881)) (node (lf 12081004712) (lf 106115557171377) (lf 1062978719843958954) (lf 3539325)) (node (lf 11611234445) (lf 7315628109) (lf 2007157) (lf 138550679928886)))) (node (node (node (node (lf 1105927) (lf 131955220676686) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 1712209) (lf 2039929)) (node (lf 12013707411) (lf 31339772796967) (lf 14564270233) (lf 3490079)) (node (lf 981886983818403986) (lf 103366643826842) (lf 128108608643271) (lf 3162467)) (node (lf 1035927981128999046) (lf 15503794375) (lf 1135037413930401964) (lf 2031736))) (node (node (node (lf 92369178402950) (lf 133056611369066) (lf 92369178402950) (lf 92369178402950)) (lf 132504104607917) (lf 16309199059) (lf 14020102025498824900700)) (node (lf 1677910023) (lf 100617260679318) (lf 1810525) (lf 3408175)) (node (lf 121508719730829) (lf 68723839311917) (lf 13282196222757367775272) (lf 3178861)) (node (lf 15637749897) (lf 14564335817) (lf 70926084186161) (lf 113260167282716))) (node (node (lf 13624369291) (lf 11289920813158069854226) (lf 14295916693) (lf 8658067577)) (node (lf 101715094462613) (lf 136901614297269) (lf 16980353229) (lf 3359035)) (node (lf 4362346521) (lf 139101174472877) (lf 1630362445917470794) (lf 3252619)) (node (lf 837765199746654346) (lf 129207314800843) (lf 1666395641519816754) (lf 133052584837166))) (node (node (lf 5301985295) (lf 3825639475) (lf 14497136790) (lf 3449251)) (node (lf 3959644179) (lf 9150418326558640242840) (lf 14497218720) (lf 3293509)) (node (lf 56628540153895) (lf 869298094524989600) (lf 68726792478765) (lf 3441023)) (node (lf 15906250925) (lf 14832771277) (lf 68727329415221) (lf 126456320278586)))) (node (node (node (node (lf 2617434119) (lf 126458467762266) (lf 2617434119) (lf 2617434119)) (lf 35737416622125) (lf 14027448521) (lf 13872528070710125068344)) (node (lf 12013756563) (lf 1396146674501828646) (lf 12765570287955625001034) (lf 3227941)) (node (lf 51131384569883) (lf 1548349) (lf 15504007335) (lf 3424615)) (node (lf 7046766631) (lf 15503777927) (lf 1974479) (lf 102264782405656))) (node (node (node (lf 2885804043) (lf 136355548954736) (lf 2885804043) (lf 2885804043)) (lf 1080969475564880044) (lf 14698569875) (lf 139104664527069)) (node (lf 10256632912558071889926) (lf 35737953558569) (lf 68725718491165) (lf 3522863)) (node (lf 8117414157133615939724) (lf 106115557187765) (lf 136904835915945) (lf 3375473)) (node (lf 58827831877675) (lf 15638012041) (lf 13577380161132188794928) (lf 131951865233436))) (node (node (lf 112710479093899) (lf 133602945179827) (lf 16443482325) (lf 8658034753)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 139103053652125) (lf 3522875)) (node (lf 12953329821) (lf 9298023808193998979228) (lf 15906726115) (lf 3449251)) (node (lf 3288703019) (lf 981897982156300426) (lf 134706483716275) (lf 105565330604086))) (node (node (lf 113259295359110) (lf 7852204085) (lf 66526426767385) (lf 3383707)) (node (lf 6107389979) (lf 33539064487963) (lf 194620672491619) (lf 3408207)) (node (lf 56628540137479) (lf 106115221553312) (lf 13429788191944845393964) (lf 1245208)) (node (lf 8707709976289488486540) (lf 15906480269) (lf 13724936103172250435636) (lf 136351925076026)))) (node (node (node (node (lf 13355786375) (lf 136354072559706) (lf 13355786375) (lf 13355786375)) (lf 62126769446959) (lf 1080978823360118984) (lf 136904835801273)) (node (lf 46731190542357) (lf 101717107957927) (lf 12765570287405265141786) (lf 3162407)) (node (lf 88521223397517) (lf 68723839311931) (lf 66528037642343) (lf 3211625)) (node (lf 11879653543) (lf 5973286983) (lf 1925295) (lf 126454038577176))) (node (node (node (lf 5033517067) (lf 138555109113976) (lf 5033517067) (lf 5033517067)) (lf 63225610018867) (lf 5973385299) (lf 139104597410012)) (node (lf 12282175639) (lf 66524279136281) (lf 14832853149) (lf 3309875)) (node (lf 1288047087359016974) (lf 103916399665309) (lf 136904835670185) (lf 3482023)) (node (lf 10994736874783114616842) (lf 58829979639883) (lf 16175145169) (lf 100067235512366))) (node (node (lf 112161730035853) (lf 133603213631667) (lf 14564352199) (lf 3195139)) (node (lf 7969822190145161576584) (lf 136902151184565) (lf 778319) (lf 3408193)) (node (lf 160532187676712) (lf 11806492703664571351088) (lf 130307900334251) (lf 3375485)) (node (lf 7315267629) (lf 5436448843) (lf 134156727894194) (lf 128655075131446))) (node (node (lf 1812127763) (lf 16443154611) (lf 2040025) (lf 3244315)) (node (lf 102814874558611) (lf 1414163272302936090) (lf 16242229475) (lf 3342675)) (node (lf 100617059377319) (lf 1745097) (lf 139104127639725) (lf 1523770)) (node (lf 26941189316623) (lf 43435743043599) (lf 139104664576213) (lf 126456722931776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21063bd821f0f01 0x32421c3af0705 0x1dac38a4845817a 0x1a1e3b586868e2b) (w 0x1dac36e48478dba 0x212e07b81409093 0x1b9a03ac04900e9 0x19cc37246e78cea)) (q (w 0xc3a426c68f06ca 0x1d5c3aa484f81c6 0x1cea429c6e110a3 0x1d623aac7550eae) (w 0x215634886170cea 0x1ab2242c4850705 0x21663a888578ed6 0x3242dc51f0c25))) (q (q (w 0x1da4326485d8042 0x21863a8885f8cee 0x1c62367c76b0d9d 0x219628588638ce2) (w 0x1ab2433c86110b5 0xf3c25348699092 0x21ae15882aa879f 0x1cda436c3e91085)) (q (w 0x1a42437c7690ed6 0x1d3c39846918cea 0x80a2bbc5770d2e 0x215c39b487182e6) (w 0x21d610f836490e7 0x1932430c8610c2d 0x1a3c33987738ee6 0x1acc39f868c90ef)))) (q (q (q (w 0x21ee18e87b690f3 0xaba43ec0ad0555 0x2f4237487f82d2 0x220e07b81429103) (w 0x32442c1b90409 0x1d6c35d488784c6 0x57c12786930d77 0x222e15d82969113)) (q (w 0x1832446c31f06bd 0xc8c318488f850a 0x16d2448c64f0be6 0x11ba449c21d0a56) (w 0x16d244ac3a7075e 0x50a44bc6190eaa 0xc5c427489990f2 0x1a341b08143109f))) (q (q (w 0x1acc33b86710dba 0x9e413246ad8d5a 0x7940f486409137 0x227e36786dc913b) (w 0x13ac276844910d9 0x18a2450c4ab0952 0x211c0a248a3890e 0xcec3fc48a586c6)) (q (w 0xb740b348a7900e 0xd441a387e89153 0x14e431048a7914e 0x22b633b875e9157) (w 0x1be206bc2d701ad 0x8c41bb46f98e7e 0x22c620e84ee915f 0x59a37dc70d0df5))))) (q (q (q (q (w 0x7ac11888b38696 0x1b1245ac37706e6 0x1d8c36f48b78cde 0x40400648b98ec2) (w 0x1dac38048bb81fe 0x22fe33986d4917b 0x1a24368c7630da1 0x22fe45f87069183)) (q (w 0xd52461c8bd0ebd 0x23161b9837703d6 0xdec463c66b0de1 0x105c1c148c98d3a) (w 0x13bc26784cb1197 0x12ec46548cd89d6 0x1dbe3b7864c9197 0xe0c267841509d9))) (q (q (w 0x233e466848f0916 0x234626784cb0705 0xd3c32281ef06e9 0x22a617188a891a7) (w 0x119a242c47b0909 0x19c435948d5886a 0x2366371820711af 0x43a46dc2b10535)) (q (w 0x1f0a087c1110016 0xe0a088c7fb0b4a 0x214c30b47c3882a 0x215642a813e90a7) (w 0x1a3c14d86730d91 0x13b443684a68d93 0x22dc345486d897a 0x1acc39f877091bb)))) (q (q (q (w 0x238610388df8c9a 0xdd235bc6750d6d 0x23961a788e38452 0x1d82473c4c50705) (w 0x19cc34748e98ec6 0x23b6243862491d7 0x1a52477c1a302cd 0x1b360af86cd0eba)) (q (w 0x59a478c22b02cd 0x19cc35a48f38452 0x1af2339c68f040e 0x199634c82510cca) (w 0x19ae0af866b0d39 0x1892347c3d10955 0x8ac479469d8bf2 0xdc40f1830c91e7))) (q (q (w 0x17f447748f58672 0xc3a477c6250c52 0x72400648f7867a 0x23ee21b846a91f3) (w 0x1b0a2bbc57702bd 0x23f614e82fd0da2 0x177a47fc3d10019 0x13400649018bf2)) (q (w 0x241646c83629207 0x4fa483c7630e05 0x193c402490991ba 0x106c273490b8ca6) (w 0x180c29c88d10706 0x1882486c6250c52 0x1964402490f8bf2 0x8bc1ba49118caa)))))) (q (q (q (q (q (w 0x2aa48ac34f1227 0xa1e1438459025a 0x1acc338868d0289 0x22e04582868d67) (w 0x129a143c4df0f89 0xc743de47c587a2 0x21243b44917863e 0x1eca3b4c64d06c6)) (q (w 0x20ca424c7ef063a 0x142248cc7b50662 0x137c409491b8a3e 0x21364268144923b) (w 0x2aa164c6cd0591 0x1acc103427d84fa 0x1fbc07387b28d67 0x247e43b81448d9b))) (q (q (w 0x248619b82530619 0x1c8a491c6710e79 0x24963a887238ed6 0x249e19481b905fd) (w 0x24a60b0816505dd 0xc34188809704d1 0x24b63ab87449257 0xf623b5c76b0e81)) (q (w 0x24be25484ad07d6 0x8ca498c25d061d 0x22e41b04233834a 0x5cc40b49338c66) (w 0x1d8c36149358fb6 0x22b43a049378e86 0xd52456c6330e83 0x1d4430c49398502)))) (q (q (q (w 0x9e4140830e9277 0x24fe0f18166927b 0xc3c18a81e503a5 0x250e3ad865a9283) (w 0x25160af80050d26 0x1d0a4a3c1b50376 0x1dac3a847438ec6 0x252e0dc82089293)) (q (w 0x253641882bb1001 0x253e102886906c5 0x25460b4823b054d 0x196e32e865b0009) (w 0x174232ec8e90e71 0x1d8c35749538bd2 0x255e19f816692ab 0x256615c82bb0f49))) (q (q (w 0xdc244fc89f05fd 0x5840b1823106aa 0x1fdc0dc87d092b7 0x257e13d826892bb) (w 0x1b5a4b0c0910019 0x17a431946758cea 0x258e0b9850a8daf 0x1b1a4b2c6cf0ebd)) (q (w 0xaec1b249678ce2 0x25ae28f861892d3 0x1cf639e86710dc5 0x6324b6c3170c85) (w 0x1340e7496f833e 0x25c642c8618839f 0x129c260c4c111cd 0x25ce229860891cf))))) (q (q (q (q (w 0xafc05889090531 0x25d608384a89213 0x1b4c4bbc73f0e51 0x259e4b387188da7) (w 0x191431f82890c11 0x25ee12382fc92f3 0xbfa4bec1b90aa5 0x1b4e0dc85530da6)) (q (w 0x1b0c4bfc7630e49 0x260613d82648d87 0x9a24c1c2d106e1 0x171c2c6498584fe) (w 0x1d143ab87268b8f 0x261e33a82fa8e8b 0x1c92439c8730409 0x5cc14b495592aa))) (q (q (w 0x262e22b86449313 0x59a4c6c5e91029 0x12e4465498f869e 0x264627584ef1197) (w 0x190a4c9c41909cd 0x87c3c54995867a 0x2666420878a932f 0x18d24b5c64b12d5)) (q (w 0x18342ef499b8ad6 0x267e15f8804933b 0xe344d0c4790705 0xe624d1c47108d6) (w 0x11c423589a58752 0x11f41c6846e934f 0x15541fe850a9353 0x19b433787250e2e)))) (q (q (q (w 0x6e410486af0d62 0x16442b343fd89ea 0x19b621a84ac8b23 0x11aa392c56b0b6d) (w 0x1d5c38b49ab89c2 0x1d5e13582aa8e2f 0xe0a4d6c38d0705 0xca43d649af8976)) (q (w 0x26ce22883829363 0x26d6011802b0819 0x12a24dbc09108d5 0x152c2da49ab9356) (w 0xe0a4dcc2030a0e 0x26f623c89bb88fa 0xe0a4dfc39508e1 0x139c23783e9074e))) (q (q (w 0x270e24683829383 0xaba4e2c9490c2d 0x58417849c78476 0x185c4a485d09393) (w 0x166c27f49cb8bd2 0x112c1c149cd8ace 0x18a4142860a939f 0x12e44d749d18c42)) (q (w 0x8e40b0823693a7 0x1ffc27a8800846f 0xca445685d08473 0x119a4eac64b048e) (w 0x179c31044098812 0x147431449d78a3a 0x1c644dc49d98562 0x19bc33887370d62))))))) (q (q (q (q (q (q (w 0x1b0436286c70cee 0x192c15f851f0536 0x9e4175466f82e6 0x18940d685428ce3) (w 0x6a431446c18c42 0x1b1e4bb85528d8b 0x1c6632181f30b19 0x105c3e149b98c7e)) (q (w 0x276e46b82048f87 0x277615581a10319 0x10544e749df855e 0x102c23349e1882e) (w 0x1e124f2c4ef13c7 0xa041ba49e789b6 0x58c0b2823506ee 0x279e4f3878293d3))) (q (q (w 0x19de33b875f0c69 0xdec00289430dd5 0x168c2cf84fc8dd7 0x8f412289449287) (w 0x27b6144860c93d7 0xd3409849ef8c76 0x250c2ef49f180aa 0xdcc0d282ee93e7)) (q (w 0x10741c149f586ea 0xfa41d789a093ef 0x27e627985de9343 0x13aa4fdc25f055d) (w 0xc524fec4ef07de 0xce418849ff84be 0x2326464815e9403 0x280e1bb81eb06e5)))) (q (q (q (w 0x281627683af09d5 0x1e0a503c4530c7d 0x282e4cc8a098b2e 0x59a506c53f0c41) (w 0x10d42354a0f8342 0x13141e484aa9423 0x220624288809427 0x12a450ac4570bb9)) (q (w 0x12f43214a178866 0x14fc24186209433 0x18840d686249437 0x11c41d4846a943b) (w 0x1996332815e943f 0x304510c0c30019 0x12b41f584a89447 0x25c182810a944b))) (q (q (w 0x28a612f85e4944f 0x1a22515c2cb11e5 0x17a44304a2d8ec6 0x125c483876c945f) (w 0xf043754a318c9a 0x230417f43bd877a 0x28ce23f846a8783 0x12a4253804f07b1)) (q (w 0xa6446e8144946b 0x28e60f98166946f 0x28ee329833106c1 0x28f613f85d90c11) (w 0x214e32b885306c1 0xdfc51fc41f09cd 0xfd42c74a418702 0x125c33b87008b1f))))) (q (q (q (q (w 0x1c062b5854e8cef 0x1c0a521c15306e5 0x12244e14703945a 0x27de20d89f69387) (w 0x28b61df80e90939 0x1ca6394873f0e09 0x1cfe1df8555092e 0x291613f82890619)) (q (w 0xc2523c0e70281 0x88c2da4a498356 0x293612f85de9497 0x1782525c52b1495) (w 0xa62527c5e70476 0xb940b348dd91ba 0x294e0e689fe94a3 0x11b252ac76d0c99))) (q (q (w 0x1d8c3b64a578732 0x1db632687618ec2 0x1bc41bd4a598c5e 0x296e16881668de3) (w 0x18c252ec18102cd 0x5644674a5f8ebe 0x298e2e1862094c3 0x1d8632687610c69)) (q (w 0xc04532c6750ee9 0x1ba43654a678c9a 0x193414c87750d97 0x29ae194876094d3) (w 0x29b6233802908d5 0xdda537c32905f9 0x5641b94a71835a 0x29b41cc846694e7)))) (q (q (q (w 0x29de239846694eb 0x139a53cc47f0d81 0x9c0c64a7b88fe 0x29fe15482ab14fb) (w 0xaa4155816314f9 0x139a53ec88f0c1a 0xe0c540c3f507e2 0x21be437864c9507)) (q (w 0x1412542c2d902cd 0x6941564a878a3e 0x2a2e16882a89513 0x177a546c27902cd) (w 0xdea547c5fd04ae 0x197431746ed8dda 0x2a4618182648cbb 0x1882549c5330c41))) (q (q (w 0x17e431f4a95889a 0x2a6607b8300952f 0x129a54dc1a90a85 0x150a54ec3c90976) (w 0x179c3194a9f8346 0x2a8e07b849c9543 0x1772377c6ef06f5 0x9fc3064aa589e6)) (q (w 0x1a92553c5dd0bca 0x14c21bdc37b118e 0x65e282850b032e 0x1c1a352c47f14e9) (w 0x42425647078e1a 0x231e532864c8e1b 0x1172532c381083d 0x11e453a445d814e)))))) (q (q (q (q (q (w 0x231e46382fc9553 0x59a555c4cb0c7d 0xc5c1b84aad845e 0x2ac620f84ee955f) (w 0x16e2559c0e30935 0x234431f4ab5881e 0x2ae61c98466956f 0xd9251fc44b147d)) (q (w 0x13c1eb4abb8572 0x2afe16a8624957b 0x2662047c08f04f9 0x115c4f7427d86b2) (w 0x216e32a885a9333 0x282a425c4dd1095 0x195444949ef86b2 0x282e2668a409127))) (q (q (w 0x12333c6670009 0x197c00246698cd2 0x198633080048cbf 0x57a002c6630009) (w 0x1a540af46638d26 0x1a5634b815e8d27 0x57a34bc69902bd 0x1dd4326415f8d36)) (q (w 0x19363b8864c8d33 0x1a12341c7630d05 0x1d6c38746858dd2 0x1ba63ad86f28d37) (w 0x1a9a34fc75b0d3d 0x1d7432f46a78eb6 0x1a4e3ae86928cbf 0x1a52330c74f0cc1)))) (q (q (q (w 0x1d3c37646958e9e 0x1639a80048ddb 0x1bf234bc7350d2d 0x1c2c33346f38e16) (w 0x1bbe38586ee8ccf 0x28f2334c6db0cd1 0xfc42e346db889a 0x1bf6329888c8b8f)) (q (w 0x1882385c3eb09cd 0x241c37b470f8b7e 0x1d3e36882fc8e6b 0x226a3adc0ed14dd) (w 0xd6c30a475d8542 0x1dc618e83608ec7 0x1dd629285271191 0x277a446c04d03a5))) (q (q (w 0x43251ec009012a 0x2502537c30f009a 0x1b72560c00b0132 0x21bc2db4ac390be) (w 0x2b1e1188166958b 0x1afa564c7030285 0x8bc5634acb8cce 0x2b3e111815e959b)) (q (w 0x28523a7c74f0d11 0x11342f24a158896 0x16140b34ad18bbe 0x1c6638c8aaa95a7) (w 0x2a4a555c32f0cd5 0x241c52a4a938bf6 0x2b5e25a8a2c95ab 0xd92552c4211549))))) (q (q (q (q (w 0x19a437f4ad99586 0x1782215c4b10856 0x8ec4fc44b18842 0x1d862b5876093f3) (w 0x191256dc23b10d5 0xac45574add867a 0x2b162b58ac4955f 0xaa256fca2308e1)) (q (w 0x10842544ae1833e 0xfa42534ae381c6 0x12ec53d843515cb 0x2ba61cb847095cf) (w 0x2bae3b988eb0281 0x2bb610a831706e9 0x18ca577c8c30935 0xefc33b4af18ebe))) (q (q (w 0xb7c52846778ad6 0x2bce561836094a3 0x101a577caef0c65 0x211c1b04af58df2) (w 0x2be611d887c95ef 0x1c8257dc5e70b99 0x24943804afd8cd2 0x24962f484f510b6)) (q (w 0x89e34986b9044d 0x232257fc34902cd 0x8d22b8c5730ae2 0x15ce1bb837303d6) (w 0xdd2580c23b0b9d 0x16ca581c22f0672 0x16fc54a4b0590de 0x26e2583ca35152b)))) (q (q (q (w 0x180c31f4b098c06 0x2c36210846a9617 0x1cf61b2873d0b71 0x2c3e07484b50935) (w 0xc3a51ec09b1479 0xb4c5214b118476 0x2c5601284709627 0x101a58bc3f112f1)) (q (w 0xefc5184b1980c2 0x2c6e33486f49463 0x2c7626a84d70705 0x11762ff842f08b9) (w 0x281a58fc66b0e65 0xe1458c4a0788a2 0x2c8650389789633 0x10f2591c56b0c5d))) (q (q (w 0x2c962378467012a 0x17722bac7310ae9 0x11ba593c5ff085e 0x18042ef4b29817e) (w 0x2cb61f683d89657 0x932597c19f02cd 0x2540064b318522 0x2cd60618ae89667)) (q (w 0xf861f383e10a9d 0x119a59bc66b0e41 0x28545534b39871e 0x2c8e2f48b229677) (w 0x290a59ec27f02cd 0x23c06e4b3f9152 0x2d0e351817a9683 0x2d1618a834503a5)))))))) (q (q (q (q (q (q (q (w 0x2d0a5a3c33d0621 0xe5c2374b438cce 0xc544af83109693 0x2d361c883829697) (w 0xd925a7c23b0531 0x4041884b518dba 0x325aac1cd16a7 0x2d6605e8b578172)) (q (w 0x1da25adc9f709d9 0x26c5604b5d863e 0xc3c0f1888c9583 0xb14111835e96bf) (w 0x18cc2f985f10ae2 0x22c0704b618c6a 0xc42045c37301be 0x13aa5b1c339038e))) (q (q (w 0x2c925b2cb5b08f2 0x2c925b3c37f074e 0x17425b4c37f071e 0x2db611d8b6b8842) (w 0xaa2507c281141d 0x130c1c14b6f84be 0x1aa40df44c7898e 0x75c5b8c695037f)) (q (w 0x2dd61c8846e96e7 0x18fa5bbc2d506e1 0x9e41354b798b06 0x2d225bdc2af055a) (w 0x115c4e84b7d8186 0x11441f7884296ff 0xdfc29c89d09087 0x2e0e30586249703)))) (q (q (q (w 0x18a25c2c2e902cd 0xc7c1b04b8785ce 0x2e2e18f83629713 0x9c0d082a30315) (w 0x2512151c46f0a36 0xb3c3114b8d8496 0xd143224b8f8c0a 0xd043214b918afe)) (q (w 0xc1c2b34b938c0a 0xf24509857d0c8a 0x156c31c892a9427 0xdfc1d889d0972b) (w 0x198c35381bc972f 0x1dbc49685cc9733 0x24c6498800c9737 0x182a5cec25d055d))) (q (q (w 0x11c0064b9f8512 0x2e8e16c86289743 0x18140b34ba58a6e 0xfa41f58a7a974f) (w 0x150c0b1860a9753 0x2eb612e800c9757 0x60c5d7c25302cd 0x2ece50e81669763)) (q (w 0x59a5dac1f30c85 0x2c40a04bb78b0e 0xfd41f684a69773 0x2ef605684709777) (w 0x290c57fc34d15fd 0x2f061f78382977f 0x19025e1c25f061d 0xce41b84bc58b0a))))) (q (q (q (q (w 0x2f2612f8a7e978f 0x2f2e1bf86030d81 0xf3a5e6c57f0c81 0xe0a5e7c457089a) (w 0xec43104b099612 0x1304585838297a3 0x2f4e144830e9617 0x2f561c1857d12f1)) (q (w 0x2f5e1bf838d1649 0x19aa459c34f1165 0x141a5ecc2210446 0x325edc52702de) (w 0xdca5eec1070212 0xfac4d94bdf85aa 0x2c36586849a97c3 0x2f8e21c80c108d5))) (q (q (w 0x10bc5f2c5fb0bb9 0x2fa6131831497cf 0x9324e7c3eb139d 0x19840df4beb8d7a) (w 0x198433c8070837f 0x19e6224843c80e3 0x2fb61c0858312f1 0xba629b82e90c51)) (q (w 0x16325f7c3f10705 0x7c402e4bf18702 0x16e20f8c133026a 0x10e42334bf38a3e) (w 0x221c1874bf5871a 0x22fe45f82fe97ef 0x2fe621a838d08cd 0x18925eac8d117a9)))) (q (q (q (w 0x210c3104bfb8c0a 0x123446848438c7e 0x2ffe27784ed17fb 0x190a600c0b1146d) (w 0x18043204c038c02 0x1cae37d872a980b 0x2942603c67505fd 0x10544e14c098b0a)) (q (w 0x303617286289817 0xdc2607c1ef0c81 0x1ae41124c11842a 0xcdc0b342258d26) (w 0x304e229860a8d73 0x59411a4c158c46 0x17c42b84c1782c6 0x3b424d4c198be6))) (q (q (w 0x2cce0138b329837 0xc4260ec39508dd 0x12042374c1f8392 0x308e16387e49843) (w 0x1f9a612c1cb0629 0xca431a4c278662 0x14a429585709853 0x30ae04288888ae3)) (q (w 0xd824abc34312ad 0x198a616c2c3065a 0x2e2a617c2170436 0x11ba44fc31f113e) (w 0x3d433349ad935a 0x13341c14c3181e2 0x86c0af4c3389a2 0x9ec18a4c35842e)))))) (q (q (q (q (q (w 0x132c3224c378622 0x133c61387a89873 0x11242ee4c2789a2 0x9ec3214c3b88a6) (w 0x30fe0448888987b 0x129a4d7c451135d 0xdca620c4ab0132 0xc3a621c34905ba)) (q (w 0xd241b94c4584c6 0x7ac0f78644988f 0x96c2fe85de9893 0x3136012846e9897) (w 0x1ae2552caa50e01 0x25c1864c4f8672 0x13740a14c518622 0x2445d04c5381d2))) (q (q (w 0x249c4b2899a9743 0x130425449658652 0x315e0b4820698ab 0x1b025bfcb7f0c41) (w 0x189a5d5c9d11756 0x1adc62b4c598bce 0x24de49b829a98af 0x11ba62dc96108d5)) (q (w 0x142a599c4671666 0x17324b3c29b12ce 0x15424a4c85b1292 0x25dc2da850703f6) (w 0x3176325892310c6 0x21ce39281b910e5 0x317e1c184510951 0x11ba630c2a50629)))) (q (q (q (w 0x112c5e04c638cf2 0x9925e0c4ad0956 0x31962f285dd04fe 0x269a633c1e902cd) (w 0x10d42f24c69886e 0x177413f85e498d7 0x7644a24c6d886a 0x31b413285e498df)) (q (w 0x7245a54c71886a 0x317e5128c5e98e7 0xe544df844908dd 0xc5419b826898eb) (w 0xe3c1c14c778622 0x58c0d0875698f3 0x25123abcb7b031a 0x17320b6c17502da))) (q (q (w 0x1a9c3314c7b89ea 0x31fe3a185d098fb 0xa5a640c6b70405 0x9fc3204c83848e) (w 0x2aee10f8aba990b 0x11ba643c22f178d 0xbaa644c3b50756 0x189450e828106d2)) (q (w 0x322e31d8b9e85d7 0x32360f481f500a5 0x11c423580251349 0x1d5c0118b7a934b) (w 0x156c36d8640991f 0x11ba2adc311061e 0x13d43c64c91871e 0x325648b877e9927))))) (q (q (q (q (w 0x12aa5a2cb45061d 0x7bc2c64c97895e 0xbea64cc3710c82 0x1f0a191c23d0646) (w 0x326e27584ef099a 0x13b264ec5890c89 0x5a44e34c9f9816 0x328627a8818938f)) (q (w 0x46a651c56b0c61 0x173a04ec0eb013a 0x17e452640eb89ea 0x9ec5488566994b) (w 0x15f431f864107d6 0x177c2ee809b1386 0xd143204a918bf2 0x226c13c81670afe))) (q (q (w 0x26c5488625143a 0x2a462fc85df0bba 0x822653c06f0f05 0x1bc48f4ca991be) (w 0x32b610f884c9957 0x12aa55dc6591575 0x32c61e48caf8976 0x17724c4c9890ef5)) (q (w 0x39c3d74cb3886a 0x196441c4cb58fd6 0x13bc09184d8996f 0x7cc1888cb989ce) (w 0x136453d4cbb9136 0x2a4465d81f70686 0x10d41d8837f06fa 0x71c2c9859b0d82)))) (q (q (q (w 0x189413c81671136 0x177c2ee809b143a 0xc4265dc47f0c42 0x7bc0f58567157a) (w 0x1141eb4abd838e 0x2af465d81f50ace 0x1b041be859d086a 0x226c0e385930b36)) (q (w 0x2874312827902ce 0x11fc2ef85dd0136 0x32ee3488142957b 0xc7c4c3c9870d31) (w 0x32fe03787fa997b 0x6f4660c6670d55 0x84c2d1818e9987 0x1cd639a8402831f))) (q (q (w 0xdd2662c5a51469 0x70c0b34cc7989e 0x332e47c83109993 0x3336251844b0879) (w 0x333e32084570c11 0x2b444474cd18c8a 0x10dc2344cd38bbe 0x335e140830c99ab)) (q (w 0xd142bf8ccf1721 0x33661a2892a999f 0x16324c5c98b0c11 0x19040e983f50b32) (w 0x18fa66dc89d0c86 0x9e466b4bb5976a 0x6940d0821299af 0x181e4c5860699bb))))))) (q (q (q (q (q (q (w 0x59a4c5c1c30ef5 0x243c26c4cdf8596 0x32242a24ce194f6 0x11ac30e85dc99c7) (w 0x339e2d189a699cb 0x1c4e335871309f1 0x4ea200c3bf0801 0x33a626884ed07e6)) (q (w 0x63a675c439134d 0x2bd43824ced99ba 0xaba57ac497070a 0x10c41c14cef830a) (w 0x24f4134830e99e3 0x33d61688cde99e7 0x20ba67bc98d1021 0x17a43c64cf98bd2))) (q (q (w 0x17a440e4cfb8f22 0x164c2ca84fc99fb 0x13ac4fe84d899ff 0x30ee61d8aa69a03) (w 0x1902681c1a5127d 0x13d43ee4d058bf2 0x342619b83729a0f 0x342e1b9833711e5)) (q (w 0x1632686c20d19ad 0x179c2584d0f87ea 0xdf41bf84d88963 0xdda689ca051a23) (w 0x343c3214d1585ca 0x11cc2754d0f8c82 0x29b40624d17895e 0xed454f4d1988d6)))) (q (q (q (w 0x18a268dc6230c4a 0x182c229837f153e 0x147c2da4d1d9a36 0x13fa690c21f1a3f) (w 0x2045984d238bae 0xcf41b84b3184de 0x349e29c85c89a4b 0x42a694c8d10c89)) (q (w 0x16542a24d2b809e 0xd0432045458b92 0x27dc2734d2d8c0a 0x34c646886429a5f) (w 0xe62699c3bf0939 0x34d621e8b250012 0x2c16328856b1609 0x187c0d683b50a8d))) (q (q (w 0x187e0dc85508a8f 0x2f1a69bc5350705 0x16842a14d3985aa 0x21943264d3b8b2e) (w 0xb54314486589ea 0x8ac16883769a7b 0x350604d826a9a7f 0x29926a1c27f0bb2)) (q (w 0xefc4194a6586fe 0x351e13f82a89a8b 0x2afc2358d430555 0x3040064d4985aa) (w 0x35363a086309a97 0x353e23383ab14e9 0x3546114834f06e1 0x24c1354d5382ce))))) (q (q (q (q (w 0x59a6aac2ad0552 0x103c2734d5782fe 0x132c2c686489ab3 0xecc0184d5b8702) (w 0xdf424288b09abb 0x358620c8ca69abf 0x29ca5dcc14b1771 0xeac3144d6385ce)) (q (w 0xcec1b94d6588ce 0x39c3d44d6785ce 0x35ae25f88a09ad3 0x35b627684790f85) (w 0x8d26b7c9bd09dd 0x1bc3ec4d7193ee 0x4ec020805c9ae7 0x11f44d7405d826a))) (q (q (w 0x171e0f785c6826b 0x3332645c4571915 0x54c6214ccd8132 0x359e0a98d669887) (w 0x2a8a5c5c6531715 0x19443924aa389ba 0x1b5e32786d68e4b 0x33ba4cdc6511335)) (q (w 0x136c5164cef8186 0x117623d845c945b 0x2b5a587c4dd161d 0xebc5b34ad789b6) (w 0x220e26e888296cf 0x333a616c64f1859 0x19546904ccf82ca 0x35962418d649a43)))) (q (q (q (w 0x33124b2c65112c9 0x19544334cc58b3e 0x28be3278a2e90cf 0x24ca39fc4db0e7d) (w 0x1c03d49338ca6 0x135422e407980f2 0x11762418bd680f7 0x2c8a241c5a519cd)) (q (w 0x13145094b238caa 0x227e329889e9427 0x28c2639c00b18e5 0x194c5ae4a3189b6) (w 0x32f63298cbc96bb 0x3382439c65110e5 0x7a42c64ce188fe 0xcf419b860c99cf))) (q (q (w 0x35de4948bc69aeb 0x35e602784a507b5 0x2c524cecad11339 0x6145bd4b158042) (w 0x1c004810a9af7 0x1fe419889329afb 0x360627a85069aff 0xdc26c1c5990ef5)) (q (w 0xdc26c2c2cb0696 0x270c55f4d878596 0x9ac004818c9b13 0x36361cc846e9b17) (w 0x2a126c7c0210559 0x61c68d4a85859e 0x201c2b585509b23 0x36566c882ac9b27)))))) (q (q (q (q (q (w 0x365e415851f107d 0x28fa6ccc34f19e9 0x199a51fc37f0702 0x36641ba4d9b8072) (w 0x1a840bc4d9986ee 0x14be59b852e82f3 0x177a350c45b0151 0x19742da4b378a2e)) (q (w 0x188c13f82aa8cbb 0x209c28f883a9b3b 0x208c28f88309b3f 0x368e1df849e9b43) (w 0x11aa6d2c3bf0aa9 0x355c1544da7889a 0x2c3c46186329b53 0x36b607f800c9b57))) (q (q (w 0xc3a6d7c22f1a71 0x22341874db18122 0xcdc0b28921111b 0x2440c682a69b67) (w 0x12f456e42a78012 0x2b726dbc57b1b6b 0x8c44c14db98af6 0x36ee05f82aa9307)) (q (w 0x15526dec25f19a5 0x161432247298e52 0x26740c184fc9b7f 0x16143038bc49b83) (w 0x371626889bc9b87 0x16461e98cb10b21 0x2dba199c33302bd 0xc325e4cbc9033e)))) (q (q (q (w 0x2f1a6e3c213053e 0x11343054dc98452 0x13d43a085d29b97 0x17a441a4dcd9336) (w 0x82c1b84dcf9072 0x2e62105c3371242 0x1a5c36c4b9983b2 0x37462f487e48db3)) (q (w 0x374e172822b06e1 0x3144188804f0219 0x375e2ec8d189bab 0x1f7a6ecc51f0c29) (w 0x29b26edc56b0b3e 0xf4c3864ddd886a 0xc441a18bae9bbf 0x97c1864de1862a))) (q (q (w 0xcec07f830a9bc7 0x2dbc01382aa8617 0x2ebc1554de584be 0x2e826f3c0270302) (w 0x33343214ba18042 0xea44d94de98db6 0x333a4d9c46b08e2 0x333e19c81c71bc6)) (q (w 0x18226a5ccef1a95 0x2fc66878cd117e2 0x12946ea4deb850a 0x363e0118d8e894b) (w 0x37b61d883af0c51 0x182e12f82530c15 0x33426f7c18302cd 0x12b26f8cbf103de))))) (q (q (q (q (w 0x3041554df38776 0xaac5d882ac9beb 0x37de3a086d69763 0x37e6327876d0dad) (w 0x12c624d84b10c65 0x1dcc42f87070ebe 0x305660a8d3c9bf7 0x30c1564dfd8a76)) (q (w 0x2bc642f8af09bff 0x38063118c130c51 0x22a701c2e50a6e 0x5641bb84eb034e) (w 0x38160ac83768117 0x91c14c4e0785c6 0x35366a685ce9c13 0x2932705c341061d))) (q (q (w 0x1443364bd397a6 0x23641af4e0d809a 0x202c0b987d891b3 0x384611883709c1f) (w 0x141a709c1b90efd 0x5cc3c34c939926 0x1ec270bc77d1c2b 0x50c4418e1981ce)) (q (w 0x19042e286229c37 0x1d142e745c586e2 0x1d1612384f50c3e 0x8bc7088ba70b89) (w 0x2e9e45985c586e2 0xbf40dc80e70f69 0x386c34486d105f6 0x180c4fb85c89c23)))) (q (q (q (w 0x171429d86230c72 0x188a2e2cba70462 0x6e43c44ba78bf2 0x386607b8e189c3b) (w 0x1724421860313ed 0x186c29c8ab69087 0x210e2e283671086 0x34c630d85391a61)) (q (w 0x387e1b685c109dd 0x387c1ba84e30b91 0x34c4320861d0c8a 0x171460485c51086) (w 0x187c36182968b8b 0x1b0e12384f502e6 0x1902421c33d0619 0x3a43d54c09867a))) (q (q (w 0x1e7a70fc0f71a63 0x28b2710c1730162 0xd2c1b94e23920e 0x19ce3398c529c4b) (w 0x1a62713c8eb1105 0x5cc4144c819902 0x26cc2544e298fca 0x2352715c435144a)) (q (w 0x2352716c3ab076a 0x353a717c3a7075e 0x143c049800d07a2 0x28546ee88d50bc2) (w 0x38b41c18be108ae 0x12a45128e2b0cda 0x19443264be1886a 0x80c01b8c6e9c63))))))))) (q (q (q (q (q (q (q (q (w 0x39c5dc4e33840e 0x141c2f389f89c6b 0x22dc38b86151116 0x96c59549f990a2) (w 0x38e60e38de29c6f 0xd8271dc21f06c5 0xab271ec2b9029e 0xb541544e3f9bce)) (q (w 0x303629b8c0c9c83 0x32b2721c14906e5 0x21044014cad829a 0x5cc4114e45932e) (w 0x391e10388850fbe 0x392632c8657106d 0x1212725c56b0c3d 0xaec56c4e4d89a2))) (q (q (w 0x2ebc10582a895b3 0xdc46e4822b02ce 0xce40e28de29c9f 0x12d43298daa9ca3) (w 0xb845c24dab8662 0x284c2cf81ce970b 0x97c2f041cf8ace 0x394e049846a9427)) (q (w 0x39564a1856503a5 0x12724e4c1651391 0xcb4555449d917e 0x17d45ec874c917f) (w 0x1c4427c427784ee 0x17a42f987128beb 0x14be0ce852e9557 0x80c102801302f9)))) (q (q (q (w 0x395e00b817a97b3 0x396630a862d0b69 0x396e331869f17b1 0x147c72ec1730a0d) (w 0x39864bb85509cbf 0xe2e33486f50715 0x196a347c68f0019 0x14cc3114e6381e6)) (q (w 0x15d634a85749ccb 0x1a6234ac0ad123d 0x179c5774c07980e 0x241c2584aef8842) (w 0x55c45044b191d2 0x23040a348a1897e 0xb7c3124e6785fe 0x2d432d4e698bfa))) (q (q (w 0x39b620a84849cd7 0x4c21dbc3b70061 0x1c0c5164e6f83da 0x39ce3e184e69ce3) (w 0x198a2fbc4430bed 0x111c0504e758d3e 0x111e2f38b6a8143 0x2dae5ad848909d5)) (q (w 0x190a73bc4550275 0x18dc3104e798bf2 0xb7616e8a729cf7 0x3762539c67512f5) (w 0xefc3694e7d8caa 0x142c1d085308da7 0x9145334e7f8a0e 0x4f414e4e8181de))))) (q (q (q (q (w 0x5ac4a24e838412 0xc9c7418e8582e2 0x3a0453382fb01e6 0x19d436586b70646) (w 0x2d44a243238d32 0x3bc73143278166 0x39aa740c6631cc7 0x12ec4e14e6b8166)) (q (w 0x261e0dc89869d0f 0x3a2605682b10531 0x22c2745c21d1831 0x270c2774e8d9386) (w 0x13bc26889c29d1f 0x17dc2e94e9189da 0x1d3427b85f78b9e 0x13de331866b0d36))) (q (q (w 0x3a4e03480630ccd 0x57a74ac09b04c9 0x21dc0a34e979d26 0x3a6e46884ea9d33) (w 0x13aa74ec2e711d9 0x9fc68e4e9f8c3a 0x2be417e4ea19a36 0x1b7434386cf1096)) (q (w 0x1902751c0f706c6 0x2a6a752c2850502 0x2a6e34e8ba7076a 0x18142a183b50c49) (w 0x95c5954ea7971e 0x2c7e58f85789d53 0x1032755c3e30af1 0x1ccc2bc4ead8776)))) (q (q (q (w 0x1c8473f4eaf87c6 0xaa2759c66b1d63 0x15d275ac27b0502 0x2d7275bc3e703be) (w 0x1bc4414eb9843e 0x275e4eb86309d77 0x30d261fc26f187d 0x1d8c68f4ebd9d26)) (q (w 0x25f23b1c6570a3e 0x5fc6aa497d877e 0x3b0605682ac9d7f 0xb54299822d14fd) (w 0x1ee42f487bc9d87 0x3b1e15d87a89d8b 0x2d4a565cacb04a1 0x7941ab4b538392))) (q (q (w 0x3f2764c30f062a 0x82207ec6610cfe 0x30d233fc14510f2 0x12c434448798cce) (w 0x3b360e5877a9d97 0xcd2565c0851595 0x1afc12843358db2 0xacc33146d98dde)) (q (w 0x19403580fc9d9f 0x17642ed8abc9da3 0xe0c29f8628957b 0x3b5619887789da7) (w 0x3b5e3bd8cbf123d 0x1dea76cccab0f05 0x96c3c64edb91e6 0x3b7e22b860a9dbb)))))) (q (q (q (q (q (w 0x1dea770cc8b0c49 0x308c3ca4ee391f2 0x267c3cc479592b2 0x1bc0a2499f92b2) (w 0x3b9610f87689847 0x16e25d9c5f91765 0x5cc470486f90de 0x2dc32f867c91c3)) (q (w 0x197e15d878e816f 0x19f641b857b1061 0x9a400581d318a1 0x2236446830c9dcf) (w 0x1df26dfc3451b7d 0x2cb2774c78f0576 0x2aa2b0c0510ac2 0x20e2046c08d08b6))) (q (q (w 0x43222dc7b70662 0x3a440d4b2d808e 0x196c3974eeb8f6e 0x3bbe7388c529ddb) (w 0x314a62bcc570559 0x3dc5754ef18d22 0x315a77ac7851de7 0x315e48f8699015a)) (q (w 0x315a77bc23b118d 0xc743bc4ef9994e 0x202407687ae9df7 0x3bfe0c18d549dfb) (w 0xd940b482b10559 0x14cc3144f01840e 0x3c0e6f2800c8a67 0x432782cbaf14fd)))) (q (q (q (w 0x382a783c0070012 0x59a784c167175e 0x14ec4124f0b838a 0x5a40b981b10a6e) (w 0x1eec198883e8363 0x1c00481129e1b 0x3c3e07b877e8227 0x1892788c0f70fa9)) (q (w 0x25744184f138c06 0x3c56735871c92bb 0xb3616682571b75 0x3c5e32b821f15b1) (w 0x3b922b8c5710b71 0x182c3124ee58cb2 0x3c6e12388c69e33 0x3c7611d80ad14d1))) (q (q (w 0xbb278fcca70ef5 0x329c10242ed834a 0xb842fe86249e43 0x114422c80d885c3) (w 0x3c9612d830e9e47 0x3c9e406856b101d 0x204a763cec70f75 0x1912794c7d90576)) (q (w 0x2e9c3c64f2b8992 0x177c04d889a9e5b 0x3ec3334f2f8bba 0x229c3d640f981f2) (w 0x229e5e58ed281f7 0x14c2769c099061d 0x6e454c453195fa 0x6e43948aa29533))))) (q (q (q (q (w 0x2bf6461862e8e53 0x2fc2798c1731b01 0x370a799c33d158e 0x3cde0b38f35869e) (w 0x1c2224ac4950ba5 0x2ab41ba4f399de2 0x3764418498f931e 0x1fda79dc823105a)) (q (w 0x3cf63f787f31bb2 0x1dfa79fc06f1c1d 0xd2c6874f419c3a 0x17542364f4382ca) (w 0x3d1e14485de9e8b 0x20b27a4c0e7124d 0x2b5a7a5c7f30372 0x2d046dd4f4d9e72))) (q (q (w 0x1bc3f54b41817e 0x3d4677887789e9f 0x1f527a9c8771c35 0x39c3bc4f559ad2) (w 0x226644c82049eaf 0x1dfa7acccb515d5 0x2c0c0b34f579eae 0x3d7611783709eb7)) (q (w 0xdc477cc2151df1 0x3d861678bfa9ebf 0x46a7b1c6911d75 0x2dbc60a40c98192) (w 0xb440b1819f0352 0x3d9e07487ae9ecb 0x20547b4c06f18a5 0xb444574f6b8f7a)))) (q (q (q (w 0x3db67938814915f 0x18d27b7ceb51aa9 0x2a27b8c8151e4e 0x3dce098813708b2) (w 0x2e9c34e83b51a75 0x3d666558f589a77 0x38e279ac1651e69 0x844fd4f758672)) (q (w 0x11c401589a69eef 0x145c2f24f79855a 0xab428c84709ef7 0x3dee7bd82a88a33) (w 0x5140a0806f1969 0x158e2b184a69efb 0x1454447845311a9 0x3dfe21a8cd30bc2))) (q (q (w 0x223c1c084571469 0x7d41eb85669f03 0x14a02cc1e700b2 0xdb473741e787d6) (w 0x3dc41041f5869a 0x15409c4e6f8ff2 0x3e0e07b878480ab 0x5047c2cf0f0f09)) (q (w 0x58c6e08a8a9f0f 0x3e2628b84fc9b83 0xaac4fd82d51b7a 0x11845144f8b84be) (w 0x25964b287ae9f1b 0x367616a8d9d1829 0x3e3e41c8a2f1069 0x3e463fc81b91065))))))) (q (q (q (q (q (q (w 0x1d5a7c9ccab101d 0x3e5651e8b7b0056 0x3bfa7cbc46b08de 0x36bc7824eff82c6) (w 0x321c5d74f0585aa 0x94c6d94f9994fe 0x3e6e5b181669b67 0x2e0a7c7cf8f106d)) (q (w 0x30542a1837f076a 0x2e0e16a8a7f04a6 0x37f616881631bf9 0x3d721c9c39308dd) (w 0x22546944f5d869e 0xd3c2c2822f0b92 0x338c67f8ea902ce 0x3c1a7cec5950b8a))) (q (q (w 0x24ea7cfc1230946 0x171479b493b90be 0x3e8623085dc9e6f 0x1bc7a780f71011) (w 0x343a7d1c1450282 0x3e8434e4c0f981e 0x155c3224fa18bf2 0xd3c5e64fa59166)) (q (w 0x3e9e2fc8d1a979b 0xdc27d4c51f1275 0x3eae1548a7f033e 0x18242c4844d1469) (w 0x2f327d6c6430c8a 0x181e1a7857f0c0e 0x369e4b98da70c11 0x59c51e82d11e05)))) (q (q (q (w 0x3dd42b28ea91452 0x97c187804d0b4e 0x32781c33d1bc6 0x3e7e56e83751f3e) (w 0x37a46d389b30c85 0x7a41868b470542 0x2fc46688d250b12 0x67c5d74faf9be2)) (q (w 0x3ec669282ab055a 0x78c0f480991f3d 0x39446f18a29061e 0x8d27cfc33d04be) (w 0x3a43f64fb383de 0x15c42db4fb58f56 0x305c1448b768ae3 0x36c227808e9f6f))) (q (q (w 0x113e05f8dbb08d6 0x50a34acca70d29 0x34746aa4fb99eae 0x3ef6015818c9f77) (w 0x3552437c51f10dd 0x347a6c5ca7f1b16 0x1e443c4878b0ad6 0x20b46e780ea9f7f)) (q (w 0x15ac67c4fc1906a 0x208c2f48ca299f3 0x3f0e412882b104e 0xab27dfcfbf0f0d) (w 0xb3605f82cd1bde 0x93e1278e930d7d 0x1ec26f7cfb30c89 0x59a7e2ca471096))))) (q (q (q (q (w 0x15ac52c4fc79ca2 0xce47b281669f93 0x145c4ce4f65866e 0x166c12f8b6f1b66) (w 0x3f1e7e3800c9f97 0x1eba7e6c99b1035 0x3f3e3d887b512fa 0x3f46157851719a5)) (q (w 0x35e2489c34d1225 0xa2c0464d7987d6 0x39160fc8e44811b 0x3cd2200c4db0801) (w 0x5943034f358b8a 0x36c60498db08c0f 0x22a701c1631c05 0x94c5e9408b85c6))) (q (q (w 0x21d632c887497a7 0x347a761c53b1d85 0x17146fe4d1f8caa 0x1c6626587189bfb) (w 0x28fa6e1c1651b85 0x25c1534a3f8892 0x32ae26f8caa854f 0xc4260ac2d51829)) (q (w 0x193c2b844a5894a 0x2d8632c8b608ae3 0x1c6226dc4db1a65 0xebc5cb47198bfe) (w 0x82e165820a972f 0x2b1256cc65715b1 0x15f40e74ac58ca2 0xddc19b8ac6839f)))) (q (q (q (w 0x2c0c67a8b0306e6 0x20dc7e08824958f 0x16d42b587889607 0x1ae635c8b769a67) (w 0x2c5658a802518c5 0x22d416882cb131d 0xd2c60b8d86916b 0x318e0f181d2931f)) (q (w 0x3ec2712c2cb1c49 0x3e746e14fc194b6 0xcf46d98fc102c2 0x35047bc4f9d8b26) (w 0x3f0652d8d418556 0xaac642c5bd1909 0x3f04165834b1b0e 0x3e767ce85971e6a))) (q (q (w 0x34927e9ce2502cd 0x45c3184fd585a2 0x3f527ebc56b1646 0x2d1c63381e91e66) (w 0x2992799c33d19a2 0x25cc30484e7179e 0xaba5e7c4bd1432 0x4340488f9f1f12)) (q (w 0x74c0f48add097a 0x97c6f1830f009a 0x9846954f89867a 0x3f562f284a9094e) (w 0x3eea6acc4af1ab1 0xbfa7dbcd891f6e 0xc5c34486d11c3a 0x3f661658d089f77)))))) (q (q (q (q (q (w 0x301a7edc7250fe1 0x345c5174fdd8652 0x8541ba83171bf2 0x27342ce83d69a2f) (w 0x3f8677f85729fbf 0x365a185c25d0615 0x13aa7f1c93b145e 0x1de273bc4cd1cee)) (q (w 0x52c3de4fe5896a 0x3fa60a587b69fcf 0x13ba7f5c14b148d 0x52c3bc4fed890a) (w 0x122c5ad4fef8eee 0x6a460a4ff189d6 0x3b0c3114c1582c6 0x3b0e16a827b0512))) (q (q (w 0x15fc6338baf1085 0x190a7f9ccd11be2 0x303a7fac4eb12e6 0xdea7fbc4cb0c12) (w 0x1c942a98bd907be 0x17c41bdc56b0372 0x365c295851f0a52 0x217c39b893b10c2)) (q (w 0x193446b8a5512fe 0x2b162078ac49ff3 0x392c44988910e25 0x3f2c5e447138ad6) (w 0xbfc4488c2a9f97 0x22462b589870372 0x30a40af84b70ddd 0x378c49f83749857)))) (q (q (q (w 0x205a7fdce25067a 0x13b27fec7b301da 0x8ac3bd4fff897a 0x347c3aa885aa003) (w 0x252627a89488eab 0x367a5f5c00517d5 0x3f0a6cfc93b1fc6 0x1dea7f1c82b0652)) (q (w 0x12d476250038b3e 0x18c467e86350c62 0x342e685837699fb 0x382802c2cb06e5) (w 0x3e3a6aec4ef1aba 0x35644cd50079b3e 0xd344714d59960a 0x16646e08a7e91c7))) (q (q (w 0x164c27e825f1b7a 0x1cdc7df878ea013 0x1e8a7dfc21510be 0x9d45cc4fe99fd2) (w 0x18c430a8195007e 0x2144283854f0aa2 0x1cec38a872311d2 0x17a42da87370e72)) (q (w 0x1f2c28f856b09ea 0x1f443e987c90f9e 0x2d9c1c147398f9a 0x13bc27584cd097e) (w 0x328c3c4500b93fa 0x1d7c3c5879119f6 0xdc418b878f10be 0x1e1c67d8dd89947))))) (q (q (q (q (w 0x217c3a8878b1bb3 0x3efc651878f0562 0x315e10a8c56a01b 0x40342ce81491df1) (w 0x13b44d085669df3 0x18c4257856909d6 0x1ee24d0c5e91bf2 0x3f9c0d989a10296)) (q (w 0x329c3bb8c57040a 0xdcc18b821509fe 0x193446b885f0ebe 0x1e940a587ba9343) (w 0xcec65389a118ae 0x40342ce8ef906e6 0x16446f3800c9343 0xc0c12e8a3f087a))) (q (q (w 0xab41558f7901c6 0x247c47580ad0286 0x329c2ce84ff0ee6 0x2f1c1bb83710292) (w 0x1646806859d1342 0x1e3c3bb80cb200d 0x2d8c0718143028e 0x1dcc4758ca7046a)) (q (w 0xac4806859d05a2 0x38c7cd40cb8b22 0x329c3b988eb0286 0xb440658cc70292) (w 0x40342ce85910596 0x36cc4ce40cb8ef6 0x4fa2c8c25f09fa 0x1dec0a48ca710ee)))) (q (q (q (w 0xddc0568a5301c6 0x3f2c6fa82ab001a 0x16747ba8cf51bca 0x32e065825f0b22) (w 0xaac15682531aad 0x1c5464948779b92 0x1e1c28f8d1f0e6e 0x1e2c3c887890ad6)) (q (w 0x8545d782a902d2 0x32c6e4822b0f1e 0x266c64b8cfc9343 0x13d46a64b638ad6) (w 0x15ac3c68c578bd2 0x205c210870c9927 0x1ecc2f48ad70ba2 0x1dac64988271016))) (q (q (w 0x1e245b1875f117a 0x84c06180770096 0xc141818d57055a 0xc5c2d28da90476) (w 0xcdc3c7878b0f22 0x37240ab89a106e2 0x26860658d0b0196 0x11c1508c4d00ed)) (q (w 0xce42d28a01061a 0x11cc4798dc70386 0x59c0e18339200e 0x268415882cb05a2) (w 0x2bc3304b638196 0x1aa40a1814500fe 0x52401f81bd00c2 0xdd438085511b8e)))))))) (q (q (q (q (q (q (q (w 0x13d42b581d50386 0x20c45158167189e 0x20fc41b88290f4a 0xb2c1688b631076) (w 0x2954348897f1342 0x32c0fc82f30d32 0x844490899c815f 0x2bc6de825f16de)) (q (w 0x2be065859f09fa 0x328a065c19f0ae5 0x36ec12f81bd9f7e 0x3082330c0af05a6) (w 0xab40cf818d0056 0x167c70282d3017e 0x2be05782d30cc2 0x19866aa819f1b15))) (q (q (w 0x1aa63f78fe30f65 0x402a4d0c4f51065 0xca47624a2b82ae 0x103c27781571ab2) (w 0x33e441787f50b66 0x11cc3af87370bd2 0x217c3a88615200e 0x11bc0568fea96c7)) (q (w 0x2a1c51583851d8a 0x20cc3d387f909ea 0x147c30a8b63107a 0x1d4434c869105a6) (w 0x11cc3b7871710be 0x6f415880af200e 0x1d7c51586a8907b 0x2962354c47310be)))) (q (q (q (w 0x1dd43db856d096e 0x185423a82411456 0x20b43d18b030fe6 0x20f441a88391b9e) (w 0x11cc0b381d50d52 0x295480387510e86 0xb2c15880af10be 0x1e3c0de82d105a6)) (q (w 0xc5c448877e837b 0x224c10a821906e2 0x1e242e5856b1a3e 0x1a6433a828d0f22) (w 0x12de42f875f0e6e 0x11cc7d481990449 0x147c1aa81d51ab2 0x15ac18b86310be6))) (q (q (w 0x3562112c35902ae 0x95c15585e308c2 0xc5c31885e7044a 0x347c10a837706e2) (w 0x1e443c4851f0ad6 0x217c39b875f096e 0x1e1c0de80af09fa 0x103c27742258f16)) (q (w 0x147c7d485b908e6 0xdea12bc85f0e6e 0x1c4c23b847502ba 0x1fbc411879f1ff2) (w 0x1d7c4bf82571056 0x217c52a86b70e6e 0xa34479877b0d32 0xac40de85cb015e))))) (q (q (q (q (w 0xdb410a82d30596 0x2bc3bf415d844a 0x55c194877884af 0x103c27784731ab2) (w 0x3ea4582875f08e6 0x894158825710be 0x12d406442578a3e 0x1ed407b8fc50652)) (q (w 0x32640c814902ae 0x10bc3ad823b0bc5 0x13ac1a684d90f6a 0x2064064837513fa) (w 0x11cc30a85e71966 0x1a4434286750ea2 0x59c34c885f1f52 0x13f412b87f10f42))) (q (q (w 0xb2c15881bd015e 0x57411282d105a6 0x1e2c3c387910a3e 0x305c33040c98f1e) (w 0x280c4f4835482bb 0x8962cf81bd86e6 0x1a643488ca71f71 0x1dec112814904af)) (q (w 0x324057859f0b3a 0x217c3a88dd8844b 0xdee3c582250562 0x18542dc8e8b0b65) (w 0x38c4d544b78a3e 0x386c0a180ad086a 0x1a643488ca7123e 0x12da2f1c77f0292)))) (q (q (q (w 0x1cdc3a884ef081e 0x3ea442f847308ee 0x1a1615887ef0f2e 0xe6c53a842f0705) (w 0x13bc4fe840f096e 0x217c3a88fa908e6 0x17cc60c8c2a896f 0x218429585290be2)) (q (w 0x1aa642f875f1276 0x17cc60c821d0ae1 0x103c25786331852 0x11dc23a84ef09d6) (w 0xca40ea86a908e6 0x12dc3d981670f3e 0x38c442f89230ebe 0x344c71784ee88eb))) (q (q (w 0x11d4342447788fa 0xb4c16582b10bc6 0x1dec112859d05a2 0x2bc064837b0b3e) (w 0x3afa112c7910f16 0x8a41b8437b82c6 0x23c43304475869a 0xdcc1bb834d0692)) (q (w 0x2be057822502ae 0x55c6cf84732015 0x1e2c05782b1044a 0x13bc6e284ec815f) (w 0x38c449185b9081e 0x1e1c1bb82150a3e 0x2fc59782ac8ae3 0x55c2b8878a8bc7)))))) (q (q (q (q (q (w 0x38c449184b68ae3 0xac43bd859d0f0e 0x15c43c581570b3e 0x1e4406480af044a) (w 0x3f5c3bc40af8f1e 0x50c3c6878919f6 0x1a6442f86910ebe 0x16840a480c9994e)) (q (w 0x2bc2cd877b0f22 0x89605785a30f16 0x329c25bcf530efd 0x1a161688efe8ae3) (w 0x36cc06180c11f8d 0x97c2d18f8b1b82 0x10d425346a98b36 0x206425a84b08e27))) (q (q (w 0x39c70889270476 0x386c34486d10652 0x1ed42b58fce8eb7 0x386c344897f0eb6) (w 0x20f607382fc8eb7 0x1b443bc88918652 0x2b411d8f7d0d12 0x1d6c21a85191ef6)) (q (w 0x166c2d08ca70efe 0x894354877b0292 0x14663c8878b015e 0xa842ee851508e1) (w 0x224e21a8f7f1f02 0x166c2d08ca70eb6 0x1dec28c81490efe 0x1e2c05782250d52)))) (q (q (q (w 0x89605785a30f22 0xe3c23189fd1561 0x60c0d48bb10a36 0xdcc1bb81eb0ae6) (w 0x2bc2cd85010b42 0x8940578fe1044a 0x3267f780c88a33 0x27f42778895083d)) (q (w 0x3e3c7c98473015a 0x26ac06487909357 0x1dec16982b11fde 0x8942cd85a10a32) (w 0x1d6c3bf40c9815e 0x386a28ccca70f16 0x1dfc7ab83751f76 0x3fbc28c475b842a))) (q (q (w 0x166c44945198f22 0xb4c2d085191127 0x166c354877b037a 0x168c11280af0192) (w 0x2cd400640c9815e 0x4140808e77087a 0x7b40f1830b1ee6 0xb441658b13046a)) (q (w 0xcec0ab837306ea 0x6f606480af0d52 0x2212112c1570191 0x329c3bf878911be) (w 0xc2c68b878c8617 0xac42d087910ef6 0x2bc0de82251fc2 0x59a185c0af0b36))))) (q (q (q (q (w 0x2a9a28ccaff200a 0x146c23184651416 0x248c17e8fda8d53 0x51c344868d0da2) (w 0x13b4099840f01c6 0x26f405484d100ae 0x14542ed846708f2 0x1e2c056823b0d52)) (q (w 0x16840068ca70f22 0xb3415682610186 0x8540c18a8b0352 0x15cc18b834d0692) (w 0x1dec2cd837306ee 0xb3664883828267 0xa840548ce9137a 0x223c2ee8cd30872))) (q (q (w 0x241c24d88188693 0x12bc207868910e6 0x38c09d84ef028e 0x3dcc054842108c2) (w 0x2b415080c10bc2 0x176c7e8413b9cee 0xd2428a813b08e2 0x8d40f68e77111e)) (q (w 0xb4c165859b06ce 0xb442d08893194e 0xd2659c83828277 0x1dfc57f813b06e9) (w 0x1dec057813305a2 0x15ac07b86d28277 0xdd43c48785062e 0x4ec10a877f0f06)))) (q (q (q (w 0x166c09985a11126 0x1e2c3c8877b015e 0x3240de82250616 0x2be3c780af0b46) (w 0x3261698481089d 0x2b41558b6d1ef1 0x29543a18ca7123e 0x4ee2cb80ae8267)) (q (w 0x4ec3c685e90265 0x1742099c77b0292 0x11cc23584211622 0x38c3c685e9145e) (w 0x329c48f8143015a 0x4cc15883690b2e 0x1d0c3b988eb0292 0x1e44057877b14aa))) (q (q (w 0x1e22099c0af158e 0x17a42e7813b89ea 0x1fd20deca550e86 0x1e1c0de87b91122) (w 0x19d44ad8a7f0476 0x165c7be41bd8d32 0x8940568f96844b 0x1dcc4758a2f08e6)) (q (w 0x3d24417430b8ef6 0xc2c227c7b90fea 0x1a6433a81bd0562 0x1e440a481570ef6) (w 0x11c609980af0b26 0x1462354c2cb188d 0xac418546d39226 0x1dec2278fef037a))))))) (q (q (q (q (q (q (w 0x164c34c86750192 0x1e440998471015e 0x244c45785188267 0x1e3c2388133015e) (w 0x329a099c0af0b2a 0x1dfc70d81bd8b2e 0x2bc0a4877311d6 0x10d459d8fd48617)) (q (w 0x164c27e830b089f 0x4cc05790090ef6 0x249c3bc430b82ae 0x3e1c3bf8e1b027a) (w 0x23ac33a87910f12 0x3247f787730d32 0x13f4185844f0ef6 0x4cc05790090b26))) (q (q (w 0x2bc18588af0da6 0x2bc2cc80af0b2a 0x4ce168837a815f 0xc2e19e8db31f5d) (w 0x2b43bd81491db1 0x1674303836d1f62 0x296a238c0af0616 0x11c469285199b0e)) (q (w 0x2bc19e830b0c0e 0xdcc1688ff288e3 0xcf423883751fb2 0x3e7c0e94471815e) (w 0x1342ce84fd0da7 0x97c6f18f03061e 0x11c6057833d08e2 0x370c0b382cb1f31)))) (q (q (q (w 0x1b4a3fac33d1306 0x378c27e830f009a 0x11c43fa859304be 0x2482238c0af067a) (w 0x1b4e19e8df1041a 0x371c1508de91349 0x33447998c671086 0x1b4c6928d8705a2)) (q (w 0x11c42cf833d0b4a 0x2a2c0b346d3815e 0x13f459582110386 0x1b4c2cf825f1bc6) (w 0x2bc19e84710b32 0x5761b6815c88e3 0x19841b38ff71fe9 0x11c4057815d1c4a))) (q (q (w 0x119c20584e68da7 0x25cc304844d0996 0x13845eb88d08817 0x169c2058a190c86) (w 0x102e36980af1b0e 0x1e240dc8f57180d 0xc5c1a887f58efe 0x11c43bd80af0816)) (q (w 0x102e05786d31b32 0x181c0ae851906e1 0x57605784710816 0x5747128a5b06e5) (w 0x576057840b0c0e 0x181c0a486951f81 0x11c43bd840b0b3a 0x1466057815d0696))))) (q (q (q (q (w 0x146452d866106ed 0x102c303815d0696 0x34a20aec471015e 0x347c2338569071a) (w 0x1e1c433892308e6 0x169c326878b0f1e 0xdc410a8c0f0bce 0x12f47ea440b815e)) (q (w 0x181e5708a7e8a33 0x303c30385d90815 0x102e057815d06e2 0x2342303c23b1531) (w 0x177c32182a11352 0x38c62a8e188d2b 0xa842ec83011352 0x9c412746d38476))) (q (q (w 0x3f1460383010102 0x1b4c6358e191c36 0x214479e8f3b0372 0x1a643b788eb0cea) (w 0x13f42e5828d0ee6 0x1462369c5e70562 0x1b4c34a4519886a 0x13f42d3840b02ae)) (q (w 0x2bc0ae84710ef6 0x5247af440b8292 0x1a563bd840b0b3a 0x15c425e8fa50a31) (w 0x167434a82d102ae 0x574238877b0816 0x1dea205c149015e 0x158c28c46958fea)))) (q (q (q (w 0x3d4a2b1c435097a 0x158e3bf8563194e 0xd4434a86d38b3a 0x1dec0a4840b062e) (w 0x102e057815d08e2 0x1f0c23e88d109d9 0x13f42d38b27119a 0x1a56057840b02ba)) (q (w 0x1a541b983510da5 0x1dec057840b02ba 0xd442f18fef08e2 0x38941b983771406) (w 0x1dea369c0af0816 0x134c6f745638ac6 0x1fd47f785628feb 0xb4c34a859d06ea))) (q (q (w 0x57420586d305a2 0xb4445980af08e2 0xe220aec0af0da6 0x15a43aa440b9636) (w 0xdda2b1c5e70c8a 0x34fc0b346958456 0x142a369c8e51c4a 0x10841c285d3138e)) (q (w 0x3f123aac46b08de 0x1fd648d81691d82 0x19241c284e11649 0x85468f85690fea) (w 0xd2c6c28a191ab6 0xac42f38d5102ce 0x219c47587171246 0x1dcc3b7864d1f52)))))) (q (q (q (q (q (w 0x4cc0ab81490efe 0x5743c380af0b3e 0x231a3fac78f08e2 0x343c11d83171c32) (w 0xac42f38d510bbe 0x1e3c3bf8fa910ce 0x11c43fa85190f0e 0x2bc0ae859f09fa)) (q (w 0x11c43bf47f582ae 0x246c04d887e90e7 0x11bc51f8385087a 0x21fe7e280ad08d6) (w 0x29942d9856912f1 0x21fc25e84e7081e 0x23ac38b89230b4a 0x21cc3b9876f0c9a))) (q (q (w 0x11cc0ab81490a3e 0x21ce057815d0fea 0x1d0c38b80ad0ea9 0x39c52a876f15d6) (w 0x20c43fb87bb09ea 0x11c43c388731076 0x55c0a4815d0b3e 0x343a3aac7f508e6)) (q (w 0xda436d8213113a 0x5a415682af06da 0x11ac23783851236 0x3f1470d80ad00c2) (w 0x1dcc3b788eb0e2e 0x167c23981490efe 0x14643c3878f015e 0x11c40ab87f50eaa)))) (q (q (q (w 0x2bc0ae859f09fa 0x1e2c057815d0da6 0x524112877a82bb 0x1dcc05688eb02ae) (w 0x52425b42259f3a 0x14642cb8ca702ae 0x164c27e8157044a 0x11c43bd815d015e)) (q (w 0x16640ae80af116a 0xb447fd415d82ba 0xcf41ba83731be2 0x3e2418542259c4a) (w 0x55c057815d0b36 0x95e12b877a88e3 0x55c0a4815d0b42 0x13c56f447188e2))) (q (q (w 0x146425484a70a2a 0x95a25bc435097a 0xd447fa42579fde 0x32412b46d389a6) (w 0x89471285a10da6 0x2bc0ae859b08e2 0x1d6c70c889884af 0x3fbc3c48ca70372)) (q (w 0x1dec3bf80c9096e 0x16842cd8471044a 0x326057825702ba 0x13b41ba85c70c89) (w 0x324112c4d306a2 0x2bc0ae859b08e2 0x5742ca815d0b46 0x57612e8df48193))))) (q (q (q (q (w 0xfc13881931731 0x18c42e785070aa2 0x1f2c2b584f5124a 0x1c8c38a851f0e72) (w 0x1d4c47487510ed6 0x1f3c2f487c910b6 0x23ea01fc7cd0fa2 0x84452242578182)) (q (w 0x27cc6de899d16de 0x2672238c25f1286 0x97c52984fd17a6 0x97c4ee89fa896f) (w 0xabc04d8b7a8da7 0x1d4e43787868e73 0x3c223aac9dd1739 0x2dba3adc311068a))) (q (q (w 0x11c0b3817f19ba 0x378c18a8341068a 0x3c223e4c25f0392 0x1dda3adc75b038a) (w 0xc5c4a747cb858e 0x1f3e18a830f0366 0xe623fac42f0bc1 0x368c3fd4873912a)) (q (w 0x179243fc8010ffa 0x363221dc2610876 0x223e21e837f0892 0x224e6558f6715d5) (w 0x1fa23aac25d0ea9 0x2b477948b59de6 0x223e44789a691bf 0x23ee1308a3d0bc9)))) (q (q (q (w 0x1d5a489cc1f1261 0x9fc61e4925947a 0xea41d680dc9263 0x12de25b800c8753) (w 0x1d5a444c1d71111 0x2642f2494f8b32 0x304715495b812e 0xd8456d82fc934b)) (q (w 0x2df2372c6e50daa 0x275c62e49ab88fe 0xd8c36f86e311d2 0x87c32583310ad6) (w 0x2a0469449c789ea 0x275e69783831756 0xaba4eec00916f5 0xe444eb89dd060a))) (q (q (w 0x11bc251842d0056 0x30c23f846b1bba 0x1c3c53c49d79356 0x333421e8a7b089a) (w 0xac1c8811313f6 0x30c23f846b08de 0x1c3e00489ab13ae 0x32ba4d5c2d51f6d)) (q (w 0x10b41c883831752 0x30c23f846b08de 0xe544f3470f8e1e 0x1c3c061847f08de) (w 0x158e2b186428e1f 0x3792112c1570449 0x4846be49d79b7a 0x24bc5dd864510da)))))))))) (q (q (q (q (q (q (w 0x11f44de89af0c1a 0x32cc4df8a2908f2 0x1c21a8ddd18da 0x10324d7c0c30e1e) (w 0x26f420a83c5191e 0x11bc27e89af0012 0x27762d280c3072a 0x29b4237842d1699)) (q (w 0x137c4054a2b937a 0x296e26f8782948b 0xc2c0ad49dd93ba 0xc146f4430b8b4a) (w 0x41418585a719de 0xfb424084ed0956 0x25e45dd8a8107e2 0x1c3c25e8a2b0702))) (q (q (w 0x277427e89af0186 0x1e3467d80ea8617 0x2ac64b587510ed6 0x2ac441789531065) (w 0x2ac64b587510ed6 0x192c6e789c51605 0x192c01f87d2938b 0x209c4e5882a807f)) (q (w 0x1e3c32589c51562 0x363c15782b10476 0x10541e2840d136a 0x13f44d7870f137a) (w 0x11cc4df84210616 0x1f4e061839508de 0x20344088cf701d5 0x25ac3a8876b09be)))) (q (q (q (w 0xab411d82b1138a 0x11cc2d3818519de 0x2914387891d0186 0x26d626f880e92d7) (w 0x4147f7808f01b1 0x52427483e91782 0x23e25d838106fa 0x8541b6873d0f01)) (q (w 0x12ac20783090426 0x169c4fe89c109ce 0xac44da851f011e 0x9400f82af055a) (w 0x12ec4b5846f0056 0x24745228a2b0702 0x192c4ee830b0fa6 0x13f44d780c30e1e))) (q (q (w 0xc2e015846e811f 0x1e243bf83fd0f05 0xff65228ca70f1a 0xff2274c4df0f35) (w 0x2dec0b4808f0b2e 0x30c00484fd135e 0xff60478597050e 0xdb41688bb70a89)) (q (w 0x321c71f473d86fa 0x1cf60618db30e7a 0x20543d7833118ad 0x41426f880d1022) (w 0x17242b483ed0956 0x94c17881ad034a 0x192c15782ad0476 0x1e0425d8bed0836))))) (q (q (q (q (w 0x41409c41ad923a 0x17240ad81eb03da 0x379c12985870152 0xe0406180090556) (w 0xbc40e98cd683db 0x60467181ed1392 0x1c1fe873d035a 0x291427e89af0e1e)) (q (w 0x2d6c69784810836 0x30c51583810976 0x23c2cc808f0b2e 0x16542a382ac811f) (w 0xe5c21a85010a36 0x23c0c48b3516fa 0x2a74515408f8186 0xd3467441ad886a))) (q (q (w 0x55c35481670152 0x25c410341ed8702 0x7b43c08e45058e 0x147c65384e908e6) (w 0x5a40c08c2108de 0x29144da891d050e 0x35f42ce8b7b1f2a 0x192c5158cb1153a)) (q (w 0x23c0d6870f0012 0x16044e641ed8186 0xb44184816707fb 0x151e15682af0596) (w 0xaac6f3830907f9 0x71c1fe45818186 0x60466f858087fb 0xf241fe8cb10a8e)))) (q (q (q (w 0x151e04780c3035a 0x15a45408473112d 0xab418482b1139a 0x80a2c3c64b055e) (w 0x11cc0d9861910b2 0x59c23782b119ae 0x5a40c0802b0b02 0x151c3c0821f0b0e)) (q (w 0x2474143851f07fa 0xf242ce8a45136a 0x192c0f68a2b1962 0x30c04781ad0e1e) (w 0x23c2c9808f0b3e 0x1e12047c08f0b36 0x23e04781ad89ba 0x2463a843d137d))) (q (q (w 0xff60048b1483db 0x13761be857d156d 0x322a3cd7f0f55 0x72418a4581811e) (w 0x1aa66b283828b0f 0x12f425d84b9154e 0x23c15088ff094e 0x1c3e21a85e50876)) (q (w 0x268c00684bb0f89 0x10d421d808f0e1e 0x12f43148aa68e1f 0x28942548a17137a) (w 0x113a39ec43517c2 0x146425d84b90d52 0x1cf40278103094e 0x1c3c4d382a1001a)))))) (q (q (q (q (w 0x23c21d85e51452 0x137c40a444f886a 0x151c48b89328a33 0x11dc15887810292) (w 0x29f22a3cd651a7a 0x17842f385470b3e 0x12bc33681031bbe 0xe0c1c685191c5a)) (q (w 0x129c25e88d50972 0x23c5f1800d07a6 0x113c27e8a9d137a 0x329c09f4547886a) (w 0xe3407184770292 0x10d425384bd0cda 0x2a1c38d86912006 0x175c1508627123a))) (q (q (w 0x2b41c284f30a8e 0x2914716866d0206 0x12e41c1838d136a 0x2f8c00683d3094e) (w 0x26f423588d5011e 0x10d422784fd153a 0x39046888a9e8a8f 0x6b2313c1571a7a)) (q (w 0x17fc3fa45478a8e 0x1c3e2fd8a788d53 0x10543e1842f1345 0x98421c85e48e7b) (w 0x1f4e77d877e84c3 0x1d5a3fac25d1689 0x33c44d148598b4a 0x118473948979352)))) (q (w 0x29da47fc4a7085a 0x31ec30983850842 0x1c543b58851150e 0x13d4325875f0eca) (w 0x102425347658a3e 0x245e720815a8813 0x44bc3c5112d 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(31,343045836833112709596349580845558423568430),(42,66497856833785376934101131),(44,581900130816645208529855160458),(46,66498447197157976790245524),(56,2877899250978160459782),(58,95668988403846),(60,13825851535),(61,1139544310682984601),(69,118760209195161),(70,134700644655253),(71,12282028127),(78,703177750965524787600633831443),(80,10183021592041931055122),(87,9298276011972355948638),(91,1992356458997280227334),(100,1116998822741934174),(101,72542670448849852262834336),(107,55314591967526261657600136),(117,13651113095330943262770),(124,1824007880823758854),(125,7084400972808057208860),(126,27202970889757340920266758),(135,119859250954395),(136,105558351282222),(137,119859250946183),(153,8929093428670369226921),(154,14832853209),(157,128650578813027),(174,102816686727315),(175,222104838832168),(182,31131758528153741401669642),(188,14462490573459618586630),(199,55012618834602977764950150),(203,891425031574052344718489616454),(214,1785951),(216,5050775606442694630595751628365863),(222,16173621263),(223,32038231518424478720802822),(231,626468692609219500911581560987),(243,66800715464475091397607563),(246,1089990970483851399),(248,66498447071048940483936394),(250,58337496888945382551404692),(261,7121285486199667286183),(274,139103925969053),(275,4132304886632685076520),(281,864792845160399020),(283,131954281685166),(284,8634112159971199967296),(295,34456378341592113434738703),(299,120411020255379),(304,133605830877331),(315,297140974715081595626671513649),(318,131953072807985),(323,113261375381550),(337,70126220951342822276407470),(339,69520023853914703256576147),(356,36269877760486248263516184),(358,1040450275407134870),(366,106115490029721),(368,1121529912375025817),(372,1121523315305160857),(373,75264635255000071962632344),(374,9150449853405433594033),(389,118758464209031),(401,316950432457173936011221524522),(403,2029376059480614297610),(409,14905532195049333653533),(410,37478951172067865624117276),(420,1040450275407184076),(445,8929061902373466005673),(453,3763460089243790032902),(457,127008090218646),(468,7416487435122425118868),(475,128104380047494),(478,27506161805062804009533446),(480,1292566082363932698),(487,1058466873409683663),(496,1630361895557636173),(510,1089990966658588807),(512,12322906976431257542726),(516,8117553799511947223247),(517,2878016373705731555334),(533,309519467638708356563268091910),(541,1094498968963309715),(547,1666466566462398514),(551,8966153571996649578591),(557,9298239962829606625341),(558,1121529362753642697),(568,9298276039460415529135),(570,869295894897729693),(571,1135040710250332316),(577,115460466196614),(578,14564294809),(586,111829881506892948152139803),(590,232760536037143348928926007322),(594,8154375214670621786268),(600,69290938346567771454956415572857290778),(603,5111781311830436381587432015020166),(608,139103053766856),(611,121510733349021),(621,12765628834750780792858),(622,139104597401805),(628,113259898986520),(635,61479310120983581885907971940762877992),(652,138552290541663),(663,36271648864101102483046444),(664,297139463225581012236298698758),(665,1121528813870317752),(674,74962293209714411527602344),(675,1094506666282901599),(685,76473708734147778764562586),(688,130305953980587),(689,626464157735001993102588837936),(696,539804123671027380595391324192),(697,8855306451275415355552),(698,33853944816841031007174696),(699,37480722275684918531293224),(704,100615112966239),(707,842270998598467723),(711,1135037413930541228),(712,5111781311830584149200305441398958),(738,139104932995265),(739,130307833077937),(753,6789226076824849973401),(762,222109000056931),(763,921139219441970303187357696050),(771,11585361481452877209647),(773,9298262511619103187123),(783,13355929156955920621615),(787,343046002946022600773293198967801422168225),(806,28455207006),(813,213856219643910),(814,316950433269073898775002185776),(815,136343804387383),(816,599232499111769452597506089134),(817,213308745809960),(818,34456525915544702910005266),(819,222652312666118),(820,224851335921670),(821,224853617901608),(822,133605361270938),(823,20106865613482366968483541731550371862),(824,7084382990303103352984),(825,27504833495353965196582926),(826,3547451),(827,21270183513565901537836806884918157372),(828,1089990971155439762),(830,9335169524304802873450),(831,28411490944058791521599502),(833,3416349),(834,8929264569304701395113),(835,3383583),(839,8117553794560386285702),(840,3547423),(841,216057524879400),(842,869295894897696928),(843,220455571390504),(844,28992077918),(845,3187043),(846,1139547611231617208),(847,3186983),(848,1103480874954039442),(850,1121522765146996936),(851,3186987),(852,139104530112690),(854,6146033153283070633386800190849038),(857,28411527860064937077555214),(859,3547439),(860,75262753556496865457176744),(861,3186995),(864,9187577558973267247304),(865,284758853980834193189330411567),(866,1121515066820534441),(867,1914089222441615402),(868,1292563883072208918),(869,3547447),(870,1035930179346415643),(871,3383611),(872,3416379),(873,73450729886136376067539078),(875,14020088512500852293692),(876,282275719203508000156018958354),(877,136355885244595),(882,8681324441756734285428465414176794),(883,3547457),(884,3187015),(885,3099395317538511470598),(886,218258695880776),(887,222656742391880),(888,224306009833544),(889,3318099),(892,3481935),(893,3514703),(894,11806479192865622130736),(896,13356005721448725102666),(897,2842911),(899,3514715),(901,118761216123083),(902,986403780672577675),(903,9187573055373639852232),(905,133605428519114),(906,3383655),(907,3449191),(908,9335147007963584700620),(913,3383659),(914,13577366650333239574576),(916,32342381650910975959195695),(917,2974031),(922,12802463769505168965646),(924,8929174493463661822102),(926,133604690223254),(927,32342381650910976496230442),(928,3121523),(929,3416435),(930,287236849716500806075570118703),(935,1292566082363998234),(937,69517957539321730818506800),(938,69520134534379144305860742),(939,599232499111764944048062873734),(941,9334894775043940892811),(942,837771247530205330),(944,38690238422652149052440636),(945,7627097171416228316220263823319101),(946,943346884221665713193019564127),(948,4722789856972772868128),(949,3383667),(950,25569525854),(951,28186771550),(952,96718788228419618752167965),(953,28723642462),(954,36573880323514957748928556),(970,1116992773347090489),(993,14228791503),(994,990912328639307915),(996,9335146978823103701131),(997,83571004416057),(999,3793251349085214679062460162637838),(1001,102265050898493),(1018,626468388938756412872705859722),(1054,1414163272303001629),(1056,105564794134577),(1057,1139516821147631786),(1058,84122774159498),(1059,2629919),(1060,8486340029205837258813),(1061,1288079525166710806),(1062,316941062212147251711582584846),(1063,102816283074587),(1064,3449209),(1065,36574286084320138514333728),(1066,2596448045819016524292165764038670),(1067,3383599),(1068,599232499886541710890548478086),(1069,13872496542763753201752),(1070,83022926962826),(1071,27717009502),(1072,4722911482202540408888),(1073,3481959),(1074,38689869460746878073749542),(1075,4464634545523806421080),(1076,2629935),(1077,100617260548153),(1078,9335038908926667669664),(1079,38690090848697360352673840),(1080,11142297321521979711530),(1081,8486443639491567730822),(1082,11806425149669892284448),(1083,7121285486749557317782),(1084,19646963250823611354791942),(1085,8855139778499468304443),(1086,101167352135703),(1087,7018293144695921616952871096942618),(1088,112163474841735),(1089,1288079525166710798),(1090,11142315338119512449038),(1091,1094477525801844870),(1092,282266651374322594358569009170),(1093,11437526296992653131814),(1094,8633923006042299809964),(1095,73148498570856949995421830),(1096,1414199006430904349),(1097,510078449015331515061804204054),(1098,14027399318),(1099,986402131471941779),(1100,28411527860067136100843534),(1101,837771247731761298),(1102,139104596893867),(1103,37781330205425513064038426),(1104,120409476538522),(1105,136904768422041),(1106,316941062212165266110092066830),(1107,626472924366146531820909822121),(1108,106115288629401),(1109,1121530463808848073),(1110,13688060632172052840508),(1111,1085473625350676640),(1112,132505648308384),(1113,139101174472872),(1114,475425194858987977084579872790),(1115,3449143),(1116,3121473),(1117,102814874558598),(1118,3383643),(1119,1842040971433844776),(1120,2580767),(1121,3121499),(1122,76169447916704787734986908),(1123,4722789854223926706202),(1124,3099395317540793450536),(1125,121510733422799),(1126,139102718124192),(1127,139102113759385),(1128,16980353224),(1129,1139531664957218976),(1130,133605361385670),(1131,3481903),(1132,316932297315487604913977212942),(1133,1396217593001721878),(1134,1292563883072307222),(1135,5571493222695741906976),(1136,38689426680315922522431502),(1137,869290946961080477),(1138,1139516820342284448),(1139,1139531116342493384),(1140,3416445),(1141,3514655),(1142,136905573728409),(1143,9187573042176412975271),(1144,869293696008708268),(1145,106114953126063),(1146,869297544769192109),(1147,1139516821147631770),(1148,842269349062525062),(1149,8966153571994233585811),(1150,18136064257745605194104854),(1151,990912328437940375),(1152,1139547611231699122),(1153,94018647244934),(1154,316932297315451575566598406158),(1155,3416411),(1156,36572035410388215885144078),(1157,136352327803005),(1158,1139547611097399480),(1159,1139547611231748312),(1160,136352327802993),(1161,6936818045462168944774),(1162,1139543209829310624),(1163,75262384581073647764209816),(1164,9298212941231439749181),(1165,13208413754460270542886),(1166,136353267253343),(1167,576512431497592846),(1168,869297544702107818),(1169,3481969),(1170,599232500034115663481835536518),(1171,94905289007684416478355482),(1172,1116994424628682904),(1173,8929070911221921120426),(1174,3449203),(1175,8634062630277010899082),(1176,139102986346675),(1178,8486484158686758821927),(1179,1670866251771330582),(1180,9298010295746184970396),(1181,4722911475605470642232),(1182,102816753819802),(1183,98967926169768),(1184,8633918497494601515146),(1185,1859759),(1186,1918659564040838266886),(1187,32340684347767820887670790),(1188,299616552599090953313529299026),(1189,11142315338119445266446),(1190,9150639008432972570679),(1191,599235825281095878511418294406),(1192,828762946816860199),(1193,13651153631026661179442),(1194,2973999),(1195,103916399558813),(1196,1116976274834137143),(1197,133605830647955),(1198,9150639005139001606187),(1199,1089975025887764626),(1200,85222285721734),(1201,13208332681418425950255),(1202,34230785256878919311625955396861419546),(1203,31133455732197912253612054),(1204,96718788480624496352821280),(1206,139104597278781),(1207,1035925232752582790),(1209,1117027414004408500),(1210,990912328639144083),(1211,3481963),(1212,9335169527061367455956),(1213,11585073225236054728730),(1214,109411771653779054783848495),(1215,3416427),(1216,851282596369686674),(1217,1085473625686335657),(1218,1103514961828012178),(1219,38689574254271261716135983),(1220,11437765008663691845682),(1221,102815948431406),(1222,9298086821201158496334),(1223,9335133471322756522158),(1224,120411020452000),(1225,132505916866767),(1226,1139544860908855483),(1227,131945757810735),(1228,136355885326525),(1229,14020088508102268911676),(1230,9298276039463032750258),(1231,1116998270905163831),(1232,9298212923639857995875),(1234,1094495118256455827),(1235,1035943376841785478),(1236,13893181590),(1237,41875732786451682312127530411792720046),(1238,972894081637777558),(1240,7084252354570109820987),(1241,121510129402006),(1242,131955220676703),(1243,118761349931155),(1244,9335151511563212128460),(1245,14564360396),(1246,1777868),(1247,115462613680263),(1249,16711885004),(1251,2776736801953602463004151181454071649683111965),(1252,1116998273120706712),(1254,1090000867967975594),(1255,121510196502728),(1256,9298280542513307254996),(1257,14832853192),(1258,2535588437305695620888026249879581),(1259,76171477315281164759916679),(1260,136903694032953),(1261,1914056233065988110),(1263,8486326530506415587462),(1264,121510196551887),(1265,118761350373583),(1266,118761350357152),(1267,14631419999),(1268,1080970025589129376),(1269,17833685210871661313736710),(1270,1135043461982617789),(1271,95662746640433),(1272,58337054090517623562469515),(1273,134156727500975),(1274,74960522106096258303393944),(1275,16174973137),(1276,69955552220664109067963232467118645286),(1277,1094477526070509718),(1278,14497194144),(1279,1094477526070542490),(1280,869297544030929050),(1281,106115221528736),(1282,14765596832),(1283,139104060383445),(1284,1974350),(1285,1080982672120594589),(1286,1121530462131003561),(1287,103916265373863),(1288,133605361385622),(1289,1099011913835569335),(1290,133605831188693),(1292,139104597270716),(1293,136905573867689),(1294,136905573990569),(1295,14094508182),(1296,100615448576138),(1297,12282159242),(1298,120410617782426),(1299,851278746333962378),(1300,1094498968359362743),(1302,12765628834750780792861),(1303,4612231017210527285304),(1304,4722848418613416312911),(1305,16711827606),(1306,8634067138824709456076),(1307,28411823044005510519111694),(1308,130304812941480),(1309,11806479192865420607517),(1310,1035943925054292115),(1311,131955691249870),(1312,1080984871345234126),(1313,869298094524833945),(1314,126457662455903),(1315,10551960980964577091606),(1316,109963579039878),(1317,111225898316026438285271081),(1318,1099011914909311159),(1319,133604756594739),(1320,136902151184556),(1321,8966176068551893532811),(1322,27918336094),(1323,69521204567150204940370054),(1324,4722929496601989464156),(1325,1687647),(1326,824257699399393415),(1327,15200693646216236204092),(1328,139102114029721),(1329,9187577559523492823249),(1330,131955691233486),(1331,4722789853673566847002),(1332,4722789852024635015190),(1333,38690238400127003955519517),(1334,14497235079),(1335,65893393987040003142942866),(1336,1049444827861950624),(1337,15975398314778928013338),(1338,1035946675645563080),(1340,1121530463741853896),(1341,16711909584),(1342,623996742240588306150480822446),(1343,8486331036855090659496),(1344,15906570445),(1345,130306625142984),(1346,136901614297260),(1347,13208413754460270772294),(1348,824256049930616982),(1349,869295345343209638),(1350,101716839465128),(1351,1121529913046130869),(1352,9335174031210683580598),(1353,9187573055923462799573),(1354,9187564034979104710865),(1355,1139547611231781084),(1356,11585037213481465954351),(1357,76473745663680668939780273),(1358,129207314825421),(1359,1080992019110232231),(1360,14020628948305098539068),(1361,1558296054712582203),(1362,896342341883292443312474710090),(1363,9298276039463033012434),(1364,1035945026378121416),(1365,37783396502000237560561704),(1366,1085473625149415592),(1367,106114683740217),(1369,12765845008632473411666),(1370,13577744960948678754352),(1372,127008090243279),(1373,96718234826095207838384153),(1374,9187573052623585460403),(1375,1121530462130938039),(1376,1053958323832209555),(1377,21542994014),(1378,7711302034893602275376),(1379,1085473625619226784),(1380,1562800749891764238),(1381,34456525915544701768908806),(1382,132504104632497),(1383,14905478154052828536876),(1384,133605831123122),(1385,1139543212782157992),(1386,23287824478),(1387,12765709907790410670109),(1388,4464535439940503601184),(1390,1139540462862344379),(1393,120960976576539),(1394,990912328639324365),(1395,136905506906317),(1396,127007687098503),(1397,576512431497625622),(1398,106113609998385),(1399,4969712802281476021418593589100570),(1400,4722929496601049923644),(1401,4722789856972772933664),(1402,492728548786953075409384194062),(1403,10589007594799740944416),(1404,101167351095319),(1405,1666466560019808338),(1406,12802616916633994494044),(1407,106115557032093),(1408,1666430276203339874),(1409,7505115550093248009750285254524978),(1410,4612194984016132948048),(1411,41377110008942423982986738212496064716),(1412,76473745650166570851860680),(1413,9335174027361318961352),(1414,104580053065696893465223194),(1415,1558314196654506013),(1419,76473708765677925569274061),(1420,12323321336185217474634),(1422,139103053611165),(1423,37480832969660159670714408),(1424,9335169527061367455961),(1425,114852565094406983399596124),(1426,1089990971088339142),(1427,139104530219221),(1428,118760544854169),(1430,981870491076804751),(1432,1378133375638200343),(1433,118760544723082),(1434,127007687368839),(1435,1099011915244781735),(1437,9298276039463033086162),(1438,134702188298408),(1439,869298093719527577),(1440,65289816507440175504367752),(1441,30829305680793252013359110),(1443,1139516821147566234),(1444,127008089751687),(1445,8929066404872709161106),(1447,1396214294534086678),(1448,15200693613226860347424),(1449,846779546028187787),(1450,1058449279075721355),(1451,84122774093958),(1452,10268893322),(1453,132505916833952),(1454,4612109392530448449568),(1455,70729097265498520244568235),(1456,7708107968796173888456230609363004),(1458,16175038624),(1459,133055538405577),(1460,1089998118048170185),(1461,136905372696736),(1463,1094477526137757862),(1464,32038452888361113923944458),(1465,32038452901873012317683722),(1466,118760745910407),(1467,1121502422705299632),(1468,1139544862318362829),(1471,9298280542513307295960),(1472,9298280542513911234761),(1473,41875732786451682312077987517155360936),(1474,136901614207129),(1475,1121523865061171353),(1476,96718788498638895130804256),(1477,11806479192865622065184),(1478,284744042610167870445854998534),(1479,1139547610493149365),(1480,1139539913106481325),(1481,1139547609687875765),(1482,626471715514145429128184512692),(1483,1135044011537080521),(1485,4722888963654916227154),(1487,1135041812513849533),(1488,10403111055),(1489,1121523865061089449),(1490,1121523315305275561),(1491,1139547611231748280),(1493,623997044361407791259610415304),(1494,842273747645841542),(1495,842273747646120104),(1496,8523238036351483216022),(1497,9335174031209408135340),(1498,139104597278893),(1500,10551960978765352484889),(1501,130306826453197),(1502,14094483479),(1503,869295894427836569),(1505,1094478076094898330),(1506,1139544862318100653),(1507,869297544769175725),(1508,73450729886136926427553966),(1509,9335174029561080512725),(1510,1139544861915488429),(1511,626472622208523650901095186612),(1512,1121530462131069129),(1514,9335169527061300281544),(1516,747804643539490373091471999016),(1517,13208413748962376736809),(1518,120409073868934),(1519,1121502422705299616),(1521,133605159788691),(1522,1121529913046376658),(1523,136905506963669),(1524,1094477525197996179),(1525,17531416866987303042629638),(1526,9335169527061703000269),(1527,130306356682952),(1528,626472622208523650349258932396),(1529,111225898316026437949849648),(1530,1094493470600011923),(1531,8965964399367460831366),(1532,1094495120471482569),(1533,1139547609419415733),(1534,139104932831449),(1535,139104932724896),(1536,28411823044005510519136270),(1537,1139544311153000629),(1538,1139544312226742453),(1539,4722789854223926640666),(1540,1139544861982597307),(1541,136903761993935),(1542,1121523315305357481),(1543,9335151511563211866289),(1544,106115490054193),(1545,1135041812513890484),(1546,76171514204247570341306537),(1547,131953543487662),(1548,37783396502006285545832488),(1549,104575551798932480008347677),(1550,118761148563591),(1552,13288808598),(1553,10551960991960700026902),(1554,1058448728716075162),(1555,8154384218563153469494),(1556,114852675792881974466011165),(1558,11806479223652350337056),(1559,1747432393037717551),(1560,222657211752454),(1561,14832697501),(1562,1819489987075645487),(1563,102816485294234),(1564,139104060350652),(1565,9298276039463033053394),(1567,34457448275268036261675048),(1568,120960977551507),(1569,106115020071065),(1570,1094478076094660755),(1572,139102986313901),(1573,1121529913046163637),(1576,103366643761299),(1577,1288079523354746894),(1580,1121523865061097589),(1581,972892978635948166),(1583,986407629500252314),(1584,6899906535768877908119),(1585,1053939631262097546),(1586,8966135548799832473746),(1587,130304208887976),(1588,8486488675484553076870),(1589,133605831172274),(1590,133605831172277),(1591,18438037404183536125165574),(1592,8966135553747634798738),(1593,8929066404873044705419),(1595,73147133372170714242826386),(1596,127007821758663),(1597,13651113095330943262802),(1598,164380478373928),(1599,1878064824006098994),(1600,4722789847626051567654),(1601,11437499272096421175334),(1602,9335137972173470589105),(1603,1085473625619234989),(1604,15638012054),(1605,134706416558269),(1606,8744666513181148037259),(1610,1135009371148263485),(1612,626471413208890021335142990008),(1613,118761148645533),(1614,1139531665762648237),(1615,1121517268058628256),(1616,8634058074443668545626),(1618,9335174031210079281335),(1619,13824811023),(1620,4722789847075960176654),(1621,576504186167099414),(1622,2596428232128447400108162816327694),(1624,129207314784410),(1625,134156727894235),(1626,927843788289327131),(1627,1135039056150757441),(1628,76170370389031857075880091),(1629,1950110317845626894),(1630,4612109392530448465962),(1631,927847080649941007),(1632,164378196393990),(1633,17531121683048928624328710),(1634,990912328639283375),(1636,842272098110234792),(1637,6936818041062713081990),(1638,133055739748507),(1639,76473708734137883092770989),(1640,9335169527061367193780),(1641,9298276039463032791218),(1642,986407078938722451),(1643,102816753819818),(1644,76473487157030168680571050),(1645,9335151508261589835914),(1648,616567590367932117104318840988),(1650,9187573047675716051094),(1651,1080994218401956011),(1652,923341288442667156),(1653,8966153560996902494342),(1654,55919534564749182701256838),(1655,100617260753031),(1657,73146948904731627220058258),(1658,106115288719532),(1659,9298248997517256466510),(1660,73148645725928042867335277),(1661,138554706436213),(1663,1974499),(1664,9298140916629864972444),(1665,101716906614955),(1666,1139547611231781052),(1667,8486321992267675230262),(1668,869297544769216672),(1670,842274847292006575),(1671,9335151511563211866284),(1672,1135028616763613340),(1673,1135026966354985116),(1674,1121502421899878560),(1676,972892980448002194),(1677,9187577558973266985127),(1678,623997044361407791257462669479),(1679,13577348635934797389872),(1680,111225640025577860217970735),(1681,134705611301043),(1682,1139516821147680944),(1683,9187564045973885362352),(1684,139104060244156),(1685,914332989407846546),(1686,1139547610761617589),(1687,132505916866772),(1688,837755298705260571),(1689,111229809057301859507437616),(1690,599232500292505204447992463560),(1691,1121524415823773900),(1692,9187347846252058771629),(1693,9335174031208804188328),(1694,1121523865061171383),(1695,869295345141883040),(1696,599232499849648223295100059798),(1697,134704335896755),(1698,9298212923638247186507),(1699,1103483076057931942),(1700,9187451432342224560278),(1701,824256600088961162),(1703,1049465171511754958),(1704,1139516820946280621),(1705,9334921797192266408104),(1706,8929061902373466046630),(1707,824257699600760999),(1710,65288783417701809146462342),(1711,132504641339545),(1712,132505177284623),(1713,136902151209113),(1714,136903292166328),(1715,1121502422637977753),(1716,819740898048262171),(1717,120407261946010),(1718,120960843374752),(1719,13960315040),(1720,7822360836893427728552),(1721,927841582420713487),(1722,9150688559029829476539),(1723,74960522101592658407694488),(1724,128657693171867),(1725,73146875099735434166681735),(1726,102265051635847),(1728,13208386729564038815782),(1729,1974318),(1730,1139516820879220912),(1731,869298094457921712),(1732,1121530461325631671),(1733,599232499111769452597506064552),(1735,101167351849095),(1736,75264635363083714307678375),(1737,896344757853309730557782392874),(1738,75264635363083714307678358),(1739,9298276032309361516649),(1741,1823999081979174918),(1742,76171514204269011489185942),(1744,9150639029324163661929),(1746,13355924648408021327914),(1747,1117027414004105366),(1749,4612208486017445404701),(1750,842259452384067718),(1751,9187564022332975931565),(1752,103366643605651),(1753,8633945524040772264110),(1754,1139540462795235515),(1755,9335137998014544093371),(1756,9335137998014611202235),(1757,101167352135833),(1759,1139543211641364653),(1761,9335169527061702738093),(1762,14832836765),(1763,465521978879489530049099808910),(1764,869297544769167533),(1765,1135041812513841332),(1766,2535585960821596911723025896276018),(1767,9298249016208954138736),(1768,9150404784419448447030),(1769,1121502422705234089),(1770,8043694750228364476572),(1771,74055672541893446876725394),(1773,6715403041492127555638),(1774,133605361385607),(1775,1058466323049701515),(1776,6899906535768945041562),(1777,1094478076094898346),(1778,1094477526137757831),(1779,6899911046515666509959),(1780,76473708765672976156090523),(1781,5132063722038993922395282962063532),(1782,136903225057464),(1784,626472622208523650349258932401),(1785,120410617364555),(1786,101167352135827),(1787,13688047119174080364604),(1788,4612231017210527318076),(1789,4929066279031579845472555744329754),(1790,9187568552321285021865),(1791,101167352037511),(1792,9298280542513306992820),(1793,9298280542513239957673),(1795,106114684625049),(1796,11437499272096421175318),(1797,1139513522210095258),(1798,133605361016971),(1799,8486430115490425069607),(1800,38884340828268089574263395282218909710),(1801,102261762416683),(1802,126447528566823),(1803,126456051392551),(1804,119857236893723),(1805,86446239585475346231984142),(1806,128646820257835),(1807,102265051111451),(1808,8486186851289478258711),(1809,15385066493217537122333),(1810,1139516820879220896),(1811,1932094271880691726),(1812,9150620988537844391975),(1813,133605360877718),(1815,133605361328329),(1816,233104854622302),(1817,6125438744705404038538038238920710),(1818,10551960980966120595481),(1819,1139544311555645621),(1820,8966176069101918019757),(1821,96718788444595699669393440),(1822,11806492703664571342873),(1824,1121502422369714342),(1825,106115490054177),(1826,131954280636463),(1827,747786514375139103323181146126),(1828,136355549028417),(1829,109412398870107956040917039),(1830,121510598779033),(1831,7121289991998519304367),(1832,8965986917367544127627),(1833,118761350127763),(1834,124806113878154),(1835,10847144907794660253719),(1836,62481180045575623294736281731837919280),(1837,6125540256393235927987932551790632),(1838,13208337187768711438383),(1839,108203325476538538166509615),(1840,1914089222441812010),(1841,213858971246598),(1842,1121530463808970936),(1843,28411970635968100255842318),(1844,1121529912375124149),(1845,213858702778378),(1846,119311039062169),(1847,1135026965348057115),(1848,10588913034053053702173),(1849,120960776306895),(1850,162181455118376),(1852,1139547611231649980),(1853,9335174027911947329752),(1854,13872496542763753201720),(1855,891425031574052344718489354278),(1856,2176950012070290743302),(1857,767614100285683728870908674075),(1858,16624648692778191305195530),(1859,136904030511321),(1860,1396217599444312114),(1862,1121528812058255520),(1863,136903157973152),(1864,136903157612701),(1865,222654258888719),(1866,950361788171845811),(1867,1918673077040220094479),(1868,576512431094939662),(1869,139102718066848),(1870,136905573802137),(1871,1121531012155121824),(1872,623997044361407791257462661287),(1873,3732416491815269635043421132816416),(1874,139104060121269),(1875,626472924366146514227314466984),(1876,1139544311555612853),(1877,13429788193594314154028),(1878,936862535235256395),(1879,15053101672080754696236),(1880,1010267275345448851108805279782),(1881,7261399777570449922909246547361830),(1882,103916131229862),(1883,33853944816850376856051752),(1884,37783101250491923128770592),(1885,10551947481162623344672),(1886,2398310943704054120463),(1888,101167352037399),(1889,75264524470952838343073969),(1890,9298248970029465772060),(1891,9150404801458388541468),(1892,76169411027718040785748122),(1893,47690983415062888520269550843301691418),(1894,129205167022126),(1895,14314966166514163875880),(1896,27203745788116975902408719),(1897,950362888019001491),(1898,85770296107069),(1899,510089331044961625543394197526),(1901,106114953125934),(1902,102816485367922),(1903,9298262516566905512115),(1904,9187568541327712297144),(1905,842267148361449518),(1906,4169387534761486311456),(1907,4908922536848503224489126426689708),(1908,136351656190009),(1909,1080983767806246939),(1910,200662080110598),(1911,32342160285471891928621070),(1912,1950108668578209806),(1913,4722789871266356789270),(1914,8043356928570674118678),(1915,6604510890821396422682),(1918,8043708243427744768027),(1920,53175245572228331539964286925090848782),(1921,5132051341127000919071551087108270),(1922,616566985831122729758635704488),(1923,119857237680263),(1925,842272097841774731),(1926,9298275991627162460221),(1927,12482994203),(1928,837769592356388891),(1929,1139547609419653304),(1930,198465539989514),(1931,36574175430877293685628960),(1932,623997043402050974995499638963),(1933,38689869402176441069002778),(1934,6604614492306805293111),(1935,13825851407),(1936,1360200340385161258),(1937,8154420235271450837128),(1938,1094478076094881946),(1939,8855491110951476633678),(1940,9150512902143969075257),(1941,1139540462795194525),(1942,1139547610493157490),(1943,9003105606937009922230),(1944,108203104088588605979025455),(1946,1139543762806513837),(1947,9335142504910961410216),(1948,1562799100624347150),(1949,7626800101776696917023053826572344),(1951,8486430115488344629263),(1952,128655343083563),(1953,9335151511563211907253),(1954,9039999095636198211734),(1955,1094498966950027442),(1957,8855491099955487432747),(1958,37782879876059934501347342),(1959,927843781712404495),(1960,1950144406665560078),(1961,65892213129660720711204878),(1962,837769596718465051),(1963,12483526683),(1964,510087516992149416944947429398),(1965,8892199941072504553632),(1966,1139543209829400749),(1968,1139547609419407541),(1969,15975290238833231519776),(1970,76171513983568989845381297),(1972,10551947481161817915421),(1973,708177872398634426966338822176),(1974,9298240005716868702286),(1975,8929075414271926919334),(1976,7707939643711617773674649356976188),(1977,465519862336850895076083253388),(1979,8965959893569615552647),(1980,8486448143090188738710),(1985,14630215707),(1986,14631256091),(1987,10552519497141520171030),(1990,8966135552648190288023),(1992,9298212957725321977899),(2000,9335174031210079256727),(2001,708167596529302794111547605014),(2003,76473745663680668939780263),(2004,38690090848697360352739384),(2005,69520355917831526730317998),(2006,42041866003513379386973340070493716653),(2008,76471679376112044857458838),(2009,1080994214576505000),(2010,981886983817609243),(2014,1035937327380496551),(2017,63143441566239147381290725659529494588),(2018,86446239585475346231984150),(2020,38690238436166247341867100),(2022,940906973449409311594649436220),(2023,7342811698354348181614135569932316),(2024,623996742166805818611863011478),(2025,9334921796641973665952),(2030,38690238337057364363157530),(2031,73148720008353628869181578),(2034,85770296336475),(2036,1080949682677350433),(2038,114362900807833),(2039,10470228001),(2040,132505916407961),(2046,8486484144393913065499),(2047,139102919458976),(2048,106114751733806),(2049,1925166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x269c44b81351881 0x1604060843704ae 0x216212bc1ad011e 0x160647f84ab0212) (w 0x12f4005808f07a2 0x26f45dd8b2090b3 0x3eb244bc4bd08c2 0x25e42c6816503e6)) (q (w 0x23fe25e8a35085a 0x139c47f8381162d 0x15244bc4bd112e 0x2a40b3810306a6) (w 0x34f45c78ba302b6 0x9ac48b40558016 0x181425581090206 0x2c2453c8a9f0796))) (q (q (w 0x29ec27580550762 0x2fc44b847f1796 0x95c42c84bd0016 0x36140ad40558a8e) (w 0x1ce40bf820f02ce 0x12f4276808f124a 0x12ac24081090206 0xf2c2c48a8107e2)) (q (w 0x10b425e88ff12f2 0x21640478055134e 0x11ba135c54704ae 0x9ac23f8a7b10e6) (w 0x23c25e885900aa 0x160202ac2570a8e 0xf440058547011e 0xbc1dc426b84ae)))) (q (q (q (w 0x19841b8402f8a82 0x254c3c6458186aa 0x1e444cd875f0ed6 0x20fc6e6883a8cc3) (w 0x254a330c6611052 0x20bc41888331bee 0x20e44568b029077 0x20ec33088371b9e)) (q (w 0xc4418a83170476 0x58c0b082d10b02 0x1cc024815b005e 0x119c2068421199a) (w 0xe0c4de84ef071a 0x151c047864b0f86 0x160605f84af04ae 0x26aa330c7651645))) (q (q (w 0x1034039815b1706 0x27444c8838d0a7e 0x160423f87c30706 0x95c1e880550a8e) (w 0x9ac25f84b90976 0x26a41c14581817e 0x9ac25d84b90b02 0x16061e584a684d7)) (q (w 0x20423b2c461137a 0x1c0427a881189be 0x15ac2d987370e46 0x137c406483b8c96) (w 0x1dac2108c7a90b3 0x16cc1dd8737094e 0x192c28f85e91076 0x20ee40888590ad6))))) (q (q (q (q (w 0x2eac439c42d14e9 0x103c41d891d172e 0x14644da8a4509ce 0x15412b87651077) (w 0x252212bc26b0a8e 0x11cc23f891d0bd2 0x95c4d384211076 0x15428c89b5011e)) (q (w 0x291442c85471022 0x17a4330425784d6 0x18bc3a08c7a8cc3 0x36240ad47418c96) (w 0x108405f87410bce 0x2e5c6a78c8909de 0x26f425f856b16fe 0x247425c84bb0706))) (q (q (w 0x204412b84af0cc2 0x15428c88590a8e 0x1561358a45136a 0x15602a859d14b5) (w 0x6b212bc64b0cb9 0x25cc50c405580aa 0x12f4590816503e6 0x151e5cb841e84d7)) (q (w 0x31a232ec59700a9 0x42425547418182 0x26f43ab83cb8796 0x1d0400684e70eca) (w 0x33fc2278599011e 0x1d9632e89e700aa 0x32d449388c1027d 0x329c26f87af0fd6)))) (q (q (q (w 0x23c3a0894f015a 0x164c42c8599050e 0x33fc22785190292 0x20ee32e89e700aa) (w 0x8ec18b88ad01d5 0x225e32583150622 0x172411985e302b5 0x94c0b3853d1306)) (q (w 0x1d7c36b8317061e 0x163c2108c7b0ed6 0x225c02881c5095a 0x24742f4883b0212) (w 0x26f41c184ef1702 0x12ec25c84bf0a32 0x20443b284af097a 0x166467f8859089e))) (q (q (w 0x3452280550b26 0x23c32e89e70e82 0x8ce26f87ea811f 0x1ebc3f584b51851) (w 0x26f4439444f9012 0x107432e89e713ee 0x15602a808f0836 0x28d2047c21f040d)) (q (w 0x3c9c22745818b02 0x28d41e984a6889f 0x26f41f88b208bc7 0x10b43e1465d88fe) (w 0x296c2d080548daf 0x15426f87d880ab 0xcf46f4884289bf 0x2b9451a474182b6)))))) (q (q (q (q (q (w 0x12a42f189608ecb 0x178e536846b153a 0xaec27481590f01 0xa62408c4df057e) (w 0xf144de483b815a 0x21ce484879e878b 0x215244bc0b10f41 0x347c7e148558162)) (q (w 0x1b8c4ae88e91246 0xc7c5c5889f0dbe 0x1e2c2b4879105e6 0x47c3c083f904fa) (w 0x192c179810b02ae 0x47e276814901c6 0x55c05888410cdd 0x1fc43fb87970fe6))) (q (q (w 0x15408587d50fde 0xafc058893687f3 0x1e8c27a81730b9a 0x20b441a87e11b9e) (w 0x2152337c055104a 0x209c3cf85e9057e 0x225c09f48418c96 0x1d44348876b18f6)) (q (w 0x21042f4885b0eb2 0x154337877d0f1a 0x1e3c3c880610b42 0x26f40a4811f007e) (w 0x10342d2804709da 0x12ac210845f01c6 0x11cc1e28c41094e 0x165c53d85a10902)))) (q (q (q (w 0x1d143f0403f94b6 0x209441688350f9a 0x209c1238872823f 0x47c02a85630fba) (w 0x1e0450c827d0bce 0xbcc08581570242 0x42e071814900aa 0x1f0208fc1050e81)) (q (w 0x1e3c085811f07f2 0x1694030804703a6 0x129c255845f081a 0x13b41e285691882) (w 0x168401f826b1642 0x165c240847314f6 0xfe52d859d14b6 0x12a423580911a31))) (q (q (w 0x316c254410b80aa 0xfe01f84e6823f 0xfc20a89bd0811 0x296c01f86d714b6) (w 0x2b4574403f835a 0x8ec04b8299001a 0x214430b85e70bc2 0x192c39687270d96)) (q (w 0x120427482bf08e6 0x16544da426b89be 0x13c1dd826b0e02 0xfc21a84a9094e) (w 0x42c5ab846a84d7 0x13cc27e826b1bba 0x146451a8381154e 0x129c0278859123a))))) (q (q (q (q (w 0x42e01f84350952 0x129c08583c509cd 0x1022085c03f086a 0x129c0858765078a) (w 0x1552085c03f086a 0x13cc11982870372 0x31ac3918add1286 0x214c51387510f02)) (q (w 0x179c18b81210c2e 0x191423981491022 0x2eec27384ed0c7e 0x216448e8a350eca) (w 0x13c1dd810b0c96 0xfc21a84a9094e 0xf1420484e68217 0xfc21a84a70216))) (q (q (w 0x29ec20487648217 0xfc21a812188fe 0x26f42f1410b8216 0xfc21a83cf153a) (w 0x1f7a01fc1ad0216 0x1f9c3f187dd0cc2 0x5643c082bb0fc2 0x12842068021018a)) (q (w 0xe344d48467086e 0x13bc2d0859d0706 0x12bc02a8597137a 0xfc25c84bb097a) (w 0x271c3df410b94b6 0x1f943d487dd0fbe 0x1543f087e70fc6 0xcc471489048467)))) (q (q (q (w 0x192c41f87bb0fa2 0x27543f8426b80aa 0x95c2b5882f0f6a 0x2e7c188878b0f22) (w 0x8cc13586250bce 0x1e041dc89ef0a3a 0x3140ac80d100ea 0x169420680610042)) (q (w 0x10dc25084a30b42 0x26a42ce84670842 0x1542cb8383071a 0xfec25f84bd095e) (w 0x26ec277814914b6 0x8ce01f84bb0972 0xfa085c2b10216 0x33e43fc4257826a))) (q (q (w 0x4fc76285b501ce 0x248c18a86150f16 0x1b8c134868710a2 0xd940b186dd0dc2) (w 0x27bc307851d0a82 0x1d43c082330772 0x3140ac80d301a2 0x169420680610042)) (q (w 0x2b421b84a10946 0xe0c1c689a908ce 0x192c2cb85a10b3a 0x12e425d84bd00aa) (w 0x52408583fb097e 0xfc52d825709de 0x35940698d1880eb 0x1546358aa70126))))))) (q (q (q (q (q (q (w 0x12f423b89bd1366 0x10d425c84bb0706 0x33fc02ac03f097e 0x293c30a40d180ea) (w 0x1c5436587510532 0x204428f8a870e36 0x1dea085c4df0c96 0x259c0b9813f9286)) (q (w 0x42c48e8d650562 0x15427980d1136a 0x26cc05684bf08ee 0x29141c284bd09be) (w 0xe0c4de88d5071e 0x10d401f84b90976 0x2fe41c1405580ea 0x12ec03a8055137a))) (q (q (w 0x296a02ac03f0972 0xfe02a803f1196 0x6b202ac38d11a1 0x1a74688403f807e) (w 0x1de203ac15501a6 0xe4423440d182a2 0x6b625084e68217 0x2352119c3311335)) (q (w 0x19c42ef425798f2 0x1fe2135c625143a 0x1eac3f887f30466 0x2a4c21786a48467) (w 0xbac73c428788fe 0x30cc27543cf8bf2 0x10264de88cc87f3 0xf6222fc3a708cd)))) (q (q (q (w 0x24a449c43d987d2 0x2aa23bc37706ea 0x128606c80df0506 0x217a068c0d10eed) (w 0x193c3c844df807e 0x14664cf87d689d3 0x158e32a864f1071 0x20622f1c3eb07a9)) (q (w 0x84237464b9f9a 0x194441b4025804a 0x5343bc46618c9e 0x113c328880e8cdf) (w 0x113e01f86610eda 0x3bd2338c9f709dd 0x25641b046d7807e 0x3dc24d47158efa))) (q (q (w 0x212c381871b807e 0x1cb656a871a8e4f 0x1ff23a0c03f0ee5 0x1bc4704745909a) (w 0x1d6601f87df1046 0x1d7c2db8aed1335 0x2d723b2c56b0e6e 0x2b0c5c4476b807e)) (q (w 0x1eb40a587988f7f 0x6e43278fdc8f83 0x205440987af1dfa 0x12723e6c03f101a) (w 0x1f4601f80ed0652 0x1e4c3d482bf1275 0x1f423f1c03f0f76 0x15ac5354811877e))))) (q (q (q (q (w 0xfc330881b0f62 0x136c17c899a904f 0x25dc383875f0aa6 0x1944718877310be) (w 0x192a41ac03f0ad6 0x37ea420c7fd063e 0x29d2429c03f1dee 0x306c21088558b2a)) (q (w 0x1dec49386d50e0e 0x1ebc77e880d0b32 0x1b5601f88151012 0x295242cc23b1d95) (w 0x241c3e887bb0c9e 0x3dc1df84db0372 0x193c42947d1807e 0x1f443da88310652))) (q (q (w 0x3d8c38447d181ee 0x52453a84210936 0x1f441438d010b2a 0x12bc68886d501ee) (w 0x1e1401f85990ef6 0x227a36ac5930f22 0x1fec07b81b913de 0x1dec40a8809101a)) (q (w 0x220c3818aa28fa3 0x1e146538789077e 0x1dec0a481570fa2 0x12bc4fb859909de) (w 0x1b5636a8593099a 0x28c23e8ca310f11 0xefc24e485b8842 0x205442d8a7490e7)))) (q (q (q (w 0x3dc18f8852912f 0x22b638184da913f 0x235601f81731951 0x1cb247fc0f710a5) (w 0x24c52b49058842 0x2afc312889b0012 0x226e22584570bc2 0x24263fd831f1ee1)) (q (w 0x1ed441ac3bf1069 0x20d43c449178f6e 0x295447489090f16 0x12bc36a8661106b) (w 0xfc33b4909807e 0x24243b688408cef 0xfc36a8661095e 0x108417b849a9083))) (q (q (w 0x2b4233861114d2 0x103c44a83a7160a 0x30cc52c815709de 0x204c7b8844f0fb2) (w 0x12bc793880f101a 0x295447489070192 0x113e01f82f30cc2 0x214e19480ed10a5)) (q (w 0xe9c23384210e35 0x55c277841f1213 0x113c429891709a2 0x19842578a55120e) (w 0x113e01f88410daa 0x1e12420c97712f9 0x227c401444f889e 0x247636a8661095e)))))) (q (q (q (q (q (w 0x12bc429889f0f59 0x23fa493c6d50cc2 0x13cc5434933895e 0x10842338aa7070a) (w 0xc7c2cd871b0ffe 0x247449384cd1266 0x2954483844f095e 0x1b54330876f0e2e)) (q (w 0x29d248ec78f007e 0x12bc688859b120a 0xfc22786d50cc2 0x241621c8264889f) (w 0x295448389091865 0x12bc227815709de 0xfc36a8661123a 0xaf40b7829a889f))) (q (q (w 0xef61c383bc857b 0x1882227c44f0f09 0x242626684d11a6e 0xfc36a84af1069) (w 0xc7c55048358b36 0x12bc68887ad0d82 0x22d40a48e90923b 0x11ac23380ad074e)) (q (w 0x23fc18f871b0842 0x12bc429891d1866 0xbcc52a88e9120e 0x113c36a8835007e) (w 0x203c4b2880c906b 0x1edc7a58810916b 0xa8a47fc2f3105a 0xe3c2ea86290b46)))) (q (q (q (w 0x242461983490a6a 0x1794049875c923b 0x1b023aec46b1aca 0x344407b86a515de) (w 0x136a493c03f095e 0x13ba499c56b15fa 0x51c0a480ad112a 0x24e616d8dba926f)) (q (w 0x230e4cd88c309b5 0x252632886531005 0x188241ac6d5106a 0x253e22b8a150a1a) (w 0xe3c6f685d50545 0x226c68049598a6a 0x2164708489b9a22 0x22d40a4806f1c36))) (q (q (w 0x168c4a7877b1a02 0x216601f80f7095e 0x136c2b588410e09 0x22d419488ff0f6a) (w 0x12bc2cd80f710b2 0x113c2d1877b0daa 0xd244ac84ee9083 0x13440ab8c331212)) (q (w 0x20d42d18841099a 0x143c2ee4841889e 0x181c2ef48598c42 0x1ca438484f30cea) (w 0x181e07b83bf09b6 0x17742ef82df1209 0x1ed2394cabf0c4a 0xca43d787b71266))))) (q (q (q (q (w 0x22d625780f7124e 0x29440fa834d06e9 0x10e406280a90226 0x1d7444a82d505ce) (w 0x55c61984ef1bda 0x1ca42f385fd116a 0x20d417984fd142a 0x7d636a8841089e)) (q (w 0x34441d881571d21 0x1ea23aeca790c42 0x1e4c31388b58162 0x5642108d430e4e) (w 0x226c53a83290292 0xbcc2578d11124e 0x113c41a88410eba 0xd347b9489b8daa))) (q (q (w 0x1c0898a5100b2 0x119c21c85d5018a 0xe9c44a82d505ce 0x55c61984ef1bda) (w 0x7d43ae85fd1136 0x113c41a86d505e6 0xfc39640599082 0xb943628d148227)) (q (w 0x194436a878a83eb 0x20ca02cc78500b2 0x1e42227ca310b36 0x33bc3bd405980b2) (w 0x158e2b1883e8d8b 0x227c48588530f59 0x1efa36ac47f1216 0x1ff43d882c702a2)))) (q (q (q (w 0x12bc36a881f0f3a 0x16423f890b0902 0x54602c8dc5007e 0x16543308853122d) (w 0x20642ca88268dab 0x12bc2cd87cd0daa 0x1642d1877b08fe 0x1ebc32788528dab)) (q (w 0x3f3a396c8091026 0x1dd43bd87b50ade 0x17cc2f885990b26 0xafc28f86170f6e) (w 0x1ea43f1897f0ea2 0x217c3dd87b30f26 0xfc064885314aa 0x1eec40888308f7f))) (q (q (w 0x193c2cc859312ba 0x1cb417987bf0cc2 0x164c2b788188e5b 0x149c292881b1192) (w 0x18647d485f30be2 0x1d4415f8c290c66 0x295442f87db11d2 0x205c32783290192)) (q (w 0x1cb440f879d0f62 0x37144de86d507ba 0x12bc23f848102a2 0x16601f805908e6) (w 0x59a0a8c22b1a29 0xb8c34a46d59ba6 0x1cb61df87008d2b 0x2a9a02cc0590f21)))))))) (q (q (q (q (q (q (q (w 0x20cc3dfc4fd10b6 0x28c460d87b48f9b 0xfc52a8907007e 0x10843c187850fc7) (w 0x2b44838b0c9023 0x202477e86d714aa 0x2b47e246d7807e 0x23ac3f1842108d6)) (q (w 0x1b5c3c2803f0ee6 0xe9c40884668daf 0x12bc36b814909de 0x1b5e02c84d311a2) (w 0x1f8e3fd86571025 0x2574076831d10e5 0xbcc32b87bb1062 0x1ff2408c781007e))) (q (q (w 0x2042413c81f0cae 0x204626984af0b32 0x20d64888e491005 0x20d2420c3911101) (w 0x1b5c3f188271022 0x29a43eb46d780b2 0x17923f1c03f0a32 0x20462358c650126)) (q (w 0x209e01f86c90281 0x28e05180b901b1 0x126c21088df08d5 0xfc07b8a55120e) (w 0x164c41a4853895e 0x214e36b885310b7 0x167c40d8ee50ef5 0x134c3d8831d0b26)))) (q (q (q (w 0x214c3fe803f00b2 0x30c5ba48538dae 0x1c1c60d877890e7 0xe9c23384210ee6) (w 0x234401f814909de 0x134c4298059095e 0x1b5c42d878500b2 0x1dce10f835e8daf)) (q (w 0x1d42ef82a104d5 0xec464484fd17fe 0x188434e88d10a6a 0x16436b88538bf2) (w 0x196457b8a4690b7 0x1ff43d8881b063a 0x2ffc05681490e4e 0x234429c83b11912))) (q (q (w 0xac42fc8621095e 0x134c210803f0d3a 0x188442d859b1a9e 0x1b5e02c86d70bf2) (w 0x206c40786071059 0x216e46880588e4f 0x19d43c481b90601 0xfc07b849b0e12)) (q (w 0x227e46083009137 0x20640dc8e191c36 0x22c40a48ca71136 0x177411d842110b6) (w 0x1dec2ca84fd0bbe 0x226e01f84af0b32 0x11ac2f080b904c9 0x1cfe0dc873e91bf))))) (q (q (q (q (w 0x23fe4098655101d 0x242641886551059 0x244640f86551035 0x13f44f989050bb9) (w 0x24c06249058b46 0x11ac53685e111be 0x38640378e9891bf 0x245e01f81131012)) (q (w 0x23fc4848607103d 0x11bc05689170caa 0x9942ef84fd071e 0x1c9c46f84210872) (w 0x3d0c17989050ef6 0x181e1a484fc84cb 0x1c9e1bf837d0bba 0x32342718b19005d))) (q (q (w 0x343c1ba82d305a2 0xbf418b8c990c82 0x1c2438286750df2 0x12bc07b871b077e) (w 0x1dea169c03f06fa 0x177c4f984f30e7e 0x1dec2d182d28e7f 0xc0418b81b9181e)) (q (w 0x1cfc11d800d05fa 0x3dc38d87090cea 0x242439384211222 0x3245f1887311fe) (w 0x226c42d810f04ca 0x1b5c2f18059095e 0x164269803f05e6 0x266431b8d2884cb)))) (q (q (q (w 0x126a169c05904ca 0xfc65380f71592 0x19fe058867e8603 0x1f6c3ce81b902e6) (w 0x10841808819102e 0x56427e8ca71022 0xb4c45885950292 0x1b5c2cc877b095e)) (q (w 0x1e12393c03f05e6 0x17246a784210602 0x22c40a48167045e 0x16544c182d313ee) (w 0x12bc2cc877b0e4e 0x266431b85ff0dae 0xb4e02c82650c02 0x1e12180c6071021))) (q (q (w 0x19543c741138226 0x22c0b346078f16 0x181c089472791ca 0xdf417983010842) (w 0xc0430380c88603 0x1b5c25782d310b6 0xfc02c82650bfe 0x13bc0a4857084cb)) (q (w 0xfc1798467074e 0xb4c210811285a7 0x20a432a88248227 0x5cc2d887e085a7) (w 0x1be4202850b0a0a 0x51c345868d0e2e 0x2044056838509e6 0xfc179846b08ce)))))) (q (q (q (q (q (w 0x1a4449b88828603 0xc04210871b0e12 0x23fc48880f705a6 0x23442cd8ca70226) (w 0x164c2cf877b095e 0x134c01f805904ca 0x164c303411380b2 0x99408980c905a7)) (q (w 0x209a089c03f0dae 0x305c1b842658162 0xe0c22584668603 0x13f41fa85350a1e) (w 0x59c4598bcd1a0a 0x188450e872905be 0x1b5c08985f90d3a 0x2342089c05905e6))) (q (q (w 0x164089850b88fa 0x44e43d880280b3 0x1da2287c79506c9 0x22d43c94571807e) (w 0x20fc32b88068b63 0x97c53e45ff9216 0x28c441146d7949a 0x309c14b8e0f02e6)) (q (w 0x200238dc4af0f2a 0x8ec38d87fb1462 0x1b2c24d80e3061e 0x12bc52a8699120e) (w 0x295238dc03f062e 0x20043d687299c46 0x1a6239fc03f0ff6 0x16643bd8ca71ea2)))) (q (q (q (w 0xfc2ff8d010292 0x1da422588548ed3 0x16543df47699a22 0x17fc25787eb0fe2) (w 0x1e5406883608f7f 0x1c6c34c86e70e7e 0x1664210877b0dae 0x1efc2ca84fd154e)) (q (w 0x1da4228848109b2 0xfc2ff8059095e 0x2a9c279872c88a3 0x19dc3af84210e46) (w 0x1fa43f983310466 0x1fac3f887f90f56 0x1e5457942338bfe 0x1d844004331807e))) (q (q (w 0xcc438dc8071006 0x3c32198c03f0bfe 0xfc22d8c271e2e 0x28ec25886de88b7) (w 0x1edc3d18eeb058e 0x1f3a391c03f106e 0x12c47b880e300de 0x87c1b186df11d2)) (q (w 0x3daa391c03f0e46 0x20543de88331ce2 0x1eb407488c28ec3 0x1c8c3fd88031002) (w 0x1cfa391c7610bfe 0x17fc257833108b6 0x74c4e4815c8663 0xc3c783804d001a))))) (q (q (q (q (w 0x97c39183171bc6 0x168c3bd84d90662 0x114425780590466 0xfc2ff871a82bb) (w 0x34606887c08663 0x28c43da415d82ba 0x126c074871b8f5e 0x1c8e01f8a55120e)) (q (w 0x1c8a238c4710dad 0x13f455387238842 0x57625785ff02ba 0x12bc39f845b0ae1) (w 0x3f446dd47698bfe 0x39143b4825f017e 0x29d23b4c5a30ef6 0x17fc68887690e46))) (q (q (w 0x8cc0ae848109b2 0x576257845100b2 0x8ce01f876d1ee1 0x28c44bf85e71549) (w 0x1c8e1df8a551f92 0x1ef43d787b50f6e 0xfc2ff873f029a 0x57622884af02ba)) (q (w 0x11e4233851514e9 0x34440ae844b142a 0x114602c877e82bb 0x1b4a3b4c44b1551) (w 0x1c523dfc9fb0616 0x176c18a445b88b6 0x391410281b30ace 0x1adc24d80e3194e)))) (q (q (q (w 0x12bc52a8699120e 0xfd41f584210bfe 0x13642cf877b007e 0x11442c984e114ea) (w 0x34440ae859b0ed2 0x1ffc28c8fa88e2b 0x1b9c22d88051006 0x116e01f85ff0d32)) (q (w 0x166c3b487151a01 0x277a3e0c15d1a22 0x17844ff84611e0e 0x97c36b8a7d0aca) (w 0x1f04239848108b6 0x11442cf877b0b26 0x5742cd876909b2 0x1204068445b9a22))) (q (q (w 0x1da438a845b1a02 0x1e14688815d0b36 0x1fb4257872882bb 0x1643d587f10fd6) (w 0xfc391445b807e 0x1fdc327845a8e2b 0x1c6a22dc0590ff2 0xfc52a8907161e)) (q (w 0x1eec79c8b0e8e37 0x1d84653871b0c9e 0x1c6c3b047238292 0x151453885c88f83) (w 0x38a405886b28f9f 0x1d8432787a50fca 0x329c7f7803f0f82 0x340424087cf042a))))))) (q (q (q (q (q (q (w 0xfbc1fa84210e46 0x16443b484d9154e 0x16642ca8cff0ef6 0x57422d8d11095e) (w 0x119c28a8b3a88b7 0x1c8c210871a8e47 0x52427087610cc2 0x1f062d1877b095e)) (q (w 0x11e622584790e45 0x1e6a2b1c6610ac5 0x1ed2330c7af0296 0x198439687a10296) (w 0x29544bf88931fd2 0x28b44194661807e 0x1982391c8150f7a 0x2a9c2798515177a))) (q (q (w 0x241c391871b0842 0x120401f856314aa 0x1dec3e084791a02 0x205223cc4af0b46) (w 0x2a9c210871b0f9a 0x158c23c84fd0ed2 0x1e1468884af08b6 0x1e5c2408a7488b7)) (q (w 0x1a4424d8bb90842 0x3a452a8699120e 0x158c05787ab0faa 0x17c436c4479807e) (w 0xa6c29282730102 0x5cc49d898910c2 0x1e8c41287e1057e 0x1a643658473106e)))) (q (q (q (w 0xccc31a4273807e 0x17cc2f88c190dde 0x21843d985290a56 0x217c3af8fa91276) (w 0x397c3cf4333807e 0x1c5c279877d057e 0x177a295c03f0ede 0x266429585670606)) (q (w 0x12bc19982b106e6 0x11cc2cf85cb04e6 0x247c62985b084e7 0x1a440a48159194e) (w 0xcce01f85630d32 0x1f94295c0e91771 0x17ce01f87a50f76 0x1ef43d3852b0fcd))) (q (q (w 0x340424085f304e6 0x16434c86910666 0xfd42cf877b07ba 0x158c05784d907d6) (w 0xafc13240af807e 0x12bc057847884e7 0x34442c9876900b2 0x1e1422d859b02ba)) (q (w 0x1c6c44b8832815f 0x1e14352842108fe 0x344405784af0b2a 0x1e04329879082bb) (w 0x3c120aec15d0667 0x1eba1eecd3d0a76 0x2c3c3da43eb961e 0xfc24b83eb077e))))) (q (q (q (q (w 0x314c2d8814488b7 0x1d8422d87090d22 0xac4643445b807e 0x22dc29d829b02ce) (w 0x51410a868b0b92 0x1e740b980b10d66 0xf7422d88170fb6 0x1dec653877f1896)) (q (w 0x10840ae859902b2 0xfd40a486a509fa 0x27dc26c8d010b2a 0x344402c84af050e) (w 0x57601f80af08fe 0x29521eec8b91c75 0x1c3a22dc03f1292 0x3bba23cc47f129e))) (q (q (w 0x1de43c48149194e 0x168c3bd87850f06 0x16c6328878a8a57 0x29622f9c7910e36) (w 0x206440d856b0ca2 0x179c21085f31042 0x340429586c10d4a 0x3444257815d08f2)) (q (w 0x57601f80af08fe 0x43476444798b26 0x36ac3fc452b839a 0x14ac3f687ab0fd2) (w 0x3bc43b3452b80b2 0x6c433f45f38c66 0x6c601f87a30fc2 0x17cc3d488d50f65)))) (q (q (q (w 0x1e4465386510f0a 0xdac31481af0362 0x59c1878a51062e 0x1dfc0e681c7021a) (w 0x14ac0ac8627194e 0x159c2cf81b30ef6 0x179c2fe85d90baa 0xfd40a484790d82)) (q (w 0x10e44e784d91a02 0x166c35287690842 0x3444057847f02ba 0x3322057c059095e) (w 0x394c68c415d84b6 0x11e65a98bf68363 0xc3a295c0bd1691 0x50a0aec31102ba))) (q (q (w 0x25022f9c03f115a 0x108457a45fd910e 0x189e01f846b08de 0x19860c480c313f5) (w 0x378c5e1804d1b59 0x1fac51887f08cff 0x143c3e889ee8d67 0x17fc42f86dd0f02)) (q (w 0x22c40aa8149007e 0x2bc2388c331b8a 0x2a9c21085990d66 0x16542ff84fd142a) (w 0xc3a238c4af00b2 0x5545e18c451bae 0x22c465c86210252 0x11fc61989f70a72)))))) (q (q (q (q (q (w 0x11c422886d989a2 0x165427e8a15015e 0x120427744718f0a 0x1704669827905de) (w 0x55c1ba83730462 0xcec2ca84fd0b22 0x2bc238859908a2 0x11fc0ab867088e3)) (q (w 0x285436c877e8b23 0x11c402c859509fa 0x292c5554471815e 0x25dc3af872d0c5e) (w 0xcbc38288bd1246 0x15ac1df8677092e 0x37141a445c1807e 0x1084317c4cd09a2))) (q (q (w 0x1fa43f987f70b82 0x12bc3f587f10ff2 0x2aca2e0c5ff0a06 0xc5c52a830f120e) (w 0x2d82338c03f0466 0x23a436e849b109e 0x20b452a885f120e 0x113c51888311002)) (q (w 0x176c619839b0ce2 0xfc21085ff095e 0x21a4287444f8c5e 0x8ec0d987e3040a) (w 0xc3c1888e45194e 0x524094812302aa 0xc440d98c808247 0x1e5446c450f807e)))) (q (q (q (w 0x14c07080610662 0xc5c097812d0606 0x62c0b1899d0a1e 0x5a459980270202) (w 0xecc722851b0546 0x12bc09184ef0762 0x113c2d1877b0bfe 0x30cc1c7846f015a)) (q (w 0x266433f41239b8a 0x113c0918661149a 0x2d4c6d684788247 0x178c09185c0825f) (w 0x48e02c80af08e2 0x201c40087151005 0x11fc48e43318bfe 0xaa2227c4cd09a2))) (q (q (w 0x11e612f8a850306 0x48a1eec3dd1335 0x48e3c280af089e 0x1fc43fc87150fe5) (w 0x3c2a287c5630fd6 0x22ec2fe8311127a 0xcec1ba8373034a 0x13bc4948d708b83)) (q (w 0x13442668dc51102 0xdcc2e08397034a 0x168c287833b06ea 0x158c25781570192) (w 0x2c43bb4397807e 0xe5a2e0c77d0a1f 0x48c23880af00b2 0x13bc10a8ac4872f))))) (q (q (q (q (w 0xcec0ab8dc506ea 0x206440d85e3807e 0x1641cb88210fda 0x113c0918471015e) (w 0x12bc3594123815e 0x3c7423743978ac6 0x371461983910ce2 0x12bc3fd8f290fb2)) (q (w 0x2b3a2fec03f0ac6 0x3964618832f065a 0xaec1cd849b16c2 0x1b7439b87510a3e) (w 0x20b4619890711d2 0x1f3441888230fbe 0x28c41988a5510be 0x4bc00789d70bfa))) (q (q (w 0x10841cb8563095e 0x48c27e8a15154e 0xfc02c80af08e2 0x20c460c882c801f) (w 0xe6c0c886350c66 0x30cc0b388e91462 0xd0c52a82330f9a 0x158c2578317067e)) (q (w 0x13f450a8aa70842 0x34844054233807e 0x1fec4098f27101e 0x87c41645fd902a) (w 0x17f451883310eb2 0x1b5c3bd885f0e6e 0x8cc2b184af001e 0x28545538421072e)))) (q (q (q (w 0x164238812309fa 0x23ca007c03f015e 0xdd41b985a71a1a 0xe5c119800f02ae) (w 0x13f450a8aa70842 0x16405784710246 0x1bc415e88be801f 0x17c420880ad0c96)) (q (w 0x1f6c23788e9116e 0x29543b78a59160a 0x158c09789d70722 0x147c40c88210ad6) (w 0xfc1cd881f1036 0xc5c3b6864a8467 0x1f6a198c03f095e 0x1b5c037821f11c2))) (q (q (w 0x1ff419882330f8e 0x12bc6e28c330bc6 0x20842b184fd142a 0xfc40b881b1032) (w 0x16400788090fda 0x3e0918471015e 0x1fac3f884af0e29 0x8ce3fc87f30ca2)) (q (w 0x8ec158883b1911 0x22dc2ef86250c42 0x1f6452c876f0bce 0x7244ff4331807e) (w 0x98400688bb0b4e 0x3c9c4a4833110e6 0x116a198c4fd102a 0xc3c071849b120e))))))))) (q (q (q (q (q (q (q (q (w 0x2204210826b0bb2 0x13f4097839114da 0x179c578412f807e 0x4a474883b10c42) (w 0x1344257812f062e 0x4a601f847f1866 0x11ac6b2823b1d11 0x1dbc21088b70bca)) (q (w 0x4a441987e71462 0x11fc61984fd095e 0x30cc19885a7007e 0x3c02c823308fe) (w 0x12bc05784710246 0x252465b88068253 0x49c47c89fe825f 0x21cc130867f0b4e))) (q (q (w 0x4bc094426b89fa 0x8cc23f8c3304d6 0x11c40918059001e 0x23cc2d34129815e) (w 0x4a419d815706ea 0x2bc23882331896 0x48c27e800f00b2 0x5741d88cb88253)) (q (w 0x192c50d8621062e 0x29547e488e90bce 0x12bc268847f1866 0x206c3288819142a) (w 0x48c27e882108e2 0x3c02c81290fda 0x48c2d3803f015e 0x1662cf800f88e2)))) (q (q (q (w 0x3962091c593001d 0x3ca45b0821f0a3e 0x23a440a880f1016 0x1d4439b86dd14aa) (w 0x4a601f856310be 0x1f840378e4511c1 0x1df20aec03f104a 0x1d4a119c03f1e2e)) (q (w 0x8cc0a484ef081e 0x158c094815d043e 0x1bc0474129807e 0x4a440988371c52) (w 0xfc2b1864d11ae 0x4a615d89f8811f 0xe6c6e284af011d 0x30c424d408f9866))) (q (q (w 0x13ec23387110842 0x246c2838385070e 0x20143eb851f02e6 0x23c3fd88030ffe) (w 0x29543b789070e2e 0x158c2a485cb095e 0x166c3bd803f1b8a 0x2bc00780590246)) (q (w 0xbbc5ac8894811f 0xdcc27789e9034a 0xcec0ab837516aa 0x3c6e28c33011e) (w 0x48c057805908a2 0x21cc45d84b6811f 0x166c6e28c3317c6 0x114400780af011e))))) (q (q (q (q (w 0x48e7108296811f 0x57622584571425 0x329c3c388e10ef9 0x1dec01f844f1c8a) (w 0x23c02c8593025e 0xc32097c0af001e 0x7bc0f185671a46 0x3a443ae8d7107ae)) (q (w 0x16440fa8b5506ea 0x164097833b02ae 0x1344266800f08a2 0x23c23f80af089e) (w 0x49c529800c80b3 0x2f8c43984510cfe 0x2bc23f8c3300b2 0x1f82007c08f001e))) (q (q (w 0x59a02cc82502e6 0x3c3c2408f83ea 0x2be600879c801f 0x81a093c03f0edd) (w 0x18dc2e482150d5a 0x222c28e823b0bbe 0x49c0b988b70252 0x16643bd8ca70f0e)) (q (w 0xaec458814909fa 0x1b24611412f807e 0x1cfc3fe426b807e 0x3a403785f28663) (w 0x4bc40f87bb1062 0x27dc3bd87830662 0x234445881490996 0x11442cc85950a16)))) (q (q (q (w 0x1e3a097c00f095e 0x4bc198c7810cae 0x28c43c2412f8efa 0x32b441643978f12) (w 0xe5a1ebc03f0f6a 0x142c1a48421106a 0x1e0c26584cf095e 0x2d3a1cbc00f025e)) (q (w 0x26cc2f286cb015a 0x12bc51884210d32 0x13f415d8789007e 0x1eec3948830889f) (w 0x113c39f445b807e 0x113e257883508b6 0x1e1222dc1b10bc9 0x1e0c09784cf089e))) (q (q (w 0x4be3be800f072e 0x383c43a81290dc1 0xe5e405851f0fb2 0x52439d8ab509dd) (w 0x87c70783970252 0x203c405850b0a3e 0x1fec4098f290fb2 0x147c0944397906a)) (q (w 0x113e7b487b28253 0x1a1c22781730251 0xaec43a86dd0dc2 0x38a40378672889f) (w 0x1e2c10f844f0f76 0x1b82227c77b106a 0xaec0b988750252 0x113c40f88171036)))))) (q (q (q (q (q (w 0x167c3bd8397106a 0x3c097859b0b26 0x4be058826a8253 0x4a63be81290f01) (w 0x4a4135c66f0f01 0x4ba094c00f09a6 0x4be41187a102e6 0xc3c0e48f070019)) (q (w 0xcf421c85d91086 0x343c6078d76872f 0x2344007444f867a 0x1764783830e88e3) (w 0x126e19e844f018a 0x303c1d885d50a35 0x22c1ba84ef0316 0x10e424d81591082))) (q (q (w 0x168c2ca834908de 0xdf44de837f071e 0x3a4139418b867a 0x1ebc3ec8e0f0f36) (w 0x189a139c8091026 0xee40978465077e 0x59c69281ab0562 0x30245e285bb0b7a)) (q (w 0x4be27e8e37067a 0x126e19e8a6f1085 0x4bc3d48eef0fbd 0x1f6a097c4fd08b6) (w 0x349409782b1015e 0x8ec2ec8c090b7a 0x116c21c82730936 0x1dec0a48159194e)))) (q (q (q (w 0xdfc2cc89f71162 0x62c27e837d137a 0xe5c22d40af807e 0x564393412f889e) (w 0x38dc05785a7025e 0xdf44de818b09fa 0x4a422884af08e2 0x175c60440af801e)) (q (w 0x4be2b285571086 0x48e01f8123146d 0x349410a8e15040d 0x22dc46b81230562) (w 0xfc0a1868b0d1a 0x126c071823b0efa 0x3fbc22d84390ab6 0x1dec653812f067a))) (q (q (w 0x37542b341238b3e 0xdd411a8fb3038e 0x142c09181590116 0x164c2cf859b067a) (w 0x114409480af025e 0x2be00784d3001e 0x2a6a091c47f10a5 0x48c0574129834a)) (q (w 0x3c1c1894123801e 0xbac68280c50abe 0x10e455e8bff00ea 0x18846a783b11912) (w 0x17e4228847f11a2 0x2bc0918a910b36 0x3146444123801e 0x2d1c62888d11e0e))))) (q (q (q (q (w 0x287416f82e718ce 0xfd44e1869d0c42 0x1144091833d1812 0x134c00780af0bf2) (w 0x21cc48140af801e 0x23442858bc31bc6 0x48e1308a4d1332 0x4be01f884d0ff5)) (q (w 0xfc1df8735092d 0x9861eb88008317 0x4bc130818b0e89 0xee42078ca71c8a) (w 0x343c1a081670356 0x2fc15889c901a2 0x17545b7877b015a 0x143441a846f0842))) (q (q (w 0x142c1c783490a2e 0x13f44a18cff11a2 0x3c25784cf0246 0xfc22880af02ba) (w 0x2f0c0268de2825f 0x3c269812e82bb 0x5044238e3a825f 0x62e01f87fb101e)) (q (w 0x1e8c61182c715ed 0x308a0d5c03f106e 0x6ac71d86dd0d0e 0x27c1de41ab807e) (w 0x46c04e8499150e 0x1a2c34189070e2e 0x1ffc3cc8c230d12 0x1ff440287ad1006)))) (q (q (q (w 0x344210818b0356 0x2b405f8a130ef6 0x1efc18b863b01c6 0x142c6f189ff0736) (w 0x167c279856511a2 0x20d425781230b36 0x1144097800f0b26 0x38e204ec03f015e)) (q (w 0x134c04e409f868a 0x288c7a2409d801e 0x48c28584fd0a2a 0x57412f884319b6) (w 0x274228833d015e 0x166c781411b801e 0x97c42181cb0b26 0x3c04e84510236))) (q (q (w 0x11e40b3409d815e 0x340ae8341068a 0x17e450984390cc2 0x1a7423082aa8237) (w 0x46c27e809f150a 0x17e4652825f1426 0x3c057809d08a2 0x29d43b48d34801f)) (q (w 0x33dc409409d801e 0x30cc6e28b68813f 0x46e6a582ae815f 0x512091c03f0281) (w 0xfc0a1412f807e 0x50e01f81468283 0x100a0a2c03f093d 0xfc2024147807e))))))) (q (q (q (q (q (q (w 0x72e01f84068357 0x247a130c03f1149 0xfc5174273807e 0xe5e01f8a468693) (w 0x21821cdc03f14d1 0xfc34c43bd807e 0xfd601f8a5487af 0x299a201c03f0c99)) (q (w 0xfc5754405807e 0x114601f8cbc880f 0x2e6a238c03f10c9 0xfc4334479807e) (w 0x126601f8bb8892f 0x386a24fc03f14b1 0xfc6fc44b7807e 0x13ee01f88c6899b))) (q (q (w 0x38d224ec03f0939 0xfc56c4515807e 0x155e01f8e108a37 0x3ae22adc03f130d) (w 0xfc258455f807e 0xc8e01f83228963 0x32022dec03f1ccd 0xfc47045d5807e)) (q (w 0x178e01f8ed68baf 0x32ea2f8c03f180d 0xfc78b45fd807e 0x18be01f8c008bff) (w 0x3c6a31ac03f1dc9 0xfc44c464b807e 0x195e01f8fa88c9b 0x3f12330c03f1ea5)))) (q (q (q (w 0xfc7c3466f807e 0x19ce01f893a8ce3 0x3e8a33bc03f1eb1 0xfc064467f807e) (w 0x1a0e01f887e8193 0x3bca34cc03f10dd 0xfc61146ad807e 0x1ace4e9809c807f)) (q (w 0x2eca364c9f714f5 0x264c14346d78502 0x1e34364837f0912 0x188429c88d0850f) (w 0x116a364c5f908fe 0x1644670843519fe 0x2e1c20e837f06fa 0x1b2419985391a7a))) (q (q (w 0x3a22dc78d050e 0xa1c22d859713a6 0x274a143c47f0f1a 0x172c2e28e871702) (w 0xe04583445b850e 0x164c2cb8d2f09ce 0x139a22dc45b08fe 0x212c69845919dc2)) (q (w 0x2a5469746d98246 0x165c352809d14f6 0x172c5c0845b0b2a 0x116e23f85c5050e) (w 0x349419e82df1255 0x1c265288d248ddf 0x1e42387c1691cfd 0x70c38445b18b62))))) (q (q (q (q (w 0x841fe46ef8dde 0xff625e8b668043 0x29ea057c4bf015d 0x351c3124709897a) (w 0x9546fa4711859e 0x1c560618c1c84ab 0x84a38dc06f0355 0x1c8e0e4810918c2)) (q (w 0x150a393c4af1335 0x39c0a047299912 0x1cee0828de08e6b 0x1cfe22080870dd5) (w 0x31ba3a2c1950405 0x1fc01d8017032a 0x4bc0a08207040a 0x1d4e13a86910d6e))) (q (q (w 0x1d660048a3d134d 0xd8a3aec7451cb5 0x1d4e37383650ea6 0x1d8637386b71e01) (w 0x18a41d58a9f0559 0x1a441eb476788de 0x3223b7c1430edb 0x23a41fa47bf9a7a)) (q (w 0x1f1e0dc84048f83 0xc52252c4a51399 0x1c9a3e6c25d0122 0x7945074727862e) (w 0x27ec4ff8bc30556 0x16746bc47cf84be 0x1f8e27187d1881a 0x3ee07b80e901f5)))) (q (q (q (w 0x512408c4f51061 0x3bb42bc47038e06 0x16744298b249077 0x20d43e184e7097a) (w 0x1f0c27380550666 0x2f2a420c3330b2e 0x165c41a83330b42 0x20d2420c47f1082)) (q (w 0x8da41ac8410b2e 0x24aa11bc5a50b2e 0x19643c5484199ae 0x14663ca8518909b) (w 0x26f43cac4cf17d9 0xcc2427c47f0666 0x213e42785cb050e 0x213c426c84d0f01))) (q (q (w 0x143628684fc909f 0x1882429c5a30ef5 0x22c474d485b9a9e 0x160c2bd8a3490bf) (w 0x21962cc8f1e90c3 0x2192433cd611b05 0x1722432c84d106a 0x12f419948699cf6)) (q (w 0x180c5318b0a90df 0x139c697841b083a 0x2134427833310de 0x180c697486f8662) (w 0x213c4268a1d10f7 0x21a243fc3330662 0x2743148b67034a 0x21fc2ca853b121e)))))) (q (q (q (q (q (w 0x213c426833110de 0xcca04ec333106a 0x524426884f10be 0x18a4069862690ff) (w 0x34bc25784d302b6 0x213c1bf85391162 0x2134199833110ca 0x3c3c2f94627877e)) (q (w 0x21944688645068a 0x2134199858510fe 0x21ec31f46278c4e 0x213c31384af10f7) (w 0x213419985850662 0x336472387f08c4f 0x1a340ad82db11ae 0x8540f1890d0ef6))) (q (q (w 0x1ed4434859918a6 0x27dc2c985390b2a 0x219426584d311a2 0xcc414385cb10fe) (w 0x2134313885f02ca 0x161443d8333109e 0x2134198884f0666 0x59c140890c850f)) (q (w 0xa0669786030c92 0x170c0b386050c41 0x2432140c4e70502 0xe0a2e1c1671d4a) (w 0x133c2e186371156 0x27414382810996 0xccc427884d0662 0x139c2078146813b)))) (q (q (q (w 0x17cc34684af0df2 0x1e12140c3bf0282 0x1e0a04ec86f013a 0x2d4204ec09d106a) (w 0x184139428789be 0xcce70c877e8663 0x1fb22e1c4c10c85 0x1b72310c66f0db2)) (q (w 0x49a313c36109be 0x178a337c5cf125a 0x248c20145e3850e 0x15060d48540906b) (w 0x2052426cf290ff5 0x12d4258484f8ca2 0xd840a687ae8963 0xa1a25ac3170686))) (q (q (w 0x31fc1fa4865843e 0x21be19b8e4e90d3 0x3fc2363c6c70805 0x35a43dcd5f1866) (w 0x2aa016c02d0176 0xcec18840d788b2 0x224e16f837090ff 0x297a44bc9770805)) (q (w 0x22662b5865109be 0x334244dc09b04d1 0x2102452c84103d2 0x22ae0f181ef1a0a) (w 0xa6c13880810cc9 0x1b9c3658361052e 0xa1c1eb82230442 0x22d61388664915b))))) (q (q (q (q (w 0x139c32186030f85 0x5943028d0e9173 0x179c2b48762917b 0x230e7528cd08ec7) (w 0x39fa43dc15510f5 0x1bec3a0428f851e 0x39946098532918f 0x1b1e1df86c691bf)) (q (w 0x164c67f8f471119 0x512470c25b02ca 0x235c20148f9877e 0x24162d2877a9207) (w 0xdc00881b71289 0x23ac203814105fe 0x242e1fa86d10e82 0x1bc2486c50b1641))) (q (q (w 0xdca208c4130822 0x127a209c3751a06 0x3a442b1449f8bd2 0x23a2b1c4ed09a6) (w 0x280c04e46f18512 0x12a436d830e9223 0x245e25e833d132a 0x24762538d2b0951)) (q (w 0x1aca48fc9bd09cd 0x1dc2493ca7b08fe 0xa246c84933829a 0x24ee04e83f4926f) (w 0x1fa22aac8970aa9 0x81a44bc7f70576 0x25260b489039206 0x163a4a7c03716e1)))) (q (q (q (w 0x10122c7c1f30c7a 0x87c1014405848e 0x1ddc15f878e8c7b 0x2f7c7b2837692b3) (w 0x2304448496185aa 0x21be165886e92cb 0xbf4460c8c10285 0xd443bf877901ce)) (q (w 0x23024b3c317067a 0x502448c89101ce 0xacc15b831b1d02 0xa1c2b88691016a) (w 0xd6404e83d704e6 0xbf418c86629183 0x3b3a4b5c13d1cd6 0x25ac203839b1cc6))) (q (q (w 0x2741eb867513d6 0x10b4166496b86b2 0x194035896a859b 0xd94460831b056e) (w 0x27426f86dd06c6 0x2b0449748c186b2 0x28124b8c00b020e 0x554276498782aa)) (q (w 0x25c596498989a6 0xdcc13c84129333 0x122c2478bd4933f 0x268e03781ca891f) (w 0x3c624d5c0ad04e5 0x38042a1837f076a 0x182a4d7c25304be 0x11fc3128edf1482)))))))) (q (q (q (q (q (q (w 0x1ce03982a10b32 0x101a4dacdfd1e09 0x391479049bb813a 0x27160618bac9383) (w 0x1ff2392c21f0e49 0x302c5ff49c781f6 0xd1464e48cd919a 0x20d42dc49c9899e)) (q (w 0x3442488d5c906b 0x171404e84070292 0x19040718101011a 0x5842c283450eb6) (w 0x13d4337408d800e 0x2743c4878d0f0e 0x188c2f385c50cdf 0x8ec04681670a76))) (q (q (w 0x2714056825304be 0x2362c985950542 0x179c2c989b50cdd 0x237c11d847f0c4a) (w 0x166412f8253011a 0x3ac40c408d8542 0x3ac3da466f903a 0x19bc07487b911bf)) (q (w 0x1ecc07488168cdf 0x24ec20387430cde 0x2743a0466f813a 0x18ec2308a0c936b) (w 0x12ac386875b0982 0x1c489804b00e6 0xf2a025c9c50212 0x18a431189c31916)))) (q (q (q (w 0x1c8c0f581670352 0x97c08489130096 0xa844e2800704a6 0xf2e226843c8097) (w 0x18a41e585a31a9d 0x97c025847f0c4a 0x12e3bd825d0542 0x168c10981a9135d)) (q (w 0x94c12f8e0100e6 0x72404682a50542 0x7342524073938a 0x1c8e0e281f6894b) (w 0x244e41c821f100d 0x3b7c046854714f5 0x11fc312860b0702 0xc42305c2a104be))) (q (q (w 0xfc453d49cb8086 0x191404681cd19ce 0x2a0a4e7c9c50c16 0x4241e5847f1aca) (w 0x191430189cf0622 0x271412e825f0c86 0x169a4e7c60b0542 0x18a431b8535094a)) (q (w 0x134c468848d0c4a 0x271412f860b139e 0x12c0fc82a1011a 0x19e41e586248a6b) (w 0xf361e689cc8cf3 0x18924e6c4891e25 0xf342d349cf88fe 0x18a45d2853f0706))))) (q (q (q (q (w 0x27344e7863908fe 0xc0c182860b0eb6 0x97c02581f90a6a 0x12e04689c50542) (w 0x273c23f8edf09d5 0x14d60a488cc879b 0x12c29a82a10799 0x372c4f143cd8292)) (q (w 0x12c4e7847f0b22 0x14d612982a104be 0xdc40d485a1135d 0x23412f8e010a6a) (w 0x14d612982a10096 0x22e446884bd08b9 0x97c29a833d08fe 0x1f443ad45358096))) (q (q (w 0x14fe6f6853f0756 0x14fc2608b1d0cdd 0x179c314859d0b42 0x12ac337453f8c4a) (w 0xc4402180510272 0x10e04e840701c6 0x164600381090d1d 0x2a605680a90085)) (q (w 0x33408089cb026d 0x164405480430cde 0x18942f386030a7e 0x16741e680ad0476) (w 0x94c15085350b42 0x9744e2804b04be 0x10341f88d288087 0x270c1be83c708c6)))) (q (q (q (w 0x10e4e2804b0086 0x118c02983f30819 0x19ba054c9c3078e 0x18942f38c8b0b22) (w 0x2b42ce85a10152 0x10c1818305068e 0x12c29a83cd0476 0x97c12e82a1138a)) (q (w 0x2741e680ad0662 0x34cc3c540438a6a 0x137c39b8e450f22 0xa84700851d013a) (w 0x97c29a877b04a6 0x10c039804b0b3a 0x3b543c84043811a 0xb6429d8e008097))) (q (q (w 0x2362fe83d680e7 0x1cc1568bb11d41 0x94c12f816705b2 0x17b44a340738086) (w 0x3364378d568153 0x7341e3cdb10019 0x59c49083371b66 0x389c3a041cd819a)) (q (w 0x67c0948d54879b 0xe8e1d1852e8253 0x25821f9c2db1145 0x18a2297cbdf067a) (w 0x363c3f145359386 0x2e0c4b78fbd15ba 0x58429785a11402 0x203229fc2d5178e)))))) (q (q (q (q (w 0x169440788151132 0x35441b883170b3e 0x179c13f81670452 0xab41558d9502fe) (w 0x22422c8c0c905aa 0x8ec152821300c2 0x179c44c45fd815a 0x20342fe8e411b22)) (q (w 0x1ebc18b81e50b3e 0x354423a8371102a 0x164406482d50452 0x361a23ac80f0fd6) (w 0x36440b38289041e 0x11d406482d502fe 0xed42d185428bfb 0x23cc388827f0c46))) (q (q (w 0x32472082d50456 0x182e0ab8354876b 0x3dbc2cf84fd1f42 0xddc2d183711d6a) (w 0xb5423a85fd076a 0xed62d285910192 0x1d044758f570245 0x1646475867088eb)) (q (w 0x29fc0d1847f0f7d 0xa9406482d50b42 0x19be2fc8c0e8bfb 0x5243bc8965072d) (w 0x387444f81228d1f 0x8ec056877f1eae 0x39042ce81570292 0x1c463bd85fd0192)))) (q (q (w 0x1f0431984af193d 0x1fe42ad88328eb7 0x188c5d385e70eb6 0xc5c7b781a90b3a) (w 0x2f7c1bb857303ea 0x17f4720823b0e22 0x17f63bd80c905aa 0x17f4064847f1a91)) (w 0xbfb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289410566),(7,133605495619790),(16,133055537864839),(18,14496686215),(22,6752269527285920596103),(23,41210936217154976201204749689232228486),(31,1288072927291637782),(33,1121499123834839191),(37,138548934615101),(42,139103053668551),(44,8855473083357954695207),(46,66498447197157976790245524),(56,2877899250978160459782),(57,9298280512273448853676),(58,5050921696969553917388897048010903),(60,13825851535),(61,1139544310682984601),(69,118760209195161),(70,70370891874318),(71,9187451432341821816992),(78,1572993),(79,9298276038911934242894),(80,10183021592041931055122),(81,7969714102104837218440),(84,2454461274771610029127131088437254),(87,133056410919069),(91,1992356458997280227334),(100,136352395354240),(101,72542670448849852262834336),(102,7121285486199264608423),(104,105563586494497),(107,995394484165582994),(117,13651113095330943262770),(124,1824007880823758854),(125,7084400972809869197339),(126,27202970889757340920266758),(133,972892981723054215),(135,119859250954395),(136,105558351282222),(137,8855301932278463569979),(141,824256600089084042),(143,8117553799511946641542),(144,1121524964841447634),(145,157232310468630),(147,3440768),(148,42041886280970012701146392644845707433),(151,157232310435854),(153,8929093428670369226921),(154,14832853209),(157,128650578813027),(159,1859630),(160,157232310468622),(161,157231907782670),(162,1558295504352788506),(163,1504246261309063182),(168,1121502421832769696),(174,1094478076094898315),(175,222104838832168),(182,31131758528153741401669642),(188,14462490573459618586630),(197,39881018525333492020997555954032787478),(199,55012618834602977764950150),(203,891425031574052344718489616454),(213,1504246261309030414),(214,986407079811612875),(216,972892980448223384),(222,16173621263),(223,32038231518424478720802822),(229,1504245711217672206),(230,477901379198506812508768231558),(231,626468692609219500911581560987),(243,66800715464475091397607563),(246,1089990970483851399),(248,66498447071048940483936394),(250,1121515067424448672),(261,7121285486199667286183),(274,139103925969053),(275,4132304886632685076520),(281,6715159840511958048800),(283,13893107889),(284,8634112159971199967296),(295,34456378341592113434738703),(298,101167352160403),(299,8966158071747785162956),(304,38688024574640083901267982),(306,2066283055127843782681),(309,12886179873),(313,70370891841550),(315,297140974715081595626671513649),(318,131953072807985),(320,65285942272292748225888270),(323,576496490189815840),(327,59822521210098784730594229708680224808),(337,70126220951342822276407470),(339,69520023853914703256576147),(350,11437526317883373985814),(356,36269877760486248263516184),(358,8523382169133624426646),(361,16644923521),(366,106115490029721),(368,1121529912375025817),(372,1121523315305160857),(373,75264635255000071962632344),(374,9150449853405433594033),(384,8855306453475109806254),(389,118758464209031),(401,38690238179429178918953002),(403,2029376059480614297610),(408,78623671582742),(409,119859250954267),(410,37478951172067865624117276),(420,563016481593032760),(445,8929061902373466005673),(453,3763460089243790032902),(457,127008090218646),(459,1288061931168702486),(461,576491542320398358),(465,36271648864106050285371436),(468,7416487435122425118868),(474,72542670457860350119247950),(475,128104380047494),(478,576527280542253112),(480,1292566082363932698),(482,120411087560907),(483,846779544417419398),(485,1103514964244193426),(486,576510784042172430),(487,626472924476781960265416843416),(491,3539072),(492,1053957225595887754),(494,2596457948433337581045924848066592),(496,1630361895557636173),(501,104579684157854059401461838),(505,136904768413849),(506,3408000),(508,118760678883485),(510,1139543761464467657),(512,12322906976431257542726),(513,3473536),(514,4722884429266077171738),(515,70370891874326),(516,139102114119840),(517,2878016373705731555334),(520,1837530776011939919),(521,869298094256513184),(533,309519467638708356563268091910),(541,1094498968963309715),(547,1666466566462398514),(551,5132063721736688653471193010454680),(552,562985691509047338),(557,136905372475521),(558,1121529362753642697),(559,118761350373577),(568,4722884455657577693222),(570,837755301188075542),(571,5111781296717240300404234865836184),(572,576524531696156754),(577,115460466196614),(578,14564294809),(583,9335169527061300322457),(586,111829881506892948152139803),(587,544999334170386520),(588,1288059731944095769),(589,76472601740338977031028882),(590,27808651491857247890653210),(591,4722929499351238410332),(592,534854175943384603354314457224),(594,599234314308446429700265574539),(600,8458366497383761163933457907425306),(602,6490881161593364950604284242174008),(603,10552519480646496944142),(608,139103053766856),(611,121510733349021),(614,563016481593065532),(621,12765628834750780792858),(622,139104597401805),(623,3383424),(628,16912490617),(635,61479310120983581885907971940762877992),(637,576493741612089370),(645,16980353241),(646,15705383139),(647,10200997911),(650,1288061932712206361),(652,1116998272919207993),(653,544971292731113504),(661,127008089776263),(663,1121502422638190752),(664,297139463225581012236298698758),(665,1121528813870317752),(666,136904768585912),(671,2776772210429869084333281287749355953058037927),(672,1117024664621465777),(674,74962293209714411527602344),(675,76171514204273410609627340),(682,576519582752784426),(683,4746623636261940145002764738756622),(685,4722848401019082522671),(687,4612194960923368480800),(688,130305953980587),(689,1080978270516912257),(696,576496490458251296),(697,8855306451275415355552),(698,33853944816841031007174696),(699,37480722275684918531293224),(704,8634067138824709456011),(707,842270998598467723),(711,130307833176253),(712,1932164099391881238),(728,16913399937),(734,2213875024314650247182),(736,12215058455),(737,1139544860841803964),(738,139104932995265),(739,130307833077937),(746,576487143736950822),(747,4722830383871055749134),(753,510089331044961604651599527958),(760,576493741612023834),(761,32342160285471891928596494),(762,222109000056931),(763,921139219441970303187357696050),(766,72543186998221261182976128),(767,4464621008333423632416),(771,16644964481),(773,76169447930216686128824481),(783,13355929156955920621615),(784,10552519497145680920598),(787,576496490458316832),(791,2066283061724913541134),(794,508942496047685664),(798,11142342363015744405542),(805,4722884429816101527578),(806,1771099123350495248398),(811,4722911480553876947000),(813,213856219643910),(814,1139543761397424337),(815,136343804387383),(816,8043483048051938164750),(817,213308745809960),(818,34456525915544702910005266),(819,222652312666118),(820,224851335921670),(821,224853617901608),(822,133605361270938),(823,76473745663680669208248497),(824,1288149352677900310),(825,576527279736946744),(826,3547451),(827,62266542601580736218923030),(828,9187568539678109270162),(830,9335169524304802873450),(831,86446239810705904330080278),(833,856725237389638869256136818714),(834,8929264569304701395113),(835,3383583),(839,5940554221999781986326),(840,3547423),(841,216057524879400),(842,869290946692645017),(843,220455571390504),(844,4722911480553876881456),(845,3187043),(846,1139547611231617208),(847,3186983),(848,1103480874954039442),(850,1121522765146996936),(851,3186987),(852,139104530112690),(854,576510784042172438),(857,1035949424827285704),(859,3547439),(860,75262753556496865457176744),(861,3186995),(864,9187577558973267247304),(865,284758853980834193189330411567),(866,100617260425262),(867,4722852930459380867114),(868,1139547611231822045),(869,3547447),(870,1035930179346415643),(871,3383611),(872,3416379),(873,73450729886136376067539078),(874,9187347846801613250732),(875,76473745663667472048791724),(876,10552375365460568571926),(877,136355885244595),(882,8681324441756734285428465414176794),(883,3547457),(884,3187015),(885,3099395317538511470598),(886,218258695880776),(887,626472924439766858985140256943),(888,75264672148490418874843296),(889,3318099),(892,3481935),(893,3514703),(894,11806479192865622130736),(896,13356005721448725102666),(897,1292583126337929242),(899,3514715),(900,139104932815056),(901,118761216123083),(902,986403780672577675),(903,891425033308082321392344514600),(905,133605428519114),(906,118761148833927),(907,3449191),(908,9335147007963584700620),(909,1504246261309030447),(913,71333560175304735051579531),(914,111225787599529898595065903),(915,14020520895449146466411),(916,1080992019109970070),(917,2974031),(918,109412398870107956041179215),(922,1288061931168702478),(924,8929174493463661822102),(925,8080516178031825715357),(926,133604690223254),(927,28110587807869520008265734),(928,3506304),(929,3416435),(930,11142090152090762821673),(935,1292566082363998234),(937,130870942632526845019684878),(938,69520134534379144305860742),(939,599232499111764944048062873734),(940,8486430116046624178323),(942,6125540257300004097690147737665578),(944,8782736489774992637541603795533838),(945,7627097208897392872371151748735037),(946,8356830649921408085532498234933328),(947,75264487744112720610779286),(948,1035949424625959112),(949,562985691509030944),(950,2351232),(951,70370489188366),(952,96718788228419618752167965),(953,96718788444595699669467183),(954,36573880323514957748928556),(970,1139547061408899277),(993,14228791503),(994,990912328639307915),(995,4722848400468722704410),(996,9335146978823103701131),(997,83571004416057),(998,842273747041968275),(999,1094477526070411414),(1000,8154397743114857177230),(1001,102265050898493),(1018,626468388938756412872705859722),(1032,9150638968851158327395),(1043,2066283055127843782678),(1050,576522881690370096),(1053,307042983687456023622700843014),(1054,1414163272303001629),(1056,8929070911222122463402),(1057,1139516821147631786),(1058,84122774159498),(1059,2629919),(1060,8486340029205837258813),(1061,1288079525166710806),(1062,9150512907648506642489),(1063,1135020364452995150),(1064,3449209),(1065,1892398),(1066,1085486271546638536),(1067,3383599),(1068,75264635376620353927921863),(1069,9187577553474769535182),(1070,83022926962826),(1071,139104395919520),(1072,76473450488742895968469198),(1073,3481959),(1074,4722875425365424463904),(1075,16174948367),(1076,576524531696025650),(1077,100617260548153),(1078,9335038908926667669664),(1080,11142297321521979711530),(1081,118760746180743),(1082,11806425149669892284448),(1083,7121285486749557317782),(1084,19646963250823611354791942),(1085,16174522521),(1086,101167352135703),(1087,869297543829495962),(1088,112163474841735),(1089,1288079525166710798),(1090,11142315338119512449038),(1091,1094477525801844870),(1092,282266651374322594358569009170),(1093,11437526296992653131814),(1094,8633923006042299809964),(1095,73148498570856949995421830),(1097,1121502422705283248),(1098,14027399318),(1099,9150449853946866901047),(1100,563013732679901244),(1101,1089987120515678387),(1102,139104596893867),(1103,1292565532004139034),(1104,120409476538522),(1105,136904768422041),(1106,5132063721130307070606631761248429),(1107,626472924366146531820909822121),(1108,106115288629401),(1109,626472922447491476327232839853),(1110,2596430713750923623050349996458016),(1111,1085473625350676640),(1112,132505648308384),(1113,139101174472872),(1114,34456636623030742931537938),(1115,3449143),(1117,102814874558598),(1118,9335174029561348718773),(1119,1842040971433844776),(1120,2914878330061172637728),(1121,9335169527061367193785),(1122,76169447916704787734986908),(1123,2744448),(1124,3099395317540793450536),(1125,121510733422799),(1126,139104932716704),(1127,139102113759385),(1128,16980353224),(1129,1139531664957218976),(1130,4722830383870988599310),(1131,3481903),(1132,316932297315487604913977212942),(1133,1396217593001721878),(1134,1292563883072307222),(1135,916146356987535491015058538524),(1136,1094507213153018030),(1137,869290946961080477),(1138,1139516820342284448),(1139,1139531116342493384),(1140,3416445),(1141,3514655),(1142,136905573728409),(1143,9187573042176412975271),(1144,869293696008708268),(1146,869297544769192109),(1147,1139516821147631770),(1148,12765628834200420999194),(1149,8966153571994233585811),(1150,18136064257745605194104854),(1151,1117024662808698958),(1152,1139547611231699122),(1153,576487143736918030),(1154,1695790),(1155,3416411),(1156,1117024664687747178),(1157,2596413366571885129873384928395282),(1158,1139547061408858329),(1159,1139547611231748312),(1160,101166680899713),(1161,9298239982621621100591),(1162,1139543209829310624),(1163,9335169514414097784986),(1164,9298212941231439749181),(1165,13208413754460270542886),(1166,8117553796211801292946),(1167,14765654220),(1169,3481969),(1170,599232500034115663481835536518),(1171,1121522765012779208),(1172,1116994424628682904),(1173,8929070911221921120426),(1174,3449203),(1175,8634062630277010899082),(1176,139102986346675),(1177,11806492703664504242205),(1178,8486484158686758821927),(1179,616566682086994277461354995879),(1180,136901480038553),(1181,3408064),(1182,102816753819802),(1183,98967926169768),(1184,8633918497494601515146),(1185,1859759),(1186,1918659564040838266886),(1187,32340684347767820887670790),(1188,752171509736661006),(1189,11142315338119445266446),(1190,9150639008432972570679),(1191,32038452888361113923944463),(1192,828762946816860199),(1193,13651153631026661179442),(1194,2973999),(1195,103916399558813),(1196,136349642858551),(1197,133605830647955),(1198,9150639005139001606187),(1199,1089975025887764626),(1201,13208332681418425950255),(1203,9334921799932320071694),(1204,96718788480624496352821280),(1205,1318502717786347765770225310580742),(1206,139104597278781),(1207,1035925232752582790),(1208,8634062628076712738963),(1209,1117027414004408500),(1210,990912328639144083),(1211,3481963),(1212,9335169527061367455956),(1213,11585073225236054728730),(1214,109411771653779054783848495),(1215,3416427),(1216,851282596369686674),(1217,1085473625686335657),(1218,1103514961828012178),(1219,120959769223321),(1220,139102180843673),(1221,102815948431406),(1222,9298086821201158496334),(1223,9335133471322756522158),(1224,120411020452000),(1225,132505916866767),(1226,1139544860908855483),(1227,131945757810735),(1228,981883135527706767),(1229,14020088508102268911676),(1230,9298276039463032750258),(1231,869298094189404320),(1232,9298212923639857995875),(1233,1504245711217672239),(1234,1094495118256455827),(1235,1035943376841785478),(1236,13893181590),(1237,83021718093838),(1238,972894081637777558),(1239,5111783786803820587637561634480296),(1240,7084252354570109820987),(1241,121510129402006),(1242,3506368),(1243,118761349931155),(1244,9335151511563212128460),(1245,105555263963158),(1246,1777868),(1247,115462613680263),(1248,11142914397693721042986),(1249,16711885004),(1251,8043645211177990488091),(1252,139101979762861),(1254,139104932765880),(1255,16712106168),(1256,9298280542513307254996),(1257,14832853192),(1259,76171477315281164759916679),(1260,136903694032953),(1261,1914056233065988110),(1263,8486326530506415587462),(1264,121510196551887),(1266,118761350357152),(1268,1080970025589129376),(1270,1135043461982617789),(1272,58337054090517623562469515),(1273,134156727500975),(1274,74960522106096258303393944),(1275,16174973137),(1277,1094477526070509718),(1278,14497194144),(1279,1094477526070542490),(1280,869297544030929050),(1281,106115221528736),(1282,14765596832),(1283,139104060383445),(1284,1974350),(1285,1080982672120594589),(1288,133605361385622),(1290,133605831188693),(1292,139104597270716),(1294,136905573990569),(1295,14094508182),(1296,100615448576138),(1298,120410617782426),(1299,851278746333962378),(1300,1094498968359362743),(1304,4722848418613416312911),(1305,16711827606),(1306,8634067138824709456076),(1308,130304812941480),(1309,11806479192865420607517),(1311,131955691249870),(1313,869298094524833945),(1316,109963579039878),(1321,8966176068551893532811),(1326,824257699399393415),(1328,139102114029721),(1330,131955691233486),(1334,14497235079),(1337,15975398314778928013338),(1338,1035946675645563080),(1340,1121530463741853896),(1341,16711909584),(1343,8486331036855090659496),(1344,15906570445),(1347,13208413754460270772294),(1348,824256049930616982),(1349,869295345343209638),(1350,101716839465128),(1351,1121529913046130869),(1352,9335174031210683580598),(1355,1139547611231781084),(1356,11585037213481465954351),(1357,76473745663680668939780273),(1358,129207314825421),(1359,1080992019110232231),(1363,9298276039463033012434),(1366,1085473625149415592),(1367,106114683740217),(1372,127008090243279),(1373,96718234826095207838384153),(1376,1053958323832209555),(1379,1085473625619226784),(1381,34456525915544701768908806),(1382,132504104632497),(1384,133605831123122),(1385,1139543212782157992),(1387,12765709907790410670109),(1390,1139540462862344379),(1393,120960976576539),(1395,136905506906317),(1404,101167351095319),(1405,1666466560019808338),(1407,106115557032093),(1408,1666430276203339874),(1409,7505115550093248009750285254524978),(1412,76473745650166570851860680),(1415,1558314196654506013),(1423,37480832969660159670714408),(1424,9335169527061367455961),(1426,1089990971088339142),(1427,139104530219221),(1428,118760544854169),(1432,1378133375638200343),(1434,127007687368839),(1435,1099011915244781735),(1438,134702188298408),(1439,869298093719527577),(1440,65289816507440175504367752),(1441,30829305680793252013359110),(1443,1139516821147566234),(1445,8929066404872709161106),(1450,1058449279075721355),(1452,10268893322),(1453,132505916833952),(1455,70729097265498520244568235),(1458,16175038624),(1459,133055538405577),(1460,1089998118048170185),(1461,136905372696736),(1463,1094477526137757862),(1465,32038452901873012317683722),(1467,1121502422705299632),(1468,1139544862318362829),(1471,9298280542513307295960),(1474,136901614207129),(1475,1121523865061171353),(1476,96718788498638895130804256),(1477,11806479192865622065184),(1478,284744042610167870445854998534),(1480,1139539913106481325),(1481,1139547609687875765),(1482,626471715514145429128184512692),(1483,1135044011537080521),(1488,10403111055),(1489,1121523865061089449),(1491,1139547611231748280),(1493,623997044361407791259610415304),(1494,842273747645841542),(1495,842273747646120104),(1497,9335174031209408135340),(1498,139104597278893),(1501,130306826453197),(1503,869295894427836569),(1505,1094478076094898330),(1508,73450729886136926427553966),(1509,9335174029561080512725),(1510,1139544861915488429),(1511,626472622208523650901095186612),(1512,1121530462131069129),(1516,747804643539490373091471999016),(1517,13208413748962376736809),(1518,120409073868934),(1519,1121502422705299616),(1522,1121529913046376658),(1523,136905506963669),(1524,1094477525197996179),(1525,17531416866987303042629638),(1526,9335169527061703000269),(1527,130306356682952),(1528,626472622208523650349258932396),(1529,111225898316026437949849648),(1530,1094493470600011923),(1533,1139547609419415733),(1534,139104932831449),(1535,139104932724896),(1537,1139544311153000629),(1538,1139544312226742453),(1542,1121523315305357481),(1543,9335151511563211866289),(1544,106115490054193),(1546,76171514204247570341306537),(1547,131953543487662),(1552,13288808598),(1554,1058448728716075162),(1558,11806479223652350337056),(1559,1747432393037717551),(1560,222657211752454),(1561,14832697501),(1562,1819489987075645487),(1563,102816485294234),(1564,139104060350652),(1565,9298276039463033053394),(1567,34457448275268036261675048),(1569,106115020071065),(1570,1094478076094660755),(1572,139102986313901),(1573,1121529913046163637),(1576,103366643761299),(1577,1288079523354746894),(1580,1121523865061097589),(1583,986407629500252314),(1585,1053939631262097546),(1586,8966135548799832473746),(1587,130304208887976),(1589,133605831172274),(1590,133605831172277),(1592,8966135553747634798738),(1593,8929066404873044705419),(1595,73147133372170714242826386),(1598,164380478373928),(1601,11437499272096421175334),(1602,9335137972173470589105),(1603,1085473625619234989),(1610,1135009371148263485),(1613,118761148645533),(1616,8634058074443668545626),(1619,13824811023),(1621,576504186167099414),(1624,129207314784410),(1625,134156727894235),(1626,927843788289327131),(1631,927847080649941007),(1632,164378196393990),(1633,17531121683048928624328710),(1634,990912328639283375),(1637,6936818041062713081990),(1638,133055739748507),(1639,76473708734137883092770989),(1640,9335169527061367193780),(1641,9298276039463032791218),(1642,986407078938722451),(1644,76473487157030168680571050),(1645,9335151508261589835914),(1650,9187573047675716051094),(1651,1080994218401956011),(1652,923341288442667156),(1653,8966153560996902494342),(1654,55919534564749182701256838),(1657,73146948904731627220058258),(1658,106115288719532),(1661,138554706436213),(1663,1974499),(1664,9298140916629864972444),(1666,1139547611231781052),(1667,8486321992267675230262),(1668,869297544769216672),(1671,9335151511563211866284),(1672,1135028616763613340),(1673,1135026966354985116),(1674,1121502421899878560),(1677,9187577558973266985127),(1678,623997044361407791257462669479),(1679,13577348635934797389872),(1682,1139516821147680944),(1683,9187564045973885362352),(1686,1139547610761617589),(1687,132505916866772),(1690,599232500292505204447992463560),(1691,1121524415823773900),(1692,9187347846252058771629),(1693,9335174031208804188328),(1694,1121523865061171383),(1695,869295345141883040),(1696,599232499849648223295100059798),(1697,134704335896755),(1698,9298212923638247186507),(1703,1049465171511754958),(1704,1139516820946280621),(1705,9334921797192266408104),(1706,8929061902373466046630),(1711,132504641339545),(1713,136902151209113),(1714,136903292166328),(1715,1121502422637977753),(1716,819740898048262171),(1717,120407261946010),(1718,120960843374752),(1719,13960315040),(1721,927841582420713487),(1722,9150688559029829476539),(1725,73146875099735434166681735),(1726,102265051635847),(1728,13208386729564038815782),(1729,1974318),(1730,1139516820879220912),(1733,599232499111769452597506064552),(1737,896344757853309730557782392874),(1739,9298276032309361516649),(1741,1823999081979174918),(1742,76171514204269011489185942),(1744,9150639029324163661929),(1746,13355924648408021327914),(1747,1117027414004105366),(1749,4612208486017445404701),(1751,9187564022332975931565),(1752,103366643605651),(1753,8633945524040772264110),(1754,1139540462795235515),(1755,9335137998014544093371),(1756,9335137998014611202235),(1757,101167352135833),(1759,1139543211641364653),(1761,9335169527061702738093),(1763,465521978879489530049099808910),(1764,869297544769167533),(1768,9150404784419448447030),(1769,1121502422705234089),(1773,6715403041492127555638),(1774,133605361385607),(1775,1058466323049701515),(1777,1094478076094898346),(1778,1094477526137757831),(1779,6899911046515666509959),(1780,76473708765672976156090523),(1781,5132063722038993922395282962063532),(1782,136903225057464),(1784,626472622208523650349258932401),(1785,120410617364555),(1790,9187568552321285021865),(1791,101167352037511),(1792,9298280542513306992820),(1793,9298280542513239957673),(1795,106114684625049),(1796,11437499272096421175318),(1797,1139513522210095258),(1798,133605361016971),(1801,102261762416683),(1802,126447528566823),(1803,126456051392551),(1804,119857236893723),(1807,102265051111451),(1809,15385066493217537122333),(1810,1139516820879220896),(1813,133605360877718),(1815,133605361328329),(1817,6125438744705404038538038238920710),(1820,8966176069101918019757),(1821,96718788444595699669393440),(1822,11806492703664571342873),(1824,1121502422369714342),(1825,106115490054177),(1826,131954280636463),(1829,109412398870107956040917039),(1830,121510598779033),(1832,8965986917367544127627),(1834,124806113878154),(1835,10847144907794660253719),(1838,13208337187768711438383),(1840,1914089222441812010),(1844,1121529912375124149),(1845,213858702778378),(1846,119311039062169),(1847,1135026965348057115),(1849,120960776306895),(1850,162181455118376),(1852,1139547611231649980),(1854,13872496542763753201720),(1855,891425031574052344718489354278),(1857,767614100285683728870908674075),(1858,16624648692778191305195530),(1862,1121528812058255520),(1863,136903157973152),(1864,136903157612701),(1865,222654258888719),(1866,950361788171845811),(1867,1918673077040220094479),(1870,136905573802137),(1871,1121531012155121824),(1872,623997044361407791257462661287),(1873,3732416491815269635043421132816416),(1874,139104060121269),(1875,626472924366146514227314466984),(1876,1139544311555612853),(1877,13429788193594314154028),(1878,936862535235256395),(1879,15053101672080754696236),(1880,1010267275345448851108805279782),(1881,7261399777570449922909246547361830),(1882,103916131229862),(1883,33853944816850376856051752),(1885,10551947481162623344672),(1886,2398310943704054120463),(1888,101167352037399),(1889,75264524470952838343073969),(1891,9150404801458388541468),(1892,76169411027718040785748122),(1894,129205167022126),(1896,27203745788116975902408719),(1897,950362888019001491),(1898,85770296107069),(1901,106114953125934),(1902,102816485367922),(1905,842267148361449518),(1907,4908922536848503224489126426689708),(1908,136351656190009),(1909,1080983767806246939),(1923,119857237680263),(1928,837769592356388891),(1930,198465539989514),(1935,13825851407),(1937,8154420235271450837128),(1938,1094478076094881946),(1941,1139540462795194525),(1942,1139547610493157490),(1943,9003105606937009922230),(1944,108203104088588605979025455),(1946,1139543762806513837),(1947,9335142504910961410216),(1949,7626800101776696917023053826572344),(1951,8486430115488344629263),(1952,128655343083563),(1953,9335151511563211907253),(1957,8855491099955487432747),(1958,37782879876059934501347342),(1959,927843781712404495),(1962,837769596718465051),(1965,8892199941072504553632),(1966,1139543209829400749),(1968,1139547609419407541),(1974,9298240005716868702286),(1979,8965959893569615552647),(1980,8486448143090188738710),(1985,14630215707),(1986,14631256091),(1990,8966135552648190288023),(1992,9298212957725321977899),(2000,9335174031210079256727),(2003,76473745663680668939780263),(2005,69520355917831526730317998),(2008,76471679376112044857458838),(2009,1080994214576505000),(2010,981886983817609243),(2025,9334921796641973665952),(2031,73148720008353628869181578),(2034,85770296336475),(2038,114362900807833),(2039,10470228001),(2040,132505916407961),(2046,8486484144393913065499),(2047,139102919458976),(2048,106114751733806),(2049,1925166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x188e0ab835117bd 0x1e0a065c0cb06ed 0x2e8a1dac3b50bfa 0xab42fec1a308fe) (w 0x13f47d0471185a2 0x1d6e5d385370b3a 0x1ebc65a874f072d 0xc5c1a8875b0fd6)) (q (w 0x6a41bb83710292 0x39046aa823b174e 0x58c38880ad0bfa 0x182c1b8471185a2) (w 0x58c0bf819f0196 0x1fca305c2d102c2 0x55c3c886510d1e 0xab4720823b015a))) (q (q (w 0xb4438883b50c16 0x1a3e427880e8c17 0x122434787c30ac5 0x1c4430581f5118a) (w 0x181c1688163076a 0x181c1da4489876a 0x15cc49b8eb48ac7 0x168469d8d8a8ae7)) (q (w 0x12243c182d5131e 0x18147a1460b8ac6 0x3544388c1670d1f 0x1224305859f05aa) (w 0x1e2c32887910ac6 0x193c3c743b5876a 0xed22b1c7910913 0x1cd43bc43b58b2e)))) (q (q (q (w 0xed61da87828c17 0x2f7c1bb8ec31559 0x13ea3a7c2d5115e 0x26ba3adc40715f2) (w 0x2ddc7d58bc9182a 0x33415447bf85aa 0xb546e488770086 0x3242d288fe819b)) (q (w 0x4323e0c3b5019a 0x2f0c47d87e3897a 0x7140f488c30c8a 0x213e30380c8838b) (w 0x3904437c0430559 0x144c6ce487785aa 0x1e0a448c2d51d42 0x34940f781e30a7e))) (q (q (w 0x1f0402188911f62 0xed4427887705aa 0x223419e8d1c8a7f 0x1e0c2ce85a11b66) (w 0xb543e0853f11ea 0x14fe1da884f10ee 0x97c47a847f11dd 0x213c16a88770a7e)) (q (w 0x33fc7c6453f876a 0x23bc2e280730556 0xed429f8daf10ee 0x37f40e647c185aa) (w 0x1cc6f382ab0f82 0xb542e288771b5e 0x4320e6c53f076a 0x12945d78e0b054e))))) (q (q (q (q (w 0x36e42bd898302ce 0xa9e643833d1b6e 0x1e440e684890191 0xed40ab82a70913) (w 0x2232153c53f0b2a 0x122419e8983175e 0x14fc1da8c87054e 0x8b46928488854f)) (q (w 0xa9e29f83b5054e 0xb441658f370a7d 0x158c06442a7854e 0x2b1c0e682a70597) (w 0x2232153c53f076a 0x35d44218fab038a 0x177c568899d044a 0x16542cc8cff1b66))) (q (q (w 0x734153825f0b26 0x27ea0e2c3b50a7e 0x3dda014c02b0052 0x7946d840238046) (w 0x30c4404402b8f9a 0x73605681231c1a 0x2540158e551451 0x1b4a0f2c00b0f9a)) (q (w 0x1f3c4ad89430a2e 0x97c00481e5055e 0xc5c65388d883cb 0x203c3fd8de3043e) (w 0x1dec27e859d0aca 0x71404e89430a2e 0xaac15881691412 0x11ba153c25f055e)))) (q (q (q (w 0xa41a289d70c3a 0x6842ef828502ce 0xed612f82af0556 0x220432284d71e0d) (w 0x10d430e82f1133a 0x38e463385a70e2a 0x6240b383b51bc6 0xabc0d087cf0052)) (q (w 0xaac2ef82851452 0x36ac3d7402984be 0xd1440487fb102a 0x57408081090b42) (w 0xa400686d302ce 0x1f3c0f28a09038a 0x28a421082af0342 0xa9c2ef82850bce))) (q (q (w 0x2052014c25f0556 0x1ebc1a288091b56 0x378c0b388bb17ba 0x8440c285a50222) (w 0x179c142802903f2 0xa9c51485df0842 0xabc15587cf0342 0x3792014c25f038a)) (q (w 0x202425a8bdd0562 0x1a2434384b10dba 0x1ebc40a814d0246 0x38c18b809d0ff6) (w 0xd1412f83431d92 0x1032088c1c502ca 0xa9e23281a18f86 0x30c006804f008e)))))) (q (q (q (q (q (w 0x168427e8a2915a2 0x2b40f281110b3a 0xd1412f83431d92 0x632088c1c502ca) (w 0xa2475a89f3166e 0x16740c542f182c6 0x2744a184fd0ef6 0x159c0d085a68317)) (q (w 0x177c23286390f92 0x344354818b1452 0x404027804706ae 0x44418b80ad038a) (w 0x38c12f82f11412 0x3401480bf060e 0x2b4415340d183ca 0x72427e85a71452))) (q (q (w 0x34024805114a6 0xa40f280d113fe 0x2f62024c25f1412 0x27fc0d981cd0d46) (w 0x984091806901c6 0x1b740a7868710ae 0xac416b835f0f36 0x87c0c8818316de)) (q (w 0x203c3fd8167001a 0x140c2d185a10ef6 0x27414682f10092 0x2b40f2825f038a) (w 0x28240148111062e 0xf1a024c0290186 0xa4024815d0186 0x1260b28cd88053)))) (q (q (q (w 0x34625e89bd1a5d 0x44667380490b19 0x62e1bf86030b85 0xb640d0c86f0551) (w 0x6143bd41cd8302 0x13ac32e8ffe830b 0xa9e10f8f4a84c3 0x272178c5f90bb9)) (q (w 0x1664470435f88b6 0xe061c08718876b 0x2e221e3c4c517d9 0x196471d445b8ca6) (w 0x12c600487548913 0x1fd225ac7c50b01 0xf240e744c58016 0x135e1bf8768839f))) (q (q (w 0x22aa1eec65107b9 0x1244247451783d6 0x446088858a891f 0x1d229fc6550d31) (w 0x19443b240758922 0x159e1a288a48acb 0xcc2252cb550949 0x2741b14331813a)) (q (w 0x1a1c36e836386b2 0x195432b4581825e 0x127e327849e8b17 0x3cea2c6c2cf1d4d) (w 0x3043ac45c39212 0x159e0b285668c07 0x13f2327c4871bb9 0x12f478346538a6e))))) (q (q (q (q (w 0x161e08485868caf 0x196662181530825 0x19762a989550411 0x34234cc15709d5) (w 0x1a8e51a80d1885a 0xf1c0e283fb097a 0x32425e84e88d53 0x34443044e98f1e)) (q (w 0x2b740e283fb0b06 0x28d2068c2cb09d2 0x333c4e488430db6 0x7141fd816718ce) (w 0xb2c2748add132a 0x94c105811a8e33 0x2f3c6f8420b931e 0xb440068d251bca))) (q (q (w 0x41c068820b0e32 0xb2c19e89170212 0x28d421d8bec81a3 0x164c354420b923a) (w 0x82c21a82cb109e 0x213c2ca859309fa 0x7141fd815701a2 0x28d2068c4e90596)) (q (w 0x2d6c20d84490b26 0x1b6c154420b9ffe 0xb4469f863f0196 0x29940b383f110da) (w 0x3894502820b083e 0xfec7ff88d309d6 0x34427482cb038a 0x314c0ab87788197)))) (q (q (q (w 0x68c54540d18292 0x155c0b385c90476 0x1fb418b834f06d6 0x26f42c18add0c8a) (w 0x2c9c3bd89f71a5e 0x3c67f85991d52 0xfec40d881d0b26 0x55c0a480cb038a)) (q (w 0x2b44b344498596 0x68c54582ad0476 0xda41b585450b92 0x3c273864508fa) (w 0x7141fd82cb0196 0x2434074828088fb 0x71423e882f0f72 0x112416581570292))) (q (q (w 0x26f4140447d8caa 0x13a641787b901d2 0x160c274800f123d 0x32c0e283fb08fa) (w 0x112416581570292 0x10bc42a447d8caa 0x138c20d8d2f09d2 0x52423e841d09ca)) (q (w 0xfec32a844902ae 0xb4c32a878b038a 0x35043018a208837 0x4cc03c81d100a6) (w 0xb444c1833d021e 0xb4c1ea859502c6 0x17c06581c507f6 0x106c2e58f350f2a))))))) (q (q (q (q (q (q (w 0x362a029c1570596 0x17e1a5833d06d2 0x362c53f8c8506e1 0x166402f8f3519ea) (w 0x126a02fc2cb0b2a 0x1664301805f175e 0x55c06581c507f6 0x14c2ca82cb1e6a)) (q (w 0x4ba029c41b0b96 0x14c3c5405f815a 0x342029c78f0caa 0x32c3c280530eda) (w 0x32e1a58c0280a7 0x324068c5990c0d 0x714029806f0ef6 0x22bc7e9856280a7))) (q (q (w 0x24542b1410f80a6 0x3243038053021e 0x1eec32a87b680a7 0x1fcc32a87f68193) (w 0x14c16a8128821f 0x83c11a412982c6 0xb540d08d25033e 0x5fc3bd413380a6)) (q (w 0x14dc5d3868483a3 0x4a4165c05305aa 0x144c02187668253 0x11fc099862911ea) (w 0x14c16a81a10f22 0x144c6c541338ca2 0x6a46aa81671aa2 0x11fc3148f610d3a)))) (q (q (q (w 0xb46099805305aa 0xb546aa85f9139d 0x17f41eac0531b0a 0x2ddc6c2834f02ce) (w 0x1e44029813305a2 0x3412099c78b0ca2 0x35446aa83711f66 0xb540b28161069e)) (q (w 0x1632168c05310ee 0x106e02981630b46 0xddc0f5857302cd 0x10760298bdf05aa) (w 0x14c20e847f03e9 0x39c194875a883b 0x55c16a87790f22 0x14c099841d0292))) (q (q (w 0x394470044498efe 0x36cc006851302ce 0x1e247a6878512e2 0x6240c181c507f6) (w 0x14c16a81a1030e 0x1dec653859b0f22 0x5240e283fb0ef2 0x6840c3841d02ae)) (q (w 0x60e02982d50892 0x6260298d390d71 0x112402980cd0f7d 0x17f40c440cd8306) (w 0x11240d080cd06d6 0x33602982d5083a 0x1dec65381331355 0xd3c0b3817f0292))))) (q (q (q (q (w 0xddc1ea8d8516ee 0x14c16a80cd1a4a 0x19820c1c1c507f6 0x1d5c492809718be) (w 0x329c3bf81830556 0x2e8c0c0877b091a 0x59c7d381a302fe 0x34941a7814907aa)) (q (w 0xb545bb83771b0a 0x14c06686230266 0x362a0c0c1c507f6 0x4a42c681671aa2) (w 0x60e02982d51536 0x2d1c4b786570c89 0x59c49f8d5103de 0xcf468d819f0c0a))) (q (q (w 0xb540c081830342 0x60602980cd0c46 0x191427085130c51 0xcf40cf81871f66) (w 0x14c16a81a10a5e 0x240a0c1c181019a 0x85409983fb194e 0x4ce0b481c50ef6)) (q (w 0x4a409982d10469 0x59a099c0cd0306 0x4a40998d510836 0x33402982d50306) (w 0xd3c16581668253 0x4a45bb8d851a4a 0x14c16a80cd0302 0x14a094c599019b)))) (q (q (q (w 0x32aa099c0cd0e9e 0xd7c0a481c5015a 0x4cc116877b00a6 0x25241564181819a) (w 0x8b43bd8ca70302 0xb540e283fb042a 0x606066805306be 0x3342e28daf00e5)) (q (w 0x14e4493407380a6 0x7cc0e283fb0b92 0x9ec0ab807306aa 0x4cc0c08b770b8a) (w 0x18a2039c053019a 0xb5403984e50b7e 0x1654066813300a6 0x11fc69e4073819a))) (q (q (w 0xa244e7413380a6 0x334099853b02ce 0x14c16a818116ee 0x5840948a7e8267) (w 0x33403985950266 0x1e12029c05305aa 0x17ec42c4073877e 0x4a647589b4819b)) (q (w 0x4ce3ce80b10fb5 0x6063cb82c70fed 0x23e20c1c2bf0779 0xf0425b418781ee) (w 0x7340b341899c32 0x12dc7da81408347 0x10e413185e4838b 0x67e0cf8a88839b)))))) (q (q (q (q (q (w 0x2b2a131cd451041 0xa2614e829b04de 0xb2e03780b1025d 0x2a5a168c907030d) (w 0x1f5216ace791472 0xaec41b4355912e 0x25aa1eac7e11006 0x7cc54b42218442)) (q (w 0xaec22d41f39cf2 0x51a20ec81f0837 0x1bc40744498e56 0x123647581c488fb) (w 0x119a25bc9990fa1 0x1ba438e405580aa 0x13a6439800c89cb 0x10d453683d3023d))) (q (q (w 0x9f42b8411f8e26 0xbec01d8b728a27 0x4146b5452f85fa 0x14ee4678fee8a6f) (w 0x15160b3834b05b9 0x133c0078b671add 0x14ec2abc8d1097a 0x3a7c324453b89a6)) (q (w 0x1f7c4b488308ae7 0x2fcc402458d9002 0x16fe04e88030ffe 0x17f626784cb1a6d) (w 0x2c92301cd050f19 0x341426588d10756 0x312425e81eb03de 0x1eb471187fa8c0b)))) (q (q (q (w 0x188e04e828707ea 0x194604e82871001 0x223c056809d0bc5 0x133c7ef859f0016) (w 0xa1c3fe45e3897a 0x188c3284655813a 0x195426984af0bc6 0x13bc0a4836d097a)) (q (w 0xac41c7838d0722 0x2c9431488d1074e 0x7bc10a8d050c0a 0x12f426581e303d6) (w 0x10242ab41e39892 0x3c668438f899e 0x74017439182ca 0xe344d485410772))) (q (q (w 0x58446883910b42 0x56427184bd03de 0x31240f1822f071e 0x78c668401d83d6) (w 0xbe0b281ef03d6 0x740178237001d 0x51a00ecc49097a 0xa0c06c402f877e)) (q (w 0x2454303423781be 0x17e450e438f82ce 0xee624885328723 0x25ea204c1b90be1) (w 0x1a243688e09155e 0x1df2271c68b116e 0xae43fe453380a6 0x391410345418f3a))))) (q (q (q (q (w 0x178e78887da8aaf 0x2741b0848907a9 0x2ed41e58a328c0b 0x7a4186804318a2) (w 0x13a2311c3450c8a 0x188c0848b091386 0x31442c28b911392 0xd1432281e90622)) (q (w 0x14c05689ba89d3 0x25cc27581491b4e 0x38c5da816509d2 0xd1432281e90622) (w 0x15423184b689d3 0x132c21e89c91366 0xd146288311061a 0x13a426984bd03d2))) (q (q (w 0x118e27484cb0f86 0x12c402ac3cb00a9 0x16944e184e9097a 0x5942318cd10c82) (w 0x12c64e485a1068a 0x270c258802b00a9 0x5942318cd10c82 0x13a425e83451392)) (q (w 0x71c2528fde8057 0x12f41a289c90afe 0x78c391405589d2 0xd144e480411386) (w 0x83c30e81a08083 0x10402d81f703c6 0x19042d381c30622 0xd144e4816519a2)))) (q (q (q (w 0xac02a84e909a6 0xc44628810c8083 0x371c1528f7880b7 0x11c18685a70426) (w 0x314421e805b0622 0x1040f781e90996 0x134c25e80550056 0x2da2015c34509d2)) (q (w 0x272401588d1137a 0x349a015c4e9097a 0x78c26588d113ee 0xac6e185851386) (w 0xae1a289c909d2 0x7a432284d30fc5 0x378c0ae8bc303ca 0x1dda015c3450056))) (q (q (w 0x246754041829e 0xf7c1f2854e80ab 0x6740ca850680b7 0x39e436b869c829f) (w 0x10bc23d846a82bb 0x71e7978624833b 0x7be3f884f50fdd 0x21c20fbcd070fbd)) (q (w 0x1aac0e0420f8372 0xf7e4438c24854b 0x1baa0aec1f302b9 0x108c6d2803b070e) (w 0x72c02d839d084e 0xbc51884f509b6 0x100c4bb86f9077e 0x3912017c7410e0e)))))))) (q (q (q (q (q (q (q (w 0x147c798405b8832 0x108e19b8f24873b 0x1dda0d7c1af076d 0x14c3c043b790f6) (w 0x11ee10a828688c7 0x129622d88471095 0x1c52258c0091af5 0x30c4df44b788fe)) (q (w 0x15fe029826a89d3 0x26f2311cc3b14d9 0x39b42754651953a 0x3a4c2fa465589da) (w 0x17d60dc888510e2 0x1a6c74988d509f1 0x86410e866302be 0x13e60dc8e4b0bea))) (q (q (w 0x17d619e8ed30935 0x29d232bc47f09dd 0x334233445f88be 0x2372066c9c30706) (w 0x19860588499057e 0x25f4104816b163d 0x235c2598321064a 0x1a342f9818912fe)) (q (w 0x6e475d806f0d12 0x1244045432581da 0x357c4e98ff08967 0x12ec74689d28be7) (w 0x20c0a2468596d6 0x1d0438380f1080e 0x1aa617b8aca8d37 0xa621f2c3e50aed)))) (q (q (q (w 0x1b2c058840705ee 0x204660457787ae 0x1ae60ac86548d57 0x1260e1802b0091) (w 0x101c31382f70735 0x261a0e1c359013a 0x5647f646d789a6 0x12ac39383108db7)) (q (w 0x1c042a883bb0366 0x10942e946e98ad6 0x1cc432d86ed0486 0x16b42bc8b1f0e5e) (w 0xe400a81df0336 0x360410485d50742 0x100c43183d70d6e 0x15541f183f50e86))) (q (q (w 0x14c227424389ea 0xca619484cc884b 0x117a227c5e91131 0x264c2738d2f085e) (w 0x1bae46384008af3 0x17f60ae85fd121d 0x13aa376ce2f13a5 0x13d439646f989a6)) (q (w 0x2a045ca81108e33 0x2b744ca83cf1726 0x319c18843cf80a6 0x26a40628f071cd2) (w 0x3c682839117ea 0x1c8e25e833d00a6 0x312376c6ed001d 0xff420f47279afa))))) (q (q (q (q (w 0x13f21f7c3ef0a8e 0x17e45d981c7179a 0x71e73480530bfa 0x25dc320856912f9) (w 0x136c24e8705062e 0x1e321fec1b9077e 0x7ec17d449d9522 0xc8a2a3c2471906)) (q (w 0x91427c43238372 0x1adc4bb8247047a 0x8f61eb84030646 0x21a2122cc6b0f19) (w 0x1016123840515c6 0x27d227ccdeb1a1d 0x14c1b983750a2e 0x198228bc165067a))) (q (q (w 0x1ddc3bc878f01d2 0x3dc33047058f0a 0x14c3ef81570f6a 0x142c5b24661813a) (w 0x91c330850b90be 0x198604e80530fbe 0x12f42cb820b10bd 0x57439188d08417)) (q (w 0x358c45e847f1256 0x1c8e029833d044a 0x59c28b84810039 0xdd4420825b034a) (w 0x3d0419e884306e6 0x760d9809d00a6 0xcdc1b982df0ac5 0x3d6c04e425b813a)))) (q (q (q (w 0x96c2b182e50b62 0x16c228bc01d013a 0xddc00e825b159a 0x1aca00ec09d0a2e) (w 0x8fc4a3425b8b2a 0x7470945178492 0x1c8c04e401d8f12 0x27416f83008d67)) (q (w 0x6cc35985b08603 0x1e240dc877f0c0e 0x1cae0ac87768d67 0x22dc14c815912b1) (w 0x8ec07181230d16 0x2744218b470b8a 0xd7c2b1468b8292 0x6cc7a0868b0e5b))) (q (q (w 0x272345c6b3003a 0x7c01846b38a66 0xc623480dd0752 0x1a2c06ec0b10e55) (w 0x7604e801d0d66 0x171402987050ef9 0x286404e815702b2 0x2a341b9468b8476)) (q (w 0x8c41178b3d0d16 0x16c4117c72d013a 0x1c1644d81b08d17 0x181c3378d6308fe) (w 0x2740298c0f04fe 0x712117c68b045e 0x3b9a345c333113e 0x27402982670ace)))))) (q (q (q (q (q (w 0x36c4519456784f2 0x99c134889b0ace 0x159e13c809d00a6 0x13846338723038d) (w 0x1c8e1728e791a0a 0x1aca395c09d0c0e 0x165c65387770c5e 0x9e40ac85670e56)) (q (w 0xdd41b881490562 0x8bc11d81f9013a 0x158c1af85b0845f 0x159e1c28eac8ac7) (w 0x23f2117c22f0ac5 0x1df43bc877f01ce 0xbc2395c09d00a6 0x194e3038ba70ca6))) (q (q (w 0x26c13d826706d2 0x14c117833d1302 0x3454303472f813a 0x16c41a781670e5e) (w 0x1cbe117827b013a 0x99c04d865302cd 0x9ec029833d1302 0x1cbc0f5809d06ce)) (q (w 0x209a04dc5b1045e 0x12f4254436781d2 0x16542cb80548ca7 0xcf413389810126) (w 0x2742b1809b00a6 0x1e3204dc22f04f6 0x2c43cb422f99a6 0x158e2f2878c84cf)))) (q (q (q (w 0x22322f2c33d1119 0x11242a9472f9e6a 0x8244aa85508893 0xbba398c17309ea) (w 0xdd41b882ef82b2 0x17143a7c09d00a6 0x30145568c05013a 0x28640074755813a)) (q (w 0x2740b386010196 0x28241fd87550b0a 0x2b4c39640cb8e5a 0x190c14283708c03) (w 0x1e823aac72d013a 0x3dc1fe867d0cc2 0x27439685c50b52 0xafc36143fd9412))) (q (q (w 0x206440f88170f3a 0x171402983fd0fb6 0xff62b4809d0e5a 0x1f543f78f4f0e61) (w 0x1b6c1fe888d0fe2 0x132c31b89f70b2a 0x14c3aa84af097a 0x26c00e81f9013a)) (q (w 0x16142b48a0907f6 0x1e34300872d0b06 0x25f43c243fd8196 0x814357897f0f12) (w 0x28241fd801d194e 0x18061fe82150ad2 0x1dfa31bc4bd123d 0x171c44686370c02))))) (q (q (q (q (w 0x7e42c2858307fa 0x1ad21fec72d0136 0x329c102848d891a 0xdcc1b88149042a) (w 0x89425e86091d4a 0x743228c390c82 0x1cbc50483fb0b8a 0x2740fc809b0e5a)) (q (w 0x1cb445980cb07fa 0x14f42e440cb813a 0x132c2c788d113ee 0x27439680cb0462) (w 0x132e2ca87ee87fb 0x3d3c1df865d02e6 0x14c3f887d50fda 0x28241fd801d013a))) (q (q (w 0x13b40a481888a7b 0x1e2403984488b07 0x14f40378583081e 0xcf418b8a09003a) (w 0x18fc2b4809d06a2 0x1aca224c72d07fa 0xc943f7453d82e6 0x24d429e87dd1046)) (q (w 0x1de40a4848d0412 0x16a400e805316b6 0xd4403785950c56 0x1cb41fe809d067a) (w 0xa043f843259412 0x82449a83330312 0x281c42f8149091a 0x18e42ca806f064a)))) (q (q (q (w 0x282400e80530892 0x1cb41a8833d062e 0xb2c3594189813a 0x82435a88eb0eee) (w 0xa0604e81590292 0x132c2de85950d99 0x1acc0b987770162 0x82c0ac806f0502)) (q (w 0xc5c19e83510312 0x1cb4504801d013a 0x27411883748313 0xa040298e168463) (w 0x32c0c48231013a 0x165400e8a0900de 0x32c17286068197 0x1a2a0c4c09d06e2))) (q (q (w 0x8c600e877f048e 0x23dc24d85f5136d 0x19342d787e08503 0x1e3414083330462) (w 0x12f4270874f0e46 0x14c2b486451d4a 0xdc4065809b003a 0xdd411281890292)) (q (w 0x18741404231813a 0x7a444e89291b6a 0x8940298843111a 0x1cc3c142cb813a) (w 0x1e1c4bf85a10aa6 0x1ce00e81c50d12 0x169c58483a70545 0x14042738e731502))))))) (q (q (q (q (q (q (w 0x1c8c0c5861d0c36 0x286432282850e9e 0x2741ba8371097a 0x8240b980728547) (w 0x71434688d70f12 0x52400e82310d66 0x56416582a3044a 0x26c04e837106ea)) (q (w 0x1ce0fc80cb0312 0x390a0c4cb5f1085 0x91c14c812f0562 0x19bc3c9878d0162) (w 0x3243d587a91ac6 0x50a064c09d00a6 0x52c3cb414381ce 0x50c0878d63025e))) (q (q (w 0x358c1334143813a 0x274029810f0faa 0x3fbc173838e821f 0x5241b981a5050a) (w 0x1ad4475809d0e6a 0x43c00e8215040a 0x32c60780c90286 0x1ad447586b1116e)) (q (w 0x62400e8215040a 0x8940fc809b00e6 0x32c3034073813a 0x43e06585b08193) (w 0x14345d3407380e6 0x91c6b441439202 0x27402982ff05f6 0x11fc606414b8f1a)))) (q (q (q (w 0xd2c1a78167013a 0x62604e8073021e 0x14c118ce170411 0x3cc2133c01d013a) (w 0x7bc3f785510b56 0x52c3f987f10faa 0x1ac4368897f0e2e 0x24043c682670d5e)) (q (w 0x74029818909fa 0xcf418b80cb0136 0x274039810f06a2 0x18a200ec0cb0c0e) (w 0xb941b881a908fe 0x16c2039c0c9013a 0xdac087cca7119a 0x32404e801d0196))) (q (q (w 0x2c4123872a8297 0x385c3bb877d0efe 0x16c40a1833d0f1a 0x381c0ab8ca70b42) (w 0x1cc18b814b06ee 0x26c04e805305ca 0x1ce064801d0196 0x32c04e87110b61)) (q (w 0x992039c0730192 0x1df419987771c2e 0xb2c151809d00a6 0x5840fc83710562) (w 0x5241a78d63044a 0x2740878ca70b42 0x32403985b10136 0x191204dc0cb003a))))) (q (q (q (q (w 0x26c7d981e309c2 0x5842d8834f021e 0x32c0fc809d00e6 0x78a00ec0c9003a) (w 0x3ecc11a857317fa 0x1ce04e836d034a 0x26e73c8bfd038d 0x7e44f4847f011d)) (q (w 0x1cc1ba408f813a 0x7e4047834f1406 0x742c9809d0b62 0x23e2cd801c80e7) (w 0x12f4140800f0e09 0x11fc180859d079e 0x55c0fc8053067a 0x74039835f013a))) (q (q (w 0x32e158862e8193 0x16746538a751aca 0x3243bf8247003a 0xd7c04787770b62) (w 0x11fc3c680730292 0xeac0658534821f 0x329c69a8b2506fa 0x16743c6877f048e)) (q (w 0x26c087847f1796 0x23c2d8801d0192 0x1cc0a4835f0eee 0x1c9c44a40cb813a) (w 0x15f42ac83830956 0x12f421b8a7b0c8a 0x11fc5e5810f0196 0x32404d815700a6)))) (q (q (q (w 0xd7c04785b1003a 0xbaa04dc09d00e6 0x27402984e10c76 0x13fc0e78cb08197) (w 0x71c22f8d35083e 0x32c53d847f1bda 0x26c1a78369139a 0x16c4064801d0b3a)) (q (w 0x1cc04e835f011e 0xc8412082fc80e7 0x1ce03986b2811f 0x1cc00ec2d30039) (w 0x12443788e9c80e7 0x7417389111ac6 0x7604e807302b2 0x1dea039c9c3114d))) (q (q (w 0x59a04dc01d01a2 0x17141148dd3117a 0x27400e877b0136 0xb7c2e287228193) (w 0x1dfa087c09d0136 0xb9c28786d909c6 0x1bbc70f878d0292 0x26c0298371021e)) (q (w 0x1dec064837502ae 0x326359809d003a 0x1e7419984e30a29 0x1f6c3d881330fda) (w 0x84a099c09d00a6 0x10dc0628025004e 0x139c1c18cc5112a 0x191430e858903d2)))))) (q (q (q (q (q (w 0x4cc25e8a190316 0x8a408786ef0f1a 0x358c064805311ca 0x743bd82250136) (w 0x1a3c6e98167013a 0x743bd809b0b8a 0x374c3478d53013a 0x743bd809b0b8a)) (q (w 0x1b543bd4025813a 0x15f44e18bfa804f 0x1dec2cf80248193 0x748014025803a) (w 0x74478877a821f 0x274012834b069e 0x27445980248267 0x1d1c0718a728287))) (q (q (w 0x10841f485d10956 0xc5c0908a7b00e6 0x168c17285c5021e 0x345401284b30196) (w 0x743bd81330286 0x1e3412385e7013a 0x37b469a40738bf2 0x1cc23f8a7b08be)) (q (w 0x32c2d285a30bf2 0x4cc68a80250966 0xb944e6801d0ef6 0x2872039c09d0286) (w 0x3440a1807308fe 0x14c3be801d0ef6 0x9419e877f013a 0x26c1af85b1013a)))) (q (q (q (w 0x965f4878c803b 0x200a02ac0550f19 0x1ce4038801089e 0x23600e806f0119) (w 0x19da04dc01d0ee5 0x74655409d803a 0x34600e88348197 0x184087c01d04e5)) (q (w 0x4ce6d0882c8243 0x50e07b831f05f9 0x66412382b30a5d 0x62616f8d088297) (w 0xb7c34780c91a59 0x62e21a878c8193 0x1e320d2c5df0f19 0x17843c641a98bba))) (q (q (w 0x73e443878c838f 0xd920f1c5db0f19 0x172c1344235803a 0x99e2e5843c84cb) (w 0x185a134c5f90f19 0x7430c4273803a 0xa8e00e86128503 0x1e32165c01d0c29)) (q (w 0x10cc3c642d3885e 0xbae21c878c85cb 0x16da17dc5d90f19 0x742d942ff803a) (w 0xc8600e85b48603 0x18ca192c01d0c61 0x97c3c6434b803a 0xd3e2fd878c84bf))))) (q (q (q (q (w 0x16e21afc01d06c1 0x19b43c64361803a 0xda62e5897286cb 0x1e321b5c5cb13a1) (w 0x2a9c3c6436d9452 0xe6e00e839a871f 0x25e21e7c9fb0f19 0xe043c643e98b96)) (q (w 0xff6573878c8703 0x1e32217c5cb1649 0x7426f4433964e 0xef600e83bc886b) (w 0xf5a03dc07b0f19 0x7409343d7803a 0xfd600e83f4824f 0x100a21cc01d0e81))) (q (q (w 0x28543c64403803a 0x1126568878c887b 0x1e32203c01d080d 0x172c5b4448d97ce) (w 0x132e2e58b968967 0x2c8226fc5cb16cd 0x172c22e44e18b96 0x138e638878c88bb)) (q (w 0x1e3227fc5cb0ead 0x172c5d5450198da 0x1456625878c8a1b 0x31ca29ec5cb18ed) (w 0x172c5bf45538b96 0x15ce672878c8ab3 0x11c22bec5cb1999 0x172c68e4471803a)))) (q (q (q (w 0x1626622878c8b07 0x11e22c7c5cb19e5 0x24043c64479803a 0x16ae2e58cfa8b4f) (w 0x1e322d7c99d0f19 0x32cc3c645b19bba 0x16d62e58dc28b67 0x1e322dbcde50f19)) (q (w 0x2dbc3c645b99bc6 0x171e2e58cd08b7b 0x37a22ecc5cb17e1 0x172c70145db8b96) (w 0x177e632878c8bbb 0x38f227dc01d09f5 0x38ac3c645e1803a 0x156e00e855a8beb))) (q (q (w 0x15c22fcc01d1d45 0x1a743c64571803a 0x1806754878c8bf7 0x3a82303ca8f0f19) (w 0x742ea46098b96 0x175e00e85d68bab 0x24aa2f8c01d0be1 0x7432546138b96)) (q (w 0x185e2e58f348c2b 0x19ca30cc5cb1605 0x172c1bd461b803a 0x18be369878c86f7) (w 0x1b9221dc43b0f19 0x743564631803a 0xf1e2e583c68c67 0x1ce2010c5cb0041))))))))) (q (q (q (q (q (q (q (q (w 0x172c0f646378b96 0x18e639e878c83db 0x1e3231dc5cb111d 0x1d43c6464b934a) (w 0x19364ad878c80eb 0x2352007c00f0f19 0x1c4c3c6465d803a 0x19b62e5895e8cc3)) (q (w 0x27a12bc2570f19 0x172c3ca409f8b96 0x19ce00e87528cdf 0xa1a33bc9ff0f19) (w 0x743b04287803a 0x1a2e2e58d348cfb 0x1e32178c2f10f19 0x1b243c6468f921e))) (q (q (w 0x1ab62e589848d3b 0x242a357c01d1265 0x7445646b1803a 0x1ad600e87708d67) (w 0x1e322aac01d0aa9 0x7436346c39786 0xed61da878c8d8f 0x1dba088c5cb0221)) (q (w 0xa43c646c9803a 0x19e62e586788053 0x1e32366c01d0eb5 0x172c5a546d38f9e) (w 0x9862e582608dab 0x1e32247c5cb091d 0x7943c6464f8c9e 0x1b6600e886883cb)))) (q (q (q (w 0xf2a011c0230f19 0x2f943c643cb8b96 0x7ce0f9878c8dcb 0x1e3208fc11f0f19) (w 0x7428942d585aa 0x189e00e86268a27 0x60a377c01d0f8d 0x741e64183803a)) (q (w 0xe461c8878c879b 0x16320e6c1cd0f19 0x7423d458d803a 0x108e211878c88f7) (w 0x2192204c01d0811 0x7401746f1803a 0x336066878c805f 0x1e32258c5cb0961))) (q (q (w 0xf7c3c6415d82ba 0x1c16508878c87bf 0x226a0cec19d0f19 0x188c3c647118b96) (w 0x15de00e85768c47 0x12234dc01d0d35 0x172c05740498b96 0x90e00e8242815f)) (q (w 0x1baa2bcc5790f19 0x17f43c646eb803a 0x1bb6376878c8bfb 0xc8a1f7c5cb07dd) (w 0x7411e4323803a 0x101600e8404847b 0x11d227cc5cb09f1 0xb843c6401d803a))))) (q (q (q (q (w 0x11d6774878085c3 0x2002089c1130fe5 0x172e3fe87e91532 0x3692389ca3f04cd) (w 0x1ff43fd872389ea 0x162466547278ffe 0x1cae21a875e8b13 0xb2a396c18b125d)) (q (w 0xae4313472f8bd2 0x100c27a8e608e63 0x1cf6405880d0e73 0x1d063ef86c70fb1) (w 0x1d1e3f884710fdd 0xc823a7c51f1b01 0x1f5217fc2ff0746 0xe8e3f887ef1e62))) (q (q (w 0x17da3a9cf310fad 0x1d4c40047558e92 0x91c1cd47538ffe 0x1d6612386ee8eaf) (w 0x1dea3adc3170ae1 0x124417047619bb6 0x55c6b6869885c3 0x134420b8d6e8ecb)) (q (w 0x105e0ab87651866 0x366a3b2c3c90cc1 0x12fc00747678022 0x26241f886448ed3) (w 0x19342544347868e 0x36fc67f818b0bbe 0x1e222efc4bd051a 0x1dec3bf82470ab6)))) (q (q (q (w 0x36fc18b85930b32 0x177c2c284bd0c8a 0x5941a285c68bbf 0x142e0a4850a8edb) (w 0xd4c2c284d30c89 0x1dbe72e87fe86a7 0x5840b282ef1eb9 0xbbe14689150b8a)) (q (w 0x18523b8c28d08e9 0xa3c2fb4773863a 0x1a5c33587490e42 0xba147c2b3056e) (w 0x1fac3bd8da503fa 0x191425785970b32 0xa3c1438627062e 0x18ac2d487f10fda))) (q (q (w 0x1c5c285858503aa 0x100c4bb8127125a 0x86c759402f8bbe 0x16643bd81730e93) (w 0x1c5c0ea85a9050e 0x173c11f828f024e 0xbc1a286410bce 0x16140ea862b0b52)) (q (w 0x49c49687170a16 0xbe2c9860f0276 0x20046d281b30c25 0x20041a284f51412) (w 0x164c01787fd0fd2 0x100c4bb8165051a 0x1fa2017c5df05de 0x1db41aa83170c4e)))))) (q (q (q (q (q (w 0x1e1a3b6c5850b6a 0x142c146876d005e 0x1dcc3ff402f85de 0xa3a3b6cffd0f66) (w 0xaec07685931942 0x16a418e86b512f6 0x1b9c28581d50c56 0x24b438b83d70cea)) (q (w 0xbbc017876d024e 0xbbc3c085df06a6 0x1ad627a87b481db 0x19042f3859311bd) (w 0x1ad414747738b0a 0xc5c31385930576 0x1db407687ad0ee6 0x91c0938717125a))) (q (q (w 0x75431585a9005e 0x177c17783530a16 0xaec313402f8b2a 0x75634e81f281db) (w 0x142c17780ed0f01 0x20143b8862681db 0xbbc01781d501da 0x11ec3c040ed8a16)) (q (w 0x1e3c165851d0b92 0x179c285812710a2 0x1914320845713ee 0x161407683170c06) (w 0xa3423a82ef005e 0xc5c017860305de 0x3c8a017c58501da 0x36e22c80db1492)))) (q (q (q (w 0x3b614c8e57052d 0x1e220eac4df1add 0x7ce3bf82470dde 0x17d2177c1490a75) (w 0x138c122864d0126 0xda630e836886a7 0xd7a22bc0ad0cf9 0x9e41b844598576)) (q (w 0x138e039880488f7 0x142e64a89b1100d 0x1ce229dc72b1335 0x103c18045858ad6) (w 0x177e15886cc8603 0x12c230ec4730545 0x30c0f644b18186 0x9ac36d8fee83db))) (q (q (w 0x1e0402081208c83 0x1ad605f8053015a 0x2a7c15481a11a85 0x1e3c3128ded0c52) (w 0x16841588777058e 0x2fc2308041050e 0x1dec3c080531c8a 0x1ad42cb840d0b4a)) (q (w 0x3dc38146b580a6 0x1e143bf86710d9b 0x19c43ad83108ce3 0x14402784630082) (w 0x1dec722800d07a2 0x14c21085a50b2e 0x1043c040518776 0x1b6e16386268ce3))))) (q (q (q (q (w 0x1c5405f80510d69 0x146056809508c2 0x1fa235ac6cd1095 0x10e2366c7f30de2) (w 0x119402845918b22 0x1c0e13e836280a3 0x16fc395c475050d 0x1cdc20c840f00b6)) (q (w 0x3cc43c4405b886a 0x1fa22dfc77d0f0e 0x1e12285c50b192a 0x31643c746338c66) (w 0x13d43a7851d08f2 0x49c38b87890b7e 0x1b2c0b988db02e6 0x1e2c3c3877d07ae))) (q (q (w 0x77466145bf8ef6 0x385c14441dd8a9e 0x16943bd877d00d2 0x43c36582f30066) (w 0x1b02019c3d7080e 0x33c521454f84d2 0x6b420641318262 0xf6a0d6c42d0f86)) (q (w 0x16fa1edc40d0e16 0x1f0c20c82d30b42 0x217421081ad07b6 0x14404a80ad0b4a) (w 0xf6e2ce846508c2 0x56435c89e109dd 0x1dec2d0805a8833 0x1f0c22584eb0292)))) (q (q (q (w 0x99c019801c80b7 0xcc19881ac8067 0x139c0a481550896 0x2b402d85a109de) (w 0x1c062841908ca 0x118404a805107b6 0x2b409081ac8067 0x223202dc46108ca)) (q (w 0x101c0b0833306ae 0xb842fd82fb0a86 0x18a402d826700ea 0x554069844b11da) (w 0x139c2ce85970292 0x106405685a109de 0x1441ed8007018a 0x16e0198461012a))) (q (q (w 0x112c33c80d309d5 0x16c3e1842d05a6 0x1c06284610066 0x169404a805107b6) (w 0x14670b85d48067 0x16e19d86590621 0x1dfa03ac1530261 0x1df40b9829d048e)) (q (w 0x25609388b70f0e 0x312090cca70d91 0x4c602980070902 0x3840d3c1a706ed) (w 0x84e109877a835b 0x31406a8153034d 0x3a0d3c053000e 0x69c5df42e184ce))))))) (q (q (q (q (q (q (w 0x14c00380c501aa 0x3844f888a881ab 0x1c062815301aa 0x25206ac13100a6) (w 0x54c50140958966 0x116022807481c3 0x4da03ac12b0955 0x54c0228075097e)) (q (w 0x15c0f38136808b 0x15c04a838280af 0x1adc10281b30622 0x54c056805307ae) (w 0x1d600784ea80af 0x1e4653804500ae 0x3840b3822b0ef6 0x105c0a9836f042a))) (q (q (w 0x29c05280cf0262 0x14c00380c501aa 0x4c40a984ea808b 0x4b40298007018a) (w 0x1dea022c0d5008a 0x22a40d640578242 0x54c1a68aff024a 0xdbc115805680f3)) (q (w 0x15e071815305c6 0x11407180ad0d91 0x63c1148b3e812b 0x252052c00700a6) (w 0x15c052877b194e 0x134056841700f2 0x3140988045008e 0x1164228053000e)))) (q (q (q (w 0x189c2b8844504ed 0x682026c8990a76 0x15e0b282cf1bce 0xe4a03cc293050d) (w 0x49a04acab90066 0x11fc04a40a58e2e 0x33e18e883c818b 0x107a02bc0570345)) (q (w 0x233c1a384ed10f6 0x1a8206ac4d3140a 0x38609b813902aa 0x48603280f50281) (w 0x191a095c03d0715 0x189a096c45309aa 0xac416b84630082 0xd0c45d85b702ce))) (q (q (w 0x4c62dc8317067e 0x4de21684d70951 0x48a09cc93104c9 0x86c58f41538782) (w 0x47a0c7c1df043e 0x1fca08fc18b0ca2 0x200c3f088370836 0x1b7430241a39072)) (q (w 0x213437841a7886a 0x1bc33941ad901e 0x3ba437841e787ae 0x1b4033865a84ef) (w 0x23401d8e6a80cf 0x9c461780670412 0xa6c14b851b0102 0x1f8402c883707aa))))) (q (q (q (q (w 0x49c45b81ad04ee 0xd640d3840311ae 0x1f844cb851a80b3 0xe7c1514067906e) (w 0xfa2036c5250a0a 0x177c31342778ac2 0xb5e21d800c8547 0xb8e38d86fb1369)) (q (w 0xcc640181130c4d 0x91402a859d09f9 0x14b202ac0970122 0x3af42ea40918e42) (w 0x25e20188d71296 0x19521a3c4f51059 0xd360aa8c9b1c9a 0xdbe6b784cf09d9))) (q (q (w 0x37b41a787c3083d 0xb9c74e84ef13fa 0x11aa1a7c1590922 0x4c433b40b98172) (w 0xa1614283688263 0x11da1b4c0530a79 0xbe4102438b80a6 0x1b9c35b814106c6)) (q (w 0xbe64da83d711d6 0x56a1b1c3d106c9 0xe3c1d58e8f07e6 0x14c3e184bd0fa2) (w 0xa40058103123a 0x13f41bf837d07f6 0x62c023859d0b42 0xf743f8439386c6)))) (q (q (q (w 0xe7e3f487f30ff2 0xd2c40384891071 0xbf436786dd0ebe 0x158c2f3823b073e) (w 0x13f42cb877b0352 0x9ac071859d0b4a 0x142c005891d095e 0x62c1e8839311ce)) (q (w 0x40c1fd802900a6 0x1ffa0d4c5a106c6 0x20040dc85850b42 0x142c31a87e9100e) (w 0x39c2f8436380a6 0xd8c28988028727 0x165c0d485a50ef6 0x1674029850b0afe))) (q (q (w 0xe7e01984fe86c7 0xf440058007095a 0x168408183c18352 0x274a081c3630b4a) (w 0x1c341b1c0331352 0x40c08483d10956 0x42425e84aa8207 0xf021eac10307a2)) (q (w 0x119a1e0c3d50b42 0x13041c687d1075e 0xe7c25343af8afa 0x2c00385a1075e) (w 0xf5408181a907a2 0x1e2d283c1008e 0xf5c3738ee906bd 0x12b41b184aa808f)))))) (q (q (q (q (q (w 0x106c418410387a2 0x20cc3ef88010fe2 0xd8e09d87868353 0x12fc46584bb0c81) (w 0x1dec0f9877c873f 0x38c003835303e7 0x167427e81030212 0x92414e40078b4a)) (q (w 0x1e2d080068207 0xd4a1d7c18b0951 0x7746d243c1839a 0x78c59a41dd877e) (w 0x2946c041e389fa 0xcbc1628662814b 0x1b746168571050e 0xa4420343d1886a))) (q (q (w 0x24b4147429189f6 0xa1c27a831b10c6 0x1dac2b88403024e 0x1ca21eac82d0a36) (w 0x1ce21c8c68f0722 0x329c08743db8486 0xb04138835e87bb 0xe1c0e543e9849a)) (q (w 0x1ac05b41cb80d6 0xfce09088831096 0x16ba209c4130c25 0x7d457f443b99fe) (w 0xac44ac837308fe 0x11167f284cc83eb 0xfbe265825b07dd 0x1d5c1cd823b045d)))) (q (q (q (w 0x34543bf83771286 0x2bfc19d83510456 0x2bc29f8786845f 0x35bc02e840f0ed2) (w 0xb7c141878f19d2 0x8ac11681670f16 0x8bc1ba8373042a 0x14c3be80b103ea)) (q (w 0x1ddc20b814911c6 0x12fc0ea405d9fde 0x5243b48c3309a2 0x4aa057cfef082e) (w 0x51c2c5852902e2 0xa6414d80850356 0x2c436487830f16 0x10e437d82bf0c36))) (q (q (w 0x1e3c65383d70d96 0x2d94239847f081e 0x105c05784eb09da 0x1ddc02e877b1fde) (w 0x176029877d0292 0x28c389804508d9 0x30cc3b483a70766 0x12fc277841710f6)) (q (w 0x1592022c48109d6 0x16740a48789086a 0x344420f840f095e 0x27f427784eb05de) (w 0xbbc3c587910292 0x174022848109d6 0xb7420940a38292 0xca4266877f062e))))) (q (q (q (q (w 0x14c0a4878f0f22 0x28c1cf83ef0ef2 0x13ac17784af09de 0x52402e80450902) (w 0x165c6af825a8147 0x17424084eb0146 0x10644f240a38292 0x120427784eb0dda)) (q (w 0x52402e80a3015f 0x28e0b4829c80bb 0x37c237801f035d 0x4ae263876481bf) (w 0x1c140c58bbb0909 0x6be27e838e8357 0x19c20eac14909dd 0x12040ea41f580ba))) (q (q (w 0xfe20eac05d0ce2 0x524338826b0902 0x8ae0ea83b300ba 0x12fc61982e10215) (w 0x2405387c309d6 0x120405e80d903aa 0x29e115814903ea 0x36405380d709d5)) (q (w 0x7d405e8481046e 0x29e11580090292 0x52405ec48109d5 0x35e02e8671097e) (w 0x9aa06cc05d04d5 0xe0a06bc05d01ae 0x137c619410b943e 0x26f464d84eb001e)))) (q (q (q (w 0x8ae02e878083eb 0x524117c9fd083d 0x1d5a12dc8950902 0x2b403a861506ba) (w 0x5243bf80f704b6 0x21ec24080d70f0a 0x1e0402e867104d6 0xb4437b425b80ba)) (q (w 0x166c3c4877f0802 0x11ac1c283990842 0x1df405f889508de 0x1e143c1848104b6) (w 0x35c053805d0ce2 0x121c0ae40a7881e 0x19c41a6826a81af 0x176053805d04b7))) (q (q (w 0xe34053c03308cd 0xa0e2788c331352 0x7d202ec05d03a9 0x13bc4fe80d90a6e) (w 0x1740a480410902 0x7d46b740d98456 0x7d633983d683ab 0xdfc12b422b843e)) (q (w 0x101a066c9c3019a 0x5423842d181e2 0xf42aa42dd8026 0x6643a2403d8076) (w 0xbbe056863085bf 0x1d72194c31f0e61 0xb94372433b8636 0x52e1ad814a86a3)))))))) (q (q (q (q (q (q (q (w 0x1dec72286730f01 0x52c22d435d87ae 0x1b4421a86dd0ed6 0x2b4203414b87ea) (w 0x13618f804c86e7 0x3b21bac47506bd 0x9c4354439f9cea 0xc7c7c182a287df)) (q (w 0xa9c10342a38efe 0x64c1cf42a78412 0x1f6420d881487f3 0x10063fd87eb1026) (w 0x1dfc1e685a31e3d 0x2f60aa80bc879b 0xf343c2441389a6 0x114e0dc875c879b))) (q (q (w 0xf3606c85a10799 0x1f9a232cca705f1 0xe7a233c76b0a36 0xe7e18d83190446) (w 0x11de0be803b0411 0x1e0a253c06f0455 0x92476844ad811a 0x1eec12380ce8967)) (q (w 0x1162263c7f70fca 0xa44357439f873e 0x10d436e80e7063a 0x134605a812e899f) (w 0x23405680e30be9 0x8aa26ac7eb0196 0x95a26bc7f31e9e 0x95e25c84bb026a)))) (q (q (q (w 0x1dec26b827d08c9 0x9f623185a30b2a 0x9f2130c4bd04c1 0x1df213ec5a101b2) (w 0x189c1aa8ec7099e 0x12cc3f5446584fa 0x1d5c1cd810f080e 0x14642878115822a)) (q (w 0x11963e984648967 0x11943be81550965 0x9f41e6849304c2 0x116422787e684c3) (w 0x143a232c50b098e 0x1e3c15d8115017a 0x6a423284bf0efa 0x1b7433a82610346))) (q (q (w 0x124c2ca843507ae 0x2f613e859b079a 0x2134023835b1181 0x143c0d58644822b) (w 0x189c0e18317015a 0x12f43bf877d022a 0x4561e680bd04fa 0x3b40bd800304a1)) (q (w 0x88c331869f0d76 0x11643598c2d065e 0xd5426a87f90a36 0xf3428187f70faa) (w 0x68c09388b7017a 0x9f42ca84350dba 0x2043584003822a 0x39c067839704de))))) (q (q (q (q (w 0x189c2b88ec70332 0x19d421c88eb0a16 0x120438240ed87ae 0x70c08ac0ad0a1e) (w 0xc3be878f0576 0x1e0413e83cd017a 0xf1433040038b42 0xe06c8002817b)) (q (w 0x208a0bdc31d0725 0x17fc1cf41a388a6 0x1f74123851b0576 0x22dc21a86dd104a) (w 0x8ec6dd41ab824e 0x25e0b680968387 0x156c07980ef0482 0x20c43bd895d0812))) (q (q (w 0x98622088c884a3 0xbd42a88eab0aa9 0x19ac399874d0bee 0x49c49683190636) (w 0x6dc0ef855084fb 0x66c0c980a48727 0x13d4313828704fa 0x5043b385548327)) (q (w 0x92c17b82f5080e 0x19ac0af874d0bee 0x10e447583190636 0x382213ec127125a) (w 0x21ec3bc42f58a1e 0xbde18e82c70eee 0x19ac30f8eaf0aa9 0x1e243c384f50372)))) (q (q (q (w 0xa1c2cc877b0436 0x1e3c18c831b05ee 0x24ec4bf85930b52 0x2e3217bc77f0006) (w 0x33c0eb80370022 0x1de40bd83970e6a 0xf5c33a843911d6 0x189c16282c30ae2)) (q (w 0x189c16383b7073f 0xbde3c7877f05ee 0x347c1b081e107c9 0x147c16182c506b6) (w 0xb1c3d1879f03c3 0x123c0aa86f886c3 0x44a1e2c7b3076f 0xd841e283b703c2))) (q (q (w 0x21d480143618a92 0x265c11343c58226 0x179c73e82cb0a4e 0x1e1c1e284d30c86) (w 0xc5c21a87510dba 0xd84143831b0632 0xd8621a8737063a 0x23ac0bd894f0e69)) (q (w 0x15a418043c58872 0x4412581be8603 0x33c0fe81d7006e 0x23ac0bd83970e6a) (w 0x33e1eb86750872 0x1f2c06783b70ef1 0x15241b086270ae2 0x1dfc00182f70f1e)))))) (q (q (q (q (q (w 0x6fe2098778819f 0x92e18e82c70eee 0x141400dc01b02f1 0x88c3a784f50d26) (w 0x21243da851f10ea 0xc0432441138226 0x39f423985e709ce 0x1e2c3c3851f0b16)) (q (w 0x1b7417a811309a6 0x22dc21a87510e6e 0xc7418b81270e2e 0x92c143831b0632) (w 0x2a1a089c31d037e 0xe4c10f86930036 0x1e8c3cf84f50e9e 0x2fbc270401b8f42))) (q (q (w 0x1b5c4c484eb0916 0x6c1cf84d302aa 0x116416182c7058a 0x33c08986270ae2) (w 0x1b7417b878f0efe 0x25fc0938717086a 0x6e3c880031276 0x11cc31f830109cd)) (q (w 0x248c73e82810bce 0xd7c37086e310a2 0x66475b40cf8a3e 0x1dac22d84cd064a) (w 0x17a4616877f063e 0x10d436e875f0f1e 0x44e2a485a90036 0x5e60cc82c1044d)))) (q (q (q (w 0xa34073808f0591 0x1e9443d80ed0f76 0xe4c12881f902f2 0x189c0cc867512fe) (w 0x1dac27a83d71276 0x20a43fb8831063e 0x16a400d862b0006 0x15bc34b408f8226)) (q (w 0x93428586bd064a 0x60415d82c510f6 0xf8424f40ed8c56 0xcbc21f87750ada) (w 0x3b431383490596 0x25fc61685cf0112 0x1b743a8875f125a 0x10d4093893b08f2))) (q (q (w 0x17a43f787f103de 0x139c28e861c81db 0x219c30541798b92 0x5e443d843911d6) (w 0x12bc19285690eee 0x1d443af8215058e 0x10d43b58627099a 0x23c076831f0bd2)) (q (w 0x23e00d80030226 0x108448d895112a5 0x2fc594846b070a 0xb2c15883550302) (w 0x11cc3a88717125a 0x125c21a81270a3e 0x3b62f487ef0fe6 0x15d42af81c30a5d))))) (q (q (q (q (w 0x6641eb86750efa 0x189c16182bb0562 0xc940ef84cd07ce 0x17a418f84350ebe) (w 0x982089c76b0f1e 0x209427a847900da 0x77c3bb81130ad6 0xb0c163832507ce)) (q (w 0x1d443af87170332 0x49c3b58627099a 0x3b418f85e9086a 0x6c001808f0f1e) (w 0x904358401b8f02 0x23e20384fb0102 0x190a076c87b0f59 0x222a089c6450ec6))) (q (q (w 0x164c27e416f82de 0x62c329417986a6 0x1e4400d8f8501c6 0x44e18b81128303) (w 0x230403282230441 0x1664256877a837f 0x78440541c38b2e 0x11f4046848910ea)) (q (w 0x78621a87370dba 0x1e1c08985df019d 0x1e2c21a87510e6e 0xc00d81c3001e) (w 0x33e0c0877f0f1e 0x50400881bf0f15 0x6fe203843911d6 0x6fc40781131015)))) (q (q (q (w 0x1b74007877d08b2 0x33c21a87510e6e 0x1e3c0e1801b0006 0x68a067c1810efe) (w 0x87c18c831b0226 0x23443bd86350de2 0x16743c585a51352 0x10d43a88737051a)) (q (w 0x101c05683d70d6e 0x1dfc3c781c30006 0x1dea089c0cf0302 0x44c3c585a50466) (w 0x1e3c0c081c3019e 0x13a400640cf8f22 0x1e3c0f0877a8227 0x23ac0a085490b3e))) (q (q (w 0xac41de41bf8872 0x16cc2f3878f1ef2 0x1c1423981bf09fa 0x44c20380ad0316) (w 0x287c02a88e7009e 0x101c056818b0bea 0x6c00187910386 0x162a027c0cf0302)) (q (w 0x5e438287f308e6 0xc3fb87ef06aa 0x13f2089c0ad0036 0xd4c330810b0792) (w 0x1e94264807b0316 0x1f9426780b10f76 0x4b4085407b815a 0xc5c48e83c90aba))))))) (q (q (q (w 0x116427e84c111ce 0x17d43828a1f00aa 0x1ec0c5877d06a6 0x1b7400d80cf0226) (w 0x13c20380ad086a 0x121202ac1810006 0x1c1450f84fd0256 0x1ef43d3818b06a6)) (q (w 0x1fe43f384cf0162 0x13c20380ad00aa 0x33c0c0801b0006 0x1dfa02ac2a3009f) (w 0x10d436e85e30836 0x21ec11187f280f7 0x143c285832f0cc6 0x1f5428d84591cd6))) (w 0x18ac21a86dd185a 0xcf809e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,136354945564858),(2,220453289410566),(3,14698537099),(7,121510666289266),(13,1116998273187340320),(14,102265050628118),(16,119856365101171),(17,842273745229897842),(18,842266599142613106),(19,9187347846801613226030),(20,102816619053134),(21,139100771770541),(22,6752269527285920596103),(23,139104395567159),(24,65289742720455634127601812),(25,14161666199),(30,58830448975883),(31,1288072927291637782),(32,10201079841),(33,1121499123834839191),(34,106113610784921),(35,1116992767508578336),(36,1139513521807401075),(37,138548934615101),(38,309521281802300121991927521312),(39,9150449853951296151584),(40,1035927973074952234),(41,1581239),(42,74961444461316541514260512),(43,1121499123834781831),(44,614090803521155609590000640032),(45,869297542957056153),(46,1523745),(47,157240296472590),(51,74962256072979098611605536),(54,113652235457531251960594505),(56,2877899250978160459782),(57,623994323982949520452337795132),(58,981903479848304754),(60,2398324453952643661847),(61,539798078894215739421155917851),(69,118760209195161),(70,43433863675930),(71,34760565187400778536714266),(72,15053047625036465766440),(74,15503917263),(75,17780513692762464603753914555699445770),(77,11806425149670160793647),(78,7600896313664087523350),(79,9298276019114752237646),(80,10183021592041931055122),(81,1396207697397170198),(82,517972787999858726),(83,118761148956823),(84,2454461274771610029127131088437254),(87,106113610752114),(91,1992356458997280227334),(92,118761349914771),(94,990912329109069938),(98,16711999695),(100,9335174029558597247157),(101,43433863675926),(102,9187519000631897063538),(103,41209962552544998384098176332336390154),(104,62129386946608),(106,1139513520800637081),(107,1139547609687597170),(108,33),(109,547234787217611054777789235334),(110,106113677058071),(111,8597155617033971507350),(112,606657117106701645274896547980),(117,13651113095330943262770),(118,1085473073580736540),(124,1824007880823758854),(125,7084400972809869197339),(126,27202970889757340920266758),(129,11437499269896189689875),(135,2147663886),(136,72544293987523164351414387),(138,120404174102551),(141,824256600089084042),(143,129207382007922),(144,1288079526508888075),(145,157232310468630),(147,420),(148,2351296),(151,157232310435854),(152,842273747042017394),(153,9150666053128802877545),(154,14832853209),(155,1035948325114331290),(156,9335043393282626437235),(157,128650578813027),(159,1859630),(160,157232310468622),(161,11585118278275161350194),(162,1558295504352788506),(163,1504246261309063182),(165,309519770349661499355042267168),(167,1612345298024603689),(168,1121502421832769696),(169,2213875024315052933142),(174,1139547609688113266),(175,222104838832168),(182,31131758528153741401669642),(183,93696215596106098189680681),(189,35738087669789),(193,544999332492271641),(194,100616522227758),(195,12765628834200420999227),(196,1121502422638174368),(197,14698569842),(199,37480722140570882396266543),(201,492749472769627473792103545255422111186976),(203,891425031574052344718489616454),(206,117108257243250),(207,100617193595030),(208,1121499123901980838),(209,411099983824577139094696388581190034382892),(210,134155586650226),(211,614090802119094909275252056096),(212,6490995069910369124448569723273248),(213,4868347812305061599175295669592096),(214,5030631855191235327246594361122848),(215,76171477274750968814780530),(216,972892980448223384),(222,16173621263),(226,10552519497145680920590),(227,134154512908402),(229,1504258905692782599),(230,124257364500594),(231,842271545871089778),(232,100616656707630),(234,119860458946717),(238,60149737269758787654810196241998233606),(241,8634098644228810793074),(242,102816619323506),(243,355820107911782432),(246,981898530502271091),(247,8634112156672665083962),(248,66498447071048940483936394),(249,8633913996093997080602),(250,292760367212527630),(251,8634112154473641828406),(261,139104395944096),(263,91277847448039477437923375),(265,792727004046802990),(274,139103925969053),(277,508942495175147534),(279,8855410047812887969952),(280,11142869348493576978446),(282,1441187618644951072),(283,7969808679346279465096),(284,8634112159971199967296),(286,4612194984013112729647),(289,2515303550009019421672902249234470),(290,124259512238194),(295,34456378341592113434738703),(298,101167352160403),(299,127008425861234),(301,13893107745),(303,102816619585650),(305,9298212975317508284491),(306,819754100241612915),(307,981901281160478835),(308,139104933027954),(309,12886179873),(313,1693419988130136120),(315,626472621396740794924316057715),(318,20605468108577185647626643623637221408),(321,972891882614161565),(322,134704738541683),(323,35737886392352),(324,6287829244992428595538186706436102),(327,4126125166683064173642484422395012804478689324),(328,2213875032562933694490),(338,14905446625006609326090),(339,747788327911460495553596801038),(350,11437526317883373985814),(357,1693419988130267192),(358,8523382169133624426646),(360,50029926727699),(361,14295916658),(362,9335174018562608398450),(363,8338914710249687531634),(366,517972787932028935),(367,1360118426701742121),(368,8154442781860782784658),(369,864735114222420015),(370,120410819158130),(372,1121523315305160857),(373,14161174642),(374,9150449853405433594033),(375,1059731984382879862596017799191),(376,1139547610090717298),(380,58030837683970552075911182),(381,134704335839346),(383,7464223873909382567510261274902572),(389,118758464209031),(400,1657386792527921200),(401,4612167936026800963631),(402,1711436585663037500),(403,2029376059480614297610),(404,4611978784842451255321),(408,72542633564357355064721440),(409,119859250954267),(410,37478951172067865624117276),(413,411078048215947592297046454630857218318378),(419,8855491060922825105507),(421,1711436585662906428),(422,13892821145),(423,1121528261563850866),(424,1121520566727778418),(425,1017933924792713330),(426,9150449853955188408377),(430,1080969475362390030),(431,1441187618913452064),(433,128658296430691),(434,120410080493682),(435,27505128679287941568372758),(436,7121285479051029528691),(437,9298280537014675341427),(438,1017928977057505394),(439,16980246688),(441,10133700634),(442,96723216019022082289926176),(445,6863017558368448749683),(448,1139542662825287794),(453,623996740321928744308330168472),(455,9298276030116244635762),(456,76473745650164371559727218),(457,13355924648405873598509),(461,30790016974870),(462,886401642377635721902182293551),(465,7261682063565781206096727329161263),(468,7416487435122425118868),(471,120960977158258),(474,132503701987442),(476,1121528813870055577),(478,66528238829624),(480,1017933924523991154),(482,2150096368025758672263366442221597),(483,9335169526510470668403),(485,1103501769634365555),(487,842273746773524594),(488,14315236417676849315872),(490,39881586242154793436902133908132724768),(491,432),(492,1053957225595887754),(493,307043890308155370335036063782),(494,113252852039702),(495,71031291772857637833588850),(500,6491128712119761822664052644716562),(501,104579684157854059401461838),(503,4206132396422405898246),(505,708129208448485055769109266450),(506,416),(508,51509653781110971594074648733632790567),(510,136903896178802),(512,6490995069909336106780441988153376),(513,424),(514,66499000275189672045895722),(515,2147696662),(516,481918149437284378),(517,2878016373705731555334),(520,1837530776011939919),(521,16979828889),(523,13893116061),(524,972893531881873561),(525,96718677800160054364004384),(526,6490985157319089344654892337651744),(529,869297544567668850),(530,626472622282310626644432740504),(533,309519467638708356563268091910),(535,981903480251269235),(537,139103389261938),(538,413),(540,428),(541,9298276038360434098290),(542,124259646742642),(546,5755947167478973161532),(547,1666466566462398514),(548,124259109585010),(551,4612231017211802509372),(552,562985691509047338),(555,1072111384775679615552410804238),(556,11806461178467179749408),(557,11806479192865622130720),(558,1121516167875862643),(559,1035946675645587662),(561,1499200),(563,76169041795535761282826272),(568,517972787932479526),(570,136352328237113),(571,50184320121860138040179832348880232454),(572,63779392733266),(573,869298094323687600),(577,115460466196614),(578,14564294809),(580,11806425149670160719904),(582,136904366006386),(586,111829881506892948152139803),(588,1288059731944095769),(589,76472601740338977031028882),(590,9335174026812032729202),(591,563016481593196636),(592,534854175943384603354314457224),(594,37782289463144991978422294),(595,508950192964624416),(598,113252852039706),(600,837770147750010995),(602,1053963273782313099),(603,136903090692231),(610,76473192009125538680750227),(613,1135044009322422387),(614,563016481593065532),(615,292766415063351325),(616,1288059732145324039),(621,12765628834750780792858),(622,139104597401805),(623,119860794826867),(625,623996742056138868812214173756),(626,2957639),(628,115462613950599),(635,61479310120983581885907971940762877992),(636,626472622134709627167687671923),(637,32989308665882),(640,124259512262770),(645,1135012671697158205),(646,623997044287575771271648575603),(647,10200997911),(650,1121520564580032626),(651,284758549830683712087677796358),(652,1116998272919207993),(653,544971292731113504),(661,127008089776263),(664,297139463225581012236298698758),(665,1581110),(666,136904768585912),(671,544997684231667760),(672,8043645190834743615543),(674,1139516820140916889),(675,6369444173129812637842476311650351),(679,76473745650164371560136818),(681,6899902034917157068915),(682,58830449360938),(683,11142914389987408789518),(684,9298280537015010918515),(685,481918149437308975),(687,4612194960923368480800),(689,124258908258418),(691,936862531476611143),(696,35738154827808),(697,9187496477684279722098),(698,33853944816841031007174696),(699,2250768520160596983833),(700,1085493968799203442),(704,2398346971950310670350),(705,623997044287575753677314777203),(706,4612203994514123972650),(707,986391134678147211),(708,6936818041062712983666),(709,544997684231733304),(710,792356587177400500631468638240),(711,56826413437437135541125235),(712,119859249938454),(723,1139547610090455154),(725,138546586230899),(727,9298276030114096889970),(728,120411019862130),(729,134155586986098),(730,9335169526508390031475),(732,846779546565165170),(734,842274297670320242),(736,12215058455),(737,931005871798913197877985361976),(738,139104932995265),(739,9335169523759611019379),(741,777497074875311477968066723887),(746,26391433527334),(747,463901001410535438),(748,626472622134709627167352127603),(749,76473708626048742719709299),(750,9298280536463375671411),(752,1441187618913443865),(753,981886985562406939),(754,76473192036149335736828076),(760,32989308600346),(761,132505849299097),(762,120406859235442),(763,921139219441970303187357696050),(764,455617246170867498827846647840),(765,1139547609419415666),(766,1139547610426310770),(767,4464621008333423632416),(768,1139534962821079154),(769,1139547610761625714),(771,1121520564311597170),(772,623997044287575753677247668339),(777,6936818044912748806259),(779,1139543209829310579),(780,7505115550093174195750185911320626),(783,13355929156955920621615),(784,10552519497145680920598),(785,9298276030116109803634),(787,35738154893344),(791,69520134534379144305754226),(793,119850727112726),(794,508942496047685664),(795,7785363769252576936051),(796,114912857866354),(797,69521278336081311319507059),(798,11142342363015744405542),(805,986388934044049522),(806,124255217016946),(807,1121516714007257202),(809,139102919475354),(811,16711811232),(813,213856219643910),(814,463901001343385614),(815,136343804387383),(816,120960977551474),(817,213308745809960),(818,34456525915544702910005266),(819,222652312666118),(820,224851335921670),(821,224853617901608),(822,851280397144834163),(823,1139547061341495411),(824,12886147105),(825,15975173128199684227086),(826,3547451),(827,842273747041992818),(830,1072111387911702669827462397966),(831,86446239810705904330080278),(833,856725237389638869256136818714),(834,136905372688544),(835,3383583),(837,569518312498392242719450267763),(839,1139547610493419634),(840,3547423),(841,216057524879400),(842,869290946692645017),(843,220455571390504),(844,120960776151197),(845,50032745381907),(846,1139547611097440370),(847,3186983),(849,76473450475232097086324940),(850,1121522765146996936),(851,3186987),(853,1346604327673872390),(854,1103481976277581939),(858,3357676757270472687638),(859,3547439),(860,120960172171417),(861,3186995),(864,9187577558973267247304),(865,846779546565034098),(866,100617260425262),(867,486447589735653418),(869,3547447),(870,72542633564303475236790304),(872,3416379),(873,842273745968218226),(874,6899902032168378056819),(876,63779392602162),(877,544971293066526745),(883,3547457),(884,7708211984171665776226566818062434),(885,481935193277063238),(886,121510062309490),(887,481917599077490714),(888,508942495779250208),(889,3318099),(893,3514703),(894,11806479192865622130736),(896,13356005721448725102666),(897,11806997166746556137504),(898,120411019985010),(899,3514715),(900,139104932815056),(903,891425033308082321392344514600),(904,950359589014364275),(905,8855419056111653896307),(906,118761148833927),(907,3449191),(908,896306371617738378730550288463),(913,109412029908202684592807978),(914,111225787599529898595065903),(915,7342801794834034060705374474338346),(916,1080992019109970070),(917,9150449851748313333792),(918,8634062628074497851506),(919,13872514559911175979064),(920,292766964819165209),(924,517973337956999210),(925,8080516178031825715357),(926,70730646877534465519370282),(927,28110587807869520008265734),(928,70729761325728686972256298),(929,3416435),(931,70730646787462470421659686),(932,487304290122605574295806762269036482232358),(935,108203325485551235583762470),(937,7261682063566002567025611843829807),(938,990463861641951598581708652594),(940,4243233054552609906714),(944,6715177854913420378158),(948,121509860581490),(949,562985691509030944),(951,886434588446978270551398080559),(993,14228791503),(1032,9150638968851158327395),(1053,307042983687456023622700843014),(1057,1139516821147631786),(1060,8486340029205837258813),(1061,1288079525166710806),(1062,9150512907648506642489),(1065,1892398),(1069,9187577553474769535182),(1071,139104395919520),(1073,3481959),(1077,100617260548153),(1080,11142297321521979711530),(1081,118760746180743),(1082,11806425149669892284448),(1084,19646963250823611354791942),(1085,16174522521),(1086,101167352135703),(1087,869297543829495962),(1092,282266651374322594358569009170),(1093,11437526296992653131814),(1094,8633923006042299809964),(1097,1121502422705283248),(1098,14027399318),(1100,563013732679901244),(1104,120409476538522),(1105,136904768422041),(1112,132505648308384),(1114,34456636623030742931537938),(1115,3449143),(1118,9335174029561348718773),(1119,1842040971433844776),(1128,16980353224),(1131,3481903),(1138,1139516820342284448),(1140,3416445),(1141,3514655),(1142,136905573728409),(1147,1139516821147631770),(1154,1695790),(1155,3416411),(1161,9298239982621621100591),(1164,9298212941231439749181),(1165,13208413754460270542886),(1171,1121522765012779208),(1174,3449203),(1175,8634062630277010899082),(1178,8486484158686758821927),(1180,136901480038553),(1181,3408064),(1182,102816753819802),(1184,8633918497494601515146),(1186,1918659564040838266886),(1187,32340684347767820887670790),(1190,9150639008432972570679),(1193,13651153631026661179442),(1195,103916399558813),(1201,13208332681418425950255),(1205,1318502717786347765770225310580742),(1206,139104597278781),(1208,8634062628076712738963),(1210,990912328639144083),(1211,3481963),(1215,3416427),(1221,102815948431406),(1222,9298086821201158496334),(1224,120411020452000),(1226,1139544860908855483),(1231,869298094189404320),(1232,9298212923639857995875),(1233,1504245711217672239),(1235,1035943376841785478),(1236,13893181590),(1238,972894081637777558),(1242,3506368),(1244,9335151511563212128460),(1246,1777868),(1248,11142914397693721042986),(1249,16711885004),(1251,8043645211177990488091),(1252,139101979762861),(1260,136903694032953),(1261,1914056233065988110),(1263,8486326530506415587462),(1270,1135043461982617789),(1275,16174973137),(1278,14497194144),(1280,869297544030929050),(1285,1080982672120594589),(1298,120410617782426),(1299,851278746333962378),(1305,16711827606),(1306,8634067138824709456076),(1309,11806479192865420607517),(1326,824257699399393415),(1328,139102114029721),(1330,131955691233486),(1334,14497235079),(1338,1035946675645563080),(1340,1121530463741853896),(1341,16711909584),(1344,15906570445),(1347,13208413754460270772294),(1373,96718234826095207838384153),(1376,1053958323832209555),(1381,34456525915544701768908806),(1387,12765709907790410670109),(1405,1666466560019808338),(1408,1666430276203339874),(1415,1558314196654506013),(1432,1378133375638200343),(1440,65289816507440175504367752),(1441,30829305680793252013359110),(1443,1139516821147566234),(1452,10268893322),(1458,16175038624),(1465,32038452901873012317683722),(1468,1139544862318362829),(1474,136901614207129),(1475,1121523865061171353),(1477,11806479192865622065184),(1488,10403111055),(1494,842273747645841542),(1495,842273747646120104),(1501,130306826453197),(1509,9335174029561080512725),(1512,1121530462131069129),(1517,13208413748962376736809),(1525,17531416866987303042629638),(1535,139104932724896),(1542,1121523315305357481),(1544,106115490054193),(1547,131953543487662),(1552,13288808598),(1558,11806479223652350337056),(1559,1747432393037717551),(1562,1819489987075645487),(1563,102816485294234),(1567,34457448275268036261675048),(1576,103366643761299),(1580,1121523865061097589),(1585,1053939631262097546),(1598,164380478373928),(1601,11437499272096421175334),(1619,13824811023),(1631,927847080649941007),(1633,17531121683048928624328710),(1642,986407078938722451),(1645,9335151508261589835914),(1651,1080994218401956011),(1654,55919534564749182701256838),(1663,1974499),(1664,9298140916629864972444),(1671,9335151511563211866284),(1673,1135026966354985116),(1677,9187577558973266985127),(1679,13577348635934797389872),(1682,1139516821147680944),(1687,132505916866772),(1703,1049465171511754958),(1714,136903292166328),(1715,1121502422637977753),(1721,927841582420713487),(1728,13208386729564038815782),(1729,1974318),(1737,896344757853309730557782392874),(1739,9298276032309361516649),(1757,101167352135833),(1768,9150404784419448447030),(1769,1121502422705234089),(1775,1058466323049701515),(1779,6899911046515666509959),(1782,136903225057464),(1785,120410617364555),(1791,101167352037511),(1795,106114684625049),(1796,11437499272096421175318),(1797,1139513522210095258),(1802,126447528566823),(1803,126456051392551),(1817,6125438744705404038538038238920710),(1826,131954280636463),(1845,213858702778378),(1847,1135026965348057115),(1849,120960776306895),(1854,13872496542763753201720),(1855,891425031574052344718489354278),(1857,767614100285683728870908674075),(1858,16624648692778191305195530),(1863,136903157973152),(1864,136903157612701),(1865,222654258888719),(1866,950361788171845811),(1867,1918673077040220094479),(1878,936862535235256395),(1880,1010267275345448851108805279782),(1881,7261399777570449922909246547361830),(1882,103916131229862),(1888,101167352037399),(1892,76169411027718040785748122),(1894,129205167022126),(1898,85770296107069),(1901,106114953125934),(1902,102816485367922),(1905,842267148361449518),(1909,1080983767806246939),(1923,119857237680263),(1930,198465539989514),(1937,8154420235271450837128),(1941,1139540462795194525),(1942,1139547610493157490),(1944,108203104088588605979025455),(1951,8486430115488344629263),(1953,9335151511563211907253),(1957,8855491099955487432747),(1962,837769596718465051),(1974,9298240005716868702286),(1980,8486448143090188738710),(1985,14630215707),(1992,9298212957725321977899),(2039,10470228001),(2048,106114751733806),(2049,1925166)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x116c2f882c516e5 0x194067831f08ce 0x1b746168549011a 0x1ec0a08407086a) (w 0x15421c88eb0f1e 0x100203dc04f0c56 0x10d436e807b0b3a 0x1ee027862b00aa)) (q (w 0x136c34d842b0289 0x443838065077e 0x101c21c88eb0282 0xaf445a829880cb) (w 0x2b2c0b78662819f 0x3c406780b51cd6 0x18e414140cf81ea 0x10043cb848102aa))) (q (q (w 0x101c03280ad0162 0x1164285832f019e 0x1fb43ea8355185a 0x49c45b87f70fde) (w 0xc21a86dd0352 0x15403d804f0c56 0x3dc20e40658036 0xfcc3ed40cf8bc6)) (q (w 0x20401b801100e2 0x17c40a084090522 0x31c067840709f6 0x19418f845b0a32) (w 0x1b740d4843911d6 0x1ec027862b086a 0x30d41e8405580aa 0x30b40318e930cb6)))) (q (q (q (w 0x6ba032c4350dba 0x1eec00684c307a6 0x1c436d877680e3 0xd941d780bf0186) (w 0x38c0c5864b0bea 0x6c315800301ce 0x13c3bf831f00aa 0x47c257834a80e3)) (q (w 0x9140e384fd0bce 0x1b4447482fd0476 0xfec7bc407b8316 0x31c05e8812818f) (w 0xac40568705026a 0x1b7c344845b0246 0x1ee0c5831f00f6 0x66416180811111))) (q (q (w 0x189c20384fb0be2 0xc7c146807b0ed6 0x6c001877f00e2 0x1f9200dc055009e) (w 0x1dfc18f86270cbe 0x1df202ac04f0036 0x10d436e80550836 0x6e027801b0efe)) (q (w 0x502027c4851359 0x6c3c0405580c2 0x1bac3c1401b81b2 0x8d2038c7890f0a) (w 0x3c06b407b8446 0x1ee15b807a817b 0x952035c06b09a1 0x118415640c7859e))))) (q (q (q (q (w 0xb5417882d902fe 0x88c61f40cf82ba 0x6dc36885f90286 0x54c35a86890562) (w 0xc7c146884b094a 0x42e16c837a81e3 0x13d40c98393051d 0x47e0a588328227)) (q (w 0x25aa095c4511055 0x18d407980690636 0x1b7403d87590456 0x108457d412d886a) (w 0x51653a86c10287 0x18fa089c11307a9 0x179c21089b91776 0x18820a5c5cf0ba6))) (q (q (w 0x54e275869901ba 0x27f40ea844b09b1 0x2b406e846b09d6 0x5e60ca8b4282df) (w 0x2740bfc0e31141 0xff40664181880e 0xb3423540cd8316 0x3bc0bc829c8327)) (q (w 0x26420bcc2471c12 0x5642f9419582b2 0x64e24281928333 0x5bc0d7c4810a1d) (w 0x121c06f88a282df 0x110c21440df85ce 0x246a0dbc5d30b9e 0x2d40bb810f002a)))) (q (q (q (w 0x50200ac1270e2e 0x23ac0408271049e 0x10e43778409080e 0x2d4059840a82ef) (w 0xa740348516837f 0x70e09388b7021e 0xd40b980690511 0x75c33382a4806b)) (q (w 0x4f432e85d70076 0x13a01dc0b3016a 0xe0c1c68485014e 0x48c01a812e809f) (w 0x36a01ac6910d96 0x10642368d13072a 0x1ae424089911a02 0x143c06e8a61069a))) (q (q (w 0x14c3be80a7815a 0x101c20b83328247 0x12040ca41238246 0x128209ec77d0a1e) (w 0x107c1d983a719aa 0x11427789fd14ca 0x2b428780dd0902 0x14c0e3c77d032b)) (q (w 0x1dec7c184ac83ab 0x16740ea877f0b3e 0x3c240815283ab 0x786287843911d6) (w 0x75431981812005 0x3642c9877f0b3a 0x101c07181f08303 0x1c053841508aa)))))) (q (q (q (q (q (w 0x12fc27684eb0f86 0x5fc20340a782ae 0x14c3be80a7032a 0x14c09e801c814f) (w 0x7209ec0d9082e 0x4f402981c7014e 0x12fc5b240a781b2 0xe2a0bfc0a702ae)) (q (w 0x3d540a04195845a 0x1dec04e8ca70a1e 0x664342820b032a 0x4f421c88eb014e) (w 0x14ca04ec17f00a6 0x5fc04e801d01ba 0x29c0cc817f1fde 0x29e06c8123013b))) (q (q (w 0x14c3be80450a1d 0x36404e859102ae 0x13644728544808b 0x13bc4fe869514ca) (w 0x143c0d781f302a6 0x10e420388eb03c2 0xccc053818100a6 0x14c3be809d008a)) (q (w 0x1df406e8406814f 0xccc02980a70247 0x29e06c809d008a 0x3c8c06d801f08d1) (w 0x22c442f8d010896 0x6bc28788eb02a6 0xccc2038439015a 0x1df404e80a7008a)))) (q (q (q (w 0x48a053c0d900a6 0x274022833300a6 0x258a022c0a70292 0x2634075409d8486) (w 0x187a053c80b1026 0x3a54178409d813a 0x37cc2aa40db8b4e 0x49c49685d30842)) (q (w 0x48e0fc81d281d7 0x1dea09ec1c90ef5 0x8343bd41538422 0x606114877a82ff) (w 0x2b020c6c1f90319 0x7e44ef419583f2 0x71e2a9877a8333 0x1dea0e4c4830ef5))) (q (q (w 0x374c3bd41d399da 0x7860fc8c1683ab 0x25020f8c1f90c5d 0x46c3bd41f383f2) (w 0x82e0fc84c48237 0x25c2106c1f91119 0x7e4631421183f2 0x89e2c3877a8443)) (q (w 0x1dea114c3df0ef5 0x7e42f240498092 0x8ce0fc8702845b 0xd72120c5890ef5) (w 0x42c3bd41f983f2 0x33e067877a8217 0x1dea121c4b10ef5 0x11400d415182a2))))) (q (q (q (q (w 0x93e02287808497 0x106135887b0081 0x18a431284471a9d 0x76435581c084a3) (w 0xa5c14d80370022 0x5cc2eb88711906 0xc640b584f684ab 0x1fbc123831b1906)) (q (w 0x26e10f809b04aa 0xac423f859d04a1 0x92c093892d0de2 0x1dfc12387810f16) (w 0x94212ad003008a 0x36412a425188fe 0xcc4378876e84ab 0x14741d88bff0292))) (q (q (w 0x153c34782b109a6 0x13cc4e185fb02ba 0x954134849d09ba 0x11480181270e2e) (w 0x3162130c24b051a 0x108428486d90a3a 0x2b4237846b070a 0x1c5c1eb86cb053a)) (q (w 0x5cc140c487024e 0x2aec158882b0f4e 0x10d436e86f10abe 0x11412d4283848e) (w 0x1d60d7807484b7 0x8ca08ac11507b9 0x1d40aa87810a16 0x11408a867f0a1e)))) (q (q (q (w 0xf5c34884350dba 0x984801859d00eb 0x4562c980d904aa 0x1e9c15c85770bc1) (w 0xfe20d7c4350dba 0xa1c641831b0632 0x91c1eb86cb0c4e 0x19d42a386fc8467)) (q (w 0x95618f86e70d96 0xc8208ac59b0229 0x121c2a04261843e 0x23c31386c101ee) (w 0x13d42e7827d0bce 0x49c49682470c1e 0x10d436e807b0c56 0xa260d58828811f))) (q (q (w 0x25fc38b81131049 0x44e093892d07ea 0x6c23f8bcb1ce5 0x4541b14299808a) (w 0xa961a388248547 0x24b425e82a30295 0x1dfc1238115024e 0x1e7c1a687b28297)) (q (w 0xa8e11982b9099e 0xaf60d783290eed 0x189c1ba82b111d9 0xa34022834d0a16) (w 0x179c15e84350dba 0x49c49684f50b9e 0x93c08f82a3048e 0x1dfc08a814b0583))))))) (q (q (q (q (q (q (w 0xa241588250858b 0x91c14684f50466 0x216a128c127125a 0x174c21082bd0922) (w 0x47c12885cf0bce 0x91c093892d0f02 0x1dfc08a80450496 0x29e208fc2c50296)) (q (w 0x6c2e785e708ba 0x49c49680450472 0x134c3da401b822a 0x6c08a8299099e) (w 0x52e08f877f048e 0x183c089845d011d 0x6c151814b0496 0x47c08a80450c56))) (q (q (w 0x454160877f048e 0x11fc42d401b8efe 0x173c21085e70496 0x91c3c482510ba6) (w 0x6c3c08127125a 0x6e02281150efe 0x1fec3fe87191001 0x23e3ff88071006)) (q (w 0x1d5200dc0d90035 0xb744a386970492 0xacc153863d03b2 0x5cc28f85230912) (w 0x1fc43f487f30d9a 0x1143f781ef0746 0x1adc21a86dd051a 0x49c496871707ae)))) (q (q (q (w 0x187a089c01b022a 0x8e43a9820f0b5a 0xa343ff88031002 0x5cc1588280823f) (w 0x20b4411809b0f42 0x91c36584350dba 0x6c089811f125a 0x49c38b83f512fe)) (q (w 0x11408a83d70d6e 0x17fc55d88310c1e 0x47c21a86dd105a 0xfd44bf801b0226) (w 0xf5c35b81270e2e 0x320a04dc045022a 0x156c0b9820f06b6 0x3cac49a414b848e))) (q (q (w 0x57c0b8856901f2 0x1bc403d863d05fe 0x20940d58849043e 0xc5c18c831b0296) (w 0x26c0dc87590ab6 0x1140898247023e 0x10d439b86dd051a 0x1c5c1eb86cb0d6e)) (q (w 0x4541fa897f024e 0x1fa204dc62b0036 0xf5c35b8045023e 0xfd44bf81270e2e) (w 0x26a07cc01b022a 0x10343f5409b81b2 0xeec1ff840f00c2 0x1c0439282a7070a))))) (q (q (q (q (w 0x1fcc3fc817312c6 0x1cdc3f781ef0fe2 0x1c5c1eb86b7086a 0x4541fa897f024e) (w 0x44e04d80f90036 0x11441682830351 0x45421a86dd051a 0x44c04d80f90036)) (q (w 0x6e40a5812a823f 0x36408f412b848e 0x3e404d81130256 0xf5c35b86cb0036) (w 0x3cc00981788037 0xe02280028027 0xa740878013080d 0x2b41eb86cb048e))) (q (q (w 0x179c36c84211466 0xac4123877711da 0x93c00182330572 0x36400d85030efe) (w 0x190c2f384048027 0x201c18b87ad0992 0x1d642ad80e70b96 0x2004123823d0372)) (q (w 0x19d402287e91006 0x26e08a801307ae 0x3e62af812d1065 0x3e441c83231059) (w 0x4b427b40f9848e 0x21d431a82b30636 0x183c21a86dd00f6 0x49c49682470c56)))) (q (q (q (w 0xc6418d8e8480f7 0x156c74180f301de 0x1ec4168f4b0eb2 0x1b2c281877f048e) (w 0x1adc04d801b0006 0xe009811507ae 0x26c00180f90efd 0xbfa001c1150026)) (q (w 0x1632009c56b065e 0xa00dc82d043e 0x9ec45e400381b2 0x45414685a701b6) (w 0x2cc719407b8006 0x3e624380948137 0x45403d885309f9 0x1bb427541138496))) (q (q (w 0x12441a681551d22 0x1ed402687b6823f 0x133c08f812d8f7a 0x183c127877f0006) (w 0x47e08a81130496 0xca43d0804d0f45 0x183c08f804d835e 0x1dfc12781130496)) (q (w 0x17f2089c1150006 0xc03d84fd08fe 0x201a03dc24b022a 0x47e4018801047a) (w 0x133c096834d0099 0x11403d811f00ea 0x454089877f0006 0x20ca001c24b0c1e)))))) (q (q (q (q (q (w 0x8ba026c82d0abe 0x36400140759bda 0x12f41e386a28007 0xa3470b8c8280f7) (w 0x21c2089c3d70d96 0xa08fc1b5042e 0x5cc04e412d9b06 0x20043ff82390372)) (q (w 0x49c1fa897f0e2e 0x1dfc089812c813b 0x52c14087a08227 0xf5c36586b702e6) (w 0x5c44a2414b848e 0x3bc0798e830636 0x208c0dc86ef0ab6 0xf5c36586b70296))) (q (q (w 0xac40a540ef848e 0xadc07740f38572 0x44c15882b30572 0x18ac08a8045013a) (w 0x276096824b0efe 0x9e430185bb1e59 0x2742d380db04f6 0xc08a828d09fa)) (q (w 0x47c147409d8496 0xc2ca809c81b7 0xa1c1968748813b 0x1c5c21a86dd06be) (w 0xadc75940ef824e 0x47c07782b30227 0x7bc3f787f902e6 0x16a402287f10fd2)))) (q (q (q (w 0x1c5c1eb86b70006 0x52e08a809d024e 0x20cc41180f304a9 0x4b40a587810256) (w 0x1adc365824b0c1e 0x45404e804507ae 0x21ec3de40f381b2 0xa341a9412b835e)) (q (w 0x3ce08a80f309fa 0x3cc3d8887b0f39 0xca422d829101ee 0xc267812b063e) (w 0x93c04e84350dba 0x114020409d8efe 0x10604e824f0006 0xa048c8bf0121))) (q (q (w 0x1df4001c0410b2a 0x201c11c87008083 0xcc1c8409d9002 0x45600382d681e7) (w 0x75c111826f0789 0x5ec2b884fb0c4e 0x159a073c0e7063a 0xc6419d412b881e)) (q (w 0xf5c31a86f10d6e 0x1d2c2fb412d843e 0x1a40318e9317d6 0x8ac3a182750297) (w 0x3403e893b0c6a 0xc02281ef0d9a 0x1e2c482859d0c1e 0x1c020824b096e))))) (q (q (q (q (w 0x6e403e809682e3 0x18c0d18789001a 0xbe435b83190636 0x1141eb86350de2) (w 0x12dc3c5821f0006 0x16740208905000e 0x93c31581710496 0x109c04085d2812f)) (q (w 0x1d0c13a814b05a2 0x1fb449d86350456 0x1143f981ef0d9a 0x1674125860f0006) (w 0x12dc08a4171920a 0x39bc0bb804c822b 0x92c08a804082ef 0x9d4009411589fa))) (q (q (w 0x5e62ce87888027 0x6e427a82df04f9 0x5e40bdc3d70d6e 0x1adc18c831b0346) (w 0x5c41eb86350de2 0x92c3078003012e 0x93c10f862b0b3a 0x20aa04bc5a1120a)) (q (w 0x18d4378804d02f6 0x92c307824f0abe 0x25c3bf89050b3a 0x3e44096404d8f16) (w 0x93c10f877f1716 0x13428184350dba 0x1674001878b012e 0x26a453c404d920a)))) (q (q (q (w 0x9a427e82f10066 0x13408a40338b42 0x157c0bb40978b3a 0xcc48280030efe) (w 0x25c125859d009a 0x96c2d0878b049e 0x276406840338b2e 0x1b12026c21f0de2)) (q (w 0x269c2b9900303c6 0x1e0a04bc18b1ef2 0x1c241b540d18066 0x11bc2168399074e) (w 0x45623f8a330e52 0x26e2073c0e70f69 0x139c265845f0286 0x24b423f814506fa))) (q (q (w 0x12fc00e412d824e 0x2b43c484f5025a 0x400c0858243022a 0x1e1c12580330082) (w 0x11c426980e6803b 0x400c53d87810e8e 0xdac1c283a702d2 0x11bc31b84310d16)) (q (w 0x11451987290c76 0x104121847f0216 0x39e00e80330496 0x282c3898d4f06d5) (w 0x42e019847f0c42 0x117c53d84d30c41 0x3040858bcb04ce 0xf5c34880e7015a)))))))) (q (q (q (q (q (q (q (w 0x92c23f80330082 0x763c58787003a 0x9146a782a10a69 0x11fc04b818b07fa) (w 0x74020824b027e 0xbbc07840978066 0x3dc0c383bf0e0e 0x1e0c18f87850f12)) (q (w 0x117c210824f0efe 0x3c0678a7b0f22 0x13f4303803308fe 0x10404b801d2006) (w 0x7e200ec78b0496 0x11400e8041994e 0x117c53d401d8066 0x7204bc47f0316))) (q (q (w 0x114020401d90a6 0xab200ec033003a 0x1d2020c0bb030a 0x19c4748849105b6) (w 0x524019804504d6 0xc00e877d0496 0x15e200ecd830007 0x14e42ac4075801e)) (q (w 0x249c3b484d30177 0x11fc001803314f6 0x249c25e80ba8183 0xcc21689f71a5e) (w 0x30205dc47f0006 0x1bc17181c5081e 0x1144da88eb01a2 0xf74056846f070a)))) (q (q (q (w 0x92c23f801d0066 0x11405d818a808b 0x92c1ee80ad1466 0xc2ca8033003a) (w 0xb0c0c7400380ba 0xce1798002803b 0x20fa022c6ad1a1d 0x1cba02ec8290b0a)) (q (w 0x20c44198133129a 0x2ee21a87510fbe 0x1f9a02ec05d106d 0x1ce227807308b2) (w 0xc064833d004d 0x71c388892e804f 0x3060018c37062a 0xa064c4f51055))) (q (q (w 0x96400140cf84a6 0x39e76e800281a3 0xa078c3370005 0xcfc00140f78682) (w 0x45676680028217 0xa099c1cf0005 0x41c00141098212 0x4160828002820f)) (q (w 0xa0a1c3090005 0x4040014145860a 0x3fe07f80028203 0xa0b8c30d0005) (w 0xc4c00141778622 0x5ee187800282f3 0x7020c3c3150005 0xcc126418f8066))))) (q (q (q (q (w 0x6a612f80028347 0xa0d5c98b0005 0xcf4001413d827a 0x6e619c8002835f) (w 0xa0e0c25d0005 0xd1400141c58606 0x78e1a18002839f 0xa0f7c3070005)) (q (w 0x280400141f986da 0x88e1e78002841f 0xa0cac1950005 0x94001422f92ea) (w 0x8ce6288002804b 0xa11ec5150005 0x71c001424386d2 0x91e5a38002838f))) (q (q (w 0xa125c0331985 0x163c001424d9a4a 0x9460198b30849f 0xa129c93d0005) (w 0x377c0014255975e 0x96e6f3800284b3 0xa12ecd670005 0x16f4001425f8b72)) (q (w 0x9e6705800284cf 0xcd213dc8430005 0xcc07e427d8066 0xa064ab800281fb) (w 0xa0f8c1f10005 0x126c0014283884a 0xa4676480028513 0xa0f9c1f30005)))) (q (q (q (w 0x184c00142998cee 0xa8e4ca80028543 0xa153c73b0005 0x21fc001420b8416) (w 0x8361068002857b 0xa160c6c30005 0xed400142118422 0x4460888002858b)) (q (w 0xa164c9c90005 0x89c00140298052 0x6860d08002844f 0xa021c0430005) (w 0x1b5400142cd8da6 0xb560198664859f 0xa011c0230005 0x734001402b8056))) (q (q (w 0xb5e2118002839b 0xa16dc8f70005 0xcc5f542298452 0x126024800285bf) (w 0xa171c6e90005 0x30dc00141898312 0x8b6116800285cf 0xa177cee30005)) (q (w 0x904001405b80b6 0xbce5d680028483 0xa02bc0570005 0x4c400140d581aa) (w 0xe0f280028263 0xfa20eec03303b9 0xcc01d41e58066 0xd601980348077)))))) (q (q (q (q (q (w 0x174a019c0330295 0x2cc040808303ee 0x9140a1872c8297 0x169c0e28d0e85eb) (w 0x188c00642f784d2 0x93217cc18b0782 0x39f4158884d1db6 0x12d217ec80b1026)) (q (w 0x62c17c860d087a 0x15217cc5010b66 0x1e0202ac3d70d22 0x1541098215046a) (w 0x37fa02ac4350dba 0x7440d042358562 0x31c0b342d985b2 0xb640d5805705de))) (q (q (w 0x31e083800c80af 0x84a17fc6c50019 0x340f581850046 0x1f9c6e885cc8047) (w 0x2044414430183ee 0x17a44d0882a8607 0x3dc0b343058606 0x71406885d8860f)) (q (w 0x1cc22c87e08613 0x1f742c287e680e7 0xc3e18b8176861b 0x1f62188c1cd05dd) (w 0xc4e3ee87db0e46 0xc56119804502e1 0x9a18cc47308d5 0x65a18dc2470356)))) (q (q (q (w 0x65e73581bf0e3a 0x1cf218ec69b03b9 0x13d418e431f9eda 0x25dc415883304c6) (w 0xf5c34881210806 0x101c071818684c7 0x77218ec0ad0086 0x72e1df84f50396)) (q (w 0x6ac17b41dd8242 0x5440b342f79b06 0xbbc21b892e82a3 0x400c0604321822a) (w 0xc8e48281c70642 0x9de25e82770955 0x322039c07309c5 0x5ec11d80eb12a6))) (q (q (w 0x2ec02e8073062e 0x49c49684350dba 0x1e2c227879080e7 0x32618b87890f1e) (w 0x5fc064824f06e1 0x10b413b8d8300e6 0x6cc08a892f0842 0x24141918009059e)) (q (w 0xb942544073838e 0x96411440c98972 0x4d4536838f09fa 0x3240c583af0ca6) (w 0x12ac1ec84e68193 0x5fe4f681a4826b 0x1762039c0730191 0x1c9c4004229838a))))) (q (q (q (q (w 0xb6c18b8375049f 0x25dc21a86dd02f6 0x6cc18482598806 0x6ac80182ef1b06) (w 0x964336804485cb 0x241417280091b06 0x6ac0d980732006 0x20842c28818808b)) (q (w 0x1c643c34259902e 0x23ac035878904c6 0x1df420189770872 0x1e2c12c8905063e) (w 0x1cc80181b3008a 0x96440d40459b06 0x19b423d826480d7 0x1df406e829c84b3))) (q (q (w 0xddc0b481870476 0xf5c36581d30426 0x4004173816684c7 0x1da0c0c2630302) (w 0xb3a03bc181038e 0x1de48280770012 0x7744004181808a 0x11c3fd87fd0ffe)) (q (w 0xb3c0bb807d062e 0x10e437d88eb008a 0x1cc801840312ee 0x207a022c9050302) (w 0x15a423986c7077a 0x19142e182fd14da 0x90415885e705f6 0xa0c482800f0f16)))) (q (q (q (w 0x6cc0d782db049a 0x381c08a84350ea2 0x6ac16b81672002 0x60606e839a80fb) (w 0x1f840eec7610e81 0xac40c087db0fce 0x8ec0e2899f06e2 0x400403e89050b5e)) (q (w 0x11403982d702ce 0x45427e81ab0366 0x606073827880fb 0x1ff421080fb0d05) (w 0xc5c0e280470ac6 0x90621c87070c56 0x12041b780e102b5 0x339c54083f107ee))) (q (q (w 0x3c1208cdb0c8a 0x241409e800909fa 0x45427e807d0622 0x386022818100e6) (w 0x6063ed81dd0fcd 0x1c20eec1c502fd 0x30842738385081e 0xe6a038c48116b2)) (q (w 0x4f403885190a1e 0x5ec11d8181022a 0x1e2c31182d303ba 0x241418881b3001e) (w 0x45427e807d01c2 0x1166c18073008a 0x91c038c0470f01 0xafc1cd407d862e))))))) (q (q (q (q (q (q (w 0x2b5c3ec40e182de 0x1f6c3ef87a90fce 0x59c703877701c2 0x8ec17382bd041e) (w 0x38621c8707030e 0x347c34d81d70495 0x542b583bf0d8e 0x201c40087fb0242)) (q (w 0x1b7422c87fd0ffe 0x10e447584350e6e 0x1df43c580e1002b 0x200a070c177062e) (w 0x11640708edb002a 0x1b7448282e70efa 0x1f40bb8317086a 0x5dc3c780732006))) (q (q (w 0x1f8200acd83008a 0xc0a022c7df061a 0x12042e687770306 0x2a0421084730efa) (w 0x19142f381111776 0x49c49684bd1a1e 0x1e242c2878680e7 0x1cc03ec7910f16)) (q (w 0x6ac0d98d8300e7 0x38608a801503de 0x1f7a04cc0990795 0x58c01841118626) (w 0x13e42ec828b0132 0x2b403e84811a1e 0x38c20381110a1e 0x3846c1840312ee)))) (q (q (q (w 0x4540d581ef120a 0x1f5a018c0150366 0xc5c0384099808e 0x4e413d817100e3) (w 0x540188107097a 0x22c078816681c3 0xc5c3c7845909c6 0x44628784810117)) (q (w 0x1f7c3f3844f0fc1 0xc2c10941158fca 0x444240800d03d6 0x18418b81150a1e) (w 0x282088c0ad0282 0x45408e81190932 0x92c33d81d903b6 0x9b403980370cb6))) (q (q (w 0x4408882a102ca 0x38c0a084070296 0x1a0436e81070212 0x24b421c88eb086a) (w 0x1de40189003024e 0x360c00a810501c2 0x1fec01b81ca8023 0x93c3fe87ff1002)) (q (w 0xc5c0d7809908b2 0x10e437d84350dba 0x1e3c801840312ee 0x23ac20381410296) (w 0x400c093892d0872 0x540718049062a 0x4448290030062 0x11640dc84e280e7))))) (q (q (q (q (w 0x22e3c783170116 0x22c119871308d5 0x101c056850f0902 0xc400a80e30efa) (w 0x241480184350dba 0x466c180730022 0x191433083ed1469 0x91417c8a27097a)) (q (w 0x13f408481050316 0x5400889052006 0x35411b85ae8063 0x12046108155003e) (w 0x1df420380ad0a1e 0x38c0e6810d05de 0x4427e8143027a 0x7e00a90030062))) (q (q (w 0xa8c78382fb0391 0x1a0a039c2250512 0x158c18b8421008e 0x11e21c870702e2) (w 0x12043be81830eed 0x179c17d846b08e6 0x1cc02381450c86 0x2b40e6800f0f1e)) (q (w 0x5c2023c0e3080e 0x554275407382fe 0xea417681d28117 0x22c78380ab0732) (w 0x30840ce807301ce 0x1df40b7850f0902 0x5040568061008e 0x38c21c88eb080e)))) (q (q (q (w 0xc4007801f002a 0x400c27e81cd120a 0x9a008c0d90022 0x6240a840158b8a) (w 0x360c03e401f8356 0x440d981ab002a 0x24140604027a006 0x1ed2013d003004e)) (q (w 0x3a43de87b30b0a 0x11406e84071dd6 0x540ab8d8300d6 0x440d981ab003e) (w 0x56801802700ee 0x3bac3c488990f21 0x55c3be850f080e 0x7140d285e705ea))) (q (q (w 0x7c0b381d5062e 0x241416b81ab027a 0x7e09f90031b06 0x1843be80a30425) (w 0x9e1eb86cb021e 0xc60c58d650d49 0x3b6c3be850f004d 0xd3c00f81870476)) (q (w 0x546c182d70636 0x170420340158022 0x143c06e80de803f 0x38c3be8407015a) (w 0x16c200ac011002a 0x12f403e402788fe 0x11fc09a80c10366 0x444829003038e)))))) (q (q (q (q (q (w 0xd8c09640479b06 0x444829003097a 0x29ec265850c80d7 0x2b423584a3085a) (w 0x1ac071840708fe 0x11e6c180470022 0x1ae26f868b08bd 0x134c3148b8502b5)) (q (w 0x249c53d86570756 0x11fc5e5842f00d6 0x11c00a80110092 0x113453c4049920a) (w 0x11fc26f845f00d6 0x15641d5842e80d7 0x1ac4938a7b06fe 0x44482804908fe))) (q (q (w 0x6c2023cd83008e 0xc43768e8f01a6 0xff40c585f5048a 0x4fc018c09708fe) (w 0x1260088047120a 0x128c2b180270265 0x42409f8905012e 0x9e00880470092)) (q (w 0xe040ae802505c1 0x24146c182f705e2 0x1e02012c13f2006 0xc5c0aa87770e62) (w 0x29e2024c17b0522 0x1243be406b97a2 0x29ec22f806b05f6 0x360c00a800f09d6)))) (q (q (q (w 0x9409f823d120a 0x560088047004e 0xe62012c1b302ed 0x11bc44a81551e0e) (w 0x3c05684eb14f6 0x54071801f080e 0x11c482802708fe 0x32008c0d90022)) (q (w 0x36ec3bb40158212 0x138c31382b1058e 0x7e0298179062e 0x1b62013c255030d) (w 0x108411d85d3060a 0xc8413b892f0d8a 0x49c4968137027a 0x2d02023c0110192))) (q (q (w 0xe640e883ad0502 0x2fc2408c21055a 0xac416387770082 0x5dc18b87810c4e) (w 0x36409b80470f1e 0x400c482801100a6 0x33c11481a8808f 0x189c15882a88093)) (q (w 0x59c0e8811a80d7 0x400c008804904f2 0x1f2024c13d0356 0x1de02481b32006) (w 0x6a4160844903b9 0x400c27e801100ee 0x61400640498092 0x8542b889c680ef))))) (q (q (q (q (w 0x4bc20380610426 0x36402980ad062e 0x67c01082128117 0x9540e8808b0c76) (w 0xac0bb81870382 0xf5c34880470c56 0x241400880490532 0x10405f863a8043)) (q (w 0x10615882c70eee 0x104045c30f0c4d 0x1e3c06c801f0382 0xa642018977011e) (w 0x11c024802100a6 0x7e0089003120a 0xdaa010c0570021 0xac23f81370e52))) (q (q (w 0xb640c3804304aa 0xac01340418532 0x10e30481a0804f 0x61c02182b10115) (w 0x100c4bb808f01b2 0x8414c8041004e 0x44029801f05b2 0x7e6c19003120a)) (q (w 0xefc090869b0395 0x1ffc40087fb0ffa 0x25dc21c86fb11d6 0x54c08d40218806) (w 0x7c0a1813d0022 0x41c17f8010804f 0x1762020c01f0212 0x104023c0cf028a)))) (q (q (q (w 0x44801801f0056 0x14c03580208093 0x59c0e8890501b2 0x5c418b80f70092) (w 0x400c013801f008e 0x88a010c0110056 0x7440b3404786e6 0x4c4300826b008e)) (q (w 0x13f4029802b0042 0x44013801f01c6 0x21f42034021a006 0xf5c373835f0562) (w 0x11c18b8170808f 0x23c013801f01c6 0x25dc0108041120a 0x4402990030806))) (q (q (w 0x340168670808f 0x49408581e302ce 0x3fc0a4801100a6 0x1de40b8801f0202) (w 0x24140478047029a 0x8401380530082 0x400c008840312ee 0xac47608406801b)) (q (w 0x14c0c2802d80aa 0xbcc084863a8083 0x38c20380ad0082 0x241400f81c1004e) (w 0x3606c8011001a 0x340d4844900e5 0x400c27e80110042 0xc1c0b8400d804e))))))))) (q (q (q (q (q (q (q (q (w 0x360c00640218056 0x8616c8020801b 0xd5c5d081eb0425 0x42403b8eb5055e) (w 0x1060298105020e 0x23c313831d10d5 0x7c02983170082 0x25dc00680270042)) (q (w 0x241480180110806 0x8606c802702e2 0x3402011c02304bd 0x89c23f893902b6) (w 0x4c432683570046 0x97c11e85a70892 0x400c27e80530042 0x9c008800d003e))) (q (q (w 0x14c06c802c8043 0xa7c00f802701c6 0xb6412a802b0086 0x84008800d0352) (w 0x2002006c8531b06 0x329c11840119b26 0x93200fc40311ae 0x16741108cdb050a)) (q (w 0x24005846b134e 0x6bc13287110126 0x7a010c00d05b6 0x7e0d9800d0b3a) (w 0x7c01081b300f9 0x1c4404989a6803f 0xb3c0c3859d0012 0x2062010c01f0013)))) (q (q (q (w 0x3cc2011c44f088a 0x9e41588331b2e 0x8c26684af045d 0x45430c878f004e) (w 0x61c18b81950476 0x91c15e82a1059e 0x24b42018863003e 0x860068021024e)) (q (w 0x28ca011c0270fcd 0xb3c0c381950126 0x3400f80210012 0x7e03388028013) (w 0x862e381e90bb1 0x240068e4500a1 0x3cfc10240278366 0x1ffa016c21f0c7a))) (q (q (w 0x7c01185ff0b0a 0x218c05d805d008a 0xec0a040418806 0x167465f403b821e) (w 0x15243ff87d70076 0x69a021c9b511d6 0x10e0218047861e 0x10a024c0090f01)) (q (w 0x10e00680270012 0x20143eb839d1001 0x100c43180470ffe 0x240068043003e) (w 0x1e1a013c0d9004e 0x94006821f10e2 0x100c46b8635062e 0x1f62021c00d0092))))) (q (q (q (q (w 0x87c0f380430b3a 0x3aa023c00d0092 0x101c3ed81b3010a 0xcc0a582d102ee) (w 0x19cc02181f70fbe 0xf5c31580270c1e 0xc5c004893b0e86 0x87c31a86f104ea)) (q (w 0x1e2c023800d0092 0x235c2ce802c8087 0xc5c012802d8806 0x6da023c7810c6a) (w 0x19a438c823f0dfe 0x52c05a81bf128e 0x148429181bb0386 0x8e40b9858508e2))) (q (q (w 0x1ffc40388010ea6 0x20aa024c40310c6 0x21c2009c8230026 0x1bc418b8013004a) (w 0x1cdc024821f0c6a 0x9620188d7086a 0x11c4030812b1ae5 0x8ac39287010402)) (q (w 0x1f5c0fb80450fbe 0x25fc01287dd0fce 0x10d439b893b0e86 0xa5a012c60f008e) (w 0x3ba022c23f0566 0xa94416811f0226 0x10c012878a808f 0x3640138009001a)))) (q (q (q (w 0x164c00581228013 0x91c16d861704ca 0x15ec03885c68017 0x9600680090016) (w 0x3a4a013ce150019 0x20c461a888b0492 0x1461ed84708087 0x235c32e88710086)) (q (w 0x49c45b80450806 0x2d410d89468087 0x43c2eb803b0296 0x114496843911d6) (w 0xa3a02ac127116e 0x15c428d81d90606 0x10c02a81fd050e 0x24b420188630b52))) (q (q (w 0x3a4c1044043824e 0x92461a80b5128e 0x222c28d81910536 0x20a441181670576) (w 0xbc01380450086 0x22dc20188d70c56 0xd7a013c00d024e 0x171c18b8571003a)) (q (w 0x1ce42aa856907c6 0x7621a86dd0c56 0x11610081fb0ce5 0x17b435e81e50b9d) (w 0x164a38005016e 0x943c080270ef9 0x9600680090016 0x70c0dd8f151cfd)))))) (q (q (q (q (q (w 0x258c0b383db0322 0x200411c8173005e 0x18ac2d487ff0fae 0x1e22013c40310c6) (w 0x36a017c17300a2 0x7f43c4828709ea 0x16a40b9802f00aa 0x100c43188d70c1e)) (q (w 0x18ac3c38127125a 0x5d41f1883a805f 0x235c10487390aaa 0xbc3be40578806) (w 0x943078593004e 0x2e004800d0016 0xea012c5930011 0x242013c43911d6))) (q (q (w 0x11641658273074a 0xbe15d86dd0ea2 0xee11f82b5052d 0x13d43338bdb02bd) (w 0x52c05a81bb036a 0x218c087865d004e 0x5cc01d892d0806 0x3a5a02ec127116e)) (q (w 0x251c39c85d503be 0x29c27a824917b6 0x1a40378597101a 0x100c431803b00ba) (w 0x5cc093892d116e 0x19a4758403b801a 0x52c05a819b0376 0x24b408785d70cba)))) (q (q (q (w 0x218c0b98507024e 0xec3c7406b8806 0xe44a2403b8f0e 0x1ce42aa82dd0ade) (w 0xf9c39f40398cba 0xb7c13884cd064a 0x6423840718112 0x50401e807102ea)) (q (w 0x1d7c21c88eb021e 0x1b4093892d0b9e 0x10d43a8840310c6 0x1b42cb8d7280db) (w 0x7dc3f28dd10fbe 0xec3ee83010fce 0x340128127125a 0xe22038c00b0012))) (q (q (w 0x5cc4b185070742 0x9c27a806a80e7 0x1bd409d807280d7 0x251c01c40738cd2) (w 0x214137814f0073 0x65c203829b053a 0x13d479884710742 0x18c2cb880d102a)) (q (w 0x5cc035806900de 0x100c431860f0b52 0x1e1c0068127116e 0x24038800b004a) (w 0xe840cd85308013 0x11c405282070032 0x26004877c8017 0x22012cc7d031d))))) (q (q (q (q (w 0x3044438400981b2 0x3c43c3840311ae 0x2417382530366 0xb43c04071801a) (w 0x2417381b30f16 0xb63be8071001a 0x594116827f1e85 0x1de2c2878880e3)) (q (w 0x5e406881e104b1 0x218c01180770366 0x8e03880f10806 0x2f6c12480690071) (w 0xa94416861900ba 0x9b401188371072 0x49c496840310c6 0x224a011c78700e2))) (q (q (w 0x8e078802303c2 0x6ec01cc3a1037d 0xfec0e18f3108e2 0x21d415b801b0c7a) (w 0x22f43c0805900ce 0x235c21a86dd01ee 0x6e0b9840310c6 0x148c25381bf0385)) (q (w 0x49c49689770092 0x218c79883a10376 0x1660b984710806 0x7e05d8041003e) (w 0x76402c80630049 0x21d415b863d00aa 0x10d436e80490c6a 0x24b4201897711ae)))) (q (q (q (w 0x200a012c173024e 0x183c0128839008e 0x9b40b9801b003e 0x6e201886311ae) (w 0xc5c00988bd1051 0x87c31a88750576 0x8c00d88250ffe 0x6e21a87370dba)) (q (w 0xe142078ead0aa9 0x1d3c543853f0402 0x7e030840310c6 0x34016801b0ef9) (w 0x5cc2ea401b8012 0x964ed84028047 0x40a016c5930035 0x3c444940418166))) (q (q (w 0x3c41298370808f 0x6ec0b583268093 0x94103810f036a 0x1ca02ac40311ae) (w 0x5cc020806900de 0x218c01185d7006e 0x8e09388b70806 0xde016800d0f0e)) (q (w 0x1a403188790f01 0x16a4136804100d6 0x11c0b98127116e 0xec3078037042a) (w 0x1e1c016801b0012 0x10c3c04037801a 0x183c0de806a8077 0x12401d85a9001a))))))) (q (q (q (q (q (q (w 0xdc3158023042a 0x6c004878702e6 0x3643be800d005a 0x2342ce87828013) (w 0x6e006800901c6 0x1e3a011c5e9005d 0xe4238402d80ca 0x100c43187891e62)) (q (w 0x504031878702e6 0x1a440718407011a 0x6c004800d07ae 0x168465340098efa) (w 0x155a00dc009001a 0xbe00683d70d6e 0x1c440b381cf02f1 0xde243846b05d2))) (q (q (w 0x174413984210631 0x9b401b88050bda 0x1d4410280550366 0x38c35b80ad086a) (w 0x24b41eb86910282 0x43c0588799024e 0xa54149800d1c8a 0x1e2a01bc10f005e)) (q (w 0xbc149803710ea 0x3408784350dba 0x20b41158800805f 0x1dda017c00d005e) (w 0x84388846b090e 0x6bc038824705b6 0x2c40a080e3005e 0xf5c0878691015a)))) (q (q (q (w 0x81a010c595001a 0x6c010402f80f2 0x242cd877d0012 0x86c01188368037) (w 0x10d40f38913043e 0x22010c359035a 0x144423740238b36 0x8ac2438807170e)) (q (w 0x28ea01bc8390f4e 0x39ac07e8c2f0566 0xe144d183c3077e 0x20b43d1848708de) (w 0x2cc056802f043e 0x5ea017c0b50162 0x11c12c81670372 0x90c0d98025042a))) (q (q (w 0x17740b780398422 0x1b9c37d802f0f02 0x23ac01b814101c6 0x43c05680b10872) (w 0x6c01183d70d6e 0x2022017c00d0012 0x97401c842107d6 0x121c3fd8c0d08d6)) (q (w 0xbc407879b0456 0x2b405880e3006e 0x23ac00d810f0282 0x8c00684390e0e) (w 0xbe0068ca70012 0x251420883c3028d 0x1b642f685eb0cd6 0x82410e8219052a))))) (q (q (q (q (w 0x28940d98421004a 0x1bec10881930486 0x341eb86b70872 0x1e9c403816f015a) (w 0x2cc4198839107e 0x1e3a01bc0b50162 0x1084104829512a6 0x64c1218a250366)) (q (w 0x24b41eb86b70422 0x1ddc056800d024e 0x38c087816f0162 0x1e0421c88eb0282) (w 0x43c2818021006e 0x10e4475814101c6 0x16c3d74037801a 0x1e6c24f8325022e))) (q (q (w 0x3db404f88130ff6 0x2c40718037102a 0x10e4475810f0282 0x140c01084350ebe) (w 0x240178ca7001a 0x6e011800d0036 0x6a010c9470411 0x242d080090b2a)) (q (w 0x115c06540098efa 0x2200dc06f07ae 0x329c0fa402388c6 0xbe3c5800d043e) (w 0xab201bc00908c6 0xcac1af403984b6 0x17c33e403b8586 0x1b423c40418d22)))) (q (q (q (w 0x11e2ca80368087 0xf402b81fb0015 0xf5c35b807f09ea 0x1a7c0be80208093) (w 0xe22010c21b185e 0x360473f83a109ca 0x13d403481ff08e2 0xabc2f78b0080ab)) (q (w 0xf4005816902da 0x43c0a080ad00fe 0x13d410b821b00aa 0xf5c35b843911d6) (w 0x156093892d0e2e 0x1a4c0d0871f0e1d 0xcbc19682b1029e 0x1c5c3078571050e))) (q (q (w 0x18b439c4059824e 0x8ec2e781fb0c4e 0x5a40d082af0562 0x13d4024803d0016) (w 0x1fc10b87870f12 0x6c35b892d015a 0xf5c09380cb011a 0x164c231806f0c1e)) (q (w 0x11c3c1800d0b52 0x11da00dc0370012 0x30d461786670d3e 0x15342e7405b8436) (w 0x5c0d189a30412 0x30bc01086bb0032 0x1760c782088043 0x16c3538001002e)))))) (q (q (q (q (q (w 0x610b807f185e 0x24b421c86fb0041 0x1bc1eb86b7024e 0x21c0428952802f) (w 0x101c087806900ca 0x1b62010c127125a 0x19202dc0810106 0x164c01b405f80d2)) (q (w 0x19cc10b804880c3 0x23406588311052 0xd7a032c3d700de 0xac41e588d112da) (w 0x18ec01c846b10e6 0x19bc03d802b137a 0x2b41eb86e70416 0x3404680e30196))) (q (q (w 0x11c41c3800480d7 0x86c01e805703f6 0x20cc33984f5042e 0x1fc032806b1056) (w 0xa3403780cb011a 0x24b41eb86e70b52 0x173a002c00d024e 0x11c411d80190152)) (q (w 0x15c0d981fb030e 0x1fc01e82170436 0x43c0a0867301c6 0x24b421c88eb07ae) (w 0x14200cc4f5024e 0x3602028c1fd03fe 0x173c00e8611008a 0x16d4106823b019e)))) (q (q (q (w 0x1442b88287062e 0x205440684f50032 0x24b4002880b1026 0x1841eb81270e2e) (w 0x3401b85a90012 0x16011801b008e 0x20a43398c2d0001 0x127a000c6b70dce)) (q (w 0x10a41bc84410aea 0x1bcc35d81a312a6 0x85c10d8c35185e 0x663738c2d0ce6) (w 0x1bc093892d051a 0x32c046807f07ae 0x5b4353805c803b 0x1adc3398217185e))) (q (q (w 0x30b400e8121008b 0x23403f80010f1e 0x16a4146806f0196 0xf5c373843911d6) (w 0x62000c549001a 0x23ac0a0804501ea 0x30b4093892d0872 0x8402d83d70dce)) (q (w 0x8402d805f0033 0x44058813013e 0x342d4828d0a92 0x94431340018c56) (w 0x17bc19686bf0b9e 0x2c0ba816d0cce 0xc0c339803d042e 0x49c49688311052))))) (q (q (q (q (w 0x1fc1eb86b700de 0x19ca005c0cb011a 0xf5c0378823002e 0x5e065808d00fe) (w 0x17a400c84f50085 0x17a461680170033 0xf5c373806f0016 0x8402d805e8017)) (q (w 0x202c409809f0032 0x1431580010016 0x3400d80470046 0xdc2d48009051a) (w 0xac431686268003 0x5a40fd81a10e72 0x17bc349871f1cfe 0x85c09387170c1e))) (q (q (w 0x2002c0590436 0x124416400b8b3a 0x10410b821f104a 0xf5c307810f0282) (w 0x101a00bc43911d6 0x38cc13e80e500b6 0x18f42f3819103b2 0x6840b48d1b031a)) (q (w 0x18d410f82b104ea 0x661eb86b70de2 0xcc2e7808908f1 0x68468d82750bce) (w 0x1442b882870562 0x64412882d054a 0x1684011801700d2 0xa34006862b0b2e)))) (q (q (q (w 0x24b400584b70c1e 0x6e0048001024e 0xb8c11d84950ff9 0x50405680e30332) (w 0x10e44758053021e 0x49c49684350ebe 0x200ec3f512fe 0x1458040218b42)) (q (w 0x20b441282a50332 0x43c00b822b015a 0x20e2002c127125a 0x12dc00280690032) (w 0x6340b18582800b 0x3437882b10342 0xa9402a8058802f 0x1400b882d104a))) (q (q (w 0x12dc30783fb001a 0x6c01180210b2e 0x1600580090002 0x3400382f303e5) (w 0xab2003c007018e 0x50405680fb09f2 0x10e44758053021e 0x14400f400b8c56)) (q (w 0x5a4315802b0016 0x200c40088050e9e 0x2e093871700a6 0x27400882010039) (w 0x8e43a7800b100e 0x20043ff88030ffa 0x49c38b8053100a 0x1762005c3f512fe)))))))) (q (q (q (q (q (q (w 0x46015820d019e 0x20fc41984f5003d 0x16ac02d82d0802f 0x5c016878f0f0a) (w 0x1a418b80110f0e 0x2c1158635043e 0x1e2c2ce8007001a 0x2400080050042)) (q (w 0x162c0b48234800f 0x20043ff88030e9e 0x2462005c053100a 0xa9c13085db0a96) (w 0x6cc181861102ee 0x8ec10185d30ba2 0x37fc155816102d2 0x87c15883170072))) (q (q (w 0xf5c35b86f10c6a 0x7b4093892d0e6e 0x10d427484210186 0x1c54239800b0f16) (w 0x49c38b859d000e 0x24000800d0042 0x3640008597000a 0x16722872a8003)) (q (w 0x1e2f38ed50695 0x189a004ce450049 0x38c166400b8096 0x3401f8141015a) (w 0x3403780010052 0x32a008c0010052 0x343be87830a1e 0x99a00cc671002f)))) (q (q (q (w 0x21d410382b102d2 0x6e000800d043e 0x7c200ec4630031 0x10ec164822314ba) (w 0x15e453d89bd08c2 0x91422482e113ee 0x165467f82c503f2 0x40d4800d0006)) (q (w 0x235c36e801a8007 0x44037868d0d0e 0x1e2c0008029001a 0x6400e80d90006) (w 0x2de44e1815c8007 0x6600082690d3a 0x6e0008257075d 0x76000847f00e9))) (q (q (w 0x2c400fc03507ad 0x343cc87d70ffe 0x400183fb0052 0x8e06280028043) (w 0x7c3cf40218042 0x1a403183ee804b 0x1cc408784070736 0x94000800d0572)) (q (w 0x962878001001a 0x400680350f0d 0x943be402b87ae 0x8400083fb0052) (w 0x19a010c0030046 0xa400686f10b2e 0x1e0428c800107f6 0xc1fd80290042))))) (q (q (q (q (w 0x5a001c6710002 0x5e2d0800300a6 0x7e000801f0019 0x1df400b850f0055) (w 0xe06c800300a6 0x1f5c3ff8cbf004d 0x166c2a4800d0b3a 0x164c2ce802e802f)) (q (w 0xd9c3bc4017802e 0x863c28e1708ea 0x400182eb0171 0x2b42c087808047) (w 0x5a412f8223062e 0x235c4e082070366 0x1bc1fd80110d1a 0x3472280010052))) (q (q (w 0x5e06c80170b26 0xbc424380f30179 0x7a012c0030002 0x1a400981730136) (w 0xadc159873711ae 0x18d421a840303ea 0x4e006821f0de2 0x17f2008c1290021)) (q (w 0x9e00180010922 0x139a015c4130005 0x12040c58e7308be 0x35a016c0030002) (w 0xc2019c0030002 0x165400240318212 0x9e3c08027001a 0x6401984bd0049)))) (q (q (q (w 0x9625e802c8033 0x2cc445821b05a9 0x1de428d803b023e 0x1e1c0108e170f12) (w 0x10d436e80010f1e 0x100c46b8127116e 0x1df4010c00d0f02 0x13f400c8433004a)) (q (w 0xac00b8001004e 0x9600080cc8033 0x13415883b90f15 0xc248800d0016) (w 0x29ec275840f02aa 0x6400080f9001e 0x943c080030922 0x8c00a801a804b))) (q (q (w 0x5600184810a56 0x14056819d1a5d 0x3c3c08025021e 0x346538001002a) (w 0x160018481012a 0x91402780310265 0xd4400183fd0c9e 0x5c00284fd0002)) (q (w 0x5600e802e801f 0x12bc158800711d9 0xd34739800b0f22 0x23a400a80030922) (w 0x3c3c080191276 0x1427e8001091a 0x417c4007802e 0x1c00b84fd0032)))))) (q (w 0x3b4401400b800a 0xe14210891b161e 0x2b42408c2108d6 0x20143fe8173003e) (w 0x343eb87ff100e 0xf8006 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,152),(2,127006479400992),(3,136902084050976),(4,1080969466839646222),(5,120409409634336),(6,46),(7,59489971149094590477543981444971888672),(8,12886401056),(9,623992510446321882344326619168),(11,1925312),(12,139101107306528),(16,5030617007165278096156080501874720),(20,12281856078),(87,106113610752114),(108,33),(147,420),(152,100616723734642),(309,12886179873),(767,4464621008333423632416),(907,3449191),(1085,16174522521),(1155,3416411),(1181,3408064)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (w 0x343c585ff0025 0x4c43d80208027 0x1c5c005800f0006 0x5c49d8907024e) (w 0x1df400c8005000e 0x1e008800581b2 0x4c40d980090019 0x1bc003826b10f6)) (q (w 0x40148003001a 0x40574005800a 0x2800302b2 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h8 h31 h55 h59 h61 h72 h79 h95 h107 h112 h123 h125 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u111 := (R u127 (R u112 (R u107 Z2414 107) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4074,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1141,(R Z1979 u55 55),Z2998⟩,⟨(R u1 Z420 1),(R u82 Z1325 82),(R u112 (R u107 Z2256 107) 112),Z3451⟩,⟨Z652,(R (R Z1473 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3733⟩,⟨Z951,(R u98 Z1739 98),Z2789,(R (R Z3903 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4132,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1197,Z2064,(R (R Z3118 u123 123) u128 128)⟩,⟨(R Z483 u2 2),Z1370,Z2307,Z3500⟩,⟨Z700,Z1506,Z2653,Z3800⟩,⟨(R u82 Z998 82),(R u34 Z1802 34),(R u127 (R u119 Z2849 119) 127),Z3935⟩⟩,⟨⟨(R u65 Z225 65),Z1242,(R u34 Z2122 34),(R (R Z3225 u125 125) u128 128)⟩,⟨(R u107 Z554 107),Z1406,Z2361,Z3572⟩,⟨(R (R u15 Z747 15) u31 31),Z1533,(R Z2695 u114 114),Z3833⟩,⟨(R Z1048 u17 17),Z1867,(R u119 Z2895 119),Z4018⟩⟩,⟨⟨Z300,Z1277,(R u107 Z2200 107),Z3321⟩,⟨Z617,Z1436,(R u112 Z2474 112),Z3616⟩,⟨(R u82 Z906 82),(R Z1629 u31 31),Z2736,Z3874⟩,⟨(R u18 Z1094 18),(R u34 Z1910 34),(R (R Z2961 u123 123) u125 125),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1155 u31 31) u55 55),Z1985,(R Z3015 u114 114)⟩,⟨(R u1 Z426 1),(R u82 Z1332 82),(R u112 Z2261 112),Z3462⟩,⟨Z664,Z1490,(R (R Z2619 u55 55) u59 59),Z3741⟩,⟨Z963,(R (R Z1768 u33 33) u43 43),Z2799,(R (R Z3913 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4156,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1210,(R (R Z2086 u33 33) u43 43),(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z509 u66 66),(R (R Z1389 u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3521⟩,⟨Z713,Z1510,Z2664,Z3806⟩,⟨(R u82 Z1009 82),(R u98 Z1827 98),Z2859,Z3944⟩⟩,⟨⟨(R u65 Z232 65),Z1251,(R u98 Z2145 98),(R Z3229 u128 128)⟩,⟨Z569,Z1418,Z2365,Z3578⟩,⟨Z777,Z1538,Z2700,Z3847⟩,⟨Z1063,Z1886,(R Z2911 u128 128),Z4028⟩⟩,⟨⟨(R u15 Z317 15),(R Z1285 u81 81),(R (R u107 Z2218 107) u111 111),Z3327⟩,⟨(R u15 Z622 15),Z1440,(R u112 (R Z2483 u111 111) 112),Z3620⟩,⟨Z917,Z1644,Z2753,Z3880⟩,⟨(R u82 Z1109 82),(R u98 Z1932 98),Z2966,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4111,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u119 Z1168 119),Z2014,Z3086⟩,⟨(R u65 Z443 65),Z1344,(R u112 Z2268 112),Z3467⟩,⟨(R Z668 u79 79),(R (R Z1497 u95 95) u125 125),(R u119 Z2626 119),Z3773⟩,⟨Z970,(R u107 Z1781 107),(R Z2805 u114 114),(R (R Z3917 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4160,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1226,(R u107 Z2094 107),(R Z3199 u61 61)⟩,⟨(R u15 Z518 15),Z1394,Z2335,Z3539⟩,⟨Z718,Z1516,(R Z2673 u50 50),Z3813⟩,⟨Z1021,(R u98 Z1837 98),Z2876,Z3951⟩⟩,⟨⟨(R u65 Z239 65),(R Z1260 u17 17),(R u98 Z2154 98),(R u63 Z3266 63)⟩,⟨Z596,Z1425,(R u112 Z2370 112),Z3591⟩,⟨Z789,Z1542,(R (R Z2722 u55 55) u61 61),Z3858⟩,⟨(R Z1071 u81 81),Z1893,(R (R Z2935 u59 59) u61 61),Z4032⟩⟩,⟨⟨(R Z323 u8 8),(R u18 Z1293 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3335⟩,⟨(R u15 Z631 15),Z1446,(R (R u112 Z2487 112) u128 128),Z3641⟩,⟨Z934,(R (R Z1654 u95 95) u128 128),Z2767,Z3884⟩,⟨(R u82 Z1119 82),(R u98 Z1943 98),Z2977,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4128,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1186,(R u112 Z2045 112),(R Z3096 u59 59)⟩,⟨(R u65 Z450 65),(R (R Z1364 u31 31) u59 59),Z2298,Z3493⟩,⟨Z692,Z1501,(R u119 Z2639 119),Z3789⟩,⟨(R u18 Z981 18),(R Z1795 u97 97),(R u127 (R u119 Z2841 119) 127),Z3925⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4164,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1233 u72 72),(R u107 Z2106 107),Z3221⟩,⟨(R u107 Z542 107),Z1400,(R u112 Z2356 112),Z3546⟩,⟨Z722,Z1528,Z2690,Z3827⟩,⟨Z1038,Z1850,(R Z2884 u55 55),Z3958⟩⟩,⟨⟨Z293,Z1267,(R u98 Z2161 98),(R u63 Z3273 63)⟩,⟨Z613,Z1429,Z2380,Z3602⟩,⟨(R u112 Z822 112),Z1606,(R u119 Z2729 119),Z3864⟩,⟨(R u18 Z1081 18),(R Z1901 u97 97),Z2948,Z4038⟩⟩,⟨⟨(R (R Z350 u72 72) u79 79),(R u82 Z1316 82),(R u112 (R u107 Z2250 107) 112),Z3385⟩,⟨Z637,Z1455,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3684⟩,⟨(R Z938 u17 17),(R u34 Z1723 34),(R Z2779 u50 50),(R (R Z3896 u8 8) u72 72)⟩,⟨Z1129,Z1955,Z2992,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4075,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1151 u31 31) u55 55),(R Z1982 u55 55),Z3003⟩,⟨(R u1 Z421 1),(R u82 Z1328 82),(R u107 Z2257 107),Z3452⟩,⟨Z653,Z1478,Z2594,Z3735⟩,⟨Z952,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2793,(R (R Z3906 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4153,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1200,Z2070,(R (R Z3119 u123 123) u128 128)⟩,⟨Z486,Z1375,Z2309,Z3505⟩,⟨Z701,Z1507,Z2654,Z3801⟩,⟨(R u82 Z1000 82),(R u34 Z1811 34),(R u127 (R u119 Z2850 119) 127),Z3936⟩⟩,⟨⟨(R u65 Z226 65),Z1245,(R u34 Z2125 34),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u107 Z558 107),Z1407,Z2362,Z3574⟩,⟨(R (R u15 Z748 15) u31 31),Z1534,(R Z2696 u114 114),Z3835⟩,⟨Z1051,Z1868,Z2897,Z4019⟩⟩,⟨⟨(R u15 Z314 15),Z1280,(R u107 Z2205 107),Z3323⟩,⟨Z618,Z1437,(R u112 Z2476 112),Z3617⟩,⟨(R u82 Z907 82),(R Z1630 u31 31),(R u119 Z2738 119),Z3875⟩,⟨(R u82 Z1103 82),(R u34 Z1911 34),(R Z2962 u123 123),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4108,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1156,(R u119 Z1990 119),(R Z3016 u114 114)⟩,⟨(R u65 Z434 65),(R u82 Z1334 82),(R u112 Z2262 112),Z3463⟩,⟨(R Z665 u79 79),(R Z1494 u95 95),(R (R Z2620 u55 55) u59 59),Z3756⟩,⟨(R Z964 u81 81),(R (R Z1770 u33 33) u43 43),(R Z2800 u114 114),(R (R Z3914 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4157,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,(R (R Z2088 u33 33) u43 43),Z3177⟩,⟨(R Z510 u66 66),(R (R Z1390 u95 95) u123 123),(R (R Z2326 u111 111) u125 125),Z3524⟩,⟨Z715,Z1512,Z2665,Z3808⟩,⟨(R u82 Z1010 82),(R u98 Z1828 98),Z2870,Z3945⟩⟩,⟨⟨(R u65 Z233 65),Z1254,(R u98 Z2148 98),(R u63 Z3235 63)⟩,⟨Z572,Z1421,(R u112 Z2367 112),Z3579⟩,⟨(R u15 Z778 15),Z1539,Z2707,Z3848⟩,⟨Z1064,Z1887,Z2912,Z4029⟩⟩,⟨⟨(R u15 Z318 15),(R Z1286 u81 81),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3328⟩,⟨Z625,Z1441,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3632⟩,⟨Z922,Z1646,Z2755,Z3881⟩,⟨(R u82 Z1113 82),(R u98 Z1936 98),Z2968,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4112,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1176 u95 95),Z2017,(R Z3092 u59 59)⟩,⟨(R u65 Z446 65),Z1349,Z2276,Z3488⟩,⟨(R Z670 u79 79),(R Z1498 u125 125),(R u119 Z2627 119),Z3774⟩,⟨(R u18 Z971 18),(R u107 Z1789 107),(R u127 (R u119 Z2834 119) 127),Z3918⟩⟩,⟨⟨⟨Z194,Z4161,Z194,Z194⟩,(R Z1229 u72 72),Z2096,(R Z3200 u61 61)⟩,⟨(R u15 Z524 15),Z1395,Z2338,Z3540⟩,⟨Z719,Z1520,Z2678,Z3817⟩,⟨Z1023,(R u98 Z1838 98),(R Z2880 u55 55),Z3955⟩⟩,⟨⟨Z244,Z1262,(R u98 Z2157 98),(R u63 Z3268 63)⟩,⟨Z597,Z1426,(R u112 Z2371 112),Z3594⟩,⟨Z815,Z1546,(R (R Z2724 u55 55) u61 61),Z3859⟩,⟨(R Z1072 u81 81),Z1898,(R (R Z2938 u59 59) u61 61),Z4033⟩⟩,⟨⟨Z342,(R u18 Z1297 18),Z2223,Z3337⟩,⟨(R u15 Z632 15),Z1447,Z2488,Z3642⟩,⟨Z935,(R (R Z1655 u95 95) u128 128),Z2768,Z3885⟩,⟨(R u82 Z1120 82),(R u98 Z1944 98),Z2978,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4129,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1187,(R u112 Z2051 112),Z3112⟩,⟨(R u65 Z452 65),(R (R Z1366 u31 31) u59 59),(R Z2299 u61 61),Z3495⟩,⟨Z694,Z1502,(R Z2644 u123 123),Z3792⟩,⟨(R u18 Z983 18),Z1799,(R u127 (R u119 Z2843 119) 127),Z3928⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4165,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1235,Z2109,Z3222⟩,⟨Z546,Z1401,(R u112 Z2357 112),Z3553⟩,⟨Z723,Z1529,Z2691,Z3828⟩,⟨Z1039,Z1852,(R u119 Z2886 119),Z3959⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1268,(R u98 Z2163 98),Z3317⟩,⟨Z614,Z1430,(R u63 Z2396 63),Z3613⟩,⟨(R (R Z824 u72 72) u79 79),Z1617,(R u119 Z2730 119),Z3866⟩,⟨(R u18 Z1082 18),(R Z1903 u97 97),Z2958,Z4040⟩⟩,⟨⟨(R (R Z351 u72 72) u79 79),(R u82 Z1319 82),(R u107 Z2253 107),Z3412⟩,⟨Z638,(R (R Z1469 u31 31) u61 61),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3686⟩,⟨(R Z940 u17 17),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2781,(R (R Z3900 u8 8) u72 72)⟩,⟨Z1130,Z1958,Z2994,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4077,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z1153 u31 31) u55 55),(R Z1983 u55 55),Z3004⟩,⟨(R u1 Z423 1),(R u82 Z1329 82),(R u107 Z2258 107),Z3458⟩,⟨Z654,Z1479,(R (R Z2615 u55 55) u59 59),Z3738⟩,⟨Z960,Z1746,Z2794,(R (R Z3908 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1203 u8 8),Z2074,(R (R Z3120 u123 123) u128 128)⟩,⟨Z497,Z1381,Z2311,Z3506⟩,⟨Z703,Z1508,Z2655,Z3803⟩,⟨(R u82 Z1007 82),(R u34 Z1813 34),(R u127 (R u119 Z2852 119) 127),Z3938⟩⟩,⟨⟨(R u65 Z227 65),Z1247,(R u34 Z2134 34),(R (R Z3227 u125 125) u128 128)⟩,⟨(R Z559 u79 79),Z1412,Z2363,Z3575⟩,⟨(R (R u15 Z749 15) u31 31),Z1535,(R Z2697 u114 114),Z3837⟩,⟨Z1057,Z1880,Z2898,Z4022⟩⟩,⟨⟨(R u15 Z315 15),(R Z1282 u81 81),(R u107 Z2211 107),Z3324⟩,⟨(R u15 Z619 15),Z1438,(R u112 Z2479 112),Z3618⟩,⟨(R u82 Z910 82),(R Z1631 u31 31),(R u119 Z2739 119),Z3876⟩,⟨(R u82 Z1107 82),(R u34 Z1917 34),(R (R Z2964 u123 123) u125 125),Z4048⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4109,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u119 Z1159 119),(R Z2006 u111 111),(R Z3017 u114 114)⟩,⟨(R u65 Z437 65),Z1341,(R u112 Z2266 112),Z3464⟩,⟨(R Z666 u79 79),(R (R Z1495 u95 95) u125 125),(R u119 Z2621 119),Z3763⟩,⟨(R Z966 u81 81),(R u107 Z1777 107),(R Z2802 u114 114),(R (R Z3915 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,Z4158,Z175,Z175⟩,Z1217,(R u107 Z2091 107),Z3195⟩,⟨Z512,(R (R Z1392 u95 95) u123 123),(R (R Z2328 u111 111) u125 125),Z3536⟩,⟨Z716,Z1513,(R Z2670 u50 50),Z3809⟩,⟨(R u82 Z1011 82),(R u98 Z1829 98),Z2872,Z3946⟩⟩,⟨⟨(R u65 Z237 65),(R Z1256 u17 17),(R u98 Z2151 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z592,Z1423,(R u112 Z2368 112),Z3582⟩,⟨(R u15 Z780 15),Z1540,Z2719,Z3849⟩,⟨Z1069,Z1888,(R (R Z2933 u59 59) u61 61),Z4030⟩⟩,⟨⟨Z319,Z1288,(R (R u107 Z2220 107) u123 123),Z3331⟩,⟨Z628,Z1442,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3635⟩,⟨Z924,Z1649,Z2761,Z3882⟩,⟨(R u82 Z1114 82),(R u98 Z1937 98),Z2969,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4113,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1182,(R u112 Z2039 112),(R Z3093 u59 59)⟩,⟨(R u65 Z447 65),Z1355,Z2294,Z3489⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),(R u119 Z2632 119),Z3784⟩,⟨(R u18 Z972 18),(R u107 Z1790 107),(R u127 (R u119 Z2837 119) 127),Z3923⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4162,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1231 u72 72),(R u107 Z2102 107),(R Z3201 u61 61)⟩,⟨(R u15 Z529 15),Z1398,Z2339,Z3542⟩,⟨Z720,Z1525,Z2681,Z3823⟩,⟨Z1027,(R u98 Z1839 98),(R Z2881 u55 55),Z3956⟩⟩,⟨⟨Z281,Z1264,(R u98 Z2158 98),(R u63 Z3269 63)⟩,⟨Z599,Z1427,Z2374,Z3595⟩,⟨(R u112 Z816 112),Z1551,(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨Z1076,(R Z1899 u97 97),Z2946,Z4034⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R u18 Z1299 18),Z2239,Z3339⟩,⟨(R u15 Z633 15),Z1452,Z2499,Z3651⟩,⟨Z936,(R (R Z1656 u95 95) u128 128),(R Z2776 u50 50),Z3886⟩,⟨(R u82 Z1121 82),(R u98 Z1948 98),(R Z2989 u50 50),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4130,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1189,(R u112 Z2054 112),Z3113⟩,⟨Z460,(R (R Z1367 u31 31) u59 59),(R Z2300 u61 61),Z3496⟩,⟨Z695,Z1503,Z2647,Z3793⟩,⟨(R u18 Z985 18),(R u34 Z1800 34),(R u127 (R u119 Z2846 119) 127),Z3930⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4166,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1236,(R Z2115 u97 97),Z3223⟩,⟨(R u107 Z547 107),Z1403,(R u112 Z2358 112),Z3559⟩,⟨(R u15 Z735 15),Z1530,Z2692,Z3829⟩,⟨(R Z1044 u17 17),Z1854,(R u119 Z2889 119),Z3960⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1273,Z2166,Z3318⟩,⟨Z615,Z1432,(R u63 (R u15 Z2398 15) 63),Z3614⟩,⟨(R u18 Z890 18),Z1618,Z2732,Z3868⟩,⟨(R u18 Z1083 18),Z1905,(R (R Z2959 u123 123) u125 125),Z4044⟩⟩,⟨⟨Z406,(R u82 Z1322 82),(R u112 (R u107 Z2254 107) 112),Z3424⟩,⟨Z643,(R (R Z1470 u31 31) u61 61),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3704⟩,⟨(R Z941 u17 17),(R u98 Z1735 98),Z2787,(R (R Z3901 u8 8) u72 72)⟩,⟨Z1132,Z1969,Z2995,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4078,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z1984 u55 55),(R Z3013 u114 114)⟩,⟨(R u1 Z424 1),(R u82 Z1331 82),(R u107 Z2259 107),Z3460⟩,⟨Z663,Z1481,(R (R Z2616 u55 55) u59 59),Z3739⟩,⟨Z961,Z1765,Z2795,(R (R Z3912 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4155,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1205 u8 8),Z2083,(R Z3121 u123 123)⟩,⟨Z498,(R Z1388 u95 95),(R (R Z2323 u111 111) u125 125),Z3517⟩,⟨Z707,Z1509,Z2656,Z3805⟩,⟨(R u82 Z1008 82),(R u98 Z1826 98),(R u119 Z2855 119),Z3939⟩⟩,⟨⟨(R u65 Z231 65),Z1248,(R u34 Z2135 34),(R Z3228 u125 125)⟩,⟨Z565,Z1413,Z2364,Z3577⟩,⟨(R (R u15 Z750 15) u31 31),Z1536,(R Z2699 u114 114),Z3841⟩,⟨Z1058,Z1882,Z2901,Z4024⟩⟩,⟨⟨Z316,(R Z1283 u81 81),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3325⟩,⟨(R u15 Z621 15),Z1439,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3619⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1643,(R Z2751 u125 125),Z3879⟩,⟨(R u82 Z1108 82),(R u34 Z1922 34),Z2965,Z4049⟩⟩⟩,⟨⟨⟨⟨Z88,Z4110,Z88,Z88⟩,(R u119 Z1162 119),Z2011,Z3071⟩,⟨(R u65 Z440 65),Z1343,(R u112 Z2267 112),Z3465⟩,⟨(R Z667 u79 79),(R (R Z1496 u95 95) u125 125),Z2623,Z3765⟩,⟨(R Z967 u81 81),(R u107 Z1780 107),(R Z2804 u114 114),(R (R Z3916 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4159,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,Z1223,(R u107 Z2093 107),(R Z3198 u61 61)⟩,⟨(R u15 Z517 15),(R (R Z1393 u95 95) u123 123),Z2329,Z3538⟩,⟨Z717,Z1515,(R Z2671 u50 50),Z3810⟩,⟨(R u82 Z1012 82),(R u98 Z1836 98),Z2874,Z3949⟩⟩,⟨⟨(R u65 Z238 65),(R Z1259 u17 17),(R u98 Z2152 98),(R u63 Z3265 63)⟩,⟨Z594,Z1424,(R u112 Z2369 112),Z3589⟩,⟨(R u15 Z783 15),Z1541,(R (R Z2721 u55 55) u61 61),Z3854⟩,⟨(R Z1070 u81 81),Z1892,(R (R Z2934 u59 59) u61 61),Z4031⟩⟩,⟨⟨(R u15 Z320 15),(R u18 Z1290 18),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3333⟩,⟨(R u15 Z630 15),Z1444,(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3639⟩,⟨Z926,(R Z1653 u95 95),Z2762,Z3883⟩,⟨(R u82 Z1115 82),(R u98 Z1942 98),Z2972,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4127,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1184,(R u112 Z2042 112),(R Z3094 u59 59)⟩,⟨(R u65 Z449 65),(R (R Z1363 u31 31) u59 59),(R Z2297 u61 61),Z3491⟩,⟨Z681,Z1500,(R u119 Z2633 119),Z3787⟩,⟨(R u18 Z974 18),(R u107 Z1792 107),(R u127 (R u119 Z2840 119) 127),Z3924⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4163,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1232 u72 72),(R u107 Z2103 107),Z3220⟩,⟨(R Z536 u43 43),Z1399,Z2349,Z3543⟩,⟨Z721,Z1527,Z2682,Z3826⟩,⟨Z1032,(R u98 Z1841 98),(R Z2883 u55 55),Z3957⟩⟩,⟨⟨Z282,Z1265,(R u98 Z2160 98),(R u63 Z3271 63)⟩,⟨Z612,Z1428,Z2375,Z3596⟩,⟨(R u112 Z819 112),Z1552,(R u119 Z2727 119),Z3861⟩,⟨(R u18 Z1077 18),(R Z1900 u97 97),Z2947,Z4035⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),(R u18 Z1303 18),Z2243,Z3341⟩,⟨(R u15 Z634 15),Z1453,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3682⟩,⟨Z937,(R (R Z1657 u95 95) u128 128),(R Z2778 u50 50),(R (R Z3895 u8 8) u72 72)⟩,⟨Z1126,(R u98 Z1950 98),(R Z2991 u50 50),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4131,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1191,(R Z2060 u72 72),Z3117⟩,⟨Z472,Z1369,(R Z2302 u61 61),Z3498⟩,⟨Z699,Z1504,Z2652,Z3794⟩,⟨(R u82 Z997 82),(R u34 Z1801 34),(R u127 (R u119 Z2847 119) 127),Z3934⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4167,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1239,(R u34 Z2119 34),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u107 Z548 107),Z1404,(R u112 Z2359 112),Z3560⟩,⟨(R (R u15 Z745 15) u31 31),Z1532,Z2693,Z3830⟩,⟨(R Z1046 u17 17),Z1866,(R u119 Z2891 119),Z4017⟩⟩,⟨⟨(R (R Z299 u66 66) u72 72),Z1274,(R u107 Z2198 107),Z3319⟩,⟨Z616,Z1433,(R u63 (R u15 Z2402 15) 63),Z3615⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1628 u31 31),Z2733,Z3873⟩,⟨(R u18 Z1089 18),(R u34 Z1906 34),(R (R Z2960 u123 123) u125 125),Z4045⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1323 82),(R u112 (R u107 Z2255 107) 112),Z3445⟩,⟨Z650,(R (R Z1471 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3706⟩,⟨Z948,(R u98 Z1736 98),Z2788,(R (R Z3902 u8 8) u72 72)⟩,⟨Z1135,Z1971,Z2997,Z4073⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
