import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1313552 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16308986035) (lf 14967070879) (lf 3440993)) (node (lf 87420906365063) (lf 1876181) (lf 9150666052578913616040) (lf 138548129792016)) (node (lf 32437673615379) (lf 53331750412305) (lf 112434676543674628493180980) (lf 14631067738)) (node (lf 434217) (lf 1117015867454554312) (lf 3522841) (lf 15704342606))) (node (node (lf 4764917767) (lf 1458326) (lf 123709958062288) (lf 3457387)) (node (lf 5570256915) (lf 15638012103) (lf 1071985919098699946) (lf 128653061865496)) (node (lf 120409073868939) (lf 50033618214931) (lf 66528306077753) (lf 11677581358)) (node (lf 15503581351) (lf 999920078253801626) (lf 3506479) (lf 126458467762266))) (node (node (lf 1138699) (lf 1532061) (lf 1876195) (lf 3424633)) (node (lf 1237015) (lf 129206375243915) (lf 16040943847) (lf 15369207836)) (node (lf 17044242358287) (lf 14832836821) (lf 1711438235534524524) (lf 119859250413626)) (node (lf 58827831894059) (lf 105180088500219139439820828) (lf 3293509) (lf 1966309))) (node (node (lf 15944059559947) (lf 1630403) (lf 1071983720075411622) (lf 85771570872336)) (node (lf 13745439023113) (lf 15906513101) (lf 1666395641519685682) (lf 126454441230366)) (node (lf 53328528793629) (lf 53332287348809) (lf 8658034785) (lf 1876035)) (node (lf 1433769) (lf 9298167940976811344076) (lf 3408215) (lf 138555109113976)))) (node (node (node (lf 1597575) (lf 1482805) (lf 106390194929471084095537232) (lf 3162467)) (node (lf 783713206245908618) (lf 56630687948871) (lf 1630362445917470794) (lf 10939990040)) (node (lf 50031738740763) (lf 132506252353737) (lf 139104664576213) (lf 15704342563)) (node (lf 1482921) (lf 1117015867454455960) (lf 3408159) (lf 16912449614))) (node (node (lf 11208351879) (lf 66524279021593) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 12013707411) (lf 15638143177) (lf 13429720636300764741676) (lf 138548666662936)) (node (lf 8043618172539944263818) (lf 133605361361107) (lf 13872528070709319761976) (lf 11677769774)) (node (lf 7046766631) (lf 53332555817037) (lf 3178809) (lf 136354072559706))) (node (node (lf 5033287691) (lf 2072757) (lf 1892455) (lf 3375485)) (node (lf 47830433718279) (lf 1679437) (lf 132507192107217) (lf 133051376877596)) (node (lf 86441664369572614550765582) (lf 14832803989) (lf 139104664527069) (lf 126456320278586)) (node (lf 129205167022219) (lf 139103322218715) (lf 3342667) (lf 16913309820))) (node (node (lf 43431850270731) (lf 630857) (lf 13282128667113555558440) (lf 102264245534736)) (node (lf 84628054252200188107210760) (lf 8707854109071898132620) (lf 133605898215603) (lf 136350046027806)) (node (lf 18143888220177) (lf 66526426882073) (lf 3293443) (lf 1966147)) (node (lf 1974441) (lf 6510338139) (lf 3539287) (lf 1974441)))) (node (node (node (lf 1335443) (lf 1482931) (lf 106390194929471083827036192) (lf 3424615)) (node (lf 9731956873) (lf 126457193447558) (lf 131407546245323) (lf 13087473688)) (node (lf 120407060603027) (lf 1008921229187940496) (lf 139104933028021) (lf 16241279011)) (node (lf 1368103) (lf 12765570287955625000986) (lf 3522847) (lf 1876054))) (node (node (lf 13745036271623) (lf 1414164371814629402) (lf 8634112179769926238370) (lf 3424627)) (node (lf 12013756563) (lf 1663051) (lf 139104127639757) (lf 95667980976156)) (node (lf 10478164982626875817996) (lf 5973385299) (lf 16712106200) (lf 16107552814)) (node (lf 15637749927) (lf 68725718605901) (lf 3506491) (lf 16107962464))) (node (node (lf 10403029131) (lf 4228341807) (lf 1612345298024710182) (lf 3359103)) (node (lf 10268893331) (lf 6241787981) (lf 16175177937) (lf 95668115193886)) (node (lf 87421510402190) (lf 47834326425623) (lf 1056863) (lf 136351925076026)) (node (lf 25841409253391) (lf 139103053766861) (lf 3457359) (lf 16108044394))) (node (node (lf 43433863553039) (lf 1646787) (lf 132506789404841) (lf 119856431841296)) (node (lf 118757524668552) (lf 43435743043599) (lf 1099011914909499570) (lf 12482723875)) (node (lf 319523) (lf 66526426767385) (lf 3482023) (lf 16644595832)) (node (lf 1466419) (lf 6376087639) (lf 3473755) (lf 1466419)))) (node (node (node (lf 1006706695) (lf 2007221) (lf 123709890961617) (lf 3309929)) (node (lf 1543675923) (lf 5973352521) (lf 1071986469458690218) (lf 123155503644696)) (node (lf 120407194820755) (lf 1728595) (lf 9298276040562678857908) (lf 16912769148)) (node (lf 11342766215) (lf 121510733373595) (lf 3260711) (lf 16643981398))) (node (node (lf 92919001391241) (lf 12550824091) (lf 827491) (lf 3342709)) (node (lf 46731190542357) (lf 58829174300683) (lf 1135039063399366860) (lf 10469687324)) (node (lf 990878240020267148) (lf 7852433429) (lf 70926889558125) (lf 12482797626)) (node (lf 1400875) (lf 68725987057741) (lf 3178821) (lf 15436914790))) (node (node (lf 11476885643) (lf 581699) (lf 1071984270166999238) (lf 3473791)) (node (lf 10671546515) (lf 14027432139) (lf 64329148555347) (lf 10603905054)) (node (lf 122056462221454) (lf 12617996332616565440534) (lf 1958111) (lf 704579)) (node (lf 11142112669538808283150) (lf 123709890928797) (lf 3277139) (lf 16644964472))) (node (node (lf 43432789794823) (lf 1745097) (lf 136905372803241) (lf 128652524994576)) (node (lf 32437673631771) (lf 12322848423038629232654) (lf 68727329415253) (lf 1335374)) (node (lf 1368227) (lf 136904298930377) (lf 3375377) (lf 15033172046)) (node (lf 12550840499) (lf 6376054815) (lf 3342685) (lf 12550840499))))) (node (node (node (node (lf 1138823) (lf 16308920467) (lf 123160269373598) (lf 3490145)) (node (lf 96217938911371) (lf 1026937276964864194) (lf 1925227) (lf 85772107743256)) (node (lf 50029859659795) (lf 132506252353741) (lf 139104933028083) (lf 15033720928)) (node (lf 10773348927599370633250) (lf 1008925627771322520) (lf 3490077) (lf 1966158))) (node (node (lf 9597689991) (lf 1360022) (lf 123709823844560) (lf 3539307)) (node (lf 5570453523) (lf 14564335817) (lf 1941613) (lf 16107372568)) (node (lf 6862900449933387776138) (lf 63227757748243) (lf 70926621024345) (lf 11677646894)) (node (lf 15503515783) (lf 990912328639266970) (lf 3522863) (lf 128657491050586))) (node (node (lf 1006739467) (lf 2072763) (lf 1908965) (lf 3449251)) (node (lf 17044108140563) (lf 129207314768011) (lf 16040943791) (lf 126454307012636)) (node (lf 86441664234464075638292494) (lf 16443449557) (lf 1711438235534524508) (lf 123157785346106)) (node (lf 58827026554891) (lf 105181121517887267174711324) (lf 3342661) (lf 16242221170))) (node (node (lf 24740957921293) (lf 1663171) (lf 1908841) (lf 86871082516496)) (node (lf 31338296188951) (lf 15906611405) (lf 1666395090623021106) (lf 128653464518686)) (node (lf 18144022437905) (lf 66526963769431) (lf 3162371) (lf 1876163)) (node (lf 1433745) (lf 8265136760400524181660) (lf 3424599) (lf 1433745)))) (node (node (node (lf 1204363) (lf 3825639475) (lf 106389051217826615441096736) (lf 3309923)) (node (lf 783713206245908614) (lf 47834057990151) (lf 1630362445917274154) (lf 95667712540696)) (node (lf 87421711769747) (lf 123709085524113) (lf 139104664576181) (lf 15704809578)) (node (lf 1876137) (lf 1794139) (lf 3440927) (lf 14630469718))) (node (node (lf 11208417415) (lf 1405154423310975000) (lf 106994141352965631956762658) (lf 3482023)) (node (lf 10403111059) (lf 14564270217) (lf 13429788191944442740780) (lf 86871887822876)) (node (lf 8043618171440365453450) (lf 981901281160872082) (lf 136905641238745) (lf 15369355310)) (node (lf 7046897705) (lf 68725987057755) (lf 3359035) (lf 138553095848026))) (node (node (lf 2885902347) (lf 2072733) (lf 57731273482311) (lf 3391869)) (node (lf 47830836371475) (lf 5436448843) (lf 132507192074449) (lf 136349911810076)) (node (lf 86441664369572064459407374) (lf 16443416725) (lf 16980549869) (lf 128655343566906)) (node (lf 837765199679471754) (lf 123709890977949) (lf 3359055) (lf 16108011622))) (node (node (lf 43431850270727) (lf 696393) (lf 13282196222757233557544) (lf 13087408144)) (node (lf 84122707067016) (lf 44535523139655) (lf 134156727894226) (lf 138549069316126)) (node (lf 53328528777241) (lf 66526426865689) (lf 3326211) (lf 1966275)) (node (lf 16174620817) (lf 6510338135) (lf 3359067) (lf 16174620817)))) (node (node (node (lf 1597587) (lf 12148170901) (lf 123710025212121) (lf 3457383)) (node (lf 14026940559) (lf 1646665) (lf 131407546245291) (lf 10201186328)) (node (lf 120407060603019) (lf 1080978823225868432) (lf 136905641074869) (lf 16241680498)) (node (lf 56628003266567) (lf 12765570287955624935450) (lf 3178789) (lf 15704342614))) (node (node (lf 22541666230281) (lf 1414164371814563866) (lf 8929260084949279064226) (lf 3506547)) (node (lf 14161240211) (lf 50033081294923) (lf 139104396091597) (lf 102265050841116)) (node (lf 10537361557) (lf 6241820755) (lf 16712007896) (lf 133052584837166)) (node (lf 1384585) (lf 68725718605853) (lf 3522875) (lf 133055940280416))) (node (node (lf 10403045515) (lf 4228341791) (lf 128108608643239) (lf 3383707)) (node (lf 87421443301511) (lf 7315529805) (lf 16175145169) (lf 102265185058846)) (node (lf 999886538786652302) (lf 12617996333166656897094) (lf 1056831) (lf 138550948364346)) (node (lf 1360121175480811558) (lf 121510733389981) (lf 3490127) (lf 133056611369066))) (node (node (lf 25840603750411) (lf 1679555) (lf 136904835915977) (lf 123154966773776)) (node (lf 1269787) (lf 12322848423588720623686) (lf 133605831098546) (lf 12483584058)) (node (lf 352291) (lf 136904298930389) (lf 3514795) (lf 16913031292)) (node (lf 63225878437907) (lf 6376087631) (lf 3490139) (lf 63225878437907)))) (node (node (node (lf 1543626759) (lf 12013854871) (lf 1013431976714764496) (lf 3342697)) (node (lf 1812127763) (lf 7047094345) (lf 8781713157805590528170) (lf 10201374744)) (node (lf 102815008776331) (lf 50033618231379) (lf 2039929) (lf 102266258800686)) (node (lf 15503532199) (lf 999920078253867210) (lf 3309863) (lf 16912449622))) (node (node (lf 110511187435657) (lf 12550758555) (lf 860261) (lf 3252619)) (node (lf 117108525703317) (lf 58829979607051) (lf 16175194347) (lf 119857237147676)) (node (lf 1302559) (lf 14564368595) (lf 70926889492573) (lf 13087752250)) (node (lf 32438747504683) (lf 53332555702301) (lf 3195205) (lf 15704342629))) (node (node (lf 13624369291) (lf 614467) (lf 1071984270166999206) (lf 3506559)) (node (lf 10671546503) (lf 14832738507) (lf 64329148424243) (lf 119857371365406)) (node (lf 999886538786652302) (lf 1777753) (lf 1949918) (lf 1597526)) (node (lf 11745419407) (lf 139103322218701) (lf 3293523) (lf 16913399932))) (node (node (lf 43433863536647) (lf 1876169) (lf 136904835670185) (lf 16107307024)) (node (lf 50029859676187) (lf 1712209) (lf 68727597867093) (lf 704547)) (node (lf 1400995) (lf 123709622395033) (lf 3490065) (lf 827470)) (node (lf 12148170899) (lf 6375989279) (lf 3318163) (lf 12148170899))))) (node (node (node (node (lf 1204359) (lf 133603213598867) (lf 1843297) (lf 3514795)) (node (lf 96217938911367) (lf 1630279) (lf 59930565173323) (lf 86871619387416)) (node (lf 32437673615371) (lf 123709085556881) (lf 136905641320661) (lf 1876003)) (node (lf 1384611) (lf 1117015867454554264) (lf 3522845) (lf 16241279054))) (node (node (lf 11208302727) (lf 11946737814) (lf 1859683) (lf 3244397)) (node (lf 10134659219) (lf 15638077641) (lf 68726792478797) (lf 133051108442136)) (node (lf 8043492070650799079562) (lf 63228026183699) (lf 13872528070710125199448) (lf 119858445107246)) (node (lf 8486285992611741450374) (lf 999919527894007962) (lf 3309875) (lf 16107913306))) (node (node (lf 1812062219) (lf 16980074653) (lf 1941733) (lf 3187075)) (node (lf 17044108140551) (lf 981896882577490058) (lf 16040911023) (lf 128653330300956)) (node (lf 86441664369572614550798358) (lf 14564368533) (lf 1711438235534458972) (lf 12483076154)) (node (lf 102816082649227) (lf 123709890978005) (lf 3424585) (lf 16643981413))) (node (node (lf 86321394720907) (lf 1728707) (lf 66527500755017) (lf 10939924496)) (node (lf 31337759301641) (lf 14832738445) (lf 134706483716275) (lf 16107421726)) (node (lf 53328528793625) (lf 53332287348761) (lf 3187075) (lf 15704342595)) (node (lf 1974447) (lf 9298154428528259072156) (lf 3473751) (lf 1974447)))) (node (node (node (lf 1335435) (lf 7852171315) (lf 106390194929471084095537184) (lf 3342691)) (node (lf 10035172900632860393480) (lf 56630151012359) (lf 1630361895557480490) (lf 102264782405656)) (node (lf 87421711769739) (lf 132506252353681) (lf 134706483601589) (lf 1966115)) (node (lf 1876149) (lf 51133398278171) (lf 3473695) (lf 15033172054))) (node (node (lf 13355901063) (lf 1531963) (lf 106994141370980030466244642) (lf 3359091)) (node (lf 12013723795) (lf 15638012041) (lf 139104396091627) (lf 10469269532)) (node (lf 1286173) (lf 1089987672217763986) (lf 136905574121688) (lf 126455514972206)) (node (lf 1384615) (lf 53332555816989) (lf 3391803) (lf 15369764960))) (node (node (lf 5033385995) (lf 16980025501) (lf 1612345848116297798) (lf 3416479)) (node (lf 47830836371463) (lf 6241755211) (lf 16175194321) (lf 138548935098396)) (node (lf 87421577519247) (lf 48934106587159) (lf 16980549853) (lf 16107651130)) (node (lf 1053937981793255562) (lf 139103053766869) (lf 3408207) (lf 133056342933606))) (node (node (lf 25840603766799) (lf 696397) (lf 136905372803303) (lf 9664315408)) (node (lf 118757524684948) (lf 44535523139599) (lf 134156727894194) (lf 11677319203)) (node (lf 53328528777233) (lf 66526963769417) (lf 3350935) (lf 16241942642)) (node (lf 1974417) (lf 6510338127) (lf 3391835) (lf 1974417)))) (node (node (node (lf 873787397950750854) (lf 16443154611) (lf 123710025212113) (lf 3506535)) (node (lf 14026940553) (lf 5436416071) (lf 130307900334283) (lf 10201251864)) (node (lf 120409073885339) (lf 1080987069898653840) (lf 9150688575524852891828) (lf 16643981347)) (node (lf 10846892702916925472774) (lf 12765570287405265141786) (lf 3227941) (lf 1966166))) (node (node (lf 40133852274697) (lf 11584834533905444192282) (lf 8929278099347788546210) (lf 3178869)) (node (lf 14161436819) (lf 58829979639883) (lf 1080994218402152652) (lf 13087506460)) (node (lf 10537312397) (lf 7852433491) (lf 136905574121688) (lf 136351119769646)) (node (lf 1908905) (lf 68725987057749) (lf 3350935) (lf 136354475212896))) (node (node (lf 11476787339) (lf 4228243487) (lf 131407277777063) (lf 3408255)) (node (lf 10671562903) (lf 5436448781) (lf 1085498367919587536) (lf 13087522846)) (node (lf 122056462254230) (lf 12617996333166656897046) (lf 778303) (lf 639043)) (node (lf 1360121175480811534) (lf 139103053766813) (lf 3539279) (lf 138554169589866))) (node (node (lf 43432789794827) (lf 1745091) (lf 136904835915945) (lf 15369109520)) (node (lf 17044376608787) (lf 12322848423588720623630) (lf 2007157) (lf 1597475)) (node (lf 417827) (lf 123709622493337) (lf 3547567) (lf 704590)) (node (lf 11289668610479358230546) (lf 6376087583) (lf 3539291) (lf 11289668610479358230546)))) (node (node (node (lf 4764852231) (lf 11946737814) (lf 123709958095064) (lf 3391851)) (node (lf 3422740499) (lf 99135754527527676485877768) (lf 1071986469458493610) (lf 15369175064)) (node (lf 120407194820747) (lf 63227757764691) (lf 70926621122665) (lf 11677491246)) (node (lf 127004935774343) (lf 8191345281055680184474) (lf 3408175) (lf 123159932829786))) (node (node (lf 900812294115631238) (lf 102816283967642) (lf 893029) (lf 3375481)) (node (lf 954862087250813074) (lf 99740291233316286277107722) (lf 16175194343) (lf 123155772080156)) (node (lf 18144022454295) (lf 14832804051) (lf 68727329366109) (lf 12482887738)) (node (lf 58826892337163) (lf 68725987057693) (lf 3227973) (lf 15705350250))) (node (node (lf 13624500363) (lf 680003) (lf 1044962122311188646) (lf 3539327)) (node (lf 711652314142883974) (lf 15906480331) (lf 1666395641519816786) (lf 123155906297886)) (node (lf 18144022470681) (lf 53332287348821) (lf 8658067577) (lf 14631329882)) (node (lf 16040452263) (lf 123709890863261) (lf 3342675) (lf 136355683172466))) (node (node (lf 43433863667727) (lf 1745101) (lf 8855486620552901755048) (lf 133050571571216)) (node (lf 50029725442067) (lf 53331750412365) (lf 68727597867061) (lf 1335382)) (node (lf 1466531) (lf 136904298930329) (lf 3522833) (lf 1876046)) (node (lf 16308936883) (lf 15101321435) (lf 3375457) (lf 16308936883))))) (node (node (node (node (lf 1335431) (lf 8929061900174174208146) (lf 53332287299617) (lf 3539297)) (node (lf 783705509597364358) (lf 47834058006599) (lf 59930565173291) (lf 10200834072)) (node (lf 50029859659787) (lf 132505178579089) (lf 136905641320629) (lf 1876131)) (node (lf 1482915) (lf 1117012018828214424) (lf 3359007) (lf 16643981390))) (node (node (lf 10134610055) (lf 66524279119897) (lf 63229100089443) (lf 3309933)) (node (lf 10403094675) (lf 14027399305) (lf 68726792478765) (lf 136349643374616)) (node (lf 8043618172539944263826) (lf 102158438020455122562727954) (lf 13872528070710125068344) (lf 123156980039726)) (node (lf 2751782921) (lf 1810525) (lf 3326259) (lf 133055537627226))) (node (node (lf 2885804043) (lf 1482909) (lf 2007269) (lf 3219847)) (node (lf 47830836387863) (lf 1053954476615417994) (lf 1080995317913796782) (lf 16107405340)) (node (lf 86441664369572614550798350) (lf 16443482325) (lf 1711436585663037532) (lf 15369453626)) (node (lf 129204361715851) (lf 123709890977997) (lf 3244363) (lf 16644874360))) (node (node (lf 1171471) (lf 1859779) (lf 66527500754985) (lf 95667175669776)) (node (lf 84628054252200188107210772) (lf 15906480269) (lf 134706483585203) (lf 133051511095326)) (node (lf 53328528793617) (lf 66526426882121) (lf 3227907) (lf 15705071722)) (node (lf 1384593) (lf 1826911) (lf 3490135) (lf 1384593)))) (node (node (node (lf 1597579) (lf 7852204085) (lf 106390194929471084095471648) (lf 3359079)) (node (lf 10035389081661512728584) (lf 109964519030918) (lf 131407546245347) (lf 10201096216)) (node (lf 120407194837147) (lf 1080987069898653896) (lf 139104933028053) (lf 1966243)) (node (lf 125356406538402) (lf 12765570287955625001034) (lf 3490079) (lf 827478))) (node (node (lf 13356032135) (lf 1414164371814629418) (lf 133606435250403) (lf 3391859)) (node (lf 14161207443) (lf 8560262142083443769480) (lf 132507057873101) (lf 10940022812)) (node (lf 10478164982626875818004) (lf 1744981) (lf 16712106216) (lf 128654538260526)) (node (lf 11342766217) (lf 68725718605909) (lf 3473723) (lf 128657893703776))) (node (node (lf 9597722763) (lf 138550948823196) (lf 1612345848116068390) (lf 3441021)) (node (lf 87421443301523) (lf 7315497035) (lf 16175177961) (lf 10940039198)) (node (lf 122606218043535) (lf 48934106488855) (lf 139104597410012) (lf 133053390143546)) (node (lf 1433647) (lf 121510733455517) (lf 3440975) (lf 138553901154406))) (node (node (lf 43432789811215) (lf 11953940565911115726914) (lf 132506789404873) (lf 9664380944)) (node (lf 118757524684936) (lf 44535523106831) (lf 134156727763122) (lf 11678277678)) (node (lf 53328528744465) (lf 66526963769369) (lf 3416479) (lf 16643981379)) (node (lf 131953073651856) (lf 6510338079) (lf 3440987) (lf 131953073651856)))) (node (node (node (lf 1105927) (lf 1482901) (lf 123710025179345) (lf 3211625)) (node (lf 936828446616682632) (lf 7047028807) (lf 1071986469458690250) (lf 119856968712216)) (node (lf 102815008776339) (lf 1080987069898621072) (lf 9298262528114529304756) (lf 16644333688)) (node (lf 11745435815) (lf 122610379350219) (lf 3326245) (lf 16241279062))) (node (node (lf 92919001325703) (lf 12550824107) (lf 1876069) (lf 3309941)) (node (lf 15944596496403) (lf 50033081278475) (lf 1135037413930598604) (lf 10469621788)) (node (lf 14832345237) (lf 7852499029) (lf 2072701) (lf 138550143057966)) (node (lf 15637749897) (lf 53332555767837) (lf 3547567) (lf 138553498501216))) (node (node (lf 13624270987) (lf 1597507) (lf 131407143526567) (lf 3441023)) (node (lf 10268893319) (lf 7315628109) (lf 1990771) (lf 10603839518)) (node (lf 122056462254222) (lf 12617996333166656798742) (lf 210015311609918) (lf 1597518)) (node (lf 1360121175480778766) (lf 139103322218709) (lf 3162451) (lf 16242311282))) (node (node (lf 25840603750407) (lf 1679561) (lf 136905372803273) (lf 126453501706256)) (node (lf 17044376608779) (lf 12322848423588720590862) (lf 68727597867123) (lf 1597603)) (node (lf 811043) (lf 136903762026649) (lf 3383707) (lf 14630469710)) (node (lf 11289920812058490978322) (lf 6376054863) (lf 3244381) (lf 11289920812058490978322)))) (node (node (node (lf 2617434119) (lf 1458342) (lf 123709958095056) (lf 3441003)) (node (lf 5570224147) (lf 14564270279) (lf 1062978719843958954) (lf 126454038577176)) (node (lf 120409073901723) (lf 63228026216531) (lf 66528306077785) (lf 13087653934)) (node (lf 11745419399) (lf 999920078253867162) (lf 3457327) (lf 15369715802))) (node (node (lf 900812294652502150) (lf 1532085) (lf 958565) (lf 3408249)) (node (lf 954862087519248530) (lf 129207314784459) (lf 16175194287) (lf 10469810204)) (node (lf 18144022421519) (lf 16443416787) (lf 14020102025498824900700) (lf 12482953274)) (node (lf 32438747488267) (lf 68725718491165) (lf 3260741) (lf 1966181))) (node (node (lf 7453250302387237781643) (lf 811075) (lf 1071984270166769830) (lf 83572547584016)) (node (lf 1253401) (lf 14832771277) (lf 1666395641519816754) (lf 15369224222)) (node (lf 18144022470673) (lf 66526426882133) (lf 8658067553) (lf 15033983072)) (node (lf 1071952929991475342) (lf 139103322218653) (lf 3359063) (lf 138554706460786))) (node (node (lf 87420906365067) (lf 1876173) (lf 9150634525732254580904) (lf 136349106503696)) (node (lf 50031738724379) (lf 53331750412361) (lf 112434528969722038816768052) (lf 14630469667)) (node (lf 1859747) (lf 136903761928345) (lf 3375385) (lf 15435874382)) (node (lf 12550824083) (lf 15101321375) (lf 3408225) (lf 12550824083))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x183a3f1c2a30505 0x194c2c347e58ca6 0x190632186408b0f 0x18023f3c42f08b1) (w 0x161c2fe47e98c86 0x155a3f6c1490fd7 0x17f23f7c5770ca2 0x194c32847f18ca6)) (q (w 0x1fd62ab85fd0fe7 0x194c2d547f78822 0x1fe62b886128b57 0x1fcc31e47fb88a2) (w 0x12023fec5570fe7 0xb643f147ff8362 0x200e2ba85909003 0x1b1a2bdc6050af5))) (q (q (w 0x155a402c7a5075a 0x15d432e48078cb6 0x1632404c5910aae 0xd4a405c59f0c56) (w 0x304110480d850a 0x20460c88224901f 0x752409c109028d 0x1b4436988158382)) (q (w 0x5f41028014902f 0x20664058146840b 0x135240dc3ff02b1 0xcec400481d895a) (w 0xe841cf841d083e 0x18ec2de481f87fa 0xf061e0826f0bee 0x2086325864d0bfd)))) (q (q (q (w 0x52411c0d502a9 0x1922412c75b0dfa 0x181430145778aee 0x20a631585d0904f) (w 0x111c3e3837d0a69 0xc24210482b8886 0x20be30285d2905b 0x1fac20748318b42)) (q (w 0x44408980149067 0x44e32985ea8223 0x15cc2d848358bfa 0x20e632685ac906f) (w 0x5241bc8370be5 0x1922380c75d0e02 0x1dcc00a483b8226 0x1d7c00a483d8e32))) (q (q (w 0x1bcc00a47038e06 0x195c2ab46f38e76 0xf6c1eb82828ebf 0xfcc1fb878a907f) (w 0x15c62b8859e9083 0xfb61f683f70f19 0x49e094800b024d 0x4a636b83f90ee9)) (q (w 0x4e00780130245 0x4a41fd83f70db1 0x4a638380148247 0x167e08c811d0029) (w 0xfdc3ad86fd0f16 0x9941cd470787e6 0x111c2a7484384c6 0xe6c4008845888a))))) (q (q (q (q (w 0x211e1fe83c9083e 0x162c424c6430bc5 0x177a426c3571097 0x354075484f8ca6) (w 0x168e2ba85a290a3 0xa0a429c8490b9d 0x213c2fe485587a2 0x2166326864a90af)) (q (w 0x63a42dc5730b1d 0x7840c7485d8362 0x1f2438c818e90bf 0x2186422881e8e33) (w 0x163c0eb85730b41 0x1c640f087368ae7 0x1e4437e818e90c7 0x219e2dc826e90cb))) (q (q (w 0x15b60c1856d0b2d 0x5522cbc08302ad 0x21ae08b8869819e 0x2172436c5030a61) (w 0x14c429984470a0e 0x20c390485d82f2 0x46c08b870090df 0x140c2764871823e)) (q (w 0x21d6217849890e7 0x17f443bc6530b95 0x17b243dc2f710f3 0xe442f0887d8c9a) (w 0x22062ae86ea90ff 0x220e39b81e50fb5 0x1ed2442c8290b19 0x1ba2443c55f0aba)))) (q (q (q (w 0x1792444c6dd0ac2 0x222e1ab844f0ff2 0x14cc10c81b5031d 0x5f410f488d8a62) (w 0x20ac446888f82f2 0x2fa415c51b06fa 0x4de10b8349026e 0x7741a4c211043d)) (q (w 0x522448c88f10be 0x29409b4893909a 0x3c4077841d014b 0x1b44129871a826f) (w 0x95412886d2912b 0xd2442f4895912a 0x2fa42fc88f0342 0xd1410b80a70266))) (q (q (w 0x354428813702aa 0xc7c3d040a787fe 0x99c23041378f9a 0xbdc3ba47cd84c2) (w 0x1c7c00a488f86ae 0x1be400a48978dde 0x109c37148998eae 0x84c05f489b8dce)) (q (w 0x110422384ea913b 0x75c4058148913f 0x5e40d248a184aa 0x196e302865a9147) (w 0x20240a448a58b1e 0x1ec42b087d8914f 0x110c223852e9153 0x3440ff82209157)))))) (q (q (q (q (q (w 0x1c8c1b1873483ff 0x1edc1d9879c915b 0x70411948af8d7a 0x22ce32186309163) (w 0x18b245ac6530c59 0x111425b45778aee 0x22de32285628c5b 0x164e0c180010b26)) (q (w 0x18ba45cc4f70dd1 0xd1405f462f8c9a 0x3ac077823f017f 0x22f6155803c9177) (w 0x245cc8b90dd5 0x522b1c5650ac6 0x13822b2c0db01b2 0x15d42d948bf89ee))) (q (q (w 0x5fc22084328aeb 0x15402b84a08867 0x1de41f587748b67 0x230e27a854e9183) (w 0x2152462c4ad0a9d 0x21561cd83cd879a 0x1b921f6c3ed1181 0x128c46148c183ca)) (q (w 0x18ac31048c389ba 0x153c10c85148c43 0x1876326861c918f 0x187a464c33f0659) (w 0x137424486310c86 0x232e2ba822e8c63 0x233613182650749 0x16e42ebc6450bad)))) (q (q (q (w 0x23460f88220919f 0xa0a469c6430c21 0xd0414148d5878e 0x13540da847e91af) (w 0x23661bc828288ff 0x178246dc3c511a9 0x230c24448dd8c9a 0x237e0da85329187)) (q (w 0x8820e3c1c703bd 0x3640aa88e18162 0x1a44344801491c7 0x1a460c481ee8d13) (w 0x1fc0f3803f012d 0x445b85b891cb 0xd401888b784de 0x39c07480b9016e))) (q (q (w 0x130c218403182d2 0x86428c4035898a 0x61400a40b78a9a 0x39e18482828173) (w 0x13b20c2c07f02ad 0xa411148e7884a 0x80411248e99036 0x108416f841c91d7)) (q (w 0x9dc13e838711db 0x1ddc1f8877491df 0x2ac40d48419082 0xfdc3be48f182ae) (w 0x3640aa48f38f22 0xf9c47bc11911eb 0x200420e48f99082 0x9e413888fb883e))))) (q (q (q (q (w 0x22641fb882491fb 0x23f41cc8155004e 0x23e442083e700ae 0x80411e439991e6) (w 0x23fe0fe824e91fb 0x6960c481a5043d 0x1be637c8449049e 0x1be43bf84bd0f05)) (q (w 0x20c02a88fd11fe 0x55401383f71132 0x23cc40f83c90796 0x21041cc83a5065a) (w 0x9c447c827907ce 0x1a4425e81a48df3 0x15447e824f03fa 0x1bf4412808300fe))) (q (q (w 0xf2c1e4832d0df2 0x55440f83a5004e 0x23cc47c884107ce 0x6961cc827904e2) (w 0x16b42b7859d03a9 0x1e4c1ccc1c10466 0x14ca2b7c5550976 0x1e522d6c421054a)) (q (w 0x1cfc04287230ade 0x3cc03388f9104a 0x21040d2811f023a 0xa40a682228adf) (w 0x210408e88f91132 0x6942b786f987ee 0x107c151841c834b 0x1bf61a1854e8adf)))) (q (q (q (w 0x132618184c90506 0xe6a3bfc1b503dd 0x12ec14182c70676 0x4743ca88430606) (w 0x107c20e8843103e 0xf9c42088f3034a 0xf9c421881f0df2 0x1d5a37cc8f31082)) (q (w 0xf1c141875b07ee 0x23cc0d286f9078a 0x36c44c41a59082 0x1be406d87068df3) (w 0x1c841fb87228df3 0x47437c881a8e0f 0x210447c81a502ae 0x3fc35c41a587ce))) (q (q (w 0xfc439246f98f16 0x110421847938e46 0x210614f828e8863 0xe82479c3ff02a9) (w 0x13aa1e8c3d1057e 0x72447e48f9868e 0x21d6260887491fb 0x51447fc7eb0819)) (q (w 0xe9416d839e9203 0xfe406381449207 0x241e10084f2920b 0x1622484c1fb0441) (w 0xc1420f490b8c9a 0x155c3f98526921b 0x1032487c4f70fe7 0x21f432a49118fea))))))) (q (q (q (q (q (q (w 0x24562ab838f1227 0x245e1f4855f0756 0xce019822901d1 0x3a615982b7116d) (w 0xe7c1cd805b058d 0x85427385149233 0x12de17184b69237 0x247623184f50a49)) (q (w 0x104248fc45909d6 0x512490c35710ae 0x17b2491c10904a6 0x156447d490b9216) (w 0xc8418d88b691f7 0xdec1ba8282924b 0x23661b988d8924f 0xe4a073c30301cd))) (q (q (w 0x1352494c2b501f6 0x1fac20844b7896e 0x24ae07c81448fd7 0xd94426492d84a6) (w 0x1a0a497c905018e 0xe4a498c65f02be 0x20d420649338756 0x22940a349358722)) (q (w 0x24de03e88a58aae 0x17cc26e86050c65 0x24ee25884969273 0x55a49ec20109d9) (w 0x66c0c7493f821e 0x116c27584f3042a 0xa3c13c82a10656 0x63a4a0c42f0ab2)))) (q (q (q (w 0x7f40c749438a1a 0xa0c4a184ed128b 0x1c7c19549478362 0x13cc10a818e9293) (w 0x251c13c894909d6 0x1bbc22c84610362 0x10bc2ac871f0e56 0x128416182c11282)) (q (w 0x156438f872b0dde 0x12e24a0c00b085e 0x251e0f6818f0492 0x134418740398072) (w 0x12b439b430f812e 0x252e1d587369293 0x15744a4c9490e61 0x178c3f4840c929b))) (q (q (w 0xfc0db852e8fd3 0xd544258148836f 0x25462af8948929f 0x5123f5c7eb0289) (w 0x434358484d909a 0x254e0b2816b0da2 0x58420181110d61 0x101438f86ef0276)) (q (w 0x2556238845a8223 0x14240c784b90336 0x1bbc21784eb0a1a 0x255e2ac827d0e56) (w 0x5124acc2ff0821 0xdbc206495b9012 0x24441d5894892bb 0xbfc06489249293))))) (q (q (q (q (w 0x10441ab83530752 0x18ac2fe85e5081a 0x113430786130ca6 0x1bb438e852f08c6) (w 0x32614483e70e52 0x1ac403f8065061d 0x3240b7816b0cce 0x6dc1d187250806)) (q (w 0xddc1a087270d16 0x1094298835b11b2 0x9f4395850509d6 0x1c84391872d0082) (w 0x5420dbc9570e3e 0x1194226460f80fe 0x17ec305842d01d2 0x19c0a8495f8ad2))) (q (q (w 0x17f432985cb05ee 0x183c33383010822 0x258614483e70182 0x17f4256894b0819) (w 0xd5c2ef86530e62 0xf9c1c5840312c2 0x101439187210512 0x25861d389109297)) (q (w 0x1c9420083a3112a 0x258e1f388ad1296 0x113422884670329 0x17ec305859b085a) (w 0x33406580010ad2 0x190c2c88611028a 0x42432e86570b6e 0x1c9436888950aae)))) (q (q (q (w 0x258c39383fd07fe 0x135c39486ed0e3a 0x1c6c02083e70906 0x1cd439187210512) (w 0x25960d688a292c7 0x25447249678446 0x199c3588065061e 0x53c345816f02d6)) (q (w 0xe2c201896701aa 0x5843584065880a 0x10041d186d1079e 0x25613e80650e4a) (w 0x4fc000895f05f1 0x53e14480cd0196 0x3a417982d10725 0xd9c1908079124a))) (q (q (w 0x53c1ab83590296 0x17b42f186110ba2 0x1934321862b0b22 0x195432b86590b6e) (w 0x22542ab81090cba 0xff41ff87250da2 0x1cd44b180950e4e 0x1c6c3908289036e)) (q (w 0x1ca4376871d11fa 0xf9c197848309ae 0x255c39687230082 0x1b4444a892e812b) (w 0x254c06487250b3e 0x23641bb87270d16 0x13bc298820106b6 0x1c7c39586ef0a0a)))))) (q (q (q (q (q (w 0x3cc02083e704fa 0x3264ab872d0512 0x114422681a90329 0xd4c2f386050c2a) (w 0x16d42cd85dd064e 0x42b4856b0bf6 0x1bb438e80cd0196 0xe2c0908895109a)) (q (w 0x1041f386d10806 0x1c8c390828901e6 0x7c23280e8836f 0x114422683570726) (w 0x194c30a85df0bd6 0x180c2fe83210c0a 0x1ac41d6840d126a 0x6dc200810d0e4a))) (q (q (w 0x1bb438e8405115a 0xa2407983e70e52 0x6de39a87230e42 0x12e42c8c1e9031d) (w 0x804277850d0a12 0x17ec2cd459f84fa 0x40d481950ad2 0x3340658451089a)) (q (w 0x163c32189230c22 0x201c2ab86050cae 0x1b442cf871b112a 0x1c9c1fe83ff0e4a) (w 0x1bbc376871d036e 0xf9c19784d70e56 0x16425084250082 0x1c8c39082890ab2)))) (q (q (q (w 0xc3a0dbc9570e5a 0x1ac40b686670072 0x44434586d1021a 0x1cac377840512a6) (w 0x199a01cc05300a2 0xd6c0378423061a 0x53c1ab814b0e62 0x174c2f386430c22)) (q (w 0xf6430286570b1e 0x225409388070aae 0xffc2cf87250da2 0x6dc01c872707fa) (w 0x1c8414480c90e6a 0x3cc02c84a1084a 0x1bb438e8723012a 0x135c39587290dde))) (q (q (w 0xf9c197827d0906 0x255c39680410ab2 0x23644a887268073 0x253439a85050a62) (w 0x1c7c395803900a3 0x1944a5403984fa 0x2534396827d115a 0x19242a040658e6a)) (q (w 0x155c32880958ca6 0x19439383ff112a 0x1cd439b894d11fa 0x13ac27a85050a12) (w 0x16c24a87251282 0x128c01c82c300ba 0x196c2f3403987ce 0x2024491405b8aae))))) (q (q (q (q (w 0x1c944b083a280cb 0x19542ab40c99292 0x49e1de89108223 0x13cc25082050395) (w 0x1cac028414f8ab2 0x6de13e80518e3e 0x10bc1018965043d 0x1c7c01c8015029e)) (q (w 0x80c00a414f8dde 0x1c7c24a84f30dde 0x1ac201cc039029e 0x133c398414f848a) (w 0x88a102c5050a5e 0xc3e0c782458332 0x9144a344cf8182 0x59c345866701ae))) (q (q (w 0x6644a1458f82ca 0x66610088eb09de 0x1a2a2cfc5c304dd 0x10341ab80e301da) (w 0x18fc2ff85e10a4e 0xeac29f864b0c9a 0xd0c284834b0e6e 0x64411140e389ea)) (q (w 0x7f4187434b88a2 0x100c2b280e309de 0x1c7c39586ef0e4a 0xa2400183e70946) (w 0x149e20287210e46 0x6642b2c02b043d 0x133c1ab45c38402 0x195c267c6430bc6)))) (q (q (q (w 0x1cac377850d0aae 0x1a2c06b830e8bc7 0x1bbc06480f3125e 0x225436883e70e56) (w 0x13bc0fe858f0802 0x1b442e188950bc6 0x1cac37785270802 0x1c8c14483e704fa)) (q (w 0x23741ab40c98e42 0x38c29f80c10c96 0x13d428487370756 0x1cd445680c881c7) (w 0x1cdc04a85de8193 0x30427a850906ae 0x1bbc100819909de 0x133a04ac4a30e56))) (q (q (w 0x155c277865703fa 0x1bbc04a88950bc6 0x1bbc4a140958e56 0x251427741998e56) (w 0x1a2c06b82450332 0x1cac377809506d2 0xa24064872707fe 0x81439a87210e46)) (q (w 0x256396803907ce 0x32613e871f0589 0x13ac48388950bc5 0x1c9c3908289115a) (w 0x3241fe84010e46 0x25424a84eb0a0a 0xe400183e70e5a 0x12e40ce8954812b)))))))) (q (q (q (q (q (q (q (w 0xbc22d40c9831e 0x143428480c88333 0x32613e842f09d6 0xe406481b70129) (w 0xe639586ef0ab2 0x102204ac3730a61 0x156a064c6510fe2 0x14140cec4eb091e)) (q (w 0x18142f341b78072 0x33403c814a840b 0xa24071819c861f 0x1c8c45684a307e6) (w 0xecc35840e38e6a 0xd1c1a1841c891f 0x1c9c0ce8039099f 0x1c9439081b701c6))) (q (q (w 0x1072071c0390e5a 0x15d432e41b7868e 0x163e2ab82350a4f 0x55a248c4910ab5) (w 0xd1c0ce45c380ae 0x124407180390736 0x18ac2f240e38072 0xe42ad419d86ae)) (q (w 0x1c9a01cc0e30982 0xe204ac55f012a 0x88a01cc27d00a2 0x19242a24051805a) (w 0xac45140e38ca6 0x178e10f82210923 0x80444a45eb8312 0xd6c0ce86128bdb)))) (q (q (q (w 0x64442e80c108a2 0x1cc20cec21f0442 0x1c7c01c8283095e 0x20d420740398e56) (w 0xcec19f85308c23 0x38c2ef463f8506 0x38e390828906a6 0x1cc4325c4bb0ab5)) (q (w 0x1946170841e8c9b 0x9bc30486450b71 0xcec19e841c8b73 0x195e12188948cab) (w 0x18fa32dc2fb0845 0x1cac38f8731095e 0x7b4333463f8072 0xd5241ac1670fe3))) (q (q (w 0x38a300c6011092 0x128c1d5863f115a 0x1c9432683e70632 0x1c8c25687370652) (w 0x1c7c39884af0506 0x38e39680390e56 0x38c39384d10845 0x12bc141833d0676)) (q (w 0xe4395871f0e62 0x2176298873481c7 0xcec19f80e3129a 0x1cac39884af0506) (w 0x882071c0390e3e 0x13042ad48dd815e 0x250623a8532925f 0x250e28381fd09d9))))) (q (q (q (q (w 0xa3a2dec5bd04dd 0xbe22c845b005e 0x1ffc230494788c6 0x6c402847ff88b2) (w 0x1c7c017828f0902 0x10bc260863f0ffe 0x14b2028c72b01c6 0x11c44a2463f88da)) (q (w 0x13b4260842f005e 0x1442578283067e 0xe438f872b0dde 0x153a01cc0e3085e) (w 0x234411a40518a06 0x8d61ad888c81c7 0xe6a446c35b0841 0x672468c2bf078e))) (q (q (w 0x22544838201084a 0x241e0d8847c833b 0x13d42a149498a66 0x7f4277494b8a62) (w 0x14ba4a8c507129b 0x255629f895389ea 0x1a2a4abc4250899 0x258e1ab895f818e)) (q (w 0xe4a4b3c35b06fa 0x215c20449698212 0x1704137485786ae 0x25ae1fa85568b83) (w 0x14624b6c42509d5 0x25be27584f3042a 0x11aa4b8c6590aad 0x11ae22684510352)))) (q (q (q (w 0x63a064c0c90aad 0xb7c10884d508f2 0x12ec281805109de 0x11e44a8818e92e7) (w 0x141c298497589aa 0x644060822292ef 0x25ee227835712f3 0x181432986150bbe)) (q (w 0x118c1f386030bfa 0x25fe18087f092fb 0x13544be89818812 0xd2a4c1c28907ce) (w 0x180c21286050c2a 0x215c20484970182 0x12ec4c182fb05b2 0x1c9c1d5855f07ce))) (q (q (w 0x1c7c14189730e6e 0xa24377872b0072 0x1cb439082350e46 0x1bbc39587310c9a) (w 0x8d41818974846b 0x1c7c14180390dde 0x8d639884bb0e56 0x42407d814f0e35)) (q (w 0xc8418d80e8829f 0xbcc1a98465003e 0x172c2ef844d08a2 0x17f430286530c2a) (w 0x158420488570c06 0x92c358434b8512 0xeac1d687370b97 0x1c8c456834b0bbf)))))) (q (q (q (q (q (w 0x1c8424b8727084a 0x11fc17d82d901ce 0x19341f382350e6a 0xe439486ed0e3a) (w 0x1cac38f82830e5a 0x25d211ac7310976 0x51a1a5c72b0dde 0x1744315858d033a)) (q (w 0x3cc0b3806f05ee 0xb7c18383a30cce 0x1b44144834b05f6 0x100439187270e42) (w 0xafc2ad83e707fa 0x233c137434b8976 0x194e43d84108c07 0xa24333816700de))) (q (q (w 0xbec18383630ac2 0x1c8c39387210da2 0xf9c1fe840108fe 0x1c941a587350c9a) (w 0xa0c39884bb046a 0x1cb401c871f0e56 0xc1e25d8730846b 0x14c21a5c6050be5)) (q (w 0x4841d245f391b2 0x149e293855690f7 0xbec204897d0a5d 0xa242ac83e71306) (w 0xd6c29848cf8e42 0x1cc41d5872d119e 0x193411a85050072 0x6742ab48cf8e46)))) (q (q (q (w 0x1134309862b0cb2 0x1c842318289033b 0x1c9c46c83ff0a5a 0x9f438f872b119e) (w 0x8d428284eb084a 0x1cb4391864d07ce 0x233e1a085308c27 0x184c4b9c73700a2)) (q (w 0x184e11a85050072 0x14144b985050129 0x1854231844c812b 0x179c17d860509aa) (w 0x31c0b283571242 0x179e1ad83770d16 0x179c29684630339 0x1c8436882890e62))) (q (q (w 0xff420087230e4e 0x156404a86130e4a 0x13ac212864d07ce 0x8d439680390a0a) (w 0x67606d8158812b 0x126424b805d0589 0x149e29382308bcf 0x1424309c3d70a9d)) (q (w 0x15742b087370e4e 0x174403782f692e7 0xc3431582fb0cce 0x25ac398865908fe) (w 0xffc39286d10bda 0x1cd44b9872b07fa 0x251232cc55907ce 0x1cc423f831103d6))))) (q (q (q (q (w 0x1bbc39082890cb2 0x1564396827d0e56 0x25432684ef0e46 0x1cc204ac039046a) (w 0x164639586ef0b22 0x25611a80950a1a 0xe4211ac7f5081d 0x1082286c5571226)) (q (w 0x153a32cc41f0682 0xa241794913907e 0x25ae11b81ca928b 0x25aa4b9c3fd0ab5) (w 0x13cc260849700ba 0xe404a8875085e 0x14c0ac40958dde 0x882377c55902aa))) (q (q (w 0x51a4b5c0af016a 0x1594110497580de 0x1c7c27485e68acb 0x20424bec0950072) (w 0x18541ac84510182 0x174c31586050bca 0x1bc33345d18ba2 0xbec18682f70ba7)) (q (w 0x18ac298847e8c57 0x1b4414487310ba2 0x10942ad83ff0e42 0xc6401c897d09da) (w 0xcfc19d83070e5a 0x254395871f0506 0x10ca2e8c7930e46 0x2a444e443384ce)))) (q (q (q (w 0x10c60bf84309023 0xcaa103c17d040d 0x111c28a432b84ca 0x145e22385168a2b) (w 0xa4221ac17f0869 0x984147429184c2 0x72e0bd81ca851f 0xb120e6c17b0399)) (q (w 0x99419642c584c6 0x14662238518865b 0xb1a25ac4450969 0x98c40042c784c6) (w 0x11f6221847c9003 0x12e2240c4430901 0x99446444b9888a 0xd60bf8034913b))) (q (q (w 0x246a130c2611081 0xd1c05b4841888e 0x23261ff88ec816f 0x1402234c43b08d1) (w 0x96c15e4501887e 0x13fe21f84fe857b 0x7d20fbc17503ed 0x5c40ca41f582ea)) (q (w 0x65621e84aa82e3 0xc9a254c43d0951 0x5dc215432784ba 0x10a60bb84288857) (w 0x248a0bbc1770859 0x20c0e3442d87ea 0x91606b8244838f 0x23ea255c3e91265))))))) (q (q (q (q (q (q (w 0x225440b48fb84c6 0x246e1f58920902f 0x1322074c25b01d1 0x974492425b8832) (w 0x13261f588568833 0x24d23f5c3ef0fd5 0xfe44b3485787d2 0x15a62b480009243)) (q (w 0x22b5c56b0001 0x16540c140018ace 0x159e2dd826e8307 0xa72137c5bf04dd) (w 0x19742ab429d8b8a 0xa76321829c8aaf 0x15f22c1c6050b05 0x16dc2c0457d8b6e))) (q (q (w 0x16162db85848b03 0x159a2cac6450c11 0x18ec00045678c8e 0x60e31d81828003) (w 0x16622dbc63b0b79 0x18a413745998c52 0x16ee2fd85da84df 0x17022b4c5fb0ad1)) (q (w 0x16d42d345bd8bf6 0x15ae2da856a8b4f 0x520bcc1790029 0x5fc00a4187830e) (w 0x5ee0bd801482ff 0x520bec17d0029 0x1c4c00a45b58d9e 0x170638780148b7f)))) (q (q (q (w 0x522e2c6af0029 0x1c2c00a45db8e2e 0x5633280148bf7 0x63a003c007031d) (w 0x440c7400d801a 0x63e37b818e8023 0x10a2215c25f0855 0x97c0bb442984be)) (q (w 0x97e21c842a82ef 0x5da214c4390851 0x1d8c09441778872 0x10ae13384308253) (w 0xd221ac4410869 0xcfc42040358882 0x2de22380b68873 0x63a0bfc26702fd))) (q (q (w 0x130c0e3418f8ec6 0x16d636a85b4838f 0x17022dfc76d0b7d 0x1ad42e245c18ed6) (w 0x176e3b885da8b8b 0x522fdc7670bf5 0x94445840158cd6 0x96e184825a8c0b)) (q (w 0x25414183290ba1 0xbe22e8c72b0e3e 0x20a41ca83590282 0x1d7c4b8887d1092) (w 0x228c11246098222 0x1cc418184d5036a 0xcac00280af016a 0x174413e80950072))))) (q (q (q (q (w 0x17461838973060e 0x25ac1954629925e 0xff4162827d0c77 0x130424b805d0c52) (w 0x2542e8842f10ea 0xad44a245d18072 0x13aa321c7210c53 0x174438f8431099e)) (q (w 0x1c7c39582830caa 0x190e17d8642899f 0x13aa322c0ff0461 0x191e2e8871f0862) (w 0x195619580b509d9 0x5f232ec71f0862 0x1972332c00d000e 0x191c267827d0ba2))) (q (q (w 0x1cc425989128c8f 0x1cac38f855d0e6e 0x107c18184c68cbb 0x25bc1ed866b8ab6) (w 0x9f438f84310e56 0x93a357c5d1099e 0x141c33583dd0402 0x1c7c21884f30a06)) (q (w 0x191c35785d1099e 0x2cc0e6823c8d5f 0x19242a141cd8016 0xcaa37bc7ef0d9f) (w 0x237419541cd839a 0x133c13e86af09ce 0x242c0a344e78c8e 0xf1c2e8866a8c8f)))) (q (q (q (w 0x1cc2267c4e7099e 0x11420c44e78606 0x1cc4259847e8cd7 0x1c2e19e88f88d5f) (w 0x1c3e276833f09e5 0x13ac31483430cb5 0x18244b883191052 0x1b44385870f0bda)) (q (w 0x1ac232dc289056a 0xf9c1d383dd1252 0x1c941ff86d10e42 0x734279470b87fa) (w 0x25ea0e6c5ed112a 0x1e420c82990536 0x81431482f900ea 0x25c440388290ff2))) (q (q (w 0xa0c16481cd0c12 0x1bb4394872b0cb6 0x1b441f3871f0862 0x1c8414482b507fe) (w 0xff4392872d0e46 0x18a62e8872f099e 0x141439b855d0e69 0x20dc118465b8a12)) (q (w 0x90c0a7871b072a 0x21742a9855d0e6e 0x196c27583190676 0x1cac141870f03e2) (w 0x1b441f3871f0862 0x1c9439082b507fe 0x174439784cf07fa 0x7b42e946298c52)))))) (q (q (q (q (q (w 0x1cc4389c82905f2 0x1b441f3870b0be2 0xff439282b507fe 0x1c8414485d10e5e) (w 0x18a439684cf0e46 0x146c357896e8e2f 0x51a357c27d0e56 0x1c4c2f24763910a)) (q (w 0x1cd439884231242 0xf9c38f84310d5e 0xad41ff86d10ab2 0x174439783fd0e4a) (w 0x133c39187210512 0x1c5c31484e70e5a 0xff4314827d0c76 0x12f439844cf899e))) (q (q (w 0x156a357c55b0c53 0x1abc2674713897a 0x18b631684d48e2f 0x15aa3b3c4b50c25) (w 0x21060a480cd0196 0x4e242ec5050c7d 0x13e0868157009e 0xe4c1ca83b10831)) (q (w 0x1a4368815701e6 0xa2c143806700de 0xc3417982f50cce 0x1bb4394841f05f6) (w 0x21d643e81108273 0x1ac427789290bda 0xe9c1ec833d068e 0x123c1c948b18da2)))) (q (q (q (w 0x6e411e80f30482 0x123e43e861d091a 0xc342e9c5d305e9 0x23e621188dd85f6) (w 0x1c3c212848f0b9a 0xad436888950bda 0xecc494448f8e5e 0x201c41788f88b9b)) (q (w 0xa0c39888b1091e 0x1b441f3871f0e56 0x1c9439082b507fe 0x1744397871707fa) (w 0x122418c896c891f 0x44443e861d072a 0x184c32b814f0946 0xa0c24787370a12))) (q (q (w 0x1b441f3871f0e56 0x1c9439082b507fe 0x1744397871707fa 0x1c6c0848230891f) (w 0x17b408888390402 0xcec1a184ef03e2 0xff43688725091e 0xa0c38b83e707fe)) (q (w 0x23b4247c72b0e3e 0x184e21289468a13 0xcaa458c3050845 0x2dc11284ef015e) (w 0x108c25b846d08a6 0x133c39585ed039a 0x7362e885370716 0x1c2e39788750e15))))) (q (q (q (q (w 0x23e61d988751251 0xc0c0e6870b0845 0x14242ac83ff0e62 0x7362e8848f04fa) (w 0x88a385c51909dd 0x1832490c0db0346 0xf7448649238ad6 0x203618c880c924b)) (q (w 0x7fc11f832b0e15 0x1c06e470b870e 0x7a411085070022 0x1c2c236837d0a5e) (w 0x156c1ff85ed112a 0x17b626784bd0e56 0x340088007112d 0x24ce18c84ee8e17))) (q (q (w 0x424118839503e2 0x904123871b0a32 0x24d6088883910fa 0x1bc31188030291) (w 0x199c063848902c6 0x7b434584a3084a 0x11b41be84d5005e 0xad4391871f126a)) (q (w 0x17b439088f90d62 0x9f41c58537039a 0xffc368848f0606 0x133c39884bd0e2e) (w 0x10620e6c5d10e5e 0xd5c03c8075050e 0x29a2f6c14906aa 0x56437780870046)))) (q (q (q (w 0x107c182865701aa 0x142247cc55b07b6 0x123c47c827d070e 0x142432880508a13) (w 0x54a284c48f07b6 0xe541aa80f30182 0x1a414386d10832 0xbcc033806f003a)) (q (w 0x21f4417820505ea 0x1c840888807056a 0x1ca417d83050cce 0xd6c39782c90dda) (w 0xf6c2e888ed083e 0x1cdc2848723091e 0x1d8c17a401d839a 0x174a034c14f00de))) (q (q (w 0x2412284c2fb060a 0x247426a45d381f6 0xd6c39884b31226 0xf6c395871f0846) (w 0x1fbc31e87350ab2 0x195c403882f0a12 0x1cbc15a81cd0e6e 0x1c841ff86d10ba2)) (q (w 0x1c2a284c48f003a 0x7c44734651836a 0x20e430e82310912 0x1ac40ae89050b12) (w 0x1d8e121824b0e36 0x1c8c211837d0d16 0x195c3978721056a 0x53c17084a30ba2))))))))) (q (q (q (q (q (q (q (q (w 0x741ff86d10a06 0x123c1ed850900a2 0x88200ec1cd0e6e 0x93a0e6c20301b2) (w 0x11b425b45098312 0x239e273848e896f 0x1c941fe83c7083d 0x76473848f003a)) (q (w 0xe7a247c1ad043d 0x239e1aa80f30632 0x7247cc8091209 0x217439a401d8e0e) (w 0xf5c39b855d0e62 0xdcc42e491d8682 0x21762ae87310e6a 0xc34333815f00d1))) (q (q (w 0x1a2c493842305f6 0x1b4415a814f0ec6 0x1c5c1ff87230e42 0x128c2a985510e5e) (w 0x1d9c12586b11226 0x1cdc32d891d0ba2 0x1c7c395828310ba 0x1c92034c4cf003a)) (q (w 0x1d9c25e806912e6 0xa0c32d885d0e6e 0x133c2e8872b0e3e 0x12dc39a4069803a) (w 0x1cdc398855d097a 0x1744395871f107e 0x7403484e7099e 0x1c00688968cb7)))) (q (q (q (w 0x1354238870a8ec7 0x1cdc398850b0966 0x133c395855d0cba 0x156400e806909ce) (w 0x58c2f644718e2e 0xd6c1be868b018e 0x21240f686670846 0x1224311861f1006)) (q (w 0x135401784a3084a 0x11c439a873108da 0x1c843688725056a 0x15641ff83fd0e46) (w 0x1bb4394871f0e2e 0x154426785d10e5e 0x1a427382c90aa6 0x173a00ec65b003a))) (q (q (w 0x190c034c4dd1166 0x156c25d872f084e 0x743998723063e 0x11c639083f30e5a) (w 0x1ae035828d05ed 0x7439984f708e1 0x1cc420a83d70e6e 0xa0c1e287250e6a)) (q (w 0x14fa146c71f0e56 0x20ec1c844158946 0xc7c07d853f08e3 0x11fc39186d10946) (w 0x13dc395855907fe 0x108400e87330e6a 0xf5c39b83d90d62 0x1cc41d383c50e4a))))) (q (q (q (q (w 0x1c7c39582830682 0xf9c210447f851a 0xa0c1a0828d08fe 0x1c8a146c71f0e56) (w 0x179c397447f863e 0x109425185e68aa3 0x22cc32484dd0a7e 0x17461c885ef0226)) (q (w 0x17b61c881130d9d 0x1b4418f861f81f6 0x1cc438983ff0e46 0x1cd427b828d0f26) (w 0x1ac41eb8737074e 0xa0c1e2872507b2 0x74399871f0e56 0xe3c1a58614851b))) (q (q (w 0x185615a8289089a 0x1cac1418347119d 0x17b2146c28d0e3e 0x136c1c8462381fe) (w 0x225232dc5430c8a 0xd9c1a9465d8482 0x32c06682f101d2 0x81442d895b028e)) (q (w 0x44443e8395100e 0x1c5e42581428d9f 0x1cb23b3c4b9092d 0x8141aa47938ffe) (w 0x1b4441dc0c7100e 0x7a43b1484b87fe 0x1d8e395823f03fe 0x40c145828701d1)))) (q (q (q (w 0x20a40a1862b11ba 0xd542f485e51006 0x1a2c1b480c702c6 0x1bb439488950ec6) (w 0xc34333806f0e46 0x15420a1c3ff0da2 0x23742518425090a 0x18bc417854109ba)) (q (w 0x1fbc08888070c92 0x121627b87210e3e 0x92c358815f0d9d 0xcbc3768729029e) (w 0xc7c38f872b0506 0x1cda0a7c7210e46 0x15641c5814f090a 0xc3433383ff0da2))) (q (q (w 0x1c84391831f0286 0x1ccc146841d0846 0x1cac141832f003a 0x58c4a741438e3e) (w 0x186a0a7c369018e 0x50c39a44858ad6 0x13dc03441438e62 0x1cb439b8643084e)) (q (w 0x12ec25e825b0e5e 0x1cac38f841f0ab6 0x7a42484069863e 0x118c110821f005e) (w 0x137429281f1084a 0x213c317863d09c2 0x1cdc1aa84f70bc2 0xffc3688657018e)))))) (q (q (q (q (q (w 0xd6c38f80690ab2 0x743998723063e 0xa0c1ba868b051a 0x1492248c71f0e56) (w 0x1a22a8c4dd0c26 0x1c8c18f835b1096 0x1a2c146801d0e66 0x1c7c395828306ea)) (q (w 0x1cc439a81430922 0x50e03788a480d3 0xd4c24486210bc9 0xc7c15a8289084e) (w 0x184e1fe841c8923 0x2040ac461b851a 0xa1414487928c57 0x186c39246438e56))) (q (q (w 0x12ec4b9461b80d2 0xff438f89190d9f 0x186c19d87638e62 0x1cac14180690e4a) (w 0x1a6383828d0e3e 0x1cda146c3b30c45 0x3040aa461b89ee 0x47408c88968c47)) (q (w 0x14c428986508e0f 0x1a41b9872b0a66 0x144e38f872b0506 0x19461d980ff0cb5) (w 0x1cdc07d84f70bd9 0xe9c1ee883f0d62 0xc7c289872b0e3e 0xe422f6c01d0e66)))) (q (q (q (w 0x108a32dc0fb0766 0x1c8c36885ed09ce 0x1cd428988ed07fe 0x86428a45ed8e4a) (w 0x1e4e49c838e8a2b 0x1cbc21382b508fe 0x1cc425e84bb0e5a 0x1ccc27b8721074e)) (q (w 0x197223fc55b0e6a 0x139c20f465d8276 0x11fe392847f09cf 0x197435883b30c3d) (w 0xffc39186d1063e 0x1c9428984f708fe 0x11fe39a801d0e66 0xffc20f82e1118d))) (q (q (w 0x11fc39b83db0cae 0x144c13e801d0e56 0x29c0d981ee88ff 0x195e27b86f68c3f) (w 0x144c273865d874e 0x1492273c01d0e66 0x12bc26a84630ffa 0x154439647fd89ee)) (q (w 0x182445986410512 0x1ff439782b50ebe 0x1c8c368831f0e62 0x139c2ac83ff082e) (w 0xd6c39085130e3e 0x1cd400e873309ee 0x2124321835289cf 0x10d420f875f0ab2))))) (q (q (q (q (w 0x1c7c25884b305c2 0x154628983db003a 0x154228ac5150a9d 0x743998723063e) (w 0xf6c00e827d0a2a 0x11fc27387370a26 0x17b41ad87250e42 0x11fe1d685ca87b7)) (q (w 0x1c2a273c28b116d 0x172e12485518e56 0x245223fc47f0e4d 0xbac2044643856a) (w 0x21f44138353071e 0x1d7c08888071092 0x212e03c88b68e17 0x1fcc29281ab08d1))) (q (q (w 0x190421384d910bb 0x7a42a844d98ebe 0x233e0f68310918f 0xe3a46ec31f0e15) (w 0xc6448ac4970562 0x247604a842f0982 0x24d640388271301 0x154237ec3410df9)) (q (w 0x1bf428a41eb83d6 0x12a631284a89273 0x24d2312c4f70a85 0x1b4249ac731115a) (w 0x177c49a4945906a 0x24d613b85e68bbf 0x24723f3c4c10fcd 0x1c7c260842f126a)))) (q (q (q (w 0x12cc39b491d8716 0xcbc19a82830a7e 0x24d6251872b0e3e 0xbe24a3c42f12dd) (w 0x3a42b18393008a 0x5dc1ab8451003e 0xbf42de88670c16 0x21f441788270812)) (q (w 0x444403884911a6 0x1c2c18d83210ebe 0xbe24b3c72d0512 0x25b614583570036) (w 0xbe4246828904bd 0x25ee217849692e7 0x83c280497d8982 0x1cba107c5250a52))) (q (q (w 0x14a625184ad0916 0x26060fe850b09d9 0x15ac15c807505f1 0x104417f82fd0b3e) (w 0x100436880cd106a 0x12b4259872f1232 0x1bb438e87290e3e 0x69c00c81709307)) (q (w 0x119414e82f7089e 0x1ca42cc826f05fe 0x150200cc8d30e3a 0x176419381a789ee) (w 0x260c39b83b90032 0x21641d387250946 0x201c413882f0222 0xd5c04f83330632))))))) (q (q (q (q (q (q (w 0xa243af884906a6 0xb4416682f284df 0x156425d8918853b 0x13540f583108b33) (w 0x145413c827d0b32 0x13d410c852508c6 0x7ae39a871f0a9e 0xbcc024801b0ad5)) (q (w 0x27c4bf859985ee 0xa24456835706a6 0x167c38e86ed0e46 0x1cdc27b852508ca) (w 0x176419384d703d6 0x27c137829d0032 0xd4c1ab83190666 0x201c4248641105e))) (q (q (w 0x1c7439482890ebe 0x177c39284050e6a 0x664568723074e 0x6040d585010fe5) (w 0x185c31b820f08d2 0x1d7c32085670b7a 0x11bc14284588303 0xcbc199828306a6)) (q (w 0x251c40687e684df 0x9dc13c846f0c5a 0x27c1934465897a 0x260a280c35306ae) (w 0xd4c1ab8329013e 0x60414982870506 0x1c74394872b0e3e 0x209c417875f1092)))) (q (q (q (w 0x1ccc2598537100e 0x18de20087128bb3 0x15a4406c0cb0da2 0x109430c84890572) (w 0xa140d5845908d2 0x1fcc292846f0042 0xcdc141835506a6 0x1764197826b0666)) (q (w 0x1bb438e872b0e3e 0x212439684bd074e 0x44430e875f0c82 0x12b439784b30946) (w 0x11a60b687f084d7 0xd4c1ab83230b31 0x17dc2fc85b7050e 0x135c21a826f0786))) (q (q (w 0x1ca4395871f04d6 0x12f439286ed0e3a 0x20bc3af88490e5a 0x11a425984ad0a6e) (w 0x9ae40388270822 0x116431a8463041d 0x1094396825f0b2a 0xc8c24284d8841f)) (q (w 0x1004087815284df 0x30409fc13f0da2 0x11c107826f06aa 0x14a4244828500ce) (w 0xb3414e82f512da 0x1ac4135826904da 0x14dc256872f08d2 0x12f439286ed0e3a))))) (q (q (q (q (w 0x1d7c32088490e5a 0x128c41781110c3a 0x11e40388270822 0x27c19385990bb9) (w 0x1b420a9c35306ae 0xbc41cd814b0802 0x10bc39784890562 0xd44193891f0142)) (q (w 0x19042ab88030632 0x1c94088861d0ebe 0x1f9a050c2850e66 0x1222134c03908de) (w 0x15ac134872f0572 0x97c0508355101a 0x167c433860b0bae 0xa14143828b0b7a))) (q (q (w 0x1c74394873302a6 0x1cb425e87250dda 0x44430e875f1092 0x69c2518807105e) (w 0x11c39b83b9076a 0xe9c2ef873512fe 0x216400c88ad0e46 0x1cba023c4a30222)) (q (w 0xa1417582690912 0x182c2eb825f0a02 0x1ca417f85bd10ce 0x1ccc251872d0e3a) (w 0xbfc1438152834f 0x1d7c320885c84d3 0x304033813e84d7 0xae4406856a827f)))) (q (q (q (w 0xbd4158897b0e5e 0x14f40508355027e 0xa2c4bf841104d6 0xef412f85010d62) (w 0x60430b860b0bae 0x159c2de859f10ce 0x1cb425e83a70e52 0x9a43928733104e)) (q (w 0x1d7c4248807105e 0x18620c0c71d0dda 0xd5413580a10b76 0x153c09f820f09ea) (w 0x1ac420882f5050a 0xb44166829d0e6e 0x6041dc83bb05ae 0x1c94376871d04d2))) (q (q (w 0x212439684bd074e 0x209c417875f0c82 0xcfc28a40a1900e 0x9aa0c0c1eb0a9e) (w 0xbda0f5c5670c2e 0xa1c2088357027e 0x13dc35881eb05fe 0x60439b83bd0772)) (q (w 0x1c7439480a109ae 0x177c39284050e6a 0x644568723074e 0x20bc3af86411092) (w 0x11e0238807104e 0x93422f81ad0aa1 0xd4c292828508c6 0xccc19b86b10e6e)))))) (q (q (q (q (q (w 0x190402383b7076a 0x1c8c39a875f1092 0x6439684bd115a 0x11e30185008033) (w 0x1c7c14183290129 0x10044a240a18e56 0x6061238550827f 0x15c04080af112d)) (q (w 0x55c1cf83a102aa 0x9240f3855083d7 0x1cc2126c16d0cce 0x12415e40198032) (w 0x2072134c2f705e6 0x7b4398426b8976 0x1024136c3010cce 0x6600c8807104e))) (q (q (w 0x9be2a188210819 0x1cac4a382790129 0x93612686b0853b 0xbd200cc8ad0031) (w 0xa8422d42cd8562 0x180420642a188c2 0xca62f58518864f 0x179a199c075116d)) (q (w 0xcde217897b05b6 0xcfe15182a904d5 0xf0e1d080b30659 0x9f41e382bf11a2) (w 0x1d8c393445b87fa 0xe9c37b44858032 0x140632e873489b3 0x1c9c395871f103d)))) (q (q (q (w 0x2ce19680b30032 0x1a413c8501090a 0x1ccc00c872708b6 0xd6c3fe44858e6e) (w 0x1cd425d83030bda 0x140600c87270a26 0x14a600c83db0e4d 0x14a22b3c0e7083d)) (q (w 0x14a600c87270ade 0xd6c1bd883b0d15 0xa2406683588b6f 0xe5421481f301d2) (w 0x22cc43e84dd09c2 0x182c3af81111092 0x17441d883af0b7a 0x1b4413b82930212))) (q (q (w 0x14a42ac83ff07b6 0x1bb438e87290e3e 0xc7c39b84f70906 0x6439387230e4a) (w 0x13dc24284d90e6a 0x7ce39a87370e66 0x1cac38f827d0acd 0x6439383fd090b)) (q (w 0x246413c80b28a53 0xff438f852900d2 0x1a639880190e4e 0x13dc03483a70a85) (w 0x44442c87350e66 0x1cc41ff813880d3 0xe541d381090da2 0x1c9418f82b50c86))))) (q (q (q (q (w 0x201c43e882f00d2 0x1c9c0f9872f0222 0x1cdc39987230032 0x15bc00e40698e36) (w 0x2ce00c872707fa 0x1c9c395871f0acd 0x108209cc2790032 0x39c13b862d0552)) (q (w 0x7ce13c872b0e3e 0x11340f88487045d 0x10c4144846709da 0x15b40f984bd0e5a) (w 0x13d427e84fb0b3e 0x15142a184a7094a 0x4442ba88d310b2 0x1b3c39785570ebe))) (q (q (w 0x1bb438e87290e3e 0x7414987230e6a 0x1a405983a707fa 0x1c6c39b80190e4e) (w 0x18ec14e40b38e62 0xdec4b141f384f2 0x108c393429d86b6 0xc3c20c44678032)) (q (w 0xe4c1c882b3056e 0x21f414e8467074e 0x1d7c08888031092 0x7cc39682890aae) (w 0x192c1ff86d10212 0x1c6c39186ed0e52 0x39c05987250526 0x7413c872b0e3e)))) (q (q (q (w 0xc3e00c872700d2 0xd6c232843112dd 0xe9c32183190842 0x2cc39287230272) (w 0x9e4395871f01ce 0x643938069003a 0xc3c397875f1092 0xe5418c896e88cf)) (q (w 0x1b4423781090862 0x119c2ac83ff0c5a 0x1cbc15a811110fa 0x1cac38f80e7061e) (w 0x7413c82770e36 0x1c9400c872700d2 0x1402034c7310166 0x1c9c289873308b6))) (q (q (w 0x121428940b38032 0x1c9418f8642861f 0x1cbc18783a7078e 0x6439385130166) (w 0x4e2059c7330e46 0x1cd439984f709b2 0xf6a059c7370166 0x334074413987fa)) (q (w 0x16dc26c8422861f 0x1c9418f81390612 0x2cc1ff83fd0da2 0x1cdc39a873309ee) (w 0x2ce00c87270e46 0xd4a1edc28906a5 0xa244b7845b8632 0xd6c232872d0862)))))))) (q (q (q (q (q (q (w 0x9e4391872b0e3e 0x192c3af88490842 0x1c9c059801d0612 0x31c45344658032) (w 0x80419484ee88cf 0xca639183530632 0xd641c78103061d 0x105426a430f8722)) (q (w 0x109422684630a3e 0xd7c187831912de 0xa7421183a70652 0x2124469887d10b2) (w 0x1cb4144875f0222 0x1cd437687290e56 0x9e403487230e6e 0x2cc00e83090526))) (q (q (w 0x1c941ff86d10ab2 0x64393846507fa 0x11bc0f9862c80d3 0x11942ac83fd00d2) (w 0x2cc00e82770612 0xd5a034c0190e4e 0x1a439840b38512 0x3bc05280f080d3)) (q (w 0x12f4237862c814b 0x9f428a41f384ee 0x15bc20f851305c2 0x105619f882c8653) (w 0xd641af828b01d1 0x1b440aa80c106aa 0xe3c07980fb01fa 0x444424887d0722)))) (q (q (q (w 0x1bb4394831f0ebe 0x1c9439182930e6a 0x20fc1ef83c90d62 0x1cac38f8329074e) (w 0x1ccc00c872700d2 0xca616383a081fb 0x9ac2f3846f0865 0x1162232c4ad0976)) (q (w 0xa24211872d0552 0x190c30483a7050a 0x11943978435056a 0x1b442ac871f0612) (w 0x1a409c827707fe 0xff43928723063e 0x1ccc00c872701fa 0xdec4af835481fb))) (q (q (w 0x3f4398413986b6 0x119606080b281fb 0x1b4438981550e5a 0x21f41c9892901e6) (w 0xad43af81111092 0x10541ad87230e5e 0xf7c35883a7105a 0x742b783c90e4a)) (q (w 0x1a400c872701fa 0x80410f44158e62 0x1cb4145895688df 0x2474074849708c6) (w 0xc8415884ad04d6 0xe441c9872f0636 0xf7c35880fb1252 0xa4c3768729074e))))) (q (q (q (q (w 0xffc36887230ab2 0x7418483fd0e4a 0xad41078488890b 0x1cbc18d82890946) (w 0xcfc09c829d09aa 0x108c1ad829f0552 0x190443e861d090a 0x1d7c088884911a6)) (q (w 0x156426b85370e6a 0x1c941ff86d10e46 0x74184841507fa 0x1a400c872701fa) (w 0x10042ad40198e62 0x3f625d86d100d3 0xf3c14141398e62 0xb8c25c420f87a6))) (q (q (w 0x1444463429d892e 0xf3e00c8731118a 0xbec398847704d5 0x1a2c01d80a487a7) (w 0x5b40b5835b0cce 0x4e439244158812 0x121631b87308273 0x7aa252c53d0911)) (q (w 0x13720f5c401021e 0xe8418c82b1094a 0xef4358810f073e 0x9b420744a58802) (w 0x187441384a504db 0x1d7c08888071166 0x1c94242872d084e 0x129639b872f0da2)))) (q (q (q (w 0x11ac253c2890e45 0x1ca41da85bd0c32 0x11ae17e82ff0e3a 0x33c39183650d15) (w 0x55c013807f112e 0x146c235891102aa 0x1d7c46987370032 0xbda235c3010cce)) (q (w 0x13660ab8067094e 0x13ee368810f0802 0x4e439384a50e65 0x11a40f586b0894b) (w 0x1b4418087310cce 0x121624286d083d7 0x13ec35884690e61 0x121439689711052))) (q (q (w 0x19c17b41eb83d6 0x1164087828502ae 0x1004234846d0d62 0x13f6033815689f7) (w 0x13ee41484fb0e61 0x1c9c39281eb0949 0xc6415888c283d7 0x672252c39f0742)) (q (w 0x129438380818102 0x1d7c08888b30c3a 0x199c389872d084e 0x1cbc20083010e62) (w 0x2bc44e8530833b 0xac417a806702b6 0x10041ad839f0742 0x2484383415b8e4a)))))) (q (q (q (q (q (w 0x20a4413841102b6 0x643928971100e 0x644253845082b7 0x8c40f880db044a) (w 0x3cc08f87070e36 0x20e430e84a50a03 0x1d7c08888d31166 0x6740ad872d084e)) (q (w 0x1c9439784010e66 0x1294087824c82b7 0x1d7c08888b30c3a 0x56c242872d084e) (w 0x1004393873303d6 0x4e439787250da2 0x1cc425e84b682b7 0x13ea0cec72b05f6))) (q (q (w 0x201c413840f0c52 0x67400c86d112e2 0x11aa0cec3a70032 0x234c200840f0a02) (w 0x209c08888390ebe 0x11940aa41eb900e 0x11a4358810f0e46 0x1b4420084070e62)) (q (w 0x140426c86d0821f 0x20e441481eb021e 0x4444b8884911a6 0x67439684270ebe) (w 0xe9c39786d10802 0x209c1d3826c833b 0x43c20a41eb900e 0x201c424882703d6)))) (q (q (q (w 0x1ac4357872d0ebe 0xe9c0ce83cd07aa 0x1c7c09c843502b6 0x100439387330e56) (w 0xd6209cc7250da2 0xcca065c3230196 0xbe418e82ff05fa 0x25b4065835305e6)) (q (w 0x1640e5415b8512 0x7ae2368532833b 0x9361da835d0811 0x9b600c81eb0e61) (w 0xa7e22c829f005d 0x125426a82a3119d 0x31c3f54333857e 0xe8c34580f302ca))) (q (q (w 0x101e1ad833b06ee 0x14bc11082150a2d 0x20d43f544158182 0x1372232c3a301e6) (w 0xd542f0862f12a6 0x101c20a84650632 0x11b41ad87330e46 0xa7c212833312fe)) (q (w 0x64393871f08da 0x1c9413687310982 0x1d442543338272 0x32c0ad82f906ba) (w 0x56e17e82ff0512 0x13442085c90579 0x56c176813f028e 0x1bb438e872905fa))))) (q (q (q (q (w 0x13639287230906 0x4fc13483b9081d 0x1d403c80010b8e 0x1bb438e804d05ee) (w 0x1c8c14480cb0906 0x193439880018e4a 0x2124414885b104e 0x1cb43af8971100e)) (q (w 0x4e439387330666 0x128c4aa404d8e6e 0xb7c3f14075874e 0x1d426a40798682) (w 0x10242ff885900f2 0x11b44bf81eb06b6 0xe9c39b872b0e3e 0x14ca03ac4bb0032))) (q (q (w 0x12bc26a407988ee 0x9a628b853083d7 0x203ac0750e61 0x2124414885b104e) (w 0xa743af8971100e 0xe5c03a872d0866 0x1cdc026864d0ab2 0x1c9409c87270e66)) (q (w 0x1361e1839a8003 0x8d203ac3cf0001 0xf541e986b102c2 0x403a83a7079a) (w 0x1c9400c872b0e3e 0xa7a000c1390e4e 0x6403ac4bd08da 0x1cc438f843504da)))) (q (q (q (w 0x118c253844c853b 0x234c21380190a66 0x1ccc14e872d0ebe 0x56c17942bd8e5e) (w 0x56e1448205105e 0x14ba16fc0010579 0x1d439842f38a22 0x166a03ac0190e3e)) (q (w 0x6a400f81710ad2 0x114406583570572 0x1ca4144815b089a 0x81421386ed0e3a) (w 0x201c3af88d30e46 0xb7c1ad80750e5a 0x10d409c87270e66 0x6000872f0e3e))) (w 0x3ac2bf1275 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4908897773814300036065476661985326),(3,125356406538375),(6,125356406538379),(8,125356406538387),(9,878304192523108507),(10,657604719695413264),(12,74959820859557094407782446),(14,1094498417932353582),(23,8781695141208057774274),(24,3122240455364105195389349438561857214248787978),(25,693282995252667918627511648273),(26,131406874820783),(28,8966185102140568354862),(35,3813582614325309221811945441273082303073534018),(38,8929224051753676865738),(39,8191345248066774139019),(40,1139547611231781084),(45,188574834868286),(50,316941063171404971189557518358),(52,15973703839),(53,100949106390483070995275783),(58,9335124487216131956941),(60,136905372664009),(64,122056462180487),(74,8966176081197418266670),(80,73450914497703847856029742),(82,121510531637384),(83,123705729687688),(89,103366958029716727928578070),(91,16645005533),(92,873791246241448070),(95,977380085656101010),(100,38689205319407381657550910),(113,11585230852322524217370),(115,8892357587952331268290),(116,2028466290842674116885172300431366),(126,8892389109848636506142),(135,465542669093622746093320125164003526975518),(136,228707009282110),(137,3383643),(145,1294431),(147,316950432568012044583183843357),(148,125903880405126),(155,8929260079443331440723),(159,72846008866022264651759649),(161,316941062728683098577054154769),(167,2454404321066399894675792362348558),(169,31243321877580584061201579937868077580969868541986),(187,194621209395299),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(192,95668787191854),(193,14647165183078376472610),(194,999886538786611339),(195,873797843311214726),(199,13087703208),(202,1639378441399271468),(204,8781695141208057766023),(206,102266259726491),(210,131406740316255),(211,148935338065420226518093293583665139926775069192985600721391550510),(219,1103505618663833813),(227,1058442130840871051),(229,102266259726474),(230,16308756627),(245,8892402629447505281229),(249,9298244509318174605513),(250,1378133375302656018),(251,1378164161628233746),(255,12550611091),(258,3514711),(259,1089973376486105234),(263,8412710713539151020189),(282,38689205319407381120532512),(290,11342651527),(294,871548477895258300936702566480),(301,626470506477604812164561510594),(303,194621209362531),(304,14564253830),(308,9298280542512233480372),(309,1139543212648366288),(310,571993586564148327064405524526),(311,316950433269001833483577524256),(326,316950433268988321034756644893),(327,13423403142),(328,15436669062),(334,4908922549843975926758808016633902),(335,8781695141208057913538),(336,1071983720075436198),(350,4908922545310504103203948611485742),(354,119860459298954),(355,128656552321162),(358,12323339323644752551950),(377,139104932921525),(387,131407411527726),(391,258939178769107283199957075415124566424732811810586655),(403,2596388618048186536256528225402902),(404,70730351792736861997449354),(405,119860996235410),(406,133055135768722),(411,601710798886883559748635672770),(415,1139543212648243401),(420,1482918),(421,3514715),(460,3947882487389488365582),(480,2028478672963555933725056765018140),(486,9335079443522806939842),(488,9335110969269954388122),(493,103366958029716727928602703),(502,1835103),(524,2028466291749516060052333485178886),(532,194620672491619),(533,15705358563),(534,10551947470165694996502),(536,128658297348290),(537,16242229475),(538,133056612294850),(540,136355885244595),(557,12618523257621661278278),(563,316941063023831003756406972430),(567,16308986022),(568,14056842373115293614106),(574,1080992019110232232),(575,9335061403277317595182),(576,1117024664621220008),(583,1458345),(584,2332744531810993868252225357930575),(596,1783485382936592428),(597,12765709902292852490266),(602,131957302051020),(604,138554573168844),(612,316941969902780279295553617942),(615,8966153571445618622510),(627,136127403826747570550662301185919206703114),(638,122056462254095),(639,13724918087124272185396),(644,138550948733084),(646,38689094629935189986885658),(649,8301953677456122576942),(650,9335169527061367455956),(651,1135041812513849524),(652,1135043461982617780),(659,4722789855323438333978),(680,98967724818478),(683,237503102304318),(689,14351864145614343323654),(690,1458311),(691,72846193360510996046315714),(692,14942159955973048975366),(693,15089733908562725388294),(695,123709958095049),(696,3481903),(697,1292567181070221326),(698,3547451),(699,3121523),(701,3514641),(702,3547409),(704,3547417),(705,3514653),(706,3547421),(707,3383583),(711,38689094494809606832078874),(712,12081020974),(713,2028404384168011861222355525255174),(714,3187043),(715,999895335215251595),(716,67963555842068352477073370509482319890),(719,15052993570294320398402),(721,3547439),(723,3350835),(725,3383611),(726,1121520017173315785),(729,1071985919098216587),(730,711649014735487006),(732,13097638698481107927106),(734,14942313105852063088706),(735,1089951383434608754),(736,131951194357894),(737,999910728378040459),(738,702641815480746012),(741,139099899232302),(742,856692290065372727563801321501),(745,708129208743646459652649230361),(749,1116972981198831736),(753,126455783997608),(761,9187577552375861838018),(765,1053922586415644778),(770,1414189110826229786),(772,21269554704392781535618445367853957151),(775,716157013214765195),(776,104879037654952797627088928),(777,123709823869144),(778,17780534069267299817583672046115242063),(781,9297942706013082640430),(782,3416427),(783,8855450560964926316688),(784,3481963),(785,122056462254103),(786,14020102025499160502364),(789,999886538518175879),(790,76171219038350535755956428),(791,3416435),(792,35063092006408789468790858),(799,1121530463808970968),(800,3449209),(801,316944992291134308760995618878),(802,11584965139944509423645),(803,104877783118695709465067534),(805,16175161566),(808,517286693199637728055689100903967705489437),(809,2596388618048038926270742678208526),(810,9003105606939157627091),(811,38690238458685344117915710),(812,123709958037712),(813,104576695506072249255059485),(818,8412589094907325776018),(821,16617195862012035563948715911726358534),(836,684627416971264024),(840,131953543463056),(887,131402311057547),(889,837749804301860922),(891,4722929496601049923646),(892,981870486445580315),(894,139104060383445),(896,981864992377716826),(897,1008886590141939808),(901,21269615559050744215698450016520233022),(903,133605831123122),(905,16175128798),(907,103668857163972541377855502),(908,138550546071676),(943,230906032537662),(947,76171182144862937689981130),(959,131957033123984),(969,287236849347507371761057022026),(998,130857387450534),(1010,3383655),(1011,1094503917638443206),(1012,103670111835338168452448288),(1014,106691171848117653227094030),(1015,227057741840446),(1017,38690090862203211029659704),(1018,194072393007166),(1019,38689205319405182097276960),(1020,3481959),(1021,1914086473058533414),(1023,614090803816416130059610947782),(1024,1026940026280878283),(1025,3547423),(1026,1080983767806124125),(1027,235304079048766),(1028,157788509290558),(1029,2482463),(1031,1458199),(1032,116560246309013),(1033,708130115585585138057680773134),(1034,11142315339769518088206),(1035,91280762353413126405472270),(1036,91579599102934788543299598),(1037,123705729663118),(1039,8412728728488691384474),(1040,3121505),(1041,122056462254233),(1042,80273610948694),(1043,3514721),(1044,3481935),(1045,16711950489),(1046,1085491220154351817),(1047,3514703),(1048,2744623),(1049,86745150360733360006496288),(1050,8892114323192567570463),(1051,2842939),(1052,3416379),(1054,1134987379708313724),(1055,9335079445721964413122),(1056,556749474090266561228193417926154848944138),(1057,122060556427459),(1058,16980418780),(1059,76472860111866094232944834),(1060,3449175),(1062,1906764406486890646808698917437462),(1063,3383639),(1064,87421443276936),(1065,2810191),(1066,626466576841461225469628711106),(1067,316941969902793790644325449754),(1068,3416445),(1069,3514655),(1071,15504015535),(1072,9335065932174168965274),(1073,138550545711150),(1074,12080971862),(1075,14315123807345938333762),(1076,999886538786676883),(1077,999901932285010067),(1078,139104933011672),(1079,716150965162065966),(1080,842260551895662682),(1081,1139547611231699122),(1082,190773858123838),(1083,3383631),(1084,2892111),(1085,8191340772507713495179),(1086,3416411),(1087,12654889823513367691290),(1088,1134993976173994014),(1089,16912449582),(1090,2744607),(1091,136354475286653),(1092,1117015863494451230),(1093,257522661479598424338324570134),(1094,123709957996633),(1095,846851935645522176176856154126),(1096,16040886447),(1097,1906764406486890646808698917404686),(1098,102266259619903),(1100,80273610948686),(1101,8929278060856559296542),(1103,16309330130),(1104,28411490926041094410125326),(1105,1035923583082487942),(1106,38689094494794762149904398),(1107,38689094494794762149871630),(1108,136355549806721),(1109,2040037),(1111,9298167939323382202461),(1112,1013430876934611089),(1113,3449203),(1114,3383667),(1115,2028448957264014187361744988487686),(1116,9298275992726473170974),(1117,6899784929231949152392),(1118,977373487780929670),(1119,13651153631026661179442),(1120,11745345566),(1122,1139544862318485724),(1123,132503232167982),(1124,123709555318943),(1125,1950092727471718442),(1126,122060489121946),(1129,3449191),(1130,68917073748282960657318082),(1131,8412710712439907877058),(1132,9187505493132019597506),(1133,8412728729038447247554),(1134,21269980649851854681295169527418052670),(1135,16711876777),(1136,10403102867),(1137,14899470483),(1138,515043508500448168123758108806),(1139,6937133796325314169927653866561558),(1140,123705729663111),(1141,133603213492374),(1142,123709958062285),(1143,1117016417545855128),(1144,1013431972620558478),(1145,123705729695894),(1146,122056462254227),(1147,122060488827027),(1148,316941063023831003756406980633),(1149,8818570611658029957323),(1150,1094503914617913483),(1151,86745150360733360006561824),(1152,21269615559050744104900861743958540310),(1153,999919527894032538),(1154,86441406115155582617075737),(1155,8855486620552901755047),(1156,12147933331),(1157,2842911),(1158,1013431976714674321),(1159,316950433453550339013697060920),(1160,38689205319407381657403424),(1161,76473561164708137047490754),(1162,7018303053657472152539564732014674),(1163,4612122917624525439038),(1164,70730351792736862400512194),(1165,316941969755201819257287737366),(1169,13097485548602093813766),(1170,1013431975707648145),(1171,8412728726838417309849),(1173,708130114515660456140170567702),(1174,86441664356061815668711446),(1175,15772475614),(1176,5756068777307792465944),(1177,134156727500883),(1178,63143218447342015347797437398263685166),(1179,316941062728683106823458512922),(1180,9335169527061367455961),(1182,134156727894203),(1183,999919524471087246),(1184,136904701575337),(1185,136905506963637),(1188,75264487744119319828168871),(1189,14020647011082321240156),(1190,134156727763125),(1191,1906764406487333368666467946643470),(1192,136905506832565),(1196,871548476862227118711013711904),(1197,38689094494794762149904406),(1198,871548477747684348347361263641),(1200,66797874337091978355261472),(1202,126455515504774),(1203,775170052557275440889858700568700308877585804570698642972237172686882),(1204,104575551798932479471476767),(1205,1728659),(1206,846851935645522180025751257095),(1207,76171477315282266889027794),(1208,233105055793214),(1209,492787692414939467913191467758467781312526),(1210,708130115142863265445177409553),(1211,136905506881717),(1212,319511),(1214,1094504467595583690),(1216,139104530219189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1313552,get4 s1313552 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1313552 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf44258823b093d 0x11ec29940cb857e 0x1d42ac80ca8273 0x32e260843280eb) (w 0x56e00086130e49 0xf1c28983fd0b59 0x64000872502b6 0x5c616c804c82b7)) (q (w 0x6a63af88b309b9 0x8ee0268801083d 0x23641e3837307fa 0x56c392871f0e56) (w 0xd62000c0010032 0x24bc39682890c46 0x8141a5839101e6 0x41d5831f100e))) (q (q (w 0x3a20adc6d10e66 0xc3c1c8828b0206 0x245c0ad82050696 0xc7c3768729100e) (w 0xeac46e835d06c2 0x1c9c39980010e6e 0x18fc398415b8e46 0x112421484dd09ea)) (q (w 0xacc2de860b063e 0x113a15cc71d0e52 0x13d400f852d08c6 0x128c04d853f01d2) (w 0x10cc144849706b2 0xac41c882b90e5a 0x8141a588d31166 0x201c3af89170c92)))) (q (q (q (w 0x23741b0835d0fde 0x643768729063e 0x1cdc1d584830e66 0x56c2ac87270002) (w 0xae610c851682b7 0x11fc0adc15b0e45 0x118c13542d98002 0x7c17d844f0e62)) (q (w 0xacc2cf80e90b32 0xd641b0835d0136 0xa2446e8391071e 0x1bb438e8729063e) (w 0x201c1a58205105e 0x1ccc000875f11a6 0x9b439682d90e46 0x108a00fc72702b6))) (q (q (w 0x201c1a58915074e 0xc0c299846d0866 0x12ec03c8513095e 0x1ccc18f8019003e) (w 0x9f4289401f8002 0x7c398409b84f2 0x1cc200fc2bd0e46 0x1c8a0adc01908da)) (q (w 0x7c1ad873311ba 0xa72135c0010756 0xb4130426d925e 0x66c22f8223005b) (w 0x9b42ac801f0aa2 0x9ac39b815b05e6 0xf6a130c7270032 0x814391826b863e))))) (q (q (q (q (w 0xd6c130872d100e 0x98600f87330002 0x138421484f90b71 0xa1c11081f109c6) (w 0x9ac1aa83530182 0x201c3af82051166 0xb241ad871d0e52 0xc7c38f872b11b2)) (q (w 0x7c00c82610e46 0x7aa136c0010e66 0x120c13641eb81ce 0xa7602d826a84db) (w 0x14ac14f84250351 0x12c441f854f09ea 0xde4260826d0e6e 0xc7c38f872b11b2))) (q (q (w 0x984391829d0e5a 0x1ccc000801f06b6 0x23cc368426d8032 0xe5406080c701e6) (w 0x201c102834b06aa 0xc7c136872f056a 0x9841be87230d16 0x1ccc000801f06b6)) (q (w 0x130414f40018032 0x14200fc71f085e 0x13042398039066e 0xf3402842618e3e) (w 0x146395871f0072 0x62136c2a303e5 0xbf4335429d8a62 0x25b425582f905fe)))) (q (q (q (w 0xd2c14482b50812 0x1cbc2fe882f040a 0x2543f788070e5a 0x1bb439482a908da) (w 0xc6439880010032 0x1c9c1d587230e16 0xa4c4b342bd86b6 0x1ca42418095003e)) (q (w 0x426b86ed0e3a 0xd6c393870b0632 0x114305897285b3 0xbf420c85bd0096) (w 0x10244b684ab05fe 0x20bc102834b0c3a 0x1fbc40381110bfa 0xaf416c872f056a))) (q (q (w 0xeac391870b0636 0x135c376871d0e52 0x1161ad87270002 0x11342128307092d) (w 0xa241a985e50ff2 0xc6415f897d0e5a 0x1c9404a80390142 0xa2422d84ea8073)) (q (w 0x11b4025c72d0862 0xe440382050e62 0x1c7c23182a90a56 0x4022835b0032) (w 0x31c07e40398e46 0xc6404a837f0d16 0x16c1ad835306ae 0x7c39682890e62)))))) (q (q (q (q (q (w 0x402287250032 0x1c4a00fc0390e46 0x1c941ad8411027e 0xbac49a83528143) (w 0x128c0d38489076a 0x28417d82fd09aa 0x12f4136829f084a 0xd6c26b871f0e5a)) (q (w 0x28639787370e46 0x43a07ec24d02a5 0x8143938911106a 0xed4023410f900e) (w 0x3f417f82fd021e 0x187439880a10512 0x17f4324882f040a 0x7c3f788070222))) (q (q (w 0x11439287230072 0x1bb438e87290e6e 0xd6c393800109ae 0x10943fc844c803f) (w 0x2d41a984ed0bca 0xc6419d832b0512 0xaa413080950e5a 0x1c8c281835b08c6)) (q (w 0xe9c46287308073 0x64281803905b2 0xe2c3918001003e 0x144154852e8073) (w 0x6428180390e4a 0x14ba01cc001003e 0x7c00c850302b6 0x814391804b0002)))) (q (q (q (w 0x140c1ad871f100e 0xe4000801f0032 0x154201cc29d003f 0x11e401c80458a0e) (w 0x14cc00c87310002 0x13aa00fc019003e 0xde429840398caa 0x64000801f003a)) (q (w 0x7c00e847b008a 0x127a022c0190002 0x8042f14047884a 0x741bc85328097) (w 0x11400c8001003e 0x660da847c8003 0x210200fc1f1043d 0xe82022c14701ee))) (q (q (w 0x12c428a4051841e 0xb6c46b40958506 0x2c6058839e8143 0x2d6403834b0725) (w 0xa0a07ec52b0071 0x43e256833f0dfa 0x1ffa09fc3630821 0xd520a9c4590552)) (q (w 0xc7c1a9415b863e 0x31c18f894e834f 0x93608588f4841f 0x107a130c8370465) (w 0x252136c379107e 0x152401c4095907e 0xaf61e4841e853b 0x172a000c0010e41))))) (q (q (q (q (w 0x7a42e542d988f2 0x157c16dc7370e62 0x1544288853485bf 0x1c9a16cc2d903d2) (w 0x124439742f385be 0xd6c46c84af0e46 0x1cd4398872b0e3e 0x1082183c4a30aba)) (q (w 0x14ec3c9426d84da 0xc7c24884270a72 0xde400e87230e66 0xad42ae873506b6) (w 0xcce32385cc861f 0x1cb4397830f0841 0x439884bd0976 0x1cac38f826c861f))) (q (q (w 0x1e4a19fc30f0e6e 0x109c18f86150a3a 0x142c4634353856a 0x1c8c1a987330072) (w 0x10c420f83a707ae 0x12f425d872d0e5e 0x1c7c19f87350e62 0xbcc2ad830f0e6e)) (q (w 0xc3e39287210002 0x132c1b981b70a59 0x1574398873501ce 0x6de000872b0e3e) (w 0x1cc219fc5750465 0x1cdc395871f04b6 0xf5c20e425b836e 0x1cdc12d873101ce)))) (q (q (q (w 0xbcc2ad830f036e 0x6de000872b0e3e 0x246212dc2df0001 0x12cc25682830676) (w 0xdcc1e3856685bf 0x1574398873511b2 0x24e2187c72b0e3e 0x1cac38f801d05be)) (q (w 0xaf439b42df8792 0x412d8727061e 0xdcc0b84353836e 0xb7c398417191b2) (w 0xd4c151801d02e2 0x1c9c18787370792 0x4395871f04b6 0xb6439b4171836e))) (q (q (w 0x15842af87350e62 0x1cc403c873484b7 0xf1c39b82830aba 0x1c9c20d83c9078a) (w 0x4395871f04b6 0x107203cc171036e 0x1c9c39880e7078a 0x1cac38f87370abe)) (q (w 0x1e40b881b70002 0x1e40b882d880f3 0xf2420e40798e62 0x5c40db855d0e6e) (w 0x1e439a85610e4e 0x11e40c040798002 0x10d414f872c82e3 0x5c426a81eb060e))))))) (q (q (q (q (q (q (w 0x105c390865b0d62 0xdcc38f872b11b2 0xd5439885e110fa 0xde400e8733063e) (w 0xdf434580c706b6 0xbcc39183ff0da2 0x7600080790ab2 0x12cc2a7852b09a9)) (q (w 0x2364398801d0e6e 0x105c209872b0e3e 0x1e4000855905e6 0x1cd42ae82da803b) (w 0x76000801d02e3 0x7439283fd05e5 0x108a00ec0790002 0x1c9c398801d09a6))) (q (q (w 0xae203cc0010abe 0x1e42678531068e 0x1c9c299846d08ee 0x7400087370abe) (w 0x7439882d90e62 0x156a000c00102e2 0xd0c28b401d88aa 0x86429740798a5e)) (q (w 0x6de1de826e82e3 0x7ae1de816d04dd 0x189212dc1770899 0xa7e2ff88590aa6) (w 0x5640d9809103dd 0x3fc1c842a381de 0xb6e1b2872285b3 0x2be01580af02f1)))) (q (q (q (w 0x215a0cac2d30329 0xc7c43f42df875a 0xd0446a42f3834e 0xc3e0638892860f) (w 0x128424c82dd0589 0xd4e43c82f4868f 0xdfe1c282790711 0xe1607d83f5028d)) (q (w 0x1ba21c4c16d0d55 0x6440eb43978a66 0xed6056817c8737 0xee60bd817903bd) (w 0x55a1e1c1cb0941 0x22ac3e343cd823a 0xf462d181d2879f 0x127a1e1c4bb0785))) (q (q (w 0xafe15f83a105c6 0xed21e9c5030a5d 0x36441243d581b6 0xcf41d043db81b6) (w 0x7a203c87b065a 0x74c11784158322 0x87a20bc5a30aea 0x25921eac22307aa)) (q (w 0x106e110821f01b6 0x6961f681a50ab5 0x18603080630b25 0x18e24c82dd0941) (w 0xb76038807d0cc5 0xb7436b806d0cd9 0x10a614482f685bb 0x1ada218c07d114d))))) (q (q (q (q (w 0x112639e86d701f2 0x1d3437280f90d8d 0x116e1de840c889f 0x118e03184b90931) (w 0xe4a232c8cb0aad 0x15542a983ad0c22 0x3400385be88d3 0x784003446b8f86)) (q (w 0x11ee0f0866488ef 0x1d1c00680070de5 0x34c042815888ff 0x12461b18856890b) (w 0x11fa24ac31f10ad 0x342da44a58022 0x1b7c00886df000e 0xad41808468894f))) (q (q (w 0x20c042818688d3 0xef4180840e895f 0x12de07f84688967 0xa32150c2a1051d) (w 0xc7c248428d863e 0xc043c144918aa6 0xeac1d686cc8997 0x1ac40b5868a899f)) (q (w 0x13562a982de89a7 0x194a234c4690e5d 0x135e2aa85530602 0xb1a26cc4c50ab5) (w 0x1ec2271c3a51206 0x117a26ac6c709aa 0x11a439344f98982 0x199c39287210d62)))) (q (q (q (w 0x1aec1de87aa88d3 0xc0433f44fb899e 0x13dc33e45018f0e 0x12f4215450b8d02) (w 0x1fa40ad45138976 0x127c25d84b88a2b 0x15c02a82bf0b66 0x15542a9832680ab)) (q (w 0x3bc05f80ea857f 0x106201bc0d3006e 0x63a05fc2b70566 0x13d4499432783c2) (w 0x9dc13c83e48a3b 0x13ee27d88ae8a3f 0x2232294c51f0add 0x1274371452b85f6))) (q (q (w 0xc1418582828a5b 0x14c41548906860b 0x9e44a4430b8a5e 0xd0e18585170686) (w 0xc5618a8277062d 0x7ca18bc4e50865 0x7ce13c827101ce 0x246228bc31f0db1)) (q (w 0xad41c9453587fa 0x45608a839e8a73 0xe5a29ec1fd0441 0x14fe1ad839786c6) (w 0x221c3db85610fc1 0x15b60bc821e8a93 0x164e21387fb12e1 0x2d612880ff0169)))))) (q (q (q (q (q (w 0x166e3a883690d19 0x10840f281e30625 0x156a2d6c35b11da 0x22442ad45b3897e) (w 0x16b62d6827b0b6f 0x1ba42988219094d 0xffc34286d906d2 0x16b6129835b0b5a)) (q (w 0x34008817907a9 0x86423b84a7031e 0xf3a2dcc8ab0a62 0x1a622ddc7ad06c6) (w 0x1ed22e3c36306d2 0x17262e386a706ca 0x17463c6836f0d29 0x16e42e4c5c90f32))) (q (q (w 0x784129835b0b5a 0x9e413e83128b5b 0x175e470812a8b73 0x176634983650ee9) (w 0x1b622eec215043d 0x2b410345df86ca 0x1c8a2f3c223043e 0xa94299873506d2)) (q (w 0xffc46484210506 0x1cac38f835b0136 0xa9416d8726854b 0x8b42d688950d16) (w 0x1542152c2510aa6 0x3b407782170366 0x11ea16dc35b01aa 0x2a40c788650b76)))) (q (q (q (w 0x35407682210426 0x94416d81e106b6 0xa9c01e40a9854a 0x107405281e103c6) (w 0xb6e1ff84850842 0x29c14182a70841 0x1c7c395809b1192 0xd6c05483ff05b6)) (q (w 0x26e15282510aa6 0x108421183fd07c9 0xf413b8279054e 0x85c07680f101ae) (w 0x78c25382470492 0xab41cb40a983c2 0x3c406b803d0db2 0x78c253821701da))) (q (q (w 0xd6c05486dd03c2 0xa9e1b186d88153 0x225412980a90549 0x129a04dc22d0136) (w 0x249c41640a9848e 0x7a425342a584ee 0xb6e18682dc855b 0x17221cbc2891235)) (q (w 0x7ba242c35b0a66 0x15aa2d6c0e7060a 0x10d22ddc59f00e6 0x99c01a443584ce) (w 0x2be13280ae806b 0x17422f5c443120d 0x98c05045c78b8e 0x17461fa89688143))))) (q (q (q (q (w 0x19922f6c401127d 0x157431245f78022 0x18061f8815a8bf3 0x196a301c0d30c55) (w 0xfec4ba461187ea 0x17361f985cc8c2b 0x9aa30bc3f51025 0x5742e9426b87e6)) (q (w 0x186644f896e8ba7 0x12da185c8ab0615 0x62401b44b782da 0x188e00188e4806f) (w 0x53a312c55d121d 0x157c0f5414f87f2 0x83e1fa820e83d7 0x152187c3f9061d))) (q (q (w 0xfe4420405580a6 0x18ae1fc88f88c53 0x105a304c3fb0c11 0xc045441784a2) (w 0x17416240898112 0x17da045c4970932 0x94c30b42c5831e 0x69e1f881a68bef)) (q (w 0x190a01bc005006d 0x130419b461787e6 0xbce1f882f2866f 0xa24180807105ed) (w 0x1d1c25243eb87d6 0x1c3c28c84ec87e3 0x1c6c44a8936894b 0xffc47845198da6)))) (q (q (q (w 0x18de18d80e88c6b 0xa3a1cfc3a7073d 0x6663f3842f0332 0x26c2a980ff0929) (w 0xef4413840c892b 0x1e2418086808c77 0x198418086b68c7f 0x191e06c89088c87)) (q (w 0x9ac228860d02ed 0x21dc42787e50b32 0x154c20484c90bfa 0x844110426b8aaa) (w 0x9fc222808a8b33 0x228a306c4410117 0x1f3a326c207000a 0x88a329c7890512))) (q (q (w 0x154c0db4655804e 0x68418541b78aaa 0x1c941d684948cb7 0x1ac439387330e46) (w 0x63c0bc449584a2 0x1554445465d801a 0xe5e2a983968ccb 0x19c2335c6470021)) (q (w 0xa2413546af875a 0x26c25b83ad0f2a 0x1f2c3b4870d0322 0xc843ca426b8342) (w 0x125c02e81ca8d9f 0x1004234405d8932 0x1b4622b84ec8397 0x624376c1ad0bcd)))))))) (q (q (q (q (q (q (q (w 0x1c1e1ff855a8dfb 0x1cc22c8c2510b21 0x9442e5470b84a2 0x3fc21781ca8b97) (w 0x125439281fd09da 0x5b411688950802 0x1ac438581ed0cce 0x11a20e5c2510e4e)) (q (w 0x5b42c881cb125e 0x1c9407f81ed0cce 0x94435887270e16 0x199c2aa81eb09ea) (w 0x1ac4393870b03da 0x14ba0e5c09b04a2 0x1a40e5446988da 0x1c2c25e822d112a))) (q (q (w 0x72c2e588828397 0x72e2c8818904a2 0x22540e583ff0e25 0x72e1288731045a) (w 0x72c38581e90301 0x84420d418184a2 0x7a42a881810397 0x1cc4128822d112a)) (q (w 0x67c0bc418184a2 0x441dc419f87aa 0x7840c78477001a 0x3400885da845b) (w 0x1182128c7c7000e 0x18043c642a18542 0x1e6a1dcc7b30f3a 0xa8224ac79709ee)))) (q (q (q (w 0x3410f81fd086a 0xf540d08003038e 0x1f340f281e10f82 0xad424644bd8342) (w 0x12f625e8180891b 0x1f4404f826b038d 0x12dc0b688570992 0x1b1c07f83ad0602)) (q (w 0xffc12387a50f62 0x1e5414481570802 0x26c2a98083001a 0x1f040f1867b03c2) (w 0x7943c184bd0f96 0x242e041c78302 0x1f041168647033e 0x12de0e3818103ca))) (q (q (w 0x7ee00881fb0439 0x2140ed85c101b2 0x1f040f081c7096e 0x17020e3c18103ca) (w 0x2140ed814d03f6 0x7ee0f287c103c2 0x1ec414483ad05e5 0x1e543d286c70fae)) (q (w 0x46408581cd1036 0x1f2c04d85c101b2 0x7ec0798783097a 0x4660c081e5038e) (w 0x4640028009033d 0x1b3c26a40058302 0x1ec4180816d04d6 0x78c33d809b1036))))) (q (q (q (q (w 0x1640ef80f30f06 0x1b1c08e87a50106 0x7940e38005021a 0xb3c01840098302) (w 0x150c2a283930a42 0x196c3ed87d90766 0x21f442c82190492 0x19942f485e10b02)) (q (w 0x1a8c3ca828906ae 0x64400480c101aa 0x4340ef87a50d8e 0x20c0068059023a) (w 0x71c07980050082 0x1f043df87cb0f06 0x78433d870d0ed2 0x154c25e81e303ca))) (q (q (w 0x160c0809b0aaa 0x1425f87c11121 0x94c0c088c10302 0x261fe83a0800b) (w 0xc615682550aa1 0x20e0f2823f1129 0x20c0f281e90061 0x20e1b781b68063)) (q (w 0x26e252819b0855 0x46602581ad08dd 0x1f1c3e184f70f91 0x20f427b846a8303) (w 0x1c00680110bb6 0x440bf419f8302 0x71e2208007001a 0x13820fdc1f90589)))) (q (q (q (w 0x13dc3eb42538aee 0xecc3d4426b8fb6 0x9cc3b342cf8d96 0x15aa139c26704c6) (w 0x129a1d0c0f701ea 0x198c215c1e7047e 0x32c24f44b782da 0x79c0fd40cb893a)) (q (w 0x132601886e4897b 0x87c11f81ad094d 0x11bc015822089ab 0x7ec11045218402) (w 0x16060fd821e8aef 0x25722c8c0530b69 0x18022dac5550aa6 0xa432a45cb86d2))) (q (q (w 0x6615480188c8f 0x15541d984710bf1 0x9c2c84471863e 0x164642c85f88aab) (w 0x87a32ac3fd0db5 0xc641cf41a18342 0x199642785ca873f 0x884111819b03f5)) (q (w 0xa860cd82a08ccf 0xef41d986550db9 0x195e2ae86568cab 0x14761c8851d0a85) (w 0x201c3f7834b0c92 0x103441085f88d9f 0xad4251852c8e17 0x19241c785470562)))))) (q (q (q (q (q (w 0x138431988b50696 0x13d40da852e8a5b 0xc7c32b86e90a5a 0xff436c86d70db6) (w 0x13242ad83e70caa 0x129c37582410d56 0x8dc12181f1047e 0x14b626a82010dce)) (q (w 0x22e429784790dc9 0x1b5a38ec6e709ea 0x128c06586e3056a 0x19241c785470562) (w 0x138431988b50696 0x1b9c1d985170dce 0x1e603c8532871f 0x1b94374851788f2))) (q (q (w 0x13822a3c6eb0aba 0x19244598543073e 0xe3c3f7875f0db6 0x1c742ac86e70992) (w 0x14b42a381230dd6 0x8fc25382410d56 0x8e411b824303e2 0x252a1c7c4d50402)) (q (w 0x1fbc488864906b6 0x132432b86e90abe 0x80425b86e70dd6 0x1aac12186eb077a) (w 0xe3c1f686dd0482 0x6cc052438f89aa 0x170c1d2439f883a 0x36c34443a5823a)))) (q (q (q (w 0x4434444b781b2 0x1a74003869d001a 0x3400385fa89ab 0x88a296c7bd0022) (w 0x1c0bd4547832e 0x1c44c45c38022 0x17ee3be8011001a 0x1c415a83530815)) (q (w 0x4002871a86a7 0x18ce07c86ba8817 0x15b22fbc1470bee 0x1a760068689800e) (w 0xb140c7871b8022 0xb1400886888e3b 0x63c28d83cf001a 0xd4a38fc2490d13))) (q (q (w 0x1d04334873d075a 0xfb43a586b30e86 0xfb6084863286a7 0x1e12319c1e90e3d) (w 0x158411a471f80e2 0x4400387028e53 0x5b400a4703801a 0x44003872d8b8a)) (q (w 0x5ac32f472f801a 0x15843fb476382da 0x3fc08486aa8ecf 0x1ef607d86b28f27) (w 0x1f360b181650ce5 0x1c0a00ac00d0029 0x4423547038f5a 0x75441882f488d7))))) (q (q (q (q (w 0xf461e885568fc7 0x101439e830106a5 0xd4e359866902da 0x146636983fb0a31) (w 0x12e2293c0050a4d 0x1f445042e785ce 0xee610283b88fcf 0x18e23f4c2550991)) (q (w 0x8340fb84ff0b4e 0x1b0435a892683ef 0x8fc0f085fa841b 0x1fa439080050e7a) (w 0x99413a861889ff 0x130c0ce45a784ce 0x1d624b849f00ea 0x51a0cec2610725))) (q (q (w 0xffc0ab426180da 0x18e603686d88c33 0x1ad60ab810d1049 0x1ae21b6c36d12b1) (w 0x1f40a347eb877a 0x61608681848fe3 0x14c2082c1050ac5 0x60c25447fb86fa)) (q (w 0x12a607c86b88307 0xc1219fc33f0aad 0x249c210841d07b2 0x42c0a843d9924a) (w 0x1c3c19540cf819e 0xc0411a415189e6 0x14723fec6b9077a 0x93a28ec85910fa)))) (q (q (q (w 0x78443247ff8432 0x91c432480d848e 0x6c14c88b69027 0xb5402183390132) (w 0x514206840f0a86 0x1924098812f028e 0x16ac2c1885b104e 0x3e41de82310b62)) (q (w 0x10e2af83ef000a 0x3b407580251179 0xdd41824099842e 0x412098c41d083e) (w 0x70423241018202 0xf7446c4105800a 0x219216ac41f0842 0x1cc2b443398492))) (q (q (w 0x7f42f1407380ee 0x21b400c83d287bb 0xfbe0cb85e68033 0x872232c9790291) (w 0x26610881890132 0x178a10ec1e71025 0xce2236c46d03ca 0x1fb4208458383ce)) (q (w 0x340bc82248b57 0x7ec0c78011000e 0xd8c1808786844b 0x17e23f6c40d081e) (w 0x94e27b831f04a6 0x96612c825d06b1 0x1aea40ec42f0d89 0xef4410c6ab0802))))))) (q (q (q (q (q (q (w 0xc7c3ee44cf899e 0x10341b1867e905b 0x190c09f47ed8fda 0x18fc09f48318d96) (w 0x1fb441883bd0fc2 0x132e265867a827f 0x229c417834f05ed 0x18421a7c8070fee)) (q (w 0x1fd409f463f863e 0x3ec48047ed8a92 0x88c2b8839a9063 0x176241ac0c112e2) (w 0x20de11a89110602 0x14bc1a082a90705 0xeac37b43418a62 0x31c03e81488def))) (q (q (w 0x63c00685c29077 0xd2c1a683908b87 0x4400681249083 0xb2c03b85ba824b) (w 0xe4c1c283250662 0x21f414c88030722 0x44411a85571222 0x1c2403bc0fb075a)) (q (w 0x1f4c36287bb0eca 0x201c420895a864b 0xeb441845bb9222 0x8141c683548e13) (w 0xe36403891112b6 0x11aa2c9c2890b25 0x1142cf446b8f86 0x244440182fd076e)))) (q (q (q (w 0x12723b2c5570fee 0x211224ec5590586 0xf8e13f828107c6 0x1b9c37085930dc5) (w 0x1a041d586708b27 0x1b1c07d87a48f77 0x170c092823c9063 0xeec1db859e824b)) (q (w 0xeee4018384876f 0x229a420c1090b75 0xd742cf4835906a 0xbf442d86290eca) (w 0xd3c40380f705fe 0x1d1439c86f10a32 0xbf620586d300fa 0x1ada17fc1f10a4d))) (q (q (w 0x14921aec77701fe 0x22da21dc43f0876 0x216c1c241038206 0x21f41658392887f) (w 0xea61d48111046a 0x804290817f02a1 0x7ee0fd85e282ff 0x3bc07583451021)) (q (w 0x496162812481d7 0x5600380110029 0x3aa28cc2150589 0x35c2b28223004a) (w 0x3ae16285e2804b 0x14cc43681b10bcd 0x1a76162869c8c53 0x88a2b6c17d0ad9))))) (q (q (q (q (w 0x10540ec41af835e 0x10bc1504415845e 0x13a41d142a18ab2 0x87c1da82c30942) (w 0x1dda250c5590446 0x10223b2c6d70802 0xc84176863706c2 0xd861d583910956)) (q (w 0xf421a3c559068d 0xa2422844ab8322 0x340e383468c6f 0x1712408c4010b86) (w 0x212e00680070022 0xf0a42ec55900b9 0xf0e133800f04c6 0x14ba0d7c1af01dd))) (q (q (w 0xc7445b45078a0e 0x41c15d8394863b 0x14bc1bb82b88577 0x3e40a342b98a66) (w 0xa9c3b3437782c2 0x1d9e33186e90602 0x1ff633787fd0f35 0xdda1ddc3bb0be9)) (q (w 0x1e0437186c500fa 0x9240e343778e96 0x5840b386608beb 0x21de162815090db) (w 0x21e6108821909d9 0x1f4243dc55f0fb5 0x75443fc74d0382 0x18b2441c5570b46)))) (q (q (q (w 0x9fc22183118622 0x1ff43ba427f84f6 0x70420b85568c5b 0x94429683f10ac2) (w 0x221e124863303d2 0x129c34e80f90d81 0x7c411080d501a2 0x8be0c78233045e)) (q (w 0x129c445c0d50445 0x7540e9807d0322 0x70411785af0ae2 0x92c2fd852d07e2) (w 0x22a4441422f8492 0x179c06a83d305ba 0x79c0da81ad0446 0x8be1248887045e))) (q (q (w 0x1cf435982fd0e7d 0x8be117800085fb 0x198a13fc55904fd 0x1b5a1c4c86d0712) (w 0x11a41c488a10ece 0x30406a85e305ba 0x26410c82110322 0x1c7412380010692)) (q (w 0x7a411781ed04fe 0x1d9e3e0871c8b5f 0x22360f38887848e 0x1b8c36281610fcd) (w 0x1f436947818f02 0x113c11948918e7a 0x7040e9859d1072 0x52c369459d9122)))))) (q (q (q (q (q (w 0x168442d844f0732 0x3543c0859d03ae 0xd240c885990182 0x8bc000888d049e) (w 0xb74441459d8b5e 0x7bc0d6822301aa 0x88a3c0c87b0002 0x224e0f78883835a)) (q (w 0x70420a489781aa 0x16342b885891072 0x16bc2ce8780882b 0x9fc112422f845e) (w 0x35411f824303d2 0x8fc38e422583da 0x90c13f81e90b3b 0x8ba2d7c22f03da))) (q (q (w 0x183c09447818486 0x941108239097a 0x9040ff80d5112e 0x183e11f87668253) (w 0x1fb43ca489d83ce 0x6d40d6846f0572 0x90444e838903de 0x8bc2d787810252)) (q (w 0x35407c86dc845f 0x1c0c12380990d7a 0x19cc03881e90732 0x8fc38142b983da) (w 0xae43a185af83d2 0x1de43d887af0002 0x6b438e422f845e 0x88411182110573)))) (q (q (q (w 0x1444a874701aa 0x1d1c11280308e8f 0x1cc409487e8844b 0x4a61178747044a) (w 0x71c112c44510b9 0x3fc1b0422f9022 0x1c543e287e10f52 0x10241ad83630a62)) (q (w 0x1e921b0c34b104e 0x1ec1b082ed016a 0x13e43e5407b90f6 0x20bc1f582f7050a) (w 0x170a1b0c071100e 0x71c42e8463088a 0xd8433d44f98ab2 0x22c092478190f6))) (q (q (w 0x170a3f6c1c70ab2 0x71c2ac83470116 0xd1e0b386748117 0x3541108211045d) (w 0x12b42fa885c9023 0x71c11282c4904f 0xd1c34e42258422 0xd1e1c482470152)) (q (w 0x2284375855f12e1 0xb741a381d70ae2 0x57c35e434783da 0x19cc3f382470d3b) (w 0xd1c3bc86dd0e06 0x87c06080d10322 0x7b441382250442 0x20443a3840b0786))))) (q (q (q (q (w 0x111438e40d18252 0x89612485f510ba 0xd1e37281610d8d 0x1f9c1e1c44912b5) (w 0x1d1c43d83470dca 0x52a1a3c0c10816 0x1f407c81d71016 0x1de43a186dd0d7a)) (q (w 0x64411080c1068e 0x13e412383490422 0x4a44088747044a 0x1ada068c40b01a2) (w 0x1cfa1a3c7890086 0x1dec1a344a98952 0x8dc2f143478eaa 0x110c222802f0932))) (q (q (w 0x1c740e3818f04f6 0x4a40688559047e 0x79c0f4889681a3 0x13e606884030933) (w 0x1b5c33183610db1 0x19ba1b0c4cb10f6 0xd840b3866d0f02 0x4cc25047558996)) (q (w 0xd6c23180f104ce 0x103c20881b9074e 0x161c2b885fd03aa 0xd843aa81490b1a) (w 0x3043d8887b0996 0x6d40d682230bce 0x156412581e90366 0x79c16e82450312)))) (q (q (q (w 0x98c16180b884cf 0x1e541f587ca84c7 0x163441487830cf6 0xb741c486e50292) (w 0x179c06082a10f62 0x99c0f481ad0446 0x9140c4812909f2 0x102c068849903ce)) (q (w 0xb9c02f42678e8e 0x2e409081c9093a 0x156412181e904e6 0x9140ff840304c6) (w 0x79c24c808904ce 0x1c7205cc12901a2 0x1ef42dd40d18492 0xf8c06841219082))) (q (q (w 0xd6c46f40d18496 0x7fe03688a68253 0x91c133c1e90e39 0x1a5c032868c84e7) (w 0xd94063838c80cb 0xb9e0ff866e8587 0xd8600881c710ed 0x4400680070e01)) (q (w 0x11d41e985e6871b 0x3e44ad43e38336 0x19416186bb0e82 0x1a5c1d6812080cb) (w 0x19603280c70d06 0x4860b281610d05 0x484342816b0d55 0x31c227895a8243))))))))) (q (q (q (q (q (q (q (q (w 0x73c05c86a30fd2 0x1fc2161c795080a 0x12663ba84638952 0xb0e12181e90585) (w 0x1f429684151075 0xce411283f109aa 0x90c12482c30bf6 0x10143f481cf0172)) (q (w 0x1a4c1b78786844b 0x127615686e48587 0x2e409082250492 0xe32112c405039e) (w 0x11940eb438d8f3e 0x197a232c5a31006 0xb0c180867f06de 0x892161c40d081e))) (q (q (w 0x211438e42258496 0x21941b2840d074e 0x73c05c87f509aa 0xfc2207c249080a) (w 0x128612480050486 0x1adc33683ad106d 0x190a1d6c13b0eca 0xb0c20883010d5e)) (q (w 0x92c20083ad0fea 0x73c05c840f03ce 0x132c3fb42c3880a 0x79c1618633075b) (w 0x18a42e442c3881e 0x62412182c306b6 0x10140e780b9081e 0x118421785e68587)))) (q (q (q (w 0xa1414487490336 0x1c41b2835309ae 0x19a439e873f0d1a 0x62412581e70486) (w 0x156416180050942 0x100420281cf0172 0x1a540b7866e8587 0x103e33a801486a7)) (q (w 0x1d8c341816f0cc1 0x13540b5884a88c3 0x100420280d08943 0x92c0f3846081a3) (w 0x73c05c82c301a2 0x1baa068c225080a 0x1722112c6a91076 0x118c36c42c3880a))) (q (q (w 0x1fac3cd44638eea 0x181c401846289f3 0x1a0a231c4f9081a 0x8941de84cf1076) (w 0x89620281cf0172 0x892267c3bd0d95 0xef43c442259012 0x522112c2250d6e)) (q (w 0x146423644f980da 0x146629885331156 0x250c0fe842f0bc5 0x1f6c1de86c68b0f) (w 0x18a626584108b77 0x119616e84650dc9 0x1f82357c1ed0ecd 0x31c27c44cf899e))))) (q (q (q (q (w 0x2414036865e8e8f 0x98436c4755828e 0x20ec43242618cde 0x1d8e25384d50bf6) (w 0x12e41d1805d058d 0x9f419d800b0156 0xe0c20180dd0682 0x14bc229846908e6)) (q (w 0x8842f185650a62 0x156410882190692 0x1a8c1b28794858f 0x22ac163871c8683) (w 0xb1e20281cf0172 0xb0c23182250819 0x1fd420281cf0172 0x10543b14225848e))) (q (q (w 0x111403e885d0a5a 0x129c0e383f10bf6 0xb1c11281cf0e3a 0x89620281cf0172) (w 0x2442163c5c91221 0x1c2c3e143a389f6 0xf3c49e83bd06de 0x13540e384470d82)) (q (w 0x8fc120871d0e32 0x10140e780b9044a 0x2a40b284d4844b 0x2e41128121048e) (w 0x18a2112c405039e 0x7a4232436f83d2 0x8940f3836f0c0e 0x892094c2250252)))) (q (q (q (w 0x8940f3862903d2 0x73c05c81290586 0x1e2094c7f5080a 0x6240d681b508de) (w 0x1e6c2e986cc8587 0x13ec163436f8d52 0x59c0b78684882b 0x198c0b2865e888b)) (q (w 0x4a40f38463888a 0x10140e780b9044a 0x896123871c8253 0x9fc38e44659156) (w 0x91c12086af045e 0x4a420281cf045f 0x18a6443827f83d2 0x132c0da84850fed))) (q (q (w 0x2e413f862903ce 0xe8a13fc405039e 0x84412743a3880a 0x150c27a84690836) (w 0x100413f83a28c53 0xd6c28c43a38252 0x9f418845198746 0x114c19581ed04f2)) (q (w 0x86420d842f09de 0x1564108834910f2 0xb1a188c1cd0802 0x13ec0e780b90a32) (w 0x4a4200840504fe 0x8fc220800c8657 0x734100817f02a2 0xd041d1417f8802)))))) (q (q (q (q (q (w 0xcac20281cf0172 0x93c16182c68657 0x9fc27d832b0312 0x100420281cf0172) (w 0x21fc1e8427f8252 0x114c13e84b910ba 0x14c429782a90706 0xd2410c841b0322)) (q (w 0x11840f6824f0422 0x10140e780b908ca 0x1d9a163c12904fe 0x8be2028247045e) (w 0x1ddc35d807b0f15 0x100420284fb0e82 0x1a4c0b586b680f7 0x1d3405a86c68657))) (q (q (w 0x102403d832b05da 0x201c2b885fd03ae 0x8640c889710fde 0x13ec12781ed0692) (w 0x100413f822f08c2 0x73c05c82c70b92 0x1aa203dc129080a 0x1eec0b786970756)) (q (w 0x172426580c9045f 0x5ac36342c7880a 0x22ac2ce432b8d46 0x13540b586c08747) (w 0x1026120823f0942 0x10140e780b900f6 0x1214064407b84fe 0x8bc0f481b50996)))) (q (q (q (w 0x100413f807b03ce 0x10140e780b90252 0x3261a485e680f7 0x17fc42c86290e99) (w 0x1a3439f8365081a 0x140e780b90ea6 0x1004202846509f6 0x1acc0b5807b0fd2)) (q (w 0x2e423283a30d1a 0x1ec0028405039e 0x11fc188874c8253 0x21642fc874f039a) (w 0x1d4c1d585b50bfe 0x1a343f484010e82 0x1d4420281cf0172 0x8be094807b000a))) (q (q (w 0x1ea43d5829f0f4d 0x17fc2c8846a84ff 0x94427d85b502fe 0x8fc120871909aa) (w 0x2e40948401045e 0x1ec3f48405039e 0x1acc12383f08253 0x4a4204868d02d6)) (q (w 0x1420281cf0172 0x117c3a4412980f6 0x6b40da82850512 0xd940b7807109ae) (w 0x1a3439e873f0cd2 0x12542a1417f800a 0x1e0a117c79b0f32 0xa1422f8137072e))))) (q (q (q (q (w 0x30411782bf1236 0x6d4265822308de 0x17fc42c81e9035a 0x172427d8461081a) (w 0x79c0bf82c30482 0x1ec3f484010252 0x10140e780b90ab2 0xeac47f842c80f7)) (q (w 0x1ee068807a8253 0x11aa068c3cf0589 0x21244734137848e 0x31c0bfc75f12b6) (w 0x1f6c3898652853f 0x5943c4807d061e 0x25840b2829e857f 0x91c1c6431182ca))) (q (q (w 0x1cf40948776872f 0xb7426585aa8253 0xeac3d243a38fd2 0x17d416288728813) (w 0x10c41e1445f8492 0xe9c14f43c38fd2 0xc461b28310853f 0x17223fc07b0fd2)) (q (w 0x10cc24ac4bb095a 0x1c4c02544338e26 0x1ec09482be8943 0x31c0b2843106ca) (w 0x192094c7e908fe 0x37c3f4847f0496 0x13ea032c12902ca 0x101418889110482)))) (q (q (q (w 0xd940b287e900f6 0x196032824300ca 0x1c4c2f181fd10c9 0x87c22b84f28253) (w 0x51403e8448857f 0x4a43ca43118292 0x4a60e7807b00ca 0x4a423fc1e90f29)) (q (w 0x114c278412980ca 0x10243ed44ad8a5e 0x4243d54409881a 0x91c32e44ef8ea6) (w 0x62404d821e89e3 0x1ec38987948137 0x13ce03281cf0bc6 0x13cc0568211040d))) (q (q (w 0x1fa418844f38252 0x146603d87128623 0x21922c8c07b0c95 0x13ce27980650b32) (w 0x1f143f080430d95 0x16763a8876f0e2a 0x1f44488173068d 0x5ce3f481d703a6)) (q (w 0x74e3a981c10fa9 0x19bc3ba83010fed 0x79c03281650fd2 0x6c4242434789e6) (w 0x13cc1a381890bce 0x4a609480df080a 0x21920d8c8ab03f5 0x146403285e303f2))))))) (q (q (q (q (q (q (w 0x1e2094c1cf0252 0x7ee2ad823f08aa 0x19609480650f29 0x9a2094c44308b1) (w 0x1e423e82790552 0x145a134c5e303f2 0x79c1d143478312 0x1b40f3867a8887)) (q (w 0x220c22ac0c1114e 0x59403281e90fd2 0x22ac0fd858080cb 0x7ee124820682cb) (w 0x2c2279c1ad10c9 0x2c611081fb12d6 0x7ee488824b1009 0x198a28bc63b0b61))) (q (q (w 0x1fa43fb830103da 0x19437280650dae 0x1940f380a88b03 0x160409084450cc6) (w 0x1942ef806501be 0x4861a381b080cb 0x113c36385170c09 0x1f6c3a687d1110e)) (q (w 0x1116123852c868f 0x117200ec01d0a5d 0x87c29784e5005a 0x66c4a084750446) (w 0x160608283f08a2f 0x1ec4978713068d 0x3040f48442868f 0xd1e1a3819b0446)))) (q (q (q (w 0x21b433a82470029 0x704255401582ce 0x1b1435983490887 0x221a255c7e9049e) (w 0x41200ac01503da 0x19e433485ab83e2 0x540cd81e7043e 0xd1c0b081670956)) (q (w 0x1b1a00ac07b125e 0x1da438687bf0086 0x9821a3c7db0e9a 0x1d02254c7e90952) (w 0x110c29644ab81f6 0x110e12385e707e2 0x16c61a482190039 0x1ffa2dac4a30195))) (q (q (w 0xd6c4a0853108ca 0xd8c3ca45df802a 0x146400a87d90c0b 0x59c33d40158bbe) (w 0x6b411180c10746 0x5ca314c4650bbf 0x88411181f10322 0xe8c30380c10b46)) (q (w 0x18a41c481738822 0x6d423243a38996 0x25dc45580ea8823 0x1ec32583a306b6) (w 0x14cc0da8015039e 0x1ec32583a306b6 0x91c208807881d7 0x22ac1a185e68747))))) (q (q (q (q (w 0x192c07586910823 0x3ae00a807b039e 0x18a612782110bc5 0x22ac07581e7044a) (w 0x1a8a075c015039e 0x196032807b0c96 0x16440e785df03dd 0xba4249805e844b)) (q (w 0xa4415782830582 0xed405d81350266 0x88c10f80a501e2 0x9140da81ad0366) (w 0x7bc18a80890316 0x1014112835b0ab6 0x542c8806500f6 0x17e07585a7039e))) (q (q (w 0x1961c484cb02e5 0x73c2f181f1068d 0x16442848389002a 0x1bb40f7405f80be) (w 0x16440328089848e 0x1f62032c05f039e 0x2241c484a906c6 0x17c403885b00ca)) (q (w 0x3ac3f481cf0b22 0x1960f386ae80bf 0xf7412740a5848e 0x73c05280bb83ce) (w 0x179a052c05f002a 0x844075c5e30c9a 0x79c0b9c5e3026b 0x17c00a81cf014a)))) (q (q (q (w 0x7c42c0844480bf 0x73c2f181fd014b 0x19a40828678844b 0xb040b384f88583) (w 0x3040f8880710b6 0x8940d68223043e 0x79c05285e2844b 0x14b2052c1cf048e)) (q (w 0x178c0f881fd0b02 0x29411242c1839e 0x29602f80150fd2 0x8960fe851b01a1) (w 0x1c143b080430d81 0xb141f88719086e 0x73c2f181fd03e2 0x142400a80a50712))) (q (q (w 0x79c1604043814a 0x10e02f80150086 0x17c3f486fd0885 0x14240b9405f8086) (w 0x17c0218015039e 0x54123849c802b 0x1ec38986e48087 0x178a052c01500bf)) (q (w 0x41429f81f108f2 0x1fa40e786d91222 0x1ec32586e30da6 0x2442174c1ed0712) (w 0xe2417486e9054e 0xef437287e903da 0x29437580430d56 0x10e1258015802a)))))) (q (q (q (q (q (w 0xf4c00c847508bd 0xb7407c88a4814b 0x7b43a886cb0712 0x1f62153c7e90c66) (w 0x10c1e782a7014a 0xd3c35c42a7802a 0xe2407c84490c86 0xfc2174c389114a)) (q (w 0x7b416e82e903d2 0x144c4c087e90086 0xba600a807b0ab6 0x7040ec81410b1d) (w 0x88c1bb81f10322 0x30442d85a30442 0x1fa41e188070aae 0x73c49782fd03b3))) (q (q (w 0xbf603d80430fd2 0x79c42280071145 0x24443fb83a70996 0xd1e3f481cf06c6) (w 0x88411181fd0932 0xf0c40380c110b6 0xa9c00a80430fd2 0x5fa153c2fd05d2)) (q (w 0x5fe0fd8911074e 0x9240fdc1e71095 0xba60b0886d0d82 0xa9e0218015054e) (w 0xd3e496842d0d75 0x342192c3250f45 0x8841118249035a 0x5402183c30182)))) (q (q (q (w 0x50406080e286ef 0x38e2fb834f0382 0x1acc3a780770e81 0x38c37887450e72) (w 0x15d4403885b064a 0x9241a340778aae 0x216c06084990446 0x10c3f488070786)) (q (w 0xbf415383770866 0x38e00a807b039e 0x1ca20a0c5830951 0xc04035856b076e) (w 0x19a407a80f706da 0x1ce435987490e7a 0x7640a386f10e8a 0x1fbc2fe81ed05ba))) (q (q (w 0x38c403882f10b6 0x1fa4021837705fa 0xe9c06080b080d7 0x1ec1b1891102fe) (w 0x5403b806b0282 0x38c403885b0086 0xba415383770fd2 0x17c00ac043002a)) (q (w 0x1b841f586d88087 0x20bc0f686630dae 0x543f48043100e 0x9a200ac0150dca) (w 0x17e09080438586 0x8fc15f800d015d 0x80411083cf0ab6 0x2442035c46f0336))))) (q (q (q (q (w 0x59400a40778b76 0x1dc1ad894100f6 0x1f6400a82410fd2 0x1ec00a806b0e26) (w 0x2bc0e78118815f 0x73c02f40b1802a 0x7b4280405f802a 0x17c26782350fb2)) (q (w 0x543f482410162 0xb0c425405f815e 0x2be12088ab047e 0x58405782410d95) (w 0x129202fc01500be 0x11bc2ad823f08ae 0x181403b40af8402 0x9043f487130163))) (q (q (w 0x17e03d801500be 0x1b0433a85fd0965 0x1c6416287ef0bf6 0x7e43b3824103da) (w 0x5402f81cf0bc6 0x38e0f4805f8fd2 0x38c02f87e908a9 0x18b202fc05f1106)) (q (w 0x38e3f785fd027e 0x212a07ac81903a9 0x9041c440f78d82 0x7ea09fc01500be) (w 0x9040a0c6c1047e 0x17c09f816102cb 0x90c00a405f802a 0x5600a838f00be)))) (q (q (q (w 0x178a02fc4050829 0x7a41f8852d0b56 0x106a09fc1cf048e 0x5428c81cf044a) (w 0x146409f846101c6 0x135a0bfc07b0c96 0x1cfc038828906ca 0x19a400287490e7a)) (q (w 0x5fc002868d000a 0x146409f846103d2 0x4d209fc07b0c96 0x540e7841b03d2) (w 0x1a8a09ac519027e 0x172433d83ad02de 0x4d40f78517080a 0x143a6413f839e))) (q (q (w 0x4fe09a813f02df 0x13c0ab805507c1 0x9c413b83d5021a 0x141418b8383017a) (w 0x91c0e6852f0a66 0x132c16387f680ab 0x55c02b805102de 0x169c15783d5021a)) (q (w 0xc54148805506fe 0x62c0d9813f00f6 0x88c24280db043e 0x7bc0da8405035a) (w 0x1460e78135002a 0x1ec02884c70ab5 0x1460e78135027e 0x144230813500ed)))))))) (q (q (q (q (q (q (q (w 0x1ff41b286a280ab 0x4d402a85d908c2 0x14609a816f00a2 0x22202ac1270d8d) (w 0x14409a8089839e 0x2f6348807880a3 0x5bc230834100ed 0x15b2028c13500a2)) (q (w 0x5540ac810d0c8e 0x43406d856c821b 0x79c0c7410d839a 0x6140868135848e) (w 0xcec2398382821b 0x7f44bb852f095a 0x1a63688068827f 0x1a40b7832b00bd))) (q (q (w 0xd2410c841b027e 0x73c0f6824f03fa 0x54028810d080a 0x1fc1e6405f80f6) (w 0x15b40d183d480d3 0x61409a856c827f 0x54028824d0102 0x7420d413580f6)) (q (w 0x93c10883490432 0x141de8656803b 0x1bcc41e85c50bb6 0x195c365417f8b7e) (w 0x24440b586cd0d92 0x101427d85c90d46 0x1acc23887408347 0x1d4c3a787510e7e)))) (q (q (q (w 0x55c07981a3000a 0x7b40bf807f00d2 0x4d400e88e30102 0x1ec00a805100be) (w 0x6b4232401d839e 0x3bc0d7803c80a3 0xe04028824e80bf 0x7f4138827500be)) (q (w 0x88411186470ada 0x5540ac8053039a 0xe04076405181aa 0x81c109827104ea) (w 0x14c11086470ada 0x93406a815502b2 0x264127405f8746 0x14606a805100be))) (q (q (w 0x238c11082ff0de5 0x5540ac805301e6 0x7406a80510c06 0x7600a807b080a) (w 0x462028c057010d 0x1c4c090405f8e26 0xf6c28a870081db 0x48606c80c10b7e)) (q (w 0x2e209ac71f0cf9 0x5342aa40b987ce 0x5fe06a84b6829b 0x8ca0d1c0050461) (w 0x1432241af800a 0x7ce13d81f283b3 0x6920fcc0051029 0xfdc21441a587ce))))) (q (q (q (q (w 0x81e1fa82ba83f7 0x662034c40100d1 0x9c415241998982 0x8961fd87e68427) (w 0xe62118c47908d9 0x142fb4233800a 0x676002819c849b 0x1bda0c1c43d0305)) (q (w 0xfa438442918abe 0xa9e1fd8430854b 0x1452157c005067d 0x1432842bb87d2) (w 0xb1e4558342857f 0x164a0a1c3fb0285 0xfe402242e987ee 0x2ae055814c808b))) (q (q (w 0x14e20a6c27b0425 0x6241f1421387e6 0xa461f4829084f7 0xa9a152c1610549) (w 0x12c403a425584aa 0xa9e26482e880eb 0x6da174c057080d 0x7ac3f786750e5e)) (q (w 0xef42fc83630c92 0x9440cf80f710ca 0x7a40f6871908d6 0x17c0768241047e) (w 0x17e00e81cf00f6 0x3b606d80d902f5 0x5ee3ec826b0a85 0xcb419e827d0651)))) (q (q (q (w 0x8820dbc2e909c6 0x21640bd41eb8472 0x172420687db0bfe 0x1f7a135c40509f6) (w 0x21640bd822f02b6 0x17f42ff827f109e 0x3542e480770812 0x101427d81550182)) (q (w 0x56e02f826a80ef 0x216402f817b0fb5 0x13ec02f84090bfe 0xd8c412417b880a) (w 0xd6c07780230bb6 0x56c06a815902f6 0x1ec03b811b022e 0x1de02f801d002a))) (q (q (w 0x47c0ab88f5036d 0x1cb401188ba82b7 0x21ac0aa81590236 0x56c03b846101aa) (w 0x7400a807b0482 0x2f63bf80bc80ef 0x1de02f81cf00ee 0x1fc06a85c90241)) (q (w 0x204202815702aa 0x46c08b85c082f7 0x5ee040817b036f 0x1fc0bf816b0b89) (w 0x2040ab815511ea 0x1fe27d817b036e 0x204202824102b6 0x63c006813e82b7)))))) (q (q (q (q (q (w 0x238c11f82c304d2 0x73c03b815b1156 0x17c00e801500f6 0xaec2a287de80ef) (w 0x32c117827f0946 0x72402b885901c6 0x172420681210bfe 0x55401380c101aa)) (q (w 0x38e20284fb02ae 0x20f42df849100a9 0x3cc43885db104a 0x7aa02ac1170236) (w 0x13ec2e4805501b6 0x17c03b80e3080a 0x48600e801500f6 0x176c412836300a9))) (q (q (w 0x7ba02ac1170236 0x48402a8037806e 0x10140e784fb01c6 0x17c00e801500f6) (w 0x5f411e405580ee 0x23d401382e901da 0x47c466815702aa 0x46c01b872c804f)) (q (w 0x118406a886b02aa 0xdc05e8054806f 0x9c02f8241039e 0xde03d8015003a) (w 0x156040840500fd 0xdc02a892f0085 0x73c03b8241004e 0x17c00e801500f6)))) (q (q (q (w 0x46c47e809a806f 0x169c057856d0096 0x10e0e685210402 0x10c28d806b0231) (w 0x5403d81cf006e 0xde121801d803a 0x1bb2021c0ff05bd 0x141d6404b8d22)) (q (w 0x35415140558e9a 0x1d9a02fc35b0b92 0x7412480370dda 0x3cc27e81f880d7) (w 0x7042ab82af0b46 0x7a41f8852d000a 0x1ac21980778492 0x7400a807b039e))) (q (q (w 0x4143e84037806e 0x1d9c0d6801f00d7 0x74121874d0492 0x11840d6888a803f) (w 0x7a03fc24b03de 0x5400e824300ee 0x1fc02a401f80f6 0x7c325805f0486)) (q (w 0x101403d8015003a 0x79c3b34015839e 0x1ec00f864b002a 0x29200ac01d0492) (w 0xdc00a86331156 0x15d40d14015803a 0x149422584dc803f 0x213c45a8641034e))))) (q (q (q (q (w 0xde18f86490c9e 0x3042d280730291 0x7c4105822103ea 0x200c0d484df0646) (w 0x1563af88b30aae 0x13dc03684670d51 0x17e3f488b90a16 0x1a8c33d87470dc9)) (q (w 0x1b423340738fd2 0x1ee330868300ef 0x1fe33c80770d41 0x1fa42ab880300e5) (w 0x19dc03b869e80e7 0x19f403b86a4814b 0x18404640bd8dce 0x30c113822900c3))) (q (q (w 0x18942bc80e5018a 0x19bc03687ef05ce 0x1d6435c86d90f2e 0x1a543cd86fb0f1e) (w 0x1e62039c7e900e6 0x1ba433f86a700ee 0x1ce03980778fd2 0x3e40f8823d0b35)) (q (w 0x1d5427081b901e6 0x200c459834d03aa 0x155c3af88a70ae2 0x197c27b806d12e2) (w 0x1a0c34286a50d52 0x1cc3ca87e906d2 0x644153407380ee 0x137c0f8821f0dae)))) (q (q (q (w 0x1d7c45986e11136 0x23632587130fd2 0x137c12e817500a9 0x1563af88b30352) (w 0x1fc21387130149 0x1d5407c80550c96 0x200c3f9808d00f6 0x1cc3f4855700be)) (q (w 0x195a02ac7e9017a 0x216c022859f077e 0x1a3c1b3835f100e 0x197c03686870d36) (w 0xa3434b404586d2 0x1a9402286a880bf 0x1541b486830d0a 0x15ec03040458fd2))) (q (q (w 0x8a406280c301ca 0x18944538807044e 0x1d643c786fb0fd2 0x15636c866f00da) (w 0xe842cf83bf045d 0x19241b5837104c2 0x1fbc02a80c510b6 0x19bc03688a7100e)) (q (w 0x1d6435c86d90f2e 0x1a543cd86fb0f1e 0xe2022c7e9008a 0x192c3d840558792) (w 0x1ee063892c80c3 0x4fa03fc0150f61 0x72c381408d91c6 0x1c4c00a81e9039e))))))) (q (q (q (q (w 0x14406540a580fe 0x8e406d8157098e 0x156c10f8223046e 0xecc01b85f880a3) (w 0xde27b86c70f4a 0x23bc25c81cf00a1 0x2940e781ef035a 0x117406d828e80a3)) (q (w 0x66c0da85290cce 0x9c0f782410316 0xe1a05ec92f086a 0x142061c4210cb2) (w 0x2940e7861f017a 0x23bc18980c280a3 0x1a343328740817b 0x195c2fc80050c92))) (q (q (w 0x172c002805a818b 0x16e35487530f56 0x12c0f740e3818a 0x1460e780510097) (w 0xda42cd805f0d05 0xecc32b405f89ee 0x3b6002887481cb 0x39635c800501c9)) (q (w 0x1e6439f878b1026 0x3cc23841178f36 0xecc049865702ae 0x9441c688650186) (w 0x14a40a0846b0e32 0x9c0f38241047e 0x206a08fc0a500a2 0x24606a80a70122)))) (q (q (w 0x3aa090c0ff0d99 0x2040e788a30692 0x144048811f03ce 0x61404640eb814a) (w 0x1aca09fc24f031e 0xaba0a0c7410766 0x1f64071814110fe 0x1d4c0e982ae82b7)) (w 0xc7c3d2415b82b6 0x38c0a080050352 0xe389ee 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(2,516155),(3,125356406538375),(4,1013430877135913114),(6,125356406538379),(8,125356406538387),(9,878304192523108507),(10,70375254507567),(12,1139547611231813862),(14,1134977481351872559),(15,238048227246106),(18,10470236295),(19,1089993170312716447),(22,14564253847),(23,8781695141208057774274),(24,16174530623),(25,693282995252667918627511648273),(26,16040878255),(27,39881261825117054746763963422439309399),(28,1099011914909565140),(33,316941969865886788397945847837),(34,23021416409796559220336051206082316402132372545568),(35,1062978718233084003),(37,1090003063702667408),(38,8929224051753676865738),(39,8191345248066774139019),(40,41875712504042078365106512360029012015),(42,76473561196232234927628500),(45,343040851092095668869973252688569768271894),(46,8781713157805590397102),(47,2765589161749467662160495015280016164792246359),(48,129207650467936),(49,1071985919098724522),(50,1474705),(52,120407194738827),(53,72544182829616679862288431),(57,2810231495336859128824043855810101312642998304),(58,76473229078273864857370779),(59,5030428816702522829481652741595168),(60,1135044011537268916),(61,708130115437997659825648148505),(63,1080987064461934639),(64,122056462180487),(65,309521584107469920158550827033),(68,8929305097851110555695),(69,8670974137219241279626),(70,1040453572733689994),(72,123705729687697),(74,5132063721132041249219137427275970),(76,99516071198864),(77,9298276039463569604777),(80,1026942225639629000),(82,8265141231558920486959),(83,123705729687688),(84,92369581219870),(85,85222285762590),(87,9298276039463368638651),(88,5111761478491907805808953896976416),(89,103366958029716727928578070),(90,316941063208429071974319644701),(91,16645005533),(92,123160269013145),(93,76171292789271641403392145),(94,74962256266694364788621456),(95,2028466291749516073564784185065478),(97,9150598492535846928536),(98,36225235789696792086576188790502252566),(100,16241868966),(101,1090000867967975594),(103,716158662683549838),(104,98968060362872),(113,188590712210576804305941548789134516079001389899636758),(114,386275075653531634408249540667),(115,8892357587952331268290),(116,2028466290842674116885172300431366),(117,41875712504042078660538152562243387439),(118,190773858123835),(122,232751467470038630140557344782),(123,98967322066972),(126,75264598438093461590319316),(128,117570471193471488694116358),(129,136128068440738034159215693611858126782470),(130,4722848419710780194863),(134,1094496765913309329),(135,76473450479740094625972418),(136,228707009282110),(137,3383643),(138,8191345281055680061597),(139,623996741244265943592740831318),(140,133606099345582),(143,343045836833112705967985634488676233494575),(144,9297861642867312123931),(145,1294431),(146,68916815340722097963122844),(147,316950432568012044583183843357),(148,1071983720276967622),(152,68917073752787108832157841),(154,1089950282311655439),(155,133052182536306),(156,136903694819497),(159,623991603457106540609051811985),(160,8043618171438351753274),(161,38688541092472550863355921),(166,1085491220154228889),(167,299607786669183913019509448718),(168,1094498968896159890),(169,614090803816416130059611087046),(173,1544941102749851741863059160808272875202953145264438984726),(178,12550545436),(183,16107651135),(184,16712007861),(185,1089997566144528552),(187,194621209395299),(188,873790146729820294),(192,1135043461781430389),(193,32947139636544433371283490),(195,873797843311214726),(199,13087703208),(202,1639378441399312428),(204,1094503917638443208),(206,28413151371721600143802394),(207,9298276038910189830261),(208,15503605935),(209,172627285393434),(210,1302623),(211,12618090910408166268998),(212,38689906390261073732845630),(215,172627285327898),(216,1121522763603230888),(219,1080966725577695366),(227,15235186856),(233,9298212957725321977899),(236,1414180314733232157),(249,9298244509318174744777),(251,4427745561524495081490),(252,1360145915297783822),(253,12322888959833724805134),(255,316941062101426246076518809617),(258,3514711),(259,12765628834200420605963),(262,8302012226449093894172),(263,2332702436106670082195404007612430),(265,12765628834750780792858),(270,10537279574),(274,2914797253721464234006),(278,1071982067720773774),(280,136905372803250),(281,481917598875992078),(282,38689205319407381120532512),(285,599231896087876840161686528212),(290,11342651527),(294,708167594684214036332414230542),(296,136351522816120),(297,37783396492987540211163186),(298,4722722293080878473238),(300,1540282755446235158),(301,108211921663782136115421254),(303,194621209362531),(305,8670956114573656211590),(307,16175104180),(310,76473745596118427655340226),(311,316950433269001833483577524256),(313,16175104157),(317,1139547610426065065),(327,13423403142),(328,563013731606028350),(334,76473524275722489475842260),(335,302207132038559157733069183718970328604697),(336,8966176092743833821318),(338,316941969865886777400950497302),(342,132503232036894),(343,576512433309696026),(348,15302295719),(350,1139534415682822352),(351,63145348290971402350547985950191345693),(352,601709589739482305212346777647),(353,138555176738985),(354,125356406628520),(355,76171514204273412018700455),(358,12323339323644752551950),(359,9150566931049000927325),(362,75264044999740253590274205),(364,104575551798932480008347677),(365,8892344068353730928655),(366,86871082655759),(377,34760011924706101771681818),(383,806214708352213018),(386,8412728724089973784721),(387,68917073748282960992862402),(389,1121530463741853863),(391,217903743633626957657296543758),(392,5801229708097317585004231766827030),(398,156546505898354161178027518096747805097990),(403,13087703215),(406,133055135768722),(409,170158963791684686690466828982687254134798),(411,73450951463264434129682626),(412,16979918934),(420,1482918),(421,3514715),(425,684626314707779617),(430,981870485908709403),(432,1094500068407804072),(439,708177870553942005196874301471),(450,86441553689108172293513230),(452,711654512695975969),(454,119858848399450),(459,119858043002970),(461,1360178900847943694),(463,1013431976445943961),(466,999919527893655691),(468,316941969976580760890507526170),(476,129666223386726824151810070),(477,104877672438231267207782414),(480,2028478672963555933725056765018140),(486,999919524470964363),(487,1876088),(488,4722789855322632962086),(492,68917073752772812697968785),(502,981870484633411611),(503,1089973376486072489),(504,102266662355002),(517,102266259095598),(519,98967321968656),(520,76171514204273412018749620),(523,238048227221546),(524,2028466291749516060052333485178886),(533,102814941585438),(534,10551947470165694996502),(537,76473487400253688435392686),(538,16242262243),(540,136355885244595),(541,1693423836756484184),(543,129660651740331165289259022),(551,1080966175754780699),(557,871548477895258300936769241117),(560,702645114417979425),(561,711652313672720417),(564,136905574195431),(565,133052987932786),(567,16308986022),(568,309521584070549423609587408922),(571,125356406595719),(573,8412589094907325833362),(574,1080992019110232232),(575,1384534),(576,1117024664621220008),(582,13355924648408021327914),(583,1458345),(586,9335137998015013798062),(592,8966203109391379841192),(594,9298276039463032750258),(595,98967322083358),(597,8043618117555973234715),(599,7158151948349799022735),(602,131957302051020),(604,138554573168844),(606,125356876390545),(612,10603716638),(617,6420169582762187407393),(618,98967322034200),(620,15503966383),(627,136127403826747570550662301185919206703114),(631,9298140900131283918875),(632,8412471994168711987334),(633,12080963670),(637,1135030266030686301),(639,10603839551),(643,136905507012789),(646,38689094629935189986885658),(649,16175194339),(654,8458366497383761163935109322858522),(655,1135028616763613340),(659,576512433309761562),(660,9298172445126194438300),(661,123709957021777),(662,128654941421674),(666,70730462473201304657821890),(670,16308936854),(675,11745435798),(676,138555109933185),(680,98967724818478),(683,237503102304318),(689,14351864145614343323654),(690,1458311),(691,72846193360510996046315714),(692,14942159955973048975366),(694,106662426919046),(695,123709958095049),(696,3481903),(697,1292567181070221326),(698,3547451),(699,125356876300438),(702,3547409),(706,3547421),(707,9187573052621572128936),(714,3187043),(715,999895335215251595),(716,1482902),(718,5111781294600513032167596247744543),(721,3547439),(726,68917073707745065244672168),(727,132506185064544),(728,136904701624501),(729,16175055023),(730,1090000315997306989),(731,15302639791),(732,131955691233424),(734,14942313105852063088706),(736,131951194357894),(737,125356406562984),(739,123155503849561),(740,136354475475033),(741,103367622207080622914215958),(742,104576695564619044209549341),(744,12765561280205473407007),(745,86441553801714655652192281),(747,8043618171440365486218),(749,1116972981198831736),(750,16443154598),(753,126455783997608),(755,133053390684326),(757,1080992019110232231),(758,120407194837134),(761,9187577552375861838018),(762,16980402344),(764,1711436585998639196),(765,12080971854),(768,12618090910408166268950),(772,2596373760651725951946609912168479),(774,130857656164570),(775,16107659432),(776,12765709898993713274909),(777,123709823869144),(778,86441110967250403264249873),(779,38689574245281106435366974),(780,123705729695886),(781,9297942706013082640430),(782,3416427),(784,3481963),(785,62871522033746114272919691),(786,37783396492988639521259576),(788,9298194943330168930460),(789,38688836240377730216181785),(791,3416435),(792,35063092006408789468790858),(793,16980582641),(794,123705729638542),(795,13208332681419566997542),(796,711616023278788623),(799,104576695600647841765384221),(803,1171591),(805,16175161566),(810,8227959494341302665245),(811,4612231017210527318078),(812,123709958037712),(813,1121530463741403303),(821,125355601158291),(836,16711581864),(846,8264843959342521901073),(858,67101249760372774210158678),(871,4929066279031579845472555744346138),(872,9003105614086855344295),(886,133053390684329),(887,131402311057547),(889,837749804301860922),(892,981870486445580315),(894,16241868969),(897,123157383282784),(899,15973752991),(901,2596457950851484390714305753579552),(903,133605831123122),(905,16175128798),(907,103668857163972541377855502),(908,138550546071676),(909,1026927379749421224),(910,15302295720),(943,230906032537662),(947,16107602088),(969,711654509138894875),(998,1008885483583037465),(1009,232756908816962648371078971406),(1010,3383655),(1012,10603716655),(1014,581899224122194933014083125404),(1015,227057741840446),(1020,3481959),(1021,136905574064281),(1024,1026940026280878283),(1025,3547423),(1027,235304079048766),(1030,11745337430),(1031,1458199),(1033,11275575382),(1035,91280762353413126405472270),(1037,123705729663118),(1038,8966158076141804273692),(1039,8412728728488691384474),(1040,1004388484850630684),(1041,122056462254233),(1042,80273610948694),(1044,3481935),(1045,16711950489),(1046,9150674997646566547539),(1048,1080983767805583387),(1049,86745150360733360006496288),(1050,38689094494803008554262542),(1052,3416379),(1055,9335079445721964413122),(1057,122060556427459),(1058,16980418780),(1059,76472860111866094232944834),(1060,3449175),(1062,1906764406486890646808698917437462),(1063,3383639),(1064,87421443276936),(1065,2810191),(1066,626466576841461225469628711106),(1067,316941969902793790644325449754),(1068,3416445),(1069,3514655),(1070,8707921672963121168558),(1071,15504015535),(1072,9335065932174168965274),(1073,138550545711150),(1074,12080971862),(1075,14315123807345938333762),(1076,999886538786676883),(1079,716150965162065966),(1084,16309305525),(1085,138554572284001),(1086,3416411),(1087,1080992565912002603),(1088,1134993976173994014),(1090,2744607),(1091,16107503773),(1092,1117015863494451230),(1094,16107413649),(1095,846851935645522176176856154126),(1097,131953073504400),(1098,102266259619903),(1100,80273610948686),(1103,16309330130),(1104,28411490926041094410125326),(1107,38689094494794762149871630),(1108,136355549806721),(1109,2040037),(1112,1013430876934611089),(1115,2028448957264014187361744988487686),(1119,13651153631026661179442),(1129,3449191),(1132,9187505493132019597506),(1133,8412728729038447247554),(1135,16711876777),(1140,123705729663111),(1141,133603213492374),(1143,1117016417545855128),(1145,123705729695894),(1147,122060488827027),(1149,8818570611658029957323),(1154,86441406115155582617075737),(1157,2842911),(1158,1013431976714674321),(1160,38689205319407381657403424),(1161,76473561164708137047490754),(1169,13097485548602093813766),(1171,8412728726838417309849),(1173,708130114515660456140170567702),(1174,86441664356061815668711446),(1175,15772475614),(1176,5756068777307792465944),(1185,136905506963637),(1190,134156727763125),(1192,136905506832565),(1197,38689094494794762149904406),(1202,126455515504774),(1205,1728659),(1208,233105055793214),(1211,136905506881717)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1313552 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4418f80ed05b1 0x1b2c076c7a9059e 0x16c3f040e381c6 0x130422c842501c6) (w 0x3cc3eb811702b6 0x3040498157051e 0x14a411084810186 0x3ac09f82470422)) (q (w 0x24408f81e70102 0x1702049c0a500a2 0x204049806911ee 0x3cc479405180a2) (w 0x44c2e583910182 0xc7c2fc8649109e 0x9441c688650766 0x3dc235871909aa))) (q (q (w 0xf2034c241047e 0x29c40d80230122 0x2060f480d5029a 0x2040f4802700d1) (w 0x191c0298086804f 0x172c060881b11e6 0xfc40028807040a 0x1354128838d10ca)) (q (w 0x1a604081e9039e 0x1bfc3bb832309cd 0xd5c020829705ae 0x1504300825906aa) (w 0x21240c385250876 0x9d4197863d0c92 0x141c387ef0ebe 0x3141d38141083a)))) (q (q (q (w 0x17c27b80c101b2 0x106060852900b6 0x16e36580ed0fc1 0x10602d80410b31) (w 0x1e2a048c0db11d1 0x1e6c3cc873f01ca 0x20403482470082 0x29402880270122)) (q (w 0xcc0c185448083 0x6ec2bf86490566 0x8cc15787ef016a 0xecc0b481350f0a) (w 0x166436480c101fe 0xda40028209048e 0x1d3c3ef846b0f4e 0x1a943cb87dd0cfa))) (q (q (w 0x2040f480410e22 0x7b40528051004e 0x13c043403380a2 0x10742b78387068a) (w 0x61a020c5ed0796 0x30c1968271074a 0xcec1ce404f8cb2 0xf140ab841d00ae)) (q (w 0x1cec37980e7023a 0x55c02b839c80d3 0xcec13a8187023a 0x1db202bc41d070e) (w 0x39c3b987710cae 0x1402b83a7078a 0x634027830900d2 0x2440f68041049e))))) (q (q (q (q (w 0xcc47b8081039e 0x9e0528051004e 0x1a6406383b9100d 0x1fa43c686dd0b92) (w 0x1ba40b180768067 0x1eaa020c67f0d4e 0x172a027c6eb06de 0x58c34b4051818e)) (q (w 0x1b22034c6db0ce2 0x1a943cb86e70ba6 0x21e0b1866080ef 0x195c1d986ab0d06) (w 0x104039806900ee 0x1fa4403885b009e 0x21942e980f680d3 0x79c253838d09aa))) (q (q (w 0x216c120823f00d2 0x24e01387e9100e 0x1ecc3db84fb0cad 0xa1422e40a58f6a) (w 0x1e0c01b82f70f96 0x7540dc80cb086a 0x25c4414857105ba 0x200417d87e906b6)) (q (w 0x57c1c2403786ea 0x1eac36680b580da 0x3163f486eb0d02 0xdc3c583b30d71) (w 0xe9c2a0841f0946 0x1fbc324865709ee 0x1fa4403885b018a 0x1e9c05a86c8806f)))) (q (q (q (w 0x2d63f486e70cfa 0x1b2c3d4863f0dd1 0x31405a80370f32 0x62c1cf81b5035a) (w 0x216c088887d03de 0x9040e780a5100e 0x5401387e90126 0x1c6431f8864806f)) (q (w 0x594215838d08d6 0x44443e803703ce 0xde013823f0fd2 0x9c01b808900d1) (w 0x1ab407486b680d3 0xe5404e8021052e 0x18040d383b30a4e 0xcbc3d28793063e))) (q (q (w 0xe9c0a0841d070e 0x195c27b843b0a4a 0x18f4294804f00be 0x21f43af88490fde) (w 0x86403885b0222 0x2a41cb805109a9 0x1d7c4248021048e 0x13e12382508043)) (q (w 0x1fa408b802100b6 0x1e9c09b80768043 0x216c03481e70042 0xcc01b87e9100e) (w 0x12a010c015004e 0x14601b8033839e 0xecc20e890d0419 0xb6202fc657074e)))))) (q (q (q (q (q (w 0x1d4c3668131074e 0x17e18f805f0ee6 0x1d7432b83a70261 0x93c0c6805f0f56) (w 0x1fa4088887d110e 0x1dc41ec805a80bf 0x79c08b805f0f8e 0xdc01087b100a2)) (q (w 0x863eb8015004e 0x1b3201bc9310d09 0x1b1a028c6eb02ba 0x2f202fc6e502ba) (w 0x14432b83a70ade 0x1041208073006e 0x10603f80270fd2 0x57432b8369053d))) (q (q (w 0x1354253871910ca 0x79c120823f01ee 0x1de11f825080d3 0x1fa402081e700d2) (w 0x452020c021004e 0x1cc0a783cb0632 0x1fa433e816300da 0x1b9c3ee87970d4a)) (q (w 0x79c11f846a80d3 0x84013804100d2 0x195c3b8404180fe 0x8ec1d383070ee6) (w 0x62c1cf837b06ea 0x1ce11f876700d3 0xdec1ba83070475 0x1f0c3b6846b073e)))) (q (q (q (w 0x1fc020823f00e6 0x10601080270fd2 0xca039c2470e05 0x5741e040338082) (w 0xa1c06382590622 0x1e0c351807d05ee 0x1b943ca82d7087a 0xe1c1978767048e)) (q (w 0x107c20e856f05f6 0x13dc32b8541074e 0x1d7c42487ef0c92 0x201c42d89711052) (w 0x14449640898fd2 0x1c6406382470d9a 0x1bac3cd86a90ea6 0x1fa4403885b0112))) (q (q (w 0x1fc010838b002a 0xcc0f380270082 0x2260ae892c80a3 0x31c044804f0d95) (w 0x1e6435387510dd2 0x216c01981e700a2 0x9c3f48041100e 0x1a40f740518fae)) (q (w 0x994009839c80d3 0x63412381311002 0x107c20e837500ca 0x4e32485f9074e) (w 0xf1c18289270841 0x1dcc049c131078a 0x1fc03480130f92 0x1043f78021039e))))) (q (q (q (q (w 0x4e02880270fd2 0x1f1c3b8809300d1 0x540e780130f6a 0x14401080270fd2) (w 0x1db404980328027 0x14400987c30f66 0x1af2009c021002a 0x201c42d808900e6)) (q (w 0x16bc34c8743018e 0x860f4878d0dba 0x13540ae81ed0089 0x8fc07b82ad04a2) (w 0x9c00981e90482 0x1aac0b480448067 0x9c34286630152 0x21a020c01303d2))) (q (q (w 0x9c022803702ba 0x7e402e852c808b 0x107c26684d105b6 0x71c1f881cf0796) (w 0xe5c2e5846a80a3 0x91c26a80c700a2 0x9c02080451026 0x10600981ed03d2)) (q (w 0x19fc063816303fd 0x1043cc86a70dd2 0x212400a802103da 0xcc4b885710ebe) (w 0x8601387e90026 0x216c019c15f1259 0x26440386bd0182 0x19cc3818743048e)))) (q (q (q (w 0x7b40f486dd0b5e 0x17ec166804c8083 0xe3417d82db06ea 0xecc414841f083a) (w 0x94432b8971074e 0x8fc07b846b0e32 0x159a022c7e90482 0x195c1d3841d06ea)) (q (w 0x1b7c36a86eb0dce 0x223c1458100809b 0x1d6c3ab85a90296 0xb6c12b86f50e76) (w 0x107c2b3822b05f6 0x189429283a70356 0x1763f484f70cae 0x1dcc06283070acd))) (q (q (w 0x19f401986c880d3 0xdd4034805d0e9e 0x35c01e80f106b6 0x82410b80990182) (w 0x7b406f824f031a 0x21243f7863d029a 0x216c4b888290ebe 0x1340f48045100e)) (q (w 0x4c01080150082 0x14b2019c0270fd2 0x6e415884cd0936 0xabc1ca841f090e) (w 0x4241d384a30352 0xe3432b8541063e 0xfc438c819f038e 0x91c409805108d6))))))) (q (q (q (q (q (q (w 0x1fbc324804d0066 0x25c42b8811110fa 0x8400a8041008a 0x9c3f4801303d2) (w 0x3040af88a68067 0x91c04c806d0d96 0xcc37482510cfe 0x9c3f4802103da)) (q (w 0x1c6a009c01303d2 0x8fc161818f01a2 0x1e2010c8ab0a36 0x13c2013c189036a) (w 0x93c2f380070022 0x8442d885e2800f 0x9c4558021000e 0x14ba003c013039e))) (q (q (w 0x4e10882190462 0x932019c2fb03f5 0x1bb201ec80710b6 0x1d9c00382490486) (w 0x2182020c0070492 0x3cc07f838d0792 0x3dc29681c1055e 0x90c125843307e2)) (q (w 0x1040f48703031e 0x1c1248015039e 0x1060578118800f 0x7c4022c06b0e99) (w 0x1c02081ad043e 0x1b442ad404d839e 0x8641a485e300a3 0x1a61f8805d83fa)))) (q (q (q (w 0x1ae0e780070082 0x7f410c80510691 0xb0420b81c10a5a 0x13403580050aae) (w 0x13600381cf0082 0x7ea028c2590eb1 0x212441483570a56 0x1c4144875f12e2)) (q (w 0x1e5433d87cb0f06 0x88c060874d000a 0x540f381ad00c2 0x13449781cf0082) (w 0x4f41ac4061800e 0x1f441a83191092 0x227c14485270ebe 0x17ec3f486df0f72))) (q (q (w 0x87408683f1058a 0x178c05d81f103fa 0x134497806103de 0x13600381cf0082) (w 0x1340f484a100d1 0x14b2030c1cf000e 0x155c20b81c100ba 0x192c0028007039e)) (q (w 0x136030804d03d2 0x87c0f882430089 0xe32022c04d035a 0x3fc22380b7103e) (w 0x7c415784ed01e6 0x14b407b81050382 0x17d41f88703031e 0x5402282430496))))) (q (q (q (q (w 0x116003804d0492 0x17636180ff0f41 0xd6c0e880330841 0x174144835708a2) (w 0x20a420b86f906ba 0x155c293884911a6 0x1094002875f12e2 0x15bc1e480b70072)) (q (w 0xce3a680bd04f2 0x1be41ae80b300b9 0x143af85271092 0xc4c274807480bb) (w 0x2420f884310aa 0xdec02e83c904c6 0xcc1cf824506b6 0x7c410180c10f62))) (q (q (w 0x6b43a6821f0446 0x540c581e70496 0x1c022892f0486 0x1544224009809a) (w 0x127a019c4470502 0x13b42a580b711f6 0xcc2e182c50e1e 0x11400485f50e06)) (q (w 0x924003855b002a 0xf242b34009809a 0xb14008870f02a2 0x144c381818f0066) (w 0x156c124800903d2 0x1e0038015009a 0x1d0a004c0fb0e2d 0x1b92008c73f06c6)))) (q (q (q (w 0x1e54351844f120a 0x1d34002880710b6 0x1b9403d86c6808b 0x183c022404d8d46) (w 0x102c11f8550808b 0x1762d9840a80ab 0x1cc4030c1e10c1d 0x11840584069800e)) (q (w 0x78c3ec816f0f62 0x1d0c42d892a80d7 0x2c440386dd0d7a 0x1a7436e406d82de) (w 0x1f6403683890ce6 0x93c04c80c101aa 0x221a035c1e300d6 0x1cc4034806b03c2))) (q (q (w 0x7843b3406b800e 0x15bc47b805680db 0x17e415f83a70f4a 0x1f5c3ed86c70e9a) (w 0x444324883910fa 0x2440b7824f0fde 0xda02bc06900d6 0x78c02b804500be)) (q (w 0x1a4003840b03c2 0x176c25783cc806f 0x16c02288f70122 0x1b2c353867f02d2) (w 0xdc3ee87990ee2 0x78c0f0806b049e 0x221c00380690816 0x1c034840b03c2)))))) (q (q (q (q (q (w 0x113c0af895a806f 0x14363867b0dca 0x26406080d50e9a 0x78444381e3049e) (w 0xdc00380690816 0x7a40f28054806f 0xde0038037008b 0x10401a823f0949)) (q (w 0x1d3201ac55b0402 0x1e6a020c795009a 0x13a026c7b706c6 0x6342db404f83c2) (w 0xd420581e10ece 0x178a01ac037000e 0x156c10084bf0136 0xd4003805d0c96))) (q (q (w 0xd601a8713006e 0x1ed201bc05f0d45 0x6241f740578b3a 0x176121803480b7) (w 0x1e02e80070815 0x172a02ec48f0bc5 0x443a840098012 0xd4124806c8023)) (q (w 0x16cc0034069800e 0x31c351400780d2 0x1ae191831c80d3 0x1ce13b84b11225) (w 0x48a03ac12902a5 0x6e42da4079834a 0x1fe30d873280f7 0x21e3e0876b0505)))) (q (q (q (w 0x1eaa044c55d0fb5 0x157400340918242 0x2662ae87d88127 0x242c03c81090721) (w 0x1524003409b885a 0x1a643e686dc813b 0x3fc0ce40a588c6 0x1a054c2b500f2)) (q (w 0xbfc367400780f2 0x2a2057c079000a 0x1e404e40b18382 0xc044198614813b) (w 0x3fc05740b380f2 0x22604487e0815f 0x24e03c80930f0d 0x94200fc01f0c0d))) (q (q (w 0x68a05bc7030ac2 0xeec30840bb8f26 0x22604c80888197 0x35e35b86110dad) (w 0x1f4437288310665 0x157c3c440df80f2 0x21ec3d840e38ef2 0x39e03c850c81cb)) (q (w 0x1ba2074c1e70249 0x1e40a2405780ae 0x3b603c814881d7 0x51a078c0790819) (w 0x1e40a5410180f2 0x45603c8392821b 0xd5a08bc0790721 0x1e41ac411980f2))))) (q (q (q (q (w 0x47e03c8354823b 0xbd2090c0790729 0x1e417b412380f2 0x4a603c82f8824b) (w 0x2442098c0791141 0x1e42ab413580f2 0x44603c8110826f 0x25c209ec079100d)) (q (w 0x1e44ad413f80f2 0x51603c82be8283 0xb62000c0790001 0x1e411a414780f2) (w 0x52e03c87e28293 0x195a0a6c0790815 0x1e4293414f80f2 0x55e03c86ce82a7))) (q (q (w 0x1472082c0790209 0x1e41e8415b80f2 0x5ae03c83a882cb 0x3d20bac079055d) (w 0x1e400a40f580f2 0x7603c801c802b 0x10201ec0790079 0x1e422d404180f2)) (q (w 0x11603c804482f7 0x49a02ac07900a9 0x1e4028412780f2 0xd603c803480a3) (w 0x9ba0bec0790e15 0x1e4004417f80f2 0x1e603c884c8013 0x4f20c1c5470aed)))) (q (q (q (w 0xd2c09e4185887e 0x21f408a41878b9a 0x154c06380788317 0x63e07f823280f3) (w 0x3420cec2050231 0x6c40b940d183fa 0x1ddc18f80d682e7 0x19ba06bc7750f12)) (q (w 0xc7c065419f8c72 0x1e9436386e50f2a 0x1bc07640cb8aa6 0x4c60c881308347) (w 0x52e15a81c10295 0x820d2c5dd0a61 0x14c04641a78486 0x6a61ff88f31036))) (q (q (w 0x402092c8850249 0xaac01f41ab81f2 0xd64158034807f 0x482073c31f01cd) (w 0x11d401741b1863e 0xad431884270f96 0x12d43e8843504ee 0xc7c3c1876b0946)) (q (w 0x1f5a017c7950fae 0x180418c842509d6 0x187442481210912 0x16242c582b510fa) (w 0x12c406385d30fa2 0xd6c1be88d90d46 0xffc37285530a62 0x1dac3e083fd0f4a)))))))) (q (q (q (q (q (q (q (w 0x6ee25187950f06 0xbe258802f0ecd 0x21c46c81390ecd 0x14442878503005e) (w 0x1e942ac81bb09ea 0xbe3b587c107fa 0x1a8c33d803b01dd 0x3ac2e986150182)) (q (w 0x20fc45880868077 0x154c30a803b0cf6 0x1f4201dc76b0f82 0xac415a8425092e) (w 0x21f4317812109ba 0xec1be86a281df 0xc7c07785890ba6 0x13d428785030fae))) (q (q (w 0x4940d1403b8aa6 0x107a077c55300de 0x2fc0914125860a 0xa1c4248829023e) (w 0x3bc2c5858d0516 0x4e6037855301da 0x1852077c0c701dd 0x3ba091c123110a)) (q (w 0x7040ba40ef8512 0xcdc1eb829c8377 0x2ba0e4c42f07fa 0x9242fd40af8766) (w 0xff41b980fc8397 0x484103810281fb 0xa1c43e83b1075e 0x182408886170516)))) (q (q (q (w 0x78438e4103856a 0x74610c894c839b 0x7561ff803102dd 0x8fc43141eb8486) (w 0x7541ff87e903d6 0x11bc238873283d7 0x14dc01081ad0e6a 0x3ec12086b100aa)) (q (w 0x1c9439182410d62 0x75426487e907fa 0x183c0f083ff03d6 0x7561ff803103aa) (w 0x1fb407b81870a59 0xff4120838d094e 0x4720c3c1d507fe 0x304090810d05e2))) (q (q (w 0x84435982210212 0xc7c3088247047e 0x8fc39f41eb83aa 0x7ac12386b9028a) (w 0x21f442c885b040a 0x754088813d1072 0x1ec2a241eb8ece 0xac411f874f035e)) (q (w 0xecc2e681150fa6 0x216412386c901f6 0x7ac088883910fa 0x21e203dc1d50ece) (w 0xa2408186c3103a 0x184408e86ad0d7e 0x814028811110fa 0x742028c1d5027a))))) (q (q (q (q (w 0x372028c0510632 0xffc415895112d6 0x3760fe82210aca 0x7f407d83b302ad) (w 0x1e642ae82470d72 0xe2c09d840301ba 0x40c19c879a8207 0x62419c41038312)) (q (w 0x89432d8000823b 0x20ac34a815d0026 0x64410c814f0f32 0x1ae4110821f0182) (w 0x84409d8403048e 0x1e5c08e879b0766 0xe2c12386b90206 0x219412086fc8207))) (q (q (w 0x7a40448140823b 0x19bc0af8865004e 0x88c2f380c101d2 0x1ae407d879109e6) (w 0xe2c09d8103023a 0x57c0a140e98a6e 0xb601685328207 0x47636c819f0201)) (q (w 0x1e520a1c1e30001 0x33c35a414f83da 0x203405c81670db2 0xd4c337816d0d72) (w 0x21a2067c14f0f1a 0x14c411410b8216 0x2e408580cf104a 0x1ae40b386d9101a)))) (q (q (q (w 0x1e341a9866f02da 0x4cc42840cf829e 0x34c0aa81590046 0x1b6440680b9019e) (w 0x5b41a981670d72 0x8e0a7866f0f1a 0x20441580890069 0x57c0b486d90d2a)) (q (w 0x11fc40983390d72 0xd6011814f0cde 0x57c35c82730f29 0x1e4401a83ff0db2) (w 0x8e011814f0cde 0x22201ac8810dd1 0xcec29a40cf8496 0x22da069c28311b6))) (q (q (w 0x174404f83310092 0x6c1a5816b028e 0x50409e885b0202 0x52409a829901f2) (w 0x12603781228037 0xa2404fc19d0279 0x17bc42481188217 0x236c3d281150f2a)) (q (w 0xd6c1d387c10ed6 0x17840c587a48247 0x1e5404481190792 0xbbc176812306f2) (w 0x3cc1d3835b0f06 0x186420f84210182 0x19c17d83ff1036 0x19ec0f187308267)))))) (q (q (q (q (q (w 0x1b943c1806f00fa 0x64c22841338266 0x1f2c39881770283 0x219c26084c30b2a) (w 0xb2c18d80bf0fa2 0x21f409481170426 0x17942f088290ff2 0x1c343b4811905e6)) (q (w 0x70c24641478f7e 0x5262ca856304be 0x122c12f81c31245 0x52443382d30912) (w 0x47c300831b0642 0x1f4439886211092 0x130426285f10bde 0xa2417587cb022a))) (q (q (w 0xf243d281470516 0xa4c1bc87950112 0x4cc3df870d0ed2 0x219a0a3c35b074e) (w 0x180418d83210292 0x1cc43108849023e 0x13142f885ef0fa2 0xbac3e581150982)) (q (w 0x1da414582950512 0x96a0a4c7bf0e1a 0x2fc2b4829b0c16 0x53e19082b5056e) (w 0x17042288059008d 0x1cc40a780170326 0x130426181170f96 0x17843e887f910fa)))) (q (q (q (w 0x46417982b50bca 0xb8c3ca81490246 0x28414187a50592 0x304079814711b6) (w 0x18d440d86190f06 0x1dac3df870d0ed2 0x5e1ad83a70f82 0x1dac1ef82d50111)) (q (w 0x51a023c41f0f82 0x1a8a02cc37b00d2 0x2241be803700f2 0x1f043b58059107e) (w 0x2220abc6e506b6 0x1dac1e488db06f2 0x1a40a441598f82 0xa0c04482c906fa))) (q (q (w 0x1dac02c8157107e 0x1e941ad83a70f82 0x1e0c37281591062 0x5e3ca801700d3) (w 0x1663ca80590f05 0x90c11082030255 0x1e9414482f30fae 0x15640aa86ef0f06)) (q (w 0x4ac04687ca8257 0x1e0c0a380c10dde 0xd6c1d380590dca 0x20fc023879502b2) (w 0x10843e0876b083e 0x1d3202cc2fb0ab2 0x1b1c02c80ff0486 0x10840ac87a5008e))))) (q (q (q (q (w 0x16617d8559083e 0x502095c0210111 0x1cc424f814f084a 0x130426181b90f96) (w 0x21f43e881af022e 0x178415a85750ff2 0x46409185e90bca 0x3fc3c1814905e6)) (q (w 0x554060812b0e9a 0xe9c3df870d0ed2 0x1e543d286c706b6 0xb243e0851f0142) (w 0x56432c83e505c6 0x108402c841f008e 0x175a02cc2fb0ab2 0x108420f8159008e))) (q (q (w 0x131a029c0530ab2 0x1f5a050c76b0352 0x1f2c14482f311d6 0xa43c180a10982) (w 0x2ac02981b7010a 0xe9c372805901e6 0x5c3ca87a506b6 0x107c02381590cb2)) (q (w 0x5e17d85590842 0x1e5400b813b00d1 0x107c2108659008e 0x5e3d882fb0ab2) (w 0xf243d288310229 0x6f40ca4029874e 0x1f44313848d0912 0xb4421784190b7a)))) (q (q (q (w 0x2418d81150fae 0x1d43d28831084a 0x47c014841f07fa 0x1f2c43e861d1092) (w 0xa2417585890b16 0x3b4142828b052a 0x1da4363805f061e 0x4ec2a987bf0e1a)) (q (w 0x22417d81330f06 0x1f641b480c70132 0x162443e80288013 0xc3c076842305d6) (w 0x31c1b4805f0012 0x4cc3c1813b0aa6 0xbec044824b0fb2 0x57c032867a8013))) (q (q (w 0x11343e540538202 0x4640e481770a46 0x219c06687d70b2a 0x1f4405f831b063e) (w 0x84c08b82eb0596 0x21f442488d30052 0x92402985890b16 0x20c4149837b0842)) (q (w 0xe9c1e4883f0f4a 0x1dac3df870d0ed2 0x1f6409985530f82 0xbec044824b0d8e) (w 0x1394217805c8053 0x21fc031809500e6 0x57c07a82430372 0x79c0f0867b0e62))))))) (q (q (q (q (q (q (w 0x249c1bd88310ece 0x108c1fe824906ea 0x243518029083e 0x1dac044824b0d8e) (w 0x4cc3c185530f82 0x1534211400985f6 0x1d9a014c7fb06fa 0x104c124805391be)) (q (w 0xdc017803b0a9e 0xff43d288310052 0x4ec3e0876b04da 0x25dc3b340298d8e) (w 0xbac03c835b11be 0x16243eb887d022a 0x1a8c01b85d30196 0xecc418813b0aa6))) (q (q (w 0x14a017c6c70f4a 0xbc3fd837d0432 0x2401487db07fa 0xbe17d81330f06) (w 0x1f5c14483370f95 0xb8c06580df061e 0x23643d286a3006e 0x10840ac835b06fa)) (q (w 0xa43ed802f083e 0x154c3e0876b0d8e 0xbec09987830276 0x10bc07e40298012) (w 0x14ec24487d10332 0x41c2ca811504be 0x47c18d841910ce 0x21f430e88490f96)))) (q (q (q (w 0xa5414482eb0fae 0x83c2c4858b0516 0x1c343b480ed061e 0x1e0c09985530f7e) (w 0xd6c06383fd0f4a 0x1dac46c82c906f2 0x237c443402f8f82 0x19ec3ed8163005e)) (q (w 0x1f043b582d5111a 0x2401482fb0496 0x91c1be8052805f 0x24014802f0d46) (w 0x11c010824e8013 0xffc3e0876b04da 0x5e431181ee8043 0x87c110802b0cb6))) (q (q (w 0x62410c82110cd6 0x23641bc82e50042 0x107c3e0876b06fa 0x1b92010c3ff0842) (w 0x5c3ca80090e0e 0xd2c0d840098f62 0x75c2d18136802f 0x4243a640298322)) (q (w 0xaa423e402f8f4a 0x11e25e80a48077 0x14e36e82550ef1 0x1e3202cc4d30e4d) (w 0x1763d9879d01ce 0xc639880310001 0x1e343ce84fb04a5 0x1e3202fc7b70802))))) (q (q (q (q (w 0x14e36e8053018e 0x90c2a4801d0b5d 0x1cd403f808280c7 0x1c9c34580590d62) (w 0x2e403180010e6e 0x79412082430402 0x17c023805280b3 0x1ed43d987ad0d32)) (q (w 0x18405c8731003a 0x8040f8824100b2 0x760d382430a92 0x7410f823f0571) (w 0x11e0f287c0803b 0x1f1c2b080150e56 0x760d3801d0f5a 0x11c38e405382de))) (q (q (w 0x1660f08249008f 0x2cc02fc1e30cfd 0x141de80f902c2 0x1ea43c384010dd2) (w 0x18402786ca80c3 0xcd426d81f680c3 0xeac021817f0146 0x18e407809a8087)) (q (w 0x93c0e8882d0f31 0x15c0f880630632 0x1d443f083ab0dd2 0x16641274057803a) (w 0x7402b85c901aa 0x5ec021801e80af 0x3fc3f0854900ae 0x7e00e87510d96)))) (q (q (q (w 0x1b2c00f816d00bd 0x1d443f08061009e 0x7e02c8549003a 0x84411080d50711) (w 0x1182021c24f03c6 0x602021c04303c6 0xa4422382810072 0x91c0e3838b0e3a)) (q (w 0x1c641f8800503c2 0x5340f08043048e 0x4d41b188648073 0xfc438c80050756) (w 0x15e0f08247009f 0x13a02fc039029a 0x6c35c404f83c2 0x1bec00286d90f1e))) (q (q (w 0x3542cc401b8eb2 0x7f40ec86c880c3 0x56c373406383e2 0x18c11080c101d6) (w 0x17fc18f88030aea 0xd8c07888570c0e 0x6e3c980050036 0xc7c060853d0fbd)) (q (w 0x1b343cd8857054a 0x1e4c00d804d0dd6 0x7c2a4824700c2 0x4d200dc00500b2) (w 0x7c2a485c7000a 0xe4027801b00b2 0x53402c8549003e 0x17c27d401b803a)))))) (q (q (q (q (q (w 0x152400f838b0036 0x6e00e814d00b2 0x7c01c854900ad 0x13600e814d00b2) (w 0x7443a7831f0e7d 0x13435986110632 0x3c42fe8113009e 0x152400d87530756)) (q (w 0x53402c801f0072 0xeac0be404d803a 0x64431b874880af 0x54410f81a1084a) (w 0x1cf402b874f03fa 0x134369866b0e7e 0x78407885fd0fca 0xe4027818d0716))) (q (q (w 0x1d4c1d58549003e 0x740a680590036 0x4600e801b0022 0x6e0e780450f61) (w 0x1e0a00fc1e502dd 0x216c372867b0346 0x74454801f027a 0x1eaa00fc1e303ca)) (q (w 0x18441085c9024e 0x7c029813b0802 0x166418580c10022 0x3941a4821910be) (w 0x92412380450086 0x6c0e7801d031a 0x440f080468023 0x217408287ae8023)))) (q (q (q (w 0xe0c3a182770972 0x141400a81f109ca 0x9c072821f0a5e 0x237c0f481ad036a) (w 0x4405c801d029a 0x6e28d83cf0e3a 0x660d680190bcd 0x1c7400d863304f6)) (q (w 0x6e28d83cf003a 0x1407f80af00b9 0x1d0c3db879d0d7a 0x5342a484fb002a) (w 0x5200fc01d0022 0x1c0a01cc6dd1112 0x543d8404383d2 0x53400d88a9008f))) (q (q (w 0x10c026c01d0022 0x15843e382668087 0x740a68043002a 0x6e026801b0022) (w 0x1ebc3bc80b10d79 0x10e27d87430f3a 0x1f540e980a90d99 0x157c07187530f56)) (q (w 0x91c27d8043002a 0x74008814d0036 0x6a021c01b0492 0x6242c3404d8492) (w 0x13c2348172809f 0x91c00f82190312 0x6c0088043009a 0x13e0f680a48087))))) (q (q (q (q (w 0x30400a82250ef1 0x8840c885490072 0x92410883490026 0x1004027801d029a) (w 0x4405c801b0086 0x6c12480e48087 0x69c39e404f8086 0x14e2a98007000a)) (q (w 0x5402983ff0ef1 0x14e26487210aa6 0x1439e877d0306 0x77c2ac859680af) (w 0x1439e81c50236 0x36c06c889910de 0x132402981cf00ae 0x16410d823c80b3))) (q (q (w 0x36444c811b038a 0x14c39e805701b6 0x17ea029c0050992 0x4ec27f4057847e) (w 0x344064405380a6 0x16610f851b03ce 0x1d9a02ec1ad03dd 0x17e04481e70492)) (q (w 0x141c10f82a90bd5 0x1c62030c1fd12ee 0x1a612880658aba 0x18cc0f48249016d) (w 0x1e0c0f481ca80e7 0x1e62ae878680eb 0x24c0f480130bf5 0x1d63c180750f12)))) (q (q (q (w 0x18c06e807902b5 0x1e2406b83b30f0a 0x162441c887d0492 0x91c35b815f0356) (w 0x433685fb05ba 0x4240f281ed03d2 0xff436b873d0eee 0x1d4029804307fe)) (q (w 0x19403b40438f06 0x15c0214053847e 0xaf2021c78303d2 0x1104019405787fa) (w 0x1660d380588067 0x52a01bc0370081 0xffc0924041800a 0x1960b180ee80c7))) (q (q (w 0x1aa011c0230239 0xb422e406b84ba 0xb623a819b0446 0x8a03ac3ff0101) (w 0x1401e40238fd2 0x1c0398548807b 0x1a027c04f1152 0x18aa026c04f009a)) (q (w 0x1e343a180f902ba 0x5401c86bd0d32 0x225401882470172 0x100400e801b0022) (w 0x560268549013a 0x27400d8247003d 0x18a200ac015009a 0x2240f4801503e6))))))))) (q (q (q (q (q (q (q (w 0xa0c1e5801b800e 0x1dcc1e383c50f92 0xff400383c90aba 0x7a438c401d802a) (w 0x2242ae801d047e 0x541fe80070792 0x740f48076803b 0xff400383c90112)) (q (w 0x1dc4141801b002a 0xf2c1e2801d0f8e 0x541fe83c9078e 0x1c1e480890b66) (w 0x224325801507fa 0x541fe80070792 0x107432580d28037 0x2242b3827d0ade))) (q (q (w 0x1dc43e3801b000e 0x22200ec01507fa 0x541fe80070e26 0xbec03286a8803f) (w 0x159c20f879b06ea 0x1a02018c7730f92 0x10c20f8031061a 0x7c309855d0f9e)) (q (w 0x1c00d8089003a 0x184a00fc01507fa 0x1dcc03a88ef01a6 0x15bc00e855d0f92) (w 0xff400380890036 0x7c375864b002a 0x1c00e855d0112 0x113a00ec01507fa)))) (q (q (q (w 0x43c29a401f8276 0x21142b383030676 0xc602b83fd1086 0x153c02e8439043d) (w 0x1d9c170884703c2 0xc402f83130b72 0x15c20e82490ade 0xff400e8843000e)) (q (w 0x1eaa00dc01b002a 0x19fa00ec7a90aba 0x4e2018c6810aba 0x1efc3868369018e) (w 0x4c201cc67b0d46 0x136110821f0182 0x103a027c1ed00bd 0x11403880310492))) (q (q (w 0xc60f4804f0086 0x1c4124806d0001 0x13c018867b0112 0x129a018c0430aa6) (w 0x1ea027c40f00de 0x19c4337868100a2 0x88406086e500de 0x13c12382490422)) (q (w 0xb7400081e10036 0x1c0ea804307fe 0xb7402280150062 0x54018800707fe) (w 0x1b92028c1e3009f 0x754028800100fa 0xc400383ff0086 0xc602781ed002a))))) (q (q (q (q (w 0x13e3a8855d0ea5 0x3fc048855d0d95 0xa41a4401d803a 0x61c38c4029849e) (w 0x1c0ea8029047e 0x1140f48031002a 0x15cc08640298086 0xd2411080c10322)) (q (w 0x1d401a80518062 0x8442a98045002a 0x14c027801d00d2 0x15e00d802903d2) (w 0x8442a980510089 0x14c027801d00d2 0x7600d802903d2 0x14a406184cd0ab5))) (q (q (w 0x15c00e803507fe 0x7600d80150052 0x12541f8818f0a59 0x3dc0e381cf0486) (w 0x6c00e8249071a 0x7602281e90062 0x704125806902e9 0x7a400e8247008a)) (q (w 0x22c306800c8053 0x12540348007001b 0x1140e7801b0976 0x7a400e8247038e) (w 0x1c1258068806b 0xa408484a707fe 0xe341f880350a5a 0x6c00a801d048e)))) (q (q (q (w 0x7600e824103d2 0x195407340298ece 0x8c08686db0d56 0x1ba418f88be8047) (w 0x22fc36540358db6 0x1aea022c31f01f6 0x3b4022867102be 0x3a436c4035806a)) (q (w 0x2d401180350f16 0x4f4317885b018a 0x40f880c10222 0xffc0ea821f0446) (w 0x9042378089000e 0x79c0f0805d0486 0x54021823f0052 0x8e00e80310036))) (q (q (w 0xd6011801d0095 0x1d3404c802f02a5 0x7402e821f03e2 0x1b940e7801b0046) (w 0xbe00a83ff003a 0x784022c01d110d 0x1b4c05786aa8097 0x19a2027c0990db6)) (q (w 0x1e941c280af02be 0x13c363813d10b6 0x7404c83ff0062 0x4025801b0046) (w 0x13e00a81d5005e 0x146372815f0309 0x14433481450cf9 0x21f442c87a50d8e)))))) (q (q (q (q (q (w 0x12c02781111072 0xc400d802f0002 0x540ea83ff0046 0x78c017c01d0132) (w 0xbc0f380448097 0xc41cd8348805f 0x93c022c01503aa 0x754027c13f0ae2)) (q (w 0x14dc00e8099002a 0xbc011804b029a 0x74044804e805f 0x12e00a81d50046) (w 0xd2006c5590019 0x34296403583ce 0xd400d804b0492 0x6440b2404b839e))) (q (q (w 0x9241a4808903a6 0x12c2418029009f 0x754011801d006a 0xd60e7802f002a) (w 0x540ea801d009d 0x7e2025c023005e 0x1d4c3ea813f0ae2 0xd44090404f8112)) (q (w 0x1cfc35980fb021a 0x4a440b82b503f2 0x6ea028c1cf056a 0x14436d874107da) (w 0xffc01180310036 0x20a42b8811110fa 0x10c09e885b027e 0x1c72028c01503aa)))) (q (q (q (w 0xfb4081867903ce 0x144371874b0d8a 0xbc02780330096 0x7401183ff03aa) (w 0x54021801b0062 0x57c363404b806a 0x1f4415a801f0092 0x1e9433d86e50012)) (q (w 0x79c1b0401f80be 0xce00a80330036 0x6c202801f0095 0x7541ff8023003a) (w 0x12aa00fc043002a 0xa8438e404987da 0xe40fd80250f96 0x1e54414813d0012))) (q (q (w 0x163442d87d90f4a 0x10140af80490202 0x754011801d0062 0x7c3068035002a) (w 0x92402185590036 0x40a012c01d0d8e 0x9404486cd09de 0x7400d80430dca)) (q (w 0x540ea83ff0046 0x9600e867b005e 0x4dc2d1804506c1 0x6c306801503aa) (w 0x79c00e805f0ab2 0x7e01a801f004a 0x9600a81d50286 0xa201ac15f0079))))) (q (q (q (q (w 0x75400f800103c2 0xd4340401f802a 0x2243a986eb0d9a 0xc400d801f0492) (w 0x541ff8023003a 0x224a00fc025005e 0x216c08680c1039a 0x1f2437584ef027a)) (q (w 0xc400d824b0112 0x7541ff8023003a 0x5400f8247005e 0xad400b846a804b) (w 0x14b40848033027a 0x129c1f8838d0e32 0x17c0f3821d001a 0xbc00f8247004a))) (q (q (w 0x5402183ff03aa 0x36011801d0036 0x7400680cf000d 0x2ec0f8804c802f) (w 0x57c1c285891072 0x1b1c33d85530dca 0xc402f874d002e 0x1e9401181e1029a)) (q (w 0x34003801d0036 0x23c0708118803f 0x15f42c28849025e 0x5a42ea85cf074e) (w 0xa240fd856f06d2 0x29c3ca80bd0d46 0x24bc3e587d9003e 0x5340d980410fa2)))) (q (q (q (w 0x2433d803103c2 0x10c00a840500be 0x1e9400b86c701fe 0x34003874d0036) (w 0x9243b3801d0046 0x7400680070112 0x360c48019000f 0x1a00ac27b000d)) (q (w 0x5400640178d12 0x69c006c249002e 0x661728062802b 0x842d0885b006d) (w 0x1b9200dc55303ae 0x19c03e80970032 0x40f785ad0036 0x196c0158373007e))) (q (q (w 0x64411085310be6 0x6241a482110432 0x34072824f1056 0x10c096876b034e) (w 0x154c003851b079e 0x5c12386c68033 0x1a00dc019035a 0x340724015802a)) (q (w 0x462006c007034e 0x1c40fd828910a6 0x19ec00487950f96 0x41ad84e5005a) (w 0x6d40f088df0a5e 0x30410f85530086 0x179c02c84050446 0x3400c86c7048e))))))) (q (q (q (q (w 0x5c003801b034e 0x600c86c7048e 0x188a004c06b023d 0x2342d688d905ca) (w 0x22540ea873b00c6 0x20ac28d83cf000a 0xdcc0b882a9034e 0x1c00b82190a62)) (q (w 0x8140df8008801b 0x4f40b2828b050e 0x21c3ca82c9013e 0x1efc386874d0fae) (w 0x1540f78943001a 0x3041ad837308a6 0x14c4185865b0552 0x8640b881910442))) (q (q (w 0x10c00b83490422 0x2600381a70002 0x1e543e580050215 0x304272802d0e9a) (w 0xd6c10f82230a5e 0x237c0d68027036a 0x1c02181a70012 0x1cc2002c0150002)) (q (w 0x140008009808e 0x69401d852e801b 0x54208805b042a 0x34002801109b2) (w 0x6600381a7043e 0x18428d83cf08ed 0x1400884d90032 0x15b200dc007001a)))) (q (q (q (w 0x64030801b064e 0x1c10f8223015a 0x34002801109b2 0x1c03080168033) (w 0x4426c8019032e 0xc2a00dc00d000a 0x136400d82c70432 0x6400680050022)) (q (w 0x8b200ac007002a 0x25940ee81db0432 0xc28d83cf0616 0xd2423d80088007) (w 0x146c1e78003043e 0x3c0028001000e 0x1362000c0150016 0x4002800d0022))) (q (w 0x7a400980168003 0x70002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h56 h59 h61 h80 h91 h92 h96 h103 h107 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u94 := (R (R u96 (R (R (R Z1655 u80 80) u92 92) u95 95) 96) u128 128)
  have u88 := (R (R u96 (R (R (R Z1657 u80 80) u92 92) u95 95) 96) u128 128)
  have u86 := (R u94 (R u88 (R u82 Z1113 82) 88) 94)
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have good : Claims4 f s1313552 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u91 Z1274 91),(R u127 Z2424 127),Z3760⟩,⟨Z331,(R u98 Z1742 98),Z2699,Z3917⟩,⟨Z630,Z2020,Z2990,Z3998⟩,⟨(R u18 Z891 18),(R Z2270 u107 107),Z3439,(R Z4109 u103 103)⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R Z2486 u80 80) u128 128),Z3806⟩,⟨(R u1 Z424 1),(R u98 Z1828 98),(R Z2752 u125 125),Z3935⟩,⟨Z664,Z2077,Z3086,(R Z4022 u103 103)⟩,⟨(R u91 Z961 91),(R Z2326 u125 125),Z3542,Z4127⟩⟩,⟨⟨Z194,(R u96 (R u94 Z1529 94) 96),(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨Z512,Z1888,(R u127 Z2843 127),Z3954⟩,⟨Z735,(R u98 Z2154 98),(R (R Z3199 u30 30) u61 61),Z4055⟩,⟨Z1038,Z2351,Z3639,(R Z4146 u56 56)⟩⟩,⟨⟨Z249,(R u98 (R u65 Z1689 65) 98),(R Z2646 u123 123),Z3896⟩,⟨Z567,(R u98 Z1943 98),(R (R Z2935 u59 59) u61 61),Z3975⟩,⟨Z781,Z2228,(R u63 Z3270 63),Z4088⟩,⟨(R u96 (R u88 Z1213 88) 96),Z2376,Z3718,Z4167⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1288,Z2456,Z3765⟩,⟨(R Z350 u103 103),Z1763,(R (R Z2721 u55 55) u61 61),Z3921⟩,⟨Z634,Z2054,Z2997,Z4007⟩,⟨(R u82 Z907 82),(R Z2274 u107 107),Z3462,(R Z4113 u103 103)⟩⟩,⟨⟨(R u65 Z126 65),Z1414,Z2511,Z3823⟩,⟨(R u65 Z440 65),(R u98 Z1839 98),(R Z2776 u56 56),Z3939⟩,⟨Z668,Z2096,(R Z3096 u59 59),Z4026⟩,⟨(R u18 Z974 18),Z2331,Z3581,Z4131⟩⟩,⟨⟨(R u1 Z207 1),(R u96 (R u94 Z1539 94) 96),Z2594,Z3873⟩,⟨Z521,Z1905,Z2888,Z3958⟩,⟨Z749,(R u98 Z2161 98),Z3220,Z4059⟩,⟨Z1069,Z2358,Z3670,Z4152⟩⟩,⟨⟨Z304,(R u34 Z1719 34),(R Z2670 u56 56),Z3902⟩,⟨Z590,Z1955,Z2958,Z3979⟩,⟨Z788,Z2233,Z3325,(R Z4095 u56 56)⟩,⟨(R u96 (R u88 Z1226 88) 96),(R u63 Z2385 63),Z3724,(R u96 (R u88 Z1226 88) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u94 (R u82 Z1319 82) 94),Z2460,Z3787⟩,⟨(R u88 Z385 88),(R (R Z1798 u103 103) u107 107),Z2729,Z3927⟩,⟨Z651,(R Z2059 u103 103),Z3004,Z4011⟩,⟨Z917,(R Z2299 u61 61),Z3467,(R Z4117 u107 107)⟩⟩,⟨⟨Z146,(R (R Z1470 u30 30) u61 61),Z2537,Z3837⟩,⟨(R u65 Z449 65),Z1852,Z2787,Z3943⟩,⟨(R Z695 u30 30),(R u34 Z2119 34),(R (R (R Z3120 u92 92) u123 123) u128 128),(R Z4030 u56 56)⟩,⟨(R u82 Z1000 82),Z2337,Z3595,(R Z4137 u56 56)⟩⟩,⟨⟨(R u65 Z225 65),(R u63 Z1568 63),(R (R Z2620 u55 55) u59 59),Z3880⟩,⟨(R u91 Z541 91),(R u34 Z1916 34),(R u88 Z2901 88),Z3963⟩,⟨(R (R Z771 u80 80) u95 95),Z2185,(R u63 Z3235 63),Z4063⟩,⟨Z1141,Z2363,Z3684,(R Z4158 u56 56)⟩⟩,⟨⟨Z310,(R u98 Z1730 98),Z2680,Z3908⟩,⟨(R (R Z617 u80 80) u92 92),Z1971,(R Z2962 u123 123),Z3985⟩,⟨(R u18 (R u1 Z833 1) 18),Z2243,Z3335,Z4100⟩,⟨Z1235,(R u63 Z2394 63),Z3738,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u94 (R u82 Z1332 82) 94),Z2472,Z3799⟩,⟨(R u1 Z408 1),(R u34 Z1810 34),(R Z2748 u125 125),Z3931⟩,⟨Z657,Z2064,Z3017,Z4016⟩,⟨(R u91 Z951 91),Z2311,Z3503,(R Z4122 u107 107)⟩⟩,⟨⟨Z184,(R u94 Z1479 94),(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨Z472,Z1868,(R Z2805 u86 86),(R Z3950 u107 107)⟩,⟨(R Z719 u80 80),(R u34 Z2137 34),Z3188,Z4051⟩,⟨Z1023,Z2343,Z3632,Z4142⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1663 1) 34),(R Z2641 u123 123),Z3884⟩,⟨(R u91 Z550 91),(R u98 Z1932 98),Z2920,(R Z3970 u107 107)⟩,⟨(R (R Z775 u80 80) u95 95),(R Z2196 u59 59),(R u127 Z3260 127),(R Z4081 u107 107)⟩,⟨(R Z1155 u55 55),Z2368,Z3703,(R Z4163 u56 56)⟩⟩,⟨⟨Z318,(R u98 Z1736 98),Z2691,Z3913⟩,⟨Z621,(R Z1984 u55 55),Z2971,(R Z3994 u103 103)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2266,Z3392,(R Z4105 u103 103)⟩,⟨(R u91 Z1262 91),(R u63 Z2401 63),Z3749,(R u91 Z1262 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u91 Z1277 91),(R (R Z2430 u103 103) u107 107),Z3762⟩,⟨Z340,(R u98 (R Z1745 u66 66) 98),Z2700,Z3918⟩,⟨Z631,Z2051,Z2992,Z4000⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2271 u107 107),Z3456,(R (R Z4110 u56 56) u103 103)⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R Z2487 u80 80) u128 128),Z3809⟩,⟨(R u1 Z426 1),(R u98 Z1836 98),Z2753,(R Z3936 u56 56)⟩,⟨Z665,Z2080,Z3088,(R Z4023 u107 107)⟩,⟨(R u91 Z963 91),(R Z2327 u125 125),Z3543,Z4128⟩⟩,⟨⟨(R u1 Z195 1),(R u96 (R u94 Z1530 94) 96),(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨Z513,Z1898,(R u127 Z2847 127),Z3955⟩,⟨Z746,(R u98 Z2157 98),(R (R Z3200 u30 30) u61 61),Z4056⟩,⟨Z1039,Z2354,Z3641,Z4148⟩⟩,⟨⟨Z261,(R u98 (R u65 Z1692 65) 98),Z2647,Z3897⟩,⟨Z571,(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),Z3976⟩,⟨Z782,Z2229,Z3317,Z4090⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2377,Z3719,(R u96 (R u88 Z1216 88) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1290 18),Z2457,Z3773⟩,⟨(R Z351 u103 103),Z1764,(R (R Z2724 u55 55) u61 61),Z3922⟩,⟨Z645,Z2055,Z2998,Z4008⟩,⟨(R u82 Z909 82),Z2276,Z3463,(R Z4114 u107 107)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1415 u27 27) u32 32),Z2512,Z3830⟩,⟨(R u65 Z443 65),(R u98 Z1840 98),(R Z2779 u56 56),Z3940⟩,⟨Z669,(R Z2112 u107 107),Z3111,Z4027⟩,⟨(R u18 Z985 18),Z2332,Z3589,Z4132⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u94 Z1542 94) 96),Z2597,Z3874⟩,⟨Z525,(R u34 Z1906 34),Z2891,Z3959⟩,⟨Z750,(R u98 Z2163 98),(R u94 Z3221 94),Z4060⟩,⟨(R Z1070 u86 86),Z2359,Z3680,(R Z4154 u56 56)⟩⟩,⟨⟨Z307,(R u34 Z1720 34),(R Z2673 u56 56),Z3905⟩,⟨(R (R Z612 u80 80) u92 92),Z1959,(R (R Z2959 u123 123) u125 125),Z3980⟩,⟨Z790,Z2239,Z3327,(R Z4096 u56 56)⟩,⟨(R u88 Z1227 88),(R u63 Z2388 63),Z3733,(R u88 Z1227 88)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u82 Z1322 82),Z2462,Z3789⟩,⟨(R u88 Z389 88),Z1799,Z2730,(R Z3928 u103 103)⟩,⟨Z653,(R Z2060 u103 103),Z3007,Z4012⟩,⟨Z936,(R Z2300 u61 61),Z3488,(R Z4119 u107 107)⟩⟩,⟨⟨Z158,(R (R Z1471 u30 30) u61 61),Z2538,Z3840⟩,⟨(R u65 Z450 65),Z1854,Z2793,Z3945⟩,⟨(R u94 Z703 94),(R u34 Z2122 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4031⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2339,Z3596,Z4138⟩⟩,⟨⟨(R u65 Z231 65),(R u63 Z1569 63),Z2624,Z3881⟩,⟨Z543,(R u34 Z1917 34),(R u88 Z2904 88),Z3965⟩,⟨(R Z772 u80 80),(R Z2191 u59 59),(R u63 Z3236 63),Z4064⟩,⟨(R (R Z1151 u24 24) u55 55),Z2364,Z3686,Z4159⟩⟩,⟨⟨Z314,(R u98 Z1731 98),Z2681,Z3909⟩,⟨Z618,(R Z1979 u55 55),(R (R Z2964 u123 123) u125 125),Z3986⟩,⟨(R u18 (R u1 Z836 1) 18),Z2261,Z3337,Z4102⟩,⟨Z1254,(R u63 Z2396 63),Z3739,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u91 Z1381 91),(R Z2482 u128 128),Z3800⟩,⟨(R u1 Z417 1),(R u34 Z1811 34),Z2749,Z3932⟩,⟨Z658,Z2065,Z3071,Z4018⟩,⟨(R u91 Z952 91),(R Z2323 u125 125),Z3505,(R Z4123 u107 107)⟩⟩,⟨⟨Z185,(R u94 Z1481 94),(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨Z498,Z1872,(R u127 Z2834 127),Z3951⟩,⟨Z724,(R u98 Z2145 98),Z3191,Z4052⟩,⟨Z1025,Z2344,Z3633,Z4143⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1666 1) 34),(R Z2642 u123 123),Z3885⟩,⟨(R u91 Z555 91),(R u98 Z1936 98),Z2922,Z3971⟩,⟨(R Z776 u95 95),Z2223,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4082 u107 107)⟩,⟨(R u88 Z1161 88),Z2369,Z3704,(R Z4164 u56 56)⟩⟩,⟨⟨Z319,(R u98 Z1737 98),Z2693,(R Z3914 u56 56)⟩,⟨Z622,Z2011,Z2977,(R Z3995 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2267,Z3397,(R Z4106 u103 103)⟩,⟨(R u91 Z1264 91),(R u63 Z2402 63),Z3756,(R u91 Z1264 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1280,Z2435,Z3763⟩,⟨Z343,Z1746,Z2706,Z3919⟩,⟨Z632,Z2052,Z2994,Z4002⟩,⟨(R u82 Z901 82),(R Z2272 u107 107),Z3458,(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2488,Z3813⟩,⟨(R u65 Z434 65),(R u98 Z1837 98),Z2761,Z3937⟩,⟨Z666,Z2083,(R Z3092 u59 59),Z4024⟩,⟨Z966,(R Z2328 u125 125),Z3560,(R Z4129 u56 56)⟩⟩,⟨⟨(R u1 Z205 1),(R u94 Z1536 94),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨Z517,(R Z1900 u103 103),(R u127 Z2850 127),Z3956⟩,⟨Z747,(R u98 Z2158 98),(R (R Z3201 u30 30) u61 61),Z4057⟩,⟨Z1063,Z2356,Z3654,Z4149⟩⟩,⟨⟨Z275,(R u98 (R u65 Z1694 65) 98),Z2655,Z3899⟩,⟨Z573,(R u98 Z1949 98),Z2947,(R Z3977 u56 56)⟩,⟨Z784,Z2230,Z3318,Z4093⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2380,Z3721,(R u96 (R u88 Z1217 88) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1297 18),Z2458,Z3774⟩,⟨(R Z374 u24 24),Z1765,(R (R Z2726 u55 55) u61 61),Z3924⟩,⟨Z646,Z2057,Z3001,(R Z4009 u56 56)⟩,⟨(R u82 Z914 82),Z2283,Z3464,(R Z4115 u107 107)⟩⟩,⟨⟨(R u65 Z129 65),Z1447,Z2513,Z3833⟩,⟨(R u65 Z446 65),(R u98 Z1841 98),Z2781,Z3941⟩,⟨Z671,(R Z2114 u107 107),(R (R Z3118 u123 123) u128 128),Z4028⟩,⟨(R u88 (R u82 Z997 82) 88),Z2333,Z3591,Z4134⟩⟩,⟨⟨(R u1 Z212 1),(R u94 Z1545 94),(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨Z530,(R u34 Z1910 34),(R u88 Z2895 88),Z3960⟩,⟨Z761,Z2174,(R u94 Z3222 94),(R Z4061 u56 56)⟩,⟨(R Z1072 u86 86),Z2361,Z3682,Z4155⟩⟩,⟨⟨Z308,(R u34 Z1723 34),Z2678,(R Z3906 u103 103)⟩,⟨(R (R Z614 u80 80) u92 92),Z1962,(R (R Z2960 u123 123) u125 125),Z3981⟩,⟨Z792,Z2240,Z3328,Z4098⟩,⟨(R u96 (R u88 Z1228 88) 96),(R u63 Z2390 63),Z3735,(R u96 (R u88 Z1228 88) 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u82 Z1323 82),Z2463,Z3791⟩,⟨(R u88 Z398 88),(R u34 Z1800 34),Z2732,(R Z3929 u107 107)⟩,⟨Z654,(R Z2061 u103 103),Z3015,Z4013⟩,⟨(R Z938 u27 27),(R Z2302 u61 61),Z3491,(R (R Z4120 u56 56) u107 107)⟩⟩,⟨⟨Z159,(R Z1473 u61 61),Z2539,Z3842⟩,⟨(R u65 Z452 65),Z1866,(R Z2802 u86 86),Z3948⟩,⟨(R u94 Z714 94),(R u34 Z2125 34),(R (R Z3123 u92 92) u128 128),Z4032⟩,⟨(R u88 (R u82 Z1009 82) 88),Z2341,Z3613,Z4139⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1573 63),Z2627,Z3882⟩,⟨(R u91 Z544 91),(R u34 Z1918 34),(R Z2906 u128 128),Z3968⟩,⟨(R (R Z773 u80 80) u95 95),(R Z2193 u59 59),(R u63 Z3246 63),(R Z4079 u103 103)⟩,⟨(R (R Z1153 u24 24) u55 55),Z2365,Z3688,Z4161⟩⟩,⟨⟨Z315,(R u98 Z1732 98),Z2682,Z3911⟩,⟨Z619,(R Z1982 u55 55),Z2965,Z3990⟩,⟨(R u18 (R u1 Z838 1) 18),Z2262,Z3339,(R (R Z4103 u103 103) u107 107)⟩,⟨(R Z1256 u27 27),(R u63 Z2398 63),Z3741,(R Z1256 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R u91 Z1388 91) u92 92) u95 95),(R (R Z2484 u80 80) u128 128),Z3803⟩,⟨(R u1 Z420 1),Z1824,(R Z2750 u125 125),Z3933⟩,⟨Z659,Z2067,Z3082,Z4020⟩,⟨Z953,Z2324,Z3538,Z4124⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3858⟩,⟨(R Z509 u66 66),Z1877,(R u127 Z2837 127),Z3952⟩,⟨Z725,(R u98 Z2148 98),Z3194,(R Z4053 u103 103)⟩,⟨Z1033,Z2345,Z3635,Z4144⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1668 1) 34),(R Z2644 u123 123),Z3886⟩,⟨(R Z560 u107 107),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61),Z3972⟩,⟨Z778,Z2224,(R u63 Z3265 63),Z4084⟩,⟨(R u88 Z1162 88),Z2370,Z3706,Z4165⟩⟩,⟨⟨Z320,(R u98 Z1739 98),Z2696,Z3915⟩,⟨Z625,Z2013,Z2978,(R Z3996 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2268,Z3399,(R Z4107 u103 103)⟩,⟨(R u91 Z1265 91),(R u127 Z2411 127),Z3758,(R u91 Z1265 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1286,Z2453,Z3764⟩,⟨(R Z349 u103 103),Z1751,Z2707,Z3920⟩,⟨Z633,Z2053,Z2995,Z4004⟩,⟨(R u82 Z903 82),(R Z2273 u107 107),Z3460,(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z125 65),Z1410,Z2499,Z3816⟩,⟨(R u65 Z437 65),(R u98 Z1838 98),Z2762,Z3938⟩,⟨Z667,Z2089,(R Z3094 u59 59),Z4025⟩,⟨(R u18 Z973 18),Z2329,Z3561,Z4130⟩⟩,⟨⟨(R u1 Z206 1),(R u96 (R u94 Z1538 94) 96),(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨Z519,(R Z1901 u103 103),(R Z2855 u103 103),(R Z3957 u56 56)⟩,⟨Z748,(R u98 Z2160 98),(R (R Z3202 u30 30) u61 61),Z4058⟩,⟨Z1065,Z2357,Z3665,Z4150⟩⟩,⟨⟨Z300,(R u98 (R u65 Z1695 65) 98),Z2656,Z3900⟩,⟨Z588,(R u98 Z1950 98),Z2948,Z3978⟩,⟨Z786,Z2231,Z3321,Z4094⟩,⟨(R u96 (R u88 Z1225 88) 96),Z2382,Z3722,(R u96 (R u88 Z1225 88) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u18 Z1303 18),Z2459,Z3784⟩,⟨(R Z378 u24 24),(R (R Z1794 u103 103) u107 107),Z2727,Z3926⟩,⟨Z648,(R Z2058 u103 103),Z3003,(R Z4010 u56 56)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R Z2297 u61 61),Z3465,(R Z4116 u107 107)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1469 u30 30) u61 61),Z2525,Z3835⟩,⟨(R u65 Z447 65),Z1850,Z2782,Z3942⟩,⟨(R Z694 u30 30),Z2117,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4029⟩,⟨(R u82 Z999 82),Z2335,Z3594,Z4136⟩⟩,⟨⟨(R u65 Z221 65),(R u94 (R Z1551 u86 86) 94),(R (R Z2619 u55 55) u59 59),Z3876⟩,⟨Z539,(R u34 Z1911 34),(R u88 Z2898 88),Z3962⟩,⟨Z768,Z2179,(R (R Z3224 u125 125) u128 128),Z4062⟩,⟨Z1129,Z2362,Z3683,Z4157⟩⟩,⟨⟨Z309,(R u34 (R Z1729 u2 2) 34),Z2679,(R Z3907 u107 107)⟩,⟨(R (R Z616 u80 80) u92 92),Z1965,(R (R Z2961 u123 123) u125 125),Z3982⟩,⟨Z795,Z2242,Z3331,Z4099⟩,⟨(R u88 (R Z1231 u86 86) 88),(R u63 Z2392 63),Z3737,(R u88 (R Z1231 u86 86) 88)⟩⟩⟩,⟨⟨⟨Z88,(R u94 (R u82 Z1331 82) 94),Z2466,Z3794⟩,⟨(R Z401 u80 80),(R u34 Z1802 34),(R Z2747 u125 125),Z3930⟩,⟨Z656,(R Z2062 u103 103),Z3016,Z4014⟩,⟨(R u91 Z948 91),Z2304,Z3496,(R Z4121 u107 107)⟩⟩,⟨⟨Z175,(R u94 Z1478 94),Z2541,Z3848⟩,⟨Z460,Z1867,(R Z2804 u86 86),(R Z3949 u103 103)⟩,⟨(R u94 Z716 94),(R u34 Z2134 34),Z3177,Z4033⟩,⟨(R u82 Z1012 82),Z2342,Z3620,Z4140⟩⟩,⟨⟨(R u65 Z233 65),Z1659,Z2633,Z3883⟩,⟨(R u91 Z546 91),(R u34 Z1922 34),Z2912,(R Z3969 u103 103)⟩,⟨(R (R Z774 u80 80) u95 95),(R Z2195 u59 59),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4080 u103 103)⟩,⟨(R (R Z1154 u24 24) u55 55),Z2367,Z3697,(R Z4162 u56 56)⟩⟩,⟨⟨Z317,(R u98 Z1735 98),Z2690,Z3912⟩,⟨Z620,(R Z1983 u55 55),Z2966,Z3992⟩,⟨(R u18 (R u1 Z840 1) 18),Z2265,Z3341,(R Z4104 u103 103)⟩,⟨(R Z1259 u27 27),(R u63 Z2399 63),Z3745,(R Z1259 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R Z2485 u80 80) u128 128),Z3805⟩,⟨(R u1 Z421 1),(R u98 Z1827 98),(R Z2751 u125 125),Z3934⟩,⟨Z660,Z2076,Z3085,Z4021⟩,⟨(R u91 Z960 91),(R Z2325 u125 125),Z3540,Z4126⟩⟩,⟨⟨(R Z191 u66 66),(R u96 (R u94 Z1527 94) 96),(R u34 (R u18 Z2561 18) 34),Z3859⟩,⟨(R Z510 u66 66),Z1886,(R u127 Z2841 127),Z3953⟩,⟨Z729,(R u98 Z2151 98),(R Z3198 u61 61),(R Z4054 u107 107)⟩,⟨Z1037,Z2349,Z3637,(R Z4145 u56 56)⟩⟩,⟨⟨Z244,(R u34 (R u1 Z1669 1) 34),(R Z2645 u123 123),Z3895⟩,⟨Z565,(R u98 Z1942 98),(R (R Z2934 u59 59) u61 61),Z3974⟩,⟨Z779,Z2226,(R u63 Z3267 63),Z4086⟩,⟨(R Z1181 u95 95),Z2371,Z3716,Z4166⟩⟩,⟨⟨Z328,(R u98 Z1740 98),Z2697,Z3916⟩,⟨Z628,Z2016,Z2989,Z3997⟩,⟨(R u82 (R u65 Z866 65) 82),Z2269,Z3432,(R Z4108 u103 103)⟩,⟨(R u91 Z1273 91),(R u127 Z2418 127),Z3759,(R u91 Z1273 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
