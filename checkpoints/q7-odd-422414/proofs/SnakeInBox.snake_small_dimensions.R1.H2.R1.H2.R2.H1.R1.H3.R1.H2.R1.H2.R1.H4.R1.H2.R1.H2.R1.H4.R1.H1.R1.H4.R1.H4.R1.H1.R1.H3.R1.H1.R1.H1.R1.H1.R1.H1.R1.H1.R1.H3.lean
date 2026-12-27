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
private def s1247294 : Store4 := (node (node (node (node (node (lf 90119) (lf 16443154581) (lf 1013431976714764496) (lf 3375473)) (node (lf 10671480967) (lf 14564335817) (lf 131407411962027) (lf 15369175064)) (node (lf 120407194837147) (lf 123709085524113) (lf 139104933028083) (lf 16644333688)) (node (lf 15503532199) (lf 51133398278219) (lf 3440927) (lf 131956025983066))) (node (node (lf 4765048839) (lf 12550824091) (lf 893029) (lf 3408249)) (node (lf 14161191059) (lf 15772246155) (lf 139104127639757) (lf 10469810204)) (node (lf 10537361557) (lf 1089987672217763986) (lf 13872528070709319761976) (lf 138550143057966)) (node (lf 58827831861259) (lf 53332555817037) (lf 3473723) (lf 16242221170))) (node (node (lf 2885804043) (lf 614467) (lf 127008828350631) (lf 3473791)) (node (lf 47830836371463) (lf 15906611405) (lf 13577380161132188991568) (lf 123155906297886)) (node (lf 122056462221454) (lf 14832803989) (lf 139104597410012) (lf 14630469699)) (node (lf 16040452267) (lf 139103053766869) (lf 3162451) (lf 138554572243056))) (node (node (lf 9887797121270329483274) (lf 1876181) (lf 136904835915945) (lf 131951059927056)) (node (lf 118757524684936) (lf 62128917192777) (lf 134156727894226) (lf 704547)) (node (lf 1368227) (lf 53332287332377) (lf 3326211) (lf 16913031292)) (node (lf 12148170899) (lf 6376054815) (lf 3408225) (lf 12148170899)))) (node (node (node (lf 1335431) (lf 1360022) (lf 123709823844560) (lf 3482023)) (node (lf 10035389081661512728584) (lf 14564270217) (lf 1071986469458493610) (lf 133051108442136)) (node (lf 102815008776339) (lf 63227757764691) (lf 139104664576181) (lf 11677491246)) (node (lf 15503515783) (lf 12765570287955624935450) (lf 3178789) (lf 15033213024))) (node (node (lf 11208351879) (lf 1532061) (lf 1941733) (lf 3187075)) (node (lf 12013756563) (lf 5436448843) (lf 16175194347) (lf 131951865233436)) (node (lf 18144022454295) (lf 7852433491) (lf 16712106200) (lf 119859250413626)) (node (lf 129205167022219) (lf 51133398294557) (lf 3547567) (lf 16913309820))) (node (node (lf 5033517067) (lf 1663171) (lf 1071983720075411622) (lf 85771570872336)) (node (lf 10671562903) (lf 14966939847) (lf 16175194321) (lf 128653464518686)) (node (lf 53328528793629) (lf 52232775721031) (lf 210015311609918) (lf 1876035)) (node (lf 1071952929991475342) (lf 139103322218701) (lf 3408215) (lf 1071952929991475342))) (node (node (lf 25840603766799) (lf 56630687883271) (lf 8855486620552901755048) (lf 85772107743256)) (node (lf 17044376608779) (lf 15101206733) (lf 133605831098546) (lf 15033172003)) (node (lf 434221) (lf 66526426767385) (lf 3514795) (lf 1876054)) (node (lf 16308920467) (lf 1827035) (lf 3514795) (lf 16308920467)))) (node (node (node (lf 1597579) (lf 1405154423310975000) (lf 106994141352965631956762658) (lf 3391859)) (node (lf 1543675923) (lf 58829979607051) (lf 68727060930667) (lf 10940022812)) (node (lf 120409073901723) (lf 63228026183699) (lf 136905641074869) (lf 123156980039726)) (node (lf 1384615) (lf 121510733373595) (lf 3408175) (lf 131956428636256))) (node (node (lf 13356032135) (lf 2072757) (lf 57731273482279) (lf 3416479)) (node (lf 46731190542357) (lf 5436448781) (lf 16040943847) (lf 10603487262)) (node (lf 86441664369572614550798350) (lf 14564368595) (lf 68727329366109) (lf 126456320278586)) (node (lf 7315234829) (lf 68725987057741) (lf 3293509) (lf 136354877866086))) (node (node (lf 11476787339) (lf 11953940565911115726914) (lf 66527500755017) (lf 102264245534736)) (node (lf 711652314142883974) (lf 1071971074081079438) (lf 1990771) (lf 138549069316126)) (node (lf 18143888220177) (lf 12617996332616565440534) (lf 8658067569) (lf 15704342595)) (node (lf 1384593) (lf 8265136760400524181660) (lf 3539287) (lf 1384593))) (node (node (lf 9731956875) (lf 13490512007) (lf 59930565173291) (lf 95667712540696)) (node (lf 32437673615379) (lf 16174948553) (lf 66528306159669) (lf 15435874339)) (node (lf 1482921) (lf 136904298930377) (lf 3375377) (lf 16241279062)) (node (lf 7852171315) (lf 53332555800657) (lf 3359079) (lf 7852171315)))) (node (node (node (lf 1105927) (lf 1414164371814563866) (lf 8929278099347788546210) (lf 3309941)) (node (lf 5570453523) (lf 15772262603) (lf 68727060930637) (lf 13087506460)) (node (lf 8043618171440365453450) (lf 133605361361107) (lf 2039929) (lf 128654538260526)) (node (lf 1908905) (lf 999920078253867162) (lf 3326259) (lf 15436914790))) (node (node (lf 900812294115631238) (lf 4228341791) (lf 128108608643239) (lf 3359103)) (node (lf 47830433718291) (lf 14832738507) (lf 16040911023) (lf 10603749406)) (node (lf 87421510402190) (lf 14832836821) (lf 1711438235534458972) (lf 136351925076026)) (node (lf 1360121175480778766) (lf 123709890978005) (lf 3342663) (lf 136355146301546))) (node (node (lf 13624500363) (lf 1745097) (lf 136905372803303) (lf 123154966773776)) (node (lf 84628054252200188107210772) (lf 1712209) (lf 1666395641519685682) (lf 12483584058)) (node (lf 1335331) (lf 66526963769431) (lf 8657969249) (lf 16241942642)) (node (lf 1466419) (lf 6510338135) (lf 3490139) (lf 1466419))) (node (node (lf 96217938911371) (lf 5973352521) (lf 1630362445917274154) (lf 10201251864)) (node (lf 50031738740763) (lf 16174948497) (lf 68727597867061) (lf 16107044899)) (node (lf 1368103) (lf 1117015867454554312) (lf 3490077) (lf 14630559834)) (node (lf 12148170901) (lf 106390194929471084095471648) (lf 3359083) (lf 12148170901))))) (node (node (node (node (lf 9518817198302440800262) (lf 11946737814) (lf 123709958095064) (lf 3408241)) (node (lf 11745222791) (lf 15638077641) (lf 1071986469458690250) (lf 126454038577176)) (node (lf 120407060603027) (lf 8855446076609772716176) (lf 136905641320661) (lf 16912449571)) (node (lf 127004935774343) (lf 51133398278171) (lf 3473695) (lf 133055537627226))) (node (node (lf 9597689991) (lf 12550758555) (lf 958565) (lf 3424633)) (node (lf 10403111059) (lf 129207314768011) (lf 1080994218402152652) (lf 15369207836)) (node (lf 14832345237) (lf 1744981) (lf 136905641238745) (lf 12482797626)) (node (lf 102816082649227) (lf 68725987057755) (lf 3506491) (lf 16643981413))) (node (node (lf 5033287691) (lf 680003) (lf 1071984270166999238) (lf 3506559)) (node (lf 87421443301523) (lf 15906480269) (lf 1657395039200706664) (lf 10604027934)) (node (lf 999886538786652302) (lf 52232775721043) (lf 1056863) (lf 14631329882)) (node (lf 11745419407) (lf 139103053766861) (lf 3277139) (lf 136355683172466))) (node (node (lf 86321394720907) (lf 1026937276964864194) (lf 136905372803273) (lf 133050571571216)) (node (lf 118757524668552) (lf 53331750363153) (lf 134156727894194) (lf 1335382)) (node (lf 1400995) (lf 66526426865689) (lf 3350935) (lf 14630469718)) (node (lf 16308936883) (lf 15101321435) (lf 3440993) (lf 16308936883)))) (node (node (node (lf 1597575) (lf 11946737814) (lf 1859683) (lf 3506545)) (node (lf 10035389081661512712200) (lf 15638012041) (lf 1062978719843958954) (lf 136349643374616)) (node (lf 120407194820755) (lf 63228026216531) (lf 134706483601589) (lf 13087653934)) (node (lf 8486285992611741450374) (lf 12765570287405265141786) (lf 3309861) (lf 15369764960))) (node (node (lf 13355835527) (lf 2072763) (lf 2007269) (lf 3219847)) (node (lf 14161240211) (lf 6241755211) (lf 16175194343) (lf 133051376877596)) (node (lf 17044242358287) (lf 6241853525) (lf 16712007896) (lf 123157785346106)) (node (lf 837765199679471754) (lf 68725718605853) (lf 3178821) (lf 128658296356966))) (node (node (lf 9597722763) (lf 1728707) (lf 1908841) (lf 86871082516496)) (node (lf 10268893319) (lf 16040681615) (lf 16175177937) (lf 131951999451166)) (node (lf 18144022437905) (lf 12617996333166656897094) (lf 1958111) (lf 1876163)) (node (lf 1433769) (lf 123709890863261) (lf 3424599) (lf 1433769))) (node (node (lf 25840603750411) (lf 12027664485213765386246) (lf 9150634525732254580904) (lf 86871619387416)) (node (lf 32437673631771) (lf 16174948557) (lf 2007157) (lf 15033720928)) (node (lf 10773348927599370633250) (lf 136904298930389) (lf 3547567) (lf 15435874390)) (node (lf 133603213598867) (lf 14967070879) (lf 3539297) (lf 133603213598867)))) (node (node (node (lf 1335443) (lf 1531963) (lf 133606435250403) (lf 3424627)) (node (lf 1812127763) (lf 12175256454401242972170) (lf 62129722712141) (lf 95667980976156)) (node (lf 120409073868939) (lf 102157552558725185994768402) (lf 9150688575524852891828) (lf 11677769774)) (node (lf 11342766217) (lf 120410684874907) (lf 3457327) (lf 133055940280416))) (node (node (lf 13745036271623) (lf 2072733) (lf 1612345848116297798) (lf 3441021)) (node (lf 954862087519248530) (lf 7315628109) (lf 1958123) (lf 10940039198)) (node (lf 86441664369572614550765582) (lf 14832804051) (lf 14020102025498824900700) (lf 128655343566906)) (node (lf 1433647) (lf 68725987057693) (lf 3342661) (lf 138553901154406))) (node (node (lf 13624270987) (lf 1646787) (lf 66527500754985) (lf 13087408144)) (node (lf 1253401) (lf 1071978771065159822) (lf 64329148424243) (lf 11677319203)) (node (lf 53328528777241) (lf 1777753) (lf 8658067553) (lf 15705071722)) (node (lf 1974441) (lf 9298154428528259072156) (lf 3359067) (lf 1974441))) (node (node (lf 87420906365063) (lf 15503777927) (lf 59930564976683) (lf 102264782405656)) (node (lf 50029859659795) (lf 14027399313) (lf 68727329415253) (lf 15436374118)) (node (lf 1876137) (lf 123709622395033) (lf 3522833) (lf 16643981398)) (node (lf 3825639445) (lf 53332555735073) (lf 3408231) (lf 3825639445)))) (node (node (node (lf 1543626759) (lf 1414162721943142426) (lf 1876069) (lf 3342709)) (node (lf 10134659219) (lf 120410282221707) (lf 68727060930605) (lf 10469687324)) (node (lf 1286173) (lf 133604958691475) (lf 66528306077753) (lf 131953073193006)) (node (lf 1400875) (lf 999920078253801626) (lf 3309881) (lf 15704342629))) (node (node (lf 1138699) (lf 4228243487) (lf 131407277777063) (lf 3383707)) (node (lf 17044108140551) (lf 15906480331) (lf 1958063) (lf 13087522846)) (node (lf 999886538786652302) (lf 16443449557) (lf 139104664527069) (lf 138550948364346)) (node (lf 11142112669538808283150) (lf 123709890977997) (lf 3162443) (lf 138554169589866))) (node (node (lf 7453250302387237781643) (lf 1876169) (lf 132506789404873) (lf 15369109520)) (node (lf 84628054252200188107210760) (lf 62128917192781) (lf 1666395090623021106) (lf 1597475)) (node (lf 319523) (lf 53332287348761) (lf 3162371) (lf 16643981379)) (node (lf 63225878454323) (lf 6510338079) (lf 3539291) (lf 63225878454323))) (node (node (lf 10671480971) (lf 14027399367) (lf 1630361895557480490) (lf 119856968712216)) (node (lf 85232590957988797898440714) (lf 132506252353741) (lf 112434528969722038816768052) (lf 16107462768)) (node (lf 56628003266567) (lf 1008925627771322520) (lf 3522845) (lf 15369715802)) (node (lf 16443154611) (lf 106390194929471083827036192) (lf 3391851) (lf 16443154611))))) (node (node (node (node (lf 1138823) (lf 1458342) (lf 123709958095056) (lf 3441009)) (node (lf 11745353871) (lf 14027399305) (lf 1071986469458690218) (lf 128653061865496)) (node (lf 120407060603019) (lf 1728595) (lf 136905641320629) (lf 16912769148)) (node (lf 11745419399) (lf 12765570287955625001034) (lf 3490079) (lf 136354072559706))) (node (node (lf 11208302727) (lf 102816283967642) (lf 1876195) (lf 3449251)) (node (lf 12013723795) (lf 8634058123378647646346) (lf 1135037413930598604) (lf 126454307012636)) (node (lf 990878240020267148) (lf 5973385299) (lf 136905574121688) (lf 13087752250)) (node (lf 129205167055019) (lf 53332555816989) (lf 3522875) (lf 16644874360))) (node (node (lf 2885902347) (lf 811075) (lf 1071984270166999206) (lf 3539327)) (node (lf 10268893331) (lf 16040730827) (lf 1657395039200706640) (lf 15369224222)) (node (lf 18144022470681) (lf 48934106587207) (lf 1056831) (lf 15033172035)) (node (lf 16040452263) (lf 139103322218709) (lf 3342675) (lf 138554706460786))) (node (node (lf 1171471) (lf 1630279) (lf 136905372803241) (lf 136349106503696)) (node (lf 1269787) (lf 62127843385361) (lf 134156727763122) (lf 14630469667)) (node (lf 1466531) (lf 53332287234073) (lf 3416479) (lf 15033172054)) (node (lf 12550824083) (lf 1843423) (lf 3473761) (lf 12550824083)))) (node (node (node (lf 1204363) (lf 66524279119897) (lf 63229100089443) (lf 3539313)) (node (lf 9731956873) (lf 1663051) (lf 1071985919098699946) (lf 138548666662936)) (node (lf 102815008776331) (lf 50033618214931) (lf 139104933028053) (lf 11677646894)) (node (lf 1384489) (lf 121510733439179) (lf 3326245) (lf 126458870415456))) (node (node (lf 11208417415) (lf 16980074653) (lf 1892455) (lf 3375485)) (node (lf 14161436819) (lf 7315497035) (lf 1974511) (lf 136349911810076)) (node (lf 34636696870935) (lf 7852499029) (lf 136905574121688) (lf 12483076154)) (node (lf 1053937981793255562) (lf 68725987057749) (lf 3195205) (lf 131956831289446))) (node (node (lf 11476770955) (lf 1859779) (lf 66528037642343) (lf 10939924496)) (node (lf 10671546515) (lf 1071978771065159878) (lf 16175145169) (lf 133051511095326)) (node (lf 53328528793625) (lf 12617996333166656897046) (lf 1949918) (lf 15435874371)) (node (lf 1433745) (lf 139103322218653) (lf 3473751) (lf 1433745))) (node (node (lf 25840603750407) (lf 12027736542807803314182) (lf 9150666052578913616040) (lf 10200834072)) (node (lf 50029859676187) (lf 14027432081) (lf 68727597867123) (lf 1876003)) (node (lf 1384611) (lf 123709622493337) (lf 3383707) (lf 15704342614)) (node (lf 8929061900174174208146) (lf 1826975) (lf 3162467) (lf 8929061900174174208146)))) (node (node (node (lf 1597587) (lf 1414164371814629418) (lf 8634112179769926238370) (lf 3473779)) (node (lf 5570224147) (lf 12175328511995280900106) (lf 62129722712109) (lf 102265050841116)) (node (lf 6862900449933387776138) (lf 102158438002440724053245970) (lf 9298262528114529304756) (lf 15369355310)) (node (lf 15637749927) (lf 999920078253867210) (lf 3522863) (lf 136354475212896))) (node (node (lf 40133852274697) (lf 138550948823196) (lf 1612345848116297766) (lf 3473789)) (node (lf 1237015) (lf 7315496973) (lf 16040943791) (lf 95668115193886)) (node (lf 86441664369572064459407374) (lf 16443416787) (lf 1711438235534524524) (lf 131953878499386)) (node (lf 1360121175480811558) (lf 68725718556701) (lf 3162439) (lf 131957099724906))) (node (node (lf 11476885643) (lf 1745091) (lf 66528037642313) (lf 9664380944)) (node (lf 31337759301641) (lf 1071978771065127054) (lf 1666395641519816786) (lf 11678277678)) (node (lf 53328528777233) (lf 53332287348821) (lf 8658034801) (lf 16107044931)) (node (lf 1974417) (lf 1826911) (lf 3391835) (lf 1974417))) (node (node (lf 9731956871) (lf 1035937878814244998) (lf 1630362445917470794) (lf 10201096216)) (node (lf 32437673615371) (lf 16175079633) (lf 68727329415221) (lf 15704342563)) (node (lf 1876149) (lf 136904298930329) (lf 3522841) (lf 16912449622)) (node (lf 7852204085) (lf 106390194929471084095537232) (lf 3424615) (lf 7852204085)))) (node (node (node (lf 4764852231) (lf 11584834533905444192282) (lf 827491) (lf 3252619)) (node (lf 10403094675) (lf 15772377291) (lf 139104396091627) (lf 119857237147676)) (node (lf 10478164982626875818004) (lf 133605361344659) (lf 13872528070710125199448) (lf 133052584837166)) (node (lf 32438747488267) (lf 999919527894007962) (lf 3359035) (lf 15705350250))) (node (node (lf 1006739467) (lf 1597507) (lf 128108608413863) (lf 3408255)) (node (lf 47830836387863) (lf 14832771277) (lf 1974385) (lf 10603905054)) (node (lf 122056462254230) (lf 14564368533) (lf 16980549853) (lf 704579)) (node (lf 11745452199) (lf 139103322218715) (lf 3260747) (lf 133057014022256))) (node (node (lf 15944059559947) (lf 1745101) (lf 132506789404841) (lf 126453501706256)) (node (lf 84122707067016) (lf 53331750395921) (lf 134706483716275) (lf 1335363)) (node (lf 417827) (lf 66526426882121) (lf 3227907) (lf 16644595832)) (node (lf 11289920812058490978322) (lf 6376087639) (lf 3318163) (lf 11289920812058490978322))) (node (node (lf 11745222795) (lf 14564270279) (lf 130307900334283) (lf 123155503644696)) (node (lf 87421711769747) (lf 123709085556881) (lf 112434676543674628493180980) (lf 16241680498)) (node (lf 11745435815) (lf 1117012018828214424) (lf 3359007) (lf 126458467762266)) (node (lf 1482901) (lf 106390194929469984315408416) (lf 3457387) (lf 1482901))))) (node (node (node (node (lf 1204359) (lf 1458326) (lf 123709958062288) (lf 3457393)) (node (lf 10035172900632860393480) (lf 15638143177) (lf 8781713157805590528170) (lf 131951596797976)) (node (lf 120409073885339) (lf 50033618231379) (lf 139104664576213) (lf 102266258800686)) (node (lf 15503581351) (lf 12765570287955625000986) (lf 3522847) (lf 138553095848026))) (node (node (lf 10134610055) (lf 1532085) (lf 1908965) (lf 3473785)) (node (lf 14161207443) (lf 1679437) (lf 1135039063399366860) (lf 128653330300956)) (node (lf 1302559) (lf 6241820755) (lf 16712106216) (lf 12482953274)) (node (lf 129204361715851) (lf 68725718605909) (lf 3350935) (lf 16912449637))) (node (node (lf 5033385995) (lf 1630403) (lf 1044962122311188646) (lf 83572547584016)) (node (lf 87421443301511) (lf 16040730767) (lf 1657395039200673872) (lf 126454441230366)) (node (lf 18144022470673) (lf 48934106587159) (lf 778303) (lf 15033983072)) (node (lf 16040452239) (lf 123709890928797) (lf 3359063) (lf 138555109113976))) (node (node (lf 17043571204107) (lf 56630687899719) (lf 136904835670185) (lf 138548129792016)) (node (lf 17044376608787) (lf 62128917192721) (lf 1099011914909499570) (lf 14631067738)) (node (lf 1859747) (lf 66526963769369) (lf 3482023) (lf 827478)) (node (lf 16308986035) (lf 15101321375) (lf 3490145) (lf 16308986035)))) (node (node (node (lf 1335435) (lf 66524279021593) (lf 106993846205060452603936802) (lf 3359091)) (node (lf 14026940559) (lf 58829979623499) (lf 1941613) (lf 86871887822876)) (node (lf 120407194820747) (lf 63227757748243) (lf 139104933028021) (lf 119858445107246)) (node (lf 3825541159) (lf 121510733439131) (lf 3359023) (lf 128657893703776))) (node (node (lf 13355901063) (lf 1482909) (lf 57731273482311) (lf 3391869)) (node (lf 15944596496403) (lf 6241787981) (lf 16175194287) (lf 138548935098396)) (node (lf 86441664369572614550798358) (lf 7852433429) (lf 2072701) (lf 15369453626)) (node (lf 7315234859) (lf 53332555767837) (lf 3260741) (lf 133056342933606))) (node (node (lf 10403045515) (lf 630857) (lf 62129454243913) (lf 95667175669776)) (node (lf 10671546503) (lf 999913480043151502) (lf 1085498367919587536) (lf 136350046027806)) (node (lf 53328528793617) (lf 12617996333166656798742) (lf 8658067577) (lf 15436636262)) (node (lf 1974447) (lf 139103053717661) (lf 3490135) (lf 1974447))) (node (node (lf 87420906365067) (lf 15503794375) (lf 1925227) (lf 10939990040)) (node (lf 50031738724379) (lf 15101206729) (lf 66528306159701) (lf 1876131)) (node (lf 1482915) (lf 136903762026649) (lf 3244301) (lf 16107044950)) (node (lf 1482805) (lf 1843297) (lf 3309923) (lf 1482805)))) (node (node (node (lf 873787397950750854) (lf 1414164371814629402) (lf 8929260084949279064226) (lf 3506547)) (node (lf 5570256915) (lf 14698520779) (lf 68726792478765) (lf 10469531676)) (node (lf 8043492070650799079562) (lf 102158438020455122562727954) (lf 9298276040562678857908) (lf 126455514972206)) (node (lf 1384585) (lf 8191345281055680184474) (lf 3277107) (lf 138553498501216))) (node (node (lf 92919001325703) (lf 4228341807) (lf 1612345848116068390) (lf 3506557)) (node (lf 17044108140563) (lf 14027432139) (lf 1958119) (lf 102265185058846)) (node (lf 87421577519247) (lf 14295916693) (lf 1711438235534524508) (lf 133053390143546)) (node (lf 1360121175480811534) (lf 68725718491165) (lf 3211591) (lf 133056611369066))) (node (node (lf 13624369291) (lf 1679561) (lf 66528037642281) (lf 119856431841296)) (node (lf 48929945346057) (lf 1071978770662473870) (lf 1666395641519816754) (lf 12482723875)) (node (lf 53328528744465) (lf 53332287348809) (lf 8658034785) (lf 16107724912)) (node (lf 131953073651856) (lf 6510338139) (lf 3440987) (lf 131953073651856))) (node (node (lf 10671497359) (lf 1646665) (lf 1630362445917470762) (lf 13087473688)) (node (lf 50029859659787) (lf 15101206673) (lf 68727597867093) (lf 15704809578)) (node (lf 125356406538402) (lf 136903761928345) (lf 3326235) (lf 123159932829786)) (node (lf 1482931) (lf 106390194929471084095537184) (lf 3457383) (lf 1482931)))) (node (node (node (lf 4764917767) (lf 12550824107) (lf 860261) (lf 3375481)) (node (lf 12013707411) (lf 14698504331) (lf 132507057873101) (lf 123155772080156)) (node (lf 10478164982626875817996) (lf 981901281160872082) (lf 13872528070710125068344) (lf 136351119769646)) (node (lf 58827831894059) (lf 1810525) (lf 3391803) (lf 16108003440))) (node (node (lf 2885787659) (lf 581699) (lf 131407143526567) (lf 3441023)) (node (lf 47830836371475) (lf 15906513101) (lf 62129722695761) (lf 119857371365406)) (node (lf 122056462254222) (lf 16443482325) (lf 16980484317) (lf 1597526)) (node (lf 11745452175) (lf 123709890977949) (lf 3342667) (lf 136355548954736))) (node (node (lf 24740957921293) (lf 1876173) (lf 136904835915977) (lf 128652524994576)) (node (lf 118757524684948) (lf 62127843418129) (lf 134706483585203) (lf 1597603)) (node (lf 811043) (lf 66526426882073) (lf 3260675) (lf 16912449603)) (node (lf 12550840499) (lf 6376087583) (lf 3375457) (lf 12550840499))) (node (node (lf 96217938911367) (lf 15638012103) (lf 130307900334251) (lf 10201374744)) (node (lf 87421711769739) (lf 132506252353737) (lf 112434676557187076642734132) (lf 16643981347)) (node (lf 11342766215) (lf 1794139) (lf 3408159) (lf 128657491050586)) (node (lf 2007221) (lf 123710025212113) (lf 3285391) (lf 2007221))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2611f82450865 0x56e0ad815f0869 0x17c23e5c28104c5 0x18ec2be47cd8c76) (w 0x1e3422687948afb 0x1f4631286228f9f 0x1f4e31186250c09 0x104c22147d5898e)) (q (w 0x163e31d858e8faf 0x14723ecc6250bc5 0x15f42ef47db889a 0x15223efc1330fbb) (w 0x177a3f0c56d0c72 0x18ec31c47e38c76 0x1f9e2a485df0fcb 0x18ec2ce47e987f6))) (q (q (w 0x1eb4173865c8fd7 0x17de2b385f68fdb 0x15243f2c7e50c3d 0x1fc614e83948fdf) (w 0x1f2a3f9c19508d9 0x18ec30042b7856e 0x161a3fac6390f97 0x79c10347f78ad6)) (q (w 0x1fee2c786008ff3 0x1ff63c083a50d51 0x19123ffc6430a91 0x20062c385490ad6) (w 0xb52401c26505ad 0x2d4103480584ca 0xb9c0ab83fa900f 0xf5c1ec87629013)))) (q (q (q (w 0x1d941ee87769017 0x3e4098480b9016 0x203e0cf81b6901b 0x20460b281eb002d) (w 0x204e2a784f90a69 0x50240ac7cb0be1 0x1274267481787ce 0x101419882b69033)) (q (w 0xf8c1cd83990806 0x207628084e49037 0x207e31786310bc1 0x5a410c085027d) (w 0x18b2411c73f0dc6 0x17a42f348258ada 0x1e941ba852c904f 0x101a414c4270856))) (q (q (w 0x1f741fc482b85fe 0x20be1ee86be905b 0x177c418c63b0ba5 0x20d6318859e9067) (w 0x1b9c00b48378afe 0x20c431648398e86 0x1e1c1ee87749077 0x1c143b08016907b)) (q (w 0x1bac3a38016907f 0x1c9436c80168dd7 0x9442b185b28db3 0xbbc13148418b1a) (w 0x101c1e483c51087 0xeec42148458806 0x211e31f85489087 0xf24424c2e90809))))) (q (q (q (q (w 0xdcc1b682631097 0x98a426c3e5108a 0xe6a1e4c3c9078a 0x20e2427c3c3052e) (w 0x159c2c9485180f6 0x214e03d86ea8b27 0x1cfc371807b002d 0x18b242ac85307b2)) (q (w 0xba4131458f8b1e 0x1b441f0877490af 0x4400a811490b3 0x1da41ee877a802b) (w 0x2176377801690b7 0x43c00b485f84c6 0x92c1ca48618216 0x76410b48638492))) (q (q (w 0x10a4215854090cb 0x21a631285ca90cf 0x21b61a7886b8b02 0x372437c63b0b8d) (w 0x15ac2ca48718192 0xf0e1e182628b2b 0x18ba439c86f0bbd 0x15a42c248758c62)) (q (w 0x16160ca81768ad3 0x89c43bc1cb02ed 0x1c9c3b486e30e1a 0x1cbc426873a90f3) (w 0x1ec09f487b8e4a 0x1ea4382817690fb 0x21fe433881a8e0b 0x220638281cb0e41)))) (q (q (q (w 0x220e3b486e302ed 0x1632442c5ab04a1 0x4f22b1c16b0ac6 0x14a2061c1090186) (w 0xf64360458d8a02 0x14142c2488787c2 0x584294852b0856 0x43408488388b0b)) (q (w 0x42400b48898222 0xfb40a1488b821a 0x12ec2a6488d810a 0xff640f83fc911f) (w 0x1212448c50109c5 0xf942a648938826 0x225e31885d4912b 0x73c3e048998b92))) (q (q (w 0x153c3ca489b8e42 0x155c367489d8aa6 0x15643ca489f8d82 0x17dc2e648a18aaa) (w 0x5da2e6c34f086e 0x14a429581ff0332 0x228e15c84048bef 0x22960b081650409)) (q (w 0x14641ba88290bee 0xd0409180b29053 0xf84386412383fa 0x91c13a43418d6a) (w 0x1b141f08768914f 0x92415c82629153 0x812455c405059a 0x21dc0e288ad83ee)))))) (q (q (q (q (q (w 0x21b409948af914a 0x48a458c6b50e1a 0x384201809b8136 0x8e4383412381c6) (w 0x8dc35b48b38d6a 0x21da459c8b30476 0x21de4528187115a 0x7f404e81210165)) (q (w 0x21c4091813d067a 0x1af2090c3e70192 0xf7c3b14123905e 0xe52091c12307c2) (w 0xf8439f482f853e 0x61c0e448a58d76 0xb4c13a8059116b 0x22de03e84bb05aa))) (q (q (w 0x22e6123824d0891 0x1b2c21bc44d086d 0xf843b948bb8d8e 0x205426348bd8d9e) (w 0x1b1c365844d1176 0x1b543858016902b 0x1d941ed86bc9177 0x10343644887910e)) (q (w 0x10343c748bf8d9a 0x230e0fc80b29183 0x1dda40ac8150d9d 0x1382462c69f01da) (w 0x62a463c4250856 0x3ac35248c982c2 0x190a465c7310d8e 0x200409946438bd2)))) (q (q (q (w 0x1e442ab87be919b 0x10ac29348a19142 0x79410348cf884e 0x181a469c0c511a3) (w 0xd6438f46078ace 0xeac3bb48d58e1a 0x129a46bc69f0f2e 0xc0a46cc429057e)) (q (w 0x17e246dc25904ba 0x237e30f88dd8c76 0x184a470c19f0431 0x1f2c2fc46138c4a) (w 0x18ec30745f98986 0x237646e862c8f97 0x1292307c8250c1d 0x18a42ad44a58852))) (q (q (w 0x5ac00185890ab7 0x209604088528b13 0x1842471c4ed0d9d 0x18c42f948e58c62) (w 0xcf405945f38c22 0x37407082270c23 0xa26144803891cf 0x229a471c8e30da1)) (q (w 0x33400b48e984f6 0x21d430148eb819e 0x23be08586ea91db 0x23a616b88e905a5) (w 0x23c639c819f0e3d 0x1692479c2f104c5 0x109420b456b8ad6 0x1fac316441782ce))))) (q (q (q (q (w 0x23d604081408b4b 0xb5a47bc3b30a65 0xb9c26348f9853a 0x23f6275854091f7) (w 0x1b2a1e1c3c10785 0x18242fe48ff839e 0x17ee31885fa8c13 0x6da480c56b0429)) (q (w 0x92c1ce47fb8ff6 0x18a42e049038492 0x16ea482c5ab0b83 0xa4c2d585bb8c52) (w 0xee4421490784a2 0x242620184071087 0x22ea485c2f50801 0x14e2486c081010a))) (q (q (w 0x764103490f8922 0x244e28b84e29223 0x17d248ac4910989 0xeec13149178c4a) (w 0x246e19c82629233 0x247604284bb05a5 0xc60148031059d 0x11ae267819908d5)) (q (w 0x82a48fc37104c5 0x10c423b492183b2 0x16442fe84c3036a 0x15b42b285670c02) (w 0x8642ce859f0b42 0x67c2a385430922 0x1596225852a8863 0x7222b3c1990a55)))) (q (q (q (w 0xbc1674591834e 0x23aa2cec861026e 0xbc430813f00f6 0x1cbc21887148b3f) (w 0x1e7c3cc87a90f3a 0x12ec25982630b43 0xb5c17782f5096e 0x39408881370b3a)) (q (w 0xef41dd859f073a 0x217a2cec3d5072a 0x4dc1dd82cf05de 0x215a2cfc39d072a) (w 0x9f42cf45fd85de 0x101420383bb10be 0x3c00986ef0bfa 0x16761ea859d0012))) (q (q (w 0x167e16781370739 0x1c2c42bc4310ea5 0x12dc25d84b30e9e 0xef439282d70ec2) (w 0xe540728111026e 0x167c17a8757073a 0xe5209bc3d5048e 0xf5409b859d0772)) (q (w 0xe541de8234826f 0x404088886102de 0x1d3c42b87568b3b 0x167e25b84ad0966) (w 0x12440db858f0a71 0x163e2a38543033e 0x163c3a988d90905 0x167c16682f50eae))))))) (q (q (q (q (q (q (w 0xe541cf83bd0ec2 0x1c94126824707aa 0x42c08888bb0b3a 0x204042807b01ca) (w 0x4dc40b813d00ca 0x1dc167413787aa 0x21416b458f85ee 0xf7439f459d8976)) (q (w 0xf74411459f8e86 0x2a410348579072 0x23ae066813d10c3 0x19be33b866f002d) (w 0x16aa33bc17103ad 0x156e12880030ab6 0x2c405780350066 0xce0a880d901b6))) (q (q (w 0xd625c84b50829 0x2be29e81ff0a2d 0x98a06cc16d002d 0x1bc09f40db85fe) (w 0x205c014820882db 0x24960f3820a9247 0x249e20382bd0805 0x24a612b825d06fa)) (q (w 0x24ae03d808110ad 0xbbc203827d059d 0xcec2518540925b 0x2114174892f84c6) (w 0xb3c218883d0792 0x15c393892d04ea 0x167c42d80171116 0xf54495813f01ca)))) (q (q (q (w 0x1c34259876d0dc6 0x1dbc25b876b0976 0xb1445146e3895a 0x1b8a451c4b3054a) (w 0x1b8e4958817019e 0x10c439480cf1111 0x39440b8845107a 0x1c3c1ea892b027e)) (q (w 0x1dfc25687810976 0x12dc37183dd0efa 0x10c642d84b30b3e 0x7b421a81790409) (w 0x33c2b6888b0be2 0x1e0c263840d0c02 0x19dc3c284e1089a 0xbdc1b583310676))) (q (q (w 0x4fc2a182d90bfa 0x12ec495881707aa 0x1df43bf84ad0f02 0x1b8c1ee86e7082a) (w 0x216c259859f096e 0x9d416744318862 0x15b641c8057125a 0x1401788a3059d)) (q (w 0x1b8c1ee84310ada 0xf54495813f102e 0xf54475859f096e 0x15b6066813c8863) (w 0x10c41ea859f8216 0x1b8e0f382248be3 0x100a373c84102d5 0x150241ec4050502))))) (q (q (q (q (w 0x6640eb48418676 0x1bbc1b8891290b7 0x5c42f816502ce 0xcc419083bd0776) (w 0x4dc20284070496 0xb1c03d80810cee 0x12ec25680770596 0xb1e2f8843107aa)) (q (w 0xb2e1c8838f026d 0xcc42fe88670b41 0x101420182c5026e 0x12b425982cb10c6) (w 0x44407284b70976 0x10c41ea82c7027e 0x1c341ee870e826f 0xb2e2128414858f))) (q (q (w 0x4f21c7c2e707f5 0x17a4305439187ce 0x10c619f84e0882b 0x1b8a2d0c3190732) (w 0x12c444945f18352 0x217e3ee83f68ddf 0xae41cc488b825e 0x2f40974893873a)) (q (w 0x79c27448a387c2 0x24ae0f082069227 0x1012496c6310afd 0x1f9428f493185fa) (w 0xfda3f2c4ed0a92 0x225c31e49338fce 0xe8c2a48385126b 0x86249bc3d70aa6)))) (q (q (q (w 0x11d241bc8a3106e 0x21cc1fd49398922 0x8e4097493b869e 0x24b42ea493d81f2) (w 0x3e41c4893d0bab 0xc34183855a925b 0xdcc1b68262927f 0x247e1b5891e9283)) (q (w 0xfea06dc2fb01b5 0x3ac09742fb8fba 0x21b24a2c2391287 0x21b645180bd06b6) (w 0x251e32381470cd1 0x252625d81910391 0x252e02b804f05a5 0x25361c3883307ed))) (q (q (w 0xa542b085a70b7d 0x10542f345bf8006 0x25460f384e2929f 0x254e22782e10981) (w 0x5da4aac101027d 0x8c4253495783c6 0x1c824acc1d502ee 0x153c4adc71b093a)) (q (w 0x1f641fb495d8aaa 0x19416845cb8b96 0xf5449d88b105b2 0x1c4438683ed0a96) (w 0x1fdc45147d987ca 0x1a4c1fd80ed0bd6 0x16c168806305b2 0x1c342a583d500e2)))))) (q (q (q (q (q (w 0x1c440a683e90e1e 0x16e1f686b507ca 0x179c22684150981 0xb6417c83fb0e36) (w 0x152c1ea807105a2 0x18e1f287110e2e 0x10561a6886b0265 0xb74168893f00ca)) (q (w 0x21ae2a583d505b2 0x22c62ac855312b5 0x236217dc2fb025d 0xe9449948d98466) (w 0x1ad407f869292b7 0x11124afc14d02a6 0x129c22ec18108ba 0x1384285850702ee))) (q (q (w 0x97438a86d50826 0x200409749618a96 0x99c134886a92c7 0x21b417d864f10d7) (w 0x19c405e805b029a 0x11fc294835306de 0x1b4c384850309c2 0x1c5c01d83d50e26)) (q (w 0xfb435a83e90e1e 0xfea02dc3e50e22 0x18ec12885df05c6 0x152449986390742) (w 0xc2b085a70b66 0x1b4c38480c1017e 0x21ac17d486d8e26 0x18c327886d0fb2)))) (q (q (q (w 0x123c38986d30e12 0x1c4438b803b07aa 0xfb435a80f907ca 0x25623ecc3e90e1e) (w 0x1f640a7864f03a2 0x3e402d871f11aa 0x1c3c35a88b30e22 0x1b541f483ed07ca)) (q (w 0x1c34191825d0e2a 0x24ca02dc5f10e0e 0x644464486b873e 0x25960a4869290db) (w 0x2584385827500b5 0x257c05e82fa80b7 0xd4c1b788b30ce2 0x140c272852903ce))) (q (q (w 0xbee35a80e507aa 0x79c38388b30fb1 0xe8c29984eb09ca 0x12742f487210c6e) (w 0x18c1fd83030bce 0xf54191825d091e 0x1c441f4870f07da 0x2362031c2d907ca)) (q (w 0x524327869305f2 0x1c7c46a8063029e 0x1ad438882d905f6 0x152c1f683e505a2) (w 0x5da031c04f0e1a 0x18c02d42f983a6 0x16e4b0870b04ea 0x14a448f88b10e21))))) (q (q (q (q (w 0x18e4ae871f0a06 0x974385871500b6 0xbee0a6867080b7 0x173a02dc2a100b5) (w 0x24f2181c5490c86 0x18f42a446439002 0x22c61d989328fb3 0x13a424688110355)) (q (w 0x1c5403148d98a96 0x812031c25d0e16 0x236420981e910da 0x1b54385805b002e) (w 0x1b540f4801691b3 0x2364385847d09d2 0x22cc321405b80b6 0x1a4a23ec6b50e0e))) (q (q (w 0xe8c1d28721045a 0x894114811691b3 0x1448981e708fe 0x18c43ec447f800e) (w 0x2586299895f8c5e 0x13ac28387210746 0x25a60bf820892cf 0x5da4b5c3a31265)) (q (w 0x1b5423e80b512d2 0x25a44ac447d8e2a 0x53c338864f0196 0x13940f1847d029a) (w 0x1b5423f88b312ce 0xf5412e848f0e2a 0xf9438886b50e1e 0x18f223ec3e907da)))) (q (q (q (w 0x94223fc62f0c62 0xb410245b38b66 0x25964b283f692b3 0x16e031847d00b5) (w 0x14a2031c4b30a99 0x22cc2a4447d86d6 0x16e02d806292cf 0x1f8e31c87e307e9)) (q (w 0x14e24b6c5e90b9d 0x204223fc54908fe 0xcec20148118352 0x15ac322496f867e) (w 0x25ce2a4821d12e3 0x11343ed87d30981 0x1ad24bac7170e36 0x14c09f4977827a))) (q (q (w 0xb4c01582cc92f3 0x25ee0c084448057 0x11f62a9847d0e21 0x9d24bec0770d69) (w 0x4c24bfc2cd0056 0xb9c0a783f90fba 0x1ad4459864f01f2 0x19400b807b00e2)) (q (w 0x1c2c36a82d30056 0xb424c0c70707ae 0x14028854b04ea 0x22cc23f42758356) (w 0xe8c1eb855107da 0x127c38d848f03ce 0x16c13184a10e42 0x260e03187150e16)))))))) (q (q (q (q (q (q (q (w 0x5242c2835307ed 0x145c1148693040a 0x1ad42a488b3044e 0x18f42f0871507da) (w 0x13ac299862f0c62 0xe8c031898309ca 0x1c6c2a8848f07ae 0x98c2508721093e)) (q (w 0x18f638a870b00b6 0x260e02888110355 0xafc31e84050e21 0x1c5438582630582) (w 0x1fbc3ed498580b6 0x81c01688c88fdf 0x79c4594987840a 0x1c441f289849313))) (q (q (w 0xfa41ca463d8c7a 0xb0415d863d0e1e 0x1c54385805b04c6 0x18f6230897a80b7) (w 0x14a2419c83307f1 0x26161318331066a 0x1ad24c5c4a90a99 0x15224c6c64f029e)) (q (w 0x18a42d547f58fea 0x100a2d5c2510bda 0x81a4c7c3310666 0x1fe4459499189be) (w 0x52409286929327 0x23542758528932b 0x18b4499853306a6 0x152431c863b132a)))) (q (q (q (w 0x29c05580a11326 0x1c3c18f86b50746 0x123c38583e907da 0x156403183d500b6) (w 0xb0c160825d0e36 0x129a050c4a10e42 0x18624c9c7150a5e 0x94427e85b10bba)) (q (w 0x147429082db03ea 0x180430f89530982 0x22ca4cbc44d0ab2 0x18e42a489998456) (w 0x264c39089970c76 0x14a438f88d507da 0x98c1918331066a 0x1c4c38485590142))) (q (q (w 0x123c268870b0e2a 0x18c1ea871700b6 0xf9438840a18e36 0x28603180a10647) (w 0x26124c9c3310a51 0x1c5438580a1093e 0x754327498580b6 0x21a41a64997829e)) (q (w 0x25341fb812d0bc6 0x1ad2096c9971266 0x2354096899787da 0xf5418283a3130a) (w 0x1c8418c870f00c6 0x127c131870d093a 0x16c38a870b0142 0x1c442658408930b))))) (q (q (q (q (w 0x98c1998331130a 0x1c5438580a1093e 0x14a438f44cb80b6 0xcc419a84cb12ba) (w 0x1c54050849f04c6 0x81a050c05b0e16 0x12c42a644cb814e 0x14aa4cdc0a1130b)) (q (w 0x78c271499d88c2 0x18f40bb899f8a0a 0x12c420987150daa 0x264c13149a18142) (w 0xb4a4c9c4a10a02 0x394327899512fa 0xfd41fb838705ce 0x18c431d85e10ba6))) (q (q (w 0x804299862f0c5a 0xf5c38a84eb0a2e 0xc7a100c7210746 0x1c2c10084e3015a) (w 0x104c258837f060a 0x12c4209897a8403 0xb0c46a82008ba7 0xaec25082c1057e)) (q (w 0x123c385871504c6 0x268438d80a100b6 0xb642ef83f48403 0x20442e389810c76) (w 0x112413282730696 0x1b544ab85d3032a 0xf5c38d870b0e2a 0xb0e20984b1091a)))) (q (q (q (w 0x60c317c2730891 0xb0c0c1c2a1002e 0x1c34258830512ae 0xc6c19a84e311aa) (w 0x104c4d0805b0402 0x1b5438a870b0142 0x15402681248587 0x6542248273002e)) (q (w 0x12c4209848d0ba6 0x12c420989570306 0x138c16183a50d26 0xc6c19b83350666) (w 0x1c2c38a86d50402 0x60e050841300b6 0x80622187f30891 0x1c8427184eb0a69))) (q (q (w 0x98c18f84a1015a 0x16c247870b0e2a 0xb0e1bf80a10826 0x66c38380f90431) (w 0x1ad44cc848d1022 0x1c2c1f682c904e6 0x138c25384b10826 0x168c161825d066a)) (q (w 0x173c31d85e90c5a 0x1c3446a834b0b8e 0x16c18283d70306 0x12c44d0820104ca) (w 0x60e38a80a10826 0xe6c02a802b002d 0x123415f82c1063a 0x12c418c82630576)))))) (q (q (q (q (q (w 0x60c38783e90826 0x28402d870b0daa 0xf944cd41838e2a 0x14920c1c1830e22) (w 0x2354096420188b2 0xf9435a87110746 0xb1c100898507da 0xcc419a870f0e1a)) (q (w 0x127c39082630632 0x1c2c38a8183093a 0x4b6050805b060a 0x247c13183350a49) (w 0x1c6c388849f08b2 0x264c39085510aa6 0x284096895d0e3e 0x16e02d870b0e2a))) (q (q (w 0x872050c5010a81 0x244410e412d81f2 0xfd41a985f68307 0x152431c863b0bbe) (w 0x80638a86d50746 0x282161c1491265 0x156439087110792 0xb1e38587150aa2)) (q (w 0x12cc2fe829912fd 0x65423442c984c6 0x14da2e3c52b0887 0x10122e7c52909d6) (w 0xd4c20145d385b2 0x18c60f184e48bef 0x13ac29347f38a0a 0x112c25f85331223)))) (q (q (q (w 0x31417d813292af 0x5c0f4820b016a 0xb44032807500e2 0x10cc21a826502f2) (w 0x18b42c385f512ae 0x18ec2d486250c9e 0x191431f82d905ce 0x1b542a482010c72)) (q (w 0x1c441d187170e36 0x234c1bd42018e16 0x8140168585002e 0x22cc0f381a9040e) (w 0x120c244840b0402 0xfb41f282990d6a 0x1c5438582630daa 0xf5402d871b058e))) (q (q (w 0x3e41c441a98a96 0x6a60d480628403 0xb1e1a7887307e9 0x6a417dc3e90e1d) (w 0x87c13a41a980c6 0x139415c82bd0912 0x6a439085010142 0x16c36a80630a96)) (q (w 0x6a638a870b04c6 0x131a13ac5b104a1 0x16162f385e90c16 0x13822c3c3df0a91) (w 0x10cc27585b18816 0x189430f85f50fb6 0x155431c863f0c76 0x7ec28b45e7889a))))) (q (q (q (q (w 0x14722fac4e109d2 0xe7c47e463f8faa 0x177c30f83f50fb6 0x260c27247d58aaa) (w 0xb44275887380ea 0x193c30f82ed0fb6 0x179c0a7863b04ca 0x1b542c389330c72)) (q (w 0xe8c14c85550e16 0x5c4016818a8b0f 0x139428b8205040e 0x12242c388b303ce) (w 0x14bc1f682990d6a 0x1c7c38b87150daa 0x193a0c5c54b07aa 0xb9c27582d110e6))) (q (q (w 0x187c3ea87db05b2 0x18e42f3863b04ca 0x12242aa870b0daa 0x179e10f84e48b0f) (w 0x259231cc14907ed 0x18942f1822d11b2 0x179c275851d0c46 0x1ad4244858712ce)) (q (w 0x11342aa83ed0532 0x62c390854b07aa 0x1c7c38d871711aa 0x8b632085488317) (w 0x6a4031818b0645 0x16c38a870b04c6 0x15220c5c06305f6 0x1fcc0bb41a98fc6)))) (q (q (q (w 0x12a417584cf08ca 0x16c38582630316 0x14a22c3c6d50e2a 0x8cc34945e78a0a) (w 0x161c175846a8c77 0x1c54385826300b6 0x15320c5c18b0952 0x2414128446b87d2)) (q (w 0x17662f485d88b0f 0xe72320c91f0a51 0x25c42a447d58226 0x5344c489328fc7) (w 0xfb429483530d6a 0x140c294836f0ce2 0x14a2439c3a307aa 0x21cc27248d386a6))) (q (q (w 0xc8c031818b0a06 0xce4294432380c6 0x236639080a110e7 0x62c281805b0646) (w 0x2364281847c8647 0xc8c17d447d8a06 0x62c02d806308fa 0x1c5c3f7871a85f7)) (q (w 0x11f606481408647 0x14da46cc0cf0281 0x85a47ec3a30c66 0xf142a047e38fc6) (w 0x1c444abc507120b 0x25762a785570e42 0x193c0e881f702ed 0x1c5436a896b029e))))))) (q (q (q (q (q (q (w 0xf3c161869292cb 0x25943908541073e 0x262438888d512ba 0xfb41f2870f0d6a) (w 0x18c1ea84e507d2 0x16c0c582fb0e3e 0x188c31288fc8587 0xbe438b871b0fb6)) (q (w 0x1c4446a83e90e1e 0x142c283872107ca 0x1c5436a82c309d6 0xbec38f895d00c6) (w 0xfe20c5c05b0316 0x24d41c342c38fce 0xce420342f98a92 0x6aa1e7c40505f7))) (q (q (w 0xf8c2a64623843e 0x23f61f2890a8c4b 0x12c424180590c45 0x62c377841309d2) (w 0x133a0c5c6d500b6 0x2b4103462388b2 0x5fc10546d5814e 0x242e4ac82068ddf)) (q (w 0x105a49ac4b31129 0x27c4614417849a 0xb2e0b382ca9187 0xc7a0f6c16503d9) (w 0x10ac289431f8496 0x145621585148a27 0x6aa20cc1670831 0x58c0d641ab82c6)))) (q (q (q (w 0xc861258320835b 0xa9228bc42b0a2d 0x10a425142a58492 0xade12482b68947) (w 0x11b2234c42708d1 0x10a4253446d884e 0x213e1f4884e894f 0x243248ec3ed1239)) (q (w 0xfb42ce490d80f6 0xd60b380348b3b 0x249a057c33f015d 0x15543ed495987ce) (w 0x13f621184fc8fb7 0xa4a14ac2410529 0x108c27f42938482 0x13ee21184fa89ff))) (q (q (w 0xc5a0aec15d03b9 0x90c18941dd8486 0xc5612183148627 0x9aa136c23f04d9) (w 0x57c208426b847e 0x57e0af840e862f 0x20ba207c855110d 0xf7c49e441187d2)) (q (w 0x163e1f2858e905f 0x25a22c8c0790b21 0xfa43f848558196 0x20262ac88088fe3) (w 0xe3a422c3e51089 0x9042df438f8ab2 0x22de00888b68b7f 0x25aa49dc3d91275))))) (q (q (q (q (w 0x90c49f493d87ae 0xb1e1ec82c6927f 0x22aa4a6c3d71299 0x158400148ab87ca) (w 0x15762ae80028ac3 0x5aa001c55f0005 0x16b4128416b8b16 0x9462d782508abf)) (q (w 0x15e22a4c6450a91 0x16a42b945798bd2 0x15d62d485748ae7 0x17b22bdc5a90af5) (w 0x18a42da458b8c52 0x157e315855e8b53 0x16f22aec61d0ab9 0x17fc00145ad8bfe))) (q (q (w 0x9462ff82508007 0x15da13ac5dd04e9 0x169c2cc45778b4e 0x15862d385608b33) (w 0x5a0b0c161002d 0x59c00b416f82de 0x5660ac801682cf 0x5a0b1c163002d)) (q (w 0x1b7400b416582ca 0x16be35980168b4f 0x5a2dac6f3002d 0x1bec00b45bd8dfa) (w 0x17a634880168bbb 0x5a2f6c701002d 0x193400b45ff8dee 0x260048176802f)))) (q (q (q (w 0x5da007c00f02ed 0x1b7c0bb40138026 0xc5e122831682ef 0xc5a0afc24502bd) (w 0x10740af4245883a 0xc5e3a5885c82bf 0x106220ec24d0595 0x109401a4419884a)) (q (w 0x2be21580ae806b 0x5620b3c24d02cd 0x8f42d341598db6 0x5de3a58176847b) (w 0x16ba2c8c4b50b21 0x1d3c2da45a78d76 0x16d63ac85bc8b5f 0x17a22dec7570bb9))) (q (q (w 0x1d742f645dd8d32 0x17b63a985fe8bd3 0x238200bc653002d 0xf7c49645ff846e) (w 0x18a600288b68c3b 0x1382315c5531279 0x24d438582cb12de 0x1c2c38a8263131e)) (q (w 0x193641a82168c8b 0x1382329c0ef042d 0x1a4649a870b0596 0x138a359c5a50a69) (w 0xb2c36dc31f015a 0x240b246dd8e16 0x24d436e46df801e 0x1a46348864504ba)))))) (q (q (q (q (q (w 0xb2c38a884b0be9 0x24d4322825d0e16 0x114422986e68dbb 0xf2c0f3823488a3) (w 0x13a428085051092 0x24d4322870b0596 0x14da229c6910dba 0x1bce3f086dd8c5a)) (q (w 0xc7a37bc7f50989 0x97422984df0996 0x2122229c6910c8a 0x114e22986450776) (w 0x15fa26fc3030695 0xccc21846458c9a 0x138c19a84e88863 0x114e1f284528c9b))) (q (q (w 0x1532348c4b70a99 0x1bf638d86fb8956 0xa92380c1310d69 0xa9616a82cd00a6) (w 0x8b2252c4a5099d 0x1c6438d89390c12 0x114e34884528e9f 0x15823fac4a31209)) (q (w 0x2176060884b817e 0x12c09248b78266 0x1f62025c0ff027e 0xc142d848e1912e) (w 0x114e1f284528b63 0x24c2482c0f9042d 0x124437b492d8796 0x23b429a493d8e36)))) (q (q (q (w 0x4c00488ba92bb 0xc142724965801e 0x4ee05a813a92cf 0x25924b4c0ed1145) (w 0x124423f496b8332 0x25be38c871b08ff 0x25c60f480cd040d 0xa4a4bdc1710469)) (q (w 0x812149c4770092 0xc141cc497d8322 0x260e1a680e51303 0x228a371c1ad0dc5) (w 0x183c299498f9002 0x13b4206849109aa 0x264c03187189327 0x1c3438d87170616))) (q (q (w 0x1c3c1e28721073e 0x1c2c38a82630772 0xbd41ff84530e3a 0xbec13143c58e3e) (w 0xbee1f2870b0e2a 0xd321ffc83b070d 0x2f441dc3871132 0x153244cc30b06be)) (q (w 0xf1417d4993895a 0xf161f2869085f7 0x20c436e42fb85f6 0xcfc43946dd870e) (w 0xbec385871504c6 0x1b7607786dc85f7 0x14dc32984d3070d 0xf9417d840290e7))))) (q (q (q (q (w 0x33c06688ba932b 0x268625384829337 0x1c84276849112e9 0x12cc25b8719125e) (w 0x1c74202854d05b2 0xd4c38d82fb08a6 0x24be1f2870b0e2a 0x1c7a4bac1d9100d)) (q (w 0x1052497c995125e 0x10561af80bd0296 0xf944cac2f50809 0x50217dc92f05f6) (w 0x237c49c492f80e6 0x237e276840d0fb6 0x20161a780651009 0x22ea4d1c0a31175))) (q (q (w 0x26961c9894b0056 0x1b724d3c14b1145 0x13b439046dd8756 0x126c24c86e69353) (w 0x148428d84c68937 0x187c28e86010c3e 0x43c08588ba9357 0x14a4288896a935b)) (q (w 0xbec1b587150a56 0xbee385871504c6 0x2682288c50d0a51 0x3bc439496b853a) (w 0xeac1c348738756 0x7fc28949a181da 0x4840cb81d68a27 0x26c627686f2935f)))) (q (q (q (w 0x15024d9c4910a69 0xe9431d45138a26 0x259638a8964936b 0x161c18a49b78462) (w 0xe061c084d4862b 0x21022c3c1d312c9 0x26e628988418672 0x14da4ddc4910a65)) (q (w 0x52431d49bd89da 0x9fc13d84ce937f 0x1f5e25887d684f7 0x120a4e0c4130be9) (w 0x271625889c38826 0x147429081f509f9 0x78c28484e283eb 0xd3c04a81dc938f))) (q (q (w 0xfac37d49c98696 0x150419a85129397 0x62c13b8250866b 0xd2c4e483050b86) (w 0x94638e87090e26 0x1c2c13183190315 0x8bc4b245138e2a 0x273e0e88964939b)) (q (w 0x274e32789d18462 0xc1427049d582aa 0x26418949d7869a 0x2062189c4d709aa) (w 0xaac23a48198952 0x275431d42ab8566 0x14dc40f83f68567 0x270412c818a8c77))))))))) (q (q (q (q (q (q (q (q (w 0x13b44dd49c18e2a 0x275601388ba9377 0x270c02d8257094d 0x9fc222405b8962) (w 0xecc31c49d98892 0x41c08886930d6a 0x276e416812e8c73 0x277614082871031)) (q (w 0x277e1cd80ab0641 0x23324f0c0db0809 0x26c07149e3817a 0x79c102409b81c2) (w 0x279e1f5854c93cb 0xb0624182c1094d 0x27a61f581010279 0xa3426a853108e9))) (q (q (w 0x4041cc839b060a 0x14c61f583b30d26 0x27524f5c81f0a71 0xe6c09f80a700a6) (w 0xfac08089e90732 0x27a6032813e93ab 0x120a039c07311b1 0x116429549ed893e)) (q (w 0xddc1b7826293df 0x273e11789ce93e3 0xe524f9c5150a51 0x159426049df93be) (w 0x4ca4fac7e10c02 0xe62044c08901ae 0x159421940d78206 0x159628785268207)))) (q (q (q (w 0x112c23184c10e35 0x105a4fbc52b0983 0x184c26a49f98962 0xadc20249fb908e) (w 0x7fc28a49fd93be 0x96412e82fa93ff 0x280e20b84829403 0x98a502c50f0a51)) (q (w 0x1b6c27042bd857a 0x281e0f389868db7 0x25ac160825d13bd 0x25ae0cc84688583) (w 0x2d409480e512ed 0x25b42ec834d070e 0x1534256896e92ef 0x4fa504c72100c6))) (q (q (w 0x1a4c327810100ee 0x5340a981570d6a 0x12602489069417 0x241e299847709e6) (w 0x25fa506c1570ce1 0x1fc24bfc2cd04fa 0x25dc4994a0f8662 0x1c3418589778ffe)) (q (w 0x28461a9871d0e22 0x284e032890d0e01 0x98c50ac29713bd 0xf0e1bb836f0786) (w 0x19c41a98a0b1265 0x1c2c508870f0786 0x282e50487110e2a 0x16fc2dc824f04d9))))) (q (q (q (q (w 0x7c02380930ac2 0xd341a58385070e 0x3944d687008127 0x1941a58305073a) (w 0xb34169802b04ca 0x16e62888262849f 0x1c603a80711175 0x1d644285bb0529)) (q (w 0x135426d81f109fd 0x1436286826289ff 0x241a292c2830a49 0x1c24389874f0922) (w 0x1f642fd87e10c5a 0x13022dfc71b0e32 0x5541fc44c18552 0x764102470185ce))) (q (q (w 0x14a427584d7120f 0x1034225843502f2 0x1c744238613122e 0x1c5c03187190a56) (w 0x40e1a28102935b 0xd1650586911359 0x1312160c29d0581 0x55432749ad929e)) (q (w 0x24e18580929417 0xa84246805105a5 0x10b450140518966 0xce45074a03851a) (w 0x12cc14c89ec941f 0xe6c05589a493db 0x269614e84b30fe2 0x2ac1a58a131005)))) (q (q (q (w 0x1fc41cd830501ca 0x130a401c29d0966 0x9d40c7816b092a 0x13bc2788521086a) (w 0xc8c22682e105b6 0x1b4c38487130e36 0x1f8430f8601081a 0x13be38b8847122e)) (q (w 0x177c46a83f51326 0x1c7438c871f0fc2 0x157e2af85b69423 0x1c4403186911421) (w 0xb9c4e94345868a 0x280c1c245b787ea 0x21bc237830b0126 0x16c41c240939062))) (q (q (w 0x249438345b19272 0x24e600e826c924b 0x28215cc2b91235 0x28614b838d0946) (w 0x284167826509bd 0x2b403889770e1e 0xb2c27084e3060a 0xb64173864f0d22)) (q (w 0x18c38687e707ea 0x1c2c38f8a090a02 0x28638d83450e22 0x25da26fc4eb0db5) (w 0x246e38689c1060a 0x1dc1a780c10d69 0xb34169856104ca 0x16cc2d8828d0522)))))) (q (q (q (q (q (w 0xb6c17084eb0c9e 0xfd429982d905ce 0x18b44b685d90bf6 0x1f64183830d0bbe) (w 0x12444bb87e10ffe 0x1c24389891b0e32 0x12dc390871b0da6 0xa7402d40c18e1a)) (q (w 0x914149874e80b7 0x13dc442858b0b76 0xfd429982db05c2 0x1f642ef862d0bf6) (w 0x16c38c84910fc2 0x1c4c21680c10e1e 0x146438d84d10e12 0x1c441a280a10e42))) (q (q (w 0x63c24d853880b7 0x148420582e1086a 0x18b448b84e107ea 0x13ac27c85df0c3e) (w 0x1f844238305060e 0x1c2438989770646 0x1c6c38b844d0da6 0xb3413282508183)) (q (w 0x25b41fa82d905b6 0x1f843ff84f70bbe 0xa74259871b0646 0x3044b784d10e1e) (w 0x1c44390805b0e1a 0xe6202dc0a1068a 0x177c2db40a18152 0x275a060c71b0fc2)))) (q (q (q (w 0xc8c3ff84eb12da 0x1c44060805a831f 0x22ec15082d280b7 0xb5413884b300e2) (w 0x306259807105e6 0x30416982ed0a25 0x30614e84b300e2 0x1634390806312dd)) (q (w 0x1c7c02d8353068a 0x94428c88d484a3 0x16e4c9871100b6 0x23ca0c5c3310315) (w 0x118c252425185d6 0xa4e256826305e2 0x12744ee884104c5 0xb5c02b813e85a7))) (q (q (w 0x62e0c5837885d7 0x1d20f5c1eb0449 0x273c34940f781ee 0xbb60a781490c9e) (w 0xd4c3f0862d0b9d 0xfa438787210c56 0x18aa178c05b0e22 0x1c8438882f111aa)) (q (w 0xbc602d83e90e1e 0xe141c382a901ed 0x1c4417682f081ef 0xbb602d83ed0d6a) (w 0x177c1fc88e101ed 0x24cc1ab83550fc2 0xc2c384871308de 0x4ac00e835081ef))))) (q (q (q (q (w 0x3cc2d988b70ac2 0xe141c382db0522 0x15a44b685d907f2 0x1ffc1ab83550bbe) (w 0x1c4c38c89330fc2 0x1c6c18586d30e12 0x177a00ec70d01ee 0x16e2049c3f70126)) (q (w 0x1164231841713da 0x177c1fc82d91032 0x235438a870b0fc2 0x1c2424e809306a6) (w 0x24e386871d0da6 0xa3c079c2750c31 0x1764472838509fe 0x1c5c20687ff0fb2))) (q (q (w 0x23541ab835513de 0x1c64499835306b2 0x1c74185801d0126 0x1c342a587090e26) (w 0xfa438783ed0d6a 0x163446a401d8a5e 0x74499809386a6 0x26fc388805b05da)) (q (w 0x16c1f686b505da 0x254c024401d8e22 0x1d3c2fd860708ee 0x1c4c20687d9045a) (w 0x1c6438d84910e12 0xd3c49c88cc8093 0x4c202dc84710d2 0x68407a84790086)))) (q (q (q (w 0x16a442e805a81ef 0xfc417085b3110a 0xb5a02dc3b1075a 0x236c45d807104e6) (w 0x277c20b80ab020a 0x1fc414e82c10736 0xbb61f484b3134a 0x1c1c1a586391301)) (q (w 0x407b85a904da 0xfec170805b110a 0xe7c36987090e26 0x1c3c1f483b1075a) (w 0x1244388801d0746 0x25b42b487e10bbe 0x63ec85fb0ffe 0xd4c1f889f511a9))) (q (q (w 0x1c6402484910002 0xe7c38d870d05da 0xe8c38783b1075a 0x1c4400e83b30d26) (w 0x200a000c7210e3a 0x17ac2ef87f710de 0x269416c871107f6 0x16e1f4801d073e)) (q (w 0xe8c38784ad08d5 0x43908711003a 0x124417386f68003 0xd3207bc7190e36) (w 0x193c4b680770276 0x4041f480f70ffe 0xc1438689cb0e1e 0x4041cd829d0732))))))) (q (q (q (q (q (q (w 0x1ad4387839f07d2 0xe8c1d986930002 0x3de3888721003a 0x1f642fd88e50a61) (w 0xe6c14e8719081a 0xfa41d986930202 0x741d1870f073e 0x272c49e413b8e22)) (q (w 0x4ec38b80f707e2 0x4041cd829d0e32 0xe7c38e80010d6a 0x1c3c1f483b30d26) (w 0x1c4400e87210746 0x93c146874e8003 0xfa421684b7048a 0x3de3ff896d0ad2))) (q (q (w 0x3da06bc31d01ad 0xfec16c82e10b56 0x1c4c38d87e10bbe 0xeb402d86fb0e12) (w 0x438684d10762 0x1c841d1870f07d2 0x130a07bc01d0e22 0xb3c146874f085e)) (q (w 0x1c42e089c904ca 0xe3c170864f110a 0x1c24389871b0922 0x35c26883b1075a) (w 0xe7c1d9869307d2 0xb643ff896d0c02 0x1c643f085df07f6 0xe8c387800100b6)))) (q (q (q (w 0x3dc38b8721003a 0x249209dc7110e1a 0xa435a88b701ea 0x16cc032890d1426) (w 0x2d4132826705aa 0x1c24389834d0696 0x1044b942458da6 0x170c326800303b2)) (q (w 0x9c404a89c904c6 0xb54097813104ca 0x40450987070d6a 0xc141cc80e5020e) (w 0xa5c45d8019048a 0x4ec256824f053e 0x15a44b683fb05b2 0xb2c3f087ff0bbe))) (q (q (w 0x1c2c07b871700b6 0xeb436987090e2a 0x35c38684d10762 0xecc34983e90002) (w 0x1c4439083a30e1e 0x27da001c01d073e 0x1c6c3f084910c02 0xc6438c829304c6)) (q (w 0xe6c1cc829d052e 0xfa439087150e16 0x1584020821881ef 0x15a441a80bf0262) (w 0x643ff87d912c6 0x40438388bb0d6a 0x3dc0728107020a 0xfc446a83570b66))))) (q (q (q (q (w 0x1c3406b800306a6 0x1c3c34983e90002 0xe8c1d983ad0762 0x1b4c38487130e42) (w 0x600e839f0e22 0x72001c96d0c2d 0x43878711136a 0x641f486908033)) (q (w 0x2fe23580188083 0x8ac2b081a10e0d 0x13ac0108313061e 0x12fc2a08433086a) (w 0x170423d8475091e 0xe542d98885051a 0x1c243898305064e 0xaac1bf839f0da6))) (q (q (w 0x3cc27f4021881a 0xb8401084d5065a 0x245c1fd82ab09de 0x211c2ef85fb11ca) (w 0x1c6c20687e10fb2 0x1c4c25984ad0e32 0x14bc00e87110e12 0x1c5c00c83e90002)) (q (w 0x8605f871d0082 0x9d430c810309fd 0x1c3446a835906ae 0xd4c29787090e26) (w 0xaac38b871d081a 0x211c2fd88e5122e 0x12cc38c840d0fb2 0x1c5c010832b017e)))) (q (q (q (w 0x74388871d0082 0xc8c38f40218002 0xe3a07bc4eb0a02 0x1c1a081c2e70b0a) (w 0x213c07282210fc6 0x150427181d90946 0x2fc16584ad01ee 0x1c34020809300b6)) (q (w 0x1c2c00080210032 0x600e839f0e22 0x660a789550d69 0x741d1846b0e1d) (w 0x1c5a010c7210e22 0x12cc25b84ad0092 0xeb41d1871d0042 0x1c4400e87210762))) (q (q (w 0x1c4486898c8083 0x84256893c8093 0x6432780c10e32 0xfa402080d70092) (w 0xe8c1d9870f0d26 0x41f9839f0e42 0xd3200cc711003a 0xc2c1a5401d8616)) (q (w 0x415980188043 0x6644a80018e22 0x15b2020c4ed0645 0x2e42ad404981fa) (w 0xd3400f826709e6 0x19c4185802109aa 0x1c4c1a983750e1a 0x25ba00fc6d30e12)))))) (q (q (q (q (q (w 0x7c02dc401073e 0x25b43098291051e 0x10343ff88470e9e 0x28042fe83e50e3a) (w 0x1c5c38587150002 0x12b42598719096e 0x101a00fc7210032 0xf9400f845306e2)) (q (w 0x1c540008a010bfa 0x1d3a00fc70f0e16 0x103427689bb0702 0x184c38784ad0e36) (w 0x1c7c3ec8875108e 0x1c6425b8717003e 0x1c600c87210966 0x28041a984df0645))) (q (q (w 0x1c2c25b82cb095a 0x7c38f80190966 0x101c00080710e3a 0x450085fd07ca) (w 0x277a00fc70b0e2a 0x1c7a038c91f0776 0x1c2c1a980710082 0x41f28a010e2a)) (q (w 0x10343a7828d003e 0x1c6425b87170e3a 0x6425687210966 0x14ac26085be8083) (w 0x26ec17d871f04ee 0x104200839f0776 0x8b43a788750c0e 0xf9438e840d0fb2)))) (q (q (q (w 0x1c540008a010bfa 0x124425b87170e16 0x12b438d84b30e32 0x7c1bf87210032) (w 0x1ad448688168083 0xc740c780b5017a 0x1c7c2fa870d0ce2 0x1c541a9837106e6)) (q (w 0x1c2c25b82cb1402 0x7c00c84b3095a 0x16c000804108a6 0x1c8400c84b3095a) (w 0x450085fd07ca 0x101200fc70b0e2a 0xf941b880418792 0x1c2c38a8a010bfa))) (q (q (w 0xa9202dc001003e 0x241c26d407184fa 0x10d40bc870d0616 0x245c309840d089a) (w 0x12dc42387190e2e 0x16c38f80190966 0x66387871d0e36 0x28042fe83e50081)) (q (w 0x400f870b0e2a 0x9f44ee82a48083 0x12b4020805b84ae 0x28042fe83e50032) (w 0x7c38587150002 0x1c5450085fd080e 0x6600083e50e16 0x17f41f289350549))))) (q (q (q (q (w 0x95c38587151402 0x400c845304fa 0xb2c07b86da8083 0xd4c02084b3096e) (w 0x6400f8a010e16 0x24d400040418002 0xf9402084068127 0x1c2c38a8a010bfa)) (q (w 0xb4c03840418002 0x1b6a038c4ad04ae 0x9bc13d82cb0a76 0x1c42008093054a) (w 0x114c12b8041095a 0x28042fe83e50032 0x400f870b0e2a 0x1061de84048033))) (q (q (w 0x28042fe801f0032 0x41f2870b0e2a 0x6623289b68003 0x156438d81d3136d) (w 0x14b200fc5530e42 0x640e989650a1e 0x1c600f87108033 0x2049c56b0431)) (q (w 0xcfc294401f803e 0x15444c9871a817f 0x2122060c0010e42 0x35e1b8891f0792) (w 0x7c38887150e16 0x265438d40f78182 0x407b871f0aaa 0x16a07ec01f0e22)))) (q (q (q (w 0xf2407e405b895a 0x155438d82f500b6 0x1c5438580f70e3e 0x30400f87110002) (w 0x1c2c0608715108a 0x81a00fc01f0e22 0xba448f40fd83da 0x1c6c1de8994820b)) (q (w 0x153c2aa87110e42 0x407b871f0aae 0x30400c80f7803e 0x1c4400085590e36) (w 0x4ee1de84028033 0x6407b801f0182 0x153c09d87208033 0x155c38880f7003e))) (q (q (w 0x6600080190e3e 0x6400083e500e1 0x6621d854c8003 0x11a44b281f7040a) (w 0xfda00fc2870332 0x22ca038c3b313d6 0x259411380c187da 0x7c000819901ef)) (q (w 0x4ee19d8514803f 0x2624102418f8a4e 0xb9c4d6838e8343 0x93e0ff8526848b) (w 0x81410480cd03d9 0x126a13dc8b304db 0x13d42798717089e 0x1c642638537130a)))))))) (q (q (q (q (q (q (q (w 0x1784248860710ea 0x5541fb82450bca 0x8a417386930766 0x6440e8827b0c9e) (w 0x1c4c38e8965031a 0x1c6c2a286d30e12 0x412783530e42 0xa3e1d9863a84f7)) (q (w 0xa461d981550c75 0x22ec149c0ff10f9 0x1a4c4b88209019e 0x7440d0864f0522) (w 0x149c27589650322 0x42a2824f04f6 0x7c1a987110e42 0x6441f681a084f7))) (q (q (w 0x4127851512ca 0x7c13d85270676 0x25940c8826c803f 0x9b6114822f1166) (w 0x9ee338807708f9 0x1a4c11489d51165 0xe7c1d183b30e1e 0x3245068244854b)) (q (w 0x6440e882090c9e 0x8a411788b312ca 0x268a155c0010a8a 0x4fc0a082731296) (w 0x1ad425b807705aa 0xb9c0a487170c9e 0x13141fb844d05b2 0x18dc30388270986)))) (q (q (q (w 0x1a4c1d985390c6a 0x18c38c84910556 0x1c441a980010a8a 0x74407b42ab8e3e) (w 0x13b434982910c9e 0x42a2871d04da 0x411480c081ef 0x1c5c20984e284db)) (q (w 0x25943ed81f703fe 0x193c31981d10fa2 0x42a282910a6e 0x25c418f42b38766) (w 0x22cc27283eb0662 0x126a165c22703ee 0x554122818b04ee 0x25940c681d10c9e))) (q (q (w 0x13ac27c84f70596 0x1b4c38487130566 0x1c7c07b80010a8a 0x265a07bc71106a6) (w 0x18dc41383f70292 0x3dc38c84910a72 0x151413686930766 0x3de1a987110002)) (q (w 0x138c0bc840b0869 0x1c6c07b82aa8317 0x126a00fc721003e 0x26f207bc4f909ee) (w 0x9b62f088750a8a 0x9ea13bc47d0ce1 0xb9c24d864f041e 0x131c261852105c2))))) (q (q (q (q (w 0x151436987090e26 0x68438e427b88ae 0x644296871f09da 0x22cc11389650332) (w 0x131a0d0c4eb0002 0xaae2a282e108aa 0xaac07b83ed04f5 0x14a438f84f909ee)) (q (w 0x14dc29c84eb0342 0x178c30388750fa2 0x1c2438985e50bc2 0x68600085450da6) (w 0xfb403b815304ed 0x89c11788b30d26 0xb9c32781d112ca 0x15140d083f707ea))) (q (q (w 0x159c4b241a18002 0x75a13bc52903fe 0x3840a08197011a 0x68413b88d484f7) (w 0x68638d8001054a 0x1c3213bc0ef070d 0x68439042a586b6 0x58200fc01f0e22)) (q (w 0x126a0d0c02d014e 0x1582155c45508ae 0x253207ac0f101ea 0xcc427042b3874a) (w 0xb4e20982cb8676 0xe52176c3391231 0xb52055c39b0156 0x3cc0fa42f1810a)))) (q (q (q (w 0x7d617b840481e7 0x270a179c7d10fb5 0xf7c098430d894e 0x248410e431381da) (w 0xcae0aa868e8647 0x243a19cc52b0d9d 0x264a1a2c5ff0b4a 0x5e40dc435187aa)) (q (w 0xb9c1fe890e8703 0xe562f984d4870b 0xfce2a186070985 0xff648a819f0ff5) (w 0x1f3a217c3f30c69 0x2940b2444f8a56 0xe6c19982bc88c7 0x61c10442bd873a))) (q (q (w 0x58c0b081c888d7 0x91c124859c88eb 0xbae03d82ea88f3 0x23ba23dc0630f1d) (w 0x209409f447d821e 0x129644383d50ada 0x129423e808111b1 0x1296405888707aa)) (q (w 0x167c4438081081d 0x103e443880b07aa 0x103c44383d50281 0x1356087813e8983) (w 0xf5426a80cf1045 0x12941ec880b110e 0xf542cf84c1081e 0x3f2207c80b110e)))))) (q (q (q (q (q (w 0x129610488c902e2 0x131a260c8cf0f49 0x157c13544df91da 0x16540da423f847e) (w 0x15742b7806084d7 0x13be29e89fe80c3 0x118a279c5010a4d 0x3344114463819e)) (q (w 0xf5403144f5819e 0xc84199839a89ff 0x5e448343338faa 0x15ac0da82150a27) (w 0x118c102452d8b2a 0x33c43644638412 0x215a298c207040a 0x14ce09180cf019a))) (q (q (w 0xf5420181050809 0x9fc453453b881e 0x103c09b854c84ff 0x15761ea8123026f) (w 0x2fe2fe8105017d 0x229a2afc27d114d 0x141758055116a 0x16222b7c13f0976)) (q (w 0x135a02ec05d00be 0xaec246405f881a 0x3ac35442bb890a 0xfda2c2c7350d96) (w 0x129c24245898766 0xa04292458b8576 0x167648085488a4b 0x15141d288330711)))) (q (q (q (w 0x20a439c45a98a8e 0x16d22d5c6730e56 0x16c63d0800f0012 0x1b7a2dbc1cb0011) (w 0x2436c45b98396 0x5022ddc72f001e 0x25322dfc0c700fe 0xc2c4a645c186b2)) (q (w 0x16ee00985ba8b87 0x169a2f9c3ed11e9 0x4c3628009001e 0x1fc0b745ff8d8a) (w 0xc2c2e0407f80f2 0xe9435745c18a8a 0x42437546178746 0x91231ac72b021a))) (q (q (w 0x19c231cc5470a8a 0x153237bc69302a6 0xe9434a474f8972 0x124431c47d58e56) (w 0x1a741d987868c73 0x13b43db46178c2e 0x199c27686628ff7 0x202e2a3883a9007)) (q (w 0x3722e5c5cb0039 0x31c01b80e10c22 0x18462758966806f 0x206612b825907a5) (w 0x20f230bc61711ad 0xe7c2fb48199032 0xbf418082628bef 0x14a4143844285fb))))) (q (q (q (q (w 0x9642e343018a4e 0x171e18085150676 0x1af2412c44d0985 0x41c1cc48298616) (w 0xf9405f8402820f 0x2fe29186c50d76 0x11da1cac3950865 0xe8c35f4833833e)) (q (w 0x21060c085fe9077 0x141431ec63d0bfd 0x142424c4130962 0x78c31e405187d2) (w 0x104c258884909c6 0x169c028831e8c7b 0x1b6c0ff851680a3 0x12842fa8051063a))) (q (q (w 0x97414c89c5057e 0x1a3a028c4130d8a 0x17442b58653024a 0x23f436083590696) (w 0x1672092c4b1061a 0x49424e86cb0aaa 0x15402686b71166 0x12340cd8811034e)) (q (w 0x48c2d382a1138a 0xc6419b831b0d7e 0x1af425886bb060a 0x19340ec82d30862) (w 0x11742ff404d8826 0x49620984b1061a 0x49415081e90b4d 0x134270850b0a0e)))) (q (q (q (w 0x1b3c02882630c9a 0x1aec139826f0c7a 0x13613284130d8a 0x98a028c1e3040d) (w 0xc32092c49f08b6 0x1424092846d04ae 0x78c271864d0a0a 0x1aec02c89c50bfe)) (q (w 0x12c422481950d8a 0x69e02687d70826 0x13422481a11321 0x1aec0d384130962) (w 0xafe0c485a684df 0x9bc27140ad815a 0x12c422481a7015a 0xafa056c04d0826))) (q (q (w 0x13a2137c44903d2 0x12c40d3826f015a 0x17fa056c04d0826 0x1f5c2248195138e) (w 0x69e2588413009a 0x12140d382bb094d 0x69e2588413015a 0x4942ff81e30c99)) (q (w 0x65436286bb034e 0x121402687d70892 0x1362588413015a 0x2b6167854b05a1) (w 0xd4c092c3590671 0x1e5c2ab87c6834f 0x584102426f913a 0x1ce41af86728577))))))) (q (q (q (q (q (q (w 0x11e42b78474857f 0x205c06680cf0976 0x19bc1af85e8859f 0xb4e257854c85a3) (w 0x1af2167c085059d 0xcfc29486cf06be 0x1aec362866b04c6 0x100c4938239059e)) (q (w 0x22bc2a642cf86a6 0xb3e167825b061b 0xc6e29481ff0bfd 0x19ac35e835f0d9e) (w 0x8e41a982cf07ce 0x4c0b08462859f 0x16dc2ff8177001e 0xc7e467852903fe))) (q (q (w 0xcde3c583590981 0xce61ac835f0cf9 0xce4345835b0f29 0x1d941b386788697) (w 0xd2e1a587730863 0x8e41a982cf063e 0x133423442cf8396 0xc1427444498506)) (q (w 0x117625c88b488b7 0xe5a266c60f0a69 0x7b214dc3bb0536 0x13861048205014a) (w 0x1c32282c4b50a99 0xa0c295871f06be 0xf9c4ac840704c6 0x1c5438583531402)))) (q (q (q (w 0xa0c15287108507 0x84c16788b30ce2 0x2592141c2370a8a 0x37c07081fd032e) (w 0x16e2152c3530192 0x27c0bb8883066e 0x32406f820703f2 0x8dc15281cb06a6)) (q (w 0xa1401c409f8506 0x26c0e581cd054b 0xf9c2df84070806 0x98c1428406859f) (w 0x1c5450089590242 0x27c1f382cf0e16 0xa0c11b854506a6 0x10241f183d2813f))) (q (q (w 0x95c12c8285080e 0x37c07180cb0072 0x17fc117823103fa 0x492142c1cb039a) (w 0x32c01c86bd0516 0x17fc0fe80df01c6 0xa1436081cb039a 0xd6435e412586a6)) (q (w 0xa0a145c6cf050b 0x27c4598239024a 0x8bc2ff409f8426 0x95c4a0882a824b) (w 0xb3e0e985fe8507 0xc2c00e800309b5 0x9fc22482d48007 0xd4c295834a84ff))))) (q (q (q (q (w 0xf4e23c816085ab 0x10262d9806b0ac1 0xd220cc24d0831 0x92c0d04035849a) (w 0xcfe19f84ee8343 0x188a221c4270885 0xce421844498956 0x92612482b88673)) (q (w 0x2552100c3df0401 0x154448a42b987d6 0x136e00986de8863 0x26f2277c3e900c5) (w 0x154448745098a9e 0x15be1ee801c8a17 0xa6a063c0c7125d 0xf7c4d0429b87c6))) (q (q (w 0xf7e1ef880c8b7f 0x16a2e8c14512d1 0x103c00f405b8502 0xa061f682ea803f) (w 0x2262175c8c70be9 0x90c18a45f587ba 0x1d612080748487 0xaf2120c5510689)) (q (w 0x233c18042bd9206 0xde0b880368603 0x1f9218ac5550fdd 0xf9416443458a9e) (w 0x10561f084148593 0x91224dc4210935 0x107c15542458ab2 0xb0625982c08557)))) (q (q (q (w 0x3da148c5530521 0x15641c240f78842 0x108620f8450870b 0x26aa13fc4bb04fd) (w 0x8dc29644518aaa 0x136e0bb84da8a5b 0x821efc23907bd 0x15544dd402187ba)) (q (w 0xde00380368c47 0xff2160c3e90581 0x252413f43fd8aa2 0x1e5c0a486ae84ff) (w 0x16ee39785ba8c7b 0x145e326851709c5 0x45600280070229 0x170a36fc39f0731))) (q (q (w 0x1f5e1d2872f81de 0x1cbe04f85450e5d 0x1c62a3854500e1 0x81a3f2c0cd1255) (w 0x11cc10d47ef83ee 0x7b400388c888e7 0x20460138208901b 0x110a0c5c18b0409)) (q (w 0x149c2928205030e 0xa3a221c1ff03ee 0xc02147c5470a8a 0x1644744525830e) (w 0x1c3c1d2872e9057 0x1a4c388871d0e1a 0x5dc0b0472f846e 0x151c2e64849801e)))))) (q (q (w 0x11144ec846c8b9b 0x1b0431286be88db 0x215e1cf85d28c4b 0x1f1a42ec7e50025) (w 0x195a43ec7b3089a 0xfb44154885874a 0x221e1f2888e9057 0x6aa045c05d0115)) (q (w 0x6ae242848300b2 0x1b9a241c5450a6d 0x47433881f30162 0x193c10481550192) (w 0x26dc34981d10322 0x1c2438986d30466 0x163 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(1,284755831186615783449415794710),(4,125356406538375),(7,125356406538379),(9,125356406538387),(10,878304192523108507),(11,657604719695413264),(12,128108608602279),(14,103367400751576146292432918),(15,1135039062526509102),(16,12618090910408166268998),(21,1071978771065159815),(24,999913480042897543),(25,3122240455364105195389349438561857214248787978),(26,16040878255),(27,761195758670258311),(32,1139534415682822352),(36,122056462278803),(37,8191345248066774139019),(38,1094503917570736158),(40,16308936854),(45,9335137990867651600585),(46,16616688715103144019930474951534026758),(47,13651113095330943262770),(48,1541626551262151097847801211600902),(49,1925342),(56,37782916796574629567397917),(57,122056462180487),(58,32040223946946570214768650),(63,7158151948349799022735),(68,389328223416177169592833030571921693089806),(69,24846642980786600741069597676401655965239625187334),(73,1950092727471652890),(77,121510531637384),(79,5973205051),(80,8191345281055679996051),(85,999920078253801619),(86,114362766901390),(87,16645005533),(88,25944475343754088672953741316245905202960845307930),(95,75264672225069206068248606),(96,122608030171199),(97,999901932285010067),(99,999886538719502471),(107,76473745596118427655413954),(108,873791246241448070),(109,8892357587952331268290),(121,4192714342501109059612010883309064809450373186),(122,123615100291544634567647238),(123,2535600817311215543840439949131810),(126,1089973376485867666),(129,316946806048821131826755272721),(130,9187505493132019638466),(131,8191345281055680061597),(138,837756402579759239),(144,123705729687688),(145,14631026783),(146,92369581219870),(150,94904034426425421198606367),(155,14899470431),(157,1135041812513890484),(172,80273610948643),(173,196819561537571),(174,1378164161628233746),(175,194620672491619),(176,873790146729820294),(177,873792345753075846),(178,873796743799586950),(179,124804368777350),(181,14905419600110310195234),(182,999886538786611339),(183,873797843311214726),(187,13087703208),(193,11585230852322524217370),(197,13208967768687726362727),(199,9298280542513307263156),(208,116009685147786),(211,8560000872274643836958),(212,38689205319407381657550910),(213,8781713157805590397102),(214,128654538793098),(238,12470512453668838203410),(245,1094477525197996179),(246,1089973376486105234),(250,123709958094993),(256,12765561280205473407007),(278,233105055793214),(286,80273610948675),(287,30226318708690562383929350),(288,37783101309053561691562010),(289,282280555275775397087943393298),(290,34156139337734042255884305),(292,1026942225639629000),(295,16712007861),(296,1085492868750647490),(309,1950092726666346534),(310,13023964332520536506431),(311,138555109933185),(314,14942313105852063088706),(315,104575551798932480008347677),(317,72543740504119665218494614),(319,70428415494721391773728902),(320,130855172563083),(321,72846193360510994771099801),(322,711635268088307742),(324,977373487780929670),(325,1116979575516766238),(327,37783211944479808920223773),(328,37783211944483109132804113),(329,122056462278795),(330,1486246156249423882),(333,8302021236950171861131),(338,941344690761965702),(341,2535600816102142132265419658395682),(345,316941969865886788396133883930),(347,1026940026280878283),(348,120407194837134),(349,873796194043773062),(350,68916963058805820916039834),(351,9150422813659485626426),(352,9298249016216605442267),(353,38689205319407381120532512),(355,316941969902780279295553617942),(356,71032878431577794735046850),(357,133605831155925),(359,132503232036894),(360,74959009283906837427200087),(361,16175055023),(362,127558382452825),(373,9298276039463033012434),(374,68917073748282960992862402),(376,8781650092565521096863),(377,15532703509397612847192),(380,38689094629935189986885658),(381,8301953677456122576942),(382,8412728724089973784721),(384,1121530463741853863),(385,188574834868286),(390,15302639791),(393,86441553689108172293513230),(394,36574286196931022201487422),(395,125903880405126),(397,1121515065746636830),(399,1121515066216480798),(400,133055135768722),(401,94906801834354894711373850),(405,5829873742162616893457),(409,599230082477696399194557923467),(410,9335169527061367455955),(411,125909114495063),(412,123155503849561),(415,16443654365),(416,95668115595310),(418,37783396492988639521259576),(421,136354475475033),(424,1974367),(448,1360178900847943694),(450,309519165923789313520106209297),(455,106389641527148872540094481),(456,123705729695894),(458,35063091988392191936053318),(481,5132066197011861538537759328190617),(482,1892577),(484,9335079445721964413122),(487,123709958037712),(489,6457112614357087371398),(495,10551947470165694996494),(505,1914091971288039519),(510,309519165923712735831820460046),(511,14056842373115293614106),(516,136126905203972540194209550650157849239558),(519,1835103),(520,120960977617035),(522,299607786669183913019509448718),(523,16242229475),(524,16242262243),(526,15705358563),(528,2454431560583041301546289728946210),(535,1715933587683737695),(536,1657393389933256784),(539,13208413754460270542886),(545,1121528262637822127),(548,1121528814205984976),(551,70126184048847469897654368),(552,15200662114420969373776),(553,1094498417932353582),(557,133605830836307),(558,127005338452110),(561,106663769268362),(564,1080992019110232232),(565,15503581334),(566,74962256325246109491724454),(569,94904698711882854671204378),(570,71938244391981243870298246),(572,13087662239),(573,123160201347168),(574,8265127720761850642528),(575,38690238422652149052440638),(577,1711436585662906431),(589,2535581007851665260734022372622370),(593,131957302051020),(594,73148498426724169733521542),(595,138554573168844),(608,1876088),(613,14161428627),(614,1670905838888190060),(618,999919524470964363),(621,125356406628520),(623,1715941834356490320),(624,133053390684326),(631,1925339),(633,139104933011688),(634,87421308977238),(637,13724918087124272185396),(638,13724936101522781667380),(639,1925215),(642,15772401839),(644,1711436585998639196),(645,1711436585461702748),(646,76473745672681269380055234),(648,139104932790485),(649,417831),(650,1135041812513849524),(651,9298276039463032750258),(658,1121530463741403303),(662,238048227221546),(664,126455783997599),(665,119856901996639),(669,1121521666306359391),(676,237503102304318),(685,2028448957264014187361744988487686),(686,1785951),(687,126458401448070),(688,15089733908562725388294),(689,15089887040847405711394),(690,139104932921525),(691,16711876777),(692,3514655),(693,3547451),(694,122056462254227),(695,12618090910408166268950),(697,3547409),(698,3547417),(699,3350811),(700,3514653),(701,3547421),(702,3383583),(706,8855274911783164182555),(707,132503232167982),(708,871548477895258300936769241117),(709,9298240007917839073450),(710,139104933011672),(711,1013420980121624721),(712,1058442130840871051),(713,3481903),(714,3547439),(716,3350835),(718,4722789855323438333994),(719,122060488827027),(720,8966135555399117086874),(722,3121467),(723,711649014735487006),(724,240187873635572358946872336410),(725,837735507831504920),(726,3285323),(727,1035908187906162790),(728,1089970077145645170),(729,15052993570294320398402),(730,1089951383434608754),(731,125356406595719),(732,8412589094907325833362),(733,102266662355002),(734,1080944184179867760),(735,12765709898993713274909),(736,2454456317570733495200563322945562),(737,2596433184796295188168745448374298),(739,623997044361407791260415459495),(741,21269980649851854681295169527417667606),(742,257522661258232982507863982102),(743,14020647011082321240156),(744,86441553801714655652192281),(745,123709958094929),(746,2842911),(748,3514715),(750,702641815480746012),(755,136905506881717),(756,1116972981198831736),(758,1053922586415644778),(760,1094503914617913483),(761,10671538311),(762,299616249518986732073845473305),(763,123709957054553),(764,1634877041063854184),(765,3416427),(766,1026944424327389378),(767,98967322083358),(771,3481969),(772,3481963),(775,3121523),(776,133602609111123),(777,3449203),(779,1135030266030686301),(782,27808651491856696322809878),(785,114852565094406983399596124),(786,1071943579175960606),(788,999913479908745355),(789,4612122917624927993888),(791,1071983720075149447),(792,134156727763125),(794,8264857502583775559738),(796,309519165923789311319405232145),(797,316950433269001833483577524256),(798,9298167905236373741599),(799,38690090862213657464078416),(800,9187577552375861838018),(801,316941063171404971189557518358),(802,1292567181875626010),(806,133605831123122),(809,11584965139944509423645),(823,684627416971264024),(827,131953543463056),(840,1892574),(857,1418704259755442284),(874,1728659),(876,837749804301860922),(877,1099011914909565140),(878,316950433268988321034756644893),(879,999919527893614685),(881,8966171564951662182538),(885,1008886590141939808),(887,97867877499015),(889,4722929496601049923646),(891,6420169582762187407393),(893,16175128798),(894,1040453571391127598),(896,871548477452536443168008413201),(898,138550546071676),(919,599230686903586600523621949472),(935,15503966383),(996,196819561537603),(997,3383667),(998,3383655),(999,9150621011627119288416),(1000,3449209),(1001,3088753),(1002,8264979100320718872634),(1003,2596433184796258281169247512297501),(1004,228707009282110),(1005,13872496542763753201752),(1006,2892063),(1007,106691171848117653227094030),(1008,227057741840446),(1009,4722789855323438333978),(1010,12148007059),(1011,194072393007166),(1012,38689205319405182097276960),(1013,3383611),(1014,8855473062466563088465),(1015,1482902),(1016,129207382008018),(1017,136905506832565),(1018,76473561182725834091962572),(1019,3547423),(1020,16308986006),(1021,8929278042715825545322),(1022,8855419025868775497821),(1023,235304079048766),(1024,157788509290558),(1025,9298248963432396005392),(1026,6937173411010628383534143615713295),(1027,1458199),(1028,106389641527148872540037137),(1029,227808473537925018619830550550),(1030,599232499111751435999570624679),(1031,11142315339769518088206),(1032,11141243015),(1033,1711436585998581813),(1034,5030631862443535623144077128941598),(1035,123705729663118),(1036,9298172445126194438300),(1037,8412728728488691384474),(1038,1139547611231568050),(1039,3121505),(1040,122057536037018),(1041,80273610948694),(1042,13577380165530571079783),(1043,3514721),(1044,711631969150722078),(1045,71939572539547299274121350),(1046,86745150360733360006496288),(1047,10551947470165694996502),(1048,3383643),(1049,13355929156955920621615),(1050,3416379),(1051,215420307362765164060998844441),(1052,981864992377716826),(1053,8043492053604476100638),(1054,123709958095049),(1055,1134987379708313724),(1056,1040430481177559070),(1057,8412728729038447321282),(1058,1139536065151566018),(1059,230906032537662),(1060,8412526037914667335814),(1061,1012661248707141040212998701062),(1062,1139536065151385753),(1063,139102919434394),(1064,8043496568752062906458),(1065,8264857497636577525856),(1066,11342651527),(1067,123709957054545),(1068,138549069316191),(1069,131957033123984),(1070,125355601158291),(1071,86745150360733360006561824),(1072,10403102867),(1073,122060556427459),(1074,1414228693446254618),(1075,16980418780),(1076,3449175),(1077,66797874337091978355261472),(1078,126455515504774),(1079,3383639),(1080,87421443276936),(1081,517286693199637728055689100903967705489437),(1082,3416445),(1083,15504015535),(1084,5771837486),(1085,1013412181008416826),(1086,9298276032309361516649),(1087,9335065932174168965274),(1088,138550545711150),(1089,12080971862),(1090,8043428987816261165072),(1091,1843375),(1092,842260551895662682),(1093,21269615559050744104900861743958540310),(1094,96217939001494),(1095,1818799),(1096,1139547611231699122),(1097,999919527894032538),(1098,1949921),(1099,3416411),(1101,138546787516462),(1103,1117015863494451230),(1104,136355549806721),(1105,86441406115155582617075737),(1106,13087522911),(1108,15369224287),(1109,71939498995794525801742534),(1110,1482918),(1111,16040886447),(1112,316950432568012044583183843357),(1113,102266259619903),(1116,130857387450534),(1118,136350046027871),(1119,8929278060856559296542),(1120,8634085096041432768608),(1121,116560246309013),(1122,8265123215508995563547),(1124,1035923583082487942),(1125,8486340030308973068315),(1126,38689094494794762149871630),(1127,2040037),(1128,12550586515),(1129,16712106073),(1133,1080987070167130256),(1134,3121515),(1135,309521584070648513799190675530),(1136,190773858123838),(1137,9298275992726473170974),(1138,3416435),(1139,6899784929231949152392),(1140,8781686129059389620358),(1141,14899470483),(1142,3121521),(1144,9150422825756194070571),(1147,114852675792886373586575389),(1148,8781708647058667782286),(1149,13577380161131920498705),(1151,96217871548446),(1153,122060489121946),(1154,11584965139944509423647),(1155,1359923),(1156,8412728729588203192514),(1157,1458311),(1158,87420973473838),(1160,16712007797),(1161,133605831098555),(1163,3449191),(1166,114362766712991),(1167,9187505493132019597506),(1169,123705729663111),(1172,1117016417545855128),(1174,1013431975707648145),(1176,1013431976714674321),(1177,38689205319407381657403424),(1178,1925345),(1179,4612122917624525439038),(1181,316941969755201819257287737366),(1183,2028466291749516060052333485178886),(1184,8412728726838417309849),(1185,708130114515660456140170567702),(1186,86441664356061815668711446),(1187,5756068777307792465944),(1189,1071978771064774795),(1190,316941969902793790644325449754),(1191,3023201),(1192,134156727894203),(1195,1139544312227045589),(1197,316941969976580766937821478941),(1198,1661898639633449068),(1199,209465555796030),(1200,38690238436163497690366014),(1201,38689094494794762149904406),(1202,98967724818478),(1205,131957033582792),(1206,3514711),(1208,16308756627),(1209,38689094494809606832078874),(1210,417815),(1212,999910728378040459),(1213,138550948733084),(1214,1458345),(1215,71939572769262770536923330),(1217,6937133796325314169927653866561558),(1218,15772475614),(1219,126455783997608),(1221,16175161566),(1223,316941063023831003756406980633),(1225,1974494),(1226,132506252460252),(1228,139099899150399),(1229,783713756471443502),(1230,136904701575337),(1231,136905506963637),(1235,86441406115155032525709329),(1236,9297942706013082640430),(1239,8855450560964926316688),(1240,38690238458685344117915710),(1241,14020102025498824941675),(1243,139099899232302),(1244,9335169527061367455961),(1250,1094504467595583690),(1251,139104530219189),(1254,95668787191854),(1256,139099899043886),(1260,1071983720075436198),(1261,21269615559050743809752956564605714454),(1263,8929224051753676865738),(1264,72846193360510996046315714),(1265,316941063023831003756406972430),(1266,16308986022),(1267,15973703839),(1268,122056462254095),(1272,9187505488733100589209),(1273,9298280542512233480372),(1276,133056947904739),(1277,38689906390261073732845630),(1278,599231896087876840161686528212),(1280,1013427025824710702),(1282,139104932790453),(1283,1094501165839007912),(1285,6420115509326666539037),(1287,129207314882773),(1290,8929224051753676865741)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1247294,get4 s1247294 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1247294 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f409f807b1335 0x39411b82131166 0x124c24a80b107da 0x17ac2bd82131166) (w 0x21d424182370e42 0x131422b84550a36 0xfd42f085e50c0e 0x2c604f85450a8e)) (q (w 0xc2c14689c50e39 0x1a4c07782770712 0xfac386870f0466 0x2c438c84b10a9a) (w 0x22cc28d84830e42 0x177c41882370426 0x131424785e110ea 0x151c1fa85e50c0e))) (q (q (w 0x302058c545013e 0x11cc38c40c18426 0x8dc27e898503e2 0x158c0d7821a83e7) (w 0x18640f984f109a6 0xca415685b304ea 0x1b4c2a382770712 0x6be11b87090e26)) (q (w 0x266c338803b0065 0x193c1048871016a 0x7440cb81910166 0x26dc1e0849311d6) (w 0x12c42a087190462 0x1c2438986d30a9a 0x6ba019c693091e 0xcc38740b381de)))) (q (q (q (w 0x22cc34980c10166 0x17ac2b585750426 0x1c8427585df1062 0x178c3e8851f01ee) (w 0xfd42f28607098a 0x1b4c2a2809f0a8e 0x1c8411982370e12 0x1154058851f01ee)) (q (w 0x8dc38486d308ae 0x181c26285e30fa2 0x27c2a383f50bca 0x6044db40338a8a) (w 0x7c2b2850109c2 0x84c019871f0a4e 0xfbc25e844b046e 0x2c64e8801e8067))) (q (q (w 0xfbc25e82e70c9e 0x2c61f780b08167 0x111c26e8541003d 0x91449d848f04ca) (w 0x324386867102ae 0x13841048205016a 0x15140eb81710322 0xfbc25e809f0a8e)) (q (w 0x193c10988b30166 0xcc1cf80b1046e 0x12f422582370166 0x22cc1f386908067) (w 0x10fc27141af8426 0x86e0c884e083e7 0x6bc38843c182e2 0x1bf411b8033088f))))) (q (q (q (q (w 0x84c45983ed046e 0x11ce06086fa8067 0x1c6c26380b3088d 0xcc11b854508e6) (w 0x2cc26344478c02 0xce01982370a8a 0x209c1fd80b11415 0x1c6c05980330c16)) (q (w 0x8dc04f85470a8a 0x6bc38885870067 0x1c3a058c2370d26 0x26da059c3a513ce) (w 0x243416b4473846e 0x78c27382050882 0xc1405880c10fca 0x55404f8545129a))) (q (q (w 0xe2414681d50c9e 0x111c418854701de 0xcc25580b30e1e 0x84c45986930e22) (w 0x13ac0aa872f046e 0x75432785470522 0x8dc34987110066 0x116429340b3813e)) (q (w 0x22cc4f380b28183 0x1c4401984ab0426 0x226a059c2370d26 0xcc25e80b308e6) (w 0x5c411b86930e22 0x7a019c1af0162 0x6bc11b80330466 0x2c40e989cc8163)))) (q (q (q (w 0x14c2019c2370066 0x259401980b183ee 0x8dc10988b303a6 0x1b6c49a841c8167) (w 0x2804229883d0a7a 0x644270854507ce 0x8dc45980330162 0x99c49f41af8426)) (q (w 0xb1c156826905af 0xe944a682450b52 0x27c2a3854505ce 0xcc38b87130da6) (w 0x2062220c0ef046e 0x1c441f38453035e 0x1c3433881510882 0x118c05a80c90076))) (q (q (w 0x64432784e10412 0x1c3c38d870b03a2 0x22cc01980b30162 0x259411b86930426) (w 0x8dc45980330162 0xa4c23141af8426 0xf9c4b281910527 0x1c2c0d78233003e)) (q (w 0x22cc01980b30162 0x3f20d7c213046e 0x6444648007019e 0x1594293850109c2) (w 0x131c225844d0e3e 0x5541c785e50c0e 0x193c17382330d26 0x1514388801f13a2)))))) (q (q (q (q (q (w 0x84c459809f0a8e 0x2cc38d80330e2e 0x114c4ef40b3846e 0x101441e8403056e) (w 0x243207ec715077a 0x8d408082b90ada 0xfac07e80b107d6 0x15140d780b31402)) (q (w 0x8dc01982131166 0x33c1e984628067 0x2ce09f814100ae 0x3f6231818502c1) (w 0x40606680cf08e9 0x196c0e5885d0165 0x192c23c808507da 0x247411c8033039a))) (q (q (w 0x8e417381cd0c96 0x205a059c2d90066 0x21425d84790202 0x11e442e80fc835f) (w 0x72c0d7878b0573 0x24720d7c0b30066 0xb641f3813f00ae 0x110601981af00f2)) (q (w 0x5e413e844f0b99 0x1d94314827f0f1a 0x223422e81c9016a 0x24744a5826500b2) (w 0x11041f684bb05e2 0x27c0d7800500f2 0x6be05982d90066 0x1f6041807d0b4d)))) (q (q (q (w 0x2cc0d788870d81 0xca041c0330472 0x78410240b3911e 0x72c2ff81c300fa) (w 0x81a03ec2390066 0x17fa0d7c52703f6 0x8e401981cb0fde 0xfd41d0893e83c3)) (q (w 0x182c4378827069a 0x9fe2a385450c02 0x113436885650d9d 0x9fc26384310896) (w 0x99c05682a10d92 0x27c2a2826504d2 0x17fc36186b10106 0xfa435f80330396))) (q (q (w 0x78403e80b50d7a 0x8e405983e50d82 0x1594368407d8076 0x173440a83a30896) (w 0x12f404f8545058e 0x5e40e585ff0106 0x8e401981870d8e 0x11343f986ce84ff)) (q (w 0x181c2b784c70d9a 0x20242ef85e510de 0x169c0d080c50cd6 0x61c363827f00fa) (w 0x27c2a38545030a 0x17fc0e6864b0106 0xf9436080330396 0x2cc35e83e90d7e))))) (q (q (q (q (w 0x22b40f080b50472 0x8e401981cb0bfe 0x2ce0f1841880fb 0x8e401986c510ed) (w 0x7860f18204830b 0x238c36681e30315 0x1f4428e84eb0462 0x131c30086050f9a)) (q (w 0x15140c286c7089a 0x72c2ff8083013e 0x110c11c86cf0066 0xcc0e585ff097a) (w 0x1f0a03ec07d0472 0x11d20c2c7af089a 0x62e2db800f0026 0x18fa13fc1cb02ee))) (q (q (w 0xb1e041809f0a8a 0x16dc00780130b5d 0x4c2f444418396 0x110e3d28009001e) (w 0x23a2223c0cd10c1 0x2232150c0050542 0x21407e8101088e 0x1244122444f88f2)) (q (w 0x114e4f3807c848b 0xfac019807909a9 0x2c2f4447380fa 0x11d63d2885d01fa) (w 0x11d446788af08a5 0xcc0e5807d08e6 0x11d446782b888a7 0xae601981cb00fa)))) (q (q (q (w 0x1e4c3bb856f0ec9 0x93c43b846888e7 0x72c15c88cf001e 0x93a23ac033097a) (w 0x3c23a831f050e 0xcc0e58239119e 0x13943e1431f8572 0xeac40583050616)) (q (w 0x7dc11880ef0f8e 0x27c11786ad03fe 0x1dcc2298785016a 0xae418f87a5001e) (w 0x3a18fc0330396 0x72c3d2845383ee 0xc7c10380330572 0x14940fd800e88eb))) (q (q (w 0x8241038475119e 0xcc0e582b9063e 0x150444042b9897a 0x209c1fa839f0746) (w 0x279c263877b0c16 0x8243cc81c5089a 0x8dc2a3854508d6 0x10ac15c8083013e)) (q (w 0x1fbc007878b0852 0xcc03c88170396 0x111c09c423780fa 0x5dc10480fd0386) (w 0x1fbc01981cb00fa 0xa041e94237846e 0x71403e80cf019a 0x21bc1a782650066))))))) (q (q (q (q (q (q (w 0x151c11b80b50c02 0x8c443e431f813e 0x115428c80f707a7 0x1134378874d08ae) (w 0x1224151877c81ef 0x10c415587ab060e 0x1134378874d091e 0xa8e0f7851907a6)) (q (w 0x1df415583a90a6d 0x1a94118810f10fa 0x1f3c1f3822f027e 0x21bc43a85df1012) (w 0x3dc151834d0b92 0x1d34378827f03de 0x197434185af0f32 0xc7c26384c5089a))) (q (q (w 0x20c04f85470a8a 0x32405a82b90a32 0x73403e80cf019a 0x7140de81870386) (w 0xa0204fc2370066 0x18043e6843704ca 0x208c3b5844d098e 0x5e40c381c5013e)) (q (w 0x33415c80830a8a 0xcc03e8237019e 0x1dc427687748107 0x3de04188ac813f) (w 0x3f403c882b0391 0x33c06680f702ee 0xcc0e5807d046e 0x2cc00740f78106)))) (q (q (q (w 0x11b407e84250b22 0x146425e80f71172 0x72c03e8237019a 0x20c15c82050066) (w 0xc5c08786da8167 0x7dc45781ed04c2 0x152c0e38035027e 0xb1c27582050166)) (q (w 0x33415c80330426 0x20c03e8237019e 0x12e43cc88ae8167 0xae4059844d0066) (w 0x72c3cc845281ef 0x33c2d78083040a 0x1f40198237019a 0x2ce15c80b3089a))) (q (q (w 0x3c2c881e10831 0x2cc236842502ce 0x33c0e5808301ee 0xae428c8237019a) (w 0x1f601984bd00fa 0x247408288db06f5 0x10644ec846d0a52 0x81406481fb03c6)) (q (w 0x3c0e4805908d6 0x61c45c80790b22 0x73c0e5879f08c6 0xcc0c388b9039a) (w 0x113c019405980fa 0x1402b88e880f3 0x2141f6805900f2 0xfb4042813f0066))))) (q (q (q (q (w 0x1e7c45740598066 0xcc02c84af00fa 0x8e4019807d11fe 0x1661f1839a8067) (w 0x1e6167823b12c9 0x1f60e782271165 0x1f40e781d300f1 0x1f61b3828e80f3)) (q (w 0x20e28b81810839 0x131a059c3ab0be9 0xb9424d40f790ae 0x281c0c889e481fb) (w 0x1e8427687a88387 0x13b42d841c58f4a 0x3c00985e9107e 0x59a0e3c1c50012))) (q (q (w 0x1094004800f0026 0x7260ef84da82cf 0x5dc007801302c1 0x7ee30784d883c3) (w 0x8de3e084ed0f79 0x8e635683ab0f09 0x99614b891f0801 0x91e4bf82470599)) (q (w 0x39e07480e70ac1 0x3a62a385450e01 0x74413fc2270bfd 0xa5e0e885fe8503) (w 0xa8e0aa82810c95 0xae628588ed0861 0xb1e01982290d6d 0xb3624489f90915)))) (q (q (q (w 0x142429b89110d9d 0x5fc10242e58a8a 0xb92183c2270012 0x3a436685e110ea) (w 0x6440cc864b13ca 0x1a3c11385ff0502 0x1b0401986b7058e 0x892163c0790d96)) (q (w 0x79410382e58146 0xea6114868e863f 0x81411381910bfd 0x10de01986b707a7) (w 0x79c4f2802d040d 0x114e0e48206889f 0xfe4235c94f0861 0x724102447585ce))) (q (q (w 0xcc13f86b68907 0x15ba13fc527032a 0x442d3448586be 0xa440840118016) (w 0x9c613880ac8053 0x122e019822b0d6d 0xea2249c37501a1 0x1adc36082c70766)) (q (w 0x79c09d42c78066 0xdd40688207035e 0xcc35b8527058e 0x14520d7c48b0da2) (w 0xcec18381e703be 0x1adc36281af0a4e 0xc020d7c48b0066 0x17fa183c18900f2)))))) (q (q (q (q (q (w 0xc1c10281df0332 0x6bc01986b70a46 0xcee143896a860f 0x1b441048493058d) (w 0x9fa163c3070916 0x6be0d782c70a46 0x6bc2b3427f8636 0x21042e341af84fe)) (q (w 0x1adc3628079044e 0x81c05181eb0066 0x122c0d781e5040a 0x14220d7c0330d6e) (w 0x9fe2a383ab07fe 0xb1e019831f0d6d 0x16e213fc30b04fd 0x77c16380110d8a))) (q (q (w 0xb1e21b80330d6e 0x162a183c8750a11 0xc6e03c84170966 0x14241d983ab0c49) (w 0x102c26b87cb0c5a 0x1b3c18d84b10b16 0x1b3447186d100f2 0x111218dc68f035e)) (q (w 0x22fc36384b70332 0x14d431687cb09ae 0xc6c36484190922 0x238c36581c90322) (w 0x266403c82290da2 0x7640f386cd058e 0x1adc2a286c5086e 0x8120d7c1af0066)))) (q (q (q (w 0xc1436f42c7830e 0x10dc10f81ae8637 0x22a0d7c0330d6e 0x147429084f101aa) (w 0x183430285730fa2 0x6040e4408b898e 0xc521bac2070412 0x153c4d843a986be)) (q (w 0xe1c30885368817 0x1f842ec862d086f 0x207c28444458ffe 0xc0c2b7448b87ee) (w 0x224c05a85510d7e 0x1af419082090d96 0xd4c1b5819508ca 0x238c29485270c82))) (q (q (w 0x1b440d786c509d6 0x1b2a181c0110d9a 0x23943ec85511326 0x152c36681af09b2) (w 0x14aa249c6cd1052 0x1256232818f831e 0x15442a786cb0d9e 0xc6c26c44ab8da2)) (q (w 0x1afc31686130a6e 0x6bc24987e1108e 0x1b44181854b0d9a 0x2fc20043038a96) (w 0x79c294852b067e 0x2fe44a854b07a6 0xdac19088930245 0x4436280bf123e))))) (q (q (q (q (w 0x225425583030a96 0x7640f381e50442 0x8ac11385ff07a6 0x2fe19883208023) (w 0x1f2c363805f0d91 0x142431684b700c6 0x185218dc54b0756 0x1134248805f07e6)) (q (w 0x12b427786cb0d92 0x12dc36886c70d9a 0x1b34368831b0d7e 0xc0c00886cf11c6) (w 0x8a434788950956 0x8ac0ec82270bfe 0x79c366822103ca 0xd4c2e7401187a6))) (q (q (w 0x154c3f089330c5a 0x1b440d7840b0d9e 0xecc0f382a30d9a 0x8a4347822b0da2) (w 0xf4c008840f0d82 0x100c0cb809a8023 0xaac1ae851c80bf 0x14d204dc54f0936)) (q (w 0x1544276844d085e 0x133426b42a38922 0xc6e03186848607 0xcfe08789790739) (w 0xd7606680cf0cdd 0x1a0400780130cdd 0x17b21e9c6810012 0x1e74009800f0012)))) (q (q (q (w 0x4c0048162885f 0x401987068927 0xf7c075869c8937 0x2415d44ab8262) (w 0x1336009800f097b 0x12f2272c4db02ee 0x130400784db0026 0x8c425ec1770a32)) (q (w 0x2437544fd83a6 0x5a28ac00f0026 0x2428dc5dd02aa 0x191a28fc00f0026) (w 0x1fa2291c15502a6 0x3e434745258aae 0x3b434a454181de 0x1adc05e87268a8f))) (q (q (w 0x53432c45638ce6 0x3c00b45658296 0x14563c585148aeb 0x3c00980090b5d) (w 0x4c2d845878f32 0x9ae13585488b23 0x16a601985510459 0x11ca2d8c0330fc5)) (q (w 0x8ec0d745b792da 0x13ec2cc861a8477 0x234a0f8c1f102ba 0x13ee29b83f709d6) (w 0x25022ccc4911065 0xbaa2e4c6a30d32 0x1736126824b04aa 0x3e42e7c0690261)))))))) (q (q (q (q (q (q (q (w 0xf9e1f3813e8bc7 0x16ca13ac3ad04e9 0x9d21d6c3b1075a 0x132c27442758762) (w 0x182423b43b183d2 0x17d61d183f88997 0x5b21d6c5610759 0x54c147416d81fe)) (q (w 0x1c60a980708ac3 0x16a2302c0eb0d35 0x1522265c4910996 0x237429a40938126) (w 0xa64244447788ee 0xf9417b84068533 0x100c1e382fc8913 0xf1e4968941080e))) (q (q (w 0x10de43a8897086d 0x182611781cb1105 0xf8c12e83bb1429 0x182e117888287c7) (w 0x17d62a882e70be9 0x1d9417383b30585 0x156a307c551081e 0xcbc048801b04f2)) (q (w 0xfe429b82b1007a 0x474098812f07ee 0x15a4413862d023e 0x85c2d187eb0af2) (w 0xf6c01980eb0766 0xe8c4ed403d8aa6 0x154c1ed803301f2 0x37401282888123)))) (q (q (q (w 0x100208ec1fd01be 0xef409142898bfa 0xdb417e42b1881e 0x247a197c403080a) (w 0xf6e244853b0776 0x167229dc3bf0a75 0x247a2bcc033033e 0xf2e20284070796)) (q (w 0x135a2cec2311105 0x17bc0b5815f09e2 0x5ae2bc876c82bf 0x135e1d180f9086d) (w 0x13c601980f910ca 0x261a2d1c19f0429 0x103426545ef83c6 0x163419d84f28997))) (q (q (w 0x4e407283228677 0x203c0da806502f2 0x16542b5819f0066 0x117c1bb852a80cb) (w 0x102c2fb83148273 0xa262888288836b 0x7dc0b8811d0405 0xe8c42f85e2823b)) (q (w 0x182191c5530066 0x2ec15a803f0362 0x47c10c8539016e 0x15ec2b58875128a) (w 0xcc2f585e10fee 0x744305403f81d6 0x11640e7898680c3 0x6c60e8859c823f))))) (q (q (q (q (w 0x86635584ed0d5d 0x142215ac62b0d7d 0x7ee276830b03f6 0x1712288c4370f25) (w 0x25c0ee80fb0aee 0x15fc43a84fa812f 0x195a07dc57d0bbe 0x13ee03481dd87d2)) (q (w 0xa422bbc2e70f81 0x149c29584eb06a6 0x171618587c28af7 0x4bc00d80671095) (w 0x16fc2ed87f70262 0x1e142d980ed0616 0x1e8c37f86ad0f86 0xb8c1ac83550eb6))) (q (q (w 0x1f9c1fc83f705ba 0x3b42e1406783ce 0x195c331835905bb 0x16fa171c6650c92) (w 0x19c17145c38616 0xfa40f3826f0c2e 0x185c16e878680cf 0xd641f487c50d5e)) (q (w 0x9bc0f380670f8e 0xb76076888a80cf 0x1efa171c2e70585 0xfe41fb82e706b2) (w 0xecc13680e88bb7 0x8242c983808bef 0x1e121c0c0b5045a 0xfdc1ac861187d2)))) (q (q (q (w 0x18662a887908c2b 0x124a30dc3a30de5 0x16ca249c177001e 0x128414c462581ce) (w 0x1184126841d13e2 0x152c28084f30db6 0x936467836f07d2 0xa662ec8347070d)) (q (w 0x45e009800f022d 0xc94154806d0811 0xe1c1c483130622 0x24cc44b82790fee) (w 0xe943ec82c30a92 0x1d4437a831181da 0x10263db86a70f36 0x24cc3ff829912c5))) (q (q (w 0xb761d282dc8533 0x258c4b683830699 0x1642250c7ff1266 0xf4443345018f42) (w 0x1e0212fc25f04c2 0x195a1e8c7c10746 0x1b422c8c6670746 0x3b43c046299076)) (q (w 0x45c112463f8d52 0x3e414c41178926 0x1b441ac82b48c83 0x193e1f683e90d9e) (w 0x25121c0c3811199 0x1a0607d81d9100e 0x138234cc1d90b61 0x67c04946a78302)))))) (q (q (q (q (q (w 0x108c20f851c8d63 0x225c1548388883f 0xe861d087d90586 0x1dc2211c1c9130d) (w 0x1b843b1869b0622 0x230a369c73d0ece 0x37607080dd067a 0x15d208bc4db022d)) (q (w 0x3722bac0090026 0x32c4858209004a 0x119c26d8986804b 0x14a428688cf0272) (w 0x233c4f88a050a56 0x16340ca84e081bb 0x59415d41398a56 0x64e0c982088577))) (q (q (w 0x1ee2286c3a50c81 0xaac26346df91e2 0x85428981ba8dcf 0xfa41f686be8a27) (w 0x9ae0bc826a8dfb 0x3c00480130bb9 0x112624f84488e03 0x3c00480130b79)) (q (w 0x1eec1d1877e893f 0x1c4e2a581aa8e13 0x149c1b784390db5 0x64c07047198a52) (w 0xab427589608327 0xd5402380750a52 0x24dc1c3835306ae 0x17644b6830b0ade)))) (q (q (q (w 0xd3a023c3a30ffe 0x4b203ac34d05ae 0x944224412d833e 0x1164295836f13e2) (w 0x15bc094838684a3 0x8c40b341298616 0xe944168312855b 0x5240a7864885af)) (q (w 0x15642a987c086ab 0x112631e86d086af 0x18f639a819f0f69 0x1cbe0cf852d0a91) (w 0x192a3cdc0c90411 0x2332195c3550656 0x64410447cb829e 0x20d40cf85128f9b))) (q (q (w 0x144e2c185930afe 0x1f8e0e982270a29 0x7a3f2c19109c9 0x10a4249407980f2) (w 0x5244a244938b16 0x1f642b584f08fd7 0x51c34f44f18a92 0x181630287269013)) (q (w 0x1b2435b85410481 0xfb436883ed0dfa 0x204620688329017 0x192c1ac82e707e9) (w 0x205636586290d9e 0x233c08bc227022d 0xb9c03482d6903f 0x1bf41d2868e85af))))) (q (q (q (q (w 0x934239482987da 0x20ae1f4899d06a6 0x1392416c3591265 0x151c14c483b8462) (w 0x156416b42998c82 0x1d8c3b786550476 0xb5e386869b0d7a 0x151e119825f1075)) (q (w 0x178c324464187d2 0xa642b487d5074a 0x74c32047d58ffe 0x192c41482e29083) (w 0xfb4119832b0d96 0x1f763ee84aa85c7 0x195c27d884b871e 0xd4c3ea87290f02))) (q (q (w 0x8ec19581710272 0x215e0e882330456 0x195c27d83591095 0x1f5439487810f0a) (w 0xfb411d832b07d2 0xfa417188570456 0xfb411d823303a2 0x1cd2171c8410c82)) (q (w 0x8ac0cd81d9042a 0x1ef42c6824d103a 0x225c1c383050616 0x1a4189857f106a) (w 0x1e0433086a90c7e 0x156445087fd0d96 0xcac1f4823b05c6 0xfb4119864103a2)))) (q (q (q (w 0x2664000424d9082 0x210416b83ed049a 0xfa432081d10656 0xe02126c23307da) (w 0x8cc34f82d7828e 0x74432c80690476 0x93438883ed0d82 0xd4c2b342e38c82)) (q (w 0xec3c6817b00ea 0x2d406281651056 0x5e40cd8209040a 0x3740dc81b7054e) (w 0x21a42c981d31142 0x51c18985810b06 0x21540e8865900d2 0x1a7c11d82e30a8e))) (q (q (w 0x1c4436087650eee 0x9343c486e90e8e 0x1d61f683e90466 0x261a06ec1250655) (w 0x15042bd84590d32 0x8ec32741b98d1e 0x6e4126c3ed0d7a 0x192c06e81170d6e)) (q (w 0x1bf436283e903aa 0xfb409280750da2 0x102c02386ce81bb 0x1fbc02680b50d9a) (w 0x202c456846f1192 0x8ec012801109ca 0xfa431486c50d86 0x1d436886fd0d7a))))))) (q (q (q (q (q (q (w 0xfb406e86cb024a 0x1b6c0e2861a81bb 0x10ac130877b119e 0x8bc38284e502ce) (w 0x76426b857e8373 0x1c9c369803d0bc6 0x1b8439e87670caa 0xa9e14c869b0eea)) (q (w 0x1d8c27d87dd0c29 0xcac11d82a70e52 0x1b4c0f38436854f 0x1a6c07681310afe) (w 0xb8e3b180690eea 0x2d435586b1008d 0x7fc3f788c90e32 0x1a6c07c84e5115a))) (q (q (w 0x9434a86a10d3a 0x6e406e84490292 0xfa446783ed0476 0x1a0401e402580ea) (w 0x1de43728741008f 0xe06394869d0f0e 0x1cf43b380470e4d 0xa6434d87750dc2)) (q (w 0x185c06e80250702 0x1d41f6823b0372 0x8ec0dc881f07d2 0x961f4807507da) (w 0x1ab430d84f10431 0x11240a486950d3a 0x6e414c40478476 0xe0441687848703)))) (q (q (q (w 0x1c9c27886d28703 0x11c1c087750ec6 0x8ec0dc861701ba 0x941f4807507da) (w 0xcdc0a4862a804b 0x1394441877b0d46 0x6e401282270e0a 0x8ec03a83e901ba)) (q (w 0x186c368402587da 0x1942023c3ed0dfa 0x233206ec66709e2 0x3740a781b980d2) (w 0x195c27d87ca866f 0xc8a19bc23b066e 0xcdc0234323829e 0x8ec1f4852709d6))) (q (q (w 0x1f9c40a404787da 0x241439d43378d7a 0x20d42ef85db0746 0x1a4099857f0afa) (w 0x149206ec0dd029e 0x195c1738359029e 0x37606e87810f0a 0x1954173814f0121)) (q (w 0x1dd43b1876f0e4e 0x764023833701ba 0x82410284e1016a 0x8a40e981990322) (w 0x5c41f6823b07d2 0x6642bd404783a2 0x1b44325824d0d1e 0x3761f681d10656))))) (q (q (q (q (w 0x149c09d89e50469 0x5c40cc81910a56 0x81403382a68277 0xcac30b823b0322) (w 0xfb409d80dd03a2 0xb8c153406787d2 0x37409d80670caa 0x74402386170656)) (q (w 0x8ec03a83e9004a 0x74c272402587da 0x261a033c22f008f 0x20d43dd825110ca) (w 0xc4c39d857f0a26 0x4ec357811701da 0x199c0a7806900ce 0x1d84368878703aa))) (q (q (w 0x154c13783570982 0xfa411d80250aae 0x2012c07507da 0x191409a406780f2) (w 0x81403480b503b2 0x7440c886590412 0x8a439580f90a2a 0x7642884079845e)) (q (w 0x225c43a865310e6 0x1caa06ec7d9106a 0x185c3c580dd022e 0x1e5c03c869f118a) (w 0x8ec36083e90eee 0xfb403a8067004a 0x196403482d681bb 0x1e434f80dd03a2)))) (q (q (q (w 0x8ec36083e90eee 0xfb403a8067004a 0x1e4c3f9851481bb 0x225c2df83050616) (w 0x23140a381310afe 0x1a7c0ea865900d2 0x1b0411d879700f2 0x15443c881d30eee)) (q (w 0x1d943cb80dd04de 0xfb403a8067004a 0x190c339402587d2 0x2f425040678cf6) (w 0x6e432a407586b6 0x3c004883880f3 0xb9c3f440dd8026 0x118427984e0822f))) (q (q (w 0xb74356413b8302 0x3ac4b142518f0a 0x1d434e8729054f 0xe9414c406780ce) (w 0x19c05e86690cf6 0x1a6c4ad876285af 0xfbc1a582d705c7 0x9403343378456)) (q (w 0x19e1f483ef0366 0x2f4334850d0cf5 0x6cc01280670ac6 0xb8c1f4823b07de) (w 0x8c441d813906a6 0x8cc19b825f0456 0x6cc012823b07d2 0xd6c499406787de)))))) (q (q (q (q (q (w 0x1af433588290273 0x8ec0d9802500ce 0x19a2033c3ef0466 0x1a3a171c14d0292) (w 0xcde171866b02a6 0x6cc012823300ce 0x1e7c24f406787de 0x3763bd80dc8703)) (q (w 0x2263fb85730111 0x1922224c65b0ae9 0x11be291866902ae 0x127e1e981530e01) (w 0x1952033c3ed00cd 0x1a432844a18bc6 0x178c01f44d78266 0x1dd4370873d0d36))) (q (q (w 0x9412687270cf2 0xdfc1f786170366 0x185c1fb85eb0fee 0x1ab201fc37f07de) (w 0xe8c3ba44f18766 0x191a286c7e707ee 0x144607c85e31146 0x135a099c0690265)) (q (w 0x200426bc5110ac6 0x6cc012850d049a 0x6cc012834b07de 0x128435e450d87de) (w 0xd6c15a44a18e4e 0x128426b86d10cd6 0x78c2098986856b 0x13ec4f14413933e)))) (q (q (q (w 0x1aa2250c67b0ec6 0xf4226bc7c10766 0xfdc1f48591071e 0x1a341ad877487a3) (w 0x144e0ea83808a23 0x4ca278c4f10f8d 0x1a43234523817a 0x1af22a3c1311146)) (q (w 0x24ca2b9c6550b9e 0xfbc30b852906a6 0xd2c499457587d2 0x7fc30b85750af7) (w 0xfbc0d98025045e 0x160625e857587d2 0xf4c2dd80bd0c85 0xa6401f45838c16))) (q (q (w 0xd2c06e85830c2e 0xfa42ba8581049a 0xfe1f781b3004a 0xecc1b3848b0f41) (w 0x10ac35184c112a2 0x139438283d302ce 0x9401f82270452 0xf4a01fc3ef0366)) (q (w 0xcdc1178125029a 0xfbc0d98025007e 0xa660e983d0807f 0xd6c05e87df07a1) (w 0x13ec33d876303a6 0xfbc0d980250dfa 0xe8c07d433787d2 0x15f42ef82990a22))))) (q (q (q (q (w 0x6cc0128337056a 0x128207dc3e907de 0x14341f781b3004a 0x7441f480fb049a) (w 0x63a07dc03f0452 0x5c40c8819913ca 0x19ec09c8762849b 0xfbc30b81b3004a)) (q (w 0x14a4275861a8273 0x1aba14cc3530a22 0xad634687750ba2 0x185c09c82991265) (w 0x3ec0d9802507d2 0x185c2bd413987de 0x9407d813907d2 0x19aa07dc3ef0366))) (q (q (w 0x191a09cc14f02ae 0x4e609c864b029a 0x9401f80fb03a2 0x139201fc3ef0366) (w 0x1ee207dc8cf045e 0xa6633287bf070a 0x127c1e981530d45 0xfe1f6803e866f)) (q (w 0x1e0a1b3c8ad09c1 0x9b63c2878704da 0x1dd43b9809f0a6d 0xfc1f6823a870b) (w 0x3c41d6403f80ce 0x19e170806b00da 0x136a035c9850d91 0x8bc28040f18982)))) (q (q (q (w 0x258c4348982875b 0x122e05e83d1908e 0x211c46688691009 0x258425f851c893f) (w 0x127a250c8470fa2 0x122a24fc7e905b2 0x13ee0a6886b029a 0x127a286c22f01b9)) (q (w 0x9143c0449f895a 0x14bc1d185910e12 0xab426d8890848b 0x120437145758462) (w 0x1b5405181eb1226 0x153410380d1001a 0x122a0f5c1e7089e 0xd6c27d4481873e))) (q (q (w 0x13ee01f823b0917 0xabc3e8832d01e5 0x211c226831505c2 0x6aa079c5251266) (w 0x1bec20b84a9093a 0x12a637d8a06893b 0x1e022bdc03f1325 0x1b943a0877900ce)) (q (w 0x23343f487870e52 0x53403a89631266 0x8ec27d80bd06b6 0x53411d803f093e) (w 0x342033c0bd06b6 0x81c274817f063a 0x8cc16b4075840a 0x534069823b09f6))))))))) (q (q (q (q (q (q (q (q (w 0x8a430b406780ce 0xfc1f7848b1266 0x19c1ad814d0476 0x13a2033c0670456) (w 0x136a0bfc205087e 0x6cc4c382d783c6 0xb9c1fe431d8ed2 0x18432a43fd80d2)) (q (w 0x76401e869b07fa 0x1db420e831d00ea 0x1c9c3b784ef0d22 0x1dd4370873d0ece) (w 0x34c01f89930476 0x139a18ec067029a 0x90a1fec5270872 0xfdc04c836106ca))) (q (q (w 0x225c2ef812d070e 0x15fc2be82a9106a 0x534417861d0122 0x81a048c0f90746) (w 0x1db404880b505ae 0x1d9c3b4872700c6 0x134401f87630eea 0x16441228576825b)) (q (w 0x1e1a121c3fb07ee 0x2122122c73b01f2 0x8ec09642a9845e 0x1db2096c31d00ce) (w 0x1dd43b387270122 0xfc34840918ec6 0x8ec05a809085af 0x18c18e84d100ce)))) (q (q (q (w 0xb541914091807e 0x1d8c3ba87270caa 0x244104819507de 0xc7403380d303a2) (w 0x20c1024091825a 0x7ac048408382e2 0x246069803f0366 0x4b60d982d7130d)) (q (w 0x4b405281f703d9 0xfc37d40a58122 0x19c3f78882825b 0xf435640a5814a) (w 0x1d6c37f87a30f8e 0xf7c3c041eb8e72 0x164417380690e6a 0x20043f383f707f6))) (q (q (w 0x8643ed86a4863b 0x1cec0cf87ba8433 0x1b7c26587be8647 0x1f1c3e187b10f72) (w 0x5c435343618e72 0x1944248881086cb 0x197c33086630cce 0xe3c31e81ba87bf)) (q (w 0x16542fd83df00d2 0x15243ec87ed104e 0x13bc1b085250ffe 0x8ec0e885c7063a) (w 0xd942bd8173029a 0x5c427081790366 0xb520bcc0a50122 0x5e40b884e1032a))))) (q (q (q (q (w 0x24406983ef014a 0x5e64678422814b 0x19c4c381df1105 0x4b60d980a5025a) (w 0x1534113843b031d 0x96414389f28377 0x261c0ef818f08d2 0x71c3ed879884b3)) (q (w 0x77c1c084430392 0x198440187da8393 0x261a143c6650fda 0x1f8430f82590392) (w 0xc7611383808393 0x4b416b81b30391 0x72605280910476 0xa1a1b0c1710929))) (q (q (w 0x2d4466806903a2 0xf7e3f0861f0fd2 0x8ec16b824d0f9a 0x24405281c903a6) (w 0x6ec24141c9829a 0xfbc1a5803f119e 0x724052809101a6 0x6ec12c834a8377)) (q (w 0x34c1f781b3025a 0x2460e480a50122 0x724048824d0695 0x24606983ef014a) (w 0x7b2052c16b0e4d 0x764052412d8462 0x1d620e859d00ea 0x1c9c03a86430ec5)))) (q (q (q (w 0xb743be40758476 0x18c03a416b8d4a 0x53406980b5007e 0x1d616b809100ce) (w 0x78c10481911105 0x1d603a8067040e 0x23244c3800703d9 0x14a428784e1032a)) (q (w 0xebc11f41958a56 0x10d4219869b02f6 0x20cc32a84bf00c2 0x17ec48b82e705b6) (w 0x1fa4499840d05c2 0x1c9c3b687d9108e 0x1d9c3b8876b0ede 0x1860a6803f00c6))) (q (q (w 0x81c09686d50141 0x3d407386948143 0x56c3e4832d0b66 0x107c170844d062a) (w 0x1b412887fd02d6 0x187c4b188cd0466 0xabc42389170fc2 0xd2a036c7e91266)) (q (w 0xfbc0308353032a 0x1d416b81b301a6 0x15ec04880670476 0x1b1a030c0910456) (w 0x18c3644067930a 0x209c25083f480eb 0x78c2ff40918ffe 0x67c29640e7930e)))))) (q (q (q (q (q (w 0xfc2a480630d92 0x3d603086b70476 0x3d20adc36102f1 0xe02030c0610022) (w 0x8bc21740f5845e 0x6600c852682d7 0x9aa0bdc5790b75 0x18142b941bb833e)) (q (w 0x7fc0c741c98476 0x10ba11fc4590182 0x8bc27085bb0376 0x22b40ff80188377) (w 0x76c248815e84a3 0x166c10881691026 0x147422a845704ea 0x24430f862d11ca))) (q (q (w 0x13b41a287e10fb2 0x1a3434386890d16 0x19fc33686750ce6 0x59c24981aa8123) (w 0x1b9c262415f845e 0x6ae0cc80fa82d3 0x63a108c03f00c5 0x13820d5c22f0356)) (q (w 0x9ae33b88cf0b8e 0x75a13ac44d11f5 0x8d2157c22f0436 0x138216dc1d10bde) (w 0x7dc170c987101a 0x5ec0b5432d930e 0x1244412416b83b2 0xd86333865f0cc2)))) (q (q (q (w 0x6cc4c381e302d5 0x19442bc865e875f 0xfd40a7813287eb 0x2d40ec87ff0ad2) (w 0xebc0c88209040a 0x7440b589868267 0x10ba0a7c1b3045e 0x261c0ec81e302f6)) (q (w 0x15e43d5416b8366 0x15e43dc417b8e62 0x53c09943af8e72 0x4ce10882d70476) (w 0x1bb43a4803d0d45 0x136c2dd87050836 0x6cc4c381e303b2 0x25ec16b81330656))) (q (q (w 0x7440b5403d8266 0xf610882d7007a 0x26ca099c4910ff5 0x1ecc3d787ab09da) (w 0xf040dd414f8f5a 0x6ee01e82110476 0xb5c0d9897b0659 0x10c201ec1bb007a)) (q (w 0x1b2c325860d05ce 0x49416781d10a5a 0x1b440ddc19f045e 0xf435b804d0d92) (w 0x1bec23f86ca859f 0x1b24167868f0766 0x1b4411d803f009a 0xf4092404d807a))))) (q (q (q (q (w 0x1aa167c04d06ca 0x1b2c3f0862d0a16 0x1ae368823b047e 0xecc035840b0d9d) (w 0x13436682cf0d1e 0xf4368823b007e 0xfc0dd8074809b 0x1ae01e86b70da2)) (q (w 0x69c0ec8465130d 0x6cc35e89330af2 0x262c36486b70476 0x1d60ea832b007e) (w 0x1d436782851265 0x1d611d81d50656 0x13ac293819901cd 0xecc3f0862d0a6e))) (q (q (w 0xb6c32540e78d1e 0x1b3c3f0860104ea 0xecc03a86cb01ce 0x8ec0d9806b0d1e) (w 0xf402686c70da2 0x7540e8846880eb 0xd4c1bb83f70656 0x1b3c27585290a4e)) (q (w 0x1a3c1d9840b0a6e 0x1f842ef862d00d6 0x1b4402680750d9a 0x18411d803d0cd6) (w 0x25ca026c233007b 0x67c035c96312ea 0x8740cf831a80eb 0x2d42b5820703b2)))) (q (q (q (w 0x8ec01f89630a92 0x13433480eb05c6 0x18603086730cd6 0x13cc19d84610ae9) (w 0x18c36f806a81cf 0x1ce4356814901d6 0x6cc26084ad01ce 0xfc2a6804d0476)) (q (w 0xe7c1e8406b807a 0x1464036c06d1266 0x1a5c07941a786b2 0x85c465858501d6) (w 0x152430f856b083e 0x81c0ec823b0fc2 0x8ec1ac81a7016a 0xfc268804d0a5e))) (q (q (w 0xb5c2bd806b007a 0x1db43028074834f 0x844026823b034e 0x1c9c1ac80f280eb) (w 0x1cb439187350e62 0x1344297823b00ea 0xb5c2bd806b007a 0x1d60e8870080d7)) (q (w 0x5241aa86a30462 0x13401e806b034f 0x2514417869c80d7 0x876204877e8377) (w 0x8c411fc19101e1 0xa1605a82070412 0x67c09580b50305 0x1ca2095c4ab0376))))))) (q (q (q (q (q (q (w 0x1c8c34a87370622 0x87409586d70e5a 0x15242b587ff0ad2 0x240c4f881948257) (w 0x1fac07286ad109e 0x13043ff856912c6 0xfc0d9812b050a 0x1ce41e181948307)) (q (w 0x130409581830e4a 0xb5c11d804d007e 0x6cc01e806100d6 0x6c40e441838422) (w 0xe7c05a80a08377 0xfc1ac893300da 0x4ac2bd81bb0a32 0x1ffc2b4804d007a))) (q (q (w 0x60c16b823b0422 0x13401e81a700d6 0x1b627e80e680d7 0x264c365828b01e5) (w 0xfc268806d0d9e 0x1b1401e852f0476 0xb5c36386c30d72 0x285435f406d80d6)) (q (w 0x27c4499839f074a 0x1b140ca835306de 0x8c414b40a18d76 0x180413a86ce81e7) (w 0x1b1c36587e10142 0xcac16b806d0af6 0x1ac34780f30c96 0x6cc01e804d00c2)))) (q (q (q (w 0x96201ec23b007e 0x1860ad804d849a 0x89c0bf800f0341 0x79c10384c10a9a) (w 0x70a035c9e50302 0x1b601e82d70366 0x18601e81b300c1 0x1efc031850b0f71)) (q (w 0x8a427887c71326 0x1b403087e10c5a 0xb5c01e823b007e 0x89c21f851680c3) (w 0x2860f389e50a9a 0x188a079c3b30d45 0x16d42ee85ed0766 0x188a095c83f0b7a))) (q (q (w 0xe0421784db01e6 0x1f8431685010e0a 0x261c0ef89930422 0xf4114823b0366) (w 0xfc03082d700da 0x1e20bfc1d301e7 0x8ec05a83df06b2 0x1b407980610a32)) (q (w 0x3cc3e6817f05ae 0x1c02030c0f303a2 0xb9c26b406d8d46 0x187c49987e9050e) (w 0x183c3ba40f38fc2 0xd6432a876f0d36 0x3ce28c83ef01e6 0xf403082290655))))) (q (q (q (q (w 0x1a8c113807482ff 0x5240c0c22900eb 0x18601e806102fe 0x44030822b0079) (w 0xd6c3b74011807a 0xb9c354403d8d0e 0xecc23a40618c92 0x194439986950e6a)) (q (w 0xa4a0bfc0330e76 0x14ac281837b04a6 0x18f429641838a4e 0x152430082750e6a) (w 0x55c31c41958fc2 0x19cc39d87330e6a 0xfd41d781950066 0xb54108818302f6))) (q (q (w 0x6640c8820503b2 0x4401f83ef03ae 0x55e0d9857b05ae 0x60e3f488b100c1) (w 0x60c33381170f81 0x6561f886f2822f 0x686334835b0d35 0x13ac0ca82c30766)) (q (w 0x45c1a985110a52 0x6560ab857b08de 0x11bc1f7834b022d 0x5fc0ab857b032a) (w 0x15ec0ab846f0422 0x5fe0d982ae82af 0x63a0cac1570af6 0x17dc39c41a78cee)))) (q (q (q (w 0x131c22581a70066 0xb9c07485e50c0e 0x1a5439b87350766 0x6cc019873b0ca2) (w 0x192408186a881d3 0x199c08187c08377 0x6ee0dd88b10393 0xb9c323835b0ca9)) (q (w 0x14dc31b882707f2 0x144401e81a10766 0x6ec1a9852909d6 0x11bc0d981a70896) (w 0x55c2bd819501d2 0x6862378182807b 0x1f1c3e082e70a49 0xd2c23781a10cce))) (q (q (w 0x65407483ef007a 0xaea01ec57b02ae 0x4f40a080ff0052 0x1f0443e81c881d3) (w 0x3a406782ba82af 0x7440bb40e992e2 0x5b40748195845e 0xcc422f837a81d3)) (q (w 0x78c2f3852707fa 0x6ee0f989e68343 0x4644a582d90351 0xd2c03b84b7027e) (w 0x1c20d4c3ef0c2e 0x1cd434a87330922 0x6a401986730e76 0x26140d0834b0376)))))) (q (q (q (q (q (w 0x78c45681ff0a62 0xfbc0d981d5046a 0x4401e80e912e2 0x1bc26a4071807e) (w 0xaec0c4846281d3 0x5b40ca82ba8343 0xc520cac04900e6 0x65401e41a989da)) (q (w 0x14c20cac03f0022 0x7dc45681ff0032 0xecc2054019846a 0x20fc2ee85e90066) (w 0x1ab20ddc5b50db2 0x54c35786ab0816 0x185c1a580911266 0x9fc394409187de))) (q (q (w 0x1cdc39c87270d2a 0x39404880330e76 0x6ec03780e9027e 0x8d40fb8531085a) (w 0x64475807303aa 0x4401e8071032a 0x3ea00cc1b3007e 0x64c01c403d8322)) (q (w 0xf411a407181c2 0x94c12a807106f2 0x82401482bb03c6 0x5040278971040e) (w 0x37a01ec0c9027a 0x7e4129825506f2 0x81c01482bb03da 0x32409e8141009e)))) (q (q (q (w 0x8d2038c1ab0092 0x32401e8071023a 0x81c34c86d8807b 0x50402780e511d6) (w 0x32401e80c7027a 0x4401f83ef0032 0x1c637d81c28033 0x20e2048c6fb02b5)) (q (w 0x2d42da84f50b96 0xf5401240c7819a 0x3ee064835c804b 0x85a0adc1d10a25) (w 0xcc10a41938066 0x6ae0198652832b 0x23e20ddc033101d 0x1e6422041c987d2))) (q (q (w 0x8461f682f083f3 0x7d209bc3d5026d 0xfac07441f587ca 0x85625982a081d3) (w 0x23da10bc2530505 0x119408f421d8aa6 0xa0e2aa8824823f 0x9d2142c3d70be9)) (q (w 0xcc4b942758aaa 0x40e2ac8102850f 0x103a145c53b081d 0x154c30d429387b6) (w 0xa861eb82dc852f 0x176a049c0330125 0xcc43942af87b2 0x2260a58088859f))))) (q (q (q (q (w 0x5a2094c3dd0251 0x12cc0e441698a9e 0x84625d82108393 0x168a10bc25b042d) (w 0x141c3fa425b8066 0x4ee0b8813a85ab 0xa5a001c3dd0005 0x524150429787ae)) (q (w 0x22e2aa808a8543 0xa3a16bc0530665 0xa443f0865b0a3e 0xecc28483590c5a) (w 0x110c0e3806d1106 0x74c0ea87050a02 0x1c40488229044e 0x1c600c81b3007e))) (q (q (w 0x71c03684910439 0x24621783810e0a 0x58e06780cd02c5 0x14dc29c8133046d) (w 0x2040b2421d8532 0x240c16b81ad044a 0x6b611082068103 0x55c2f088750439)) (q (w 0xfbc30b834b07ee 0xe1400e87c4851f 0x9b44378875043a 0x45c12185df0bc2) (w 0x4f405a80c90696 0x1d7200ec3ef0c2e 0x68400581178256 0x90c2f08875051e)))) (q (q (q (w 0xfbc03880110696 0x1c410e815684db 0x684014811682af 0x90c2f0887502ae) (w 0x5041f7861700e2 0x208a08bc011007e 0x38401185e906b2 0x3240a0811706a6)) (q (w 0x74086810904da 0x1c400c8011007e 0x4fc2b68080803b 0x8c47340818222) (w 0x4f40a0810d0a36 0x7423780c90186 0xfc0d982290102 0x69a00ec0190022))) (q (q (w 0x6cc00e80e190b6 0xd2c063401d80e2 0x4fc09e806f0192 0x258208bc07307de) (w 0x16d424884ed0b82 0x17b42de8823107e 0x43408488890bd2 0x55e039811701ca)) (q (w 0x1bc07d81530bb9 0x1cc09f813d0ada 0x4ac18583fe834f 0x22242f488230b6a) (w 0x69c072810d0212 0x8a4040861702ae 0x682040c07307de 0x9640bb812b801e)))))))) (q (q (q (q (q (q (w 0x233c4758227049a 0xfc0d9801d0102 0x7603880190022 0x3241a5807b018d) (w 0x185c09f813d004e 0x17040c1408187de 0x17a4411883f0b6a 0x42408680e51112)) (q (w 0x31c06781ac818f 0x2041f786170696 0x64008803f00e2 0x208c1ac80c682af) (w 0x31e084810d0bd2 0x31c01bc03703ad 0x6cc30b808102ae 0x64008803f07de))) (q (q (w 0x594112408180e2 0x15b401382d702c6 0x444481813f027a 0x43401b851a818f) (w 0x11bc06480c3027a 0xdc0708080806f 0x31c03882290366 0xde01f80110032)) (q (w 0x16d41ac85c11265 0x42444485e91046 0x1cc08b80e5021a 0x1f443ed85ae8103) (w 0xe1c07d85d706ea 0xd64276830b02a6 0x20fc2da85dd062e 0x22242f485bd1046)))) (q (q (q (w 0x69c072810d0212 0x1cc1f786170102 0x2044c2804c8103 0x7411480c7006e) (w 0x64008803f0366 0x17c4041401d80e2 0x28415d8a07021a 0x25c422781e70b9a)) (q (w 0x146403581c2806f 0xfc0d9801d006e 0x221200cc0190022 0x1fa43fe806105ce) (w 0x8ac00c401d9266 0x18607782b2806f 0x140403687d70b75 0x86a035c0dd1106))) (q (q (w 0x113408140718cee 0x1cc439c86510103 0xcc1b280c38e6a 0x194200ec01d00d6) (w 0x1cd4398873904ea 0x24cc2f280330c0e 0x128c19a40e187ee 0x3841cf8399109e)) (q (w 0x36207dc01d0d22 0xe7c43181ed0dde 0x74070810f0216 0x1aa081c17106ca) (w 0x8cc01b801d03a2 0x46200ec0190462 0x50406f804f013a 0xd4c1a580c9027a))))) (q (q (q (q (w 0xdc01f83ef003a 0x7600c80110466 0xe7c067886301b1 0x384087810b0206) (w 0xfc0e8836501f6 0x8c40088233006e 0x24a00ec019003a 0x1dc0cf813f01ca)) (q (w 0x740eb85bb085e 0x6cc01b8011007e 0x9ea00ec0190462 0x1ae1a9834b0192) (w 0x4f4101809d0259 0x65c23788710192 0x27611981d10322 0x32401980650a91))) (q (q (w 0x27419b85bb085e 0x8cc118806b003a 0x64008803f07de 0x5a00ec1b3006e) (w 0x4c007800905ce 0x72007c8670702 0x6ea00bc03f00c6 0x24c2ca80e513d2)) (q (w 0x10bc019819f0a92 0x7611881d30b76 0xfc0d98017093a 0x5e01b80190022) (w 0xb840bb885d0255 0x233c11884e10322 0x440d98037002e 0xe3c3da40178032)))) (q (q (q (w 0x1db201bc57907ea 0x241c01b40658376 0xe7c2ef800f0322 0x8c407087e90fc2) (w 0x6411580c30066 0xd32007c03f0d22 0xa1c4b681d908b6 0x10bc0cf80330ffe)) (q (w 0x4fc05a80e50b76 0x10744e380770282 0x6443cd40378362 0x3c11981d708de) (w 0x4400c83ef00d6 0x8ac00e81b3007e 0x3e01f80110032 0x110c1ac8691006d))) (q (q (w 0x8ac00781d10362 0x8c401f80170022 0x3e01f80630032 0x3c27e88cf01cd) (w 0x64a007c019002e 0x12443c740118ad6 0x14741558534802f 0x8343e88875076a)) (q (w 0xd1442387d90816 0x11ea00ec4ed0066 0x189c30382830922 0x1e543e7878d0a3a) (w 0x1e543cb84ed0d22 0x13dc10780fc806f 0x148426184c709f2 0x278c346403f8a3a)))))) (q (q (q (q (w 0x238c40184ed00d2 0x148c36540778476 0x27611d86870cc2 0x53a061c06913c5) (w 0x1dc04e8315078a 0x1f842a4862d0fee 0x30c34140df8476 0xc5403389850cba)) (q (w 0x152403b87f7013a 0x1a22033c0df0476 0x19c36686630186 0x17404340678476) (w 0x2ec05b820d041e 0x1e41a2857101aa 0x1dc432a80690fc2 0x1d9c39e869b0d7a))) (q (q (w 0x19c33c87750dc2 0x30c3b9405d8476 0x8ec36786650d16 0xafa02ec05d00cf) (w 0x39407581d9044a 0x6dc2a384d90336 0x164c3fb8613068e 0x8b42a48847119a)) (q (w 0x1a3432384ed00d2 0xd7c334866b0d12 0x18942b940778476 0x2243fb80bb05be) (w 0xda4034854900f2 0x1af432a876f06c6 0x1b843b3873d0d36 0x19c02e80770cf2)))) (q (q (q (w 0x2cc341405d8476 0x232c3be87b30d4a 0x1e64c9805c80ef 0x1ada043c35f0d19) (w 0x22611d86c90e5e 0x2d409e85f30c69 0x1f6c30f886f08e6 0x1e5410980c700d6)) (q (w 0xf41a5406b8f22 0x1ac3958033062a 0x1e543c9879709da 0xdc3c8403d8f22) (w 0x23ac0d04037801e 0xde1a5803680d7 0x32409e810d00d5 0x1e343c98747006e))) (w 0xde00781b3007a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,95663820357678),(1,34760233285634986286137366),(4,125356406538375),(7,70375254507567),(8,238048227246106),(9,125356406538387),(10,878304192523108507),(11,8634085101539662078048),(12,1134977481351872559),(14,1427417853996326543444152058703159640096743449),(15,1135039062526509102),(16,12618090910408166268998),(18,123160269013145),(20,1171591),(21,1071978771065159815),(24,999913480042897543),(25,516155),(26,16040878255),(27,2810231495336859292252077608843586933164326959),(30,2810231495336859292252077129228241015038279774),(31,4193041014238048305401689046729198081562320913),(32,1139534415682822352),(35,16175104180),(36,122056462278803),(37,8191345248066774139019),(38,76171514204273412018757806),(40,16308936854),(44,1013430877135913114),(45,9335137990867651600585),(46,188591443229077924597034357641015279186092342290800672),(47,1013431976445943961),(48,316941969865886788397945847837),(49,1925342),(50,11142887310116333674510),(51,5030428816702522829481652741595168),(53,1040453572733689994),(54,98967322066972),(56,8929305097852251611280),(57,122056462180487),(58,102814807367708),(59,2810206991017661583781329683820461955203391519),(60,23021416409797058978913638152619743564754512633888),(62,309521584107469920158550827033),(63,7158151948349799022735),(64,299615645461932319830748430353),(65,9298276039463569604777),(67,9297843628470816153687),(68,70729023347890342850846750),(69,49782288485328854167423481603393513148108183263225099798085509126),(72,63143441581095032537004068146387320929),(73,576512433309696026),(75,282277532887434866873424109578),(77,4192710258614144095408718211193115768867061794),(79,1135040155125456982),(80,9298276039463368638651),(82,70729023212763661795213359),(85,999920078253801619),(86,114362766901390),(87,16645005533),(88,126455985324191),(95,133055471313042),(96,136905574195431),(99,1089993170312716447),(107,76473745596118427655413954),(108,873791246241448070),(109,8892357587952331268290),(110,119858848399450),(116,120407194738827),(120,98968060362872),(121,2810223328227543198303267429741651353584255008),(122,131952670908528),(123,111229477439248546975776861),(128,71938244391988391299891338),(130,9187505493132019638466),(131,8191345281055680061597),(138,837756402579759239),(142,99516071198864),(143,136905372803250),(144,123705729687688),(145,14631026783),(146,92369581219870),(148,7018560508610361091499881717309471),(153,73148645725928042867335277),(155,1302623),(156,711652313672720417),(157,1139547610426065065),(167,7707939644316302170567715534610534),(172,80273610948643),(173,12080783472),(174,1378164161628233746),(175,623994324130717163564079317149),(176,873790146729820294),(178,873796743799586950),(179,15235186856),(180,7464236255727811446930857741680674),(181,601709589739482305212346777647),(182,999886538987937931),(183,873797843311214726),(187,13087703208),(188,1121522763603230888),(189,579425458482951122083994026031),(191,8929305097851110555695),(192,12550545436),(194,9150675058121249792105),(197,71939498856165342952358030),(199,1135044011537268916),(202,172627285393450),(212,309521584070648511599563440190),(213,1414180314733232157),(215,10603716638),(218,37389040385904353703804702304569638974),(220,316941062101426246076518809617),(225,133606099345582),(226,1135043461781430389),(227,9298276038910189830261),(228,129207314727054),(238,122605210910736),(240,1026919682362630278),(245,5111781294600513032167596247744543),(248,4427745561524495081490),(249,9003105614086855344295),(250,15101296785),(252,126455918223462),(253,37783396492987540211163186),(256,12765561280205473407007),(264,114362498277535),(266,1058472371168592011),(267,1085491220154228889),(268,7626810005901326202649757012918300),(269,133053390684329),(278,233105055793214),(283,9298249016208954138736),(284,9150566931049000927325),(285,10603716655),(286,80273610948675),(287,98968060354680),(288,37783101309053561691562010),(290,9298140900131283918875),(291,8781686129060396794058),(292,1026942225639629000),(294,138555176738985),(295,16712007861),(296,136904701624501),(300,623997044361407791257663946920),(301,1414189110826254383),(303,1139536614840287388),(306,5050884559977448767572166194061506),(309,623997044361407791257596838032),(311,138555109933185),(312,936859786657513607),(315,104575551798932480008347677),(319,309521584070549423609587408922),(320,102814941585438),(321,1657391190910009447),(322,106390084321065885076029457),(324,626472923923402159353352618178),(325,9187505489831940825183),(329,9187505489831940726879),(330,1486246156249423882),(331,563013731606028350),(333,8302021236950171861131),(336,316941969865886777400950497302),(337,37783396492999086157127775),(338,941344690761965702),(339,316941062101480289272047312918),(340,8412471994168711987334),(342,16980402344),(343,7140022271285145518106149774426129),(344,139103053267039),(346,708177870553942005196874301471),(347,1026940026280878283),(348,563012083009683536),(350,68916963058805820916039834),(351,9150422813659485626426),(352,9298249016216605442267),(353,38689205319407381120532512),(355,15503605935),(356,71032878431577794735046850),(357,133605831155925),(358,1090000867967975594),(359,63145348290971402350547985950191345693),(360,74959009283906837427200087),(361,16175055023),(362,76473524289237686672859340),(368,8929260061856380600488),(370,842270998262898835),(373,9298276039463033012434),(374,68917073748282960992862402),(377,15532703509397612847192),(380,38689094629935189986885658),(381,8301953677456122576942),(382,8412728724089973784721),(384,1121530463741853863),(385,38690238436167346920636466),(387,1878069772211347548),(390,15302639791),(393,86441553689108172293513230),(394,36574286196931022201487422),(398,131953946067056),(399,12550750355),(400,133055135768722),(401,9298212957725321977899),(405,711654512695975969),(406,1089997566144528552),(407,68917073752787108832157841),(409,599230082477696399194557923467),(412,123155503849561),(413,1139547611231813862),(415,999919527893655691),(416,95668115595310),(421,136354475475033),(424,1974367),(427,138554572284001),(432,7464550728467797449364107390935056),(434,133056410632361),(435,16241868966),(448,131953476305008),(450,114857251139428678296633430),(456,123705729695894),(458,35063091988392191936053318),(464,316941969976580760890507526170),(468,299616552525258933874517852185),(470,133052182536306),(471,614088988508761394305948860463),(472,16309305491),(483,68917073752772812697968785),(484,9335079445721964413122),(485,75264044999740253590274205),(487,123709958037712),(489,98967322034200),(497,133056008249549),(499,123705729695886),(505,1914091971288039519),(506,579412158749408854570470596624),(517,4612231017210527318078),(519,1835103),(520,120960977617035),(521,9187573052621572128936),(522,299607786669183913019509448718),(523,16242229475),(524,16242262243),(526,15705358563),(528,2454431560583041301546289728946210),(535,128654941421674),(539,8458366497383761163935109322858522),(545,136351522816120),(546,4929066279031579845472555744346138),(547,10671579283),(548,98967321968656),(552,15200662114420969373776),(553,125356876300438),(558,127005338452110),(565,1589839395522699344),(566,74962256325246109491724454),(567,702645114417979425),(571,38690238436163498562830378),(572,13087662239),(573,123160201347168),(574,8265127720761850642528),(576,302207132038559157733069183718970328604697),(578,103367622207080622914215958),(580,15101264017),(589,102266259095598),(590,76473487400253688435392686),(593,131957302051020),(594,73148498426724169733521542),(595,138554573168844),(596,8966203109391379841192),(606,16711581864),(608,1876088),(614,1026927379749421224),(618,999919524470964363),(621,125356406628520),(623,1715941834356490320),(624,133053390684326),(626,15302295720),(631,1925339),(632,9298275991627162722397),(633,139104933011688),(638,16980582641),(639,1925215),(640,133052987932786),(642,15772401839),(644,1711436585998639196),(645,1711436585461702748),(646,119858043002970),(650,123157383282784),(651,9298276039463032750258),(662,238048227221546),(665,119856901996639),(672,711654509138894875),(676,237503102304318),(685,2028448957264014187361744988487686),(686,1785951),(687,126458401448070),(688,37783211944479808920199193),(689,837756402310529047),(690,1008885483583037465),(691,16711876777),(692,3514655),(693,3547451),(694,122056462254227),(695,12618090910408166268950),(700,4722848419710780194863),(706,8855274911783164182555),(707,126455918166118),(708,871548477895258300936769241117),(709,9298240007917839073450),(711,1013420980121624721),(713,3481903),(716,109412398870107956040917039),(718,16979918934),(719,122060488827027),(720,8966135555399117086874),(722,3121467),(723,711649014735487006),(724,1909594969065898043),(725,837735507831504920),(726,3285323),(727,1035908187906162790),(728,576512433309761562),(730,1089951383434608754),(731,129666223386726824151810070),(732,8412589094907325833362),(733,102266662355002),(734,1080944184179867760),(735,12765709898993713274909),(737,104576695600647841765384221),(738,9150674997646566547539),(740,8302012226449093894172),(744,86441553801714655652192281),(745,123709958094929),(746,2842911),(748,3514715),(750,702641815480746012),(756,1116972981198831736),(758,1053922586415644778),(763,309521584070648508298947698705),(764,1634877041063854184),(766,1026944424327389378),(767,98967322083358),(770,837755298369495067),(771,3481969),(772,11745337430),(773,11275575382),(776,136354408104026),(779,1135030266030686301),(780,1080987064529297504),(791,1071983720075149447),(792,134156727763125),(794,8264857502583775559738),(797,316950433269001833483577524256),(806,133605831123122),(823,684627416971264024),(827,131953543463056),(840,1892574),(844,806214708352213018),(857,1418704259755442284),(874,1728659),(876,837749804301860922),(877,1099011914909565140),(878,316950433268988321034756644893),(881,8966171564951662182538),(885,1008886590141939808),(891,6420169582762187407393),(893,16175128798),(898,138550546071676),(905,8707921672963121168558),(935,15503966383),(1000,3449209),(1001,3088753),(1004,228707009282110),(1005,13872496542763753201752),(1008,227057741840446),(1009,132506185064544),(1010,15302295719),(1015,1482902),(1016,129207382008018),(1019,3547423),(1020,16308986006),(1023,235304079048766),(1027,1458199),(1028,8264843959342521901073),(1035,123705729663118),(1036,9298172445126194438300),(1037,8412728728488691384474),(1040,122057536037018),(1041,80273610948694),(1043,3514721),(1047,10551947470165694996502),(1048,3383643),(1050,3416379),(1051,215420307362765164060998844441),(1054,123709958095049),(1055,1134987379708313724),(1057,8412728729038447321282),(1058,1139536065151566018),(1059,230906032537662),(1062,1139536065151385753),(1064,8043496568752062906458),(1065,8264857497636577525856),(1066,11342651527),(1068,138549069316191),(1076,3449175),(1078,126455515504774),(1079,3383639),(1082,3416445),(1083,15504015535),(1084,5771837486),(1085,1013412181008416826),(1086,9298276032309361516649),(1087,9335065932174168965274),(1088,138550545711150),(1089,12080971862),(1091,1843375),(1095,1818799),(1099,3416411),(1103,1117015863494451230),(1104,136355549806721),(1105,86441406115155582617075737),(1106,13087522911),(1108,15369224287),(1109,71939498995794525801742534),(1110,1482918),(1111,16040886447),(1113,102266259619903),(1118,136350046027871),(1119,8929278060856559296542),(1120,8634085096041432768608),(1124,1035923583082487942),(1125,8486340030308973068315),(1126,38689094494794762149871630),(1127,2040037),(1128,12550586515),(1135,309521584070648513799190675530),(1136,190773858123838),(1137,9298275992726473170974),(1140,8781686129059389620358),(1141,14899470483),(1156,8412728729588203192514),(1157,1458311),(1161,133605831098555),(1167,9187505493132019597506),(1169,123705729663111),(1172,1117016417545855128),(1176,1013431976714674321),(1177,38689205319407381657403424),(1178,1925345),(1184,8412728726838417309849),(1185,708130114515660456140170567702),(1186,86441664356061815668711446),(1187,5756068777307792465944),(1190,316941969902793790644325449754),(1192,134156727894203),(1195,1139544312227045589),(1198,1661898639633449068),(1199,209465555796030),(1201,38689094494794762149904406),(1202,98967724818478),(1214,1458345),(1218,15772475614),(1219,126455783997608),(1221,16175161566),(1223,316941063023831003756406980633),(1225,1974494),(1226,132506252460252),(1235,86441406115155032525709329),(1236,9297942706013082640430),(1239,8855450560964926316688),(1244,9335169527061367455961),(1264,72846193360510996046315714),(1277,38689906390261073732845630),(1278,599231896087876840161686528212),(1280,1013427025824710702),(1287,129207314882773)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1247294 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3404ec36503ad 0x3c01b81b3007a 0x15b403786ea806f 0x1baa01ec073027e) (w 0x1b7434f804902da 0x18d423e87770616 0x145201ec073007a 0x3c0e981b30162)) (q (w 0x13b401e80370df6 0x1e543b287930f2e 0x10340014037801e 0x214416885af0bda) (w 0x33c09f806300f6 0x8240ec8221016a 0x1eda01ec8eb040a 0xf3c16c82b900c6))) (q (q (w 0x1ef43c182630756 0x24a401e87590d56 0x22a01ec0c71032 0x842b782690172) (w 0xf3c16c845110de 0x1ecc0a8826306be 0x1a343e0878710fa 0x1e9c3e387c50cce)) (q (w 0x1d7c35787610e06 0x6340c88819007a 0x31c0eb822902e6 0x8601b89290366) (w 0xf3c1c282d909bd 0x206434d82630756 0x1da439f87750452 0x1dbc22687630ede)))) (q (q (q (w 0x24a401087730ed6 0xdf2010c0c7006e 0x8201ec407079e 0xdc0d989af0d22) (w 0x95402580d88043 0x100c41e837d067a 0x12e03881d68093 0x1e02010c1b30042)) (q (w 0xeac205406f859e 0x22e01988e080e3 0x182c34d803300e1 0x1dd43b987270ec6) (w 0x4fc072827e80e3 0xf41d5808f0816 0x1c1422180dd1106 0x89c40c80750a02))) (q (q (w 0x8406381d10452 0x23440b4075806e 0xb82046c0c90242 0x1cc0d988c9115a) (w 0x84046807503a2 0x5b4035408f806e 0x9da035c23502ee 0x8e439c830b0116)) (q (w 0xbdc01e408b8f0a 0x1ac11780b19032 0x23403a81d1011e 0x1aa047c0370042) (w 0xc542ee85af045e 0x8f42768033003a 0x20fc36c82d102b2 0x208c33785e90b7a))))) (q (q (q (q (w 0x23c074859f0b6a 0x23403a81d100e6 0xe42010c0370042 0x12141c380b501ca) (w 0x1424316886f1062 0x37444183ab0616 0x140438283d30886 0x1ae114822700da)) (q (w 0x205c011808d0071 0x74c06482170242 0x74c063806a8047 0xe7c4ca406b8046) (w 0x16ec01980738816 0x1d60e987050886 0x22e356808b0f8d 0xf2046c0cf1245))) (q (q (w 0x23e117881905ea 0x84035802300ea 0x23c2804075806e 0x8401181d300ea) (w 0xefc4ca4075806e 0x94c19f816e811f 0x2ce1e7803d0642 0x100c0298331072d)) (q (w 0x36c08783b9027e 0xe5a05bc7250db2 0x5bc087813f00a6 0x100c1be833104aa) (w 0x1d74205875880a7 0xe7c1dc80db0ec2 0xbfc05b803300a6 0x23c11a81750166)))) (q (q (q (w 0x1d42cf8023011a 0x8601b802100d6 0x19f405e85b70ffd 0x8ec3b286c10696) (w 0x1b3c0a580668047 0x1e1a01bc6650d16 0x1212033c6d1056a 0x52c33d406b817a)) (q (w 0x1aaa03ac6bf0cae 0x1a243b886cd0ba2 0x2de0a586488167 0x102c1d5868f0cd2) (w 0xdc02e80750166 0x8ec3ff856900ce 0x220c2e8806c80eb 0x7442ff80dd07a6))) (q (q (w 0x15a4114822700ea 0x8ec00780230ffe 0x185c20540b98042 0x2ee3ca87930f2e) (w 0x1abc03481290625 0x142436886670f0e 0xeac2e440c38476 0xdb42fe82e90e86)) (q (w 0x1ffc2b483530186 0x211c43487d9112e 0x30e11d87e10c5a 0x31e03481470625) (w 0x1b4433387870d5e 0xeac34d40d58476 0xe7c20280c30ec6 0x1ffc2b480d50816)))))) (q (q (q (q (q (w 0x31c35540c38476 0x8ec36686630f06 0x1e142e186ce818f 0x31c06187730d5a) (w 0x75c0b9805f01aa 0x1ffc2b487d9112e 0x2e411481b30176 0x2e600780210476)) (q (w 0x140438285c31105 0x7440c0828101ba 0x8ec3ec88970172 0x5a205cc021044e) (w 0x5fc03a40c385b2 0x8400780230172 0x143403583d280eb 0x21a4058822f024a))) (q (q (w 0x8bc221406b908e 0x1c4035808b0163 0xeb4059406b8476 0x1d40e8806b0f06) (w 0x2e411d87ff0ad2 0x8e00780210046 0x14540ed818d0135 0x8bc29a83a70b62)) (q (w 0x1cac276840b01f2 0x1b043c887770176 0x1ba43b287930f2e 0x18b430f87450f2a) (w 0x6cc025406b8fc2 0x172203ac0b90097 0xe7c1d584031262 0xe7c13b409b8816)))) (q (q (q (w 0x1d8439d86af065e 0xcba04dc30b0136 0x1e1c3a1840b073e 0x26e11a81750136) (w 0x1d240ed80c30809 0x16c41cf83a70dda 0x5dc07c840b078e 0x49428685bb0e0a)) (q (w 0x180404d80f5045e 0x8ec3ec88970fc2 0x1d741e3808a8137 0x744038809b0f4a) (w 0x2e4011806b00ea 0x1c600780210476 0x17c1b9836d0591 0x1d643d0809d03ae))) (q (q (w 0x165c2d6829480eb 0xe2404c849902ba 0xe7c0f785bf0a72 0xf1c19785010d56) (w 0x6743db807503a2 0x3e404985b1033e 0x1cdc3e287bd0f06 0x1c43d087590d9a)) (q (w 0x2e400781b300d6 0x225c3f0862d0046 0x8e010823b0fb2 0x2614035c4170581) (w 0x18b429a84910f1e 0x1e5c3c884ed0fc2 0x8ec00787950f26 0x19aa038c0230042))))) (q (q (q (q (w 0x5143574075928e 0x514354409b8da2 0x53c22680b98d96 0xdf428e8691141e) (w 0x18b4201883d06a6 0x102c3f0839f0c3e 0x17403a809b09da 0x8411d80370452)) (q (w 0x120201bc0710046 0x220c0a2840b06be 0x1b41e985ff0e0a 0x30e0e88229044e) (w 0x30c063c2270885 0x8411d803703a2 0xc1408340378046 0x1a402e8415077e))) (q (q (w 0x1a2411d86630296 0x17636687c30ee2 0x1740e882270a01 0x1c40118021006e) (w 0x1d84205875c806f 0xdb44fe839f05da 0x1760b9805f06e6 0x1e7418a89850f31)) (q (w 0x100c197849106a6 0x102c316839f0a6a 0x1c140e381770fc2 0x1740eb84430702) (w 0xbb44fe40c3844e 0x17c1b9836d01b3 0x30c3d087590a02 0x6cc0388037044e)))) (q (q (q (w 0xde01180210476 0xd94038c22f0a29 0x7418a869f0f1a 0x1cac1a5867d09da) (w 0x1e5437487970f22 0x30e11d800f0e8a 0x7d2025c0370095 0x36e11d840b073e)) (q (w 0x8bc357809b1289 0x1a3439d8705017a 0x15a406d86d10eea 0xdc061823b0ffe) (w 0x26e02581d10042 0x1ab2061c1451289 0x1b3c05e80c30162 0x26c3b9868b0e72))) (q (q (w 0x1ffc2b4804b03a2 0x26e010823b006e 0x61411783650a01 0xefc20282d908a2) (w 0xd7c05e80c30d56 0x1f0c36687370f7a 0x26c3c986890ee2 0x15a43f08023001e)) (q (w 0x8411d80370ffe 0x6cc04e806a8137 0x66c14e82cc80d7 0x8bc34f80eb0126) (w 0x1e3c03581d10a2a 0x13b429a848f0922 0x1e5c36087910e56 0x8ec3f0862d001e))))))) (q (q (q (q (q (q (w 0x17602e81d680d7 0x10bc3cc84b102bd 0x5dc24887db078e 0xe5a04ec15b046a) (w 0xcbc15b824b002a 0xdb404e8175045e 0xe7c202840306a6 0x187c27685090a6a)) (q (w 0x250420340158c5a 0xcbc1dc83bb05fa 0x543d48761013b 0x6cc035805d03a2) (w 0x8ec01b87e10046 0x17200ac09b0042 0x1e543d2875d013a 0x8ec00781b3002a))) (q (q (w 0x5604d80230042 0x1e4c3ac809d0095 0x3c04d80150f42 0x1c434f40158046) (w 0x2f43ff85690186 0x1b043f1867d0e56 0x1e2011c1d30eca 0x192c092868f02a2)) (q (w 0x540e980210cd6 0x1d40a280b6806f 0x1402025c02100f2 0x2f4047850d090a) (w 0x12c305822f07a6 0x540ea81d3006e 0x2f40a581b8806f 0x1dcc34586cf0cca)))) (q (q (q (w 0x3c01181d5006e 0x8ec00a884710d2 0x51c4a240238042 0x1a7c05a8569006f) (w 0x1cac117811d0ffe 0x1b043f186590a2a 0x110a025c1d503a6 0x89c280870500e6)) (q (w 0xdb44f0405d8476 0x1b34205839f0806 0x1ae36286bb0da2 0x2782038c23b00e5) (w 0x1ce3b080d505da 0x1cdc33180370d55 0x38c1b6807300e2 0x47405a80cb0072))) (q (q (w 0x75411a817503fa 0x1743ff8569042e 0x3c025806b03a6 0x8411d80150046) (w 0x1324243842e806f 0x1014238819b051a 0x123c4fd80930716 0x14d418580f9073e)) (q (w 0x71c0b380dd0816 0x23c28085bb0e0a 0x1ac01b822f0c16 0x1f6444b87e10c5a) (w 0x8c007804b00ba 0x8411d801503a6 0x2d40a388cc806f 0x8bc08e80690d5a))))) (q (q (q (q (w 0xdc36784430cca 0x8411d802303aa 0x133200ac01503a6 0x89c126817701e2) (w 0x63a010c8cf0a32 0xaa2011c1710332 0x8d427080090026 0x7dc12889868013)) (q (w 0x8c46780210012 0x149a004c0150366 0x4e0fb81ff023e 0x56007821b0a29) (w 0x123c29f85d30989 0x8c4115821a806f 0x26e420140398012 0x12a02ec3bd0097))) (q (q (w 0x3741858277073e 0x180444b803700ba 0x1b401987e10fb2 0x16742dd85010702) (w 0x8ac11980150072 0x21fa00ac0090462 0x39407780dd077a 0x1b4217819f0126)) (q (w 0x8ac119849d0b76 0x540e9851502ee 0x24118800f0366 0x8ac3f284e0802b) (w 0x241188015119e 0x5624882828013 0x1caa01bc0a10385 0x12201cc78f0af2)))) (q (q (q (w 0x22cc285808d073e 0x180430187e110ea 0x1cec39984910506 0x187c1af803e8093) (w 0x1bd43a886850c02 0xcc2bc87e10f76 0x2940bd844d0092 0xebc0f48171046a)) (q (w 0x76401c81d107ea 0x2401b8191040a 0xfe348800f0366 0x12639a85790f69) (w 0x142c1938383012d 0x12e3938733069a 0x1dfc4a083050535 0x3e43a985ed069a))) (q (q (w 0x394025857900ca 0x6dc09a8323008a 0x18b443485930ad2 0x211c11687ff00d2) (w 0xd4c11d80890fc2 0xfc02f89af10aa 0x2d41fa80390092 0x82408d81d903d2)) (q (w 0x7440c88235040a 0x1344007817102e6 0xfe0d98009006e 0x261c022c1f30a99) (w 0x1260f181ff115a 0x2401b804b8b76 0x114456405d8366 0x67c21781e303fe)))))) (q (q (q (q (q (w 0xcc2a4816b0a5a 0x6cc01b803f00ba 0x12a01fc0630012 0x2401f81d30952) (w 0x12421740458366 0x6cc2a4852d033e 0x74c4c580330012 0x1a1201fc045007e)) (q (w 0x1b6a022c76d06be 0x98c41e83bd015e 0x12642289290596 0x12e297872510f6) (w 0x15e43a9884d0091 0x1a44115841d0096 0x8140ec803902e6 0xfc11580090322))) (q (q (w 0x206c06e4039801e 0x394077842b015e 0x67c0ec809309c6 0x5dc217806d0af2) (w 0x8cc15685bb0a2a 0x8c400780390456 0x260318009007e 0xe614187d30fb5)) (q (w 0x11da01fc0ed04fd 0x1db43b58491081a 0x27c3ba87710ede 0x1a4c01f870e8093) (w 0x11aa01fc71d0e42 0x1ee433282af05ce 0x1e543b987c70f7e 0x124427680388097)))) (q (q (q (w 0x1e443c7878d0073 0x11b202ec7970f26 0x1caa032c1870972 0x1cd439886510102) (w 0x6a43c640698066 0x1ae3cb87930f22 0x1c639383590e55 0x1a1a039c03300d2)) (q (w 0x7e203cc76f06be 0xd7c3414015802a 0x2cc3c140818ed6 0xe2033c06709da) (w 0x1cdc39a873106be 0x1ccc33987270e76 0x1a3407588a28073 0xc54248809f0da2))) (q (q (w 0x1eea044c0330506 0xa0c18a80890266 0x2260198219029e 0xa0c24880870ee9) (w 0x11604480450102 0x1a1c2c288a30d95 0x18b42b480450ede 0x1f843ff86010c3e)) (q (w 0xa9a022c0390066 0xb0439440878066 0x1f6c30f886f0ade 0x1cc42b1835f09da) (w 0x1c9c39d87370e6a 0x22620b87390ce6 0x1ffc2b482c100cd 0x1da033c417062a))))) (q (q (q (q (w 0x1ebc363876b0582 0x1ba03bc41700ce 0x20d444b88750582 0x1b2c35489a70afe) (w 0x1dbc33086870b0a 0x105c03b87bd0f82 0x1424346406f8066 0xd7c1c240778d12)) (q (w 0xb64200839f00ee 0x1f84300862d098e 0x1de1a98033089a 0x224037808100f2) (w 0x1ab4075898e80df 0x1e63b9868b0d9e 0x1c141e9856101e5 0x89c28a806d038e))) (q (q (w 0x17dc34a406d8696 0x1cdc39a872b0ca2 0x1caa047c0330e76 0x1e4433e869f003a) (w 0x1d1437487970f26 0xd2c036808f01e6 0x12d40d2858a80db 0x1f0c160808a812f)) (q (w 0x1f6c2c3409b8ee6 0xd7c29a86330fa2 0x1c141c083d30922 0x89c2178883038e) (w 0x1ce2022c045013b 0x1b3c05e80c7010e 0x1143b986ad0d16 0x89c04b8964808b)))) (q (q (q (w 0xcc0378078810f 0x105c02280870112 0x126c113896480df 0x21e169849a80f3) (w 0x72c04b809d018d 0x18cc1ac82f28113 0x24422181c703f2 0x25c43c83810a2a)) (q (w 0x7c20b81cb044e 0x7c3a782290426 0x11bc02e40918012 0x12a02ec34b00da) (w 0x13c4356868b02a6 0x3ca02ec05d0f2a 0x26c047806b08de 0x7340e5841700ba))) (q (q (w 0x109443b405d8696 0x250a035c1cb00ca 0x1b0434f872b0ad2 0x1b603980f30ffe) (w 0xcac32c88090d81 0x1e54278804a80e7 0x1b2025c07300da 0x324025809b00e6)) (q (w 0x17411a811d016a 0x12e0e6806b082e 0x7e401983590629 0x16ec28a8443038e) (w 0x1ac304822f01ea 0x7c048804b0396 0xc1c310404b8012 0xd7c41e87db073e)))))))) (q (q (q (q (q (q (q (w 0x1c5c33882fb09da 0x1c6c38f87210e1a 0x12c49480090e3a 0x17634884170112) (w 0xdcc35a80d9007d 0x1e40e8805f135e 0x1c2c38a871f1402 0xfe02580090002)) (q (w 0x10bc248895d0505 0xe0420b81f9012e 0x71c3a782270396 0x220401f81cb018e) (w 0x2402e822710f2 0x84201fc2290426 0xb6401e840704fa 0x108201ec44d08a2))) (q (q (w 0x14741db83b5092e 0x1ed411b85090a6a 0x1be43aa87c10d52 0x53c30f803d0f7a) (w 0xe7c284405d8c5a 0x1dc20187bd0f82 0x544347405f86a6 0x17402280750296)) (q (w 0x18b40a7836100be 0xe401987e10c02 0x181c07b85088073 0x1f6c310862710ea) (w 0x1cc415f84ed089a 0x1c9c39d87370e6a 0x1f8401e40458066 0x20f42cf8052807b)))) (q (q (q (w 0x1424167839f0f02 0x1ef43e086a90e6a 0x18b441a8897007a 0x11411a87e10fb2) (w 0x2424d806b011a 0x1cc201ec03f0096 0x1eb434186a5003a 0x1bc43a687b30f5e)) (q (w 0x2424d806b007a 0x514363401d807e 0x1d405c80670d4a 0x7bc01c801d00de) (w 0x1140e581cd046a 0xfc004849b00d6 0xafc1c2401d8096 0xd4c201839f00be))) (q (q (w 0x11400e808112be 0xfc24d806b0096 0x1fc26a401d8012 0x1bc2cf808d0bd2) (w 0x1a2c33281510116 0x1f0c3b9875d0d5a 0x72c0258235003a 0xfc24d806b039a)) (q (w 0xcc1d4401d8012 0xf4c1c08443038e 0x8bc30585bb03f2 0x126c03581cb003a) (w 0x156a00ec009007e 0xc3c1348267076e 0xd341a785090612 0x187c310886f10ea))))) (q (q (q (q (w 0x1b64276803b0fb6 0x1cb439186d70d2a 0x1c9c39d87370e6a 0x91c1b982488073) (w 0x114416c8405080e 0x258a01dc44d0fc2 0x1b2c2c2803d828e 0xcc01d86a90cc2)) (q (w 0xa9407140398072 0xcc01e403b880e 0x197439886c71196 0xec1a980390d4a) (w 0x2d406280cb0192 0x5d40fe811d115e 0xe60e681cb046a 0x71c28080330369))) (q (q (w 0x3d444085bb03f2 0x72c0258039045e 0x2401f849b00d6 0x51c1534039803a) (w 0x1ab405a80c90d9e 0x1994019822f023a 0x34c01c85ab0886 0xfbc0e581cd003a)) (q (w 0x2401f849b0096 0x74c0e78078803b 0x76004801d0073 0xd401dc2270a2d) (w 0xd62a681e7006e 0xde3cb83590ee9 0x72c1178015085d 0xf60e580b0802b)))) (q (q (q (w 0x5201fc1750619 0x8d42dd85a90c0e 0xfc44083810886 0x126c282806b0396) (w 0x5600e8009006a 0x79c2578083130d 0x24043898b0a9a 0x5437d801d002a)) (q (w 0x79c20e803a802b 0x13b42068302803b 0x13840c882e0806b 0xfe0f587948077) (w 0x5201dc22f0075 0x2424d40158456 0x25f44c34009802a 0x1160388738802b))) (q (q (w 0x1a2004c88f0011 0x13c474404b839a 0xf54348405380ae 0x2c454828a80bb) (w 0x17f4018405f822a 0x13a4105864d0726 0x13bc20e800b07aa 0x138c215805d081e)) (q (w 0xc602e84ef083a 0x17e02f808d081d 0x9c01785fd0159 0x244c018864d0726) (w 0x1074454800b03ce 0x17c088840f126a 0xac4144402780ba 0xbe454840f07aa)))))) (q (q (q (q (q (w 0xc620783d51211 0xf8c48f802f0099 0x221c2a684ad004e 0xf5402f81111152) (w 0x9e02e840f0016 0x1409185331245 0x9e013804d881e 0x9c20780cf0721)) (q (w 0x1b241f0876c80bb 0xf54132805880bf 0x9043b74067881e 0x1a61f086050e4e) (w 0x19c1dd891f0061 0x2c1ea85a10bfa 0x9aa033c8a9081e 0xb14200406b8526))) (q (q (w 0xbc035406d80b2 0x12b403383e3123e 0x2c277854d083a 0x103c44788a9004e) (w 0x17e202ec05d07aa 0x19e2a185990922 0x1761ea869100b9 0x1b2035c8a900d5)) (q (w 0x962036c40f07aa 0xee4295826308ce 0xf8c48f802f00da 0x223c03184ad0dc6) (w 0x153409b88a90d22 0x2c00283d500ba 0x162ae8027081e 0xc420282cb0bf9)))) (q (q (q (w 0x2162013c40f07aa 0x12dc317402f80ce 0xe34138405d8312 0x9c1de82ed05d6) (w 0x4542d085fd0062 0x107445480050016 0x103c27783d50d22 0xefc0134067826e)) (q (w 0x1a4420e8067081e 0x13bc454800b07aa 0x2fc1cc4067826e 0xf54158854d00da) (w 0x1b4151885880db 0x13bc02f8007022a 0x8cc017406f8d9a 0x1b34226840d00de))) (q (q (w 0x22f435b86cb0d8e 0x4dc277805f000a 0x4540368048805f 0xec27780070a86) (w 0xbc1f08727033e 0xd0400288bd06a2 0x19c09b84ef00be 0x13bc033841900ba)) (q (w 0x1e1ea888f0052 0xbe1a183490729 0x12441f986270a3a 0x22fc115885911c6) (w 0x113402f85430d9a 0x22f41ea86910d8e 0x7201dc3e10d96 0xf5434880050456))))) (q (q (q (q (w 0xa8c3b7401d800e 0xec42c876b0ee2 0xf54348801d0456 0xd4402f8005117a) (w 0xba002c137000e 0x88c246401d91c6 0x722017c4b3053a 0xbc20b82730052)) (q (w 0x17f415e87f10632 0x12cc01582ef1086 0x22a40038005053a 0x2c20783d5026e) (w 0xbb40134005809a 0x2294018840f06e6 0xec400280d11152 0x1002003c137083a))) (q (q (w 0x13c2fe80ad0abe 0xf5420880590632 0xa7c45488a5081e 0x14e42d281948017) (w 0x1b2c35b8491033e 0xef41df885900d2 0x7640b2800b073e 0xd043fc83b1040e)) (q (w 0x2294002840f0a86 0x107402f840f110e 0x157427f8137000e 0x1b3446f86ca800f) (w 0x237c3b8400b8d8e 0x2c1f0876b0ede 0xe6414683bd10b2 0x22f405180a7073a)))) (q (q (q (w 0xd4c4a0891f01a2 0xf8c45488a507aa 0x169a013c123081e 0xc2015c82307c2) (w 0x17c01381231152 0xbe4528005000e 0xee3b583e10d8d 0x1263b783e10d95)) (q (w 0x22fc005844d0039 0x1a445e86bd0d9a 0xefc146885900d6 0xe641ce839f077a) (w 0x81c36a88d10152 0x1c45283d50682 0x12401d8123081e 0xbc207888700be))) (q (q (w 0x2aa005c0050056 0x2c14e82c10562 0x105c00283d50056 0xcca005c123000e) (w 0xc200ec00d0226 0x103c44384a5004e 0x3445488a5000a 0x48c005829f003a)) (q (w 0xc82002c3d5000e 0xf541ce839b0772 0x1402f401d881e 0xa7c00e804f042a) (w 0xf54091800b001a 0x161a88137000e 0x1e2138429099d 0x161ea86910009))))))) (q (q (q (q (q (q (w 0x1f02005c9a90e39 0x1efa006c5550a9e 0xe1a00ec54f0aa2 0x20bc2ea800501f2) (w 0xae1378008804f 0x4e433e85650d81 0x260028008805f 0x1401986990889)) (q (w 0xae002802a8063 0x1f1a018c0ef0061 0x5c3c8400d801a 0x4600885ea802f) (w 0xee28a85570885 0x1e5a006c01d0019 0x18643cb4017802e 0x1417c401d86ae))) (q (q (w 0xfe01f86ce8093 0xfda026c005025d 0x140984059800a 0x17e002893280bb) (w 0x1f62033c0050a91 0x143ff4069800a 0x1b6002822c80d7 0x2037c00512c5)) (q (w 0x1413b4001800a 0x1ce00282c280e3 0x15e203ac0050935 0x1421b4077800a) (w 0x1fe00283a080f3 0x3a040c0050125 0x1400c400f800a 0x20e00280ba8033)))) (q (q (q (w 0xe2043c0050b11 0x1431d4039800a 0x16002804a8113 0xcb2025c1e301e1) (w 0x8ac010408b82f2 0x19e3fb8066811b 0xb92034c87500d1 0xc2c024408f83ca)) (q (w 0xc61d580308093 0x156a048c1ff0c61 0x80404a83250086 0x6c2ec807f00e2) (w 0x1bc035856900ba 0x1cc02f827901d6 0xf341e5800c8037 0x10e202879f0eae))) (q (q (w 0x8240be879f08a5 0x8140be831c80bb 0x1be115800c80d7 0x1d5c03581df0b71) (w 0x17602e808f0f3e 0x1d5c11381cb0315 0x70402e81bf0f3e 0x107436d405d80ba)) (q (w 0x1c6460878c80d7 0x1e4c3b280030eed 0x1ce06b88448007 0xe3c980710005) (w 0x1d92038c6f70e21 0x1263c987770092 0x1d943bb861703f5 0x1d9203fc79707d6))))) (q (q (q (q (w 0xfa4041408f817a 0x643f140938476 0x1f204ac22b04de 0x1c4349871f0016) (w 0x439087110ce2 0x8ac0f38025012a 0xd2005c1cf0452 0x162c3cc842f0922)) (q (w 0x14040b380f100ca 0x7642a584db0e0a 0x77c0f3805d0396 0x1e4c03f8092806b) (w 0xd400f80190f2a 0x76410f82290016 0x234115826f03ce 0x81411387e48017))) (q (q (w 0x6f418f40198016 0x1e7c1428448803f 0x73c0e6877b0292 0x89408681130d8a) (w 0x209c00f81610346 0x1a8c1d985090c6e 0x1d2c48582050452 0x5d421289510a02)) (q (w 0x10ac11587a902e6 0x1e942ab800f0e2a 0x23400580190f16 0x1602280048017) (w 0x72c27283e904bd 0x199200cc2330462 0x134c0f8401f839a 0x18404480990652)))) (q (q (q (w 0x201c01340358746 0x2442e28772804f 0x7640138305046a 0x1f1c1d186cf007e) (w 0x8d2013c00b0e72 0x9c1a580c90fde 0xd400840278016 0x1f1c1378027010e)) (q (w 0x2c39c86ad01de 0x440aa801e8023 0x64308803d0d5a 0x81c064832a8023) (w 0x7e11a81cd03ee 0x7e00f81cd08dd 0x10ac13086db0389 0x59c1bf84e5052e))) (q (q (w 0x16ec01981cb045e 0x72c00f822f0e0a 0xd64441402780ea 0x1c1401983a300be) (w 0x72c11780358b76 0xfe0138075007b 0x1a6a01ac1cb0069 0xcc35e87670036)) (q (w 0x1fba00dc73d0dc2 0x6ac355405d8192 0x1b32030c1d903c6 0x81c05a804d00f2) (w 0xc2c3fb856b00c2 0x1644a685eb0bc2 0x1504019801b06b2 0x2d402887c48037)))))) (q (q (q (q (q (w 0x1dd44a682a10616 0x6c01b86d10d5e 0x9bc117805d0a82 0x6e01980190022) (w 0x9bc19c803300bd 0xd400d80190022 0x641378011004e 0x185a00dc00b00ea)) (q (w 0x441bf801b007e 0x2c03a801904de 0x9c137803c8037 0x2c03a80190022) (w 0x1cdc1858726806f 0x1a542df83050122 0x177c4188035006e 0x6c39d83a300b2))) (q (q (w 0x64008802704de 0x1ada00cc00b00ea 0x2c00d801907da 0x66005801b008a) (w 0x6e0d980390601 0x9bc01880330105 0xb1c1f487770036 0x22b40ff87970d3e)) (q (w 0x1cac118822f03ee 0x6e00581cb0a2a 0x160e780330009 0x113426382e703b9) (w 0x9c1f48780804f 0x1df2013c06d0c0e 0x2284002802707d2 0x6cc00580110032)))) (q (q (q (w 0xc040e681cf0036 0x7c45681ff10ee 0x5d4118822f0072 0x1600d81b30016) (w 0xfa406e4011897a 0x72c0d980110032 0x1e3a002c01b000a 0x95c253871300ee)) (q (w 0x76426e837b0e56 0x8142938503001e 0x6440cc8023003a 0x2c03a856703a6) (w 0x13042728005004a 0xcec27040118a32 0x6627e813b0322 0x130400584e50022))) (q (q (w 0x23c41740118a32 0x3bc01880488037 0x1e5c3bb869f0066 0x9bc30b800f0e56) (w 0x7e005800500ea 0x8e360889f001d 0xba013c1d30a29 0x19c00d402f83a2)) (q (w 0x6c1f487768037 0x1cac33e8515005e 0x22cc01288a1001e 0x1d400883ed0046) (w 0x9c011c00b000a 0x155c3d28046804f 0x2c03a8027001e 0x460118011000a))))) (q (q (q (q (w 0x8e07c826f0101 0xd4c0ec81e30005 0x8c0608529130e 0x1e3c3b2819f017a) (w 0x19f436081ff0eee 0x5c401280750e56 0x1400883ed0462 0x53441b40038016)) (q (w 0x1a343ba82450646 0x3c2a986d10e76 0xfb445982310006 0x44002802500ea) (w 0x8c400840038016 0x9e0b884128047 0x5c401380c10115 0x8c117801f03fe))) (q (q (w 0xfa400880050006 0x44118801c8007 0x8ac38340038006 0x84004401f8066) (w 0xfb401987070a8a 0x1b6200fc1af003e 0xcc014804f0442 0x8843954021888e)) (q (w 0xcc1038021102e 0x19dc21e858e8043 0x22b4009824f1192 0x3fc02b823502e2) (w 0x23439286d900e6 0x111c01080cf0c6a 0x2428c84c10066 0x1ec1f340138a8a)))) (q (q (q (w 0x334046872b0db2 0x15140048033019e 0x79442940218026 0xe4410380290e56) (w 0xcc00980210286 0x7c2a2800f07da 0x11740294013835e 0x40441084bb00aa)) (q (w 0x2141f68479019e 0x2140a0401f8976 0x4c0d783ed003e 0x221c002854c8027) (w 0xf94005401f8976 0x2342a280090043 0x8c00f88b28047 0x21b2009c013024e))) (q (q (w 0x782011c02d096e 0x8c2a6402783a2 0x74402583668047 0x11ea014c2050a32) (w 0x22017c72b04b6 0x5c35940298052 0x764007802f0f2e 0x1d4a00bc063040a)) (q (w 0x101408287570922 0x1a429b8535073e 0x1cec03b87ba805f 0x13cc2758017005e) (w 0xd9c0cc80630a4e 0x76401481d70ace 0x244678023040a 0x146411f40178002))))))))) (q (q (q (q (w 0x24103820903ee 0x6440eb4017802e 0xbdc1e788aa8047 0x7440fb80f08053) (w 0x7c00b402f8a32 0x8c401340178026 0x12dc21e8028803f 0x9c00a8371049e)) (q (w 0xb446781cd0912 0x7a00ac205040e 0xb400a801d119e 0x5600b8205040e) (w 0x8c41c085550885 0x5200fc00d03a2 0x5600b801f005e 0x10a00cc1710031))) (q (q (w 0xf2a00fc7570bfa 0x7c2a887610bfa 0x742b3823506d6 0x5cc0b880170032) (w 0x18c03584e08033 0x1014020853d0d22 0xb54270401d8bfa 0x64400e825d00c6)) (q (w 0x34450875d02e2 0x138200fc55502e6 0x8c251801d12ae 0x223c031884d1252) (w 0x2284006801f0eae 0x5c0b881730032 0x540eb400d802a 0x1c12006c88f001a)))) (q (q (q (w 0x264c00640158a9e 0x74c118803a801b 0x16c1e4401789fa 0x1c4228041080a) (w 0x6a003c4ad05ea 0x1ddc117869f028a 0x19f41f683e90d82 0x4012800f0e56)) (q (w 0xf9400280030022 0x8ac000c013001a 0x2c046802a8007 0x22001c0010006) (w 0xf94000808d00de 0x23400040038006 0x89c00a80c6800b 0x5c0bb80068017))) (q (w 0x240e9800b0462 0xe00280030002 0x180210001 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  intro h55 h59 h61 h80 h91 h92 h96 h103 h107 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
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
  have u39 := (R u103 Z1958 103)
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
  have good : Claims4 f s1247294 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z1334 82),(R Z2482 u128 128),Z3826⟩,⟨(R u103 Z344 103),(R u98 Z1836 98),Z2739,Z3933⟩,⟨Z648,Z2055,Z2992,Z4014⟩,⟨(R u91 Z952 91),Z2281,Z3463,Z4129⟩⟩,⟨⟨(R u1 Z104 1),(R u94 Z1479 94),(R u34 (R u18 Z2560 18) 34),Z3859⟩,⟨(R u65 Z441 65),(R u103 Z1894 103),Z2787,Z3953⟩,⟨(R u94 Z703 94),(R Z2114 u107 107),(R Z3096 u59 59),Z4033⟩,⟨Z1043,Z2331,Z3594,Z4148⟩⟩,⟨⟨(R u1 Z206 1),(R u34 (R u1 Z1666 1) 34),Z2636,Z3884⟩,⟨Z530,(R u98 Z1948 98),(R Z2880 u55 55),Z3972⟩,⟨(R (R Z775 u80 80) u95 95),(R u98 Z2161 98),(R (R Z3224 u125 125) u128 128),Z4083⟩,⟨(R u88 Z1159 88),Z2361,Z3697,Z4164⟩⟩,⟨⟨(R Z270 u2 2),(R u98 Z1742 98),Z2682,Z3914⟩,⟨(R (R Z616 u80 80) u92 92),Z2028,(R (R Z2959 u123 123) u125 125),(R Z3995 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2236,Z3327,Z4102⟩,⟨(R u91 Z1264 91),(R u63 Z2401 63),Z3759,(R u91 Z1264 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R (R Z2487 u80 80) u128 128),Z3830⟩,⟨(R Z378 u24 24),(R u98 Z1840 98),(R Z2750 u125 125),Z3937⟩,⟨Z656,Z2067,Z2998,Z4020⟩,⟨(R u91 Z963 91),(R Z2300 u61 61),Z3488,Z4133⟩⟩,⟨⟨(R u65 Z126 65),(R u96 (R u94 Z1529 94) 96),(R u98 (R u82 Z2586 82) 98),Z3866⟩,⟨(R u65 Z449 65),(R u34 Z1906 34),(R u127 Z2834 127),Z3957⟩,⟨Z725,(R u34 Z2125 34),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4055⟩,⟨Z1069,Z2336,Z3620,Z4152⟩⟩,⟨⟨(R u1 Z213 1),(R u98 (R u65 Z1692 65) 98),(R Z2646 u123 123),Z3896⟩,⟨(R u91 Z544 91),(R u103 Z1995 103),(R u88 Z2895 88),Z3976⟩,⟨Z781,Z2175,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4088⟩,⟨(R Z1181 u95 95),Z2369,Z3718,(R Z1181 u95 95)⟩⟩,⟨⟨Z308,Z1766,Z2696,Z3918⟩,⟨Z620,(R u103 Z2039 103),(R (R Z2964 u123 123) u125 125),Z3999⟩,⟨(R u18 Z894 18),Z2243,Z3337,(R Z4117 u107 107)⟩,⟨(R u91 Z1277 91),(R u127 (R u103 Z2422 103) 127),Z3763,(R u91 Z1277 91)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1415 u27 27) u32 32),Z2512,Z3835⟩,⟨(R u1 Z408 1),Z1872,Z2755,Z3942⟩,⟨Z660,Z2083,Z3007,Z4025⟩,⟨(R u88 (R u82 Z997 82) 88),Z2311,Z3538,Z4137⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u94 Z1539 94) 96),Z2598,Z3875⟩,⟨Z472,(R u34 Z1918 34),(R u127 Z2843 127),Z3961⟩,⟨Z748,(R u98 Z2145 98),Z3194,Z4059⟩,⟨(R u18 Z1095 18),Z2343,Z3639,Z4156⟩⟩,⟨⟨(R u65 Z232 65),(R u34 (R Z1729 u2 2) 34),Z2655,Z3902⟩,⟨(R Z560 u107 107),(R u103 Z2007 103),Z2912,Z3980⟩,⟨Z788,(R Z2196 u59 59),(R u63 Z3266 63),Z4093⟩,⟨(R u96 (R u88 Z1225 88) 96),Z2377,Z3724,(R u96 (R u88 Z1225 88) 96)⟩⟩,⟨⟨(R u103 Z330 103),(R u103 Z1779 103),Z2707,Z3922⟩,⟨Z630,(R u103 Z2043 103),Z2969,Z4005⟩,⟨(R u82 Z907 82),Z2266,Z3392,(R Z4121 u107 107)⟩,⟨(R u18 Z1297 18),Z2446,Z3784,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1471 u30 30) u61 61),Z2539,Z3848⟩,⟨(R u1 Z426 1),(R u103 Z1881 103),Z2767,Z3948⟩,⟨Z669,Z2096,Z3071,Z4029⟩,⟨(R u88 (R u82 Z1009 82) 88),(R Z2325 u125 125),Z3561,Z4142⟩⟩,⟨⟨(R Z190 u66 66),(R u63 Z1569 63),Z2624,Z3880⟩,⟨Z516,(R u98 Z1936 98),(R u127 Z2850 127),Z3967⟩,⟨(R (R Z771 u80 80) u95 95),(R u98 Z2154 98),(R (R Z3201 u30 30) u61 61),Z4063⟩,⟨(R (R Z1154 u24 24) u55 55),Z2356,Z3651,Z4160⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1736 98),Z2678,Z3909⟩,⟨Z588,Z2011,(R (R Z2935 u59 59) u61 61),Z3986⟩,⟨Z830,Z2229,(R u63 Z3272 63),Z4098⟩,⟨Z1235,(R u63 Z2388 63),Z3739,Z1235⟩⟩,⟨⟨Z340,(R u34 Z1810 34),(R (R Z2724 u55 55) u61 61),(R Z3929 u107 107)⟩,⟨Z634,(R u103 Z2047 103),Z2978,Z4009⟩,⟨Z917,(R Z2270 u107 107),Z3456,Z4125⟩,⟨(R u82 Z1322 82),Z2459,Z3801,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R u91 Z1388 91) u92 92) u95 95),(R (R Z2484 u80 80) u128 128),Z3827⟩,⟨(R u103 Z345 103),(R u98 Z1837 98),(R Z2747 u125 125),Z3934⟩,⟨Z651,Z2063,Z2994,Z4015⟩,⟨Z953,Z2283,Z3464,Z4130⟩⟩,⟨⟨(R u65 Z115 65),(R u94 Z1481 94),(R u34 (R u18 Z2561 18) 34),Z3860⟩,⟨(R u65 Z443 65),Z1898,(R Z2802 u86 86),Z3954⟩,⟨(R u94 Z716 94),Z2117,Z3111,Z4051⟩,⟨Z1063,Z2332,Z3595,Z4149⟩⟩,⟨⟨(R u1 Z207 1),(R u34 (R u1 Z1668 1) 34),(R Z2641 u123 123),Z3885⟩,⟨Z539,(R u98 Z1950 98),(R (R Z2881 u24 24) u55 55),Z3973⟩,⟨(R Z776 u95 95),Z2171,(R u63 Z3235 63),Z4084⟩,⟨(R u88 Z1161 88),Z2363,Z3703,Z4165⟩⟩,⟨⟨Z275,(R u98 (R Z1745 u66 66) 98),Z2690,Z3915⟩,⟨(R (R Z617 u80 80) u92 92),Z2029,(R (R Z2960 u123 123) u125 125),(R Z3996 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2239,Z3328,(R Z4114 u107 107)⟩,⟨(R u91 Z1265 91),(R u127 Z2411 127),Z3760,(R u91 Z1265 91)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2488,Z3831⟩,⟨(R Z379 u24 24),(R u98 Z1841 98),(R Z2751 u125 125),Z3938⟩,⟨Z657,Z2076,Z3001,Z4021⟩,⟨Z966,(R Z2302 u61 61),Z3495,Z4134⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u94 Z1530 94) 96),(R u98 (R u82 Z2587 82) 98),Z3868⟩,⟨(R u65 Z450 65),(R u34 Z1910 34),(R u127 Z2837 127),Z3958⟩,⟨Z735,(R u34 Z2128 34),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4056⟩,⟨(R Z1070 u86 86),Z2339,Z3632,Z4153⟩⟩,⟨⟨(R u65 Z221 65),(R u98 (R u65 Z1694 65) 98),Z2647,Z3897⟩,⟨(R u91 Z546 91),(R u103 Z2000 103),(R u88 Z2901 88),Z3977⟩,⟨Z782,(R Z2191 u59 59),(R u127 Z3260 127),Z4090⟩,⟨(R u96 (R u88 Z1213 88) 96),Z2370,Z3719,(R u96 (R u88 Z1213 88) 96)⟩⟩,⟨⟨Z314,(R Z1768 u39 39),Z2697,Z3919⟩,⟨Z621,(R u103 Z2040 103),Z2965,Z4000⟩,⟨(R u18 (R Z900 u2 2) 18),Z2261,Z3339,(R Z4118 u107 107)⟩,⟨Z1280,(R u127 Z2424 127),Z3764,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1447,Z2525,Z3837⟩,⟨(R u1 Z417 1),(R Z1874 u39 39),Z2756,Z3943⟩,⟨Z664,Z2086,Z3015,Z4026⟩,⟨(R u82 Z999 82),Z2320,Z3540,Z4138⟩⟩,⟨⟨Z146,(R u96 (R u94 Z1542 94) 96),(R (R Z2615 u55 55) u59 59),Z3876⟩,⟨(R Z510 u66 66),(R u34 Z1922 34),(R u127 (R u103 Z2846 103) 127),Z3962⟩,⟨Z749,(R u98 Z2148 98),(R Z3198 u61 61),Z4060⟩,⟨Z1129,Z2345,Z3641,Z4157⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1730 98),Z2656,Z3905⟩,⟨Z565,(R u103 Z2008 103),Z2922,Z3981⟩,⟨Z790,Z2223,(R u63 Z3267 63),Z4094⟩,⟨(R u96 (R u88 Z1226 88) 96),Z2380,Z3733,(R u96 (R u88 Z1226 88) 96)⟩⟩,⟨⟨Z331,(R u103 Z1791 103),Z2710,Z3924⟩,⟨Z631,(R u103 Z2044 103),Z2971,Z4006⟩,⟨(R u82 Z909 82),Z2267,Z3399,(R Z4122 u107 107)⟩,⟨(R u18 Z1302 18),Z2450,Z3786,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1472 u30 30) u61 61),Z2541,Z3849⟩,⟨(R u65 Z434 65),Z1887,Z2768,(R Z3950 u107 107)⟩,⟨Z671,Z2100,Z3086,Z4030⟩,⟨Z1023,(R Z2326 u125 125),Z3586,Z4143⟩⟩,⟨⟨Z194,(R u63 Z1573 63),Z2627,Z3881⟩,⟨Z517,(R u98 Z1937 98),(R u127 (R u103 Z2852 103) 127),Z3968⟩,⟨(R Z772 u80 80),(R u98 Z2157 98),Z3220,Z4064⟩,⟨(R Z1155 u55 55),Z2357,Z3661,Z4161⟩⟩,⟨⟨Z244,(R u98 Z1737 98),Z2679,Z3911⟩,⟨Z590,Z2025,(R (R Z2938 u59 59) u61 61),Z3990⟩,⟨(R u18 (R u1 Z833 1) 18),Z2230,Z3317,Z4099⟩,⟨Z1242,(R u63 Z2392 63),Z3741,Z1242⟩⟩,⟨⟨(R u103 Z341 103),(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3930⟩,⟨Z643,Z2051,Z2989,Z4010⟩,⟨Z936,(R Z2271 u107 107),Z3458,Z4126⟩,⟨(R u82 Z1323 82),Z2460,Z3803,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R (R Z2485 u80 80) u128 128),Z3828⟩,⟨(R u103 Z346 103),(R u98 Z1838 98),(R Z2748 u125 125),Z3935⟩,⟨Z653,Z2064,Z2995,Z4016⟩,⟨(R u91 Z960 91),(R Z2297 u61 61),Z3465,Z4131⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3861⟩,⟨(R u65 Z446 65),Z1903,(R Z2804 u86 86),Z3955⟩,⟨(R Z719 u80 80),(R u34 Z2119 34),(R (R Z3118 u123 123) u128 128),Z4052⟩,⟨Z1064,Z2333,Z3596,Z4150⟩⟩,⟨⟨(R u1 Z211 1),(R u34 (R u1 Z1669 1) 34),(R Z2642 u123 123),Z3886⟩,⟨(R u91 Z541 91),(R u103 Z1987 103),(R (R Z2883 u24 24) u55 55),Z3974⟩,⟨Z778,Z2172,(R u63 Z3236 63),Z4085⟩,⟨(R u88 Z1162 88),Z2367,Z3706,Z4166⟩⟩,⟨⟨Z300,Z1746,Z2691,Z3916⟩,⟨Z618,Z2030,(R (R Z2961 u123 123) u125 125),Z3997⟩,⟨(R u82 (R u65 Z864 65) 82),Z2241,Z3331,(R Z4115 u107 107)⟩,⟨(R u91 Z1273 91),(R u127 (R u103 Z2416 103) 127),Z3761,(R u91 Z1273 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1410,Z2499,Z3832⟩,⟨(R u88 Z385 88),Z1852,(R Z2752 u125 125),Z3939⟩,⟨Z658,Z2077,Z3003,(R Z4023 u107 107)⟩,⟨Z970,Z2307,Z3496,Z4135⟩⟩,⟨⟨(R u65 Z128 65),(R u94 Z1536 94),Z2594,Z3873⟩,⟨(R u65 Z452 65),(R u34 Z1911 34),(R u127 (R u103 Z2840 103) 127),Z3959⟩,⟨Z736,(R u34 Z2134 34),(R (R Z3123 u92 92) u128 128),Z4057⟩,⟨(R Z1072 u86 86),Z2341,Z3633,Z4154⟩⟩,⟨⟨(R u65 Z226 65),(R u98 (R u65 Z1695 65) 98),Z2652,Z3899⟩,⟨(R u91 Z550 91),(R u103 Z2005 103),(R u88 Z2904 88),Z3978⟩,⟨Z784,(R Z2193 u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4091⟩,⟨(R u96 (R u88 Z1216 88) 96),Z2371,Z3721,(R u96 (R u88 Z1216 88) 96)⟩⟩,⟨⟨Z317,(R Z1769 u39 39),Z2699,Z3920⟩,⟨Z622,(R u103 Z2041 103),Z2966,Z4002⟩,⟨(R u82 Z901 82),Z2262,Z3341,(R Z4119 u107 107)⟩,⟨Z1286,(R u127 (R u103 Z2428 103) 127),Z3765,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1469 u30 30) u61 61),Z2537,Z3839⟩,⟨(R u1 Z421 1),(R Z1875 u39 39),Z2757,Z3945⟩,⟨Z665,Z2088,Z3016,Z4027⟩,⟨(R u82 Z1000 82),(R Z2323 u125 125),Z3543,Z4139⟩⟩,⟨⟨Z159,(R u94 (R Z1551 u86 86) 94),(R (R Z2616 u55 55) u59 59),Z3877⟩,⟨Z512,(R u34 Z1924 34),(R u127 Z2847 127),Z3963⟩,⟨Z750,(R u98 Z2151 98),(R (R Z3199 u30 30) u61 61),Z4061⟩,⟨(R (R Z1151 u24 24) u55 55),Z2348,Z3642,Z4158⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1732 98),Z2664,(R Z3907 u107 107)⟩,⟨Z573,(R u103 Z2009 103),(R (R Z2933 u59 59) u61 61),Z3982⟩,⟨Z792,Z2224,(R u63 Z3269 63),Z4095⟩,⟨(R u96 (R u88 Z1228 88) 96),Z2382,Z3735,(R u96 (R u88 Z1228 88) 96)⟩⟩,⟨⟨(R u103 Z333 103),(R Z1796 u107 107),(R (R Z2721 u55 55) u61 61),Z3926⟩,⟨Z632,(R u103 Z2045 103),Z2972,Z4007⟩,⟨(R u82 Z914 82),Z2268,Z3439,(R Z4123 u107 107)⟩,⟨(R u18 Z1303 18),Z2456,Z3787,(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1473 u61 61),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u65 Z437 65),(R u103 Z1892 103),Z2781,Z3951⟩,⟨(R Z694 u30 30),Z2109,(R Z3092 u59 59),Z4031⟩,⟨Z1037,(R Z2328 u125 125),Z3589,Z4144⟩⟩,⟨⟨(R u1 Z195 1),Z1659,Z2630,Z3882⟩,⟨Z519,(R u98 Z1942 98),Z2859,(R Z3970 u107 107)⟩,⟨(R (R Z773 u80 80) u95 95),(R u98 Z2158 98),(R u94 Z3222 94),(R Z4081 u107 107)⟩,⟨(R u88 Z1156 88),Z2358,Z3666,Z4162⟩⟩,⟨⟨Z249,(R u98 Z1739 98),Z2680,Z3912⟩,⟨(R (R Z612 u80 80) u92 92),Z2026,Z2947,Z3991⟩,⟨(R u18 (R u1 Z838 1) 18),Z2231,Z3321,Z4100⟩,⟨(R Z1259 u27 27),(R u63 Z2394 63),Z3756,(R Z1259 u27 27)⟩⟩,⟨⟨(R u103 Z342 103),(R u98 Z1827 98),Z2732,Z3931⟩,⟨Z645,Z2052,Z2990,Z4012⟩,⟨(R u91 Z948 91),(R Z2273 u107 107),Z3460,Z4127⟩,⟨(R u94 (R u82 Z1331 82) 94),Z2461,Z3806,(R u94 (R u82 Z1331 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R (R Z2486 u80 80) u128 128),Z3829⟩,⟨(R Z374 u24 24),(R u98 Z1839 98),Z2749,Z3936⟩,⟨Z654,Z2065,Z2997,Z4018⟩,⟨(R u91 Z961 91),(R Z2299 u61 61),Z3467,Z4132⟩⟩,⟨⟨(R u65 Z125 65),(R u96 (R u94 Z1527 94) 96),(R u98 (R u82 Z2583 82) 98),Z3862⟩,⟨(R u65 Z447 65),Z1905,(R Z2805 u86 86),Z3956⟩,⟨Z724,(R u34 Z2122 34),(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z4054 u107 107)⟩,⟨Z1065,Z2335,Z3613,Z4151⟩⟩,⟨⟨(R u1 Z212 1),(R u98 (R u65 Z1689 65) 98),(R Z2644 u123 123),Z3895⟩,⟨Z543,(R u103 Z1994 103),(R (R Z2884 u24 24) u55 55),Z3975⟩,⟨Z779,Z2174,(R u63 Z3246 63),Z4086⟩,⟨(R u88 Z1165 88),Z2368,Z3716,Z4167⟩⟩,⟨⟨Z302,Z1754,Z2693,Z3917⟩,⟨Z619,Z2031,(R Z2962 u123 123),Z3998⟩,⟨(R u82 (R u65 Z866 65) 82),Z2242,Z3335,(R Z4116 u107 107)⟩,⟨(R u91 Z1274 91),(R u127 Z2418 127),Z3762,(R u91 Z1274 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1414,Z2511,Z3833⟩,⟨(R u88 Z389 88),Z1860,Z2753,Z3940⟩,⟨Z659,Z2080,Z3004,Z4024⟩,⟨(R u18 Z972 18),Z2309,Z3536,Z4136⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u94 Z1538 94) 96),Z2597,Z3874⟩,⟨Z460,(R u34 Z1916 34),(R u127 Z2841 127),Z3960⟩,⟨Z747,(R u34 Z2137 34),Z3177,Z4058⟩,⟨(R u18 Z1083 18),Z2342,Z3637,Z4155⟩⟩,⟨⟨(R u65 Z231 65),(R u34 Z1719 34),Z2653,Z3900⟩,⟨(R u91 Z555 91),(R u103 Z2006 103),(R Z2906 u128 128),Z3979⟩,⟨Z786,(R Z2195 u59 59),(R u63 Z3265 63),Z4092⟩,⟨(R u96 (R u88 Z1217 88) 96),Z2374,Z3722,(R u96 (R u88 Z1217 88) 96)⟩⟩,⟨⟨Z328,(R u103 Z1778 103),Z2700,Z3921⟩,⟨Z628,(R u103 Z2042 103),Z2968,Z4004⟩,⟨(R u82 Z903 82),Z2265,Z3375,(R Z4120 u107 107)⟩,⟨Z1288,Z2435,Z3773,Z1288⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1470 u30 30) u61 61),Z2538,Z3840⟩,⟨(R u1 Z424 1),(R u103 Z1880 103),Z2762,Z3947⟩,⟨Z666,Z2089,Z3017,Z4028⟩,⟨(R u88 (R u82 Z1008 82) 88),Z2324,Z3559,Z4140⟩⟩,⟨⟨Z175,(R u63 Z1568 63),(R (R Z2619 u55 55) u59 59),Z3878⟩,⟨Z513,(R u98 Z1932 98),(R u127 (R u103 Z2849 103) 127),Z3965⟩,⟨Z761,(R u98 Z2152 98),(R (R Z3200 u30 30) u61 61),Z4062⟩,⟨(R (R Z1153 u24 24) u55 55),Z2349,Z3644,Z4159⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1735 98),Z2665,Z3908⟩,⟨Z574,(R u103 Z2010 103),(R (R Z2934 u59 59) u61 61),Z3985⟩,⟨Z795,Z2228,(R u63 Z3270 63),Z4096⟩,⟨(R u88 (R Z1231 u86 86) 88),(R u63 Z2385 63),Z3737,(R u88 (R Z1231 u86 86) 88)⟩⟩,⟨⟨(R u103 Z335 103),Z1799,(R (R Z2722 u55 55) u61 61),Z3927⟩,⟨Z633,(R u103 Z2046 103),Z2977,Z4008⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z2269,Z3449,Z4124⟩,⟨(R u94 (R u82 Z1319 82) 94),Z2458,Z3789,(R u94 (R u82 Z1319 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u94 Z1478 94),(R u34 (R u18 Z2557 18) 34),Z3858⟩,⟨(R u65 Z440 65),(R u103 Z1893 103),Z2782,Z3952⟩,⟨(R Z695 u30 30),(R Z2112 u107 107),(R Z3094 u59 59),Z4032⟩,⟨Z1038,Z2329,Z3591,Z4146⟩⟩,⟨⟨(R u1 Z200 1),(R u34 (R u1 Z1663 1) 34),Z2633,Z3883⟩,⟨Z525,(R u98 Z1943 98),Z2871,Z3971⟩,⟨(R (R Z774 u80 80) u95 95),(R u98 Z2160 98),(R u94 Z3223 94),(R Z4082 u107 107)⟩,⟨(R u88 Z1158 88),Z2359,Z3670,Z4163⟩⟩,⟨⟨Z261,(R u98 Z1740 98),Z2681,Z3913⟩,⟨(R (R Z614 u80 80) u92 92),Z2027,Z2948,Z3992⟩,⟨(R u18 (R u1 Z840 1) 18),Z2233,Z3323,Z4101⟩,⟨(R u91 Z1262 91),(R u63 Z2398 63),Z3758,(R u91 Z1262 91)⟩⟩,⟨⟨Z343,(R u98 Z1828 98),Z2733,Z3932⟩,⟨Z646,Z2054,Z2991,Z4013⟩,⟨(R u91 Z951 91),Z2276,Z3462,Z4128⟩,⟨(R u94 (R u82 Z1332 82) 94),Z2463,Z3823,(R u94 (R u82 Z1332 82) 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
