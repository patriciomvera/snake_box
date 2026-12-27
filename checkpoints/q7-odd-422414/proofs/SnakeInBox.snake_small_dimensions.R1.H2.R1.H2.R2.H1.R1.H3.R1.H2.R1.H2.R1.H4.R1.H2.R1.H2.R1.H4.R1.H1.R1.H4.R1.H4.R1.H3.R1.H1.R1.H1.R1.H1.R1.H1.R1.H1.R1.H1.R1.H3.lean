import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2521792 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 1089973376486105234) (lf 15638257865) (lf 141838208024582)) (node (lf 7674638256168252850312) (lf 1581121) (lf 136905641320661) (lf 7674638256168252850312)) (node (lf 53328528777241) (lf 114912858300559) (lf 85772107743256) (lf 53328528777241)) (node (lf 129204361715851) (lf 123709622395033) (lf 136355683172466) (lf 129204361715851))) (node (node (lf 92919001325703) (lf 100617260679318) (lf 130307900137643) (lf 92919001325703)) (node (lf 99516339626131) (lf 6912860231) (lf 974903) (lf 99516339626131)) (node (lf 123708011454617) (lf 114912858316945) (lf 136349911810076) (lf 123708011454617)) (node (lf 15906218125) (lf 6510321693) (lf 15906218125) (lf 15906218125))) (node (node (lf 11476885643) (lf 138001394393267) (lf 7449960527) (lf 11476885643)) (node (lf 100065692762246) (lf 14027399305) (lf 70376529690716) (lf 100065692762246)) (node (lf 127005338443943) (lf 942163) (lf 105565330604086) (lf 127005338443943)) (node (lf 106114751783085) (lf 123710025212065) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 113811198697607) (lf 106115557187765) (lf 531488535422451762) (lf 113811198697607)) (node (lf 102264984453258) (lf 14027432139) (lf 8658034785) (lf 102264984453258)) (node (lf 15637815465) (lf 64877092290630) (lf 128655746220096) (lf 15637815465)) (node (lf 7084346957107568115856) (lf 15705358563) (lf 7084346957107568115856) (lf 7084346957107568115856)))) (node (node (node (lf 9799024774) (lf 12685058197) (lf 16712016073) (lf 9799024774)) (node (lf 12013707411) (lf 4722659250934043246624) (lf 136355885498580) (lf 12013707411)) (node (lf 35736342700049) (lf 122609439694991) (lf 123155503644696) (lf 35736342700049)) (node (lf 1053937981860438154) (lf 1008925627771322520) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 900803498022609030) (lf 35737953558553) (lf 1126029664987136170) (lf 900803498022609030)) (node (lf 117108525703317) (lf 127007083520135) (lf 4722911483303528562744) (lf 117108525703317)) (node (lf 1008911880453062800) (lf 15101206735) (lf 1572928) (lf 1008911880453062800)) (node (lf 4058562945784431820814) (lf 123160135106716) (lf 4058562945784431820814) (lf 4058562945784431820814))) (node (node (lf 95118293082253) (lf 102816351084699) (lf 7449731119) (lf 95118293082253)) (node (lf 119307817394325) (lf 8560262142083443769480) (lf 1056887) (lf 119307817394325)) (node (lf 100617059360903) (lf 14564368595) (lf 128655075131446) (lf 100617059360903)) (node (lf 97318524493969) (lf 123709890961617) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 927837190414786694) (lf 103916399599773) (lf 134706483716275) (lf 927837190414786694)) (node (lf 121506840682651) (lf 14832771277) (lf 3178789) (lf 121506840682651)) (node (lf 58827026571307) (lf 64876689539094) (lf 128656685744206) (lf 58827026571307)) (node (lf 102816619602099) (lf 4353927054535982596134) (lf 102816619602099) (lf 102816619602099)))) (node (node (node (lf 10134610055) (lf 1499191) (lf 1117020816129196200) (lf 10134610055)) (node (lf 14161207443) (lf 106115489988768) (lf 8121147495) (lf 14161207443)) (node (lf 88521223381137) (lf 936862535504150670) (lf 1277980) (lf 88521223381137)) (node (lf 12684992683) (lf 6174687306) (lf 12684992683) (lf 12684992683))) (node (node (lf 1138699) (lf 35737953542169) (lf 1941613) (lf 1138699)) (node (lf 1237015) (lf 126457260597382) (lf 16712106216) (lf 1237015)) (node (lf 1482921) (lf 123709085556881) (lf 1917034) (lf 1482921)) (node (lf 97318524477583) (lf 15034212558) (lf 97318524477583) (lf 97318524477583))) (node (node (lf 1171471) (lf 1126003273486450858) (lf 15638077617) (lf 1171471)) (node (lf 972861642219094152) (lf 129206375243915) (lf 974911) (lf 972861642219094152)) (node (lf 819750800968704134) (lf 14832836821) (lf 113262180548666) (lf 819750800968704134)) (node (lf 11879702673) (lf 1013431976714764496) (lf 11879702673) (lf 11879702673))) (node (node (lf 114909770817679) (lf 851282596235411612) (lf 1126034063570518226) (lf 114909770817679)) (node (lf 6936696433977169445004) (lf 15906480269) (lf 3293509) (lf 6936696433977169445004)) (node (lf 102816082665643) (lf 6510288921) (lf 128657893703776) (lf 102816082665643)) (node (lf 133603213615283) (lf 127558852821190) (lf 133603213615283) (lf 133603213615283)))) (node (node (node (lf 13355901063) (lf 100617327796375) (lf 495454789460115498) (lf 13355901063)) (node (lf 7748434236364146507923) (lf 1745097) (lf 974963) (lf 7748434236364146507923)) (node (lf 123705863938193) (lf 1712209) (lf 123155772080156) (lf 123705863938193)) (node (lf 11879686285) (lf 1810525) (lf 11879686285) (lf 11879686285))) (node (node (lf 13624254603) (lf 279256166205636650) (lf 130307900154029) (lf 13624254603)) (node (lf 819738705199775878) (lf 15638012103) (lf 16846315755) (lf 819738705199775878)) (node (lf 56628540203047) (lf 14027399313) (lf 105564793733166) (lf 56628540203047)) (node (lf 96768768655502) (lf 576514084792041504) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 96216999387271) (lf 1548349) (lf 15839396016) (lf 96216999387271)) (node (lf 3959660571) (lf 128656686538890) (lf 2048222) (lf 3959660571)) (node (lf 11879653543) (lf 14832803989) (lf 136351925076026) (lf 11879653543)) (node (lf 106114751733905) (lf 1013430876934635680) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 6493974569610265067656) (lf 4362592303) (lf 9224471048769685307570) (lf 6493974569610265067656)) (node (lf 8117414155484147122316) (lf 495439944778072134) (lf 1179664) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 136904298930389) (lf 133056342933606) (lf 129205167038635)) (node (lf 133602945163411) (lf 127008761233574) (lf 133602945163411) (lf 133602945163411))))) (node (node (node (node (lf 1138823) (lf 12685058227) (lf 15638257833) (lf 1138823)) (node (lf 7674638256168252833928) (lf 4722659250934311747632) (lf 136905641320629) (lf 7674638256168252833928)) (node (lf 35736342732817) (lf 122609573945543) (lf 1245208) (lf 35736342732817)) (node (lf 129205167022219) (lf 136904298930329) (lf 129205167022219) (lf 129205167022219))) (node (node (lf 92919001391241) (lf 12282282134) (lf 138004481728683) (lf 92919001391241)) (node (lf 117108525670547) (lf 6912794631) (lf 2039929) (lf 117108525670547)) (node (lf 123708011454609) (lf 123709085573321) (lf 1425454) (lf 123708011454609)) (node (lf 1433647) (lf 123709890928797) (lf 1433647) (lf 1433647))) (node (node (lf 13624369291) (lf 103916399583387) (lf 7449960495) (lf 13624369291)) (node (lf 1253401) (lf 15638143177) (lf 70376529690684) (lf 1253401)) (node (lf 100616656707719) (lf 133604958691475) (lf 113261912113206) (lf 100616656707719)) (node (lf 97318524526737) (lf 123710025179345) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 783705509597364358) (lf 106115557187757) (lf 531488535422320690) (lf 783705509597364358)) (node (lf 3394471143134332141588) (lf 14832738507) (lf 8658034753) (lf 3394471143134332141588)) (node (lf 15637749897) (lf 48384015122454) (lf 136352327729216) (lf 15637749897)) (node (lf 1466419) (lf 16242229475) (lf 1466419) (lf 1466419)))) (node (node (node (lf 9597689991) (lf 16443220149) (lf 16712016041) (lf 9597689991)) (node (lf 14161191059) (lf 106115557105825) (lf 134706416484532) (lf 14161191059)) (node (lf 53328528744465) (lf 122609439662223) (lf 126454038577176) (lf 53328528744465)) (node (lf 1053944578930204810) (lf 1117012018828214424) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 900812294115631238) (lf 66524816023607) (lf 1062978719843958954) (lf 900812294115631238)) (node (lf 117110136348821) (lf 127007486173319) (lf 4722911483303528431672) (lf 117110136348821)) (node (lf 1008911880453030032) (lf 123709085573265) (lf 1687630) (lf 1008911880453030032)) (node (lf 4058562945234340462606) (lf 123160135041180) (lf 4058562945234340462606) (lf 4058562945234340462606))) (node (node (lf 112710479126669) (lf 138001260109995) (lf 15906709713) (lf 112710479126669)) (node (lf 720660063086346376) (lf 1663051) (lf 1056879) (lf 720660063086346376)) (node (lf 127005875364007) (lf 14832804051) (lf 133053121708086) (lf 127005875364007)) (node (lf 11879702697) (lf 123709890961569) (lf 11879702697) (lf 11879702697))) (node (node (lf 927837190347636870) (lf 106115557138589) (lf 134706483585203) (lf 927837190347636870)) (node (lf 121508719763613) (lf 15906513101) (lf 3309861) (lf 121508719763613)) (node (lf 58827831894059) (lf 1777753) (lf 133054732320846) (lf 58827831894059)) (node (lf 100617462112403) (lf 4353927053985891008550) (lf 100617462112403) (lf 100617462112403)))) (node (node (node (lf 11208351879) (lf 4353710855362368127014) (lf 59930565173323) (lf 11208351879)) (node (lf 12013756563) (lf 12953452704) (lf 991351) (lf 12013756563)) (node (lf 106113677893785) (lf 999913480378728590) (lf 100066027552796) (lf 106113677893785)) (node (lf 11611234445) (lf 6174687258) (lf 11611234445) (lf 11611234445))) (node (node (lf 9597722763) (lf 35737953443865) (lf 7315742765) (lf 9597722763)) (node (lf 3691192343) (lf 126457663250566) (lf 16712106200) (lf 3691192343)) (node (lf 1482925) (lf 14027432081) (lf 1982578) (lf 1482925)) (node (lf 96218744414351) (lf 1843297) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 43433863553039) (lf 1126003273486450842) (lf 15839592656) (lf 43433863553039)) (node (lf 972865490711134344) (lf 129206509461643) (lf 909375) (lf 972865490711134344)) (node (lf 1035927981531660455) (lf 16443449557) (lf 123157785346106) (lf 1035927981531660455)) (node (lf 106114751766673) (lf 1013431976714764448) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 114910844559501) (lf 864795044384964764) (lf 1126034063570518194) (lf 114910844559501)) (node (lf 8117288054694580748428) (lf 8707854109071898132620) (lf 3318163) (lf 8117288054694580748428)) (node (lf 96218878664843) (lf 5973286937) (lf 133055940280416) (lf 96218878664843)) (node (lf 133602810945683) (lf 127558852821158) (lf 133602810945683) (lf 133602810945683)))) (node (node (node (lf 13356032135) (lf 100617260679318) (lf 130307900334251) (lf 13356032135)) (node (lf 1220629) (lf 1745101) (lf 7986896951) (lf 1220629)) (node (lf 123708011454621) (lf 53331750412305) (lf 126454307012636) (lf 123708011454621)) (node (lf 15906250925) (lf 794717) (lf 15906250925) (lf 15906250925))) (node (node (lf 10403045515) (lf 279256166205636634) (lf 15906480301) (lf 10403045515)) (node (lf 83573018345606) (lf 13490512009) (lf 16846315707) (lf 83573018345606)) (node (lf 56628540137479) (lf 15101206673) (lf 123156980039726) (lf 56628540137479)) (node (lf 96218677297294) (lf 576514084523606048) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 113809185431687) (lf 4362575931) (lf 15570960560) (lf 113809185431687)) (node (lf 102814874558611) (lf 1679437) (lf 1056889) (lf 102814874558611)) (node (lf 11342766217) (lf 16443416725) (lf 113262583201856) (lf 11342766217)) (node (lf 12953460905) (lf 1859683) (lf 12953460905) (lf 12953460905))) (node (node (lf 7674566190327676371080) (lf 4228341815) (lf 1126033512673722546) (lf 7674566190327676371080)) (node (lf 8117414157133615890572) (lf 495439944778072078) (lf 100065222246416) (lf 8117414157133615890572)) (node (lf 129204227498123) (lf 123709622493337) (lf 136354877866086) (lf 129204227498123)) (node (lf 133603213598867) (lf 1908841) (lf 133603213598867) (lf 133603213598867))))) (node (node (node (node (lf 1204359) (lf 12148170901) (lf 136904835915977) (lf 1204359)) (node (lf 10134659219) (lf 4722659250934311747616) (lf 134706483601589) (lf 10134659219)) (node (lf 53328528777233) (lf 114912858267791) (lf 102264782405656) (lf 53328528777233)) (node (lf 837765199746654346) (lf 136903761928345) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 110511187435657) (lf 100617260679318) (lf 138004481532075) (lf 110511187435657)) (node (lf 117110136283283) (lf 127007486189767) (lf 66528440393785) (lf 117110136283283)) (node (lf 864779649611399312) (lf 14027448521) (lf 1490998) (lf 864779649611399312)) (node (lf 4058562945784431853606) (lf 123709890863261) (lf 4058562945784431853606) (lf 4058562945784431853606))) (node (node (lf 13624500363) (lf 138001394393259) (lf 7449927759) (lf 13624500363)) (node (lf 88520954929289) (lf 14564270217) (lf 70376529559612) (lf 88520954929289)) (node (lf 127005875314855) (lf 14228807826) (lf 123157516910646) (lf 127005875314855)) (node (lf 11879702701) (lf 123710025179297) (lf 11879702701) (lf 11879702701))) (node (node (lf 927820697673220230) (lf 106115557187741) (lf 138005152948451) (lf 927820697673220230)) (node (lf 88521223397525) (lf 15906480331) (lf 8657838145) (lf 88521223397525)) (node (lf 1044931881915957384) (lf 64877092290582) (lf 123159127523406) (lf 1044931881915957384)) (node (lf 63225878470707) (lf 16242262243) (lf 63225878470707) (lf 63225878470707)))) (node (node (node (lf 10134560903) (lf 16443154581) (lf 15638012073) (lf 10134560903)) (node (lf 10403111059) (lf 12953551024) (lf 136355885252788) (lf 10403111059)) (node (lf 53330676293657) (lf 999913480378728646) (lf 128653061865496) (lf 53330676293657)) (node (lf 1417261) (lf 6241804363) (lf 1417261) (lf 1417261))) (node (node (lf 900812294652502150) (lf 31339772715033) (lf 1126029664986939562) (lf 900812294652502150)) (node (lf 954862087250813074) (lf 126457663258823) (lf 136905641238745) (lf 954862087250813074)) (node (lf 160532187676712) (lf 14027448465) (lf 1835104) (lf 160532187676712)) (node (lf 97318524510375) (lf 121510263619740) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 918828891648401546) (lf 138001260044443) (lf 15906709681) (lf 918828891648401546)) (node (lf 7969714099905612644488) (lf 7181295691) (lf 1056831) (lf 7969714099905612644488)) (node (lf 127005338427527) (lf 16443416787) (lf 136351656640566) (lf 127005338427527)) (node (lf 106114751783057) (lf 123709890896033) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 114908697059469) (lf 106115557073053) (lf 138005018599603) (lf 114908697059469)) (node (lf 121508719730837) (lf 14027432077) (lf 3244331) (lf 121508719730837)) (node (lf 58827026554891) (lf 5973385241) (lf 136353267253326) (lf 58827026554891)) (node (lf 133602945179827) (lf 128108608643239) (lf 133602945179827) (lf 133602945179827)))) (node (node (node (lf 13355835527) (lf 4353710855362368028694) (lf 495455339820105802) (lf 13355835527)) (node (lf 14161240211) (lf 178126521466952) (lf 8121147447) (lf 14161240211)) (node (lf 123705863938201) (lf 999913480378695822) (lf 102265050841116) (lf 123705863938201)) (node (lf 15906218155) (lf 6174621722) (lf 15906218155) (lf 15906218155))) (node (node (lf 10403029131) (lf 66524816023577) (lf 15906726093) (lf 10403029131)) (node (lf 100615582834835) (lf 14027399367) (lf 16712007896) (lf 100615582834835)) (node (lf 12081004712) (lf 15101206729) (lf 2031736) (lf 12081004712)) (node (lf 96768768688294) (lf 576514084792107088) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 96216999387275) (lf 1126003273486385306) (lf 15839592624) (lf 96216999387275)) (node (lf 972865490711117960) (lf 113263389532298) (lf 70376663924798) (lf 972865490711117960)) (node (lf 1035923583082487942) (lf 14564368533) (lf 126456320278586) (lf 1035923583082487942)) (node (lf 12953460909) (lf 1013431976714698912) (lf 12953460909) (lf 12953460909))) (node (node (lf 114910844559497) (lf 4362592315) (lf 1126034063570387122) (lf 114910844559497)) (node (lf 8117414157133615939732) (lf 1695823) (lf 3252619) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 8120901657) (lf 136354475212896) (lf 129204361732267)) (node (lf 102816619585683) (lf 1044962122311188646) (lf 102816619585683) (lf 102816619585683)))) (node (node (node (lf 7305658333200028598407) (lf 12282380454) (lf 138004616011979) (lf 7305658333200028598407)) (node (lf 86321931657363) (lf 14228750536) (lf 974951) (lf 86321931657363)) (node (lf 106113677861009) (lf 123709085573325) (lf 128653330300956) (lf 106113677861009)) (node (lf 12684992653) (lf 6510321693) (lf 12684992653) (lf 12684992653))) (node (node (lf 11476787339) (lf 279256166205571098) (lf 130307833036972) (lf 11476787339)) (node (lf 100065759912082) (lf 14564335817) (lf 16846250171) (lf 100065759912082)) (node (lf 100617059377319) (lf 1728595) (lf 136351119769646) (lf 100617059377319)) (node (lf 1450033) (lf 123710025212121) (lf 1450033) (lf 1450033))) (node (node (lf 113811198713999) (lf 4094124061) (lf 1990771) (lf 113811198713999)) (node (lf 102814874558603) (lf 6241755211) (lf 1056865) (lf 102814874558603)) (node (lf 15637749927) (lf 9003002018649834406036) (lf 123158187999296) (lf 15637749927)) (node (lf 11879653521) (lf 63229100089443) (lf 11879653521) (lf 11879653521))) (node (node (lf 7674638247921714299016) (lf 4228341807) (lf 2007157) (lf 7674638247921714299016)) (node (lf 1318945) (lf 495439944778039310) (lf 102264245534736) (lf 1318945)) (node (lf 102816082649227) (lf 136903762026649) (lf 133056611369066) (lf 102816082649227)) (node (lf 837769598330101906) (lf 66527500755017) (lf 837769598330101906) (lf 837769598330101906))))) (node (node (node (node (lf 1204363) (lf 16443154611) (lf 136904835915945) (lf 1204363)) (node (lf 10403094675) (lf 4722659250934311682080) (lf 136905641074869) (lf 10403094675)) (node (lf 53330676293661) (lf 122609573945487) (lf 113259898847256) (lf 53330676293661)) (node (lf 1053944579064430763) (lf 1117015867454554312) (lf 1053944579064430763) (lf 1053944579064430763))) (node (node (lf 110512261177481) (lf 31339772813337) (lf 1126029664987136202) (lf 110512261177481)) (node (lf 99516339658901) (lf 113812943986823) (lf 4722911483303528562776) (lf 99516339658901)) (node (lf 1008894837687255184) (lf 114912858284177) (lf 1523770) (lf 1008894837687255184)) (node (lf 4058562945784431853582) (lf 123160135106764) (lf 4058562945784431853582) (lf 4058562945784431853582))) (node (node (lf 86321394720907) (lf 138001394393243) (lf 7449927727) (lf 86321394720907)) (node (lf 119307817394327) (lf 15638012041) (lf 70375992688700) (lf 119307817394327)) (node (lf 127004935774343) (lf 16242073746) (lf 126456051843126) (lf 127004935774343)) (node (lf 106114751783081) (lf 123710025113761) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 927837190414786698) (lf 103916399665309) (lf 138005152948403) (lf 927837190414786698)) (node (lf 103914654638235) (lf 13758980237) (lf 3162371) (lf 103914654638235)) (node (lf 1400875) (lf 64877092192278) (lf 126457662455886) (lf 1400875)) (node (lf 63225610002451) (lf 4353927054535982596166) (lf 63225610002451) (lf 63225610002451)))) (node (node (node (lf 11208302727) (lf 1098981675319574676) (lf 136904835670185) (lf 11208302727)) (node (lf 12013723795) (lf 12953551008) (lf 8121147507) (lf 12013723795)) (node (lf 53330676293649) (lf 8191291231262545068174) (lf 136349643374616) (lf 53330676293649)) (node (lf 11879686315) (lf 6241804315) (lf 11879686315) (lf 11879686315))) (node (node (lf 900812294652559497) (lf 66524279136281) (lf 1126029114627145898) (lf 900812294652559497)) (node (lf 954862087519248530) (lf 113263121064070) (lf 136905574121688) (lf 954862087519248530)) (node (lf 1417385) (lf 15101206733) (lf 1884262) (lf 1417385)) (node (lf 97318524510351) (lf 15101321423) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 918828892453707914) (lf 846779546229620890) (lf 15906513073) (lf 918828892453707914)) (node (lf 972865490711134356) (lf 129206509478091) (lf 974959) (lf 972865490711134356)) (node (lf 127005875298439) (lf 14295916693) (lf 105565599039546) (lf 127005875298439)) (node (lf 12953460911) (lf 123709622460577) (lf 12953460911) (lf 12953460911))) (node (node (lf 97317584773263) (lf 864795044787683500) (lf 133605898215603) (lf 97317584773263)) (node (lf 121508719730829) (lf 15906611405) (lf 3227973) (lf 121508719730829)) (node (lf 10994520702001000833034) (lf 8120967257) (lf 126458870415456) (lf 10994520702001000833034)) (node (lf 102816485367955) (lf 128108608413863) (lf 102816485367955) (lf 102816485367955)))) (node (node (node (lf 11208417415) (lf 4353710854812276670486) (lf 495455339819909162) (lf 11208417415)) (node (lf 14161436819) (lf 1679561) (lf 7986896999) (lf 14161436819)) (node (lf 106113677893777) (lf 999912930287337614) (lf 113260167282716) (lf 106113677893777)) (node (lf 12685025453) (lf 5503533082) (lf 12685025453) (lf 12685025453))) (node (node (lf 11476770955) (lf 1531963) (lf 15906726061) (lf 11476770955)) (node (lf 100615582834823) (lf 14564270279) (lf 136905574121688) (lf 100615582834823)) (node (lf 1368103) (lf 123709085524113) (lf 102266258800686) (lf 1368103)) (node (lf 96768768688270) (lf 576514084792107040) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 113809185431691) (lf 1126002723126591642) (lf 129757943038128) (lf 113809185431691)) (node (lf 1269787) (lf 128656552321162) (lf 2056415) (lf 1269787)) (node (lf 1035927981128999046) (lf 16443482325) (lf 128655343566906) (lf 1035927981128999046)) (node (lf 11879686289) (lf 1013431976446263456) (lf 11879686289) (lf 11879686289))) (node (node (lf 114910844690577) (lf 4362592311) (lf 1099011914909499570) (lf 114910844690577)) (node (lf 8117414157133615939724) (lf 61028331806795) (lf 3187075) (lf 8117414157133615939724)) (node (lf 102815948431499) (lf 66526963769369) (lf 128658296356966) (lf 102815948431499)) (node (lf 133603213631667) (lf 127558852591782) (lf 133603213631667) (lf 133603213631667)))) (node (node (node (lf 84122371432583) (lf 12282380438) (lf 138004616011947) (lf 84122371432583)) (node (lf 117108257235091) (lf 1630279) (lf 7986798647) (lf 117108257235091)) (node (lf 123705863905425) (lf 14027448525) (lf 133051376877596) (lf 123705863905425)) (node (lf 15906349229) (lf 761885) (lf 15906349229) (lf 15906349229))) (node (node (lf 13624270987) (lf 103916399648939) (lf 7449960551) (lf 13624270987)) (node (lf 100065759912070) (lf 15638077641) (lf 138004951548090) (lf 100065759912070)) (node (lf 96218610196615) (lf 7718215763) (lf 102266795671606) (lf 96218610196615)) (node (lf 35737416622097) (lf 123710025212113) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 113811198697611) (lf 4362575901) (lf 531488535422451794) (lf 113811198697611)) (node (lf 85772310036618) (lf 7315628109) (lf 1056833) (lf 85772310036618)) (node (lf 11879653513) (lf 7986683987) (lf 126456722931776) (lf 11879653513)) (node (lf 12953460881) (lf 133606435250403) (lf 12953460881) (lf 12953460881))) (node (node (lf 7674638256168252850316) (lf 4228309039) (lf 8121131123) (lf 7674638256168252850316)) (node (lf 35736342732825) (lf 114912858300615) (lf 136349106503696) (lf 35736342732825)) (node (lf 129205167055019) (lf 136904298930377) (lf 136355146301546) (lf 129205167055019)) (node (lf 1089971177462849682) (lf 16712016103) (lf 1089971177462849682) (lf 1089971177462849682))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4a2c1c2bd0539 0xfc22c2c317056a 0xb842c1458787be 0xc9c14e4589862a) (w 0x5fc0dd43278642 0x16360a482228b17 0x5fc293458f816e 0x9f429c45918a46)) (q (w 0x124c24e857a8a73 0x124c250854c8b27 0x16262c483168b2b 0x165e24884950a8d) (w 0x165c2a6849f0af5 0x16660b581a68b2f 0x14da2cdc5230a4e 0x2229bc27904ea))) (q (q (w 0xfbc208459d83f6 0xbac22a459f8572 0x52c1f945a188b6 0x16960e782928b47) (w 0x14b22d3c32907ad 0x9d414345a9822a 0x16b60ed82928b57 0x149a2d7c33507ad)) (q (w 0x37400445b184f6 0x65c13845b381b6 0x6d22dac28f0526 0xc7414e45b78296) (w 0x15b424a85428b73 0x16f613a85288b77 0x14922dfc4a10a81 0x70414845c18942)))) (q (q (q (w 0x17160ae81348b87 0x14d22e3c4930ab1 0xe0c2ca45c98926 0x9de13b85248b97) (w 0x98c146818f04a1 0x12d424185c48b9b 0x10412845c58966 0x5f400445cf84a6)) (q (w 0x174e0bf81b48ba3 0x175625e817f0859 0x13622ebc1cf0519 0x136c2ba45d9875e) (w 0xd0429945db89ba 0x50420183f68bbb 0x82c0b081348bbf 0xe0c0cb84b3096a))) (q (q (w 0x1786090828f0526 0x8241ac80ed015d 0xc3401f8062815f 0xb8c14e40ed862a) (w 0x8721acc3d5061a 0x21405745e38406 0x148c13e85268bcb 0x17a60a581ba8bcf)) (q (w 0xc5418982b1008a 0x111429545eb80be 0xd042bc45ed8a5e 0x14ac22085308bdf) (w 0x177625d85dc8be3 0x148a2f9c4490ab5 0x17b22fac52904f2 0xf7429845f787fe))))) (q (q (q (q (w 0x5f40db45f98a66 0x116a2fec05f0bf7 0xafc20845ff82ba 0x802300c45908aa) (w 0x6e2233c20708ce 0x942301c13d038e 0x87a302c26103d2 0x116a303c0b503ea)) (q (w 0x15c2304c2bd0586 0x146229dc53b0886 0x67c2164519873e 0x11fc255460b8322) (w 0x183e12f82848c1b 0x8f612e816b0479 0x131a308c1e50475 0x13dc273461384ba))) (q (q (w 0x5b4096800109d2 0xfec254400182d2 0x5b623f853482d3 0xac2273c25d0989) (w 0x96426344e9856a 0x185600c831489ef 0xc4a30bc22f0429 0x62a274c31709d2)) (q (w 0x6f41434619831e 0x187609b82148c37 0x4c40ed82710519 0x5ac29e461f825e) (w 0x964262453d8ab2 0x188e11784aa8c43 0xa72312c3a10989 0x10c2174627864a)))) (q (q (q (w 0x10c426346298082 0xf401f842e8c57 0x18be0bf81b68c5b 0x6a2318c22b0a51) (w 0x65c0db46338272 0x5640db46358322 0x18e619483d08c6f 0x18ee15d82b902c9)) (q (w 0xc3a31ec3510539 0x1042187c0130036 0x18fe229845902c2 0xa72320c37f0539) (w 0x10c42604643856e 0x191e02981a68c8b 0x118a324c13907d1 0x58425a464b83ca))) (q (q (w 0xc8e19185b88c9b 0xa722dcc3290619 0x7dc1124335866a 0xa4c0cb828e8c9f) (w 0x194e23e84c48ca3 0x19561ea82bd07a5 0xac232bc139042d 0xe7c263463b8c76)) (q (w 0x9e013829c8cb3 0xeaa32dc2b7055d 0x87a1d4c3a90536 0xd5c23843ab83ee) (w 0x12ec0fb847a8cbb 0x19860f5821e8cbf 0x1352331c48f09a9 0xd041c9466589ba)))))) (q (q (q (q (q (w 0xafc15a83f68ccf 0x183e26f860e857f 0x10f2271c4e30509 0xebc2dc466985de) (w 0x19ae1ff845a8b73 0xa72336c113051d 0x1902337c38106f6 0xcbc19a464186f2)) (q (w 0x114c0cd8668866b 0xb3420c467188b6 0x115421d829c8ce7 0x82c12846758c12) (w 0x12ec26c4677840e 0x1fc005802c8cf3 0x18dc0dd467b8106 0xc5400980ec8c6f))) (q (q (w 0x19fe22484d48cfb 0x11c423d82070919 0x1a0e0ef82928d03 0xfca342c39d076d) (w 0x1a260a286878806 0xeda345c377076d 0x764149468d8736 0x1a4622284d48d1f)) (q (w 0x87a349c1950309 0x50c1114695811a 0x1a66132866c8d2f 0x51e09a81470d0d) (w 0xee2343c4b909b1 0xe6c1da469b8632 0x1a760c1859c876b 0xbe2014c02902c9)))) (q (q (q (w 0x36411d469f8542 0x5418646a184ba 0xdd431146a38626 0x1a9e00c83168d4b) (w 0xac2354c121051d 0x88a355c30d0d46 0x1abe00d86ad8032 0x612358c49d09a9)) (q (w 0x5c0aa46b38d3a 0xa7235ac21d043e 0xa841b046b7886a 0xbbc17583d08d73) (w 0x1af6048821e8d77 0xfca35fc4070969 0x11ca360c407028a 0xa52361c48303da))) (q (q (w 0x6c15744ef89de 0x1b1e1f886c587e6 0x12ba364c2ab07f1 0xb3c35546cb87fe) (w 0x1b3e14e83230d9b 0x11d2368c0b7043d 0xa52369c48303da 0xdac259429589e2)) (q (w 0x135236ac3b709e3 0xdf425946d789be 0x1b6e15083e68db3 0x17d236ec6410965) (w 0x11416a46df8242 0xf5a370c429084e 0x612371c3d506a2 0x18e2372c23f0322))))) (q (q (q (q (w 0xffc2294639875e 0x87c00b821c8dcf 0x1bae24e86908dd3 0x166a34bc0b70d2d) (w 0x9ec10b459b8bce 0x1bb627283b684f7 0x13521acc3af06b1 0x13ac09646ef8942)) (q (w 0x13ae27a84ee825b 0x167a14ac4f30529 0x9f411e44ef82ba 0x13ce00185ea847b) (w 0xc3227ac4dd0d19 0x53c0fe459f853e 0x1bc604b83448bd7 0x1a7e21f82cd0d3d))) (q (q (w 0x66c097841108b5 0x1bd631f86f3887a 0xe4237bc3790965 0xbbc22c46f9859a) (w 0x1bf602081888df7 0x16aa37fc0df04a5 0xd2c32e45ab84b6 0x11cc1a6847a8cbb)) (q (w 0x1c0e22084d48e03 0xc54186803f05ad 0x116c0cd843c8e0b 0x8d4142470788a6) (w 0x196612e86588e13 0xd12385c4810d95 0x53c111470d8122 0xcc408c83d48e1f)))) (q (q (q (w 0xcf423a4711874a 0x12c41f6821c8e27 0x1c5e1ff86708e2b 0x186e1ff861b08b5) (w 0x1c2a38cc1590439 0xefc26c471b86f2 0x1c7e1ed845e8e3b 0x1c86263843108b1)) (q (w 0xe4422f84130981 0x1c8e06c83928827 0xc52392c43f0db5 0xb5c01f80030562) (w 0x1ca6132828e8e4f 0xe7c395c25f0989 0x4c004472d88fe 0x1cc6247860c8e5f))) (q (q (w 0xe5a399c47d08bd 0x1ae239ac2cd01b2 0x58414946b98682 0x139e1cf84e68e6f) (w 0x1ce60ea82630521 0x135239dc4510525 0xffc25a473d8932 0x1d0623e84b28e7f)) (q (w 0x2b23a1c3c109b1 0x2b607d80f7010e 0xfc207bc47f0981 0xcf41c947458802) (w 0x1d2614b86e08e8f 0x1d2e15c82b508a5 0x1d3625c83df0d01 0x10523a7c3df084d))))))) (q (q (q (q (q (q (w 0x59216ec2df05ba 0xae41f942df8046 0xb8c370475187f2 0x7fa3a9c3df0e9e) (w 0x1d5612b82550406 0x60c3abc0dd04a9 0x1d6e19a83d48eb3 0x1d7616a80070689)) (q (w 0x3523afc4bd09b1 0x179614780d30bca 0x1d8614b84010e0d 0xbea3b1c1f70439) (w 0xe841dc42fb859a 0x186e34d861a8ecb 0xfcc1f8801b02a1 0x1da621a84268ecf))) (q (q (w 0x1b1a3b5c4090539 0xa723b6c3f1056e 0x160a3b7c38506fa 0x12d22c1c35105d2) (w 0x10d422947718812 0x1dd624384b28ee7 0x34a3bbc20b0915 0xdac37647798046)) (q (w 0x1df600c865a8ef7 0x1dca35cc4970d71 0x120c2594773866a 0x1e0635f87668eff) (w 0x12c23c1c25b0c35 0xaf43b0446588ca 0x1e1e05b870e8f0b 0x11d23c4c1f704a5)))) (q (q (q (w 0x1e23c5c48303e2 0x1bc4239478d8092 0x98c146478f88e2 0x1e4e0fb86b48f23) (w 0xd841c882cb0b3d 0x1e561a083608b3f 0x1e5e18682b70d55 0x4d23ccc2cf0539)) (q (w 0x15c004479b8eea 0x5523cfc05b0f3b 0x11623d0c40b07fe 0x94a3d1c43703ae) (w 0xf418947a5811e 0x1da616787688f4f 0xa723d4c47f0989 0xb8c31e47ab8686))) (q (q (w 0x1ebe24084708f5b 0xc323d8c2e508a5 0xc7c31347b3859e 0xc9420487068c4f) (w 0x1ede0ed81348f6b 0x1bca366c2970d99 0x67c14846f385ca 0x1c1a3dcc1d508b2)) (q (w 0x1bcc31f47b18f62 0x1eee0fd82568de7 0xfda3dec14f0d91 0x12c23dfc14f0556) (w 0xd041b247c1880e 0x1f162ce82528f87 0x167e1a084990b3d 0xa723e3c3530961))))) (q (q (q (q (w 0x36433347c986ae 0x1f361a083908f97 0x114a3dbc1d50f6d 0x12ca3e7c29d05de) (w 0xd5c3bb47d186ae 0x1f56259828f0fa7 0x9942f347d78782 0x1f6e1a9848a8fb3)) (q (w 0x82c25847dd8962 0x1f8626683b68fbf 0x223a0c7410989 0x1bb23f1c0170122) (w 0x59c0d347e58736 0x1fa61d086ec8fcf 0x223f5c17f04ad 0xddc27a47ed8082))) (q (q (w 0x1fc61ef842e8fdf 0x1fce1d283a30539 0x80c12b47f587a2 0xb9418847f784aa) (w 0x1fee1ff85468ff3 0x1ff61a9834908e1 0x6e23ffc1cd0525 0x132c1da480180b2)) (q (w 0x200e0e881b6876b 0x1ff2402c17f04a9 0x7140db480787be 0x202e1a483449013) (w 0x18de31b81570375 0x18660dc86190375 0x1902406c18b0369 0x6e2407c3790ee6)))) (q (q (q (w 0x5041f9481183a2 0x116420f84d89027 0x1c361a4870c902b 0xb5240bc2e105ad) (w 0x2066217842905ca 0x135240dc26b051d 0x7ec129427d84fa 0x207e06d80f4903b)) (q (w 0x2086136826b0269 0x19ea40fc0a1103d 0x208e0418163058e 0x11ca412c15d02ad) (w 0x6d2413c1f10906 0x98409a48298282 0x942416c2631057 0x1f0a417c2550126))) (q (q (w 0x67402647c38932 0x8f20cec0f301ea 0xb341ca483181b2 0x20d608285109067) (w 0xfe241bc1370351 0x714300461d8c3a 0x23c0044839825e 0x205e40b83149077)) (q (w 0x1d5241ec3dd07d5 0x52c111475582fa 0x21060ca8454907f 0xfc41fc815d02a1) (w 0x10bc349842682a3 0x4c4100821e8d27 0x1e42421c22302aa 0x4c111484583aa)))))) (q (q (q (q (q (w 0x541fc48479086 0xae418a48498026 0xfca383c3250e0e 0x1f1c3c0484b87fe) (w 0x185e05986168f8f 0xb5a35bc6090d6d 0xae4158484d85c6 0x214615b82b0909f)) (q (w 0x10ba429c40908a5 0x1e3a42ac42905ca 0x14c27c48578ffa 0x9fc29248598a56) (w 0x217621b842890b7 0x144242fc8570965 0x16c42924861820e 0x6d401d872e8b63))) (q (q (w 0x216c291472f836e 0x93c25d81fe90b7 0x20bc39741ff84aa 0x21960b8886384aa) (w 0x9dc2944867826a 0x21a61a0846284ef 0x12ec435c5f907d1 0x21b626984d1097a)) (q (w 0x21be26884cd0951 0x194a438c1c50e5d 0xbac21e4873873e 0x21de22a845b10eb) (w 0x94a43cc2450369 0xbea43dc2570322 0x153a17dc4d30636 0xaac00e45398a72)))) (q (q (q (w 0x21f63a882ae8a9f 0x157a43fc3df07f1 0xf7c1f948818542 0xd2e1a583449107) (w 0x22160dd81750c31 0x221e0b8863504a9 0x116a29bc5370a71 0xc6c3b24539866a)) (q (w 0x222e26686849113 0x1a2a446c4bd1031 0x12ec40e468b8742 0x134426684aa903b) (w 0x224625e8188911f 0x1e404082ed009d 0xbb6130828e80f3 0x5fc4464893826a))) (q (q (w 0x22561b887e0911b 0xeb2389c47d0e25 0x146244bc2970532 0x225c32a45198736) (w 0xddc0b6888e8cab 0x11d2447c5350a66 0x226640e84bb012a 0x21da345c4cd0d15)) (q (w 0x224a44dc1b502fe 0x9dc42d81c1038e 0x227e0a681b8913b 0x4d4450c13f1001) (w 0x228e0b8817d0012 0x6dc02c80550011 0x227414948a39146 0xf941f9489d84ee))))) (q (q (q (q (w 0xa72452c4bd0976 0x6e2198c331066e 0x20ec453c011002e 0x22ae111821d1153) (w 0x22b60e581c50269 0x10b421584b907c5 0x4cc25e8866915f 0x22c60cf819b025e)) (q (w 0x254288887308e9 0x9640cb82690e5e 0x21ce0fb825104ae 0x14bc459c4470a45) (w 0x14ba45ac14f0292 0x110c21f85230296 0x22e60ba885c916f 0x87245dc39b0989))) (q (q (w 0x10412948bd835a 0x135c103820b0cee 0x6e401e818a917f 0x75c0ee81349183) (w 0x231623483e29187 0x1d8614c83350ec1 0xf42463c3ff08a9 0x17e423048c9866a)) (q (w 0x232e392852a88c3 0x23360f485d710b5 0xa7223cc4790a65 0xffc29748cf8672) (w 0x234e2e4849d11a3 0x88c02f80611075 0x17da46ac1b9043a 0xebc3af48d78652)))) (q (q (q (w 0x1a7e34f853091b3 0x148a46dc49707cd 0x216409a842b02ea 0x121c19d840b0896) (w 0xbf416583350652 0x14ac46b831905f2 0xa8434f83e30652 0xca4295852f0632)) (q (w 0xb0c15b858685f3 0x7f400386928d3f 0x4d446bc1450282 0x11c423d84830d3a) (w 0x202a46ec3df0972 0x12841b048df812e 0x120c09a81450a4a 0x237419e88df08e6))) (q (q (w 0x10e41ef885506d6 0x201c14e82cf0e9e 0x12e442b48df8972 0x12b446f83f290af) (w 0xaac14f83df10ae 0x1afc09a4857854a 0x215c365848311bf 0x2416787aa90af)) (q (w 0x215c0ca817b0e9e 0x1eae15282ab0972 0xb4c14e83430011 0x12e43d5842f10aa) (w 0x1eae15282ab07be 0x4d442bc40707e5 0xb3c3a7843911ba 0x1204241829d10aa)))))))) (q (q (q (q (q (q (q (w 0xf7c25c87ab08e2 0x1da221cc2a50556 0xd823d5c3df0972 0xcf431c852d06de) (w 0xf7c25c88070cba 0x100c46b83f291bb 0x10bc0ca869d026a 0x235e1ef84b90e9e)) (q (w 0x64c07c86a10a21 0x149c0f181850dca 0x100c22b46e58b62 0x1b9445c88ad026a) (w 0x191421446e58842 0x18e4296839b0dca 0x7e404982d309b6 0xbfc16980090b3a))) (q (q (w 0x11f4242835b11ae 0x201c38088dd08e2 0x17243d5829d0cba 0xaac15284390a6a) (w 0x10e614f83df0972 0x1a02322c1970269 0x12e416a829b0de2 0x1b961ef8439008a)) (q (w 0xabc378c0050689 0x11ec38087490f57 0xf7c25c84210dca 0x1d7434046e58872) (w 0x1b9442a84390532 0xaba3a4c3df0972 0x237616a88d78006 0x12e437288550e92)))) (q (q (q (w 0x235a372c43907be 0x1eac34047498872 0x61246bc3df0972 0x51c22681f10372) (w 0x2124217874f032a 0x235c1ef84b90e02 0x1d2436382af07de 0x51e372843907be)) (q (w 0x69442c81bd00f9 0x148c2f384490356 0x18b40c08183006e 0x1b9421781670a56) (w 0x10e415d82b50972 0xf7c0a38751026e 0x188c10f85248357 0x22c068850306ea))) (q (q (w 0x1a0426d80970fc6 0x6ac004878f08fa 0xaa415d87510b92 0x14d40a38299056e) (w 0x237a0a3c3df0972 0x1d743a7842f032a 0xf7c25c8297056e 0x51c24184810872)) (q (w 0x51c24084390f56 0x6c0a086b28357 0xf7c09a840707e6 0x7e40044623828e) (w 0x1ace1f987670036 0x1b9600c822303f9 0x1acc1f782af000a 0x188c097817902ea))))) (q (q (q (q (w 0x120421c829d10aa 0x12e423d81470906 0x22e4359462387be 0x237c1ef84b9025e) (w 0x11ec31182b7080a 0xf7c25c84830356 0xffc36341ab828e 0x25c00482a90c47)) (q (w 0x12e40d5847108e6 0x6ae0a3843907be 0x202c2578405055d 0x6ac003800308e2) (w 0x10e41ef84b9028e 0x1ace20284b48553 0xaa4240829d056e 0x1b0409a817b10aa))) (q (q (w 0x12e40a381ab03da 0x22c409a42a987be 0xadc20286bf0f02 0x1a742148855053a) (w 0x12e4240848303fa 0x6ac003800307be 0x12e442f82a9028e 0x1d72154c14707be)) (q (w 0x11ec21c842f10aa 0xf7c25c82a90e02 0xa7430486be8873 0x101c1f98159086a) (w 0x1140bd874f026a 0x11cc38084830872 0x12e40a381ab0552 0x100414e414787be)))) (q (q (q (w 0x7b438081ab886a 0x5ec3a78151026a 0x12e400180450302 0x161c1ef83f902ba) (w 0x534004417b828e 0x11c42398185012e 0x612154c483104e 0x25c0f88009029a)) (q (w 0x6aa21cc47108e6 0x65409a8439090a 0xf7c1fc815d0972 0x1a760bd81470b0e) (w 0x1bc610f86f102a1 0x81c24286810fc6 0x5ec09982a90872 0x12e41ef814707f2))) (q (q (w 0x14442d480f48e93 0xe4406c83990736 0x2543528503072e 0x68c0a685910012) (w 0x87c29285950e92 0x1a0419e87e309b6 0x1214103820b041a 0xaa421c853508fa)) (q (w 0x51c1ef83f90266 0x1a743a782cb02f6 0x11ac37842a98972 0xaa409a8175069a) (w 0xfe43f1858702ba 0xe5e0bd83df028e 0x25c21cc5eb0011 0x12141cb8472890b)))))) (q (q (q (q (q (w 0x4d40bc84b902f6 0xf7c1fc815d0552 0x5421cbc1470b0e 0xfe421c800503f2) (w 0x10e41cb847a8873 0xaa409a817502f2 0xfe40ae84b902f6 0x5ee0a3858707be)) (q (w 0x140c11780b30c39 0x54400b800f01a2 0x3e2007c52507f2 0x53400480390086) (w 0x149c32c8511001e 0x80c10285950b62 0x1c0426d81ed03e2 0x14d409a865d100e))) (q (q (w 0x5741ff885d0356 0x10bc0a3858707f2 0xf7c0bd84290862 0x7cc380400f8972) (w 0x57442e81ab026a 0x10a40a3858707f2 0x3c25c83df02f6 0xcac02e8312801f)) (q (w 0x12d429a4039875e 0x5ee1b5814786de 0xcd429684dd1175 0x11f412c848108b2) (w 0x1c12154c197033e 0x135c35582b105c6 0x137426f855c872f 0x121611b85b08873)))) (q (q (q (w 0x19122d4c3750a69 0x12cc14782930416 0xdac28183750a6a 0xdbc1ba85088bd7) (w 0x143c1b885748a13 0xddc28145098a12 0x18760e382928a1f 0x8022f5c5bd0bd6)) (q (w 0x11ae103846b012e 0x1c8a322c451036d 0x81c10e4681873a 0x1bc61f0847a8d3b) (w 0x1d2622c819f0269 0x11f41cd86210bad 0xf601e81b48c43 0x14d425986210a59))) (q (q (w 0x140c1b5852d06ee 0x144426684e68c43 0x23c100475d88fa 0x12ca45dc223043a) (w 0x188408d836b0eba 0x17ae2f585bd099a 0x16a2310c7a90a69 0x8dc2f385030bd6)) (q (w 0xb041d683d88bd7 0x2dc01582970532 0x9ac10480cf01aa 0x71c0e081cd026a) (w 0x1d76090828f0526 0x2dc01582c7028d 0x4d410480cf01aa 0xa4c0e381c1039a))))) (q (q (q (q (w 0xdac3ae852d051e 0x11f412c8624828f 0xdbc29a84b30bae 0x14b40a381130a22) (w 0x17ac266836b0eba 0x179c13a85290b62 0xf40dc4147846e 0xa5c33785ae807b)) (q (w 0x16be0ea81348413 0x14942ca849f11a1 0xca419d88588bd7 0x234600785328ebb) (w 0xd4c35b48d78a5e 0x1ade25a88770962 0x1cd242fc4b910bd 0xf9a39ac477067a))) (q (q (w 0x14ac15087350bf2 0xfec25682e50d56 0x46c2d084590a22 0xcbc1bf84d7039e) (w 0x10fc1f0849d0c82 0x14ba2d0c52f0a62 0x16f426f86b18d62 0x14c421f85a10a52)) (q (w 0x2c43e145a18a5e 0x9dc1b5821f0e6b 0x87246fc5290dae 0x16c2470c8bb0482) (w 0x16c6470885b10f2 0x21e60b0815d0371 0x191642786450629 0x1612383c2970e0d)))) (q (q (q (w 0x21da2c2c29705ae 0x50409a48e38816 0x134441e48e587c2 0x43c296483d89a6) (w 0x121c14e48e789f2 0x23ae006802a91d3 0x83a476c0a701a9 0x131404d81e308fa)) (q (w 0x26e12e80e30476 0x1662071c44309a9 0x1dbc47645998886 0xa5c14d838891df) (w 0x1d3e25c874e91e3 0x14a2403c4b9100d 0x44c40d48f391ce 0x23de08e868e91eb))) (q (q (w 0x16aa3acc4bd0eb1 0x12ec3dd48f989be 0x207e133881e8f77 0x214a413c4bb104d) (w 0x136c3d448fb864a 0x1e5624c87948f53 0x1fa2398c4db0e61 0x128435247e9820e)) (q (w 0x238e09788e28d4b 0x1b3a331c4db0cc5 0x136c39646cf875e 0x1d4e25c87528e5b) (w 0x1c2247ec4df0989 0x1374312470989c2 0x69e13c81a691ff 0xeea480c27509a9))))))) (q (q (q (q (q (q (w 0x9d43c1490389c2 0x19c001806884eb 0x2f400280be80cf 0x2f60fd889880d3) (w 0x233205fc0070ea9 0x110433947558406 0x1e0e26e87648ce7 0x1c222d5c4e50b55)) (q (w 0x137c4804709821a 0x9d627282749133 0x11ca30dc4e50c35 0x23f2466c701091a) (w 0x1f7c147490184be 0x161c1ef86c4920b 0x6c1f788248d8b 0x24260ca818a920f))) (q (q (w 0x2422485c1471115 0xa32484c1b5007a 0x17c455490d9042 0x14ac4868603027a) (w 0x144408b84f90636 0xa4c07e84851216 0x9c2487c2370bce 0x2322488c28d0bc6)) (q (w 0xa641d78913912e 0x14cc0b684e6922b 0x6dc20d841f08e6 0x1044161891500ca) (w 0x10d428884cd0dba 0x9c409882030416 0x24440a58149051a 0x121422d8459086e)))) (q (q (q (w 0x87a48ac2370bce 0x245400389178176 0x9c410189110292 0x11642428437051a) (w 0x10f2488c2370bce 0x16842084915852e 0x80c21e82970d76 0x168611b819f04e2)) (q (w 0x46c28884cd0cb1 0x10c4149890f0a5a 0x19662de831908b2 0xfa2487c2e105a9) (w 0x140aa43e987f6 0xc141fc41558402 0x6442db88389233 0x4f430045b7833e))) (q (q (w 0x2354032491b8296 0x88a46ac03d0372 0x1c446a891d8022 0x235622c891b0372) (w 0x246e299816d0985 0x179c455c03d1155 0x10f248fc237090a 0x248617583c70d0e)) (q (w 0x244448ac9150821 0x48c090814b08b6 0x235407e87830a5a 0x247c09e890d0a22) (w 0x8dc2f3828d0b6e 0x16f41498659090a 0x248c490891a9247 0x243428887830a5a))))) (q (q (q (q (w 0x2354218891f027a 0xa3407e82590b6e 0x196424284cd0526 0x121611b85e70b7a) (w 0x12d425983ff05f1 0x16f42428293079e 0x1e0e1dd852c8b6f 0x19640a384cd0b6e)) (q (w 0x16de2de829301fa 0x48c26c89110b41 0x12cc29683c50706 0x1d24288820b1216) (w 0x116420583ff121a 0xa3411b85e708b6 0x16f4242829301fa 0x1dfc15482708b43))) (q (q (w 0x1e0c08d83cf0966 0xa3407e85a10b6e 0x19642de84850526 0x51e0a38237099a) (w 0x11ea242c4cd0c49 0x8dc2f345a1812a 0x108e21183e48b6f 0x10a421380450309)) (q (w 0x19661f283f08c4b 0x223c1c3ff0961 0x242e03088d580be 0x87a486c1eb0439) (w 0xa3a488c4b1040e 0x21f41fc491b9042 0xc16984e890fb 0x16dc0e785bc923f)))) (q (q (q (w 0x8fc10d4147828e 0x98409a813d036a 0x149c0e785d70f22 0x176403245b7828e) (w 0x1c822dec0050246 0x73c1d08259099a 0x149c2eb82650a22 0xd240684721828e)) (q (w 0x1c84313809f0132 0x90c132805d024e 0x16f42968163047e 0x9843c881351136) (w 0xf40da85d7048a 0x73c0a385270372 0x47434585028133 0x16f4296809900ca))) (q (q (w 0x99428880fd000a 0x6d4122803d0372 0x4d444d840b0a6a 0x149c2eb82610f22) (w 0x222204cc1cf028e 0x23342994243899a 0x8bc437816d0693 0x90c29681210a06)) (q (w 0x228c48584f90a56 0x100c1f085350132 0x8fc12283fb0816 0x6d40dc889b02fe) (w 0x14442db852501fa 0x9843c8813504ca 0x73c0a385270bae 0x90e1e384d88133)))))) (q (q (q (q (q (w 0x1d9429645b7897a 0x116c43b83190b6e 0x4d4288809902ba 0x175c3c8826104ca) (w 0x51c29381cf099a 0x5fc431409981fa 0xbec27c45b7897a 0x17f402a82fb8a56)) (q (w 0x1a2e02881470a4e 0x37a166c2cd082d 0x12f443b4417811a 0x1c860da825702ba) (w 0x8bc29688cd111d 0x100c29a83e10b7a 0x91443b88e310f2 0x234047872102fe))) (q (q (w 0x1e441308135000e 0x140c29285d7039e 0x51c29385a50132 0x14b4444852a8b7b) (w 0x228c09085fd09f2 0x3f426680b90012 0x175c132851104c2 0x149c2d28099114e)) (q (w 0x11e205cc1cf028e 0xf84242847d02da 0x14b443b88e30806 0x1c84090817f048a) (w 0x23404780910b7a 0x9642d280990172 0x73c3c88261026a 0x149c2eb82650a22)))) (q (q (q (w 0x5b42424099828e 0x87205cc52d0a66 0x26409e81b5047e 0x175c3c88261026a) (w 0x2660e781470a4e 0x175a23cc1750369 0xca4093448584b2 0x17403e45bd865a)) (q (w 0x1c860ae887680fb 0x4f43b2c82d0bad 0x109a444c1b510df 0x1dda447c4590602) (w 0xa3425a84b106a6 0x4d43bbc1db0816 0x216c422875503ee 0xe22491c0990bce))) (q (q (w 0x115422d86091242 0x12c41a980c70916 0x9841498845096a 0x1e843db8921851a) (w 0x248c10f821d002e 0x249604c85e710b6 0x2246127889104a5 0x2ec493c007011a)) (q (w 0x2494130828f018e 0x87400b87a1096a 0x179c4228923043e 0x94a491c09910b6) (w 0x98409986050dfa 0x87400b80ba924b 0x216c494c21f124e 0x179c099875504c2))))) (q (q (q (q (w 0xdbc3f047558132 0x44c28c85350a5a 0x3f449187550dbe 0x2642f38261051e) (w 0x1b7c3db828c8dbf 0x24ae0ed828c8eab 0x2642f382650ea9 0x24b634a80de8eab)) (q (w 0x1444296817b1115 0xf7c10e879302ba 0x248c42d81f7119a 0x2642f384bd0dbe) (w 0x1eda3c9c75501fa 0x2e4288492f8dbe 0x9643aa89230f26 0x115205cc92f051a))) (q (q (w 0xe7c3d447558836 0x14d428885330f27 0xa3412c811b1246 0x17fa498c0b9125e) (w 0x24c433c8763078e 0x179c05c8791026a 0x24bc36f809910b6 0x94205cc92f0526)) (q (w 0x1e4409a45ff8976 0x24bc36f80990bce 0x21dc0ae85b09263 0xf822d8c12f0976) (w 0x7dc3b188cd028a 0x23343108532919b 0x1f642d88511073e 0x2e4498828d04b2)))) (q (q (q (w 0x26442d85e7099a 0x26649786df1246 0x4d205cc00501bd 0x7043c845b183d2) (w 0x18140d6828c8bcf 0x8fc444462184c2 0x9da36fc1c7051a 0x10c06f42778132)) (q (w 0xc523ecc82f04aa 0x74c44948898036 0x13e4449c29303b2 0x41c29480fd020a) (w 0x14a408387e0820b 0x1d0429a47e18132 0x1f841b584cd06de 0x264294825f0a5a))) (q (q (w 0x23362c780088fc3 0x1a2c0db49238c0e 0x1a2e0a3852702fa 0x24be0a386990a4d) (w 0x95c12a82690b61 0x99c0f4824e9263 0x12f434585309267 0x6d409e89310d17)) (q (w 0x5f4499852d115a 0x51c29380dd0bea 0x1444281892f04ee 0x1640dd492f8fc2) (w 0x149c4918276926b 0x24be4978503028e 0x144449786990be9 0x51c29385030fc2))))))))) (q (q (q (q (q (q (q (q (w 0x17fe0fb85fe8fc3 0x3f408087290a21 0x24be2fa81470a4e 0x7dc3b18017043d) (w 0x24e62d8821e926f 0x225249dc0170286 0x1f8629687e1125e 0x2244ac509076d)) (q (w 0xfc004492f8292 0xf8c41f85e90022 0x22c42ea842910e6 0x149c0bf84bd099a) (w 0x13b40b74873828e 0x13b61b5873482df 0x1cd604c88ad0be9 0x149c3b184ed0a65))) (q (q (w 0x13b62598223028e 0x44046803b0011 0x24f625e84289163 0x1f0a49fc8a70011) (w 0x2dc068494186ea 0x2476009891c9287 0x251625a81610369 0x1f724a3c3830175)) (q (w 0x149c3b1821d03d2 0x1f824a4c277028e 0x1f6a3f0c52d0736 0x2ec10f891103ee) (w 0x12c43f083831297 0x1f8613b81470a4e 0x252e1c1894b0961 0x25360fb81e90915)))) (q (q (q (w 0x253e12b803b0c69 0x1f6c09a84bb0bfe 0x149c13b8353129a 0x16242954951828e) (w 0x1444082888a92a7 0x2544105824f01ba 0xdac2588353129a 0x25243f0813d0012)) (q (w 0x149c13b894b0a5a 0x5240dd47e1828e 0x4cc49d821c9117 0x12c41a987db129a) (w 0x51c29387e1126e 0x2642fa47e184ee 0x1f0a4a5c1491293 0x24dc299895186d6))) (q (q (w 0x9dc4a582230162 0x6d24a5c1470a4e 0x12b42764955915a 0x1e82276c2770fc2) (w 0x255e3f084ed1296 0x7dc2d8887310d5 0x149c26984d1043e 0xbea4acc277028e)) (q (w 0x17f4451853100a2 0x4d44568873036e 0xbee13b81470a4e 0x149c397868b04ad) (w 0x24ca345c52d028e 0x1a14288493381ba 0x1a2c0e888e71266 0x149c266852d05f6))))) (q (q (q (q (w 0x264294836b028e 0x52c29789590432 0x2409b815d12ae 0x9dc3f083fb1296) (w 0x14bc4ac894709da 0x4dc0ae89570296 0x1f841fd894b09da 0x232c29844ed84ee)) (q (w 0x12f419a85f909e6 0x19dc2438483117e 0x12cc0a3852709a2 0xffc297840907f6) (w 0x1f8613b84ed096a 0x95c3a484bb05f1 0xffc0a38527049e 0xbe410c895485f3))) (q (q (w 0x12d409a88ad10e2 0xbe627682770966 0x21aa3f0c7e10011 0x21cc09b821f03ee) (w 0x1f8409a895505f2 0x51c29384d309a2 0x12d41ff852f07f6 0xbca17cc27709da)) (q (w 0x11341d48043006a 0x24cc127829d08a2 0x7a410584870d16 0x2417c852d05f6) (w 0x12cc20481470a4e 0xbe613b84ed096a 0x9dc17c891d1115 0xbee4a7825085f3)))) (q (q (q (w 0x9dc09e84ed1289 0x12ca17cc94905f2 0x13b626984d111be 0x52c29785f90e66) (w 0x12f429980990bea 0x23412b87bb0bba 0xbe40fa821d043e 0x9dc0a3852709a2)) (q (w 0x140c058894085f3 0x12ec303821f0a66 0x149c13b81f50a6a 0x1a5412b468b828e) (w 0x9dc0fa82f90d16 0x17d234ac1470a4e 0x149c13280dd125e 0x11d23ddc277028e))) (q (q (w 0x1ea429947478e8e 0x4d433b87470fc3 0xbe429a839f05f6 0x1eec28880d704b2) (w 0x1a5410f80170012 0x4f40a3852704ae 0xbee13b821d1292 0xbec3a3c1e912a9)) (q (w 0x1eee0a3852704ee 0x16c4297887308c1 0x5b43dd813d0296 0x78c34a82f909a2) (w 0x9dc17d81f70a66 0x14d2230c1470a4e 0x144429982f90f26 0x7dc23085f504ca)))))) (q (q (q (q (q (w 0x9dc0a3852705f6 0x4dc43642fb84b2 0x51c2938277043a 0x13ac0b7841888c3) (w 0x130c16e838d0866 0x51c26984cd0f52 0x14cc298833f08fe 0x12f425d85f904f2)) (q (w 0xff422f81470a4e 0x52c29785f908c2 0xc404c85290bea 0x14cc00b847f0012) (w 0x12ec120821d043e 0x134412c82fb097a 0x14d413b81470a4e 0x86a018c69505f2))) (q (q (w 0x25540dd81e90022 0x9dc0a385270292 0x14420b7c0990bea 0xbe429a89330e5a) (w 0x9dc01885ff0a66 0x26429481470a4e 0x90634a816f0012 0x4dc29582a107d5)) (q (w 0x134445689550bfa 0x17d40a3852709a6 0x1a540b780090132 0x90445685b70bf2) (w 0xc42ff80990bea 0xc60a3852704ee 0x52c4aa81e90439 0x51c29380990bea)))) (q (q (q (w 0xc6018852f04ee 0x87c00b808d0011 0x149c0208249043a 0x5be0188277028e) (w 0x247410e88790b61 0x17e439942418292 0x1a2c29784ed0bba 0x7d410e82530296)) (q (w 0x9dc26882410012 0x17d40bf817d02e2 0x14cc01881470a4e 0xa844a9424182de) (w 0x12c441e8353053e 0x6cc26b868b096a 0x7d410e8253026e 0x149c0bf853104ee))) (q (q (w 0x5be0b78031028e 0x8740dc81e90e69 0x5bc0048149123a 0x9dc12085a30a5e) (w 0x5fc1f2853302fa 0xc40a385270bea 0x90648a887682df 0x134c26883e90961)) (q (w 0xb761ba87308493 0x82c1248535046a 0x140c09b813d026a 0x14a413b8923043a) (w 0x8fc299817d02e2 0x17d40bf85f902de 0x92601881470a4e 0x14bc17cc14b0439))))) (q (q (q (q (w 0x9dc0b7823f0492 0x51c29380310bea 0x52c3f186f082df 0x7dc25d8763043e) (w 0x17d40be817f02de 0xc413b81470a4e 0x88c0a285b08063 0x31c05d416f843e)) (q (w 0xc604c80308493 0xbee1c987130989 0x124419fc03109a9 0x148c22384db0727) (w 0x4d40a2852f027a 0x14d21f4c26304c2 0x56410f83e91242 0x98c130813502ba))) (q (q (w 0xff62de845a87d3 0x1cda1f4c3e90439 0x11f425984b1078a 0xd043d4853508c6) (w 0x96426c839f0932 0x98409a82650a22 0x7dc29981e304c6 0x1f7425a441987d2)) (q (w 0x101c3ee86be8867 0x199424b852f08bf 0x14cc01887a90a6a 0x59406283fc88c3) (w 0x5bc0a284030526 0x1124297852b03b6 0x118436f8523088e 0x98c130813504b2)))) (q (q (q (w 0x99428883a103ee 0x5963d48534818b 0xfa420c80c50a59 0x9940828510818b) (w 0x14c40bf8954820b 0x14bc223843f0a46 0x116a0b7c15d0806 0x4140ed816f0d36)) (q (w 0x13741318261026a 0x994288852d0742 0xfa6150852a82df 0xe841fec4dd0d35) (w 0x14b408282650a22 0x10661b783b6820b 0x41422d85eb09a9 0x5bc26e80c50062))) (q (q (w 0x98c130813503b6 0x3c29840c58a5a 0x17920b7c533020b 0x48414983d302be) (w 0x1186090829282bf 0x134e3e983cb096d 0xffc3c087c70c85 0x13b612c87a889d7)) (q (w 0x20ba2f5c13d0445 0x110c2bb45fd82e2 0xf743924643888e 0x51c2cc468b892e) (w 0x1a561ff87668b33 0x1b7e29f816b0a91 0x132378c4e109a9 0xd607d80f5006a))))))) (q (q (q (q (q (q (w 0xc009818b036d 0x36606c8510809b 0x8ea389c32d08b5 0x5e42ff423b828e) (w 0x1cc649d82228e4b 0x4cc45f89270011 0x87410f80170416 0x12c1d34733840e)) (q (w 0x13521d3c0f501e2 0xd043254735888e 0x112422185688c97 0x16c4310821c8e6f) (w 0xa342f381c7026a 0x734148462189ae 0x74e0e982908f03 0xbf6150844505f9))) (q (q (w 0x6860d0819b00fd 0x218a09fc13f0371 0x2dc11147bb833e 0x1f4e22e88ba8f8f) (w 0x94a364c14d0d91 0x1542fd47e383de 0x20f602f81b68bf7 0x1862435c84910f9)) (q (w 0x5240dc486d80c2 0x1294142487380c2 0x6f447c44a5898a 0x237e1c184b29197) (w 0xf7c42bc14110ad 0x137c0a38284922b 0x6ac22c492184b6 0x231c0ca88768357)))) (q (q (q (w 0x24be19d84589247 0xf5a499c14709a9 0xcc24a2c3af0656 0x19bc1eb83d30746) (w 0x1c041a249498e22 0x8ac490494b88f6 0x254e38d8334929f 0x19aa460c8c11051)) (q (w 0x46c14749558652 0xc7618e866e92af 0x20924acc2030bad 0x1dbc25a48258026) (w 0x2576204853892b7 0x257e3ad837907a5 0x18421aac35501f5 0xdec1984611828e))) (q (q (w 0x19d24b0c3d307aa 0x1da4275467586a6 0xa72275c3df0b0e 0x1164304896385de) (w 0x1fc625c87f092cb 0x8e2275c4b909d5 0xebc2d34239828e 0x259e32083d68b4f)) (q (w 0x25a61d183a50646 0xf541eb83a50c81 0x25b604b81fc92d7 0x116a4b2c35112c9) (w 0x5d4216496f8652 0x116c21d876a92e3 0xccc467476b88b2 0x1fa4b9c76b119f))))) (q (q (q (q (w 0xf445449758092 0x22a60a5883f043a 0x20324bbc13d1155 0xce422d480d807a) (w 0xe1425a43398802 0x4f445d4385880a 0x25e632083d28803 0x69a4b0c11f12c1)) (q (w 0xcd44b541a780a6 0xcc44b5497b8746 0x1ade35b84548663 0x25f61ff81cf0d69) (w 0xa124bfc47f0a3d 0x12642c049818456 0xdbc29a49838926 0x99c1348134930b))) (q (q (w 0x26260b88876930f 0x3f44c5c98509e9 0x263e4c2868c931b 0x1d5a455c1491155) (w 0x264626b875782fa 0x135c498819301f1 0x100c389419384d2 0x95c0c882729263)) (q (w 0xec24c9c4d704a6 0x954139860b05a6 0x21f24cac4d70306 0x263429649978296) (w 0x266e205845a9333 0x12d244fc061113d 0x21c4459499d8816 0x102c1ff81350a5e)))) (q (q (q (w 0x22ce0bd84f490e3 0x110c298487190e2 0x5c40bc8523133f 0x268e1b584f49343) (w 0x26964d08135133a 0x199c299487190e2 0x199a4d3c1f10ccf 0x21c44d3820f0906)) (q (w 0x394073839b09aa 0xc407e80d701b6 0x39e221852281cb 0x199e26b89a504a9) (w 0x4d4205817b0dd9 0x199e1cd866704d2 0x12ca438c36b0fc9 0x99c12982071346))) (q (q (w 0x3f4072833f0cce 0x17044cc843909ae 0x15e43c3800881cb 0x16c2333c49d0932) (w 0x324111815d0326 0x1e1e25984b1018e 0x64e34b81930269 0x135c12a803701f1)) (q (w 0x199c45a84d48d2f 0x2405b89370446 0x4d2333c60701ba 0x2434b82690816) (w 0x1f6c05484b50326 0x7dc0f48787129a 0x57425a41938c0e 0x99c13480c7026a)))))) (q (q (q (q (q (w 0x64c129821f043a 0xc421c84d70cce 0x1ada072c99901ca 0x164440141938816) (w 0x10fc291853100ba 0x135430d852f088e 0xe7c1d8825f0062 0x17c400785ec8ccf)) (q (w 0x10e411b86668d2f 0x4a429284a10a22 0x1e1e072899901fa 0x5e40b880e70a39) (w 0x269623e88fc916b 0x23fa49ac17f1269 0x269e25888ff88fa 0x26a6223861b0acd))) (q (q (w 0x26ae223861b0a5d 0x26a24d6c36b1339 0x1dbc25949a98892 0x67c0cb88c6935f) (w 0x22860e488a09363 0xbea4d9c67f0a45 0x199c24c853303ee 0x97c06b84d7046e)) (q (w 0x3f4094839b0a22 0x163c2e842fb8872 0x26b41db46678c0e 0x126426a88b50b62) (w 0x95412981f70a3e 0x22d626b825904be 0x264c10f80c70efd 0x31c4ce49ad83ee)))) (q (q (q (w 0x1e7c44385b10bd6 0x17ae30384d70a46 0x250a3cfc61b0af1 0x25341ad8009003e) (w 0x3f43bd86070966 0x265430d857686b7 0x17ac223844306b6 0x3f428c812903d2)) (q (w 0x82c06384b286b7 0x135c4c98253043e 0x14ca1adc35b0bd7 0x250e26a877b8932) (w 0x3f428c88b506b6 0xd6e17d89ad0872 0x147c33384991365 0x96412f82550a2e))) (q (q (w 0x1472333c43909ae 0x145c0048441132a 0x1540be88028a3b 0x26a4291858f0012) (w 0x1e7a45ac60701fa 0x22d426a849d0932 0x163c291479f81fa 0x145c30384490a3a)) (q (w 0xe8428f849909aa 0xd6c33381290f3e 0x17ac0f489ad0872 0x3943c3803105f6) (w 0x72c09f40e59332 0x39429442fb80c2 0xd6e02a880281cb 0x14b228bc0610375))))) (q (q (q (q (w 0x81c3db40e581ca 0xedc146836b0966 0xe6c26e84d7018a 0xe6c20c451d81fa) (w 0x14742ed898e8a3f 0x76c0c9451d81fa 0xb1e163802a8327 0x234043816101a2)) (q (w 0x37c1b5817b000a 0x944146804109ea 0x135c07e80c504a6 0x147628e811d0226) (w 0x159a2f5c8bf0269 0x392333c449088e 0x32410740e58a3a 0x147626b85ce8193))) (q (q (w 0xfda072c0e50a59 0x4441d445cf880e 0x231c10388ac8f0f 0x19a421f852f0f06) (w 0x1e7e29185910a62 0x111c29783ff1165 0xcfc11b89a10f3e 0x4a407580e904aa)) (q (w 0x128421c84d701fa 0x4a629280e50f0e 0x4a43c3c4190a69 0x10e4072839901fa) (w 0x3ac07482528253 0x4a4074c3a909ae 0xd5c4a640eb81ca 0xe6407e86d48253)))) (q (q (q (w 0x39407581290872 0x10e41cc80fd0f0e 0x3a607280e901ca 0x39407481130751) (w 0x12742a340e58a5a 0xb0c1c440e98942 0x3ae25984b106a2 0xcb420581dd08b5)) (q (w 0xb0e0e181b68253 0x2cc28143a982e2 0x1e7e0bc885c8f0f 0x22d60e4813d0371) (w 0x1352275c3ff09d5 0x21a429948bf8c86 0x18ca4c7c4b308fa 0xa7c3ca4633888e))) (q (q (w 0x1f9e3f382508f2b 0x135c128851d0311 0x69e0df81a69327 0x1cc20dfc40d08b5) (w 0x1c0c2984731816e 0x14944c085348e07 0x265612f87a89303 0x266627289ab09a9)) (q (w 0x13d24d0c4490a55 0x39429349a986de 0x26b626788689357 0x9d211dc1e30475) (w 0x111c29789b58736 0x127413a852e936f 0x26de4db839b09aa 0x5bc29749b981fa)))))))) (q (q (q (q (q (q (q (w 0x14dc4dc89aa9377 0x14de29680e50a46 0x26324d5c1451175 0x14a421c852d0a6e) (w 0x14de41b82228873 0x33a4bac1d712e9 0x24dc004498d8152 0x1dbc190807a9373)) (q (w 0x2dc39880d30092 0x153a190c05b003e 0x7c05b805b029e 0x1cc62d886b48a9f) (w 0x4d205cc0030171 0x58421949bd840e 0xc00280e0937f 0x270e19689749383))) (q (q (w 0x1dbc01288e90965 0x12c07948ef91de 0x271e05380ca938b 0x15aa29ec53d0afd) (w 0x10d447749c9891e 0x24c60ee893091df 0x147628e86e90011 0x252a4e5c0db0011)) (q (w 0x273626b821f016a 0x14bc1ff88f31165 0x26ba459c523088e 0x230c20d84350cee) (w 0xcb438986950dce 0x14c41ff88b30252 0x135c22384430a5e 0x9e427284d50a46)))) (q (q (q (w 0x22ce29284a10a46 0x14c4007860d0a65 0xdbc22384430a5e 0x22cc29a822b09aa) (w 0x149c29283b10942 0x1836291827909ca 0x14c240cc4d71031 0x9e4459c4e501c6)) (q (w 0x273e0fb8532935f 0x274630384990a3a 0x144419087590011 0xdac27a87e911ce) (w 0x78c4e883b1131e 0x26bc303851d03ee 0x139426a432193a2 0x22ca28ec5c904f2))) (q (q (w 0x22ce13c83210b92 0x1e8c00480b51271 0x14bc19689310a9e 0x13d428e88e7088e) (w 0x1d6429a836f0762 0xdbc3f485111166 0x22190c3210a6a 0x222a7c0b7016a)) (q (w 0x148a3d1c3e1029e 0x183429384390642 0x127c24d88d68643 0x235e13381349167) (w 0x15b2079c58301e5 0x3522a1c5430456 0x41c4cc498f8152 0x9e413485110736))))) (q (q (q (q (w 0x253410e499984b2 0x1adc258837d02b2 0x26644c3840b133a 0x253630685230642) (w 0x9cc3f4873309e1 0x18344cc894d0a22 0x14ba278c5230642 0x13d422388e71262)) (q (w 0x14d41b783b10a3a 0xdbc3f48511130e 0xc8429184f10a6a 0x41c30d44f18a4e) (w 0x5144c385110736 0x126429785330ec6 0x96413c85c9093a 0x127424c8578820f))) (q (q (w 0xc8408385228a3b 0x41e29384f10c1a 0x114a190c37d1319 0x1c4c19688c311de) (w 0x14c44db83ff11ce 0x111c221852b0a5e 0x13c613c84e50892 0x2182306c4350dcd)) (q (w 0x9e427289b709e2 0x148c13c84e509aa 0x1f8221cc1070872 0x14c41cd84f1801e) (w 0x135422384430a5e 0x14d4272827904b6 0x9e608385230872 0x1892141c1bd0505)))) (q (q (q (w 0x10a626b84290322 0x135c238896d08e5 0x186e24187828873 0xc6419988f30775) (w 0x1dbc26184310dce 0x1e0c0bd84b508fa 0x127429785c911a6 0x9e408384e504b6)) (q (w 0x25412941078a5a 0x12c20bdc47b1296 0x41c29442798906 0xfc41b58794820f) (w 0x1dbc313860c8777 0x13961ff84b506fa 0x4d2306c19f08a9 0x126c2924733831e))) (q (q (w 0x125c2a347958a66 0x82c23945478936 0x1482239c4d70406 0x1f862ac857f1062) (w 0x13e208ec11d0d05 0x125c2bb47e9906a 0x20d645985249063 0x22ce17687390269)) (q (w 0xdac477c4dd076d 0x9c410580fd0966 0x44c28c80fd1316 0x13741dc4931820e) (w 0x67c1fe8458929b 0x3f408985191262 0xff629681070526 0x137410586d51315)))))) (q (q (q (q (q (w 0x208428c87e904e2 0x41c1fe81df032e 0x36411e43fd8a5a 0x8f629885270a22) (w 0x4d428880d90135 0x75426e87e90a4e 0x19b428c828d03be 0xff4083885b0a5a)) (q (w 0xff607288b28137 0x74a04dc1070136 0x394138485b84c6 0x396149828d0226) (w 0x26c097813103b6 0x246c3f4409b820e 0x2084336491b81fa 0xffc11d86b48cdb))) (q (q (w 0x144406c825d134e 0x246c1fe85271316 0x41c04d866d023a 0xff608985ac8477) (w 0x96448dc0c7051d 0x5644d384b50446 0x262c28880e502c2 0x23dc3f4812f0262)) (q (w 0x41c04d823b07fa 0x434281409b8a5a 0x140c080851081cb 0x41e1d085208203) (w 0x12d40ea89bd12f9 0x262c346836b0966 0x436146828f01fa 0x43211dc3710a05)))) (q (q (q (w 0x146436a410d9256 0x146444a83b307fb 0x68c04d826b0416 0x1d0236ac10d0766) (w 0x43412c83b706d6 0x22562de84588e83 0x4d413685190e81 0x262c36a810d0766)) (q (w 0x1d0628c87a88dab 0x26c36a88210201 0x43608683b30346 0x76436ac1170525) (w 0x140c1b884f491ef 0xecc0d1809b1263 0x5843b1843292db 0x140a4c6c13102b2))) (q (q (w 0x266627c810b8216 0x4344b6810111ee 0x4361d981a30136 0x1f824b6c3710a15) (w 0x43429447e18926 0x74e08b81d2821b 0x13624d3c1170d05 0x193a086c281021a)) (q (w 0x764093464f8022 0x4c4138828f051a 0x9b40e949af825e 0x754306828c83a7) (w 0x76436a89ae936f 0x9b40cf889483b3 0x123c24885788dab 0x274624b8580935f))))) (q (q (q (q (w 0x10ca4e9c3ff0865 0x222442149d59222 0x26aa421c223108e 0x211439848478262) (w 0x26bc4e8857a8e63 0x24960f489249113 0x15aa4d5c9c90ad9 0xa322b5c567092e)) (q (w 0x26be10e86b502b2 0x20824e4c2070401 0x30c1d9828f03b2 0x3f4080810b09f2) (w 0x42e1b880c30d1a 0x76c0ecc40310ed 0x2343f649d1825e 0x3141298251043e))) (q (q (w 0x1fb625d81f7126e 0xdac1bb873f0a69 0x1ca408043778d1a 0x42c061837701fa) (w 0x1ca63bb873086ef 0x111c4ebc49709a9 0x1fb429983770a5e 0x42e08580310766)) (q (w 0x246a1bbc26d051d 0x12d421989d50416 0xeda48dc3ff0f06 0x206c09a4107820e) (w 0x198605a8660876f 0x22ea40dc2030d69 0xa4a0aac6b502aa 0x44c45dc8f50f6e)))) (q (q (q (w 0x1e0a4eac10b0a06 0x149c288825d11fe 0x27662e484d491ff 0x14c422189d511fe) (w 0x19b247fc031001e 0x23fc0858503108e 0x97448d81648cdb 0x14cc33685110742)) (q (w 0x149c085850311fe 0x111c01886b08cdb 0xfca336c66d0a5e 0x10ba358c14502c2) (w 0x246c4ec47d98fb2 0x14ba423c3b30fda 0x14c4221884713ae 0x14cc018810d097a))) (q (q (w 0x19b408585030fda 0xd4c1c4410b8766 0x11b623686b0821b 0x141228dc49d0a35) (w 0x1834148466d86e2 0xebc295460d83aa 0x51e0a386a08fdb 0x249a350c4bb0f15)) (q (w 0x4c422f478b811e 0x211e205897c88bf 0x257230bc4950c2d 0x4444a448ff8532) (w 0x9fe13f86329237 0x12aa0d3c449034d 0x136c25444ab89c2 0x18ce1d789688953))))))) (q (q (q (q (q (q (w 0x2602252c4c90949 0x128432549278062 0x75e0eb89728c97 0x4d2252c4d10949) (w 0x42c29644d1832a 0x1d7c27385269293 0x110c288816d0a62 0x139e2998983067e)) (q (w 0x14ea4aec9490236 0x14ba29dc1a30d0e 0x1a1c29843e987d2 0x17244ae833f0886) (w 0x25a6223852e92bb 0xffc4b9c80f0e7d 0xcfc4b4899f12fb 0x1dec4c0c94912ba))) (q (q (w 0x14e424187b693ab 0x14bc46987830e36 0x25244ea8981093a 0x1b8c1c548d392ba) (w 0x9743c9494987ae 0x15d43a085728f27 0x16b441084e68ae7 0xdec3ad44e791a6)) (q (w 0x234c147437b87a6 0x4d2273c4e70e83 0x1d6e0cb8261131a 0x12c24aec131137d) (w 0x2606101820b108e 0x260421983ff02a9 0xa3c149875b12ba 0x139e46981a309ce)))) (q (q (q (w 0x56410e846d09b1 0x9ac3f0446d8b26 0x65c19f846d026a 0x11b627387410cf2) (w 0xa4c236868709cd 0x178c09a446d91a6 0x19c41ac819709de 0xca41ea86e312ca)) (q (w 0x190c39b87610b4e 0x1a1c2d6846d0a76 0x139c469810b0e82 0x11b609e85d286b3) (w 0x2382273c36f0aa5 0x14ee0a584d90bc6 0x148a083c1070ae9 0x1f861ac87418bae))) (q (q (w 0x15e245bc8b70a61 0x3122bcc57d087e 0x148c416813d11c2 0x15f63f0826106b2) (w 0x1592120c2410c01 0x25fa469c56f088a 0x14b426384c30742 0x3f430081070862)) (q (w 0x187c284828b04b2 0xa2083c7e10afa 0x1084186844b064a 0x1940c5863b111e) (w 0x23840da803d123a 0x9b409a813d0c06 0xa2c083811704d6 0x15f4291853b07c6))))) (q (q (q (q (w 0x13a2014c7e106b2 0x131a083c1b70842 0x187c30084310a32 0x148c29d80290226) (w 0x1f8412c828b0afa 0x16f4379402986b2 0x229c31d80650b72 0xf4206823f0436)) (q (w 0x4f43018877036a 0x98c416853b08da 0x48c090811b0bae 0x1824489421b839e) (w 0x25fa145c4110532 0x14d426384c3073e 0x14ec30f86010862 0x73c10d87e104b2))) (q (q (w 0xd64014811b0a46 0x86e3f4852c8053 0x148a192c05f123d 0xd64014840d8b4a) (w 0x131e13685c28053 0x14ee2c9809909a9 0x21dc120815d1019 0x242445b853a8afb)) (q (w 0x148c0e7857d1072 0xa434383590cf2 0x148c0e788a88053 0x255a014c3590052) (w 0x6bc189435984d6 0x4c4200453b915e 0x9b40e0828c8803 0x159e220856684db)))) (q (q (q (w 0x1ad22bec59b0a61 0x139c2ac459b8e32 0x170e09e803c89cf 0x247a072c0e50a51) (w 0x7d4004405780ae 0x252a31dc2530c03 0x444065471983ee 0x7d412b4111813a)) (q (w 0x218429441f582fe 0xd823f0c9cb04af 0x1e9a1b0c55b1102 0x7d400447a7808a) (w 0x10fc29841f5897a 0x218626a88398a5e 0x170a095c12b01e9 0xb9431f45c38396))) (q (q (w 0x223e382830d052e 0x22de0e5813d0369 0x244e2aa84450aa1 0x34204bc0970d79) (w 0x156a15dc2b70576 0x159c2bb46bd9102 0x2206313830c8acf 0x159c21f84450ad1)) (q (w 0x10c01d84e88acf 0xaee15d82b08ad3 0x14aa049c0930b41 0x1f822d0c5311066) (w 0x1cd23f0c25701ba 0x17d4291852f0922 0x213c22b44918052 0x1741968315020e)))))) (q (q (q (q (q (w 0xe4e1c9852e820f 0xe4c41c81070bd9 0x12441d988f303a2 0x21b2083c0290a3e) (w 0x3f447c43938292 0x1246028859888af 0x1db228fc9a5095d 0x564471459987fe)) (q (w 0x1a541ff83f30beb 0x18de0be86368edb 0x1522419c2d7062d 0x242422c4957892a) (w 0x1c0e381852a9213 0x14a24aec1bd0b55 0x266429645ab8b56 0x255e4ab857e92ff))) (q (q (w 0x11624c6c4830d95 0x11042b049999196 0xba437d45618ab6 0x26963bf87b68df7) (w 0x14c24dfc64d0525 0x127c26a46f98df2 0xcdc08f83d693ab 0x276612b852c93af)) (q (w 0x1e0219cc1d10671 0x3fc2884117822e 0x4d207fc5290a06 0x7624edc1f102e2) (w 0x1d5c3e241d9825e 0x9544ed82528f8b 0x20060a6880093b7 0x173a4eec56709a9)))) (q (q (q (w 0x272c3e245cf8282 0x96443147c58eae 0x13e2142c285037a 0xa22081c5110206) (w 0x1042ff4285850a 0x1c3410f42898f12 0xf5c19d81028e1b 0x126c2c049cb81fa)) (q (w 0x123c2a64581892a 0x15fa2a5c5810a96 0x222a2c0c56d0882 0xb94393488b8022) (w 0x1c9e19484590d56 0x1f7620587dd1339 0x1e0c1f049df8262 0xf9c2af49e1886a))) (q (q (w 0x137c26584c90d7a 0x1af626f852887cf 0x22ba1f3c3db07cd 0x2416882f3006e) (w 0x54c0338069003a 0xbc09a81ed03e6 0xf9c0ef81cf03aa 0xfec20586cf055a)) (q (w 0x1164373845307c2 0x11c419a864113c2 0xbe1c1837f08ea 0x149201bc4c906c9) (w 0xde01b80678f0e 0x54e1c1836b108e 0x11640a984df06c1 0xf8440786cf086a))))) (q (q (q (q (w 0xcd41bf836b0992 0xcf423787830c82 0x137c2a0402f805e 0xab626f855e82a7) (w 0x1162017c02f0f1d 0xa4c14683cf033e 0x7b409a42d183aa 0xf9e386847686c3)) (q (w 0x12c420582d106c2 0xe0c1b5803685a3 0xbc25c83e105a2 0x11be0e7852286c3) (w 0x150626b873b07a9 0x73c4ac87490bad 0x149409c827a8abf 0x157c29185270a5e))) (q (q (w 0x102c2a083cf00ce 0xcf423b81e30962 0x13241f082d106c2 0xbc25d84b90706) (w 0x1abc18a402f8f06 0xbe01786bc86c3 0x137c09a81db0a51 0x190429c84530876)) (q (w 0xbc2568483066a 0x150619a83d8805f 0x11640ea877f0269 0x90c3b8829d086a) (w 0x15064ce84b90a82 0x4d22afc1d50ed5 0x4d2357c78f0906 0x157c35783e1131a)))) (q (q (q (w 0x1c3619a88c909ae 0x75422c819f0519 0x15044ce870c8e77 0x19240a94541805e) (w 0x1dac0e285230b36 0x13241ed813508d2 0x54e15684830996 0xb6402182550af9)) (q (w 0x215429182f310b2 0x63c0cb81c50332 0x75c21d876b037a 0x102c1ff81530d5e) (w 0x18e426584b507f6 0x150419a8771053a 0x137c2ad4153805e 0xfec1ed86da85b3))) (q (q (w 0x1b2c257878f055a 0xb6426584c902a6 0x135c01786390a82 0xbe017833507a2) (w 0x14cc01784810ded 0x1aac001884c805f 0x269422c4153872e 0xbc35e873b0cd2)) (w 0x120419a85330972 0x156c5330966 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,32340684347767820887670790),(7,16309379303),(19,954875282531164297),(20,1117014766332076160),(23,1121520017038385266),(24,63),(26,544755279439118145865691332752),(27,819738703722905682),(28,1013423729169260689),(30,96768768655499),(38,70729023428980979902242951),(43,8671005664617467879563),(51,12215058455),(52,12215058583),(60,435806883542358030672054009992),(62,62871780364736984255660168),(73,1126033512673271955),(75,14161469587),(76,1581119),(77,123160269013145),(86,544757697290793403921059741836),(87,121508719665298),(92,10470252679),(94,1099011912359174291),(95,75566792792319196463841419),(98,1126023065098494139),(100,73752481730196617297141913),(108,10469466139),(113,576525630670618671),(114,105563317608481),(115,11677851755),(116,15436529783),(117,1121530462668038296),(118,67103057766500568564629638),(121,65591937173778705698422924),(123,576527280475308124),(127,105563586494497),(128,85772108308513),(129,85771571175457),(130,16309346410),(131,614087780911355058662230925409),(133,869295341987176495),(134,1103505068572344472),(136,5792966772361025167496),(139,869298093920854161),(142,12953264273),(148,136903090577553),(149,4543804502870635766708869174296720),(150,222104838832168),(159,792729753027199111),(163,3959832605),(168,8523413684433464967302),(169,621516630368210548339745874120),(170,73148498426729119549341864),(175,8302034751046783672473),(178,136347160117308),(180,8596759265629327753272),(182,16643956851),(183,15503081578),(189,9224466535821658775730),(201,136902151078057),(206,544755278406032920444406988938),(208,8744693534779314937998),(211,355820107844632593),(213,8671019180364488376496),(223,114362699612329),(233,106114483200145),(235,136903426154641),(236,128658364039337),(250,71031291808897980798419078),(255,56826413423925238221193362),(260,1013431975439237273),(269,123155772473377),(284,32989308665898),(285,10201342041),(286,128655343976495),(288,9150639029328392061096),(289,137454054678689),(292,977369639960068230),(299,105563586043937),(310,106114617548957),(314,75264155103672465690681376),(315,1491007),(316,136905507012789),(317,4353697344013394558998),(318,576525630871920687),(319,463901001410535438),(321,6530723898583773839416),(322,5071065443384387415831203327442976),(324,9224466514930870706315),(325,614088687901056874379547574428),(330,222656742391880),(340,1121531013698658477),(342,9261387045018964861042),(349,8486398574354947539078),(351,127007620407462),(353,788225053955334286),(355,1049431081818857606),(358,495455339819950122),(360,616567893005251426327671087287),(366,66528171458585),(367,8560081976655523029137),(374,106115422920864),(380,127005875388591),(381,113811198910599),(382,56630218186766),(391,8191291231262544814215),(398,1013429227197423769),(400,9187437903399454187670),(401,123709286916303),(402,8671005664617468125323),(403,116562259992721),(408,75263934305759511671185553),(410,15101231313),(412,127007083323537),(415,8590901358),(420,9224489053819258683506),(421,14832787602),(426,66498926925102680015872140),(428,123708011618461),(429,96218677125259),(432,8191291231261269540999),(443,106114483224733),(445,1013431976714305689),(450,136904701452441),(457,70729798237272470224715911),(459,621516630368206037593225756806),(467,554661217604986372478236524689),(468,842269349196734606),(469,133603213631638),(474,61029405622352),(475,869289297358094493),(477,1044962122311344243),(499,9003105606939090280626),(500,15436726343),(510,75264635291010723415334944),(512,1089973376687399081),(518,12953321518),(521,38689980181750314919755858),(523,85772310077578),(524,576527279267217440),(529,138004951490731),(532,71335294344913888814252206),(537,136905439903924),(540,73753441132048326315131060),(555,88515048595504),(559,136905439895721),(560,123708011577497),(562,1130540411977007331),(563,1130538209128112274),(565,134704335896755),(566,8670811988390934077609),(567,12953460782),(569,1094498969231794357),(572,1058442681200779430),(578,12953444413),(584,644073574545883183),(594,4464648044775266025504),(596,545000433883349048),(597,4464643554371925901368),(611,869290946961080477),(616,130304208887976),(617,75264561540101164989128865),(625,4464404833902378024992),(626,1121525515335360665),(627,1117015865373171770),(628,8486502186836680622214),(629,75264598447103408885645486),(630,103911969939548),(631,136355079839911),(632,1058472914146000956),(633,67103057766501668680491147),(634,6510280736),(635,103912439644252),(644,136354475475033),(647,83571004678233),(651,932341341542989959),(652,15033663581),(653,126454307151900),(654,16242229367),(655,9187523502574337007676),(667,55313890766021444701118478),(668,127558450053296),(669,4787230567801684267853193982386351),(670,9150639005139001606187),(673,9150512902143969075257),(675,126456051982451),(677,136355683680375),(679,100615582834826),(687,1121512869408022701),(688,1053955575388168256),(691,128658297176175),(692,8486502186833526481030),(693,1089997567486255182),(697,9150675054825533341756),(700,1089999768120082543),(704,1117021364273741935),(705,14832836817),(706,8634076139426289926282),(707,1094503917638443206),(708,8191331766408306016398),(709,1058448728514674830),(710,100617059221639),(711,100617059246215),(712,129204092354606),(713,16644882551),(714,16644489335),(715,136354878374007),(716,1121523315976642766),(717,1035928531555983534),(718,1094477525801844870),(719,8191291231256705728600),(720,128656685629466),(721,1044962122311065775),(722,12953444512),(723,123709555335328),(724,16643727385),(725,864744458728898592),(726,12953395360),(727,106114953126056),(728,842273747646120104),(729,102814874558598),(730,869296994744795292),(731,1058449279075877039),(732,123708951314630),(733,1117005969500332110),(734,941366132379713688),(735,105565331054656),(736,1491063),(737,100617059377291),(738,1121529912374952103),(739,136351925067834),(740,2031735),(741,1013429225385042039),(742,1126006022265520301),(743,1121523314097250473),(744,842269349062525062),(745,1058448728581857446),(746,1062978718233223343),(747,12953551023),(748,16779059407),(749,16644833409),(750,16845856851),(751,127006881996969),(752,136904298733721),(753,103916131229862),(754,8154433764212744593544),(755,106115422871725),(756,1040432130981970062),(757,9039909001650465210507),(758,15436726383),(759,133056342835283),(760,15705161839),(761,927847083804196911),(762,136904902516903),(763,136904835711087),(764,133056611278947),(765,842269899086766219),(766,9224218816400804126867),(767,1094478076094898346),(768,842273747645841542),(769,869295345141883022),(770,9224241334399477915818),(771,102816619372691),(772,14564270256),(773,1126029113016426669),(774,127556302250144),(775,292768064397901853),(776,517946946456313882),(777,576520132105822237),(778,8191291231259122057351),(779,544969643463589913),(780,8633913992245169733770),(781,136905507004597),(782,106114617516192),(783,106115355713692),(784,8228117154969186394287),(785,1121523315976552648),(786,75566571647587284057178284),(787,14228791503),(788,1126029114626760843),(789,130300718579772),(790,1126029114626662539),(791,1058448728581857422),(792,105561236906039),(793,9187491980133442781341),(794,103915594293390),(795,69520134529876093897367686),(796,123709823844559),(797,75564800543959784178663558),(798,121510599164104),(799,1117022465396703432),(800,136904298930380),(801,128658296397871),(802,576949579732901759349121204358),(803,33248374904215516744073233),(805,63779392413751),(806,136903694622889),(807,8965959893569615552647),(808,12953428128),(809,134698765090876),(810,1013431975439237276),(811,35667111987164161644027926),(812,1089999768255258822),(813,119310837670022),(814,1126033512673812693),(815,1094498968359362743),(816,100617461899411),(817,66528171900990),(818,64878568808510),(819,126457662529583),(820,130307833176236),(821,136904701509808),(822,837753100084912186),(823,123709622419609),(824,128658431516880),(825,58830449401898),(826,1103509466618658989),(827,1126034609567867050),(828,16309272763),(829,515043509127709532471063355532),(830,67103057766500568564818064),(831,576525628791570479),(832,53331817357341),(833,12953321617),(834,576514084523212829),(835,16309379294),(836,127008761110697),(837,517972787999858767),(838,70375254458400),(839,106114214789265),(840,576525630402322494),(841,75566534713553545852207242),(842,9187519004478308466856),(843,16309141615),(844,106115422724249),(845,941322697374924832),(846,134702456807590),(847,1094503917571219657),(848,1121529911972421813),(849,999913480378728583),(850,576527280541982745),(851,8191286724910715617415),(852,123708011675801),(853,8486502187386772472008),(854,109413689245831),(856,1040455771018895529),(857,136904701575369),(858,1035928531555958952),(859,136904768356524),(860,63228831531087),(861,1067476821644869837),(862,1572993),(863,136904701575337),(864,1121523315976364201),(865,9224493566767821938869),(866,8966176093294126809288),(867,1044962122311254216),(868,1040455772629491847),(869,136905574113496),(870,8671005664617535496397),(871,8671005666267071373512),(872,100617260572807),(873,9224493566766748197045),(874,62569032459546609885388952),(875,64878568546366),(876,136905573965977),(878,136905574064332),(879,8633913996085943459883),(880,9224435015574619799756),(881,1013431976244936864),(882,60150922525369571753476231),(883,136905037242576),(884,12282380423),(885,70375657037886),(886,436899747295928352),(887,70376126660663),(888,545000433480638526),(889,9150639029330539798728),(890,9150639029330539806920),(891,136905574064341),(892,128649035137103),(893,14832738480),(894,1053937981860438171),(895,75564800543957035533877386),(896,1126033512673747122),(897,1053955571093258302),(898,8634076139976448901318),(899,1053964372488560782),(900,4464548950739855573017),(901,1121529913381945557),(903,127005875159175),(904,1013431975707648145),(905,127557241798801),(906,9187577554025263325362),(907,1121524965579661520),(908,9224466535821591634066),(909,1121529913382019285),(910,137454054777041),(911,1022381994384711762),(912,1053939081372049575),(913,50583038287901),(914,8966176069101918019757),(915,70730646963161688956272816),(916,75264561531076371266592942),(917,576524530152382493),(918,66528171532317),(919,792729753094414482),(920,8486371571451095793832),(921,98967926169768),(922,576525630402183215),(923,128656685785135),(924,106115422855328),(926,70376462598206),(927,16711999704),(928,12953550894),(929,137454054776993),(930,127008761258182),(931,6899906540717217235110),(933,15839338695),(934,9150679564477508780242),(935,1094504467595583690),(936,127008761258150),(937,8966180598543021744334),(938,1058473471016042667),(939,9224218816400803995787),(940,1058449279075721355),(941,9187347847351838892209),(942,123709084262415),(943,15772401851),(944,128658364440777),(945,133603213631654),(946,106115422871720),(947,8560329705972183711912),(948,1126029114627186893),(949,1121512869407883437),(950,9187532518028922503342),(951,136903761952921),(952,16711876809),(953,1058473470882119885),(954,136903694917813),(955,136905439584425),(956,7969754636150751019153),(957,1982583),(958,119310837670039),(959,136905506881717),(960,869298093920878737),(961,16712106215),(962,128658364375241),(963,10200997911),(964,9224466514930870706330),(965,6936818040514165268627),(966,53199119357155448965939336),(967,1126034063570518228),(968,106115422879917),(969,66528171483165),(970,16241836151),(971,8486502192334641946826),(972,1058462474557808840),(973,1121515068766650536),(974,932325396946477190),(975,1126029114627023021),(976,1121524411998199942),(977,8634098644228005576842),(978,9224218816399394660499),(979,999913480378474635),(980,66528171753532),(981,954879133305340103),(982,121510599155912),(983,9224493566767822184658),(984,128658431410379),(985,8670969628123868012742),(986,1121524963968909513),(987,12953485489),(988,114362162716832),(989,75566608324875160833597610),(990,1040455772629557383),(991,1044962121035997319),(992,136905574113449),(993,7718240278),(994,75566829690313692289409158),(995,100616455266439),(996,134705007132872),(997,63228093095965),(998,7718273098),(999,1044956623813607624),(1000,136904030486741),(1001,837770148085809267),(1002,9187568541327712329888),(1003,75264561508574868086128833),(1004,75566534713545849337888924),(1005,134706416525492),(1006,136905439477929),(1007,136904768463029),(1008,7084391982655930638369),(1009,9224218816401206624403),(1010,53332220059680),(1011,5071067922891538512274376502927374),(1012,85771571437601),(1013,9224430485583491883162),(1014,15101321294),(1015,66526963302425),(1016,1094503917571096746),(1017,123709890822301),(1018,8302034751047790559389),(1019,1126002723327918234),(1020,8744693553474032943246),(1021,1121524412534538294),(1022,1126033512673779925),(1023,106114617442449),(1024,1040428282691068039),(1025,96218677125262),(1026,9224430486133851676826),(1027,1094503917571219669),(1028,96218878656654),(1029,14564352146),(1030,8633913992795529773222),(1031,1121525515402617049),(1032,96218408689806),(1033,1044962122311000233),(1034,1058467972182835371),(1035,70730351734181270345859210),(1036,8670987650768647307402),(1037,8486353554853428838568),(1038,1094478076094660755),(1039,8117409665079062012051),(1040,106115557032093),(1041,70427603630808318149271692),(1042,1049465169229701263),(1043,1121529913046163637),(1044,1040428282691272873),(1045,869298644482097320),(1046,106115557187752),(1047,1126003273486385299),(1048,1053968764628787306),(1049,70730351734181820101673098),(1050,15772074103),(1051,6161707950666083065870),(1052,15705358447),(1053,98416425255046),(1054,932341891634380939),(1055,127005875363990),(1056,127555161399467),(1057,40213812376410794262656290877009477778),(1058,12953542829),(1059,9187527993535688491185),(1060,127008760782983),(1061,136904701657254),(1063,128108541304966),(1064,126458401448070),(1065,136905037054153),(1066,1126029114627170474),(1067,1121523315976298665),(1068,113259361722383),(1069,869297544030847121),(1070,1126029114626908330),(1071,1121530463943221474),(1072,1053968765232791614),(1073,9224218816400871252138),(1074,9224218816400871252141),(1075,75564800543958136387920040),(1076,64878971609138),(1077,1040455772562309263),(1078,70729798237268071574225031),(1079,869297544702058663),(1080,119303521706016),(1081,932345739992227975),(1082,130307833077932),(1083,128658431148204),(1084,128104850071694),(1085,1126002723126616218),(1086,1040455772562309254),(1087,1094503917571063974),(1088,999915679401984198),(1089,1094503917638443174),(1090,6862977020473640075402),(1091,9224214306203972616334),(1092,136355684073591),(1093,824254950485975175),(1094,8670987641421523443850),(1095,74962034928283478948176070),(1096,56826413405907541311045770),(1097,106115422748817),(1098,8707795544681603104920),(1099,14832705692),(1100,64878568546363),(1101,8560131520100318937254),(1102,102816552321087),(1103,1040445325188653191),(1104,96218610016391),(1105,6899893028269067485329),(1106,1130531065322496166),(1107,96768768532615),(1108,127005875372207),(1109,100617126535303),(1110,12081045679),(1111,1062978720112394410),(1112,10403111055),(1113,106115422814368),(1114,824254950418817166),(1115,100617059385513),(1116,1126029114626924717),(1117,106113610784921),(1118,824256600223375531),(1119,8634112124787028901935),(1120,579425760714622238660811366566),(1121,12081045649),(1122,134705611301043),(1123,136905037242544),(1124,1013431976714764500),(1125,97311141617696),(1126,824254949345083530),(1127,14228791441),(1128,15772475506),(1129,1035951073422860384),(1130,932341339932188806),(1131,851283145454321821),(1132,129207717454011),(1133,4243246590093725286470),(1134,927853687049093319),(1135,136905574064281),(1136,9261355500028149792934),(1137,136904902574249),(1138,8634098642579275219111),(1139,123154966519841),(1140,1121531011081502901),(1141,900812294585450633),(1142,7969808679346547925128),(1143,53332488683552),(1144,123159866613912),(1145,123158188392481),(1146,106115020071065),(1147,106114214764689),(1148,35738087718944),(1149,136905037045961),(1150,63777848959036),(1151,136904298799280),(1152,63777848959005),(1153,544988887132012576),(1154,1121523863517569184),(1155,128106460790951),(1156,8634013077484957196454),(1157,113811198722191),(1158,100617462005907),(1159,114912791191690),(1160,1121523862846480534),(1161,1035941176476033082),(1162,9187573052624927580329),(1163,824256598545416326),(1164,8523413690482456576143),(1165,1013431972486389905),(1166,12282093703),(1167,8671005664617467854987),(1168,35738087784480),(1169,9187532518579013812395),(1170,75566497671438364191400110),(1171,9150404786065225777184),(1172,56826413428427738605519000),(1173,12953551017),(1174,824256598813925514),(1175,129757473013905),(1176,10201341984),(1177,70376663924795),(1178,8670811983992216232071),(1179,133603213631623),(1180,842273747176325270),(1181,842273747176317063),(1182,1062978719843836074),(1183,792729751819272330),(1184,66528171204630),(1185,133049497796670),(1186,1013428677307007121),(1187,9187491977930661314694),(1188,74961702850853658038632600),(1189,1126033512673460370),(1190,53332488618016),(1191,544971292999606304),(1192,14563565590),(1193,1121529913382019281),(1194,1121523315909451952),(1195,1117021362663121002),(1196,106115020251311),(1197,136904768585881),(1198,797190464721084448),(1199,1121520017173348512),(1200,1013431976714248337),(1201,130306960687304),(1202,121510599196848),(1203,9187491980683266064544),(1204,15435948079),(1205,9187491980683265704093),(1206,1035911484024823897),(1207,127558450012336),(1208,9224435015573008933037),(1209,1121525515402666209),(1210,7674624745370176069774),(1211,100617126535337),(1212,9187491980684071370912),(1213,9187491980684138119325),(1214,136904970133729),(1215,123155504037921),(1216,9187347847351570440369),(1217,16644980855),(1218,16643792985),(1219,103916399558813),(1220,8634121164425769902251),(1221,16643792928),(1222,1121529913381945525),(1223,7969952794534623781000),(1224,8228094636420488208523),(1225,70730388542092227409985708),(1226,544998783004975133),(1227,8523413688831578595462),(1228,1062963865631285280),(1229,136903157743785),(1230,16711876777),(1231,15704383535),(1232,13825335343),(1233,14563418144),(1235,12953297041),(1236,8120967200),(1237,1117025762320244814),(1238,63779392839730),(1239,8486371572000851640494),(1240,136904701354157),(1241,783696711826137150),(1242,9187518933551955796000),(1243,15570837677),(1244,1094477526070345866),(1245,7651278950),(1246,134702188298408),(1247,1121515067424448672),(1248,12483518599),(1249,7637731257222756966542),(1250,66498483964537087903039633),(1251,6678442016945168629896),(1252,1103514962096447634),(1253,8302034751044299792417),(1254,8966135555946456694937),(1255,102816619585650),(1256,128658364178601),(1257,136905439895732),(1258,576521232355672119),(1259,8302034751047320412305),(1260,123158188490785),(1261,75566829690313692289499290),(1262,8634112167668653932606),(1263,16712089769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521792,get4 s2521792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf8421b871d08b1 0x4d40ea871b0cba 0x1af4156899d0efe 0xeb216cc02f0a66) (w 0x1bec3a182d906ee 0x2674156813503aa 0x14cc01786bd0efe 0xab41de84d8855b)) (q (w 0xcf401b42d9805e 0xdac2da820308ee 0x12b416887f3051e 0x12ec38b867107c2) (w 0x14cc35e82d90972 0xf241c183cb06fe 0x552017c02f055a 0xde39886b50406))) (q (q (w 0x1b1a0aac01302ad 0x1dd409a843707ca 0x116c17585390c82 0xffc22f88c712aa) (w 0x12fc12142ad91fe 0x6540b8829108b2 0x1d9402642438322 0x55c00981b70486)) (q (w 0x62a026c8e3055a 0xf40da82430eca 0x12ca026c8e3009a 0x1b82121c815079e) (w 0x12ca168c32f0896 0x82c12182d9878a 0x175c149811b04e2 0xbc22e804d02fe)))) (q (q (q (w 0x4c4ef81568487 0xab412181b5036e 0x6da121c02f08ba 0x1154179c1b5104a) (w 0x90c1bbc43702ea 0xbc22e82ad009a 0xd041cf8722809b 0xbc08d85110a4e)) (q (w 0x9842eb878a8487 0x87449d80bb026a 0x21143bb85b1043e 0xfa42fc88da855b) (w 0x117426583c98a5e 0xfa425e87e687d3 0x133429184cb10b2 0xfa41d7831487d3))) (q (q (w 0x12d415883fb08a2 0xbc14681bd0ee2 0x48c00380630486 0x14ac35c852e87d3) (w 0xf1442883150877 0xbc1f4836b079e 0xfa6091800700c6 0x1a5425a880f07c9)) (q (w 0xab41f4845f87fe 0x11744ef81210486 0x3b421d43e9805e 0xf14428836b005e) (w 0x277c22f8123079e 0x11740908243055a 0x12f41e4443b805e 0x117426584d901da))))) (q (q (q (q (w 0x135c2f586fe81db 0xac41fd845101da 0x10ec3b884b50966 0x48c08d83e908be) (w 0x277c4228121055a 0x90c146802f08ba 0xc05c889081db 0x90c422811b01da)) (q (w 0x81c4a884b28173 0xab403380b9026a 0x277c12188450242 0x277c416802f08ba) (w 0x2e6121802f08ba 0xab405c81cf0099 0x484017845d0486 0x2e60bf87d8809b))) (q (q (w 0xffc25e85f51149 0xf2634e84b281db 0xdfc41f8019055d 0xfe21f4c6bf0b9e) (w 0xaac3af843b87ca 0x25941eb445f829e 0x15f616583908a83 0x2ea2f5c69d0f05)) (q (w 0xb7a2fac003000e 0x19aa16fc1450806 0x231a0cdc6e70336 0x160c06a4649886e) (w 0x1ce03980fa8d2b 0xb2357c96507a9 0x5242c5402d858a 0x1bfe28b88d48db7)))) (q (q (q (w 0xc5a1b4c34106d1 0x524300470d902e 0x1faa38ec223043e 0x52c1fc4731897a) (w 0x1d0e194819a8e77 0x115422c83e305a1 0xb461d784d7118e 0x1a023a4c40b0961)) (q (w 0x1dbc4ce46818682 0x4c43ed87488eeb 0x1d26205845d096a 0x1b2e1ff880f0d95) (w 0x20223ecc2e305a9 0x1b323edc1c51082 0x23ec313829d0dce 0x12de20584b68fcf))) (q (q (w 0x15c23f5c6bd09a9 0x190c3f54817887e 0x6c0018832904b 0xb8437048338f42) (w 0x71443242e1884e 0xa160bf82849083 0x252a2a1c5430ab5 0x5d4161455b81b6)) (q (w 0x213614986bc8587 0xcfa432c4d710f5 0x147426a487b8d7a 0x23564a085589123) (w 0x135c105820308e9 0x4f401e806491b7 0x98431048ff8c06 0xec409086508c43)))))) (q (q (q (q (q (w 0x45e13281169283 0x2546111877d0969 0x1e224aac32d08b1 0x165426a49658976) (w 0x16400f8080934b 0xef44e2866e93c3 0x27161d289c493c7 0xdea4f1c9e301a9)) (q (w 0x32a1bdc2090fe6 0x3ca010c021016e 0x100c22d406d80da 0x12c199808281e7) (w 0x2f605e880a8667 0x5c413181c110c5 0x279e00a82ae93cb 0x12ec0f8847302f5))) (q (q (w 0x6dc0aa81b482f7 0x275e1c089d682ab 0xa124f4c14d0a2d 0xc141fa4285897a) (w 0x116a4f5c1b908b6 0x279a181c4ef0606 0x3cc0dc83f5056a 0x21da15ac4030282)) (q (w 0xdea1fac4550f76 0x8bc255437b822a 0x1eee1ff86b68957 0x1bf612986fd04a1) (w 0x27b6128817f07c1 0x263424180bd0d41 0xfd64c483f4817b 0x177c0dc82bf13cd)))) (q (q (q (w 0x14d215fc13511ca 0x137434246a189b6 0xc5415b87ac8d0b 0x194435e42b78626) (w 0x26361ef88189313 0x246a4f3c37f0d65 0xebc1ea49ef89ae 0x1d6c14949f18656)) (q (w 0x72c414475b851e 0x1f9e21a87e693e7 0xb4e1698181085d 0x162a046c08d0f49) (w 0x1e960bf81b702b2 0x18f2109c2290425 0x8a606580cf058a 0x1ca162c0db01e1))) (q (q (w 0x1084188407380ee 0x18f646f80ba80ef 0x4d24fac1f70eed 0x27d60f489f5108a) (w 0x92e26c824b0375 0x22ac44581cb0e65 0x2242445c60103d2 0x14b24fbc0310d7a)) (q (w 0xc445f49f981ca 0x1af24fdc1f70a3a 0x7dc30080b7055a 0x1e7c09a49fb93f6) (w 0x7a44fd84330816 0x148c0fb83e309ae 0xffc1fb479f9116 0x6410c879f1117))))) (q (q (q (q (w 0x10ec2bb479f8c02 0x10ee22384430ebe 0x1d7c1f283f91121 0x1e7c21d80310d7a) (w 0x7dc10c86010032 0x10ec12585228877 0x1e7c300891d0432 0x180405b81f7055a)) (q (w 0x1c4408c8978855b 0xa841b4443b8fe6 0xda60be87468543 0x27da300c4bd10b9) (w 0x180439485230c86 0x102c09a817707c6 0x7dc0f489d30866 0x5de10c82ad06d2))) (q (q (w 0xab634885ef06c9 0x88a1b4c39b0a59 0x1f7409a417782ee 0x4d22f7c1e903ee) (w 0x1a4642281e91256 0x176c0fb810b0ae5 0x15ce291826504b2 0x8fc2b988b71059)) (q (w 0x5fc49e423f8d22 0x21142f7823e8ae7 0x188409e8134847f 0x60c3c580088c43) (w 0x4d43028261124a 0x26ba0c1c62109ae 0x1ba40c18145018a 0x135c2e68621043e)))) (q (q (q (w 0x25da11fc23f043a 0x131c09a45cd838e 0x7343f446058c3a 0x1032310c0fd0526) (w 0x176c20c469181fa 0x1a461cd86910a6a 0x188607e84c70c41 0x7041dc831908b1)) (q (w 0x14441d084dd033e 0x704146862104da 0x16f41d841c18a5a 0x10340e78459018e) (w 0x87a1d0c1a30966 0x68c34843b992b2 0x112c03e46218a5a 0xa6c02783a10762))) (q (q (w 0xb41c481270bea 0x1f7c2598409018e 0xee409881c10c42 0xa34105826b1156) (w 0xb60d1840d039e 0x173401681c10269 0x13e3048388805b 0x1f629684dd0215)) (q (w 0xb601681c18a46 0xcc21d0c3e30c49 0x10449643318232 0x14544b285ff03ee) (w 0x1ada1dcc25904b6 0x6f43c1873f0cea 0xee61ff83b9050e 0x1e0c39f867510ed))))))) (q (q (q (q (q (q (w 0x6f43bd800f07fe 0x124c29a825f050e 0x1af4294849d0a5e 0x36c4dc42878062) (w 0xa2613487890512 0x1af41dc877b0976 0x1dec29482870062 0x1e241f0855a8773)) (q (w 0x12ec28d82690e4a 0x148228ac77b03ee 0x124c28a83b90512 0xa263bd84bb050e) (w 0xee61cd869b0335 0x14560eb84810f05 0x3a424983b90a99 0x128414485450d7a))) (q (q (w 0x146e4a9819a8773 0x124c250854d01d2 0xa2614483b90ef6 0xee641388570269) (w 0x72c09a89870179 0xee41ef87fb10ee 0x124c2a6849d0ef6 0xd8a05ec4a101d2)) (q (w 0x13041c6838300ce 0xcbc3738431082a 0xa7c346829d0a8a 0x11f4240836b0f0a) (w 0x5643c1873f07ee 0xffc43b861b026a 0xf6c249854d099e 0x3a43bd83df0a92)))) (q (q (q (w 0x13ac362432f8942 0x101c3b686bf0d3e 0x2f41978827026a 0x3a4249854d0ef6) (w 0x2f625085130942 0xcbe32f80971295 0x99c10587830a41 0x14421b1c145026a)) (q (w 0xe363bd89370b66 0x25943b183630a5d 0x1af414480bd071a 0xa1c249849d0ef6) (w 0x66c09a40bd8a4e 0xf9c3bf42898efe 0xf9a1b1c1ed0906 0x48c3ff438d895a))) (q (q (w 0xf6e24e852e8773 0x15a21f3c6410969 0x203220ac0410bd2 0x1622260c135027a) (w 0x18f41bc891d0032 0x23c01484670966 0x148626e852c89d7 0x90e2f1828f0486)) (q (w 0x262414680c70da9 0x12cc121813503aa 0x874111808f08ce 0x178c147424389b2) (w 0x90e12186a08a9b 0x87411184eb0a59 0x42e26c82430216 0x24443c184511085))))) (q (q (q (q (w 0x8640f581ed040e 0xc4c20e87b083d7 0x92400380630487 0x1e0c24386270dce) (w 0x166c42380170e7e 0x13640ef81eb043e 0x82c3c186b480c7 0x18e031828d0406)) (q (w 0x2474343831f1065 0x67c3d0803708b2 0xa3409a89b71362 0x260414940378b5e) (w 0xde01b8063051e 0x114c0d480510485 0x6f40ef867d09de 0x132c09b84d90a46))) (q (q (w 0xdc01485db0652 0xb9420e870480c7 0x25bc22c84ef061a 0xa42ed832900c6) (w 0x148c26c810b006e 0x176c01440378062 0x277c34388e280c7 0x76c2d6811b00c6)) (q (w 0x15b201bc0370c3e 0x26042d7410b89b6 0x6a62d6828f0526 0xc5201bc0370a55) (w 0xac42de812700ba 0x87c20484b3018e 0x1f7c105826b0292 0xa4c2eb85e312b2)))) (q (q (q (w 0x7ae03181cf1152 0x1dbc25982a9097d 0x225418f8301115e 0x64431a819f08b2) (w 0x13640f5813504da 0xa4c45485d700c6 0x1ddc03141eb839e 0x4c409784c10d0e)) (q (w 0xa2a0f5c1cf03d6 0x11644b784350dba 0xe3425f42438652 0xf8412084b309b2) (w 0x4d44ac820b0486 0x46c22c819f0c3e 0x22a40f5832912de 0x73c29585d70526))) (q (q (w 0x1fb40164037806e 0x87201bc03703d7 0xf1411f417782ee 0x5dc3ad85c50cf2) (w 0x432121c037108a 0x1e0c3c28947018e 0x175c2cd878b0e7e 0x60c130828d0ebe)) (q (w 0x87c1218777026a 0x5dc42285ef1276 0x43603180370eb6 0x20b409a81e91251) (w 0x1c844704183908a 0x60c098892b03b6 0x43409084d9097a 0x1362086c037108a)))))) (q (q (q (q (q (w 0x175c41688b7048a 0x22ca086c037021a 0xdc08681838b5a 0x4343f6823e821b) (w 0x7ac33c410d806e 0x193a01bc037021a 0xc6417e410d8026 0x8fe081852883d7)) (q (w 0x2012121c29b0ee5 0x13435e4249897a 0x9b60bc8600809b 0x27120eec1dd05bd) (w 0x138408341198232 0xa2e25d87c4820f 0x1bc2154c4bb13b5 0xec20a42df8926))) (q (q (w 0xc0601887028077 0x10aa15ac1cb0569 0xfc457845507da 0x5d40da84371012) (w 0x64428403f838a 0x41e2518106871b 0x64a1e2c82d0d79 0x136c07b4193825e)) (q (w 0xee001803a81ef 0x23fa05cc4bd0171 0xebc39343ed838e 0x19ac28a8874882b) (w 0x18409f442b918e 0x114e3188524827f 0x16d2031c02d00c5 0x1a8401444559036)))) (q (q (q (w 0xdc0e789b28053 0x13dc14644878062 0x121c22c8431073e 0xf1c08d85110d42) (w 0x1352243c0630b92 0x13862e480310d42 0x13fa014c4870051 0xa4341448789b6)) (q (w 0x1034029848689d7 0x13ae01484eb006e 0xdc17a88590819 0xee403144ef8052) (w 0xe7c27844f789de 0x144411e845504b2 0x1a3c1ac828f1126 0x148c29a802909de))) (q (q (w 0x149a11ec06309ee 0x8f409a885b04fa 0x112401484ef0d1e 0xdc27b85230b92) (w 0x136c2ac423d89d6 0x1156014865084fb 0xa4c2a681bd106d 0x1034224823d04e2)) (q (w 0x26401b802908aa 0xa3a04cc029051e 0x16b404c882d0052 0xd6409a40998052) (w 0xa42d680630132 0x108c1fc402988aa 0x266375852e80c7 0x8f63c8882b0519))))) (q (q (q (q (w 0xd66014886f02ed 0x26c43dd41c18382 0x186c3be865888ab 0x87c2cd88470e7e) (w 0x4d4014803705ea 0x14ba275c1d503b6 0x14422c831905fa 0x175c01b8635033e)) (q (w 0x148c17ec1cf1152 0x137415644ef80fa 0xa6c21e86870a3a 0x49c03884590712) (w 0x12cc058836b018e 0x1f7c105821f0812 0xb401b827112b2 0x73c14985d71152))) (q (q (w 0xa40e0807d0a46 0xb627780310a5a 0x269c13583ed0269 0xdc17a891d005a) (w 0x13bc03e85230bae 0x9ac10583fc805b 0xb4301813509ba 0xa4c07e85d709de)) (q (w 0xa403e8523039e 0x1204259402d8a5a 0x67c22c83cf066a 0xb44ac8201026a) (w 0x73c14983590bae 0x19400389170052 0xdc17a83b907da 0xa448e802d0bc2)))) (q (q (q (w 0x1f6091868280e3 0x13aa063c1a90051 0xa42cd884712e6 0x262091c1cf005a) (w 0x13401b82190bd6 0x76c0ea81350052 0x48c01680c70062 0x148c22488590a6e)) (q (w 0xdc17a81bd039e 0x1f6016803100fa 0x148c1ed8449067d 0x13401b827105fa) (w 0x80c01680c70236 0xde014807d051a 0xdc04cc9f50051 0x80c04c82711362))) (q (q (w 0xa3401680c70236 0x116a01bc02900fa 0xb406384b5079e 0x62a04cc02900fa) (w 0x18f41e78007102a 0x82c0db84b305b2 0x1e8411e813500e2 0xb406380990816)) (q (w 0x87400b807d051a 0xb60148037043e 0xb409782fd0d69 0x1f4146803708aa) (w 0x10c48740298052 0xde014887a805b 0x1fbc29a40438a3a 0x4d4201881280e3)))))))) (q (q (q (q (q (q (q (w 0x1f61ef84d71172 0x71422c890f0859 0xfe21b8175007e 0x7fa038c0710a59) (w 0x26626b88190c52 0x2632063c113098d 0xb9c213412382ea 0x88a093c4d705e2)) (q (w 0x2754292419f82b2 0x16820d4c2770a5e 0x26c4bf41c186d2 0x806229853483ff) (w 0x7fa105c3530919 0x7fe07e81d3098e 0x116422d841b05e5 0x87e09e87628433))) (q (q (w 0x230211ec59309a9 0x9ae09783e111ca 0x9c62b684450af5 0x86a13bc6ff0375) (w 0x9da156c97f11ea 0x52c05a883b0302 0x10ba13bc83f05f2 0x1e9a17ac42709a2)) (q (w 0x1f241e842fd8652 0x90c365880f13ce 0x90e1ff83af0652 0x1f3a1acc6611199) (w 0x23ca1e7c3510b06 0x266a1f6c0fd0c3a 0x120c42f43fd8396 0x140c11a85348837)))) (q (q (q (w 0x70c0e48134846b 0x23c04480ca8387 0x16445187e10e62 0x70c30e80230c5e) (w 0x3cc297408f81fa 0xc406a806d0dd6 0x27406d86bd0046 0x14ac07e861d13b2)) (q (w 0x9141fa406d80ba 0x228c03681b710f2 0x23e0e1852d011e 0x16402a806d0011) (w 0x27434a80f480ab 0x8c04088a301b6 0x23c02a806d8386 0x3f40e1861d13b2))) (q (q (w 0x4bc036807880ab 0x70c45180070046 0x1e63bd830080db 0x207404680870195) (w 0x1b402e80790976 0x187435e80230b6e 0x278a036c1c31146 0x9cc48d80db013a)) (q (w 0x1874011812f00da 0x3f402a81c31146 0xb5c01c870280ab 0x18ec04487950232) (w 0x1af4003803104a6 0x1e0407f828b01b6 0x14d2036c00501fa 0x1e601883310cc6))))) (q (q (q (q (w 0x1e41d180a301e9 0x1c4416b80390be2 0xa2c299806d09ae 0x1c3c080ff01b6) (w 0x402036c0fd000a 0x22629689f904ca 0x20a4046c5ed09a9 0x1644236883500ba)) (q (w 0x8dc01881a30c5e 0x14bc41c89d4811f 0xc409e81410a4a 0x261c13381c3011e) (w 0x1702051c3b90d7a 0xcfc1ed85c907d2 0x28c0dc805d0be2 0x99c4c381c3011e))) (q (q (w 0x2241dc86bd01fe 0x25ac19b843a8113 0x14ac0b38672811f 0x17e404783af10c6) (w 0x14bc29888a3104e 0x1a8411e408f87c2 0xc407e806d011e 0x27e2047c0891072)) (q (w 0x3f404780a38522 0xcec371408f8112 0x1e0429989f900f2 0x20e404784d70976) (w 0x28a03cc08901fa 0x20042fd800900da 0x1b604480fd00f2 0x93c03cc20501e1)))) (q (q (q (w 0x23e06e817d008e 0x84a036c1d100d9 0x24d42928795026e 0x14a40f181e903e2) (w 0x70c06d82510012 0x92425e8759039a 0x68c03685910b6e 0x22428182370062)) (q (w 0x1b43c080fe80db 0xa42036c0fd0112 0x2260e6861d105a 0x28e299839902c9) (w 0x25144b089d70f59 0x24ba01cc3af0072 0x1af412f839f0c56 0x276428880890a52))) (q (q (w 0x152044c0fd0112 0x5b202ac06d0262 0x74404440dd91be 0x3ce0e885b68113) (w 0x278419d832d0381 0x4660e880d70b66 0x12c0f7893f0451 0x464078825301ea)) (q (w 0x1b407e80a703a2 0x2244c3875701e6 0x210409a40f380aa 0x22402a898701e6) (w 0x12404e82c481e7 0x261c0e181351146 0xe9c1ab820e8233 0x27bc06d881f03de)))))) (q (q (q (q (q (w 0x160c07a4165814e 0x229c0db80cd049a 0x2402c801f13c2 0x74404780a702ca) (w 0x3f403680f30232 0x15602a8089130e 0x1352036c04d09a9 0x149424f8031005e)) (q (w 0x19c3e140898a5e 0x3ce1b58383011f 0x14ec29488390dad 0x14413f8523039e) (w 0xb8c37d8313037a 0x135c01883d10d76 0x1494079852f093e 0x22425c883880a3))) (q (q (w 0x14602880898a66 0x51a08cc03110c1 0x46425e852703ca 0x2243b887f50a22) (w 0x14432085a7009a 0x14bc26b8525093e 0x14bc24b887a80a3 0xf52044c0510052)) (q (w 0x2220a9c4d702a6 0x232c20a40899072 0x22429984bb0a4e 0xa4294815301fa) (w 0xa5c3da405180a2 0x3b40d881e08113 0xa044658527114a 0x110c4a140ed87fe)))) (q (q (q (w 0x73c3db852304f2 0x13403780ed0a52 0x1ec41ea831301fa 0xffc373819b0cd2) (w 0xc404480510cd6 0xf92028c4d70a62 0x19a41e8859908ca 0x135c1ff86e70336)) (q (w 0xf6c036408980a2 0x135c01883d500db 0x1a2c01789dc81db 0xdfc1e783db07f6) (w 0x14bc29585310062 0x54c03683d682a7 0xc426b808901da 0x1a82028c0510be2))) (q (q (w 0x2404294406d805e 0xffc1e784b48113 0xa44ca852881db 0x59629a851102a7) (w 0x22a417c81ed1159 0x148c2e480e28383 0x41435e80310382 0x1fcc07681650a66)) (q (w 0x1bea0b2c0290732 0x144412f84df0506 0x183a107c0310fe6 0x83c14e83511396) (w 0xebc19487170402 0x3c3f985110062 0x1faa107c1650502 0xa042e0820f0be2))))) (q (q (q (q (w 0x83e00781650062 0x9840f881cf0df9 0x1ce4334813508b2 0x12ec26c83c1077e) (w 0xebc2f889328427 0x242448387048453 0x110c29181cf0df6 0x1a5c19486710d2e)) (q (w 0x84c293822909aa 0xc403689d10b82 0x3c082845d02ca 0x2512007c20f0a52) (w 0x3f408180ff0706 0x83e3af8526820b 0x28e00780ed0145 0x112429888d90a55))) (q (q (w 0x73c29184d50886 0x116a109c0310522 0x1a94281416982d2 0x97c29482130242) (w 0x1e4c29380a304b2 0x3b429a86a102da 0x149400785330f2a 0x3e3f9851102ca)) (q (w 0x28e07b84310c7d 0x14d40078399079a 0x13b414840f78a66 0x1d7413f41658a6a) (w 0x6f40e780a30a46 0x14bc1cc80f702ca 0x14942998535001e 0x28c04485108147)))) (q (q (q (w 0x14cc0b687f30732 0x28e3db82908113 0xe6429a81530111 0x22629987f30a22) (w 0x97c35e83990ca5 0x3de3f985110a52 0x1eb435c87970a55 0x14bc1b583bd0b06)) (q (w 0x12cc0a9c533001e 0x596014808901ee 0x3c297849d0231 0x12f43eb84d88233) (w 0x46608c81530112 0x97406cc0d90c21 0x1fcc28881190a4e 0x4660b285250a66))) (q (q (w 0xd0439181830a4d 0x14441cc8119009a 0x46604485330fe6 0xc4109c5a70119) (w 0x54c007852f093a 0x134a114c1190d7a 0x2e42b98155089a 0x111c2918591096e)) (q (w 0xf8c3f9803109aa 0x224007852f093a 0x1af40a980f702ca 0x22611b82290232) (w 0x20e404480d90a4d 0x1af4294825f09aa 0x12740b285250232 0x1fcc28880310a66))))))) (q (q (q (q (q (q (w 0x1a1c044c00f0a5e 0x1cac29440b98782 0x102c09a83990abe 0x12cc25a847d0906) (w 0x117403687f30a22 0x3c1f0865d0796 0xf3405c80510112 0xf84028878e8173)) (q (w 0x144367808c80a3 0x117403680310536 0x14600783db0112 0xc402886410425) (w 0xf6c044845d00da 0x14a2028c00f0172 0x131412c825f0146 0x232051c47d0906))) (q (q (w 0xf6c05180510652 0x14441cc80310172 0x1174036800f0fe6 0xc404640518112) (w 0x164c044845d00da 0x18fa046c00f00a2 0xebc19486e312c6 0x236028800f011a)) (q (w 0x14441cc8613041d 0x22422e806d0fe6 0xbbc37a84310782 0xf3400780510c7e) (w 0xe0c39f400f811a 0x72c15f845a80a3 0x159c29184031026 0x1b609781310e6e)))) (q (q (q (w 0x262044c0290fd5 0x236128882f08d2 0x26629a83750a05 0x1324151813b07d5) (w 0x11bc33540a38996 0x231c175866a8173 0x3de14d87e681b3 0x4662ab83dd0aa9)) (q (w 0xd9209dc1550135 0x184291415386de 0x83e2ce873082cb 0x26b2109c163058d) (w 0xa72114c47f03ca 0x1efa11ec8070d3e 0x2044291424987fe 0x9fe01489f884a3))) (q (q (w 0x14a2140c36f1205 0x18436d42838052 0xa8e18782228523 0xafe33c845f0a39) (w 0x2092162c67908bd 0x111c33242c78052 0xc3e01488f28603 0xc426a875f0c85)) (q (w 0xafc29180290d7a 0x92c11242bf858a 0x524148870d0032 0x92e00182bf00c2) (w 0x147215fc2c70a45 0x53c3d182bf0e32 0x1401882230292 0xafe12584d70006))))) (q (q (q (q (w 0xafe15f801702ed 0xb163de893707c9 0x148c1628593117d 0xafc01486bd0062) (w 0x2243e18578858f 0x2c42848593126e 0xb142c780030e3a 0xebc01882bf058e)) (q (w 0x1f0c29940898496 0x88c058809b0a12 0x21fc12583af0522 0x5dc044814f0556) (w 0x9b449d424b829e 0xafe0bb893707c6 0x1af4162c7350a5d 0x92c15f85930052))) (q (q (w 0xc404482910a46 0x1af401882c48113 0x221409a424b8052 0x1840a480030112) (w 0x1464376852c8523 0x6e40e58290857f 0x4aa148c0610292 0x178c014881101d6)) (q (w 0x270410e8205040e 0x22414880610292 0x4ae11d852c81d7 0x9fc14180eb057e) (w 0x1a8a075c1490f8e 0x492148c2e905c6 0xeb215fc35711be 0xf5c1e8811505c6)))) (q (q (q (w 0x27243d783230546 0x1b44462846b08ce 0x1405b88df0706 0x1762151c3af0492) (w 0xd82162c00508ce 0x882163c323075e 0xb1416380110026 0xf6c01b40138902)) (q (w 0x9241bf86cf0c86 0xde16380610a46 0xf4409284090fe5 0x16c01b84af07ae) (w 0xebc0148323058e 0x4c37b80130546 0x186421286a68027 0x52428b85d90b1a))) (q (q (w 0xde1d7800300c2 0x4e00982490085 0x4a021c2490a5d 0xdc2918043088e) (w 0x4430a40138112 0x9241ed824a806f 0x4e00980eb0a46 0x2a4066835100e5)) (q (w 0x1240cb807b064e 0xa9c1c340438f1a 0x843bc801d0152 0x271c02181350286) (w 0xc3c02d801f13b2 0x2dc009802901fa 0x7e313888e803b 0x9fa010c0030725)))))) (q (q (q (q (q (w 0x7dc197401d803a 0xc02f86368087 0x1ce224887a80b7 0xf4a01bc32d006d) (w 0x21f203dc3d5063a 0x18e21180630d5a 0x252a066c96d0add 0x235428240eb83da)) (q (w 0x50e2f38876824b 0x1774299816d0825 0x312110c4bb0a62 0x274417985d7048a) (w 0x50e0a180290eca 0xf52124c6af0b4d 0xffc4ad424b8a82 0x5040e589ea84ff))) (q (q (w 0x73c0a142a38806 0xa9e0d688768287 0xb1600b80110b15 0xb1e0bf84bd0ced) (w 0xba61d782b707ad 0xad44f984030ea9 0x114386430f8396 0xffc491431d862e)) (q (w 0x5240a58106865f 0x6e448383148663 0xc141f8431588b6 0xc3219bc66b07fe) (w 0x1841798421109e 0x73c18a896f08b2 0xd5e3438532861b 0x1ea4308838f08c5)))) (q (q (q (w 0xd8624a847f03ca 0xeda1c3c87f0a65 0x1f520e9c8f703a6 0xe0c35e802f08ba) (w 0xe3e26e8571009a 0x25040c9879b0669 0x169c1c783d307b2 0x15c402686bd0706)) (q (w 0x2cc13d419389ba 0x1db428685770272 0x11740f283e50326 0x15240d184c9005e) (w 0x13742b886bd0052 0x64c26d853c8327 0x60a0c9c1a30aae 0x64c26d857f009a))) (q (q (w 0x60e26e85710d7a 0x60c0b584dd0aa5 0x9ee05987c28327 0x1af414987b70d79) (w 0x1af21c7c6bd05da 0x28c00043938faa 0x85c113822d03ce 0x133426480b3042a)) (q (w 0x14c0f540018272 0xe4c27e855107b2 0x14141c1811d0b4e 0xbc22e86bd0002) (w 0x4640b5855504fa 0xbc22e83e50eda 0xa41c786df04fa 0x60c0b581a30d7a))))) (q (q (q (q (w 0x41c781928003 0x14e25d85328003 0x1a82051c6790a65 0x14840008119809a) (w 0x47608c828e8003 0x60e29081191099 0x64e1d783290491 0x14ba0f3c3290625)) (q (w 0xbc22e83e50eda 0x68c35e80290a42 0x7ac09c852483d7 0x132c0d286bd0052) (w 0x40c181bd099a 0x69626d857e8273 0x76c1e2811d0a41 0x14ca08ec6bd0306))) (q (q (w 0x132c32341eb88f6 0x121c00081bd099a 0x4e435e818303be 0xf5424882b68003) (w 0x42c1d783290b4e 0x69408e827d0002 0x60c0de81190272 0xae400f40018a42)) (q (w 0x14ba00fc4110532 0x132405981e50cae 0x425c8533099a 0x25ec3e585128217) (w 0x135c085895f0732 0xa400084b90a66 0x2cc150410b8d7a 0x42c29f85510aaa)))) (q (q (q (w 0x12e429984bd0992 0x42e35e80290002 0x190208cc97d0001 0x42c19485a70d9a) (w 0x42e08c84d70002 0x1af426c83bd0fa9 0xb4208cc02f08ba 0xe8208ec1d5086e)) (q (w 0x9843ef83ff089a 0x47409a8293051e 0x1af42d680010346 0x257a08ec02f08ba) (w 0x42c08e81198232 0x141439185008217 0x257c25e839912f6 0xbe01783410232))) (q (q (w 0xbc08cc4d70239 0x1a84026810b0002 0xbe3a985328003 0x1a82085c1db08c1) (w 0x1af400081210232 0x3405780ce8233 0x1d4160802b000a 0x57c1e983d70bca)) (q (w 0x48435482930232 0x1af400086a10706 0x59c11c40018a42 0x1af4000840c801b) (w 0x402685208003 0x6442eb40018d42 0x13600089a48057 0xcfa03ac00109a9))))))))) (q (q (q (q (q (q (q (q (w 0x221c09a40af8002 0x5fc25e87f70f4a 0x19dc04a835c8233 0x3a052c0a50fee) (w 0x3f41c183d9112e 0x8fc4ec833b01fe 0x3c4b0411d8b92 0x1a5c3f541398412)) (q (w 0x3f40188139075e 0x276408e80ff047e 0x4e614185be823b 0x144434b828709a9) (w 0x41d7811d0062 0x60e000867e82bf 0x18b4370844d036d 0x1e3c004829b0302))) (q (q (w 0x135c03e820703e6 0x100c09a407d87be 0x6461ef817b04da 0x4d20d2c3fd0a45) (w 0x135c4f241d5838e 0x14c42e080e283b7 0x3f40fb889d0a46 0x76c0ea41f78002)) (q (w 0x15447941d58526 0x7c40fb81d503b7 0x76a0eac3b301fa 0x73410d41db8766) (w 0x3f40ed82930d32 0x45c4bf41cd8766 0x7344fc83b30202 0x26c4fc41178766)))) (q (q (q (w 0x7fc4c941cd8766 0x26c0e6810104ca 0x45e1d981d5022e 0x3f408081d312fd) (w 0x27e41d9809b0766 0x16920e6c3b30136 0x74421541d381fa 0x43c25080e909f6)) (q (w 0x43e0e681d30272 0x22a40f681c311e5 0x74c08783db05f2 0x4d2087c1cd0766) (w 0x1fa415683ed03fe 0x4e60e683b311e6 0x22620e9c1cd03a2 0x14a4293842b1072))) (q (q (w 0x4e43ff8117021e 0x43e0e980fd039a 0x45e04d805d0761 0x401883af13b9) (w 0x73600086ee8273 0x74e134826302bd 0x5e40e987250119 0x4e2046c3af09ae)) (q (w 0x12cc19a848105a2 0x12d4228844b0e7e 0x120428e41398786 0x12cc39f83350272) (w 0x65c05641398786 0x23ac06741798332 0x4c447680a70582 0x13e40848502819f))))) (q (q (q (q (w 0x4e42e4833e8213 0xbe429241998002 0xd428182030d4a 0x4d428880ab019e) (w 0xc3c01f816d0f26 0x17b42f885330a46 0x149c0cc86970892 0xefc26b85350a56)) (q (w 0xa6c09c83c70786 0xd600083af066a 0x1cbc227802d0ba9 0xebc26b80a50fee) (w 0xb60bf83c3077e 0x142c139815b131d 0x72c1878863036a 0x169401f802d026a))) (q (q (w 0xf1c1e184d7066a 0x1352016c17f075e 0x2ae00080a58d2e 0x1124222802d0a45) (w 0x5b43528075005b 0xc41d780ab0a66 0xd400081390a6a 0x1c0c29281390b2a)) (q (w 0x4e42ca8031075e 0x2ae1d7852b0002 0x8d416e80a50a65 0x14d401883af0a06) (w 0x401485290b92 0xebc01685f0814b 0x2ac3f680a50186 0x17240578139006a)))) (q (q (q (w 0x11e2016c33b0272 0x143c29a4035838a 0x2ae0f68532814b 0x14ca067c1f10a65) (w 0x120c299413983e6 0x74e23885328333 0x14ca0eac4750a65 0x12e429941db88ee)) (q (w 0x7c61ef853283db 0x122a0f9c45d0911 0x167429941f788ba 0x85622e83e48407) (w 0x129a10bc4690a65 0xd0c29942278002 0x92622e8346845b 0x12fa131c0010985))) (q (q (w 0x1204299426588ba 0x7ee0fd853284db 0x14ca0fcc1f90a65 0x11741f142738b8a) (w 0xa1e369853284fb 0x14ca147c74d0a65 0x1c6c29942938e16 0xade2c385328543)) (q (w 0x24ca160c0010d49 0x197429942d18002 0xd0e3808532867f 0x14ca1a3c74f0a65) (w 0x1dfc299435d8f1e 0xe4e3fe8532871f 0x1cf205fc45d017d 0x1b1429943a18002)))))) (q (q (q (q (q (w 0xeb62ff8532874f 0x14ca1dcc7630a65 0x252c29943bf8d86 0xf0e3f885328783) (w 0x14ca1e2c9150a65 0x449343c78d2e 0xf3622e89828797 0x14ca1eec45d0a39)) (q (w 0x10e429943df939a 0xf96239853287c7 0x15aa1f4c45d1111 0x11744d543eb88ba) (w 0xfd622e840087e3 0x152a049c0930a65 0xa2c299440188ba 0xaa615485328517))) (q (q (w 0x14ca0bdc17b0a65 0x437544119106 0x9e613c85328827 0xa12211c8db0a65) (w 0x420c42858002 0x109e30d85328833 0x14ca215c45d0865 0xeac299442d8a36)) (q (w 0x43608685328757 0x1dea1b1c3630a65 0x48c299443388ba 0x106e20d85328247) (w 0x6a20b4c00102d1 0x87c29941a98002 0x3ae0758532843f 0x38a11ec23d0a65)))) (q (q (q (w 0x411040e38002 0x83e10785328003 0x18a021c0430a65 0x704299406388ba) (w 0x88614485328383 0x14ca08ec11d0a65 0x1f4299415f82be 0x6460c8853280fb)) (q (w 0x14ca087c10f0a65 0x125c03a408d811a 0x73c22a85d68513 0x10ee2b380748873) (w 0x1d2225c49b00e9 0xffc2b3444f8a8e 0x1544220855688a7 0x18e0a5806288ab))) (q (q (w 0xfac22ec567015d 0x59c21882cc87d7 0xfae20f83eb0ace 0xfac2b38831015d) (w 0x107c29843eb883e 0x28605080f888bf 0x118642581ad065d 0x992153c2a707e5)) (q (w 0x100403a43f3883e 0x119607380ae88c7 0x39c23282cd07e1 0x5f421e82970c46) (w 0x6540b3843107e6 0x117c1f5841f042a 0x18c230846287e3 0xfc41f582150312))))) (q (q (q (q (w 0x12a21f9c195083e 0x11042c0847f0a86 0x1184200845f07e6 0x62415383fb00c6) (w 0x107c1f883eb042a 0xa9c226828d032a 0x9141f582150312 0x65420f83f10316)) (q (w 0x2ac45e40638062 0x170c0e084d10482 0x107c02981870316 0xb342dd4241832a) (w 0x1d2146c4cf12ae 0x59c218828d0be2 0x18c1208031083e 0x109c1f083628483))) (q (q (w 0x6643c180e8851b 0x61c1fe84d1051a 0x90421e82eb00a6 0xa9e20f8063032a) (w 0x61c1fe842709a1 0x654120843d05d6 0x10ec20f806300a6 0x18e20f8031054e)) (q (w 0xa6c44082970561 0x10f418f82e50d46 0x65420f806309ae 0x14441cf8000830f) (w 0x13440508053079a 0x8540c3846103b2 0x241268053048a 0x1a8c0c58189035e)))) (q (q (q (w 0xb9417887a70626 0x135c334843d063e 0x60318195083e 0x98a031c39d0831) (w 0x23d430241878862 0x241c3fc843c8313 0x6e4196871312aa 0x111c03a41d980ba)) (q (w 0x98e3a587448483 0x5520b9c1731079 0x23ca153c12f02e2 0x45c40842ad855a) (w 0xc422542cd8136 0x406080852c85cb 0x362045c08b03d5 0x11c00440d983a2))) (q (q (w 0xbc60e889e100fe 0xed21b1c4f50a89 0xbde1a0839105ee 0xad618782150569) (w 0x6e40bf821510d5 0xe6c2ba4391836a 0x188c2cc8770873b 0x1cdc05c8580876b)) (q (w 0xfae01081068173 0xfc601883db00e9 0x5ba1f9c79d11e5 0xfc220cc0e70492) (w 0x242c291841f888e 0x262218c52f0122 0x10ee004854f0026 0x153c48f883900e9))))))) (q (q (q (q (q (q (w 0x10c621883db0062 0x10c42fa843b06c9 0xf6c048833d0162 0x4c2e483648863) (w 0x2c42fa80bb0876 0x54a1b2c091067a 0x14b40a9c5350b92 0x202c1a2834d0966)) (q (w 0x24419e80b1075e 0x9241498152869b 0xcf4058880b068a 0x14b4048834d0862) (w 0x242c17e85e882a7 0x10c404880af0832 0x54c1b2854f069a 0x1724028815285fb))) (q (q (w 0xd34218836505fa 0xbf640b856e82a7 0xf62120c0310481 0x86a08fc32b023e) (w 0x5ea0cec0fd033a 0x114439983f707c2 0x229c28b886d0396 0xb5c18b83110136)) (q (w 0x4400c80170006 0xc418085228023 0x6f40e785aa8603 0x384293819d114e) (w 0x14bc2968301058a 0x18e4008838701d2 0x6400b800300d2 0xd2c40581530182)))) (q (q (q (w 0xd141a7829b0492 0xb3401b40118122 0xd2c008811f002e 0x24406080691016) (w 0x15f4217401182a6 0x1a614d8344806f 0x76a048c3cb0a51 0x12a2060c1ed07c2)) (q (w 0x29c07840e188fe 0x47e25082d081e3 0x148c07384471375 0x626089818882a7) (w 0x175a0a1c4bd0285 0x3162938143018a 0x219a0a1c05511cd 0x154081419d930e))) (q (q (w 0x30606081d48207 0x6e20edc43712e1 0xb426c42498396 0xc5e1c9835c8603) (w 0x81c4de808d03f9 0xb540c8869283fb 0xf040fe835d0536 0x7c40f685d909b2)) (q (w 0x5340a782b702ba 0x7f60018005070e 0x7b40f8807d0781 0x4e41a181aa80fb) (w 0x48c40c8135035a 0xb41d7807d000e 0x7c40f6815106ae 0x7f41c382b702ba))))) (q (q (q (q (w 0x24c04580f880fb 0x24093842903f2 0x206416a87d90842 0x22e0f680430d26) (w 0xbd409a804510b9 0x57c045800701d6 0x5740f881ed075e 0x52c01481fd056e)) (q (w 0x1161ab838700fa 0x7b442a83e7051d 0xb54003834503e2 0xf0c14e82a50572) (w 0x1140f681f110aa 0xf0c31c88dc80fb 0xa640228855047a 0x7c40f6807d067e))) (q (q (w 0x22e19182e080fb 0xe9a049c2a50f31 0x1eac0e9828f095a 0x3ae02281f103da) (w 0x7ac002801b0dc9 0xd743d582af011a 0x106c35f83d1026a 0x3ac02281f103da)) (q (w 0x143d5828e800b 0x1b840178297000b 0x7c40f6808b0126 0xf42017c347008a) (w 0xcfc37083af05fe 0xd1c017829b0726 0xbe02281f103da 0x11340c881b90d25)))) (q (q (q (w 0xe9c00188490036 0xa6402283d1055e 0x1f401784210c72 0x7c40f68393067e) (w 0x1200dc1ed0602 0x11414e82ef05d6 0x612002c01b005e 0x1d9c1e08043000e)) (q (w 0xd740ac81ad137a 0x7b43a882b90a72 0xbc0ca804503e2 0xd5a00dc01b00fa) (w 0x1600d8005075e 0x92200dc2670fc5 0x235c154402f8282 0x202c116829c808b))) (q (q (w 0x1f7c21184b30812 0x85c10e407d8332 0x22e36081450f82 0x12d41ec840f0fe5) (w 0x16b2046c15f0706 0x424294409381fa 0x5dc2e0807481d7 0x190402580ad04de)) (q (w 0x5640758031025e 0x4c43268379077a 0xebc295844901fa 0x12c411845a815b) (w 0x1aa07cc02d0c82 0x2040418015008e 0x1fcc013840f0592 0x12cc1ec826d074a)))))) (q (q (q (q (q (w 0x57c1d7802d01f2 0x57c29180eb015a 0x24c4fc809301fa 0x173c209852e802b) (w 0x3ac29588a10cb6 0x24c4fc83af0062 0xa2c135406b802a 0xacc07783c510ae)) (q (w 0x9c20782c90106 0x3ac1d287f31142 0xebc0af83d90c9a 0x9b409880fd005a) (w 0x5403589f90966 0xfcc03240158126 0xf40dc88a7022e 0xb404640278136))) (q (q (w 0x3540698085004e 0x9cc25a816302c2 0x5407e812f137e 0x1741938080804f) (w 0xec41f681c90046 0xdf41c1809b01fa 0x1ada00ac015004e 0x9e04d812f10f2)) (q (w 0xec4013830707f9 0x9e04d81cb0136 0x9e01383831339 0xc41d7806d00e9) (w 0xfda035c3db00cb 0x1b6203814512a2 0x1b429284a100c9 0xfc2032c06b075e)))) (q (q (q (w 0x692035c065000a 0x194002806b0cce 0xc5a032c02d075e 0xdac1b1406b89ae) (w 0x20e00a89a280db 0x148c20581cb0d6d 0x15bc03a812f088e 0x214a03ac4a10062)) (q (w 0x10f41368389057a 0x1d4203823d0962 0x1b4478812f0106 0x5600a802700ca) (w 0x574258826d009d 0x7e405d819f0446 0x1941d88013004e 0x56435b4027802a))) (q (q (w 0x4bc013821d02ba 0x13200ac99d002a 0xc420940278062 0x13e16d829c809b) (w 0x2022036c1c508b1 0x135c01f81db0612 0xc4227407582ea 0x21648687d28107)) (q (w 0x1fca046c0310741 0xc8a03dc07b0702 0x1ec1eb83d30746 0x24e01881cc80f7) (w 0x136203dc11500f5 0xc427140ad84ca 0x34e01886628177 0x185a077c0310e11))))) (q (q (q (q (w 0xc414240f98062 0x38e01880e28247 0x60a093c03105bd 0xc4144412f8062) (w 0x10e02980428063 0x5e2029c43f0061 0x25ec4af41398266 0x54610c83e0828b)) (q (w 0x2ba070c3cd01c1 0xe407f415987ba 0xe607e89d9047e 0xe3c14380971015) (w 0x5760a585ea812f 0x5860a5805d1021 0x204411a80eb0175 0x112438785230a9e))) (q (q (w 0x14a4295853504b6 0xebc001802909c2 0x4920b1c14f123a 0x148c387858f0162) (w 0x154422a8449000a 0x171c0578163075e 0x199c43d412582c6 0x4942c9802902c7)) (q (w 0x23e42944175875e 0x72c399835901d6 0x6ec0dc8811037a 0xa40ba85230292) (w 0x2ba0bac91d0006 0x244c05741798bda 0xebc092859302ea 0xa40b18522824b)))) (q (q (q (w 0x58e2c6870f075e 0x58c00b80191115 0x17b443d4163824a 0x3d20bac3af0052) (w 0xb6437483bd040a 0x27042f1869d0792 0x58c0ba40f5824a 0x58c24c842c82c7)) (q (w 0x3d409a4175824a 0x541ed814f02ea 0xa40b1849902be 0x4bc29540f5824a) (w 0xfe2092c433075e 0x53c00c82c5042a 0x8940f488ac8033 0x49429183910032))) (q (q (w 0x660a780f5075e 0x6407a814f0771 0xf840ac80428033 0xee43338158824b) (w 0xebc00c80f5002e 0x5c1d580f4802f 0x641d7866702b2 0x159c09280f4802f)) (q (w 0x2042092c019075e 0x9f4086405980b2 0x524092888d0b16 0x3d400c80170a46) (w 0x25fa001c003075e 0xecc07e89f90ffe 0x8bc0b440178186 0x1494335816d0a6a)))))))) (q (q (q (q (q (q (q (w 0x14bc014832d03be 0x27e40a9897f0a56 0x111c22480c3099e 0x5e1d980170a46) (w 0xecc4bf80fd1175 0x661d988f30fd2 0x352061c39b05ed 0x49c29a40d58ede)) (q (w 0x174061852a81eb 0x10441b780d3005e 0x35429a81410806 0x95c01183330152) (w 0x3f407288f30396 0x35407a40c38766 0x95c01183330152 0x111407e80e50396))) (q (q (w 0xecc479805d0a56 0xb42061c0c30a5e 0xcb429584450926 0x14d431780810a4e) (w 0x95c19980a901aa 0x3941d988f30046 0xbc29781cb01fa 0x6fc14e40818186)) (q (w 0x8c1998081119e 0x72c47980e504ae 0xc2011c3b301fa 0x20fc2914031888a) (w 0x112401f85228103 0x952054c52b0be2 0x30e26b818f032e 0x149a05dc25b0175)))) (q (q (q (w 0x186429140d5823e 0x3d613680c081cb 0x14ba086c05d0a45 0x148a018c52b0062) (w 0xcdc0db411f83a2 0x1b1a092c1cf08c2 0xebc10a85670ec2 0x5060e28522824f)) (q (w 0xa520a4c1710a45 0x4b4202826d009e 0x8cc11884b50966 0x24c292404f9242) (w 0x53e17c8522825b 0x49a0a9c5f70969 0x54c046412788a6 0xdac09583af0132))) (q (q (w 0x2f605e80ae82c7 0x634014804f0a51 0xfc4032838f026a 0xdcc1b5812d0a4e) (w 0x4ac0b1809906da 0x4d42d98864809f 0xc1c789cf02be 0x3a20b4c0650052)) (q (w 0x5a4032802d0442 0x13c0b4812c81d3 0x58c095836b0132 0x14138404f8a06) (w 0xe3c09a40998b02 0x199c2b38523007e 0xdd404c80650442 0xebc016836b09ae))))) (q (q (q (q (w 0x142c002850c807f 0xfc28384450882 0xfe0b1812b075e 0x3ac04cc1d70269) (w 0x58c0328029071e 0xf6400782990b52 0xb401f804f01fa 0xfc096812b06d6)) (q (w 0x142c00286f880cb 0xe640b1835f093a 0xfc02780fd07b2 0x194283836b005a) (w 0xfc057812b075e 0x1c2027c7c3007f 0x196013802913f2 0xfc038c36911dd))) (q (q (w 0x464291412b8a5a 0x11413482a88233 0x4ac00b8064808b 0x196223840c802f) (w 0x149a00bc0170a59 0x8d416e41238246 0x14d429280290a52 0x58e1e380ae8257)) (q (w 0x142c98169875e 0x9ec095c0170256 0xf1c0494175807e 0x5c0958175075e) (w 0x136026852e8257 0x60e1d781758a56 0xebc29a85f101a5 0x2ba069c0170256)))) (q (q (q (w 0x124c0b4412b8be2 0x140c00b80d30a6a 0x34e2d280e6802f 0x25a0b4c2150769) (w 0x9b4313409789ae 0xefc0558714830b 0x2ae26b81350332 0x2442093c3af024d)) (q (w 0x1f0c058806707fe 0x4d2033c017007e 0x148c15a88ad0c92 0x19c04685f10892) (w 0x14b2033c0170a56 0xfc038c3af00e2 0x564033c0670163 0xfc03880670bda))) (q (q (w 0x5c04b812c807f 0x19c216813480cf 0x5c01f80150762 0x2c40ba803f078e) (w 0x54055812c807f 0x4e433d4067802e 0x1241ec837f06f2 0xef435987f280e3)) (q (w 0x3ac016806700e2 0xfc07e89f901fe 0x19e00b808d002a 0x26c4149835106a9) (w 0xfa024c04903ae 0x17dc407407193f2 0x2ae09383af02a6 0x112429181d10cd5)))))) (q (q (q (q (q (w 0xb41d780eb0a56 0xfc00b806700e2 0x19c0c1807080cf 0x1c6014812c80cf) (w 0xeda058c0050171 0x4044bf81ff11ee 0xfe01f80fd00ce 0xa429280b3009d)) (q (w 0x2c4057404f80ce 0xa429284a10946 0x13c1d7802d00ce 0xebc0ba8017007e) (w 0x1ee409a4017807e 0x5e00b8502807f 0xc2431a404f89ca 0x36c00d40678c16))) (q (q (w 0x14d41b787e48037 0x13c058c52d0a52 0xffc1dd40b38762 0x2cc05cc2150e7e) (w 0xc0c03b40b18162 0xcb416689551006 0x5c04d805d03a2 0x2c41d888f300ef)) (q (w 0x62a027c3b1009e 0x6dc03f81a1008e 0x744196895500ba 0x14a40a1804f0be2) (w 0x2c407e89d911e6 0x13e00b809b011a 0x256c259840911d1 0x5c3ba876f026a)))) (q (q (q (w 0x2c627384f480ff 0xec43b4807f1315 0x26c027827d1172 0x2ce29684d7002e) (w 0x20e406dc04f02b1 0x2ce059804f01ff 0x15fa080c2fd0119 0xa9a093c57b087e)) (q (w 0x1c0c5412d838a 0x200c19689c305e2 0x1fc03b4007802e 0x17416184d70ed2) (w 0x14ac03fc0170136 0x36c00c852f088a 0x3fc059804f04fa 0x1fc46940ff809e))) (q (q (w 0x3fc47980db05fa 0x13e027827d0166 0x265a028c0510401 0x133c38f83af0006) (w 0x148c055816d0682 0xebc2f6852b0892 0x48a001c08d009e 0xc2928051129e)) (q (w 0x17c429485ed002e 0x112429180ab0a6a 0x23402783af0a56 0x22c401980788007) (w 0x178c0dd82f9047e 0x52c41f818106b6 0xce07e801706b2 0xb140dd800b0195))))) (q (q (q (q (w 0x1fdc05385b3029a 0x8a429385910206 0xc07e80330a4a 0x14d4291830f026a) (w 0x17c429580ab0892 0x2342f685290152 0x5c26b804f075e 0x86c06381348007)) (q (w 0x5c07e861d055a 0x1692005c0fd0ffe 0x4d2019c0170242 0x73c014813b0056) (w 0x26a015c0170136 0xfa005c0170016 0x5c090802d0216 0x1a04288403f8006))) (q (q (w 0xc29681890a4e 0x26a027c0170136 0x13c11b8017018a 0x11f406e404f8006) (w 0x1492028c04f002e 0x14400180290c96 0x149c176803e80a3 0xc027812100a2)) (q (w 0xfe2138003802e 0x1f6a027c0030381 0x4d40cd83ff060e 0x1e6058855280a3) (w 0x5cc1ef81f90011 0x5c03a81c507c2 0xc2c2ef40758006 0xfc028402f805e)))) (q (q (q (w 0xfe04d8003002a 0xf84036818507c5 0x71409d837709a2 0x14600180170136) (w 0x5c04d8077000d 0x5c01f83b0800f 0xc9c0e88150807f 0xe3c0cc837d00d6)) (q (w 0x1ae0018017012e 0x1a036c98b0a59 0x3f408e88f3022e 0xc1d8801700da) (w 0xe3a03bc03f000f 0x1d203fc00310e2 0x14b403f81350026 0x5c04d83b10a52))) (q (q (w 0x4d40288003002a 0x14a41d8807700fe 0xc00380150a5a 0x4d4161810e80a3) (w 0x23cc08b807700d6 0x14b4003801500a2 0xc1d880170136 0x14d40318510800f)) (q (w 0x5c04d852d0312 0x542005c0070016 0xac03e83e5063e 0x540e784390bae) (w 0xec400380290016 0x1e00b809b0006 0x2e001814b0771 0x146408e898511dd))))))) (q (q (q (q (w 0xdbc113402b8006 0x75423e8395073a 0xc4416582d700d2 0x5341fb845107f6) (w 0x35c1558061113e 0x7c402289910516 0x5ec067801b04ce 0x1c005859509ae)) (q (w 0xc1d8802f0056 0x672005c0170136 0xbc0058135038a 0x26c00383b109ae) (w 0x2e01f802b002e 0x4406f893900b5 0xb1c39881d5012a 0x4cc0bd80cf07c2))) (q (q (w 0x4600184d70262 0x10c1d6806707c1 0x6e0b8800309ae 0x30c0cb85fd01bd) (w 0x5c400d805b02aa 0xfe00884d7026a 0xd22021c003043d 0xfc1d8404583f6)) (q (w 0xfe00380170136 0x2c001802b002a 0x33c13389ec8057 0x14600184d702f6) (w 0x14409a801b0259 0x26c003800b0056 0x83a00dc3b1002e 0xf843d280610b66)))) (q (w 0x16c17d800880c3 0x2c1d8801b0086 0x11400b809b000e 0x54021805b00c2) (w 0xc26b83b10036 0x1c005802b00a2 0x2e29680170136 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16846266539),(1,1826931),(2,129208120254578),(3,15034212538),(5,15034212544),(6,94012271190066),(7,15101305032),(8,69521462808045991356653724),(9,136903090692231),(10,136904164319346),(11,1826968),(12,9664471073),(14,1008920128266493985),(15,74962034941798676816322728),(16,8634008573885799587975),(17,8670834501990554017825),(19,16644489326),(20,1581239),(22,15101321425),(23,1040454123362050217),(24,15436726387),(25,123710024982703),(26,129204361732262),(27,9224430507023431073874),(28,932350687727288353),(29,8191286714466965872779),(30,96768768655499),(31,1035951074564178076),(36,75264155445983426940903538),(38,1884239),(39,127008559784111),(41,7718396007),(42,102816082436129),(43,8671005664617467879563),(44,96218408689799),(45,8486434621845811880075),(50,106113610408039),(54,16644833312),(56,1581166),(57,105561035759663),(60,1117015865372917792),(61,1013431975841865881),(64,127005875159086),(65,126456051949678),(66,837770147146129523),(68,113812004331655),(69,1121523313090568306),(70,942190),(71,100065759617112),(72,1116998272918454304),(73,901175),(76,1121512867528769681),(77,123160269013145),(80,66497856869814173953056908),(81,14899699826),(82,136349643186265),(86,128657760141427),(87,966766),(92,136904903024755),(93,544971292999614496),(94,105560498716704),(95,75564763627949240576204915),(96,1099004767009914994),(100,73752481730196617297141913),(102,1035951069798907993),(105,106113610408043),(106,12483149879),(108,1121523314567012497),(112,1116959235759734840),(113,7919722543),(114,8633913987295756763182),(115,11677851755),(116,75263934310265312133439602),(117,105563317993505),(118,136904701616328),(119,544988885588344857),(120,56826191963904516446953612),(121,1121520016837492851),(122,9187514493733734596722),(123,1121525514731380941),(124,66524144779289),(128,1053968771675218016),(130,75263934238194521875161121),(131,8486502173637977514081),(132,83572547919905),(134,113809185431598),(136,5792966772361025167496),(140,1058448727105191982),(142,105563586183201),(143,11879456814),(146,75264266387692934825255087),(147,1117021365884354671),(148,136903090577553),(149,15705161846),(150,1035930730847658157),(151,7919493167),(159,932341891634372743),(160,11879686190),(162,1121520017172856989),(163,3959832605),(164,102815948431406),(167,127005875388462),(170,8486322025807343861928),(174,1121523313090666671),(175,1013432524591038578),(176,1040445325658415249),(177,13825392754),(178,113809051148334),(180,1121524965579538547),(182,16643956851),(183,15503081578),(185,932341891634405515),(186,1884366),(187,136901748514982),(188,15436726390),(195,15905751100),(201,123708951101600),(205,136904701509805),(210,136903157686318),(211,355820107844632593),(212,15436529774),(224,127005875363954),(225,98967926202513),(236,70729798219254223424815249),(238,1040432130579177617),(243,1013431975842234510),(249,136355885252723),(250,71031291808897980798419078),(251,134704402956403),(252,100617327632498),(256,136352328237113),(257,842271545871089778),(260,1013431975439237273),(261,136355885293748),(265,128102769434758),(266,15705333875),(278,117112149532786),(282,136349642924089),(284,32989308665898),(285,10201342041),(287,105563586428961),(288,7919689775),(289,1121525515335508175),(293,1013431975909130400),(296,91269197053998),(305,129757876076745),(310,136905641074802),(314,75264155103672465690681376),(315,71032915230467257751773318),(316,136904768397426),(317,63227824627737),(318,15436898419),(319,136904701477017),(320,66526963695648),(321,1499200),(326,1121524962358108274),(328,999920627204333703),(336,1121523315909501042),(337,1040455772629491881),(349,8486398574354947539078),(351,616562149795892952655014887568),(352,66528238559257),(353,1058442131310518414),(360,7919747131),(361,9224430507025914781835),(370,7718420535),(372,8302030243050049241230),(377,8597218666330316988586),(382,1053968771675185248),(390,4766935777286482469108210667536559),(394,67103057766491772606079118),(398,8634076139426088837262),(400,9187437903399454187670),(402,8671005664617468125323),(403,116562259992721),(407,1121524965579292843),(408,8191178623677325320289),(410,15101231313),(412,127007083323537),(420,9224489053819258683506),(427,15772401778),(432,544998780857442359),(436,1835101),(445,123709957578905),(450,136904701452441),(454,126458401448087),(459,621516630368206037593225756806),(468,842269349196734606),(474,136904701657294),(483,13825359983),(485,1116992767508578336),(487,127558181658824),(493,1884279),(494,15436013683),(500,136354877857907),(501,4746653366775582932558693098528865),(504,1884270),(506,837770147750289523),(512,136351656632435),(518,12953321518),(522,8634112178119316668592),(523,85772310077578),(527,15435882543),(531,136904701288562),(533,136904768389235),(534,1121523315909173362),(540,136904701386927),(554,1053955574985515066),(555,88515048595504),(558,128658297176182),(567,12953460782),(578,12953444413),(594,4464648044775266025504),(597,36574359997414816983998489),(608,70729023460508926341406892),(624,2031726),(628,8486502186836680622214),(633,67103057766501668680491147),(634,6510280736),(652,15033663581),(655,9187523502574337007676),(669,4787230567801684267853193982386351),(688,1053955575388168256),(691,128658297176175),(704,1117021364273741935),(706,8634076139426289926282),(713,16644882551),(714,16644489335),(715,136354878374007),(719,8191291231256705728600),(721,1044962122311065775),(723,123709555335328),(726,12953395360),(728,842273747646120104),(729,102814874558598),(732,123708951314630),(736,1491063),(737,100617059377291),(740,2031735),(741,1013429225385042039),(744,842269349062525062),(745,1058448728581857446),(747,12953551023),(748,16779059407),(753,103916131229862),(755,106115422871725),(756,1040432130981970062),(758,15436726383),(760,15705161839),(761,927847083804196911),(762,10201784459),(771,102816619372691),(774,127556302250144),(780,8633913992245169733770),(783,106115355713692),(787,14228791503),(788,1126029114626760843),(790,1126029114626662539),(793,9187491980133442781341),(796,123709823844559),(800,136904298930380),(801,128658296397871),(802,576949579732901759349121204358),(804,1121525515335106733),(810,1013431975439237276),(816,100617461899411),(819,126457662529583),(821,136904701509808),(822,837753100084912186),(823,123709622419609),(824,128658431516880),(833,12953321617),(834,53332219789341),(836,127008761110697),(844,106115422724249),(853,8486502187386772472008),(856,1040455771018895529),(867,1044962122311254216),(868,1040455772629491847),(870,8671005664617535496397),(876,136905573965977),(889,9150639029330539798728),(899,1053964372488560782),(902,8634076139426088599690),(907,1121524965579661520),(918,66528171532317),(920,1058448728716075162),(923,128656685785135),(925,1040455772025577647),(927,16711999704),(928,12953550894),(929,1121523315909451949),(931,6899906540717217235110),(932,16711491699),(936,127008761258150),(943,15772401851),(944,128658364440777),(949,1121512869407883437),(950,9187532518028922503342),(951,136903761952921),(952,16711876809),(961,16712106215),(963,10200997911),(969,66528171483165),(971,8486502192334641946826),(980,66528171753532),(984,128658431410379),(985,8670969628123868012742),(998,7718273098),(1000,136904030486741),(1007,136904768463029),(1010,53332220059680),(1015,66526963302425),(1018,8302034751047790559389),(1019,1126002723327918234),(1040,106115557032093),(1046,106115557187752),(1050,15772074103),(1052,15705358447),(1055,127005875363990),(1061,136904701657254),(1063,128108541304966),(1076,64878971609138),(1081,932345739992227975),(1083,128658431148204),(1085,12885868654),(1094,8670987641421523443850),(1095,74962034928283478948176070),(1101,8560131520100318937254),(1106,1130531065322496166),(1108,127005875372207),(1110,12081045679),(1114,824254950418817166),(1115,100617059385513),(1121,12081045649),(1124,1013431976714764500),(1125,97311141617696),(1128,15772475506),(1143,53332488683552),(1145,123158188392481),(1149,136905037045961),(1150,63777848959036),(1154,1121523863517569184),(1156,8634013077484957196454),(1157,113811198722191),(1164,8523413690482456576143),(1168,35738087784480),(1176,10201341984),(1188,74961702850853658038632600),(1190,53332488618016),(1191,544971292999606304),(1197,136904768585881),(1198,797190464721084448),(1199,1121520017173348512),(1200,1013431976714248337),(1203,9187491980683266064544),(1204,15435948079),(1207,127558450012336),(1209,1121525515402666209),(1210,7674624745370176069774),(1219,103916399558813),(1228,1062963865631285280),(1231,15704383535),(1232,13825335343),(1236,8120967200),(1242,9187518933551955796000),(1256,128658364178601),(1259,1013431975439179921),(1260,123158188490785),(1264,62870636662092568835793031),(1268,1040445325121503367),(1272,1013430876330262673),(1273,127005338452137),(1276,123158188458017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521792 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5c04d82610bad 0x4d200dc00b000e 0x26c2f3801b005e 0x1c00583b1002e) (w 0xae34c80168037 0x56c060820b01a1 0x174c20b8095010e 0x80c1a483e10e62)) (q (w 0x540e3813f0012 0x6c02d803f0022 0xa400184d70762 0x26c003800b0056) (w 0x96c1e54007802e 0x253c2c0400b8a52 0x149401384550ac2 0x1c00283af009e))) (q (q (w 0x1cdc27040118006 0x140088523075e 0xa72008c003000e 0xf641d183a5070a) (w 0x45401680110706 0x1c00b800302be 0x441ed81628023 0x4600383af0006)) (q (w 0x199a00ac0290b81 0xcc2918737000a 0x2bc00383af0006 0x3a2008c011002a) (w 0xc00b85950b96 0x2f200ac011000e 0xc1e38011046e 0x2ba008c007075e)))) (q (q (q (w 0xf1c0088029002a 0x4600383af0006 0xebc00183c709c1 0x1438b4015800e) (w 0x541c183d90006 0x3f4003802d002e 0xebc1e383f10022 0xd5c001c0070006)) (q (w 0x1e0e888a8800b 0x11fc12d81871331 0x25d40ec40118652 0x56196805d03a2) (w 0x11c2fa85e301e1 0x17a441f81c30082 0x1740a581b90c32 0x6e00184d8802f))) (q (q (w 0x22013c73b0a45 0x148a015c14b010a 0x27c4075402d8382 0xbe00180fd00f6) (w 0xce291800307d5 0x148a01fc00306f5 0x21cc29140218042 0xc37981e68083)) (q (w 0x10e00183290e0e 0x4d2022c2790269 0x1b62023c2c3116a 0xc056404f84da) (w 0x854092876c80a3 0x10e429140618052 0x19e224840c80c7 0xc196805d0629))))) (q (q (q (q (w 0x1a624287a880bb 0xc32035c12f0aa1 0x1d600183290052 0x8ea032c0650a5d) (w 0xffc07b88ef12b6 0xc03289a90a6a 0x14b425080af06d2 0x194069853080cb)) (q (w 0xa429284a1015e 0xa42f681a880cb 0x1a4291407780ca 0x14ac1b485350892) (w 0x4d2034c06505ca 0x16b41ff860d120a 0x352034c07700d2 0x1960348065078e))) (q (q (w 0x1a60148835015d 0x19601480650a49 0x14d40b680a50955 0x1de2818029106a) (w 0x1dc2eb87491041 0x111c29180650226 0x144203bc0690a5e 0x340aa407b8f26)) (q (w 0x1dc288825d0c3e 0x148c0e7852703ca 0xa4034852f088e 0x24c2006c00306ae) (w 0x1442034c0650226 0x23440f28069028e 0x2ba006c527001a 0x128400680699072)))) (q (q (q (w 0x1f600183d080ef 0xc4a03fc00307a9 0xc27940858006 0x25600180a2810f) (w 0x167a04bc0030d55 0xc366409b8006 0x29600187968147 0x1fd2054c0030f65)) (q (w 0xc3af40ab8006 0x2c600188c8815b 0x1c1a059c0030ca9 0xc2c240bd8006) (w 0x30e00186448183 0x822062c00309d1 0xc4b040c78006 0x33e00189488197))) (q (q (w 0x41a069c0030a75 0xc44740d58006 0x36e001832481af 0x275a02bc00300ad) (w 0xc38640dd8006 0xee001803a81bf 0xa42074c00301ed 0xc4af40f18006)) (q (w 0x7e001801e81ef 0x92a07fc0030639 0xc4b341038006 0x42e00181e6820f) (w 0xcc2087c0030289 0x1a1428840038006 0x44c3f78502822b 0x19429a836f022a)))))) (q (q (q (q (q (w 0x14c404980e70872 0x36296800d00ee 0x3a032c4a100d1 0x1de08780f70166) (w 0xb4422380750a45 0x1d629785270942 0x41a059c4a102f2 0x192073c32901d2)) (q (w 0x4f429140b38166 0x4560bf85228227 0x148a08bc1b50a45 0x72c29141238372) (w 0x4be0d181e0824b 0x148a098c17d0a45 0x6cc29141338296 0x4ee0d885228273))) (q (q (w 0x148a02fc05f0a45 0x6b4291413d835e 0x21e0438522827f 0x148a05fc0bf0a45) (w 0x22b429141439136 0x51e4468522828b 0x148a01ec03d0a45 0x30c291414b9216)) (q (w 0x5362d185228187 0x148a0a8c3a90a45 0x22dc29140d381a6 0x36e06d852282a7) (w 0x148a0aac5c30a45 0x2424291415983ea 0x57e19c852282b7 0x148a0b1c2f30a45)))) (q (q (q (w 0xb4c291417193c2 0x5f64f9852282f7 0x148a0bfc9e90a45 0x1304291403b8076) (w 0x60e3a385228303 0x148a02ac0550a45 0xa8c291418584ee 0x16e02d8522830f)) (q (w 0x148a01ac0350a45 0x174429140038006 0x62e36485228313 0x148a096c12d0a45) (w 0x5cc29140d981b2 0xe601c852282e7 0x148a0b0c1610a45 0x164291415d82ba))) (q (q (w 0x8e011852280b3 0x148a02ec05d0a45 0xfd42914047808e 0xae0158522831b) (w 0x148a003c0070a45 0x5c2914015802a 0x3f43418018802f 0xa4292852d001a)) (q (w 0xffc2168044801b 0x3c06385028033 0x34194807f0582 0x114033852a808b) (w 0x46c03d404580e2 0x149c006816d008a 0x3e428140458a6a 0x64c0ad8121026e))))) (q (q (q (q (w 0x17c4221832908de 0x19e038800d0a62 0x1144688075078d 0x1c4006853500ce) (w 0x18c12189a0808b 0x6403085f080c7 0x114059806313a2 0xa42928071001a)) (q (w 0x6612d8360801b 0x55a022c2011241 0x43408f825102e2 0xcb405784470046) (w 0x140c00580fd11e6 0x14bc29a852d01de 0x34294852704b6 0x2e250821102f2))) (q (q (w 0x149a011c00d10f5 0x1860068529129e 0x64c01f811f0211 0x14a405785ed0072) (w 0x2c250806101fa 0x12842978241001a 0x186174807e8017 0x14d2031c00d0a51)) (q (w 0x18cc017400b8016 0x34c22c402f81fa 0x19e21a831f059e 0x1c60b3895d02c5) (w 0x1d61b5876f011d 0x8e403a80710a3d 0x14a412d852d06d2 0x2c108800d00ce)))) (q (q (q (w 0x24c4b4852703ca 0x1414336827a80e3 0x1c400240758aa6 0x23cc08f805c80e3) (w 0x14bc223808c80bb 0x1c4006821100ba 0x1f4414e4071800a 0x19c32086390ee2)) (q (w 0x2ba005c00b00e2 0x2c250807192d2 0x1ee07e80e68017 0x2e00584a102f1) (w 0x14a429380190a69 0x8440224019801a 0x33a047c529008b 0x3f4084833b02be))) (q (q (w 0x31e1cc809a8167 0x66005801911a1 0x64074827f00e9 0xda413a40758016) (w 0x3429480cf8a5a 0x1d4069c00b0032 0x34e069852680eb 0x23cc4fc80d904fd)) (q (w 0x64005800d01a6 0x3662f980ae81a7 0x2bc22489b50ac9 0x3403a80d900d6) (w 0x34c24d80190016 0x3a413f89f880d7 0x1d44d082e480eb 0x2c00680d300d6))))))) (q (q (q (q (q (q (w 0xbc01c406b8032 0xffc4b9806a80eb 0x2e002800b0032 0x342ae89a90ac5) (w 0x19600580648033 0x40a035c1410ed5 0x8fa069c33b023e 0x39e05980d9807e)) (q (w 0x23cc4ec80150be1 0x11200ac99f01fa 0x5400c8079001a 0x34049800b0422) (w 0x149c006808e802b 0x17c401f80388033 0x3403285290166 0x640058093002a))) (q (q (w 0x56049800b133e 0x5403180cf0a4d 0x3402e401980ca 0x110429580190422) (w 0x267c049800b0a62 0xd9a00cc0930016 0xdac04984cf0f0e 0xa7c38b807d0706)) (q (w 0xca41ff87b10b72 0x2c00a80650032 0x1c5c22b807e8073 0xa8443b8335037a) (w 0x158422a8169085a 0x541ff80190072 0x3400580650126 0x14d4019852c8017)))) (q (q (q (w 0x61200ac00b0a4a 0x6611a8081016e 0x11a019c1730301 0x27e4004810d0cc2) (w 0xe606d801d11e6 0x11600e818513f1 0x3f4479801713b1 0x340058525008a)) (q (w 0x37c06082b0802f 0x1760058524808f 0x17406a88cb0081 0x3429385290a6a) (w 0x104008852c8083 0x3429a85290a4e 0x12d41a9829c8083 0x107406188fb0962))) (q (q (w 0x19c00980c5084a 0x27c06840658036 0x2d421581f70426 0x1e63b784b30cc2) (w 0x1e428183710fc9 0x4c00685290296 0x104032810d00ce 0xa7203cc52d00ba)) (q (w 0x1dc431c80ab057e 0x1e41948641020e 0x1040338065021a 0x106028805d001a) (w 0x1042c9800500d1 0x4d40a0803280a3 0x8b407a403382aa 0x1ac0d2813480cb))))) (q (q (q (q (w 0xa340fc80650c4e 0x11c0a58065800a 0x4c002828d0066 0x10602e804100a2) (w 0x14d429380190175 0x6602e80410506 0x17400c80210055 0x114404340218082)) (q (w 0x1d44010802b807a 0x4cc00c8215029a 0x192200cc05d0082 0x212c09a82150282) (w 0x640ae818d0043 0xb402e80410266 0x14b200cc05d0082 0x42200ec01d01aa))) (q (q (w 0x34c2d380a30cde 0x14d4294801d0652 0xe04007401d81fa 0x34c2d3807f0212) (w 0x7400a85290652 0x2c00c852501fa 0x39c0224015801a 0x1fa00ec28302c2)) (q (w 0xc1400b802d801e 0x5343a8802b01ca 0x4cc00e8215004e 0x149407e800d002a) (w 0xe200ec00b0032 0x14c298402780f6 0x7400680270a5e 0x9e00580190a4a)))) (q (q (q (w 0x9c099815d0041 0x2c292801d031a 0xca43b0802c803b 0x7400280fd002e) (w 0x2200ac019002a 0xcc03a801700ca 0x540098005051a 0x3400c8525003a)) (q (w 0x164c03840158016 0x444684017802a 0x5c29a85270a52 0x1382008c06d001a) (w 0x5400885310886 0xdbc1cd809a8023 0x14d4479852d065a 0x3400b88d10022))) (q (q (w 0x1fc1b580c68033 0x234400c83290b4e 0x4600880fd002e 0x5400880e30a61) (w 0x2a414e40118b92 0xc8401282bb064e 0x2405a8111013a 0x276407e801300ae)) (q (w 0x41200bc9f911e6 0x107c2974019805e 0x14a429689b5002a 0x76008800d0a4e) (w 0x52010c06f025d 0x3da012c3dd00e2 0x854358810b0042 0x90c33587b10ce2)))))) (q (q (q (q (q (w 0x3401283ff0e86 0xca4008801500ba 0x190c1f84021803a 0x160108015000a) (w 0x1d0c213808b0269 0x4402e8021000a 0xa3404c4005803a 0x5c2988053009e)) (q (w 0x23cc09489f90a5e 0x12c3ef80fa802b 0xf3c13f8135041a 0x66c1c2873f0f06) (w 0xcb4094801507fe 0x344fc89d911e6 0x1407e801100ba 0x5400c8062802b))) (q (q (w 0x16008800d000a 0x3e06e800f0195 0x5e2001c00300b1 0x1492008c0050b26) (w 0x123c039800b000e 0x44002852b0a6a 0xda42524011801a 0x149c29a80af04b6)) (q (w 0x1400683c70a52 0x14d2008c03f0022 0x5611a85270176 0x46008800d0a52) (w 0xfc296831b0501 0x13e4002852b0a6a 0x3429480150022 0xe00180d48023)))) (q (q (q (w 0xe001800f0a59 0x1724057872d078d 0x14442948535000a 0x23ca007c00d0022) (w 0x14d4001801181b2 0x3c005800d0a4a 0x27e406980ea8007 0x4200ac0fd001a)) (q (w 0x149400a8003000e 0xe007800b001a 0x1429584490045 0x5d2001c0030b92) (w 0xd409a4007800a 0x574099818d042a 0xffc0058525029a 0x3c224808c801f))) (q (q (w 0x142958003000e 0x5141978116801f 0x4621388d10266 0x230c335833b019d) (w 0x440b581a709f2 0x14ac007816f084e 0x1c29285270a52 0xc002800b001a)) (q (w 0x3e0028030800f 0x1f7c053804b01f5 0x1cfc21580ed0ede 0x344fc89d9070a) (w 0x3c1ff800701fa 0xed410a89730006 0x3c00183ff000a 0x3403b88f2801f))))) (q (q (q (q (w 0x77409a401181fa 0x27e402684270092 0x3c08e810f0a56 0x1c07e85250022) (w 0x14005800d0006 0xa002c1ef0007 0x4540014007897a 0x3612380028017)) (q (w 0xa007c24d0005 0x93c001401184a6 0x5e1228002802b 0xa00cc1490005) (w 0x181c001401d8262 0x8e04a80028043 0xa012c0ad0005 0x50c0014027817e))) (q (q (w 0xb60a380028057 0xa017c8a50005 0x20b400140338b62 0xe60a88002806b) (w 0xa01ec5b30005 0x564001403f930e 0x1160bb80028083 0xa024c1830005)) (q (w 0x16c001404b80aa 0x13e0448002809b 0xa028c7f70005 0x4b400140538312) (w 0xe08c800280ab 0xbf202bc1130089 0xb202cc12701aa 0xb202dc0070c52)))) (q (q (q (w 0x1c13e805b004e 0x1540b18876804f 0x1762cb80ae80ab 0x20a031c0350e81) (w 0x19601280231072 0xf428c8341006d 0x194027817b0082 0xde13e800b000e)) (q (w 0xb402d862d0005 0x8c003827d006e 0x13c02c80ae8007 0x11741f480650006) (w 0xe011800307d2 0xec00a80c30fbd 0x4d40238033003a 0x4c02b810d0072))) (q (q (w 0x14c2014c02911e6 0x84004402d804a 0x33418c8771010e 0xe6c27a894d06d6) (w 0x4c01680af087e 0x19400180250052 0xc4012810107ba 0x58c4b740038046)) (q (w 0x2c0138051028a 0x213c0154007800e 0x35c0b28139027a 0xc00383290086) (w 0x1c2cb845d0032 0x29431c40098006 0xca400f86710f62 0x154092845d0027)))))))) (q (q (q (q (q (w 0x165c00180070012 0x3c00d40078046 0x4a003c0070013 0xc0128055024a) (w 0x3640754007800e 0x172007c0fd01a6 0x1e01280070ace 0xe5c04b80f105ad)) (q (w 0x4e19487710c72 0x1c02685d901e6 0x20a003c0250006 0x8c00380270ace) (w 0x213c09e845a800f 0x1c027801d008e 0x86001832901ae 0x18e409d838d0449))) (q (q (w 0x50401986710086 0x840a9801f08b6 0xc194800701ae 0x105409d8044803f) (w 0x13c023801306fe 0x4e00380030036 0x4c02f80bd010d 0x1c0018329003e)) (q (w 0x18a001c175004a 0x1e005800313a2 0x1c00882590121 0x48c1f780fe8023) (w 0x4e448c40138016 0x2c43b84590026 0x14643e640138032 0x2c4064838a803f)))) (q (q (q (w 0x7cc050801f00c2 0xb5c173829b05c6 0xbc22880850596 0x98c009813d027e) (w 0x740088001002e 0x14c00c8187026a 0xc00582150316 0x4d40c58053000a)) (q (w 0x85400c8003030e 0x8ac07040058016 0xfec29a85250a52 0x6c00082630d8e) (w 0x1c00582150006 0x12c4794001800a 0x407e840d001e 0x14441cf88fc8003))) (q (q (w 0xfc002c52902da 0x5f400a8259006a 0x12000c0010006 0x16294851104be) (w 0x40f1816d10d1 0x24000c0230802 0x343a08004800f 0xc0bf803d0036)) (q (w 0x4aa000c001000e 0x8c00080250802 0x1a24019814e8003 0x40058019042a) (w 0x1240a740058006 0xc0008133000a 0x9405c40018046 0x600180010046))))) (w 0x9429884430119 0x230002 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h79 h92 h95 h107 h109 h119 h120 h123 h126 h128 h136
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u136 Z3392 136)
  have u208 := (R u136 Z3393 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u43 := (R (R (R Z3970 u15 15) u79 79) u107 107)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u61 := (R u63 (R u62 (R u45 Z3127 45) 62) 63)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2521792 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1286 u81 81),(R u120 Z2679 120),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z404,Z1606,Z2994,Z404⟩,⟨Z790,Z1988,Z3918,Z790⟩,⟨Z1065,Z2267,Z4165,Z1065⟩⟩,⟨⟨Z175,(R (R Z1391 u92 92) u123 123),Z2736,Z175⟩,⟨Z491,(R u43 Z1763 43),(R u63 (R u43 Z3037 43) 63),Z491⟩,⟨Z822,Z2041,Z3959,Z822⟩,⟨(R u82 Z1121 82),(R u62 Z2345 62),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1480,(R u63 Z2820 63),(R u65 Z237 65)⟩,⟨(R (R Z564 u79 79) u107 107),(R u98 Z1838 98),(R (R u62 (R Z3198 u61 61) 62) u190 190),(R (R Z564 u79 79) u107 107)⟩,⟨Z950,(R u45 (R u43 Z2076 43) 45),Z4035,Z950⟩,⟨Z1210,Z2465,Z1210,Z1210⟩⟩,⟨⟨Z345,Z1527,(R (R Z2934 u61 61) u185 185),Z345⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1932 98),(R u63 Z3270 63),(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z1009 82),(R (R (R u43 Z2191 43) u47 47) u171 171),Z4074,(R u82 Z1009 82)⟩,⟨Z1229,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1229,Z1229⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1331 82),(R u120 Z2690 120),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z440 65),(R Z1631 u160 160),(R (R Z3012 u114 114) u126 126),(R u65 Z440 65)⟩,⟨Z794,Z1999,Z3931,Z794⟩,⟨(R Z1072 u81 81),(R Z2271 u107 107),(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨(R Z189 u66 66),Z1400,(R Z2748 u119 119),(R Z189 u66 66)⟩,⟨Z498,Z1782,(R Z3093 u188 188),Z498⟩,⟨(R Z827 u79 79),(R u120 Z2045 120),(R (R Z3966 u15 15) u79 79),(R Z827 u79 79)⟩,⟨(R Z1154 u151 151),(R (R Z2378 u109 109) u126 126),(R Z1154 u151 151),(R Z1154 u151 151)⟩⟩,⟨⟨Z287,Z1490,(R u63 Z2826 63),Z287⟩,⟨Z604,Z1850,(R u63 Z3233 63),Z604⟩,⟨Z960,(R u98 Z2145 98),Z4045,Z960⟩,⟨Z1214,Z2472,Z1214,Z1214⟩⟩,⟨⟨(R Z351 u79 79),Z1534,Z2947,(R Z351 u79 79)⟩,⟨Z701,(R u98 Z1942 98),Z3488,Z701⟩,⟨Z1027,(R (R (R u43 Z2196 43) u47 47) u171 171),Z4109,Z1027⟩,⟨Z1262,(R Z2616 u179 179),Z1262,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1341,(R Z2697 u114 114),(R u65 Z125 65)⟩,⟨(R u65 Z447 65),(R (R Z1656 u95 95) u128 128),(R u63 Z3023 63),(R u65 Z447 65)⟩,⟨Z814,(R Z2007 u119 119),(R (R Z3940 u15 15) u79 79),Z814⟩,⟨(R u82 Z1107 82),(R (R (R (R u45 Z2297 45) u47 47) u61 61) u173 173),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨Z194,Z1406,Z2753,Z194⟩,⟨Z512,(R (R Z1796 u97 97) u107 107),(R (R (R Z3119 u92 92) u123 123) u128 128),Z512⟩,⟨(R u82 Z907 82),Z2052,(R (R Z3976 u15 15) u79 79),(R u82 Z907 82)⟩,⟨Z1161,(R (R (R Z2430 u79 79) u107 107) u109 109),Z1161,Z1161⟩⟩,⟨⟨Z300,(R Z1495 u95 95),(R u120 Z2904 120),Z300⟩,⟨(R Z615 u92 92),Z1888,(R u63 Z3243 63),(R Z615 u92 92)⟩,⟨(R Z964 u81 81),(R u98 Z2154 98),Z4053,(R Z964 u81 81)⟩,⟨(R u120 Z1218 120),(R Z2482 u128 128),(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩,⟨⟨Z388,(R Z1551 u126 126),(R Z2959 u123 123),Z388⟩,⟨Z718,(R u98 Z1950 98),Z3639,Z718⟩,⟨Z1051,(R u43 Z2230 43),Z4136,Z1051⟩,⟨Z1268,(R (R Z2641 u119 119) u123 123),Z1268,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1381,(R (R Z2726 u61 61) u181 181),(R u65 Z129 65)⟩,⟨Z455,(R u98 Z1736 98),(R u63 (R u43 Z3030 43) 63),Z455⟩,⟨Z818,Z2011,Z3952,Z818⟩,⟨(R u82 Z1114 82),Z2329,(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1469 u61 61) u157 157),Z2789,(R u65 Z227 65)⟩,⟨(R Z559 u79 79),(R u98 Z1828 98),(R u127 Z3161 127),(R Z559 u79 79)⟩,⟨Z935,(R u120 Z2056 120),Z4019,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2459 u47 47) u176 176),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z332,Z1500,(R (R u120 (R Z2909 u119 119) 120) u128 128),Z332⟩,⟨(R u45 Z628 45),(R (R Z1904 u97 97) u109 109),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u45 Z628 45)⟩,⟨(R u82 Z997 82),(R u98 Z2161 98),Z4063,(R u82 Z997 82)⟩,⟨Z1225,(R Z2487 u128 128),Z1225,Z1225⟩⟩,⟨⟨Z400,(R u63 Z1562 63),Z2963,Z400⟩,⟨Z722,(R (R Z1979 u47 47) u167 167),(R (R Z3897 u15 15) u79 79),Z722⟩,⟨Z1058,Z2261,Z4155,Z1058⟩,⟨Z1277,(R (R Z2646 u119 119) u123 123),Z1277,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1319 82),(R u120 Z2680 120),(R u65 Z24 65)⟩,⟨Z405,(R Z1628 u160 160),Z2995,Z405⟩,⟨Z791,Z1989,(R (R Z3919 u15 15) u79 79),Z791⟩,⟨Z1069,Z2268,Z1069,Z1069⟩⟩,⟨⟨Z184,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2744,Z184⟩,⟨Z492,(R u43 Z1766 43),Z3071,Z492⟩,⟨Z823,Z2042,(R (R Z3963 u15 15) u79 79),Z823⟩,⟨Z1129,Z2368,Z1129,Z1129⟩⟩,⟨⟨(R u65 Z238 65),Z1481,(R u63 Z2821 63),(R u65 Z238 65)⟩,⟨Z565,(R u98 Z1839 98),(R (R u62 (R Z3199 u61 61) 62) u190 190),Z565⟩,⟨Z951,Z2100,Z4038,Z951⟩,⟨Z1211,Z2466,Z1211,Z1211⟩⟩,⟨⟨(R Z347 u79 79),Z1528,(R (R Z2935 u61 61) u185 185),(R Z347 u79 79)⟩,⟨(R Z694 u142 142),(R u98 Z1936 98),(R u63 Z3271 63),(R Z694 u142 142)⟩,⟨(R u82 Z1012 82),(R (R (R u43 Z2192 43) u47 47) u171 171),Z4077,(R u82 Z1012 82)⟩,⟨Z1235,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1332 82),(R u120 Z2691 120),(R u65 Z115 65)⟩,⟨(R u65 Z441 65),Z1646,(R (R Z3016 u114 114) u126 126),(R u65 Z441 65)⟩,⟨Z795,Z2002,Z3934,Z795⟩,⟨(R Z1074 u81 81),(R Z2273 u107 107),(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),Z1401,(R Z2749 u119 119),(R Z190 u66 66)⟩,⟨Z504,Z1791,(R Z3094 u188 188),Z504⟩,⟨(R Z828 u79 79),Z2046,(R (R Z3969 u15 15) u79 79),(R Z828 u79 79)⟩,⟨(R Z1155 u151 151),(R (R Z2379 u109 109) u126 126),(R Z1155 u151 151),(R Z1155 u151 151)⟩⟩,⟨⟨Z288,Z1491,(R u120 Z2897 120),Z288⟩,⟨(R Z612 u92 92),Z1852,(R u63 Z3234 63),(R Z612 u92 92)⟩,⟨Z961,(R u98 Z2148 98),Z4047,Z961⟩,⟨(R u120 Z1215 120),Z2474,(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨(R Z352 u79 79),Z1538,Z2948,(R Z352 u79 79)⟩,⟨Z713,(R u98 Z1943 98),Z3495,Z713⟩,⟨Z1038,Z2223,Z4111,Z1038⟩,⟨Z1264,(R Z2620 u179 179),Z1264,Z1264⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1363 u155 155),Z2706,(R u65 Z126 65)⟩,⟨(R u65 Z449 65),(R (R (R Z1657 u92 92) u95 95) u128 128),(R u63 (R u43 Z3024 43) 63),(R u65 Z449 65)⟩,⟨Z815,(R Z2008 u119 119),Z3944,Z815⟩,⟨(R u82 Z1108 82),(R (R (R (R u45 Z2299 45) u47 47) u61 61) u173 173),(R u82 Z1108 82),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1411,(R u62 Z2762 62),(R u65 Z221 65)⟩,⟨(R u43 Z522 43),(R (R Z1798 u97 97) u107 107),(R (R (R Z3120 u92 92) u123 123) u128 128),(R u43 Z522 43)⟩,⟨(R u82 Z910 82),(R u120 Z2053 120),(R (R Z3978 u15 15) u79 79),(R u82 Z910 82)⟩,⟨Z1167,Z2435,Z1167,Z1167⟩⟩,⟨⟨Z310,(R Z1496 u95 95),(R (R u120 (R Z2906 u119 119) 120) u128 128),Z310⟩,⟨(R Z616 u92 92),Z1894,(R u63 Z3245 63),(R Z616 u92 92)⟩,⟨(R Z965 u81 81),(R u98 Z2157 98),Z4056,(R Z965 u81 81)⟩,⟨Z1222,(R Z2484 u128 128),Z1222,Z1222⟩⟩,⟨⟨Z395,(R Z1552 u126 126),(R Z2960 u123 123),Z395⟩,⟨Z719,Z1955,Z3756,Z719⟩,⟨Z1052,(R u43 Z2232 43),Z4138,Z1052⟩,⟨Z1271,(R (R Z2642 u119 119) u123 123),Z1271,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z1388 u92 92) u95 95),Z2733,(R u65 Z130 65)⟩,⟨Z459,(R u98 Z1739 98),(R u63 Z3031 63),Z459⟩,⟨Z819,Z2020,Z3955,Z819⟩,⟨(R u82 Z1115 82),(R u62 (R u45 Z2332 45) 62),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1470 u61 61) u157 157),(R u120 Z2795 120),(R u65 Z231 65)⟩,⟨(R (R Z560 u79 79) u107 107),(R u98 Z1829 98),(R u127 Z3163 127),(R (R Z560 u79 79) u107 107)⟩,⟨Z937,(R u120 Z2057 120),Z4025,Z937⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2460 u47 47) u176 176),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z333,(R u62 Z1504 62),(R (R u120 (R Z2910 u119 119) 120) u128 128),Z333⟩,⟨Z650,Z1905,(R u63 (R u62 Z3265 62) 63),Z650⟩,⟨(R u82 Z999 82),(R u98 Z2163 98),Z4067,(R u82 Z999 82)⟩,⟨(R u120 Z1226 120),Z2488,(R u120 Z1226 120),(R u120 Z1226 120)⟩⟩,⟨⟨Z401,(R u63 Z1566 63),(R Z2964 u123 123),Z401⟩,⟨Z723,(R (R Z1982 u47 47) u167 167),Z3901,Z723⟩,⟨Z1059,Z2262,Z4156,Z1059⟩,⟨Z1280,Z2647,Z1280,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1322 82),Z2681,(R u65 Z25 65)⟩,⟨(R u65 Z434 65),(R Z1629 u160 160),Z3001,(R u65 Z434 65)⟩,⟨Z792,Z1991,Z3924,Z792⟩,⟨(R Z1070 u81 81),Z2269,(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨Z185,(R (R Z1393 u95 95) u123 123),Z2746,Z185⟩,⟨Z495,Z1778,Z3075,Z495⟩,⟨(R Z824 u79 79),(R u120 Z2043 120),(R (R Z3964 u15 15) u79 79),(R Z824 u79 79)⟩,⟨(R Z1151 u151 151),Z2370,(R Z1151 u151 151),(R Z1151 u151 151)⟩⟩,⟨⟨(R u65 Z239 65),Z1482,(R u63 Z2823 63),(R u65 Z239 65)⟩,⟨Z596,(R u98 Z1840 98),(R (R u62 (R Z3200 u61 61) 62) u190 190),Z596⟩,⟨Z952,(R (R (R Z2112 u97 97) u107 107) u109 109),Z4041,Z952⟩,⟨(R u120 Z1212 120),Z2468,(R u120 Z1212 120),(R u120 Z1212 120)⟩⟩,⟨⟨(R Z348 u79 79),Z1529,Z2943,(R Z348 u79 79)⟩,⟨Z698,(R u98 Z1937 98),(R u63 Z3274 63),Z698⟩,⟨(R Z1021 u92 92),(R (R (R u43 Z2193 43) u47 47) u171 171),Z4105,(R Z1021 u92 92)⟩,⟨Z1248,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1248,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1334 82),(R u120 Z2692 120),(R u65 Z116 65)⟩,⟨(R u65 Z443 65),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R Z3017 u114 114) u126 126),(R u65 Z443 65)⟩,⟨Z796,(R Z2005 u119 119),Z3935,Z796⟩,⟨Z1076,(R u45 Z2281 45),Z1076,Z1076⟩⟩,⟨⟨(R Z191 u66 66),Z1402,(R Z2750 u119 119),(R Z191 u66 66)⟩,⟨(R Z509 u66 66),(R (R Z1793 u97 97) u107 107),Z3111,(R Z509 u66 66)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u120 Z2047 120),(R (R Z3972 u15 15) u79 79),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1156,(R (R Z2380 u109 109) u126 126),Z1156,Z1156⟩⟩,⟨⟨(R Z296 u66 66),Z1493,(R u120 Z2898 120),(R Z296 u66 66)⟩,⟨Z613,(R u45 Z1866 45),(R u63 Z3236 63),Z613⟩,⟨Z962,(R u98 Z2151 98),Z4048,Z962⟩,⟨Z1216,Z2476,Z1216,Z1216⟩⟩,⟨⟨Z383,Z1540,Z2956,Z383⟩,⟨Z716,(R u98 Z1944 98),Z3521,Z716⟩,⟨Z1039,(R u43 Z2227 43),Z4112,Z1039⟩,⟨Z1265,Z2624,Z1265,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1366 u155 155),(R (R Z2721 u61 61) u181 181),(R u65 Z127 65)⟩,⟨(R u65 Z450 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3025 63),(R u65 Z450 65)⟩,⟨Z816,(R Z2009 u119 119),Z3945,Z816⟩,⟨(R u82 Z1109 82),(R (R (R (R u45 Z2300 45) u47 47) u61 61) u173 173),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1413,(R u120 Z2782 120),(R u65 Z225 65)⟩,⟨Z541,(R u98 Z1826 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z541⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u120 Z2054 120),(R (R Z3979 u15 15) u79 79),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2456 u47 47) u176 176),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z329,(R Z1497 u95 95),(R (R u120 (R Z2907 u119 119) 120) u128 128),Z329⟩,⟨(R Z617 u92 92),(R (R Z1900 u97 97) u109 109),(R (R u63 (R (R Z3247 u47 47) u61 61) 63) u191 191),(R Z617 u92 92)⟩,⟨(R Z966 u81 81),(R u98 Z2158 98),Z4059,(R Z966 u81 81)⟩,⟨(R u120 Z1223 120),(R Z2485 u128 128),(R u120 Z1223 120),(R u120 Z1223 120)⟩⟩,⟨⟨Z398,(R u63 Z1557 63),(R Z2961 u123 123),Z398⟩,⟨Z720,Z1958,Z3854,Z720⟩,⟨Z1053,(R u43 Z2233 43),Z4139,Z1053⟩,⟨Z1273,(R Z2643 u119 119),Z1273,Z1273⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2734,Z139⟩,⟨Z486,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u43 Z3035 43) 63),Z486⟩,⟨Z820,Z2039,Z3956,Z820⟩,⟨(R u82 Z1119 82),(R u45 Z2333 45),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1471 u61 61) u157 157),(R (R Z2804 u114 114) u126 126),(R u65 Z232 65)⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1836 98),(R u127 Z3165 127),(R (R Z561 u79 79) u107 107)⟩,⟨Z948,Z2064,Z4032,Z948⟩,⟨Z1182,Z2462,Z1182,Z1182⟩⟩,⟨⟨Z336,(R u62 Z1510 62),Z2912,Z336⟩,⟨Z652,(R u34 Z1910 34),(R u63 (R u62 Z3267 62) 63),Z652⟩,⟨(R u82 Z1000 82),Z2166,Z4070,(R u82 Z1000 82)⟩,⟨(R u120 Z1227 120),Z2499,(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨Z402,(R u63 Z1568 63),Z2965,Z402⟩,⟨Z777,(R (R Z1983 u47 47) u167 167),Z3902,Z777⟩,⟨Z1063,Z2265,Z4159,Z1063⟩,⟨(R Z1282 u81 81),Z2655,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1323 82),Z2682,(R u65 Z28 65)⟩,⟨(R u65 Z437 65),(R Z1630 u160 160),Z3007,(R u65 Z437 65)⟩,⟨Z793,Z1993,Z3928,Z793⟩,⟨(R Z1071 u81 81),(R Z2270 u107 107),(R Z1071 u81 81),(R Z1071 u81 81)⟩⟩,⟨⟨Z186,Z1397,(R Z2747 u119 119),Z186⟩,⟨Z497,Z1779,(R Z3092 u188 188),Z497⟩,⟨(R Z825 u79 79),Z2044,(R (R Z3965 u15 15) u79 79),(R Z825 u79 79)⟩,⟨(R Z1153 u151 151),(R (R Z2376 u109 109) u126 126),(R Z1153 u151 151),(R Z1153 u151 151)⟩⟩,⟨⟨Z275,Z1483,(R u63 Z2824 63),Z275⟩,⟨Z598,(R u98 Z1841 98),(R (R u62 (R Z3201 u61 61) 62) u190 190),Z598⟩,⟨Z953,(R (R (R Z2116 u97 97) u107 107) u109 109),Z4044,Z953⟩,⟨Z1213,Z2470,Z1213,Z1213⟩⟩,⟨⟨(R Z350 u79 79),Z1532,Z2945,(R Z350 u79 79)⟩,⟨Z700,(R u98 Z1938 98),Z3317,Z700⟩,⟨Z1023,(R (R (R u43 Z2195 43) u47 47) u171 171),Z4108,Z1023⟩,⟨Z1251,(R Z2615 u179 179),Z1251,Z1251⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z1337 u92 92),Z2693,(R u65 Z117 65)⟩,⟨(R u65 Z446 65),(R (R (R Z1655 u92 92) u95 95) u128 128),(R u63 Z3019 63),(R u65 Z446 65)⟩,⟨Z797,Z2006,Z3938,Z797⟩,⟨(R u82 Z1103 82),(R u45 Z2283 45),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1404,(R Z2752 u119 119),(R Z193 u66 66)⟩,⟨(R Z510 u66 66),(R (R Z1794 u97 97) u107 107),(R (R Z3118 u123 123) u128 128),(R Z510 u66 66)⟩,⟨(R u82 Z906 82),(R u120 Z2051 120),(R (R Z3975 u15 15) u79 79),(R u82 Z906 82)⟩,⟨Z1158,(R u127 Z2416 127),Z1158,Z1158⟩⟩,⟨⟨(R Z298 u66 66),(R Z1494 u95 95),(R u120 Z2901 120),(R Z298 u66 66)⟩,⟨(R Z614 u92 92),Z1881,(R u63 Z3241 63),(R Z614 u92 92)⟩,⟨Z963,(R u98 Z2152 98),Z4050,Z963⟩,⟨(R u120 Z1217 120),Z2479,(R u120 Z1217 120),(R u120 Z1217 120)⟩⟩,⟨⟨Z387,(R Z1548 u126 126),Z2958,Z387⟩,⟨Z717,(R u98 Z1948 98),Z3635,Z717⟩,⟨(R Z1044 u17 17),(R u43 Z2229 43),Z4135,(R Z1044 u17 17)⟩,⟨Z1267,Z2630,Z1267,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1367 u155 155),(R (R Z2724 u61 61) u181 181),(R u65 Z128 65)⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),(R u63 Z3029 63),(R u65 Z452 65)⟩,⟨Z817,(R Z2010 u119 119),Z3949,Z817⟩,⟨(R u82 Z1113 82),(R (R (R (R u45 Z2302 45) u47 47) u61 61) u173 173),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1447,(R u120 Z2783 120),(R u65 Z226 65)⟩,⟨Z546,(R u98 Z1827 98),(R (R Z3123 u92 92) u128 128),Z546⟩,⟨Z917,Z2055,Z4018,Z917⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2458 u47 47) u176 176),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z330,(R Z1499 u95 95),(R u120 (R Z2908 u119 119) 120),Z330⟩,⟨Z618,(R (R Z1903 u97 97) u109 109),(R u127 Z3255 127),Z618⟩,⟨(R Z967 u81 81),(R u98 Z2160 98),Z4060,(R Z967 u81 81)⟩,⟨(R u120 Z1224 120),(R Z2486 u128 128),(R u120 Z1224 120),(R u120 Z1224 120)⟩⟩,⟨⟨Z399,(R u63 Z1560 63),(R Z2962 u123 123),Z399⟩,⟨Z721,Z1961,Z3866,Z721⟩,⟨Z1057,Z2242,Z4153,Z1057⟩,⟨Z1274,(R (R Z2645 u119 119) u123 123),Z1274,Z1274⟩⟩⟩,⟨⟨⟨Z172,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2735,Z172⟩,⟨Z489,Z1746,(R u63 Z3036 63),Z489⟩,⟨Z821,(R u120 Z2040 120),Z3958,Z821⟩,⟨(R u82 Z1120 82),(R u62 (R u45 Z2339 45) 62),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1478,(R u63 Z2817 63),(R u65 Z233 65)⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 Z1837 98),(R (R Z3175 u109 109) u126 126),(R (R Z563 u79 79) u107 107)⟩,⟨Z949,(R u45 Z2070 45),Z4034,Z949⟩,⟨Z1190,Z2463,Z1190,Z1190⟩⟩,⟨⟨Z342,(R u62 Z1516 62),(R (R Z2933 u61 61) u185 185),Z342⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1922 34),(R u63 (R u62 Z3268 62) 63),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1008 82),(R u43 Z2173 43),Z4073,(R u82 Z1008 82)⟩,⟨(R u120 Z1228 120),Z2525,(R u120 Z1228 120),(R u120 Z1228 120)⟩⟩,⟨⟨Z403,(R u63 Z1571 63),(R u62 Z2966 62),Z403⟩,⟨Z789,Z1985,Z3916,Z789⟩,⟨Z1064,Z2266,Z4160,Z1064⟩,⟨(R Z1285 u81 81),(R u120 Z2678 120),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
