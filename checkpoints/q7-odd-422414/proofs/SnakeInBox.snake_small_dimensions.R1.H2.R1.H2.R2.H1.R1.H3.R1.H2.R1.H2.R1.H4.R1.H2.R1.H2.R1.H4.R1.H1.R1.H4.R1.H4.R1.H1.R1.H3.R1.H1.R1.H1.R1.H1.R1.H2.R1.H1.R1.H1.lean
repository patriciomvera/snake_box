import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1314894 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138548666662936) (lf 155655) (lf 155655)) (lf 11342766217) (lf 44535523123217) (lf 134706483585203)) (node (node (lf 43432789794827) (lf 123156980039726) (lf 43432789794827) (lf 43432789794827)) (lf 132503030800529) (lf 66526426865689) (lf 1056831)) (node (node (lf 1253527) (lf 136354475212896) (lf 1253527) (lf 1253527)) (lf 139100906021037) (lf 6510338079) (lf 3350935)) (node (lf 720663361889681550) (lf 15638012041) (lf 132506789159081) (lf 3391859))) (node (node (node (lf 11208302727) (lf 16912449564) (lf 11208302727) (lf 11208302727)) (lf 129205167038635) (lf 132505178546321) (lf 139104933028083)) (node (node (lf 7600842263877932630150) (lf 126456320278586) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1482805) (lf 123709622493337) (lf 3449251)) (node (node (lf 119307817394327) (lf 133056342933606) (lf 119307817394327) (lf 119307817394327)) (lf 614467) (lf 123709622460577) (lf 3408207)) (node (lf 88521357598865) (lf 129206375243915) (lf 15772442795) (lf 3416479))) (node (node (node (lf 1138699) (lf 136350046027806) (lf 1138699) (lf 1138699)) (lf 11879686315) (lf 14698569875) (lf 70926621024345)) (node (node (lf 3422724115) (lf 15705071722) (lf 3422724115) (lf 3422724115)) (lf 11946737814) (lf 120960977617098) (lf 3359007)) (node (lf 32437673615371) (lf 1876173) (lf 1876195) (lf 3539291)) (node (lf 1466531) (lf 7315496973) (lf 9298226494919463764140) (lf 10939924496))) (node (node (node (lf 1155085) (lf 15436374118) (lf 1155085) (lf 1155085)) (lf 11745452199) (lf 16443449557) (lf 14020102025498824900700)) (node (node (lf 1220629) (lf 133054732320846) (lf 1220629) (lf 1220629)) (lf 103366643826858) (lf 68725718556701) (lf 3457327)) (node (lf 85837127663781805736280084) (lf 1646665) (lf 128108608413863) (lf 3424615)) (node (lf 10847144904496058220550) (lf 52232104501263) (lf 16175145137) (lf 10200834072)))) (node (node (node (node (lf 1335431) (lf 12482723868) (lf 1335431) (lf 1335431)) (lf 15637749897) (lf 132505178595533) (lf 1099011914909499570)) (node (node (lf 96216999387275) (lf 128654538260526) (lf 96216999387275) (lf 96216999387275)) (lf 32439150206995) (lf 66526426767385) (lf 1720445434319323198)) (node (node (lf 10671546503) (lf 15704342629) (lf 10671546503) (lf 10671546503)) (lf 4228341807) (lf 1843297) (lf 3227973)) (node (lf 87421510402190) (lf 58829174317131) (lf 9150634525732254580904) (lf 3539315))) (node (node (node (lf 13355835527) (lf 102265185058846) (lf 13355835527) (lf 13355835527)) (lf 129205167022219) (lf 8855378520966094717072) (lf 139104664576181)) (node (node (lf 1187857) (lf 136351925076026) (lf 1187857) (lf 1187857)) (lf 7852204085) (lf 136904298930329) (lf 3383707)) (node (node (lf 972865490711134344) (lf 133056611369066) (lf 972865490711134344) (lf 972865490711134344)) (lf 1663171) (lf 123709555343520) (lf 3178833)) (node (lf 15100813471) (lf 8634058124478226456770) (lf 68726792478765) (lf 3383707))) (node (node (node (lf 5033385995) (lf 12482723875) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 1744981) (lf 113643749955258445145505848)) (node (node (lf 3422773267) (lf 16241942642) (lf 3422773267) (lf 3422773267)) (lf 66524279021593) (lf 990912328639266970) (lf 3490079)) (node (lf 102815008776331) (lf 56630151028807) (lf 1892455) (lf 3408225)) (node (lf 1417379) (lf 13758980237) (lf 1974479) (lf 113259361976336))) (node (node (node (lf 9887797121270329483274) (lf 1966243) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 26941189333009) (lf 14564352199) (lf 14020088509751603462204)) (node (node (lf 116558434312338) (lf 15369715802) (lf 116558434312338) (lf 116558434312338)) (lf 1548349) (lf 139103322218715) (lf 3162419)) (node (lf 17044242358287) (lf 7047094345) (lf 15503777959) (lf 3342697)) (node (lf 15503532199) (lf 12322848423038629232654) (lf 1085497268139327664) (lf 10201096216)))) (node (node (node (node (lf 1597579) (lf 15033171996) (lf 1597579) (lf 1597579)) (lf 58827026571307) (lf 114912858284177) (lf 66528306159701)) (node (node (lf 113810124972175) (lf 138550143057966) (lf 113810124972175) (lf 113810124972175)) (lf 11289920812058490978322) (lf 14564368537) (lf 1729453183732744288)) (node (node (lf 1253401) (lf 16241279077) (lf 1253401) (lf 1253401)) (lf 12685025441) (lf 106389051217826615441096736) (lf 3211591)) (node (lf 53328528793629) (lf 58829979607051) (lf 58830516477995) (lf 3252619))) (node (node (node (lf 13745036271623) (lf 119857371365406) (lf 13745036271623) (lf 13745036271623)) (lf 8633913990596238000266) (lf 63228026183699) (lf 9150688575524852891828)) (node (node (lf 82208726765350394861289480) (lf 14631329882) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 16443154611) (lf 52232909905995) (lf 3457297)) (node (node (lf 32437673631771) (lf 16644964472) (lf 32437673631771) (lf 32437673631771)) (lf 11953940565911115726914) (lf 8634112179769926238370) (lf 3277139)) (node (lf 15100813457) (lf 8634058124478159274122) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 13624254603) (lf 13825064995) (lf 13624254603) (lf 13624254603)) (lf 11142112670088899674150) (lf 5704933397) (lf 16712106200)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (lf 11584834534455804051482) (lf 53332555816989) (lf 3227941)) (node (lf 120409073868939) (lf 13893181639) (lf 13208400238713586335814) (lf 3514795)) (node (lf 1876137) (lf 15906611405) (lf 1925295) (lf 126453501706256))) (node (node (node (lf 112161729937549) (lf 16644333688) (lf 112161729937549) (lf 112161729937549)) (lf 97318524493969) (lf 14497235142) (lf 139104127525053)) (node (node (lf 17044108140551) (lf 133055537627226) (lf 17044108140551) (lf 17044108140551)) (lf 68723570860077) (lf 139103322218701) (lf 3522869)) (node (lf 86441664369572614550798350) (lf 14564270279) (lf 66527500754985) (lf 3457387)) (node (lf 8486285992611741450374) (lf 13893198023) (lf 64329148424243) (lf 123155503644696)))) (node (node (node (node (lf 1105927) (lf 15704342556) (lf 1105927) (lf 1105927)) (lf 58827831861259) (lf 123709085556881) (lf 68727597867061)) (node (node (lf 96217938911367) (lf 119859250413626) (lf 96217938911367) (lf 96217938911367)) (lf 12550824083) (lf 16711885001) (lf 3293443)) (node (node (lf 84628054252200188107210772) (lf 16912449637) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12617908384) (lf 106390194929469984315408416) (lf 3195211)) (node (lf 18143888220177) (lf 120410416455883) (lf 1630361895557480490) (lf 3187075))) (node (node (node (lf 110510650499207) (lf 126454441230366) (lf 110510650499207) (lf 110510650499207)) (lf 4094042157) (lf 16309199059) (lf 8121147495)) (node (node (lf 97317584773261) (lf 1876163) (lf 97317584773261) (lf 97317584773261)) (lf 12013854871) (lf 12765570287405265141786) (lf 3375389)) (node (node (lf 32437539397643) (lf 138555109113976) (lf 32437539397643) (lf 32437539397643)) (lf 1679561) (lf 827491) (lf 3391835)) (node (lf 417827) (lf 6241787981) (lf 139104396091565) (lf 3342721))) (node (node (node (lf 11476885643) (lf 15033720928) (lf 11476885643) (lf 11476885643)) (lf 97318524510375) (lf 14832804051) (lf 70926889558125)) (node (node (lf 14161207443) (lf 15369617486) (lf 14161207443) (lf 14161207443)) (lf 103916399648923) (lf 68725987057749) (lf 3211559)) (node (lf 981886983952621706) (lf 15503843527) (lf 15638257891) (lf 3309923)) (node (lf 1026919682631073954) (lf 44535523139655) (lf 1080992568866095278) (lf 136349106503696))) (node (node (node (lf 25840603766799) (lf 11677491246) (lf 25840603766799) (lf 25840603766799)) (lf 16174686381) (lf 14094483606) (lf 139104060407996)) (node (node (lf 10671562903) (lf 126458870415456) (lf 10671562903) (lf 10671562903)) (lf 12685107381) (lf 1135028616763703500) (lf 3473723)) (node (lf 88521357615247) (lf 15638077641) (lf 136904835915977) (lf 3342701)) (node (lf 7046766631) (lf 1712209) (lf 13651122103080490516530) (lf 128653061865496))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10603446300) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 15637749927) (lf 53331750412305) (lf 134156727894226)) (node (node (lf 25840603750407) (lf 11677769774) (lf 25840603750407) (lf 25840603750407)) (lf 16174686353) (lf 66526963769417) (lf 974943)) (node (node (lf 10671546515) (lf 138553498501216) (lf 10671546515) (lf 10671546515)) (lf 16980091061) (lf 6376087631) (lf 3547567)) (node (lf 87971601793174) (lf 8560262142083443769480) (lf 136904835670185) (lf 3424627))) (node (node (node (lf 13355786375) (lf 10603487262) (lf 13355786375) (lf 13355786375)) (lf 129204227498123) (lf 132506252353681) (lf 136905641320661)) (node (node (lf 7600842271574581174410) (lf 128655343566906) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 4094074931) (lf 136903762026649) (lf 3482023)) (node (node (lf 720660063086346376) (lf 136354877866086) (lf 720660063086346376) (lf 720660063086346376)) (lf 680003) (lf 123709823844560) (lf 3457359)) (node (lf 10805829785) (lf 129207314800843) (lf 1062978719843958954) (lf 3506557))) (node (node (node (lf 1006739467) (lf 138549069316126) (lf 1006739467) (lf 1006739467)) (lf 12684992683) (lf 16309182611) (lf 70926621024313)) (node (node (lf 5570207763) (lf 1966147) (lf 5570207763) (lf 5570207763)) (lf 1360022) (lf 990912328639266970) (lf 3408159)) (node (lf 50031738740763) (lf 1876181) (lf 1908965) (lf 3244381)) (node (lf 1859747) (lf 14027432139) (lf 9298240007367613317292) (lf 95667175669776))) (node (node (node (lf 15944059559947) (lf 15704342563) (lf 15944059559947) (lf 15944059559947)) (lf 792729753094504590) (lf 14564368533) (lf 14020102025498824900668)) (node (node (lf 15944596496403) (lf 136353267253326) (lf 15944596496403) (lf 15944596496403)) (lf 103366643826842) (lf 105181121517887267174711324) (lf 3506479)) (node (lf 85837127663781805736280076) (lf 5436416071) (lf 15504007367) (lf 3457383)) (node (lf 11745435815) (lf 12322848423588720623686) (lf 16174948529) (lf 10939990040)))) (node (node (node (node (lf 1597575) (lf 1597468) (lf 1597575) (lf 1597575)) (lf 1044931881915957384) (lf 114912858316945) (lf 133605831098546)) (node (node (lf 113809185431691) (lf 16107552814) (lf 113809185431691) (lf 113809185431691)) (lf 63225878454323) (lf 12691900407449987481672) (lf 8658067577)) (node (node (lf 10671546503) (lf 15705350250) (lf 10671546503) (lf 10671546503)) (lf 4228341791) (lf 53332555800609) (lf 3260741)) (node (lf 1318945) (lf 58829979639883) (lf 1925227) (lf 3277173))) (node (node (node (lf 11208417415) (lf 10603749406) (lf 11208417415) (lf 11208417415)) (lf 6862972516324592599178) (lf 8855446076609772716176) (lf 139104933028053)) (node (node (lf 26939175854093) (lf 138550948364346) (lf 26939175854093) (lf 26939175854093)) (lf 93091568025198314593337364) (lf 136903761928345) (lf 3424519)) (node (node (lf 1269787) (lf 136355146301546) (lf 1269787) (lf 1269787)) (lf 1728707) (lf 1859683) (lf 3211601)) (node (lf 10805780625) (lf 8043708269824413548682) (lf 13429720636300764741676) (lf 3408255))) (node (node (node (lf 5033517067) (lf 12483584058) (lf 5033517067) (lf 5033517067)) (lf 12684992653) (lf 5973385299) (lf 136905641238745)) (node (node (lf 5570256915) (lf 16643981379) (lf 5570256915) (lf 5570256915)) (lf 1531963) (lf 120410617757850) (lf 3522847)) (node (lf 120407194820747) (lf 56630151012359) (lf 57731273482311) (lf 3440993)) (node (lf 1482915) (lf 14832771277) (lf 1974447) (lf 119856431841296))) (node (node (node (lf 95117487743115) (lf 16241279011) (lf 95117487743115) (lf 95117487743115)) (lf 1369121227708629008) (lf 14564352151) (lf 139104664527069)) (node (node (lf 116560313360530) (lf 126458467762266) (lf 116560313360530) (lf 116560313360530)) (lf 33539064504349) (lf 139103053766869) (lf 3309875)) (node (lf 86440483642843358226989070) (lf 5436416009) (lf 1044962122311188646) (lf 3359083)) (node (lf 11745419399) (lf 14027448523) (lf 1990771) (lf 13087473688)))) (node (node (node (node (lf 1335443) (lf 827420) (lf 1335443) (lf 1335443)) (lf 32438747488267) (lf 132506252353743) (lf 66528306159669)) (node (node (lf 96217938911371) (lf 12482797626) (lf 96217938911371) (lf 96217938911371)) (lf 12550840499) (lf 15101272265) (lf 3162371)) (node (node (lf 31337759301653) (lf 16242221170) (lf 31337759301653) (lf 31337759301653)) (lf 12617908384) (lf 106390194929471084095537184) (lf 3342663)) (node (lf 18144022437905) (lf 99739700883462732043010058) (lf 1630362445917470794) (lf 3375481))) (node (node (node (lf 22541666230281) (lf 123155906297886) (lf 22541666230281) (lf 22541666230281)) (lf 1417261) (lf 12470404363979179180050) (lf 9298262528114529304756)) (node (node (lf 82209907429036952849072140) (lf 15033172035) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 12685058197) (lf 12765570287955625001034) (lf 3391763)) (node (node (lf 50029859676187) (lf 16913399932) (lf 50029859676187) (lf 50029859676187)) (lf 1646787) (lf 8929260084949279064226) (lf 3539285)) (node (lf 1008894837821472912) (lf 1679437) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 10403045515) (lf 13825761358) (lf 10403045515) (lf 10403045515)) (lf 11142112670088899674126) (lf 7852433429) (lf 16712007896)) (node (node (lf 12013707411) (lf 119860592590926) (lf 12013707411) (lf 12013707411)) (lf 11584834534455803985946) (lf 51133398294557) (lf 3260709)) (node (lf 837756402512576650) (lf 113812943986823) (lf 13208400238713586335782) (lf 3539297)) (node (lf 1482925) (lf 14832738445) (lf 1892559) (lf 128652524994576))) (node (node (node (lf 1171471) (lf 16912449571) (lf 1171471) (lf 1171471)) (lf 11879702673) (lf 14497235094) (lf 139104597410012)) (node (node (lf 10268893331) (lf 136354072559706) (lf 10268893331) (lf 10268893331)) (lf 68723570860061) (lf 1008927827197329612) (lf 3359035)) (node (lf 86441664369572614550765582) (lf 15638012103) (lf 13282128667113555558440) (lf 3539307)) (node (lf 1384489) (lf 113813078204559) (lf 63228563054643) (lf 10201374744)))) (node (node (node (node (lf 1543626759) (lf 1966108) (lf 1543626759) (lf 1543626759)) (lf 90068884532266470469812234) (lf 132505178579089) (lf 112434528969722038816768052)) (node (node (lf 113810124955783) (lf 123157785346106) (lf 113810124955783) (lf 113810124955783)) (lf 16308986035) (lf 14564270233) (lf 3326211)) (node (node (lf 84628054252200188107210760) (lf 16913309820) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1441952) (lf 123709890961617) (lf 3244363)) (node (lf 53328528777241) (lf 113813212455051) (lf 15906726115) (lf 3219847))) (node (node (node (lf 756688309946753158) (lf 128653464518686) (lf 756688309946753158) (lf 756688309946753158)) (lf 7315267629) (lf 14295916691) (lf 7986896999)) (node (node (lf 114910844690577) (lf 15435874371) (lf 114910844690577) (lf 114910844690577)) (lf 11946737814) (lf 121510733439131) (lf 3391773)) (node (lf 50031738724379) (lf 1745097) (lf 860261) (lf 3440987)) (node (lf 811043) (lf 7315529805) (lf 132507057627309) (lf 83572547584016))) (node (node (node (lf 13624369291) (lf 1876003) (lf 13624369291) (lf 13624369291)) (lf 11879702699) (lf 16443416787) (lf 70926889558077)) (node (node (lf 12013756563) (lf 126457662455886) (lf 12013756563) (lf 12013756563)) (lf 103916399583387) (lf 53332555767837) (lf 3309867)) (node (lf 981886983751221386) (lf 13893165191) (lf 128108608643271) (lf 3342691)) (node (lf 1368103) (lf 44535523139599) (lf 16175177937) (lf 138548129792016))) (node (node (node (lf 43432789811215) (lf 13087653934) (lf 43432789811215) (lf 43432789811215)) (lf 132503030833297) (lf 1777753) (lf 1139544861982818492)) (node (node (lf 10671562903) (lf 128657893703776) (lf 10671562903) (lf 10671562903)) (lf 12685107373) (lf 1135030266232471756) (lf 3506491)) (node (lf 88521357582479) (lf 14027399305) (lf 136904835915945) (lf 3285391)) (node (lf 3825606697) (lf 53331750412365) (lf 13651122102529593851954) (lf 16107372568))))) (node (node (node (node (node (lf 1138823) (lf 1335324) (lf 1138823) (lf 1138823)) (lf 11879653513) (lf 12396644407632502292552) (lf 134156727894194)) (node (node (lf 43433863667727) (lf 15369355310) (lf 43433863667727) (lf 43433863667727)) (lf 8855234388183685070992) (lf 53332287234073) (lf 974911)) (node (node (lf 10671546515) (lf 15435874405) (lf 10671546515) (lf 10671546515)) (lf 16980091053) (lf 6376087583) (lf 3178821)) (node (lf 87971601793166) (lf 1663051) (lf 9150666052579048063144) (lf 3473779))) (node (node (node (lf 10134610055) (lf 10940039198) (lf 10134610055) (lf 10134610055)) (lf 102816082649227) (lf 8855446076609906966728) (lf 136905641320629)) (node (node (lf 7600842271574581174406) (lf 16107651130) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 7852171315) (lf 136904298930377) (lf 3514795)) (node (node (lf 972865490711134356) (lf 138553901154406) (lf 972865490711134356) (lf 972865490711134356)) (lf 811075) (lf 123709823844512) (lf 3490127)) (node (lf 10805829777) (lf 120410416439435) (lf 1941613) (lf 3539325))) (node (node (node (lf 2885787659) (lf 11677319203) (lf 2885787659) (lf 2885787659)) (lf 15906218155) (lf 133605361344659) (lf 113643749955258445950943320)) (node (node (lf 1812127763) (lf 1966275) (lf 1812127763) (lf 1812127763)) (lf 11946737814) (lf 120960977617050) (lf 3440927)) (node (lf 102815008776339) (lf 1026937276964864194) (lf 1941733) (lf 3318163)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 1974507) (lf 102264245534736))) (node (node (node (lf 24740957921293) (lf 15704809578) (lf 24740957921293) (lf 24740957921293)) (lf 1450033) (lf 16443482325) (lf 14020102025498824769596)) (node (node (lf 29139004497941) (lf 138552290541646) (lf 29139004497941) (lf 29139004497941)) (lf 103366643761306) (lf 123709890978005) (lf 3522863)) (node (lf 1302559) (lf 7047028807) (lf 15504007335) (lf 3211625)) (node (lf 96218610196615) (lf 12322848423588720623630) (lf 132507057856721) (lf 95667712540696)))) (node (node (node (node (lf 1204363) (lf 13825064988) (lf 1204363) (lf 1204363)) (lf 1400875) (lf 123709085573321) (lf 2007157)) (node (node (lf 87420906365063) (lf 133052584837166) (lf 87420906365063) (lf 87420906365063)) (lf 63225878437907) (lf 15101272277) (lf 8658067553)) (node (node (lf 1302679) (lf 1966181) (lf 1302679) (lf 1302679)) (lf 4228243487) (lf 70925010313297) (lf 3293509)) (node (lf 18144022470681) (lf 50033081278475) (lf 59930565173323) (lf 3309941))) (node (node (node (lf 13356032135) (lf 13087522846) (lf 13356032135) (lf 13356032135)) (lf 8633913991695816810658) (lf 1728595) (lf 139104933028021)) (node (node (lf 44531361882121) (lf 13825065027) (lf 44531361882121) (lf 44531361882121)) (lf 12685058227) (lf 9150593986187708924056) (lf 3391755)) (node (node (lf 17044376608787) (lf 138554169589866) (lf 17044376608787) (lf 17044376608787)) (lf 1859779) (lf 63229100089443) (lf 3162451)) (node (lf 123705863905425) (lf 8634004080183119200394) (lf 13429788191944442740780) (lf 3441023))) (node (node (node (lf 80396297311661228071944203) (lf 1597475) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 15906349229) (lf 6241820755) (lf 136905574121688)) (node (node (lf 5570453523) (lf 16644595832) (lf 5570453523) (lf 5570453523)) (lf 33539064422427) (lf 1810525) (lf 3178789)) (node (lf 120409073901723) (lf 12027628456416746422278) (lf 65427854876743) (lf 3473761)) (node (lf 1417385) (lf 15906513101) (lf 1925351) (lf 123154966773776))) (node (node (node (lf 112709673787531) (lf 16241680498) (lf 112709673787531) (lf 112709673787531)) (lf 11879702701) (lf 14564253847) (lf 139104664527037)) (node (node (lf 1237015) (lf 128657491050586) (lf 1237015) (lf 1237015)) (lf 68723570860085) (lf 139103053766861) (lf 3326259)) (node (lf 86441664234464075638292494) (lf 99135754527527676485877768) (lf 1908841) (lf 3391851)) (node (lf 15503581351) (lf 14027448519) (lf 65428794531891) (lf 113259898847256)))) (node (node (node (node (lf 1597587) (lf 1875996) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 123709085573265) (lf 68727329415253)) (node (node (lf 113810124955787) (lf 13087752250) (lf 113810124955787) (lf 113810124955787)) (lf 16308936883) (lf 16711950553) (lf 3187075)) (node (node (lf 31337759301641) (lf 16643981413) (lf 31337759301641) (lf 31337759301641)) (lf 1540272) (lf 106390194929471084095471648) (lf 3375433)) (node (lf 53328528793625) (lf 99740291179273090748661770) (lf 1630362445917470762) (lf 3424633))) (node (node (node (lf 40133852274697) (lf 10604027934) (lf 40133852274697) (lf 40133852274697)) (lf 3288703019) (lf 12470512450370236071954) (lf 9298276040562678857908)) (node (node (lf 82209907429036952849072136) (lf 15033983072) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16443220149) (lf 12765570287955625000986) (lf 3375385)) (node (node (lf 32437539397651) (lf 136355683172466) (lf 32437539397651) (lf 32437539397651)) (lf 1679555) (lf 8929278099347788546210) (lf 3277145)) (node (lf 319523) (lf 5436448843) (lf 130307900154029) (lf 3277185))) (node (node (node (lf 11476787339) (lf 14631067738) (lf 11476787339) (lf 11476787339)) (lf 11142112670088899641358) (lf 102762974726248130400632852) (lf 136905574121688)) (node (node (lf 10403111059) (lf 123159127523406) (lf 10403111059) (lf 10403111059)) (lf 11584834533905444192282) (lf 51133398229021) (lf 3309861)) (node (lf 981871590588432522) (lf 15503794375) (lf 13208400238713586106406) (lf 3162467)) (node (lf 1876141) (lf 8707854109071898132620) (lf 1892527) (lf 16107307024))) (node (node (node (lf 17043571204103) (lf 16912769148) (lf 17043571204103) (lf 17043571204103)) (lf 16174686383) (lf 118761350283414) (lf 139104597409980)) (node (node (lf 10268893331) (lf 138553095848026) (lf 10268893331) (lf 10268893331)) (lf 68723570810909) (lf 1135030266232520916) (lf 3391803)) (node (lf 86441664369572064459407374) (lf 13490512009) (lf 13282196222757233557544) (lf 3244397)) (node (lf 3288670247) (lf 13893165199) (lf 13651122103080490647634) (lf 15369175064)))) (node (node (node (node (lf 79187223900077411688054791) (lf 16241279004) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 96218878664843) (lf 132506252353737) (lf 112434676543674628493180980)) (node (node (lf 113811198828687) (lf 12483076154) (lf 113811198828687) (lf 113811198828687)) (lf 16308920467) (lf 16711884953) (lf 3350935)) (node (node (lf 84628054252200188107194376) (lf 128658296356966) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1597507) (lf 123709890961569) (lf 3293515)) (node (lf 53328528777233) (lf 129207314784459) (lf 15906726059) (lf 3375485))) (node (node (node (lf 900812294115631238) (lf 16107421726) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315365933) (lf 133605361361107) (lf 2039929)) (node (node (lf 7674638247921714299016) (lf 15436636262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1458342) (lf 121510733373595) (lf 3490077)) (node (lf 32437673615379) (lf 1876169) (lf 893029) (lf 3473755)) (node (lf 1368227) (lf 5436448781) (lf 139104127393965) (lf 9663905808))) (node (node (node (lf 13624500363) (lf 1876131) (lf 13624500363) (lf 13624500363)) (lf 97318524477583) (lf 14295916693) (lf 70926889492541)) (node (node (lf 14161240211) (lf 128656685744206) (lf 14161240211) (lf 14161240211)) (lf 102816351084699) (lf 53332555702301) (lf 3408175)) (node (lf 85835946946058649289785356) (lf 15503777927) (lf 15638257863) (lf 3359079)) (node (lf 56628003282983) (lf 52232104534087) (lf 16175177905) (lf 10200776728))) (node (node (node (lf 43433863553039) (lf 113261375242286) (lf 43433863553039) (lf 43433863553039)) (lf 11879653521) (lf 66526963769429) (lf 1056887)) (node (node (lf 10268893319) (lf 16107962464) (lf 10268893319) (lf 10268893319)) (lf 16980091067) (lf 6510338139) (lf 3522875)) (node (lf 87421577519247) (lf 15638143177) (lf 136905372803273) (lf 3482023)) (node (lf 7046897705) (lf 44535523155985) (lf 134706483716307) (lf 133051108442136))))) (node (node (node (node (node (lf 1204359) (lf 11677319196) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 123709085573325) (lf 134156727763122)) (node (node (lf 87420906365067) (lf 126455514972206) (lf 87420906365067) (lf 87420906365067)) (lf 1466419) (lf 66526963769369) (lf 778303)) (node (node (lf 1237139) (lf 15436914790) (lf 1237139) (lf 1237139)) (lf 1135011022429913260) (lf 6375989279) (lf 3195205)) (node (lf 87971601760398) (lf 50033081294923) (lf 8855486620552901755048) (lf 3506547))) (node (node (node (lf 11208351879) (lf 95668115193886) (lf 11208351879) (lf 11208351879)) (lf 129205167055019) (lf 8265082710607389065360) (lf 139104664576213)) (node (node (lf 7600842271574514024582) (lf 133053390143546) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 4094107701) (lf 123709622395033) (lf 3547567)) (node (node (lf 972861642219094152) (lf 16108044394) (lf 972861642219094152) (lf 972861642219094152)) (lf 1630403) (lf 123709823778976) (lf 3539279)) (node (lf 123705863954577) (lf 129207314768011) (lf 68726792478797) (lf 3359103))) (node (node (node (lf 2885902347) (lf 11678277678) (lf 2885902347) (lf 2885902347)) (lf 12685025453) (lf 8929206032956583854226) (lf 113643749955258445950812216)) (node (node (lf 5570224147) (lf 16241279043) (lf 5570224147) (lf 5570224147)) (lf 66524279119897) (lf 120960977551514) (lf 3473695)) (node (lf 120407194820755) (lf 1630279) (lf 2007269) (lf 3375457)) (node (lf 1384611) (lf 15906480331) (lf 1974503) (lf 13087408144))) (node (node (node (lf 42333143965709) (lf 1966115) (lf 42333143965709) (lf 42333143965709)) (lf 26941189365777) (lf 16443416725) (lf 14020102025498287898684)) (node (node (lf 46731190542357) (lf 123159932829786) (lf 46731190542357) (lf 46731190542357)) (lf 102816283967642) (lf 123709890977997) (lf 3244337)) (node (lf 18144022454287) (lf 5973352521) (lf 127008828350631) (lf 3309929)) (node (lf 11342766215) (lf 12322848423588720590862) (lf 132507057856689) (lf 102264782405656)))) (node (node (node (node (lf 1335435) (lf 14630469660) (lf 1335435) (lf 1335435)) (lf 32438747504683) (lf 132505178595529) (lf 68727597867123)) (node (node (lf 96216999387271) (lf 136351119769646) (lf 96216999387271) (lf 96216999387271)) (lf 11289668610479358230546) (lf 16711885013) (lf 8658034785)) (node (node (lf 1237127) (lf 1966309) (lf 1237127) (lf 1237127)) (lf 1432179320012783646) (lf 106390194929471084095537232) (lf 3342661)) (node (lf 18144022470673) (lf 58829174300683) (lf 59930564976683) (lf 3342709))) (node (node (node (lf 7305658333200028598407) (lf 113260301500446) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8633859947400709554314) (lf 63228026200147) (lf 9298276040563618513076)) (node (node (lf 44533509398537) (lf 13826023502) (lf 44533509398537) (lf 44533509398537)) (lf 12148170901) (lf 1794139) (lf 3244301)) (node (node (lf 17044376608779) (lf 16242311282) (lf 17044376608779) (lf 17044376608779)) (lf 696393) (lf 106994141370980030466244642) (lf 3227987)) (node (lf 15100813465) (lf 8634058123378647646346) (lf 139104396091627) (lf 3473791))) (node (node (node (lf 10403029131) (lf 1597603) (lf 10403029131) (lf 10403029131)) (lf 1433647) (lf 7852433491) (lf 16712106216)) (node (node (lf 82814444134824463330082835) (lf 16912449603) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11584834534455804051498) (lf 68725987057755) (lf 3195173)) (node (lf 120409073868947) (lf 12027736542807803314182) (lf 56631493189671) (lf 3490145)) (node (lf 1482921) (lf 14027432077) (lf 1925327) (lf 15369109520))) (node (node (node (lf 112161729912970) (lf 16643981347) (lf 112161729912970) (lf 112161729912970)) (lf 11879702697) (lf 14161600663) (lf 139104664395965)) (node (node (lf 17044108140563) (lf 16107913306) (lf 17044108140563) (lf 17044108140563)) (lf 33539064438813) (lf 139103322218709) (lf 3391797)) (node (lf 86441664369572614550798358) (lf 14027399367) (lf 66527500755017) (lf 3441003)) (node (lf 15503515783) (lf 14027448463) (lf 64329148555347) (lf 119856968712216)))) (node (node (node (node (lf 873787397950750854) (lf 15435874332) (lf 873787397950750854) (lf 873787397950750854)) (lf 58827026554891) (lf 132506252353741) (lf 68727329415221)) (node (node (lf 113811198697611) (lf 113262180548666) (lf 113811198697611) (lf 113811198697611)) (lf 133603213615283) (lf 15101272217) (lf 3227907)) (node (node (lf 84628054144109948558278664) (lf 16644874360) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1540256) (lf 106390194929471083827036192) (lf 3162443)) (node (lf 53328528793617) (lf 99740291233316286277107722) (lf 1630362445917274154) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 15369224222) (lf 84122371432583) (lf 84122371432583)) (lf 7315234859) (lf 14698586323) (lf 8121147507)) (node (node (lf 97317584773263) (lf 1876035) (lf 97317584773263) (lf 97317584773263)) (lf 1098981675319574676) (lf 12765570287955624935450) (lf 3424537)) (node (node (lf 50029725442067) (lf 138554706460786) (lf 50029725442067) (lf 50029725442067)) (lf 1745091) (lf 1876069) (lf 3359067)) (node (lf 352291) (lf 7315497035) (lf 139104396091597) (lf 3309953))) (node (node (node (lf 13624270987) (lf 15033172003) (lf 13624270987) (lf 13624270987)) (lf 11142112669538808283150) (lf 14564368595) (lf 2072701)) (node (node (lf 12013723795) (lf 13825253454) (lf 12013723795) (lf 12013723795)) (lf 103916399648939) (lf 68725718605853) (lf 3326245)) (node (lf 981886983952621714) (lf 13490512007) (lf 13208400238163494748198) (lf 3228003)) (node (lf 1876149) (lf 1695823) (lf 1695919) (lf 133050571571216))) (node (node (node (lf 43431850270727) (lf 102266258800686) (lf 43431850270727) (lf 43431850270727)) (lf 11879686289) (lf 14497136790) (lf 139104597278908)) (node (node (lf 87421443301511) (lf 15369764960) (lf 87421443301511) (lf 87421443301511)) (lf 68723570745373) (lf 1135030266232520908) (lf 3440955)) (node (lf 88521357615255) (lf 14564335817) (lf 136905372803303) (lf 3309933)) (node (lf 3825541159) (lf 936862535504150670) (lf 13651122103080490647602) (lf 126454038577176)))) (node (node (node (node (lf 10134560903) (lf 16643981340) (lf 10134560903) (lf 10134560903)) (lf 102815948431499) (lf 123709085524113) (lf 112434676557187076642734132)) (node (node (lf 6420178585566483398790) (lf 15369453626) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 8929061900174174208146) (lf 136904298930389) (lf 3416479)) (node (node (lf 88520954929289) (lf 16108011622) (lf 88520954929289) (lf 88520954929289)) (lf 581699) (lf 123709890896033) (lf 3359055)) (node (lf 53328528744465) (lf 120410282221707) (lf 15772442827) (lf 3391869))) (node (node (node (lf 900812294652502150) (lf 133051511095326) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315234829) (lf 16309248211) (lf 66528306077785)) (node (node (lf 1543675923) (lf 15704342595) (lf 1543675923) (lf 1543675923)) (lf 1458326) (lf 120410684874907) (lf 3522845)) (node (lf 50029859659795) (lf 1745101) (lf 958565) (lf 3490139)) (node (lf 1400995) (lf 7315628109) (lf 8855504637150434525356) (lf 86871082516496))) (node (node (node (lf 7453250302387237781643) (lf 15435874339) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11879702695) (lf 14832836821) (lf 68727329366109)) (node (node (lf 14161436819) (lf 16107814990) (lf 14161436819) (lf 14161436819)) (lf 846779546229620890) (lf 68725987057693) (lf 3440943)) (node (lf 85837127537679366701088780) (lf 8486430125394151096454) (lf 15638257831) (lf 3408231)) (node (lf 56628003266567) (lf 52232104534031) (lf 16175145169) (lf 86871619387416))) (node (node (node (lf 25840603750411) (lf 119858445107246) (lf 25840603750411) (lf 25840603750411)) (lf 16174686377) (lf 53332287332377) (lf 1056863)) (node (node (lf 10268893319) (lf 133055940280416) (lf 10268893319) (lf 10268893319)) (lf 139100906021045) (lf 6510338127) (lf 3162431)) (node (lf 720663361889681550) (lf 14564270217) (lf 136905372803241) (lf 3359091)) (node (lf 11879653543) (lf 53331750412361) (lf 134706483716275) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1249dc43f08e1 0x18e42a8493d86ee 0x1d763d4875c927f 0x1fda360c7a90d81) (w 0x121c3fd4941890e 0x27a4a1c93111fa 0x250447c494580aa 0x1e5c3ca49419246)) (q (w 0x25261bb84ac928f 0x1d2e3ca87970e95 0x5cc3cac6c10e8d 0x1aa43d386889297) (w 0x1e9e3d487a6929b 0x145c4a7c6890e8e 0x1bce3d486f292a3 0x155c3b1c6a30ec5))) (q (q (w 0x1e9e3d3879292a7 0x13024aac3a30981 0xf0c49e4957887e 0x256e35386ca92b3) (w 0xb0a4aec29b057d 0xa6c170495f83d6 0x23bc268881a92c3 0x25963d8868892c7)) (q (w 0x1b2c34486a70f65 0x1b843be86c692cf 0x25ae07682be92d3 0x247a4b6c14302e1) (w 0x1404418496f83d2 0x1414419497189fa 0x94a4b8c97111ce 0x209c4148973842a)))) (q (q (q (w 0x1b343cc86e892eb 0x622374c1c50522 0xddc23b4977821a 0xd540f8497986de) (w 0x15a423b497b805a 0x25fe4b4817092fb 0x260612182450ce9 0x194a4c1c1a9030d)) (q (w 0x1e843a44985893a 0x3ec0c349878f3e 0x209c07d81829313 0x2636354879c9317) (w 0x1c8a3a7c7510e9d 0x12a432a498f8efa 0x19562a18547122e 0x14a24c8c27f0635))) (q (q (w 0x1d443924993883a 0x26563ca85148e4b 0x1d1c39bc7a90e6d 0x266635286fa932f) (w 0x1b0c4cdc7a10de9 0x26664cc873e933b 0x21564588855002d 0x267e43a88d1002d)) (q (w 0x216642c88b5002d 0x212e44a884b002d 0xc6c4d0c247060d 0x1a7438749a3862e) (w 0xd124d2c6d70662 0x14a427884ef081a 0x1eb434449a78a4a 0x13c420385268f5b))))) (q (q (q (q (w 0x269c25384a1068a 0x13c427783448943 0x19e41248318894f 0xe6426349a9860a) (w 0x25446949ab89da 0x1a8c37049ad90aa 0x216404a88d48d47 0x56400681568dc3)) (q (w 0x566203834482af 0x26be008801502a5 0x130242ec85d002d 0x19ca4d8c3290656) (w 0x25644d9c5450a8e 0x26d627485270982 0xc62372c6a70dc9 0xd124dbc30504da))) (q (q (w 0x1e843cf49b989da 0x26f635286c89377 0x7624dfc20303b1 0x1a9437149c184da) (w 0xcc2352c6c904aa 0x151c33a49c38e0a 0x21d40ec49c58a8a 0x1a7436b48759236)) (q (w 0xe94263469d838a 0x271e04981848daf 0xb124e4c6210ca1 0x9bc4e049cb92fa) (w 0xc5412082e09383 0x18944df49cd85f6 0x6f432886530a8e 0xb8c02c82e0937f)))) (q (q (q (w 0x27462208472939f 0x274e04a809310f9 0x27560de81c10589 0x5340a4814510a9) (w 0x524049818893af 0xc9c195847893b3 0x14c06d801693b7 0x4340c38183057e)) (q (w 0x9d418a49dd8352 0x2786310860493bf 0x1d1c38fc7a90e3d 0x27963d0873893c7) (w 0x24ca4f3c68b1085 0x24ca4f4c9250aee 0x1b1a4f5c89104ea 0x27be1f389ed931e))) (q (q (w 0x27c6346868b1201 0x27ce419868f1081 0x194c15a820703b1 0x149a4fac2470ca2) (w 0x9e418c49f7878a 0x70415e49f9860a 0x19544fa89fb837a 0xc5c18d863d0952)) (q (w 0xab415e4655835e 0x27ec4e0825f13eb 0x27ee0ab805e9383 0x27f6413830b10ed) (w 0x27f418683091051 0x21f4283882693fb 0x28061d284c093ff 0x280e420850711c5)))))) (q (q (q (q (q (w 0x2816423887b002d 0x281e4ed89d5002d 0x214e4578853002d 0x282641f852d1075) (w 0x3aa505c52d11f5 0x4cc47342af855e 0x151c3014a0d9022 0x25a40b94a0f8a82)) (q (w 0x7c2508c30d04aa 0x4c440b4a13837a 0x1ec250ac8a11072 0x5ca364c6c90ea2) (w 0x1a3c49847b192ce 0xa4c1704a1791fa 0x151c3274a1985f2 0xa6415f4a1b8a86))) (q (q (w 0x135c47340f381e6 0x1daa50ec8111206 0x854169476b8f52 0x1e5c3c14a1f85e6) (w 0x17dc510c6f70f07 0x1ea63d4877e9447 0x1dfa512c4370689 0x289e332898d931a)) (q (w 0x28a60858105002d 0x239a515c5450b81 0x1a4a516c8d50a06 0xc3668a2f8f32) (w 0x84410b8a31838a 0x85e30788408423 0xf23c0c7a10f01 0x85c4214a3386fe)))) (q (q (q (w 0x1a543498002842f 0x1a5630785f88d27 0x1b7251ac14710b1 0x1bd637a8a378f42) (w 0xc5251cc45909f5 0x28f613f8a3b860e 0x223a51fc1cd039e 0x2382520c8a9042a)) (q (w 0x238a521c8ff09fe 0x240a522c90109fe 0x234a523c8e509fe 0x28b651684fd09fe) (w 0x1bf2207c40f0689 0x150429946a78d4e 0x1bcc3ce45338386 0x13fc280882e8dfb))) (q (q (w 0x235428388329493 0x18343394a499492 0x183417486769497 0x26e627589b8949b) (w 0x293e45a84ff115d 0x20f2528c4610c61 0xac433b4a5384ea 0x17d42d28a4a94ab)) (q (w 0x295e3be87709497 0xad43394a598df2 0xad43184a5b8cf2 0x165a52ec6790ce6) (w 0x29641694a5f842a 0x1e843b64a618b2e 0x216427f885294c7 0xb4c52c859494cb))))) (q (q (q (q (w 0x299e17e867694b3 0xb3a534c52d0b31 0x28dc3b64a6b8d4e 0x29b617e82e4946f) (w 0x29be44b84ff1135 0x26c37084fd1359 0x19e24d6ca2d07ae 0xcac2654a7188ca)) (q (w 0x13fc46d4a738652 0x1e643964a7591f2 0x1c5a53bc7050e5b 0x104c29147178f32) (w 0x26c04e8a0494f3 0x29ee10682e6813b 0xd1253ec287057d 0x11cc1a88a7f891a))) (q (q (w 0xd4423b4a8188f2 0xf742ab4a838926 0x1a843b687610b32 0x95c36e86df0d3e) (w 0x1a1c341852d042a 0x1a7e21f84ca87bb 0x1d82350c51d08e5 0x139c1a247618f2e)) (q (w 0xac01684788edb 0x2a1e22f8344950b 0x2a26013802d07ed 0xd12350c6a10989) (w 0x124c1a24a8b8732 0xd6c23c4a8d891a 0x2a462528344951f 0x17d2549c2870589)))) (q (q (q (w 0x11da354c6a90efe 0x1dfe1fb8407151a 0x296254ac4e50ed9 0x292c2c94a598d0e) (w 0x15b4306864c9497 0x2a662b68652952f 0x56254dc2070ca5 0x2441fb4159881a)) (q (w 0x36c15f4091882a 0x2a760818183081b 0x1f8e3f587e3002d 0x23a23f5c3ed08e1) (w 0xc6a54fc8d90a06 0x2a860e781d3050a 0xcc40018a2f0e09 0x38c01a80310e0b))) (q (q (w 0x66408c811b01ce 0x17542e88530945f 0x19bc15a86349547 0x71e0e38016954b) (w 0x4344ed89d513b9 0x277620e834493ab 0xb0a553c10d0305 0x42c4c18aa9804e)) (q (w 0xa6c16249d593aa 0x14a41e585249557 0xebc1f589f6955b 0x40c0c143eb8b9e) (w 0xb9a557c14713ef 0x7c415e4ab18536 0x91c18b41f1839e 0x2ad617d82e49567))))))) (q (q (q (q (q (q (w 0xc6a4d2c9a50389 0x5f41614ab39566 0xddc292417d804e 0x11843394ab78a4e) (w 0x105c2ed83451573 0x14c62a085309577 0x2af646e84ff11f5 0x2afe43e84ff1101)) (q (w 0x13d627a833f09ed 0x60a27bc095030d 0xe742634ac18352 0x11943014ac389da) (w 0x10f621e84c5158b 0x19da563c2291561 0x1e542894ac989d2 0x1334566c16f1597))) (q (q (w 0x1312567c4c10256 0x182a568c4cb078a 0x1e843614ad38536 0xb444ce817095ab) (w 0x6c420c852695af 0x1a243d3864695b3 0x2b6e31b860f0f4f 0x1eaa56ec94f0a25)) (q (w 0x2b7e34484b313ca 0x2b8601982c90235 0x2b8e1c3838d0e09 0xeb2572c24d0ce5) (w 0x2b9e26284c100b6 0x2ba615886010c61 0xfa2e0c3d10b81 0x5ba011c02306ea)))) (q (q (q (w 0x1ce2575c1430616 0x12dc5758ad595aa 0x127c5484aed8286 0x277620b89dc9523) (w 0x2bbe1c58133096d 0x1dc63b8877d0e79 0x2bc61c585990966 0x2bce15882b505c1)) (q (w 0x100c0b887950a2d 0x4c40b74af580f6 0x63c3ee4af78616 0xd6423c4af98f76) (w 0x2bee26784b686b3 0x2bf625a89970a25 0x1b2634486c902e1 0x181257fc29b10ed))) (q (q (w 0x27b40b94b018536 0x66c4034b0387ca 0x2c1e1ff8516960b 0x144a4b3c96702dd) (w 0x9f418d4b09890e 0x2c362668adc9617 0x1f92587c1ff1425 0x1d242894b11832a)) (q (w 0x2c563d586889627 0x201a58bc4df15b9 0x1e8458a4b1989a2 0x79c161479f8f3e) (w 0x2c762678adc9637 0xb0a387c70f0661 0x6bc2504b1f83b6 0x2c862bf864e8943))))) (q (q (q (q (w 0xb54591c6a70f65 0x6ac18d4b258d12 0x2ca61798806964f 0xb42595c10f08e5) (w 0xb8443b4b2d85e6 0xc52597c2e905e6 0xd7c2384b3184fe 0x1e540b84b339656)) (q (w 0x2cde24a8650966b 0x27f259cc4950a45 0xac5094b3b8352 0x27f259ec2bd057e) (w 0x265c28a4b3f8536 0x2d0e22d86509683 0x148a5a2c5c51115 0xd145a3c3d1079a))) (q (q (w 0xd145488b429693 0x2d360d488269697 0x1f0c5a7c2830635 0x2d4e0c5819716a3) (w 0xafa5aac651111d 0x15ec3294b5781b2 0x189414a860496b3 0x1c26384833096b7)) (q (w 0x19325aec5770c99 0x43c1614b5f88b6 0x19ca5b1ca8516c3 0x2c444134b658c42) (w 0x5c51480f51623 0xb5207ac87b108e 0x29f416a48478286 0x2d9e01682c29453)))) (q (q (q (w 0x14a25b4c191100d 0x6a42924b6b8352 0x2dae5b583cb16db 0x13025b7c5a10c15) (w 0x161a5b8c39d09ce 0x2dd63298b738406 0x2dde328860d0cc9 0xcc25bcc143096d)) (q (w 0x14ac301470d8e1a 0x182c158863496f7 0x40415f4b7d8c06 0x1a225c0c29b16ff) (w 0x7e42ba4b838f5e 0x2cca0fcc5510aae 0x278c28a4b85892a 0x18943284b8787ca))) (q (q (w 0x76c07682c29713 0x2e3614187c29717 0xcc25c7c133100d 0x1d4439f4a7794ee) (w 0x2e4654886508e7f 0x132a5c9c45f0981 0x2c8c3444b9582a2 0x69408481869647)) (q (w 0x2e6659182d0972f 0x133426786731121 0x253e4a785149737 0x61a5cec4a70ce5) (w 0xafa5cfc18300a6 0x1ec3d84ba188d6 0x2e9606f82be9747 0x2dac59f4ba781b2)))))) (q (q (q (q (q (w 0x2eae5b588269753 0x1ce425a8bad8266 0x2ea434487ab0f42 0xafa39cc807099a) (w 0x1ec0b847ab821a 0x201c5d8c133175f 0x1c0c3658b6b104e 0x62c34487c30f66)) (q (w 0x148c2928ba90832 0xf9a365c6390a06 0x1df423b8723068e 0x1a243d887af01da) (w 0xbf433c472380f6 0x1ec4f781708f5f 0x2ece03d87c293df 0xaba299c32d0a65))) (q (q (w 0x70c29840d381a6 0xa7e0e0829e855f 0x18ca298c5470c61 0x70c29a46318a8e) (w 0x111e19584468a6b 0x8b2115c1bf0455 0x6fc118422d837e 0x8be0df822e8463)) (q (w 0xd7a1d5c3290755 0x151c317435f864e 0x18ce2a386348c5f 0x16fa1d7c329075d) (w 0xca41d645bf8a8a 0xea619483a8875b 0x25621d8c3290761 0x150c2c246358652)))) (q (q (q (w 0x161e2a185868b0b 0x16222e1c5450b85 0x26b44b845898a86 0x27604a809c92b3) (w 0x2a8a4b8c54714a1 0x151c57449ad8386 0x2a8e2328aa494a3 0x15ca4bdc1bd12f5)) (q (w 0x14fc30e45738a76 0xd3e18f834e8c3b 0xe521cbc321072d 0xc841c943958642) (w 0x86e0db821a8727 0x187a2bac53b0ae9 0x14fc30d461f8a7e 0xa460dc82908c37))) (q (q (w 0x16b2147c1b9051d 0x14f42d545ad8a7a 0x10ce19184328b57 0x78221ac3230869) (w 0xc7c1a641e1836a 0x14be0dd852e869b 0x2c6a552c50515d5 0x13f457d4ae981fa)) (q (w 0x1ba60dc86e895d7 0x25d20e5c1cb03e1 0x276c54041f193fa 0x8460db821092eb) (w 0x2aea540c32115c5 0x141c57a4abb8a36 0x2bd627e8b1c95c7 0x27ba57dc4fd15f9))))) (q (q (q (q (w 0x64c55249ef8a0e 0x1a6634c800295fb 0xa34dc69b0005 0x1aac00e40038d2e) (w 0x136356804c803b 0x712067c6b3019d 0x1b3c0e246978d9a 0x1ab636881c48d57)) (q (w 0x712359c6d30389 0x1bbc15541c58daa 0xaae37882aa8d9b 0xcc2187c6ff061d) (w 0x1c2c19846cf8e0e 0xdb638a836c8663 0x1a2222ac73308a9 0x1ed434846898f66))) (q (q (w 0x1b4e3db86908da3 0x1aea348c7b90d21 0x1e8402646bb8f42 0x33e3d080ce809b) (w 0x1ada366c7a10d99 0x1e5c00e46b78f2e 0x1ac63be86b0803b 0x1afa35ec7510d79)) (q (w 0x1c0c15546bf8e06 0x1b563cc87548557 0x1c62187c799061d 0x1e6c35546ef8f36) (w 0x1b3e3cd86ce8d57 0x1cba378c7910ead 0x1e4400146ff8f22 0x1ab63c886ac8007)))) (q (q (q (w 0x1aca381c7910e11 0x1dec19846b38ef6 0x1c1e3a2871c8663 0x1c3234cc7450d31) (w 0x1c0437647098e8a 0x1a6e380869a8ddb 0x5a0dec1bd002d 0x6fc00b41c38386)) (q (w 0x7060e08016837f 0x5a0e4c1c9002d 0x218400b4701904a 0x1c3643680168e17) (w 0x5a38ac869002d 0x21c400b4719900a 0x1cbe43280168e3b 0x76200bc7c1002d))) (q (q (w 0x3c0ec40098012 0x4e00981d8801f 0x14ba0ecc84f03b1 0x2172297c539064a) (w 0xcb415747339172 0x14d62a085348e8b 0x29423a8c5411359 0x151c551475588b6)) (q (w 0x70e19681c28eaf 0x1c020ecc8b903b1 0x22f43854701905a 0x1c36464870c8e17) (w 0x1c6238ac8c50e29 0x233438e47199016 0x1cbe460872e8e3b 0x287a00bc7c7002d)))))))) (q (q (q (q (q (q (q (w 0xca41f5477b8612 0x1df62828aec87d7 0x2b8a3c8c41d1575 0x1a3457a4797832e) (w 0x1e6e14d8b3a8f33 0x148c23883ed1665 0xabc301846108ca 0xd1421c8b4510f6)) (q (w 0x1c823d0c87b110a 0x4ec59647b393ca 0x1ede0868b3e8f6b 0x2d1443d82af0c05) (w 0x274014835e8f73 0xa743db818708f2 0xabc304879b167e 0x1812304cb4510f6))) (q (q (w 0x2ea430247b781be 0x60c14d815a8f83 0x18143cd8b3f173e 0xabc3db87c108d6) (w 0x2d143d0860910f6 0x3c00481c08c13 0x1f0620b888a8f6f 0x266c3e3c7b5100d)) (q (w 0x2d32402c639162a 0xfac3bf480b8a0a 0x21f441384f7013a 0x221443d85030a0a) (w 0xf34293409d90fe 0x201444884f1173a 0x11ac04e829b10ee 0x221443d8aad08d2)))) (q (q (q (w 0x27606f828710fe 0x18e43e087390a45 0x1ce62828baa89ef 0x21f227bc42d09ee) (w 0x1cc1c2838b07ee 0x2d340a181710972 0x26f439f829b10ee 0x1484405818b12ca)) (q (w 0x181404e84f708d2 0x2d14444887b055e 0x18e4304887f0f42 0x2763dc842d110e) (w 0x133425a813b100d 0x2cdc04e888e88d3 0x222c2db8b9c813b 0x221443d868b1122))) (q (q (w 0x1e8404e8b5509ef 0x27427b888f092a 0x1b2c43e409d8f42 0x2df42788523080e) (w 0x223c19f88850c16 0x1e84443887b055e 0x101c2ec44f7968a 0x1e6c2938609882e)) (q (w 0x15b418885e88d97 0x140c4a687930c8a 0x16dc33c85c910fa 0x1b2c3e085271116) (w 0x22143058b7d09e2 0x1e8419f887b055e 0x223c31c860d168a 0x27427b847b110e))))) (q (q (q (q (w 0x15c44d244f790fe 0xa6c18345718ade 0x18943cd8ab3062e 0x1ed457f46cb8c42) (w 0x224443f87a50d4e 0x182c36582870c42 0x27427b887b055e 0xbcc57f46cb968a)) (q (w 0x133440386cb0cca 0x13dc31088910c1a 0x21ec157860b013a 0x101c59946cb968a) (w 0x1e8443d86cb0a46 0x199227bc4f7092a 0x8ba365c4cd1652 0xb8c17081d300b2))) (q (q (w 0x129c3ab86330eff 0x1e6e5d688068f27 0x1ee6171805902a9 0x19941748b6b165e) (w 0x1e6c25a87370f3a 0x201c4488b570f37 0x2cec29184cd094e 0x21fc442887b155a)) (q (w 0x1a1c300842d0c1a 0x1e8404e84f70c12 0x90c1174805968a 0x3406e82e705c6) (w 0x18045d088049017 0x1e4a402c09d09ee 0x222a3c9c87b110a 0x213e43e88258b92)))) (q (q (q (w 0x1b2c3ce894d0a06 0x129c448879310ee 0x21fc19f888510f6 0x18e4300860d168a) (w 0x148a3c9c887111e 0x2d143c986098c12 0x1e84402809d09ee 0x21fc405879a8f27)) (q (w 0x201c2668891085a 0x11a23cdc87f0e72 0x1b2c3ce87370e72 0x10b443f879b10ee) (w 0x1e4c31086091122 0x18043068b450f42 0x2e82234c09d09ee 0x27423484f70c02))) (q (q (w 0x50c03d8ad688d3 0xbf4413887d10ee 0x6a414385c905d2 0x182c33c87c30316) (w 0x16dc56c84170a4e 0x1a2c448888b09e2 0x1e8443d82af111e 0x13de340867f168a)) (q (w 0x2d1443d82af15a5 0x2bdc07684728c13 0x163c33446cb8cfe 0x27944dd82d3096e) (w 0x1b2c413458f9336 0x1b2e5568b6b0316 0x1b0c365851d1345 0x201c09d82f30b1e)))))) (q (q (q (q (q (w 0x19fc3068889099a 0x2ce443b88910d02 0x188444584170c12 0x1e845a284f70c4a) (w 0x163e56a817089ef 0x50c1c5807b0972 0xbf4413887d10ee 0x62c0d487c30b92)) (q (w 0x105c2938ad90cf2 0x224444584f10b6e 0x1a0433f888f0d16 0x4cc03d858e8c13) (w 0x209c25988070f86 0x2dac266818b0362 0x125459c838b155a 0x222443f85c910fa))) (q (q (w 0x18244458417085a 0x19fc34084f7085a 0x2d14444809d08d2 0x54a04ec87f0f42) (w 0x2df433c82d90352 0x2ce430580db110a 0xe7c1e383c30a4e 0x21ec1578ad10982)) (q (w 0x2d1421f84e7067e 0x2b1204ec7a1013a 0x116c305446988b2 0x27b40b844f78c0a) (w 0x222a365c3e90c13 0x9342df47398b8e 0x188c5ae47938cee 0x108c5d983e48f37)))) (q (q (q (w 0x135c57747a187f2 0x27639c809c900b 0x2a9a42ec2e9062d 0x7bc16148618256) (w 0x8ba434c10910cb 0xb8c17382fb00aa 0x4c0048a0490db 0x10b43034871801e)) (q (w 0xf9245ec2871173 0x18265c7807b0c12 0x56a4d6c10d08ed 0x1bf41694a1f800e) (w 0x40c15f46fd8cce 0x43c5024a51853a 0x4042394aa3820e 0x2b160ff82bc9577))) (q (q (w 0x223a56bc35d08f1 0xba418c4ae3892a 0x1dc1a583e695db 0x2bd62188a8080ef) (w 0x2bfe28184b5096e 0x222c22c85c91665 0x21ec442834508be 0x2c7642e86649637)) (q (w 0x12d258dc7391635 0x17c425a4b3b95aa 0x28122f8c6650f6a 0x5bc4134b4d8206) (w 0x2d7658d852496ab 0x11da5c7c2650629 0xa1c4b54b9d81da 0x2ea630685f492d7))))) (q (q (q (q (w 0x29fa3b4c69b0ed1 0x29fe5ae887b110a 0xf8c41383471359 0x17d43c2898f0f42) (w 0x116c33988910c1e 0x2ccc1c5852d085a 0x171c2ed8889110e 0x223431b887b0b8a)) (q (w 0xfe453c887d013a 0x1ec36447858a46 0x6a440388270266 0xd123d0c18b0c6e) (w 0x2c6c43d88850f0a 0x22141a2888b091a 0x11c23c2c88f10f6 0x10a421b84c107e2))) (q (q (w 0xd1429281b10a46 0x26b658d887b110a 0x26b25aec08d030d 0x21ec4428345091a) (w 0x2cca4d6c78510fe 0x21ec53c8bab886e 0xd144d6848d0b8e 0x21fc58d887b110a)) (q (w 0x35450247858f0a 0x131402d84731656 0x29e621b89ad8982 0x21fc2828b6d104d) (w 0xd143c2848d14f2 0x1e1658d887b110a 0x201c4138131175d 0x62c0d881a90f86)))) (q (q (q (w 0xc5c123828496db 0x51c5024bad8636 0xbec18c4bb38296 0x116c5c24bb584f2) (w 0x10a42e385df0c9a 0x22141a2849f0a46 0x11c25dbc1b110f6 0x2edc29183ed1696)) (q (w 0x22141a2849f1636 0x1e1653f878510f6 0x19ca53fc12b02dd 0x19ca3c9c62b0f26) (w 0x10b42394b1b8c56 0x135c09d85f09697 0x4cc26b84b48be3 0x2ccc5d38446976f))) (q (q (w 0x1e1419f809d0e72 0x2ec43e14bb990f6 0xad42984bb1904e 0x2ef614382e29777) (w 0x19941068287165d 0x1e0c3ce85990bee 0x1cf439d873714ae 0x12dc43088268e77)) (q (w 0x14b41c5873b15de 0x171c2e288871112 0x21f426688071116 0x223c446860f0c6e) (w 0x1cec3e085268e77 0x1cee04e878510fe 0x13c429383cd14b9 0x274442873b1122))))))) (q (q (q (q (q (q (w 0x11e239dc785067e 0x2eec33c47c1868e 0x10b423848618ce6 0xfa25ddc347165f) (w 0x8dc2d64bbf80e6 0x17a211bc5990b26 0x22144384bc18506 0x10d25e1c30310e3)) (q (w 0x171c4434bc594ee 0x22225e4c639178f 0xe2c2594bcb8b8a 0x2ccc444842d179b) (w 0x2f3e58a85c513ca 0x21ec2e388870c72 0x2f46447887d1632 0x2f4e30185c7055d))) (q (q (w 0x2f4643f8bd11115 0x2f1a56fc38b15bd 0xe2c2d285930a5a 0x15ca5e3c5af1112) (w 0x17bc3d3864503fa 0x18dc3d689470a5a 0x1c0c3b28775046e 0xe2c56f842f0d9e)) (q (w 0x15ce31b8b1514c6 0x143c1ff83fb1796 0x2f4444045ef8e9e 0x2f4607d84728f4f) (w 0x59e5e88167104d 0x10b425b83e50a2a 0x2b7c4f287250e9e 0x2f561c58b1512ca)))) (q (q (q (w 0x1de25ebc63712c9 0x17bc5eb47798d3a 0x2ae22f7c8791106 0x17bc4404ab988be) (w 0x164a2f7c47b111e 0xe2c58a8a6316f6 0xd1431384571792 0x16945a285b71112)) (q (w 0x2dee447888510f6 0x11e40c08347177d 0x2b7c25b842d0256 0x3ec2e288890716) (w 0x27943928b69104e 0x2f2458a896515ba 0x2ae4256847b111e 0x22042f7888d16f6))) (q (q (w 0x1e9c445889110fa 0x2ae4430418190fe 0x220458c81808bdf 0xfec2b9418190fe) (w 0x21822b9c50f07fe 0x36422347a789e6 0x1e9a5bdc47708e2 0x6042d783390676)) (q (w 0x2c720c0c5091122 0x17ac0c087a78c1e 0x223c31b8b151376 0x199411e85aa8303) (w 0xf5c0c045ab8cc2 0x2bfa0c0c8891116 0x4cc4b381710036 0x1f0c0d08807104e))))) (q (q (q (q (w 0x220c0c585150806 0x14b411b4b1d908a 0x298c44585c7110e 0x1e9c4478637162a) (w 0x18dc1c58b151376 0xfec3818775111e 0x1f9458e818117aa 0x11ec241847d090e)) (q (w 0x18dc25788791106 0x2f5c3a7873f137a 0x16a40e24181911e 0x198433282a703fa) (w 0x183c56d87090c8a 0x222456f8573085e 0x143c1ff83fb0b8a 0x1d3c4a389bb0302))) (q (q (w 0x220c5eb87ad162a 0x223c31b884510f2 0xa0c18c41819116 0x8de5e3889083fb) (w 0xcec55c845b1665 0x8dc2e38a5d0ce6 0x17ac1eb888510f6 0x18dc58a8a631122)) (q (w 0x60426784cd111e 0x40423b41819116 0x4fc3988434846f 0x2f4425b8331104e) (w 0x2f5421689e507f6 0x220c1c58adf162a 0x121c3f28bcb10f2 0x222c23d848308fa)))) (q (q (q (w 0x223c5e4888f0302 0x16dc448413f9116 0x112422783450cc2 0xa9e2d2888510f6) (w 0x1f941f4849b02cd 0x171c4438b050a96 0x2f1422782a70c8a 0x143c06583ff07f6)) (q (w 0x1c943a784b70b26 0x251c4f28a631376 0x2c544b28add085a 0x22241c58adf0f5a) (w 0x21e444185a50b8a 0x19142b68bc082cf 0x100c5e287c3089e 0x32c1fc83ff07f6))) (q (q (w 0x27943a784b70a1e 0x1eb458a8965128e 0x2d14444838b15be 0x223c43c888302ce) (w 0x32e445813f0302 0x222c0658bc9111d 0xaa430e40cb9632 0x10e4301413f8c92)) (q (w 0x4fc32241678c4e 0x6063148604827f 0x171457342a7852a 0x21ec430833f0553) (w 0x126e5c685e8889f 0x152e0c5819d16a1 0x113c339845b10c1 0xc0c13e8870889f)))))) (q (q (q (q (q (w 0x1f0c4d483170636 0x138a2b9c18b033a 0x201a271c7030e86 0x29f42fc45738ae6) (w 0x17d406684328c3b 0x137c40344338bee 0xd5c01c802e8c8b 0x209c5d9810b011a)) (q (w 0x1f0c2ab817103b6 0x145c20183d907b6 0x131c271812b0a96 0x164c30883850712) (w 0x171c443852d0bea 0x10b421b834506c2 0x16bc2db888915ce 0x221443d844f0b4a))) (q (q (w 0x223c1eb88791106 0x1d84344895b099a 0x2c5453187ad0f06 0x191444889650e9e) (w 0xbe2f580cb10fe 0x222a01cc4db100d 0x16dc5e0402f805e 0x4fc2b685c515ce)) (q (w 0x220c43d87090f1a 0x224443f84cd10f2 0x100c44587c30072 0xf5c1fc83ff07f6) (w 0x21fc446843f111e 0x42c07f8b108073 0xd1c23c80f581ea 0x16c01c851707c6)))) (q (q (q (w 0x10fc26084c5070a 0x1d3c322802f111a 0x1eb44b289470e4a 0xbe065887f099a) (w 0xb0201cc10f15ad 0x41c30584790ace 0x16c01c8a0501b6 0x223421f84c1098a)) (q (w 0xbc31c8637110e 0x32c43f84cd111e 0x3b407d8b54805f 0x3fe39c888681f7) (w 0x3ec49f834708ed 0x131c2fa812b0c7e 0x164c5738385085a 0x29e443085a50b6e))) (q (q (w 0x17ac23d888f10f6 0x256c43f88890a5a 0x1eb43c187610d12 0x2d144458b1514c6) (w 0xf5c322889101fe 0x1f9428580cb099a 0x3ee447802f090e 0x3ea09fc43f1359)) (q (w 0x11ec09f888d0c6e 0x21fc44784cd005e 0x152c403402f8196 0xb063358bc081f7) (w 0x2b721edc35508e1 0x113e017888b01f6 0x138e33289870a25 0x223c2278bc91115))))) (q (q (q (q (w 0x142e23d8aba889f 0x152e38487770b55 0x14542b3c18b062d 0x220c2c5854b07f6) (w 0xba423e848310f2 0x10ca2a5c60f0cca 0x222429685a714ee 0x26ec3a786610a96)) (q (w 0x1eb458a89650f06 0x223430785c7110e 0x11f424188791106 0x152e21f8aba88fb) (w 0x21fc23d802f08fa 0x113c24387e50196 0x142c3f2402f911e 0xd1c11b447d890e))) (q (q (w 0x10b42fa863f0aa2 0x121c3f2847b08fa 0x1e0c2e388870a5a 0x171444487ad0ec2) (w 0x8de447844f111a 0x1ec4335807b0935 0x171415781910c06 0xdcc4138355100e)) (q (w 0x2f444dc80ed06de 0x10fc09f847308e2 0x21ec0178891046e 0x32c43f847b110a) (w 0x223c22784870fca 0x152c446402f9116 0x121c3f2802f0c6e 0x32c43f844f08f6)))) (q (q (q (w 0x34c093402f911e 0x8de14d86068197 0x11da1aec35d08ed 0xd5c1a2444f86ae) (w 0x11f64ca816e86af 0xa5e31482970c09 0x21c2285c9dd0a4d 0x37c405454b8526)) (q (w 0xbec11082e48b57 0x142c24685248c23 0x107420b87848c7f 0xdbc5bd46498a46) (w 0x124c4c947438676 0x3b45a5473b8e76 0x2ee427386488eeb 0x10b42fc47a78f0a))) (q (q (w 0x4ac14384c51017 0x26f40768baf057e 0x1eb44b287b10f06 0x2244446860f0c6e) (w 0x209c03d818b111e 0x21ec442863f0352 0x21fa49fc02f1102 0x2b643e1893f0f42)) (q (w 0x2234442887b0c7e 0xbc4408785111e 0x139c28e873a927f 0xf5c3c287a7127e) (w 0x202a39dc02f1102 0xb8c23987a7850e 0x2ebc17488770256 0x26f4076866516da))))))))) (q (q (q (q (q (q (q (q (w 0x25943d887831376 0x1f0c03d87ad162a 0x62c0d481b1104e 0x124c3248993099a) (w 0x18dc01788810e76 0x223c448888d0c1e 0x1d0c294473b9116 0x124c4c9888a8e87)) (q (w 0x220439d880b813a 0x27945db493f805e 0x11c45d7842d0d86 0x148c43f836f0266) (w 0xdbe04e8493027e 0x11c41aa8b45055d 0xdbc27c843f16fa 0x6c440388270f86))) (q (q (w 0x124c49f818b0352 0x1cec04e83390676 0x2204442887b1122 0xcfc430436f805e) (w 0x149c3c2873b879a 0x124c3a1493f956e 0x21ec49f84a709d2 0xbc440836f110a)) (q (w 0x209c5d787c28e87 0x4ac4de81a90362 0x21841e384c712ca 0x18dc017888106de) (w 0x1d0c0c5888f111a 0x16dc430493f867e 0x6a40d88bb0928f 0x21fc5eb89bd100e)))) (q (q (q (w 0xbc4408785127e 0x1d0c0c5888f111a 0x6a43918826927f 0x223c44686370e47) (w 0x1f0c1fc87430316 0x24fc2498523083e 0x2a0249fc02f1102 0x5bc217843101e2)) (q (w 0x1f9409984b5096e 0x220c0d381ad104e 0x1f0a0d3c18b108a 0x26f439f81a70f42) (w 0xd84403887f17ae 0x24fc26684a709d2 0xdbc442887b0e86 0x223c446802f1102))) (q (q (w 0x6b614d82bc834f 0xbc440880b034d 0x124c09f81a68e87 0xbc44081a7013a) (w 0x107c39187c2827f 0x69c04e852307f2 0x1d0c0c5802f1102 0x1e864f683e48e47)) (q (w 0x222403d838b1605 0x4342e687c3104e 0x11dc1fc841f01da 0x18e444383550a46) (w 0x69c04e888f0e46 0x1d0c0c5802f1102 0x274249813f10fe 0x4fe0d3802f1102))))) (q (q (q (q (w 0xbc44081a90e85 0x259c3ba84b48e47 0x279439188270266 0x1474266818b162a) (w 0x4fc274887f100e 0xdbc01788810e86 0x4cc59d816e8e47 0x10b4076810d104e)) (q (w 0x221c1aa847108ee 0x27444787230c72 0x1474266818b034e 0x13a443f88070e86) (w 0xdbc0178881027e 0x21c0cf87c2805f 0x262c0c280f50fca 0x3d60c588270306))) (q (q (w 0x2d3a09fc65f0b25 0x222c20187c3034a 0x25943a786450a2a 0x209c39c88870c76) (w 0x21c5a641a79122 0x6940c18185004a 0x22321b7c4030f86 0x2eca0d3c881034e)) (q (w 0x4340c181871552 0x21fc0d3818b104e 0x197e2db8672834f 0x131c21683851495) (w 0x2345cb4723898a 0x1e0c53187231766 0x18ec29687ad162a 0x222c3e185c7110e)))) (q (q (q (w 0x2eca3a1c8890806 0x11ec28b477590d2 0x28144c7835d0e9a 0xe14039805707ca) (w 0x131426381890882 0x1d3643f810d0eea 0x424162802d08ed 0x29342fb4775850e)) (q (w 0x11ec43b877505a2 0x145c095814d1766 0x266c531874f0e46 0x1eb458a89650f06) (w 0x1d34443863b0a5a 0x21fc444888d0e86 0x209c44081a70ae6 0x1dd459641a7968a))) (q (q (w 0x5345d98877100e 0x2b741b7847b0256 0x2c544cd88910a2a 0xdbe31d89650e9e) (w 0xdbc07dc0fb1115 0x13344138739110e 0xd5424c847686df 0x19322b9c02f021a)) (q (w 0x222c3e1857d0582 0x2b741fc840308f6 0x1d3c01784cd0a2a 0x18ec07d82c192ca) (w 0xdbc4dc8573110e 0x2234442887b034e 0x3ee43f88271102 0x69e24c848f0689)))))) (q (q (q (q (q (w 0x194a1aec10f06b9 0x128c1a2436f8aee 0xf2c49e448f8956 0x15f432944a388be) (w 0x1d0e2bc86528ae7 0x19423a6c13105a5 0x1d0c1a247758c62 0x11dc2b082c29017)) (q (w 0x222a49ec1010ca6 0x1f9249fc02f06de 0x1a4a4c3c195093a 0x1ec44b380c90102) (w 0x18544e18b691317 0x3b42fa85fb0766 0x29e423b842d068a 0xd1c1a5834908e2))) (q (q (w 0x15cc329856d0aa2 0x21e4441888510f6 0x14b4448802f108a 0x18ec3d687830ec2) (w 0x22344408739110e 0x4fc21949ad9112 0x1d9c39681f907b2 0xfec26c87091386)) (q (w 0x14b428b8add07fe 0x1e0c3b0894d0e8e 0x18ec58a8a630f5a 0x222c4d6847b16a6) (w 0x220c4488739110e 0x2234017863d10f2 0x222407d888110fe 0x2a642a8413f968a)))) (q (q (q (w 0x17d454b855087f7 0x11cc23b842d068e 0x1c8c095896701da 0x1eb43c18761005e) (w 0x2da42968b1514c6 0x222c017836f110e 0x3ec5a28889027e 0x10ce440888d10fe)) (q (w 0x2234219863b01fd 0x1d9e316864e8867 0xffc34d844d0e1d 0x3c407780810bea) (w 0x5c4306851715ba 0x220c3398b6912ce 0x25343a3884510f2 0x1eb43c18965137a))) (q (q (w 0x2042db888a8103 0x1c8c1d987e50256 0x1e0c53181a7093a 0x18ec29687ad162a) (w 0x10cc23d8739110e 0x22340178885027e 0x21ec07d888110fe 0x262a040cb451112)) (q (w 0xd1c1a5847701da 0xecc1ff85511386 0xd1428a86150ada 0x6442fa85fb0ca6) (w 0x2ccc403842d08b2 0x1d1c3b087830ae6 0x14b4445894d0f5a 0x21ec49f88870c76))))) (q (q (q (q (w 0x211443c8883110a 0x2224446802f07ae 0x2b7209fc891099a 0x1ce4443863b130e) (w 0x2234017813f08f6 0x69c3a1413f899a 0x644160863b110e 0x4fc4dc84ed100e)) (q (w 0x221443d8b450102 0x220443f888d005e 0xc0433c408181f6 0x160c32940fb8b66) (w 0xb062e68532827f 0x10ce04086491115 0x139c3c285731115 0xbc040887f0866))) (q (q (w 0x1eb43c185f48867 0xbc24a84328c93 0xad431840818102 0x1c8e2bf86528867) (w 0x1d0e19d833f0f09 0x1e162c381cf0c61 0xba43cc62d0ca1 0x15dc44549878ca6)) (q (w 0x2b7a4d6c02f1317 0x15441a38b19165e 0x1d844d688870a5a 0x2d14444888d0f5a) (w 0x292e2b688810102 0x18ec526c98b110d 0x261c017888d1496 0xfec1a38b7a9497)))) (q (q (q (w 0x18ec29687ad0ec2 0x2234257893f110e 0xbc0408b451112 0x2bd21fdca4b0e86) (w 0x7a42a5493f885e 0x88455182c3057e 0x2c14289454b8452 0x25343a388811632)) (q (w 0x221c31d849d0fca 0x2234040847b0e72 0x126a040c3fb005e 0x20224dc19f07f2) (w 0x20601783fb092a 0x2d921fdc4450c15 0x1a9c3e344459372 0xa6c25988770e82))) (q (q (w 0x180c302842d050e 0x21ec5268549055e 0x133c325838b0102 0x16623e3c02f1112) (w 0x12dc332854d059a 0x1cdc3b589bb07c6 0x143c3a387490e3e 0xba166c4cf0716)) (q (w 0x9ec2f443e38c9e 0x50c07a427b8b76 0x1d3c25b85130256 0x19843ce87a30e6e) (w 0x21c414085e90b4a 0xfe420187c304f6 0xe2c267888b059a 0x2b4c14d8ba0859b))))))) (q (q (q (q (q (q (w 0x183431282cd10ee 0x22140d3808107c6 0x11ec01780ff10f6 0x21ec07f8549055e) (w 0x2d1444887c71112 0x2c1458942cd9102 0x10b423d84b313ca 0x2e6c2db85d887c7)) (q (w 0xabc30183e30cc3 0xe2c1eb887b0a92 0x12743f280ff1112 0x1884442887b034e) (w 0x2d141668081005e 0x194401740ff9102 0x2ccc3008b3c859b 0x15dc2bf857d059a))) (q (q (w 0x2041eb887b1116 0x3fe07f8987005e 0x180c4458577055d 0xb42166c87b0c96) (w 0x143c3a986a71652 0xf1c26043e38256 0x9ec43847a387a2 0x100c2f487c30502)) (q (w 0xa6c43b83e307f2 0x171c157860b050e 0xb344458bd30c4a 0x69c3d18ad108f6) (w 0x10fc43d8885005e 0x13b45b242818102 0x1e8c140889107c7 0x221443d843f034e)))) (q (q (q (w 0x2d144408081005e 0x2242140c0ff10fe 0x1f1e14088810c8a 0x261e21f87a3034d) (w 0xa0426687c716ca 0x21fc017888510f6 0x2cca140c08101fe 0xf5c43d83731316)) (q (w 0xf2c1a247c788e2 0x10fc3e386529317 0x292e14d82e28f8f 0xa0401787c70101) (w 0x3d207fc0ff10fe 0x1cfc0ca8aeb0256 0x22241c589650f32 0xbc24e87e50b8a))) (q (q (w 0x11ec07f88811116 0x143c24d888a81eb 0x1d1c3228add059a 0x261c5a287e5129a) (w 0x221443d843f093a 0x11ec07f8881005e 0x224404080f510fe 0x201c0cd8adc81eb)) (q (w 0x16c43f28b65099a 0x221443d81a7093a 0xbc23d80ff1102 0x193a140c08101ea) (w 0x3d40178621135a 0x198456f42cd8102 0xb341578603085a 0xf5c442887b034e))))) (q (q (q (q (w 0xbc31080ff1102 0xa04444808101ea 0x69c4c383e28503 0x21ec07a828110fe) (w 0x3d60178081110a 0x21ec445857d179d 0x133c07a802f07ae 0x224407f87391102)) (q (w 0x3fe01780f50ca6 0x3d407f87c710fd 0x19d207fc02f0102 0x272407f42818b72) (w 0x3d6017808101ea 0x12bc19c84f91671 0xbc3a1809d06f2 0x21fa07fc08101ea))) (q (q (w 0xdcc25280ff1276 0xbc04080f5013a 0xabe17d831481ff 0x194a166c29b1679) (w 0x20407a809d094a 0x12944e480ff005e 0xbc04080f5013a 0x14bc36a8696805f)) (q (w 0x3d617985f08103 0x154207fc2070b0d 0x15dc50943e38a5a 0xa9430f449b8afe) (w 0xd12287c5f50bf6 0x16cc33a45f18c56 0x119422d89548c3f 0x19863c983448c8b)))) (q (q (q (w 0x1b564dc8b1b0689 0x17dc39cc2870579 0xd142d888608f27 0xcec1a88b7a8f33) (w 0x25560d9831a8f8f 0x144a4c3c60f0cc9 0xbc427474b8e96 0x26b61828bc2805f)) (q (w 0x2a1a526c33b09e5 0x36c2624a5d878a 0x2a5e17e831694ef 0x2a66221810708e5) (w 0x2ae621c86230c05 0x103a55dc5c910f9 0x110c23944098812 0x12dc56a8174881f))) (q (q (w 0x115c2234ad78286 0x37406a835895b7 0x2bae3b3887095bf 0x16fa4a3c33f128d) (w 0x26641694af5867e 0x10fc1a884709607 0x1e662538798960b 0x19d2588c9ad062d)) (q (w 0x192c1a289ad07a2 0x221443d837d0afe 0x16dc2f84b1388be 0x15fc4d686790cee) (w 0x17c6442887b0afa 0xd1258cc9ad0629 0x26b41e5867508ca 0xde42f2857f0be2)))))) (q (q (q (q (q (w 0xc522f2c88510f6 0x178458c49ad8cda 0x9fc5754b198afe 0x26b43274aeb84f2) (w 0x265c28849ad95d6 0x21dc09d84d1096e 0xc6c17e818b100e 0x21ec23d84a30cf2)) (q (w 0xfe43468891110a 0x2bac4d685e90ca6 0x1714444838b1632 0x1a34447888b1122) (w 0x21f443f88810d1e 0xd244f28afe9637 0x2ebc4f786c30696 0x209c40384d70266))) (q (q (w 0x2114441818b0352 0x149c25284a695ff 0x1a2c5714b1d8a52 0x2ca62c7880495c7) (w 0x209c403807b0266 0x62c0d881a90f86 0x17144448ae30a52 0x251a596c02f1116)) (q (w 0x21ec2498a8d013a 0x129a597c88b110a 0x12545978b3b8926 0x2cb4448888510f6) (w 0x21fc43e802f1636 0x4cc2c78aee965b 0x1f0c413888900f6 0x222c0d881a90b8a)))) (q (q (q (w 0x148c0c584cd100e 0x21f443f8b2d0a52 0x14922c7c02f1636 0x1934446846515fe) (w 0x112424f87c3013a 0x108c20e85df110e 0x222c44785c713ba 0xbc442887b0d16)) (q (w 0x1a9c169444987f2 0x21ec3c8888a893f 0x1e462248891110a 0x62c0d48609104d) (w 0x13bc3e1838b0a4a 0x17144ee84231112 0x112444887911116 0x21f458d858f07f2))) (q (q (w 0x21fc017888510f6 0x12544404449904a 0x2bac4d685e88b1f 0x18222f8c5f10c13) (w 0x1a3c44785f11626 0x17c634688911116 0xd143c8c45715cd 0xafa4d6c5b70b5e)) (q (w 0x11042358aeb853e 0xf0c18182fd0982 0x26b436a8b650cf2 0x22442f883770946) (w 0x1a3c346888f1116 0x1124017888510f6 0x17ba2c7c58f0be3 0x221443d809d135a))))) (q (q (q (q (w 0x163c445849309d2 0x17c44408ae31122 0x163e4128449005e 0x18222f8c4071521) (w 0x223c44588911632 0x223a304c68f0d1a 0xd14345888b0ae6 0x13a427284e71122)) (q (w 0x21ec30488810a46 0x163c224802f110a 0x27742728a788c13 0x224434688811116) (w 0x1124017888510f6 0x194a36ac6090b1e 0x182436a858f0bca 0x29e44ee45e59116))) (q (q (w 0x2204448888b09d2 0x1794447868f0d16 0xbc442887b0c12 0x19d2017c58f0892) (w 0x2cfc44644498492 0x179623086308b1f 0xad432746098c9e 0x209626f84e28dab)) (q (w 0x138e26f819d09c5 0x6f24d6c13b0969 0xb9253cc02b01b2 0x125c23b4ae3844a) (w 0x11e41f984ca95ff 0x1640df43f38882 0x4f40a0869a9627 0x50631d894c827b)))) (q (q (q (w 0x180a58cc4d115f5 0xd1458dc46108ae 0x1db622f876c965b 0x2cbe26380dd0981) (w 0x149a4f1c9e307c9 0x69418d4b3f882a 0xb9406d82e0968b 0x2d363a385129697)) (q (w 0x5c25a8c13b0ef5 0xb525a9c1330a0a 0x6744014a939526 0x19dc3c18ba896ab) (w 0x20f23b7c2e90ede 0x2db65248b698b92 0x9525c6c9b90989 0x3542064b9783b6))) (q (q (w 0x2ea622f84fa9737 0x1e1632987850ca1 0x11da5cbc6e5172d 0x23f25d8c47114f2) (w 0x2db42808bb98b92 0xf0c2134a499492 0x4140a3818896db 0x131c1e9805e977f)) (q (w 0x2b6e56d847687a7 0x262a5e0c0d70381 0x262e26584c708b2 0x614085814b14c9) (w 0x28b45248bbf030e 0x2645578a649787 0x28b45248bc30126 0x2f1e1b8835e9787)))))))) (q (q (q (q (q (q (q (w 0x11045e4c47908e6 0x2640bd8a651797 0x28b42ea8a490126 0x25da5e1c5d71786) (w 0x2f0c5df8a650296 0x2efe52485d7145a 0x182a5e1c43f0c15 0x2f3e21f86030562)) (q (w 0x29245df810b12bd 0x52c0a38a64977f 0x25625e8ca2d1492 0x4340c38183081a) (w 0x1bd41694bd39492 0x2f5e2e788fa97ab 0xd6c547845708ed 0x28d60a58a3497b3))) (q (q (w 0x292237ac6f5059d 0x5f45e84aa7954e 0x28dc2cb417d954e 0x5f60be8a48946f) (w 0x281a553c10d1491 0x29240be809b012a 0x29245e98aaf154e 0x5f40c38a4882fb)) (q (w 0x61a0beca49021a 0x51c5034aa7821a 0x73c5754aaf8296 0x23ba5e9c2c31426) (w 0x2abc5edc4fd0b92 0x23f4524817d02ee 0x77c0ee8a30955f 0x2abe2e48aae97bb)))) (q (q (q (w 0x19dc33a83d109e5 0xb4c51085f497bf 0x2f8e29685f497c3 0x2dcc14f82b10c9d) (w 0x68c25682c3057e 0xd044bc817d1492 0x174c2e481a50856 0x10fc25f83f712f2)) (q (w 0x11dc5478bdb029a 0x2abc0038bd906b6 0x10ae0be8a4902ee 0x19cc174860d17c1) (w 0x12fe34186870cf2 0x245a215c42b1771 0x1b941284aaf9436 0x2f6e15886749773))) (q (q (w 0x10ae524842b12ed 0xc9619285391461 0x23da5f0c279055d 0x11da5f2c8d909fe) (w 0x2af25f3c37d06e6 0x2efc55f82150b8a 0x2924516814d1136 0x1664531875e97d3)) (q (w 0x14b41f083df0aae 0x2a1421f8a4307ba 0x2afc516868303b6 0x171455e82c3177e) (w 0x226c5f485c714ea 0x2f44524814d11aa 0x167c5c943df945a 0x6241ef88fc87c3))))) (q (q (q (q (w 0x17621efc42b1492 0xbcc37e4b93977e 0x1bf6343867f09be 0x1a600186af00d1) (w 0x2392357c4ff11bd 0x1bf42ca8a590ede 0x1f2237ec4ff0d06 0x2ac03083f9017a)) (q (w 0x95c0b1851904ca 0x1a8c35e874f04a2 0xbcc3bd86f90df6 0x169425f8a4709be) (w 0x2af410a852d0dfa 0x11ec52186af0b8a 0x29d421684bb087e 0x7bc0168a851762))) (q (q (w 0x19fc16181db0042 0x293c0be818b0d0e 0x2f440958bbf157e 0x20340a688970296) (w 0x28b40c483df09fe 0x206a055ca490856 0x19bc21943df85e6 0x12fe35788fc8857)) (q (w 0x2ae524810d0155 0xbcc40684ff1021 0x146658f825689ff 0x1a1c16786f90d46) (w 0x5f4055817b00e6 0x2efc55f82151492 0x2ac0bd8a7d09fe 0x2f1a27fca4902fa)))) (q (q (q (w 0x1abe23c84730052 0x12fc17d8b21001d 0x131c2668987148a 0x5e433f8a6500ae) (w 0x2ac0be8a4917ca 0x28b452384ff14de 0xa4c2198aa905d2 0x5e417382e50532)) (q (w 0x13fc5378a2d086e 0x17ec3d4879d148e 0x29240bd86af085a 0x29d429680ab02fa) (w 0x146237ec6831486 0x1e2437286fd041a 0x1cc34186870bf6 0x1abc2168bbf157e))) (q (q (w 0x2ac0be8a4902f6 0x14665218a750a5a 0x29bc28c828710d9 0x2ac0bc8bbf09fe) (w 0x162c5238a4902fa 0x2af42e284be89ff 0x5ec357843f09fe 0x29240be80ab145a)) (q (w 0x14665f3865289ff 0x95a37ecaa917a5 0x2efc37e46f58dea 0x5ec357843f0882) (w 0x28b4055817d1492 0x13b42db87ae8edf 0x10ac172486d945a 0x299402b8055098e)))))) (q (q (q (q (q (w 0x2f9c23b864d0052 0x276c0bc8345034e 0x10fc220843717ca 0x5f4524817b0d5e) (w 0x290e3b78a2d0156 0x290c561886d0bb1 0x5f45248179177e 0x1dbc51684ff0156)) (q (w 0x16743aa867490db 0x2e4c17e82e505c6 0x21b43b784ff02f2 0x2924055817b0d5e) (w 0x1d544c04a2d82fa 0xb941718055045e 0x21b451685c505fa 0x2efc35784ff0ede))) (q (q (w 0x2924055817b02f2 0x12fe25f85c702fa 0xfd423c8ba512b1 0x2924055817b097e) (w 0xfcc50344ff82fa 0x5f40bd817909fe 0x2ac25f809b012a 0x12b423940ab9492)) (q (w 0xfce310864e82fb 0x131a25fc1091781 0x9242df44ff899a 0x1ce23b7c3150cea) (w 0x944167886d83b6 0xaf24acc6e50d4e 0x28ea25fc2c3097e 0x73c516c1cd03fe)))) (q (q (q (w 0x424522ca131487 0x1012523c2bf057a 0x19e2524c6cf0e56 0x6a40554a4f8b7a) (w 0x14942f8852694b3 0x1a0c5f14a658156 0x29d64ea80aa94df 0x28c603180651461)) (q (w 0x4de09b80e302c1 0x1a0c554c52d0bed 0x1f404287be957b 0x20bc03c87c8957f) (w 0x27fc01747c9957e 0x2c7e24a80aa9587 0x131a5c9c0850f61 0x20325d2c39d09ce))) (q (q (w 0x2efe44b882f0262 0x229441e81311035 0x29ae5358688978f 0x1a042688b41096d) (w 0x5942c74b418d0e 0x24386458f861a 0x22386c913001e 0x1eda5e8c26f04da)) (q (w 0x8c25f2c26f04da 0x2442542318486 0x1e1a5f4c89f001e 0x4c5f44beb8e9e) (w 0x2fb60a482e497d3 0x2fbe25d8459088d 0x20dc004800f0e01 0x14c25f8c8370026))))) (q (q (q (q (w 0x19e45f9c67508ca 0xe2c2018b4097eb 0x137c20185149683 0x191e3a5864697ef) (w 0x1a04201838b170d 0x2fcc07d474b8d0e 0x2d725c3c3010b66 0x29c429841a18342)) (q (w 0xf442e585be94e3 0x260433b8675045e 0x16fc2e5822e9303 0xcfc2328679048a) (w 0x13443a54b5d9302 0x18be538862e8e97 0x2082538c40311bd 0x22625f9c4cf09a2))) (q (q (w 0x225c3e288091682 0x5240a58bf99146 0x51c5fc4bfb8256 0x275a5fcc12b028a) (w 0x214c38c884b1682 0x2fec5fc80170e5e 0x51442c49d78256 0x1aba5fcc89b0292)) (q (w 0x227c0094bfb8072 0x1d443024bfd828a 0x30063408b1897ff 0x300e40f84870fb9) (w 0x301647984870fdd 0x4340f685d71791 0x2d065a08888980f 0x226a604cbe70b11)))) (q (q (q (w 0x13444044c0b8352 0x5144fb4c0d9136 0x2a140168ada93ef 0x132c56883ac981f) (w 0x42c04c81889823 0x304e0f582c48133 0x281a21dc43b0689 0x21e0868087011a)) (q (w 0x26c0148adb17f5 0x2360a4814d140e 0x220256dc0290311 0x21fc43e88071682) (w 0x2840c44b418f86 0x42c56d4bfb9782 0xcfc223817c95b7 0x87c172417d8672))) (q (q (w 0x203c26f88f4982b 0x100c3ec4c1797e6 0x1a043234c1991c6 0x1d12323c6870d0a) (w 0x13e260dc5c50b8e 0x19d260ec525155a 0x1c7c1b64c1f8c42 0x100401a856f07ce)) (q (w 0xbe418b436d8d0e 0x1c7e1e885be8adf 0x22e23a5c19d0e95 0xcec27c48b98c1a) (w 0x305c50e4c218672 0x19d438f8676943b 0x79404782628e3f 0x107c1a2408f84e2))))))) (q (q (q (q (q (q (w 0x26e427941e58832 0x9c623283cb094e 0x193c328837d16e5 0x118419d8b748833) (w 0x34a5bac4190c62 0xcfc2134c1788ba 0x30962ff85329847 0x20e2613c2fd0629)) (q (w 0x9c433c4c298b8e 0x16c0a942718cea 0x17a42e385889857 0x30be4ee8522985b) (w 0x12da618c30313bd 0x10841a24c338716 0x30d6209883c8843 0x111c5bd800706bd))) (q (q (w 0x20b45c2845b16f7 0x30d43258379095e 0x30de10a8594986b 0xd601a80331349) (w 0x27c4481868f1271 0x30e60de82bc93e3 0x30ee2e485d30b0d 0x254e29689531705)) (q (w 0x61c161825d0635 0x9d418d425d821a 0x974529831a987b 0x270418b4c3f8616) (w 0x3106137831a9383 0x1804621c0df053d 0x172c2c34c458562 0xcfc2144c4786f2)))) (q (q (q (w 0x52c0de4c498676 0x31142394c4b828e 0x313e3288c4d857e 0x11ec0d481771286) (w 0xac415e4c518b96 0xb2c628815698a7 0x257c5034c51987e 0x31560bb81470296)) (q (w 0x2dcc62383810179 0x98c2e585d503c6 0x13c02981b304e6 0x43c083870100b2) (w 0x194c3288547189a 0x11ec2438c551082 0x52c4af87e298ab 0x315e3ef8177028e))) (q (q (w 0x20cc0bb895f1469 0x20f262acc5718aa 0x31540d48c578b96 0x30fc18582cb18a2) (w 0x31461858c56987f 0x2cca62ac25f0629 0x281a62bc47106e6 0x11cc15f809301be)) (q (w 0x26608689770132 0x316613683050629 0x26661f847b0131 0xb0c15e80d7053d) (w 0x26604c8c50987f 0x25e233dc5bf0cf5 0x2dac2948345021a 0x21ec23d81a90e86))))) (q (q (q (q (w 0x4346264885910a 0x2204243888f0ca2 0x2644fe87e5110a 0x26618482cb08f6) (w 0x91c159820510e1 0x49409483170636 0x81623d81a301f2 0xc2410281a304b9)) (q (w 0x40409242058132 0x9bc1368bf10566 0x97623d83170636 0x47c23d837508ed) (w 0x81416589fd04ba 0xf21bac0990616 0xdd416181e303d6 0x27f412e81ab023e))) (q (q (w 0xc2c10282cb0132 0x34c22e8472807b 0x40423d82bf024e 0x2fc201ec099007a) (w 0x281a04cc27f04f2 0x4344bb8149028a 0x11c41b98652823f 0xb941128bc0840b)) (q (w 0x131450e425d85c6 0x183415b4375899a 0xb4433280e1050e 0x1aec4cd89bb02c2) (w 0x1fc34d40e185e6 0xcb429a48858e1e 0x1d4619687508a6b 0x10aa53cc32b14f1)))) (q (q (q (w 0x3745f7442b88ca 0x17062a285c081bb 0x29725b9c54316e5 0x106c13d4a5d8652) (w 0x2de62828b7884f7 0x261a3dbc0130f6d 0x3dc0d049878d16 0x6860878c1281ef)) (q (w 0x2eda577c50315dd 0x141c5d74bb78a0a 0x20162818804975f 0xc924b6c50512d9) (w 0xcac0d341bb8376 0x2e1e0e98b86864b 0x2b9a102c4990409 0x283c5be4bef9362))) (q (q (w 0x2f161918bc496fb 0x10624c5ca731315 0xc2c56b44199436 0x2bc62818af095af) (w 0x2f72271c68d09c5 0x14ec2b841b5836a 0xdb61a4836c8ae3 0x2924acc30912b1)) (q (w 0x1eda051c0a3000a 0xc2c4b640a583b2 0x1f1e24c87c68f6f 0x254a4b6c50515ad) (w 0x12241b649538c76 0x1226113854a86db 0xeba2a5c2450b7d 0x2fa256bc05b097a)))))) (q (q (q (q (w 0x18cc3024bdd913e 0x26f40b844f789ee 0x14003815297d3 0x8c611882629827) (w 0x154a626c4cd0989 0x1450f4c518a5a 0x1d3c2894a1f8312 0xc5262ec4df18b7)) (q (w 0x100c3ed4c5f8606 0x100c4064c6191ca 0x172c4fe4c638f7a 0x319e15682be98cb) (w 0xafc50380df1791 0x31ae06d829e98d3 0x2ece5d9843f1509 0x142e6842d1791))) (q (q (w 0x56c5a084d115f6 0xab414f8bb310fe 0xafc18a82c301b6 0xc6c0c581a502ee) (w 0xf41658681100e 0x2d0618488810256 0x2d045d9c1a90635 0x2d062e489770b96)) (q (w 0x31b614f80071425 0x3402b869f053d 0x9c156887f0142 0x220416182bf0e96) (w 0x6a40bc817b0f86 0xb2c18d8315034a 0x17144448b4100e6 0x172c40385c910fa)))) (q (q (q (w 0x94161474b8612 0xb2c3a58c6490fb 0x1a1c34088248e97 0x2d060f68418904b) (w 0x62415f82b118d5 0x31ae235860298cb 0x31be00781d90379 0xb0a638c10d0585)) (q (w 0x1d2c41e4c739682 0x31de1858c7118eb 0x31e641981b10f7d 0x31ee3ea85d714e1) (w 0x4ec600842d180d 0x31a2600c1eb007a 0x7ac00681030bae 0x25da603cc7703da))) (q (q (w 0x30044774c4b9896 0x23f40c581eb1896 0x301c38a80110126 0x31dc0f5874b1036) (w 0x138a600c31b0352 0xf434382f30c1e 0x11642148522980f 0x31d2625c33b067e)) (w 0x600c30b1802 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,127242025229758921382625287),(17,109412682498185),(23,95663820357678),(26,16617053857904990317674203731435069449),(28,15503868039),(30,5973205051),(38,126033247002113479417102347),(52,1541626551262151097847801211600902),(59,100949106390483070995275783),(64,282282369181081190045405478946),(67,87420973490319),(70,73146911885126195412615311),(71,788223404620783751),(72,8301967189356127182993),(76,1085466478122352670),(78,1094498417932353582),(81,927837191354318991),(82,1026919683100868776),(85,1835103),(101,7969948301380088414344),(103,126033542186047456325828627),(105,14228545685),(110,133055739748507),(112,567622228553459391273257831869271528153114),(121,12550611091),(122,517286693199637728055689100903967705489437),(123,87421443252359),(125,1139539913106481325),(127,1080992019110232241),(143,102815008669830),(155,703177750965524787600633831443),(158,123615100291544634567647238),(159,136903694819497),(160,15237587128865224638526),(171,119859250970779),(172,8412728724089973891266),(179,139104530219221),(190,614091407762758543865824854162),(192,1139544311555596466),(208,11946811527),(211,1121521666105114818),(214,16308986022),(218,2089335797133173826439968242941962),(221,29922832695026112912244742),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(226,14905419600110310195234),(227,873791246241448070),(228,873793445264703622),(229,1035927432044331142),(236,107214464712872),(240,1324114368224616454),(242,8412728724089973784721),(248,747772005199160331514836926478),(252,7302553858654858168863852709085254),(254,132503768924305),(258,16711827657),(264,2170465435547780508135207559380998),(267,9298275992726473170974),(269,10994736881380184383498),(277,837765199746654346),(278,1053944579064430763),(279,1053937981860438154),(280,579413066993516285054074077322),(283,134156727763131),(302,58639839069350577686372486),(312,76473265980763713637466300),(317,1085495067303846033),(320,1139544862318100653),(327,1378133375302656018),(328,1378164161628233746),(331,1139544311555645621),(335,1089973376486105234),(339,139104530219189),(340,72845898185577620919910594),(341,130870499888155476302905364),(343,12550799533),(352,16242270435),(358,1094501165839007912),(391,1751934893556088862),(402,1121521666105172172),(408,14794739153262386675778),(422,1468216364308684806),(423,1468229558448218118),(427,8412670172896100368519),(428,127007687565462),(430,15503917191),(431,1035941177416278150),(438,299612622261831464282038083598),(439,136905372786904),(442,1135030265493799005),(457,12175256455500821782538),(458,12175328513094859710474),(459,12175328519691929477130),(468,1053962173398221003),(469,981897982156300426),(470,1053955576194228362),(471,1053962173263995018),(472,1053962173398212746),(489,66196252698791761784455307),(493,127008090243273),(494,2332742054721694262400277683683342),(495,131949784440891),(496,8670992152169989972178),(497,108203214805083494590242886),(501,8302016731701142880394),(505,139104933011688),(509,1094498968963268755),(516,8892357580805304344770),(518,10403102867),(519,133605159518355),(524,1121530463741853863),(528,72846193301957052991029393),(533,134706416558269),(537,1135041812513849533),(538,1522279351851835410),(541,8412665669296540106899),(542,1094498968963555482),(546,626472924476854024459007885506),(547,1089990970819895442),(548,1139544858761240749),(551,118760745910407),(554,130568268577384601418874900),(564,133605831188693),(574,21269615559050743809752956564605714454),(580,1058472918575833134),(583,9187505488733100589209),(589,9187564044322335940742),(591,15975159623998677270554),(592,9335079445721024839833),(593,1026942225639678146),(595,9335079445721964413122),(607,106663769268362),(625,309520072249205630018011766801),(634,138553499295962),(635,9298276039463032750258),(639,120410080493661),(645,72846193360509895997669536),(647,7545972485668620737230982064275538),(652,136903694819478),(663,194621209395299),(664,1117027414004367540),(665,16242229475),(666,16242262243),(677,1080994218401956011),(691,1540129),(695,12550840480),(696,2454431560583041301546289728946210),(697,136905372664009),(698,1621361843598065704),(706,1117024664621465768),(707,1080992019110232232),(708,1117020816129196200),(711,806239998461861919),(725,1053958323832209555),(726,1639378441399271468),(735,1080994218401956012),(736,1135037413930541228),(737,1135039063399170220),(754,1135041812513890484),(759,9335169527061367455961),(760,75264044999737504878420162),(772,9298280542513307263156),(776,129205167038618),(781,13724918087124272185396),(782,13651266219368145379410),(783,1139544861915447469),(791,9150688575525389566132),(792,1135041812513849524),(793,1135043461982617780),(794,1026940026280878283),(799,8892357587952868016288),(802,1103511116020621519),(803,299616551934913580619765579808),(804,316948317648898574874971881534),(810,16711950489),(815,1139544862318362829),(816,5132066196407620016681475903127746),(829,626471413208890030131974209708),(836,1945625415687847998),(840,1837539574789636192),(841,14351864145614343323654),(842,111830250545372059864285234),(843,14315123789751604543522),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,133605361270938),(848,8302021236947219071126),(849,3481903),(850,10588710347877613092878),(851,3547451),(852,15237542093419512086610),(853,14499591230488700059682),(854,14647165183078376472610),(855,1035943376841785487),(856,3481873),(857,14794739135668052885538),(859,3449113),(861,3416349),(862,3514653),(863,3547421),(864,3383583),(868,316948316837003108563388940302),(869,1906742119637174596216205915406350),(870,126034796609696959604080660),(871,14499591248083033849922),(872,1801510777770672224),(873,1819525176280154208),(874,136904768463029),(875,990912328437547147),(880,67705712620638843091812430),(882,3547439),(884,34458075442046894512341010),(886,3350835),(887,3219787),(888,3252579),(889,3383611),(890,153522700935622380045549748238),(894,73148498426724169733521551),(895,3252563),(896,711649014735487006),(897,14647165200672710262850),(898,2028448957264014187361744988487686),(899,3318091),(900,14942313105852063088706),(901,1035908187906162790),(902,8929034874177625145458),(903,15052993570294320398402),(906,131951194357894),(907,3187019),(908,80273610948636),(910,1116972981198831736),(911,9335151511563211866284),(913,136905372663977),(914,3514703),(918,3187027),(919,1053922586415644778),(921,125903880405126),(923,3383643),(924,1359923),(925,9335169527060293624013),(927,3514715),(929,123709353738286),(930,15705358563),(933,132502962823227),(934,94902964506261946252910621),(935,3514721),(936,1859759),(938,136355885244595),(939,136355885326525),(942,3383655),(944,3449191),(945,3481959),(947,139104932921525),(948,13318846477486608433158),(949,3383659),(950,68917073748282960992862402),(951,9335151511563211997372),(952,2974043),(954,9298280542512233480372),(956,13466573562360965169186),(957,94905289007684416478355482),(958,27808651491856696322809878),(959,8633923006042501169326),(960,3416435),(961,3449203),(962,623997044361407791259610415304),(968,579422437386288075773136437442),(969,13651338276962183307362),(970,2892063),(971,316941969755165780562046828561),(972,5132063721132041249219137427275970),(973,9187573055923462799573),(975,1715941834691952702),(976,10588854480660022771726),(977,130306826453197),(979,13651540972480653852787),(980,3383667),(981,1458335),(982,1891582220159402046),(983,139104060407995),(984,316948316837003108563388907534),(985,2842959),(986,94905288935628472513347613),(987,10551947470165694996494),(988,65893393987040003142959250),(992,14094090311),(995,1121529362753642697),(996,927828394320977935),(1009,684627416971264024),(1013,118761350373583),(1026,104576695564619044209549341),(1029,75264155693712196463329474),(1042,309520072249178594676352221213),(1059,94904034426425421198606367),(1061,837749804301860922),(1063,11677581358),(1065,927821796849270862),(1066,981864992377716826),(1068,1008886590141939808),(1070,1310781),(1072,9335169527061367455956),(1074,15503376519),(1076,15503450247),(1078,417831),(1080,810743601982406702),(1082,1135006073687965820),(1084,139104932790453),(1086,11141243015),(1090,136126905203972540194209550650157849239558),(1116,133602609111123),(1118,134156726722611),(1181,133605361385670),(1182,136904701575321),(1183,2332724719933924086383570313297926),(1184,9150621011629736509529),(1185,1117024664016846937),(1186,6420237140058287759494),(1187,9335169527061703000269),(1188,9150593986187708997784),(1189,106691171848117653227094030),(1190,1860057022767808574),(1191,316948316947827721182359568416),(1192,316948316947827718983336312864),(1193,316947410622438425180156444710),(1194,1008903084158681232),(1195,133605428519114),(1196,15975150616248928559146),(1197,3547423),(1198,16308986006),(1199,11745280135),(1200,133603280773290),(1201,131956025860189),(1202,1927611017178366014),(1203,316948316837003108563388940310),(1204,2482463),(1205,417815),(1206,27808651491856696255627278),(1207,131952738099302),(1208,1117027414004408500),(1209,91277847263391892245962766),(1210,8412728722990328021142),(1211,10671571086),(1212,14027399318),(1213,905332938186752167),(1214,127008089890966),(1215,91579599102934788543299598),(1216,9335151508261589835914),(1217,123705729663118),(1218,16712007833),(1219,14020088512500852293692),(1220,87971601784974),(1221,8412701700842472407194),(1222,3121523),(1223,3481935),(1224,16174620832),(1225,1085491219751575712),(1226,86745150360733360006496288),(1227,2892123),(1228,2842939),(1229,3416379),(1230,2580767),(1231,1134987379708313724),(1232,1135011022429913265),(1233,138550948823200),(1234,2028448957264014187371642338213922),(1235,76472970819351584162988192),(1236,139102986281120),(1237,1139531116141191322),(1238,104575551798932480008347677),(1239,107214867251355),(1240,14765744323),(1241,16980418780),(1242,626465670036407043956284080288),(1243,139099966382240),(1244,9335079443522806939842),(1245,3416445),(1246,3514655),(1247,1121529912374952103),(1248,125356205269152),(1249,14315123807345938333762),(1250,16980418748),(1251,788217906391629963),(1252,139104933011672),(1253,127008089981078),(1254,12550815917),(1255,103366643826827),(1256,120411019985043),(1257,716150965162065966),(1258,1843359),(1259,38884097446798925208070512854367158304),(1260,842269348257251467),(1261,1597590),(1262,8892357587952331268290),(1263,16174776495),(1264,1139547611231699122),(1265,13023824698389683585038),(1266,3416411),(1267,1134993976173994014),(1268,1135044010932404326),(1269,138550344384558),(1270,2744607),(1271,198094285153421644000561152017),(1272,138555109933185),(1273,1117015863494451230),(1274,12685058214),(1275,102815075917971),(1276,139104395567264),(1277,539802914745270832856896209035),(1278,102266259619903),(1279,927837191353917486),(1280,990912328639307915),(1281,1117005967889727583),(1282,783706608773414958),(1283,82473171107974),(1284,8929278060856559296542),(1285,8634085096041432768608),(1286,1008926169741123611),(1287,16309330130),(1288,232747236229651964539936358414),(1289,1035923583082487942),(1290,1035930179480633371),(1291,136355549806721),(1292,12550840490),(1293,2040037),(1294,138553499271261),(1295,8043618173089297318023),(1296,3039547),(1297,11621980254972439969842),(1298,8412701701942118252738),(1299,13688060632172052840508),(1300,11585230852322524217370),(1301,1135037413930401964),(1302,1135009372759728295),(1303,3122240455364105195389349438561857214248787978),(1304,16616688715103144019930474951534026758),(1305,977373487780929670),(1306,8265127720761850642528),(1307,1364650067902414890),(1308,1135030266232463564),(1309,1135009372759785644),(1310,9298244482926472691881),(1311,138554639859881),(1312,9150422825756194070571),(1313,138550948733095),(1314,9298194943330168922246),(1315,9298194943330437415071),(1316,247617025176164644919093821506),(1317,133603280773274),(1318,1008927827197264073),(1319,1139531665762648237),(1320,16308756627),(1321,97318524403742),(1322,1139531664621740211),(1323,3481963),(1324,10805829727),(1325,139104060407989),(1326,1026942225639629000),(1327,13355929156954310008879),(1328,267427389981714209783853432858),(1329,3416427),(1330,75264044977214008176410719),(1331,139104597278907),(1332,13355960682153647882282),(1333,316948316837003123958430973994),(1334,139100771664026),(1335,111829918476951087208980562),(1336,1080977166776803345),(1337,14698438810),(1338,1302623),(1339,990912328639078547),(1340,116009685147786),(1341,102816283836459),(1342,1228851),(1343,86443915016481287933517846),(1344,2028466290842674116885172300431366),(1345,123708951306390),(1346,14094229639),(1347,8412710712439907877058),(1348,936862535503896711),(1349,68916852346815081822617794),(1350,1026944424662892738),(1351,115462613680263),(1352,9187505493132019597506),(1353,94906801834354894711373850),(1354,8412728729038447247554),(1355,16980074656),(1356,16309223571),(1357,136903694622889),(1358,10738720915),(1359,125908712800351),(1360,1080963428049485968),(1361,95667646185518),(1362,10551947470165694996502),(1363,10738720910),(1364,111829992268435379989569586),(1365,133603213492374),(1366,123709555318944),(1367,1876088),(1368,133603213525146),(1369,1417376),(1370,102815948423322),(1371,123709823721632),(1372,136905506963669),(1373,132502828728366),(1374,111829918476951087208980530),(1375,711647911263723535),(1376,123705729695894),(1377,927837191353647150),(1378,11946827945),(1379,1094503914617913483),(1380,1139544861244612796),(1381,86745150360733360006561824),(1382,21269615559050744104900861743958540310),(1383,2442217469993467806307132161829320209505443862),(1384,120410617782426),(1385,133605831098555),(1386,2842911),(1387,1053963822531436699),(1388,123709823754385),(1389,109412078534791),(1390,316948316947827721182896439328),(1391,127007485812883),(1392,693282995252667918627511648273),(1393,846779546028163211),(1394,1139544860908822701),(1395,70730278001252019864174786),(1396,11342651527),(1397,1089973376485867666),(1398,11812470845),(1399,104576031414278396255133725),(1400,32342381650910976496230442),(1401,134702725243050),(1402,1080994218402029740),(1403,86441664356061815668711446),(1404,684626310412361752),(1405,316941969902793790644325449754),(1406,86441553675596823252877329),(1407,123708346933398),(1408,134156727894203),(1409,12802319643320634392602),(1410,1094495120471482569),(1411,871548476862227118711013711904),(1412,871548477747684348347361263641),(1413,11342708881),(1414,547208187344234251881265217568),(1415,1035925232752582790),(1416,1139506374511951918),(1417,873792346357121158),(1418,1873567821649920062),(1419,2596457949944125929702580897972253),(1420,316941969865886788396133883930),(1421,133605831155925),(1422,76473745596118426715701408),(1423,16711884895),(1424,136905574195369),(1425,1418704259285499966),(1426,316948316837003123408071114778),(1427,11812413585),(1428,170158963791684686690466828982687254134798),(1429,14497235079),(1430,73450656274819160408129730),(1431,120960977551507),(1432,16174776489),(1433,8486475166888452751554),(1434,106691171848117653227126798),(1435,16712106209),(1436,136904298954960),(1437,9335079445721964552386),(1438,126455783997608),(1439,1013430876330262673),(1440,1121530463741403303),(1441,136903694917843),(1442,11812462737),(1443,130307229155533),(1444,71637267540893067799756994),(1445,103366643761299),(1446,124524082223690521716129824),(1447,16174547089),(1448,94905289007702009469853725),(1449,86441553689108172293513230),(1450,711622069653323793),(1451,14161428627),(1452,136904701575337),(1453,136905506963637),(1454,9335106460720444039306),(1455,1121523865061335251),(1456,1360007),(1457,1720455),(1458,1139547611231781084),(1459,13355892871),(1460,13892829214),(1461,123709555318943),(1462,8265082710607321956496),(1463,1094503916161613995),(1464,1058469622188753101),(1465,1080992019110232231),(1466,623997044361407791260415459495),(1467,114857140314786375599358012),(1468,12765561280205473407007),(1469,599232500292505204447992463560),(1470,9298276039463033012434),(1471,1458329),(1472,16308986009),(1473,1909596618668884030),(1474,75264118786709951224545474),(1475,9335169527061300076717),(1476,136905506881717),(1477,319511),(1478,76472970792326687394119834),(1479,1540145),(1480,9187577552375861838018),(1481,2596440611529356789766573640638486),(1482,986403780672577675),(1483,15975632503058324643854),(1484,316948316837003123958430973978),(1485,1269907),(1486,14497136663),(1487,87971601760395),(1488,14564352178),(1489,2596440611529356789758327236247569),(1490,1058469622188712090),(1491,1728659),(1492,1135030266232512716),(1493,69521315274640093655662786),(1494,1080959579356135568),(1495,86441110967250403264249873),(1496,972886384183664778),(1497,15100936351),(1498,132503701921952),(1499,12765709898993713274909),(1500,15975159617400802197542),(1501,14496194631),(1502,103366643630131),(1503,927843788423544859),(1504,873796744135131270),(1505,133605831172274),(1506,34458075586179676921987090),(1507,131953878876187),(1508,1035943376841785478),(1509,8486488675484553076870),(1510,104576031423286146071412815),(1511,133605831172277),(1512,1026919682966675591),(1513,73148498426724169733521542),(1514,11179006164834193850394),(1515,123159194714208),(1516,117111881121927),(1517,1139540460714762419),(1518,837768498281513018),(1519,9335151502766045298876),(1520,16174768301),(1521,111829992268435379989569618),(1522,68915929865480813361356946),(1523,15638012054),(1524,129660762420795607546544142),(1525,3039585),(1526,846779545692659851),(1527,8634067138824709456076),(1528,810742502202261534),(1529,138544975421531),(1530,9335169527061367193780),(1531,7139725130917956001269065820905489),(1532,8264857502583775559738),(1533,4178656753193337445729113929236614),(1534,54408008319311827923263546),(1535,1099011912761753775),(1536,96768767811643),(1537,1116976276981882908),(1538,9150566928848098377817),(1539,309521584070576432012943663121),(1540,1117020816128934038),(1541,837758052048044090),(1542,1008908577354244154),(1543,8929206008213478195335),(1544,8634062630277010899082),(1545,102265185853575),(1546,846779545893945483),(1547,14161436821),(1548,9150512881256066981969),(1549,1974499),(1550,9298172442927037055136),(1551,1139547611231781052),(1552,138553297944777),(1553,8265100726655300206736),(1554,134705611301043),(1555,16980074672),(1556,132501755183134),(1557,914332989542064274),(1558,74962293209714411527602344),(1559,72846193360509896266252482),(1560,139104395632815),(1561,104576031423286146071388186),(1562,41377191158391808633017165760514711582),(1563,13355929156955920621615),(1564,873796194043773062),(1565,128106997809320),(1566,16174669984),(1567,133053390684326),(1568,11745435808),(1569,1089987120784113843),(1570,134704335896755),(1571,1049465171041706152),(1572,1080981022584717456),(1573,72543851184605551442641040),(1574,120410617364573),(1575,136903694696598),(1576,108203214805083494590242854),(1577,16443154598),(1578,12617900199),(1579,8597218685024296616130),(1580,16979976365),(1581,129662016957052695708631072),(1582,1062191243945206863271234371613),(1583,16980025520),(1584,9298086833846011830353),(1585,927820694585745436),(1586,9039994569492756873358),(1587,12685058198),(1589,1099011914909556887),(1590,599232499111751435999570624679),(1591,68915413320611904489668742),(1592,1360031),(1593,1121530463741403286),(1596,725166407867940880),(1597,1080960127500820561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314894,get4 s1314894 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314894 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3004184874b1115 0x30062b286048e97 0x31a62e383091115 0x291a63ac5770c9d) (w 0x2c465888317055a 0x9fc4388c690352 0xb2c4fe874b04f2 0x31a45884c778612)) (q (w 0x1d2c13c827f10e2 0x2c4618482cb13fa 0x223c63ec5e10c9d 0x291c14a888d180e) (w 0x224417988250c1a 0x22040ce8c69007a 0x9fc438880718ee 0x1d2c14187c304f2))) (q (q (w 0xf618482cb13fa 0xac415f81090395 0x21c463485dd0cea 0x1d2c188827904fe) (w 0xc2416589fd1622 0xf6184888b007a 0x72e25f81eb0379 0xc2632782b1057d)) (q (w 0x2400780130e39 0x40c2064b11922e 0x301e08689da881b 0xf43a5825f0585) (w 0xe2c2cc4c69821a 0xf46348a5298ef 0x11ca01ec30b0e96 0x78c15e430b88b6)))) (q (q (q (w 0x5b41c587a08e97 0x294e1c0803e8f43 0x194c32784610865 0x9fc613857f062a) (w 0x286c149829b014a 0x172c4fe8c6997c2 0x32062358ad298ff 0x11843188c839836)) (q (w 0xbe461386530c9e 0xc344384c85862a 0x3541714c878132 0x9fc2e38a129913) (w 0xaf4015849b190a 0x172c4fe8c7f057e 0x1224186870098ff 0x12264fe8a190452))) (q (q (w 0x12243bfc2f90efd 0xaf401581cf1426 0xa4c17c82bf1912 0x321a244c5cb13fa) (w 0x12242e5827904fe 0x121c08087de990f 0x20cc41f8217104a 0x209642188411006)) (q (w 0x2fc2645c107057d 0x321c18d4c8d861a 0x1dc63b88598991f 0x21c2648c5210bd1) (w 0x27f41578c8d991a 0x324e64384890b96 0x1e7439b88051575 0xc34340860f0cca))))) (q (q (q (q (w 0x7a43a24abb89ae 0x325e0d68c9589ee 0x201c55d888d0b1e 0x223c444887f1122) (w 0xa6c64b458f861a 0x16640958a7a90ff 0x17dc1c58287096e 0x20e42e48a09105e)) (q (w 0x20ec343868503d2 0x28246144a7b907e 0x1a1415e82870bee 0x85c332879d0f52) (w 0x200c41884d7107e 0x1ea453d88430d02 0x19943ce87370ed6 0x135c43f883f042e))) (q (q (w 0x163c41888431006 0x324c18a8c2705d2 0x172c4fe86810b8a 0x163e643848918fe) (w 0x1a143ce87a90f25 0x1e4a53dc83f042e 0x39415547938d0a 0x1c240e282ab858e)) (q (w 0xa1c41787c906da 0x1e4c3c482bd0b92 0x6bc0d887df0f7e 0x169c26f84e11066) (w 0x29ec33186650b52 0x20fc41c82171412 0x20ec42088431006 0x20ac4118835104e)))) (q (q (q (w 0x27f46138c7f0d02 0x323c643831505d2 0x11ac617436d8b96 0x137c4408743098a) (w 0x1ea43ce8665099a 0xb0c14382d90bee 0xba43428681057a 0x183c296888d10f6)) (q (w 0x2244403888d110e 0xdb4186888f1112 0x27f4613858f18fe 0x7442e58c87062a) (w 0x1e721b6c5c703e6 0x1e8c331842d0d52 0x1a1434085a51456 0x54425184c48d53))) (q (q (w 0x10b415f8aa308e2 0x17dc2fa8347050e 0x1a143ae87a90aae 0x1d0c4ee479390f6) (w 0x1e7433284df1102 0x14b435485e90f26 0x201c44688870c1e 0x21ec44788891122)) (q (w 0x10dc5f747438d02 0x26c4419841713ba 0x1e7433284cd09be 0xc340e8858f0d02) (w 0x11c429088248f27 0xd1c143842d057e 0x1ea42ab85f70bea 0x1aa42f487930eba)))))) (q (q (q (q (q (w 0x20fc41c82171412 0x1d0c18688431006 0x76c10181e90b92 0x62c63f868506da) (w 0x27f41578c270b1e 0x323c643831505d2 0xdb62e281d10b96 0x31fc1b685c510fd)) (q (w 0x321c4fe8c270912 0x27f41578c8d0b96 0xdb664384890b96 0xa062dc862f0501) (w 0x122624384df0c8d 0xe9c5d285c30b45 0xb340ff81ac8b1f 0x244c307891a8c8f))) (q (q (w 0x183c38646a9922e 0x3c009871d133e 0x70a354c6a90012 0x1504004800f0026) (w 0x1d0e14980a48a83 0x76400780130379 0x1e4e13682ae8ebb 0x24ba412c45b0c61)) (q (w 0x23ca413c9330c1e 0xc5243dc81f09ae 0xbe450c888784b2 0x29ee13783149113) (w 0x2d2c172805b02a9 0x2aee23287849547 0x58407180e51461 0x10fc3014c2982c6)))) (q (q (q (w 0x321e21f8b2a98ff 0x3236097812d0d35 0x323e024806302c5 0x9f413b856f17e1) (w 0x9f45f84c938636 0x326612482ae992f 0x1efa64dc1010585 0x32760c5819d1926)) (q (w 0x168a64fc36d1079 0x9f43a142c18582 0x79c5b04ca184ee 0x328e06a82e696c3) (w 0xafa652c19b1005 0x329e14d81ad0056 0xac0f38743057d 0x161c1be86509953))) (q (q (w 0x1a1c3408b089957 0x276c1b88a86995b 0x2e1a543c47308f2 0x88617d822112c2) (w 0x1c7c5fa8af50a61 0x2a8e25e8aa295eb 0x32be00580110e01 0x309a658cca10365)) (q (w 0x16f43a18cb3840e 0x21f6013887c996b 0xdde1bc83770ca5 0x200a65bc46d0ad5) (w 0xa4c3184cb989be 0x30d44184cbb8536 0x32fe3c085f6997b 0x2bd657a824917e9))))) (q (q (q (q (w 0x322c3804bf5984e 0x31362168c4c9983 0x1c02661c2d70629 0x7a43a14cc596c2) (w 0x8ba663c2bf0586 0x32025b7ca7916de 0x17945b782290e8a 0x78c17e86530c9e)) (q (w 0x2fc415f81e90406 0x17d22f2c2fb05f2 0x1ea44a685990962 0x135c4c3879d0ed6) (w 0x26344c344b18d16 0x131c21684cd0bea 0x85c2588831172a 0x20ec43f883f1412))) (q (q (w 0x210c64f822900ba 0x20e44208639041a 0x2fc40f38cc103d2 0x1a2c3cf89868963) (w 0xba42f284b08f3f 0xbec17c82fd1006 0x22e433242db85b6 0x1cfc3ce84b1896a)) (q (w 0x20ba2f2c965129a 0x21fc2f285030b9e 0xbe45f882e9193e 0x210c40184d705f6) (w 0x2da441748b985fa 0x22e441f879f0a06 0x327c31e868b0c72 0x4ac0f4883905d2)))) (q (q (q (w 0x1c040a8883109ae 0x2fc40f382bf01aa 0xb6c17382fb05f2 0xb6e17e88431006) (w 0xb6c4208c851079 0x2fc410181ff057e 0xb6e15e82fb05f2 0x20fc3068b37042d)) (q (w 0x10ac61a8b389173 0x1254329865116b2 0x327c26b879f1082 0x194a4c6c83f05d2) (w 0x2dbe2bf8b698c12 0x210c345883d1082 0x199462685f8986b 0x1eb4418879d0f06))) (q (q (w 0xba464f898d129a 0x12545ac498d907e 0x18dc31d88411072 0x210c45c898c989b) (w 0x32f245cc83f189a 0x10ac22d8523098a 0x19443298b591976 0xbec17c8bf105fa)) (q (w 0x125416d82d90536 0x20dc5688a8c931b 0x79c1cf8700989b 0x11ac3b682c3098e) (w 0x20dc6268493151a 0x2af441d476d995e 0x174c2e787a91072 0x140c4c3882f0f3a))))))) (q (q (q (q (q (q (w 0x10dc6174c4d89ae 0x199426684c5107a 0x20dc55e87a90f3a 0x17142c78cc4990b) (w 0x20e42998c851076 0x210c3b68caf107e 0x32162e3883c8edb 0x210c62688310eda)) (q (w 0x26344208217107e 0x200c1748c351172 0xa1c17d82f917e2 0xb6416b829905fa) (w 0x1db616d829b107e 0x2dda3cfc6370f3d 0x253456e879d08f6 0x18245ac48b98d1a))) (q (q (w 0x18ec41c86098af6 0x327c3cf88411172 0xba464e883f1086 0xa6c17d82f917e2) (w 0x200c17e884309be 0xb6c3b680ab1066 0x17542ce822e85b7 0xbfc171459d848a)) (q (w 0x3c00987e285ff 0x1db63fa80090fea 0x1cba3f1cae50ced 0x242c009800f0012) (w 0x4c00481be8feb 0x3c00488529173 0x14424c6c8d90026 0x278e03e838b13c6)))) (q (q (q (w 0x21de017803d10ed 0x1edc572c131101d 0x4340d94b7782e2 0x25ca61acbd30242) (w 0x28de01e8215146e 0xc5433a85e70c9d 0x9e40ec8c388bcf 0x294009800f0012)) (q (w 0x2cc42f385470c5a 0x30e22f3c31504f2 0x4c0078c4d8012 0x32be05281d9193b) (w 0x3c05280131899 0x31360ec863d155e 0x32f62f38303060a 0x33060d9810518c9))) (q (q (w 0xb4410a81311031 0x2ddc361899b059e 0x28424e8cc0998b 0x172c1bb83450836) (w 0x18ac2f489dd0812 0x193c329866d0c42 0xbf40038015001a 0x179c2bf831b03a2)) (q (w 0x6ca204ccbd04fe 0x9fc2bf831b130a 0x8545304985997a 0x13444f14a61807a) (w 0x226c44c87c5112e 0x278e05588a31012 0x4ec478852d11d5 0x1a9c3b582d30b32))))) (q (q (q (q (w 0x330601e87530e8e 0x330666084d10a21 0x332646a838b11cd 0x1402f817b1791) (w 0x42c56d847882f7 0x262c223817b038e 0x5e4632410b83a2 0xcd41e7810b02ee)) (q (w 0xddc5b6822d084e 0x18ac2e385e90b96 0x26142e4864f0cda 0xc6c2e2830505fa) (w 0xfcc204827f0bce 0xd12085ccbd0afe 0x18ac2f483770836 0x9fc0e885e70cda))) (q (q (w 0x193c0bdccbd0afe 0x15fc08585c51182 0x50c5724427997a 0x26165908cbc9183) (w 0xe2c23d82151981 0x1c6442c865310ee 0x2fbc42988551096 0xcd42e585c907f2)) (q (w 0x17a4005832b0022 0x19bc336817b0b8e 0x2ac0858427130a 0x62c2e282fd05d2) (w 0x102413f85e70636 0x42e65e857f07e6 0x193c329866d1921 0x9fc2bf831b0216)))) (q (q (q (w 0x1df2085c5e7197a 0xbf4170417b8716 0x109e347894e8813 0x1c6442c84d110a9) (w 0x4c00488588bcf 0x66c3dd477d801e 0x1a3c4a84985833a 0x4ec0a188029317)) (q (w 0x140c282882e95b7 0x64c0ca87cc95cb 0x5e00780169643 0x1c2a3bec8f70ef9) (w 0x241c00780130012 0x2db618183168e17 0x1a22386c0130e19 0x100c4f14bb99772))) (q (q (w 0x1f140ce8509112e 0x2a1c262419d9012 0x24ea4f1c43f15a2 0x315a632c37306fa) (w 0x156c06b81c1074a 0x11a4643893b0c0e 0x31941a28a5d08ca 0x2b4453989e30d3e)) (q (w 0x1b2a2adc43f098a 0x69418c46078a0e 0x278e01e8b988d97 0x284252ecca90585) (w 0x2b545db4a11810a 0x32461868c9e9733 0xa4430d86ed0f1d 0x150c3264291854a)))))) (q (q (q (q (q (w 0xcdc5be461b8a8e 0x2582326c32d0656 0x8ba376c2fb043e 0xc623a8c7510b42) (w 0xfac1fb478f84ee 0x26e0ac809b06a6 0x1ad21a9cb03096d 0x1e40b843eb8d82)) (q (w 0x2c1a65ec1431607 0x2ef42fc44838906 0x2c1e21e83448bf3 0x5ba5dec42d0be9) (w 0x2d5c3054cc181da 0x4ac59a4b57853a 0x2fac2fb4b358a2a 0x332e07687b097d7))) (q (q (w 0x154a24fc49f0d11 0x105429445718ae2 0x26ec4f284b0882b 0xb4c4ce81748963) (w 0xd9c3824ccd807a 0x10c22980bf0036 0x144c28a8665077a 0x58c0b0817102de)) (q (w 0x1af44de874f0f3a 0x137c16886fb0de6 0x140401e82f30262 0x84519401b8d1a) (w 0x10e15981250246 0x2ebc05fcad515dd 0x114e0ac85228567 0x19da280c4d11359)))) (q (q (q (w 0x134462d46bd8c42 0xd942ba4a338df6 0x2a422abc5530aae 0x6c420a8a6509ce) (w 0xf410a8a6a8aeb 0x29ae4dc867694cb 0x333259fc1b1167d 0x14d42b54c5b810a)) (q (w 0x25a41294ccf8b9a 0x106e20d842099a3 0x2cf2210c215059d 0xac45ba4cd3852a) (w 0xdf407f4cd58832 0x32aa07fc9c907e6 0x16b2655c7670c5a 0x4ac54947798ef2))) (q (q (w 0x94403981db02fe 0x1a9c10a803d12e6 0x2143db417f8dca 0x335e03c89729527) (w 0x297a1fdc29d07f5 0x78c61f4a5f8716 0x336e3168c3e99b3 0x337612a81db187d)) (q (w 0x2e2e12b8b8b02e5 0x2f5610a8bd512e5 0xab40e780430575 0x11411f80688087) (w 0x199c07780f10782 0x26ec57b816305a6 0x1d244ad86bf0d4e 0x4c4179803d0ea6))))) (q (q (q (q (w 0x15dc13a8b3c808b 0x8fe4a5851680d3 0xaee0b9896904ad 0x1f521e0c47b1699) (w 0x90455a494b94e2 0x4cc5664969855e 0x11962328cba94e3 0x234a566c42b0ca1)) (q (w 0x144c28b84cf0806 0x337e0428172969b 0x22e60ec800f1171 0x112c1da80831109) (w 0x12d425b8b530862 0x2b744f2836712b6 0x134458a894f0d12 0x22fc43188858266))) (q (q (w 0x218e49488191212 0x8ba45fc4d114e1 0x1c32484c2e1139e 0x133c3e5470d9226) (w 0x119c06949cf8fb6 0x206c09988ee88cf 0x2fe05f8b5294e3 0x136e26e84db0e1d)) (q (w 0x2d4a26ecb970585 0x3b426e4b9792b6 0x278a26ec7b10d12 0x4ec4064ce1850e) (w 0x7a461f4ce391a6 0x339e1438b7e99cb 0x552674c7431679 0xbfa675c005000e)))) (q (q (q (w 0x5a17fc00f0e86 0x132200bc0090026 0xcdc194833509f6 0x80c61f44c98656) (w 0x30e60e08c3899db 0x24aa677c2010585 0x141af4a419482 0x33ce31b88e099e3)) (q (w 0x181a67ac29516fd 0x194218fc31f0642 0x24fc25a43219976 0x4c38c4cf7896e) (w 0x20e267cc00f0012 0x1c5267dc8410c72 0x33f600780090026 0x219c48688c31349))) (q (q (w 0x4a66778128934b 0x193a677c5830689 0xba433a46258c4a 0x17fe2ff864e99ff) (w 0x19f42fd8a2105a9 0x8544234a218d02 0x2bbe2688aee908f 0x1dc610a877116f1)) (q (w 0x33e410a813b05a5 0x22e2680cbdd0fea 0xc141404d038482 0x341e04288dc9a0b) (w 0x644684c13102e1 0x6445cb87409a17 0x42c4954aef95de 0x34025cbc92d124e)))))))) (q (q (q (q (q (q (q (w 0x1f4a680c2e9060a 0x3436451883b197a 0x20ec40c80851a15 0x2dda685c8a311ba) (w 0x20c440780850322 0x2c42687c89911a6 0xc0c2a04d1184f2 0x26545a94d13860a)) (q (w 0x8543e9499589a2 0x65c3de4d158f8a 0xc0c5884d178322 0xc0c38f4d19860a) (w 0x17f423a4d1b83a6 0x207c5a888f288eb 0x17f6454892b1272 0x21045a8c1310ef5))) (q (q (w 0x34764548939103e 0x24ca68fcb531a1d 0x25cc46e4d218d1a 0x8544934d23912e) (w 0x7fc64d4d25914a 0x4040658b7e9a4f 0x73c0e982848197 0x34ae0d58b4e9a53)) (q (w 0x2d5668b8b550f7d 0x34b644b80851051 0x247237ac2150de9 0x4c45d74d2f8c76) (w 0x62c0d188111066 0x15be2b7877c9a63 0x2bda699c36d1115 0x2ddc4014d358322)))) (q (q (q (w 0x26f468784d1181a 0x2022606c965129e 0x34de5bb8d1f9a3e 0x2032396c72d0869) (w 0x22b446b88e50036 0x210431c8c0c915b 0x265447748d79072 0x1f244a588d71036)) (q (w 0xe9c0e348d7942e 0x349c18a49958652 0x349e19d80ca981b 0x23b2510c52d1441) (w 0x80c39c4d0d9a1a 0x34e609082c28e73 0xba69dc2790629 0x11441484d339a66))) (q (q (w 0x2edc07a86650182 0x27944dd81610f6a 0x2d4c36186bb1336 0x3d61798079031e) (w 0x1fbc3f38a930fbd 0x1e43d842918fda 0x1fbe03c84dc88a3 0x4c007800910a9)) (q (w 0x15ec1f98c3e8013 0x22fc40f401383d2 0x6443ee4bb791e6 0x32943ef4d3d832a) (w 0xa0c0d94ca59a7a 0x33f269fc317062a 0x2efc4b34cfd921e 0x350e5c988de9a83))))) (q (q (q (q (w 0x35163f6848711c5 0x23ba69bcc911a6d 0x226a3c8a51526 0x121c454400991d2) (w 0x35141488a931a93 0x121c3dd4d4b980a 0x14546a284030fb2 0x9dc3654d4d8a26)) (q (w 0x1d0c45c84088d97 0xbf46a8c9c51a9f 0x5e3e780169aa7 0x26143ee819f0f79) (w 0x1db40cd8cf8930b 0x1b2e18286ca9aab 0x355e40084871271 0x347e4148d2d1a3d))) (q (q (w 0x207a6a4cd490fcd 0x137c4724d5989be 0x133c6304d5b901a 0x206a6aec5170a26) (w 0x35864998d5f89be 0x203447288510089 0x21463a9895b1526 0x210c40180e117e1)) (q (w 0x2b6c25a832310a2 0x12bc5f982911a3e 0x1cdc3a9895b0e92 0x133c6ab42918e8e) (w 0xa0c67e43239a9a 0x356449c485184ee 0xc8e1918d5c97e7 0x2da2264c9af0991)))) (q (q (q (w 0x73c0ff8207035a 0x357666a82c29ab3 0x358e28489430a25 0x67e0cb819f0fbd) (w 0x67c3df81950f75 0x234c03e87ca833f 0x1db40cd88148f77 0x27d461f4d559aaa)) (q (w 0xafc3618cc09acb 0x292070c13101c2 0x171c60d8b3d16b6 0x9dc13c894a96b7) (w 0x359e55780a49983 0x32443e4894b047d 0x133e26788ee847f 0xc0c68980a513c1))) (q (q (w 0x1af631086bd0fc6 0x27866488b931a81 0xc5c18a82770365 0x34160e98d049a27) (w 0x34fa6a0cca11679 0x9f40d94d6985fa 0x35b618b83151ad7 0x2ccc1a2864b04f5)) (q (w 0x9ee2a382051572 0x18cc3ab833f17dd 0xc5426481b304f6 0x151c05282791566) (w 0x2cf414a8c7f087e 0x17142e387450a12 0xfc1028d628c67 0xfe436080bd0e8e)))))) (q (q (q (q (q (w 0x2f24076847d02de 0x304c13b806b00a6 0x4ac26681b302a6 0x11f628484cb0982) (w 0xca41d38b630391 0x283c0528ab308fa 0x2cf414a829d087e 0x6543198c910b9a)) (q (w 0x2f2223ec24f0222 0x2d8e1618479005a 0x13340b787951ac5 0x182a3cac4c10256) (w 0x17fa6b7c2bd0aca 0x157449d45ff8ab2 0x15a423c4d718ca6 0x32da6bac2c31ae7))) (q (q (w 0x31fc6b8864b0572 0x35c621f8d6f0bfe 0x2ea23cac7950995 0x158c5834ba98a12) (w 0x2fbc5d4893b06aa 0x2f043ca839f00b6 0x3b46b8864d1ade 0x10fc01c8a0f1aea)) (q (w 0x2c1e648824f0bb2 0x5cc0b78085177d 0x18cc23e8b069753 0x11f61278111032a) (w 0x24ea2cfc59f0981 0x5bc1af86c10782 0x1e5409584cd040a 0x41c4ca869f0982)))) (q (q (q (w 0x17345b180ed021e 0x256c5d443c1887e 0x13142668d630ea6 0x1e543268bc100b6) (w 0x35d46b780ed1ae2 0x10fc12785d90072 0x11f451f8c910782 0x2f201cc1950222)) (q (w 0x13c029803f04ee 0x54c60981b30946 0x10fc34f84c10992 0x11f41948a8a88fb) (w 0x81455c8c3b0ca6 0x2f0c0528ab3053a 0x11f65e7843f141e 0x11a449d83f10981))) (q (q (w 0x2df21f8c43f1636 0x174c3a283f108fa 0xfc628485cf087e 0x7340e783071ad9) (w 0x13265008bc088fb 0x142401c847d07e1 0x12642c340398222 0x18ce32883f18c9e)) (q (w 0x256c68f8aa51a1d 0x28742898a8b8ea6 0x161c076865308f6 0x18cc622820516c6) (w 0x3244284824f167a 0xc5255cc5cd0b8a 0x88c2d1824d0492 0x2f412583148447))))) (q (q (q (q (w 0x2acc0d98b0784ee 0x12b44a4833d014a 0xb0c016802108ee 0x358a6b8c10f10fa) (w 0x3b4545ca1d1516 0xa546b88a130586 0x3244284824f167a 0x10e455c85cd0b8a)) (q (w 0x32442848a8a9aef 0xe40888d769517 0x3b45454d77832a 0x2ae46bb8b631517) (w 0xe408885c50b9a 0x141d84ab9832a 0x13d416183d51426 0x93423583250bbe))) (q (q (w 0xc54328864f0496 0x2d6c59e8279188a 0x194a125ca1b0b8e 0xaf423583258abe) (w 0x157c16143b1857e 0x3114328864f08d6 0x92e12585d90762 0x225446880450e31)) (q (w 0x9ec008831d109a 0x6cc23d85130152 0x43c1af8471143a 0x2d8c3018ab3053a) (w 0x171c60d8b5b167a 0x286c0ca81110a12 0x15742384045840a 0x192c65b427b8ca6)))) (q (q (q (w 0xae42ff860304f6 0x1142ec8d751ade 0x2d32022c5090496 0xc8c4e788f5180a) (w 0x2c242fe424b9a9a 0x1b0c360899b0e8e 0x2bea18ec509143a 0x352c68f8d0f0286)) (q (w 0x32442848a1d063a 0x11421681950222 0xc8e01c8ab9049e 0x1140888a8b1ae9) (w 0x93c01c81951572 0x2cca2aec5c70646 0x1d145be833b1636 0x11432683230aba))) (q (q (w 0x11601c824f1572 0x93c191c1b31759 0x17f6284847c8abb 0x19422ffcc1b0c15) (w 0x193a38ccc4508d6 0x2d8c101884d988a 0x1124e7c2bf0586 0x24ca022c1110bfa)) (q (w 0x1f4a267c513099e 0x1e43e587c5108e 0x1d4c4ad86a702e6 0x50c47a44cf899e) (w 0x26ec0b786651156 0x144c3a9874912b6 0x9dc18a8a1d05d2 0x30ec329847b099e))))))) (q (q (q (q (q (q (w 0x29438c860d040a 0x2cf43198287052a 0x142412785c90ba6 0x324450d85cf01da) (w 0x352469a8c02899f 0x2edc31c8adc8e33 0xc740b78a150e32 0x14242e9831d943a)) (q (w 0xe40ca81111922 0x65426780450b9e 0xe60768039008a 0x247c267c6391261) (w 0x17243198d708e33 0x284c5478bd9188a 0xafc14a82c30ba6 0x444284824f0072))) (q (q (w 0x142418e4039808a 0x1160ca81111922 0x22a218ecc911a19 0x11da545c8a10c72) (w 0xfb4208840b165a 0x11ac30543ed93b6 0x4442fe440b8e8a 0xaf201cc0390823)) (q (w 0x2ac22fec1cf192a 0x1d4c2d0895b14fe 0x11ec235851315a6 0x256c53f4ab181da) (w 0x358c0de8753158e 0x287455886530c9a 0xb341e08203020e 0x171428485cf0b9a)))) (q (q (q (w 0xafc0768ca7035a 0xec46b74a7f8536 0x70a1d8c29b167a 0xb8c06a8ab1821e) (w 0x13dc2a082fb0dda 0xa6c53f877f0762 0x2ae62b287448763 0x2ac21d8c3b112b9)) (q (w 0x32043294ab1820e 0x80c43f82bf0e8a 0x1dfc1d882bd03d2 0x93c01c829b14fe) (w 0xe60ca81111922 0xec612785cd1679 0x23946ad80e11019 0xc541328a11112e))) (q (q (w 0x157c5b4864f056a 0x93c59e8c910ba6 0xe40ca82bd03b6 0x1714319487f81da) (w 0x13345654b2d8b9a 0x2b441cf8ace9597 0xa444ad8d0e959f 0x2b3c50e85130ea6)) (q (w 0x2a438a8011034e 0x93c63a85d30646 0x74c50d8c910a12 0x3452148c65108f6) (w 0x2d3612985170806 0x11ac14885e10c65 0xc54328864f021e 0x35c14f82ad0562))))) (q (q (q (q (w 0xe40ca811110fe 0x18ec5c9429181da 0x35144a0893510ff 0x6540888509090e) (w 0x18dc31c892096b7 0x2ea66488ba89243 0x157264acd1d1255 0x18dc497455d8a12)) (q (w 0x2ea4361899b192a 0x18dc5c94cb793c2 0x343655788d91226 0x3b465bc195196d) (w 0x171c2e980390522 0xec61d8824f167a 0x358a68ac63b1269 0x2ea436087471ac2))) (q (q (w 0x17142e781950222 0x130a68ec29101da 0x2d6c5a644c3870a 0x1a8c3a38d230b8e) (w 0x1f240b986c70d82 0xe407681951922 0xc5413282830b92 0x35c14f82b913ea)) (q (w 0x2c2464a4b4d8072 0x1b0c360899b0e8e 0x4ac260816f099a 0xe941fb805f08de) (w 0x1c5465b85d3008a 0x2e405d80b7021e 0x34741168b4d0646 0x27d40e98315062e)))) (q (q (q (w 0xec406b82b9053e 0x142412780ed0522 0xe40ca81111922 0x2de1848b68808b) (w 0xa7c15685e10629 0x2e6127849b000e 0x2dc05c855f19a9 0x2ee50d82bf0586)) (q (w 0x92c3a9895b1a6d 0x92e0ca81110f92 0xafc28482ad1a7d 0x110406d8c108523) (w 0x92c148829f001a 0x11415f81110176 0x284a125c0390b8a 0xa7c00380df1aea))) (q (q (w 0x92c1418315055a 0x93c15f82c30b92 0x207a125c039008a 0x21bc48a89390036) (w 0xb0a148c8a91196 0x109458343b1808a 0x12b41a1833f014a 0x11e4239802312f6)) (q (w 0xa7c00680df014e 0x6dc4564023857e 0x95412880851a5a 0x358428940a79922) (w 0x99405386e30e9e 0xafc14382ad062a 0x11ec2e78aeb014f 0x284c003802d08ee)))))) (q (q (q (q (q (w 0x93c1d881db0b9a 0x92c0ca8039008a 0x444125855c8763 0x29c2438290884b) (w 0xa1c0ed81ef0046 0x93c28482bf0586 0xe402280bb0496 0x174c2128111032a)) (q (w 0x22ac10a892c814f 0x24846928bb8884b 0xab418a82650522 0x76c5098007053e) (w 0x65415f82c3050e 0x92c1d880a7049e 0xe464880450176 0x1a4c1ff89c2808b))) (q (q (w 0x219c48688df09b2 0x29e1dc89331186 0x1b9412b804702e1 0x1fc4b28689137a) (w 0xb0c0168bd2808f 0x11cc23b807f974e 0x73c67240bb88f6 0xec65d38b628497)) (q (w 0x33a2022c4110089 0x136650d841197c2 0x248c49a887f11c5 0x2f8468687428e9f) (w 0x654076824f167a 0xb42568bb090ff 0x284c19e8343000a 0xb0c149874303b2)))) (q (q (q (w 0xd0e26c8b3d17c2 0x444648850910fe 0xe412780450b8e 0x248468a892290ff) (w 0x21fe2e4887e915b 0xaba4bdc2930efd 0x2da2583c7431942 0x2c262e6897b0abe)) (q (w 0x2c1c15e89cd18dd 0x93c686897b169b 0x3b411f810f020e 0x173443f81951922) (w 0x2c1a5adc039008a 0xafc637c55d121e 0x21fc088804516b6 0x2c1c15e4b5b8ba6))) (q (q (w 0x357459e4cb79436 0x31bc59e4ce59436 0x2d6c0228111049e 0xdf43ba4b5b90fe) (w 0xa4c5b485870676 0xa4c67e4775967a 0x34360e78b6e98df 0x71c2f4839f1455)) (q (w 0x131c0f382030532 0x171409582c3057e 0x2e4c4d8817101da 0x356c50e89bd010a) (w 0x2b744b283f9099a 0x9fc0e6850912a2 0x343445685c91a2b 0x24c268ecc910b8e))))) (q (q (q (q (w 0x238a69bc92f0c6e 0x356c56e4cf399e6 0x352e6488d371726 0x182466380ed0ba6) (w 0x356e0e881cd039e 0x3576497863b123d 0x1ba6a1c0ed1a86 0x2f426383c9074a)) (q (w 0x1cc1fc84cd143a 0x35743d8895115ba 0xb6407681b31a86 0xc6c10482c3057a) (w 0x35645b48b75062a 0x7340e78c910a12 0xf2668e8d5b03a2 0xf2468e80ed1a95))) (q (q (w 0x3bc07880a69a87 0x32446a5895115ba 0xa645038041032a 0x350c16182bf03ce) (w 0x34746ad83c9115a 0x4440ca804516b6 0x7c05e40a78072 0xe941cc81c700de)) (q (w 0x26c426284c7174e 0x1e43ea827d143a 0x259c3d8812b00e6 0xfe40e6850901da) (w 0x22b456e84cd12a2 0xb6436b8a1c803f 0x7fc14c8a07062a 0x7c16182bf03ce)))) (q (q (q (w 0x22b40538add099a 0x32442848d5b0792 0xe40228b5b1a3a 0x1c1200fc111032a) (w 0xfa41f383b50092 0x3c40b88477068e 0x1d3c04280ed01de 0x11fc23d81951a8a)) (q (w 0x21bc4658111090a 0x9ea024c487122a 0x93c4bd863108b6 0x24c423d85cd0ca2) (w 0x7c24380450072 0x1dd4498406f90fe 0xe4127887f00de 0x1be00f8487008a))) (q (q (w 0x26f439285c90091 0x171c68688ad12ca 0x1bc00f80391922 0x11ec5ac89308093) (w 0x9ee23d8c56814f 0x24b21e4cd2f1251 0x199449b89251552 0x253458a879d0f02)) (q (w 0xdd413d85cf1aba 0xb6419b845b050e 0x183431882bd05d2 0x194c3288b75062a) (w 0x73c23d85091ab2 0x124053893103a2 0x11400f848700de 0x19e200fcc910072))))))))) (q (q (q (q (q (q (q (q (w 0x2142dc81731596 0x42c68c88e31622 0x1161828d3a8073 0x263448386391725) (w 0x93c59e8045014a 0xa9c07680390b8e 0x9c201cc5c91836 0x16e413c85e912f2)) (q (w 0x21467f86f48093 0x26340ed85470a8a 0xa1c5ee80a50fea 0x93c59e80450586) (w 0x29e05282be80df 0xa9c05383050091 0x42c60489db1836 0xe403740498b8e))) (q (q (w 0xa9c2e485c70b8a 0x1d3440f40399836 0x316a037c8a91482 0x247446d8a15042a) (w 0x29e4f086391142 0x2ea4361899b00de 0x9ee648824f01da 0x238c36bc0850de9)) (q (w 0x236a382c8a91256 0x1b5e450891d0dae 0x347c68788471a15 0x259434489bd0d4e) (w 0x2d8c21f86d70c72 0x76c15f82870e0a 0x2d8a36bcc910586 0x9ec36b4705887e)))) (q (q (q (w 0xe413f831505d2 0x171c2e2810b1922 0x12ec67540398b92 0x8bc2dc87af04f7) (w 0xcac5d38059037e 0xbf4569840905c6 0x93c60d80390536 0xc0c52a40398b8a)) (q (w 0x35c3a7c29f0e9b 0xba405388e290ff 0x2cf413f83150b92 0x2e4c43f810b049e) (w 0x22b464884cd01da 0x17245b140a78216 0xafc3a6829f174e 0x22b456e84cd014e))) (q (q (w 0x17140858c910b8e 0x35a40ca801f0072 0xe600f81110a12 0x1b5c09880ed1999) (w 0x9fc18a82e91806 0x29046a480451622 0xa9c2e385c5049e 0x17246a280851836)) (q (w 0x2eec28740a78216 0xcc43b2878b03f2 0x16642ca83b70d9e 0x1eb453187810ec2) (w 0x2504456852d162a 0x290405389350b8e 0x11ec32b8c91049e 0x24ac48a88cb0a12))))) (q (q (q (q (w 0x121c6b4810b0b8a 0x142401c847f090a 0xe600f81950222 0x157c2ac8c6b0585) (w 0x29e31083f31392 0x1e54262805b1781 0x26c421f8d6f03f3 0x13344b1810f01da)) (q (w 0x2ea436087470a26 0x29c2e98c9101da 0x1dbc18280a48ab3 0x31142568339067a) (w 0x159423b8d7502ce 0xb0c14a81e90ad2 0x14240538559057e 0x50c46945598b9a))) (q (q (w 0x5cc0b780851a5a 0x59c25645699922 0x11cc23c83710ac6 0x65408885588ecb) (w 0x2cf22acc01f0072 0x1af421f89b103f2 0x43c2ec80ed0782 0x144c26689631366)) (q (w 0x93c5d486c10e8e 0x344a0fcc0ed1922 0x26c426443c1860a 0xf040528d6d0eae) (w 0x2f0c63f8a0f0c42 0x112438f43c1887e 0x188463589c88893 0x205c45f88ea8993)))) (q (q (q (w 0x1e2e4b18adc8d7b 0x13245db86bd0c72 0x1d14153810f0782 0x324428481f90b9e) (w 0xe40ca811101da 0x187a0fcc559003e 0x2bec47743c1860a 0x2d8c2168bc712c6)) (q (w 0x156401c81950e0a 0xdc4256461f83f2 0x18841b8c47308f2 0x1d1463f843f02ce) (w 0x1e5631084188e0b 0x252419c83af1511 0x141ad8bb1095a 0xd141a883f6875f))) (q (q (w 0x22c05e806d00a2 0xc6c0d989db07da 0x284c0e8820103fe 0x59c3ca83af140e) (w 0x173c3a2870513b6 0xafc161829d0c3e 0xe40888509049e 0x1460fc8559003e)) (q (w 0x250a036c97d0585 0x7e623d85091392 0xaf459e81ff0629 0x4440fc805087db) (w 0x336a028c039003e 0x7e632986510abe 0x69c5c68acf02a5 0x26c40fc849908d6)))))) (q (q (q (q (q (w 0x126650d810701da 0x258c24c8d3713c1 0x1b043a38513099a 0x12660768c911752) (w 0x156646f8d371725 0xe400f81950931 0x144a24cc5d300a2 0x15a4360874712c6)) (q (w 0x35d42af884c8ad3 0x187e24c82c3057e 0x19ee0e983030cf5 0x117c33d80230645) (w 0x11cc1b8833f08c2 0xb0c0f7824b0b9a 0x311468d829e8047 0xafc30f802301be))) (q (q (w 0x1440888509049e 0xe400f85cd0932 0x11ec0fc40238ba6 0x7e608885091286) (w 0x14c42de845b17dd 0x8a191c6770cf2 0x14401c801f03f2 0x2cb4158829e8047)) (q (w 0x11ac32941f9967a 0x265461f84c10406 0x144c26681f9039e 0x15a45d486c10e8e) (w 0x93c076810f020e 0x2d8c5d381f88933 0x17641278499139e 0x13c05e41f9849e)))) (q (q (q (w 0x6f44ca84c700a6 0xaf459e820103fe 0x13341fc89b10e9e 0x1b043a385130a2e) (w 0x41c11f85691752 0x13e12780ed021e 0x2d8c5d38b0d0e9d 0x22b4648804f057e)) (q (w 0x93c2ec804f83f2 0x16cc31783c083f3 0x1c14f4499860a 0x30fc1018a13167a) (w 0x15a632986510c5a 0x11ec2b485091285 0x654088824f03f2 0x8c0288039003e))) (q (q (w 0x18cc316829e83f3 0x26c40de45b3967a 0x22fc40e461f9402 0xe6c0d3462f91e2) (w 0x179c039801107ee 0x254456e87b107f2 0x187c35e862f0c76 0x10640ff83150856)) (q (w 0x11ac2d981cf187e 0x3b4087810708da 0x16ce2b48a1b0a12 0x20742f3ca330841) (w 0x23aa30fc8a711e2 0x18ec45088170bce 0xba43c583c90c3e 0x284c4d581ff062a))))) (q (q (q (q (w 0x311414f8a8f01b6 0xa1c20c81a70c5a 0x16cc15f82c313b6 0x65450d85690b9e) (w 0xe940de43c9849e 0x1d3c09582bd098e 0x3b4087810712ce 0x2e9c53b45b39362)) (q (w 0x16ce2d982bf0e9e 0x22b456e84cd0f16 0x4f21e4c1950792 0x3b44b387b10106) (w 0x1e34287842d08e6 0x16641db87090e1e 0x14b45318781186e 0x2454520892b162a))) (q (q (w 0x22b449a88cb10de 0x15a42e78d491282 0x11ec23f8485090e 0x65408885090792) (w 0x14c2041c24f0cae 0x7e2185c9710616 0x324402880230106 0xdc2011c039003e)) (q (w 0x22bc0f781bd0b56 0x5c407680851556 0x144c3a9895b02de 0x2d743d78c1f099a) (w 0x142412785cd0b3a 0xa6c17180590256 0x6fa028c2fd12c2 0x2b4c1958ba7194e)))) (q (q (q (w 0xb8c02c85d90b42 0x20e17e89610536 0x121c54c835d0e39 0x16740288c1f08f6) (w 0x654088824f0106 0x258414d82e300b2 0x9ec0df405185fa 0xcac0fccba70f5e)) (q (w 0x1d141178ad3048a 0x16402885cf0ba6 0x93c14d896105c6 0x8c17e80391922) (w 0x9f45a64051803e 0x3b40878107047e 0x9ee12785cd12f6 0xc5413d8d13198d))) (q (q (w 0x9ee17e89c50a12 0x194c2af8cb70365 0x2fd417e831716b2 0x17344bd827b08f6) (w 0x9ee17e8509049e 0xb0c65081ff0ab9 0x9f46a0435d857e 0xd74076823f0793)) (q (w 0xbf44e2824f184e 0x32c459e423f84f6 0xc5418b8653040e 0x2e4a1aec2fd138a) (w 0x7fc3a1447f81da 0x271461382bf0586 0x2e1c23f848585fa 0x17641ae8d45115a))))))) (q (q (q (q (q (q (w 0x93c13d823f08f6 0x6540888c910a12 0x14400f80230072 0x27145a681b28073) (w 0x41c6b582fd062e 0x173c4bd8509021e 0x14617e8315062e 0xc5c0288cb1057d)) (q (w 0xbf44e28509062a 0xe40118111049e 0x317437d401f803e 0xba421088030047) (w 0xa1c14a8099062a 0x20ec648824f167a 0x20a42e38a3f0b8a 0x2b7201cc01f1086))) (q (q (w 0x20e431d80519972 0x324401c883f0b8e 0x7c41e801f1086 0x2cca01cc111194a) (w 0x15f42bb8b3d188a 0x194c328883d0afe 0xe423d84871082 0x172400f824f105a)) (q (w 0x2cf414a8bf08073 0x7c01c883c832b 0x173c3a284c88073 0x7c085883c847f) (w 0x7c642427b8072 0xa1c5e1883086bb 0xba424f8a6515b6 0x20ec13f8215062a)))) (q (q (q (w 0x1142e28c1b032a 0x11fe4148c91049e 0x20e401c8639107a 0x7c13d884106ba) (w 0x2fc43a68b3c8a1f 0x33b42f4455d808a 0x16942ae81cf04fe 0x171441d8a09186e)) (q (w 0x20f441c8829049e 0x262c56e83f9099a 0x2c5453184870072 0x20e431c8c910a1e) (w 0x7c13d884106ba 0x2c4a01cc111194a 0xb8c17082bf01aa 0x20b414d8ca705b6))) (q (q (w 0x143e68684d884f7 0x1dd410382db0629 0x121c42086530a1e 0x3294028455d88f6) (w 0xd7441c863b0aba 0x3244127827b107e 0x7c42180390222 0x1446b4883c80a3)) (q (w 0x7c28481110072 0xe62168204803f 0x2b4c171824503f1 0xbf414d86ed12c2) (w 0x206c011877a80a3 0x24cc4528927178e 0x7c2e387fa8047 0x17342e380228223))))) (q (q (q (q (w 0x7e6143801a8047 0x206a13dc2490509 0x230c433890d0036 0xc4a1aec933114a) (w 0x18dc5dc4313860e 0xa1c070455d842a 0x2c445f9881f0522 0x2072070c9391152)) (q (w 0x21ac48888a703f2 0x7e631b8b7f118e 0x1ef440c8cd71011 0x1a2456e86e509be) (w 0x18dc36441f983f2 0x24dc09880790aef 0x7e445588210fb6 0x99413c831101c2))) (q (q (w 0x8c0c8881a81c3 0x4c407a40238b8e 0x22a43ec881f11e6 0x1e45c540f59272) (w 0x2c8c64a4197832e 0x266c3bd41f99922 0xad418a459d8d86 0x305c09245a19a52)) (q (w 0x4960808b7f08e6 0x1fec2f3c10100d9 0x8c23d801f0b8e 0x187e2e787ec8047) (w 0x18be00f85c50ff5 0x256c319cbc702e1 0x32445aa85170ea6 0x145233dc94b0f92)))) (q (q (q (w 0x1b0402d874706ea 0x3f45e08ba90446 0xccc1c0812701da 0x161c6228c2508ce) (w 0x286c2848b3d014a 0x2d545c486511296 0x173c33d847b0ca6 0x8c317824f0b8a)) (q (w 0x7341038a3a81fb 0x194c5c480fd0447 0x17142e7867b08f6 0x286c5ba8c3e81fb) (w 0x2eb409086508667 0xccc0e785a119ca 0x93c31785c501fa 0x6c3ee40fd8046))) (q (q (w 0x329423e8b3d050e 0x1f843f487e71002 0x2cf21c0c5090fe6 0x9dc1838467855a) (w 0x6ac18d831704fa 0x7c12780fd0702 0x37c5e940fd8046 0x11dc23982c3005a)) (q (w 0x284a1c0c10116fe 0x2d8c23c82c306b6 0x173c33d447d8202 0x321c46b45158b8a) (w 0x93c08082c31426 0x2d540118c910a12 0xc1c606467b88f6 0x19ec35ec1cf039a)))))) (q (q (q (q (q (w 0x171407e862f0b9e 0xb4509467b8a2a 0x10e410080ca8e0b 0x32e08084730586) (w 0x145438ec47b0701 0x8c317824f0cf6 0x18be03c8d088a2b 0x1f7400d896b1a69)) (q (w 0x1fa43f087f31a7a 0x18e44b289bd0cf7 0x1f9c40087ff0fee 0x3f4011801f1922) (w 0x9f4669830681fb 0x1d3e18b831b1566 0x73c0e6827d0625 0x8c127874e8627))) (q (q (w 0x1e3628a80fd0356 0x1f8659e8c6d187d 0x2cf43f082ad062d 0x6ac3c687e98626) (w 0x1454011824f01fa 0x19ec098859c81fb 0x1f9c40087f90fba 0x299228ac0fd003e)) (q (w 0x34940cb467b8c72 0x1f1453287d28f1b 0x2cf414a8cfc8fe7 0x6c40b484d849e) (w 0x249442f88bb120a 0x3114328485f9142 0x21ae59e849d08fa 0x21fe011824f0a2a)))) (q (q (q (w 0x216c45b801b1029 0x2945ee88750a6e 0x3b436b401b850e 0x1e42e487b10a6f) (w 0x9e418a82e90fe6 0xa4431c82950036 0x2cf4143885f10fe 0x3f46488b55049e)) (q (w 0x2cf4143835d0046 0x1af40118b55049e 0x91c426401b8a2a 0x6ac69583170636) (w 0x8c00d81ab0626 0x209c554401b8a2a 0x1f52148c92f124e 0x2e4161435d8f1a))) (q (q (w 0xc5418b8121050a 0x74c15686510c9e 0x1af459e87e10562 0x6c28a8023049e) (w 0xc5c38e80e08173 0x2cf43f082ad062a 0x26f4372835d0d7a 0x2e445689650d12)) (q (w 0x3f4648824f16aa 0x2e600d85150046 0x6c05c81ab0fd1 0x6e011824f0a2a) (w 0x127449e4023990a 0x1274065886a8173 0x38600f87df049e 0x210431c8ce714c9))))) (q (q (q (q (w 0x1f7c2e2883b01c2 0x20f441c8829003e 0x20a4421880305e6 0x161a070c01b0046) (w 0x62c5aa8d2b0626 0x193c23d84ab0a26 0x1994420860d0ca2 0x200c26f82f30f3e)) (q (w 0x20fc0a087470f3a 0x210c011883901c2 0x324400d87df1052 0x3345e2401b803e) (w 0x85431c849e8047 0x17142e387f90fee 0x34fc174810b0ffe 0x1f7c3ee81311922))) (q (q (w 0x7c00d85090fce 0xc6a066c01f0ff6 0x272407f87951a72 0x3862e285cd1262) (w 0x2722065c47b0195 0x99459340fd893a 0x26f40cb82510fb2 0xb5437c86fb0d46)) (q (w 0x2dfc161828703b6 0x93c0708a410202 0x3f4454881f0262 0x38600d80cd1922) (w 0x4043cb80cb0091 0x241c50a88db0fa2 0x17242e38d2b0c72 0x32e065898a8283)))) (q (q (q (w 0x4c440a8c6319f2 0xc4e5aa86c916aa 0x2d5431e853713c1 0x2f7413f831505d2) (w 0x17243e481410626 0x38469585c50b8e 0x306c15380451922 0x247a0a0c01b019a)) (q (w 0x33f2189c6390b9a 0x311421f8bdf060a 0xb0c6ba81e90872 0x14240808b7f19ea) (w 0x99459387d086bb 0x1a8c4de8251032e 0xb540ed86f90df6 0x2dfc10a82c3050e))) (q (q (w 0x228450a891d0202 0x334648831306ba 0x38431c81410036 0x95c0b48b24832f) (w 0x342c14381db042a 0x26f437282bf0586 0x27844b2868901da 0xd7406642519922)) (q (w 0x284a189c1410036 0xc6c091827d006e 0x10fc06988d70356 0x2dfc1618b630872) (w 0x3244284824f0202 0x38431e80cd0b9e 0x2c9201bc3130282 0x22946488bc71a4a)))))))) (q (q (q (q (q (q (w 0x33401b8b7f050e 0x33e201bc1970282 0x205418180e184fa 0x345c18b831b1566) (w 0xdc0a0c18b0322 0x171c45640378036 0x1e40b889bd12ca 0x22a440f87d90262)) (q (w 0xc520cbc10b1a56 0x35d468c8c450892 0x92c0808b7f0172 0x203a189c1970b9a) (w 0x23b21aecaf7154a 0x174c12844ab90c6 0xdc18945158b9a 0xc4e648801b019a))) (q (q (w 0x22b429bc49d0ad1 0xc0c0ff8d668d7b 0x1b2618b831b1566 0x13e1c0847b009d) (w 0xdc0cb824f0b9e 0x6c1898c91019a 0x65c18985d90daf 0x324400d80cd006e)) (q (w 0x3b4514478d849e 0x2ddc1ae821502d2 0x229c44288988f2f 0x212444e88931012) (w 0x25944de84ab0f2e 0x15a2255c6890d4e 0x207c4d58a73091e 0x26f44b38d350256)))) (q (q (q (w 0x123e55786bd12ca 0x85416a816904ad 0xb0c14381db124e 0x1b9424780ed057e) (w 0x1af425586890d4e 0x22a20b4c24f032e 0x32443c681690a6e 0x6c06680370626)) (q (w 0x33ca0b4c6d7049e 0x1a8c12b80850ba6 0xa1c0ed82d50df2 0x2dfc10a81310586) (w 0x229c494881d0202 0x22920cbc63d0c6e 0x17342e381970a2a 0x5a401b80cd1922))) (q (q (w 0x65c02780cc832f 0x173c12780370b8a 0x136c213404f8036 0x120c20180770d36) (w 0x225c3e2812d025e 0x227444988091142 0x1f2412881711092 0x25343a38d2b0b92)) (q (w 0x13c4b28725137a 0xdc0b481971242 0x2c32128cc91019a 0x17641c085b308f6) (w 0x6c12784ab04a2 0x2484648804f019a 0x50401b8169032e 0x13e64280378036))))) (q (q (q (q (w 0x65441784030195 0x34ac02285c90f7e 0x20e407e88410c72 0x6c648824f107a) (w 0x32e01b804f019a 0x93c201871d1315 0x172441740fd9922 0x1af469587bf01fa)) (q (w 0x13c06585371082 0xdc127801b019a 0xc141818c96809f 0x32e0d583170636) (w 0x32c5aa804f1079 0x6e00d80cd006e 0xafc3a28c81137d 0xa6c0d68a7f139a))) (q (q (w 0xdc28787fa806f 0x324412787ff0222 0x29e201bc01b003e 0x27344bd8d6f001e) (w 0xa6c15f85cd155e 0x2b72027c1ad03d2 0x2e449840cb9ac2 0x24c205cc0370b8e)) (q (w 0x48432985fd0b8a 0x191c15f82030636 0x93c14d81ad059a 0x33600d80370172) (w 0x1dd40e78b751935 0x6c1278a1b0a1e 0x34ac2e48c1881fb 0x22b45f9894f1262)))) (q (q (q (w 0xdc64880cd01fa 0x356467c40378172 0xc5c18d82f905f6 0x62c0c8881f1436) (w 0x1db201bc01b006e 0xa6c4bd89cd0bfa 0xba469f87fa8173 0x137c05c87fd0f3e)) (q (w 0x142412785cd0fba 0xdc31e801b1922 0x2e2066c01f1002 0x34fc6b140b994fe) (w 0x1e7c4a682e90e8e 0x1f7426f80b90ffa 0x6c6488509049e 0x1fdc31c88010c7a))) (q (q (w 0x2e601b801f019a 0x2e2066c94b12a1 0x159427b40b99a7a 0x173414d81ad12f6) (w 0x93c31e8d3701fb 0x11ec2f341118b8e 0x32442e381110196 0x44600d80370172)) (q (w 0x6f427b86ed0a81 0x6b432685fd0efe 0x2e20a0c29b0b9a 0x2fda0b4c01b1702) (w 0x263440a87cf0e8e 0x172443a80a5129a 0x1f520cbcbe11a56 0x2ad4095817100f2)))))) (q (q (q (q (w 0x7541578b070482 0x65c4b289bd19fa 0x32441278b3d0526 0x5a4456801b0172) (w 0x65e01b863d0222 0x11dc1008d2706bd 0x1ec423d80ed0586 0x34ac2e487c91a2a)) (q (w 0x5a4456801b1922 0x2ba401b863d0222 0xdd2128c0b9032e 0x34c16c894f08ba) (w 0x6ac09383151296 0xb0c094820103fe 0x32c23d8101057e 0x6c05c8c910a12))) (q (q (w 0x18f40888169115a 0x173c1288197006e 0x2e608080b881a7 0xafc1438291123d) (w 0x2c543c082510172 0x5a44568c9101a6 0xde01b863d0222 0x33e205cc97f04a5)) (q (w 0x22b406540d3902a 0x44655489068197 0x382093cb55006d 0xc5c18d82f905f6) (w 0x49c0c880e1902a 0x49e00d80370316 0x15940c089cd1171 0xa6c0d689610c8e)))) (q (q (w 0x4a661382fd138a 0x142417e81b3062d 0x2cd20b4c01b024e 0x9043d78a6d099a) (w 0xa1413d894b0f92 0x324412785c70ba6 0xbf418b818b184e 0x10420c0c01b024e)) (q (w 0x9c20c8c2fd138a 0x37423e419786ee 0x9ec12087af14da 0x4a40c08191050a) (w 0x49c0b48c27049e 0x1298036 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,981883686357368922),(7,1026919682631073931),(9,9335174024610325102761),(11,810742502202146832),(13,6862900434536332247087),(14,127242025229758921382625287),(15,5829747641377144299545),(17,34458075586179676921987123),(23,95663820357678),(26,16617053857904990317674203731435069449),(27,623969537092509820115260538911),(28,16711753811),(30,516155),(33,6973684499365963677840),(34,16980517037),(35,2596440611528729532909125303001099),(36,9335147008512937492630),(38,126033247002113479417102347),(39,1094501715594821752),(40,76473524226165299106652318),(52,9187564044322604458152),(54,15503917206),(55,6369290704535133481679323564310559),(59,100949106390483070995275783),(63,73148498539327906729279638),(64,282282369181081190045405478946),(65,76473524289235486374322350),(67,87420973490319),(70,73146911885126195412615311),(71,788223404620783751),(72,8301967189356127182993),(76,1085466478122352670),(77,310374907591367572179571845169391344894087),(78,1094498417932353582),(81,927837191354318991),(82,1026919683100868776),(83,139104933011687),(85,1835103),(91,1135044011537268886),(92,1906700021816972425492386522808334),(93,8929260061855977750617),(95,2170445636063934506370168323809294),(101,343045836833112708383660278662171437023264),(102,39881018406491249725507234488975343648),(103,126033542186047456325828627),(105,98967590600732),(110,133055739748507),(112,102815075803164),(121,12550611091),(122,2810231491348079856679914285351016386697486367),(123,87421443252359),(125,1139539913106481325),(126,9298276039463368351918),(127,9335174031211019157681),(133,16980582641),(136,916145150754949518897294696498),(143,102815008669830),(146,14496825497),(147,76168156383363015150788639),(148,415995611083001357531783487519),(155,703177750965524787600633831443),(158,123615100291544634567647238),(159,136903694819497),(160,623996742166805819710770397318),(171,119859250970779),(172,8412728724089973891266),(179,139104530219221),(180,391234996908564330090038943775),(189,264946977058585753522872246294),(190,614091407762758543865824854162),(191,1072104436920664117441204715567),(200,9335137995263617384616),(202,73450729827583533195182110),(203,76473745632148873069215932),(206,4746623651378161852524013831012399),(207,711652313672720417),(208,11946811527),(211,1121521666105114818),(214,16308986022),(218,2089335797133173826439968242941962),(221,29922832695026112912244742),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(226,14905419600110310195234),(227,873791246241448070),(228,873793445264703622),(229,873794545648812170),(236,107214464712872),(240,1324114368224616454),(242,8412728724089973784721),(248,747772005199160331514836926478),(252,41875712484218714876652764249702776879),(254,132503768924305),(258,16711827657),(264,2170465435547780508135207559380998),(267,9298275992726473170974),(269,10994736881380184383498),(272,1139547060938694829),(273,1135035211685724329),(277,837765199746654346),(278,1053944579064430763),(279,1053937981860438154),(280,579413066993516285054074077322),(283,134156727763131),(287,9335174031210347880599),(293,133056410632361),(302,58639839069350577686372486),(317,8855504605810728960144),(320,76473708765689468830515373),(327,1378133375302656018),(328,7505115548279785466268318966800434),(331,1139544311555645621),(335,1089973376486105234),(339,139104530219189),(340,72845898185577620919910594),(341,1072092648307097530813848461337),(343,12550799533),(345,17780290650635751476184418908645834769),(349,1906700021514556485133593624100878),(352,1090000867967975594),(358,1094501165839007912),(365,103916399476766),(383,76472970648190606449524875),(388,136904768397462),(389,1117027414004105366),(391,1751934893556088862),(398,47524647472956074956047890093449797664),(399,23878757080335574443966478),(400,9298280528218313679027),(401,42041866003513379386973340070493716653),(402,136904701575335),(408,14794739153262386675778),(409,76171514204273412018749620),(417,596756620435164747499908038806),(422,1468216364308684806),(423,1468229558448218118),(425,1906774311216278323433512003518490),(427,8412670172896100368519),(428,127007687565462),(430,86446239306232926069579798),(431,1035941177416278150),(438,16174530623),(439,136905372786904),(440,9150593983438795243670),(443,16711819465),(457,12175256455500821782538),(458,12175328513094859710474),(459,12175328519691929477130),(468,1053962173398221003),(469,981897982156300426),(470,1053955576194228362),(471,41210814507842678430268422009872646279),(472,126457662849171),(480,139104597401773),(484,8486529197437651107985),(489,66196252698791761784455307),(493,127008090243273),(494,2332742054721694262400277683683342),(495,131949784440891),(496,8670992152169989972178),(497,108203214805083494590242886),(501,2351385),(502,126456455119022),(504,9187577558973267255464),(505,139104933011688),(509,133605831172243),(516,139100771729578),(517,8966171588594048057495),(518,10671579283),(519,133605159518355),(522,1013428677307007121),(524,1121530463741853863),(525,8892357580805304238225),(528,94904624722236330264117295),(530,9298212957725321977899),(533,134706416558269),(537,1135041812513849533),(538,1522279351851835410),(541,8412665669296540106899),(542,1094498968963555482),(546,626472924476854024459007885506),(547,1089990970819895442),(548,9335151511563211866289),(551,118760745910407),(552,2596440611528729532905826700935185),(553,68917073743777711762563266),(554,130568268577384601418874900),(562,1135041811104358579),(563,1035931830292168872),(564,133605831188693),(570,9039999095636198211734),(575,344406135512991914963578762691325242761246),(578,139100771680406),(580,2535600817008393585952042715947033),(588,9335169527061300019373),(589,9187564044322335940742),(591,316948316837003123958430908442),(592,9335079445721024839833),(593,1026942225639678146),(595,9335079445721964413122),(600,69290938346567771454956415572857290778),(607,106663769268362),(609,990912328638873675),(612,1139547611231699095),(615,136355548946535),(620,9187564042673940971688),(622,2596440611528729537417672732696590),(625,309520072249205630018011766801),(634,138553499295962),(635,9298276039463032750258),(639,120410080493661),(640,104575662488404121520398365),(645,72846193360509895997669536),(647,76171514204273961774571694),(652,136903694819478),(663,194621209395299),(664,1117027414004367540),(665,16242229475),(666,16242262243),(677,1080994218401956011),(683,891425031574079366316253577254),(684,337600322000731824322503923959494848274454),(685,1094502817858281626),(686,21270102388879247088161506612220387366),(691,1540129),(695,8264983612721472995424),(696,3991998106810773545229533037847680853813280802),(697,136905372664009),(698,616563056637858646062888263775),(699,2596448045517006457338991084781582),(706,1117024664621465768),(707,1080992019110232232),(708,1117020816129196200),(711,41875550227429857472329841547200905355),(718,86745039725285669549088794),(719,1058470721767563474),(720,1103513862249234576),(725,1053958323832209555),(726,1639378441399271468),(735,1080994218401956012),(736,1135037413930541228),(737,1135039063399170220),(754,330784038566516350808587468363358592794650),(759,9335169527061367455961),(760,75264044999737504878420162),(764,916132455484479193785522085970),(766,9298276039463569604777),(767,133606837731506),(771,195616893917576365164294520846),(772,9298280542513239851177),(776,129205167038618),(781,16711983320),(782,13651266219368145379410),(783,129202817450008),(786,136905507012789),(791,5801001898112290524254821591261201),(792,1135041812513849524),(793,5801363414084114930360866270601230),(794,1026940026280878283),(799,8892357587952868016288),(802,1103511116020621519),(803,1094501165839032494),(804,316948317648898574874971881534),(806,138555110088899),(810,16711950489),(815,1139544862318362829),(816,5132066196407620016681475903127746),(829,2596448043099487003633642625187887),(836,1945625415687847998),(840,1837539574789636192),(841,14351864145614343323654),(842,111830250545372059864285234),(843,14315123789751604543522),(844,14942159955973048975366),(845,15089733908562725388294),(846,15089887040847405711394),(847,133605361270938),(848,8302021236947219071126),(849,3481903),(850,10588710347877613092878),(851,3547451),(852,76171477310752275358351477),(853,14499591230488700059682),(854,14647165183078376472610),(855,1035943376841785487),(856,3481873),(857,14794739135668052885538),(859,3449113),(861,3416349),(863,3547421),(864,3383583),(868,1139509123223912568),(869,139099832049809),(870,126034796609696959604080660),(871,14499591248083033849922),(872,1801510777770672224),(873,1819525176280154208),(874,136904768463029),(880,67705712620638843091812430),(882,3547439),(884,34458075442046894512341010),(887,3219787),(888,3252579),(889,3383611),(890,264937908971150434294726705166),(894,73148498426724169733521551),(895,3252563),(896,711649014735487006),(897,14647165200672710262850),(898,1035937327380496551),(899,3318091),(900,14942313105852063088706),(901,1035926881885814886),(902,1089970077414260850),(903,15052993570294320398402),(906,131951194357894),(907,3187019),(908,136355549855863),(911,9335151511563211866284),(913,136905372663977),(914,3514703),(918,1751962932847730706),(919,1053922586415644778),(921,125903880405126),(923,3383643),(924,15637749811),(925,9335169527060293624013),(927,3514715),(929,1026923531391565992),(930,15705358563),(933,11946811561),(934,139102986346675),(935,76171292789271641403424913),(936,124806113878154),(938,136355885244595),(939,136355885326525),(942,8412526040113757872262),(944,3449191),(945,3481959),(946,626472622245376600603949727894),(947,139104932921525),(948,13318846477486608433158),(949,3383659),(950,810742502202212376),(951,9335151511563211997372),(952,264948790484262715057731133471),(954,623997044361407791257663946920),(956,307042076661049923723839471650),(957,94905289007684416478355482),(958,1008905284121591904),(960,3416435),(961,3449203),(962,623997044361407791259610415304),(965,4868318085423509423717572179116064),(967,103365704155281),(968,579422437386288075773136437442),(969,12550791341),(970,9335174031211019157671),(971,52178000143478791751583308689352949791),(972,5132063721132041249219137427275970),(973,9187573055923462799573),(975,37783396492988639789695036),(976,17780331215455261638169468966365478926),(977,130306826453197),(979,13651540972480653852787),(980,3383667),(981,1458335),(982,1891582220159402046),(983,139104060407995),(984,316948316837003108563388907534),(985,2842959),(986,94905288935628472513347613),(987,10551947470165694996494),(988,65893393987040003142959250),(989,8043708236831480209423),(992,14094090311),(995,1121529362753642697),(996,927828394320977935),(1008,8929260061856380600488),(1009,139104597278893),(1013,118761350373583),(1015,2596440611528729537417672732696593),(1018,1053941280395296874),(1026,104576695564619044209549341),(1029,75264155693712196463329474),(1042,1135041812513841332),(1043,1135040163111444597),(1059,777458686794480180998057615391),(1061,837749804301860922),(1063,11677581358),(1064,98967926145169),(1065,927821796849270862),(1066,981864992377716826),(1068,1008886590141939808),(1070,1310781),(1072,9335169527061367455956),(1074,15503376519),(1076,15503450247),(1078,417831),(1080,810743601982406702),(1082,1135006073687965820),(1083,102266259095598),(1084,139104932790453),(1085,1117012562744901725),(1086,1171591),(1091,103365838463143),(1092,102816485335207),(1110,136355684073591),(1116,1026919682631098536),(1118,134156726722611),(1120,119850727104539),(1156,8633923006042299809964),(1181,133605361385670),(1183,2332724719933924086383570313297926),(1185,1117024664016846937),(1186,6420237140058287759494),(1187,9335169527061703000269),(1189,1080977169931051089),(1190,1860057022767808574),(1191,316948316947827721182359568416),(1192,316948316947827718983336312864),(1193,316947410622438425180156444710),(1194,1008903084158681232),(1195,133605428519114),(1196,15975150616248928559146),(1197,3547423),(1198,16308986006),(1199,11745280135),(1200,133603280773290),(1201,131956025860189),(1202,1927611017178366014),(1203,316948316837003108563388940310),(1204,12550774938),(1205,417815),(1206,27808651491856696255627278),(1207,131952738099302),(1208,1117027414004408500),(1209,91277847263391892245962766),(1210,8412728722990328021142),(1211,10671571086),(1212,14027399318),(1213,128655411290286),(1214,127008089890966),(1216,9335151508261589835914),(1217,123705729663118),(1218,83572548182049),(1219,14020088512500852293692),(1220,87971601784974),(1222,927840490828922958),(1223,3481935),(1224,16174620832),(1225,1085491219751575712),(1227,2892123),(1228,2842939),(1229,3416379),(1230,2580767),(1231,1134987379708313724),(1232,1135011022429913265),(1233,138550948823200),(1234,72538648572195291275821096),(1235,76472970819351584162988192),(1236,139102986281120),(1238,104575551798932480008347677),(1239,107214867251355),(1240,14765744323),(1241,16980418780),(1242,626465670036407043956284080288),(1243,139099966382240),(1244,9335079443522806939842),(1245,3416445),(1246,3514655),(1247,1121529912374952103),(1248,125356205269152),(1249,14315123807345938333762),(1250,16980418748),(1251,788217906391629963),(1252,139104933011672),(1253,127008089981078),(1254,12550815917),(1256,120411019985043),(1257,716150965162065966),(1258,1843359),(1259,38884097446798925208070512854367158304),(1260,842269348257251467),(1261,1597590),(1262,8892357587952331268290),(1263,16174776495),(1264,34231393810875605332234686593769922582),(1265,38689980082640883326271514),(1266,3416411),(1267,1134993976173994014),(1268,1135044010932404326),(1269,138550344384558),(1270,2744607),(1271,198094285153421644000561152017),(1272,138555109933185),(1273,1117015863494451230),(1274,12685058214),(1275,102815075917971),(1276,139104395567264),(1277,539802914745270832856896209035),(1278,102266259619903),(1279,927837191353917486),(1280,990912328639307915),(1281,1117005967889727583),(1282,783706608773414958),(1283,82473171107974),(1284,8929278060856559296542),(1285,8634085096041432768608),(1286,1008926169741123611),(1287,16309330130),(1288,232756605441688001758707834902),(1289,1035923583082487942),(1290,1035930179480633371),(1291,136355549806721),(1292,12550840490),(1293,2040037),(1294,138553499271261),(1295,8043618173089297318023),(1296,2616715597422667195450545198678042),(1297,11621980254972439969842),(1298,8412701701942118252738),(1299,13688060632172052840508),(1301,1135037413930401964),(1302,1135009372759728295),(1303,3122240455364105195389349438561857214248787978),(1304,16616688715103144019930474951534026758),(1306,8265127720761850642528),(1307,32644945066125572801159182),(1308,1135030266232463564),(1310,9298244482926472691881),(1311,138554639859881),(1312,9150639005139001606187),(1313,138550948733095),(1314,9298194943330168922246),(1315,9298194943330437415071),(1316,247617025176164644919093821506),(1317,133603280773274),(1318,1008927827197264073),(1319,1139531665762648237),(1320,16308756627),(1321,1049431082355728518),(1323,3481963),(1324,10805829727),(1325,139104060407989),(1326,1026923530921623687),(1327,109411771653779054783848495),(1328,32644945066126123295170586),(1329,3416427),(1330,316948317316762585062955171887),(1331,139104597278907),(1332,13355960682153647882282),(1333,76473561128674390548431036),(1334,139100771664026),(1335,111829918476951087208980562),(1336,131956025319451),(1337,14698438810),(1338,1302623),(1341,12617900201),(1342,1228851),(1344,2028466290842674116885172300431366),(1345,123708951306390),(1346,14094229639),(1347,1026942225169875094),(1348,936862535503896711),(1349,1117019163908300858),(1350,1026944424662892738),(1351,115462613680263),(1352,9187505493132019597506),(1353,86441553765684210439553055),(1354,8412728729038447247554),(1355,16980074656),(1356,16309223571),(1357,136903694622889),(1358,10738720915),(1359,125908712800351),(1360,1080963428049485968),(1361,66800641758581733673123995),(1362,10551947470165694996502),(1363,10738720910),(1364,111829992268435379989569586),(1365,133603213492374),(1366,123709555318944),(1367,1876088),(1368,15234949258),(1369,1417376),(1370,102815948423322),(1371,123709823721632),(1372,15705333927),(1373,5111783788315420822729688700616904),(1374,111829918476951087208980530),(1375,711647911263723535),(1376,123705729695894),(1377,927837191353647150),(1378,11946827945),(1379,1094503914617913483),(1380,1139544861244612796),(1382,1121529362955043005),(1384,120410617782426),(1385,133605831098555),(1386,2842911),(1387,1053963822531436699),(1388,123709823754385),(1389,86867525984283),(1390,316948316947827721182896439328),(1391,127007485812883),(1392,693282995252667918627511648273),(1393,846779546028163211),(1394,113260301639771),(1395,70730278001252019864174786),(1397,1089973376485867666),(1398,11812470845),(1399,264948488215860273458540945422),(1400,32342381650910976496230442),(1401,134702725243050),(1402,626472622208523650349258932401),(1403,86441664356061815668711446),(1404,684626310412361752),(1406,86441553675596823252877329),(1407,123708346933398),(1408,134156727894203),(1409,708130114515606412944642097169),(1410,1094495120471482569),(1412,76171514204268461330645159),(1413,11342708881),(1415,1035925232752582790),(1416,1116991675178483832),(1417,873792346357121158),(1418,1873567821649920062),(1419,2596457949944125929702580897972253),(1420,316941969865886788396133883930),(1421,133605831155925),(1422,76473745596118426715701408),(1423,16711884895),(1424,1008885483583037465),(1426,316948316837003123408071114778),(1428,170158963791684686690466828982687254134798),(1429,14497235079),(1431,120960977551507),(1432,16174776489),(1433,8486475166888452751554),(1435,16712106209),(1436,136904298954960),(1437,9335079445721964552386),(1438,126455783997608),(1439,123709823770769),(1440,1121530463741403303),(1441,136903694917843),(1442,11812462737),(1443,130307229155533),(1444,71637267540893067799756994),(1445,103366643761299),(1447,16174547089),(1448,94905289007684416478371869),(1449,86441553689108172293513230),(1451,16309305491),(1452,136904701575337),(1454,9335106460720444039306),(1455,1121523865061335251),(1456,1384583),(1457,126457931743382),(1458,1139547611231781084),(1459,13355892871),(1460,1135044011537268916),(1461,123709555318943),(1462,16980025504),(1463,9298280542513910939817),(1464,1058469622188753101),(1465,1080992019110232231),(1466,623997044361407791260415459495),(1467,708167592396673656004353974286),(1468,12765561280205473407007),(1469,599232500292505204447992463560),(1470,9298276039463033012434),(1471,1458329),(1473,1909596618668884030),(1474,75264118786709951224545474),(1476,136905506881717),(1479,1540145),(1480,9187577552375861838018),(1481,2596440611529356789766573640638486),(1482,986403780672577675),(1483,128651182932074),(1484,10588994098295986184221),(1485,1269907),(1486,14497136663),(1487,87971601760395),(1488,14564352178),(1489,2596440611529356789758327236247569),(1490,1058469622188712090),(1491,1728659),(1492,5801279234161443524493926792945686),(1493,69521315274640093655662786),(1494,1080959579356135568),(1495,86441110967250403264249873),(1496,972886384183664778),(1497,15100936351),(1498,132503701921952),(1502,13651540938945414979682),(1503,927843788423544859),(1504,873796744135131270),(1505,133605831172274),(1506,34458075586179676921987090),(1507,131953878876187),(1508,1035943376841785478),(1509,8486488675484553076870),(1510,104576031423286146071412815),(1511,133605831172277),(1512,1026919682966675591),(1513,73148498426724169733521542),(1514,264937908971150433195214979086),(1515,123159194714208),(1516,117111881121927),(1517,1139540460714762419),(1518,837768498281513018),(1519,9335151502766045298876),(1520,16174768301),(1521,111829992268435379989569618),(1522,68915929865480813361356946),(1523,15638012054),(1524,129660762420795607546544142),(1525,13023932804574365892658),(1526,846779545692659851),(1527,8634067138824709456076),(1528,810742502202261534),(1530,626472622208523650349258989748),(1532,8264857502583775559738),(1533,4178656753193337445729113929236614),(1534,54408008319311827923263546),(1535,1099011912761753775),(1536,1099011915244781735),(1537,1116976276981882908),(1538,9150566928848098377817),(1539,1597599),(1540,1117020816128934038),(1541,837758052048044090),(1543,8929206008213478195335),(1544,8634062630277010899082),(1545,102265185853575),(1546,846779545893945483),(1549,1974499),(1550,9298172442927037055136),(1551,1139547611231781052),(1552,138553297944777),(1553,8265100726655300206736),(1555,16980074672),(1556,25942769225118331704186684376394212782683042488326),(1557,914332989542064274),(1558,74962293209714411527602344),(1559,72846193360509896266252482),(1560,139104395632815),(1561,104576031423286146071388186),(1562,40213812381365273728074638504412446854),(1563,13355929156955920621615),(1564,106662426919046),(1565,128106997809320),(1566,16174669984),(1567,133053390684326),(1568,11745435808),(1569,1089987120784113843),(1570,134704335896755),(1571,1049465171041706152),(1572,1080981022584717456),(1573,72543851184605551442641040),(1574,136901278662824),(1575,136903694696598),(1576,108203214805083494590242854),(1577,16443154598),(1578,12617900199),(1580,16979976365),(1583,16980025520),(1584,9298086833846011830353),(1585,927820694585745436),(1586,133606300934345),(1587,12685058198),(1588,136905372426419),(1589,1099011914909556887),(1591,1080966726920011944),(1592,1360031),(1593,1121530463741403286),(1594,136905574195431),(1595,13355924648408021327914),(1596,725166407867940880),(1597,1080960127500820561),(1598,136905574195377),(1599,134156727894235),(1600,1094498968829124759),(1601,1094507215166333079),(1603,133605361385607),(1604,846779546229465235),(1605,1458323),(1606,123615100178952994481725446),(1607,703177750375228977241928114187),(1608,10603716655),(1609,842261101852893214),(1610,777502516148493539412584366127),(1612,15906332845),(1614,8412589094907258699944),(1615,10603716638),(1616,1026923531391606929),(1617,842270998262898835),(1618,86871619936289),(1619,16308985991),(1620,1026923530921762951),(1621,9335174029561080225960),(1622,106389936675052950703570969),(1623,125356406571176),(1625,139103858811049),(1626,76473302896780304889372851),(1629,1135041810500378803),(1630,5801001906877113450976767297970193),(1631,15385116046009188499506),(1632,927838841628008529),(1633,102816351125675),(1634,318540518807583566203447903529614184800270),(1635,1040456870798917782),(1636,8265123242997524987979),(1637,373896581844267485000561319950),(1638,232750863449850680044907839502),(1639,1089998668676251814),(1640,10588710347877613125646),(1642,623997044361407791260415451303),(1644,1089973376486072489),(1646,747788930603455848545102716942),(1647,708130115142863273691581767702),(1648,54104153325713962316554266),(1649,981897973699403803),(1652,8486529197437449765032),(1653,119857371897991),(1655,75264229480686291741327529),(1656,1035941177416278155),(1657,1117025762320244814),(1658,16308936857),(1659,470969905499491962500187657180306317983750),(1661,1117019162029252638),(1662,131953476337832),(1664,427436694434713813115492078768539509964847),(1665,1026919682966642856),(1666,1139547061408899245),(1667,8634004026296579121167),(1670,1135044011537342633),(1672,9150670527038060036216),(1677,1139544862251368629),(1680,138554572284001),(1681,6125867118507732276264404146053134),(1682,1080992565912002603),(1684,1080963428250927248),(1685,16174489745),(1686,7600896314764337471503),(1688,5801323792446886967176447178268689),(1689,95668115587118),(1691,136355684155511),(1699,708174246064032524094700519455),(1700,9150422813660022513722),(1702,58491062362195244701993486051009331232),(1703,9335079424828491792552),(1704,9334899280843396972712),(1705,1139513522142937256),(1706,6641602578040524382241),(1707,9298275989428407902297),(1708,1135044007845830825),(1710,133057014972535),(1711,131949784735837),(1713,7140022271286031101436025530712096),(1714,133053592060070),(1715,810746350761476216),(1721,127007687237782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314894 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5a40e681010909 0x4a6093801b0252 0x4ac05c80850c3d 0x1024171897b041a) (w 0x9dc13e8ca10eda 0x9940c581290356 0x32441278c27062e 0x6c17e89c5003e)) (q (w 0x9fc674401f824e 0x93c16d85c7062a 0x6c00f8be1106e 0x121200dc01f107a) (w 0xbf418b86530242 0x49e03e86f4803f 0x1443e815b12ed 0x2d8c161843f1426))) (q (q (w 0x1724094ca51021a 0x5a600d85c7049e 0xa540b481cd1479 0x6c12785c7148e) (w 0x342068bfa82d3 0xe9461c4181853e 0x137c63142518652 0x9c656e895118c2)) (q (w 0xab418a82b118f9 0x93c5238a3f0fc2 0x137c60142858036 0x26141388d4d1aae) (w 0x9c62e4894d0e8e 0x2fac6564313915a 0x22a429684df0c1e 0x228c4508809114e)))) (q (q (q (w 0xc4c01e87e71156 0x291c1438285115a 0x5a400d824f130a 0x25620b4c5c70b8a) (w 0x1ba2142c21507be 0x3243ea85a904d2 0xb4c333853f054a 0xc5417486650842)) (q (w 0x8546af828504ca 0x24cc45286a70bd6 0x1d4c3a489bb124e 0x1b2064c94b0a2e) (w 0x324036c47b021a 0x17340b4801b0ba6 0xf445240c9930a 0x3260b480c9054b))) (q (q (w 0x4340948a2d0585 0x6c2e78a47052a 0x1762189c24f0192 0x28b45094329849e) (w 0xb0c20c8c45151e 0xa540b48329021a 0x6c064824f148e 0x133c56e43138626)) (q (w 0xca648f881b09be 0x301428089990f69 0x300c239842d087e 0x24cc452832908f6) (w 0x26140b48313021a 0x3241278a47050e 0x3260b482a50036 0x291c69482ad0629))))) (q (q (q (q (w 0x250c06543138666 0x93c2e680cb8626 0x3240b4801b0a12 0x16843274313930a) (w 0x17b4497432996d2 0x26ec49386650842 0x144c3a987490d4e 0x229426f82f315ba)) (q (w 0x30fa1bac81b1266 0x11ec32885a10abe 0x2614127832906ea 0x3240b482a50626) (w 0x34dc6af8adc8627 0xc4c0368933130a 0x5a406482a50036 0x3244c282a50196))) (q (q (w 0x6c284824f02d2 0xc1c0868c6680db 0x69418b831b04ee 0x2a9a036c01b00da) (w 0x21f45034087810e 0xc6c02189a08193 0x32e07c81a3062e 0x61c0298a9d140d)) (q (w 0x3e406580f70306 0x1b600d806d0346 0x321c1b883e11635 0x2b7c50340cb887e) (w 0x60c0c380530142 0x4344ae40a1821a 0x3e62e3850e81ef 0x5a63ec807d11c5)))) (q (q (q (w 0x294a189c3c515ad 0x150c2ad42098412 0xdd613e88508653 0xb4a168c03d05a1) (w 0xf416a42d3807a 0xb3e01e82ce85ab 0x25ca187c03d061d 0x13f42804381807a)) (q (w 0xf860858d0487bf 0x3222208c1d30931 0x73c304442781ae 0x11f62838a1088bb) (w 0x2f52034c57f00d1 0x42c6864483807a 0xa060e98280891f 0x122224cc4571895))) (q (q (w 0xf45bb419b8336 0xd4e01e83528913 0x1de2255c30d1979 0xf459244cf8a7a) (w 0x13f62ba80aa89b7 0x127a280c5071725 0xf4698449f807a 0x144e55182e48a1f)) (q (w 0x2dd228ac03d13ad 0xcec04d45379436 0x14fe50d8cd48137 0x30a2148c6390521) (w 0xf466245418332 0x156e0d189888a87 0x10822b2c5031865 0x14142554421807a)))))) (q (q (q (q (q (w 0x4e0e780128957 0x14022b4c03d108d 0x6bc2874501861a 0x26e002809a8a1f) (w 0xf92281c50319ed 0x1aa408845758806 0xa1c05287f50e1a 0x16ce19d8c228223)) (q (w 0x13ec1e883cb0bd1 0x17a21e5c437098e 0x5f42238a2b0b66 0x47c0e380570796) (w 0x79c13f82030a2a 0x2f84161834316c6 0x172413887ab0532 0x62c07c85c7115a))) (q (q (w 0x301c08681a3034a 0x93c284801b01ee 0x61a07cc06d0b8a 0x2364fb8183011a) (w 0x6c07b80f9021a 0xa4448f40f780da 0x2540e040f99262 0xafc43e85d90532)) (q (w 0x52456385fc84e3 0x19340a08c39059a 0x5065288ca70536 0x2ad467e81e904e1) (w 0x6f402a82930586 0xb0c15f829910fa 0x9c64bb8c07021a 0x5e40a68c0f023d)))) (q (q (q (w 0x131c0be4291821a 0x184416085c307a2 0x15c0d1850904e2 0x301c43e81bd00aa) (w 0xafc14c829112ee 0x14da0bec10d0586 0xb0c149817d1612 0x6c127810d057e)) (q (w 0x1b404680f700da 0x4344ae801b021a 0x1212046c01b00da 0x91445c40f78442) (w 0x9c66948af482fb 0x2cf2166c13b1631 0x2b7227dc6750562 0xf456e4515854a))) (q (q (w 0x131c1d180cc8b67 0xf43c585b3099a 0xc52066c5c5114a 0x249a2d9c3031a52) (w 0x9c418a45c394ca 0xebc2ec427185fa 0x5340a28a0703de 0x2584171805916ba)) (q (w 0xbf4138829b1556 0x68c0d28c07021a 0xba453e85c2828b 0x145445284cd0cee) (w 0x434185818b115a 0x2340a281a50b66 0x9c612785090036 0x36c06f835917f5))))) (q (q (q (q (w 0x1eac185c29f001a 0x301c086827110d2 0x2340a281a50b66 0x9c612785090036) (w 0x13441ef89971ac5 0xc2c4e54359980a 0x11dc239807f10d2 0x301c086827108f6)) (q (w 0x2340a281a50b66 0x1fe12785090036 0x624095871913c5 0xb0c1d78a07012a) (w 0xa1c3008bdf05d2 0xdc421f8443057e 0x1d1445285d902ce 0x5140d18c07021a))) (q (q (w 0x1fc12785090036 0xcf46804271811a 0x25f45ef88ef095a 0xafc161860103d2) (w 0x10e421f824f0b66 0xf43a986a70eca 0x10fc4a5819d0a2e 0x43413887650ba6)) (q (w 0x5140d181a50316 0x1fc12785090036 0x68c2848943011a 0x1034575407f8036) (w 0x16cc07b818b019a 0x93c00d810d034a 0x23403f85cd115a 0x1fc2e680f70176)))) (q (q (q (w 0x93c046801b021a 0x23bc1ef881a8177 0x1cdc5b1842d087e 0x3364a585170e8e) (w 0x32e21f80cb1791 0x9c63578a1f1791 0x3522066c0cd1149 0x10b40668c0306b2)) (q (w 0x3dc05d80cb04e2 0x142403f85cf0b9a 0x6940c5810d011a 0xa0203fc01b0346) (w 0x271424281cd0092 0x310c5b140bb85fa 0x17745ed40cb857e 0xc0c18a82bf019b))) (q (q (w 0x3de05d85c90196 0x29944f1813b1031 0x207c31c881684e3 0x1bd2166c271059a) (w 0xf416688ed0f76 0x1a9c168419d833a 0x30141ef813b0e82 0xba40ce8c031a92)) (q (w 0xa1c30081db17be 0x59c28482bf0586 0xdc421f842d0e8a 0x1d1407b81670b92) (w 0x68c0d2818b0a12 0x43403f80bb0b8a 0x1fc2e3808d0036 0x2ee148896880ff))))))) (q (q (q (q (q (q (w 0xb0c15f84850532 0xfd423c419d821a 0x36c06f897717f6 0x67414f8007001a) (w 0x16cc08682bf180e 0x1e5206dc1a50216 0x42c16180db014e 0x434046824f00fe)) (q (w 0x2a7437e407f8036 0x322053c10d030e 0x60c0c38053153a 0x6c03f80c9821a) (w 0x36e2e488d480ff 0x4c444d40df810a 0x26f415f81710536 0x61e3d8896501da))) (q (q (w 0xb8c02c89cd045d 0x2fd2148c29b12c2 0x11443e242cd92f6 0xcf61328c268617) (w 0x14c429186451891 0xd662748ac912e2 0x3540288ab90589 0x1ebc2748155002a)) (q (w 0xb8c02c822f048a 0x35617e829b12c2 0x1314260829d1855 0x168419941558c16) (w 0xcac30142459722 0x266c69282d286e3 0x15ba1d7c2e90d86 0x1e7a1efc991176a)))) (q (q (q (w 0x4ec41043f589ae 0x12b637e898288a3 0x1e7a28ac1930f79 0x240447f8903143a) (w 0x1e40c78b528a2f 0x210c3ed88f51042 0x2be43ef456f9922 0x210c0c688208b87)) (q (w 0x20f40c6881a8bcf 0xbec17c8b108bdb 0x2bda308c3170c13 0x63428a461f831a) (w 0x63c57b45158b86 0x259440880ed137a 0x1f343be889b0086 0x34ac4c8883307be))) (q (q (w 0x10e18b831b048e 0x35640ec8d671939 0x91c50d863d05f2 0x73c1038b6887bf) (w 0xad4034864e8c8b 0x26f42444069855a 0x17bc292466792ca 0x3f432346a989d2)) (q (w 0xad460089f48d5f 0x9c447646bd852a 0x9046a8427194ca 0x2db417e89610632) (w 0x1bb627485268daf 0x1bf617082590579 0x21c238ec5d110ed 0x1d2643b82f905f6))))) (q (q (q (q (w 0x183c34b82c90335 0x223444188451102 0x33f20cdc2f505ee 0x91c17c875384de) (w 0x30f43a483168ecb 0x2bf441e47499322 0x1dfe2eb88968ef3 0x2cf23c5c2730635)) (q (w 0x171414d85cb0bfa 0x137403c87d28bfb 0x20f43f787d48f1b 0x1fbc41c47b59922) (w 0x1ed23ddcc910fa2 0x23f40d487cf8362 0x222c0c588ad00fe 0xdd43da47d384ca))) (q (q (w 0x17b43fd47b584ca 0x32418b82f90f6a 0x17b644587d3115a 0xafa3eec1a911f9) (w 0x1f5414380791996 0x23f40d8883d01f2 0x2c543c0818b00fe 0x1fc3ee88ad1922)) (q (w 0x222c2f6831b0fd3 0xa6405d80a48bdb 0x23dc16182bf03fe 0x6940d4810d1a52) (w 0x1fbe04284dc8177 0x32443f9c8d51066 0x6c469487b48fef 0x22b40c580bb0fee)))) (q (q (q (w 0x99403f85ed0b9e 0x1fdc0c688108177 0x1fe603f87f105b6 0x149c2d1848d0c69) (w 0x198c26685a50a4a 0x20fa422c60f0f3e 0x834422881d031a 0x7443da82530bce)) (q (w 0x14cc5d687c90ff6 0x1e7418b82e904ca 0x32445c186a3129a 0x1fba422c8ad0192) (w 0x324c3b6898d031a 0xbe46488b0b01c2 0x63440f40e1862e 0x21143da87ff1082))) (q (q (w 0x1fe417c8ab301c2 0x99405d80c9062e 0x2ee45685ed0b9e 0x62c45687cf0ff1) (w 0x32a445b869881c3 0x163c36d8c390032 0x111c0db82350436 0xa6424c8257008e)) (q (w 0x4ac06281db05ae 0xb0c15f89db16c6 0x1a8c4de80ed02e2 0xb2c5c189650f62) (w 0x1f242e7858b0a66 0x38447e81b1107a 0xc540c587dd1922 0x22b405d82af0636)))))) (q (q (q (q (q (w 0x222c03f85ed0b9e 0x1d144bd84f6808f 0x18e42f240bb8536 0x24044818a1d11ce) (w 0x21ec25840e191f2 0x259448f86391272 0x5ac36189bd11de 0x3840d887c9107a)) (q (w 0x222c0c5807f1922 0x2b1c174812b02a2 0x6f418d831501da 0x1abc0a08c8b057e) (w 0x2ec2e78ca7035a 0x11e023829b0c9a 0x72c0f58093023d 0x4343d582990586))) (q (q (w 0x78c67e4093980e 0xafc161829301c3 0x24c02341418f26 0x96c63782e08127) (w 0x72e3c9831104de 0x98c04780890e29 0xa6463782d703c6 0x23c07082bc811f)) (q (w 0x72c18a81b305f2 0x23e02387930126 0x1e820e5c1cb008d 0x13fc538421b8266) (w 0x256c3ce816d0cca 0x1ec3c487a900ae 0x237c07c82630e2a 0xb6416b80ed021e)))) (q (q (q (w 0xb0c2eb82870532 0x1f5467e81e3057a 0xba464f8933104e 0x72c18a82f91262) (w 0x24c0c5808f0362 0xc6a047c0470f26 0x11c04783170eca 0x4ac0c58966811f)) (q (w 0x20f417c82df062e 0xafc15e80ed04b2 0x5b63c987530526 0x1e0415e828701f1) (w 0xbe407088ad162a 0x1e4c456816d062a 0x23e0478093008e 0x6b41308a1909ed))) (q (q (w 0x17443a2808f0536 0x1fa44454047808e 0x1fc47e408f8636 0x49424b888b0127) (w 0x2dfc14d808f0fa6 0x1e4c070416d808e 0x404161829302da 0x48a070c04716fe)) (q (w 0x1fc07587f70316 0x2bfc5d8888b0922 0x9c01680210ab6 0x9940ff8a13000a) (w 0x8608082c313b6 0xb6c445803711f9 0xc540c581a3035e 0x173c2e880210636))))) (q (q (q (q (w 0xa4c14d88ad01c2 0x860238b7f01e6 0x9e61f81ff0fc1 0xc5c01381cf08cd) (w 0x1d4a01bc08f0fa6 0x1e0407c404784da 0xa1c047c8ad162a 0xd94389834c81c3)) (q (w 0x2e8c03a813d0aa6 0x1f54452852d12a6 0x24bc4618927123e 0x259c3d887ad0ec2) (w 0x23c0ed883d0372 0xafc15e80ed021a 0xdc139818b01c2 0x27044568021054a))) (q (q (w 0x8401b804703ae 0x11340ed8570806f 0xa1c1458649057a 0x198c2d385a90a5a) (w 0x249c07c88a50f3e 0x24bc43388c3104e 0x1e743c08761123e 0xa944a68b150f5a)) (q (w 0x24cc49882e9115a 0xde01b8021062a 0x27f403f8c0b0191 0xb4203ac03d10ee) (w 0x2562047c0ed14fa 0x23c30f40e1842a 0x3b40868778811f 0x1f5415f88ef0ff6)))) (q (q (q (w 0x9cc14a8bcf19ea 0x11e4528745008e 0x994023828510ed 0x1a244ad89271266) (w 0x247c31c88a5007a 0x253c0d58c7a808f 0x2c5c26f888b1286 0xf449988fd00da)) (q (w 0x23a036c18b114a 0x6a43fd883d178e 0x256c40d806d035e 0x229401e86890d4e) (w 0xc6c18a82e900db 0x8448f8639008e 0x4344c14037806e 0x11e03980791082))) (q (q (w 0x229201bc0371261 0x174459e408f8042 0x91c0ff8307055a 0x3ae18b831b1aca) (w 0x14a2079cd29004d 0x3ac01b41238852 0x2ebc3ea40eb8042 0x237c09ec83d178e)) (q (w 0x23f42e781a90362 0x1a243cf895b09be 0x206c179881b0316 0x23c01e80eb125e) (w 0x23e01b8021115a 0x1d3c5598aa1060d 0x61a075c5d1062e 0x18e448f416d810a)))))))) (q (q (q (q (q (q (q (w 0x206c179806c830f 0x23c07588a5030e 0x8649980370042 0x26b201bc4cd0f3d) (w 0x1bcc39b82d1117a 0x6a40d8813c80db 0x73c66c408f8316 0x4f62e8888a81d7)) (q (w 0x284c3be802d15fd 0xb608082c303fe 0x56a010c0211261 0x18720c3c183173e) (w 0x4ac53886a1085a 0x256c3c080ed175e 0x1f543448b150ab2 0x6a40d88c91107a))) (q (q (w 0x237c445807f11fa 0x62c4978d37104e 0x842ea80210ba6 0x226c17985168397) (w 0x20f211ac9031022 0x175407e42598f62 0xbcc09882d081fb 0x1f544de8b0284db)) (q (w 0x23f43bd81b10df6 0x206c4938bc7107a 0x1f7403a818b114a 0x173407e887700fe) (w 0x2e20e5c0210396 0x72c499428580f2 0x48a0e5c0210baa 0x15ac1aa846d155a)))) (q (q (q (w 0x7440f48207198e 0xc5c18d8247175a 0xbe418d88fd06ea 0x174c445807f062e) (w 0x72c01085cd0a6a 0x20ec2ae883e8247 0x63426e42a59052 0x20243f38d2d0c6e)) (q (w 0x11f467942df914e 0x341c12a434d93c2 0x2072070c6e501c2 0x18dc1aac7fd031a) (w 0xb7c1a680e10d12 0x38643b85d3054a 0x20fc40183f51061 0x173407042a59086))) (q (q (w 0xab46338b7f01da 0x1d46b2830703b6 0xba413282470246 0x8406483170636) (w 0x2bb424f40e18396 0x91c35e83068247 0x122216fc3170636 0x22945e38319075e)) (q (w 0x3f416f434d84ca 0x17540e5802101c2 0xf6c1a240218042 0x86010893081c3) (w 0x492050c8690141 0x172401040fd892e 0x239c66484b2824b 0x1e1c1e5873f143a))))) (q (q (q (q (w 0x47c5fc85f500ae 0x80c21685ab0382 0x2d8c15f8ca904fe 0xb2c5f082c30686) (w 0x14b447b8c07021a 0x49447c85c511f6 0x22b403f88ff0c1e 0x138a08fc1a30042)) (q (w 0xc3c30784870336 0x22343e188810fca 0x68c08f802f100e 0x34cc03f8832823f) (w 0x224403f89028337 0x68c0b2811e8347 0x183c2968cbe823f 0x23fc47d8b15050e))) (q (q (w 0x6cc03f8b7f11f2 0x68c08f836d1a66 0x47e01085c5115a 0xa9426681510989) (w 0x2cc40e382e90f3e 0xafc59e8c8b021e 0x10b441f882d06da 0x28242fb85f5050e)) (q (w 0x1e0441c883f042e 0xdb445685c5162a 0x1e9c5b141cb8042 0x1f243d880ed057e) (w 0xa963078b150f02 0x842155c6190555 0x1f5c07882ab04d2 0x24443fe881d1252)))) (q (q (q (w 0x76c12b82a5118e 0xafc16182e9050e 0x99407680c5062a 0x1f2426e87b102e2) (w 0x26f40d7818b024a 0xbc34486e512ca 0x841b688ad0b8a 0x49608f81a90396)) (q (w 0x17ec3248613051d 0x1a6435086eb085a 0x314078812b025e 0x1e43d8817101da) (w 0x20043ed856f0a5a 0x249441089371086 0x49443988cf125a 0x259458a89bd0f02))) (q (q (w 0x6a40d7836d005e 0x171416588ad023e 0x5ca062c18b0042 0xa1c15f80ed01be) (w 0x26f43c0811f8bee 0x259458a860f0a5a 0x1fc47c88ff11f6 0x68c1b68d330336)) (q (w 0x62c06281b1034a 0x31601085c5115a 0xc5c59e82f90221 0xdb458a8781115a) (w 0x3144c88bb50192 0x31645680210b8a 0x1664095842d0985 0x14b410a877b0c92)))))) (q (q (q (q (q (w 0x2c5453186890d4e 0x171447d4111807a 0x1e7c2668111024b 0xf430782f3046a) (w 0x68c47c88ff1022 0x1fc45681a91136 0x14b408f411190ee 0x20cc47f88fb0c1e)) (q (w 0x26f403f81a311f2 0x21dc58a878112ca 0x14b43c6411f86da 0x1e0430785f71412) (w 0x9b441f419b962a 0x1eec0cd881d114e 0xa1c156831504ca 0x1a9c51f8b3d0fc2))) (q (q (w 0x66e1b688770d12 0x72e0c5811f0362 0x2084421862f0fb5 0x47c0d881cb1156) (w 0x62c43b8965137a 0x8408885c506da 0x5c2088c0c5115a 0x226c098818d01be)) (q (w 0x10c4de87f11022 0x1fc456883312ca 0x18fa021c02106da 0x20fc42182f3006e) (w 0x20a44018837105a 0x229c5a8892881bf 0x14540cd411f903a 0xba401b85268337)))) (q (q (q (w 0x47c0cd81fd0846 0x1a2435380fd10ee 0x1714053836d01be 0x29c0218021115a) (w 0xde06288770222 0x2140cdc5c911c9 0x200409885e702e2 0x37c01b88ab1042)) (q (w 0xdb44568965137a 0x29c02180fd0042 0xde08880c510ee 0x17ec3248617051d) (w 0x1a84495842d0a5a 0x23cc34c85c50dd6 0x3c40958131025e 0x5c45a980ed01de))) (q (q (w 0x11c4de87810f62 0x1ffc3ec8965162a 0x6c440f836d1082 0x840c581a9035e) (w 0x240449c88cb10de 0x2644308404380fe 0x29c2e281f8818b 0x223c49a8043018a)) (q (w 0x8445680371246 0x239a01bc0210b8e 0x127c143813b1786 0x18e4179821514ca) (w 0x68c47c881111f6 0x21dc03f87451136 0x85456d849e8087 0x20ec418863905e6))))) (q (q (q (q (w 0x20a441c88031086 0x1f1403c8b52814f 0x1e5c062c8991012 0x1a244de86a7063a) (w 0x6c40c580df92ca 0x44601081a906da 0x23ac3bd899d0955 0x228440b8a150fa2)) (q (w 0x68e31c8925123a 0x6a40c580a70222 0x11a45be41118362 0x4440e5c43f02aa) (w 0x17143a280430352 0xdc01085fd10ee 0x1bec0238be88223 0x325442087d90262))) (q (q (w 0xf40d481b1103e 0x62c08888a91202 0x17f443b807f0b8a 0x37a088c0370042) (w 0x2d3c05385150346 0xdb443b804301fa 0x1d1408880c90396 0xdc01085fd0b8a)) (q (w 0x21ec5a780f48087 0x72c02189391082 0x17143a280c906da 0x44401b85fd10ee) (w 0x99409140378042 0x4340c1817f0256 0x10e01e8689042a 0x1ba436c800103c1)))) (q (q (q (w 0x30da053c1b90d56 0x7d405385390a7a 0xb4c12b82390546 0x37e10a83810ad2) (w 0x1b1c4cd8a630d46 0xda07ac1430d86 0x842e580210b8e 0xde17e82cc8043)) (q (w 0x3244088c7c904b1 0xf24445818b115a 0x27140ce848501da 0xdc2e7841105fa) (w 0xc5c0108c270042 0x512091c02105fa 0xcac36b80510352 0x1d141178ad3039a))) (q (q (w 0x20c17180590b9e 0xbf4091829b12c2 0x2cc40c840518042 0x146010805105fa) (w 0xbf457a825b1431 0x8402885d1184e 0x258413082bc8247 0x1444ef81230536)) (q (w 0x136a028c02105fa 0x20cc1438131042a 0x2cf4408889b11f6 0x3cc0e781b1034a) (w 0x48e43b807f004e 0x9a0a2c1f11075 0x22b4010812316da 0x5fe18a812380a2))))))) (q (q (q (q (q (q (w 0x60e10a8bc7093d 0x23f40d488a5124e 0x21dc03f817f05d2 0x48c18d8051115a) (w 0x6c40d287f28247 0x1fc132807501e6 0x22b418a818b10ee 0xc5c02881230b9e)) (q (w 0x5fe4f0883281e7 0x4340bf81b10221 0x62c065807501da 0x48c2e788ad00fe) (w 0x3cc181805110ee 0x9c18d41118042 0x8407983030222 0xa9c3da40f380a2))) (q (q (w 0x8418a80f30e8a 0x552088c05110ee 0x2b1459e412389d2 0x4c402380b882ff) (w 0x21dc520881f0fb2 0x1f4410a8284808f 0x11c31c891d142a 0x6c40888cfb1516)) (q (w 0xc5413288fd0352 0x14443b807f00ea 0xa1c2b441118316 0x48e21f81228323) (w 0x43416181ff0251 0x20cc31c87ee8253 0x1fc47c890111aa 0x137441e419d84ca)))) (q (q (q (w 0x6740d887190f92 0x1d418a82650252 0x21dc08885cf0316 0x19ea088c0f300a2) (w 0x23e448088fb050e 0x4340d482bf1136 0x4c424f412980fe 0x20cc4088639042a)) (q (w 0x226c47c890111f6 0x26f40c1831c833b 0x1c6443b88a512ca 0x4a40ce81b10246) (w 0x1d40c5807f0e8a 0x1fc3ee412990ee 0x204431c816c8307 0x23e448088d51066))) (q (q (w 0x167c091416d8316 0x20f20d1c43f09d2 0x22940d187c90cce 0x6c438c81b98b9e) (w 0x4a42e7818302da 0x62c08882e900ea 0x3cc028887700fe 0x9f406241118042)) (q (w 0x20a45ee89bd031a 0x9c44b287e71012 0x1b2431c870a8253 0x31aa0b6cab303fe) (w 0x145459f84150cde 0x5b416180ed06ba 0x230416886fb137a 0x48c0948cfb1516))))) (q (q (q (q (w 0x5fc016819d050e 0xc6c03a8ab305d2 0x21dc03f80c9062e 0x1d140108b6d00a2) (w 0x4a608880f30bb2 0x9f44c687ef0329 0x1fc47e82650372 0x32418d80751566)) (q (w 0x2db407981290b9e 0x14443b80210222 0x200c0cc87be80eb 0x34a0c1c5150b86) (w 0x9f40ca876d031a 0x26f41ae41958306 0xb0c16880ed0df6 0x1d467d816d1182))) (q (q (w 0x23f40d188a5032a 0xba40bf802d050e 0x32418b831b1566 0x840888b6d00fe) (w 0x3cc02888770252 0x34c0c68bf0805b 0x1d60c182770eda 0x317c1398c7b12a1)) (q (w 0x23f401e8c5919fa 0x14445680eb114a 0x3ce0c58021005a 0x6944b1843f02a9) (w 0x2b744a884cd1296 0x229447e8639007a 0x3cc2eb8931123e 0x17443a280510316)))) (q (q (q (w 0x310467e40f3805a 0x3cc5b68111936e 0x24ba079c021005a 0x78c4a98cfd054e) (w 0x3164161834703b6 0x250c01e810108ee 0x1d1448f8927114a 0x174402880f308f6)) (q (w 0x237a079c021005a 0xf404781298bae 0x26dc67e4155914a 0x556075815516da) (w 0x5b6452803d011d 0xa9c2eb88df0222 0xf44b289bd02aa 0x24c448f88a50c72))) (q (q (w 0xb42e8874501e6 0x36a016c0510042 0x3b408688330a02 0xba41438a6481b7) (w 0x3dc0248b31057e 0x226c47b818b01b6 0xb401085c511f6 0x1fc47c89010c72)) (q (w 0x1df206dc05110ee 0x36c4c88b6d13f2 0x21dc03f802d0042 0xc2c41440db80a2) (w 0xb1c07286cc81e7 0x133c309828b05d6 0x85461b8599076e 0x1efc504826704d2)))))) (q (q (q (q (q (w 0x20fc411883b0fbe 0x1f245d481451006 0x62c43b86570b92 0x17140d881af0352) (w 0x2bdc40b415594c6 0x2bdc40f41959072 0x3cc0ca81551082 0x2c5407689bd0dca)) (q (w 0x22b407b89650d12 0xdb40d8818b10ee 0x31441440f38352 0x314244847e818b) (w 0xdb40c58965137a 0x3de0d481b10f92 0x37e48e80df11d5 0x9a417583bf099d))) (q (q (w 0x1bc52f856504ce 0x1f6447988e3008e 0x18e4437892b103e 0x279453186a301be) (w 0x230436186c71336 0x3dc5458cfb0912 0x17ac09185c90f92 0x6a40d8836d01e6)) (q (w 0x17143a286570316 0x14443b802d0042 0x17244c6404781b6 0x169435480090716) (w 0x1c342968c370b32 0x17143fa82150e16 0xb4c09188c080df 0xe04132831905d2)))) (q (q (q (w 0x1bc2e4898d010a 0x1b943538a6317e2 0x18e43448b150086 0x2f745888215007a) (w 0x2db44fc870b0fea 0x1d1406d80471322 0x14401088770b8a 0xb601685cb005a)) (q (w 0xb401085cd006d 0xb42e682fd0522 0x3d454940478042 0x21da028c085007a) (w 0xda023c0470126 0x8401685cd01aa 0x18ca01bc0470352 0x20f469b8965137a))) (q (q (w 0x1be43b87c913fa 0x6c40c5802d0ba6 0x24e01b80470352 0x11e206ac1a91079) (w 0x13042b1805b1562 0x10fc2748123098a 0x237c02888ee81b7 0x249c2f5818b01aa)) (q (w 0x24c2e988a501b6 0x15240d4803710ee 0x11c010802d0b9a 0x1c3431b8042806f) (w 0x1b2c5fe87f51622 0x4340508ac1010e 0x842e6887716da 0x1ba021c02d0496))))) (q (q (q (q (w 0xc143c740518306 0x4c40c6857680df 0x1db45f8870d010a 0x21e588898d01a6) (w 0x3f4043806f00a1 0x174c02189fd114a 0x21dc5b680470496 0x840168037152e)) (q (w 0xd3446080b88087 0x249c3e48215107a 0x229407e80db0306 0x2a5c43b80c913fa) (w 0xb42e985cd006e 0x1460108043008e 0x2140c680f50911 0x34c3b68bf10012))) (q (q (w 0x2c2c03787f5131a 0x229407e80db00a2 0x17ac2e980c913fa 0x2db454b88770086) (w 0x17342a48047006e 0xb42ea8021005a 0x323201bc02d0b8e 0x1d0c37e404381e2)) (q (w 0x2742028c26f008f 0xc0417f4087820e 0x87c17f409385ca 0xa640df40938126) (w 0x281a050c2e505c6 0xd7a06ac147021a 0x2b8c05040db92f2 0x1094534892c8143)))) (q (q (q (w 0x2f4a06fc925126e 0x172c5e940f3974e 0x3560a580d481eb 0x11da07bc28b0369) (w 0x2ac087849516ce 0x2ac27e8244828f 0x20c428388d28297 0x534560415595ca)) (q (w 0x304453a8c12831b 0x1421f8a8f15a6 0x243c5464195821e 0x141c46c41998156) (w 0x10dc1ab419d906e 0x2ac5468b2b08ee 0x141c46d41a38016 0x141c46f41b59072))) (q (q (w 0x21f41fb41b9907a 0x2c0cc84070732 0x43c1ad84770156 0x20ec10b8abc8017) (w 0x257c2ec41e1907e 0x47a005c00b021e 0x1e0406f81e10d2a 0x1b74143899b14c6)) (q (w 0x17a41328255057e 0x304c2638385078e 0x1a0c3438ad90f92 0x251c20b81b51406) (w 0x6740d180ab09ce 0x30240ed800b0b92 0x2a14216814703ce 0x43c3a281950586))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c28387ec81bf 0x172406f89fe828f 0x2f8452e40df8016 0x17240ce80df021e) (w 0x1c25640df8016 0x37c3a28195021e 0x63400580ab0b96 0x2ac00585cb01be)) (q (w 0x2e0878865021e 0x10fc5b88a0f0345 0xe8c2d140df8156 0x7542a2819d0456) (w 0x68c6098ba4831b 0x14cc00280ab031a 0x636087800b01be 0x6560d185cf0339))) (q (q (w 0x32a416e85b50581 0xb0c1a0810f057e 0x37c1ce80ab174a 0x6340ca800b021e) (w 0x43c4af810f0016 0x2e00585cd14ea 0x37e41e850511dd 0x2a3a0c6ca750016)) (q (w 0x6560038bd9088e 0x2c2e48a7502a9 0x8141a2400b831a 0x13945be89af031b) (w 0x1a7c26084e909ce 0x2c055810d04a2 0x10fc56983fb141e 0x7042738a008347)))) (q (q (q (w 0x2ac0d189db12ea 0x182c1fd8a0f0016 0x141c42941a3887e 0x194c5be41d58e02) (w 0x131421e8a8d09d2 0x283c055832915a2 0x6340e541e1887e 0x130409184e709ca)) (q (w 0x75400881e100b6 0x2b4c0d18bc9021a 0x283c00580ab07f6 0x141c4724123887e) (w 0xd440dc418d9086 0xe9c26084e5068a 0x24ec0058a990386 0x2dc45468473021a))) (q (q (w 0x2ac091832d0e8a 0x2dca0d1c43f141e 0x70e32982bd1842 0x37a0e5c623166d) (w 0x2f4a0d1ca750346 0x10ec4ba41e18bae 0x114a0fcca83002a 0x26c4260843708d6)) (q (w 0x2c38a41fd8156 0xe6448781f88423 0x2cbc273819883f3 0x11040438bc903f2) (w 0x2ac1088015020e 0x78200ac0df0016 0xe940fe84c702a2 0x13a44d9800d0016))))) (q (q (q (q (w 0x1e8c2f740878156 0x13a44d9846b151a 0x93419141998156 0x10dc43085bf03a6) (w 0x7e605584e915ce 0x13a40cc85230e76 0xa7c15e41998156 0xe7c31684c702a2)) (q (w 0xde43308b3716e6 0x66458f8b390ca6 0x13a44d9800d0022 0x68c00a80870156) (w 0x97c62f800e8333 0x2c07982c303c6 0xe7c2de84c702a2 0x26cc00881f910c2))) (q (q (w 0x2f2421b80ab09d2 0x54043800b0332 0x36c23b40f38346 0x6640798b1f1672) (w 0x2c05584e9010e 0x7f2043c0150346 0x131c0a881e1121e 0xe9400681a30016)) (q (w 0xec1c140db802a 0x9c18a403b8b0a 0x289c07c4027860e 0xa1c49888271266) (w 0x9c17282e705d2 0x22c01d81cf039a 0xfdc06e809700aa 0xd14546835108e2)))) (q (q (q (w 0x2c055867f02b2 0x133400a80110346 0x52a013c90f0202 0x160c1fb80970eea) (w 0x5641a2865306a2 0x68c01384950c36 0x541d280870022 0x2ac06d84e509ce)) (q (w 0x2a0c4878344804f 0x36c27384e5004e 0x5600a80110156 0x2a34013c39f0981) (w 0xee00880ab08d6 0x237202ac50711c1 0x20fa043c83b0a0e 0x540dc405580aa))) (q (q (w 0x542e781b8802b 0xc9c238401581be 0x15c50340978656 0x2f240c484c70882) (w 0x5202bc10d01aa 0x354560401594ea 0xddc21440d5821a 0x37e2e4801481b7)) (q (w 0x131a079c1071795 0x2f4c07cc39f02a2 0x2ac291803b151a 0x3cc0ea8011033a) (w 0x306c09185cb0016 0xee06f8155002a 0x2efc3bd899d02d5 0x52e417880d112e)))))) (q (q (q (q (q (w 0x30dc11d813501ed 0x1dac0f885410842 0x1e7437286bf0d4e 0x19940ef81dd0f4a) (w 0x20a43df82f307ba 0x20d441588231006 0x6c43e4814b0a0e 0x3d40768101028e)) (q (w 0x10405586870cfe 0x27fc00580f303aa 0x21c0da852d0b96 0x634307818b0b8a) (w 0x5460d812300aa 0x2af207ac0df02aa 0xb9414382e9144e 0x29207bc67f05ce))) (q (q (w 0xba417182931662 0x29bc3d4879d130e 0x17410f84cb085a 0x183c07a815101ee) (w 0xd1429485731406 0x139c272818d151a 0x15401d84cd09d2 0x171460d80870246)) (q (w 0x6d40ce80ab002a 0x55407981d50022 0xee53a800b01be 0x444ee8a8d1755) (w 0x6740aa80f303aa 0x105c20e80df0016 0x15605580150076 0x2a3428d8057153d)))) (q (q (q (w 0x1540868c0708ee 0xec20e841706be 0x2c055801501be 0x1dcc35382d2802b) (w 0x1562e980148077 0x9c5f740578372 0x2ac06a8056804f 0x1394405400b8016)) (q (w 0x29640aa405789ce 0x55406480550016 0x52005c0550016 0x25a005c00b0b8e) (w 0x2aec3284015892a 0x2a3421f8b7080ab 0x17624689b30f32 0xd2043c105081d))) (q (q (w 0xd608c811b01ca 0x12543cd84391709 0x243c46283448157 0x37e22c8b3281ab) (w 0x23d207ac68b1265 0x3de49688e50aca 0x11da082c45111e9 0x2152014c029004a)) (q (w 0x1c04397885302f6 0xda091c0ed021e 0x1a2c49841358d16 0x12d20a5c037028f) (w 0x236a0aac00b0286 0x5520b5c8e30c72 0xd7a0c6caa515aa 0x4344bb84770052))))) (q (q (q (q (w 0x6664f880368053 0x67c3f88b211065 0x67e1ba831a833b 0x2c1c58adb06a5) (w 0x4ec17983528347 0x6e61c581b58016 0xda0eac0f5006d 0x7c634581e18016)) (q (w 0x2dac2e380df09f1 0x33842f240df9842 0x1f2a0fcc00b007a 0x2cca0fec5290846) (w 0x1cfc4d6842d0b8e 0x172c561877b0df6 0x234c4068ce311ba 0x846005803d11ca))) (q (q (w 0x12220d1c2150345 0x2304042877b133a 0x7d405342178016 0xfa412b8b150a9a) (w 0x1664042868b0702 0x204c401881f0ad2 0x1b94353898f14ae 0x27940da82ed05e2)) (q (w 0x8540d187410e7a 0x2b6c01e838b0aca 0x7c449540a78016 0x200a053c5eb014e) (w 0x1a9c18e8a930ef6 0x10b425a874112b6 0x171c0c581b11666 0x2b6c05380ab183a)))) (q (q (q (w 0x133461082110596 0xf406f85cb1586 0x63c0fe41b58016 0x23b440782170316) (w 0x172c56181b51062 0x37c6108211007a 0x6c418c41b5899a 0xe042b782e904ca)) (q (w 0x172c56181a3010a 0x15943a086e512b6 0x24b447a8843020a 0xf42668211036a) (w 0x68e2e28c2101be 0x6620dac38b06a5 0x2b542b241998016 0x68e0d184f483e3))) (q (q (w 0x7e2070ca0f01c1 0x52a0fac2f30276 0x6e20a5c00b0346 0xb2c493881b1a4a) (w 0x249c69281b483f3 0x237a0dac00b0596 0x68c26685cd03f2 0x2c16585d510ee)) (q (w 0x1a9c0c8860483f3 0x15943b887410a56 0x70a0c8c1430716 0xb2c6108b33188a) (w 0x68c0a581f9166e 0x2c03f88d48297 0x7f654d831a83f3 0x68c477814b09e9))))))) (q (q (q (q (q (q (w 0x2dac0d8856e8297 0x14ac2348345183a 0x1cf44ad8a570b32 0x3dc212838b0e82) (w 0x30842e68105125a 0x23d4472891b099a 0x2c16585d510ee 0x1f6a0d1c4f50296)) (q (w 0x6c44ad8843175e 0x30743a08b6b0316 0x10b422c89ad068a 0x308441081051666) (w 0x239448d803d099a 0x24e2108c00b11ea 0x52c10840f581ea 0x238a0a5c4f50346))) (q (q (w 0x29a0d1c00b026a 0xb2c2ea88770192 0x4d447940a78016 0x17340d180a7026b) (w 0x52c28e8495099a 0x1a2c0fa40a78016 0x234c471816b101a 0x207c0dc892a82d7)) (q (w 0x1a2c2e585c51482 0x5ac16581e1028e 0x133424a80a7026a 0x20ea053c00b0296) (w 0x29c27a4135979a 0x2c00d871c814f 0x239c549883282d7 0x109442e82d28373)))) (q (q (q (w 0x41416585cb10ee 0x1d0435381d50016 0x2c082893901ee 0x3dc2e281d481ef) (w 0x133424a851d1272 0x13d400580a70296 0x3de20f8528814f 0x4340ad8cf108ed)) (q (w 0x55409a40298052 0xce452641358016 0x56e087844e8297 0x239c46a81911065) (w 0x6445cb41d591f6 0x64634789f311c6 0xe2c10a82e906a5 0x205448586750276))) (q (q (w 0x2c2a288e911b2 0x1a3c0c888f283eb 0x129c01b802903aa 0x1d1430184430cae) (w 0x172c43b81f50b8e 0x2c26680a70596 0xc7410a82d48053 0x12d43a0895b0d4e)) (q (w 0x64600582cb15b6 0x12240eac99d05a9 0x23b441882151182 0x6a40d887c90322) (w 0xa40a589930316 0x18143018287085a 0x172c43b85c70e8a 0xa600582cb099a))))) (q (q (q (q (w 0x35627884ef01a9 0x3540c8ca17006d 0x84600580a70052 0x61a10bc21515e1) (w 0x21c0c3c1a9021a 0x3843a2422b8596 0x38619d83390c06 0x1a9c16882e90edd)) (q (w 0x133456d81350e82 0x85c43b41358672 0xb2c3028bff0a56 0xa1c09a42178016) (w 0x38421688ef042e 0x52c11588df124e 0x29c26680290422 0x235434788e28053))) (q (q (w 0x1df43478b1081c3 0x10b40c68008826b 0x2ccc4f9827900ea 0x18a426684a7062a) (w 0x43407685c7006e 0x1d5c59880490202 0x2c05380290a8e 0x48c022800e80eb)) (q (w 0x1d40a589930316 0x2a645988049021a 0x18a43ab8547099a 0x642007c0a70052) (w 0x3c0148547094e 0x52a024c00b014e 0xb2c0438049030e 0x25e4047852880eb)))) (q (q (q (w 0xb2c01e817b01da 0x3f40f28182810f 0x256c043818b0a52 0x20f41c58b790e82) (w 0x52c46f892711de 0x133400780750092 0x29c01486270a8e 0x290434788fa801f)) (q (w 0x2c1658877042a 0x12613c85e88053 0x28ba03ac1b101ed 0x1a72043c6430c82) (w 0x15043ad82ef05d6 0x15440ef81dd0a5e 0x1fec3ea80870aaa 0x24c448688671036))) (q (q (w 0x1aec35b87610cfa 0x1b0c3628387071a 0x60c0ba896d063e 0xd1c41e8adb0f92) (w 0x11c4076810d0202 0x237c01e85eb08e6 0x3f40c1408f8016 0x1d044ad87b70316)) (q (w 0x275441e87c902aa 0x35403a808f085a 0x171450b88ef123e 0x174443b80370b9a) (w 0xb2c266800f0b16 0xb42007c00b014e 0x2724007408f95b6 0x151c0fa400f814e)))))) (q (q (q (q (q (w 0x1df413c8c2c81ef 0x18a452f84cf03e6 0xbac39e8bdf14ae 0xd4c2b282e905de) (w 0x33241d983d10276 0x52c27988110052 0x2cec42b88d511f6 0x21dc0f080f70946)) (q (w 0x195c16584cd0b96 0x2c053800f08be 0x35624980d481ef 0x35407eca1703c1) (w 0x3de053800f01ee 0x23f206ac5c501a9 0x3c07b80d50b8a 0x9fc68840d5814e))) (q (q (w 0xba45ef83150c52 0x24ac09d838b06a6 0x1a3c01480e1103e 0x29c26685cb03c2) (w 0x354284800f08be 0x14240c840f78016 0x35407b81238016 0x3542e2812281ef)) (q (w 0x1a3c01b40d581ee 0x23a459d88f311ce 0x2c053800f01aa 0x1b609d806c81ab) (w 0x237c40d813b0369 0x1d142648c7281ef 0x21dc310810b0baa 0xb2c266810b01ee)))) (q (q (q (w 0x188422f8bdf05d2 0x3c06a8495014e 0x132416140f78016 0x15ec10187450247) (w 0x346c182800907e6 0x117c5ef80f70216 0x354310800f092a 0x2c03640f7814e)) (q (w 0x5ee08588fc80db 0x14444a581a5033d 0x1b440d41838016 0x26145858d5480db) (w 0x5520c1c1830316 0x1b0c07389e5178a 0x351c1ff8161026e 0x237c486881b0ff6))) (q (q (w 0x329456d8511107a 0x1b435c87470306 0x1c7400582cb0bd6 0x42c1e0830302f6) (w 0x188424a847b0596 0x1b600582e9093a 0xecc036810b11dd 0x117c26684f317be)) (q (w 0x3540538621092a 0xc5a007c0f7001e 0x13cc33780970a3a 0x180c19a833709f2) (w 0x3e007832d0656 0x82036c1330565 0x3c45588a90d16 0x171c05d40a78016))))) (q (q (q (q (w 0x3d2053c0a70b96 0x8601080bb828e 0x82053c00b014e 0x29e00580a70b8a) (w 0x20244148b990189 0x1362062c8991156 0x31406ac6530afe 0x37c0d8809d06da)) (q (w 0x62c5c2842d0b96 0x3c0558c1d0b8e 0x29c27a84951842 0x20f45388b28813b) (w 0x2292055c00b124e 0x13e2ea863d009e 0x70a055c07b0155 0x13c3288b850c02))) (q (q (w 0x1254610800f013a 0x5c2027c4f5014e 0x239204ec00b03e2 0x82053c8d50d1a) (w 0x117c59940218016 0x348447e40c588b2 0x9fc13c8d4e81bf 0x1d142ec8297062a)) (q (w 0x3d602782fd138a 0x3de17e87b90811 0x2c4a09bc26f0149 0x2cec525896102b6) (w 0x2c042a38757094e 0x1644b0415596ae 0x2fc414417b9496 0x21dc0c581a90f92)))) (q (q (q (w 0x172c4c9880900ea 0x226c45284a71676 0x133401b86810d1e 0x2c4548897113e) (w 0x228c2e288a48307 0x13c00788990306 0x158c55884748307 0x5560aa8b3b0e8a)) (q (w 0x285c2e385cb01e9 0xa6c204898102aa 0x13c17e817b138a 0xde0058183006e) (w 0x89c2e285cd0105 0xdc041c29b0812 0x272201bc04f0306 0x188414d82371742))) (q (q (w 0x3d408588a481eb 0xde007804f006e 0xcb41958ad31129 0x2dea007c00f006e) (w 0xde0078b33018a 0xb140d08107037d 0x316005816e809f 0x5c207ac00b02e5)) (q (w 0x2c0ba41558016 0x5c600584b682df 0x12e20b9c00b0969 0x2c1f241758016) (w 0x60e00583e682f7 0x1ec20c3c00b07d1 0x2c57b418d8016 0x67e00586888323)))))))) (q (q (q (q (q (q (w 0x259a0d0c00b0f59 0x2c03b41b58016 0xbe005802e80ef 0x21da0dfc00b0911) (w 0x2c1a941c38016 0x7c6005854283cb 0x33320fac00b0961 0x2c05c42118016)) (q (w 0x1fe005807e8173 0x6a046c00b0119 0x2c10d401b8016 0x86e00582ba842f) (w 0x187a113c00b0ae9 0x2c3a4422b8016 0xb6005802c845f 0x24da005c00b19bd))) (q (q (w 0x8d6346892f0216 0xdbc01bca95006d 0x244c24a8b390ae6 0x26f45d742379192) (w 0x229c08f81310df6 0x123c26c411f903a 0x194a11dc5cb0b8e 0xc6c1aa85e10952)) (q (w 0xa0c3eb42458316 0x2384340831b023e 0x172c44685c50b92 0x91411d810b126e) (w 0x6c408f87d684b3 0x1a0411d824504b2 0x22342e285c911c2 0x47e08589370b96)))) (q (q (q (w 0xc5c11dc42b0c9d 0xc6c2f185e10a4e 0x47e08f883f0352 0xdc2122c13b0905) (w 0xa546b34259865a 0x1262dd804884e3 0x125430d8097185d 0x7920e5c11f0396)) (q (w 0x2ecc4d741e58276 0x29cc0ec827909b2 0x2e24391861b152a 0x228c05f8808850b) (w 0x3a05fc899112e 0x17242e385cb050a 0x125408f81cb0ae6 0xc5c2f0823a823f))) (q (q (w 0x47c2f5851d0636 0x15cc04b8a948397 0x2fba0e5c1cb0c36 0x148c19f85df16be) (w 0x17142e4861b185e 0x72e0e584951362 0x298c167865d186d 0x8541c086dd1336)) (q (w 0x2b34291423b8a5a 0xa3e24a8c4e850b 0x11ac06c8b43088d 0xa3c08f85eb0396) (w 0x15cc1b7835e8397 0x72c24a8b2b08e2 0x172c06a41cb8b92 0x72e0e5849506de))))) (q (q (q (q (w 0xe1432c8bbd0995 0x298c3c085990b2a 0x2ac47742918cfa 0x206c41e87d511be) (w 0x12541b740ab8d02 0x27745a18b84852f 0x15cc46489130826 0x8da14bc297092a)) (q (w 0x194211bc2970b92 0xbf41ef429798a6 0xaae24a8652854b 0x19f40f08237125d) (w 0xace15a8c54846f 0x1fc01785cb125d 0x8dc47f86850cfa 0xaee5f38586846f))) (q (q (w 0x3d2166c13102a9 0xb7e03c82cf99a2 0x782176cc5318e9 0xdfc01f42f18ca6) (w 0x1a3c11a8934807f 0xbfe28982c0846b 0x5ea185c2991945 0xa640de430f8f66)) (q (w 0x6f616182bf03d6 0xc4e1fb85cf0625 0xeaa18ccad502e9 0x256c0aa431d878a) (w 0xba416943238e4e 0xca62788946864f 0xcae2db85af17dd 0xcb60bd89ed175d)))) (q (q (q (w 0x1eda191c32302f5 0x5ea18cc1430632 0x13344c7852307f2 0xe2c0aa809d0d8e) (w 0xcde4ce82d2866b 0x6862fb87830341 0x293a0fac4d703e9 0x11c18a43418602)) (q (w 0x75c17c879314f6 0x19dc3158158808f 0x13440b841598a46 0x74c316871e83af) (w 0xd364f388408687 0xd461a28a950f21 0x17ba1a9c3b50725 0x1ec19643559676))) (q (q (w 0x3141f58118865b 0x31e21a80c70186 0x2a5208cc13b03ad 0xc4c0c241d7883a) (w 0x14a44c1846d0a4e 0x125405d41858352 0x124c48788c5094e 0x222a1abc5270a52)) (q (w 0x1e403d835b8252 0x6a40d8883d0faa 0xd7e1fc835706bb 0x13a454a84a50175) (w 0x1c521b2c90f118a 0x231404d8095153a 0xf7c18d4095921e 0x23bc53881708137)))))) (q (q (w 0xd5a1b8c4cd09d2 0x1721abc8fd07f2 0x13a4291805d8926 0xe341c788ef124e) (w 0xdde05d83f9118a 0xb12167c33d059d 0x2a2453380ed0eaa 0x130438a8153059e)) (q (w 0x23bc27484c7165e 0x173c44589270722 0xe141bb88df0bae 0x18c0aa86c3009a) (w 0x206c1fc8041025e 0x20f40d887d50176 0x1a041af818b0352 0x162c8fd06ae))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14647012050793696149510),(4,981883686357368922),(5,86441110967258649668608022),(7,133605495619790),(9,1139547610426065065),(10,16711950531),(11,810742502202146832),(13,86870009323567),(14,127242025229758921382625287),(15,9335174025160147959961),(16,16913465584),(17,34458075586179676921987123),(19,8634067138824709456011),(20,74962034901235487602073643),(22,16644882560),(23,11677450286),(26,209530010094338696736556621852831749666599765115322385),(27,569521335145023207764584366274),(28,16711753811),(29,1634839654044090394),(30,516155),(31,977373488317800582),(33,1012654900665982930794295009303),(34,16980517037),(35,12550840495),(36,1085495067505434797),(38,126033247002113479417102347),(39,7158138437551722381450),(40,8412562077157718089900),(42,623997044361407791259945992392),(43,616563963442930850773050523842),(46,626472621950201671628413935810),(52,1121528811051458737),(54,2170445636063934506370168323809297),(55,139099832058001),(58,123709555286161),(59,12322888955985366491143),(63,8590729263),(64,282282369181081190045405478946),(65,1139544312159781051),(67,25577717216070220029365154163137664180975942377482),(70,138547055829039),(71,11585266897062529032242),(72,8301967189356127182993),(73,9335079424827686338699),(74,594279228978048626614544359567),(75,1769667),(76,1085466478122352670),(77,1135044007980130464),(78,2170445636063934506370168323784718),(80,7158183480145334190214),(81,927837191354318991),(82,1026919683100868776),(83,1135030265225158734),(85,4868357726708844398919566075338784),(91,1135044011537268886),(92,153519073715405641344901922830),(93,138555110064257),(95,38884340952089899977257695156482859022),(98,10551816850933027127318),(99,460080703361108781789116695179769541771289),(100,1310879),(101,8929260072851899580566),(102,9335137972173470589105),(103,126033542186047456325828627),(105,98967590600732),(106,9187564042675887235246),(109,9187559527530716823696),(110,133055739748507),(111,138554573062273),(112,1117015866715676750),(117,133053390643369),(121,1035948324644085894),(122,10551816850933027094542),(123,9335034388832083755154),(124,990912328303599755),(125,1139539913106481325),(126,16644964576),(127,9335174031211019157681),(130,1135026961186775067),(133,16980582641),(136,1139542659201097888),(140,12765583798203610259485),(143,1121528813466951794),(145,1139547611231699110),(146,132506184400992),(147,2170413440857499904501256263352337),(148,16107561038),(154,9150593965844059193473),(155,8412526043962652614828),(158,16108052526),(159,136903694819497),(160,131953946124438),(162,747786512751789650465547075598),(163,136355549028477),(165,123160135155913),(170,10551816850933027127310),(171,119859250970779),(172,5132066192780510480413265766138044),(173,14497161351),(179,139104530219221),(180,9150512881256066572303),(181,1058448177617698913),(182,10552618597779974135887),(183,10551816850382935736334),(184,1558296054712582170),(185,1558296054712647706),(186,1558295504352788506),(189,1504246261309063182),(190,1067478468093370536),(191,126455784022190),(192,40213325529249014334421230161650385030),(193,1504246261309030414),(194,1013424279260487822),(195,1504245711217672206),(198,38689979938510300208349198),(200,10551803340134145040406),(202,1089990970483851399),(203,76473745632148873069215932),(204,16913465568),(205,138554639351886),(206,1008893188151312417),(207,237503102500926),(208,38689980181750314315530290),(209,136353267294286),(211,1121521666105114818),(214,16308986022),(218,38689979938510300208381974),(220,5801323809674264364125649811922976),(221,29922832695026112912244742),(222,873801143792353418),(223,10552519427318371049486),(224,873796743799586950),(225,12483674158),(226,14905419600110310195234),(227,873791246241448070),(228,873793445264703622),(229,136905372737665),(234,1292565532004139034),(235,72846193360510446223368386),(236,107214464712872),(240,2031744),(242,27808651491857247890653213),(248,4746623607247683540229470206287886),(250,8458366497383761163933457907425306),(252,1008919574819225647),(254,136903694557344),(258,16711827657),(260,128103306305670),(264,18136064199188363872485390),(267,2170443156859309796560849583915022),(269,153518771299465282552003215374),(272,1139547060938694829),(273,1135035211685724329),(275,12322861933837510909966),(277,10551803339584254976022),(278,1053944579064430763),(279,16174546990),(280,579413066993516285054074077322),(282,133049564938337),(283,16241320050),(285,21436337017990776510984055863848067086),(287,9335174031210347880599),(290,264946673683342639256731623438),(293,133056410632361),(296,986402131471908998),(300,16376553667),(302,58639839069350577686372486),(310,11585118260681968443421),(312,1094473127285817464),(317,8855504605810728960144),(320,9335169527061702738093),(322,9187568543526735708349),(327,136904298676374),(328,8458307069008357441493832414543914),(331,136903694655654),(335,1089973376486105234),(338,136901882765489),(339,139104530219189),(340,72845898185577620919910594),(341,16712007905),(343,12550799533),(345,134702322540711),(349,1080992019109970070),(352,1090000867967975594),(354,74962255834279523341647883),(358,86440483764441098257408014),(359,5131912638038649736619926369779726),(360,1414163272303001626),(361,1414163272302936090),(362,1414162721943142426),(365,103916399476766),(367,153519073715405641344901890065),(374,1121528813870031014),(376,15571026048),(383,599234314308446429700265689246),(388,136904768397462),(389,102815746941075),(391,1562793056464879630),(393,8154397743114857177230),(396,27506087995559712257204238),(398,995415378242396298),(399,23878757080335574443966478),(400,9298280528218313679027),(401,198094285300995596590237564942),(402,136904701575335),(403,1414234190802927642),(404,9335169527061703041229),(405,76473450488742895968469198),(406,198094285300995596590237564945),(408,14794739153262386675778),(409,76171514204273412018749620),(410,37388918646871822070563562236072378382),(411,1292566082363932698),(414,16980074545),(416,1139531665762640045),(417,9335174029561348718773),(422,1135043456143466526),(423,1468229558448218118),(424,4746648415922563017230569191309506),(425,12175256457150223441930),(426,626472622208505632654697898178),(427,1080951880156971089),(428,42041866003515193329132112970132127888),(429,16106766382),(430,131956496146447),(431,1080987614284750863),(434,8855450586807476625537),(438,16174530623),(439,136905372786904),(440,104581418530154341103910943),(442,12081045649),(448,11142315338119512449038),(458,12175328513094859710474),(459,12175328519691929477130),(468,1053962173398221003),(470,1053955576194228362),(472,126457662849171),(489,66196252698791761784455307),(496,139104463233197),(497,108203214805083494590242886),(502,126456455119022),(504,9187577558973267255464),(505,139104933011688),(509,133605831172243),(516,139100771729578),(517,8966171588594048057495),(518,10671579283),(524,1121530463741853863),(525,8892357580805304238225),(528,11585037196439035723823),(530,9298212957725321977899),(531,103366643605651),(533,134706416558269),(537,1135041812513849533),(546,626472924476854024459007885506),(547,1089990970819895442),(548,9335151511563211866289),(554,130568268577384601418874900),(558,1135044011537260713),(562,1135041811104358579),(563,1035931830292168872),(574,23878056036510077672480790),(578,139100771680406),(583,136905439977641),(588,8855450582408893153424),(589,9187564044322335940742),(592,9335079445721024839833),(593,1026942225639678146),(595,9335079445721964413122),(607,106663769268362),(612,1139547611231699095),(634,138553499295962),(637,76473265989759366744883368),(641,57491443542417847953778846112267059206),(645,72846193360509895997669536),(647,86444136643141245315014673),(652,136903694819478),(663,194621209395299),(664,1117027414004367540),(667,76171514204273412018700455),(671,76171514204273412018692263),(672,3166841946425577600608726120151796729356886022),(677,1080994218401956011),(683,891425031574079366316253577254),(691,1540129),(707,1080992019110232232),(708,1117020816129196200),(718,86745039725285669549088794),(720,1103513862249234576),(725,1053958323832209555),(726,1639378441399271468),(729,1139542659268198544),(735,1080994218401956012),(736,1135037413930541228),(759,9335169527061367455961),(760,75264044999737504878420162),(764,916132455484479193785522085970),(767,133606837731506),(771,195616893917576365164294520846),(772,1116996623987441784),(786,136905507012789),(792,1135041812513849524),(794,1026940026280878283),(799,8892357587952868016288),(802,1135044011536818345),(803,1094501165839032494),(810,16711950489),(815,1139544862318362829),(840,1837539574789636192),(841,14351864145614343323654),(843,14315123789751604543522),(844,14942159955973048975366),(845,15089733908562725388294),(847,133605361270938),(849,3481903),(850,10588710347877613092878),(851,3547451),(854,14647165183078376472610),(856,3481873),(857,14794739135668052885538),(859,3449113),(861,3416349),(864,3383583),(871,14499591248083033849922),(872,1801510777770672224),(873,1819525176280154208),(874,136904768463029),(880,67705712620638843091812430),(882,3547439),(886,1139534415481405600),(887,3219787),(888,3252579),(890,264937908971150434294726705166),(895,3252563),(897,14647165200672710262850),(898,1035937327380496551),(899,3318091),(900,14942313105852063088706),(902,1089970077414260850),(903,15052993570294320398402),(906,131951194357894),(907,3187019),(914,3514703),(918,1751962932847730706),(919,1053922586415644778),(921,125903880405126),(924,15637749811),(927,3514715),(929,1026923531391565992),(930,15705358563),(933,11946811561),(934,139102986346675),(936,124806113878154),(938,136355885244595),(942,8412526040113757872262),(944,3449191),(945,3481959),(947,139104932921525),(948,13318846477486608433158),(957,94905289007684416478355482),(958,1008905284121591904),(959,102266326073402),(960,3416435),(961,3449203),(962,623997044361407791259610415304),(965,11745362065),(969,12550791341),(970,9335174031211019157671),(981,1458335),(983,139104060407995),(992,14094090311),(995,1121529362753642697),(996,927828394320977935),(1008,8929260061856380600488),(1009,139104597278893),(1013,118761350373583),(1018,1053941280395296874),(1026,104576695564619044209549341),(1042,1135041812513841332),(1061,837749804301860922),(1063,11677581358),(1065,927821796849270862),(1068,1008886590141939808),(1072,9335169527061367455956),(1076,15503450247),(1078,417831),(1082,1135006073687965820),(1084,139104932790453),(1085,1117012562744901725),(1086,1171591),(1091,103365838463143),(1092,102816485335207),(1156,8633923006042299809964),(1181,133605361385670),(1183,2332724719933924086383570313297926),(1186,6420237140058287759494),(1187,9335169527061703000269),(1189,1080977169931051089),(1194,1008903084158681232),(1195,133605428519114),(1197,3547423),(1198,16308986006),(1200,133603280773290),(1201,131956025860189),(1204,12550774938),(1205,417815),(1207,131952738099302),(1208,1117027414004408500),(1213,128655411290286),(1217,123705729663118),(1222,927840490828922958),(1223,3481935),(1224,16174620832),(1229,3416379),(1230,2580767),(1231,1134987379708313724),(1233,138550948823200),(1234,72538648572195291275821096),(1235,76472970819351584162988192),(1236,139102986281120),(1240,14765744323),(1241,16980418780),(1242,626465670036407043956284080288),(1244,9335079443522806939842),(1245,3416445),(1246,3514655),(1247,1121529912374952103),(1249,14315123807345938333762),(1250,16980418748),(1251,788217906391629963),(1252,139104933011672),(1254,12550815917),(1257,716150965162065966),(1258,1843359),(1260,842269348257251467),(1262,8892357587952331268290),(1263,16174776495),(1266,3416411),(1268,1135044010932404326),(1269,138550344384558),(1271,198094285153421644000561152017),(1274,12685058214),(1276,139104395567264),(1277,539802914745270832856896209035),(1278,102266259619903),(1280,990912328639307915),(1282,783706608773414958),(1285,8634085096041432768608),(1286,1008926169741123611),(1289,1035923583082487942),(1291,136355549806721),(1292,12550840490),(1293,2040037),(1294,138553499271261),(1296,2616715597422667195450545198678042),(1297,11621980254972439969842),(1298,8412701701942118252738),(1303,3122240455364105195389349438561857214248787978),(1304,16616688715103144019930474951534026758),(1306,8265127720761850642528),(1307,32644945066125572801159182),(1308,1135030266232463564),(1311,138554639859881),(1312,9150639005139001606187),(1313,138550948733095),(1314,9298194943330168922246),(1316,247617025176164644919093821506),(1317,133603280773274),(1323,3481963),(1325,139104060407989),(1328,32644945066126123295170586),(1329,3416427),(1331,139104597278907),(1332,13355960682153647882282),(1333,76473561128674390548431036),(1334,139100771664026),(1336,131956025319451),(1341,12617900201),(1342,1228851),(1344,2028466290842674116885172300431366),(1345,123708951306390),(1347,1026942225169875094),(1350,1026944424662892738),(1352,9187505493132019597506),(1354,8412728729038447247554),(1364,111829992268435379989569586),(1367,1876088),(1369,1417376),(1370,102815948423322),(1371,123709823721632),(1375,711647911263723535),(1376,123705729695894),(1379,1094503914617913483),(1380,1139544861244612796),(1385,133605831098555),(1389,86867525984283),(1392,693282995252667918627511648273),(1399,264948488215860273458540945422),(1401,134702725243050),(1402,626472622208523650349258932401),(1410,1094495120471482569),(1413,11342708881),(1415,1035925232752582790),(1416,1116991675178483832),(1422,76473745596118426715701408),(1429,14497235079),(1431,120960977551507),(1432,16174776489),(1433,8486475166888452751554),(1435,16712106209),(1436,136904298954960),(1438,126455783997608),(1440,1121530463741403303),(1442,11812462737),(1443,130307229155533),(1444,71637267540893067799756994),(1445,103366643761299),(1447,16174547089),(1449,86441553689108172293513230),(1451,16309305491),(1452,136904701575337),(1456,1384583),(1458,1139547611231781084),(1460,1135044011537268916),(1462,16980025504),(1463,9298280542513910939817),(1465,1080992019110232231),(1468,12765561280205473407007),(1476,136905506881717),(1479,1540145),(1480,9187577552375861838018),(1482,986403780672577675),(1483,128651182932074),(1485,1269907),(1486,14497136663),(1491,1728659),(1494,1080959579356135568),(1495,86441110967250403264249873),(1498,132503701921952),(1503,927843788423544859),(1504,873796744135131270),(1505,133605831172274),(1506,34458075586179676921987090),(1507,131953878876187),(1508,1035943376841785478),(1511,133605831172277),(1512,1026919682966675591),(1515,123159194714208),(1517,1139540460714762419),(1518,837768498281513018),(1519,9335151502766045298876),(1520,16174768301),(1521,111829992268435379989569618),(1522,68915929865480813361356946),(1526,846779545692659851),(1527,8634067138824709456076),(1528,810742502202261534),(1532,8264857502583775559738),(1544,8634062630277010899082),(1546,846779545893945483),(1549,1974499),(1551,1139547611231781052),(1552,138553297944777),(1555,16980074672),(1557,914332989542064274),(1558,74962293209714411527602344),(1559,72846193360509896266252482),(1560,139104395632815),(1562,40213812381365273728074638504412446854),(1563,13355929156955920621615),(1564,106662426919046),(1565,128106997809320),(1567,133053390684326),(1568,11745435808),(1570,134704335896755),(1571,1049465171041706152),(1572,1080981022584717456),(1574,136901278662824),(1576,108203214805083494590242854),(1580,16979976365),(1583,16980025520),(1586,133606300934345),(1588,136905372426419),(1592,1360031),(1594,136905574195431),(1595,13355924648408021327914),(1596,725166407867940880),(1599,134156727894235),(1600,1094498968829124759),(1601,1094507215166333079),(1605,1458323),(1606,123615100178952994481725446),(1607,703177750375228977241928114187),(1608,10603716655),(1612,15906332845),(1615,10603716638),(1616,1026923531391606929),(1619,16308985991),(1620,1026923530921762951),(1621,9335174029561080225960),(1623,125356406571176),(1625,139103858811049),(1626,76473302896780304889372851),(1629,1135041810500378803),(1632,927838841628008529),(1633,102816351125675),(1635,1040456870798917782),(1636,8265123242997524987979),(1639,1089998668676251814),(1646,747788930603455848545102716942),(1653,119857371897991),(1655,75264229480686291741327529),(1662,131953476337832),(1665,1026919682966642856),(1677,1139544862251368629),(1680,138554572284001),(1681,6125867118507732276264404146053134),(1682,1080992565912002603),(1684,1080963428250927248),(1705,1139513522142937256),(1710,133057014972535),(1714,133053592060070),(1715,810746350761476216),(1721,127007687237782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314894 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac53884e9098d 0xcf619e80b886ef 0x24bc306842d17c5 0x13a44ab8ac90982) (w 0x247c493838b11de 0x175c2ea85d111be 0xe143c1833d1116 0x29f416a433d85fa)) (q (w 0x266c076833d114a 0xddc0aa86c50d86 0x6a441e818b070a 0xdfe1778210867b) (w 0x309c028c0511115 0xdfc45282fd059e 0x2b8416381c50466 0x230c34c833d145e))) (q (q (w 0x206c487890d10ce 0x1f540d787fb1262 0x1b0435a83b50362 0x62c1c2837702aa) (w 0xaf2167c1a9107a 0x9bc12f8cfd0e9a 0xba42668c59062a 0x2e40ae815f1116)) (q (w 0x3bc08b80af015a 0x1ad436186bb01c6 0x237a19ec1550d82 0x1942eb89a50802) (w 0x1ac405c80b11116 0x8421c9c1550d8e 0x309c18a88a505d2 0x39c1c982650423)))) (q (q (q (w 0x28bc5708117058e 0xcf416780f10062 0x206c48688671186 0x1f540d787fb1262) (w 0x1b0435a83b50362 0x62c1c2837702aa 0x1552167c1a9107a 0x247c445893f03be)) (q (w 0x3c2e685d1125e 0xe2c1eb83d9124e 0x1cac477840502e6 0x148c36784cd09d2) (w 0x11ec1b386410902 0x1b1c4f28763059e 0xed41bb81550d86 0x243443388c3070a))) (q (q (w 0x1fec49880bb07f2 0x62c0d4883d035e 0xd5c33e868106be 0xe4a167c2c511fa) (w 0x84413280b100ce 0x46c08b82c701ce 0x1adc078803115c2 0x55436386b10d8a)) (q (w 0x2e402888a480cf 0x994188823306fe 0x219c1638211038a 0x1460c5890f121a) (w 0x165c46f85cf124d 0x28ba08dc3bb07fa 0x219c4618ae100a2 0x55436286b7121a))))) (q (q (q (q (w 0x8e405840518316 0x4540e28a3102ba 0x44e16482c70226 0x270c133840106b5) (w 0x47407280e7038a 0x243443388c3015e 0x456032815c815f 0x270c2d6823d01ce)) (q (w 0x237c49384010b2e 0x243446185d70ba2 0x2e413480ae823b 0x144089811d1116) (w 0x1a6434987770236 0x148c23d833d00ce 0x298c35b86b106e2 0x1b1436386bb13ca))) (q (q (w 0x219c46181550d86 0x2ec40d83f9121a 0x6bc3fd8931028e 0x6a441e81b10faa) (w 0x146340835f0316 0x299c262875505c5 0x2f1c033c4e905fa 0x2be41e812b14e2)) (q (w 0x2bc16282cf00a1 0x23f41ab81a90176 0x2bcc4b0897080a3 0x130461584c48227) (w 0x23142d88a8c8237 0x29ec67e411d921e 0x24bc54686290b7a 0x222c2ea891f0a5a)))) (q (q (q (w 0x4744938d250b26 0x19dc33c85a50226 0x1b0c531890f118a 0x1d2a089c20d02aa) (w 0x134c0114147850e 0xd2c47785410632 0xff430385eb00ba 0x247c46f85ef0802)) (q (w 0x34942e685cf023a 0xb440f981471116 0xbf418288a519fa 0x148c08982e90606) (w 0x243443388c306e2 0x1aec40d83f9118a 0x55436189e51336 0x1f540d787fb015e))) (q (q (w 0x6a441e818b0362 0x76c04385548047 0x19f415f82bd01da 0x17648f88df07b2) (w 0x230c69285cd0b9e 0x4761da890d10ce 0x222c2eb85d500b9 0x22941688287023a)) (q (w 0x219c46182e905fa 0x20202ec3b5121a 0xb4410785eb05d6 0x243443388a5053e) (w 0x2a342914081850e 0x23bc28184cd023b 0x204323892f06b2 0x16cc2d881dd03be)))))) (q (q (q (q (q (w 0x35c2e885a31116 0x14ac2c882c3124e 0x219c2aa855103b6 0x19f448788c5121a) (w 0xe1410680bb1036 0x9544454081923e 0x51e13281db04be 0x17445f282b10891)) (q (w 0x2bd2108c90f118a 0x8ce4458d250c8e 0x237c20083d90101 0x8442d982330b9e) (w 0xb0c07680d7010e 0x243443388c3057a 0x1fec40d87d507f2 0xed405d80af1262))) (q (q (w 0x51c18a4081862a 0x1b1c35189e50102 0x1d84028802300ba 0x1b0c4cd86c50d6e) (w 0xd7c0c580af02aa 0x1fec49880bb0d02 0x6c43ea881b035e 0xd5c47e81a9107a)) (q (w 0x13043aa8ac88103 0xe2c20488ef09d2 0x249c44588df1a4a 0x2042e685d50ba6) (w 0x206c011838500ba 0x1d8435b86c31336 0x24c405781550d8a 0x6c43ea81af0ff6)))) (q (q (q (w 0xd7c340818b0176 0x23f41ab81a9107a 0x249a011c051041a 0x864445805d8ba2) (w 0x44c17e88a50426 0x8c02583710a46 0x55436189e500a2 0x1a041fc80bb015e)) (q (w 0x6a441e818b06be 0x57a011c8fd06ae 0x2ce2028c0e7089a 0x8c1fc808186e2) (w 0x4bc0aa86c313ca 0xd7c340818b1036 0x23f41ab81a9107a 0xcc0fd80b0815f))) (q (q (w 0xbdc07389a5006a 0x230c0b1815f05ea 0x2ce201ac90d10ce 0x12ec59540b187f2) (w 0xb845a582e50382 0x23bc17482f3114a 0x133428e817102c6 0x231405789330162)) (q (w 0x279435d80410046 0x554361804d041a 0x1f5403186810316 0x206c097835f0362) (w 0x23f41ab81a9107a 0xecc5488522809b 0x2be1fc890f118a 0x8c1fc80811265))))) (q (q (q (q (w 0x62c0aa86c313ca 0x6a441e835f0d02 0x1152040c8fd06ae 0x24ba01cc95b0072) (w 0x2c621f84bb0bf2 0x2a5401c844b040a 0xbcc32d88a51672 0x5c40b088ef05d2)) (q (w 0x243c46284e101ce 0x1fec40d867d07f2 0x1e044f286bb035e 0x1a040c581550d86) (w 0xe60d4883d06be 0x15e434d834b123d 0x2a5408b865301c6 0x5c401a88ef015a))) (q (q (w 0x125423b84cd01da 0x2314433848b1672 0x6c43ea83f9121e 0x18f40d787fb1036) (w 0x1b0c4f286bb009a 0x1b1c35886c50d6e 0xcc439a870f02aa 0x1cac2028607068e)) (q (w 0x8c04080390d9e 0x1a040c5890d1186 0xd7c1ab81a9107a 0x5c4477403991fa) (w 0xd8459c84cd152a 0x27941fc890f118a 0x24ba026c1550d86 0x164c106852d12c2)))) (q (q (q (w 0x247c2e789270b2e 0xba417988a50ba6 0xeec1fe816311be 0x13401c83b9077a) (w 0x1b0c35d8a630102 0x62c1af868102aa 0x6c43ea81a9107a 0x8c47e83571036)) (q (w 0xbe409f8cfc8073 0x2a0a026c2e5156a 0x1dcc4ad80f501da 0x249c026820d0b2e) (w 0x6a441e818b0b9e 0x2bc54888df152a 0x23141d983bb07fa 0x2060d887d5121e))) (q (q (w 0x2be17a82f70d2d 0x153c493821b0279 0x1c3c30a85f50a5a 0x15e448f834b191a) (w 0x24ec216892f0ca6 0x230c0c3834708e2 0xd84499890d10ce 0x3b407a86c7131e)) (q (w 0x29a449741138a32 0x174c5828927123e 0x44c46f413d8b9e 0x1b0c531813d0f02) (w 0x83428c80ed01ea 0x12542748a95009a 0x29c45e380811672 0x243c46280390256))))))) (q (q (q (q (q (q (w 0xd7c340867d07f2 0x206c0d4883d0316 0xe601188fd06ae 0x1c6c44581df0005) (w 0x14b449383970ba2 0x219c46185510aaa 0x1014377872a8103 0x25ea089c3b506a6)) (q (w 0x1c54318825d0452 0x110428c8651050a 0x230c00180190d3e 0x2a5427284cb10ce) (w 0xe48788c5098e 0x20429682910ebd 0x194c2b68579123e 0x10fc499867d125e))) (q (q (w 0xf64001871b072e 0xd84026820d0226 0x131c265851d152a 0x4b40978bc706ee) (w 0x2314095813314e2 0x6a441e83f9121e 0x8c47e83571036 0xe01c83b5070a)) (q (w 0x2e4200ccc650ca5 0x243c4628c210c42 0xfe429180190672 0xf8c48f4019894a) (w 0x194c1ec856d0af2 0xed42578353072e 0x1b42026c92f094a 0x5cc32b842f0662)))) (q (q (q (w 0x24bc02688ef1842 0x19f448688c30032 0x279401c83b50c7a 0x55436287610d86) (w 0xd7c340818b0006 0xd841ab81a9107a 0x12941fc8523099a 0xda00cc8fd0046)) (q (w 0xf5c026cb39092a 0x8c1fc890f118a 0x45a040c01911fa 0x39c028844b015a) (w 0x19a439680ae80a3 0x45c2c681f701c6 0xdac2aa8551145e 0x144524836906ce))) (q (q (w 0x11c4239834701da 0x24cc02a842d0bd6 0x1334253860d02e6 0xe5459c8495166e) (w 0x230c48f808106a6 0x243c462890d10ce 0x6c43ea867d07f2 0x8c0d787fb1036)) (q (w 0x279435d8039076a 0x1d8435b86c31376 0x62c00181550d8a 0x6a441e835f0d02) (w 0x14600c88fd06ae 0x1004040c5d311bd 0x20604080508227 0x1940fb80e51349))))) (q (q (q (q (w 0x122c01a8a2f022e 0xc400e83310e6a 0x24bc281842f01e2 0x23bc007893302e6) (w 0x2ce42668a95094e 0x44c04083d707b2 0x219c461801900a2 0xfe448788c5121a)) (q (w 0x1fec40d81b10faa 0xed4011863d035e 0x1b0c4f286bb0072 0x1b1c35886c50d6e) (w 0x1a040c5800302aa 0xd5c0d4883d06be 0x15c055401991fa 0xf5c59c84950b9a))) (q (q (w 0x243c4628113080a 0xed40d887d507f2 0xd5c0d4818b0072 0x1b4c38b872911fa) (w 0x76011863d0e0e 0x3084102842d0161 0x196c4528b39009a 0x13840b082e905e6)) (q (w 0xf5c200870301ce 0x243c462890d1186 0x1aec40d867d07f2 0x1a040aa86c30f02) (w 0x2ba018c65706be 0x1634063866903ee 0x17ac477852f02e6 0x133402a8a950c1a)))) (q (q (q (w 0x154459c8495166e 0xda41b383630aaa 0xc42028361065e 0x1ca432b801d123e) (w 0x1c5c37886ff0da6 0x2434433871b0e0e 0x19f41fc890f118a 0x1fec40d81b10faa)) (q (w 0xed4011863d035e 0x1b0c4dd89e50072 0xc0aa86c50ec2 0x20f41af86810316) (w 0x7647e83570352 0x173c4778391124d 0x39c5248361152a 0x230c59c84cd02be))) (q (q (w 0x1fec48788c5121a 0x1aec1da8023035e 0x62c00181550d86 0x6a441e835f0d02) (w 0x237c3ea881b00c6 0x6c41fc801d0032 0xc601c88fd06ae 0xbdc05c82691349)) (q (w 0x24cc44580e501ce 0x13a42e88c8f02be 0x23bc4938b39099a 0xc4200838d071e) (w 0x8c0d787fb07f2 0x55436186bb076a 0xd7c340818b0006 0xe402581a9107a)))))) (q (q (q (q (q (w 0x206c00e801900c6 0x23f41ab81b10faa 0x252c1c5832c8007 0x663ea892711be) (w 0x2ea00ec8871695 0xb62ea802d05fa 0x23140298be504c5 0xc617282e1121e)) (q (w 0x2f040128bd104c5 0xb8414982b90062 0x243c462830b005a 0x330c15e402d8282) (w 0xb6016826104b6 0xd6083810f0e29 0x2d0400e82b519f9 0x2f0438a82bd03c6))) (q (q (w 0xb43c98141118a 0x29ec16b8262803b 0xaf4149874317ca 0x74003802b004a) (w 0x50448788c50f26 0xe60868140803b 0x206c013880511dd 0x1cfc5368933104a)) (q (w 0x249c29685f70f0e 0x89448f8d5d0ba2 0x24bc01c883d003a 0xaf416c8293050e) (w 0x6b4215860d11be 0x48459b81b28097 0x81c13180890636 0x175402586510c9e)))) (q (q (q (w 0x7411281410bae 0x1d0a01cc02d0072 0xaf448780390f26 0x89400680308073) (w 0xaf4149801d0072 0x2d045798cfc8063 0x89401881e30f26 0x67a00ec02d003a)) (q (w 0x50c452402d8dca 0x19c42e0403191de 0x26c18b4039849a 0x178412d8d288097) (w 0xc5450c84950ca6 0x14659b882505f2 0x5ba02bc99d04d9 0x4c41688063933a))) (q (q (w 0xba417e87c50f7a 0x9b409880628103 0x26e31d823680c7 0x1a2c497811f1269) (w 0x2be2e2892e8157 0x10dc5468c2f125d 0x2c648984e91192 0x2d642ec820304c5)) (q (w 0x14c02c80af0ca6 0x54c18883050e1a 0x296c43084c7165e 0x2d1c1e187af0cf2) (w 0x244c61785230a4a 0x166274833f1192 0x16424a8329125d 0x13a405884c080b3))))) (q (q (q (q (w 0x2bc1d640e580b2 0x2be072805900b6 0x16405780b10989 0x16ac608405989d2) (w 0x2e2057c00d029e 0x8a45f640b180f2 0x131c51c84ca81cb 0x82462380bc81cf)) (q (w 0x2da42bf801c81e3 0x63404d88f88227 0xb6c445830d011a 0x28c1f78b38811b) (w 0x37c046411f8362 0x1cc076811f025b 0xc5402a801d0316 0x7f41038583184e))) (q (q (w 0x194c14d848f16b2 0x27c02982e480ab 0x1e4c17d82411942 0x15408fc0a5055e) (w 0x15650d80250526 0x286c0128293023d 0x15ec2368cce823f 0x27c0298a6c825f)) (q (w 0x27e6138ca1128a 0x62c18a84950259 0x3b404f804b0c8a 0x4bc2478a1b00e6) (w 0xae40128055023e 0x309c08940258536 0xa6c08f802504de 0x26c0c640258526)))) (q (q (q (w 0xcec1be832080ab 0xa4c14d8b690b0e 0x27e086802480e7 0x1a34468810b1189) (w 0x5600a885900fe 0x44e14c81c1140a 0x47e16b825b0629 0x47c1318793026d)) (q (w 0x1ccc15c82930226 0x23e204fc09f0532 0x43c04f41139416 0x47e06f807e813f) (w 0x4b65f28cc304c5 0x4be4d385f11639 0x47a09bc4f10681 0xa64096411f94da))) (q (q (w 0x286c00882b90526 0x4f60868025013e 0x222a09fc45b088d 0xb0209ec13d18d2) (w 0x192c66785d90452 0x13b41e283d117be 0x333c2ec4141867e 0x19dc33c864b0b62)) (q (w 0x440d3846d0282 0x194c50d8cb48283 0x50c64c85be8287 0x286c09e824f0282) (w 0xa6c15c809f18d2 0x16c467780a48287 0x4433c814301f6 0x504328862b0ca6)))))))) (q (q (q (q (q (q (q (w 0x286c09e824f0526 0xa6c15c809f18d2 0x50e11482fe81f7 0x20f4493809d11dd) (w 0x54c042883c82a7 0x54446f81539922 0x13342b382e50256 0x504328866b0286)) (q (w 0x93c07d82b91436 0x27c0868c69027a 0x32cc04940fb8536 0x50432980fb05ba) (w 0x286c04f82b90536 0x3ee634813d049e 0x50627a846b1729 0x2da40afc2070629))) (q (q (w 0x58614d80fb0526 0x28740a980df03f1 0x87c172812b02a2 0x27c1498161014a) (w 0x4f450d810d18d2 0x6d20a9c0fb0ace 0x57c03941618136 0x3ec5b481530b9a)) (q (w 0x3ee63482930536 0x328406dc0db1671 0x119450d8c69062a 0x12543288cbb067e) (w 0xf3459c415381f6 0x19e463482290a96 0x57e04f80fb02a6 0x4fc24a82051691)))) (q (q (q (w 0x18ac0af82e502a2 0xa6414d86770cf2 0x3ec50d809f0022 0x50c2ec413f82a6) (w 0x1944329866b0af2 0x54c09f84a7094a 0x27c008829b01f6 0x93c50d810d18d2)) (q (w 0x24c0a040fb827a 0xf4416085d90af6 0x193c0d38495078a 0x286c008842b0ca2) (w 0x5061d082c0827f 0x294042857b0119 0x2ad416d88d50316 0x2da406f811f0096))) (q (q (w 0xb6416b8a1b01da 0x43409e824f01f6 0xbf414d829318d2 0x6c406d408d81f6) (w 0x194465d833f0096 0xb5c16c813f092a 0x31a409e824f01f6 0xbf4046829b013e)) (q (w 0x29b4025408d81f6 0x62c2b382d705b2 0xa1441287ea81b7 0x39a07dcb37092a) (w 0x6d4506825107a6 0x6c64888f90136 0x3ec16d80df1116 0xb6417d8d6708ba))))) (q (q (q (q (w 0x14076863d05ae 0x4b406d808d18d2 0x4450d810d004a 0xa6c14c82b9013e) (w 0x174c039401b8526 0x2da400d8315040e 0xa4c0468c690536 0x52c61d86528037)) (q (w 0x5440d986790242 0x309c50d809304f6 0x6ca049c2fd062e 0x24c0e68207003e) (w 0x7e17e8317184e 0x56425384e90f8d 0x309c650801f092a 0x94096801b05fa))) (q (q (w 0xae414982990536 0x434634809f0022 0x23e200dca1b011a 0xfda00fc83302c2) (w 0xe6c236805f079e 0xb0a012c011034e 0x331c29f408d8036 0xa6c0528b6f0586)) (q (w 0xba049c01b0526 0x2f0204fc88b06da 0x78c65740db821e 0xe2c1914047808e) (w 0x7fc07f8c3e81cf 0x1f3409388fa81f7 0xa1c047411f9136 0x23e36182bd1336)))) (q (q (q (w 0x2904014868f1135 0x38408580a68243 0x3860d8878a814f 0x14c18b82d91095) (w 0x103401e817910fa 0x53414d819480a7 0x260c46a889b17f2 0x14e01e82bf00a6)) (q (w 0x284c69485610121 0x73c4fa80690daa 0x212c097805b1346 0xc6c1528895112e) (w 0x4240bb8bf9062e 0x2abc01e840d00a6 0x14e34081e10c7a 0x12e18b82fd0095))) (q (q (w 0x21f444d82990dc1 0x4340c48ac1057e 0x1a0403f803d00a6 0x175c029cc9f109e) (w 0x22bc0de805280b7 0x276401e805b112e 0x16c44b8053193e 0xc440504091807a)) (q (w 0x5244578263138e 0x274c01e8897044a 0x244084810310a6 0x16c64f8053049e) (w 0x28415c82e68143 0x40c4298149044a 0x16c44b80910212 0x14e01e8c9f00a6)))))) (q (q (q (q (q (w 0x5941b6830d1115 0x5941b6801d00a6 0x78c3a1405b80a6 0x24616182bf0f26) (w 0x59402d877f13f9 0x20ca029c03d00a6 0x125447e405b821a 0x174c59e820305e2)) (q (w 0xae4017807f03c2 0xc6c123875c8143 0x9c46b241039616 0x69413e8277062e) (w 0x42615e863d168a 0xc6c6b2824704e1 0xaf431e8b0b062e 0xba42108bd6824f))) (q (q (w 0x9c400f412d9136 0xc5413e82770ba6 0x644361899b025a 0x31e444d88110262) (w 0x424093818b0362 0x3b403f863d0152 0x7e0f082bd050e 0x642096c07f11f9)) (q (w 0x85416f405780ae 0x20f402b87bd1032 0x210a097c8a50316 0x4f621287db05be) (w 0x2f1c69281d50189 0xa1c076883d114a 0x23f42e781a90316 0xbc05082bd00fe)))) (q (q (q (w 0x7f424a812c818b 0x28400f80c5175a 0x359a00fc02f03c2 0xa3c0f040a1848e) (w 0xc6c0ff8bac818b 0x7e00f80c4827f 0xc6c58582ad0141 0x23f2050c63d062e)) (q (w 0x237c017807f003e 0x7f200fc0530252 0xad459b4149892a 0x2db408183168297) (w 0xc6c2e9817e8207 0x40a070c0e10362 0x34407441039436 0xc0c43c82b708c6))) (q (q (w 0x9dc3ae40d18c5a 0x22c01240e984fa 0x9400a8c38804b 0x286c235811b02ae) (w 0x1e54329842b020e 0x80c017822d0832 0xc143ae81e303d2 0x69406880e9062a)) (q (w 0x37c2e781030356 0xafc01588df01c2 0x7c0298a1b057a 0x2db40378cfc802b) (w 0x285c05d81b11616 0x161c2e68342804b 0xab43b3887906fa 0x5405081b101be))))) (q (q (q (q (w 0xc52037c01f004a 0x292045c30504ee 0x37c0458a1b00de 0x9400a80a10362) (w 0x2aa4497406f803e 0x25bc20c87950c1a 0x8ac07682c30ba6 0x1bec37b89bd0f06)) (q (w 0x20f42e782d1124e 0x22943fd881b178e 0x6ac143867d11be 0x2840d880df034a) (w 0x9f418a82e9002a 0x5600f802500de 0x30fc1f9857b047d 0x30d2037c1cf0586))) (q (q (w 0x1082050c107092a 0x28415f82871446 0xba4306892f0a5a 0xc5420c87950ca6) (w 0x80c4b7802f027e 0x78c0f381ff03d2 0x22942e7892700de 0x7c33e805311be)) (q (w 0x4bc09e406f802a 0x15c41740a18316 0x173c44b880d11ca 0x29ec132802f0142) (w 0x62c0d48307062a 0x3b40e781cd00a6 0x290c16182bd050e 0x54037801f01be)))) (q (q (q (w 0x1be0e7806f1346 0x9944cd83270629 0x2f1c16680b90d86 0x20f40c980791036) (w 0x249c017821513aa 0x12843fd85cf0bae 0x2ec45288c50faa 0x74403788df142e)) (q (w 0x1be00a801f00a6 0x5945e38b8f0171 0x64c03c85cf1a4a 0x285c46284a10ff6) (w 0x1f54182890f0176 0x2ec2d9802f19fa 0x2540c240798bae 0x26a428d84e9094e))) (q (q (w 0x243c4628cfd134e 0x2ec50b81a916da 0x14c46f8079107a 0x1e60378015003e) (w 0xb0c14380ed00ad 0x16740aa4095857a 0xd7440d883d178e 0x229406f89330352)) (q (w 0x3fc18a40a18316 0x16cc67e87e1060a 0xbc5d689270142 0x237c2eb85cf0ba6) (w 0x1bc00a801f00a6 0x18b468d401580f2 0xaf41be8b72803f 0x1be14a8b890c4a))))))) (q (q (q (q (q (q (w 0x21d203cc9f5062d 0x29658880a18d16 0x1e418d82791acd 0x3862e4801481a3) (w 0x4d2055c0ab126d 0x42c4c889f916da 0x2c609880b081d3 0x1b944ad81bf0289)) (q (w 0x20ec5bc88ec8207 0x40e0818a370e82 0x19e2097c10b0501 0x26342dc812f001e) (w 0xb4c62f82e91662 0x2374691821504ca 0x1b0c4cd8bbf002a 0x20bc16686c70d46))) (q (q (w 0x1f2444b880d0316 0x14c01781b10352 0x16e44c6412f81c2 0x317c1748b310cf2) (w 0x4bc13284e905a6 0x1b1c4cd86a31a46 0x2efc3e482cd0d86 0x6c40d4880d105e)) (q (w 0x171446e82150316 0x225c029802f002a 0x2db44c6412f81c2 0x54097899113f2) (w 0x9e44c6412f81c2 0x264418b831b00d2 0x1dec2e288dc826b 0x1f2416686c31336)))) (q (q (q (w 0x6a4406882f177e 0x68c09a818b0362 0xbc00a812f11ca 0x4be070889700a6) (w 0x4bc46a80a700fd 0x54029802f01c2 0x5fa00ac0150b96 0x317c149897b0b9a)) (q (w 0x183408981a0814f 0x112404d88ff050e 0x173c323817f11f2 0x1fc18a88d50ba6) (w 0x4a4017801505fa 0x65c18940e180a6 0x9244b4887d0f5e 0x12140ff87051426))) (q (q (w 0x174c0bf801b0586 0x285c18a88df118a 0xbf44e2812901c2 0x191403940e1802a) (w 0x1ce18a83ed0c8e 0x80c29b8c8105e1 0x1df404982bf057a 0x25ec3a2807305f6)) (q (w 0x173c0cc8a1b0ba6 0x235406f802f00fe 0x37c029802f00fe 0xaf2029c01501c2) (w 0x1e4c0498047808e 0x3840cc8a1b00a6 0x6c0234053802a 0x11e50d87930122))))) (q (q (q (q (w 0x309c32385cf15e9 0x9417e85b30ba6 0x540f088df0176 0x15845b940918252) (w 0x23604682bc81c3 0x4be29f855f016d 0x25a433c80dd150d 0x121461381370492)) (q (w 0x286c00d812f05fa 0x54048808d00a6 0x242417e8536826b 0x237c2e785d312f6) (w 0x2340948135139a 0x26fa094c0150122 0x4a414d89cd092a 0x540298091011a))) (q (q (w 0x24c64182be80a7 0x2344df8a1b0216 0x24600a805317c2 0xbe42e289df12f5) (w 0x32a4048848f0eba 0x5450d808d17c2 0x284304409180a6 0x171402940a185f2)) (q (w 0x2442e481a28253 0x246029819b00a6 0x2cc44e287431211 0x2f84094809105fa) (w 0x242094c053002a 0x540948275184e 0x28418b401580a6 0x292c25d800e80a7)))) (q (q (q (w 0x2b4c18085b90cf2 0xc2c12184268123 0x2843a88ad28143 0x2574006830b01b2) (w 0x3665468c2e8143 0x26e44a38a2517dd 0x36627480d88253 0x2a09ac54502f9)) (q (w 0x13b44a3400b861a 0x1e00380f2828b 0x1bd2079c03d0599 0x2804013414d807a) (w 0x49e0258126804f 0x2e20a9c0971665 0xc3410d40b9861a 0x3561b780d482b3))) (q (q (w 0xdfa031c03d00c5 0x25c01b415f8262 0x21e29d8086806f 0x50a0b0c1070761) (w 0x13a467540e581ca 0x5de29d85528287 0x21455f80751065 0x36621b80d880eb)) (q (w 0x13a44d889b317de 0x18f40a2801507ae 0x5f6598877c82f3 0x20420c2c5b90cda) (w 0xba42d28a610276 0x299c33b86731136 0x95c2a781868313 0x6e40d287cd00fa)))))) (q (q (q (q (q (w 0x263c52b89bd18ee 0xb4c37c86fb0d46 0x226c09088110276 0x61433c87af05d2) (w 0x22041538cc90312 0x17142e58c1b11f6 0x62c340801507ae 0x23e40cc81e101d2)) (q (w 0x31da0c2c8e70b8e 0x3ac014813b0076 0xbf43be889b1022 0x23ec00a82e90606) (w 0x6264ef817e8077 0x2cc43be83150e9a 0x23fc2e281130076 0x784473818507c2))) (q (q (w 0xc5201dc5c70332 0x19dc19587550312 0x171c00a83d70cf2 0x176c1008382830b) (w 0x1604430846b08de 0x4a421b80cb1aca 0x541eb814517de 0xbf44d885c71366)) (q (w 0x61418183050efa 0x12fa094ca170d1e 0x13140138a3503ce 0x4a41fd843f0236) (w 0xbf44d885c70e8a 0x61418183050efa 0x285c2e28a170d1e 0xea013c19903c2)))) (q (q (q (w 0x9c0f08a170d1e 0x279408c881e804f 0x2b6c04e403b8e42 0x1f6428681a51082) (w 0x62c340822702f6 0x210208cc38b0d1e 0x4640428169034a 0xe2c34783d70076)) (q (w 0x95c43684208077 0x31fa08cc6e50d4e 0x5ec1c289570cde 0xc5417481190e4e) (w 0x171c3a280290d02 0x1714495803b11e6 0x5a40f080e91152 0x100c1eb85cb111e))) (q (q (w 0x66448080150fb2 0x46602281988077 0x155c03b81390ed1 0x266c3b0872505a6) (w 0xa3436e86df0dc6 0x76c40f814d04ae 0x24d461f82e90a5a 0x2c4401d831503e6)) (q (w 0x21bc4658c5f0232 0x171c49186810cfa 0x24ac0f088a90052 0x223c0b481990b8a) (w 0x1f6420183d70b96 0x2f6a01dc901002a 0x14b461b817f0b4a 0x1b741538a63126a))))) (q (q (q (q (w 0x9e413f82531622 0x5a401d82650622 0x3a4340801507ae 0x22a4014888f1246) (w 0x17143a2892b03c2 0xee2e381990b96 0x77435686e704d5 0xb5412b82a305de)) (q (w 0x1b1c4cd86a305a6 0x21407980b90d86 0x694420881f0262 0x1714014803b0152) (w 0x245443780151152 0x62c2e389230d02 0x223c0cc81e101d2 0x1d1404840298b96))) (q (q (w 0x541eb82810442 0x17144bd403b85fa 0x2cc401d8b110123 0x171c2e5802905fa) (w 0x13ea014c0fd0332 0x14b45318c370b4a 0xa9c12988ff0dba 0x17143a2812111f6)) (q (w 0x73c2e388f90596 0x1f3403e82650606 0x540cc8c5f0506 0xa434785cb005e) (w 0x2e607e81e10d02 0x172c05c80911135 0x3f401481e10d1e 0xbf401d817c8123)))) (q (q (q (w 0x78434785c70332 0x2e6048802901fa 0x1a3c04880450ef9 0x3f40cc802903c2) (w 0x239c66481e4808b 0xe2404385528123 0x5ec29681390fe2 0x3b447f82d30a1e)) (q (w 0x1adc3b089bd0e4a 0x1b8c15f86051336 0x95c14386dd0dbe 0x1f340ed807d023e) (w 0xfe41bd841b0416 0x13ac4dc85810bd2 0xe433788110122 0x114598827f05d2))) (q (q (w 0x226c3a2812111f6 0x172c01780b90b8a 0x22cc47b8857116a 0x1a04074868f11f2) (w 0x7840cc85c70cfa 0xa401384cd01fa 0xcda013c01507ae 0xd3403a80f30262)) (q (w 0x14240c581a90a3a 0xa423389a28053 0x1a04017801505d2 0x2ec51f80270b8e) (w 0x2e3c058404583c2 0x6a40d8834d0fb6 0x109402283170316 0x2084340802f1156))))))))) (q (q (q (q (q (q (q (w 0x139c272891b068a 0x784274868b11a2 0x54460a4075804e 0x29428e815b0392) (w 0xd1405d8b31062e 0x234427384e51236 0x9c27481e10d16 0x9fc2c085e88123)) (q (w 0xe417d88750163 0x1d44bd80af0122 0x246c468834503ae 0x139400a83d70d16) (w 0x78427480bb09ce 0xe40584075804e 0x2f8405240398c12 0x75c4bd80391662))) (q (q (w 0x139c2728917068a 0x13a405d8075119a 0xc5a01cc02703c2 0x290417980450052) (w 0x207c1a280391152 0x1d448b88cd1272 0x13943408015005e 0x9c0f084e909ce)) (q (w 0x78427480bb0b96 0x13a405d85c5004e 0x2882014c02703c2 0x2ac1438131085a) (w 0x2cf44548a410236 0x207c588897b179e 0x24ac2e583d7000e 0xd3449185c50e8a)))) (q (q (q (w 0x171c00a80290352 0xe601381e10176 0x28fc07c8b611871 0x16240248038808b) (w 0x148c5468493008a 0xa400388cd122e 0x9c0f080bb0b8e 0x54a01cc01507ae)) (q (w 0x10742908075886e 0xf5c2e3803913ba 0x233448b80bb002a 0xd4201cc02703c2) (w 0x149400a83d70b8a 0xe4285833f156e 0x245c01481e10176 0x27aa01cc027119a))) (q (q (w 0x2ea048c2650702 0x1d2057c1e10b8e 0x541eb8c2f0676 0x1d634588d11236) (w 0x255c61b852d0155 0x124c61683c70b4a 0x246c2908a3f151a 0x2bc03a892511a2)) (q (w 0x1a2c45580290176 0x18fc01381e10072 0xa43518a570122 0x22ac468891b0176) (w 0x9c0f080390d16 0x234448d863e8123 0x2e62e581c28163 0x4c40aa86c70122))))) (q (q (q (q (w 0x1ec0c588ab1042 0x2ec05881b10fb6 0x5401c868b0052 0x24601381e10d02) (w 0x1a2c04885c51259 0x2460f080bb0072 0xa401c868b0161 0x9c0f080bb0352)) (q (w 0xe434580911086 0x124052409183c2 0x1714022858912f6 0x1c54684930b96) (w 0x1d404880b10a42 0x1a2c48d88d1015e 0x541eb80bb0072 0x1e014802703c2))) (q (q (w 0xf5c2db80d90655 0x1ebc4d889b3002a 0xe600380270052 0x4dc204875517dd) (w 0xf5c67e81350442 0x1ebc5338027002a 0x11601c80070052 0xa4c444804f1431)) (q (w 0x2bd2024c9b10b66 0x71c6138ca706b2 0x53c01c8049008a 0x26c417e806702a2) (w 0xe60148027000e 0x1a640dd81770389 0x60c145828d0696 0x266c3b0898f05a2)))) (q (q (q (w 0x1b1436381b7041e 0x2f1c18f81590d86 0x104042800b114a 0x71c0ed802f07f2) (w 0xba46b280eb0a46 0x164076846b021e 0x14c4065891f0cee 0x784340867d0496)) (q (w 0x7cc0e7818b1362 0xe40b2811b0932 0x541eb80070052 0x46c21f80270362) (w 0x6c401c81650052 0x1265d38045804e 0x124027cb9b0989 0x13a022c029008a))) (q (q (w 0x2f1a024cba70052 0x51c15e404f82ca 0x1f8a02ccc5f0e9a 0x10fc02c8cfd0a62) (w 0x1c01481e10d02 0xf5c08d8499008a 0x2ebc36386a300f6 0x54340818b0faa)) (q (w 0xe401481e1009e 0x59402480270362 0x2fbc1fd8946808b 0x51406c40498236) (w 0x1d1402489b11366 0xe402285c50b8e 0xa400381650362 0x10fc00a83d7004e)))))) (q (q (q (q (q (w 0x171c2e287450092 0xf5c0d88039008a 0xa40138007002a 0x115c154404582ca) (w 0x26c44d9850b082e 0x1d5415e404f8dda 0x26d46208673027e 0x10a46248cfd079a)) (q (w 0x2db455b804f004a 0xf5c37689a90a4a 0x1c4d881e1002a 0x122027c029004e) (w 0x17143a28179087e 0xe4420883d0b8e 0x13c0d481b1008a 0x541eb8029000e))) (q (q (w 0x1d5415f4007804e 0x20b441b8a8d0cbe 0xd3423580270352 0xa601381a903c2) (w 0x148c22d85db0ce5 0x20b441b8029185e 0x9c0d481e1069a 0x5d42f98c768053)) (q (w 0x1a9c4f28a6305aa 0x8540bd87270e42 0x47201cc38b00fa 0x251c41f803907f2) (w 0xe61a6882d106e 0x95c0c3854f18ed 0x1be4351898f14ae 0xe4305828705aa)))) (q (q (q (w 0x172c017807d042a 0x78464f80270276 0x1c418838b1072 0x171c2c58745002a) (w 0x2fc461889088073 0xbf401d8b310e86 0x20dc2c580391052 0xe62e381e1069a)) (q (w 0xa401c85c51075 0x6a4401850918f2 0x40c4144029804e 0x16bc41d897b0716) (w 0xbc41880150b4a 0xac40bf4039993e 0x62c2e380390cea 0x7841a684cd000e))) (q (q (w 0x26418882650052 0x327c13a802f00fa 0x6a42848c79002a 0x3c1404039804e) (w 0x17a42c08bf1060a 0x147c62f84a707ae 0xd3401c8015000e 0x20dc416802903c2)) (q (w 0x2fc201dc0270352 0xec33885b91662 0x7841a6803918be 0x20f401381a90052) (w 0x562014c0270352 0x1b44954039841a 0x207c3ec88f310f6 0x1a2c47a403b9272))))) (q (q (q (q (w 0x134c384404591e6 0x171c492404989aa 0x267c02086930696 0x10c423c810f020e) (w 0xd1c0ba89c3085a 0x135426989e50802 0x274361832d0c0e 0x24b40998b530716)) (q (w 0x21cc48c88210fb6 0x171401d868b119e 0x9c0d8818b002a 0x11405d86810052) (w 0x22aa027c00703c2 0x1d140ae8ad305de 0xb1c2a480ad038a 0x31c1a78ae1022e))) (q (q (w 0x1cc400080ef0186 0x1242168bc50e22 0x10040ba86cf0662 0x11ec35d89e50d6e) (w 0xcb430384d509a6 0x27419a86c30d8a 0x24b40998b530716 0x246440088210fb6)) (q (w 0xec34588cf10e6 0x5402780ab0b8a 0x9c0d881af0316 0x11405d86810052) (w 0x1f62000c00703c2 0x201dc7db0d16 0x540f0803b00f6 0x601480270362)))) (q (q (q (w 0x9c28485c50045 0x2439c85e8809f 0xba4182831103e2 0x16dc3d786791132) (w 0xbc4ee8c2f151a 0x306c2e582a702ce 0x23bc47885c5001e 0x541eb88e91162)) (q (w 0x4014818b000e 0x71202cc0270d02 0x1c2416380c3022a 0x5d42008a2f178a) (w 0x134c35d89e50d6e 0x85c099804109aa 0x2fc36186c50716 0x212444e88931096))) (q (q (w 0x3d43f388a31012 0x3b4087808103e2 0x80c15e82c3050e 0xc4461685e903e6) (w 0x19e423d849305d2 0x1c00785230f5e 0xa40d881af0316 0x1a0401780590002)) (q (w 0x541eb85cb02c2 0xcd2020c0270b8e 0x207446483550266 0x62c00a80411252) (w 0x9c34080010052 0x2a3419a404180b2 0x24a440e88c90266 0x7643368b3080cf))))))) (q (q (q (q (q (q (w 0x3c2918a8d04b2 0x16e42ee8c5f00ce 0x541eb80410b6e 0x4014818b000e) (w 0x10602c80270d02 0x1514489800f0ce5 0x171c0a9406d8a8e 0x25c61780670872)) (q (w 0x1074290851f082e 0x1a04014818b0082 0x40368059004e 0x10600a83d7000e) (w 0x29c401180e7124d 0x142400a80410047 0xa4013818b000e 0x57a020c0590d02))) (q (q (w 0xa240ee81c5041e 0x38c29780cf0aa6 0x134c0248a810eb2 0x11c4043842d02e6) (w 0xe341c3867d173a 0x304540406793ca 0x58c168815d09a6 0xf5433c806105d2)) (q (w 0x19c2908a8d0b62 0x1aec4cd86b70ec2 0xd1c1a4834b114a 0x3c36186c5070a) (w 0x2ebc19189ef0106 0x230c4868867125e 0x29c43fd88c51036 0x171448f802f0faa)))) (q (q (q (w 0x162c02785cd0ba2 0xf5c02c806d0082 0x6bc0c58007002a 0x401480270362) (w 0x3dc45240418d02 0x38c0678287051a 0x140c2698a8101de 0x1dc0b08349127e)) (q (w 0x17344f2898f123e 0xc8c4f786c30d8e 0x206c4868867175e 0x23bc3ea8a710ff6) (w 0x62c003801507ae 0x9c0d881a9035e 0x10434080010052 0x562027c5c5009e))) (q (q (w 0x212c0ed872f042a 0x5846b280ed021e 0x28c116805f0196 0xbf40ab80eb005e) (w 0x6a40c581cf1662 0xea42e386810052 0x1c00a83d7009e 0x17ac1f0832900e2)) (q (w 0x9c0d880010082 0xc0c17e87e080b3 0x2cf4066831480bf 0x171c2e5805f0fc2) (w 0x1d0c07b40618002 0x58402f89c500c2 0x1c00a83d70b96 0x41f080270352))))) (q (q (q (q (w 0x1042f580590b8e 0x10401188ee8083 0x1c2848015009e 0x1a0401480270316) (w 0x122020c9310047 0xe2c04e832d0802 0x171449540498266 0x23cc02086d30092)) (q (w 0x232c48a881f0fb2 0x142400a86810046 0x9c0d8818b000e 0x78400086570052) (w 0x1f0c2e587d48003 0xa4000808500f6 0x601380150362 0x8e0008b4f0049))) (q (q (w 0x1f401d8b6d002d 0x26440118015045e 0x172c01740178002 0x5c4fc803b00fa) (w 0x8c3408001002a 0x2db4088802e802f 0x5c3ea80bb00fa 0x400a86810046)) (q (w 0x1a2c455401783c2 0xc3c0b840239152 0x414345881e804f 0x268a014c0450276) (w 0x40e989f9176a 0x76c352816e8077 0x5c03c82bf01da 0x8bc000831b04ca)))) (q (q (q (w 0xc5c05282ad0d02 0x264402980230052 0x1c0f0803b0002 0x8c064834c8047) (w 0x1fd2011c00103c2 0x17141328bdd048a 0xc5c18d82e905fa 0x8c5b6800901a6)) (q (w 0x8bc4c88017000e 0x82004c0010076 0x24000831705fa 0x8e00080c88043) (w 0x20f40c7808f16a5 0x206c3ea86810046 0x229418b82e9027e 0x46208017004a))) (q (q (w 0x2400388ef0042 0x2acc67e400783c2 0x78405d8b6d000e 0x3ec000c0010012) (w 0x4c0004007839e 0x4e62680008013 0x4c003c009000d 0x38200bc31b16da)) (q (w 0x21a40c0402186e6 0x31641248c1f0196 0xafc00a83d703a6 0x1f82011c001021a) (w 0x30fc0098c590abe 0x194c43c89c9040e 0x3372012c001092a 0x3164124802f183e)))))) (q (q (q (q (q (w 0x994340800103a6 0x30fc3108b368053 0xaaa01dc00118be 0xee01d80418406) (w 0x268a022c3050026 0x1f43ea40498296 0x309c01780a706ea 0x31c2027c015003a)) (q (w 0x7c67e405383c6 0xbc62c85d100a6 0x5403d807d107a 0x78c091401f8002) (w 0x1754009874501d6 0x17441398c5f00a7 0x22c41e8085005e 0x13c00f87d5034a))) (q (q (w 0x7e3408001002a 0x462c85d100a5 0x2d94222800e809f 0xdf42ec84c90b36) (w 0xb0c61f89c907e6 0x18f4557801507ae 0x502007c0090002 0x43401a883d0072)) (q (w 0x431e8aaf034e 0x32c0c580ed118a 0x80c33686530bb2 0x3c0ed84190f2a) (w 0xbc00f801507ae 0x2434088c5009e 0x40098007062a 0x3cc011883c801f)))) (q (q (q (w 0xc5401486e3137a 0x231400783050116 0x3e452801f0316 0x20f401381a51295) (w 0x258c577813b0716 0x17345358b9711de 0x21e41818cab06fa 0x3c0e7862d0ece)) (q (w 0x2abc00a83d711fa 0x231434080010c7a 0x3e452801f0cae 0xa8401980650d65) (w 0x99400980b50166 0x4a011c3150052 0x8e01183050606 0x1a8c01180070075))) (q (q (w 0x1fec3ea86c70d62 0x6c40b686d10006 0x5400785090caa 0x219c48680010c7a) (w 0x3e00f86570316 0x20f407a804302a9 0x1a4432a81a90ff6 0x219c461863d11fa)) (q (w 0x1b8c4de86570316 0x1a0400e802f04aa 0x99400f808d03b6 0x8e000800f184e) (w 0x60c00d80dd0f81 0x33044e689610f5e 0x354c68189690492 0x1b8c3928023014e))))) (q (q (q (q (w 0xbc13281ff04aa 0x7461382fd03b6 0xf5c00f800f011a 0x431e8aaf002a) (w 0x2574097400f8d02 0x3d404680ed057e 0x1ec0c5800102da 0x20f400a81b10faa)) (q (w 0x26fc028401f8352 0x131c265896906ca 0x4ac5e38a71011a 0x263c0bd83850002) (w 0x1ec340801f0d8e 0x6a441e81b10faa 0x3484001801501be 0x10467e4023801e))) (q (q (w 0x994157831505f2 0x740ed802f04aa 0x763408001011a 0x172013c4950001) (w 0x7b448f85530b22 0xc00a817b0cfa 0x2cf2001c1db1a42 0x194c2b680030abe)) (q (w 0xb4c5218287004e 0x2294179809504da 0x1a8c4c78023003a 0x1b14363899b0ec2) (w 0x1f5403d801f0d86 0x24cc0d481b1107a 0x540c5800f01be 0x37a001c6810002)))) (q (q (w 0xc5c55980170092 0x206c00080030096 0x73c2ea8caa8007 0x4a007c04f0002) (w 0xc6c12380178296 0x40a48001062e 0x161c0378222803b 0xf5c62483790f0a)) (w 0x7e0008653002a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,248),(1,1966209),(3,1139542659603767465),(4,139103724585129),(5,10551893420373096783894),(7,139104328564911),(9,12081004712),(10,78),(11,1121520014958362792),(12,39881586467469551772154427326691794970),(13,136901748482199),(14,1843360),(15,76171182108823694169555088),(16,131957033328807),(18,139103321931953),(22,166584602509374),(24,1080983769818849307),(27,69521647356570215791575240),(30,516155),(31,977373488317800582),(32,136904298537127),(34,76473745582587835147780272),(35,16711639215),(37,16711639200),(38,616563661211475939968058720450),(39,139100704637103),(42,599201668440660241140097925134),(43,37781108803955435071840278),(45,123155436535838),(49,37781108803954885181751310),(52,1121528811051458737),(55,1121529913986039989),(57,76171514195260712387305646),(60,12148064416),(63,8590729263),(70,16711639206),(73,9298280534813705658540),(74,6124882014862733205533),(77,16241320039),(79,11678236718),(80,16308986003),(83,139100771754158),(91,1135044011537268886),(92,16174759982),(98,123707541602432),(104,8892136880231421313144),(106,1121528812863447214),(109,106664641618058),(110,133055739748507),(114,73148720008355277063020683),(117,133053390643369),(120,38718430767252305214373520923239219334),(127,9335174031211019157681),(132,1121498572938010769),(133,16980582641),(137,8634112177563386011744),(143,318541517594765121473819363098094486282278),(146,132506184400992),(147,136900339040401),(150,131956428767279),(158,343043509548102098817893497575291008319510),(161,9335065932719830818951),(166,32340979549720044529565710),(172,14206428078128464511811598),(181,1058448177617698913),(182,10552618597779974135887),(191,126455784022190),(198,38689979938510300208349198),(206,1008893188151312417),(225,12483674158),(229,136905372737665),(250,8458366497383761163933457907425306),(254,136903694557344),(280,579413066993516285054074077322),(282,133049564938337),(285,21436337017990776510984055863848067086),(312,1094473127285817464),(317,8855504605810728960144),(331,136903694655654),(341,16712007905),(343,12550799533),(345,134702322540711),(349,1080992019109970070),(352,1090000867967975594),(361,1414163272302936090),(374,1121528813870031014),(376,15571026048),(388,136904768397462),(398,995415378242396298),(402,136904701575335),(409,76171514204273412018749620),(448,11142315338119512449038),(504,9187577558973267255464),(516,139100771729578),(517,8966171588594048057495),(524,1121530463741853863),(528,11585037196439035723823),(530,9298212957725321977899),(537,1135041812513849533),(574,23878056036510077672480790),(583,136905439977641),(589,9187564044322335940742),(593,1026942225639678146),(607,106663769268362),(667,76171514204273412018700455),(671,76171514204273412018692263),(720,1103513862249234576),(767,133606837731506),(794,1026940026280878283),(874,136904768463029),(898,1035937327380496551),(906,131951194357894),(930,15705358563),(944,3449191),(969,12550791341),(981,1458335),(983,139104060407995),(1008,8929260061856380600488),(1068,1008886590141939808),(1086,1171591),(1092,102816485335207),(1194,1008903084158681232),(1195,133605428519114),(1198,16308986006),(1200,133603280773290),(1205,417815),(1224,16174620832),(1229,3416379),(1246,3514655),(1254,12550815917),(1268,1135044010932404326),(1274,12685058214),(1277,539802914745270832856896209035),(1289,1035923583082487942),(1314,9298194943330168922246),(1334,139100771664026),(1367,1876088),(1379,1094503914617913483),(1415,1035925232752582790),(1436,136904298954960),(1438,126455783997608),(1442,11812462737),(1451,16309305491),(1460,1135044011537268916),(1483,128651182932074),(1491,1728659),(1505,133605831172274),(1507,131953878876187),(1508,1035943376841785478),(1512,1026919682966675591),(1520,16174768301),(1522,68915929865480813361356946),(1552,138553297944777),(1555,16980074672),(1567,133053390684326),(1570,134704335896755),(1576,108203214805083494590242854),(1580,16979976365),(1583,16980025520),(1586,133606300934345),(1588,136905372426419),(1594,136905574195431),(1596,725166407867940880),(1605,1458323),(1620,1026923530921762951),(1621,9335174029561080225960),(1629,1135041810500378803),(1665,1026919682966642856),(1682,1080992565912002603),(1714,133053592060070),(1721,127007687237782)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1314894 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1346108c6500a9 0x31400f80ed1672 0x18f4557849505e2 0x6c40c580030002) (w 0x1ec00a83d7003a 0x1f5448f883d007a 0x6a400a88c5114a 0x349200fc01d0362)) (q (w 0x266c0e182d30b9a 0xbcc04a86c303da 0x5b4499883d178e 0x62c00a881b114a) (w 0x7e00f801d0352 0x4a011c495052d 0x11842d08cbb139a 0x7b40f4864f0ca6))) (q (q (w 0x4a013c001011a 0xa6157831505f2 0x740d8855f004d 0x9e000801f011a) (w 0x7c000804700e5 0x1040144027804e 0x7c04680270622 0x11200ec001003a)) (q (w 0x7418a8c5f184e 0x31643f0401f8002 0x3fc0038cab0026 0x50c33c40078002) (w 0x31641248a6d161e 0x6a431680131a06 0x12c17e841903fe 0x2abc00f8007011a)))) (q (q (q (w 0x1e000801d0c7a 0x9ec33c851d0649 0xbf40ff81ed0362 0x74000808d0096) (w 0x9400e401f800e 0x24009401f803e 0xc5462f8c27060a 0x1e00e8007003e)) (q (w 0xc004c12d0385 0x309c0278c27000e 0x3c004401d98be 0x35ca004c0070006) (w 0x4c12487af01ba 0x6c17e896114da 0x97c0538d030812 0x2340ff863d155e))) (q (q (w 0x3e0048001003a 0xb0407284bd0639 0x9243d7800f0bb2 0x340c0098a6d12c2) (w 0xbf40ff825f014e 0xf5c00e8009011a 0x431e8aaf002a 0x180415c84788013)) (q (w 0x73429b8b3d0e0a 0x420c800903a6 0x2cf4138853e801f 0x6e00480010c7a) (w 0xc5442c80a1060d 0x73c0ff81e70a6e 0x1fc000800f0036 0xc00380091116))))) (q (q (q (q (w 0xaf406d82c2801f 0x222c03f88b5001e 0x2042007c0070006 0x3b4419808500c6) (w 0xb0c25f82871136 0x400a82bd011a 0x222c03f8903116a 0x6e00480070006)) (q (w 0xa7405b802108f1 0x45d380090572 0x6c0f788591916 0xc445807f001e) (w 0x6e2e8800f800e 0x3ac15883f1052d 0x3c2ea80090666 0x76000808d057a))) (q (q (w 0x6c5e882310629 0x23431e8aaf10fa 0x3c2ea801d00de 0xb0c06b87150002) (w 0x2d5c38a401b857a 0x17543a2801b03d6 0xacc20c401d801e 0x3c2ea801d0a6e)) (q (w 0x174400080090036 0x311420c400f801e 0x43415f82c31792 0x14000801507ae) (w 0xaec184401b801e 0x26c0e7818d01da 0x2400180010666 0x7e00388fc803b)))) (q (q (q (w 0x2f245f2810112a9 0xf5c037843f1786 0x431e8aaf002a 0x340088005000e) (w 0x62006c745001e 0xf5c477803102d6 0xf400f801b0006 0x5ac0064019802a)) (q (w 0x1ec48f8019003a 0x1fc44580150036 0x1f5401e8003003e 0x36452801b107a) (w 0x1c001812d1115 0x78c44480128033 0x3404680190f26 0x7d4473400d8002))) (q (q (w 0x2c09581510d86 0x25742ec80ed158e 0x31e440885370126 0x73c0e682e91206) (w 0x222c509807300fe 0x18f4557801507ae 0x3c00280090006 0x694003808d0152)) (q (w 0x7600680010096 0x740f182730051 0x760068001011a 0x128c31a895713f5) (w 0x3c4329803f017a 0x4c311826100d6 0x10640f182b50666 0x14004863d155e)))))) (q (q (q (q (q (w 0x3c044801d0022 0xc6c0d58b45062a 0x46006800104e6 0x27d4131821d060d) (w 0x9cc04483150022 0x74006800f0012 0x31e402b88108023 0x49c084828701da)) (q (w 0x2a400082bd0586 0x240c522801f9136 0x74008888b00fe 0x240038003001a) (w 0x2c3a001c00f000a 0x672002c00504be 0x4c0fe801b093a 0x91c002812700f2))) (q (q (w 0x62c02583170636 0x3c00380010006 0x49c0c5801e8007 0x62002c001011a) (w 0x10ca001c0030baa 0x11f413283150bfe 0x4342358833000f 0x35424d864f08c2)) (q (w 0x76c6548015049e 0x3b4025818b011a 0x42c5f08093057e 0x431e8aaf0006) (w 0x3602380008013 0x1fc34680071085 0x434235809f0012 0x35424d864f08c2)))) (q (q (q (w 0x62c15f80ed001a 0x12c65481db0126 0x2abc00a808d17c2 0xc000810b0c7a) (w 0x210c0d287da800f 0x2e5a004c08500fa 0x1eac143814d0b8a 0x22ac18a82e90c7a)) (q (w 0x42c18d8009000e 0x3600a80010006 0x562007c5c50005 0x24b4212814d12d6) (w 0x240068843001e 0x1c001810b1156 0x62c18a82e9002a 0x102a006c0010636))) (q (q (w 0x194c36a8b690b8e 0x42c15f802b0936 0x4600083150006 0x20cc44d80850299) (w 0x6e346807e8033 0x47c47d81a50031 0x93c00a8011050e 0xf418a82e90636)) (q (w 0x76c006801b1136 0x5fa006c00f000e 0x154a008c0030b8e 0x15b447c81130136) (w 0xac418488ff18ea 0x3c00882b904e2 0x1f412a86df0ec2 0x18f444d87cd007a))))) (q (q (q (q (w 0x76c00a824f000e 0x9fc009828304ca 0x4006800304f2 0x15b462889e88033) (w 0xae41388309046a 0x93c31e892d0022 0x95436f87610cfa 0x1a418b801b0012)) (q (w 0x42c13c827f0026 0x76c13280010006 0x171400a807f0d02 0x26001800d0032) (w 0x994141810d0279 0x359406883150316 0x3b415e863d091e 0x6c03f86810586))) (q (q (w 0x3600080030216 0x18f413c827f04e1 0x210a00cc0030002 0x1bec4de800b021a) (w 0xc6c174818b0842 0x24b40068019062a 0x42c00d88ab001e 0xa1c00a80070006)) (q (w 0x2416180ed057a 0x2c02d400d8002 0x62c21086fb137a 0x6418a831b05d2) (w 0xb0c07682bd050e 0x3400480071136 0x8ec016400b802a 0x99447c83810136)))) (q (q (q (w 0x30fc47f831505da 0xaf4143800b1aca 0x1f4003889b007a 0x42c48180050f9a) (w 0x3400480010006 0xc0068125002a 0x1600180070172 0x4a003c5cb0005)) (q (w 0x264418d824700d2 0x260018001062e 0x2e00182750021 0x4c00082b90045) (w 0xc002827f04f2 0x24c062400d8016 0x2abc13c800b001a 0x40e5810b0c7a))) (q (q (w 0xa005c003000a 0x2ce2006c00118d2 0x17a42be8495006e 0x5431e8aaf07ae) (w 0xab40068307049a 0x1400583150216 0x194a006c0010006 0x400685210bbe)) (q (w 0x171c00180050012 0xaac00240098006 0x15fc00b400d8002 0xc540028003001a) (w 0x2cf2000c0010016 0x171c00081cd000e 0x30012 0x0))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h55 h56 h61 h78 h91 h92 h96 h107 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have good : Claims4 f s1314894 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3939,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z999 82),Z2018,Z2948⟩,⟨⟨Z315,Z4025,Z315,Z315⟩,Z1227,Z2239,(R u63 Z3236 63)⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4139,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,Z1535,(R u63 Z2392 63),Z3613⟩,⟨(R Z772 u111 111),(R u98 Z1841 98),Z2692,Z3835⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3960 u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1058,Z2056,Z2992⟩,⟨⟨Z349,Z4059,Z349,Z349⟩,Z1288,Z2262,Z3333⟩,⟨⟨Z598,Z4155,Z598,Z598⟩,(R u34 (R u1 Z1666 1) 34),Z2479,Z3682⟩,⟨Z808,Z1888,(R u119 Z2739 119),Z3875⟩⟩,⟨⟨⟨Z194,Z3979,Z194,Z194⟩,(R u82 Z1103 82),(R u107 Z2103 107),Z3088⟩,⟨⟨(R u1 Z414 1),Z4094,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),(R (R Z2323 u111 111) u125 125),Z3460⟩,⟨Z632,(R u98 Z1740 98),(R u98 (R u82 Z2577 82) 98),Z3741⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1924 34),Z2804,Z3899⟩⟩,⟨⟨⟨Z247,Z4006,Z247,Z247⟩,(R u119 Z1168 119),(R u98 Z2157 98),(R Z3198 u61 61)⟩,⟨⟨Z459,Z4111,Z459,Z459⟩,(R (R Z1495 u95 95) u125 125),Z2348,Z3540⟩,⟨Z694,Z1799,Z2630,Z3787⟩,⟨(R Z941 u27 27),Z1976,(R u119 Z2892 119),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3945 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1012 82),Z2040,(R Z2962 u123 123)⟩,⟨⟨Z329,Z4029,Z329,Z329⟩,Z1241,Z2243,(R u63 (R (R Z3247 u55 55) u61 61) 63)⟩,⟨⟨(R u91 Z555 91),Z4143,(R u91 Z555 91),(R u91 Z555 91)⟩,(R u63 Z1568 63),Z2435,Z3635⟩,⟨(R (R Z776 u95 95) u111 111),Z1855,Z2697,Z3841⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3965,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1069,Z2060,Z2998⟩,⟨⟨Z353,Z4063,Z353,Z353⟩,(R u18 Z1303 18),Z2268,Z3341⟩,⟨⟨(R Z616 u92 92),Z4159,(R Z616 u92 92),(R Z616 u92 92)⟩,(R u98 (R u65 Z1692 65) 98),(R (R Z2486 u111 111) u128 128),Z3689⟩,⟨(R u96 Z813 96),Z1899,Z2762,Z3881⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3985,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),Z2117,Z3096⟩,⟨⟨(R u1 Z423 1),Z4098,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1414,(R Z2327 u125 125),Z3465⟩,⟨Z658,Z1752,Z2594,Z3759⟩,⟨(R u82 Z902 82),(R u98 Z1938 98),(R u127 (R u119 Z2840 119) 127),Z3906⟩⟩,⟨⟨⟨(R Z270 u2 2),(R Z4010 u56 56),(R Z270 u2 2),(R Z270 u2 2)⟩,Z1188,(R u107 Z2198 107),(R Z3202 u61 61)⟩,⟨⟨(R (R Z507 u66 66) u78 78),Z4126,(R (R Z507 u66 66) u78 78),(R (R Z507 u66 66) u78 78)⟩,Z1500,Z2358,Z3553⟩,⟨Z735,(R u34 Z1811 34),(R u119 Z2639 119),Z3800⟩,⟨(R u91 Z952 91),(R Z1984 u55 55),(R Z2911 u128 128),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3952 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1027,Z2044,Z2968⟩,⟨⟨Z335,Z4033,Z335,Z335⟩,(R Z1259 u27 27),(R u107 Z2253 107),(R (R Z3290 u32 32) u56 56)⟩,⟨⟨Z565,Z4147,Z565,Z565⟩,(R u96 Z1646 96),Z2457,Z3644⟩,⟨Z781,Z1872,Z2719,Z3854⟩⟩,⟨⟨⟨Z146,Z3971,Z146,Z146⟩,Z1074,Z2083,Z3015⟩,⟨⟨Z374,Z4084,Z374,Z374⟩,(R u82 Z1323 82),Z2287,Z3395⟩,⟨⟨Z621,(R Z4163 u56 56),Z621,Z621⟩,(R u34 (R Z1729 u2 2) 34),Z2537,Z3703⟩,⟨(R u96 Z823 96),Z1904,Z2787,Z3885⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3993,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1151 u55 55),(R u34 Z2126 34),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4102,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1470 u61 61),Z2333,Z3491⟩,⟨Z664,(R u107 Z1777 107),(R Z2615 u55 55),Z3763⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),(R u127 (R u119 Z2847 119) 127),Z3912⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u78 78),Z4014,(R (R Z299 u66 66) u78 78),(R (R Z299 u66 66) u78 78)⟩,Z1214,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3223⟩,⟨⟨Z517,Z4130,Z517,Z517⟩,Z1509,Z2369,Z3570⟩,⟨Z748,(R u98 Z1827 98),Z2656,Z3806⟩,⟨Z966,(R u119 Z1996 119),Z2922,Z3931⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3956 u78 78),Z88,Z88⟩,Z1043,Z2052,Z2978⟩,⟨⟨Z343,Z4055,Z343,Z343⟩,(R u91 Z1273 91),(R u107 Z2257 107),Z3325⟩,⟨⟨Z588,Z4151,Z588,Z588⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2461,Z3663⟩,⟨Z788,Z1880,(R (R Z2726 u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨Z174,Z3975,Z174,Z174⟩,(R u18 Z1087 18),(R u107 Z2093 107),(R u63 Z3023 63)⟩,⟨⟨Z393,Z4090,Z393,Z393⟩,(R u91 Z1381 91),(R Z2302 u61 61),Z3451⟩,⟨⟨Z626,Z4167,Z626,Z626⟩,(R u98 Z1735 98),(R u34 (R u18 Z2551 18) 34),Z3735⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1916 34),Z2794,Z3892⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4000,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1156,(R u98 Z2148 98),Z3188⟩,⟨⟨(R u65 Z447 65),Z4107,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1479,Z2341,Z3500⟩,⟨(R Z668 u78 78),(R u107 Z1789 107),(R u119 Z2621 119),Z3773⟩,⟨(R u82 (R Z916 u66 66) 82),Z1959,(R u119 Z2855 119),Z3916⟩⟩,⟨⟨⟨Z308,Z4020,Z308,Z308⟩,(R u96 Z1223 96),(R (R (R u107 Z2222 107) u111 111) u123 123),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u91 Z544 91),Z4135,(R u91 Z544 91),(R u91 Z544 91)⟩,(R u96 Z1527 96),(R Z2380 u78 78),Z3594⟩,⟨Z752,(R u98 Z1837 98),Z2681,Z3817⟩,⟨(R u18 Z974 18),Z2011,(R Z2935 u61 61),Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3940 u78 78),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1000 82),Z2020,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z317,Z4026,Z317,Z317⟩,(R u96 Z1228 96),Z2240,(R u63 Z3242 63)⟩,⟨⟨(R u91 Z550 91),Z4140,(R u91 Z550 91),(R u91 Z550 91)⟩,(R u96 Z1539 96),(R u63 Z2396 63),Z3620⟩,⟨(R (R Z773 u95 95) u111 111),Z1850,Z2693,Z3837⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3961,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1059,Z2057,Z2994⟩,⟨⟨Z350,Z4060,Z350,Z350⟩,(R u18 Z1293 18),Z2265,Z3335⟩,⟨⟨(R Z612 u92 92),Z4156,(R Z612 u92 92),(R Z612 u92 92)⟩,(R u34 (R u1 Z1668 1) 34),(R (R Z2482 u111 111) u128 128),Z3684⟩,⟨(R u96 Z809 96),Z1892,(R Z2751 u125 125),Z3878⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3980,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1107 82),(R u107 Z2106 107),Z3089⟩,⟨⟨(R u1 Z415 1),(R Z4095 u56 56),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R Z2324 u111 111),Z3462⟩,⟨Z634,(R u98 Z1742 98),(R u98 (R u82 Z2583 82) 98),Z3745⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1932 98),Z2805,Z3900⟩⟩,⟨⟨⟨Z249,Z4007,Z249,Z249⟩,(R Z1176 u95 95),(R u98 Z2158 98),(R Z3199 u61 61)⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,(R (R Z1496 u95 95) u125 125),Z2354,Z3542⟩,⟨Z695,(R u34 Z1800 34),(R u119 Z2632 119),Z3789⟩,⟨(R u91 Z948 91),(R Z1979 u55 55),(R u119 Z2895 119),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3948 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1021 u92 92),Z2041,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z330,(R Z4030 u56 56),Z330,Z330⟩,Z1242,(R Z2244 u43 43),(R u63 Z3265 63)⟩,⟨⟨(R u107 Z556 107),Z4144,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u63 Z1569 63),Z2448,Z3637⟩,⟨Z777,Z1866,Z2700,Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3967,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1070,Z2063,Z3003⟩,⟨⟨Z356,Z4064,Z356,Z356⟩,Z1311,Z2269,Z3343⟩,⟨⟨Z618,Z4160,Z618,Z618⟩,(R u98 (R u65 Z1694 65) 98),Z2488,Z3690⟩,⟨(R u96 Z820 96),Z1900,(R Z2776 u56 56),Z3882⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3986,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1119 82),(R u34 Z2119 34),Z3111⟩,⟨⟨(R u1 Z424 1),Z4099,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1447,(R (R Z2328 u111 111) u125 125),Z3467⟩,⟨Z659,Z1765,Z2597,Z3760⟩,⟨(R u82 Z903 82),(R u98 Z1942 98),(R u127 (R u119 Z2841 119) 127),Z3908⟩⟩,⟨⟨⟨Z276,Z4011,Z276,Z276⟩,(R (R Z1208 u32 32) u56 56),(R u107 Z2200 107),Z3220⟩,⟨⟨(R (R Z510 u66 66) u78 78),Z4127,(R (R Z510 u66 66) u78 78),(R (R Z510 u66 66) u78 78)⟩,Z1506,Z2361,Z3560⟩,⟨Z745,(R u34 Z1812 34),(R Z2644 u123 123),Z3801⟩,⟨(R u91 Z960 91),(R u119 Z1987 119),Z2912,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3953 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1037,Z2045,Z2969⟩,⟨⟨Z340,Z4051,Z340,Z340⟩,(R u91 Z1262 91),(R u107 Z2254 107),Z3317⟩,⟨⟨Z568,Z4148,Z568,Z568⟩,(R u96 (R (R Z1653 u92 92) u95 95) 96),Z2458,Z3651⟩,⟨Z782,Z1874,(R (R Z2721 u55 55) u61 61),Z3858⟩⟩,⟨⟨⟨Z158,Z3972,Z158,Z158⟩,Z1076,(R Z2086 u43 43),Z3016⟩,⟨⟨Z377,Z4085,Z377,Z377⟩,(R u82 Z1331 82),(R Z2297 u61 61),Z3403⟩,⟨⟨Z622,(R Z4164 u56 56),Z622,Z622⟩,(R u98 Z1730 98),Z2538,Z3715⟩,⟨(R Z825 u78 78),Z1905,Z2788,Z3886⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3994,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1153 u55 55),(R u34 Z2137 34),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4104,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1471 u61 61),Z2336,Z3493⟩,⟨(R Z665 u78 78),Z1779,(R Z2616 u55 55),Z3764⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),(R u127 (R u119 Z2849 119) 127),Z3913⟩⟩,⟨⟨⟨Z300,Z4015,Z300,Z300⟩,(R u96 Z1216 96),(R (R (R u107 Z2219 107) u111 111) u123 123),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u91 Z541 91),Z4131,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1510,(R Z2377 u78 78),Z3589⟩,⟨Z749,(R u98 Z1828 98),(R Z2670 u56 56),Z3809⟩,⟨Z970,Z1997,Z2932,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z3957 u56 56) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1048,Z2053,Z2989⟩,⟨⟨Z344,Z4056,Z344,Z344⟩,(R u91 Z1274 91),(R u107 Z2258 107),Z3327⟩,⟨⟨Z590,Z4152,Z590,Z590⟩,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2472,Z3665⟩,⟨Z790,Z1882,(R u119 Z2727 119),Z3868⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3976,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z1089 18),(R u107 Z2094 107),(R u63 Z3029 63)⟩,⟨⟨Z399,Z4091,Z399,Z399⟩,(R (R (R u91 Z1388 91) u92 92) u95 95),Z2309,Z3452⟩,⟨Z628,(R u98 Z1736 98),(R u34 (R u18 Z2557 18) 34),Z3737⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1917 34),Z2795,Z3895⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4002,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u119 Z1159 119),(R u98 Z2151 98),Z3190⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1481,Z2342,Z3524⟩,⟨(R Z669 u78 78),(R u107 Z1790 107),Z2623,Z3774⟩,⟨Z917,Z1962,(R u119 Z2888 119),Z3917⟩⟩,⟨⟨⟨Z309,Z4021,Z309,Z309⟩,Z1224,Z2223,(R Z3229 u128 128)⟩,⟨⟨(R u107 Z545 107),Z4136,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u96 Z1528 96),(R Z2381 u78 78),Z3595⟩,⟨Z755,(R u98 Z1838 98),Z2682,Z3823⟩,⟨(R u18 Z981 18),Z2013,(R Z2938 u61 61),(R Z3936 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z3942 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1008 82),(R Z2032 u56 56),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z320,Z4027,Z320,Z320⟩,Z1231,Z2241,(R u63 Z3243 63)⟩,⟨⟨(R u107 Z551 107),Z4141,(R u107 Z551 107),(R u107 Z551 107)⟩,(R u96 Z1541 96),(R u63 Z2398 63),Z3632⟩,⟨(R (R Z774 u95 95) u111 111),Z1852,Z2695,Z3839⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3962,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1063,Z2058,Z2995⟩,⟨⟨Z351,(R Z4061 u56 56),Z351,Z351⟩,(R u18 Z1297 18),Z2266,Z3337⟩,⟨⟨(R Z614 u92 92),Z4157,(R Z614 u92 92),(R Z614 u92 92)⟩,(R u34 (R u1 Z1669 1) 34),(R (R Z2484 u111 111) u128 128),Z3686⟩,⟨(R u96 Z811 96),Z1893,Z2753,Z3879⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3981,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1109 82),Z2109,Z3092⟩,⟨⟨(R u1 Z417 1),(R Z4096 u56 56),(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z2325 u111 111) u125 125),Z3463⟩,⟨Z656,(R u98 (R Z1745 u66 66) 98),(R u98 (R u82 Z2586 82) 98),Z3756⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),(R u127 (R u119 Z2834 119) 127),Z3902⟩⟩,⟨⟨⟨Z261,Z4008,Z261,Z261⟩,Z1182,(R u98 Z2160 98),(R Z3200 u61 61)⟩,⟨⟨Z471,Z4113,Z471,Z471⟩,(R (R Z1497 u95 95) u125 125),Z2356,Z3543⟩,⟨Z724,(R u34 Z1802 34),(R u119 Z2633 119),Z3794⟩,⟨Z949,(R Z1982 u55 55),Z2897,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3949 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1023,Z2042,Z2965⟩,⟨⟨Z331,Z4031,Z331,Z331⟩,Z1254,(R u107 Z2250 107),(R u63 Z3267 63)⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4145 u56 56),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,(R u63 Z1573 63),Z2449,Z3639⟩,⟨Z778,Z1867,Z2706,Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3968,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1071,Z2064,Z3004⟩,⟨⟨Z366,Z4079,Z366,Z366⟩,(R u82 Z1319 82),Z2275,Z3363⟩,⟨⟨Z619,Z4161,Z619,Z619⟩,(R u98 (R u65 Z1695 65) 98),Z2499,Z3697⟩,⟨Z821,Z1901,(R Z2779 u56 56),Z3883⟩⟩,⟨⟨⟨Z218,Z3990,Z218,Z218⟩,(R u82 Z1120 82),(R u34 Z2122 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4100,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1455,Z2329,Z3488⟩,⟨Z660,(R Z1768 u43 43),Z2608,Z3761⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),(R u127 (R u119 Z2843 119) 127),Z3909⟩⟩,⟨⟨⟨Z277,Z4012,Z277,Z277⟩,(R u96 Z1210 96),(R u107 Z2205 107),Z3221⟩,⟨⟨Z512,Z4128,Z512,Z512⟩,Z1507,Z2363,Z3561⟩,⟨Z746,Z1824,Z2647,Z3803⟩,⟨(R u91 Z961 91),(R u119 Z1990 119),Z2916,Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3954 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1038,Z2046,Z2971⟩,⟨⟨Z341,Z4052,Z341,Z341⟩,(R u91 Z1265 91),(R u107 Z2255 107),Z3318⟩,⟨⟨Z573,Z4149,Z573,Z573⟩,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z2459,Z3652⟩,⟨Z784,Z1875,(R (R Z2722 u55 55) u61 61),Z3860⟩⟩,⟨⟨⟨Z159,Z3973,Z159,Z159⟩,(R u18 Z1077 18),(R Z2088 u43 43),Z3017⟩,⟨⟨Z378,Z4086,Z378,Z378⟩,(R u82 Z1332 82),(R Z2299 u61 61),Z3432⟩,⟨⟨Z624,Z4165,Z624,Z624⟩,(R u98 Z1731 98),Z2539,Z3729⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1906 34),Z2789,Z3890⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3998,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1154 u55 55),Z2140,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4105,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1473 u61 61),Z2338,Z3495⟩,⟨(R Z666 u78 78),(R u107 Z1780 107),(R Z2619 u55 55),Z3765⟩,⟨(R u82 Z912 82),Z1955,(R u127 (R u119 Z2850 119) 127),(R Z3914 u56 56)⟩⟩,⟨⟨⟨Z305,Z4016,Z305,Z305⟩,(R u96 Z1217 96),(R (R u107 Z2220 107) u123 123),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u107 Z542 107),Z4132,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1519,(R Z2378 u78 78),Z3591⟩,⟨Z750,(R u98 Z1829 98),(R Z2673 u56 56),Z3813⟩,⟨(R u18 Z971 18),(R u119 Z2003 119),(R Z2933 u61 61),Z3933⟩⟩⟩,⟨⟨⟨⟨Z113,(R Z3958 u78 78),Z113,Z113⟩,Z1052,Z2054,Z2990⟩,⟨⟨Z346,Z4057,Z346,Z346⟩,(R u91 Z1277 91),(R u107 Z2259 107),Z3328⟩,⟨⟨Z591,Z4153,Z591,Z591⟩,Z1659,Z2474,Z3668⟩,⟨Z792,Z1886,(R u119 Z2730 119),Z3873⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3977 u56 56),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1094 18),Z2096,Z3071⟩,⟨⟨Z402,Z4092,Z402,Z402⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2311,Z3456⟩,⟨Z630,(R u98 Z1737 98),(R u34 (R u18 Z2560 18) 34),Z3738⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1918 34),Z2799,(R Z3896 u78 78)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4004,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1161,(R u98 Z2152 98),Z3192⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1490,Z2344,Z3538⟩,⟨Z692,(R u107 Z1792 107),(R u119 Z2626 119),Z3784⟩,⟨Z924,Z1969,(R u119 Z2889 119),(R Z3918 u78 78)⟩⟩,⟨⟨⟨Z310,Z4022,Z310,Z310⟩,(R u96 Z1225 96),Z2235,(R u63 Z3233 63)⟩,⟨⟨(R u91 Z546 91),(R Z4137 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,(R u96 Z1530 96),(R u63 Z2385 63),Z3596⟩,⟨Z761,(R u98 Z1839 98),Z2690,Z3830⟩,⟨(R u18 Z985 18),Z2015,Z2946,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3943 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),Z2039,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z328,Z4028,Z328,Z328⟩,Z1235,Z2242,(R u63 Z3246 63)⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4142,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,(R Z1551 u78 78),(R u63 Z2402 63),Z3633⟩,⟨(R (R Z775 u95 95) u111 111),Z1854,Z2696,Z3840⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3963,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1064,Z2059,Z2997⟩,⟨⟨Z352,Z4062,Z352,Z352⟩,(R u18 Z1299 18),Z2267,Z3339⟩,⟨⟨(R Z615 u92 92),(R Z4158 u56 56),(R Z615 u92 92),(R Z615 u92 92)⟩,(R u98 (R u65 Z1689 65) 98),(R (R Z2485 u111 111) u128 128),Z3688⟩,⟨Z812,Z1898,Z2761,Z3880⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3982,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1113 82),Z2115,Z3094⟩,⟨⟨(R u1 Z421 1),Z4097,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1410,(R (R Z2326 u111 111) u125 125),Z3464⟩,⟨Z657,Z1746,(R u98 (R u82 Z2587 82) 98),Z3758⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),(R u127 (R u119 Z2837 119) 127),Z3905⟩⟩,⟨⟨⟨Z262,(R Z4009 u56 56),Z262,Z262⟩,Z1185,(R u98 Z2163 98),(R Z3201 u61 61)⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,(R (R Z1499 u95 95) u125 125),Z2357,Z3547⟩,⟨Z726,(R u34 Z1810 34),Z2636,Z3799⟩,⟨(R u91 Z951 91),(R Z1983 u55 55),Z2898,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3951 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1025,Z2043,Z2966⟩,⟨⟨Z332,Z4032,Z332,Z332⟩,(R Z1256 u27 27),(R u107 Z2252 107),(R u63 Z3270 63)⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4146 u56 56),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,(R (R Z1574 u27 27) u32 32),Z2456,Z3641⟩,⟨Z779,Z1868,Z2710,Z3849⟩⟩,⟨⟨⟨Z139,Z3969,Z139,Z139⟩,Z1072,Z2070,Z3013⟩,⟨⟨Z372,Z4080,Z372,Z372⟩,(R u82 Z1322 82),Z2276,Z3375⟩,⟨⟨Z620,(R Z4162 u56 56),Z620,Z620⟩,(R u34 Z1720 34),Z2513,Z3701⟩,⟨(R u96 Z822 96),Z1903,Z2781,Z3884⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3992,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1129,(R u34 Z2125 34),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨Z429,Z4101,Z429,Z429⟩,(R Z1469 u61 61),Z2332,Z3489⟩,⟨Z663,(R Z1770 u43 43),Z2610,Z3762⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),(R u127 (R u119 Z2846 119) 127),Z3911⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u78 78),Z4013,(R (R Z298 u66 66) u78 78),(R (R Z298 u66 66) u78 78)⟩,(R u96 Z1213 96),(R u107 Z2211 107),Z3222⟩,⟨⟨Z513,(R Z4129 u56 56),Z513,Z513⟩,Z1508,Z2367,Z3564⟩,⟨Z747,(R u98 Z1826 98),Z2655,Z3805⟩,⟨(R u91 Z963 91),(R u119 Z1994 119),Z2920,Z3930⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3955 u78 78),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1039,Z2051,Z2972⟩,⟨⟨Z342,Z4053,Z342,Z342⟩,Z1268,(R u107 Z2256 107),Z3321⟩,⟨⟨Z587,Z4150,Z587,Z587⟩,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z2460,Z3661⟩,⟨Z786,Z1877,(R (R Z2724 u55 55) u61 61),Z3861⟩⟩,⟨⟨⟨Z172,Z3974,Z172,Z172⟩,(R u18 Z1083 18),(R u107 Z2091 107),(R u63 Z3019 63)⟩,⟨⟨Z387,Z4088,Z387,Z387⟩,(R Z1337 u92 92),(R Z2300 u61 61),Z3434⟩,⟨⟨Z625,Z4166,Z625,Z625⟩,(R u98 Z1732 98),Z2541,Z3733⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1911 34),Z2793,Z3891⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3999,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1155 u55 55),(R u98 Z2145 98),Z3177⟩,⟨⟨(R u65 Z446 65),Z4106,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1478,Z2339,Z3496⟩,⟨(R Z667 u78 78),(R u107 Z1781 107),(R Z2620 u55 55),Z3769⟩,⟨(R u82 Z914 82),Z1958,(R u127 (R u119 Z2852 119) 127),Z3915⟩⟩,⟨⟨⟨Z307,Z4018,Z307,Z307⟩,(R u96 Z1222 96),(R (R (R u107 Z2221 107) u111 111) u123 123),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z543,Z4134,Z543,Z543⟩,Z1520,(R Z2379 u78 78),Z3593⟩,⟨Z751,(R u98 Z1836 98),Z2678,Z3816⟩,⟨(R u18 Z972 18),(R Z2006 u111 111),(R Z2934 u61 61),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z3959 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1057,Z2055,Z2991⟩,⟨⟨Z347,Z4058,Z347,Z347⟩,Z1286,Z2261,Z3331⟩,⟨⟨Z596,(R Z4154 u56 56),Z596,Z596⟩,(R u34 (R u1 Z1663 1) 34),Z2476,Z3680⟩,⟨Z795,Z1887,(R u119 Z2738 119),Z3874⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3978,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1095 18),(R u107 Z2102 107),Z3085⟩,⟨⟨(R u1 Z408 1),Z4093,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2320,Z3458⟩,⟨Z631,(R u98 Z1739 98),(R u34 (R u18 Z2561 18) 34),Z3739⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1922 34),Z2802,Z3897⟩⟩,⟨⟨⟨Z244,Z4005,Z244,Z244⟩,(R u119 Z1162 119),(R u98 Z2154 98),Z3194⟩,⟨⟨(R u65 Z452 65),(R Z4110 u56 56),(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1494 u95 95),Z2345,Z3539⟩,⟨Z693,Z1795,(R u119 Z2627 119),Z3786⟩,⟨Z936,Z1973,(R u119 Z2891 119),Z3919⟩⟩,⟨⟨⟨Z314,Z4024,Z314,Z314⟩,(R u96 Z1226 96),Z2236,(R u63 Z3235 63)⟩,⟨⟨(R u107 Z547 107),Z4138,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1533,(R u63 Z2390 63),Z3606⟩,⟨(R Z771 u95 95),(R u98 Z1840 98),Z2691,Z3833⟩,⟨(R u82 Z997 82),Z2016,Z2947,Z3938⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
