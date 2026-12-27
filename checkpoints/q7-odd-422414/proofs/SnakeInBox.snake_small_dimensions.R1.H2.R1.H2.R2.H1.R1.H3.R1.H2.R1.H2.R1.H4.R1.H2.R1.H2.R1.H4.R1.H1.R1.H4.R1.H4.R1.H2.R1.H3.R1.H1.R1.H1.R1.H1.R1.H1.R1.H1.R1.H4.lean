import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3252619) (lf 155655) (lf 155655)) (lf 127005338427527) (lf 1053962173263995018) (lf 68726792478765)) (node (node (lf 43433863536651) (lf 126454441230366) (lf 43433863536651) (lf 43433863536651)) (lf 11142112670088899674150) (lf 8855446076609906966728) (lf 2039929)) (node (node (lf 1302681) (lf 133057014022256) (lf 1302681) (lf 1302681)) (lf 12416622741) (lf 52233044189267) (lf 3514795)) (node (lf 85837127663781805736280076) (lf 139100905906333) (lf 1859683) (lf 3359055))) (node (node (node (lf 13356032135) (lf 3441023) (lf 13356032135) (lf 13356032135)) (lf 11879653513) (lf 15906611405) (lf 1135037413930401964)) (node (node (lf 113811198697611) (lf 133053121708086) (lf 113811198697611) (lf 113811198697611)) (lf 62125695688721) (lf 1089990970819895442) (lf 2072819)) (node (lf 14563877013) (lf 101167352135846) (lf 68725987057755) (lf 3490079)) (node (lf 10805829787) (lf 14228750536) (lf 128108608413863) (lf 3342685))) (node (node (node (lf 9597722763) (lf 136349106503696) (lf 9597722763) (lf 9597722763)) (lf 96218878664843) (lf 114363102478478) (lf 132506722107568)) (node (node (lf 114910844559501) (lf 1966192) (lf 114910844559501) (lf 114910844559501)) (lf 32439284441139) (lf 14832803989) (lf 14020102025498824900668)) (node (lf 32437673615379) (lf 1116994424628740264) (lf 139103322218709) (lf 3457327)) (node (lf 123705863954589) (lf 7047028807) (lf 136905372803303) (lf 3506535))) (node (node (node (lf 112710479093899) (lf 1277980) (lf 112710479093899) (lf 112710479093899)) (lf 90673421238059478307651596) (lf 123709085573325) (lf 68727329415253)) (node (node (lf 14161240211) (lf 133055537627226) (lf 14161240211) (lf 14161240211)) (lf 837769598330101906) (lf 14564368537) (lf 8658067569)) (node (lf 120407060603019) (lf 12550758555) (lf 6375989279) (lf 3440955)) (node (lf 12081004712) (lf 50033081294923) (lf 1630362445917470794) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3449251) (lf 1204363) (lf 1204363)) (lf 1035927981128999046) (lf 6241755211) (lf 139104396091627)) (node (node (lf 43433863667727) (lf 136350046027806) (lf 43433863667727) (lf 43433863667727)) (lf 97318524510375) (lf 1728595) (lf 13872528070710125068344)) (node (lf 12282224787) (lf 16443154581) (lf 12765570287955625001034) (lf 3375377)) (node (lf 8117288054694580748428) (lf 1135011022429847708) (lf 133606435250403) (lf 3490127))) (node (node (node (lf 84122371432583) (lf 83572547584016) (lf 84122371432583) (lf 84122371432583)) (lf 15637749897) (lf 1695823) (lf 62129454063665)) (node (node (lf 113811198828687) (lf 119859250413626) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849709) (lf 7852433491) (lf 1990891)) (node (lf 119307817394325) (lf 31339772715033) (lf 68725987057741) (lf 3227941)) (node (lf 18144022470681) (lf 1468216364308684806) (lf 127558852591782) (lf 3440993))) (node (node (node (lf 10403045515) (lf 102264782405656) (lf 10403045515) (lf 10403045515)) (lf 129205167055019) (lf 53331750412365) (lf 63228563054643)) (node (node (lf 7674638247921714299016) (lf 119860592590926) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 63225878470707) (lf 1777875) (lf 16980549853)) (node (lf 50031738740763) (lf 1531963) (lf 139103322218653) (lf 3162419)) (node (lf 123705863938201) (lf 14027399367) (lf 136904835915945) (lf 3309929))) (node (node (node (lf 774704907479523466) (lf 126454307012636) (lf 774704907479523466) (lf 774704907479523466)) (lf 12685025453) (lf 132505178595529) (lf 13724936101522781667380)) (node (node (lf 99516339626131) (lf 128657893703776) (lf 99516339626131) (lf 99516339626131)) (lf 3825639475) (lf 16711885001) (lf 8657969249)) (node (lf 120407194820747) (lf 68723570860085) (lf 106390194929471084095537232) (lf 3309885)) (node (lf 56628540153895) (lf 50033081278475) (lf 15906726115) (lf 3457393)))) (node (node (node (node (lf 4764852231) (lf 3375485) (lf 4764852231) (lf 4764852231)) (lf 7046766631) (lf 7315628109) (lf 139104127639725)) (node (node (lf 113809185431691) (lf 136351119769646) (lf 113809185431691) (lf 113809185431691)) (lf 792729753094504590) (lf 1522266157712302098) (lf 136905641238713)) (node (lf 1302663) (lf 1396149973103861810) (lf 121510733439179) (lf 3162395)) (node (lf 8117414157133615890572) (lf 4228341791) (lf 1892455) (lf 3293523))) (node (node (node (lf 756688309946753158) (lf 102264245534736) (lf 756688309946753158) (lf 756688309946753158)) (lf 58827831877675) (lf 12322848423588720623630) (lf 13577380161131920359472)) (node (node (lf 44531361898509) (lf 131953878499386) (lf 44531361898509) (lf 44531361898509)) (lf 132503030833297) (lf 14564368595) (lf 1925307)) (node (lf 7969822190145161560200) (lf 101717107974297) (lf 105181121517887267174711324) (lf 3211559)) (node (lf 53328528793625) (lf 15503794375) (lf 62129454243913) (lf 3539297))) (node (node (node (lf 13624369291) (lf 123155503644696) (lf 13624369291) (lf 13624369291)) (lf 1053937981860438154) (lf 44535523123217) (lf 1666395090623021106)) (node (node (lf 3422773267) (lf 131955220676686) (lf 3422773267) (lf 3422773267)) (lf 11289920815357093109778) (lf 1777753) (lf 139104664527069)) (node (lf 85232590831888008332066826) (lf 11584834534455804051498) (lf 9298167940976811344028) (lf 3408183)) (node (lf 1008894837821505688) (lf 14564335817) (lf 136904835670185) (lf 3441003))) (node (node (node (lf 1171471) (lf 136349911810076) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 132505178595473) (lf 136905641320629)) (node (node (lf 954848893111279762) (lf 138553498501216) (lf 954848893111279762) (lf 954848893111279762)) (lf 7852204085) (lf 123709622493337) (lf 3260675)) (node (lf 8043618172539944263826) (lf 68723570745373) (lf 123709890961617) (lf 3195205)) (node (lf 56628540137479) (lf 113813212455051) (lf 15772442795) (lf 3391859)))) (node (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (lf 11879653543) (lf 15906480331) (lf 132507057627309)) (node (node (lf 113810124972175) (lf 123157516910646) (lf 113810124972175) (lf 113810124972175)) (lf 96218677297294) (lf 14295916691) (lf 136905573990584)) (node (lf 1253401) (lf 101717107957927) (lf 990912328639266970) (lf 3359007)) (node (lf 10551960982613844549658) (lf 178126521466952) (lf 1612345848116297766) (lf 3473755))) (node (node (node (lf 1812062219) (lf 123154966773776) (lf 1812062219) (lf 1812062219)) (lf 58827831861259) (lf 114912858267791) (lf 132506789224625)) (node (node (lf 97316511015053) (lf 1785946) (lf 97316511015053) (lf 97316511015053)) (lf 1080961229026328720) (lf 14832836821) (lf 68727329366109)) (node (lf 32437539397651) (lf 136901614297241) (lf 123709890977949) (lf 3457325)) (node (lf 53328528777233) (lf 15503777927) (lf 66528037642281) (lf 3359079))) (node (node (node (lf 86321394720907) (lf 138548666662936) (lf 86321394720907) (lf 86321394720907)) (lf 7315234859) (lf 62128917192781) (lf 1099011914909499570)) (node (node (lf 12013707411) (lf 123159932829786) (lf 12013707411) (lf 12013707411)) (lf 102816485367955) (lf 53332287234073) (lf 1056831)) (node (lf 120407194837147) (lf 12685107379) (lf 6510338127) (lf 3522871)) (node (lf 160532187676712) (lf 14564270217) (lf 1925227) (lf 3178861))) (node (node (node (lf 43432789811215) (lf 1294366) (lf 43432789811215) (lf 43432789811215)) (lf 26941189349415) (lf 132506252353737) (lf 136905641074869)) (node (node (lf 12282175635) (lf 138553901154406) (lf 12282175635) (lf 12282175635)) (lf 12685058227) (lf 136904298930329) (lf 3350935)) (node (lf 1286173) (lf 103916399599773) (lf 123709823844512) (lf 3162439)) (node (lf 100616656707719) (lf 129206509461643) (lf 68727060930667) (lf 3228021))))) (node (node (node (node (node (lf 141838208024582) (lf 3375481) (lf 141838208024582) (lf 141838208024582)) (lf 127005875298439) (lf 1053962173398212746) (lf 68727060930637)) (node (node (lf 25840603750407) (lf 128653464518686) (lf 25840603750407) (lf 25840603750407)) (lf 11142112670088899674126) (lf 8265082710607389065360) (lf 66528306077753)) (node (node (lf 12282175623) (lf 136355548954736) (lf 12282175623) (lf 12282175623)) (lf 16443187381) (lf 51133398278171) (lf 3547567)) (node (lf 121508719730843) (lf 851282596235411612) (lf 63229100089443) (lf 3408207))) (node (node (node (lf 13745036271623) (lf 3473791) (lf 13745036271623) (lf 13745036271623)) (lf 15637815465) (lf 14832738445) (lf 1135039063399170220)) (node (node (lf 96217938911367) (lf 138550679928886) (lf 96217938911367) (lf 96217938911367)) (lf 62125695639569) (lf 1744981) (lf 2072811)) (node (lf 12416458905) (lf 1515577) (lf 53332555816989) (lf 3522847)) (node (lf 10805829775) (lf 1630279) (lf 127558852821190) (lf 3318163))) (node (node (node (lf 10403029131) (lf 138548129792016) (lf 10403029131) (lf 10403029131)) (lf 129204361732267) (lf 114363102445710) (lf 1085497268139327664)) (node (node (lf 114910844690577) (lf 1982578) (lf 114910844690577) (lf 114910844690577)) (lf 63225610018867) (lf 16443416725) (lf 14020102025498824769596)) (node (lf 50029859659795) (lf 1116994424628740248) (lf 123709890928797) (lf 3506479)) (node (lf 123705863954585) (lf 5973352521) (lf 132506789404873) (lf 3539303))) (node (node (node (lf 112711552835723) (lf 113260167282716) (lf 112711552835723) (lf 112711552835723)) (lf 11879686315) (lf 132505178595533) (lf 68727329415221)) (node (node (lf 15944596496403) (lf 136354072559706) (lf 15944596496403) (lf 15944596496403)) (lf 1089971177462849682) (lf 15101272265) (lf 8658067553)) (node (lf 102815008776339) (lf 846779546229620890) (lf 1843297) (lf 3473723)) (node (lf 1368103) (lf 58829174317131) (lf 1630362445917470762) (lf 3375473)))) (node (node (node (node (lf 9799024774) (lf 3539321) (lf 9799024774) (lf 9799024774)) (lf 1035927981531652230) (lf 7315497035) (lf 132507057873101)) (node (node (lf 81605370723237347941498886) (lf 138549069316126) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 97318524510351) (lf 63228026200147) (lf 13872496542763149099064)) (node (lf 1302675) (lf 9002857885867424759956) (lf 12765570287955625000986) (lf 3490065)) (node (lf 8117414157133615939732) (lf 1135011022027194524) (lf 15705358563) (lf 3539279))) (node (node (node (lf 92919001391241) (lf 85771570872336) (lf 92919001391241) (lf 92919001391241)) (lf 1400875) (lf 44535523139599) (lf 13577380161132188991568)) (node (node (lf 6420178585566483398790) (lf 123157785346106) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 97318524493969) (lf 6241853525) (lf 1990875)) (node (lf 101715094446217) (lf 66524279136297) (lf 68725987057693) (lf 3260709)) (node (lf 18144022470673) (lf 1468229558448218118) (lf 127008761233574) (lf 3473761))) (node (node (node (lf 11476787339) (lf 1245208) (lf 11476787339) (lf 11476787339)) (lf 129204361715851) (lf 62127843434573) (lf 1666395641519816786)) (node (node (lf 7674638256168252850316) (lf 123159127523406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225610002451) (lf 1777863) (lf 16980484317)) (node (lf 50031738707987) (lf 33539064487963) (lf 139103053717661) (lf 3277107)) (node (lf 123705863938193) (lf 14564270279) (lf 136905372803273) (lf 3342697))) (node (node (node (lf 918828891648401546) (lf 128653330300956) (lf 918828891648401546) (lf 918828891648401546)) (lf 11879686285) (lf 114912858284177) (lf 13724936103172250435636)) (node (node (lf 99516339658901) (lf 131956428636256) (lf 99516339658901) (lf 99516339658901)) (lf 4094074931) (lf 14564270233) (lf 3162371)) (node (lf 120409073901723) (lf 33539064438813) (lf 106390194929471084095537184) (lf 3350935)) (node (lf 30239724199943) (lf 12175328513094859710474) (lf 15906726059) (lf 3482023)))) (node (node (node (node (lf 4765048839) (lf 3391869) (lf 4765048839) (lf 4765048839)) (lf 3825606697) (lf 7315496973) (lf 130307900154029)) (node (node (lf 96216999387271) (lf 102266795671606) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688294) (lf 1522279351851835410) (lf 136904835801273)) (node (lf 1499295) (lf 1396146674501828646) (lf 14832853203) (lf 3244315)) (node (lf 1302559) (lf 4228309039) (lf 57731273482279) (lf 3359067))) (node (node (node (lf 900812294115631238) (lf 1179664) (lf 900812294115631238) (lf 900812294115631238)) (lf 32438747488267) (lf 12322848423588720590862) (lf 132507057856721)) (node (node (lf 44533509398543) (lf 136351925076026) (lf 44533509398543) (lf 44533509398543)) (lf 132503030800529) (lf 14832804051) (lf 1794235)) (node (lf 1269787) (lf 136901614297269) (lf 123709890978005) (lf 3162411)) (node (lf 53328528793617) (lf 15503843527) (lf 62129454243881) (lf 3162467))) (node (node (node (lf 13624500363) (lf 128653061865496) (lf 13624500363) (lf 13624500363)) (lf 1053944578930204810) (lf 62128917192783) (lf 16443662547)) (node (node (lf 5570256915) (lf 133054732320846) (lf 5570256915) (lf 5570256915)) (lf 102816619602099) (lf 66526963769429) (lf 139104664395965)) (node (lf 87421711769747) (lf 11584834534455804051482) (lf 9298167940976811278492) (lf 3424567)) (node (lf 1008894837821505680) (lf 15638077641) (lf 1080992019110232232) (lf 3457387))) (node (node (node (lf 25839664226311) (lf 138548935098396) (lf 25839664226311) (lf 25839664226311)) (lf 15906218125) (lf 132506252353741) (lf 139104664576213)) (node (node (lf 954862087250813074) (lf 128658296356966) (lf 954862087250813074) (lf 954862087250813074)) (lf 7852236853) (lf 136903762026649) (lf 3285391)) (node (lf 8043618172539944263818) (lf 11658900734476825231388) (lf 123709890896033) (lf 3227973)) (node (lf 10847144912192706764806) (lf 120410282221707) (lf 15772246187) (lf 3424627)))) (node (node (node (node (lf 13355835527) (lf 3359103) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 14832771277) (lf 1135039063399416012)) (node (node (lf 113811198713999) (lf 126456051843126) (lf 113811198713999) (lf 113811198713999)) (lf 1450033) (lf 16309248211) (lf 1121530463204868280)) (node (lf 10330428900450345582600) (lf 12416639155) (lf 1810525) (lf 3408159)) (node (lf 86441664369572614550798350) (lf 1679561) (lf 1612345848116068390) (lf 3490139))) (node (node (node (lf 5033287691) (lf 126453501706256) (lf 5033287691) (lf 5033287691)) (lf 10994520702001000833034) (lf 113813078204559) (lf 132506990739664)) (node (node (lf 97317584773263) (lf 1835104) (lf 97317584773263) (lf 97317584773263)) (lf 1080961229026295952) (lf 16443449557) (lf 68727329235005)) (node (lf 50029725442067) (lf 136901614280857) (lf 121510733455517) (lf 3359023)) (node (lf 53328528744465) (lf 1035941177416278150) (lf 13282160193960348811304) (lf 3408231))) (node (node (node (lf 95117487743115) (lf 86871887822876) (lf 95117487743115) (lf 95117487743115)) (lf 4094042157) (lf 62127843418129) (lf 2007157)) (node (node (lf 1269907) (lf 126458467762266) (lf 1269907) (lf 1269907)) (lf 133602810945683) (lf 66526963769369) (lf 778303)) (node (lf 102814874558611) (lf 12685107371) (lf 6510338079) (lf 3211577)) (node (lf 1417385) (lf 15638012041) (lf 59930565173323) (lf 3244397))) (node (node (node (lf 43433863553039) (lf 113260301500446) (lf 43433863553039) (lf 43433863553039)) (lf 26941189349391) (lf 123709085524113) (lf 1135043461982863572)) (node (node (lf 1253523) (lf 131957099724906) (lf 1253523) (lf 1253523)) (lf 12148170901) (lf 136903761928345) (lf 3416479)) (node (lf 33537051025429) (lf 139100906021037) (lf 123709823778976) (lf 3211591)) (node (lf 127005875314855) (lf 129207314768011) (lf 62129722712141) (lf 3277173))))) (node (node (node (node (node (lf 1138823) (lf 3408249) (lf 1138823) (lf 1138823)) (lf 819750800968704134) (lf 1679437) (lf 13429734148749316948012)) (node (node (lf 43432789794823) (lf 131951999451166) (lf 43432789794823) (lf 43432789794823)) (lf 11142112670088899641358) (lf 8855378520966094717072) (lf 13872528070710125199448)) (node (node (lf 1253511) (lf 138554572243056) (lf 1253511) (lf 1253511)) (lf 12685058197) (lf 51133398212635) (lf 3383707)) (node (lf 121508719730837) (lf 1135011022429913260) (lf 194620672491619) (lf 3440975))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (lf 12416524425) (lf 15906480269) (lf 1974385)) (node (node (lf 113810124955783) (lf 1523770) (lf 113810124955783) (lf 113810124955783)) (lf 11215841098488869093392) (lf 5973385299) (lf 2072795)) (node (lf 12416393353) (lf 31339772813337) (lf 68725718605853) (lf 3178789)) (node (lf 87971601793166) (lf 56630151028807) (lf 127558852821158) (lf 3375457))) (node (node (node (lf 11476770955) (lf 85772107743256) (lf 11476770955) (lf 11476770955)) (lf 102815948431499) (lf 113813011087502) (lf 1990771)) (node (node (lf 6493974569610265067656) (lf 2031736) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 63225475784723) (lf 9003002018649834406036) (lf 14020102025498287898684)) (node (lf 32437673615371) (lf 1116994424628641944) (lf 139103322218701) (lf 3522863)) (node (lf 123705863954577) (lf 7047094345) (lf 132506789404841) (lf 3178857))) (node (node (node (lf 95118293082253) (lf 119857237147676) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 114912858316945) (lf 68727597867061)) (node (node (lf 86321931657363) (lf 138553095848026) (lf 86321931657363) (lf 86321931657363)) (lf 1089973376486105234) (lf 16711950553) (lf 8658034801)) (node (lf 120407194820755) (lf 1548349) (lf 70925010313297) (lf 3506491)) (node (lf 30239724216359) (lf 58829979623499) (lf 1630362445917274154) (lf 3408241)))) (node (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 6241787981) (lf 132507057873069)) (node (node (lf 87420906365067) (lf 100067235512366) (lf 87420906365067) (lf 87420906365067)) (lf 97318524477583) (lf 63227623530515) (lf 13872528070709319761976)) (node (lf 1499283) (lf 1499191) (lf 12765570287955624935450) (lf 3522833)) (node (lf 8117414157133615939724) (lf 4228341815) (lf 16242229475) (lf 3162451))) (node (node (node (lf 110511187435657) (lf 86871082516496) (lf 110511187435657) (lf 110511187435657)) (lf 32438747504683) (lf 12322848423588720623686) (lf 13577380161132188991536)) (node (node (lf 7600770206283894702214) (lf 126456320278586) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132503030849705) (lf 7852466261) (lf 1990843)) (node (lf 119307280490633) (lf 66524279136281) (lf 68725718556701) (lf 3309861)) (node (lf 53328528793629) (lf 13893181639) (lf 1908841) (lf 3490145))) (node (node (node (lf 13624270987) (lf 113259898847256) (lf 13624270987) (lf 13624270987)) (lf 129205167022219) (lf 53331750412361) (lf 1666395641519816754)) (node (node (lf 7674638256168252850312) (lf 126457662455886) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225878437907) (lf 1728711) (lf 16980484285)) (node (lf 50031738707979) (lf 33539064422427) (lf 139103053652125) (lf 3309875)) (node (lf 123705863905425) (lf 15638012103) (lf 136905372803241) (lf 3359083))) (node (node (node (lf 918828892453707914) (lf 131951865233436) (lf 918828892453707914) (lf 918828892453707914)) (lf 15906250925) (lf 132506252353743) (lf 139104933028083)) (node (node (lf 117108525703317) (lf 133055940280416) (lf 117108525703317) (lf 117108525703317)) (lf 7852171315) (lf 16711884953) (lf 3187075)) (node (lf 120409073868947) (lf 68723570860077) (lf 106390194929471084095471648) (lf 3547567)) (node (lf 56628540203047) (lf 120410416455883) (lf 130307900137643) (lf 3506545)))) (node (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (lf 7046832169) (lf 14027432139) (lf 139104396091597)) (node (node (lf 113809185431687) (lf 1490998) (lf 113809185431687) (lf 113809185431687)) (lf 96768768688270) (lf 14698586323) (lf 136905574121688)) (node (lf 1499271) (lf 1396149973103861798) (lf 14698569931) (lf 3391773)) (node (lf 18144022454287) (lf 4228309023) (lf 56631493189671) (lf 3391835))) (node (node (node (lf 900812294652502150) (lf 113259361976336) (lf 900812294652502150) (lf 900812294652502150)) (lf 58827831894059) (lf 12322848423038629232654) (lf 132507057856689)) (node (node (lf 82209907429036952849072140) (lf 138550948364346) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 797232803100295312) (lf 16443416787) (lf 1135040162709586106)) (node (lf 32437673631771) (lf 101717107875993) (lf 123709890977997) (lf 3244331)) (node (lf 18143888220177) (lf 13893165191) (lf 66527500755017) (lf 3309923))) (node (node (node (lf 7453250302387237781643) (lf 131951596797976) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288703019) (lf 53331750412305) (lf 134706483716307)) (node (node (lf 1220755) (lf 136353267253326) (lf 1220755) (lf 1220755)) (lf 100617462112403) (lf 53332287332377) (lf 1139544861982818492)) (node (lf 87421711769739) (lf 11584834534455803985946) (lf 9298154428528259072156) (lf 3473719)) (node (lf 1008894837821472912) (lf 14027399305) (lf 1117020816129196200) (lf 3506539))) (node (node (node (lf 43431850270727) (lf 100066161770526) (lf 43431850270727) (lf 43431850270727)) (lf 8707709976289488486540) (lf 123709085556881) (lf 139104933028053)) (node (node (lf 954862087519248530) (lf 131956831289446) (lf 954862087519248530) (lf 954862087519248530)) (lf 7852171285) (lf 136904298930377) (lf 3293443)) (node (lf 8043618171440365453450) (lf 103916399665309) (lf 123709622460577) (lf 3293509)) (node (lf 100617059377319) (lf 129207314800843) (lf 1062978719843958954) (lf 3539315)))) (node (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (lf 15637749927) (lf 15906513101) (lf 1135039063399415980)) (node (node (lf 96217938911371) (lf 128655075131446) (lf 96217938911371) (lf 96217938911371)) (lf 62125695688749) (lf 14698569875) (lf 136904768684216)) (node (lf 10268876937) (lf 12416639143) (lf 53332555817045) (lf 3440927)) (node (lf 10551960982613844549646) (lf 1745097) (lf 1612345298024710182) (lf 3539291))) (node (node (node (lf 2885902347) (lf 128652524994576) (lf 2885902347) (lf 2885902347)) (lf 10994736874783114616842) (lf 114363102478534) (lf 132506990739632)) (node (node (lf 114909770817679) (lf 1884262) (lf 114909770817679) (lf 114909770817679)) (lf 1080961228892078224) (lf 14564368533) (lf 68726792364093)) (node (lf 32437539397643) (lf 136901614182553) (lf 121510733389981) (lf 3408175)) (node (lf 88521357631641) (lf 5436416071) (lf 13282196222757367775272) (lf 3424615))) (node (node (node (lf 112709673787531) (lf 100066027552796) (lf 112709673787531) (lf 112709673787531)) (lf 7315267629) (lf 62128917192777) (lf 68727597867123)) (node (node (lf 1466515) (lf 128657491050586) (lf 1466515) (lf 1466515)) (lf 102816619585683) (lf 15101272277) (lf 210015311609918)) (node (lf 120407060603027) (lf 12550824107) (lf 6376087631) (lf 3359035)) (node (lf 1482921) (lf 8560262142083443769480) (lf 59930565173291) (lf 3260781))) (node (node (node (lf 25840603750411) (lf 119857371365406) (lf 25840603750411) (lf 25840603750411)) (lf 26941189316623) (lf 132505178546321) (lf 1117027414004367540)) (node (node (lf 10671562887) (lf 136355146301546) (lf 10671562887) (lf 10671562887)) (lf 16443154611) (lf 9150593986187708924056) (lf 3449251)) (node (lf 51131384569883) (lf 139100906021021) (lf 123709555343520) (lf 3342663)) (node (lf 100617059360903) (lf 1053962173398221003) (lf 62129722712109) (lf 3309941))))) (node (node (node (node (node (lf 1204359) (lf 3424633) (lf 1204359) (lf 1204359)) (lf 1035923583082487942) (lf 5436448843) (lf 13429788193594314162220)) (node (node (lf 43433863536647) (lf 133051511095326) (lf 43433863536647) (lf 43433863536647)) (lf 11142112669538808283150) (lf 8855446076609772716176) (lf 13872528070710125199416)) (node (node (lf 1499289) (lf 138555109113976) (lf 1499289) (lf 1499289)) (lf 16443220149) (lf 50033349713947) (lf 3244303)) (node (lf 6936696433977169445004) (lf 1135011022429913244) (lf 194621209362531) (lf 3457359))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (lf 15637881001) (lf 8707854109071898132620) (lf 62129722695729)) (node (node (lf 113811198697607) (lf 113262180548666) (lf 113811198697607) (lf 113811198697607)) (lf 97318524526737) (lf 6241820755) (lf 2072763)) (node (lf 14563877001) (lf 66524279136309) (lf 68725987057749) (lf 3195173)) (node (lf 1318945) (lf 56630151012359) (lf 1044962122311188646) (lf 3408225))) (node (node (node (lf 13624254603) (lf 86871619387416) (lf 13624254603) (lf 13624254603)) (lf 102816082649227) (lf 1712209) (lf 64329148424243)) (node (node (lf 7674566190327676371080) (lf 2064508) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32439284424723) (lf 14564352199) (lf 16980549869)) (node (lf 50029859659787) (lf 1116994424494424216) (lf 123709890863261) (lf 3244337)) (node (lf 88521223381137) (lf 7047159881) (lf 136904835915977) (lf 3211625))) (node (node (node (lf 112710479126669) (lf 123155772080156) (lf 112710479126669) (lf 112710479126669)) (lf 15906218155) (lf 123709085573321) (lf 13724918087124272185396)) (node (node (lf 99516071190675) (lf 126458870415456) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 15101272217) (lf 8658034785)) (node (lf 102815008776331) (lf 33539064504349) (lf 53332287299617) (lf 3522875)) (node (lf 56628003282983) (lf 58829979639883) (lf 1630361895557480490) (lf 3441009)))) (node (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (lf 3825541159) (lf 7315529805) (lf 139104127639757)) (node (node (lf 96216999387275) (lf 1425454) (lf 96216999387275) (lf 96216999387275)) (lf 96218744414351) (lf 63228026183699) (lf 136905641238745)) (node (lf 12282224775) (lf 11437260579666835947558) (lf 12765570287405265141786) (lf 3490073)) (node (lf 8117414155484147122316) (lf 4228341807) (lf 16242262243) (lf 3277139))) (node (node (node (lf 110512261177481) (lf 100065222246416) (lf 110512261177481) (lf 110512261177481)) (lf 58827026571307) (lf 12322785372643846045710) (lf 13577380161132188794928)) (node (node (lf 1187857) (lf 128655343566906) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 7852499029) (lf 1925339)) (node (lf 119309428072601) (lf 11511308765289616048152) (lf 105180088500219139439820828) (lf 3326245)) (node (lf 18144022437905) (lf 127007486189767) (lf 66528037642343) (lf 3514795))) (node (node (node (lf 11476885643) (lf 119856968712216) (lf 11476885643) (lf 11476885643)) (lf 1053944579064430763) (lf 62127843434569) (lf 1666395641519685682)) (node (node (lf 7674638256168252833928) (lf 128656685744206) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11289920813158069854226) (lf 14497235142) (lf 16980353213)) (node (lf 85231410240267290920763402) (lf 32439015923739) (lf 9298167940976811344076) (lf 3359031)) (node (lf 725166411895472272) (lf 13490512009) (lf 132506789159081) (lf 3391851))) (node (node (node (lf 918828892453732493) (lf 133051376877596) (lf 918828892453732493) (lf 918828892453732493)) (lf 12684992653) (lf 123709085573265) (lf 136905641320661)) (node (node (lf 810733705035423890) (lf 136354475212896) (lf 810733705035423890) (lf 810733705035423890)) (lf 4094107701) (lf 136904298930389) (lf 3227907)) (node (lf 120409073868939) (lf 68723570860061) (lf 106390194929471083827036192) (lf 3178821)) (node (lf 56628003266567) (lf 129206509478091) (lf 15772442827) (lf 3359091)))) (node (node (node (node (lf 1171591) (lf 3441021) (lf 1171591) (lf 1171591)) (lf 7046897705) (lf 14832738507) (lf 139104396091565)) (node (node (lf 96217938927759) (lf 119858981978166) (lf 96217938927759) (lf 96217938927759)) (lf 96768768655502) (lf 16309199059) (lf 136905574121656)) (node (lf 819742003801768070) (lf 1396149973036711974) (lf 14698569883) (lf 3522845)) (node (lf 10551960966121102983182) (lf 4228243487) (lf 1612345848116297798) (lf 3440987))) (node (node (node (lf 1138699) (lf 119856431841296) (lf 1138699) (lf 1138699)) (lf 58827026554891) (lf 114912858300615) (lf 132507057660081)) (node (node (lf 82209907429036952849072136) (lf 1687630) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1080961229026328744) (lf 14295916693) (lf 2072701)) (node (lf 50029859676187) (lf 136901614297257) (lf 139103322218715) (lf 3309867)) (node (lf 53328528777241) (lf 127007486173319) (lf 66527500754985) (lf 3342691))) (node (node (node (lf 1155085) (lf 133051108442136) (lf 1155085) (lf 1155085)) (lf 4094009387) (lf 62127843434513) (lf 16309313747)) (node (node (lf 10403094675) (lf 138552290541646) (lf 10403094675) (lf 10403094675)) (lf 133602945179827) (lf 66526963769417) (lf 1056863)) (node (lf 102815008792731) (lf 11584834533905444192282) (lf 6510338139) (lf 3506487)) (node (lf 1008894837687255184) (lf 15638143177) (lf 1117024664621220008) (lf 3539307))) (node (node (node (lf 25840603766799) (lf 102265185058846) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 132505178579089) (lf 139104933028021)) (node (node (lf 10671562899) (lf 136354877866086) (lf 10671562899) (lf 10671562899)) (lf 12416622771) (lf 123709622395033) (lf 3326211)) (node (lf 8043618172539877081226) (lf 139100906021045) (lf 123709823844560) (lf 3342661)) (node (lf 127005338443943) (lf 120410416439435) (lf 1941613) (lf 3178869)))) (node (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (lf 12416589993) (lf 14027432077) (lf 1080994218401956012)) (node (node (lf 113810124955787) (lf 131953610063926) (lf 113810124955787) (lf 113810124955787)) (lf 62125695688745) (lf 16309182611) (lf 1121530463204868280)) (node (lf 12416393365) (lf 12282388647) (lf 53332555817037) (lf 3473695)) (node (lf 10551960982613777399822) (lf 1745101) (lf 128108608643271) (lf 3244381))) (node (node (node (lf 5033385995) (lf 131951059927056) (lf 5033385995) (lf 5033385995)) (lf 102816082665643) (lf 936862535504150670) (lf 132506990543024)) (node (node (lf 114909770817677) (lf 1917034) (lf 114909770817677) (lf 114909770817677)) (lf 1466419) (lf 16443482325) (lf 14020102025498824900700)) (node (lf 50031738724379) (lf 833265998702641304) (lf 139103053766813) (lf 3440943)) (node (lf 88521357631633) (lf 5973286983) (lf 13282196226605859799080) (lf 3457383))) (node (node (node (lf 95118293049483) (lf 102265050841116) (lf 95118293049483) (lf 95118293049483)) (lf 7315365933) (lf 62128917192721) (lf 66528306159669)) (node (node (lf 1728659) (lf 131956025983066) (lf 1728659) (lf 1728659)) (lf 133603213631667) (lf 16711885013) (lf 8658067577)) (node (lf 102814874558603) (lf 12550824091) (lf 6376087583) (lf 3391803)) (node (lf 1482925) (lf 1663051) (lf 59930564976683) (lf 3342701))) (node (node (node (lf 43432789794827) (lf 123155906297886) (lf 43432789794827) (lf 43432789794827)) (lf 25841409253391) (lf 132506252353681) (lf 1135041812513849524)) (node (node (lf 12282224793) (lf 138554169589866) (lf 12282224793) (lf 12282224793)) (lf 12685090997) (lf 1794139) (lf 3482023)) (node (lf 85837127663781805736280084) (lf 139100905971869) (lf 1013430876934635680) (lf 3162443)) (node (lf 127005875364007) (lf 1053955576194228362) (lf 68726792478797) (lf 3342709))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x223a484c49b099d 0xe82485c8330542 0xf24220490d87a2 0x1dc141490f888a) (w 0x244e40e87b89223 0x23ba48ac81d0e31 0x110248bc8e70b5e 0x246e04d891988ca)) (q (w 0xe8248ec809100d 0x207439d491f89d6 0x201c40487a88e77 0x248e2d786849243) (w 0x674492c9150f49 0x1c1440d86dc924f 0x24ae40e88029253 0x206a496c81d0f49))) (q (q (w 0x1b743d2892f903a 0x200a499c56f1263 0x16bc49185971226 0x24d640e875c9227) (w 0x24de442845f1059 0x7643ba87a30e59 0x1bfc3df49398732 0x200a49ec59d1277)) (q (w 0x24fe36e892f925e 0x175a495c92b0e9d 0x5c2214941843a 0x110c20a890c9287) (w 0xe841f8800a928b 0x1f8a4a3c3ad076a 0x252e40d8949903a 0x2536232846b0741)))) (q (q (q (w 0x1c2a391c7030e45 0x92414c470b8f5e 0x25460f68280929f 0x1b7239dc73b0fc5) (w 0x1c843808825904a 0x1d043f5871e92a7 0x255e1c7888e92ab 0x22544acc39510f1)) (q (w 0x25760a4819a92b7 0xa0a4a2c9450889 0xecc46d495f846a 0x1c94406874892c3) (w 0x17523a4c1d9059e 0x10f24b1c3cd0b42 0xda4360496587e2 0x18f2332c6df0cca))) (q (q (w 0x18b24b3c641083a 0x1ee22dcc29f0b72 0x118c1d049699292 0x25b64aa819a92d7) (w 0x231a4b7c2f705c1 0x25c645c88bb0a6e 0x1dca4b9c6090c75 0x14bc1cc879f1002)) (q (w 0x25de0ff85a492eb 0x223c44a88bd0b82 0x1a724bcc8c51182 0x13e434e497b89da) (w 0x204c40a87a692fb 0x260605481a492ff 0x1eb24c1c7051021 0x1fac3c349858f5e))))) (q (q (q (q (w 0x15f24c3c8230f0f 0x1ebc3c4498988f2 0x1d4a4c6c7431317 0x260c38c498f8dfa) (w 0x2496492856c8e33 0x2a4c8c38d10ed 0x1e4a4c9c15d02c2 0x26563d28793903a)) (q (w 0x1d7a3b2c7010ec9 0x1d943cd4997902a 0x56c0af800a8ecb 0x266e3c988109333) (w 0x26760a981550015 0x15044cfc4670741 0x26862bc857d0a8a 0x267a4d1c3b30879))) (q (q (w 0x139c2bc499f8a6a 0x208641086dc934b 0x15041d049a78dfa 0xfdc45b49a98a8a) (w 0x247e270891e9357 0xc524d6c6ff0e81 0x240b849af8646 0x11841d0417182e6)) (q (w 0x2a4d8c8b702e7 0x1d3a0b2c16502d2 0x24ac18a49b3903a 0x26de3808756936b) (w 0xc5a4dcc98f0e39 0x21e24dbc721136e 0x1fac41149bb8722 0xa144dec6dd0e82)))) (q (q (q (w 0x1d163818744937f 0x1c824e0c8151025 0x13b434c47218e02 0x271611186969387) (w 0x7643ad880f0e4d 0x271e29983a08eb7 0xa524e4c09f0349 0x1dbc1cc49cb8152)) (q (w 0x76437c872e939b 0x1cbe04e81a48df3 0x2c1c98167111e 0x273e07b88a5112a) (w 0x2a4e8c4cd0889 0x58c00549d3813e 0x924149416382ce 0x275e4e988b693ab))) (q (q (w 0x1d424ecc393111d 0xc5c1a989db932e 0x277e40e878093bb 0x11e44d449e18f4a) (w 0x279640a879493c7 0x15da4f3c6df1189 0x172c4d483a108e6 0x1a6434e89e98cea)) (q (w 0x1926324859c93d7 0x23124f6c66d0d29 0x11cc2bd49ef8dca 0x27c646083a11352) (w 0x1c7a4f9c43310f5 0x27de21989f58f0e 0x27e637186df11dd 0x27ee45d86e71189)))))) (q (q (q (q (q (w 0xc14260818501e9 0x1e240ce89f2830b 0x1d0c37f87010e3e 0x13405547018e82) (w 0x1e123a0c443087a 0x7fc2d447899012 0x27f60ff829893e7 0x27fe43c8397111d)) (q (w 0x220a500c5af0b35 0x28164438a038b06 0x3d2503c58311d1 0x4dc46c40f585f6) (w 0x91c14a42fb90ce 0x1752505c0a11413 0x283631f863d07a6 0x1902507c9530339))) (q (q (w 0x1fa2508c3d107ae 0x149446c47e98dfe 0x188a509c86711e2 0xe7c2434a15883a) (w 0x20743e64a17873a 0xd5250cc8030f9b 0xd0a50dc36f046a 0xd421a1c34503ba)) (q (w 0x20243f943458ebe 0x11402580c4943b 0x207640e87ee943f 0xd02510c3b50885) (w 0x1fd21a0c1db03be 0x87c15a47f58e06 0x289640e87e29447 0x289e3f888150ea1)))) (q (q (q (w 0x1b0c3f7c9830fdd 0x1b5c164836f0c9a 0x28a6401868c9307 0x201c36186fd102d) (w 0x28b6085800a9457 0x27044024a2f8222 0xdbc16489dc900b 0x28ce40686ea9463)) (q (w 0x28d60ec80030e4a 0x2222117c22f046e 0x20543f842378cba 0x28e611a8286946f) (w 0xa11bc2371115 0x1f92375c6ed0dd6 0x197432746ed9382 0x28ee13182528fcb))) (q (q (w 0x224251ec8150e79 0xe8251fc8b3046a 0x36c0054a4188d2 0x1d9a522c0171487) (w 0x7b42ce47038e06 0x24d649a88108ecf 0x1112523c6ff0ea9 0x4440054a4987ea)) (q (w 0x117c15086309497 0x1e064a48780949b 0x19f24a4c9db061d 0x16b41ee49db8976) (w 0x29463f587d2949f 0x9a414a4a538ec6 0x86414a4a5584ca 0x1efa52cc20914af))))) (q (q (q (q (w 0xb241a94a47948e 0x297611a85e494b7 0x294e2f28a5306a9 0x1d4452fc8150f9d) (w 0x18de31b861e94c3 0x17843f988090fa1 0x1c0c1a84a638c96 0x1cee39d828294cb)) (q (w 0x1e3251eca3d0f9d 0x1dfa3c6c76f101a 0x197446b477f901a 0x267e299899e94cf) (w 0x1b12534c46d0aed 0x18ec4604a6b8bf2 0x29be19688c494db 0x2c2af83f71171))) (q (q (w 0x29c6089810d10f2 0x1584539c11310f1 0x7453888b714eb 0x29de2fc862e94e3) (w 0x1ef253cc6b31149 0xecc22248099012 0x22dc23389b094f7 0xe8429a857694fb)) (q (w 0x10f424a83ad098e 0x22dc24a8a7f94fa 0x2a0e1d683a09503 0x1464542c5350741) (w 0x110421e8049075a 0x13742998576950f 0x2a2e086800a9513 0x15e2543ca89150e)))) (q (q (q (w 0x41c28c8993039e 0x11bc53e84dd0a66 0x22ec45c8a81150e 0x44c43c855b0abe) (w 0x29c400e8a75116e 0x29d61b7886094e3 0x7416489dd1326 0x4cc46388a51186)) (q (w 0x146435286b30d56 0x22540f186db0a66 0x26d43434a8194e2 0x231432d832d0b5e) (w 0x874077869d098a 0x22f410481dd0436 0x70408583b31096 0x1b5c2bc84cf0386))) (q (q (w 0x29c444a81e30db6 0x13c0d249b589ba 0x8240278a56950f 0x15cc1d981a50416) (w 0x28bc4eb89b5099e 0x11b44608a710216 0x22e42af887909ba 0x742148a7d1502)) (q (w 0x2a0625c83a0936b 0x1efc45e85830b39 0x111437f83a30766 0x42c18b89d70eaa) (w 0x1acc45f88a50592 0x7435588c30d5e 0x155c2ad88b910f2 0x78c36d89b51176))))))) (q (q (q (q (q (q (w 0x26d62148a71112a 0x10f405483b30415 0x742ad88790882 0x2a364da8a711176) (w 0x146429a8a830879 0x2a42204a839512 0x1abc4b3861c951f 0x14d403484270d4a)) (q (w 0x2a2454183a11326 0x26c1d6855f1172 0x110421e88790142 0x2a3c0ed8219043a) (w 0x2a34538820b0412 0x10fa034c9b51346 0x26d403480190042 0x1d542c1893c80d3))) (q (q (w 0xe8c1d88317117a 0x78c36d84e3099e 0xb244e38a71112a 0x1acc29a88bf114a) (w 0x1aac28c88c30d5e 0x22ec45c801d02ca 0x15842ac855d10f2 0x29c444a8069116e)) (q (w 0x1d643fa865080d3 0x168c45e83170b06 0x78c36d83c907a6 0x12823faca71112a) (w 0xb243fa49b581be 0x1acc28988a50aee 0x2254461858f136a 0x22fc271848914e2)))) (q (q (q (w 0x271e1d6843c8feb 0x1fd2541c8b714fa 0x157445c849b0d5e 0xd123fac0691506) (w 0x1543a8822b0df6 0xdbc51781a3062e 0x15e420f81c110c2 0x158443c84c90aee)) (q (w 0x1fd41d081e30db6 0x1a9446385130a2e 0x225435988a50592 0x1a424d88c314e2) (w 0xd1453f88b6868b 0x294105434580d2 0x21e422089a3151e 0x15742af88b714fa))) (q (q (w 0xd1653883451172 0x145e45b80a513ad 0x22dc43c87f593a2 0x126445c855d0abe) (w 0xd160348345092a 0x22dc43c849d0fe9 0x155c2ac855b1172 0x1a603483451176)) (q (w 0x157c1a2ca2f10f1 0x1acc4ebc8b90feb 0xa542f9805304a6 0x8240ed821900d2) (w 0x8453883b30416 0x296652c820a94ff 0x196c32e86951189 0x1e3c248864f1513))))) (q (q (q (q (w 0x1d400186f10de6 0x4e43f88785085e 0x1d4c4ee86fb0dfa 0x20cc18b836f0ea2) (w 0x71422382c910c2 0x230c46388a50382 0x1a9435985790aee 0xe8425185330d56)) (q (w 0xfcc52c83b10b42 0x28bc265803700a6 0x157443c88bb1172 0x29fc45b85610ab2) (w 0x29c444a81e30db6 0x841d1806907be 0x22dc2b083448de3 0x1a4378843b009a))) (q (q (w 0x13741f683a08877 0x156c2b088bb116e 0x1274267810b10f2 0x2c4eb843b00d2) (w 0x1bce034804d0de3 0x138c43c855b1175 0x22e424e84cf0216 0x2c21d86f30fea)) (q (w 0x110a379c069009a 0x158445d88b714fa 0xd14379843b0ab6 0x133a1a2c6f1073a) (w 0x22ec45c84e30a2a 0x1a421d85590aba 0x22e42ab88ba8de3 0x22dc22183f708ce)))) (q (q (q (w 0x1bcc21d80690de2 0x26ac45c46f1868a 0xaf23c7c5570ab2 0x1a6414a833f03be) (w 0x168c10e85d7040a 0x40424b84b50b1e 0x157c43c8a59099e 0x11b423788b909ba)) (q (w 0x110c1fc83f714fa 0x1bcc21d8a710852 0x1e3c45d86f100a6 0x133a379c069068a) (w 0xfcc1d0849509ba 0x1bc421d855d1172 0x1a41a2878f1176 0x1a437988b680d3))) (q (q (w 0x17743164069803a 0x223a1a2c2810b32 0x88c2ea443b8532 0x23042eec63b0c7e) (w 0x1bce25d83a08de3 0x1fd626e84e30741 0x18fa4d5c1c10af5 0xa6c15088c108da)) (q (w 0x1cfc2f282810bee 0x1d4c37d86fd0f9e 0xe823e7c6db0ea2 0x76c1a349d789ea) (w 0x29662fb8a6c868f 0xe82536c2351149 0x16bc52c4a718966 0x204434386bf0b5a)))))) (q (q (q (q (q (w 0x19fa52cc6d71006 0x29fe34a869d0606 0x18b414085930bc5 0x1bfc3f1873d0fa6) (w 0x1d7c3b187050df6 0xdbc2fc83550eba 0x1d7611a86db0dae 0x1d723b1c5331509)) (q (w 0xae23aec88f1216 0x231a15cc2bb03b6 0x2a1645f82bb8d46 0x5a404f89d10a31) (w 0x76c12749d1945e 0x2a2414b80550ba6 0x260c06180bf08e2 0x14ec2c1886103ae))) (q (q (w 0x132c1d983a1117a 0x22fc45283c90836 0x110422281a5118e 0x146c35286af0d66) (w 0x5a435588c313a2 0x40444a809f0f1e 0x22dc43c8113145e 0x1a445d85590ab6)) (q (w 0x133c2888a82817f 0x14cc1d08429075a 0x1e3e05f85350fea 0x274645e8583117d) (w 0x22fc45285831305 0x230c54486af0d66 0x158c27f89710a36 0x22f4355853910c2)))) (q (q (q (w 0x144c26783cd0762 0x158443c8113112a 0xe843fa878f116e 0x144e05f85330a6a) (w 0x1fd44d883ed087d 0x7c26784e309ba 0x22dc52280db0016 0x15dc21b84ce8f1f)) (q (w 0x1e3c28c83ed0fea 0x28bc43c8561116e 0x1e0a21bc513017e 0xd44217875f102a) (w 0x20cc164836f00f6 0x7040e2889510c2 0x111c1d182350226 0x15dc267888f10f2))) (q (q (w 0x15e446388a50ac2 0x22dc3fa8299117e 0x1341fd86a50d66 0xf7c1fb83f300a6) (w 0x2fc03486db0a32 0x10dc35588c30a26 0x23043ae88bc87f7 0x1114237846d0766)) (q (w 0x231c45f88b70882 0x1a9435785610532 0x12443c88a510c2 0x5a40b78161009e) (w 0x10dc1fd813300a2 0x10ea1fdc0bf00d2 0xc5c1a881ed0456 0x1bec37e87510ec2))))) (q (q (q (q (w 0xdbc32887f10fe6 0x68c44a88610592 0x21e42c181130382 0x29f42d58561117a) (w 0x231c45f858f114a 0x1abc35985770af2 0x2fc03486db0d4a 0x122435588c30a26)) (q (w 0xfec24a84c9099a 0x192c512862e817f 0xfee36b8a890bf2 0x22ea217c21f067d) (w 0x230a21bc5570aee 0x229432e85138d5a 0x1f3c382823514b2 0x1b6c19683150e9e))) (q (q (w 0x291c18a46fb83da 0x16b4191875d8b36 0x1bec46286950d32 0x22fc25f888f03da) (w 0x14c1fc89470532 0x1a436d844107be 0x4044258113112a 0x15f40e288330a36)) (q (w 0x21e4517810b0a2e 0xecc45e83a30abe 0x22dc1d689a9118e 0x10dc2ab88bb0aba) (w 0x1a5221bc0bf1172 0x1afc2d686fb8cb6 0x1b5c3f188110c5a 0xc8c2d6869c8ebf)))) (q (q (q (w 0x1d3c3dc83150b36 0x1d7e36d875f0e0a 0x1f8c39f87bf0689 0x1d5438286fd0dfe) (w 0x16bc18a874f0ea6 0x7b436d86d7065a 0x22dc21b8442868b 0x21e4085855d0a2e)) (q (w 0x10de05f88b90abe 0x132c3fa83f1087d 0x155c45d88b7086e 0x42c2ae8517145e) (w 0x2fc45c855f10f2 0x1a6411385d2886f 0xd1446286ff8d2a 0x223c48585ab117a))) (q (q (w 0xfe414c88bf0b1e 0x11bc233806900a6 0x12d4222846d1182 0x145c51784cf092e) (w 0x212c08988950216 0x13742af88790202 0x157445b843714fa 0x2fc45c85571176)) (q (w 0x18c44b4859a8e0b 0x14041fd474f8dae 0x231c2c185f90ebe 0x1a5433786751186) (w 0x1a721fdc74f0b5a 0x90415e821f0446 0xfea280c2970532 0x1404447890b03da)))))))) (q (q (q (q (q (q (q (w 0xd121fdc8c100d2 0x196c34343458542 0x3bc37e84c5100e 0x7743f385730382) (w 0x13c15e8631034a 0xa5c14c82410536 0xcb42d78345111e 0x1a436b83fb118a)) (q (w 0x212c2af88790a2e 0x11bc4198a7d088e 0x157445b846d1182 0xa621a2c5571176) (w 0x4fc51843fb8496 0x7043588861114a 0x19d42bc88c3118e 0x231434a84bf0cde))) (q (q (w 0x7b43a785ad0b5e 0x22fc1fd888f1216 0x13341d988bd068a 0x137446087050746) (w 0x111c53e846f08da 0x40428b8895086e 0x21e40898a2f0216 0x155c2af88b71176)) (q (w 0x1b6c05f88b90aba 0x29442f2406980d2 0x5ce2338172817f 0x10f21a2c0a90889) (w 0x28cc3b7443788da 0x28d236bc3990006 0xe8237ec2c1058e 0x2340d2470588f2)))) (q (q (q (w 0x15f420d85788e9f 0x15ec1e885788ebf 0x2340e281a48ec3 0xbe01783a08edf) (w 0x154a3c7c6e3118d 0x15ba2a8c551073e 0x144222455388be 0x1efe3d787ec8f73)) (q (w 0x1f3e34a82270d31 0x1f9e4468077105d 0x108e20d84230191 0x4343f8c1150015) (w 0x201e40a871a8fe7 0x197436e892f0d11 0x24be498856a911b 0x14244a3c9e5103d))) (q (q (w 0x1b8c29089838dba 0xfa436b49b18aae 0xf242d443e187c2 0x26e40ce43e987a6) (w 0x72c2424a258622 0xe7c1ce85770af2 0x28ce21086209463 0x29162f3834f0ca1)) (q (w 0x296626684cb0989 0xd253ec5f90bc1 0x89400ac015079e 0xf3e2e08640844b) (w 0x2a0e0a483910331 0x2a0c3cac8070f29 0xe82403c1490a1a 0x275a544c4f709e2))))) (q (q (q (q (w 0x11cc38249d789de 0xf9c09b850c8e0b 0x18ec1368a32951b 0x1fac3cc4a8f8c82) (w 0xf9c2f385090fa6 0x2c12081e08fa7 0xe82548c20103ee 0x2a4e508863d0c32)) (q (w 0x2a561c881350331 0x2a5e41481ab1089 0xa6254cc5210a19 0x1242204a5794ae) (w 0x26542b54a9b80a2 0x1efc3d64a9d8a16 0x16c422e862a8f5b 0x2a7e0ac81a48f7f))) (q (q (w 0x1d4e18889a70ea5 0xc424d3c9530331 0x114c31549b99372 0x2a8e02c80549543) (w 0x2a960fd85c50b49 0x1b72553c44d0add 0x14ac4974aa9903e 0x2ab6290892e9557)) (q (w 0x1b744098815103d 0xe6240fc6bf1027 0x204436047778eee 0x2ac62238576955f) (w 0x15a2559c6330d29 0x209a40dc81b125a 0x1b741ab892d8e06 0x1d663b68758956b)))) (q (q (q (w 0x10f255bc01f099d 0x6c21e4ab9888e 0xdbc1a94abb8882 0x2afe3ac8316957b) (w 0x2b0655b83bb099d 0x13442674ac389a2 0xcdc34e4ac58746 0x2b2627286fe958f)) (q (w 0x248a565c4e50aed 0x74103493f927e 0x20242cb4acd8642 0x108420e8576959f) (w 0x252e4a586dc95a3 0x1a72569c5af0b2d 0x2b562e485a50436 0xe6256bc1fb0b49))) (q (q (w 0x1bb435f47738ee6 0xedc2d54ad98c56 0x168c4a085aa95b7 0x2b762e086949283) (w 0xd5a56fc7a50ad9 0x8742e94ae18292 0x133c08384fc95c7 0x1dd63ba839895cb)) (q (w 0x16fa573c9210d09 0x8462cb859d0422 0x1b72574c4e51581 0x27842b6481b9036) (w 0x2bae03c89e18862 0x1e6a3c6c78d0731 0x24b436e479b8f5e 0x2bb6035818e925b)))))) (q (q (q (q (q (w 0xd4a577c0ed0989 0x1e243de492d925a 0x1ef6498856c8f13 0x24c636e89470a15) (w 0x18ea4a3c3b3099d 0x1e45074af18b82 0x261e4c386dc95e7 0x66a57ac0790335)) (q (w 0x3d24fbc07913ee 0x1b9449140d981b2 0x248e2af8a8281eb 0x2a621fdc09d07f5) (w 0x1b942dc4a838aae 0x244e37289128b73 0x28c22a9c6e90aa5 0x273c4ad4a318a86))) (q (q (w 0x27761c689dc939f 0x2ab2512c3951449 0x155c54e4a998aae 0x27de2b089f6953b) (w 0xa280c09d0a01 0x1bdc00146f58dea 0xe37780028def 0x762377c72503b1)) (q (w 0x1ca40ec47258e4e 0x1ca639581d88e4f 0x9820ecc72d03b1 0x1dc41cc42618e72) (w 0x1cae41386dc8733 0x1c5236ec8230db9 0x1fac1304715902a 0x1c3e3d7870e84c3)))) (q (q (q (w 0x1c5a386c76d0e19 0x20343d947178eda 0x1ce640687788e5b 0x1cca388c80d0e21) (w 0x203c3924733901a 0xe6640783988e4b 0xa3b6c8010ff1 0x200439340039002)) (q (w 0x1dc640087728e4f 0x1ca23b9c7e10fb9 0x1e8c3c847298fc2 0x1bd63d186f48ef3) (w 0x1bda3bac7a30ee9 0x8744b146f78ed6 0x18de20e86368ed7 0x201a1c7c38f1435))) (q (q (w 0x1b8c54c47918abe 0x1ebe20b85768f47 0x19023d9c9e50f05 0x188413681db0baa) (w 0x2af23f0c5dd0fbb 0xc6c4b747eb827e 0x20064f28aa88ff3 0x18fa403c3e71305)) (q (w 0x16dc49c480d8842 0xe8c21f480f8b6a 0x208e4a5862e902b 0x17723a6c6f50e99) (w 0x27d40cd48278c2a 0x6924c1c43512c7 0x100250dc0710266 0x110c21e8a99809a))))) (q (q (q (q (w 0x19041368620955b 0x266c2864abd8c76 0x149409f86c51337 0x19bc56e4af786de) (w 0x2bee084800a95f3 0x3ca57ec5251519 0x6240c680d5060a 0x261e4c38430860b)) (q (w 0x151c23a81cb0af5 0x115c4b1843095ff 0x1704547496380f2 0x2c0e52f85e09603) (w 0x2be2411c5f91045 0x27043614b0589de 0x2c2624783e0960f 0x1bfa585c9c10f75))) (q (q (w 0x18fa586c4bf0972 0x2c1c5544b0f8bee 0x192c2ed86be960f 0x142a588c9c10a12) (w 0x2c4e36187eb0c8e 0x2a323c6470d85 0x28ac3444b158032 0x1f263ba87c89457)) (q (w 0x29f258bc04d0015 0x19742c180f51432 0x2866082800a81eb 0x15e258cc2bf0c99) (w 0x252c3154b1b89ba 0x2c762fc862a9297 0x2c4a58fc2ff03c1 0x1e5a589c525027e)))) (q (q (q (w 0x12242674b21943a 0x782591c5090746 0x1e342494b2584d2 0xeae00883aa8927) (w 0x16ea3c6c4531035 0x15341d045bb842e 0x125c577481b8a96 0x1be43ef46738ce6)) (q (w 0x2c9e2fc86be8fbf 0xec44dac9b5099d 0x2cae2e185a29653 0x21437b4b2d8762) (w 0x2cc61e689b4965f 0x18ea599c3b10b45 0x18f259ac3cd0792 0x10b259bc63f07a6))) (q (q (w 0x19a21d5c4310756 0x19a6342868d05e2 0x103620684090859 0x1a221ffc41907fd) (w 0x2a2ddc6850b76 0x1e7c2984b3981be 0x10242f045318ee2 0x1be43e5479f8822)) (q (w 0x2cf64bf856a9677 0x1692593c65d164d 0x66259fc5ab079a 0xf5c4b94925924a) (w 0x3ec005497387a2 0x15ea5a1c1051683 0x180c3154b458e0a 0x2c6e58d8b448c07))))))) (q (q (q (q (q (q (w 0x2d1e1ce83c91369 0x2af2594c39d1651 0xc825a4c39b0b86 0x1be43ff4b4b85be) (w 0x14f429d83a0969b 0x1c9c39a823c969f 0x15b44bf86c4847b 0x6924bfc52b06de)) (q (w 0x841024b5180e2 0xe825a9c5a50b46 0x137c1d04b558b96 0x171c2d14b5789d2) (w 0x2cce2e38b3296b3 0x13ce27d84f30741 0x2b7427dc4bf14fd 0x106c4864b5b8b82))) (q (q (w 0x172c53f490d8972 0x182c31d4b5d873a 0x2d8633f869896bf 0x2d8e33b83330d2d) (w 0x2d961ce83d314fd 0x2d9e37787330475 0x2da64108a1d0c95 0x1a625b5c5ad0b45)) (q (w 0xc1c33f4b6d8666 0x2dc633a869496df 0x1a725b9c5c9158d 0x18242e6863d043e) (w 0x2dde33b81e096eb 0x2de620a84171595 0x2dee2e981dd0cfd 0xdfc5bec38103c1)))) (q (q (q (w 0x2e061d189b496ff 0x2a584c48b1611 0x1c145af4b8385ba 0x2db63388b6c96bf) (w 0x2c725c2c2b10c85 0x16245994b1d88a6 0x2c4e1b78b12970f 0x168a5c4c60b0741)) (q (w 0x160c2cb4b8b8766 0x1a625c7c3a3171b 0xed44a14b918cf2 0x2e4e33a86fe9287) (w 0xe745c94b958742 0x2e5e04884449727 0x2a5ccc4b50741 0x1dfc1f54b9b8122))) (q (q (w 0xbb433543eb939a 0xe823bfc64b0ca2 0xb2c37b4b9d8cea 0x250c58b8442973f) (w 0x251c06f83b31346 0xe741d689b49743 0x2e9602584409747 0x1b0a5d3c9430015)) (q (w 0x24842b54ba98cba 0x4c3bd83a89243 0x16621ccc5990732 0x11020f4c5b703d2) (w 0xe8c2cb45b787be 0x2a0620b8a808ef7 0x11025d5c7231245 0xfbc48c4bad87f2))))) (q (q (q (q (w 0x2ebe20c863a9233 0x2ec623185c11346 0x29025d9c3ef0879 0x172c55e4a4188c6) (w 0x271a5dac3a108d2 0x87c32049c788d2 0x268c54c8442976f 0x1440d24a998766)) (q (w 0x10643ee4bb9888a 0x2ebe5d78abc8fbb 0x29c23eec7dd0bb9 0x1dd43fe4a71882e) (w 0x18ac3d6856e9777 0x165c2d68abc977b 0x110c22083a307da 0x2f061e28596977f))) (q (q (w 0x1282101c20315b5 0x37c4a34adb8962 0x2f1618e86989787 0x2f1e2d183d71281) (w 0x2d62573cae70add 0x86410243af875e 0x2f2620e83a096b3 0x18c23d6c7ad0c61)) (q (w 0x127c2674bcb8b5e 0x1fd42be4bcd875a 0x2f463b28354979f 0x133a5e9c511099d) (w 0x25cc5564bd5875a 0x1a624b9c39b0796 0x18545ab4bd78cee 0x15ec27a89a897b3)))) (q (q (q (w 0x1b4434a4bdb8afa 0x2f7e4c587d497bb 0xd525f0c4e31351 0x108431d4be38e06) (w 0x291c2cb4be58742 0x2f9e2e085a2948f 0x18ea5f4c46113ad 0x12ec33f4beb8d1e)) (q (w 0x2fbe183869697db 0x2fc636c865d1455 0x2ce25f9c5891281 0x136c3d14bf5803a) (w 0x2fe61b786c497ef 0x2fee0a081450ded 0x2ff62a385430741 0xfbc48d4bff8aee))) (q (q (w 0x641468b589803 0x300e2c08b6a96b3 0xa5a602c2af0529 0xaa414a4c078c72) (w 0x302e05084449813 0x303652b82090531 0xa62607c0210531 0x1962608c2971476)) (q (w 0x2d7c4eb42db85b6 0x7dc2d24b5f89de 0x305630587f49827 0x55e0ab81c10349) (w 0x100260bc0a90885 0x2eec3344c19882a 0x2eee237857a8cd3 0x35e0c680d70321)))))) (q (q (q (q (q (w 0x179260dc21d0411 0x7dc1494c1d87c6 0x3086134863e983f 0x6240c5826f00d5) (w 0x308e09f838e84df 0x309609b855f0335 0xa62613c0490015 0x6e442d4c2983c6)) (q (w 0xe3c49a8a6a9857 0x254221438f86de 0x20242cc4095876a 0x1a52616c7d1126b) (w 0xb2432644fb89f6 0x29fc5bd86fe985f 0x284053800a96f7 0x30ce32d869a9863))) (q (q (w 0xc5261ac2fd05c5 0x196c191864b144e 0x133a513c6950d3a 0x5c0054c3797ea) (w 0x76c1548a0c9873 0x5bc0b6800a9877 0x30b60f18c2c987b 0x25ae21e89c712d5)) (q (w 0x1cee53b82350e75 0x110a61fc0dd0015 0x31061a28c199832 0x310e14c804f1821) (w 0x1b02622c10103ad 0x24743434c478c02 0xecc0298c0c9893 0x2ee2625c4430882)))) (q (q (q (w 0x8741024bb9813e 0xd4a626c5a30b56 0x28f42f249499292 0x313e1d985aa947b) (w 0xe82628c1690349 0xecc6264c538762 0x7bc0f38a3498ab 0x7be150883083cf)) (q (w 0x11041d6841b090d 0x28dc3274a35888a 0x315e3a282808c9f 0x110262cc2c9061d) (w 0xbfc19f4c5b87e2 0x2dba62ec6990f9e 0x6c2d546d38da6 0x111c2db4c5f8032))) (q (q (w 0x201640286c098c3 0x11a455e83cd0885 0x31962e085a498c7 0x28ae32e84db1455) (w 0xe34160836906a1 0x15f42a1817298cf 0x17be2f7840098d3 0x7825c4ca111711)) (q (w 0x38c0bf4c6b84ea 0x160c32640e38276 0x31b62e5863a8277 0x31be03d80891059) (w 0x31bc43d80771069 0x31c622b863098df 0x22524dec9bd050d 0x114c5de49d993b2))))) (q (q (q (q (w 0x2245074bbd8dd2 0x26fe0f689be98e7 0x20ca63ac7a31171 0x31de45d88790366) (w 0x31da63cc13510cd 0x289263dc1a7019e 0x114c2184a2580d2 0x18ac22988b698fb)) (q (w 0x2a863748aa098ff 0x21e2532ca650e55 0x1cda640c8b70112 0x21d239bc23b0dea) (w 0x12458a49919322 0x224a58ac2950526 0xb8a641c3950722 0x2642642c3630d5a))) (q (q (w 0x1e0421849919906 0x320e22b83e714ee 0x1b641f3899b14d5 0x2014343499b8db6) (w 0x8fc0f048058db2 0x32261548b14990f 0x26ec645c6a71149 0x205c2d78c48991b)) (q (w 0x14940ff86bf117a 0x57c02488610532 0x22e436c81030016 0x1ab4461865d0d66) (w 0x40e35888bf0bf2 0x205e36d86d91905 0x20cc40b8c31116d 0xa6414d82a700e2)))) (q (q (q (w 0x40c1b183190526 0x321c19c88c50646 0xcc419a81e113fe 0x22fc64688c712b6) (w 0x229435988b90d62 0xc641b141039376 0x23041548c890526 0x26ec4528c870206)) (q (w 0xcc419a81e113fe 0x40e4ad80f912b6 0x23042fc85af1009 0x7fc32e88bd141a) (w 0x1ab414988bf1186 0x9a413888c50d62 0x3234463810306ca 0xcd44528c8703c2))) (q (q (w 0x27fc4ad83310672 0x2a081c3231376 0x107431043198146 0x22e219ac63d0c82) (w 0x3f400548058d66 0x40c14c82471893 0x276444a838d114a 0xc6604e83189907)) (q (w 0x3dc08189d91906 0x40c641c0ff0206 0x323635688a4990f 0x86c08180fd0411) (w 0x248434440fd990e 0x40c07f80fc9243 0x8041c689ce81fb 0x20124e7c9d9112a))))))))) (q (q (q (q (q (q (q (q (w 0x48c4e74c8787ce 0xf9c4f040fd81fa 0x273e36d86d908aa 0x3f608180ff01f9) (w 0x320a4abc9571149 0x229207ec10301fa 0x16242d241038d62 0x87c10d82928b13)) (q (w 0x273e29189ce93c3 0x320e10f821b0521 0x323e22a845f11a1 0x3246290852310e5) (w 0x213a57bc3e715ed 0x1902649c8e309b6 0x1a8c45f4c958e0a 0xe361c68894992f))) (q (q (w 0x148c42f4c99914a 0x86c1044c9b9156 0x28e14a82930146 0x327637c87b70b0d) (w 0x326264fc3e70859 0x4440b14ca18226 0x3284652c1a51947 0xd8a653c10b0632)) (q (w 0x320c19f82f705fe 0x44c0d0800b048e 0x329c65080fd0222 0xcfa07ec10b0632) (w 0xc646524c838f9e 0x7f414c4ca18216 0x3f408989d8994b 0x219429588e481fb)))) (q (q (q (w 0x299c4694c919922 0x1b6c36c892091a7 0x1552490c4db0cba 0x3212533c5790ebe) (w 0x226a653c36301ba 0xf04318489b8b06 0x1c2c4ef87ed0866 0x1b6401380b70e12)) (q (w 0xa62013c4570db6 0x6e44e746db86c2 0x1c2e65089d88e13 0x1fb61cd839d0aa9) (w 0x220a4e7cc911425 0x80414b4a138bf2 0x23c0054ca198be 0x256a655c0931953))) (q (q (w 0x163c2d2470b8e16 0xe82656c6b10d5a 0xa5a657c47508f6 0x32ce00b8cb1803a) (w 0xab465ac2a903c1 0x17d4354858c996f 0x1a641eb8ae29973 0x2b8c34e4cbb8d2e)) (q (w 0x32ec33f84bb073a 0x32fe1cf8482997b 0x94a660c4530ad9 0x76c4f082970096) (w 0x18b210dc21f0436 0x1c145a44cc38b5e 0x170431e4b49873a 0x15741f38986998b))))) (q (q (q (q (w 0x331e3828576930f 0x19dc36a82ff0d2d 0x332e1f3887c9993 0xe82666c3e70a19) (w 0x12fc5334ccf88fa 0x1c1dd4cd18af2 0x252a669c4a1136a 0x175a4a5c6e10bf2)) (q (w 0x3356349822707ae 0x21f266bc2350bc5 0x17242d24cd98a42 0x3376028817699b7) (w 0x11021fac3f50881 0xe2266fc46f0136 0x241a1c3c38703be 0xe264fc88f10dce))) (q (q (w 0x1b524fcc78f1175 0x1b72670c81b0702 0x175a49ec583127a 0x18e414a4ce387a6) (w 0x1212672c3d30ba6 0x15dc673c39d073e 0x33ae17e832099d3 0x14623f7c7ef0d81)) (q (w 0x2b0229ac53507e6 0x1662676c4cf079a 0x12c1494b0b9616 0xc8406e82e499df) (w 0x150430f86d499e3 0x2846254cf3873e 0x33be67782969897 0x33d61cd8a891311)))) (q (q (q (w 0x33de236847f18dd 0xcd434b84bb1711 0xd641904b898d3a 0x87414b4cf999e2) (w 0xe6c6314cfb8446 0x33f62e6833498c7 0x1bda67fc1a90331 0x18da680c77700fa)) (q (w 0x12fc369463784da 0x29de3708a768da7 0x2ea2681c46918d9 0x1b845354ba98dbe) (w 0x2a362ae8a8c94d7 0x2bd2339c4e10ce5 0x157457e4af58ac2 0x2d1e1e88b4695fb))) (q (q (w 0x25ca2afc55f12b9 0x15645de495d87a2 0x2ef63748cc092e7 0x312a58ec6e91639) (w 0x64c63d4c4b800a 0xe3e370838e98f7 0x24fa660c1db19f9 0x1b7c446493f8dca)) (q (w 0x1f4e2ae87d2911b 0x1e3256cc6e115b1 0x15844b1478d8dd2 0x31fe3748c7e92c7) (w 0x1efa573c6e715cd 0x152c33947bf8dd2 0xe461c8855e8ce7 0x31f22afc4e91745)))))) (q (q (q (q (q (w 0x15645de4c7d8ab2 0x2c9e3728b26977b 0x201a3c6c5590f19 0x1b8c4bf48078aba) (w 0x31060548c4092ff 0x1cea515c6df1455 0x99c30f473b8dc2 0xc383808a8c3f)) (q (w 0x34161578c9499fb 0x16624cec1111339 0x17cc51d4d078b06 0x110414b829900a6) (w 0x842d08c1a9477 0x235c22a88429a13 0x20ac22a88629a17 0x14c13382529a1b))) (q (q (w 0xe6c3104d0f8bda 0x1c40f182969a23 0xe3408989ba9a27 0xb940038206871b) (w 0x344668885d49377 0x178a68ac1090631 0x22e268bc8c70bf2 0x6dc4304d1982b2)) (q (w 0x169459f85d69a37 0x2cfe0aa81a48baf 0x2cec2de4d1d813a 0x2cee2e086968b7b) (w 0x232a68fc3d90af9 0x2882690c83908ae 0xf9c2874d23814e 0x349e1f385e69a4b)))) (q (q (q (w 0x322694c521118d 0x151c3fa4d2b8136 0x160c58586c09a5b 0x782585c6d90bf2) (w 0x12d433f4d2f85a6 0x34ce34c8ced1a63 0x2dea078c0f10615 0x342461b4d35897e)) (q (w 0x29ac3768a769a6f 0xdd416983628ddb 0x309e06d8c269a73 0x27844ff4d3b802e) (w 0x34fe22b8a769a7b 0x7824cdc5251335 0xb4c33f4d4186f6 0x57c69c4d4385be))) (q (q (w 0x34ce699869c9a8b 0x2c2a1bbc3771a81 0x20b2585c65d0b5e 0x344419a4d418542) (w 0x351e0ff83209a23 0x204e36f88131751 0x1a5c6a4cbed0d39 0x353616483109a97)) (q (w 0x2ada3f7c7ef0c99 0x353e5f6867f096a 0x73a5e1cbc30015 0xe426a8c00b0122) (w 0x21924a9c07912a6 0x66c1c88d53826a 0x8d451e895e9aab 0x287438e4a3d871a))))) (q (q (q (q (w 0x8d45294d578c9a 0xf9c46c4a53871a 0xe4c4494d599196 0x5246a94d5b871a) (w 0x35764d485789aa7 0x7b466b8a61061d 0x357e1f3879094c3 0xb241c9858314c1)) (q (w 0x102c25487c894c3 0x19341e082150b7e 0x16642ce85e70ca2 0x160c11a8a610502) (w 0x1d54528893b135a 0xb241878751146e 0x2d4a3e4c39303da 0x8246774a618b82))) (q (q (w 0x7b43ae4d618016 0x6e40db88288ebb 0x359637389329ac7 0x216a62cc38d18b1) (w 0x217a6b3c13f0292 0x6c441c4d69826e 0x25541c84d6b835e 0x16624aac38d0506)) (q (w 0x20243268c590d06 0x1cf439f8a37131e 0xb242c181ed0502 0x225c47188db046a) (w 0x356c46e88e11152 0xa0c4c684308d07 0x1cfe03b89548e7b 0x24224aacc570e55)))) (q (q (q (w 0x249a4c6c3c907a2 0x260a493cbbd0112 0x1b8436e49838ac2 0x4d467f4c57871a) (w 0x24b61c6892c9adb 0x35be10782f103b1 0x1419d8333022d 0x19dc4fd4d718012)) (q (w 0x12ec33d4d7393f2 0x35de1cb88789aeb 0x31ae025804118d5 0x23ca6bcc90b1181) (w 0xa144af889d03da 0x15e43648cd09af7 0x35f62fc8cd699a3 0x32c0638221056d))) (q (q (w 0x35fe04b8c04856f 0x208a1a3c1df068d 0x14326c0c6e108ae 0x9b40654bd197a2) (w 0x146c0c6427384e6 0x52403b819a9b07 0x1cfe11a873e9b0b 0x180a3bac5270ee9)) (q (w 0x149c3bb460388b2 0x135c5534d878a52 0x1dd62948774954f 0x175a6c4c7b50b0d) (w 0x1be267dc5a519f6 0x692193c32b064e 0x23c5044d8b812e 0x363652885e29413))))))) (q (q (q (q (q (q (w 0xa526c7c5210ad9 0x5543a74d918142 0x36561fb8bf49b27 0x2446cbc3f70881) (w 0x366e0a286ea9b33 0x336a6cec4f90d31 0x99c19a4cdb83ee 0x363462b4d9f998a)) (q (w 0x2f8c3954da18bf2 0x368e237857c97c7 0x369623681c30af9 0x369e36285df0a19) (w 0x363a6d4cb050e09 0x2a226c7c6e108be 0x14844924a8988c2 0x1b8c2ad838d0292))) (q (q (w 0xf6c1ea86409b57 0x36b63ca8a8c87b7 0x24a26d7c0191835 0x12a43354db1871a) (w 0x36d62e58c949b67 0x36de5a284ef0af1 0x296a6dcc4bd0321 0x13c46574a5b871a)) (q (w 0x1bba6ddc5790af6 0x148c3de4dbd86d6 0xf042df4dbf871a 0xe822dfc5990b3a) (w 0x18fc5088dc18842 0xcac0f2830e9423 0x1bbc0a08d9a861f 0xc5c1b681eb03ca)))) (q (q (q (w 0x1d6455a835118ce 0x366e1c6872b0e06 0x8cc0f581e50df9 0x135c2b44233845a) (w 0x371629086c29b87 0x29961c6823514c9 0x25226e3c5f71989 0x275c2be4949871a)) (q (w 0x37262a1854702e6 0x15ec2be854713ad 0x373630a83a09b97 0x19426e7c6751481) (w 0x1bd26d9c64d1b66 0x18fa03ec08300fa 0x11fc2bd4dd18c12 0x12e45084dd3838a))) (q (q (w 0x190430c8b549423 0x11dc6674b558c7e 0xd425aacb55199f 0x1940654dd5846a) (w 0x33bc6598c3e9baf 0x1b526ecc1ff0642 0x24ba6edc51b06ca 0x89c56b4ddd8a36)) (q (w 0x1f7e3ef860695af 0x377e17c82ff0641 0x33c252ec3e714b9 0x275c2bc4de183ea) (w 0x36ee0e68dba9bc7 0x231a5c4cb890c79 0x1d341684de598ea 0x1d36587890285a3))))) (q (q (q (q (w 0xb42587c297111d 0x28452b42d181a2 0x9c41348cc49bcf 0x223c6408a0e9bd3) (w 0x1dc4154deb90f2 0x20d4229883e9bdb 0x17242d44835991e 0x37be25f8d42991f)) (q (w 0x23226f8c6e111d5 0x15bc2908df388aa 0x14845834df58ad6 0x17341598640960f) (w 0xa9c14a4df788e2 0x29bc4254df9847e 0x37ee044819c94df 0x37f615581f5052d))) (q (q (w 0x37fe33b833b0d31 0x129420380831a01 0x142c2868c25091e 0x24bc4f283c30e46) (w 0x148c55487bd0e56 0x17b41ff44a5826e 0x1ec41943ff80a6 0x1eb45de45ed916e)) (q (w 0x148441b47ad88a6 0x130c06c4d019086 0x336666c888a81b3 0x3806436813711bd) (w 0x3092701c6eb0fb1 0x1c8c6124dad9b5a 0x381e0a489a69c0b 0x1a72704c1fb19e1)))) (q (q (q (w 0x1c846124e0b8b82 0x375e1588dd69c1b 0x33a707c0650319 0x3640984e11888e) (w 0x38562388dd69c27 0x383a70bc6750d31 0x35c66e4e0f8702 0x3b40c44cdd884e)) (q (w 0x23f270dc53b1c33 0x17344bd4a3f947e 0x1640634e1d867a 0x38866a186989c3f) (w 0x24b266eccdd0319 0x1c4c0a74e238592 0x370a0a7c0d30006 0x2c242854713889a))) (q (q (w 0x19c434c4b098a1a 0x148447c4dc38676 0x389e19d81e09c4b 0x38a646785f911a1) (w 0x38ae14d80710195 0x38b647f852111b9 0x1bd2717c6711675 0x2a82718c14b029a)) (q (w 0xcba5b5c3a316d6 0xafc4a4432f8eb6 0x38ce0d688608eb7 0x2182570c23515c1) (w 0x18545784e358a46 0x38e613181e09c6f 0x1e7271dc1ed1a0d 0x4dc4b14e059c0a)))))) (q (q (q (q (q (w 0x361441e4e3d87ce 0x20aa6c2c8af1106 0x221271fc1ad0366 0x1b8c4824d419a82) (w 0x8d447d4e418dd2 0x381457e4e439162 0x38fc615882c9c0b 0x229c04488769857)) (q (w 0x7be0f788b09c7f 0x219a722c1ad1529 0x78c2d44e478356 0x36166c288dc9c93) (w 0x2352725c1b11095 0x24ca426c84d09b6 0x136c4594e4d88a6 0x210426d88289c9f))) (q (q (w 0x15ac2b6884d08aa 0x2f5e1998bd6909b 0x358c42281bb1055 0x394603b88309ac7) (w 0x216642c84db120d 0x342a727ce4f1091 0x342e2b7856b0a42 0x342c426852110b1)) (q (w 0x6cc0dd884690b3 0x20b40d888289a17 0x38a446b41b19a16 0x235c71486c49053) (w 0xf9c35488be9a17 0x66c3ca8ccc9ca7 0x63426080f29cab 0x12bc3344e57830e)))) (q (q (q (w 0x23946498df48cd3 0x213642688591a02 0x216618e84cd0b55 0x396645a814911c9) (w 0x153a72dc133031d 0x35dc6c24e5d8836 0x397e02d80c89b0b 0x1dc41b81491061)) (q (w 0x322730c19d0332 0x58428c4e63802a 0x22d411a88fe9ccb 0x2e5e1fc8b969ccf) (w 0x251c5948d951345 0x2e2c5e3894119c6 0x38224a0c5d70766 0x12d44da4d9583ba))) (q (q (w 0x28a2704c3b3128e 0x39a62d78a299252 0x22a2735c3b31289 0x171419a4c9b9936) (w 0x116422e86689cdb 0x3594497893f1006 0x2932334c5af1252 0x26ec6784a4d8b5e)) (q (w 0x16bc4a549bb959a 0x2a5449188649cdf 0x37762688ddc9ce3 0x207a739c4b5128d) (w 0x88c2d24e758bf2 0x25b41414e7783f6 0x27260aa89c892db 0x9ca628c08d18a1))))) (q (q (q (q (w 0x9ce30e861b083a 0xd230dc65d127d 0xf5606280cb07aa 0xd4a6bcc2771af1) (w 0xe341aa4353871a 0xd5e1c6835686ab 0x1faa1a8c38d06a1 0xe344af47eb871a)) (q (w 0x327e2ae8c9e92bf 0x364a722c55b1c89 0xe5467f4d93837e 0xe561ca8d6c99ff) (w 0x2a9a301c6e10c05 0x1b946614aa78ab2 0x35b62ab8d8e9987 0x2932389c6e70e25))) (q (q (w 0xe3439d4a4d8dca 0x35561c68d548e77 0x36d25e8c38d17a1 0xe4c4df4d8f873a) (w 0x36d60d58e3c937f 0x249255ac38d1569 0xe346bd455b8ab6 0x1d761c9875c924b)) (q (w 0x2c1a493c559124d 0x15846394b078dc6 0x2f8e1c68be28ac3 0x3582589c38d1625) (w 0xfd45df4c7383b6 0x12962ab84a487eb 0x2a9a5dfc38d1a99 0xe4c1874aa78dce)))) (q (q (q (w 0x15662ac8712861f 0x3332389c6e31b89 0xe346ea4ccd8aba 0x2d961e88b649a9b) (w 0x2b823d6c6e90f59 0xe5c4934ae1871a 0x208e3708822924f 0x2c1a5aac2b116a9)) (q (w 0xe5c2b045578aae 0x2c1e2ae8b088ac3 0x12922aec55d12a5 0xe7465f44a5835a) (w 0x18b42fc883c92a7 0x32fe13381e09613 0x18fa6b0c38d125d 0x2d444af4d7b8c2e))) (q (q (w 0x371609f886a96a3 0x23a26eaca65125a 0x28dc5884e3d8bf2 0x146c5584b1193ca) (w 0x390c150883c9cf3 0x364c0054e7b846a 0x39fe53b88ae9cfb 0x15e2740c13f10e5)) (q (w 0x213a6dcc5431b72 0x3a0e43e8837035e 0x204a415c1af1055 0x23bc47688f1139e) (w 0x2a5e54b88469d0b 0x3a1e44281a910d9 0x20ae54b81a91055 0x15e4278c4f11689)))))))) (q (q (q (q (q (q (q (w 0x16e43328c9c9d13 0x1cea2dcc5f91afa 0x375446e473b88ae 0x4fc46d4c9d94ca) (w 0x7d44ea4dd590d2 0x3a2e0ff85d693ab 0xca688cd111419 0x391c43f403387b6)) (q (w 0x23e21edcc2b1072 0x3a1c42a4c2b8cd2 0x29dc4b4859c9c8f 0x110422284470746) (w 0xea63be83a892d3 0x17d23bec56110fd 0x7746f04e8787be 0x313c10e89409bc3))) (q (q (w 0xa8439d421d9716 0xdbc09a83528e77 0x3a363a2895e9283 0x3092747c04b14f5) (w 0x22a442f883100ee 0x1cc400081f29d23 0xbac10687250e92 0x2b841aa828704b6)) (q (w 0x1d2a000c23512be 0xbd416786050ee6 0x1b14361822d0826 0xd540c0817f01c6) (w 0x214c1b789410a4a 0x2071c8ff10d6 0x1c6c38f8997135a 0x18c21340018292)))) (q (q (q (w 0x216c0da882c82ff 0x30420f9c82b152e 0x354c43e420d83c6 0x3a4443b42cf9ace) (w 0xbd61f3873c85d7 0x33ba302c319167d 0x392c43c46c383ea 0x32402c81d08e63)) (q (w 0x186c46141d1819a 0x6ec419461b918e 0x22f430d88c08e93 0x1d2e1bc83628c37) (w 0x69c18c81630349 0x1dce39881090e62 0x30aa415c38d1149 0x111c40a4a9798ea))) (q (q (w 0x30ae08989fe902b 0x25cc5738ab9116d 0x244c1ef83a30ee6 0x17e432e80f50b06) (w 0x230c45f84db0b5e 0x212c45e88c1118e 0x212a3b9cc2b0d62 0x186e30d891389b6)) (q (w 0x28523b9c6ad0ee6 0xa5465c844104da 0x285612583f90142 0x2a5a30dc82b0c35) (w 0x20ac32288c10d56 0x1cc230dc7730c36 0x41c489861b0226 0x148459e87128c37))))) (q (q (q (q (w 0x136c083884a8e27 0x244e353861a8ee7 0x215a54bc38d114a 0x211c422884f094a) (w 0x215e35288b8894b 0x229455cc8791c0e 0x244c54b861b0226 0x229c70388c895cf)) (q (w 0x2eb60488bac967b 0xadc016881b1c1d 0x38641d042b7818e 0xadc23584651036) (w 0x67a15bc0590122 0x52443082b71902 0x1d3c3988879035a 0x1f8c3908a4d1066))) (q (q (w 0x229445c8929104a 0xade0d3888f117a 0xada3a7c7491095 0x2a5c30d8ae70d4a) (w 0x2bec55c42b79226 0x3e43984ab9914a 0x2c55c8afb8212 0xadc4898a970c36)) (q (w 0x10fc5c788be856f 0x393422388b7175a 0x20242d78d650cd2 0x293441987731042) (w 0x223c35b89290fc6 0x290c0288049117a 0x3fc0db884a8cd3 0x1cc207fc15510c2)))) (q (q (q (w 0x3fe07f81b7820e 0x38cc43c46698cd2 0xadc3348a429227 0xade460861b152e) (w 0x211c72789231925 0x71c0c3461b820e 0x211e71a88b88cd3 0x2c0d3872f036d)) (q (w 0xade57382b715f6 0x22fc45c8d25116d 0xadc07f8a42952f 0xb406340ff95ce) (w 0x2ae62668518856f 0x23123d9c7b3193d 0x130c0c740ff81fe 0x2bee3538c9095cf))) (q (q (w 0x24bc26d81070949 0x12964ff888f15f6 0x231a037c46300dd 0x14c5d24afb8d4e) (w 0x27fc3d18afa971f 0x2e9653987730326 0xd9440e8b1906c5 0x14842b587130f4a)) (q (w 0x160c463865d0ee6 0x22f446188bf0d4e 0x20760478c048e27 0x1ac45d282470e25) (w 0x1c4e54588b90d5a 0x22f4461893d117d 0x2e963d188c69633 0x44c4528e0710f1)))))) (q (q (q (q (q (w 0x186e089861a9857 0x20ac6154c7589b6 0x222a389c7131857 0x1a8c45a81131c0e) (w 0x20943908c750f46 0x383e19881e09a4b 0x255c3d186a1118d 0x209e41383a09c33)) (q (w 0x186e41287210c35 0x186a361c2ad0d85 0x10642ee4e3392ae 0x38d6556843d0736) (w 0x392e15681f50525 0x1acc389c7131171 0x16b45d785189c9f 0x111c5b486850912))) (q (q (w 0x24cc2c188030a36 0x1abc45f8929125e 0x1974452838d117a 0x393c4618773118e) (w 0x1c4a727c0ff0e26 0x1c4c3558e4f0d4a 0x173c01783dc8e27 0x59c0af84a4805f)) (q (w 0x3792252c7131516 0x255c412872118ea 0xf9440744a5894a 0xb9c34283710916) (w 0x19745d48a9d0a1a 0x231c45f81e110c2 0x1e4c45e88c31172 0x24743d389c10f4a)))) (q (q (q (w 0x3224648856b0f52 0x24027815f0d86 0x3fc25287130266 0x1ad43b987131486) (w 0x231c295886087cb 0x20ac2e7c92f094b 0x5742e747a982c2 0x30f43d4882b0016)) (q (w 0xf9638983e50ee6 0x349445c45cf8d62 0x1abc2e7882b07ca 0x30ac35383e587ca) (w 0x37cc41b45cf9172 0xf9435285ce8ee7 0x22e22e7c6ad07cb 0x1ea61f285cf1c32))) (q (q (w 0x1ea426d85cf1c65 0x2a6c6fa88e48f53 0x1e942238d01174a 0x24764948933125e) (w 0x20ac48e84db0c35 0x1c4c005804f103a 0x3fc1f287a90d42 0xf94355810d0b9e)) (q (w 0x220c666887a87cb 0xf9408981b68b9f 0xf9635288c6836f 0x22dc30dc5831a4d) (w 0x21840dc88328e27 0x1ea60db88c48373 0x3042415c4711b31 0x1435986af002e))))) (q (q (q (q (w 0x290e3378ac8923b 0x33ba54ec9a90aed 0x138c5d14ba583c6 0x30f614a888e9857) (w 0x209a63acb650909 0x139426e8c9189c6 0xfe40054d0188da 0x36660c781ce9a4b)) (q (w 0x2440f082b11cbd 0x37d61e683ba9be7 0x218c453852517f1 0x5ca70cce291192) (w 0x216434c4e33892a 0x365242cc947043a 0xfbc3fa4d9595ae 0x268c60a85dc87df))) (q (q (w 0xfbe53484e307de 0x26a260ac4b5099d 0x34d437f4e4f875a 0x1cee03d873a9a6b) (w 0x210444888b31206 0x224646a890711fa 0xc2459c1a70af9 0xc632083dd0442)) (q (w 0x19621eec5110aed 0x19bc24b869912de 0x25be10c8cc08a23 0x330653085c10b4a) (w 0x15e272fc4e50af9 0x125c5744e918386 0x1a72749c4e515f2 0x2b542e08679067e)))) (q (q (q (w 0x2acc36a4e9595ba 0x3a661238c0c9d2f 0x133a74dc4010889 0x13942bc4e9d8792) (w 0x26364c687629d3f 0x15f2750ce930e09 0x42c0ba4ea38342 0x5d40a98a4a82eb)) (q (w 0xc2c1b7875a82a7 0x231c1a18895070e 0x7840f188a510c2 0x4cc6448a570532) (w 0x12402781550012 0x8d436f8be2870f 0x22fc46388c506de 0x24a23adc06910c2))) (q (q (w 0x8cc18a4c8980d2 0x20845f18c9d131e 0x1ec17a423380d2 0x210c46b88e51cce) (w 0x333217ac06911fe 0x22a445388af0f66 0xe1c3ad888e8f67 0x22521c3c1550266)) (q (w 0xe1e1c3875b94de 0x231c460836f0dd9 0x2c5414d8861117e 0x240c1c788708ddb) (w 0x227a64ec8fd120e 0x228c44e885d071e 0x1b9436f890490bb 0x3a961b686fc9ccf))))))) (q (q (q (q (q (q (w 0x23fc46b8ccd11c9 0xc540f28ea49d4f 0x20844c782330ea6 0x2112119c069071a) (w 0xcb44298855071e 0x386421980870466 0x20444f287871d4e 0x399c6448aa90dba)) (q (w 0x1bb44478c9d10ba 0xe8c3d9838d070e 0x12cc2608113099e 0x13c5338cd10202) (w 0x54c004803702aa 0x1ab435486a10a36 0x3a8c2b984470266 0x194c267415380d2))) (q (q (w 0x8ce1e983c90d2a 0x133c2cf81130a21 0x3a4c52186950012 0xe8466881750966) (w 0x106c0a9823317fa 0x54e3568ea30ae6 0xff20bace8111c9 0x20046664387882e)) (q (w 0x231c36f813f071f 0x22e443088bf116e 0x1a464c88c5114a 0xaf2260c11307fb) (w 0x15c0c046ed84d6 0x1e74115871700aa 0xdbc1f38ccd17a2 0x22fc45b88c7027e)))) (q (q (q (w 0x146c45288b910c2 0x1aa41c386ad0d42 0x1a40d38a2f02a6 0x3a4c1fe40578346) (w 0x1d7c53384850226 0x146c3f680570afa 0x1dbc35686a90d42 0x390a02bc153145e)) (q (w 0xbd414189251cfe 0x1b743f489ad1af2 0x223c6ad88911cce 0x195c2d1823300d2) (w 0x12141e983c9099e 0x1c422381130e0a 0x2cfc2a3857d0e5e 0x1dbc02b81c10a86))) (q (q (w 0x1aa43508153145e 0x146c1fe40578d5a 0x1a840a9c6a90d5a 0x1c846aa88788303) (w 0x320403489250e86 0x389c0e742f5914a 0xbd444782a9055e 0x194c31f86990536)) (q (w 0x17342aa8ac115a2 0x2a3c0c08e931602 0x1fb402b86ad0d52 0x6062b981a70d42) (w 0x231c2fc86e115ed 0x218445c88bf116e 0x21aa17ac0691182 0xdbc4318865199a))))) (q (q (q (q (w 0x1c6c4cb89e506aa 0xff60348d531ce2 0x1c5e35486a105e9 0x7343918cff1091) (w 0x36d454688310f3a 0x22bc42f88b1026e 0x21dc44988a9114e 0x1aa428d81810e2e)) (q (w 0x1a435680571322 0x333436f88008303 0x21ec44188891ace 0x1a41c686a910fa) (w 0x1b7c07188dc908b 0x354c4478a3f046a 0x38c40e81ce81c7 0x8ac38a89971382))) (q (q (w 0x211473883fd0e36 0x1aa43508645020e 0x69c3f9830d0d5a 0x73a071c0690c4a) (w 0x7845aa83fd820e 0x2a3c7498b6d0b9a 0x1c562b986a90d42 0x23fc46b8d5f11c9)) (q (w 0x1aa438a80e31116 0x69c0c086a10fda 0x240a071c51b00ae 0x1c5a0c0c6df0dc2) (w 0x38e35688a501c6 0x299c3f68e9302a5 0x54e38b80e30d42 0x22a442f81370f65)))) (q (q (q (w 0x327c45b471590ee 0x1c7c3c388b9117e 0x111c38a88451ce2 0x1c5e03486a90d5a) (w 0x235c0ba89f71085 0x3a4c0f987171116 0x1c541c686a108fe 0xbd435486ad088e)) (q (w 0xe8c38a8153020e 0x299c22384b3099e 0x146c3f680e30afa 0x15c35686a90d42) (w 0x5c6088dea81c7 0x127c08b8005003a 0xf342e584cf13ce 0x15cc0e48a8f17fa))) (q (q (w 0x38c35486a1034e 0x1a435680571322 0x54c382857c82a7 0x1e420a9c0e30a86) (w 0x2ff41f38989034e 0x222c47f88d711ca 0x1aa4350851b02a6 0x20da0a9c0e300ae)) (q (w 0x1a47038a0f00f2 0x7ce0c088b702eb 0x35e438f89ad1249 0x1c564478c6f1cc2) (w 0x1a54338833f0436 0x1aa41d883cd0d3a 0x1c5e03486ad1322 0x7400b8c110e29)))))) (q (q (q (q (q (w 0x195c08b8b33000a 0x7cc38b84cf093e 0x724356899117fa 0x69c07181cb10f2) (w 0x1a4354805702a6 0x21ec403888283e7 0x5d459e471590fa 0x524285417580d2)) (q (w 0x39bc46d471780d2 0x1c5c46e88df11c6 0x168c412879b0e2a 0x133c0c084890cae) (w 0x1aa41e983c90466 0x1a422386ad1322 0x146c0f9857d17fa 0x7ce0a9805701c6))) (q (q (w 0x69c0e589631085 0x10c403c88428f67 0x1ecc2be8447195e 0x52428687990f0e) (w 0x235c472890507ce 0x7cc3d9c88b11fe 0x1aa4350851b02a6 0x15c4c880e30a86)) (q (w 0x1ab445280690d5a 0x248c3ca871682a7 0x12240ba871483e7 0xf342e584cf13ce) (w 0x15cc0e58a8f17fa 0x5d61c6851b034e 0x2394267848903e5 0x5d45fe83cd1116)))) (q (q (q (w 0x1c142be8a8f034e 0x22fa0bac5430a36 0x22dc45c879107ce 0x146c0d3887903e7) (w 0x1c5a38ac6a900ae 0x12240f98e831002 0x8cc26781070302 0xe3435484850792)) (q (w 0x15f443c8caf00d2 0x151c2a1851b0e2a 0x15c071817502a6 0x1ecc35086a90d5a) (w 0x1a8428d838d02ea 0x150c02b86ad0d52 0x1ab4452806901c6 0x212c5fb88ba80af))) (q (q (w 0x38e45c838d118a 0x22e445f838d100d 0x2c042e58ac10912 0x1aa428d8a8f01c6) (w 0x15440de88b713f2 0x38e0d386a100ae 0x6fc07189531cb9 0x38e35080570aa2)) (q (w 0x212c45d84db1451 0x404034875b118a 0x16b41c6811302a7 0x1a844fc86a9151e) (w 0x2fd4608417580ae 0x77c15a83190c0a 0x6f6080833e8303 0x18fc0c081f38226))))) (q (q (q (q (w 0x194c2a786990842 0x1734676849f0966 0x154435681751602 0x1a8454780e300ae) (w 0xe340a940e38d52 0x16b408986a10712 0x33b424f800a82a7 0x38c6c981531602)) (q (w 0x15c2a886a9151e 0x28b2071c1110d42 0x153c4a981539b26 0x154408880e30836) (w 0x327a071c6a100ae 0xf9c4ef87931646 0x38c463417580d2 0x35ac43f40e38d42))) (q (q (w 0x269a0c0c1b110a2 0x6c60348149071a 0x1a40a4838d071d 0x8ce43c88bf1172) (w 0x22dc35089f90d52 0x15c071851b0713 0x150e39888ba81c7 0x22ec41a817515bd)) (q (w 0x181645c88bf00d2 0x1814329cd931495 0x242a302c9f9116e 0x2c53b81550e5e) (w 0x5d40d387e31182 0x20d445c88bf0222 0x44473e88b71176 0x1aa428d810b0c0a)))) (q (q (q (w 0x15c35080e30aa2 0x38c11988b681c7 0x1a844fc86a90a36 0x229435088c700ae) (w 0x286c66640578d5a 0xf9c4ef87930862 0x2ff426040e380d2 0x1a8428d84e509c6)) (q (w 0x22ec02b86ad0d52 0x223c15788328467 0x218443c8c2315ea 0x1c0c4638d67071a) (w 0x359c666879d0e46 0x28445fe88b9117e 0x22ec28d857109c6 0x1aa402b88b70466))) (q (q (w 0x2ff417a44c18d42 0x1aa402b86a109c6 0x21e2260c4c11176 0x6a6430884b0352) (w 0x22ec27384e317fa 0x8ce02b84c10466 0x1a409f836f17a1 0xd3453544c187ce)) (q (w 0x1e6c40885e5199a 0x315c412892914a2 0x1a42fc86e1071a 0xe346ee457187ce) (w 0x223a302c0690f1e 0x42c0388319124a 0x22fa38ac1a7034a 0x1c5409988b9199a)))))))))) (q (q (q (q (q (q (w 0x2094395879b0e8a 0x40427e8b010226 0xe6c1c6851b0c0a 0x158c2a7841b0f1e) (w 0xa6c45b80690972 0x153c20d86a91422 0x8cc02b84b90ac6 0x13446b044fd8d42)) (q (w 0x38c3d2454f80d2 0x69c46084530ad2 0x153c45c88bf00d2 0x146c27e88b709a2) (w 0x8cc3c780570d52 0x158c1c440578d42 0x15e02b82330a36 0x2292071c111187d))) (q (q (w 0x2b7202bc6ad00ae 0x7b44de42338ce2 0x106c406438980d2 0x1c5c3b2835489fb) (w 0xe3c474454f8292 0x2b1a1c7c0691196 0x35b441946058b9a 0x1d9632d86fe8e2b)) (q (w 0x178458e83a31805 0x277c3e687e9193e 0x17e422988111032 0x1fe23c7c3e714d6) (w 0x1b8446047b381ba 0x1fe60348db08f9b 0x1ef2400ca131109 0x38f447547bd80d2)))) (q (q (q (w 0x20662fc8a5c901b 0x15f2422c3e714f9 0x214623d8849839a 0x2252429c9ef1181) (w 0x2156034875b0ea6 0x221242ec9131175 0x2302448c87b08a6 0x1d3c45d48a78dd2)) (q (w 0x22dc22988c08e9f 0x26464f388c69253 0x21cc47f8a8d1115 0x1b8435f49bd91ae) (w 0x20ba4f3ce2911a2 0x2baa4f7c83b03da 0x76c7364a1388aa 0xe403a814e9437))) (q (q (w 0x1e4c2188509199a 0x11542b687a513be 0x284a01cc06907ce 0x1a472a407580d2) (w 0x284e0ea8e56829f 0x323a51fc4e70af9 0x8042d54a4383ee 0x20344784a4b8772)) (q (w 0x299e5b981e0901b 0x231a03ac1b300e9 0x91c00547cd8f9a 0x12cc25c8ac0951b) (w 0x23d40f6889e95bf 0x39046f888f095d7 0x2086034882095ef 0x2c8e4308dad117d))))) (q (q (q (q (w 0x2cf623d81c50af9 0x24c2561c4891585 0x332c441493180d2 0x1d61f3807496db) (w 0x15c5608adf19a5 0x234e46988d497a3 0x2fde5fe8d2d1651 0x6720ccc0690331)) (q (w 0x1a42b7419d80d2 0x15ae034856a8adf 0x65a0cdc0690335 0x1a40cf419780d2) (w 0x1436034850c833f 0x1422285c0690a15 0x1a42b6450980d2 0x15a603485688adb))) (q (q (w 0x10c2287c0690a1d 0x1a4219443180d2 0x10b6034842c8867 0x1c0221ac0690869) (w 0x1a4507470180d2 0x24be034892e941f 0x22322a9c0690aa5 0x1a454a488d80d2)) (q (w 0x1d4e0348752952b 0x2aa2395c0690e55 0x1a44124aa980d2 0x1b7603486dc904b) (w 0x2ad21d5c0690755 0x1a44d34ab580d2 0x2c4e0348b12934f 0x25fa206c0690819)))) (q (q (q (w 0x1a4499497f80d2 0x252e034894a9267 0x2da249ec0691279 0x1a449f4b6980d2) (w 0x300e0348cfe927f 0x207a39ec0690e79 0x1a46aa481f80d2 0x204e034881298af)) (q (w 0xe52496c0691259 0x1a46c0439580d2 0x32760348d64991f 0x369a665c0691b41) (w 0x1a45324cd180d2 0x208e034882294cb 0x36fa67fc0691b35 0x1a44aa4d5580d2))) (q (q (w 0x26fe03489be92ab 0x2f8a6adc0691bd5 0x1a45794be380d2 0x357e0348e2295e7) (w 0x25b26b0c0691b09 0x1a4734496d80d2 0x35ae0348e749acb 0x39c26c0c0691d09)) (q (w 0x1a47304d8580d2 0x2136034884c9b37 0x2aaa514c0691451 0x1a45884aab80d2) (w 0x6de03481b69623 0x2a5a58cc0691631 0x1a407f4a9780d2 0x36860348e4c81ff)))))) (q (q (q (w 0x1ea26d3c0691bf5 0x185c6a4406980d2 0x1ea66628b3b0b82 0x2092652c0171949) (w 0x1c8c0cc4d499c1a 0xf7c2868dad8f3a 0x1d8c5e84db18db2 0x1c403d8c3c9b6b)) (q (w 0x37760e088609b7f 0x28f24eec36f13b9 0x1c145654a3d87ce 0x37c60d788329bd7) (w 0xe742778a691d25 0x37026f5c8c31bd6 0x370634a863b0cde 0x3532217c42f0c85))) (q (q (w 0x22fc43088a506de 0xeb40184dfb918e 0x2ff40e581c90b96 0x29c4267403189ca) (w 0x162c2884437886e 0x21e409b8db08a23 0x2845a081ce9b63 0x41c6a84e0799be)) (w 0x223c0f68895021a 0x1c74404859b1c0e 0x69c36c8879184a 0x6a8c07110c2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,390663100894647685971235939760735902752782),(1,218254266155014),(10,109412682498185),(19,2292107901804066561900119276527630),(23,4888595568657767060404891605606545),(24,5050916746418433239921370399481990),(25,8892123369431062618246),(28,174242352255585656570465671540793808224273),(43,133605495619790),(52,9150620989088540393569),(55,72845492303143909704466573),(58,316944992401814773203051208721),(62,1823983689688825871),(74,114363102011527),(81,69520060742900351029821599),(95,1914089222441615402),(107,8117414157133615882380),(108,134702188167317),(113,12013789322),(120,4949432886693967323635782427803794),(122,309521584070648513799190675530),(126,12416442431),(127,74962256289190918019350625),(129,1925178),(157,13651113095330943262770),(167,2170445636063934506370168323784718),(169,87421711687814),(171,1013412731167154318),(177,102815008776326),(178,120407194820742),(184,981886983952629915),(185,123709286916303),(186,124829560350586048585793615),(191,71334740861516989502693515),(192,1008893188151312417),(194,121508719665298),(203,1288047087694594062),(204,1288063580436160538),(205,10551816850933027127310),(206,1288063580436160526),(207,1288063580369010702),(212,86871888822305),(216,576510784042172447),(219,74961887142613322904313953),(220,85771571437601),(222,833265998702641311),(232,4543774787472882811956385713053832),(236,222104838832168),(243,31131758528153741401669642),(244,13208413748962376736809),(247,8855274904080005603375),(249,101716906541215),(257,1040455772629557383),(262,8633913992243559088167),(264,891425031574052344718489616454),(269,1053944579802652841),(270,9150675063626660593871),(274,109413823348873),(279,32340684347767820887670790),(281,9187573055923462799541),(283,9298275992726473170974),(286,32038452888361113923944458),(304,128452353101016640017219596),(311,544755278406032920444406988938),(313,76171182140358783877128334),(347,62871558931738411075223692),(348,131953275027600),(349,1925244),(359,981871590654828571),(360,34456525915544701768908806),(365,9003105606938620502163),(373,47524322875165791460532466453152391200),(378,76171182126839191989092411),(381,8265123215508995563547),(386,66498742218954119836795020),(391,11437526291494759424041),(396,96217938935951),(403,1842038771873669164),(407,4427475311459307946008),(410,9298244509318241452204),(416,136351858475181),(417,136351858475160),(418,932356186829086879),(419,136351858401432),(424,1414163272303001642),(425,1414163272303001626),(426,1414163272302936090),(427,1414162721943142426),(443,139100906021032),(451,1053963823470985419),(452,38689426536200734379425806),(454,516155),(455,4746638506656493238599231621021722),(456,10551947470165694996494),(458,10551803352778528759833),(460,7261360160768925166130698052501575),(468,1837511533753065478),(469,100957333674368742474727496),(471,1121523315976560841),(487,1121528813870252208),(490,435805674616520401644369838214),(493,1008893188419747873),(494,8302021240249109840075),(496,27506161805062804009533446),(498,1794172),(500,127007620407462),(501,32039633624114613744893962),(503,74962293205220159091507407),(506,7261726632732959085979889155498082),(509,1058442130840871051),(510,824247253099315344),(511,130305953980587),(518,1504253408134668358),(529,8154384215269987958920),(534,1504246261309063238),(535,596758434119136656263451410584),(536,1504246261309063182),(537,1504246261309030414),(538,1504245711217672206),(539,72846082662028855872127174),(541,93469629595694),(585,4206235996809310306322),(594,138548934877277),(608,309517351981630540618521722909),(632,8892344074405005230233),(633,136903761952921),(637,9298280542513307295960),(638,132505983885488),(640,616566683083077915697698963595),(644,1558296054712647754),(645,1558296054712647706),(646,1558296054712582170),(647,1558295504352788506),(648,5050921700899005553000809642770578),(649,1532018),(651,87420973473870),(664,37480131907821365445066780),(666,8302021236950171861131),(673,123155906756641),(679,27808651527886044909617183),(680,1135030266232520860),(681,12987016787981636993041),(683,4612208489316584243260),(684,12987052816778924777545),(685,316941969902744236751417761818),(686,316940156034318402448647249937),(687,1121529362753642697),(688,576504186167099423),(692,12987084341976316444752),(693,12987084341976316444704),(694,12987084341976316379168),(695,12987084341976047943712),(696,37783101309053563839307835),(708,1094503917638443174),(731,114363101986891),(732,4237642543515028428393852329292736487647207468),(733,7627077366491404415415201427030088),(734,36271648864101102147436584),(735,891425031574052344718489354278),(743,856725236946700783730016108570),(747,9150666051479267508390),(750,9150670557827942711496),(758,113259361722383),(759,1022436975872401546),(769,13577366650333038387277),(770,1121528812863414441),(781,109412029908202684592807978),(783,1080994218401956011),(795,130307833077937),(803,940873120095320660024565923891),(804,108203104070562660382826534),(807,1878064824006098994),(809,87421711696017),(818,14020088512500382261301),(820,56825306493165181198278796),(825,1139544310682984601),(833,41210976791881935428064609663491375151),(865,1085468127255666827),(873,134706416558269),(875,3099395317538511470598),(877,842269348727054478),(878,28455206974),(885,213856219643910),(886,1080961228623446157),(887,213308745809960),(888,9150648036529794515056),(889,134704738697416),(890,222652312666118),(891,224851335921670),(892,224853617901608),(893,136904768684149),(894,17833685210871661313736710),(895,9187577558973267247304),(896,750253929316182053740842582030),(897,3547451),(898,132506252378321),(900,264948488215860274008162443278),(901,102816552321087),(902,3547409),(903,3514649),(904,3186971),(905,109415387251655096578826282),(906,106390785351392678063595552),(907,12765561280206010277919),(908,3121439),(912,3514655),(913,3547423),(914,216057524879400),(915,218256548134952),(916,220455571390504),(917,28992077886),(918,3187043),(919,788217906391629963),(920,86871619936289),(921,3186987),(923,17531121683048928624328710),(924,3187015),(925,37783101309046414865981457),(926,198094285300995605387404460046),(927,264946673646399610962649014289),(928,62871780463815627174445190),(930,3547439),(932,79171347030041),(933,6899884019420209848474),(934,9150521906047507890285),(935,123155504037921),(937,576494840922431538),(940,3547447),(941,136351656902713),(942,3837386676579871416367),(943,123709555318944),(944,123709823721632),(945,123709890977992),(946,9187559539076259971189),(947,13208332681418425950255),(949,136355079839911),(950,3252597),(951,1013397337668722827),(952,218258695880776),(953,8043708236831950323793),(954,1824026575072108616),(955,224306009833544),(956,3318099),(957,1612398074985767010),(958,67705675646060060165398560),(959,921139219441970303187357958226),(960,3023183),(963,3481935),(964,2941263),(966,4169401060405654708286),(967,4685546137609459657245335354990652),(968,3394610777814538125343),(969,3383643),(970,2842911),(973,3514715),(975,1630361895557636173),(977,4612122917624927993888),(980,616567288468577138173910843565),(982,34155991763780352463994912),(983,1013428677374484683),(985,12483764403),(988,932353984919879819),(990,4722803382616404246560),(991,13577312604388663763017),(996,2434173912501107104681488659439663),(998,16913399937),(999,136905573990569),(1001,32342381650910976496230442),(1006,623996742093032377856596467912),(1007,37480832969660159670714408),(1008,623996742093032377856596476104),(1010,13651153631026661179442),(1011,6715398548333900587023),(1012,3481969),(1013,11585118278274758623261),(1014,1135028616763613340),(1015,316950433269082905973854011442),(1016,12282118282),(1017,1499274),(1018,15101272268),(1020,27717009467),(1024,8855491084563197567006),(1026,1531994),(1027,38689574245281106435366974),(1028,3449191),(1030,9298240005718076661856),(1031,36573880323514957748928556),(1033,4612231017210392854588),(1034,932356183070220359),(1035,2535581007247460636867287574519822),(1036,896306371543924372040243961903),(1037,139103053611165),(1038,1085463728873414795),(1039,4722929496601989447742),(1040,28186771518),(1041,4612194984014522073136),(1042,28723642430),(1043,76473708761179823500034248),(1044,9298240005716868702286),(1045,1085487920612253835),(1050,1080977169931051089),(1058,109412398870107956041179215),(1059,119857237205085),(1060,1013428677374058641),(1062,58491143595840572172175143684769849376),(1064,1013428676904296593),(1065,16644964481),(1066,9150404799263593185330),(1067,2072666),(1068,604187888038829870369660854455),(1070,123155906789409),(1094,4612231017210124419128),(1096,8855364983771751915550),(1101,8486321992267675230262),(1107,16107184225),(1113,123709555343393),(1129,9298276038911934242894),(1156,133605361385670),(1157,95667176218673),(1158,14832836817),(1159,113813011112078),(1160,91276186993368266130579473),(1161,86871888371745),(1162,3383583),(1163,9150621011627119288416),(1164,1058459725644046478),(1165,932357836364963985),(1166,120408268652679),(1167,14564294809),(1168,2535600816706162261656624517349401),(1169,1288079525166710815),(1170,747786514375139103323181146126),(1171,34155733486838173420224543),(1172,131955220553809),(1173,3088695),(1174,576493741612089370),(1175,4722803382616941117472),(1176,4722780864068645797914),(1177,4722803380417380991008),(1178,1896072624640639014),(1179,8855148803293056737310),(1180,3099395317540793450536),(1181,3481959),(1182,38689869460746876463071270),(1183,4464634545523806371902),(1184,11585118260681968443421),(1185,13960339591),(1186,977397681265098894),(1187,127008090243279),(1188,18136064262251954405949466),(1189,4612194984016132833342),(1190,116562259992721),(1191,1058448728514674830),(1192,91277699689437103546294314),(1193,1008923428546789520),(1194,4722645732437975711782),(1195,12483674175),(1196,10603716663),(1197,12215107647),(1198,9335137988668561154249),(1199,11142315338119512449038),(1200,981898531575742554),(1201,279798327893830694733579763729),(1202,936862535705477259),(1203,132506722082992),(1204,34397871789287390107168702712487739430),(1205,1085484072322023622),(1206,153519073715405641344901922830),(1207,9298280541963685273767),(1208,121504357154906),(1209,34156139369260888915304480),(1210,29017651170518961222123548),(1211,1044962122311065775),(1212,8338468814851498491950),(1213,136904768422041),(1214,1121523865665077401),(1215,37782916796570231252451357),(1216,932341340871843994),(1217,195616893917576365164294520846),(1218,3514721),(1219,38689574240771459292577806),(1220,1085491219751575712),(1221,3514703),(1222,1094498419342008529),(1223,3449143),(1224,16913465473),(1225,120407060603014),(1226,2892123),(1227,3416379),(1228,102814874558598),(1229,2535581007247460636867288379924506),(1230,10671595675),(1231,1013431426891784399),(1232,1139534415280070816),(1233,127007553347786),(1234,123709823385753),(1235,576494839311622170),(1236,139103322218696),(1237,1013430876397363357),(1238,3481903),(1239,1396217593471623206),(1240,4612122917624525439038),(1241,3383607),(1242,1089990971088339142),(1243,1292567181607190566),(1244,1292567181674340402),(1245,599232499111769452597506064552),(1246,7018337715373039016012984512905307),(1247,4722830383871055749134),(1248,3416445),(1249,136905573728409),(1250,1121530459983323305),(1251,132505044336841),(1252,932333094467510411),(1253,932341891634380959),(1254,213310893555784),(1255,1135030266030686301),(1256,128658296430691),(1257,932332543839166598),(1258,8670811988390934077609),(1259,136904298930380),(1260,12215238719),(1261,1117027414004408500),(1262,37781108826483329283104794),(1263,3383631),(1264,101716571013289),(1265,1139543211977187537),(1266,3416411),(1267,940906974040069923420387377230),(1268,76473745672688418151997656),(1269,9335174030110500782264),(1270,1139547611231748312),(1271,8486322008206566809616),(1272,9335065927774847107184),(1273,1044962120432017583),(1274,2744607),(1275,198094285153421644000561152017),(1276,16913268865),(1277,16644833409),(1278,1040432130981970062),(1279,11678236735),(1280,13208413754460270542886),(1281,8633787858466026315806),(1282,8929278060856559296542),(1283,8634085096041432768608),(1284,842269899086766219),(1285,932347939015483531),(1286,9150670557827942449320),(1287,576494839311622158),(1288,1085489020795486384),(1289,37222197420689303460929253647274082444),(1290,76171182131349388753494155),(1291,1080987070167130256),(1292,10268852362),(1293,9298244509318174343337),(1294,3449203),(1295,6494024117452704669832),(1296,114363101986951),(1297,833263249520951440),(1298,2066283061724913590286),(1299,5050894460773731803735195015110694),(1300,4722911475605067776056),(1301,309521584070576447955929595929),(1302,10671440006),(1303,1302666),(1304,8855450584058294812829),(1305,1135037413930541228),(1306,72543814313632103021019278),(1307,3416435),(1308,91277847263391892178780174),(1309,7674777882052365959310),(1310,267427390608980068933149515790),(1311,123709018079385),(1312,132505379938511),(1313,1121523314097250473),(1314,7505387856700126030729720984199195),(1315,1400676665629884486),(1316,1058466322848465038),(1317,127008761045127),(1318,111225640025575111036100625),(1319,7969930299079226622057),(1320,3481963),(1321,32644945066126123295170586),(1322,103915594293390),(1323,96218677321870),(1324,1098999269653274772),(1325,11585073225236054728730),(1326,109411771653779054783848495),(1327,3416427),(1328,75264524642109965081100456),(1329,35063092006408789468790858),(1330,4722848401019082522671),(1331,9187518998980817485996),(1332,1085491220020134095),(1333,14020088508102268911676),(1334,102261762416683),(1335,136349642858551),(1336,121510196502728),(1337,1499166),(1338,85770296074299),(1339,13577366650333239574576),(1340,1794106),(1341,127007486197902),(1342,13356005721448725102666),(1343,9298280542513307254996),(1344,121510599155912),(1345,12765709902292852490266),(1346,1015914),(1347,770203507882049675),(1348,1013429227197423769),(1349,12282052742),(1350,842269349062525062),(1351,9298244509318241820880),(1352,8523206506205483950226),(1353,8892375597952793968813),(1354,1288061931168718877),(1355,12766200861180406939674),(1356,8634116677870720508108),(1357,114363102093451),(1358,1139534415280079048),(1359,986376289995956366),(1360,13577312604388730871887),(1361,61057026490673648194666635),(1362,1085494518957400233),(1363,12987052816778052313120),(1364,27918336062),(1365,38690238350584107506073629),(1366,8634058125577939419334),(1367,15200693646216236204092),(1368,123709823844433),(1369,9187577559523492823249),(1370,576493191252230170),(1371,14497235079),(1372,990912328102371482),(1373,114363102478471),(1374,9298244509318241714380),(1375,1950092727203282982),(1376,1035946675645563080),(1377,1035941177415376979),(1378,14093590599),(1379,1121523865061089449),(1380,9187577558973267321032),(1381,136904298954960),(1382,8486331036855090659496),(1383,1896072624640639046),(1384,130307229155533),(1385,13208413754460270772294),(1386,1121523315976634537),(1387,1040455771153162409),(1388,37783212016548400826384464),(1389,1089990971155439762),(1390,1121530463808970968),(1391,1035949424625959112),(1392,94904624852840169098043423),(1393,1080992019110232231),(1394,74961665912330613857763511),(1395,74054823978158554413744268),(1396,9187514500330804592840),(1397,8855473083357954695207),(1398,4462635249165255837419295248351370),(1399,73752592536779443454320793),(1400,1121528814205984976),(1401,4722722301327215681553),(1402,86441110967250403264249873),(1403,138554573062273),(1404,9187573055923462799573),(1405,1532028),(1406,104576695564619044209549341),(1407,123708816728209),(1408,76171514199766513923891408),(1409,1878060425422848074),(1410,9187573055923462873301),(1411,856689267197407851383156326406),(1412,7464506133608252709602844006023184),(1413,2535600816706752625042968336105510),(1414,9187559539076595622088),(1415,96768164479022),(1416,8458081755156015649691427482067026),(1417,7708172398800220013494626989596701),(1418,792729753094414482),(1419,111610229284998),(1420,73148646198809848877400102),(1421,132506252443808),(1422,111225787599529900205940815),(1423,103916265373864),(1424,3039579),(1425,4746470112355399432225769054789646),(1426,103915929870504),(1427,114852565094406983399596124),(1428,1089998118048170185),(1429,1085494518957547718),(1430,132506655146185),(1431,15089792453708613804042),(1432,8929273590249864986825),(1433,136904701657289),(1434,132506990485703),(1435,132506990485680),(1436,14161100934),(1437,1121530463808970936),(1438,1013428676904345745),(1439,720663362090942603),(1440,10268786822),(1441,1253514),(1442,1085491220020101280),(1443,133055538405577),(1444,9298244509318174744777),(1445,1094477526137757862),(1446,205062408601640),(1447,121510733349021),(1448,747764146627912499816143650863),(1449,8560329705972183711912),(1450,1121528812594897041),(1451,16711885004),(1452,100067437764751),(1453,76171514204273961841959128),(1454,9298280542513911234761),(1455,9187564045425740357849),(1456,76171514204260216671240372),(1457,1139547610493149365),(1458,1135044011537080521),(1459,17531343052985563827470346),(1460,4722888963654916128830),(1461,911193692718559914615343013959),(1462,8634058098081557733406),(1463,1135041812513849533),(1464,1139547610493419733),(1465,1121523315305275561),(1466,9335174030111171870889),(1467,1139547611365474472),(1468,136904298832075),(1469,623997044361407791259610415304),(1470,1139514621654532253),(1471,139100905865373),(1472,1089990971088339015),(1473,842273747645841542),(1474,8892393620597372199057),(1475,1121529913650503881),(1476,76171514199765411257778348),(1477,127558852821199),(1478,13208386729564038815814),(1479,114363102224523),(1480,1121515068766748853),(1481,9335174029561080512725),(1482,76473745650164371560169672),(1483,1058459725174284427),(1484,134704336044232),(1485,932325396946477190),(1486,1139547611365736648),(1487,15089954596491553226758),(1488,127008090226895),(1489,1089990971088298185),(1490,96768768434215),(1491,114363102019722),(1492,14020088512500852293692),(1493,1950108670390173727),(1494,1058460275534078091),(1495,9298244509318241714379),(1496,1121528813870244045),(1497,1058460275534569670),(1498,76171514199766512648708300),(1499,1085495067505270953),(1500,932353985255563403),(1501,1013430876330262673),(1502,12987016787981905813536),(1503,1396179110363332663),(1504,13208332681419164295238),(1505,1040450275071049862),(1506,1121530462130856103),(1507,9150666051479267909830),(1508,130306356682952),(1509,111225898316026437949849648),(1510,1094493470600011923),(1511,123709018439840),(1512,8486497689285307252936),(1513,995415928669298886),(1514,118761350357193),(1515,1139547609419407541),(1516,1139547611097571545),(1517,1139547610023592096),(1518,9335174027911947329752),(1519,2974031),(1520,139103322218713),(1521,576493741612023834),(1522,8892375600151817486536),(1523,1121528813870399686),(1524,1121520016837714127),(1525,9187582063123053093072),(1526,1135041812513890484),(1527,1121523863249158325),(1528,309521584070553927758970847288),(1529,74962367014719950362837190),(1530,14161338506),(1531,8929264586899236536477),(1532,114852675792881974466011165),(1533,1842004685268148230),(1534,123709890822301),(1535,1013428677374443677),(1536,1058459725644292241),(1537,10551785325185745502233),(1538,1085463728873414798),(1539,8892380097151891718286),(1540,1085463729074946190),(1541,932356186829086859),(1542,8486322025257252274310),(1543,896312544523829383),(1544,8633913992245169733770),(1545,1044962122311000233),(1546,134704671662278),(1547,936862535235526815),(1548,70730204160228680669446282),(1549,1049465169229701254),(1550,13355929156954645700650),(1551,1040428282691272873),(1552,1085497266528559277),(1553,94905289007702009469853725),(1554,86441553689108172293513230),(1555,10403045510),(1556,96218677100583),(1557,1089994819513213129),(1558,1634898480936575074),(1559,13651113095330338922551),(1560,113811198722191),(1561,1121523865061097589),(1562,1103514961828012178),(1563,118760544723082),(1564,9799065738),(1565,9150670557827942441133),(1566,96768432914478),(1567,12013617286),(1568,70730204160225930347012234),(1569,8633913992245169840270),(1570,1008894837888614544),(1571,114852675792886373519163437),(1572,87421443260554),(1573,936862534161784971),(1574,8523413684433464967302),(1575,127008761307302),(1576,986376289995858059),(1577,127007821758663),(1578,8523413689381267292294),(1579,86446239585456102966550542),(1580,11437499272096421175334),(1581,936862535705018507),(1582,9187577545776375971992),(1583,127008760782983),(1584,113808983597131),(1585,9298244509316563935374),(1586,1121528813870399654),(1587,11585118260682304167978),(1588,8302030247448095752349),(1589,71333560143779537324466315),(1590,1121528814205796553),(1591,927828394320977935),(1592,111225898279992691517685777),(1593,69519950035413761118060678),(1594,623997044361407779714067169424),(1595,123155906691105),(1596,8264843959344266731547),(1597,67707520536664406315245599),(1598,12322934001327489499150),(1599,13577731441903123890273),(1600,113260301246479),(1601,75264635254997872939532440),(1602,56826413423925238221193362),(1603,102811518492747),(1604,27717009470),(1605,2072634),(1606,1990714),(1607,37783101309046415067316241),(1608,626472622171585121259710218448),(1609,9150566928848098377817),(1610,1085495068646342832),(1611,2072682),(1612,12483739711),(1613,8265123232005697019962),(1614,4464548963385447268384),(1615,12322906976431257542726),(1616,1040455770549117063),(1617,12550660251),(1618,100617059385479),(1619,6936818044912748806298),(1620,788210208870621318),(1621,96217066512527),(1622,127558852501670),(1623,123709286916241),(1624,96768768458887),(1625,11812593799),(1626,1085466478122492072),(1627,132503232192687),(1628,1062978720112394410),(1629,9187577558973266985127),(1630,623997044361407791257462669479),(1631,130304208887976),(1632,623997044324487282064853745838),(1633,13577348635934797389872),(1634,1121528814205984944),(1635,1085491220020134100),(1636,9335174027362191507637),(1637,4612194984015730008106),(1638,12765628834750780792858),(1639,132505379938449),(1640,63145347830456800377835441619514777626),(1641,599232500292505204447992463560),(1642,131957033476281),(1643,13355929156955920621615),(1644,9298140884736309698590),(1645,1121523315976298665),(1646,321263112565330333312722423503567937839244),(1647,1013423729169260689),(1648,9335151509361906786461),(1649,1117024664621293736),(1650,70428415436174596618125454),(1651,1080981022584717456),(1652,72543851202621599353782416),(1653,1103483076057931942),(1654,1049465171511754958),(1655,96768768655499),(1656,8929061902373466046630),(1657,626471413208890032881357258924),(1658,1085491218744606873),(1659,8892344068353730928655),(1660,8929075413172348158118),(1661,74962256293718159898493070),(1662,23575750664013640577925126),(1663,316950431165883833704062992415),(1664,9335137995266167873743),(1665,1121528814205788361),(1666,8892375602350840471697),(1667,13208386729564038815782),(1668,128106460790951),(1669,7707939643711617773674649356976188),(1670,7600761199081552486428),(1671,130305752514731),(1672,623996742093032377854448730280),(1673,96768767614991),(1674,100617059295375),(1675,13356577678601401155626),(1676,87421711769690),(1677,85768416796697),(1678,788217906391654539),(1679,1013424278857842825),(1680,8265069165717538734161),(1681,114363102257287),(1682,1058459725509836934),(1683,13355924648408021327914),(1684,138544975421531),(1685,62871780364736984255660168),(1686,123709890961565),(1687,842273747646120104),(1688,1135041812513841332),(1689,623997044361362747566083997876),(1690,623997044361407791259945992392),(1691,1049457472648306826),(1692,6899906541816393212058),(1693,1269903),(1694,833259400894595135),(1695,111225787599529898527817745),(1696,8855148803289835233310),(1697,9298262511619103187123),(1698,6899906541816393212043),(1699,1040432681274720431),(1700,38688983814330319892619278),(1701,9298280542513306992820),(1702,11585037196439035723823),(1703,1135041812513587335),(1704,20554675177068776597274914710526146276999111073862),(1705,981870484633411611),(1706,38689205305889983759122461),(1707,1292596872448065586),(1708,8265123242997524987979),(1709,7600842271573506768928),(1710,1139534415280013472),(1711,4722884429816101527578),(1712,5801348568476083368658189708288032),(1713,702645114417979425),(1714,38690090848697359949873208),(1715,711654509138894875),(1716,6862891406993494630427),(1717,38690238436166247341850686),(1718,106390084321065885076029457),(1719,1819518574713471015),(1720,1121498024188821643),(1721,134705208270977),(1722,1135043461982863577),(1723,10603716655),(1724,131951059410991),(1725,1139543210835968173),(1726,109412398870107956040917039),(1727,1085463728873529489),(1728,5111781311527983705351631355232316),(1729,6936696433977169379421),(1730,10552519480646496944159),(1731,1837537373954220104),(1732,222109000056931),(1733,788217906391629969),(1734,1914089222441812010),(1735,1121528813467541680),(1736,932341891634380939),(1737,87421711687819),(1738,8929264587446643253417),(1739,986402681496125579),(1740,4462595626923232900505789285925004),(1741,708167595791243862386629935135),(1742,1121530462734844057),(1743,623997044324487282614945054891),(1744,38689795628726339617931296),(1745,1013428677307007121),(1746,8892344072205310877849),(1747,10551893428620440633375),(1748,9187573055923462873297),(1749,37782510941179011878092831),(1750,1562783157705760794),(1751,1049465169229701263),(1752,61358815097584658407489565),(1753,921139219441970303187357696050),(1754,8486515705333084176584),(1755,1121528813467697312),(1756,8301994203254759858316),(1757,123709823328401),(1758,14314948153214964662301),(1759,792726998207307791),(1760,616567590700036565774213185736),(1761,1121529912375025817),(1762,8633778846318163615771),(1763,1121528813869989997),(1764,9187491980133442781341),(1765,1121520016233332893),(1766,1139543212782420168),(1767,9335174032310597722319),(1768,1139543212648169648),(1769,1085491220019667089),(1770,8486484144393913065499),(1771,72845455256526777952116878),(1772,1040432681274704047),(1773,1139544861981777981),(1774,123705863954460),(1775,103916131229862),(1776,8929061902373466005673),(1777,1121520017038999712),(1778,9298140851200600817696),(1779,932341341543014539),(1780,1121528813870096557),(1781,1121528813467697266),(1782,5756032695184325312527),(1783,9298262516566905512115),(1784,79167052046361),(1785,596749970715936040035852312712),(1786,1049465170840576134),(1787,1121528812259319953),(1788,842269349196734606),(1789,94909975052706117683920943),(1790,824254950418817166),(1791,1139547609419391129),(1792,8855419025868774957083),(1793,200662080110598),(1794,2535566147130843135409465820684302),(1796,9039994594235728462031),(1797,1121528813870317752),(1799,833266547921584281),(1800,6493974569610130817105),(1801,606655908033303576105819775112),(1802,72845418363038630533013646),(1803,1139547609419653304),(1805,66196547657538609962229900),(1806,136905372278937),(1807,62870046285209169762017416),(1808,623997043402050974995499638963),(1810,9298194897145512566875),(1811,1121498023584923801),(1813,7674566190327541407759),(1814,9298212975316300472413),(1815,9187573055923462537397),(1816,1824007880823758854),(1817,1013430326843285711),(1818,614091105900292572028834799814),(1819,9335174030110903369933),(1820,98967926169768),(1821,108203104088588605979025455),(1823,7600896314764337471503),(1826,1288082823701585949),(1827,8855148809893817745441),(1828,127558852591655),(1829,1085468127255675049),(1831,1139534415615615175),(1832,6862837345655286128655),(1833,133596770328651),(1836,9298140900131283918875),(1837,8117414155483744403483),(1839,136904298856608),(1841,515043206896254624415253381260),(1842,8117553796212875042955),(1845,1040450825162973326),(1849,1103508916796039375),(1851,1040455771018895529),(1852,123709554401361),(1853,594281947880267333963476230187),(1854,716158662213771398),(1859,1062978719843696715),(1860,1085491220019675289),(1861,74962256293718160435437736),(1862,15975362285431414972430),(1863,1040445326933450891),(1864,1013430876934234265),(1866,616566985868164852638689968280),(1867,626472924513770026206316077244),(1868,69520134529876093897367686),(1869,70730204160229230425260170),(1870,118761350373577),(1871,136904298954912),(1872,75264598474121708249399496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11046a8810b0a2d 0x35464a184290afa 0x44c35686a90a21 0x2de42aa8db10216) (w 0xe8c45e88611aa2 0x37042d685c1086e 0x250c0d380310fda 0x230c27280570afa)) (q (w 0xc645c8deb0a36 0xc423c846d1d41 0x9b40f040319186 0x11e46c78c6d043e) (w 0x172c34a869d0ce2 0x230c018876309ea 0x172c4d440319bd6 0x19b427284f58d2a))) (q (q (w 0x230c6f580310a23 0x19c627286988cdb 0x15da00cc0190411 0x2b414b47ed8ec6) (w 0x14626a8c20919de 0x36bc14a4db1892a 0x248c6b44daf8526 0x13f42aa4d698332)) (q (w 0x1e40ce44fd998e 0xca4012811a9b83 0x46e1f689a2804b 0x2b7470583031a61) (w 0x381e02c81889bd7 0x2fda706c537168d 0x13643bb4bf78a72 0xc0c19f44d589aa)))) (q (q (q (w 0x38661d1843289b3 0x1cf2711cbfb09a9 0x32b239ec3e7046a 0x25be2e086b112de) (w 0x87c2c785e91989 0x38da2f4c33f1d2a 0x37644474e2988e6 0x1a6271bc29b0542)) (q (w 0x16aa71ec33319d6 0xfdc53d4e418b1e 0x393604884429c87 0x395658d8a110af9) (w 0x1a7434c85cb1731 0x395e04484329733 0x15b20bfc61902fd 0x1a7272ec4490a3e))) (q (q (w 0x14c53d4e618996 0x39a62658e3c9ccf 0x66a736c9f50865 0x87c6f04e6f826a) (w 0xccc6758b3a9ce3 0x129c06986d69ceb 0x3a06138818c9cff 0x2b72610c6171841)) (q (w 0x9b41e74e838cea 0x18346624e8595e2 0x206c66782b69d27 0x24340984ea18a96) (w 0x3040c84ea38312 0x3a96391872a8183 0x2746044ea7833e 0x387e0488e1e9d53))))) (q (q (q (q (w 0x19c0c4812d019d 0x3ab62fb86d49d57 0x2ad21ecc3d90069 0xa844884eaf846a) (w 0x10b2488c1931aee 0x23c6fc4ab19562 0x3ace39181969d63 0x20ca75ac1af1095)) (q (w 0x30642224eb788ae 0x40e1c681029833 0x8c06984a90dad 0x1944326862f0826) (w 0x1f8c0cb80b5016e 0x277c391870d146e 0x6bc36c878b0f06 0x8c64384308047))) (q (q (w 0x115c0d78583004e 0x39dc0388833117a 0xa4c14c829b0556 0x22dc01b81f510f2) (w 0x91c72588c11bce 0x256c4ff838d114a 0x212c08188bf0b1e 0xafc08a81070016)) (q (w 0x2d2c461810d0642 0x27fc1c688a503ea 0x1e4419402392b6 0x2304391881d032e) (w 0x21e457e899b0f3a 0x27fc1c688a5048e 0x9c1bb88c6804f 0x9e1c688a506ca)))) (q (q (q (w 0xe9c12c848f0e6d 0x167469385e10ca2 0x1e5c49d8a51143a 0x22f40f18afd0f32) (w 0x57c4fe829910c2 0x256c6bb88790092 0xe344528247006e 0x20ca05ac3e713fe)) (q (w 0x266c0d588c1103a 0x35144308137004e 0xd8c1b28a5503c2 0x256c43c8299063e) (w 0x27fc1c688a5048e 0x6ac759879c804f 0x230205bc13715fa 0xa6c1548377902e))) (q (q (w 0xde41b1831f0526 0x2dc4308d4503c2 0x9c038808f1066 0x1acc46388b9016a) (w 0x8c4ad88790d4e 0x27fc1c688a5048e 0x1d2c0f040279186 0xe344528d4502be)) (q (w 0x20cc03c80b6816b 0x294442288c1103a 0x322a209cafd0f32 0x104c402459d871a) (w 0x2d4430859d118e 0x256c43c8027057e 0xe3445282470046 0xddc45c402793fe)))))) (q (q (q (q (q (w 0x1acc41982a9118e 0x1c40478d2f0d4e 0x37644fe83210536 0x9c2c188bd03fe) (w 0x2294123802312b6 0x9e46189ff071a 0x9c1bbc6b1117d 0x143a013c38d114a)) (q (w 0x3232209c6511642 0x256a013c027071a 0x9e013870d8fe6 0x32f21fac46d07e9) (w 0x2c2c4628cbb060e 0xd9446388c31182 0xd8a3a5c8bd03c6 0x23043a5896900a2))) (q (q (w 0x231c0f1838d114a 0x1d2e45e88c30b06 0x132c45d869d00d1 0x2a6c2228ce508da) (w 0x1d2c00286d900a2 0x167435888bf0d5a 0x256c4fe831f0046 0x284505829b0532)) (q (w 0x27fc1c688a5048e 0x1e5e01388b70e1a 0x1be220806f00a9 0x2ea42d686971189) (w 0x1e4c49d88110b32 0x1bc1ef850d0f32 0x1e5c1b18365060e 0x1d2c40e82a903c2)))) (q (q (q (w 0x22e42c181370a4a 0x22fc35686b31186 0x2d446388610d62 0x78c18f88bd0b3a) (w 0x28414d829913fa 0x229438682471416 0x256c4ff8879071a 0x8e01388b70046)) (q (w 0x20ca013c65d118d 0x23c43088b7016e 0x27fc43c80b50142 0xc6c2ce88c700e2) (w 0x2c92037c02312b6 0x2c06d836305fe 0xa4c35988b900de 0x22946528d3d0532))) (q (q (w 0xc6c18e89ff071a 0x40c45f802312b6 0x1be12387f28047 0x27fc1c688a50046) (w 0x14946ee402392b6 0x10c205ac5211176 0x30c24340b78f02 0xe3465188a48207)) (q (w 0x44c385459d8046 0x1c3608980228e17 0x8a3a5c38d14f1 0x18e42bb4793945e) (w 0xaf410484b30b46 0xa6452b858f0942 0xd8c356829514aa 0x1e4c26484cd048e))))) (q (q (q (q (w 0x714088810b0346 0x1c2c2ce86b10e96 0x229438689d90046 0x111c5474797871a) (w 0x16841f381751562 0x251c26788b70746 0x2fc440884d113be 0x2cec462875b1752)) (q (w 0xaf410480b5060e 0x295c46188c70716 0xd9414a8a550532 0x91c1b186ad0d4e) (w 0x3f408881a30f26 0x22e40e281c30382 0x167435888bf0e96 0x1c344ec80230e16))) (q (q (w 0x5d63cb838d114a 0x1ddc0bd80250df1 0x176c2ff83c70a1a 0x122c343868906e2) (w 0x200c3268ba90d7e 0x1e6c51b89c11622 0x1d5c3a889b30e1e 0x23143ad865d0626)) (q (w 0xb9c05a82bd1676 0x22fc0f1820903be 0x230c61a82e3118e 0x1ac414a829914ae) (w 0x3f436c86ad0d4e 0x20cc0e08861034e 0x22540e1884b038a 0x44415f874b1172)))) (q (q (q (w 0x91c38581a30216 0x2294011817501c6 0x9638689d9071a 0x69c462875b1241) (w 0xe3445280230e16 0x5d642580251176 0x30c3d68e4d116d 0x230415e85ad1a12)) (q (w 0x14840ba8b3b0d2e 0x22e414d820903be 0x230c61a82e3118e 0x1acc14a829914ae) (w 0x276412386ad0d4e 0x42c08081a301c6 0x69c07e81130222 0xe3445280230e16))) (q (q (w 0x75a071c0251176 0x9a406181e106ea 0x379c5058c4b06c6 0x16740808793048e) (w 0xe34452870b116e 0x38c08989d9004a 0x2d457d40fd8046 0x69c0c986d90072)) (q (w 0x22fc07e80251176 0x6fc41981790d62 0x8c1c688a50e16 0x25c38488328073) (w 0x3f401288bb00e2 0xe443086b1117e 0x44c4ec86b31172 0x25e1c688a50046))))))) (q (q (q (q (q (q (w 0xa64463878f0411 0x2304353836514ae 0x75c123881d06c6 0x25c08881010f26) (w 0x22e401c88610a46 0x1c2c35888bf0d66 0x9445d838d114a 0x8c071811313b2)) (q (w 0x8c38581a101fa 0x395a011c38d114a 0x1e421840258746 0x25e5c688c28073) (w 0x2b72071c7950a1d 0x2e3207ec5c116be 0x380c30341759276 0x27e4272899082f7))) (q (q (w 0xdc6142888e8627 0xe2e3c587230335 0x36fc00e8a8d0d69 0x1c42f6888f052e) (w 0x11fc41980310c8a 0x126424a846d116e 0x1c1425a86950c72 0x1f34189899113f2)) (q (w 0xe9c0f387368b3b 0xf412c80d105da 0x19442cb8599148a 0x143c69385e10c96) (w 0x279452f8a371012 0xf9c2c187830f0a 0x3442ce843081a3 0x22dc22385d907ce)))) (q (q (q (w 0x125445c8489117a 0x2ba425a86950b5a 0x11b4018864516ba 0x26444fc87cd0e0a) (w 0x44c69b40d18626 0x223c43c824b052e 0x1c42f680791b7e 0x18e445b847f1066)) (q (w 0x1c1457484b50d2a 0xc43228b5d08da 0x27e43e689910626 0xa5a0f3c0d1117e) (w 0x28c18c824b1a6e 0x10c41158e868147 0x1d544d68787050e 0x28c44781ed18b2))) (q (q (w 0x111c36c8113112a 0xc8c24c88bd116e 0x229434a86391732 0x2ba425a8ab30d62) (w 0x11b42c684730e0a 0xc4c018864516ba 0x22fc4fc87cd1322 0xf82051c1e701a2)) (q (w 0x32e41158357059a 0xe941d3850f07be 0x1c6c4fb899713ca 0x28c43c83910292) (w 0x22fc35888a503ce 0x12d445c8ab301a2 0x22f45748489092a 0xc43228b5d0db2))))) (q (q (q (q (w 0x20cc22389910626 0x128c23688b708fe 0x69c4fc87cd0e0a 0x1e47368dc08147) (w 0x44c2f440d18db2 0x48c1d180d110f2 0x37ac7058679099e 0x19140d380a315ba)) (q (w 0x111c4c883130062 0x22dc23f88330e0a 0x28e4fc87cd08da 0x28c58d8b5b15bd) (w 0x19145ae846d0e0a 0x264418989f90062 0x312c44740a38f9a 0x22543ae800b01a3))) (q (q (w 0x16b445e81130216 0x10dc1d1894309f6 0x19145ae8b5b1b6a 0x1a6419187cd0062) (w 0x27e40518577097e 0x36d20f3c3131322 0x2d742bb8b5b174e 0x27e43e680310c8a)) (q (w 0xbb605189910626 0x173408683331be6 0x36d421b822509f6 0x48c0f381cf16b6) (w 0x15dc25f86990afa 0x19145ae80a317fe 0x1f344c883130062 0xabc695447393f2)))) (q (q (q (w 0x77c6b8888f00da 0x11cc44a833f0eba 0xc8c11281e7039e 0xe7c25f86990246) (w 0x16b445e8bff0afa 0x10dc1d184fb0b9a 0x19145ae8b5b1b6a 0x15dc3e689910062)) (q (w 0x1b618989f90146 0xcec51180a9039d 0x2aa0f3c0bb03be 0xcfc0f08da50552) (w 0x73a0f3c0bb03ce 0x77c15a80a901f6 0x89605d86990cfe 0x79c19c8113039d))) (q (q (w 0x110405d82ed044a 0x1b427e83a116f2 0x250c2be8bff0ec6 0x13ec2e68b5b1b6a) (w 0x19145ae80a30aee 0x264418989f90062 0x48c5b041e78f9a 0x2840e782b503be)) (q (w 0x110405d81e7013e 0x1b41d084fd16f2 0x1d8c27d8db50b9a 0x15f42bb8bff16b6) (w 0x19141898b5d0146 0x27e43e689910062 0x109a036c6c90063 0xc400583f10d92)))))) (q (q (q (q (q (w 0x1cfc43c40a39286 0x2294542883303cf 0x11041f688b90d4e 0x31dc05180090156) (w 0x223c4a1829b0d6e 0x28e13580310552 0x145c54d83f100a9 0x28c08584290016)) (q (w 0xe840f0826304d6 0x173431a8d731286 0x1a7434c8a410b96 0x2ab2051c03113d6) (w 0x2f344e383ad1a4a 0x14dc2a289a91856 0x27ec2368a691286 0x30ac4d442258062))) (q (q (w 0xbb653485370a22 0x185c34a8d7303c1 0xc4e0188d030b96 0x202445e8097117d) (w 0x217443c8c570e3a 0x153403880a90746 0x312c36a8c11136a 0x229435186a50412)) (q (w 0x784353833305fe 0x16b45d889431446 0xe8430a863b0d22 0xc4176821f0626) (w 0x25e11280a31482 0x31dc41981e7117d 0x229445c81f303cf 0x1a9c44786a30d4a)))) (q (q (q (w 0xa6c04b81df0552 0x28c01882ed043e 0x25e01886a1044a 0x190431f85cb1b99) (w 0xc41128a41012e 0x110c58b843c812f 0x28e26780df1286 0x28a0f9c8a71175)) (q (w 0x15dc72781f302e6 0xc404b81f302e6 0x31740ef8cf2812f 0x1f3c2c78859067e) (w 0x1a640918947092e 0x2e4c0f989a10cea 0xc435188530062 0xfb635180308147))) (q (q (w 0x3ba21bc6cf0061 0x3be262811f01aa 0x22fc46187c91129 0x11ce447811f917a) (w 0xc8c19f810518e6 0x153a25fc8a503c2 0x22fc43c8523046a 0xa4c44788bb10c2)) (q (w 0x126425f8113063a 0x22e421b80ef0912 0x9a413286a5114a 0x78430b8ce106f6) (w 0x18941ce836505fe 0x1a643e782ed0d02 0x3a0c1f686a10cea 0xc404b80a3044a))))) (q (q (q (q (w 0x23b43e4889881df 0x11ca21bc8e711d2 0xccc005820919de 0x1a9c0f08943114a) (w 0x1b5430b86350c66 0x1a0431284990966 0x1a6419187cf0d2a 0x3a0c1f686a10cea)) (q (w 0x126601880a3044a 0x22542c18a47177d 0x322c45e88bf1186 0xc8c34a85ad0062) (w 0x2b3c38e44bf8d32 0x29cc4308e450b06 0x22ec45e88bf1186 0x185c67086a7114a))) (q (q (w 0xe8c25f833303c2 0x1a840778499099e 0x1f3c34c85ad07da 0xbb433a8e830d2a) (w 0x25c1ce80a3044a 0xca45a640978062 0x95c177848b0cd6 0xd5c328864d177e)) (q (w 0x265c51b898f14b6 0x160c164871b0e3a 0x22e446181491246 0x1adc44a86a50d42) (w 0x30fa051c8790062 0x25144b28321002e 0x165c2cc83a303c6 0x3bc5d587c281df)))) (q (q (q (w 0x1a8445c88c30b06 0x1a4c2d688790d4a 0x2ec445e863b0146 0x7cc26f8a410062) (w 0x22fc276884b16ae 0x1a0404b84e518ee 0x3be2658c168147 0x1b5420b84cb0879)) (q (w 0x173407782b51842 0x18fc31d80a30d1e 0xc45ab8a410c2a 0x25c27281f309be) (w 0x3be35380308147 0x3bc45286a30145 0x1a8472040a38062 0x276c36a4225851a))) (q (q (w 0xad435081df1842 0x18ec2e2822505db 0x39ac1f786150c7e 0x209c4d483a10766) (w 0x214c23684dd09c6 0xc404b80a313f6 0x185c13286d4812f 0xfbe19e8e268147)) (q (w 0x2c7a25fc5cd176d 0x11ca27ec0311842 0x86e19188a50436 0x11ce6b9833b0d3d) (w 0x14464fd84bf09f9 0x4fc0a48ddd10f1 0xc4176863e8a9f 0xbb6429863b0b8a)))))))) (q (q (q (q (q (q (q (w 0x163646e8d4d1b89 0x185431f80bb1cd5 0x11bc0f9459d873e 0x110a2edc09708e2) (w 0x2ee31f8b350176 0x7cc2f4c4e510a5 0x1a541e68aac8d13 0x15dc36485451352)) (q (w 0x1a8c42981f30d12 0x1a262ed80310d4a 0x2ee6d180bb1351 0x1a641998323023d) (w 0x22940f0868115e2 0xabc44780bb13f6 0x18fc31d82230562 0x1a9c04b86cb0d92))) (q (q (w 0x176c01886a10d46 0x1b5205dc6890c4a 0x7846b986990a22 0x37dc018863f0562) (w 0x176c05d857713f6 0x1312288c689012e 0xe8434c83010932 0x185436686c703c2)) (q (w 0x37dc18985110c2e 0x25c05d857713f6 0x2ee34485db0062 0x1a244fd803117b2) (w 0x1c41d189448627 0x1d1440489250b2e 0x110224cc7d70fa2 0x179c1ef84270172)))) (q (q (q (w 0x2b345ab839f0932 0x1b542c1823505f2 0x1a4c45e81e1111e 0xac415785ad0d1e) (w 0x18fc31d8af10536 0x22fc4618df70626 0x1a9c04b89fb114a 0x176c01886a10d46)) (q (w 0x2ea05cc0bb0d12 0x2e434480311a02 0xbe42ce8a9885f3 0x1a8c04b80b90af6) (w 0x1a242ed80310d4a 0x6a44b640b98176 0x21e46b3823509da 0x22e444780710132))) (q (q (w 0x11044fd88a5117e 0x26a440d829b055e 0x257405c8a111502 0x1a8c35286890176) (w 0x1b6404b85db0d4e 0x1e6c66640978062 0x2ee04b88b68173 0x15943b884511071)) (q (w 0xd3c666850f094e 0x1db40f082e71b66 0x223c3ed82af0552 0x349c11882350c0e) (w 0x1e6c52f8a37193e 0x165c3e087bb1316 0x27ec34080310d6e 0x2ec1f381f30c4a))))) (q (q (q (q (w 0xb3420942f98b06 0x8c40bd42cd891e 0x376c666417b8472 0x1c0c3cd831386aa) (w 0x5ec69387d70faa 0xd3e1f386b7059a 0x1f4c50e84af0c95 0x2734693848b0fa2)) (q (w 0x5340a586eb02f6 0xbe41d283a7069e 0x7cc31280310d6e 0x298a17cc5830176) (w 0x2874281877f095e 0xc4a1a7c5e10fa2 0xb320a6c14d0472 0xd3c284414b8296))) (q (q (w 0x1ffc3bb848b0a1e 0xe940a6814b0dee 0x1e6c2cc85970026 0x1f443ea87031012) (w 0x173417c85e10fae 0x18fc31d85ad0d1e 0x160c5ab84050c2a 0x1a040f980310d6e)) (q (w 0x4e05d83e713f6 0x4c0a6c6a11185 0x22fc35280311172 0xc435188bd0062) (w 0x8e607788a48027 0x2f6457840138026 0x7cc4fd80310026 0xb3635080308027)))) (q (q (q (w 0x22e217cc0970bd9 0x1a8c35288bf0e7a 0xc4e05d80310db2 0xa6c22380ef114a) (w 0x137c667434f8026 0x4c0f989fb080b 0x114635280308827 0x126636a868f12cd)) (q (w 0x8d42188bdf0bcd 0x1a8c45f858307ce 0x1a9c05d8031114a 0x331445e84511172) (w 0x120c350841d1186 0x25c018834f0826 0xf4422381f313f6 0x101417c434f8026))) (q (q (w 0x4c0f989fb069e 0x1016351858e869f 0x331466d8cc91969 0x7cc4fd80310b82) (w 0xab466481e0895f 0x27ec01886390552 0x1e242cc451183e6 0xa4c03881e30862)) (q (w 0x28e0518a550acb 0x33ba2b2c5650529 0x8ac1298d27185a 0x22e41f380a30aca) (w 0x3bc45f86a50b06 0x18f42d6868f0d46 0x12bc45e85110932 0x1a8420e88c3080a)))))) (q (q (q (q (q (w 0xd3c44784130906 0x4c223890d07a2 0xc44fd81f30176 0x344c2184013812e) (w 0x1f54404898b0b32 0xf9c2c18d270fa2 0x28c11585648147 0x4a051c3e70b06)) (q (w 0x27c401840ef89ba 0x4c2ba862508f2 0x2244b6434f81de 0x8d41768dd310f2) (w 0x25c45b86d904ee 0x1a8c45f86a7114a 0xa6c009857b034e 0xbb61a780310c7e))) (q (q (w 0x377c36a830319d5 0x9641aa440583fe 0x132c2d5425f84be 0x104e164894903c6) (w 0x1a2c4058759177d 0x104c1b286d50cb6 0x134401888c5112a 0x18ec2d6875b114a)) (q (w 0x78420284e7069e 0x88c176888f0552 0xc4353863f0c76 0x15ec2a78013069e) (w 0x4c3fa85450c2a 0x22e435388a5069e 0x163c64880310d4a 0x3bc1a780310d46)))) (q (q (q (w 0x4c27280131186 0x4e00985e9059a 0x3be2a481cb0af1 0xf34176c6c90d29) (w 0x26a42a08057136a 0x7cc00980970062 0x101642984ff069f 0x1e1c64f83ed117d)) (q (w 0x133c1d181990e3e 0x69c2bb84470db2 0x7cc00984050af2 0xfb454b4413826e) (w 0x12246d684ff012e 0x69c36c81370826 0x7cc00984050af2 0x120e1f38c968827))) (q (q (w 0x230401886d912c6 0x21840e58833034e 0x4c20285790826 0x524645440583e6) (w 0x22e2202c031080a 0x1016202841388a2 0x68c0d080550015 0x8ac2448ab70216)) (q (w 0x1c0c4f283570a1e 0xf9c64f878b0f06 0x4fc16486a3117e 0x111c45c8031114a) (w 0xe8c46181c110c2 0x2d1c1d0841f136a 0x15e40e28ce708a2 0x15dc04b840510f2))))) (q (q (q (q (w 0x1a84353801303e6 0xd3a0d0c8950062 0x6821a7c85308a2 0x101443c834f0226) (w 0x71459e8d5c8343 0xc43518386869f 0xd5e0d0809708a2 0x2d1a1c3c0571185)) (q (w 0xe841e989ed08a2 0x25c67381a1082a 0x15dc2028879069e 0x214c00981f306ae) (w 0x1b4421741a18062 0x15240e0857883e7 0x1016676869486af 0x2b545a9442f95ba))) (q (q (w 0x331c56085c1095e 0x19d436386c9166a 0x133c04b8031085e 0x39e466644998026) (w 0x1d5c3c3879b193e 0x22fc3ad8bbf0eaa 0x12644fd8895114a 0x133c08083a30226)) (q (w 0xc435386a30b1e 0x191424481a10026 0x15964c48d5c895f 0x27ec2b2854f0471) (w 0x15d60d080130062 0x1c14663869103e5 0x19d433b801313d6 0xc44f58c830062)))) (q (q (q (w 0x1b421741f38026 0x1262036c013012e 0x44c01886a30b1e 0x68432284af0aea) (w 0x53401844998912 0xbb224cc499095f 0x104a2bac9a90b96 0x4c34a44138932)) (q (w 0x27ec00982ec8933 0x333c17c459d8062 0x229445f86750e7a 0x223c35386a30d2a) (w 0x18f4223829b0a22 0xc436c859d0c76 0x22e44fd81a10026 0x44c08f459d88a2))) (q (q (w 0x111c31c80a3111e 0x2e6436a832309fa 0x22fc669839f0cea 0x25c35386a3114a) (w 0x22e434086250026 0x17342e585ad08a2 0x6842ce85c1117a 0xc44fd86a11186)) (q (w 0x13f633a8cd2823f 0x47c259805719a5 0x25c2ce85cb0b82 0x11444fd81a10026) (w 0x143c1d38e30823f 0x20243cd87fd0b2e 0x298c3e887d50cd6 0xb3446185830bc2))))))) (q (q (q (q (q (q (w 0x128c17386a7114a 0x17041d081e1117a 0x1adc2d685cb0b9a 0x27ec34081a10062) (w 0x298a2cec8bf07ce 0x230c1f385830df6 0xc44fd801313da 0x3a0c62985a28bb7)) (q (w 0x27b42c785db117a 0x185430488bf0b3a 0xc408f85f70c2e 0x27ec20981a10026) (w 0x2b7208fc4511172 0x1cf411c45db8d8e 0xa6c22388b9117e 0x784154888f05f2))) (q (q (w 0x19dc2e0869d043e 0x333c36c8cc515ba 0x3a0c22885db15e2 0x684009803113f6) (w 0x18ea11cc0310d46 0x8e4009809719da 0x33b22edc1a1023e 0xc4a2f4c013012e)) (q (w 0x19d44478b5505f2 0x1a5414d851103c2 0x22942f4863d1992 0x68400980310d4e) (w 0x8e42ed844713f6 0x86c34e42f9823e 0x1a0400980310d4e 0xbe42e6860513f6)))) (q (q (q (w 0x8e41f686250026 0x6844fd84af0c8a 0x6844fd811f00da 0x298c32d842e80db) (w 0x182445f83e70b06 0x8e445e806d0bee 0x114445c811f095e 0x4c04b803113f6)) (q (w 0x2a72036c4130342 0x331a08fc5cb0c66 0x4c0d0811f17ba 0x47c5b8806d0062) (w 0xc400981a100da 0x1b245b88cc6823f 0xc400981a100da 0x2bc210dc0130d2a))) (q (q (w 0x44c0f942398e0a 0x159436a81c305fe 0x27a42e586991352 0x684036811f0436) (w 0x2efa08fc0310026 0x1d6408988950eb6 0x153c1f3850f0f3a 0x229445f88b91186)) (q (w 0x1a9c35186a50d42 0x1b408f85650386 0x68400980310826 0x25c43518b2280db) (w 0x21e435b86d90a36 0x15940d3856300da 0xc400981a113f6 0x1e1c2418430823f))))) (q (q (q (q (w 0x22e461281f38e3e 0xc42b281a70db2 0x111c036887900f2 0x27ec0d080130aee) (w 0x218403c811f0d4a 0x72403688791066 0x4c0d08565039a 0x47a10dc9fb0062)) (q (w 0xf34682888f0112 0x26a402b81cf136a 0x25c29b85410a92 0x27ec2b2806d10f2) (w 0x86c01880130342 0x21e40f98390823f 0x1a9c4528447034e 0x4c2bb856500da))) (q (q (w 0xc40d089fb023e 0x11fc419807910ae 0x1b443c811f0aee 0xc400981a113f6) (w 0x7ce1c58430823f 0x21e403c86a31079 0x230a10dc57708fe 0x22fc24b85ad0146)) (q (w 0x1a8c2178695117a 0x111c66786751d06 0x47c00980970062 0x167217cc1a1055e) (w 0x17dc30b86150912 0x190431f8dd119da 0x4c04b8031079e 0xabc17c811f0342)))) (q (q (q (w 0x22403c888f1066 0x1b40d088791172 0x16b431c80a285f3 0x19d474186951076) (w 0x21e403c88370e0a 0x111c23f8cf7111e 0x19b42ba85770436 0x684009803105f2)) (q (w 0xc4352811f00da 0x86e6b986948147 0x27b456a8b750b1d 0x27d421a42f98b9a) (w 0x22e445f83e7033a 0x1f3c33a89b50746 0x114405186d916ea 0x17344f6806d10f2))) (q (q (w 0xc408f80130342 0x68470e85428627 0x1594189811f00da 0x4c0188313034e) (w 0x159401843138342 0xe2e0d381a10026 0x78430b82b10c79 0x4c018847307db)) (q (w 0x31dc189811f0342 0x104e036838b0a86 0x185c670867516a9 0x10bc6ff81e0885f) (w 0x21742a184130b96 0x4c018838b18ee 0xc4c08f806d0342 0x1c6c2c18b028717)))))) (q (q (q (q (q (w 0xf9c1c888c30bee 0x22fc45286a10daa 0x35cc35186a706fe 0x10bc45e841383c2) (w 0x68401885cb0b82 0xe2c18980a3023e 0x114445c806d10f2 0x86e009821a88e7)) (q (w 0x684018847307da 0x223a1f6c313023e 0x229414d851103ce 0x1a8c353863b0c7a) (w 0xc410d81e10c2e 0xc4c08f806d0342 0x79e1f684511172 0x338435084fd19d9))) (q (q (w 0x4c04b80310c2e 0x79c2e085cb08a2 0x22f4209811f0342 0x68401881e70b82) (w 0xe2c18980a3023e 0x114445c806d10f2 0x179c3cf817a812f 0x297c1d3814b0bc2)) (q (w 0x1c6c0a789830b06 0xb3462b81491186 0x1a9c45f88a507ce 0xc435b86d90d46) (w 0x21e41c580a30c4a 0x25c22888b900da 0x47c0d085c1117a 0x22e409b88608297)))) (q (q (q (w 0x27b45c0898282f7 0xc408f80130296 0x28c228809702f6 0x1b6403688790716) (w 0xc434a86750906 0x114445c811f0026 0x126408f40978296 0x5ec0a78c968297)) (q (w 0x1b640a585cb1036 0x28c08f81a10062 0x22e403688790716 0x28e04b851b08a2) (w 0xc405186c9012d 0x28e17f89ea812f 0x52e0a480e30721 0x3a5a0bdce830471))) (q (q (w 0x13d433b85770146 0x68404b811f0cee 0x31b2051c0310026 0x185c2b289a90ae6) (w 0x25c18980a303c2 0xc400981a1023e 0x73c0918d9c83cf 0x11fc23c867519c2)) (q (w 0x185c0f38577198e 0x25c2b280a303c2 0x684036811f0626 0x4e05d80130062) (w 0x22dc5208e8503c1 0x2b7474182f90cee 0x185c25f8b768063 0x1b631d869d0d2a))))) (q (q (q (q (w 0x173404bc61703c1 0x17340f040a380da 0x6f434c40bb80da 0xfc408983a10cea) (w 0x66a08fc09f0882 0x257c64541a180ee 0x22fc03b86dd135a 0x223c08f88791066)) (q (w 0x172c009800b0046 0xac414d806d0b9a 0x18fc05d86a30552 0x2494452411f8146) (w 0x173407d833e83cf 0x31dc6cd88788437 0x1a9410d89eb0216 0x276444788250e42))) (q (q (w 0xac4154811f021a 0x28c31f80bb00da 0x2282051c6a70026 0x166c2cb81ed0b06) (w 0x2ee2cd81ed113a 0x2ab2051c9430145 0xc0435286cb14b2 0x18242e586150742)) (q (w 0x1b405186770d32 0x22940d888b8823f 0x21e40d4821b8026 0x312c0548c108473) (w 0xe8c40480ba859b 0x2642218821117a 0x8e416682b5111e 0x18fc36a86a31036)))) (q (q (q (w 0x4c4a18209023e 0x37fc0ef85cd0b5a 0xbfc35283331932 0x172c05186770d32) (w 0x1b635086a700da 0x1b2051c09f1b2d 0x1ef445d406d8062 0x31dc22380130177)) (q (w 0x47e011847108da 0x290440d86751d2d 0x47c036423988d2 0x36146b488a8823f) (w 0x223c4238436856b 0x1a543508c9b1b5e 0x7841bd826504d2 0x2df435186250d02))) (q (q (w 0x1a9417f83230f9e 0x373c74b869908da 0x211c45d42cd8a36 0x181435281e10702) (w 0x1a6417f846d059a 0x47c28d8dcf1d2e 0x6f2018c06d0062 0x77c0de411f85fe)) (q (w 0xcec6b188ba837b 0x146c05d81bd03c2 0x1f3c08f8e970472 0x111c0098dcf0d32) (w 0x1a9c64c846d08e2 0x47e0028c188177 0x1b401881130175 0x193450e88208063))))))))) (q (q (q (q (q (q (q (q (w 0xc601888b680db 0x235a05dc7e90db9 0x193c55441bd8dc2 0xb361d185a88473) (w 0x332189c4710c7d 0x1b72014c0930052 0x339c1824093817e 0x33d45fe8e88817f)) (q (w 0xfb6290856a8717 0x33a209c5c50c81 0x2fba21bc06708ee 0x136434e445185fe) (w 0x294436e44698d2a 0x1b846448aae88e7 0x38642d444838bf2 0xa5400c82928933))) (q (q (w 0x12be22f856c8033 0x26a425fc4f710a1 0x114c2b744d99b76 0x31043b5829689eb) (w 0x7241c544fd8152 0x14464c588248717 0x153e59d8bed1c15 0x24a2b9cb590885)) (q (w 0xdd40f0409387ce 0x1d8c2bc457586f2 0xa1c73d81ee8b3b 0x2b4c45e41ef850a) (w 0x113c22587768bb7 0x1b8c29587bc8897 0x17a632e881e889f 0x2a02304c4790ec5)))) (q (q (q (w 0xf2e22084430796 0x18ce56584e51b69 0xaf2325cc5f13f9 0x193e6778299011e) (w 0x2aa2335c0231025 0x28dc336c0130046 0x132c52146898c9a 0x11cc2f3468b96e6)) (q (w 0x237c0a488b088e7 0x18e402982948bcf 0x44c6258b8b14f6 0x2afc3954693813a) (w 0x76c30b8a0c8d3f 0x1b261648ab48d8f 0x301a366c2ad183d 0x2a40028b8f1836))) (q (q (w 0x18e465846cf945a 0x1b3e05486cf1a46 0xa646728d09182d 0x2a42e081130d9e) (w 0xf4424346cf83ba 0x2de05b862e8da3 0x1d8236cca310901 0x56c0c346fb8382)) (q (w 0x30606180c082b7 0x2082384c90d1421 0x25cc43f470b926a 0x31dc507880110f6) (w 0x139465480230dc2 0x44c268801700e2 0x230411189d50b5a 0x282c4638d4b0b9a))))) (q (q (q (q (w 0xb7c169831b05ba 0xc6c1698d328e1b 0x1c32387c2df0142 0xb7c3878bed138a) (w 0x1a2e345831b05a6 0x1fa431888351a41 0x16b443c819d0e3e 0x153c14d88c1195a)) (q (w 0x4c05080711bb2 0x23c04e8c770046 0xe741eb8e208e1b 0xb4c16f8d4b0ba6) (w 0xa4a39fc31b0e1f 0x1c3439f874b996a 0xc6c16982df0d16 0x1d2a345c247063e))) (q (q (w 0x350a386c2d31c96 0x139434c8def19d2 0xc7c123831b0e1a 0x1a2e04780a10d16) (w 0x208a036c58300d9 0x281c473473f88a6 0x14944008ad88e97 0x21f4442888b10b6)) (q (w 0x2bfc0e58de28eab 0x2004316475d97fa 0x2e0a3b5c8851116 0x4c507476d822a) (w 0x1c36123870c8eff 0x15fc098847f0065 0xce0d381a910ba 0x217450780771065)))) (q (q (q (w 0x4c15886390aee 0x4ec46e47858046 0x4ec435478991c2 0x4ee3c4813710de) (w 0x4ec434813711b5 0x4c33689a7146e 0x3643c280330046 0xafc34c865b1bde)) (q (w 0x7843588879000a 0x153c4478d4b0b9a 0x1c3416f82d30d4e 0x1acc18f876d0636) (w 0x283c1f88c6e8067 0x2d5413a863902fe 0x18c30c885d0aa2 0xcc5ab84e5073e))) (q (q (w 0x784122801310f2 0x8c4478d4b0b9a 0x1acc3b6870d0d4e 0xc7c18d82df19f2) (w 0x2b9c6a1403385a6 0x2d5450940639bde 0x13945ab839f020e 0xcc02f80630d32)) (q (w 0x17340f0835f19f2 0xb7416f86a71a96 0xc7c3b6831b05a6 0x8c41240338226) (w 0xc7c14c40d98026 0x1a2a09dc76d048e 0x4ee3b6813b0d4e 0x223a0bfc4b50941)))))) (q (q (q (q (q (w 0x88c387413b8276 0x352c34589fd0522 0xc7c18d82d305be 0xa463b682470066) (w 0x15fa1afc1070351 0x18402c8b5718ea 0x153e0af8bfd031a 0x6a46ce84f91c25)) (q (w 0x69c2e882290a9e 0x171c2a7835e8aa3 0x1a9c6a585510e1e 0x44c3b682d305be) (w 0x153e18d81a70066 0x44c2a781070a85 0x23ec0a788de8a9f 0x1344497414f910a))) (q (q (w 0x2bdc6bb877d0d32 0x154449788ca8aa3 0x37bc2a8c69909a2 0x4ec0898d770a36) (w 0xcc57b831b0a9e 0x12f407946198d4e 0x63c0c686990252 0x3ce16982dd00c6)) (q (w 0x2d5c1d08c150d31 0x18640af80f300c2 0x142e885c90776 0xb7c3538d4b0eda) (w 0x133a25ec31b05a6 0x273c2a88d3117da 0x12f457b8d770d66 0x142e485d10776)))) (q (q (q (w 0x153c09d81130eda 0xb4c18d8d4b0066 0xbea1ddc2df0d4e 0x1d5217dce01124e) (w 0x22fa25ec87f1122 0x53c4c189271ab2 0x53e6bb808905f6 0x4dc4f387190331)) (q (w 0x53c464886311ae 0x1acc32d89cf097a 0x35dc1d184cb0d32 0x163c6a585ab0b5a) (w 0x57c02f80f2829f 0xeec0f0870f029e 0xc7c16982df0c32 0xc6c08980330eda))) (q (q (w 0x1ac4353854f0276 0x133c223802481e7 0x369c38f87871596 0x1a6469888b71aee) (w 0x153c09d887909ca 0x3cc27286991bde 0xc6c16f82d30226 0x5fc34c40258d4e)) (q (w 0x4c2b040f395b6 0x53e2778e168277 0x21fa012c3590049 0x57c70342fb99b2) (w 0xeee0d3885d18ee 0x12f60d380c518ed 0x9f42c186311201 0x258213ec59b0b2e))))) (q (q (q (q (w 0x22ec716827d1c4a 0x208450787e31012 0x21e213ec3a31912 0x153e0118071141e) (w 0x19c42728def0af1 0x48434c45518636 0x57c02c8063030e 0x15442a1885d18ee)) (q (w 0xc6c089876d0d4e 0x163a031c359034e 0x15466278a7b07f2 0x1a222b0c9a710fd) (w 0x18664438881140a 0x322450787e30ed5 0x1c40488d790ce3 0x16b400980630eda))) (q (q (w 0x223c169831b1a96 0x1ac416f81130046 0xcc3538291004a 0x108c5ab8d348d13) (w 0x2d5c23281d08847 0x15dc0e8468b89ca 0x9f42b688ba8e1b 0x1864386844708de)) (q (w 0x1a2c34c84cf0cb6 0x26146a585ad020e 0x3cc011801301b2 0x2c2441f427d8846) (w 0x19c43b580771086 0x1f8c359827d1af2 0x88c2e882291912 0x1db416e82bf0e1e)))) (q (q (q (w 0x352c2d6801300c6 0x8c44782d30636 0x9435882df0226 0x1a2401986a70522) (w 0x1db418f86890aa2 0xf52012c2df004a 0x1d2019c00500b6 0x17e445f40638a42)) (q (w 0x1d6009862b118e 0x8c43c8c811645 0x115c2194229916e 0xa461998e2e84fb) (w 0x18aa169c33912f9 0x3a9a16ec3bd0782 0x260216fc19312b2 0x1054221431b81b6))) (q (q (w 0x6f446843d5888a 0x22f403688c2837b 0xc82036c013117e 0x17343204415804a) (w 0x7e419b84148847 0x1866726874083f3 0x218443c81ab1065 0x1a262a489aa8ce3)) (q (w 0x2542345c2411d51 0x1ba4257470d8726 0xfb637183ec895f 0x13d2387c38d1cdd) (w 0x1b9c0db44f58dd2 0x130629284c0836f 0x25ba277c4ef16e1 0x76c01946e78d4e))))))) (q (q (q (q (q (q (w 0xe5e1cb8d9a8067 0x247238cc0231631 0xe7456f41fd83fa 0x1cf61c6873c8e83) (w 0x1862034c01300d1 0x6f46854619800a 0x1b863708d6a837b 0xbaa3aac6e31555)) (q (w 0xe7401742eb9aee 0x1dae0e38eaa805f 0x1b236cc39d0db1 0x8c6ad406d8046) (w 0x61c680008edb 0x2c8a3bec01310a9 0x71c75047858046 0x153e009854e8f13))) (q (q (w 0x10fc0e284cb1b45 0x2b1a04cc46f0132 0x17240fd85a70996 0x6de34081b68b4f) (w 0x1c62372c6e51ac9 0xe4c1c447198026 0x1e2e0ef87a88713 0x36822f4c6df0bd1)) (q (w 0x11f401746df8dd2 0x1b661cf86d8805f 0x1df2374c0130ed9 0x27c2a7476d8046) (w 0x243c5e484408efb 0x195632a84ce8f1f 0x28323c9c36d188d 0x2bf447e479584ce)))) (q (q (q (w 0x1e5e483887111c6 0x143c28481331b05 0x1e762fc897e8f33 0x239c476874b0e15) (w 0x1e7e39080d88e17 0x22ec45b88470f09 0x7fc2d547859172 0x69c0c581a88f53)) (q (w 0x1eee4de88e48f5b 0x5dc0b880430321 0xee400e85aa8087 0x81410c8a1a82e3) (w 0x304c1118c1e840b 0x69c02187ac8773 0x1f0602481768f5b 0x2b2201c04d0805))) (q (q (w 0x66a003c0070012 0xbec3de47c39d4a 0xba416847c992b6 0x1b82168c317062a) (w 0x248c45c42e98a42 0x20943908879114a 0x63442e47cd8046 0x2eac3eb47d1834e)) (q (w 0x1f263e4887e8fa7 0x22dc419855d1149 0x8c43c80131172 0x1f5619d89c28abb) (w 0x1f5e02087c1031d 0x22e2021c0430315 0xe8c2cd47fd9a52 0x7b40388629087e))))) (q (q (q (q (w 0x18a622383890e1a 0x32c06481c70029 0xfdc55c8c0a802b 0x22e4088810b0016) (w 0x4c3de851b016a 0x223c22381a70046 0x7c5248c108fff 0x5a45174805803a)) (q (w 0x205e6d881729017 0x231c3ff88bb133e 0x28bc1fb80a30d4a 0x2012051c2771016) (w 0x6940b5816502d2 0x2f92051c0a90146 0x22ea0b5c4b9121a 0x275c34e41b98372))) (q (q (w 0x108e15684228973 0x361a327c24b0c9d 0x15ae2b5856f089a 0x1ffe15382ab03c1) (w 0x1d72402c41112e9 0x2a02405cdcb08f6 0x337c6d18dbb097e 0x396072815a906b)) (q (w 0x56e657847f0db1 0x152407787610de5 0x1fd4237815a81df 0x1fb20adcaff179e) (w 0x1b2c54746d989ca 0x2794336463b8c76 0x17040b58b5a8d97 0xaf43ae838282d7)))) (q (q (q (w 0x1a4436a82ff0d4e 0x32bc15e43838446 0xe0c0a78acb0446 0x53e2e385c11352) (w 0x30c1c1c1a70ab9 0x18c446045c788c2 0x16b400986dd0fd2 0x3a440898c9908d2)) (q (w 0x1a9c0ed829b0b8e 0x19f42bc84470d4a 0x77c35086d5073e 0x171e134826d0aee) (w 0x76c1e98b9d19c5 0x339c73986d48d23 0x9b42bb85790186 0x10e460646f384d2))) (q (q (w 0x12d413184cf156e 0x15e40618ce70daa 0x1bcc134826d0aee 0x15dc2bc80c30572) (w 0xcfc0e1855c8de7 0x1bcc33e81730972 0x1a8435381db03be 0x15e406181a70d4a)) (q (w 0x1b542bb85c70d22 0xe8225cc26904da 0x2f2c46246f3968e 0x1d7600988c1117a) (w 0x13bc01186dd0fd2 0x4c15c89770de6 0xa6c2e386910972 0x1a8c2c786a50daa)))))) (q (q (q (q (q (w 0x15e406184470d42 0xae6134826d0aee 0x44c63787010509 0x16945a983a303c6) (w 0x255c4478ac10b46 0xaa423c846d096a 0xa6c15c8cc70c72 0x163c35386d503b6)) (q (w 0x69c22386a10d46 0x9b42bb85790186 0x2cc44d442b984d2 0xae429b86a10a82) (w 0xd02176c2b905da 0xd061768347020e 0x223c4dd82290d05 0x76c14d8383054e))) (q (q (w 0x1a9c1a085490a36 0x15f40d386a31746 0x14dc4d48b29168e 0x8a60ef82b905da) (w 0x20cc45b84570eb9 0x1fa4114834f1182 0xf34351863b0dba 0x26d45a38b291746)) (q (w 0x4c4d485370536 0x1a8415c854105da 0xae61f384308453 0x22a409b8d6710bd) (w 0x13e470543419aa6 0x12e611a8be288f3 0xf9c36e8a510bc1 0x13be00988b9117e)))) (q (q (q (w 0x34fa1ccc3990b2d 0x14de46088331af2 0x1dca2a0c6ab00ad 0x24bc4998d0d0a46) (w 0x171e3228b5c8a47 0x101e203840f0bc1 0x85e10b820f0b31 0x103e662841d079d)) (q (w 0x16660d38b4518ed 0x22ea341c6e3103d 0x2272348c84b1a36 0x8408f46f39136) (w 0x860548299181a 0x26aa08fc2350e19 0x12fc3b1470197fa 0xf41d386d68ec3))) (q (q (w 0xef4247848b1a4e 0x160c6668435080e 0x1e1c1f382b9100e 0x20943cd86dd14a2) (w 0x331410c8a60877b 0x11b46bc421998ca 0x2a7c63b477388de 0x38ea3f6c1a70372)) (q (w 0xe2c75a48398b5e 0xfe460548479066 0x214e5e183b310a3 0x40442584db1939) (w 0x1ff242ac8c50046 0x1dea3fec6ab0d42 0x35e453b477b8b5a 0x2ec31848599182))))) (q (q (q (q (w 0x20fc03b88848177 0x4c011872a90bf 0x221e5208e3490df 0x22ec41985531181) (w 0x140508e988aa7 0x1745c780549133 0x226e0488a9b07e2 0x175a25fc4bf0b39)) (q (w 0x15e22cec5a5044e 0x3622450c57b1512 0x8d44af870d00fa 0x1f41c485868e1b) (w 0xa7c37781d90e5a 0x8d46be870d053a 0x115c03d82b880fb 0xf2432a8b2c8b0f))) (q (q (w 0xe845c38abd0742 0x2d5c57c8add13da 0x15ca207c5c1081e 0xecc5c58c4f0c72) (w 0x313c00e8c548ae7 0x1c361ea83a08cab 0x1a7216dc49f05b5 0x2b0224fc5cd176e)) (q (w 0x27c51645cd9d3a 0x1c32052ce6b014a 0x2654284470d8766 0x251c24b870c8e5b) (w 0x23462658468914f 0x7146c548e18b46 0x1c4146849891db 0x12663c08c70851b)))) (q (q (q (w 0x1e061328de91b5d 0x313c1d9828f1831 0x1b8c29087bc9203 0x56e0e5815a8dc7) (w 0x182658d8609179d 0x3bc6dc806519e5 0x15242bd8aff195e 0x300c19689b881df)) (q (w 0xbf420a82e4865b 0x2b3434c820701ba 0x11343bb40dd9c16 0x135449789330a3a) (w 0x81e41289851cba 0xcd2172c143134d 0x5c4a7444d8512 0x4c4d3491d803a))) (q (q (w 0x209600988249243 0x4c5f149258e42 0x11140298c18924f 0x25162e08d9e926b) (w 0x190414b8d090885 0x253e2728e0a9293 0x110c1768637029d 0x2e2c10e822509ca)) (q (w 0x1b720a7c58f0766 0x327c3c382258026 0x25464c48bfc85db 0x7524abc4e70aed) (w 0xc040c387d717ee 0x351c0ff83311bbe 0x2566020808f0632 0x115c63885ad0519)))))))) (q (q (q (q (q (w 0x25640f082a91182 0x1fa43c38b1310c2 0x1c7c4cb89e51382 0x22e40a4819f0e36) (w 0x230c35186af118e 0x23c45b88330d52 0xc6400588790142 0x1ac445280230026)) (q (w 0xa6c0388d4713c2 0x27f461381ff0526 0x92c3f9428d821a 0x33c2146c115051a) (w 0x17d238dc1df0f66 0x2c327804d0c6a 0x292c38d81e105aa 0x39c414681ff12ee))) (q (q (w 0x1c7e4fe86b10d52 0x231c0ce865d1aad 0x1a8c41981af118a 0x193c047884b1cea) (w 0x5c43c8c3f020e 0x8c0f082d50632 0x230c14682bf03fe 0x160438d80710d52)) (q (w 0xa340ff89fd0e3e 0x193e35886a91ce2 0x92c71c82d50fe1 0xa343588e710c9e) (w 0x17c456b42d58d52 0xa4c17b824303c2 0x7fc14682d51bb2 0x317c5454243911e)))) (q (q (q (w 0xa36121858f0096 0x163c3d481ff1cd1 0x370216ac88f0486 0x21e442585f1835e) (w 0x1cac08981070e46 0xabc4198c4f116e 0xa5c71c82d50bae 0x8c0098d95051a)) (q (w 0x223c121858f03fe 0x3e41a3428d86ba 0x21e207cc2530016 0x1cac08987230be2) (w 0x20cc627884b116e 0x33bc71c82af0662 0x8c009859d01f2 0x351c00f8ad700de))) (q (q (w 0x90c2c787a9051a 0x1fca037c88f03fe 0xccc71c80f999de 0xa346a38ad703fe) (w 0x1bc44782430b1e 0xd7c423818080df 0x22dc43c8af3020e 0x8c00980a1013a)) (q (w 0x175c157883313fa 0xa4c121858f0772 0x2a2c44781ff00de 0x1bc121858f0c96) (w 0x126413e428d911e 0x23c45b883305ab 0x25e4086800b0142 0x4c186828d0d02))))) (q (q (q (q (w 0xe8c4bb85ad0b22 0x90c2c7864b0f52 0xa4c14d89fd00e2 0x1be44781ff00de) (w 0x223c05380a11515 0x1f5c7028860851b 0x1aac2a088c71172 0xcc442581af0d42)) (q (w 0x1ab40f08ddf0602 0x1c0568cef0552 0x22dc419802310f2 0x90c45f8227002e) (w 0x7fc0378d15051a 0x331c3c24227911e 0x150435584c50fae 0x212c26581af099a))) (q (q (w 0x377c18183010662 0x33bc15486ad03c2 0x27cc00d80ad0d86 0x1c43c8243044e) (w 0x223c0ff806f1a2a 0x32da00dc833051a 0x2b66a38dd905ae 0x6e037888f0036)) (q (w 0x7fc6778cb30015 0x242445c4227911e 0x1f8c1d189df0572 0x16b466a8c7105aa) (w 0x20cc46084570026 0xe8c288827c8527 0x4c14d829313e6 0x1bc12188bf0046)))) (q (q (q (w 0x22dc00d88c1111e 0x1c1138833051a 0x89e146888f1a2a 0x394c149c6ab1171) (w 0x1a8446385f9016e 0x38dc46088bf0026 0x6c4608457044e 0x1bc121828d116e)) (q (w 0x349c149401b9066 0xe8c13e878314be 0x2dc1d988b6816f 0x39dc111858113e6) (w 0x90c45f88c1057a 0x98c115883300de 0x7fc00d829713fa 0x67443c40b7911e))) (w 0x15bc3d887230226 0x4c22a84db0376 0x1bb8046 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,218254266155014),(3,927828394523099279),(9,129),(10,515043206896254627164032450700),(12,8486322025807343861928),(13,8523219999960055791630),(16,579425459663898571157869510815),(17,63),(18,136901748514995),(19,138546586230899),(20,62870636662092568835793031),(23,72845750544066088493457553),(24,1139547611097399374),(25,53199119357152700186869899),(28,12322785372643845726225),(33,4462669911486872350414054800654482),(43,133605495619790),(49,316950432936960438506665271313),(52,1117019163707097185),(54,1089999768120098866),(55,133056410607662),(58,13577938674006771957840),(62,33069842131382000011881875443538556703397042708498),(73,38689611206323248063561770),(74,114363102011527),(75,1139543212782157992),(76,1013423729169129617),(81,120410416210079),(82,1040450825162973343),(86,8966203114338980913327),(90,725166959570427995),(91,8855477587509485355022),(92,15827788350986566361114),(93,4722875446807511941168),(95,39881302521181481559271841915175305356),(96,66498631664601462463430801),(104,936862534161489966),(107,8117414157133615882380),(108,428),(110,5050919227134030513600115477119110),(113,1292583126337929242),(114,56826413324833400894414988),(119,626470204061668936626499461265),(120,4949432886693967323635782427803794),(121,9187568539678109270162),(122,309521584070648513799190675530),(124,100617126535334),(126,9187577559523358728417),(127,74962256289190918019350625),(129,72543814259587258091184289),(141,1040451924406165709),(143,91277847448039477437923375),(157,43433863675935),(165,27506087995559712257204238),(166,2072690),(167,5132048865247070034871175177707695),(169,87421711687814),(171,1013412731167154318),(173,15100780689),(177,102815008776326),(178,120407194820742),(181,76171514204273961841959112),(184,15503999111),(185,123709286916303),(186,15680250435441118732358),(189,76473745654671270729228504),(191,1103514964244193426),(192,1008893188151312417),(194,121508719665298),(203,1288047087694594062),(204,1288063580436160538),(205,10551816850933027127310),(206,1288063580436160526),(207,1288063580369010702),(208,86440483710397902728937489),(212,86871888822305),(216,576510784042172447),(219,1035928528602734689),(220,123155772473377),(221,55312820796327718696394766),(222,940910601039015841510602686524),(232,4543774787472882811956385713053832),(236,222104838832168),(243,747786514375157185341655736334),(244,13208413748962376736809),(247,6125881982250684735367682497757198),(249,198094285300995596590237564942),(252,1121499123834757255),(254,120408805597319),(257,1040455772629557383),(258,623994626214580098034163835014),(259,1010197761262176193751890001945),(262,8633913992243559088167),(264,891425031574052344718489616454),(267,1612345298024603689),(268,75264524664630714949877934),(269,119859249938463),(270,9150675063626660593871),(274,3473470),(276,9335065929972326965310),(279,32340684347767820887670790),(281,9187573055923462799541),(283,9298275992726473170974),(284,4722888963653842223154),(286,32038452888361113923944458),(289,129208119910446),(303,1414190210337841178),(304,128452353101016640017219596),(311,544755278406032920444406988938),(313,76171182140358783877128334),(328,9187573055923462529205),(346,86446239720617420114886687),(347,62871558931738411075223692),(349,1925244),(358,127558852329543),(359,981871590654828571),(360,6287829246201465172184499453247494),(361,1121523865665069209),(365,1099011914909261971),(366,13577380161132188737607),(367,576490990953775118),(370,4722776344522744127507),(372,37783212016547850600800318),(373,5801308944722386652897029327806496),(374,3948013103325702045758),(378,76171182126839191989092411),(380,9335174030110903435433),(381,9298167939323516395550),(386,66498742218954119836795020),(391,11437526291494759424041),(393,1085497266461343889),(396,96217938935951),(397,932341340871843987),(403,1842038771873669164),(406,299600229886633098411591811097),(407,4427475311459307946008),(410,9298244509318241452204),(416,8043618172539943247899),(417,136351858475160),(418,932356186829086879),(423,1139534415279677585),(424,1414163272303001642),(425,1414163272303001626),(426,1414163272302936090),(427,1139534415279677597),(431,100615918420001),(440,11142617080943813640206),(443,1532010),(449,8043708259925990031504),(451,121510666289266),(452,4722830383870988599310),(453,132506251927705),(454,516155),(455,4746638506656493238599231621021722),(456,10551947470165694996494),(458,10551803352778528759833),(459,86446239720610822038487071),(460,886396504000112935318688727112),(468,1837511533753065478),(469,100957333674368742474727496),(471,1121523315976560841),(476,1040455770481967273),(477,67707963308071667656384545),(478,2596433187819015570080188353462286),(485,995414828620832910),(487,1121528813870252208),(490,113813212414094),(492,977373488317800582),(493,1008893188419747873),(494,8302021240249109840075),(496,27506161805062804009533446),(498,1794172),(500,127007620407462),(501,32039633624114613744893962),(502,12987070831177367224352),(503,136901614207129),(506,7261726632733180496448369571192930),(509,1058442130840871051),(510,824247253099315344),(511,130305953980587),(513,1053962173398212751),(514,9187577553474769535182),(515,1630361895557537869),(518,1504253408134668358),(519,1121529914053157040),(521,1085494517749383337),(522,1121499123901980838),(529,1121528812326477993),(534,1504246261309063238),(535,76473745654651475627057297),(536,1504246261309063182),(537,1504246261309030414),(538,1504245711217672206),(539,72845344589573134576918664),(541,93469629595694),(549,1837530776011939919),(550,623994626214584597785366323367),(551,4612122911575868964893),(552,136904768463029),(564,9187523502580377649304),(569,4722848421910810181674),(572,9187564043226247004313),(577,4612208498113751007292),(585,4206235996809310306322),(591,1121528812863619241),(594,138548934877277),(599,12987016787981905428497),(604,4722848401019082498074),(606,67706339863979995392180257),(607,8302021240245686837393),(608,37782879876059936313393181),(618,1837521980254421017),(620,139103321661585),(631,8634058070595042140222),(632,8892344074405005230233),(633,136903761952921),(634,12987016787981637378080),(637,9298280542513307295960),(638,5030617008071972528417749534498954),(640,616566683083077915697698963595),(644,1558296054712647754),(645,1558296054712647706),(646,1558296054712582170),(647,1558295504352788506),(648,22482518078),(649,1532018),(651,87420973473870),(657,4422075372045669932871609907396640),(664,37480131907821365445066780),(666,8302021236950171861131),(667,111230030490288337657126959),(672,16309264590),(673,123155906756641),(679,10604372000),(680,8929264576999940276363),(681,12987588814957059964960),(683,4612208489316584243260),(684,12987052816778924777545),(685,316941969902744236751417761818),(686,8043708259925788590112),(687,1121529362753642697),(688,67705675646060059024424986),(690,1139543211977146528),(692,12987084341976316444752),(693,1010265462251925877840346210336),(694,12987084341976316379168),(695,12987084341976047943712),(696,37783101309053563839307835),(697,8892371099300633428145),(698,103916399558813),(707,100949475383917387656323089),(708,1094503917638443174),(710,52176945458194211648724393209652174875),(716,8892321552004862312481),(718,9150666051479267647654),(723,1121523315976364201),(731,114363101986891),(732,4237642543515028428393852329292736487647207468),(733,7627077366491404415415201427030088),(734,36271648864101102147436584),(735,891425031574052344718489354278),(739,9298280541962477576307),(742,1035946675645587662),(743,856725236946700783730016108570),(747,9150666051479267508390),(749,13208904651218371756102),(750,9150670557827942711496),(755,8855419042361449373723),(756,4612231017211466842174),(758,113259361722383),(759,1022436975872401546),(769,13577366650333038387277),(770,1121528812863414441),(772,1085491219952926880),(780,7674777888649368551563),(781,109412029908202684592807978),(783,1080994218401956011),(788,487334531986583714675317283691045404925994),(793,9187514500330670375112),(795,130307833077937),(797,1085496168627806416),(803,940873120095320660024565923891),(804,108203104070562660382826534),(809,87421711696017),(810,1040455772629549230),(818,14020088512500382261301),(820,56825306493165181198278796),(821,563016481593065532),(822,416),(824,86871888756769),(825,1139544310682984601),(833,4612208495364301094974),(836,1139534414742806685),(837,1085463729074856075),(840,123155772538913),(841,72846304045470788573454475),(847,576494840855281702),(867,9335169526511208628397),(868,4722884429266077171738),(869,347),(870,1085494515534741673),(871,75264524651106718908276895),(872,8855446081008154804368),(873,134706416558269),(875,3099395317538511470598),(876,1121520016971923656),(877,842269348727054478),(878,28455206974),(879,4169401058206027333664),(880,4612208498113751253054),(881,4612122917624391122976),(882,4464621029226359275576),(883,1121528813870080169),(884,113261375897632),(885,213856219643910),(886,1080961228623446157),(887,213308745809960),(888,9150648036529794515056),(889,8634112154473641828406),(890,222652312666118),(891,224851335921670),(892,224853617901608),(893,1013430875927601309),(894,17833685210871661313736710),(895,9187577558973267247304),(896,1013424278790725789),(897,3547451),(898,132506252378321),(900,132505983983792),(901,4908922549543589146268020377108518),(902,1040448076048302222),(903,10551803340134145040398),(904,3186971),(905,109415387251655096578826282),(906,106390785351392678063595552),(907,12765561280206010277919),(908,1089999768119722022),(912,3514655),(913,3547423),(914,216057524879400),(915,218256548134952),(916,220455571390504),(917,28992077886),(918,1589821252104241226),(919,788217906391629963),(920,86871619936289),(921,3186987),(923,17531121683048928624328710),(924,3187015),(925,37783101309046414865981457),(926,264946674421302480245042307086),(927,37783101309056311812931632),(928,126458669998286),(930,3547439),(932,79171347030041),(933,8634112177563386011744),(934,9150521906047507890285),(935,123155504037921),(937,576494840922431538),(938,4612122915973915475997),(940,3547447),(941,136351656902713),(942,13577920662914648899632),(943,123709555318944),(944,1013431426891325585),(945,123709890977992),(946,9187559539076259971189),(947,13208332681418425950255),(949,4462667441652123926058495919726737),(950,136351656902706),(951,1013397337668722827),(952,218258695880776),(953,1013424829015400495),(954,1824026575072108616),(955,224306009833544),(956,3318099),(957,1612416773058781282),(958,113809051181088),(959,34087008198670),(960,616566985941785177053134708909),(964,626470505813202230350223360140),(965,75264561580636857687212205),(966,4169401060405654708286),(967,1067469673812541582),(968,3394610777814538125343),(969,114852675792886373519155245),(970,74962293182675219765354664),(971,7018337719605312672548291732955167),(972,856711332602670283501880361034),(973,3514715),(974,309519165923789306921090285597),(975,287),(977,4612122917624927993888),(980,1040455772025577647),(982,4462669911486872341403556407033889),(983,1013428677374484683),(988,932353984919879819),(989,7018337715373481954044637315301468),(990,4722803382616404246560),(991,13577312604388663763017),(992,8043618172539877081231),(993,4722645723640808816654),(996,5111721883150993292677097667690526),(998,981886983952400416),(999,136905573990569),(1000,67707963312575267686416417),(1001,1634856696474239007),(1002,136905573703833),(1006,623996742093032377856596467912),(1007,37480832969660159670714408),(1008,623996742093032377856596476104),(1010,13651153631026661179442),(1011,6715398548333900587023),(1012,3481969),(1013,11585118278274758623261),(1014,1008926722719072289),(1015,316950433269082905973854011442),(1016,12282118282),(1017,1499274),(1018,15101272268),(1020,27717009467),(1022,16308248669),(1023,98967926202513),(1024,8855491084563197567006),(1026,32946770778245046251094044),(1027,38689574245281106435366974),(1028,3449191),(1029,1121520013012082833),(1030,9298240005718076661856),(1031,36573880323514957748928556),(1033,4612231017210392854588),(1034,932356183070220359),(1035,68010194907118554532364442),(1036,896306371543924372040243961903),(1037,139103053611165),(1038,1085463728873414795),(1039,4722929496601989447742),(1040,28186771518),(1041,4612194984014522073136),(1042,3506238),(1043,76473708761179823500034248),(1044,9298240005716868702286),(1045,1085487920612253835),(1050,8301967174510170022033),(1052,886401642377635721902182293551),(1058,109412398870107956041179215),(1059,8892344039765488967711),(1060,1013428677374058641),(1062,58491143595840572172175143684769849376),(1064,1058459725174530187),(1065,8671010164918560612486),(1066,1116980125272506400),(1067,2072666),(1068,111230030490288337657135151),(1070,123155906789409),(1071,8855148803294063091727),(1079,432),(1091,614091105900292572029103235270),(1094,4612231017210124419128),(1096,8855364983771751915550),(1100,8486434621845811880075),(1101,936862535705043083),(1104,1013430876330262681),(1107,8966158070097913643150),(1113,123709555343393),(1128,9187523493234528813208),(1129,9298276038911934242894),(1136,75264192600716638309122200),(1142,1013406134097363089),(1152,579425762190550933334312444042),(1157,95667176218673),(1158,14832836817),(1159,113813011112078),(1160,11142342353119804121105),(1161,86871888371745),(1162,3383583),(1163,9150621011627119288416),(1164,1058459725644046478),(1165,932357836364963985),(1166,129205167054983),(1167,14564294809),(1168,34087008198682),(1169,1288079525166710815),(1170,2351166),(1171,32989308600346),(1172,131955220553809),(1173,3088695),(1174,576493741612089370),(1175,4722803382616941117472),(1176,4722780864068645797914),(1177,4722803380417380991008),(1178,8634058125027579355278),(1179,8855148803293056737310),(1180,3099395317540793450536),(1181,3481959),(1182,38689869460746876463071270),(1183,4464634545523806371902),(1184,11585118260681968443421),(1185,13960339591),(1186,76171514199766513923522731),(1187,127008090243279),(1188,72845455409661261185933454),(1189,4612194984016132833342),(1190,116562259992721),(1191,1121528813870391480),(1192,8892344074954693935261),(1193,1008923428546789520),(1194,4722645732437975711782),(1195,123709823778969),(1199,11142315338119512449038),(1200,981898531575742554),(1203,132506722082992),(1205,1085484072322023622),(1209,34156139369260888915304480),(1211,1044962122311065775),(1213,136904768422041),(1215,37782916796570231252451357),(1216,932341340871843994),(1218,3514721),(1219,38689574240771459292577806),(1221,3514703),(1222,1094498419342008529),(1223,3449143),(1225,120407060603014),(1227,3416379),(1228,102814874558598),(1230,10671595675),(1231,1013431426891784399),(1233,127007553347786),(1234,123709823385753),(1235,576494839311622170),(1236,139103322218696),(1239,1396217593471623206),(1240,4612122917624525439038),(1242,1089990971088339142),(1243,1292567181607190566),(1247,4722830383871055749134),(1248,3416445),(1249,136905573728409),(1251,132505044336841),(1252,932333094467510411),(1253,932341891634380959),(1254,213310893555784),(1255,1135030266030686301),(1256,128658296430691),(1257,932332543839166598),(1259,136904298930380),(1261,1117027414004408500),(1262,37781108826483329283104794),(1263,3383631),(1265,1139543211977187537),(1266,3416411),(1271,8486322008206566809616),(1275,198094285153421644000561152017),(1278,1040432130981970062),(1280,13208413754460270542886),(1281,8633787858466026315806),(1284,842269899086766219),(1285,932347939015483531),(1287,576494839311622158),(1290,76171182131349388753494155),(1291,1080987070167130256),(1292,10268852362),(1293,9298244509318174343337),(1294,3449203),(1295,6494024117452704669832),(1296,114363101986951),(1298,2066283061724913590286),(1299,5050894460773731803735195015110694),(1300,4722911475605067776056),(1301,309521584070576447955929595929),(1302,10671440006),(1303,1302666),(1304,8855450584058294812829),(1305,1135037413930541228),(1306,72543814313632103021019278),(1307,3416435),(1308,91277847263391892178780174),(1309,7674777882052365959310),(1310,267427390608980068933149515790),(1311,123709018079385),(1312,132505379938511),(1313,1121523314097250473),(1316,1058466322848465038),(1317,127008761045127),(1318,111225640025575111036100625),(1319,7969930299079226622057),(1320,3481963),(1321,32644945066126123295170586),(1322,103915594293390),(1323,96218677321870),(1324,1098999269653274772),(1326,109411771653779054783848495),(1327,3416427),(1328,75264524642109965081100456),(1330,4722848401019082522671),(1331,9187518998980817485996),(1332,1085491220020134095),(1333,14020088508102268911676),(1334,102261762416683),(1335,136349642858551),(1336,121510196502728),(1338,85770296074299),(1339,13577366650333239574576),(1341,127007486197902),(1342,13356005721448725102666),(1343,9298280542513307254996),(1344,121510599155912),(1345,12765709902292852490266),(1346,1015914),(1347,770203507882049675),(1349,12282052742),(1350,842269349062525062),(1351,9298244509318241820880),(1352,8523206506205483950226),(1353,8892375597952793968813),(1354,1288061931168718877),(1355,12766200861180406939674),(1356,8634116677870720508108),(1357,114363102093451),(1360,13577312604388730871887),(1361,61057026490673648194666635),(1362,1085494518957400233),(1363,12987052816778052313120),(1364,27918336062),(1366,8634058125577939419334),(1373,114363102478471),(1376,1035946675645563080),(1377,1035941177415376979),(1378,14093590599),(1380,9187577558973267321032),(1381,136904298954960),(1384,130307229155533),(1385,13208413754460270772294),(1388,37783212016548400826384464),(1389,1089990971155439762),(1390,1121530463808970968),(1392,94904624852840169098043423),(1393,1080992019110232231),(1394,74961665912330613857763511),(1396,9187514500330804592840),(1397,8855473083357954695207),(1398,4462635249165255837419295248351370),(1399,73752592536779443454320793),(1400,1121528814205984976),(1402,86441110967250403264249873),(1408,76171514199766513923891408),(1410,9187573055923462873301),(1411,856689267197407851383156326406),(1414,9187559539076595622088),(1415,96768164479022),(1418,792729753094414482),(1419,111610229284998),(1421,132506252443808),(1422,111225787599529900205940815),(1427,114852565094406983399596124),(1428,1089998118048170185),(1429,1085494518957547718),(1431,15089792453708613804042),(1433,136904701657289),(1434,132506990485703),(1435,132506990485680),(1436,14161100934),(1437,1121530463808970936),(1439,720663362090942603),(1440,10268786822),(1441,1253514),(1442,1085491220020101280),(1443,133055538405577),(1444,9298244509318174744777),(1447,121510733349021),(1448,747764146627912499816143650863),(1449,8560329705972183711912),(1451,16711885004),(1452,100067437764751),(1453,76171514204273961841959128),(1455,9187564045425740357849),(1457,1139547610493149365),(1458,1135044011537080521),(1459,17531343052985563827470346),(1460,4722888963654916128830),(1461,911193692718559914615343013959),(1462,8634058098081557733406),(1463,1135041812513849533),(1469,623997044361407791259610415304),(1471,139100905865373),(1474,8892393620597372199057),(1476,76171514199765411257778348),(1477,127558852821199),(1479,114363102224523),(1480,1121515068766748853),(1481,9335174029561080512725),(1482,76473745650164371560169672),(1483,1058459725174284427),(1485,932325396946477190),(1487,15089954596491553226758),(1488,127008090226895),(1490,96768768434215),(1492,14020088512500852293692),(1494,1058460275534078091),(1495,9298244509318241714379),(1496,1121528813870244045),(1497,1058460275534569670),(1498,76171514199766512648708300),(1500,932353985255563403),(1501,1013430876330262673),(1502,12987016787981905813536),(1503,1396179110363332663),(1504,13208332681419164295238),(1506,1121530462130856103),(1507,9150666051479267909830),(1511,123709018439840),(1512,8486497689285307252936),(1513,995415928669298886),(1514,118761350357193),(1515,1139547609419407541),(1517,1139547610023592096),(1520,139103322218713),(1523,1121528813870399686),(1524,1121520016837714127),(1525,9187582063123053093072),(1529,74962367014719950362837190),(1530,14161338506),(1532,114852675792881974466011165),(1533,1842004685268148230),(1534,123709890822301),(1535,1013428677374443677),(1536,1058459725644292241),(1538,1085463728873414798),(1540,1085463729074946190),(1541,932356186829086859),(1542,8486322025257252274310),(1543,896312544523829383),(1544,8633913992245169733770),(1547,936862535235526815),(1548,8634058125027579117706),(1550,13355929156954645700650),(1551,1040428282691272873),(1553,94905289007702009469853725),(1554,86441553689108172293513230),(1556,96218677100583),(1557,1089994819513213129),(1559,13651113095330338922551),(1560,113811198722191),(1561,1121523865061097589),(1563,118760544723082),(1564,9799065738),(1565,9150670557827942441133),(1566,96768432914478),(1567,12013617286),(1569,8633913992245169840270),(1570,1008894837888614544),(1572,87421443260554),(1573,936862534161784971),(1574,8523413684433464967302),(1575,127008761307302),(1576,986376289995858059),(1578,8523413689381267292294),(1580,11437499272096421175334),(1581,936862535705018507),(1583,127008760782983),(1584,113808983597131),(1585,9298244509316563935374),(1586,1121528813870399654),(1587,11585118260682304167978),(1588,8302030247448095752349),(1589,71333560143779537324466315),(1590,1121528814205796553),(1591,927828394320977935),(1594,623997044361407779714067169424),(1595,123155906691105),(1596,8264843959344266731547),(1597,67707520536664406315245599),(1598,12322934001327489499150),(1599,13577731441903123890273),(1600,113260301246479),(1602,56826413423925238221193362),(1604,27717009470),(1605,2072634),(1607,37783101309046415067316241),(1609,9150566928848098377817),(1610,1085495068646342832),(1611,2072682),(1612,12483739711),(1613,8265123232005697019962),(1614,4464548963385447268384),(1615,12322906976431257542726),(1616,1040455770549117063),(1617,12550660251),(1619,6936818044912748806298),(1621,96217066512527),(1622,127558852501670),(1623,123709286916241),(1625,11812593799),(1628,1062978720112394410),(1631,130304208887976),(1632,623997044324487282064853745838),(1633,13577348635934797389872),(1634,1121528814205984944),(1635,1085491220020134100),(1637,4612194984015730008106),(1638,12765628834750780792858),(1639,132505379938449),(1640,63145347830456800377835441619514777626),(1641,599232500292505204447992463560),(1642,131957033476281),(1643,13355929156955920621615),(1644,9298140884736309698590),(1645,1121523315976298665),(1646,321263112565330333312722423503567937839244),(1648,9335151509361906786461),(1650,70428415436174596618125454),(1651,1080981022584717456),(1654,1049465171511754958),(1655,96768768655499),(1658,1085491218744606873),(1661,74962256293718159898493070),(1662,23575750664013640577925126),(1663,316950431165883833704062992415),(1667,13208386729564038815782),(1668,128106460790951),(1671,130305752514731),(1672,623996742093032377854448730280),(1675,13356577678601401155626),(1676,87421711769690),(1678,788217906391654539),(1679,1013424278857842825),(1682,1058459725509836934),(1683,13355924648408021327914),(1686,123709890961565),(1690,623997044361407791259945992392),(1692,6899906541816393212058),(1693,1269903),(1696,8855148803289835233310),(1698,6899906541816393212043),(1699,1040432681274720431),(1700,38688983814330319892619278),(1701,9298280542513306992820),(1703,1135041812513587335),(1704,4665464295148688608783003817214086),(1706,38689205305889983759122461),(1708,8265123242997524987979),(1711,4722884429816101527578),(1712,5801348568476083368658189708288032),(1718,106390084321065885076029457),(1719,1819518574713471015),(1720,1121498024188821643),(1722,1135043461982863577),(1724,131951059410991),(1725,1139543210835968173),(1727,1085463728873529489),(1728,5111781311527983705351631355232316),(1731,1837537373954220104),(1734,1914089222441812010),(1735,1121528813467541680),(1736,932341891634380939),(1737,87421711687819),(1738,8929264587446643253417),(1740,4462595626923232900505789285925004),(1745,1013428677307007121),(1748,9187573055923462873297),(1749,37782510941179011878092831),(1751,8597218666330316988586),(1752,990912328840593562),(1753,921139219441970303187357696050),(1755,1121528813467697312),(1757,123709823328401),(1758,14314948153214964662301),(1760,10551893428619433992209),(1761,1121529912375025817),(1763,1121528813869989997),(1764,9187491980133442781341),(1765,1121520016233332893),(1769,1085491220019667089),(1770,8486484144393913065499),(1771,72845455256526777952116878),(1775,103916131229862),(1776,8929061902373466005673),(1778,9298140851200600817696),(1779,932341341543014539),(1780,1121528813870096557),(1781,76171514204273961841918163),(1782,5756032695184325312527),(1784,79167052046361),(1786,1049465170840576134),(1788,842269349196734606),(1789,94909975052706117683920943),(1790,824254950418817166),(1795,66496823744058005491163275),(1796,9039994594235728462031),(1797,1121528813870317752),(1798,9335142496116747673801),(1799,833266547921584281),(1800,6493974569610130817105),(1802,72845418363038630533013646),(1805,66196547657538609962229900),(1807,62871780292669494613074056),(1809,240187269025021027455676391430),(1812,9335174030110903509197),(1813,7674566190327541407759),(1814,9298212975316300472413),(1817,1013430326843285711),(1818,614091105900292572028834799814),(1820,98967926169768),(1821,108203104088588605979025455),(1822,1121515066753458342),(1823,7600896314764337471503),(1825,1040451924338524299),(1827,8855148809893817745441),(1828,127558852591655),(1829,1085468127255675049),(1832,6862837345655286128655),(1834,1085491219214500000),(1835,12322785372643577421855),(1836,9298140900131283918875),(1837,8117414155483744403483),(1838,106390194929469433955590176),(1839,136904298856608),(1840,136904768544952),(1841,515043206896254624415253381260),(1842,8117553796212875042955),(1843,1040445324852838539),(1848,8929061901823307538601),(1854,716158662213771398),(1855,28110587807869520008265734),(1856,71636972158769917806723212),(1857,9335174030110903435477),(1858,1121528813870252205),(1861,74962256293718160435437736),(1862,15975362285431414972430),(1863,1040445326933450891),(1864,1013430876934234265),(1865,9187564045425672847533),(1866,616566985868164852638689968280),(1869,70730204160229230425260170),(1871,136904298954912),(1873,4239479217460481894408915371786376),(1878,1139544860908814445),(1879,4722848400468722704410),(1880,842269349196734603),(1883,79172421165135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c2a08d991635 0x399c45b81bb1176 0x377c419804f008a 0x212c14888c50602) (w 0xab40f080ad0662 0xa5c4fe8263016e 0x223c03781ff0036 0x87c707401b8fe6)) (q (w 0x22dc03c8878815b 0x27f43f98e670226 0x223c419801b00e2 0x1eb43e98d268037) (w 0x29ec2a088b9116e 0x27f411580530d56 0x1ab443c808f114a 0x22fc089810d0fe6))) (q (q (w 0xc040568ddf0486 0xccc0ff859d0b02 0x78403782d71a8e 0x223c15782a70556) (w 0x223c0ff80f90036 0x2b66f483848037 0x194205bc13f10c1 0x1bac3b882c5091a)) (q (w 0x181c3ef87d90fb6 0x4412e82150c4e 0xa1c4aa83c10076 0x24ec39587451a0e) (w 0x102c5548a370dba 0x24fa07cc58308e6 0x1aac46141bb8046 0x88e32e8482842b)))) (q (q (q (w 0x2e82113c6a91185 0x144464f425d88da 0x9f60098c8884c7 0x1212146c5831089) (w 0xa4620d8c751c1a 0x204c6af85030471 0x2732149c65d0592 0x33fa15cc51d0a3e)) (q (w 0xb1c03e42c5846a 0x1d1452882c90582 0x1f639586dd058a 0x269c50781351ca1) (w 0x2c6a160ca0f1bda 0x13c2162c56517c2 0xb5667a85651352 0xb5e038844318dd))) (q (q (w 0x11021a3c6450d69 0xf3444343c188da 0x1952205c5d5073a 0x1bf41a8448384ee) (w 0x23f44c388e2890b 0x1ae45b4448d8026 0x1b7452885e1100e 0x126600983e70046)) (q (w 0xe9c3b88bc104c5 0x11cc11d87370e6a 0x4c410880907ce 0x111c22b874c84c7) (w 0x23f4471848d0126 0x88c460448d8026 0xc2a262c8c7117e 0x2252097c12f1aea))))) (q (q (q (q (w 0x21e409a8d5f06be 0x19c426c88c706de 0x4c430885d0352 0x12fc02b8dba89e3) (w 0x230c02bc4e71b46 0x6a433881a709e2 0x13e425f44f190ba 0x24c44088646897f)) (q (w 0x13e60098c89125a 0x8ce742823303c1 0x6a433881a700ad 0x2243e1405790ba) (w 0x13c445245118026 0x147617a88a489e3 0x230205dc0130175 0x23c551451f8bb6))) (q (q (w 0xfdc5a78e648acb 0xb2413f869e8b3b 0xe4e00983930d92 0x1756351858f16a5) (w 0x230a24dc49b1185 0x191433d45db8cb2 0x181e322867c8be3 0x163a323c6450cfd)) (q (w 0x195c461458f8c8a 0xb8e32282e28c97 0x15ba250c6450941 0x4c346456f8026) (w 0x195600986848c9f 0x230a32bc0130d0d 0x4c3174497892e 0x18ae009862a8c5f)))) (q (q (q (w 0x1b1232cc0130d7d 0x4c316467b8026 0x19f600986c08c5b 0x15a22b6c0130ad9) (w 0x19bc46145698026 0x18c600986308cdf 0x29fa33fc64513b5 0x4c49746858c8a)) (q (w 0x1a3600987528d0f 0x230a34fc6451369 0x4c2dd46a1960a 0x19ce33988c28b77) (w 0x2082354c0130e55 0x4c55446ab8026 0x1ad600988068d5b 0x2ca235cc64516b5))) (q (q (w 0x19145b246bf8c8a 0x1b0e3228b468d83 0x230a362c0130ff1 0x19142af46dd97e6) (w 0x1c6e00989328abf 0x2dba38fc64516f5 0x191427d472b8c8a 0x1b4e32286d289f7)) (q (w 0x2da239ac0131279 0x4c3de474d8026 0x156e009855a8ea7 0x1fba3b8c6451a9d) (w 0x4c40f47838026 0x1e1e009892c8f0b 0x29923d6c01319a1 0x4c67f47b18026)))))) (q (q (q (q (q (w 0x1ef60098d548f67 0x26fa3e1c01312a9 0x4c6af47d38026 0x876322821c8faf) (w 0x38223ecc6451b01 0x4c42647db8c8a 0x1fbe0098a288fbf 0x37823fcc01317f1)) (q (w 0x191461548078c8a 0x1c663228718903f 0x6c207fc01301fd 0x19146ca41b18026) (w 0xe2600983889043 0x34d2426c0131261 0x191446948878c8a 0x238e3228dea91a7))) (q (q (w 0x39723c5c6450f15 0x191473848fd8026 0x24b63228cd29213 0x230a364c0130d91) (w 0x4c6a445898b12 0x11ce0098472925f 0xb7a049c0130125 0x4c2b042df8026)) (q (w 0x24c63228d4a8ac3 0x1b2079c64501e5 0x4c16e406d8c8a 0x24ce3228ada85bb) (w 0x1c2e00986450e15 0x154211cc0130471 0x19140bf45518c8a 0x1e4e009879282ff)))) (q (q (q (w 0x148a031c01300c5 0x4c31445238026 0x15062a088c28c53 0x1f3249ec0131d5d) (w 0x4c2b547cd8026 0x1f2600987c88ad7 0x230a0b5c64502d5 0x4c25c42db85b6)) (q (w 0xe3e009838e8973 0x230a1dec0130779 0x4c10347fd8ffa 0x24fe6d488c2840f) (w 0x372453c8a71185 0x103c46140dd8c8a 0xb9600982e4881f 0x1ba0a7c645029d))) (q (q (w 0x4c07c406f8c8a 0x25564c688c281f3 0xa4a148c6450521 0x4c03e42938026) (w 0x4e00982c080fb 0x230a097c645025d 0x15c46142338466 0xb066e188c280af)) (q (w 0xdc22eac6450ba9 0x1d846dd43719216 0x1d864c786aa8c8b 0x1e6c54b48c3862e) (w 0x22e2485c023104a 0x23c2389c8bd0e26 0x2e441249598ea6 0x1ab205cc0230a4a))))) (q (q (q (q (w 0x1a3c34f495b93ca 0x258e32e865692bb 0x28aa4b2c1131129 0x25a642588c50eb6) (w 0x1a6443084d10ea9 0x29540f0830706ea 0xc5415f832306c6 0x2d44b48761062e)) (q (w 0x40445c88c71176 0x144c52b872f034e 0x328c08986a70046 0x91c14c81e30d66) (w 0x44c44a8a2f013a 0x342407984ce8eab 0x139418a84690646 0x23123b0c1e30ec2))) (q (q (w 0x231c05a87611026 0x243aa88951172 0x144c52b872f0202 0x44c35986a70046) (w 0x27412382991946 0x230c4b24755945e 0x1d541b28363057e 0x27414c802303c6)) (q (w 0x1d566518a2f048e 0x111c17a889b1531 0x230415e882302a6 0x22fc3aa88a5118e) (w 0x77c0ee829b000a 0xdbc3d6835482a7 0x22da1aac13f0a4a 0x15b422384551896)))) (q (q (q (w 0x34740e080b51176 0x1e6c4cb835510c2 0x209435687a51022 0x1d544528c9904fa) (w 0x54c157883306df 0x231c3aa8c991172 0x17044704153917e 0x854164858f0eda)) (q (w 0x1ab63aa8101114a 0xaf439f88ed1175 0x28c45b86ad1182 0x7740ef815302ca) (w 0x22fc3aa88c71932 0x1ab20a9c29b000a 0x22dc64788c1055a 0x22fc3aa8c990146))) (q (q (w 0xdbc45c46ad8536 0x54c3ff88330d5a 0x24a0a9c8bf118e 0x103c45c88c10bf2) (w 0xc54164875b042a 0x22dc355898f062e 0x8ac02981e314f6 0x4040a98295052e)) (q (w 0x1d5445288c71932 0x1d4a0a9c09d117e 0x54c517436f88aa 0x1ab635788b882a7) (w 0x229446388610fd6 0x214c45b47618eaa 0xfb42b684d108aa 0x22ec35788b9016a))))))) (q (q (q (q (q (q (w 0x1d846c981c11066 0x218205ac005118e 0x1cbc68e813313ba 0x1d444c28997016a) (w 0x231c16483170eae 0xfec0f18755114a 0x32640a98227145e 0x92c60640b58eaa)) (q (w 0x22da0a9c005013a 0x14c4e5424b86de 0xdbe0548a7b0016 0x1b0c061814f090d) (w 0x1a4c5dc83f907ee 0x29ec60b83d506de 0x27400480050766 0x8942c18d8c813b))) (q (q (w 0x8c46688cf029f 0x178c2c188bc87db 0x17dc011822514a2 0x24b456043fb8456) (w 0x17ac1fd88be890f 0x18d471e8e8a87f7 0x208414b84cb197e 0x163c0ff89770f52)) (q (w 0x17ac133824f0096 0x1d462f588be8d27 0x63a3abc7450d51 0xa244a2476181d2) (w 0x11342d2428998ca 0xb243f288c4889b 0x22943558a1d112a 0x122414488c71932)))) (q (q (q (w 0x28cc30e85190d26 0xfec2c783ff068e 0x17ac133824f009e 0x1a4e04988b687ff) (w 0x17dc452838d1172 0xffc35287510456 0x55e0ab8d58871b 0x540d387df18de)) (q (w 0xffe0c6818f01d6 0x75a3d4c7d10dd1 0x1ea40d281011cc6 0x255c1a180f083af) (w 0x2102078c5f103ae 0x13443f788d5091a 0x1d6c3ef8d590aee 0x3ac00a83ff034e))) (q (q (w 0x1a9c078818d031e 0x179441289850d66 0x32fc447822514a2 0x16b42e286350046) (w 0x33041028c4d0b4a 0xfec2c7822b0bee 0x13c00480050ea2 0xd741ad804b008a)) (q (w 0x10741cf8a33048e 0xe34353861d0c42 0x1f0a00ac2670bd6 0xa6c31a8cad03c6) (w 0x8c0e7888f0192 0x12c022822b0226 0x15dc1ec8b45048e 0x545528a33083a))))) (q (q (q (q (w 0x1430e83fb0b1e 0xe343538621073e 0x4ba078c5eb04ce 0x3c419884790252) (w 0xd741ad8577168a 0x188420e839f1466 0x163c00a8aa5197e 0xe34353861d07f6)) (q (w 0x1ea2078c2670bd6 0x132c06e41298226 0x3765528be70666 0x11402780f10251) (w 0x1a9c00a8a3306b6 0x17ac1c6824704ce 0x1f7c0ab82d681e3 0x32414385e50b42))) (q (q (w 0xa6c3a28a51066a 0x26143e186a9044a 0x223c01181e301b2 0xd419086a70d66) (w 0x63c07581a70602 0x32fc06e80f1031a 0xe6c20e8015154a 0x91c51986210c3a)) (q (w 0xe34353835b06ba 0x1402780450096 0x163c133822b0bee 0x563a883fb0bd6) (w 0xd741a180d50615 0x1e5c11b404586b6 0x1eec34185e911a6 0x20943cd89cf1ab2)))) (q (q (q (w 0x15dc0978b448193 0x3743aa80c881bb 0x29442f2804501ce 0x1d4411585f7044a) (w 0xe7c2f8841d0d66 0x1d841ae87f30512 0x32fc31a8ca10016 0x163c128844d0b8a)) (q (w 0x1884212861d07f6 0xd841ad86a71466 0x99c2f5801504a6 0x130443040158046) (w 0x22e2022c8bf116e 0x5600a80c9842a 0x17dc0118693117d 0x5600a85eb0456))) (q (q (w 0x23744b081750449 0x220206ec3a30046 0x21aa073c869184a 0x165c2c18a03125e) (w 0x894391893b01ce 0x3540c740e78d52 0x8c06e859901ce 0x25ac1d184251466)) (q (w 0x2c04d8071073e 0x144c35983611576 0x16b4054825306b6 0x1064220828b066a) (w 0x18842318b8f04a2 0x240413385eb002a 0x94435985130b1e 0x18842318b8f04a6)))))) (q (q (q (q (q (w 0x37600a82670bd6 0x3a3a073c75918b1 0x1a9c12980151a1e 0x3c62f5826701ba) (w 0x4a6435873510d1 0x4be45787351159 0x33bc0f180f10e31 0x2e3c22286370746)) (q (w 0x94c1278d0f0096 0x17ac06e86a7029a 0x94a06ec01504ce 0x187420e86a7171e) (w 0x99c00a80dd0c3e 0x280c66b40158bd6 0x63206ec8811106 0x67a078c0d702ee))) (q (q (w 0x16bc6834157936e 0x22b471d889282eb 0xb2403641d7915e 0x38ec44a424f912a) (w 0x24f2128c8bd117e 0x42c32942678592 0xc06042819e85af 0x1e6c4c28559160d)) (q (w 0x201433e4331904a 0xc121c6c65d1752 0x13741ecc3a1083e 0x56429c86fb0af6) (w 0x2fac36a43fb8382 0x107e261860687ff 0xe12226c4e70afd 0x1c43bf447984d2)))) (q (q (q (w 0x130624b8172891b 0x15660e0899d0349 0xe1a2cccc690af1 0x13dc5fe45c58a72) (w 0x13de0e488a10b32 0x17ae4558c9b0ea5 0x115432182b11065 0x187e2e58753088e)) (q (w 0xaa4447807b0fa5 0x187c45d407b8536 0x11f623e8b848c3f 0x6e423b82b10c7d) (w 0x77c30383a119c2 0x18ec36a44778c2e 0x33841c083d707a2 0xf5e0ef867f0c2e))) (q (q (w 0x2174310c1010d21 0x18d60d382c50702 0x1a7a31bc1a70589 0x152c40d8653966a) (w 0x1b5420f81908d07 0x6e435183d70d06 0x69c0ef82b104d6 0xca1ebc617029a)) (q (w 0x404085800b18d6 0x10a019c1db03be 0xcc42e806501ae 0x130c3ed817112a6) (w 0x69c0ef86d50cfe 0x21740b88032883f 0x11dc20f854b0372 0x1a8c59b86c70b1e))))) (q (q (q (q (w 0x5341eb86a71af6 0x18d431b81a70c2e 0x2a1c13a40338d4a 0x185c158808d00b6) (w 0x1a8c3d8858c80b7 0x22940a682c90fae 0x35fc44786a90e06 0xd9401186a50372)) (q (w 0x5c61bd82650702 0x69c6db89e317b5 0x9940b8885c84cb 0x31220b8c0330702) (w 0x21740d3805b01ee 0x16e0b881b90d22 0x185c21785cb08f9 0x6340aa8c4881ef))) (q (q (w 0x1b0c32140d781ae 0x22f213ac5cb029a 0xc413a807b0d7e 0x20cc2a6881b09e6) (w 0x16c07b87491096 0xcc30b814d0d4a 0x35c1358cc480f7 0x1b54351865b049e)) (q (w 0x1d24452884b00f6 0x1a9c30b814d061a 0x5c402d80f718ee 0x99445d81a70066) (w 0xffc66340338066 0x152436a86750e0a 0x239a02dc3810c2e 0x1d1445588e9023e)))) (q (q (q (w 0x223c2ea86a90e36 0x2a4c223829b0552 0xc34268868f07fe 0x19d4011803303b6) (w 0x185c0a686a70daa 0x35e361848680f7 0xaa453040f78852 0x121a0b8c1db198a)) (q (w 0x10a40b880f718da 0x19d42c7807b0062 0x53418686d50d46 0x16c35283810c2e) (w 0xc430b861e80f7 0x16c01180331036 0x15345ab807b0a36 0x2cd4595405b80f6))) (q (q (w 0x29bc080887880f7 0xb24011868d0362 0xcc35288b9114a 0x1f4a02dc05b0d4e) (w 0x16c0a640f780ee 0x996011868c80b7 0xb3c133426b8592 0x1aa439182eb1ac2)) (q (w 0x8c02d80330d4a 0x223c351814d0d4e 0x2c5d2815684eb 0x97445b80fb00f2) (w 0x8a413a86c71942 0x20cc43c82cf09ce 0x16c35281cd0386 0xb24351858f0046)))))))) (q (q (q (q (q (q (q (w 0x55e0a686a7114a 0x223c6028a91052d 0x22dc05e851101f6 0xac418986c70c7e) (w 0x77c0e98879059e 0x40435388a50c2e 0x8c02d80330d4a 0x4fc13340bd82ae)) (q (w 0x223c45c8861114a 0x2efc45241578552 0x70e01186a90eb2 0x16ac1d182ed1171) (w 0x1d6c0e141d383c6 0x2f40a686a7061a 0x1aa40e980e6817b 0x18f427e8447116e))) (q (q (w 0xaa461d868b0c7e 0xcb41338879111e 0x2314430884b027e 0x8c30b82c91172) (w 0xc343ad88bf0b1e 0x1a9402d814d0d46 0x111c16285ea81cf 0x8c30b81570c7e)) (q (w 0x53435188bf017a 0x39c352803300b6 0x1ef445d40e78d4e 0x1a9445c886105aa) (w 0x39c05e805b0066 0x1d145a840339916 0x99c3548133059e 0x8c14d82a9111e)))) (q (q (q (w 0x18fc223803281cf 0x1a9430b8c8b01ce 0x22fc05e814d00b6 0x294438940338d46) (w 0x2f60118429044a 0xc4347890d0da9 0x643c0822b017a 0xcc0b886a503b6)) (q (w 0xc34351814d0b1e 0x185c31e863f192e 0x37544048e3a817b 0x2f444782670d56) (w 0x16c352863d0b5a 0x163c01981710046 0xc3430b86a3029a 0x7b43e140bd992e))) (q (q (w 0x223c13382351baa 0x1a9405e829b0552 0xcc0b8802300b6 0x185c351814d0b1e) (w 0x1a9c4528c97061a 0x76c11f80188067 0x2de05b88b880b7 0x150a05ec7a50ad9)) (q (w 0x19406740e781f6 0x7b445e41578562 0x70e02c8a1882e3 0x61c08289990f81) (w 0xacc0f0837f01d6 0x14fc0e18c7b0f12 0x69c2a1802d02ae 0x39c1d08c77199e))))) (q (q (q (q (w 0x21e442e854b0a9a 0x70e1c982de82af 0x74e43281ad11b1 0xbbc1b9825b0505) (w 0x35bc3264229869a 0xd443d8822d0b0a 0x1bd43da87690452 0x6540a081ed03d6)) (q (w 0x70c3468317028a 0x1c0c3ac87450592 0x6563558a1d0d52 0x16b41b881e31959) (w 0x8c35480bb0e8a 0x115c44786251af2 0x5c005808d1066 0x8a603885170632))) (q (q (w 0x225411487d31179 0x2c0468d790226 0x189418c888f002e 0x8c0cc422980e2) (w 0x2b7418181e0845b 0x96e15682a91c16 0x204a12ec39f0be1 0x231c45c88610a4a)) (q (w 0xa0e26288c484eb 0x3464162ca75118d 0x1d5444742cf8d6e 0xbae2fc814e85ab) (w 0x3da181c33912f5 0x2e6c63b40f78542 0xc6619180f28543 0xcb637f8bc50aa1)))) (q (q (q (w 0x10fa19cc72d0ad9 0x22ea1b8c091129a 0xdce25a86ff01fe 0x45406f8b9b0889) (w 0xe06011877e86f7 0x69c63b81730af9 0x21e41bd84c90702 0x62433843d780e2)) (q (w 0x1042a783ff834e 0x12cc25b837b0092 0x45406f800b07ae 0xf5e03b877e86f7) (w 0x107e4258833035e 0x107a1bdc37b0889 0x524071441f8046 0x20dc418839701c7))) (q (q (w 0x11de6f8884a885f 0x107e43c8107083d 0xfa62a883e9114d 0x5ca071c0e31245) (w 0x1e640c781d5096e 0x143c28483410a36 0xd8c45c86cb0912 0x11dc3e6447d86ca)) (q (w 0x351453487d888ef 0x1a6c0f082bd00d2 0x1a7c0bf8a550966 0x11dc28983630d4e) (w 0x379c672804708fa 0xa6418f831d0886 0x14c02889fd052a 0x132408a800b07ee)))))) (q (q (q (q (q (w 0x8c20f888f01be 0x21e41bd83df020e 0xdec08a80df162e 0xc7e08a8b38852b) (w 0x107e45c80e31149 0xdca23bc0691175 0x2534238846b07d2 0x132408a844308de)) (q (w 0xc7c14a8091063a 0x179c2d68074863f 0x3fc0128b930d36 0x1f8c50e86510e96) (w 0xafc13e86ab1242 0x122401183e90642 0x125c22384c9022a 0x16bc3854025896a))) (q (q (w 0x1a447788eb11ce 0xc860f18ae30d36 0x94190832d0439 0x12d426481150046) (w 0x11ac2a184970b1e 0x110c237894d08e2 0x24418f810710f2 0xdec1fc83f7052a)) (q (w 0xa561a08920804b 0x37c08a80250015 0x12402083fe804b 0x11c0288188863f) (w 0x236407188aa8643 0xcb60e4832081c7 0xdce3bf80710889 0x920e3c1c71c0d)))) (q (q (q (w 0x1dcc3ae4025899a 0x9f43f1846d088e 0x20f21f4c02306f7 0xffe417883b1c76) (w 0xce2162c2c51149 0x250c222844707be 0x111219cc017003e 0x148419c447d9a4a)) (q (w 0x38c1a0855a898b 0x75413789cf10f2 0x604244891d02ee 0x1a8c1ef8117000a) (w 0x336419c417781be 0x22d20eac87f10fa 0x2efa0a5c14b098a 0x225c4548c930632))) (q (q (w 0x263c3d2856f0296 0x10bc38e891500ee 0x250c223839701c6 0x133400b844507be) (w 0x9408b818103aa 0x223c358848901be 0x111422386a302ee 0x8c08b80171286)) (q (w 0x12dc1cf80df004a 0x1334113869f0966 0xfe41b9414b8992 0x110a0bbc0230016) (w 0x111c3714181891a 0x222c00583f9087a 0x8c0bb887f10fa 0x52c0828c770d46))))) (q (q (q (q (w 0x28620a5c4cd01be 0x388c454417781be 0x39642628529109e 0x8c49087530e36) (w 0x111c35880e3001a 0x11141ef814b012a 0x45c0ea84cd002e 0x122406f802502ee)) (q (w 0x5dc2a140958d46 0x13340a58b97012a 0x37c61c40958d5e 0x52e2d68a2681c7) (w 0x13340bbc0e30889 0x7b40a5888883ab 0x220452680bb0b06 0x21fc44289371a82))) (q (q (w 0x52e43a8883105a 0x16b43a68c331081 0x20f41ff858302ea 0x7b4355880901ee) (w 0x217c0d9819c84df 0x9ba18cc83f11d6 0x1aa43ac81ed135e 0x239c0d983d684df)) (q (w 0x9bc44a41b39076 0x1c840a583190366 0x315413e88250fc6 0x141b88c0b111e) (w 0x1224011896b03aa 0x125426684c9004a 0x145404a849b0b1e 0x6ce49a82988297)))) (q (q (q (w 0x15cc05089351b21 0x30320eac58f18aa 0x82c050826f926a 0x82a0eacc3703aa) (w 0x35c44e1431998aa 0x7dc758821d03c2 0xc6600e83191132 0x71c18c885d0529)) (q (w 0x285c048844500a2 0x7408b8aad03aa 0x21e40128023186e 0x2542c780df02fe) (w 0x1a7c25984b7073e 0x7560a584c9099a 0xa560d3832110b9 0xad20d9c0a10365))) (q (q (w 0x111215ac397038e 0xc660c483210082 0x67c28583931935 0x225418c834103a6) (w 0x74e01182b5034e 0x1e6c0e980490f71 0x6cc44788250e42 0x12240118005022e)) (q (w 0x12cc25b80df10f2 0x52c26484cd0d3e 0x6ce012809503aa 0x100400580170889) (w 0x1a7c1cf80df0366 0x2540a584c9099a 0xe7c20081768367 0x52c26484cd0d3e))))))) (q (q (q (q (q (q (w 0x142445c4177812a 0x1a9c412879b139e 0x1c4222802307be 0x20ca0e9c0230efe) (w 0x4cc03b81d3038e 0x223c1dd89210efe 0x5dc0028899022e 0x12cc0ea8c4f0366)) (q (w 0x8c34f858f096e 0x132401280df0912 0x21e404a814b099a 0x20c4f782d082ef) (w 0x226444787e700ee 0x1d641a480370046 0x8c35489210efe 0x74e0bb85128367))) (q (q (w 0x223a0c0c0230301 0x1c84038839704de 0x1401188250efe 0xf4c3258b8a83ab) (w 0x25340ea80a10e1a 0x24941cb41d5892e 0x6044a681d5111e 0x2540a5802303a6)) (q (w 0x13340bb849710f2 0x253463b4181804a 0x74e0c08177092e 0xfc402382b70741) (w 0x74c63b809106e2 0x45c2668177092e 0x6040d380df000a 0x5c60c4047804a)))) (q (q (q (w 0x52c04a84cd0016 0x30c2023c0df008e 0x38cc221409581be 0x11c26680951832) (w 0x5cc1ee843e812b 0x1ebc200414b892a 0x118474d4177887e 0x21220bbc14b02ee)) (q (w 0x5c08b80ab08de 0x9406f809502ee 0x5e02384cd0992 0x25622285f30531) (w 0xdea055c5ef189d 0x25444780ab1592 0x119c0b9846d096a 0x2924221844507aa))) (q (q (w 0x8c5fa801701c6 0xfa200bc047099a 0x256447858f18aa 0x1114038877f10f1) (w 0x15e40d3809507f2 0x140b984970966 0x6cc00940958046 0x4e01184a110f2)) (q (w 0x12cc009877d0295 0x15dc0d381cd0392 0x133404a8ba10afa 0x5c0028117111e) (w 0x132402380df004a 0x5c26686188027 0x3cc0918578812b 0x5cc24a84970966))))) (q (q (q (q (w 0x11c2648013012a 0x9400b8005022e 0xcb4222401381be 0x107a04ac31f0ce2) (w 0x270c10e88791132 0x163c04a85790246 0x29c424b84b7096a 0x119c237817308da)) (q (w 0x302c0a5844307be 0x45c00988510142 0x13340238017000a 0x37c24480250992) (w 0x303404e83468027 0xd1442880530b1e 0x1d5426684950016 0x2a40b980df0222))) (q (q (w 0x1f8c3ae40178026 0x5cc00b8496804b 0x1bfc13e8024802f 0x4442c7802318aa) (w 0x444266847c804b 0x9400981a301be 0x12d42368467088e 0x4c0b984b10ee6)) (q (w 0x5e2608017111e 0x15e2012c4cd1771 0x5cc25984b1002e 0x105c0a68554802f) (w 0x12cc21f814b0942 0x15f42bb81c10346 0x4c06f84c9099a 0x5e0098113002e)))) (q (q (q (w 0x2304452879d118d 0x11e43088bb117e 0x22ea04ac1130025 0x26c4463409d802e) (w 0x22e442a80230062 0x28bc22183f7088e 0xf7c24484c9099a 0x37c2148517013a)) (q (w 0x44459c40ab8026 0x3cc0a640e38026 0x1d6c4d888c701be 0x122418a88b90646) (w 0x1aac4c7889502e2 0x5c6606888e8297 0x44404a80230296 0x52e00980e3013e))) (q (q (w 0xf4c1b781030e5d 0x192a081cb8b18aa 0x52c5d081030b1e 0x44404a801701be) (w 0x14c00980e30992 0xfdc1fc805107e2 0x2ac04e83df01c6 0x1f9200bc0130202)) (q (w 0x274c22240518592 0x37c00b84cd0222 0x69c01240178026 0x4e00980e3002e) (w 0x162c2ed401797aa 0x9e44884025844e 0x2ff45a2405395d6 0x36f204ac39f0736)))))) (q (q (q (q (q (w 0x4e43d886eb06ce 0x7ac13382c9027a 0x7420a409d83ca 0x4c4a340ab8666) (w 0x37a071c4d101bf 0x52e5d8810396ae 0x268a0bbc4e501bd 0x7820c0c0df121a)) (q (w 0x66a055c0ab03f2 0x2cba0cdc07f028e 0x66c0cc877f0286 0x22ec4258543040e) (w 0x8c354872310f2 0x144c358858e8333 0x2c6c0ad83828347 0xd240228a831176))) (q (q (w 0x13fc1c388790292 0x7260a688c68367 0x6ce2ec82350366 0x176401189d108e5) (w 0x24c2fc81c883a7 0x256c0d988c10046 0x8d40e984290046 0x43c73e41b387ce)) (q (w 0x10d42ca8a38821f 0x74c0a641d58bda 0x43a0fcc3e7046a 0x1d140ea81098212) (w 0x36435484731316 0x8c0fc88c7008a 0x8d445e85d90852 0x18fa087c1b307ce)))) (q (q (q (w 0xb5c02241d5999e 0x10a42f681b30bb2 0x43c44a82350712 0xf9c0e981c9117a) (w 0x1140e4410f846a 0x11621485d9046a 0x183c5ab8bd714cd 0xcdc49841b38c22)) (q (w 0x4243a741c98b92 0x41c49486e30332 0x1afc1d08a311176 0x8c309860d16ae) (w 0x6cc46384ff0852 0x7ec0e485888213 0x13c428841c98b92 0x37c45b80230212))) (q (q (w 0x524309822716ae 0x90c35888a510f2 0x7240f081130d5a 0x148435641098366) (w 0x2b4445d892915b2 0x230431185ad0cb6 0x37c705869d0d32 0x77c0d988c70bee)) (q (w 0x150a0e4c1090666 0xb7472b41f98226 0x148416785bd10f2 0x19f40c7829d053e) (w 0x196c184862f0cb2 0x1a5c4ef87e91382 0x1e943d587a708a2 0x25fc2b785ad10c2))))) (q (q (q (q (w 0x22dc49481f912e6 0x107421288c11346 0x22ec30584210832 0x13442728b5709da) (w 0x42417383330392 0x1a042fb86b1114a 0x6cc46382430b22 0x63e26d86868213)) (q (w 0x212c41981af10f1 0x22fc32e82e8835f 0x6ce46288b9118e 0x20604380810dd5) (w 0x16d42cb83bf0ca9 0x2443fa86d0810f 0x726222843d099e 0x8720fcc0231361))) (q (q (w 0x20fa0fdc0df09da 0x6b40d588eb0c8a 0x6ae43688851c8e 0x223c47d875712bd) (w 0x160c47d41ad8046 0x9be011827c8487 0x15ea13ec0230d0d 0x248215acbcf0a8a)) (q (w 0x8c14242b78046 0xa060118280850b 0x672143c023050d 0x8c0cf419d8046) (w 0xb3e0118314833f 0x2232168c023062d 0x8c3d142dd8046 0xc26011878c85d3)))) (q (q (q (w 0x89218ac0230d55 0x8c35a42258046 0xc6601189f6862f 0x1c6a18fc02315e9) (w 0x8c513432d8046 0xd06011894a8673 0x1d321a2c0230e69 0x8c3a9436f8046)) (q (w 0xdee011878486e7 0x32721c1c023191d 0x8c41143938046 0xf5601187c2872f) (w 0x1b921ebc0230aad 0x8c37043dd8046 0xfc601186de87d3 0x21321fcc0231bc9))) (q (q (w 0x8c0f743ff8046 0x100601185e883df 0x24a20bc02308e5 0x8c22740938046) (w 0x7ce01181f28833 0x8e220fc0230ac1 0x8c29142398046 0x109601184ee8843)) (q (w 0xef21c7c023071d 0x8c0d043bd8046 0x81e01182068343 0xb9205dc0230175) (w 0x8c27c42e58046 0x1f6011807c885f 0xa4a21fc0230e7d 0x8c07c42938046))))))))) (q (q (q (q (q (q (q (q (w 0x98e011826281f3 0x3702176c02305d9 0x8c111444f8046 0x9d601182748447) (w 0x92a094c0230251 0x8c175424b8046 0x118601186e285d7 0xcc2180c0230601)) (q (w 0x8c0a743318046 0x119e0118a38829f 0xa0a097c023025d 0x8c18842838046) (w 0x11ce01189588623 0x66a0cac0230329 0x8c0c7419b8046 0x8e01181b2831f))) (q (q (w 0x2bac4378759059d 0xada0d9c89f111e 0x64c1af42cf8266 0x816102820a86bf) (w 0x1c3a05ac30d0169 0x211c338420b8f3e 0x1c8443c819d18ee 0x20ac038809f01b2)) (q (w 0x107c63c88aa88fb 0x12941b9441f90fe 0x1234089841e891b 0x290424a859d0372) (w 0x20ac1e08441088e 0x1acc23e83f7138e 0x11f60f187188373 0x27f414c83a3142a)))) (q (q (q (w 0x6e410a83f71816 0x22fa246c049009e 0x22f224dc4b90d5e 0x126c45244a194f6) (w 0x4cc162848d111e 0x12fc1118888891b 0x19c40d4888b1106 0x6940d381ab10ba)) (q (w 0x6ae1af81a70d5e 0x6ac048809f0ce1 0x21820d5c1b9042a 0x27c43c88a50416) (w 0xb1424681ab00e2 0x8d417584a08417 0xd7e45288c7117e 0x169c12082bd19dd))) (q (q (w 0x7fe4fe81ff19f6 0x249a15ec9090579 0x4a40978879026a 0x90415e8cef03c6) (w 0x3642094c3a30456 0x4a402a8a570dda 0xfdc60581ff0226 0x15610a86af0b1e)) (q (w 0x154447835f1181 0xb140dc821507ee 0x156246820b0d5e 0x107a094c20b1c85) (w 0x125428c8b0d01fe 0x243c220846f129a 0xfdc00281290226 0x82c16281ab0372))))) (q (q (q (q (w 0x72202ac055091a 0xfdc2ce839b075a 0x2440f741298026 0x4a402a412f80e2) (w 0x15635286b30372 0x2252094c1db0411 0x6a20d5c8a50fae 0x69c42e8671106a)) (q (w 0x140278c0c8373 0x15405083f714f6 0x231433584728393 0xb1428d890d09f6) (w 0x1fb424a859d0a32 0x243c4158a410c72 0x226410a8441088e 0x29ec02a81c90d4a))) (q (q (w 0x1d720f7c0a107ee 0x111c487890d110e 0xa6c1fb86a50882 0x7fe050826f0fc6) (w 0x1254263871f0eb9 0x9bc3f181ff0a32 0x111c4878c0b03de 0x1a9453d82150882)) (q (w 0xa6c05083f70392 0x243c3b1881683df 0x7fe1fb80a10882 0x7fc0f7847d19dd) (w 0xe8c0e482150d5e 0x2841fb8a7b1816 0xfdc2998db08393 0x7bc0b9844083df)))) (q (q (q (w 0x28d428c417387ee 0x7be0b983f70026 0x2d3c0b98c450349 0x107a0ffc3f7121e) (w 0x146c5a781ff06e6 0x111c48781730fda 0x36c41fb84410d66 0xfdc0f784411482)) (q (w 0x22ec223837282e7 0x69c28c851b0882 0xfdc62880990026 0x1fe445541ef82e6) (w 0x7fe40688f110ce 0x20440ff885d06e5 0x1d8c220844704de 0x1464352859d0a36))) (q (q (w 0x5cc41583f70d66 0x25320f7c1ef0d5e 0x5cc1fb8441092a 0xeb41b841ef83de) (w 0x5cc1fb81ef073a 0x2400282a082e7 0x19c20f7c173013e 0x38cc2bd41ff8a72)) (q (w 0x69c0f781ff0a32 0x5cc04f809107ee 0x75c1c080dc83df 0x19b452f83151012) (w 0x350402989ee83ff 0x14e04f8091025e 0x19042fb85ad03fd 0xa6c0298a410c7e)))))) (q (q (q (q (q (w 0x3154437874503ce 0x125435786b30b1e 0x7244478055000a 0x7bc0b9809f00e2) (w 0x37443b4005842a 0x10e431f819d0bee 0xa6c0298709099e 0x1c843a28a5f03ce)) (q (w 0x60406c886f0cda 0x1435986af0a32 0x223c02a83f7042a 0x5cc04f80710392) (w 0x245405e400583de 0x216c20c888a80a7 0xd1441d40bd90fe 0x2f40d0883d13de))) (q (q (w 0x85435280d90e42 0xf6c22083a3088e 0xfdc41584450782 0x1240b0813300aa) (w 0x223c357800502d2 0xea41a240bd8392 0x75c0f686f70b62 0x37613388b1115a)) (q (w 0x220c43b82670429 0xb2c168412f90ea 0x22bc04181ed01ba 0x1d640e182df115a) (w 0x85418a880910de 0x1abc05e812f112a 0x223c02a80370852 0x5a40b781330392)))) (q (q (q (w 0x140248a7b000a 0x96439b400587ee 0x1261f38d270bc2 0xf543f185930c59) (w 0xf41a9405584de 0x3ac33440bd86a2 0x97c33d40dd8ffe 0x29b445f412f86da)) (q (w 0x5ce00e800a82d3 0x244c3ff837f0181 0xcf427981308183 0xa402c800a8263) (w 0x244c39881a70196 0x333c2b18c771956 0x24a014c56318ee 0x3e40a741a18bf2))) (q (q (w 0x1484029839081f3 0x94c0948c1080a7 0x17043c58b888253 0x75e15984128393) (w 0x79e04283a70869 0x7be45c81491149 0x441df86eb0571 0x50c282842d0862)) (q (w 0x148420041ff8336 0x82e1b287d68413 0x2312120c2a718ed 0xabc01442538cd6) (w 0x137469683048053 0x210c0da887284bf 0x21c40da8840854f 0x2ff436185c48573))))) (q (q (q (q (w 0x70c71f82de857b 0x22ac746886e8387 0x6d4430430591d2 0x4142a143539066) (w 0xdc60ad81ae86bf 0xeb62a183a98352 0x38e21edc1110751 0xa5e14b8299043e)) (q (w 0x4441af810507b5 0x6341b28222820b 0x1643578161117e 0xd7e63b885d034e) (w 0x57624e815d0a31 0x16b40958e110681 0x231427686851386 0x9c40ea88c106be))) (q (q (w 0x3ac3958479070a 0x22fc0e38e1b031a 0x2c02c86af02c2 0x4140d3821502ba) (w 0x1adc63b885d0a86 0x170c1d885a88257 0xa6c5ac87d3117a 0x31c067888f00e2)) (q (w 0x1640d38ccf0052 0xb442e81050016 0xa61868c770a86 0x10cc31883a3149d) (w 0x31c06780710536 0xa1472488bc82bb 0x75643787450fa6 0x21e43d9827905a1)))) (q (q (q (w 0x9c464081d484e3 0x3720eac86f0eb2 0x8ac50f835106ca 0xf240ea888f0aca) (w 0x2304229815d07a6 0x1f8c4c587030052 0x22ec36280d910de 0x16445281a70592)) (q (w 0xb442e81050016 0xa645b8c770a86 0xa406ec1071129 0x2d3c29e891f0a76) (w 0x4ac00285410a86 0x2174082800b02c2 0xa61f2854301f6 0x71c0c680eb08f1))) (q (q (w 0xf245e9812b80b2 0xe8401680c7018a 0x1341f98e1b123e 0x21742a181a700b2) (w 0x4145a086b718ee 0xa41f289930a86 0x2a014c10510ba 0x69c4d240c5820a)) (q (w 0xa41b880290a72 0x6a4322867082c3 0x15e2014c02902c2 0xae20b0c53907f6) (w 0x32bc14882a70cd6 0x14cc304899f12aa 0x15e43af857d0a36 0x2a0c6c84b034e))))))) (q (q (q (q (q (q (w 0x4140c687f50a6a 0x4040b086a50216 0x4040b082c5034e 0x4140b281a70d4a) (w 0x596082816482c3 0x212c0da8c511065 0x414430800b0202 0x1c020c6c1a70216)) (q (w 0x40429c86fb07b2 0x58424a8165031a 0x42c0624161834e 0x1d3a0b2c029018b) (w 0x59408081a718a2 0x1f5a014c02902c2 0xb5c3104161858a 0x32c110803482cb))) (q (q (w 0x4043a7418d818e 0xaf42bc416582ca 0x7563fa81b58b32 0x404110c3531095) (w 0x9e60d381d504e3 0x97a148c1a7179d 0x2c273815500c2 0x69c2a3810b0afe)) (q (w 0x1861388291020a 0x2fe0808b1b017d 0x10405f854704f1 0x3140aa89c9167e) (w 0xa41388061034e 0x6ac113404182ca 0xa428e88a5016e 0x44c6c982c508fe)))) (q (q (q (w 0x31423a87f5069e 0x632030c1650082 0x15f427187f500ba 0x69c0468105147e) (w 0x174237806080bb 0x1060b28041018a 0x13c202ec15b0351 0x6d2030c04102b6)) (q (w 0x19c42738029034e 0x1860208061035e 0x133a046c2ed117d 0x89c45f40bf892e) (w 0x236113808c818b 0x39e020806101cd 0x10c36a80eb0c0d 0x14840d588c706ca))) (q (q (w 0x69c499830915ca 0x7bc45d88b910ba 0x13ac26888790052 0x556020854309da) (w 0x223c640873d0189 0x1f0425e829b0ffe 0x10c3e880eb025a 0x22e44528543034e)) (q (w 0x31dc42e8059116e 0x63636e890a818b 0x1c8412a83010df9 0x1e1c49380bb0426) (w 0x16bc1ee889501b2 0x2ee46288bd01fe 0x1c446380c10979 0x12e416f8521111e))))) (q (q (q (q (w 0x225409381210612 0x63445f848915ca 0x3141b280bb0dba 0x22e4452844702aa) (w 0x21e401481ef1176 0xdc45b8ccf1182 0x414073800b00b2 0x13ac2688c7710ba)) (q (w 0x247c20e84ed121a 0x2ee02080610a86 0xc2417685211509 0x111c26880bb0746) (w 0x22ec45b80291172 0x18463b8ccf1182 0x83c16840bb8082 0xbb41778759047a))) (q (q (w 0x1b24135825710de 0x22540d582c90386 0x21e401481ef020e 0xe8c04680c18082) (w 0x22e44528543088e 0x2c01b8029116e 0x414020806101ce 0x148415d8a96811b)) (q (w 0x22e406c83ff0f36 0x21e401481ef1176 0x133c244804100c2 0x10a046c08d0176) (w 0x21740d3800917a2 0xd945a080410052 0x7bc08281070356 0x13841ce88790052)))) (q (q (q (w 0x10442e854301da 0x135c18083e08177 0x14342b488c5091e 0x146c0ab86b90e2e) (w 0x3164c287211172 0xd942a181070355 0xa40f781a70086 0x39e020885d10f2)) (q (w 0x229407380c501b1 0x21e401481ef1176 0x2ec07d86cb0082 0x3b427084a3116e) (w 0x2ee020885d0a86 0x2bbc1b2865b07ad 0x125c07d8043118e 0x120405d83870ce6))) (q (q (w 0xe741cf84e101da 0x217445c88bb011a 0xa40d380610a86 0xfaa030c4470082) (w 0x16bc26b83410c06 0xb9c107832e811b 0xafc170826505a2 0x234462866f004a)) (q (w 0x1d645418569025e 0x26144cb89c10fc6 0x19b4137886f0f36 0x148401b889501b2) (w 0x3ec4638b43020e 0x10a42238673092e 0x46445c88a510ba 0x22ec45e894d0946)))))) (q (q (q (q (q (w 0x230443c802903de 0x150c232891f01be 0x1840208c7708e2 0xd944438042804b) (w 0x3ec4638521085e 0x22e445281a71726 0x22ec42e854301da 0x10443c802903de)) (q (w 0x2a0c1ef8cb8811b 0x22ec45c88c70046 0x206c07d80428047 0xd942fb822b0046) (w 0x22540d5862b0d92 0x23446280ff0b5e 0x9bc06c87e30f36 0x22ec0f788c1004a))) (q (q (w 0xa408281a710f2 0x11ac23888a5088e 0x22f442e894d01da 0x31dc232891f01be) (w 0x8e02080610a86 0x11bc0d784f70ce1 0x8e02080610046 0x139c2bf801717f9)) (q (w 0x69c0d78c770ce2 0x5c5fe84f0804b 0x10401181a70afe 0x18604d888e802f) (w 0x26c2ee8d0f1809 0x9404d8a3a811b 0x28040f180230082 0x110c1d1808d1182)))) (q (q (q (w 0xc54404809b0882 0x22f44628023004a 0x3ec150408d8082 0x47c06e40bb820a) (w 0x2eb406588bf0536 0x2ec07d800b00b2 0x21bc3a2808d111e 0x8c0128105034e)) (q (w 0x5c45e88a510ba 0x387c5a0408d8082 0x5c42e808d005a 0x8c0128105034e) (w 0x6dc45d40178082 0x5c27388c5020a 0x16b44b388c0811b 0x1f4c500859b0536))) (q (q (w 0x24645d980710746 0x2ee0f683151012 0x22fc08f8e2b08cd 0x23444a81ed0176) (w 0x69c447886f0e8a 0xe8403388bd114a 0x8c01284eb09c2 0x5c27388c510ba)) (q (w 0x3d4460408d8082 0xdfc18382db118e 0xabc12080f103c2 0x22fc2c583df0056) (w 0x246c06380cb0796 0x2c046809b1802 0xa408281a71136 0x19c46288bd09a2))))) (q (q (q (q (w 0x9427584e10742 0x5c273885d0046 0x1742a140178082 0x8c0208025002e) (w 0x9602083ac802f 0x8c02ec1a7147d 0x82445d408d804a 0x17741ce86528177)) (q (w 0x22ec2b3815c818b 0xb407d800b00b2 0x21740118105034e 0x2252073c04118ee) (w 0x2b04083848900a2 0x31446081bb01ce 0x262c3f180250046 0x19743368a3701b2))) (q (q (w 0x22f413780bb0bee 0x22e44628017116e 0x14604688a50052 0x134427581bb0de1) (w 0x197405d85f700a2 0x22e40128023118e 0xa404688bd118a 0x5d42018c2880a3)) (q (w 0x206c03388c1084e 0x1384275891f104e 0xa640478b4080cf 0x314460817503c6) (w 0x8d42fb888f00ce 0xf9c30d85e10456 0x41435188bf0b06 0x231445c8c7710ba)))) (q (q (q (w 0xc54404866d14be 0x22ea033c8b7117a 0x142062c5af18fe 0xa404688a500ce) (w 0x9400b80230082 0x1c43e9888e80a3 0x33c063829b0ffe 0x19e02c80eb023a)) (q (w 0x23ac48b842b0c55 0x148416f85f70c16 0x22fc1d082fb084e 0x125c28783ff07ce) (w 0x3643cd88b90912 0x236463826f0fc6 0x2dfc04681271581 0x1f04063802b005a))) (q (q (w 0x6240c883210266 0x164083889500ce 0x31dc45b88bd0016 0x15c0118105034e) (w 0x3ec01483870082 0x113400b802500a2 0x5c0128051070e 0x5e0118029034e)) (q (w 0x1bfc460865b07d1 0x78440d8e15118e 0x387c45f802b005a 0x150c0d38091175a) (w 0x9628d8c7710ba 0x4141c382c11682 0x69c72f854309da 0x2ed433c87d480a3)))))))) (q (q (q (q (q (q (w 0x2c5d680251136 0x157c40d888701f6 0x13b463b885d020a 0x1440d38e5f0a86) (w 0xc8c1358894804b 0x1a7c6fa869d020e 0x41402880250e82 0x69c72f854309da)) (q (w 0x3cc676897a804b 0x41c44a826b0646 0x1462a180fb09da 0x10c1838b7f08f1) (w 0xac092811d1386 0xa8402c8e1f0196 0x41402880fb0016 0x942a18c7710ba))) (q (q (w 0x5c0d38e5f114a 0x14601480410046 0x71c23c87c10195 0x225202bc0590086) (w 0x2360d3810700ce 0x33c06387c10255 0x2c04680568123 0x1440a682c101f6)) (q (w 0x21740148105004a 0x13b445e88a518ee 0x69c0118e5f0a86 0x24200bc0170082) (w 0xc2445d402580b2 0xabc384405189a2 0x22dc28d80511182 0x197432a40518302)))) (q (q (q (w 0x23601188b280af 0x67a048c81d111d 0xcc406c80850e42 0x39e45d8879118a) (w 0xf7c2fb859f0be9 0x22fc286862b099e 0x8ac3cd87e30912 0x36413783ff0ae2)) (q (w 0x16b408388950d92 0x5ac460892909f6 0x21e445d81ef01ce 0xe1c35f881b118e) (w 0x22e4452885d0a36 0x37c04688b70052 0x302073c041002e 0xffc24484cf0746))) (q (q (w 0xdc45b88b9114a 0x7bc08280fb0016 0x24a402088790052 0x5c06f808d1176) (w 0x32c3ff888e8183 0x14843e080eb032a 0xd9406087d10322 0x21e445d81ef0356)) (q (w 0x22e44528023034e 0x2c02c81790052 0x31dc42e810501f6 0x2254020808d01ce) (w 0x1f0474040c1820e 0x3c61588dd70c7e 0x62402181330415 0x3ac0eb81e081eb))))) (q (q (q (q (w 0x69c06080f101ea 0x2c02c88a50046 0x31dc42e810501f6 0xa40738041011a) (w 0x3060838895002e 0x223a05fca59017d 0x3d652980f1855e 0xe8421385f704e6)) (q (w 0x7841f38307017e 0xb413488bf16fe 0x31c06582270056 0x10c09987c106ca) (w 0x8c0d38189052a 0x22dc01488b9114a 0x2c02c801701be 0x31dc42e810501f6))) (q (q (w 0x3040738041011a 0xc14229873c8087 0x89c15988bf035a 0x1ffc0388b7f111e) (w 0x33c06380250536 0x229401181a7023a 0x37c45b80291172 0x3ec0058059002e)) (q (w 0x3040738c77020a 0x23442e804301d6 0x9b466e40258082 0xac01681e10742) (w 0x1f443e080c70196 0x10c07580ed004a 0x31dc005805901ce 0x4140d3808d10ba)))) (q (q (q (w 0x3ec01180410052 0x1f040908186804b 0x8c0d38127018e 0x3ec00580590052) (w 0x139c63b885d020a 0x231a016c041004a 0x217428d881b1752 0x183c52e88be8087)) (q (w 0x109c3b5812b0bee 0x19b452f89c10086 0x217402c88a5034e 0xa6c51e404398ee) (w 0x109c3b588bf0bee 0x223c0218387044e 0x13404787c1116e 0x229401180710542))) (q (q (w 0x13ac1d080291172 0x16427688c509c2 0x217408280fb0016 0x10401284e718ee) (w 0x1872026c02d06ca 0x109c1f385f701ea 0x71c14a88bf0266 0x16445c8387044e)) (q (w 0x23645b8c7710ba 0x109a05dc5f70175 0x31dc42e8059052a 0x144021888e817f) (w 0x2ec05f8a810306 0x9a45bf88c7011a 0x32c45b802b025a 0xd94026870d018e)))))) (q (q (q (q (w 0xe844628059005a 0x31dc45288b90016 0x138427584ed10ba 0x69c07d802509ce) (w 0x8c0208029020a 0x5e02083ad002e 0xdd40c340238a26 0x41c642402581d6)) (q (w 0x2c0af82450053 0x77c032837901ca 0x150c00b8105034e 0xa2016cc7710ba) (w 0xa60d38017004a 0xdda020c2b3086d 0x10446080438446 0x69c276891f118a))) (q (q (w 0xb40f0802b0046 0x231c1b28c770a86 0x13642e801706fa 0x8c02187cf1189) (w 0x150c01580411182 0x217463b802d03c2 0xe7c3238017034e 0xeea020c023118e)) (q (w 0x150c369864701da 0x94a021c85d06fa 0x69c1dd81310a36 0x14663b85430056) (w 0xf241d880671179 0x14407683a1112a 0x13402088c7020e 0x784014836506fa)))) (q (w 0x31dc0118009005a 0x150c42e815f004a 0x22ea032c1a7002e 0xd7c33588b90a42) (w 0x33c8c10046 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,218254266155014),(2,14698537099),(3,927828394523099279),(9,1728719),(10,1941675),(11,1523745),(12,8486322025807343861928),(13,15503646766),(16,579425459663898571157869510815),(17,933921),(18,56523960509000859153277068),(19,138546586230899),(20,465516839911607882711848550433),(22,123156913438753),(23,72845750544066088493457553),(24,1139547611097399374),(25,139104395567159),(28,12322785372643845726225),(32,623989487615646854515729596449),(33,4969745007160903974039830924255265),(34,47152313304554536801099823),(35,623994323983093671377293148192),(36,60149737269758787654810196241998233606),(38,8265118730056948236321),(40,304926899868282445992114260242699188142113),(41,309514329630138465305336471566),(42,34156139364758386114945066),(43,13872514559911175979096),(45,8486344547104082747565),(46,123709018021921),(48,113809185431598),(49,37782879903088132489469969),(50,67707188468259377653047329),(51,4868332968510750628111467745345569),(52,1117019163707097185),(54,1053968764427460658),(55,127005874872366),(58,13577938674006771957840),(61,1085497268072366281),(62,37783101309035419481268255),(64,1751943688910684175),(67,113652235457531251960594505),(72,1085460978416574510),(73,486447589735653418),(74,1085491219013042333),(75,1139543212782157992),(76,1013423729169129617),(78,34760565182894980355907613),(81,120410416210079),(82,1040450825162973343),(85,1121499123834781831),(86,76171514199764861837590708),(90,9298199440881474789408),(91,119857236893723),(92,4612167953620597448730),(94,1414163272303001611),(98,111229440473698957228081255),(100,933978),(104,936862534161489966),(107,69521278381151396682121331),(108,428),(110,1253430),(111,15503917263),(113,15503843417),(119,626470204061668936626499461265),(120,132503030603822),(121,9187460449436949430387),(123,4169428061659701960721),(124,307043890308155370335036063782),(126,9187577559523358728417),(129,136904701501644),(130,1105953),(132,1121526615115620535),(135,8485984209099603533871),(141,1040451924406165709),(143,91277847448039477437923375),(148,4746653355894328169277149863297158),(157,43433863675935),(165,136905372786895),(166,2072690),(167,517973337956999210),(169,8671005642625087955083),(173,15100780689),(176,76169189527141825707958298),(177,102815008776326),(178,15033688097),(180,128655343083563),(181,76171514199764863985188979),(184,8486322022506594091054),(185,11208376458),(186,108203325485551235583762470),(187,136904701649103),(189,76473745654671270729228504),(191,1103501769634365555),(194,121508719665298),(199,544988887400054809),(203,1288047087694594062),(204,1008893188150878287),(205,10551947481160811274251),(206,157232310509582),(208,4612194984015260409898),(209,1859771),(213,837769593967050778),(215,86871620321313),(216,50031738748959),(217,8855473083362115977272),(219,1035928528602734689),(220,932341340737601569),(222,940910601039015841510602686524),(228,76171514199764861501964403),(232,4543774787472882811956385713053832),(233,1035891143395065898),(234,8302016732800721617053),(235,1085494517749325969),(236,222104838832168),(243,12322888955435275247623),(244,13208413748962376736809),(247,119859249930267),(249,24181431311140196295327758),(252,563003285842837578),(253,8855477611153214087283),(254,120408805597319),(255,454664764074847113837390175494599036100635),(257,1040455772629557383),(258,76171219020307546051502214),(259,15052980063343929983001),(260,4612231017211466883163),(262,8633913992243559088167),(264,891425031574052344718489616454),(266,1794162),(267,1612345298024603689),(268,75264524664630714949877934),(269,119859249938463),(270,9150666051479267827827),(272,85772108693537),(274,424),(275,1925234),(276,842260551291756657),(278,157232310509594),(279,32340684347767820887670790),(281,75264524642104469267742834),(283,9298275992726473170974),(284,63779392602162),(289,8855491060922825105507),(293,927794855726546961),(295,8634112154473709068347),(296,108207494967663784778072111),(301,9187564043225642967215),(302,1135043461982560371),(304,128452353101016640017219596),(305,1193230080741448620356065272052773300587347978),(307,4243233054552609906714),(309,63225878478903),(311,413),(314,9298140883638408863804),(318,53332488683552),(320,1360113478899417126),(321,9298276037814301646908),(322,1360113478899384334),(323,1360112928808026126),(324,623997044324487282064853688491),(326,896306371617738378730550288463),(329,37783396492986988374745143),(331,833264898855452814),(346,139103322112160),(347,2147737626),(349,1925244),(354,138550948626493),(358,127558852329543),(359,10402136095),(360,170427993702438),(361,1121523865665069209),(362,12550660142),(363,10671595665),(366,563016481593032760),(369,819754100241612915),(370,50029926801427),(372,563003285842886688),(373,4612203994514123972650),(374,481935193277063238),(378,76171182126839191989092411),(380,9335174030110903435433),(381,9298167939323516395550),(385,136904768413849),(391,11437526291494759424041),(392,170428060852274),(393,1085497266461343889),(394,420),(395,481935743771099215),(396,24181431293125797785845777),(397,932341340871843987),(399,10551893412126692425745),(403,1842038771873669164),(406,53332220182560),(407,4427475311459307946008),(410,9298244509318241452204),(412,616564265231168433073143865382),(416,563012083009781840),(417,136351858475160),(418,517972787932479526),(419,1135035763589070963),(423,1139534415279677585),(424,1414163272303001642),(426,940939013525403961419945697309),(427,1139534415279677597),(439,63779392733266),(441,53332488618016),(443,1532010),(445,68727262249052),(448,2147737614),(449,4612194984014454849553),(452,463901001343385614),(453,132506251927705),(454,63140865400600210088290008187105935388),(455,70730425516595134570651674),(456,10551947470165694996494),(457,544988887132012576),(458,10551803352778528759833),(459,563012083009585200),(460,886396504000112935318688727112),(468,123705662570529),(469,100957333674368742474727496),(471,1121523315976560841),(476,1040455770481967273),(478,34760565381073707878440974),(480,1085491219147604110),(487,1121528813870252208),(490,26391433527334),(492,544757698065646727009408336024),(500,563013732679901276),(502,70730646877534465519370282),(503,136901614207129),(504,508960090113040416),(506,7261726632733180496448369571192930),(508,1135026959375073312),(510,824247253099315344),(512,563016481593196636),(514,9187577553474769535182),(515,1630361895557537869),(517,614091105900306089425457766568),(518,1504253408134668358),(519,1121528813869990002),(522,1121499123901980838),(523,58830449360938),(528,65894057930196371574030368),(529,1121528812326477993),(530,1053962166820683855),(534,1504246261309063238),(537,1504246261309030414),(541,93469629595694),(543,4612194984015663063088),(549,1837530776011939919),(551,1288072926284996625),(552,136904768463029),(560,563003285842821152),(563,11142315338119445266446),(564,9187523502580377649304),(571,1117019166458962054),(577,1040455772629549103),(578,6368825186185023938097789209231366),(579,69521278381151396480745587),(585,4206235996809310306322),(588,37783175096033157212422223),(591,1121528812863619241),(599,12987016787981905428497),(604,481918149437284378),(618,1837521980254421017),(620,139103321661585),(634,12987016787981637378080),(635,123708950945945),(637,9298280537015010918515),(640,616566683083077915697698963595),(649,1532018),(655,13208949747138566045766),(664,37480131907821365445066780),(667,111230030490288337657126959),(673,123155906756641),(679,10604372000),(681,12987588814957059964960),(684,123705729720462),(686,8043708259925788590112),(687,1121516167875862643),(693,123323420671523352985853984),(694,1585320401323032608),(696,37783101309053563839307835),(697,8892371099300633428145),(698,103916399558813),(707,100949475383917387656323089),(711,15705333875),(716,1013428677307007133),(731,114363101986891),(732,4237642543515028428393852329292736487647207468),(733,931039717331005828323848421448),(735,891425031574052344718489354278),(739,9298280541962477576307),(742,1035946675645587662),(743,856725236946700783730016108570),(747,9150666051479267508390),(750,9150670557827942711496),(758,113259361722383),(770,1121528812863414441),(781,109412029908202684592807978),(788,59489078611643519304379446552884011050),(789,1657386792527921232),(790,1657386792527921200),(791,1657386792527724592),(792,1657386792259289136),(793,9187514500330670375112),(797,1085496168627806416),(803,1135041810500321395),(804,108203104070562660382826534),(807,1693419987324829752),(810,1693419988130267224),(811,1693419988130267192),(818,14020088512500382261301),(821,563016481593065532),(822,416),(824,86871888756769),(829,1711436585126035516),(830,1711436585663037500),(834,9298280537014675341427),(836,1139534414742806685),(847,981903480251269235),(848,9187564043226247241842),(854,1925210),(860,76171514199764863985320051),(863,1040451375187173491),(864,1135044009322422387),(865,119860794826867),(866,3383355),(868,517946396431958042),(870,1085494515534741673),(871,75264524651106718908276895),(875,3099395317538511470598),(876,1121520016971923656),(877,842269348727054478),(883,1121528813870080169),(884,113261375897632),(885,213856219643910),(887,213308745809960),(889,8634112154473641828406),(890,222652312666118),(891,224851335921670),(892,224853617901608),(893,1013430875927601309),(896,1013424278790725789),(897,3547451),(898,132506252378321),(902,1040448076048302222),(904,3186971),(905,109416273159295822887477290),(906,106390785351392678063595552),(908,1053968764359983142),(911,623997044287575771271648575603),(912,3514655),(913,3547423),(914,216057524879400),(915,218256548134952),(916,220455571390504),(921,3186987),(924,3187015),(925,37783101309046414865981457),(930,3547439),(940,3547447),(941,136351656902713),(942,13577920662914648899632),(943,123709555318944),(944,66497856869814173953056908),(945,123709890977992),(946,9187559539076259971189),(947,13208332681418425950255),(950,136351656902706),(951,1013397337668722827),(952,1135041808352469107),(954,1824026575072108616),(955,224306009833544),(956,3318099),(957,1612416773058781282),(961,37783212025555599678210098),(967,1067469673812541582),(968,3394610777814538125343),(969,14020088509751536082989),(970,74962293182675219765354664),(973,3514715),(984,481918149437308975),(991,13577312604388663763017),(996,623989487689330235919275655198),(999,136905573990569),(1000,67707963312575267686416417),(1006,623996742093032377856596467912),(1007,7140032177226632345236223594078240),(1008,623996742093032377856596476104),(1010,13651153631026661179442),(1013,11585118278274758623261),(1016,12282118282),(1017,1499274),(1018,15101272268),(1020,14020088505352482938909),(1022,7651205213),(1024,8855491084563197567006),(1027,6863017558368448749683),(1028,3449191),(1029,1121520013012082833),(1031,36573880323514957748928556),(1034,932356183070220359),(1036,896306371543924372040243961903),(1039,1013429776818970739),(1044,9298240005716868702286),(1052,886401642377635721902182293551),(1058,109412398870107956041179215),(1067,2072666),(1068,111230030490288337657135151),(1070,123155906789409),(1079,432),(1091,623997044287575774020696080499),(1096,8855364983771751915550),(1100,8486434621845811880075),(1128,9187523493234528813208),(1137,76171514199764863649734771),(1142,1013406134097363089),(1150,12986944727088460570656),(1164,1058459725644046478),(1167,14564294809),(1172,131955220553809),(1173,3088695),(1178,8634058125027579355278),(1180,3099395317540793450536),(1181,3481959),(1183,9187564043226247209074),(1184,11585118260681968443421),(1188,72845455409661261185933454),(1191,1121528813870391480),(1192,8892344074954693935261),(1193,1008923428546789520),(1198,75264672225065357979205747),(1199,11142315338119512449038),(1201,13872514559911175979064),(1216,932341340871843994),(1218,3514721),(1221,3514703),(1223,3449143),(1228,102814874558598),(1236,139103322218696),(1249,136905573728409),(1254,213310893555784),(1255,1135030266030686301),(1256,128658296430691),(1259,136904298930380),(1281,8633787858466026315806),(1284,842269899086766219),(1285,932347939015483531),(1293,9298244509318174343337),(1294,3449203),(1295,6494024117452704669832),(1296,114363101986951),(1298,2066283061724913590286),(1302,10671440006),(1303,1302666),(1313,1121523314097250473),(1317,127008761045127),(1320,3481963),(1327,3416427),(1328,75264524642109965081100456),(1332,1085491220020134095),(1333,14020088508102268911676),(1339,13577366650333239574576),(1342,13356005721448725102666),(1349,12282052742),(1350,842269349062525062),(1351,9298244509318241820880),(1354,1288061931168718877),(1355,12766200861180406939674),(1357,114363102093451),(1360,13577312604388730871887),(1363,12987052816778052313120),(1376,1035946675645563080),(1377,1035941177415376979),(1378,14093590599),(1380,9187577558973267321032),(1381,136904298954960),(1384,130307229155533),(1385,13208413754460270772294),(1390,1121530463808970968),(1392,94904624852840169098043423),(1396,9187514500330804592840),(1398,4462635249165255837419295248351370),(1400,1121528814205984976),(1408,76171514199766513923891408),(1415,96768164479022),(1418,792729753094414482),(1421,132506252443808),(1422,111225787599529900205940815),(1427,114852565094406983399596124),(1433,136904701657289),(1437,1121530463808970936),(1440,10268786822),(1441,1253514),(1444,9298244509318174744777),(1451,16711885004),(1452,100067437764751),(1455,9187564045425740357849),(1457,1139547610493149365),(1459,17531343052985563827470346),(1461,911193692718559914615343013959),(1462,8634058098081557733406),(1477,127558852821199),(1480,1121515068766748853),(1482,76473745650164371560169672),(1487,15089954596491553226758),(1495,9298244509318241714379),(1501,1013430876330262673),(1502,12987016787981905813536),(1503,1396179110363332663),(1507,9150666051479267909830),(1511,123709018439840),(1524,1121520016837714127),(1533,1842004685268148230),(1534,123709890822301),(1535,1013428677374443677),(1538,1085463728873414798),(1540,1085463729074946190),(1542,8486322025257252274310),(1543,896312544523829383),(1548,8634058125027579117706),(1550,13355929156954645700650),(1551,1040428282691272873),(1553,94905289007702009469853725),(1559,13651113095330338922551),(1563,118760544723082),(1566,96768432914478),(1567,12013617286),(1569,8633913992245169840270),(1575,127008761307302),(1578,8523413689381267292294),(1580,11437499272096421175334),(1581,936862535705018507),(1583,127008760782983),(1584,113808983597131),(1585,9298244509316563935374),(1586,1121528813870399654),(1587,11585118260682304167978),(1595,123155906691105),(1598,12322934001327489499150),(1600,113260301246479),(1610,1085495068646342832),(1619,6936818044912748806298),(1622,127558852501670),(1625,11812593799),(1632,623997044324487282064853745838),(1633,13577348635934797389872),(1634,1121528814205984944),(1635,1085491220020134100),(1637,4612194984015730008106),(1638,12765628834750780792858),(1639,132505379938449),(1642,131957033476281),(1643,13355929156955920621615),(1644,9298140884736309698590),(1645,1121523315976298665),(1651,1080981022584717456),(1655,96768768655499),(1662,23575750664013640577925126),(1672,623996742093032377854448730280),(1675,13356577678601401155626),(1678,788217906391654539),(1679,1013424278857842825),(1686,123709890961565),(1692,6899906541816393212058),(1693,1269903),(1704,4665464295148688608783003817214086),(1718,106390084321065885076029457),(1724,131951059410991),(1731,1837537373954220104),(1735,1121528813467541680),(1749,37782510941179011878092831),(1751,8597218666330316988586),(1753,921139219441970303187357696050),(1755,1121528813467697312),(1757,123709823328401),(1763,1121528813869989997),(1764,9187491980133442781341),(1765,1121520016233332893),(1769,1085491220019667089),(1780,1121528813870096557),(1788,842269349196734606),(1789,94909975052706117683920943),(1790,824254950418817166),(1797,1121528813870317752),(1812,9335174030110903509197),(1814,9298212975316300472413),(1818,614091105900292572028834799814),(1829,1085468127255675049),(1834,1085491219214500000),(1837,8117414155483744403483),(1839,136904298856608),(1840,136904768544952),(1855,28110587807869520008265734),(1857,9335174030110903435477),(1858,1121528813870252205),(1864,1013430876934234265),(1865,9187564045425672847533),(1866,616566985868164852638689968280),(1871,136904298954912),(1873,4239479217460481894408915371786376),(1878,1139544860908814445),(1883,79172421165135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231419e85d10d35 0xe84032802f00ce 0x10c02880ed030a 0xdf4463804d0082) (w 0x8c63b802906ca 0x57c01281e10012 0x69c00b854310ba 0x1acc35f4009805a)) (q (w 0x22541ea81ed117a 0x150c00b83d1020e 0xe5c46340238046 0xe8420d87d106fa) (w 0x3a8c46080ed0046 0xa6c159821f088e 0x287c44788bf018e 0x8ac123824d0096))) (q (q (w 0x940f0802b0012 0x150c00b81a702be 0x2d040168c7710ba 0x2d02004c543020a) (w 0x217463b800900b2 0xea2004c1050a86 0x22011c0090232 0x174425402582b6)) (q (w 0xdda014c0090046 0x1d8c45c81370172 0xa4237847b116e 0x136443088c7002e) (w 0x8c425802510f2 0x8c4258dbb0012 0x1acc0ea40258012 0x19c4273857d0ebe)))) (q (q (q (w 0x24011884b004a 0x2302004c1a7002e 0x42c0b381a50452 0x8e00b8009034e) (w 0x960828a2d0011 0x7545e740238046 0x40411080950d66 0x8c01281670ede)) (q (w 0x5940d380170012 0x20437740098012 0x8e0048372802f 0xb42012c08517f5) (w 0xe043ac8071041a 0x10e4267402990de 0x3c00883448057 0xf401f8416801f))) (q (q (w 0xb6154888e8023 0x223a017c23f111d 0x302444740419486 0x12e211888e8087) (w 0x16b4327892b18b1 0x146154805a809b 0x2ff202cc45d0659 0x41c8405b8b96)) (q (w 0x13440f1804c8003 0x13606f8c4f1716 0x15b202ec0090435 0x15aa032c4490a52) (w 0x1c8c227406789aa 0x1abc02e408190de 0x10445b5840c811b 0x22dc09d806e812b))))) (q (q (q (q (w 0x1ddc269856a80df 0xc4205dc065154e 0x19743c980bb064e 0x1a9402e40bf8592) (w 0x1bc44a80bf118e 0x1e944088315131e 0x231445f88b704de 0x2445d808d114a)) (q (w 0x80c0028a8a817f 0x111c08d40c18b1e 0x13443ad832d123e 0x163c02e80df009a) (w 0x231445280bf011a 0x1d6a063c8951176 0x2314002804d1686 0x304063404d912a))) (q (q (w 0x24046805d017e 0x30600287f2817f 0x2fe02e80bf0429 0x961c08025056d) (w 0x2402e806f0429 0x1db2037c05d0182 0x250443080c78716 0x17416486a5118e)) (q (w 0x1c0c44a88a5017e 0x20ca065c06f10de 0xe5418f884b039a 0x32c10a40cf826a) (w 0xe415240cb80ba 0x1d1c297862f0812 0xc9c39387a10896 0xdb42538bbf0656)))) (q (q (q (w 0x2c9c4a087e506d2 0x231c141807d0bf2 0x17427f82c90d4a 0x231445280bf0ac6) (w 0x1f8c44a88b7117e 0x3644c5826f1022 0x1c0c18a8a1d131e 0x2304037808d10de)) (q (w 0xe602e82150196 0x13205fca9510c1 0x229402e80390b1e 0x17410a806f011a) (w 0x13dc5dd81ae8073 0xb9467e404d834e 0x10a413b8c19006e 0x18042f1405d80e2))) (q (q (w 0x1efc6c3406f8462 0x32e0e580ee811b 0x39620385fb0c55 0x39e0a7834d056d) (w 0x3ae15b86a503dd 0x215c46340ed918e 0x3d675b88b681df 0x361c425832701b9)) (q (w 0x195c32a84d709b6 0x14a4293836d101e 0x2294200867d0cca 0x9bc40888030cba) (w 0xadc35781ee81ff 0xd2c73f866a820b 0x17fc00682b7028a 0x229445e80ff036e)))))) (q (q (q (q (q (w 0x19ac253838c801b 0x3fe0a481350696 0x3442083c6b7068d 0x37f41578c050f2a) (w 0x320418f888f1066 0x65c0388193116e 0x22ec35b810707ea 0x3407f819700e2)) (q (w 0x200c04388bf049e 0xdbc45e83151012 0x1974082806d13a2 0x2314076826f1022) (w 0xe406c8721114a 0xa0c2fc80e6801b 0x41445f800d1182 0x1adc01c88bd114a))) (q (q (w 0x7fc5de400d81da 0x318c3ee83c0810f 0xabc18940e788da 0x36ac630879081db) (w 0x3410a40ff8a42 0x147a006c0090436 0x2d8c530410593a2 0xf3c0eb81e1055e)) (q (w 0x3a0a083c5c11d0a 0x41e0838ccf09be 0x67208cc49f0465 0x46e5fd8085810a) (w 0x1ae208ec0150c7d 0x2b02092c16b09d2 0x171a093c49509be 0xabc0e8412b89d2)))) (q (q (q (w 0xcdc403412d999e 0x1a8c2c78106825f 0x37c26f870c820f 0x4ee2c7821c8263) (w 0x5160f185ad0599 0x5262228c0f1819 0x361c5de84af0115 0xe00186f70e0e)) (q (w 0x162045c4d30731 0x26c4a4405989ae 0xb0c117409b88e2 0xe0416880830596) (w 0x31f2041c315131e 0xfe03f8197007e 0x310a03fc0e304f9 0x2604054831b02e6))) (q (q (w 0x179432d8eac829f 0x146c28185050472 0x1fc0aac66d14be 0x47c059838882af) (w 0x13c0a740b3846a 0x982027c9810042 0x16e44af836d0162 0x22146b6888a8163)) (q (w 0xdca0aec87d105a 0x2efa0afc89105f6 0xdb42c287b7064e 0x164432e82930c9a) (w 0x287443787590592 0x12242024165862a 0x1934328865b02cf 0xb241f88a0309a2))))) (q (q (q (q (w 0x21dc43d8881110a 0x119a0b9c315143a 0xd9c1b58139002e 0xb243d88267013a) (w 0x1fe200bc86f0e8a 0x30ba09cc5f90a56 0x21dc4408a03046e 0x60e28d8e9e8303)) (q (w 0x61658d8d2d12a1 0x223a0c3cbc7099d 0x924447418983ea 0x29e053888e831b) (w 0x223a0c8c201111d 0x91c4474195855a 0x696147888e833f 0x223a050c0a1111d))) (q (q (w 0xa2c44740a98152 0x23e047888e8353 0x223a0d6c1f7111d 0x282c44741b58556) (w 0x6ee280888e836f 0x223a0e1c27718a9 0x1b6c44741c7983e 0x74658a888e839b)) (q (w 0x223a0eaccef111d 0x9dc53041d79966 0x7de13b86e883eb 0x223a0ffcdf9111d) (w 0x7f444742019c96 0x80e13b8cc083fb 0x223a105ccdb111d 0x36bc447420d9496)))) (q (q (q (w 0x84e6a8888e841f 0x223a00cc019111d 0x1b3c44742218d9a 0x8be504888e8447) (w 0x812051c0a3111d 0xee4447420584ee 0x86613b82188467 0x223a010c021111d)) (q (w 0x347444742379132 0x8f6476888e8473 0x223a11fca8d111d 0x144447424184b6) (w 0x916144888e80a3 0x223a05ac0b5111d 0x9dc0d9415382a6 0x6e60dc888e8367))) (q (q (w 0x223a123c297111d 0x4a444740298052 0x4b6096888e8253 0x223a04dc09b111d) (w 0x174447412f825e 0x53e0a7888e80bb 0x223a0a4c149111d 0x3b4447404f809e)) (q (w 0x13c002814e81db 0x16e41b68a6a809f 0x9260068878829f 0x93626d81011095) (w 0x96e051825387f2 0x2e5212fc1c10309 0x1ab2130c55f16ae 0x99645288790362))))))) (q (q (q (q (q (q (w 0xc341328153145d 0x22f40f682d082a7 0x21bc3ac88a50592 0x54e004815304d3) (w 0x56c136c44f1065 0x72e0e5880a84e3 0x221a139c271116d 0x139472f85790d82)) (q (w 0x69c6e4804c84ef 0x16645f48dca809b 0x16c449c42798382 0x24a423088b88513) (w 0x54c113428b918e 0x26e078809a82a7 0x16e0e7805b08d1 0x2d5c2e381270741))) (q (q (w 0xa3e16b8832824f 0x28c43c429190c2 0x22dc12683f08527 0x93646288bb1182) (w 0x70408882391459 0x231c0b286ac8473 0x229446285d90d46 0x22ea0b2c22702a6)) (q (w 0xa56351828b8516 0x54c45d80e307f1 0xa5414bc0090d46 0x11a214cc6af0012) (w 0x127c70581e10676 0x1184174844709a2 0xaec2e088bb1172 0x1abc0b28153061a)))) (q (q (q (w 0xa5a14cc0090532 0x1abc14a42978d5e 0x13b419f4295852e 0x254c34286471676) (w 0x17047428e930562 0x5941868297052a 0x76c0ef86a302a6 0x6e20edc0090532)) (q (w 0x5dc0ed404d809a 0x21820dcc15302ca 0x1c8c381894104e2 0x22dc43c82c910de) (w 0x76c35188a5118e 0x51421942958372 0x35e42f68631050a 0x7046e5880b088e))) (q (q (w 0x1abc45c87eb10c2 0x1d14381898b016a 0x9bc43780d90fc6 0x231c46088b70592) (w 0x76c3518153114a 0x51614a81b902ca 0x1e0a142c0791449 0xb1410f85811b8e)) (q (w 0x3a440e084691d2a 0x20cc164828510f2 0xc3445288c7116e 0x1a1407e865b0372) (w 0x11fc70583231b6e 0x2d7c35184fb0aee 0x5140b281530b82 0x20ca07ec00903b6))))) (q (q (q (q (w 0x36ac07f845f00c2 0x22ec46388c11172 0x3f607e822681ff 0x92407e817310fd) (w 0xb240148292828b 0xa600280fd114a 0x2ef20a2c0eb0289 0x22fc2fc8025011a)) (q (w 0x231c46088b710f2 0x1f8c3d288bd1176 0xa4452814504de 0x184630402981fa) (w 0xa410d408d94fa 0x6ea014c00910f2 0x3440ea875b0186 0xb4409481e30202))) (q (q (w 0x24d4265801f177e 0x2a402780a30042 0x3f44378759061a 0x13440b3401f8592) (w 0x93c27a86510cb6 0x93446088b713a2 0x287413787a51176 0x3f4186801f062a)) (q (w 0x8645282c90052 0xa6099815902c1 0x23d2010c0090041 0xb3c28c40a38486) (w 0xf7c43084890a72 0x274453e89410ca2 0x231c4608293117e 0xc5450e886f0e06)))) (q (q (q (w 0x8407e866d14be 0x2a635288a50592 0x1ddc22585b10681 0x29f433083e3004a) (w 0x21e445f89d1049e 0x22f446388c1116e 0x3f43368a5f061a 0x30e05486a5114a)) (q (w 0xf8c1a082a30511 0x198c33084570706 0x93c419806f14fa 0x230445b88bf13a2) (w 0x19b452f88bd118e 0x2a40618029047a 0x3f418688a50d4a 0x157c56440298042))) (q (q (w 0x2744006864d0cb6 0x3f418a8a1d10f2 0xb240148021003e 0x1394202401f914a) (w 0x197c1d289388153 0x2a44628ad303d2 0x17f42fd84890952 0x93c21286510cb6)) (q (w 0x230445b88bf13a2 0xb24404830d117a 0x1fd2061c315143a 0x7141a782b508ea) (w 0x2a632d80a881a3 0xa401080fd0185 0x22fa00fc01f114a 0x230445b88b9051a)))))) (q (q (q (q (q (w 0x602010c8bd118e 0x13c07e804d001a 0xa60d380fd061a 0x335a00fc009003d) (w 0x2744128811f0c4e 0xc3445e88c1117e 0x20244378745114a 0x3f43368a5f062a)) (q (w 0x874126401f803e 0x12240c3404d90f2 0x115c2168a970746 0x1a9441983e7027e) (w 0x8e4068886110ae 0x87445b88c1117e 0x163c01c8879009a 0x1e6c4c588a5003e))) (q (q (w 0x154a01cc0fd01b2 0x37c09884d100c2 0x9bc3d283af009b 0xefc17688568187) (w 0xeac1f3885681a3 0x3444e687390b22 0x13d45de84ab012a 0x22ec06188b71252)) (q (w 0x262c13787e30f4a 0x218204ac8c101b2 0xbb2061c271019e 0x215c352869f0746) (w 0x30c43c81c519ce 0x26a42bb8579088e 0x21bc3918b3309ca 0xe404a8177116e)))) (q (q (q (w 0x22fc452801f0b1e 0x361a01cc00901fa 0x13d45de8025078e 0x22ec02688b71542) (w 0x230413787e30f4a 0x1340bb8272809b 0x344a088611666 0x230445f88790bf2)) (q (w 0xe400f858f118e 0xb2443787030e46 0x7a026c0fd114a 0x240268039016a) (w 0x1f457080ee8073 0x230445f88790592 0xe44378703114a 0x55c45c404d81fa))) (q (q (w 0x307203ec8bf0d4a 0x5540be85310bf6 0x13d45de80d10956 0x22ec03e88b71252) (w 0x297c13787a5003e 0x8d446086b70cda 0x22fc3d8836504ce 0xe445282c901fa)) (q (w 0x62c09083d880fb 0x7040658ce70df6 0x2184344854906ae 0x87418788b7002e) (w 0x21bc3ac858f118a 0x1ec41b282670266 0x2da00bc2c9117e 0x20ca04ac2790d4a))))) (q (q (q (q (w 0x22e405b85870196 0x5c04a88b70d4a 0x99c3d8836500fa 0x262c00f88c1117e) (w 0x13407e803901b2 0x216200bc8a50592 0xb5c460883308be 0x13413787e31176)) (q (w 0xb2443787031bf6 0x229445f8017118e 0x22e200fc03901fa 0x146c28284890a32) (w 0xf7c0998b270fca 0x202c29b88b680fb 0x70403e88c504f2 0x99c2fc85e5003e))) (q (q (w 0x22fc4638dfb046a 0x9bc40887e31182 0xc5450e886f0e06 0x3f401c866d14be) (w 0x5c45282c9009a 0x7e0a680178012 0xfa413e84ad0ccd 0x37c1cf80a48073)) (q (w 0x96c43c404d8206 0x22da03ec8bb118a 0x231403e85af163a 0x22fc45e88c71176) (w 0x7c13787e31182 0x21e203ec00d01fa 0x7c03e8095816a 0xf7c314407d801a)))) (q (q (q (w 0x17e41a080c50bca 0x22f446388c50b5e 0x202443787450fc6 0x23043368a5f062a) (w 0x7c13788bf046a 0x29603e88a501fa 0x231c46287fd029d 0x230445f80a50b22)) (q (w 0x19b43f1881114be 0x5c03e88bb04de 0x2407e801f114a 0x29610a821a80fb) (w 0x6fc38a40c3802e 0xc34149804f1172 0xa2a027c87901fa 0x2184061804f042a))) (q (q (w 0x9bc3d288110272 0x22fc46088a5002e 0x22ec00f88c701fa 0x7c07f88a4809f) (w 0x1dda062c017042a 0x1940128527078e 0x22dc1f88bbd163a 0x22fc46088a5018a)) (q (w 0x1f8c3d288bb118e 0x25407e801f04de 0x13e004804f003e 0x1ca43ba87fb0071) (w 0x319c14f829d03b2 0x1f8c38180550f7e 0x22f4137886f1996 0x22ec03e8681002e)))))))) (q (q (q (q (q (q (q (w 0x230400f88c70bf2 0x22fc452804f046a 0xa3c023403981fa 0x13445b89290e76) (w 0x229401c80c310f2 0x3f445f88c100fa 0x13c45d801f118e 0x8e443040398012)) (q (w 0x5c10a88b906aa 0x231c45f8039114a 0x9bc408800d10f2 0x3643cd886f0e06) (w 0x322023c01f01fa 0x229400b88790362 0x22e41aa8860809b 0x13e0c9829304f2))) (q (q (w 0xbd42b881c10305 0x13c45b82151172 0x22fc46088a5009a 0x11c00b801f118e) (w 0x1c0c13788110072 0x3f406c879b10de 0x216466180b0808f 0x17e411a8d791066)) (q (w 0x22dc40c80c880ab 0xf7c02a809900fb 0x231446385f90bca 0x8940268039002e) (w 0x21bc3a288110fc6 0x8d4460866d14be 0x3f400f826f117e 0x1b5a02ac047114a)))) (q (q (q (w 0xf1422d8073027a 0xb1c296895f0c5a 0x216441984b90cf6 0xb146fd88611af2) (w 0x13401c82790132 0x1d1413788110fc6 0x17941ef886f0e06 0x231c2fc88a5046a)) (q (w 0x297c46088bf003e 0x3f402380550cda 0x230445f88c700fa 0x19b452f8017114a) (w 0x2400f80fd008e 0x8c41b58350802f 0xc34080876c803f 0x2294164800d10f2))) (q (q (w 0x2744304039829a 0x21bc3ac8c5904be 0x18545ab82f8808f 0x542026c21903ea) (w 0x1b24283801101a6 0x1c44394823103a6 0xca46d987f70ff6 0x4044258bbf064a)) (q (w 0x1d6434086b702f2 0x194443c88bf10de 0x287416480fd13a2 0x1ca2008c039062a) (w 0x85c6d987fb003e 0x44430826b05e2 0x1b445e89d101d6 0x1a0435b80fd117e))))) (q (q (q (q (w 0xb24404886f0e06 0x229401c8315143a 0xc8c59d4011829a 0x7840f1867718b2) (w 0xcc2c7820b0b4a 0x3f4008814d0b82 0x5c452886f0eb2 0x163c0a6401f8072)) (q (w 0xc3400f8011009a 0x2401c801701fa 0x2314013806c8023 0x4445282c9003f) (w 0x504248402781fa 0x7640d88779056e 0x1bc3288bbf042e 0x231c43c86610cc6))) (q (q (w 0x22fc03688bd13a2 0x297c404886f0eb2 0xc5450e82c90cda 0x2f406986f48067) (w 0xe6164830d0356 0x9f42b6840709a9 0x16fc0f880390d76 0x76439286f90f8e)) (q (w 0x19445df8217065e 0x2744463866300de 0x22fc45d806d117a 0x1d6413787a50c4a) (w 0x297c404886f0e06 0x287416486810cda 0x4401388a5062a 0x9e00480fd002e)))) (q (q (q (w 0xe618680a9049d 0xe4014804f0065 0xb24328801f0912 0x229445f89d1118e) (w 0x1c0c1378811004e 0x287406c879b10de 0x9a407e8011062a 0x12c08e8018804f)) (q (w 0x9c05288788033 0xce01382148053 0xa4013821504a5 0x88c12540398022) (w 0x3c423481e11066 0x12c00c8101005a 0xfe41b984d1088e 0xe446282150ffa))) (q (q (w 0x44013830d1176 0x218200cc029002e 0xcc45c835504be 0x21bc38188bf002e) (w 0x1e6c463826f1022 0x6407e801101b2 0xa4200cc8a50052 0x22e42308c230166)) (q (w 0x21bc38187450066 0x22fc0148019114a 0x4446388bd01fa 0x347c06640279176) (w 0x374c0e288b90ec6 0x22dc2f6810f08fe 0x2dc25c403980e2 0x39c13c8033058a)))))) (q (q (q (q (q (w 0xa6c03880270072 0x22f411a811f0712 0x21bc3a28017117e 0x6445280fd0022) (w 0x395200cc0090052 0x62013c47f01e2 0xa6008800d012a 0xe4c32a83c50b75)) (q (w 0x1f2c05d88b701c6 0x197418787930df2 0x164400b86250592 0x204440187a50032) (w 0x8d4633875904de 0x231c452886f0e06 0x1ff403f40338022 0x34c66640398032))) (q (q (w 0x148426983170926 0x2a9c10a88b907f2 0xcc01c88b700ca 0x3643cd826f0f4a) (w 0x37ea019c011118e 0x11c164875b0716 0x5c07e8011061a 0xe60068879114a)) (q (w 0xb1425c8215016d 0x2d24452846d0e02 0x5c07e80110032 0x22e412f8044808f) (w 0xe402388b7042a 0x21e446280331176 0x21bc381800d114a 0xa407e8017117e)))) (q (q (q (w 0xe2c338400d8012 0x2ebc3c788b68053 0x20cc223845515e2 0x12ec0788b59065a) (w 0x382c59d81c909a2 0x31940f18c590646 0x1d642e0830d0b1e 0x3c42ae403390de)) (q (w 0x52c20780b5042a 0x3445288bb0066 0x3f400b80110032 0xc8c4a740338012) (w 0x163c63281e318b2 0x1c145808aca8073 0x3401980390d42 0x229443787590032))) (q (q (w 0xce07e8011002e 0x7ac24286bd0045 0x257c140803b03ca 0x111c49f829b1176) (w 0x105c2fb8af1198a 0x16042c7806f19ae 0x297c0198203046a 0x21bc33687450e06)) (q (w 0xc3445288bf118e 0x6407e8011002e 0x48c74a400d801a 0x17040e48c9509ca) (w 0x5ac6db84e50482 0x2252008cb490b1e 0x660898017801a 0xe02011c0c1002d))))) (q (q (q (q (w 0x274453e403380e2 0xe646088bf118e 0xee081839b0261 0x4ac5ab8b910741) (w 0x11e48c8260808b 0x86a027c0710075 0x2ebc22040238046 0x8e011887880ab)) (q (w 0x139436c80310b8d 0x8a018c46d0852 0x8e00b81130012 0x7da036c3a30885) (w 0x946c3406f8046 0x3ac46385f90f7e 0x22f436287e306e6 0x22fc45b88c10036))) (q (q (w 0x9643c80231252 0x7bc45c83e703e5 0x92039c023116e 0x229400b88bb00de) (w 0x2fa012c01904ca 0x229443c88b704e2 0x9443787230046 0x1e403940258032)) (q (w 0x21e445b8833117e 0x6c00b40738046 0x22e400088be80f3 0x3445288791902) (w 0x2401240018046 0x1f600680dc804b 0xe7c01a808f0259 0x49c09588330016)))) (q (q (q (w 0x1a940fe8081021a 0x66445c8215025e 0x9401188b700fa 0xd6124800d112a) (w 0x1c8c45b81cb04d9 0x1f6124802310de 0x3c423f8d8f0c65 0x218409a831f1066)) (q (w 0x229401a802500fa 0x8c4378723116e 0xd643c806f0492 0x115435186a500e5) (w 0x22dc01281071066 0x92401a80231176 0x111c02986ac80df 0x3444a810915e2))) (q (q (w 0x19a029c025118e 0x26140cb811b00ca 0x78c14387430e42 0x14c2c7816918ca) (w 0x1bc46383031096 0x22dc44a88bb1902 0x229401285c1001a 0x8c124803500f2)) (q (w 0x16441138000801b 0xd40068079042a 0x181404b817a8003 0x17045b18e2913ae) (w 0x17c72d8318801b 0x73c00580ad0746 0xccc0f084cf1066 0x111c23f810d0986))))))) (q (q (q (q (q (q (w 0x382c56e860511c6 0x4546db8acb198e 0x1704169812509ca 0x940008017001a) (w 0x92401a8023116e 0x1c142728118801b 0x924000800d0d42 0x2443c8025006a)) (q (w 0x3608a80688003 0xd24000c0190001 0x111c045832c802f 0xf7c1d180e5087a) (w 0x74c28f80590b5e 0x230445d88bd13a2 0x9bc3f188bf118a 0x10a41128a511276))) (q (q (w 0x8e35980008033 0x240c47b82eb120d 0xd6175888a804b 0x2029c2d90001) (w 0x1ac4000405986ea 0x19e0c6800080bf 0x2034c16f0001 0xd84000406f82da)) (q (w 0x1e6353800080e7 0x8ea03ec3630001 0x144c000407f802e 0x23e1ad80008117) (w 0x2017c02f0001 0xd740004095833e 0x2661ac8000812f 0x204ec3790001)))) (q (q (q (w 0x6dc00040a582c6 0x2b60e680008153 0x2058cca70001 0x34e400040b3995a) (w 0x2de00b8b66816b 0x205dc1ff0001 0x1b9c00040bd9332 0x3062ba8000817f)) (q (w 0x2061c4150001 0x8dc00040c5845e 0x32e00b82628193 0x2066c23f0001) (w 0xb54000405180a2 0x3461148000819f 0x2055c0ab0001 0x5c02440018346))) (q (q (w 0xcdc0c480c2802f 0x89452880208093 0x231c2ef820881bb 0x294400c88b90072) (w 0x17c11288bf118a 0x37200cc8bb0012 0x8c03c801900be 0x38e1da8c188033)) (q (w 0x110200cc0190115 0x21c1f840e580c2 0x1e94437872308a6 0x21e06c898b04de) (w 0x8ac1ef80330291 0x23942c182eb14fa 0x294446f88db11ba 0x12ba075c05f044a))))) (q (q (q (q (w 0x3c20b8cfd0a0a 0x9bc3d288ff0b06 0x7e432482d081df 0x110400183df03e2) (w 0x3bc230844708ba 0xe8c1da81710456 0x10a41c080711832 0x1e9443787590192)) (q (w 0x17c112893b04de 0xe07581470286 0x14841bd84d10ec9 0x23cc47c85f905d2) (w 0x111c072882e81df 0x29f42308d6d07be 0xc44e86f31146 0x294413787a501de))) (q (q (w 0x157c075805f044a 0xe8c3e282108007 0x1c40078c190dd6 0x118417483c30702) (w 0x23d4051890511f6 0x1a040a181470006 0x17c112893b0192 0x21bc391822d01d6)) (q (w 0x178403085b68007 0x20040ae8a03088e 0x220444587c91106 0x894528826f0f4a) (w 0x64011800300be 0x5a001c08b00f2 0x1ccc03f401985ca 0x149c3df8255139a)))) (q (q (q (w 0xfc17585f9087e 0x236c46e8065177a 0x21bc39188c911be 0x262c13787e30f4a) (w 0x20a41f6403f81b2 0x2dc2d9839880cb 0x160c12b82f30cc2 0x20a446781bd06f6)) (q (w 0x17c0438459119a 0x89449d826f1022 0x1fe0a3852108c2 0x8c03c80030515) (w 0xcd2001c8bb0012 0x152028c051041e 0xe040388c190ef6 0x27444638461088e))) (q (q (w 0x24ec43c88b9117a 0x1e401180c9044a 0x22ec045800300be 0xe001809b18ee) (w 0x21424c848f002d 0x22dc4e888bf0336 0x29444378723118e 0x160c00c4085844a)) (q (w 0x89452888f911fe 0x6643787230336 0x21e445c80850115 0x17c001802300f2) (w 0x3445d40038012 0x38b45de400d8006 0x17c45f40a3919e 0xe8c007805c816f)))))) (q (q (q (q (q (w 0x30c0f183450702 0x18405d81e10666 0x231a007c049015e 0x3c13787a50e2a) (w 0x17c46088b900f2 0x15b2007c8bd016e 0x57466c888b011a 0x1e9452888811406)) (q (w 0x9bc11280b7001e 0x3e02f88c100f2 0x18407680151879 0x118c62d405d81e2) (w 0x10c0f08333008a 0x33405080790092 0x1543bd84428087 0x454021800a808b))) (q (q (w 0x160c0224043821a 0x24021800e808b 0x22ec0118003001a 0xbc05580cc801f) (w 0xfe01f88e48087 0x19415b87bf00fd 0x9bc3f188d71052 0xbb41d3801880ab)) (q (w 0x160c02a8453108a 0x28c01f822514a2 0xada00cc26f0f4a 0xfc00c88cd010e) (w 0x8c460807902be 0x2a2a00cc05f001e 0x20dc01fc0f1018a 0x15608a88c90102)))) (q (q (q (w 0x2d4019831d048d 0x434560804301e6 0x4cc09b84d110c6 0x4ac46b82b705d2) (w 0x20f2021c05500f2 0x79c00b403f807e 0x7e200bc3e70b06 0x5c47c82e91586)) (q (w 0x66c01f83e705ca 0x1c8c02a80430102 0x294406c898b10de 0x1e4095805f044a) (w 0x122c065403f822a 0xc5c12c80d3007a 0x186c47e85e10b9e 0x21ec5018b6d19b2))) (q (q (w 0x1e94440888310fa 0x294406c879b04de 0x1e402f803f044a 0xc00680230032) (w 0x66c00b4003801e 0x894390898b14a2 0x23a446580d905ca 0xc43f88e711b2)) (q (w 0x8c02f800f0012 0x22fa001c0cf0116 0x8ac1128a510e26 0x220401a8882801b) (w 0x24d41d18104801f 0x22fc01282251276 0x1c40ce40198456 0x3c06c87210032))))) (q (q (q (q (w 0x17c03c822b1182 0x6a408e400f8046 0x17c007846d01ce 0x17c00680790006) (w 0xafc00f400d8046 0xa0c1b2800f80fa 0x6602f800d00f2 0x139c3ad82dd118d)) (q (w 0x102c5478a6909a2 0x21445c401f88da 0x1440ca801f10f2 0x34462801900f2) (w 0x36011800300be 0x21ec43e88010125 0x22a00cc8831116 0x29c510400d801a))) (q (q (w 0x96070817e803f 0x5c201ac3650505 0x21e201ec0c901c6 0x360068133056e) (w 0x69c0138029035d 0x36004800c804f 0x3ec2378aed039d 0x1dc41cf8acb019a)) (q (w 0x1c7c44386790986 0x13942af82771592 0x1e4064802f011e 0xa6001800d0046) (w 0x17c014854f0079 0x12d456440298046 0x139436185cd01ae 0x13ec1e6869e807f)))) (q (q (q (w 0xfc3198acb073a 0xa403c803f89ca 0xa6011800d0006 0x94565802b0079) (w 0x157c564888700e6 0xa403c803f09ca 0x8c006800300be 0xa607d80cc804b)) (q (w 0x17c01480330079 0x397c43c801f00b6 0x26c01184e51596 0x34001846d0096) (w 0x75c109401f804a 0x12d434a87cf0c72 0x18cc574848708fe 0x1e400f84e50b8e))) (q (q (w 0x340018023004a 0x231a006c0090116 0x22dc45c88610172 0x33c006401f917e) (w 0x9601a808a801b 0xa600680950fe5 0x22c03c8025001e 0x10e4123400f80be)) (q (w 0x1a7433c84cf063a 0x174c38f817f1596 0x4342af8ac9110e 0x1e4024808b09ca) (w 0x3c015c0230006 0x132c534400f801a 0xa4100840b0c76 0x11b400680231c6a))))))))) (q (q (q (q (q (q (q (w 0x2ffc1fe40298006 0x11b4272855f1cbe 0x22c001803100ba 0x3c0148031801a) (w 0x374045400f80be 0x17c007802300f2 0x66c17280168053 0x22f445f88b71172)) (q (w 0x294406c898b0e42 0x8c00bc879044a 0x22c013805f001e 0x1cc007c0030052) (w 0x1bc3f8800c8053 0x2b2019c00f00d2 0x111c3ae40359a76 0x74414d800b1536))) (q (q (w 0x3c06d800d022a 0x84014826f0fc6 0x89452880790066 0x5a010c08b00be) (w 0x1e40cb807101ce 0x21e404580d90e42 0x9c00781330046 0x5e001805f0042)) (q (w 0xfa010c00d0056 0x5c03c80210046 0x5a010c08b0006 0x3ca013c0210062) (w 0x4ac57480e1063a 0x8c03c808b006a 0x3c00b8021004e 0xe067800d0006)))) (q (q (q (w 0x3602f858f043a 0x22a007cd17117d 0x8340664017801a 0x9e011828a8043) (w 0x22dc46381a11171 0x1e40118029917e 0x17c00b822b1182 0x1f403c8024802f)) (q (w 0x25c00bc05f002e 0xae09b88b8804b 0x1d6415f82d11129 0xc2eb81e310de) (w 0xc602f80170b1e 0xb8c21d81b5000d 0xc40ee81ad038e 0x9400b8003001a))) (q (q (w 0x69449a40078116 0x8c03383b3189e 0x5e00180670b1e 0x1aa012c1951435) (w 0xd0c3b0830b04ba 0x3a40ad838b17fa 0x22dc07d81988063 0x78404a80311172)) (q (w 0xbc00b8079004a 0x5403d808f0046 0xc10680cd000e 0x7a00ac0670b1e) (w 0xae43c88610056 0x5c03c8023002a 0x14c010401580ce 0x5403c802503c2))))) (q (q (q (q (w 0x163c01780070006 0x30413a401580ce 0xc11088c506ca 0x1c03c807d0046) (w 0x2a461f4021802a 0x96001820d0ae6 0x22e445b80631175 0x24445f88c71066)) (q (w 0x14c0058879018e 0x26415f80790162 0x540118025041a 0x17c2c780210006) (w 0x1e4012802b000e 0x17c01080230b1e 0x1cc003c08b000e 0x1a4106800a802b))) (q (q (w 0x163c003800300de 0x2f400f402180be 0x4cc001801f841a 0x34010858f000e) (w 0x742006c07900be 0x1c00a802581b6 0x163c001800d0ae6 0x1e400f400d80be)) (q (w 0x17c2c7800d0042 0x22c00381330006 0x168a003c0030036 0x78433c802312ba) (w 0xc033858f0416 0x3982006c007005e 0x354185800d0b42 0x82c0f0808f00a6)))) (q (q (q (w 0x1c01780030b1e 0x335461b400d80ce 0x168446840158b46 0x25400683ef002a) (w 0xc033858f0416 0x62006c007005e 0x1e4033822b0702 0x3458780710046)) (q (w 0xea006c0cd002e 0xc003800d0352 0x8c01488c0801b 0x19c1158079001a) (w 0x163c1068002801b 0x24006401580ce 0x7ec08b400d802a 0x5e0018001002b))) (q (q (w 0x660f0809d0161 0xc00383b30082 0x9f445d401f801a 0x37c4e784d10043) (w 0xc003807902ee 0x8200fc023003e 0x1c03c8177139e 0xc1c34c84d10006)) (q (w 0x14c03e805905fe 0x340038017003e 0x8cc00c40178046 0x34001805f0b1e) (w 0x7e03c802a8033 0x17c00c80170046 0x1c4e181168033 0x1f402982fd05ee)))))) (q (q (q (q (q (w 0x66006801900b2 0x5c00c805f003d 0x36c00a40178046 0x5c001805f0b1e) (w 0x17c05e802a802b 0x5c011801500f2 0x10ec0008c5e802b 0x2400a40178322)) (q (w 0x22c001800d002e 0xb401280b0801b 0x91405f81e11bd2 0x17c03c808b0b1e) (w 0xbdc59d40158006 0x10841c7401785fa 0x4445c8c77139e 0x1f409980bd0296))) (q (q (w 0x90407884d1002e 0x540ef8451066a 0x8c05982450322 0x22c2e0805f0b1e) (w 0xc0038079001a 0xe06780030036 0x231444a8839117d 0x24ec02f8007917a)) (q (w 0x364608003044a 0x1c464086af008d 0xc43c800d0702 0x16cc04180f8801b) (w 0x3445f82510e32 0x225407b81ed1066 0x24ec35b8879117a 0x364608003044a)))) (q (q (q (w 0x7b417585b30105 0x22f446388bf04a2 0x21e444a82251276 0xc00688c100be) (w 0x1c64238806c801b 0x1c403b8c811066 0xc45e81ed0702 0x11c4022401190f2)) (q (w 0x1c464088bf1066 0x3200ac38100ee 0x2444a805f0022 0xe0404488b6801b) (w 0x120a008c8790006 0x44001805f0b1e 0x13c1c0400d801a 0x1c6440a8a76802f))) (q (q (w 0xe04038827f04f6 0xe445e83df05d6 0x1f8c00188c1002e 0x231c3368a5f04de) (w 0x5445e4017917e 0x17c00180170296 0x1e400883151012 0x4402f813a802b)) (q (w 0x9fc1c04017802a 0x27440ba8079001e 0x231445f88bd1182 0x19b452f83151012) (w 0x5400b805f0006 0x231402b88c6801f 0x37c5c584d10b5a 0x200c02f858f00f2))))) (q (q (q (q (w 0x5e008801504de 0x38d42ee84cb15a1 0x11dc236881f0fc2 0x3c011811500f2) (w 0x340088015002e 0x36004887900be 0x2302007c079004d 0x40e1401181a2)) (q (w 0x16aa00ac00f0006 0x541db801d0002 0x2b141fc4001801e 0x17c00287190026) (w 0x22f444a800b03da 0x3c00180059176 0x3408580790002 0x292000c00d0222))) (q (q (w 0x44c006400f8222 0x60048001002b 0x1e2c781c3000d 0x9440f685ad0671) (w 0x5e44a88bd13a2 0x66001804d0405 0xb441d38b9f040d 0x27440f687671096)) (q (w 0xc543ac8809117a 0x225445b88b910de 0x163c00c81011176 0xc005803700be) (w 0x42c0118001001a 0x63c4254001801a 0x1f7c16b89cf118a 0x1e408080d9130a)))) (q (q (q (w 0x22ec0008023001a 0x66088800c8003 0x12000c0150002 0xc2c781c300f2) (w 0x4006810b00be 0x2400a800d0222 0x343b7800a8003 0x339c56540058002)) (q (w 0x2627284fb0d0a 0x1f8c46080f500e9 0x400485ad04de 0x122440480168013) (w 0x31942e38ac1062a 0x42728009040a 0x14001805f0b1e 0x14dc463400980f2))) (q (q (w 0x231200bc8bf116e 0x22f200dc8c712c6 0x14942d683bd0b4a 0x17b445f88b90036) (w 0x8c45b8861118e 0x1f8c4018017040a 0x14004875b04de 0x1e4001805f0b1e)) (q (w 0x15640c28010800b 0x400680050382 0x34089800d0216 0x22f40f68718800b) (w 0x139426783a3112a 0xc2c784830002 0x26002801300be 0x1d6c07380070365))))))) (q (q (w 0x202404f80790012 0xc24183150016 0x4002805f0b1e 0x42c0064001801a) (w 0x40400c80150002 0x22c006800f001a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h55 h59 h61 h75 h95 h96 h107 h111 h123 h125 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R u1 Z9 1),(R u1 Z9 1)⟩,Z962,(R Z1903 u97 97),Z2762⟩,⟨⟨Z316,Z3975,Z316,Z316⟩,(R Z1151 u55 55),Z2058,Z3071⟩,⟨⟨(R u107 (R u75 Z545 75) 107),Z4162,(R u107 (R u75 Z545 75) 107),(R u107 (R u75 Z545 75) 107)⟩,(R u82 Z1328 82),Z2277,Z3337⟩,⟨Z695,Z1546,Z2488,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3883,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1008 82),(R u98 Z1948 98),(R Z2804 u114 114)⟩,⟨⟨Z342,Z4047,Z342,Z342⟩,Z1192,(R Z2115 u97 97),(R u127 (R u125 Z3151 125) 127)⟩,⟨(R u75 Z595 75),(R (R Z1389 u95 95) u123 123),Z2332,Z3465⟩,⟨(R u75 Z751 75),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2630,Z3749⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3916,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1052,(R (R Z2008 u111 111) u119 119),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z395,(R (R Z4075 u32 32) u96 96),Z395,Z395⟩,Z1236,(R u98 Z2161 98),(R Z3199 u61 61)⟩,⟨Z630,(R Z1442 u96 96),Z2367,Z3540⟩,⟨Z807,(R u34 Z1802 34),Z2678,Z3791⟩⟩,⟨⟨⟨Z282,(R (R Z3946 u32 32) u96 96),Z282,Z282⟩,Z1100,Z2039,Z2971⟩,⟨⟨(R u65 Z450 65),Z4130,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1282 u81 81),(R u107 Z2253 107),(R u63 Z3266 63)⟩,⟨Z653,(R u125 Z1493 125),(R u63 Z2402 63),Z3593⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1854,(R (R Z2721 u55 55) u61 61),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3861,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z967 u81 81),(R u34 Z1910 34),Z2781⟩,⟨⟨Z320,Z3979,Z320,Z320⟩,Z1156,Z2064,(R Z3094 u59 59)⟩,⟨(R u75 Z550 75),(R u82 Z1334 82),(R Z2297 u61 61),Z3392⟩,⟨Z719,(R Z1550 u96 96),Z2525,Z3686⟩⟩,⟨⟨⟨Z172,Z3895,Z172,Z172⟩,(R u82 Z1012 82),Z1958,Z2878⟩,⟨⟨Z346,Z4055,Z346,Z346⟩,Z1212,(R u34 Z2125 34),(R u127 (R u125 Z3161 125) 127)⟩,⟨Z604,Z1402,Z2343,Z3491⟩,⟨Z778,(R (R Z1768 u33 33) u43 43),(R (R Z2645 u119 119) u123 123),Z3760⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3924,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1064,Z2013,Z2932⟩,⟨⟨Z402,Z4104,Z402,Z402⟩,Z1248,(R u107 (R u75 Z2200 75) 107),(R u125 Z3209 125)⟩,⟨Z634,Z1447,Z2371,Z3553⟩,⟨Z816,(R u98 Z1826 98),Z2682,Z3799⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3955,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1113 82),Z2043,(R Z2990 u50 50)⟩,⟨⟨Z491,Z4136,Z491,Z491⟩,(R u18 Z1290 18),(R u107 Z2257 107),(R u63 Z3272 63)⟩,⟨Z659,Z1507,Z2456,Z3603⟩,⟨Z926,Z1867,(R u125 Z2731 125),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3873,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z974 18),(R u34 Z1922 34),Z2788⟩,⟨⟨Z330,Z4032,Z330,Z330⟩,(R Z1176 u95 95),(R (R Z2086 u33 33) u43 43),Z3112⟩,⟨(R u107 (R u75 Z556 75) 107),(R (R Z1364 u11 11) u59 59),Z2307,Z3441⟩,⟨Z723,(R u63 Z1569 63),Z2594,Z3704⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3902,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1032,(R Z1982 u55 55),(R Z2884 u55 55)⟩,⟨⟨Z357,Z4061,Z357,Z357⟩,Z1224,(R u98 Z2145 98),(R u127 (R u125 Z3165 125) 127)⟩,⟨Z617,Z1423,Z2354,Z3500⟩,⟨Z784,(R u107 Z1780 107),Z2653,Z3764⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3931,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1072 u81 81),Z2018,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4110,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1260 u17 17),Z2223,Z3220⟩,⟨Z640,(R Z1469 u61 61),Z2378,Z3574⟩,⟨(R Z826 u96 96),(R u98 Z1836 98),Z2693,Z3805⟩⟩,⟨⟨⟨Z300,Z3959,Z300,Z300⟩,(R u82 Z1120 82),Z2047,Z2995⟩,⟨⟨(R Z507 u66 66),Z4140,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u18 Z1303 18),Z2262,Z3323⟩,⟨Z667,Z1520,Z2472,Z3633⟩,⟨Z937,Z1882,(R u125 Z2744 125),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z997 82),(R u98 Z1937 98),Z2795⟩,⟨⟨Z335,Z4041,Z335,Z335⟩,(R (R Z1181 u95 95) u119 119),(R u107 Z2094 107),(R (R Z3120 u123 123) u128 128)⟩,⟨Z565,Z1369,(R Z2324 u111 111),Z3460⟩,⟨(R Z747 u11 11),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2616 u55 55) u59 59),Z3738⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3909,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1043,Z1991,Z2904⟩,⟨⟨Z382,(R (R Z4069 u32 32) u96 96),Z382,Z382⟩,(R Z1232 u96 96),(R u98 Z2154 98),Z3194⟩,⟨Z624,Z1430,Z2359,Z3531⟩,⟨Z792,(R u107 Z1792 107),Z2665,Z3784⟩⟩,⟨⟨⟨Z275,Z3939,Z275,Z275⟩,(R u18 Z1083 18),Z2025,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1267,Z2241,(R u63 Z3236 63)⟩,⟨Z648,(R u125 Z1480 125),(R u63 Z2390 63),Z3579⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1840 98),Z2700,Z3810⟩⟩,⟨⟨⟨Z309,(R (R Z3966 u32 32) u96 96),Z309,Z309⟩,Z1130,Z2054,Z3007⟩,⟨⟨(R u75 Z541 75),Z4157,(R u75 Z541 75),(R u75 Z541 75)⟩,(R u82 Z1319 82),Z2268,Z3328⟩,⟨Z671,Z1534,(R (R Z2484 u111 111) u128 128),Z3642⟩,⟨Z951,Z1894,Z2755,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3858,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z963,(R Z1904 u97 97),Z2767⟩,⟨⟨Z317,Z3976,Z317,Z317⟩,(R Z1153 u55 55),Z2059,Z3086⟩,⟨⟨(R u75 Z546 75),Z4163,(R u75 Z546 75),(R u75 Z546 75)⟩,(R u82 Z1329 82),Z2283,Z3339⟩,⟨Z707,(R Z1547 u96 96),Z2499,Z3682⟩⟩,⟨⟨⟨Z146,Z3884,Z146,Z146⟩,(R u82 Z1009 82),(R u98 Z1949 98),(R Z2805 u114 114)⟩,⟨⟨Z343,Z4049,Z343,Z343⟩,Z1201,Z2117,(R u127 (R u125 Z3152 125) 127)⟩,⟨(R u75 Z597 75),Z1394,Z2333,Z3467⟩,⟨(R u75 Z755 75),Z1746,(R (R Z2641 u119 119) u123 123),Z3756⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3917,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1053,(R (R Z2009 u111 111) u119 119),(R Z2911 u128 128)⟩,⟨⟨Z399,(R (R Z4076 u32 32) u96 96),Z399,Z399⟩,Z1239,(R u98 Z2163 98),(R Z3200 u61 61)⟩,⟨Z631,(R Z1443 u96 96),Z2368,Z3542⟩,⟨Z810,(R u34 Z1810 34),Z2679,Z3792⟩⟩,⟨⟨⟨Z283,Z3949,Z283,Z283⟩,(R u82 Z1103 82),Z2040,Z2972⟩,⟨⟨Z460,Z4131,Z460,Z460⟩,(R Z1285 u81 81),(R u107 Z2254 107),(R u63 Z3267 63)⟩,⟨Z656,(R Z1494 u95 95),Z2435,Z3594⟩,⟨Z917,Z1855,(R (R Z2722 u55 55) u61 61),Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3864,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R Z969 u81 81),(R u34 Z1911 34),Z2782⟩,⟨⟨Z323,Z3980,Z323,Z323⟩,Z1158,Z2070,(R Z3095 u59 59)⟩,⟨(R u107 (R u75 Z551 75) 107),Z1337,(R Z2299 u61 61),Z3397⟩,⟨Z720,(R Z1552 u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3688⟩⟩,⟨⟨⟨Z184,Z3896,Z184,Z184⟩,Z1023,Z1962,(R Z2880 u55 55)⟩,⟨⟨Z347,Z4056,Z347,Z347⟩,Z1214,(R u34 Z2128 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z605,Z1403,Z2345,Z3493⟩,⟨Z779,(R (R Z1770 u33 33) u43 43),(R (R Z2646 u119 119) u123 123),Z3761⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z3925 u32 32) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1065,Z2014,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z403,Z4105,Z403,Z403⟩,Z1251,(R u107 (R u75 Z2205 75) 107),(R u125 Z3211 125)⟩,⟨Z637,Z1453,Z2374,Z3559⟩,⟨Z818,(R u98 Z1827 98),Z2690,Z3800⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3956,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1114 82),Z2044,(R Z2991 u50 50)⟩,⟨⟨Z497,Z4137,Z497,Z497⟩,(R u18 Z1293 18),(R u107 Z2258 107),Z3317⟩,⟨Z660,Z1508,Z2458,Z3613⟩,⟨Z934,(R Z1875 u33 33),(R u125 Z2735 125),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3874,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z981 18),(R u34 Z1924 34),Z2789⟩,⟨⟨Z332,Z4034,Z332,Z332⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2088 u33 33) u43 43),Z3117⟩,⟨(R u107 (R u75 Z557 75) 107),(R (R Z1365 u11 11) u59 59),(R u125 Z2308 125),Z3445⟩,⟨Z724,(R u63 Z1571 63),Z2598,Z3733⟩⟩,⟨⟨⟨(R Z190 u66 66),(R (R Z3903 u32 32) u96 96),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1037,(R Z1983 u55 55),Z2897⟩,⟨⟨Z363,Z4063,Z363,Z363⟩,Z1227,(R u98 Z2148 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨Z618,Z1424,Z2356,Z3517⟩,⟨Z786,(R u107 Z1789 107),Z2654,Z3765⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3935,(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1074 u81 81),Z2019,(R u125 Z2944 125)⟩,⟨⟨(R u1 Z424 1),Z4111,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1262,Z2235,Z3222⟩,⟨Z645,(R Z1470 u61 61),Z2379,Z3575⟩,⟨(R Z827 u96 96),(R u98 Z1837 98),(R Z2696 u114 114),Z3806⟩⟩,⟨⟨⟨Z306,Z3960,Z306,Z306⟩,(R u82 Z1121 82),Z2051,Z2997⟩,⟨⟨(R Z509 u66 66),Z4153,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u18 Z1306 18),Z2265,Z3324⟩,⟨Z668,(R Z1526 u32 32),Z2476,Z3635⟩,⟨(R Z941 u17 17),Z1887,(R u125 Z2746 125),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3880,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),(R u98 Z1942 98),(R Z2800 u114 114)⟩,⟨⟨Z336,Z4044,Z336,Z336⟩,Z1182,(R u107 Z2102 107),(R Z3121 u123 123)⟩,⟨(R Z586 u11 11),(R u75 Z1370 75),Z2329,Z3462⟩,⟨Z748,(R u98 Z1735 98),(R (R Z2619 u55 55) u59 59),Z3739⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3912,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1044 u17 17),Z1997,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z387,(R (R Z4070 u32 32) u96 96),Z387,Z387⟩,(R Z1233 u96 96),(R u98 Z2157 98),Z3196⟩,⟨Z625,Z1436,Z2362,Z3536⟩,⟨Z795,(R Z1795 u97 97),(R Z2670 u50 50),Z3786⟩⟩,⟨⟨⟨Z276,Z3940,Z276,Z276⟩,(R u18 Z1087 18),Z2027,Z2965⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4127,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1271,Z2242,(R u63 Z3246 63)⟩,⟨Z650,(R u125 Z1482 125),(R u63 Z2392 63),Z3582⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z2706,Z3813⟩⟩,⟨⟨⟨Z310,Z3969,Z310,Z310⟩,Z1132,Z2055,(R Z3012 u114 114)⟩,⟨⟨(R u107 (R u75 Z542 75) 107),Z4158,(R u107 (R u75 Z542 75) 107),(R u107 (R u75 Z542 75) 107)⟩,(R u82 Z1322 82),Z2269,Z3331⟩,⟨Z677,Z1535,(R (R Z2485 u111 111) u128 128),Z3644⟩,⟨Z952,Z1898,Z2756,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3859,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z964 u81 81),Z1905,(R Z2776 u50 50)⟩,⟨⟨Z318,Z3977,Z318,Z318⟩,(R Z1154 u55 55),Z2060,(R Z3092 u59 59)⟩,⟨⟨(R u107 (R u75 Z547 75) 107),Z4164,(R u107 (R u75 Z547 75) 107),(R u107 (R u75 Z547 75) 107)⟩,(R u82 Z1331 82),Z2285,Z3341⟩,⟨Z716,(R Z1548 u96 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3683⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,(R u82 Z1010 82),(R u98 Z1950 98),Z2859⟩,⟨⟨Z344,(R (R Z4050 u32 32) u96 96),Z344,Z344⟩,(R Z1203 u32 32),(R u34 Z2119 34),(R u127 (R u125 Z3153 125) 127)⟩,⟨(R u75 Z599 75),Z1397,Z2339,Z3488⟩,⟨(R (R Z774 u95 95) u111 111),Z1752,(R (R Z2642 u119 119) u123 123),Z3758⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3918,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1057,(R (R Z2010 u111 111) u119 119),Z2912⟩,⟨⟨Z400,(R (R Z4077 u32 32) u96 96),Z400,Z400⟩,Z1245,Z2166,(R Z3201 u61 61)⟩,⟨Z632,(R Z1445 u96 96),Z2369,Z3543⟩,⟨Z812,(R u34 Z1811 34),Z2680,Z3793⟩⟩,⟨⟨⟨Z287,Z3951,Z287,Z287⟩,(R u82 Z1107 82),Z2041,Z2978⟩,⟨⟨Z486,Z4132,Z486,Z486⟩,(R Z1286 u81 81),(R u107 Z2255 107),(R u63 Z3269 63)⟩,⟨Z657,Z1500,Z2449,Z3595⟩,⟨Z922,Z1860,(R (R Z2724 u55 55) u61 61),Z3827⟩⟩⟩,⟨⟨⟨⟨Z88,Z3866,Z88,Z88⟩,(R u18 Z971 18),(R u34 Z1916 34),Z2783⟩,⟨⟨Z328,Z4017,Z328,Z328⟩,Z1161,Z2074,(R Z3096 u59 59)⟩,⟨(R u107 (R u75 Z554 75) 107),Z1341,(R Z2300 u61 61),Z3399⟩,⟨Z721,(R u63 Z1566 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3697⟩⟩,⟨⟨⟨Z185,Z3897,Z185,Z185⟩,Z1025,(R Z1979 u55 55),(R Z2881 u55 55)⟩,⟨⟨Z348,Z4059,Z348,Z348⟩,Z1215,(R u34 Z2131 34),(R u127 (R u125 Z3163 125) 127)⟩,⟨Z606,Z1404,Z2348,Z3495⟩,⟨Z781,(R u107 Z1777 107),Z2647,Z3762⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3928,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1069,Z2016,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z404,Z4108,Z404,Z404⟩,Z1254,(R u107 (R u75 Z2211 75) 107),(R u125 Z3212 125)⟩,⟨Z638,Z1455,Z2375,Z3560⟩,⟨Z821,(R u98 Z1828 98),Z2691,Z3801⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3957,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1115 82),Z2045,Z2992⟩,⟨⟨Z498,Z4138,Z498,Z498⟩,(R u18 Z1297 18),(R u107 Z2259 107),Z3318⟩,⟨Z663,Z1509,Z2459,Z3620⟩,⟨Z935,Z1880,Z2736,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z983 18),(R u98 Z1932 98),Z2793⟩,⟨⟨Z333,(R (R Z4035 u32 32) u96 96),Z333,Z333⟩,(R (R Z1179 u95 95) u119 119),(R u107 Z2091 107),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u107 (R u75 Z558 75) 107),(R (R Z1366 u11 11) u59 59),(R u125 Z2319 125),Z3452⟩,⟨Z726,(R u63 Z1572 63),Z2610,Z3735⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3906,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1038,(R Z1984 u55 55),Z2898⟩,⟨⟨Z377,Z4064,Z377,Z377⟩,(R Z1229 u96 96),(R u98 Z2151 98),(R u125 Z3175 125)⟩,⟨Z621,Z1428,Z2357,Z3521⟩,⟨Z788,(R u107 Z1790 107),Z2655,Z3773⟩⟩,⟨⟨⟨Z244,Z3936,Z244,Z244⟩,(R u18 Z1077 18),Z2020,Z2946⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4112,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1264,Z2236,(R Z3229 u128 128)⟩,⟨Z646,(R Z1471 u61 61),Z2380,Z3577⟩,⟨(R Z828 u96 96),(R u98 Z1838 98),(R Z2697 u114 114),Z3808⟩⟩,⟨⟨⟨Z307,Z3964,Z307,Z307⟩,Z1126,Z2052,Z3003⟩,⟨⟨(R Z510 u66 66),Z4154,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u18 Z1308 18),Z2266,Z3325⟩,⟨Z669,Z1532,Z2479,Z3639⟩,⟨Z948,Z1892,(R Z2749 u119 119),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3881,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,(R u82 Z1000 82),(R u98 Z1943 98),(R Z2801 u114 114)⟩,⟨⟨Z340,Z4045,Z340,Z340⟩,Z1186,(R u107 Z2103 107),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u75 Z593 75),(R u75 Z1375 75),Z2330,Z3463⟩,⟨(R Z749 u11 11),(R u98 Z1736 98),(R (R Z2620 u55 55) u59 59),Z3741⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3913,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1046 u17 17),(R (R Z2005 u111 111) u119 119),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z388,(R (R Z4073 u32 32) u96 96),Z388,Z388⟩,(R Z1234 u96 96),(R u98 Z2158 98),Z3197⟩,⟨Z626,Z1440,Z2364,Z3538⟩,⟨Z804,(R u34 Z1800 34),(R Z2671 u50 50),Z3787⟩⟩,⟨⟨⟨Z277,Z3944,Z277,Z277⟩,(R u18 Z1089 18),Z2028,Z2966⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z4128,(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1273,(R u107 Z2250 107),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z651,(R u125 Z1491 125),(R u63 Z2396 63),Z3589⟩,⟨(R u82 Z907 82),Z1850,Z2707,Z3814⟩⟩,⟨⟨⟨Z314,Z3971,Z314,Z314⟩,Z1135,Z2056,(R Z3015 u114 114)⟩,⟨⟨(R u75 Z543 75),Z4160,(R u75 Z543 75),(R u75 Z543 75)⟩,(R u82 Z1323 82),Z2275,Z3333⟩,⟨Z681,Z1536,(R (R Z2486 u111 111) u128 128),Z3651⟩,⟨Z960,(R Z1899 u97 97),Z2757,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3860,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z966 u81 81),(R u34 Z1906 34),(R Z2779 u50 50)⟩,⟨⟨Z319,Z3978,Z319,Z319⟩,(R Z1155 u55 55),Z2063,(R Z3093 u59 59)⟩,⟨⟨(R u107 (R u75 Z548 75) 107),Z4167,(R u107 (R u75 Z548 75) 107),(R u107 (R u75 Z548 75) 107)⟩,(R u82 Z1332 82),Z2294,Z3385⟩,⟨Z718,(R Z1549 u96 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3684⟩⟩,⟨⟨⟨Z159,Z3886,Z159,Z159⟩,(R u82 Z1011 82),Z1955,Z2872⟩,⟨⟨Z345,Z4053,Z345,Z345⟩,Z1211,(R u34 Z2122 34),(R u127 (R u125 Z3154 125) 127)⟩,⟨(R u75 Z600 75),Z1398,Z2341,Z3489⟩,⟨Z777,Z1765,(R Z2644 u123 123),Z3759⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3919,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1063,Z2011,Z2922⟩,⟨⟨Z401,(R (R Z4078 u32 32) u96 96),Z401,Z401⟩,Z1247,(R u107 Z2198 107),(R u125 Z3208 125)⟩,⟨Z633,(R Z1446 u96 96),Z2370,Z3547⟩,⟨Z814,(R u34 Z1813 34),Z2681,Z3794⟩⟩,⟨⟨⟨Z288,Z3952,Z288,Z288⟩,(R u82 Z1109 82),Z2042,(R Z2989 u50 50)⟩,⟨⟨Z488,Z4135,Z488,Z488⟩,Z1288,(R u107 Z2256 107),(R u63 Z3270 63)⟩,⟨Z658,Z1506,Z2453,Z3596⟩,⟨Z924,Z1866,(R (R Z2726 u55 55) u61 61),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z972 18),(R u34 Z1917 34),Z2787⟩,⟨⟨Z329,(R (R Z4019 u32 32) u96 96),Z329,Z329⟩,Z1167,Z2083,Z3111⟩,⟨(R u75 Z555 75),(R Z1363 u59 59),(R Z2302 u61 61),Z3437⟩,⟨Z722,(R u63 Z1568 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3703⟩⟩,⟨⟨⟨Z186,Z3901,Z186,Z186⟩,Z1027,(R Z1981 u55 55),(R Z2883 u55 55)⟩,⟨⟨Z353,Z4060,Z353,Z353⟩,Z1218,(R u34 Z2134 34),(R u127 (R u125 Z3164 125) 127)⟩,⟨Z610,(R Z1420 u32 32),Z2351,Z3496⟩,⟨Z782,Z1778,Z2652,Z3763⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3930,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1071 u81 81),Z2017,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z405,Z4109,Z405,Z405⟩,(R Z1259 u17 17),(R (R (R u107 Z2217 107) u111 111) u123 123),(R u125 Z3213 125)⟩,⟨Z639,Z1464,Z2376,Z3572⟩,⟨(R Z824 u96 96),(R u98 Z1829 98),Z2692,Z3803⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3958,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u82 Z1119 82),Z2046,Z2994⟩,⟨⟨(R Z506 u66 66),Z4139,(R Z506 u66 66),(R Z506 u66 66)⟩,(R u18 Z1299 18),Z2261,Z3321⟩,⟨Z664,Z1510,Z2460,Z3632⟩,⟨Z936,Z1881,(R u125 Z2743 125),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z3876,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,(R u18 Z985 18),(R u98 Z1936 98),Z2794⟩,⟨⟨Z334,Z4040,Z334,Z334⟩,(R (R Z1180 u95 95) u119 119),(R u107 Z2093 107),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u75 Z559 75),(R (R Z1367 u11 11) u59 59),(R u125 Z2321 125),Z3458⟩,⟨(R Z746 u11 11),(R u63 Z1573 63),(R (R Z2615 u55 55) u59 59),Z3737⟩⟩,⟨⟨⟨Z194,Z3908,Z194,Z194⟩,Z1039,Z1985,Z2901⟩,⟨⟨Z378,(R (R Z4067 u32 32) u96 96),Z378,Z378⟩,(R Z1230 u96 96),(R u98 Z2152 98),Z3177⟩,⟨Z622,Z1429,Z2358,Z3524⟩,⟨Z790,Z1791,Z2656,Z3774⟩⟩,⟨⟨⟨Z247,Z3937,Z247,Z247⟩,(R u18 Z1081 18),Z2021,(R u125 Z2955 125)⟩,⟨⟨(R u65 Z437 65),Z4113,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1265,Z2240,(R u63 Z3235 63)⟩,⟨Z647,(R Z1473 u61 61),(R u63 Z2385 63),Z3578⟩,⟨(R Z829 u96 96),(R u98 Z1839 98),(R Z2699 u114 114),Z3809⟩⟩,⟨⟨⟨Z308,Z3965,Z308,Z308⟩,Z1129,Z2053,Z3004⟩,⟨⟨(R u75 Z539 75),Z4156,(R u75 Z539 75),(R u75 Z539 75)⟩,(R u82 Z1316 82),Z2267,Z3327⟩,⟨Z670,Z1533,(R (R Z2482 u111 111) u128 128),Z3641⟩,⟨Z950,Z1893,Z2753,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3882,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,(R u82 Z1007 82),(R u98 Z1944 98),(R Z2802 u114 114)⟩,⟨⟨Z341,Z4046,Z341,Z341⟩,Z1189,(R u107 Z2106 107),(R Z3123 u128 128)⟩,⟨(R u75 Z594 75),(R u75 Z1381 75),Z2331,Z3464⟩,⟨(R Z750 u11 11),(R u98 Z1739 98),Z2623,Z3745⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3914,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1051,(R Z2006 u111 111),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z394,(R (R Z4074 u32 32) u96 96),Z394,Z394⟩,Z1235,(R u98 Z2160 98),(R Z3198 u61 61)⟩,⟨Z628,(R Z1441 u96 96),Z2365,Z3539⟩,⟨Z805,(R u34 Z1801 34),(R Z2673 u50 50),Z3789⟩⟩,⟨⟨⟨Z281,Z3945,Z281,Z281⟩,(R u18 Z1094 18),Z2031,Z2969⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4129,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1274,(R u107 Z2252 107),(R u63 Z3265 63)⟩,⟨Z652,(R u125 Z1492 125),(R u63 Z2398 63),Z3591⟩,⟨(R u82 Z910 82),Z1852,Z2710,Z3817⟩⟩,⟨⟨⟨Z315,Z3972,Z315,Z315⟩,Z1141,Z2057,(R Z3016 u114 114)⟩,⟨⟨(R u75 Z544 75),Z4161,(R u75 Z544 75),(R u75 Z544 75)⟩,(R u82 Z1325 82),Z2276,Z3335⟩,⟨Z694,Z1545,(R Z2487 u128 128),Z3661⟩,⟨Z961,(R Z1901 u97 97),Z2761,Z3849⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
