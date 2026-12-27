import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 155655) (lf 4094074931) (lf 123709622493337) (lf 1056865)) (node (lf 12013756563) (lf 1548349) (lf 106390194929471084095537232) (lf 3457359)) (node (lf 6509830173) (lf 14027399305) (lf 129758144512170) (lf 3416479)) (node (lf 3288703019) (lf 132506252353737) (lf 13724936101522781667380) (lf 136351656640566))) (node (node (lf 11208351879) (lf 1499191) (lf 121510733373595) (lf 3244315)) (node (lf 12282159239) (lf 139100905971869) (lf 16242229475) (lf 3244381)) (node (lf 10847144912192706764806) (lf 120410416439435) (lf 139104127639757) (lf 1785946)) (node (lf 26941189349391) (lf 133605361344659) (lf 1990839) (lf 133054732320846))) (node (node (lf 5033517067) (lf 3825655861) (lf 68725718605853) (lf 3506479)) (node (lf 10537361547) (lf 11806492702015303843872) (lf 1908841) (lf 3309929)) (node (lf 7046897705) (lf 15906480331) (lf 132507057856721) (lf 131951596797976)) (node (lf 3288719405) (lf 16443482325) (lf 136905641238713) (lf 128658296356966))) (node (node (lf 13892706439) (lf 1116994424628740264) (lf 123709890863261) (lf 3350935)) (node (lf 51131384602653) (lf 113812943986823) (lf 136905372803241) (lf 3391859)) (node (lf 58827026554891) (lf 114363102445710) (lf 1666395641519685682) (lf 100067235512366)) (node (lf 63225878454323) (lf 6510288981) (lf 139104060407996) (lf 63225878454323)))) (node (node (node (lf 1204363) (lf 7852204085) (lf 136904298930329) (lf 3260675)) (node (lf 954862087519248530) (lf 8389107771) (lf 123709890961617) (lf 3359063)) (node (lf 1482921) (lf 50033081294923) (lf 129207784521898) (lf 3383707)) (node (lf 7315267629) (lf 1728595) (lf 139104664576181) (lf 123157785346106))) (node (node (lf 13356032135) (lf 30239992635415) (lf 120960977617050) (lf 3195173)) (node (lf 972861642219094152) (lf 516155) (lf 57731273252903) (lf 3440993)) (node (lf 100616656707719) (lf 981897982156300426) (lf 139104127393965) (lf 1966192)) (node (lf 11142112670088899674126) (lf 1744981) (lf 66528306077785) (lf 126458467762266))) (node (node (lf 13624270987) (lf 8120639543) (lf 68725718491165) (lf 3359031)) (node (lf 120409073885339) (lf 178126521466952) (lf 66527500755017) (lf 3441003)) (node (lf 15637749927) (lf 15906611405) (lf 132506990739664) (lf 95667980976156)) (node (lf 7583703085) (lf 6376071251) (lf 68727329235005) (lf 138553901154406))) (node (node (lf 1204243) (lf 11584834534455804051498) (lf 8265136760400524181660) (lf 3506497)) (node (lf 846763051944411276) (lf 1646665) (lf 1117024664621220008) (lf 3277173)) (node (lf 102816082665643) (lf 62127843434573) (lf 16443662515) (lf 123156980039726)) (node (lf 63225610002451) (lf 8120967257) (lf 1056831) (lf 63225610002451)))) (node (node (node (lf 2617368583) (lf 12148170901) (lf 1794139) (lf 3350935)) (node (lf 3691175955) (lf 8389107765) (lf 15101264080) (lf 3490135)) (node (lf 30239724216359) (lf 58829174300683) (lf 68727060930637) (lf 3506559)) (node (lf 15906218155) (lf 63227623530515) (lf 139104664330421) (lf 133053390143546))) (node (node (lf 109962438189190) (lf 11437260579116744491030) (lf 1810525) (lf 3326245)) (node (lf 972878684850651272) (lf 4228309039) (lf 1612345848116068390) (lf 3162467)) (node (lf 819750800968704134) (lf 6241755211) (lf 1974385) (lf 85772107743256)) (node (lf 97318524510351) (lf 7852466261) (lf 13872528070710125199416) (lf 136354072559706))) (node (node (lf 112161729912970) (lf 8120639541) (lf 139103322218715) (lf 3506487)) (node (lf 14698111115) (lf 14228750536) (lf 13282160193960348811304) (lf 3244397)) (node (lf 12416524425) (lf 12322848423588720623630) (lf 132506722107568) (lf 119857237147676)) (node (lf 132503030849705) (lf 5973270551) (lf 14020102025498287898684) (lf 138554169589866))) (node (node (lf 3422773267) (lf 103916399648923) (lf 6510338127) (lf 3227973)) (node (lf 10335993998) (lf 5973352521) (lf 1630362445917470794) (lf 3375481)) (node (lf 129205167055019) (lf 62128917192781) (lf 2007157) (lf 136351119769646)) (node (lf 102816485367955) (lf 8120901657) (lf 8658067569) (lf 102816485367955)))) (node (node (node (lf 4765048839) (lf 16443187381) (lf 12765570287955624935450) (lf 3514795)) (node (lf 10268893319) (lf 139100906021045) (lf 194621209362531) (lf 3391835)) (node (lf 56628540203047) (lf 120410416455883) (lf 13429788193594314162220) (lf 1425454)) (node (lf 12684992653) (lf 63228026183699) (lf 2040051) (lf 123159127523406))) (node (node (lf 2885804043) (lf 12282388631) (lf 53332555816989) (lf 3309867)) (node (lf 50031738707979) (lf 4094042145) (lf 15504007367) (lf 3424615)) (node (lf 3825541159) (lf 5436448781) (lf 13577380161132188991568) (lf 119856968712216)) (node (lf 96768768688270) (lf 14832804051) (lf 16712114393) (lf 131956428636256))) (node (node (lf 11745222795) (lf 101717107875993) (lf 139103053766813) (lf 3440955)) (node (lf 8043618171440365453450) (lf 5302181895) (lf 132506789404873) (lf 3375473)) (node (lf 58827026571307) (lf 113813078204559) (lf 64329148424243) (lf 131951865233436)) (node (lf 131953275011240) (lf 1540282755513466902) (lf 139104127525053) (lf 136355683172466))) (node (node (lf 12013707411) (lf 103366643826858) (lf 1843297) (lf 3211591)) (node (lf 1228942) (lf 14564270279) (lf 130307900334283) (lf 3187075)) (node (lf 1053944579064430763) (lf 123709085573321) (lf 68727329415221) (lf 123157516910646)) (node (lf 133603213598867) (lf 53332287234073) (lf 8658034785) (lf 133603213598867))))) (node (node (node (node (lf 141838208024582) (lf 7852171315) (lf 136903762026649) (lf 3162371)) (node (lf 14161240211) (lf 4094124085) (lf 106390194929471084095537184) (lf 3490127)) (node (lf 6509830169) (lf 15638143177) (lf 1062978719843958954) (lf 3441021)) (node (lf 4094009387) (lf 1008921229322191048) (lf 13724936103172250435636) (lf 138550679928886))) (node (node (lf 13355835527) (lf 31339772796967) (lf 120410684874907) (lf 3277083)) (node (lf 819738705199775878) (lf 139100905906333) (lf 16242262243) (lf 3318163)) (node (lf 100617059377319) (lf 129206509461643) (lf 139104127639725) (lf 1835104)) (node (lf 26941189316623) (lf 119860996235410) (lf 1892535) (lf 136353267253326))) (node (node (lf 11476770955) (lf 66524279136309) (lf 68725987057749) (lf 3522863)) (node (lf 12550643867) (lf 11806492702015035408416) (lf 66528037642343) (lf 3342697)) (node (lf 11879653543) (lf 14832771277) (lf 132507057856689) (lf 133051108442136)) (node (lf 62125695688749) (lf 14832803989) (lf 1121530463204868280) (lf 131956831289446))) (node (node (lf 113811198697607) (lf 1531963) (lf 139103322218653) (lf 3375425)) (node (lf 85837127663781805736280084) (lf 127007486173319) (lf 132506789159081) (lf 3424627)) (node (lf 58827831861259) (lf 113813011087502) (lf 1666395090623021106) (lf 102266258800686)) (node (lf 63225475784723) (lf 8120901717) (lf 1139544861982818492) (lf 63225475784723)))) (node (node (node (lf 9799024774) (lf 7852236853) (lf 136903761928345) (lf 3285391)) (node (lf 1237015) (lf 68723570860085) (lf 123709823844560) (lf 3408215)) (node (lf 1482925) (lf 58829174317131) (lf 1941613) (lf 3408255)) (node (lf 7315365933) (lf 6107603027) (lf 139104933028053) (lf 126456320278586))) (node (node (lf 7305658333200028598407) (lf 11437260579666835947558) (lf 120960977551514) (lf 3227941)) (node (lf 972878684850667668) (lf 516151) (lf 56631493189671) (lf 3490145)) (node (lf 100617059360903) (lf 1053955576194228362) (lf 1080994218401956012) (lf 1982578)) (node (lf 11142112670088899641358) (lf 5973385299) (lf 66528306077753) (lf 128657491050586))) (node (node (lf 11476885643) (lf 66524279136297) (lf 105181121517887267174711324) (lf 3408183)) (node (lf 12550627475) (lf 1679561) (lf 66527500754985) (lf 3457387)) (node (lf 12416589993) (lf 1695823) (lf 132506990739632) (lf 100066027552796)) (node (lf 7583703081) (lf 5973368903) (lf 14020102025498824900700) (lf 131957099724906))) (node (node (lf 1812127763) (lf 11584834534455804051482) (lf 9298154428528259072156) (lf 3522881)) (node (lf 990878240020267148) (lf 5436416071) (lf 1925227) (lf 3309941)) (node (lf 96218878664843) (lf 53331750412361) (lf 134706483716275) (lf 126455514972206)) (node (lf 11289668611578937106450) (lf 6510288921) (lf 778303) (lf 11289668611578937106450)))) (node (node (node (lf 4764852231) (lf 16443154611) (lf 51133398278219) (lf 3416479)) (node (lf 3691175943) (lf 8389107757) (lf 1859683) (lf 3539287)) (node (lf 56628003282983) (lf 58829979607051) (lf 68727060930605) (lf 3539327)) (node (lf 12685025453) (lf 7718264915) (lf 1135043461982863540) (lf 136351925076026))) (node (node (lf 109962438312073) (lf 12416639155) (lf 53332555817045) (lf 3162407)) (node (lf 1269787) (lf 4228358201) (lf 1612345298024710182) (lf 3309923)) (node (lf 1035923583082487942) (lf 7315497035) (lf 62129722695729) (lf 100065759117336)) (node (lf 96218744414351) (lf 5973385237) (lf 13872528070710125068344) (lf 138553095848026))) (node (node (lf 1171471) (lf 8120639529) (lf 123709890977949) (lf 3522871)) (node (lf 14698373275) (lf 1630279) (lf 13282196222757367775272) (lf 3309933)) (node (lf 15637881001) (lf 12322848423588720590862) (lf 1085497268139327664) (lf 123155772080156)) (node (lf 97318457409704) (lf 6376022039) (lf 139104664527069) (lf 133057014022256))) (node (node (lf 5570256915) (lf 103916399583387) (lf 778331) (lf 3293509)) (node (lf 10335993998) (lf 7047094345) (lf 1630362445917470762) (lf 3408249)) (node (lf 129204361715851) (lf 62128917192777) (lf 68727597867123) (lf 102266795671606)) (node (lf 133603213615283) (lf 66526963769429) (lf 8658067553) (lf 133603213615283)))) (node (node (node (lf 9597689991) (lf 12685058197) (lf 12765570287405265141786) (lf 3547567)) (node (lf 12282175639) (lf 103916399599773) (lf 194621209395299) (lf 3440987)) (node (lf 56628003266567) (lf 129206509478091) (lf 139104396091627) (lf 1490998)) (node (lf 15906349229) (lf 12470512453668838203410) (lf 2040039) (lf 126457662455886))) (node (node (lf 5033287691) (lf 12282290327) (lf 68725718605909) (lf 3359023)) (node (lf 10404224881745549475850) (lf 3825606689) (lf 15504007335) (lf 3457383)) (node (lf 7046766631) (lf 7315628109) (lf 13577380161132188991536) (lf 123155503644696)) (node (lf 96768768655502) (lf 16443416787) (lf 16712114361) (lf 133055940280416))) (node (node (lf 13892706443) (lf 136901614280857) (lf 139103322218709) (lf 3473723)) (node (lf 1286173) (lf 6912794631) (lf 132506789404841) (lf 3457393)) (node (lf 58827831877675) (lf 114363102478534) (lf 63228563054643) (lf 133051376877596)) (node (lf 1466419) (lf 1540282755513368598) (lf 139104597410012) (lf 138554706460786))) (node (node (lf 10403111059) (lf 103366643826842) (lf 53332555800657) (lf 3162443)) (node (lf 10335993998) (lf 15638012103) (lf 130307900137643) (lf 3219847)) (node (lf 1053937981860438154) (lf 132505178595529) (lf 68727597867093) (lf 126456051843126)) (node (lf 1089971177462849682) (lf 66526963769369) (lf 1056889) (lf 1089971177462849682))))) (node (node (node (node (lf 1138823) (lf 4094107701) (lf 136904298930377) (lf 3187075)) (node (lf 14161436819) (lf 4094124077) (lf 106390194929471084095471648) (lf 3293523)) (node (lf 160532187676712) (lf 14564270217) (lf 129758144315562) (lf 3539325)) (node (lf 7315234859) (lf 1080978823360118984) (lf 139104933028083) (lf 113262180548666))) (node (node (lf 11208417415) (lf 31339772796951) (lf 120960977617098) (lf 3490077)) (node (lf 1253401) (lf 851282596235411612) (lf 1892455) (lf 3375457)) (node (lf 96218610196615) (lf 129207314768011) (lf 139104396091597) (lf 1884262)) (node (lf 25841409253391) (lf 133055135768722) (lf 136355684073654) (lf 138552290541646))) (node (node (lf 10403045515) (lf 3825655849) (lf 68725987057741) (lf 3211569)) (node (lf 14698127515) (lf 11806492700915523780640) (lf 62129454243913) (lf 3359083)) (node (lf 12416524455) (lf 15906513101) (lf 132507057660081) (lf 136349643374616)) (node (lf 3288719401) (lf 16443416725) (lf 2072701) (lf 133056342933606))) (node (node (lf 13892968591) (lf 33539064487979) (lf 139103053717661) (lf 3408193)) (node (lf 85837127663781805736280076) (lf 126457663258823) (lf 1080992019110232232) (lf 3473779)) (node (lf 10994736874783114616842) (lf 1712209) (lf 16443662563) (lf 113261375242286)) (node (lf 32439284424723) (lf 5973385241) (lf 1139544861982818492) (lf 32439284424723)))) (node (node (node (lf 1105927) (lf 12416622771) (lf 1117015867454554312) (lf 3293443)) (node (lf 1677910035) (lf 68723570860061) (lf 15101296856) (lf 3424599)) (node (lf 12081004712) (lf 58829979639883) (lf 68727060930667) (lf 3441023)) (node (lf 11879686315) (lf 7718215763) (lf 139104933028021) (lf 128655343566906))) (node (node (lf 110511187370119) (lf 11437260579666835947542) (lf 990912328639266970) (lf 3260709)) (node (lf 7969822186296669536392) (lf 516143) (lf 1612345848116297798) (lf 3514795)) (node (lf 127005875364007) (lf 1053962173263995018) (lf 1135037413930401964) (lf 2031736)) (node (lf 11142112669538808283150) (lf 6241820755) (lf 66527500640313) (lf 131956025983066))) (node (node (lf 13624369291) (lf 66524279136281) (lf 123709890978005) (lf 3424567)) (node (lf 14698111123) (lf 1745097) (lf 66528037642313) (lf 3539307)) (node (lf 11879653513) (lf 44535523139599) (lf 1085497268139327664) (lf 102265050841116)) (node (lf 11216124826914795126824) (lf 5973368855) (lf 14020102025498824900668) (lf 133056611369066))) (node (node (lf 3422740499) (lf 11584834534455803985946) (lf 6510338139) (lf 3547567)) (node (lf 990895282651873428) (lf 5973286983) (lf 59930564976683) (lf 3342709)) (node (lf 102815948431499) (lf 62127843434569) (lf 133605898215603) (lf 131953073193006)) (node (lf 11289920815357093109778) (lf 8120901705) (lf 210015311609918) (lf 11289920815357093109778)))) (node (node (node (lf 2617434119) (lf 12685090997) (lf 12765570287955625001034) (lf 3449251)) (node (lf 10256632912558071889926) (lf 8389107741) (lf 63229100089443) (lf 3178841)) (node (lf 56628540153895) (lf 12175328513094859710474) (lf 13429734148749316948012) (lf 1245208)) (node (lf 11879686285) (lf 6107586579) (lf 1117027414004367540) (lf 138550948364346))) (node (node (lf 1138699) (lf 100617327796375) (lf 53332555817037) (lf 3162411)) (node (lf 50031738724379) (lf 4094107697) (lf 15638257891) (lf 3342691)) (node (lf 1035927981128999046) (lf 6241787981) (lf 62129722499121) (lf 102264782405656)) (node (lf 792729753094504590) (lf 7852499029) (lf 13872528070709319761976) (lf 126458870415456))) (node (node (lf 43433863536651) (lf 8120639513) (lf 139103053766869) (lf 3359035)) (node (lf 120409073868947) (lf 5302198343) (lf 13282196226605859799080) (lf 3342701)) (node (lf 1400875) (lf 12322848423038629232654) (lf 1990771) (lf 126454307012636)) (node (lf 131953275027628) (lf 5570617367) (lf 139104664527037) (lf 136355548954736))) (node (node (lf 10134659219) (lf 102816351084699) (lf 6376087631) (lf 3342661)) (node (lf 1261718) (lf 7047159881) (lf 1630362445917274154) (lf 3424633)) (node (lf 129205167022219) (lf 123709085573325) (lf 66528306159669) (lf 113261912113206)) (node (lf 102816619585683) (lf 53332287332377) (lf 1056893) (lf 102816619585683)))) (node (node (node (lf 10134560903) (lf 16443220149) (lf 121510733439179) (lf 3383707)) (node (lf 100615582834823) (lf 139100906021037) (lf 133606435250403) (lf 3473755)) (node (lf 56628540137479) (lf 129207314784459) (lf 132507057873101) (lf 1523770)) (node (lf 1433647) (lf 133605361361107) (lf 2039991) (lf 128656685744206))) (node (node (lf 2885902347) (lf 828762948696850582) (lf 51133398294557) (lf 3408175)) (node (lf 10404368996933625331722) (lf 11806492702015303909424) (lf 15503777959) (lf 3539303)) (node (lf 3825606697) (lf 14027432139) (lf 13577380161132188794928) (lf 126454038577176)) (node (lf 96218677297294) (lf 14832836821) (lf 16712016089) (lf 136354475212896))) (node (node (lf 113811198697611) (lf 136901614182553) (lf 123709890928797) (lf 3506491)) (node (lf 33537319477275) (lf 12027736546106405347334) (lf 136904835915977) (lf 3482023)) (node (lf 32438747488267) (lf 936862535504150670) (lf 1666395641519816786) (lf 136349911810076)) (node (lf 32439284441139) (lf 1540282755110715414) (lf 139104597409980) (lf 138555109113976))) (node (node (lf 12013723795) (lf 103366643761306) (lf 53332555735073) (lf 3359055)) (node (lf 2214830105) (lf 14564335817) (lf 129207851638955) (lf 3375485)) (node (lf 1053944578930204810) (lf 132506252353743) (lf 68727597867061) (lf 128655075131446)) (node (lf 1089973376486105234) (lf 103972048137830297449857048) (lf 8657969249) (lf 1089973376486105234))))) (node (node (node (node (lf 1204359) (lf 3825639445) (lf 123709622395033) (lf 3227907)) (node (lf 86321931657363) (lf 4094124061) (lf 106390194929471083827036192) (lf 3342675)) (node (lf 1417385) (lf 1663051) (lf 1062978719843958954) (lf 3359103)) (node (lf 3288702989) (lf 1080987069898653896) (lf 139104664576213) (lf 119859250413626))) (node (node (lf 13355901063) (lf 31339772698647) (lf 990912328639266970) (lf 3178789)) (node (lf 828746454143238280) (lf 1135011022027194524) (lf 57731273482279) (lf 3408225)) (node (lf 127005338443943) (lf 1053962173398221003) (lf 139104396091565) (lf 1917034)) (node (lf 11142112670088899674150) (lf 1089990970819895442) (lf 2039929) (lf 123159932829786))) (node (node (lf 11476787339) (lf 3825655833) (lf 68725987057693) (lf 3277107)) (node (lf 102814874558603) (lf 696393) (lf 62129454243881) (lf 3391851)) (node (lf 11342766217) (lf 14027432077) (lf 132506789224625) (lf 138548666662936)) (node (lf 7583703087) (lf 9003002018649834406036) (lf 68727329366109) (lf 136354877866086))) (node (node (lf 927837190347636870) (lf 32439015923739) (lf 139103053652125) (lf 3440961)) (node (lf 121506572230805) (lf 126457260597382) (lf 1117020816129196200) (lf 3506547)) (node (lf 10994736881380184383498) (lf 53331750412365) (lf 16443662547) (lf 119858445107246)) (node (lf 63225878470707) (lf 6510288969) (lf 1056863) (lf 63225878470707)))) (node (node (node (lf 1543626759) (lf 12685058227) (lf 1117012018828214424) (lf 3326211)) (node (lf 3691192343) (lf 4094074909) (lf 15101296848) (lf 3473751)) (node (lf 1368103) (lf 50033081278475) (lf 68726792478765) (lf 3473791)) (node (lf 12684992683) (lf 63228026200147) (lf 136905641074869) (lf 131953878499386))) (node (node (lf 110512261243017) (lf 11437260579666835849238) (lf 120410617757850) (lf 3309861)) (node (lf 972878684850667656) (lf 4228341815) (lf 1612345848116297766) (lf 3539297)) (node (lf 127005338427527) (lf 5436448843) (lf 1135039063399170220) (lf 2064508)) (node (lf 97318524510375) (lf 7852433491) (lf 13872528070710125199448) (lf 133055537627226))) (node (node (lf 13624500363) (lf 3825639449) (lf 123709890977997) (lf 3473719)) (node (lf 12550627467) (lf 1745101) (lf 66528037642281) (lf 3178861)) (node (lf 15637815465) (lf 12322848423588720623686) (lf 132506990543024) (lf 113260167282716)) (node (lf 132503030849709) (lf 6376071191) (lf 14020102025498824769596) (lf 136355146301546))) (node (node (lf 5570224147) (lf 11584834533905444192282) (lf 794719) (lf 3178821)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 58830516477995) (lf 3252619)) (node (lf 102816082649227) (lf 62128917192783) (lf 1099011914909499570) (lf 133052584837166)) (node (lf 102816619602099) (lf 5973286937) (lf 8658067577) (lf 102816619602099)))) (node (node (node (lf 4764917767) (lf 12416622741) (lf 12765570287955625000986) (lf 3482023)) (node (lf 10268893331) (lf 103916399665309) (lf 194620672491619) (lf 3359067)) (node (lf 30239724199943) (lf 12175328519691929477130) (lf 13429788191944845393964) (lf 1277980)) (node (lf 15906250925) (lf 7718199315) (lf 1135043461982617780) (lf 119860592590926))) (node (node (lf 1812062219) (lf 12282388647) (lf 68725987057755) (lf 3244331)) (node (lf 50031738707987) (lf 4094107681) (lf 15638257831) (lf 3359079)) (node (lf 3288670247) (lf 7315529805) (lf 62129454063665) (lf 113259898847256)) (node (lf 96768768688294) (lf 14564368595) (lf 16712114409) (lf 128657893703776))) (node (node (lf 43433863536647) (lf 101717107974297) (lf 139103053766861) (lf 3391803)) (node (lf 120409073868939) (lf 6912860231) (lf 136905372803303) (lf 3285391)) (node (lf 32438747504683) (lf 114912858300559) (lf 64329148555315) (lf 128653330300956)) (node (lf 131953275027624) (lf 1540282755513466950) (lf 139104664395965) (lf 138554572243056))) (node (node (lf 10403094675) (lf 846779546229620890) (lf 778319) (lf 3162439)) (node (lf 1261710) (lf 14027399367) (lf 1630361895557480490) (lf 3449251)) (node (lf 837765199746654346) (lf 132505178595533) (lf 68727329415253) (lf 119858981978166)) (node (lf 133603213631667) (lf 66526963769417) (lf 8658034801) (lf 133603213631667)))) (node (node (node (lf 10134610055) (lf 16443154581) (lf 121510733439131) (lf 3162391)) (node (lf 12282159251) (lf 139100906021021) (lf 15705358563) (lf 3490139)) (node (lf 10847144907794660253702) (lf 129207314800843) (lf 132507057873069) (lf 1687630)) (node (lf 26941189349415) (lf 120410819158163) (lf 1990887) (lf 131955220676686))) (node (node (lf 5033385995) (lf 1515577) (lf 68725718605901) (lf 3457327)) (node (lf 10537361555) (lf 11806492702015303909408) (lf 1044962122311188646) (lf 3211625)) (node (lf 7046832169) (lf 14832738507) (lf 13577380161131920359472) (lf 128653061865496)) (node (lf 1450033) (lf 16443449557) (lf 136905641238745) (lf 138553498501216))) (node (node (lf 11745222791) (lf 833265998702641304) (lf 139103322218701) (lf 3522875)) (node (lf 51129505521691) (lf 127007486189767) (lf 136905372803273) (lf 3359091)) (node (lf 58827831894059) (lf 114363102478478) (lf 1666395641519816754) (lf 138548935098396)) (node (lf 63225610018867) (lf 1777753) (lf 139104597278908) (lf 63225610018867))) (node (node (lf 14161207443) (lf 102816283967642) (lf 53332287299617) (lf 3440975)) (node (lf 53328528777241) (lf 15638077641) (lf 129758144512202) (lf 3391869)) (node (lf 1417261) (lf 132506252353741) (lf 13724918087124272185396) (lf 131953610063926)) (node (lf 3825639475) (lf 136904298930389) (lf 1056881) (lf 3825639475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd3a3efc1c70e31 0xb423f0c36f08e2 0xbdc1af47e385fa 0x1f7c29f47e586c6) (w 0x1ade38486b68fcf 0x1fa63da84c30f79 0x198a3f5c3fb0e79 0xfec3a047ed8e12)) (q (w 0x19aa3f7c7d50f72 0xfec38a466b8c36 0x1f1c3f587b48fe3 0x1fce37b86f48fd7) (w 0x1fc439647f58cce 0x1fe6384863a8fef 0x1fee15682ab0ec1 0x1bd637a86f70d51))) (q (q (w 0x2a3fec4c30b5d 0x200603e87ff803e 0x200e30e87070bd9 0x1c2437848058de2) (w 0x202638486a4900f 0x17b435287090e0d 0x1952406c4871017 0x185c35d46558e12)) (q (w 0x1ff2408c4b3101f 0x1fb431d4813900a 0x201e40386488c77 0x13a240ac31f0849) (w 0xcf43f1481785fe 0x1b6240dc3611033 0x207e383881d8e12 0x18ac410c6ef0da1)))) (q (q (q (w 0x208433848238a2e 0x6f228bc2c90a2e 0x4640d3482182e2 0x209e0e382c2904b) (w 0x20a63d684390eb1 0x17b2402c8050b65 0xa1c3ac482b8e22 0x20be1698360905b)) (q (w 0x6e40de81430269 0x20ce04c80f89063 0x20d615482ab0ee5 0x1f9a40dc81b06c5) (w 0x57c0d447e78986 0xab41548762906f 0x20e62d6853e8ec7 0x1a9436c82c3090e))) (q (q (w 0x7e4005483b8cc6 0x20fe124822a907b 0x1772420c2890579 0x198a421c18f0322) (w 0x146c2a446558caa 0x1d3c18f8756908b 0xedc40c48478ea2 0x10ac214848d091e)) (q (w 0x212e28d84fe9093 0x1a9a426c4070921 0x1242353c6ff0e02 0x19407b484f86fa) (w 0x214e02c800a90a3 0x21563b080650ee9 0xb023b0c8530ec1 0x1ab435548538552))))) (q (q (q (q (w 0x1a0242cc66910af 0x10242e146818dba 0x21761c0849090b7 0x1904341c6ad0d05) (w 0x193630a864c8c83 0x217e37f87010cc9 0x1a9434bc7090d2d 0x197630c865c90c3)) (q (w 0x1a7a32bc7010cad 0x18043c4465d8cba 0x219630087a690c7 0x2a34bc6970df9) (w 0x21a605f88678182 0x18c416486110ce9 0x21b61bc82d090d7 0x1234248845f08b6))) (q (q (w 0x21c6227886c90df 0x123a386c70d0bd9 0x1004168845f06ea 0xb42439c86f080e) (w 0x18fa43ac45f08b6 0x16c00548778c2e 0x21ee1ba82d090f3 0x192243ec0d10015)) (q (w 0x1fd42d946498e12 0x2206324866290ff 0x1bdc3464883845e 0x1a2638486888d1b) (w 0x1b7438748858de2 0x6ac31fc5ed0c7e 0x190e30d8642910f 0xb4233fc68d0cfd)))) (q (q (q (w 0xfa43c0488988ae 0x1a24352488b8ef2 0x223e38086fe911b 0x22463bc82490f79) (w 0x186630c86ab0909 0x33c355c05b01ed 0x225603281b89127 0x18b40f6860b0c8d)) (q (w 0x182e33782c883db 0x184608286110c61 0x81e16482070cea 0x10a2318c3210855) (w 0x16407b489780fe 0x226e04b80f49133 0x2164160489d8196 0x228606980fa913f))) (q (q (w 0x2a451c16f0015 0x229e06788a58196 0x33c454c05901f5 0xab415588549157) (w 0x22b603280fa90ab 0x2a411c8230209 0xe0443a48af8642 0x1a6638086989163)) (q (w 0x22d620b88b38d16 0x1f5a45bc6b90961 0x22da45cc7a506fa 0x17f43de46158c2a) (w 0x17ec3de48b78bee 0xcfc24748bb8c02 0x22f6032837506be 0x1ea245fc12d0379)))))) (q (q (q (q (q (w 0x230e3e288c18726 0x231614482870ebd 0x17b416087ed0e0d 0x1e2c14387548fdb) (w 0x1d5c14a87d0918f 0x232e26184b09193 0x1dc1e180e70111 0x233624a87b681cf)) (q (w 0x6e2108c2110111 0x234602e88cf82de 0x153c2a582ff09cd 0x1c46356871091a7) (w 0x22dc3dc85f90fa9 0xbf41818550916f 0x1b6e30b86da91ab 0x1e9a46bc3e90ee1))) (q (q (w 0x23663a987bf0882 0x1b1246dc0270015 0x11bc39146c58e12 0x237e171836091bb) (w 0x9e413e808103f5 0x1b8e37b86e291c3 0x238e1b1833d0659 0x1c2436f48e586c2)) (q (w 0x152c1a2852c8e13 0x54e0a988e78aa2 0xd14474c4e70aa1 0x23ae469852d0596) (w 0x42c130415382a6 0xcfc19548ed820e 0x3da477c429085e 0x7d413d48f1808e)))) (q (q (q (w 0x23d60a581d291e7 0xafa47bc0610015 0x1ea242fc5cf10be 0x192a47cc7770232) (w 0x21e247dc6e10e02 0x1bc42da48fd80c2 0x240606980f691ff 0x240e106821504f5)) (q (w 0x3e2482c18d0219 0x63c0bd49078116 0x229c484c27b04fe 0x180a485c05b00c2) (w 0xc313890d8df2 0x5640b0890f820a 0x244e06987209223 0x3d248ac3fb0b65))) (q (q (w 0x1c04370491780fa 0x1c2638486f09233 0x8b247dc8fb0459 0x1bc432585b3079e) (w 0x1b7c370861d0c26 0x16ca1e7c5eb0bce 0xf4c1e4822d100e 0x17ac2f383cf0ac2)) (q (w 0xf3e04f80f48793 0x184e00583d3819a 0xc230ec1f51215 0x7c07a4305860a) (w 0x6a431d82c08c97 0x1b7e0ed823c8c77 0x180c00146e1821e 0xbdc17346038c0a))))) (q (q (q (q (w 0x201e04f800a8c0b 0x31407b490b8142 0x247601383609237 0x225e066889701f5) (w 0xd7a48fc5730ac1 0x5f2302c3630c0a 0x1c0431e4921831a 0x6f449081ba8c7b)) (q (w 0x248e14b810c9243 0x249612382490e89 0xa2415f865504d9 0x1dc232ac5eb0bce) (w 0x10a2493c79302be 0x83c0fd492981a6 0x24b61bd82d09257 0x197a497c07b0015))) (q (q (w 0x15cc2e7461b8c36 0x24c604580f48cbf 0x3d248ac24d1229 0x9c07c493380fe) (w 0x24de08c84b2926b 0x193a49cc06101f1 0x13428446178c2e 0xc7c1b1493b8096)) (q (w 0x153c17f8382927b 0x124284493f8a96 0x15cc1e44941808e 0x251612482c29287) (w 0x14024a3c4c30b69 0x207433e49498a36 0xa40dd467d8a7e 0x252e0b881b8903b)))) (q (q (q (w 0x177a4a6c2990219 0x25462b8894f8502 0x4ca4a9c51b0bb5 0x17c00549558286) (w 0x166c2cc84a092af 0x256e2d184a092b3 0x1154444495d8b42 0x16524afc4251113)) (q (w 0x22041164961877e 0x1b743654963857e 0x176a32dc65b12cb 0x6e24b3c5e1043a) (w 0x6e24b4c191032e 0x6e24b5c18f0326 0x9409a496d8286 0x25be0dc81bd0286))) (q (q (w 0x25c6490804b0379 0x165230bc6170d75 0x1aee2f085db043a 0x9b24b9c1e704d5) (w 0x196e0af84f50cb6 0xe924bac7010d8d 0xdec1b049778776 0x25ee10981fa92f3)) (q (w 0x2a4bec5450a55 0x260604c897f812e 0x9a24c1c49509ed 0x18f436349858c36) (w 0x1b1e28584f08c7b 0x1c624c3c3c10bc1 0x1be433d498980ca 0x21c622688708cf7))))))) (q (q (q (q (q (q (w 0x122a4c5c48d0922 0x184419498d86fa 0x26462398720931f 0x1ca24c9c1c70e51) (w 0x14342e847df8fbe 0x178410e810c932b 0x9407d49978bb6 0x108c07d499980c2)) (q (w 0x2676286853c9337 0xb4235cc6f70d71 0xef416846f7889e 0x2686032835e933f) (w 0x15242a7814f09cd 0x26960c982a49347 0xb424d3c40505a1 0x1c242d949a985f2))) (q (q (w 0x26ae16d89108e13 0x16ca37bc44d0ded 0x41c0ea49ad87e2 0x185c11741d583ae) (w 0x5cc0de41d78962 0x26be4b284f48c2f 0x177c4d8c19b0a55 0x21ea4dac5db1367)) (q (w 0x1941b149b786f2 0xc486866e9373 0x794487466f8592 0x8742cb490d83ba) (w 0xe0416845978bae 0x12441a1848c9377 0xb2c167840f137b 0x270603d80f8937f)))) (q (q (q (w 0x1c7a4e1c1f704fd 0x21ac08249c588ee 0x123c17e848c90d7 0x27261df85da938f) (w 0x120a4e5c1190e79 0xc74215489f913e 0x8400549cd88ae 0xc7c1ad49cf808a)) (q (w 0x274e22885de93a3 0x220611688810585 0x10a20f6c1ed0209 0x20124eac42f067e) (w 0x202c24149d78ae6 0x276e34c870a93b3 0x10dc4eec5ed082a 0x19ba4efc46d0be6))) (q (q (w 0x176a184c309061e 0x13419549e18336 0xafa4f1c429084a 0xafa4f2c5f5052a) (w 0x122a43fc5fb10fe 0xd2429649e7870a 0x27ae069827a93d3 0x27b626085710b5d)) (q (w 0x15424f7c50d09e1 0xe2c33749f189ae 0x1004168438b872a 0x13042a84395880e) (w 0x16d44fac1bf13e7 0x269a4fbc2550586 0xdfc4dd49a787fe 0x15240cb89e89377))))) (q (q (q (q (w 0x1b7434e49e98aa2 0x1b2e27b84150d96 0x1b76109821d04f1 0x10624fcc0bf0015) (w 0x25b40de49fb886e 0x134022835e92db 0x105c430848293fb 0x27fe0a8803090c3)) (q (w 0xc6c500c52109fd 0x13141b985389407 0x281e1b58486940b 0x1c462f687110d21) (w 0x5da504c70b0bd9 0x111c4ec4a0b8322 0x283e21b89d8941b 0x17b437f87010e15))) (q (q (w 0x19d633a82c88dff 0xd8a380c6fd0b99 0xc4058470b80b6 0x14bc0c885089423) (w 0x1c1c40484809427 0x1a4635686908e0f 0x9bc404c61b0e25 0x19b4329426f8bda)) (q (w 0x17b411687130ca7 0x2856047824d0cdb 0x8e1af802306b5 0x8a50bc28d04d5) (w 0x8c1734a1986fa 0xdbc29e4a1b86b6 0x207e40f85ec943b 0xb2250fc4c30959)))) (q (q (q (w 0x16142ed46718ce2 0x288e18d8a1a9443 0xc5a512c2d1136e 0x19cc16443178076) (w 0x19ce0c485168593 0x1352513c6eb0afd 0x4ee25684b30276 0x1a7a383c7070bd9)) (q (w 0x35c217469f8d5a 0x202640485ec9453 0xe12515c4c10959 0x11542ed4a2d859e) (w 0x13fc027832888ab 0x20241354a2f8a02 0x28c622d85da9013 0x276c20b4a338b0e))) (q (q (w 0xef424849db8bda 0x113440a4a35891e 0x28e616b834e946f 0x2a3f0c2d70fc1) (w 0x135c2a44a3b80fa 0x279e1dc89e6947b 0xb0a43fc25510fd 0x1e41084a3f848e)) (q (w 0x8461e0859680f3 0x24522cbc5f70ff9 0x16430b47fd8bf2 0x245623689fa8c2f) (w 0x20fa420c2a91081 0x180444f483f8556 0x27ee2368a0e913f 0x20ea430c46d10c1)))))) (q (q (q (q (q (w 0x1834001483b8bf6 0x183e30780028c1b 0xa303c6070005 0x189c08240038c12) (w 0x189e31481048c13 0x412314c62b0209 0x18bc082462b8c5a 0x18b638985ec820b)) (q (w 0x18922f6c70f0bd9 0x1be435846258d5a 0x19de37c86768c5f 0x18ca30fc6f90c3d) (w 0x1be431a46338df2 0x189e37d86268c6b 0x18a2303c6ef0c0d 0x1bbc33846298dde))) (q (q (w 0xe36b80028ce3 0x1a12315c6d70c55 0x1a8c30646858d46 0xb2635182c88c1b) (w 0x25f2307c6610c1d 0x17d44204661868a 0x1ab62fb87e68d47 0x1872358c5f313f5)) (q (w 0xd94356461d80ca 0x1b5e014800a8d5b 0x23a2377c30d1471 0x1be62968197020e) (w 0xafa37dc0b5142d 0xd242a7470f850e 0x1324265886a8e27 0x210600f80a28fcf)))) (q (q (q (w 0x2422474c04b02f5 0x198a4bec0090106 0x207c29e49fb9006 0x285e18c8a1a941f) (w 0x268a33fc67f06a9 0x22cc20d4a398a4a 0xd6c024832c9483 0x65c2964a4386c2)) (q (w 0x28c2296c5490aa2 0xa4c30849b39366 0x291e067800a948b 0x5ea524c60f0d69) (w 0x27ec1614a4b808e 0x9f44fe883c949b 0xb0c3fa85b4949f 0x15240df84c114a3))) (q (q (w 0x1c06c4a538a9e 0x295e0ad886a94ab 0x74a507c50d141d 0x153c2f084db0326) (w 0xc2252cc5250a92 0x1a5c20b43998732 0x1a5e14680b50b9e 0x12400282e706c1)) (q (w 0x286c52ec32d14b7 0x1bec2ac841694bf 0x27c47e46fb8b9e 0x298628584fe91fb) (w 0xf62531ca1309fd 0xb541844a65811e 0xb2436042d585b2 0x299e30786c28d83))))) (q (q (q (q (w 0x1b4a534c51b145d 0x1b4e0c585150592 0x1afe31386bf09a1 0x1a3a535ca49092d) (w 0x12541eb84f112ca 0x1a3e1c9830d05ae 0x108c4fe80230015 0x29b61b2848e8847)) (q (w 0x73631386450399 0x21aa322c4410d2d 0x14e234bc5130a22 0x8540864a6f8a1a) (w 0x29ce2c589b494e3 0x298a53ac58b0bb5 0x2d437d4a63863e 0x8742f046fb8882))) (q (q (w 0x29de19f84fe843b 0x1c1a4eec30d13b9 0xd0c1c1470786de 0x119423382d08707) (w 0x29e60c985e088cf 0x272253dc6110da9 0x29f635d89c9877a 0x145253fc3651345)) (q (w 0xbdc2a445158da2 0xbfc2a54a8185f6 0x1a143594a838a9e 0x2a1e24e84fe950b) (w 0x2a2619a8331069d 0xd3c01d800f0c1d 0x1bc1cd460f86a6 0x112a545c3d707b6)))) (q (q (q (w 0x13fa225c6710d42 0xd3a350c51d063a 0x19ca18bc353062e 0x130c29c853f0676) (w 0xcec19884f08ce7 0x2a3e30886c2951b 0x10aa548c6a70905 0x19c07d4a93864a)) (q (w 0x9fc14e817a952b 0x2a661b28548952f 0x9fc495c92b04f9 0xbf418188449537) (w 0x2a7e126822c953b 0xe92550c6630585 0x123a551c42b0106 0x94c3514aa59376))) (q (q (w 0x27ec4294aa78396 0xb5c1eb49fb8512 0x25f6042897c9553 0x72c15e4aab874a) (w 0x15f42bd869704a6 0x14e2556c5d10b9e 0x14b21b4c3690a22 0x217229cc2cb09b2)) (q (w 0xcac2154aaf953a 0xe9400480831563 0x1d40444ab393c6 0x43255ac0af0162) (w 0x254415f4ab7853a 0xa6455b4ab9900a 0x18a431b81649577 0x182a0c0c18102cb)))))))) (q (q (q (q (q (q (q (w 0x20aa18bc3170cf6 0x14942ed46198c32 0x2af628e84fe8c6f 0x102e205840305a1) (w 0x1f8e1de83430fc5 0x109255fc51d0a91 0xa2415f4aa39546 0x2b0e14488529583)) (q (w 0x178218ec31d1401 0x2a500c523053a 0x1b8c2ae4ac581aa 0x23cc0054ac78e1a) (w 0x2b2e15185e09593 0x141a566c18d03a5 0x26ec4224507860e 0xe3e1c78398959f))) (q (q (w 0x4321ccc1f50015 0xe4c5544ad183de 0x2afe4dd8abe9553 0x14e2388c7111551) (w 0xd042124ad385fa 0xd0c1684ad58692 0x2b660fb827a95af 0x1772537c36f14dd)) (q (w 0x14945104adb8a4e 0x28861ce888905a2 0x2a8a37dc28d0df5 0x286a56ec815076e) (w 0x205256fc35b05f2 0xc645514ae1876e 0x182c33d831495c7 0x158c1018582862b)))) (q (q (q (w 0x162c168467b8aba 0x2b9e049890e95cb 0x2ba61e083bb1029 0xb42532c3eb14c9) (w 0x29d41684a7394e6 0xfc18a4a759112 0x2bae2b885c2862b 0xf641eb801705b9)) (q (w 0xb4429086ba85bb 0x2bb6023835e8a43 0x146c54e89c90819 0x2b861de8ae095df) (w 0x108a55ec31b1579 0xc7c40a842b0106 0x1a2634483d68847 0x11a237ac6f50905))) (q (q (w 0x72c3084815859a 0x4542574af18392 0xb245134af38996 0x2bd619f899e944f) (w 0x2bde1d080d5085d 0x24b257cc3410a91 0xb2c511492d86ee 0x2a744e482d09447)) (q (w 0xb3c2064afb8a36 0x142c2a6440d8596 0x1be61a086f88a9b 0x268a57ecaf90a59) (w 0x7e413f46f98df2 0x7ae32381ea95ff 0x10a2323c2c90dd5 0x58c27b4b01873e))))) (q (q (q (q (w 0xb3c29286ba82c7 0x176c1a289b09607 0xb3c29549b18bbe 0x16d429b82c2960b) (w 0x215c3f98663090e 0x14de415870d1006 0x142583c2e106c1 0x14607580ed0332)) (q (w 0xf5a076c39307b1 0x22cc1ee41998726 0x197413648b3882a 0x148643a85209613) (w 0xb2c17c8a9d1485 0x123c20288749617 0x186c1364b0d8922 0xb441a48548961f))) (q (q (w 0x2c4e1ba89a69623 0x263258ac60d0dd5 0x16fc2a4498d88a2 0x3e258bc5250bb6) (w 0x2d420b4b198136 0x2c7644885b09637 0x2c7e304863502cd 0x81a590c16f04f9)) (q (w 0x4f40c383390766 0x6a2071c0e501c6 0x111c44f40e582aa 0x9543c04187852a) (w 0xce60b8827e840f 0x1cca1d9c17504fd 0x248a44fc09707d6 0xa4415f49238536)))) (q (q (q (w 0x7143044b2384a2 0x11741684b258382 0x93c15f4b2788c2 0x714082424f8506) (w 0x34c2174b298382 0x9f4107827e9657 0x218621c8860965b 0x6e2597c5470375)) (q (w 0x25c07d4b31839e 0x12dc5974b33819a 0x2cbe1db83a2896f 0x22d259ac20f0bbd) (w 0x6f245ac1990726 0xc7c56e4b378052 0x10ac041842495bb 0x2cee06180f69673))) (q (q (w 0x169259ec06506c1 0x2cf259fc49f0ade 0x19fc55448e391c6 0x2904554467f85ae) (w 0xd041944a418726 0x9ea5a0c5090a02 0xcfc4d44b4383f2 0x29424d4c35f06c2)) (q (w 0x4d2528c1c70986 0x65c2f04b45897a 0x52409a4b478326 0x2a1c24e8a129693) (w 0x9f40408278893b 0x2a1e0c9854e9427 0x2d2e2b383bb0b29 0x10a2019c1510065)))))) (q (q (q (q (q (w 0xdec1ad4b4d9112 0x41c0e788d2969f 0x2d4e08781bc96a3 0x258a4f7c9ef0f7d) (w 0x258e2f585e7048e 0x64c5aac20f054d 0x258e143896296af 0x2b5a440c2471101)) (q (w 0x2b5e217842b0772 0x243a441c883057d 0x5bc54d4b598306 0x17ac2f3888096b7) (w 0x179c49288829103 0x292424d48838bd6 0x142450584fe9493 0x2d7631e84f49417))) (q (q (w 0xd8c1af82f715ad 0x46c089890e85ef 0x2b5e0f385608227 0x158231ac6350c11) (w 0x190c0d34b5f9232 0x2d8e0f3822a96c3 0x16c251fc1c7147d 0x231438e4b658ae6)) (q (w 0x31422c842a96cf 0x2a5e54b827a96d3 0x76c3fc80e504fd 0x179c51f88810cc6) (w 0x10aa072c1c70bd6 0x1fe651483a50772 0x220600280090145 0xe924a1c1e71285)))) (q (q (q (w 0x4643da4a3f8772 0x2db604c800a96d7 0x2d32170c2e112f1 0xd824bcc2d1073a) (w 0x14b61bd852d05f6 0x27ca5b7c37b05cd 0xa2c13449f386ca 0x26da157c2af03ba)) (q (w 0x2dc6246849108ba 0x17825b9c06111bd 0xb7c43a45298a52 0x1234589848e85bf) (w 0x79c4b14b7591ba 0x2dde19f832c92c7 0xb9a5bcc4950f55 0xbe41734b7b85f6))) (q (q (w 0x2dfe24a855e96fb 0x14225c0c4df0a91 0xd4a5c1c5010682 0x18fc0d64b8585ae) (w 0x2dae5b587788c7f 0x3d25c3c2950ea5 0x26143164b898186 0x18e25c5c289130b)) (q (w 0x34c13f46398c1a 0x2e3e02f80f8971b 0x33444d4b918132 0x6e44e781b69727) (w 0x2e5602c8956939f 0x9f25cbc1690219 0x33c13e4b999146 0x9f450989ce9737))))) (q (q (q (q (w 0x16525cfc169173b 0x3ea5d0c5dd0782 0x255a5d1c0970196 0x73c0db81bb02d6) (w 0x1bd637a85b2974b 0x3e449c80650265 0x2ea6042842e974f 0x9e25d5c95d1681)) (q (w 0x2e845004bad842a 0x23825d0c29d0a46 0xee41d14baf853a 0x261e4c385949763) (w 0x7d45d9c2a90e39 0x1c745cb827e976b 0x23cc0c7827e972f 0x2ed45cb8763021a))) (q (q (w 0x2e5e12c82570552 0x1a225dac2ad0e31 0x149c5a8468985ae 0x5a44b5827c96a3) (w 0x3ea5dbc10d12d7 0x2e5e5da8b97172a 0x2e5c5dcc2ab0e35 0x25c3b080f6972f)) (q (w 0xab45cb809b0132 0x8345d647618556 0x164e4c38592841b 0x261e21b84390ebd) (w 0x2e5e5dc812b0379 0x1e225d6c0cb0e39 0xaa45d64bbb914e 0x2ef45238bb2977b)))) (q (q (q (w 0x2e5e3b08b97148f 0x2c1548bad0ec1 0x2ed45cb805f00b2 0x2e5e0b487188ec3) (w 0x9643b0810d055a 0xaa438e8bb904ae 0x21862f488608ec3 0x2eb63ae83fb0e61)) (q (w 0x152a5dec9bb0aa1 0xc341a74bbf8a36 0x2f0e025817c9783 0x9f25e2c05f01f5) (w 0xc343934bc781a6 0x1d4422387b29793 0x1f9c3e44987930e 0x1cbc2b9872a9797))) (q (q (w 0x17ac2f486f4979b 0x3dc023827c979f 0x26f42354bd1819e 0x200413d4bd3891a) (w 0x16142ee480181ee 0x2f5624a877a8b0b 0x14aa400cbd11001 0xa6413c4bd78692)) (q (w 0x2f6e06780f697b3 0x2db25eec1450375 0x5c45a04bdf97b6 0x2f8e01280f897c3) (w 0x2cfa5f2c1710a11 0x32c07b4be78b3e 0x2449988ee97d3 0x23664c388d89267))))))) (q (q (q (q (q (q (w 0x2f5e2ee8bd70bbd 0x107e2b7841f1761 0x6ea5d8c12f0375 0x4325f5c01f004a) (w 0x22242344bed839e 0xf04233834310ea 0x66c0cb8b9e97df 0x2fce0a5854a97e3)) (q (w 0x5f25fac36f0909 0x14ea5fbc1bb008e 0x2fee0e38bf98986 0x14e616689bb0a71) (w 0x87628d821d12a5 0x17825fec4df0aa5 0x152a5f7c5dd17de 0x1a0c1a844d789ae))) (q (q (w 0x2ffe23a830d1056 0x30062c682990bb9 0x1772601c9bb0915 0x15042ed4c058a36) (w 0x30261868418980f 0x13ca274c30309d1 0x19040d54c0b82be 0x303637685808c83)) (q (w 0xd7a26ec4dd05a1 0x2ce40054c0f863e 0x119c15185e49823 0x125440885ec9827) (w 0x22ce1c988b29023 0x1cd23b4c8d70ed1 0x1cca46bc79307e2 0xaa60ac78107e2)))) (q (q (q (w 0xae02f80a10256 0x305e1f483f10e75 0x305c3a283eb0f79 0x28b61668a2c9833) (w 0x1cfa60dc3eb0e6d 0xc260ec7b707d6 0xc042484c1f8602 0xe5442e4c2185a2)) (q (w 0x5240dd4c238596 0xb2c2964c25829e 0xb2c19687e48a5b 0x30a627088e6984f) (w 0x7d407d81b304fd 0x1644674c2b813e 0x30b645380fa919f 0x2ba617c4531091))) (q (q (w 0x740184c318116 0xb4200ec0b10156 0x65c33045918b22 0x2d160148b448cc3) (w 0x2b0a22ac58708a9 0x17c44ce4ac38bea 0x227e04f889e933b 0x197a619c37b1701)) (q (w 0x17c44ca465f8bde 0x3b623980ec932b 0x2aa2377c4750ddd 0xbf45854aa988ea) (w 0x2c8e2f78b229617 0x2fd2127c2a9049d 0x42c5d04bf58bfa 0x2fee2fb8bfa9743))))) (q (q (q (q (w 0x1c42537c5fd14dd 0xef44d4471188ea 0x258e07e89629353 0x24ca0c3c101030d) (w 0x41c6144933819a 0x204e2fb88129853 0x285a4ebc5ef13ad 0x17f43834a178596)) (q (w 0x217e2fa885e8e0f 0x18ea520c4751481 0xaa44fd463b855a 0x2e2e1548b8a93f7) (w 0x294a528c2ad14a1 0x17ec4fb4a538bf6 0x28162fe8a0493ef 0x29921b4c5f106d1))) (q (q (w 0x11cc0cc4a6588de 0x2fd62388bf48333 0x2d6a61ac7e31351 0x11c43834b5b8012) (w 0x277623a89dc8e0f 0x19fa45ac4731169 0x194471467f88ee 0x27ee2fa89fa91c7)) (q (w 0x22ca5c5c5f51715 0x11dc34748b388e6 0x29462ff8a508d1f 0x1fb2339c5f70ce5) (w 0x10841964c37850e 0xa5442f4c39809a 0x21861c9886090bf 0x21aa61dc4310851)))) (q (q (q (w 0x12542574c3d8316 0x29560028a54987f 0x5f2620c31f05ed 0x310e27d804f0322) (w 0x19fa622c2d70961 0x2dbc4dc4c47861a 0xb5c3e44b6f9342 0x168c0994c498f4a)) (q (w 0x48c4694c4b8212 0x2fc1e74c4d825a 0x314661382e6989f 0x13c3024c5391c6) (w 0x315e0dc871898ab 0x31663e484c30fb9 0x124262dcb9501f1 0x267e4df848f133e))) (q (q (w 0x279a62ec4390e41 0x108a4f3c2cd059e 0x26c07a4c5f86ca 0x13fc027817698c3) (w 0x2a3c26941778a02 0x318e03082e089a7 0x1f92632c0631239 0xe1e1c387e5863e)) (q (w 0x14be2808b830a5d 0x319e3e284c30fb1 0x31a600283230c09 0x1e9a635c09f01f5) (w 0xc3427b4c6d81da 0x31c603d827a98df 0x2b6a639c5270bc1 0x1f4a63ac5270b26)))))) (q (q (q (q (q (w 0xd8a63bc7d70ae6 0x16c240ec063103a 0x2ea413d4c798986 0xc3114ba981aa) (w 0x28a61928a288c47 0x9fc13e829b15a1 0xa5c0f7827698f7 0x7de0fb827884ef)) (q (w 0x177214bcaf10ce9 0xfc40764c7d8b26 0x31f4582859498ff 0x31c13b4b0597ae) (w 0x9de1c48c3a818f 0x1bfe2f786ff0cbd 0x1a9e24186a70cbd 0x8b2640c0d5139d))) (q (q (w 0xa6413d4c8383ce 0x20ac3418354990b 0x27864f085de990f 0x32263cd81190ee9) (w 0x1c6c645c1190e49 0x57c5ae8836991b 0x13c431e81aa96bb 0x1e2c24a82b10232)) (q (w 0x2d7231ec7910ee6 0x1e1a31ec63d0552 0x1e343c8878b188e 0x311e0af872696bb) (w 0x135232dc2a90cb5 0xc343d346c18d82 0x5540db4c8f8f32 0x4640eb4c91821e)))) (q (q (q (w 0x1dcc0af877c83af 0x17e41fd89d89927 0x325646e87890e6a 0x203207fc0ff0e29) (w 0xaa45b14c978bf2 0x840be81b896c7 0xc1c27a4c99800a 0x2d843164c9b8a16)) (q (w 0x1e0408c87c696c3 0xaa42f885ec993b 0x69c01c8b58993f 0xaa44044b598356) (w 0x32860e382c09013 0x2b5a0f2c1e50461 0xc343e04ad78726 0x328e1a9835105ae))) (q (q (w 0x20dc3be81190f81 0x17ec3ea4ca58356 0x9245264ca78bfe 0x2c265848418949b) (w 0x1732654c1250375 0x110c1644cab8312 0x29161488a44995b 0x3d2657c86701ed)) (q (w 0x2bc437648019002 0x32ce01c81669963 0x32d622284430ce9 0x32c61048cb10afd) (w 0x6aa65bc3250a11 0x281a659c1a71966 0x11146564a0787ee 0x32e60a084d2995b))))) (q (q (q (q (w 0x69c0d480110241 0x32ee00a811e8243 0x90e12582430c21 0x32f629d85ab0b99) (w 0x226a65fc0c31001 0x18cc0904cc1817e 0xcec28b41218c12 0x330e0b981b88a2f)) (q (w 0xd7a662c96509e5 0x13f42174cc78642 0x28621d0c3a10ade 0x18a428a4cc9863e) (w 0x18a6587862c8a2b 0xbee4d182fb0a91 0x3c604b80bf01e1 0x13b62e884ed0831))) (q (q (w 0x262a587c375142d 0x32b40824ccb872a 0xb3c2278ae2999b 0x333e26d8bbe95c7) (w 0x200a668ca831111 0x10e458d4cd38552 0x160e1d7858299ab 0x2ef266bc6330c11)) (q (w 0xffc2464cd989be 0x2e446574cdb954a 0x25ca078c06501e2 0x17dc63c49738552) (w 0xaa421c861898f3 0x12cc17784d4995f 0x71c3514cdd895e 0x23541a482d099bf)))) (q (q (q (w 0x4441154ce18a9e 0x4444874ce38496 0x339e22789a699cb 0x2612674c4370b9d) (w 0x21724c2c2a902be 0x269c2484ceb934e 0x117423089b719db 0x124423089a699df)) (q (w 0x162c4964461891e 0x157c2c1856299e3 0x18bc37684970b07 0x157a679c6090c22) (w 0x1acc08284970aea 0x33de0ab81a699eb 0x153a67cc5870bbd 0xef46704cfb8a36))) (q (q (w 0x15bc041841e99c3 0x107e43a848c8107 0x14244a0804b05ed 0x33fe6568b2899fb) (w 0x34060c681970a09 0x43410c82150bb9 0x341624a85629a07 0x341e2a78a8317dd)) (q (w 0x16c42da83b10b01 0x29ee53d85188763 0xccc28c4d0984a6 0x343637685829a17) (w 0xaa441b805301f1 0x25d427b4d0f8c86 0x3372688c4951412 0x27ea689c6110d86))))))))) (q (q (q (q (q (q (q (q (w 0x138c1684d15838e 0x123c67384909a2f 0x1d6c2b9875e99cf 0x346e124874a9a33) (w 0xa9a68ec393123d 0x347e13d827f031e 0x1c62690c0630375 0x6ec38c4d2382e2)) (q (w 0x14c08781a31a4b 0x18c5d841a3837e 0x349e21b87209763 0x1d3a694c1b70e31) (w 0xb5c49b4d2b852a 0x66c0c984d69a5b 0x34be14a871689af 0x1cb2698c0630379))) (q (q (w 0x1cba699c48307d2 0x34cc69ac717088e 0x1c7c1b787289a6f 0x7ce0f9872a9a73) (w 0x1c5269dc8a30e31 0x1cca69ec71b048e 0x1c52103c925040e 0xfac38a4d3f811e)) (q (w 0x350e0e387ec9a83 0x1c8a40fc81f0a7d 0x4644434d458c02 0x351e124872c910f) (w 0x352608c82d71021 0x1c5a639c29d18e5 0x1c844058d330872 0x1cb4124871a9017)))) (q (q (q (w 0x15426a5c2bf1a67 0x71c50e44e389c6 0x35361928504943b 0x1d943b78aa90ed5) (w 0x349c39747658ece 0x1d6414a87d68ecf 0x105403986028ed7 0x15c02a834d0832)) (q (w 0x4643208b8480e7 0x1906144872e869b 0x1c5a3b7c7670905 0xbac5454d27850e) (w 0x173c19b86d29a9f 0xcbc20c45cb8b96 0x10d450486190d32 0xafc413876a8da7))) (q (q (w 0x249e49387ce8ed7 0x289a18ac32f0629 0x71c5264a2785e6 0x17fc6a14d518bf6) (w 0x354e0f388089a87 0x2ee30386210175 0x3112303c1010e2d 0xfa42da46218232)) (q (w 0x2a2622c6010492 0x12ca6aac3bd0786 0x14343cf4d5785ae 0x346c3ae4d598f3a) (w 0x1dd412487a29a37 0x357622c85e09ab7 0x158a6afc15f18dd 0x30da6b0c1e70726))))) (q (q (q (q (w 0x1caa6b1c6010202 0x10dc3d54d658b32 0x2e43064d678fa2 0xe2421640b7816e) (w 0x15c414085dc885b 0x35ae1c6866e9ad3 0x24126b6c5251479 0x46461f4d6f829e)) (q (w 0x35ce049860c9ae3 0x35d63c9815f0f9d 0x1f2a623cc470e39 0x1f0a6bbc78f02be) (w 0xfec3c94d7985ae 0x35f63fb84829af7 0x1c5a62ecc5d0e2d 0x10443b740ff81fe))) (q (q (w 0x1d1c1fd87dc8edf 0x35ee6bd87349aff 0x1cf26c0c3eb0e8d 0x35643d24d8387d6) (w 0x1e946ac85d09b0b 0x361e18f8a0a9ab3 0x20320bbc51b02ed 0x1d9c6be4d8986de)) (q (w 0x1f5c4eb87d29b17 0x34642cb87549b1b 0x1e540af87d09a33 0x36366c687d49b1f) (w 0x1c943948bcd0b2d 0x364640186f10e5a 0x23fa284c1750a11 0x364e26188ff9006)))) (q (q (q (w 0x31f240fc4c3103d 0x111c5d64d958b3a 0x3043554bad9afe 0x1fde3fb8d909b2f) (w 0x2a6ccc5731025 0x16c07d4d9b989e 0x30e619f8c389b3b 0x9aa6cfc01b183d)) (q (w 0xaa4136426b8552 0x9a6154826884db 0x2e1241bc2a9106d 0x11d45e04b8588ee) (w 0x11b62368cd49783 0x209a638c07d18e1 0x11c450348278bfe 0x281e2fb8bf888e3))) (q (q (w 0x31d24d9c45b1365 0xedc4f34bf98216 0x30ae0658c2a93cf 0x3362584c2a91611) (w 0xac44434c75859a 0x33561588d50910f 0x3292137c2a904dd 0xac40eb4ca58552)) (q (w 0x11ce2398ca283af 0x18a2526c2ab1499 0x11dc6a446298552 0x1bee15486fa88ef) (w 0x321a61bc2a9186d 0x11bc69b4c8788ea 0x1ce23a807288df 0x320a556c5ff1559)))))) (q (q (q (q (q (w 0xab44134c838552 0x11c62fc8470904f 0x33a2651c2b119c5 0x11d46044cd98be6) (w 0x26ce2c389b288eb 0x293250ec5ff1439 0x17c45074a4d8bf6 0x11de1588476941f)) (q (w 0x1fe21a6c2b10699 0xb3c5584c098092 0x2ac647783a50772 0xf3c00f8c090015) (w 0x338e06980f701ea 0x1eda674c10f0479 0x246044d378a1a 0x35262ad84f69813))) (q (q (w 0x267a6a8c4510915 0x24e26d0c9bf070a 0x11043a64da38142 0x312c11e4da58f0e) (w 0xedc213420f841e 0x23fc4eb8c58884f 0x369e22087169897 0x1eec3df88d90dfd)) (q (w 0x20645514da98f7a 0x10045524dab891e 0x1ea26d7c48d1b5b 0x36c61ed80ed05ae) (w 0x14ba6d9c3651709 0xfc439f4db58336 0x1d5405a87a89b6f 0x36ee228848e9b73)))) (q (q (q (w 0x7aa6dec3e90f11 0x312c63340038006 0xfc439e41eb91fe 0x319e02e8c689897) (w 0x2c62488c1f0161 0x1c8a0f5c1eb1b19 0xfa43df4c1f87d2 0x1316262886a9b7f)) (q (w 0x3d26e0c1b106bd 0x1c9a6e1cc4f10ce 0x2fdc0db4dc5892a 0x1f541f487b897ef) (w 0x37266de87929b8f 0x6f26e5c4390f61 0x36643c84dcd809e 0x36663ca878f0f16))) (q (q (w 0x1bc43a184c316c9 0xfec3f58d7f0fde 0x1fda1fdc1eb1006 0x32c1e747eb976a) (w 0x1fde02c8bda8fdf 0x30ac11e4b658016 0x2d925edc1f5013e 0x1fae3f58b658fde)) (q (w 0x1cf43a185730b2d 0x165e37887410e8e 0x165a3f5c7eb1765 0x30641fd880304aa) (w 0xfee2d087eb08f2 0x165e5ed88ab0015 0xfec5da87610136 0x30ae04d8c5a8fd7))))) (q (q (q (q (w 0x1fb23f5c7eb1b21 0x32d46568a451652 0xfa43f54c5b93b2 0x26c6e147eb8b42) (w 0x36460e38d631a32 0x370e13680b318c1 0x111422187e702ae 0x31dc14485cf0b5e)) (q (w 0x9446c887d70f86 0x1c641fd8d9903d6 0x186c40186fd0de2 0xfa43f587630c5a) (w 0x15cc29a85cc9b23 0x1f243e2828913f6 0x2bc414287ec9b9f 0xed41648675020a))) (q (q (w 0xdc41b98dcf1026 0x276437e825304a2 0x373e40181eb192e 0x40468c8c4f1855) (w 0x36644018dcf0de2 0xfec3f58d911766 0x1f9c0c28dc29a33 0x111422185af0b9a)) (q (w 0x1bc437e861b04a2 0x200c31681eb0dfe 0xa243e98c770f86 0x2a4466c4c778fae) (w 0x346463b4a91886e 0xfec3f58bb31b32 0x207c39243fb87d2 0xfea23fc1c708fe)))) (q (q (q (w 0x1fbc00543fb8b42 0x2ecc5b28bb48fd7 0x207e12a87148fdf 0x294638c872514a2) (w 0x2d965fd850b0bc5 0x32fa3f8c7f114a1 0x40c3988a51853e 0x1fc61fd87f10202)) (q (w 0x1b642b8843116c9 0xa04401881313b2 0x229c63087f096cb 0x2d946a147f18e52) (w 0x94c1288c3c96cb 0x20ec4138bfb06e2 0x200c6a186630db2 0x2d941f983f7038e))) (q (q (w 0xfec3f787190e4a 0x40c630871487f7 0x1cc25b2c3fb1077 0x40407c80c10136) (w 0x1141fd8bfb8206 0x11fc38c4c3d96ca 0x6ac370826a88ff 0xadc321861b0e3a)) (q (w 0x71c6c9862d047e 0x2fc3aa46e180a6 0x2cc07c86e10016 0x11fc61e892f0202) (w 0x1fc45b283fb0e32 0x281a1fdc7290fde 0x2bc430887ed0316 0x94c12883b50cea))))))) (q (q (q (q (q (q (w 0x200c36c8d931026 0x1b860b98cb688ff 0x27641b8837308fd 0x1fbc39283e9192e) (w 0x5c40fa827e88ff 0x204e22c84288fe3 0xfec1e788990015 0x30ac06080fe879f)) (q (w 0xc14053492f8012 0x48c07f83058156 0x1ec03b8c4f047a 0x364c11f800b0102) (w 0x11fc1e7892f07d2 0x1d52040c7ef07f6 0x2040058101189e 0xfec23f83cf125e))) (q (q (w 0xa5a040c72d0e52 0x20241b983ab03fe 0x11b415f89d90da6 0x10e46b180b5195e) (w 0x1a7c4018663050e 0x22b20ffc2a91056 0x22343b24297813e 0xdce23c87690906)) (q (w 0xdcc15683e913b1 0x16c41743738d56 0x1a441b2874f0332 0xfa44158c970e22) (w 0x1d243aa875b055a 0x16841b987210872 0xf1407743739132 0x9ec10985950086)))) (q (q (q (w 0x10c414f85df04fa 0x200c35289d90ede 0x25b45f64043976a 0x5bc02c88cf018e) (w 0xdcc6308c190086 0x10e23c80810b42 0x1c82063c2d70f41 0x13c57640438086)) (q (w 0xdce481820e81df 0x3d21e7c3931a09 0x10e02183fb900e 0x316a236c7f10015) (w 0x2c8c2d782530992 0x1c343f9857313ae 0x1c2a23fc8030cc6 0x34441698c49060e))) (q (q (w 0x1f6c6b387c90332 0x1b4e41586911b1e 0x3b41ed80c70f89 0x2aa46308736818f) (w 0x1c2c630873c8e17 0x6641698b031486 0x1d0e63087428e17 0x200c33189f70e16)) (q (w 0x325c1b284310d22 0x1c343f986d31056 0x1c641f486b113b2 0x1b4e04080431766) (w 0xf6416d82eb0715 0x250407d42db87b6 0xb6c3e2438b8942 0x22c1c542db81da))))) (q (q (q (q (w 0x325c348843505b6 0xfa401a882b13b2 0xe2e0218bb30da6 0x10d416d808b1151) (w 0x20ac4ec8c970d22 0x10c5d983e9006a 0x1ac439742db8716 0xb6e2d082da8717)) (q (w 0xbea369ca3905a1 0x27b4422470b8a36 0x1fcc218836512a6 0x1d2638689d9192e) (w 0x182c30f89f70129 0x3b40cc801705d6 0x1d0a30fc365012b 0x1a4005474393ee))) (q (q (w 0x8843a1861f0eb7 0x1bc416d866306ca 0x120c21a84330102 0x1a4440186a5090e) (w 0xfa402187631056 0x63c5fc461f8b42 0x2f3a3a1c1771292 0x10dc54882b38566)) (q (w 0xaa43c887950ae6 0x1e140298b5c8ecb 0x2c14b809f01f6 0xd044d147698552) (w 0x1dbe521835b0596 0x1a41b282210129 0x10cc21a800b0e56 0x203433186f10d22)))) (q (q (q (w 0x204401882b13b2 0xb6c30f83e90ed2 0x14c33f40958086 0xa5c04f80fb0f0a) (w 0x1e4428d84ff060e 0xaa43b2878b0016 0xe2a14bc3e90942 0x187c04a829707d2)) (q (w 0x1d24040804305b6 0x10c1f48095052e 0x10e040861f05b6 0x25616783770da5) (w 0x6da021c5a10085 0x1c8214bc1d10246 0x1a146a740438086 0x2c8c0e28b2918b6))) (q (q (w 0x20344ec89fb0886 0x1a44401866307d2 0x12c216dc2a91056 0x198c55c438b85d6) (w 0x63c0bb44439006 0x243fc461f9292 0x19fe5e38ac9009e 0x1c223b2cb211591)) (q (w 0x338c021470984aa 0x1fbe62483d68ed3 0x16bc2e684c10a99 0x1fc62ec8cd08a9b) (w 0x11fc6c78d110fa1 0x2b0c5918cfe905f 0x1f6a446c78b0f92 0x2234417879105b6)))))) (q (q (q (q (q (w 0x20344ec83d705d6 0x200c41586910cc6 0x10a42158389060e 0x1c6420889d90862) (w 0xb6e02187690ec6 0x223416b847f0f41 0xc7c1eb8c4905d6 0x10c4214842b0712)) (q (w 0x276440686630d22 0x1d8c38c88031056 0xfa4021876905b6 0x15cc15986a685b7) (w 0x157438487348567 0x10c4214838918c2 0x1e342b984950566 0xaa43c587910f2a))) (q (q (w 0x184465587ec8567 0x16bc1798cb5148a 0x1bc437e825104a6 0x200c4ec880d13ae) (w 0x1a9e159847f8ae6 0x414087838b1959 0x13d40aa815b036e 0x94c2e385ab060e)) (q (w 0x2c8c15f854d0856 0x1ae44ba843106ca 0x6fc33186f10dfa 0x1c3450489d9101a) (w 0x1f3414489fb1006 0xacc35387910f8a 0x56c68482be8717 0x13dc278857504ca)))) (q (q (q (w 0xe241838ac70ac6 0x10c419a84290856 0x125433186e312ea 0x1c3450489d9101a) (w 0x1f6c3ca87d11006 0x14c4159838b0f92 0x2ecc23f872a8567 0xe2418f87ee8717)) (q (w 0x1a4421884290856 0x2ecc1c5882b13b2 0x10c3b482db0566 0xf62159c3e90102) (w 0x36c15242db8116 0xea4293820f0896 0x25dc1d285db0bbe 0x138a06dc4310b8a))) (q (q (w 0x8f4369813312aa 0xbac06d8085073e 0xcd41b2841107ae 0x84c59a40db8712) (w 0x8fc16d80da8267 0x10c421484430712 0x1a4402189d9101a 0x1d8c04082b31056)) (q (w 0xb1206dc3e90ed2 0x19ac12a89ad1ad2 0x83e35487f30d5e 0x84e45488ad0655) (w 0x6fc10787350136 0x1254278850b1506 0x1a9436283070f1a 0x242c0d880fa841f))))) (q (q (q (q (w 0x146c4a483251506 0x2d342188483041e 0xfa421489d5085e 0x2c0248dcc841f) (w 0x2c0c109807f0476 0x1a243c242c58856 0x10742418b6f0d4a 0xb6e1c4878b0862)) (q (w 0xb144a9821d1695 0x1e2c3c8820f05b6 0xacc1f484a10552 0x1da4021808101b6) (w 0xf640458212841f 0x10a42158b030712 0x1d244ec86910862 0xacc1f4820f1056))) (q (q (w 0x1684021808101b6 0x36e496835a8087 0x10c06788a50085 0x10c523880a841f) (w 0x1d32109c04310ce 0xaa43c8878710c2 0xfa405980bf1016 0x83e10780430426)) (q (w 0x334107887d0085 0x1812021c20f0086 0x10a107c04d008a 0x40c38a40438b42) (w 0x84e41d80428207 0x181a159c04517f5 0x84c159800b017e 0x84e39680438086)))) (q (q (q (w 0x35aa159c23f19d1 0x24e44e242c5872e 0x18c49042db8142 0x35c3fc438b8256) (w 0x11341d2439f8012 0x112e46e842f0856 0x274a23fc2890e39 0x29f4085819b12c2)) (q (w 0x2b7429544e388a2 0x2b8c2288a7d09c6 0x33458044e391ba 0x14ae068863089eb) (w 0x2c06883210895 0x27142d082db07a6 0xc0c57e42db9322 0xf4e56f831f0df2))) (q (q (w 0x9fa225c17103a5 0x27f4215454d8472 0x14ea2d5cc110642 0x26cc4db45c7838e) (w 0xf4a318c37d06ea 0xf4e17c89d115a6 0x2002344c119107d 0xa543ca86a781a6)) (q (w 0x1c52354c281118a 0x123c46e46af81fa 0x1c266a888dc8d8b 0x1d26167839d13c5) (w 0x1c5a3b1c3f10e6d 0x21d4247476981fa 0x1cbc42f87168f23 0x123a3e2c5eb179a)))))))) (q (q (q (q (q (q (q (w 0x1f6e46e89910dee 0x2bfa3f7c0d11525 0x138c38443a18742 0x213c22883d289c7) (w 0x1f6c16688dd154a 0x2cfa1e9c9c51322 0x1fcc51d85b30ae2 0x1da4161866701ea)) (q (w 0x107421080610fbe 0x206c4e88b3d0642 0x179c1ef82f915be 0x1f6c16682db0bd6) (w 0x114c2cf83d3138a 0x1c54248899111ba 0x1b1416d820711ba 0x10763ed88dd109a))) (q (q (w 0x26540328c0f0f9d 0x199464e888f0ee2 0x3f435489e51106 0x17ac21884530eba) (w 0x167c4c889c511ba 0x23c10383d30faa 0x1f7416d87810e8a 0x263c005441d883a)) (q (w 0x1144426841c8ccb 0x26443ed88dd0d8a 0x10743b487c4883b 0x264446e84530862) (w 0x19407287708d53 0x1e4c06980f700a6 0x1d74047896301fa 0x1aa43c087d90faa)))) (q (q (q (w 0xf4c4e282db040e 0x264446e8453083a 0x39646e848f0e2a 0xf4c4e284e31321) (w 0x213407243d3883a 0x39646e87db07a6 0x15240a7818d0895 0x3921e9c54f0a02)) (q (w 0x3964c888dd19ce 0x3da20ec8dd0c62 0x5bc418444b90f2 0x1aa62cc88e089c7) (w 0x1bcc447847f0b99 0x14342f385730b66 0x11fe16d82070e5a 0x2644226886d1389))) (q (q (w 0x1136072834311ba 0x1c6469880251271 0x2a7a2f3c15502be 0x2cfc3a0808b03b6) (w 0x167c4c78939077e 0x9b432c864d1316 0x1e3c3ac828d0bce 0x10a405980d3018a)) (q (w 0xb6c3bf85eb073a 0x13d4295800b0f96 0xb443ea834b1172 0x2644226837506f2) (w 0x39446e89c506fa 0x93466587408bd7 0x23741be877f06ea 0x1e3a32cc2db01ca))))) (q (q (q (q (w 0x1f4c32c89431202 0x13d400580610bd6 0x11344c888b90a56 0xb6c3bf87d50696) (w 0xdd41bc837d05a2 0x17ae46e80e5138a 0x2d340f380d30f1d 0x1f4c2b883bb0792)) (q (w 0x17ac20e89b50cb2 0xb6c3ea877f05a2 0xdf41ba844d1322 0x39446e89c506f2) (w 0x11fc4a1878c8777 0xf2612483bb0e56 0x1c7400585e70ca9 0x2cc06287150ed2))) (q (q (w 0x14ac27a839d0852 0x23741bc837505a2 0x2714124872701ca 0xb6c38d844d1322) (w 0xd5c419800a883b 0x26dc27a839d084a 0x107446e852b01ca 0x1cb44e2844d1322)) (q (w 0x235c4a1872a883b 0xf2616d83c9040e 0x1cac60a847f0ef9 0x10741dd82db0792) (w 0x26dc27a866485b7 0x264446e852b01ca 0x1cb416d89c5089a 0xd5c07b42db8e5e)))) (q (q (q (w 0x264416d80d30856 0xb6e07289c5089a 0x26d44db83bf0919 0x27141ba837d05b6) (w 0xb6e07288dd089a 0x2dd21abc6f70e91 0x237416d899110e2 0x3da16dc9c501ca)) (q (w 0xe7451b43bb9282 0x264418f849d144a 0xde41be837505b6 0xe7607288dd138a) (w 0x24f21e4c06101f5 0x2ce4005806105c6 0x298c25086f70a56 0xb6c1ce8991063e))) (q (q (w 0x27141bc837d06ea 0x2221cec0e511ba 0x107605480af042e 0x11444db8ae10919) (w 0xb6c1ce89c51322 0x1c52072c8dd01ca 0x3f43a642db8ed2 0x394401439d8e6a)) (q (w 0x17dc2f787d6884b 0x1e9423a87b2889b 0xcfc193447f8fa2 0x12761548ac0864f) (w 0x11d2295c0e513f5 0x3f43a845e78166 0x73c38c45eb8e72 0x40e08187228bdf)))))) (q (q (q (q (q (w 0x18fe07281190c7d 0x268a32ac3430e25 0x19521a4c3430692 0x334a32ac33f1a02) (w 0x34dc3dc465981ca 0x1bce5c8800a8d8b 0x1c263cb836f0f59 0x1ec2389c5fb0f45)) (q (w 0x146c54147498bf6 0x1f1616588148ee3 0xb0a3ecc1c70579 0x3943f647db840e) (w 0x1fe669587a48fdb 0x1cba401c2ad1941 0x20f4484480b8bea 0x20be0e88ca8902b))) (q (q (w 0x2e72362c6c50f7d 0x20ce15f81bf0502 0x20ee3e181190efd 0x1cb2386c0e50e19) (w 0x20cc161485f8bf6 0x218607289da9067 0x219e28d8bef1345 0x7de56c804b03ed)) (q (w 0xf5a37ac0e50de9 0x39424343d781ca 0x120e0728482890f 0x105a20cc0e50831) (w 0x39420a441781ca 0x12160728484882b 0xf6a240c0e50901 0x3941ee43db81ca)))) (q (q (q (w 0xf6607283d887bb 0xd4220dc0e50835 0x3941a9435181ca 0xd3e072834e86a7) (w 0x27621aac0e506a9 0x3944eb487981ca 0x19b6072866c90fb 0x1912441c0e51429)) (q (w 0x394402464581ca 0x18b6072862c900b 0x20aa446c0e51411 0x3942f6482b81ca) (w 0x183e072860e8bdb 0x2a2a137c0e504dd 0x39437d48b981ca 0x23160728a888df7))) (q (q (w 0x1b2a18bc0e5062d 0x39416e46cb81ca 0x2036072880c85bb 0x61a467c0e51715) (w 0x39458d418781ca 0x2046072881091bb 0x30da480c0e5158d 0x39430c492f81ca)) (q (w 0x1bfe07286fe8c33 0x2c22404c0e51011 0x394526493981ca 0x250e0728c969283) (w 0x13b24aac0e5193d 0x3944c244ed81ca 0x26160728a0e92c7 0x34424c8c0e51a29))))) (q (q (q (q (w 0x3945b049ad81ca 0x221e07288869367 0x18a21a6c0e50699 0x3946be462981ca) (w 0x274e0728d62938b 0x350a4eac0e519a9 0x3946a949d781ca 0x7ae07281ea93b3)) (q (w 0x36324edc0e51b25 0x3946d449ed81ca 0x27ee0728db093ef 0x23fa504c0e51b15) (w 0x39450648ff81ca 0x10e0728042941b 0x202063c0e5018d 0x3946c4408181ca))) (q (q (w 0x14de0728536941f 0x110a0ffc0e503fd 0x394109444381ca 0x269c2de8af881cb) (w 0x28f450d421386fa 0x28de34883da942b 0x24e251cc1a31709 0x151c2484939816a)) (q (w 0x2a260108134949b 0x1976136865d11b9 0x1ea246ec4fb1435 0x62c2694a8b970a) (w 0x19d2269c53f0a7a 0x35b21fac3f507f2 0x338424843f986fe 0x121419d853c9523)))) (q (q (q (w 0xdc61b886a50db2 0x2a4e1b384350909 0x69a064c0c918f5 0x149c54341398272) (w 0x48609c8120950f 0xaf209cc9f901e9 0x183408282410506 0x44408b815702ba)) (q (w 0x19ac32181ab0352 0x23540544a9f8556 0x20ac42b84809573 0xf6a560c5f907d2) (w 0x1645984ac785a6 0x123407380a895a7 0xece06783b281cf 0x109433586fd1559))) (q (q (w 0x17d415482890c5a 0x223e447888c95b3 0x9ba4ebc2ad13ad 0xa544014add82be) (w 0xbf417c89d095c7 0x4345688bd895db 0x22ac11c83b295f3 0x23ba580c95d17c2)) (q (w 0x9fa584c0d500fe 0x2d5c0da42338466 0x25ac4b6810c9637 0x4ac616496b82de) (w 0x2cc61c988609643 0xdfc55f84db0da5 0x2b3a369c2cb059e 0xe4c20d4abf9a2e))))))) (q (q (q (q (q (q (w 0x259c543810c966b 0x2d2e0e88718967f 0xca2555caab1251 0xa1c3a94b57867e) (w 0x18042ff87b896bb 0x300455b85dc96c3 0x17ec3c94ab79016 0xcb46e0817a96cb)) (q (w 0x21b45bac18d01de 0x21b6405845b08be 0x162c2e1814b1a05 0x6342a38545125a) (w 0x149419f8a149717 0x2d845c58b750596 0x18da436c80b10da 0x2d8429285490b6e))) (q (q (w 0x2856405848b16ea 0x170a5cecb8b1015 0x6c4612814b15ca 0x7540ec837906ea) (w 0x21b450a8b9d16c2 0x75642f880b031a 0xdd4168845b14e5 0xdd64058b6106f2)) (q (w 0xe4c14380b50cb9 0x218c30087bb0ea6 0x149c0c78ab70b0a 0x202c2c58155020e) (w 0x17462a43798862 0x19760bc817d000a 0x21b62a584e1156d 0x315250ac0650375)))) (q (q (q (w 0x29ce0bd8a4b000a 0x207430281b31429 0x197453988d1065a 0xddc1bd846706f2) (w 0xdf4496859b10ca 0x217c1ba880b03aa 0x285630087b486f3 0x2ade293818f0bc9)) (q (w 0x2344196881d16dd 0xde455b865d14e6 0xddc496858b0b36 0x75442f880b06ea) (w 0x137c1968a1a86eb 0x153c2a880ef0a4a 0x17fc3e9437993e2 0x210c4d08a72903b))) (q (q (w 0xe4c3d648439016 0x5453348d18bfe 0x1a44259813b07ba 0x1b943738313101e) (w 0x1f0c24a855d0d96 0x23442ff87ad0f96 0x166440e88430ae2 0x286c00582e900d2)) (q (w 0x290c19682d30046 0x10c40aa85a701de 0xde45b0848b08be 0x202c42f81d506ea) (w 0x3bc16f8a4281df 0xde45b0848b08be 0x217c40581d506ea 0x202c4378b6081df))))) (q (q (q (q (w 0xb4451e8a228277 0x21b20eacc33125a 0x24e443183d3173a 0x21944ac84ff060e) (w 0x119c43a82810ea6 0x162c4a985dd0862 0x1804619815503aa 0x202c09d851b10be)) (q (w 0x18043db40ef81de 0xc4e10688e085bf 0x2fba1bac37d1a89 0x15421bcc5c30a82) (w 0x297a1e9c4e10296 0x27c42a8852509be 0x29c22a0ccfb0a9e 0x1772365c80b150e))) (q (q (w 0x17062a085430b82 0x16745a280650379 0x149c29281d31486 0x1b2c2e088450a92) (w 0xf4c405854101de 0x1eea2e0c85f06ea 0x13cc24a86cb8c02 0x218c16f815f142a)) (q (w 0x46430087788dcb 0x1b943668643034e 0x28540e8871902be 0x122c431810d05be) (w 0x16342e985d511c2 0x150c2e1859d0b36 0x17a428585270a36 0x7464058599037e)))) (q (q (q (w 0xcfc4058b3f0bc1 0x138452d8949065a 0x28f42a48a1b0942 0x17042cc81d11866) (w 0x217c40583750a82 0x22543ef40ef81de 0x79c3c741d1837e 0x17061838b3486eb)) (q (w 0x3bc366c5ff0e51 0x4ec4c68d4481df 0x170a077c80b01de 0x3da09dc4e107a6) (w 0x96c2e143d380c2 0x329c2028b6084b7 0x114417e848e880b 0x1f3a372c0ef1016))) (q (q (w 0x16e42ef46e78bf6 0x1b9445d880b0f77 0x18f438c481d81de 0x6fc2cd80651002) (w 0xb7c18380530a16 0xbe4166881b13a2 0x22ec40e859d0842 0x235417e85490dca)) (q (w 0x16640778303080a 0x18f240ec6e51176 0x166c03287191556 0x20742ec859d0b32) (w 0xc1c37288bb05be 0x152428588d5037e 0x101440d80530606 0xbf44e8880b059a)))))) (q (q (q (q (q (w 0x36c58580ef05f2 0x202c16682f9080a 0x13d447b440581de 0x202c444832106c2) (w 0x18f618c840505a2 0x196c372c9cf0e31 0x13d449488630cba 0xc7c16f80b3060e)) (q (w 0x149c285863d0a8a 0x2d342ef82811392 0x22241db859b07fe 0xc6416883bf1016) (w 0x123a31ec0ef080a 0x222431e88bb06fa 0x248231ec80b080a 0x196c00587190052))) (q (q (w 0x1b9c27a892916ca 0xa044e4850b076e 0x2cc40583bf0bbe 0x20760de87189037) (w 0x24a4431817d0cb6 0x166c5be802905be 0x18f41ac881b07fe 0x149c5a682810166)) (q (w 0x27241db85df0a16 0x3bc44482d1077e 0xc64183880b080a 0x2d8216fc31f0642) (w 0xc6416f8ca7134e 0x166455142df81de 0x329c5b0845107fe 0x18f616f880b01de)))) (q (q (q (w 0x2ce41db8a210749 0x1014077888912be 0x196e31e82df1016 0xdf42288a190b55) (w 0xb7c31e865b1176 0x1e4440542df9016 0x16ae45d837d080a 0xffc50d83f905a1)) (q (w 0x5c58a43f986fa 0x16ac1fc8d448c7b 0xfe640580ef080a 0xffc56f887b16c1) (w 0x329c0778b61080a 0xfe4653859b07f2 0x329c1ff8b6087f3 0x202c18d8afb05a2))) (q (q (w 0x16ae1fc840501de 0xdf42d5809514b9 0x101440588bb194e 0x3ba32dc3f905be) (w 0x1ca41fc865b0426 0x23431e42138bfe 0x1b8c07681990cf6 0x272231ec3930d1a)) (q (w 0x18f436484f10a16 0xd42cc86cb092a 0xea4201832d0e76 0x202c2e2881906ee) (w 0x196c2fd830707be 0x285416f886516c2 0x16ac3db80ef07f2 0xcb2201c2130c02))))) (q (q (q (q (w 0x16ac2018a5b162e 0x196c1098b6115ea 0xb7c20280ef1016 0x166c45d421387f2) (w 0xdf451a42df8426 0xb7c07783ff194e 0x329c52c880a8807 0x16ac0e789968b57)) (q (w 0xd042a7854909b6 0x103c1be839515ea 0x1014077880b194e 0x100c16f821307f2) (w 0xe7a077c2130b36 0x1f1a109c17b009e 0xb7e6a285fb134e 0xe7e6a283ff10bd))) (q (q (w 0xe7c6a284891549 0x15bc4ae8be6873f 0x1d14047878087f3 0x28d2201c5fb07ff) (w 0x1cb2202cd45073e 0x114455944899282 0x29f4218841489b7 0xe4c345850b0d32)) (q (w 0x1d241868aa90d1e 0xf7c40582df09b6 0x1b9c07787131a8a 0x16ae22f8b0285bf) (w 0x194c11785fb0f01 0x81c20180ed0d26 0x12fc3a485a3021e 0x128c18182f909b6)))) (q (q (q (w 0x2bec16f82d1072a 0x3bc40585e90b56 0x3514395840507be 0xb7e6a289a701df) (w 0xb7c22f839f162d 0x3be6a280ef1016 0x3bc2aa8d6510bd 0x208438c40ef8d9a)) (q (w 0xe7e04480a885bf 0x107a201c4630919 0x202c077840590ba 0x1c62077cd450d9a) (w 0xdc301441f92de 0x17a62c58a3089b7 0x154231ecbdd0219 0x84c0bc465b89be))) (q (q (w 0x84e2938aca82f3 0x2a8233dcc070b85 0x20dc393468f884a 0x1e2c44387728d27) (w 0xe4c20b46c9994a 0x1b2e44485de882f 0x2dec0138a551159 0x300430f81b106c2)) (q (w 0x2a1c1968949021a 0x177452d833f08ce 0x16dc2a18a1b0bb6 0x15044ac84df09c2) (w 0x284c43b86c88a87 0x170c00585ed0baa 0x16c030871911ea 0x3bc029885500ca)))))))))) (q (q (q (q (q (q (q (w 0xe4c1ee45b7837e 0xcb44fe80f68bab 0x14945ba85b706be 0x150c42285490a4e) (w 0x15062cd859d0a82 0x43444b85d30275 0xb442c5813a8a87 0x150c00582e1021a)) (q (w 0x4ee50b835f0642 0x43427085b70aa1 0x167409d806514e6 0x4ee28d85410b36) (w 0x13d6168888909e9 0x240c0be85b701ed 0x13d426f85510b86 0x285c2ce800b019a))) (q (q (w 0x163428d859b0a82 0x16c66344f58276 0x9c4cd83c68a87 0x222436583610436) (w 0x318c011806105a2 0x285c09d858d09ea 0x4ee2cd85410a86 0x4ea27acc3314e9)) (q (w 0x150450b84f50a4e 0x1214391413b8b36 0x3bc15f866910ae 0x1e24387875289eb) (w 0x1864391454181de 0x150e077837d06ca 0xafc2dbc4250cc5 0x13845f985c28d9b)))) (q (q (q (w 0x150e41a854289c3 0x150c07f898f1421 0x86c14c872306f6 0x167408682150542) (w 0x17642eb84e106fa 0x1c8c303861889c3 0xa8c14e88350a87 0xdf42ce80ef09c2)) (q (w 0xd942a144e186ca 0x83c07b454381de 0x119c2a145d7800a 0x16741be837b0ff6) (w 0x22542a28bee8a87 0x150e270854306f6 0x2392373c51b17dd 0x6ec2eb8145168a))) (q (q (w 0x33c44448b8b06f2 0xdec373859d00ca 0x33c456d8a7286f3 0x13842a186e706f2) (w 0x33c42ef437986f6 0x43412e810289c3 0x8fc0ce87fb09ea 0x854140836506fa)) (q (w 0x176c29384e10cf6 0x13d61bc859d19e2 0x18f22a1c05b0bad 0x16ec2ed85270a8a) (w 0x194678867b042a 0x16ec27a87188b77 0x1b321bcc37909c2 0x97408184f581de))))) (q (q (q (q (w 0x149c086823f0502 0x33c433d85db042a 0x10c427085bb0ff6 0x4ec1be859d06f2) (w 0xcf4517413b8b36 0x63c2f0437989fe 0x138629389490caa 0x1cda09dc13b0e3d)) (q (w 0x1b6c2f645bb84aa 0x1a3c36d88388baf 0x17c43d2463d8bda 0x19ee34883dc8cab) (w 0x2232389c1c70d1d 0xc7c217474996be 0x202e4d785ec8ff7 0x20666118b271b5d))) (q (q (w 0x3aa40dc4370905 0xbf41cf4835810e 0x25942f642fd859a 0x17c42128700873f) (w 0x2a240db47018a1a 0x2140fd48398372 0x215603681ec9087 0x121a419c1711065)) (q (w 0x16345eb485f86de 0x1b742ee48638216 0x13645de48658532 0x1afa26cc87508b6) (w 0x88c66e46bf827e 0x21ee341882a90db 0x9e2405c30d1015 0x106a44bc27b11d2)))) (q (q (q (w 0x1df445dc393061a 0x1742468c7770eea 0x293c13c488f911e 0x286c19f8a5c91ab) (w 0x23de19f835a91d3 0x141249ccc470359 0x34c438c496f82aa 0x268c27c8a1a931b)) (q (w 0x19d227cc959093e 0x1dea4cbc3e107ce 0x251e3c085f7128e 0x205a377c87b0ddd) (w 0x166c25f8547184a 0x17cc22386189337 0x20c425e81bc935f 0x338424744bd80ca))) (q (q (w 0x25be183896e939f 0xb5c4f8ca371055 0x123c1a380ea9423 0xa24447405180a2) (w 0x223e11b827e81d7 0x28563e884410ead 0x1e4a1cfc39f09ed 0xcec28a4a178492)) (q (w 0xecc0ba892a8677 0x24ae02980f68a2b 0x159c13d82110851 0x157a2b3c5990ad2) (w 0x149c46945998ae6 0x20e438c4a19820e 0x9be0f3826e9443 0x20aa511c1c7034d)))))) (q (q (q (q (q (w 0x2bec09d45f18be2 0xf741d5839a945f 0x14740ea43ab87b6 0x17341da857e83ab) (w 0x109437e828901d6 0x222457489528aff 0x33f2518c37b125a 0x25f44774a37863e)) (q (w 0x2b251ec00901aa 0x53c42240ad805a 0x50c4104a4f99f6 0x333a0a1c1710372) (w 0x101c2904a59837e 0x5d45cd45218802 0x75e26181d694b7 0x1c8a52ec7e319c1))) (q (q (w 0x2fb40db4a5f9a72 0x1e6a533c1ef052e 0x1e5c3d0879d079e 0x233646687b494e3) (w 0x1a3443c827707b1 0xb5c2ea42778e1a 0x21bc5898b0c8bab 0x117c14e85289513)) (q (w 0x175e2eb853e8a53 0x1ebe3d78b7f0f55 0x20aa550cb7f0ead 0x171a551c0ef055a) (w 0x171e07787b90d8a 0x1ebe2b083930f5d 0x1cba554c9fb0f2d 0x5c42804aab9a5e)))) (q (q (q (w 0x1bd62fc86f49567 0x1e5a55bc2f31971 0xf6a565c7851656 0x2b961f58adb811e) (w 0x270603289c110a1 0xddc06d84b909f1 0xb2c1678abd0636 0x26dc5838a2481b7)) (q (w 0x12e601488e48637 0x242c6338173117d 0x168c10744f980ca 0x3dc07c80a11216) (w 0x22fe5da8bb900ca 0x1c7a107c005041d 0x19845f748bf917e 0x195632a879e944b))) (q (q (w 0x36ec2478b0b10e9 0x2eba55ec37d10de 0x162c3654ae98216 0xfa424146cb859a) (w 0x2c1e1f4848695eb 0x3ea585cba316d9 0x34c58ac05f0142 0x4a412c823c962f)) (q (w 0x4ac38c4129813a 0x12341df8daa9657 0x2ce663880fa877f 0x2c0a59fc1c71aed) (w 0x17d424e445788ae 0x200e2ff8802893b 0x2b4a581c463091d 0xac44124ad382d6))))) (q (q (q (q (w 0x206e2f9881a904b 0x10a42fc5fd10bd 0x17fc57140438bf2 0xdc62fe83708bff) (w 0x1c3a571c0091611 0xab4511470f8552 0x2ace5f88ab29447 0x274a354c59d0d51)) (q (w 0xb2c1a449d38552 0x3ae15480ea8693 0x148217ec30105f9 0x19462945218812) (w 0x195632a8d589613 0x19fa506c5f31419 0x33c4b5467f819e 0x2d7e1568d4a92d7))) (q (q (w 0x1daa28ac0090a29 0x180429b476b855a 0x7ae22681ea8a6f 0x110a0ffc10103fd) (w 0x3bc16044438bf6 0x11360138b7c8583 0x276a021c5a70085 0xac431f45f78bee)) (q (w 0x3ae2fa80ea8bf7 0x283a2fac0d71811 0x1644b545fd8bfa 0x7ae2d381ea8c7f) (w 0x15ba0ffc60103fd 0x2645e2456f8ace 0x25ae06280f48c03 0x49602f81250369)))) (q (q (q (w 0x1afa0dac3e90de9 0xd042f046f58382 0xedc57d89e28683 0x276e6dd8aa506fe) (w 0x283e20d855b18dd 0x106a5b0c5a10e55 0x11cc5454b659792 0x2a2e1ef83da88e7)) (q (w 0x1e22091c1230e31 0x34d443c4b6f901a 0x24643d788c296eb 0x10dc39c47af8e92) (w 0x121c24283eb1b02 0x153c6b785489187 0xde65c1851d06f2 0x1f743a387fd0f05))) (q (q (w 0x9543c9451d8f7e 0x93440247fd8e6a 0x1ef43f48b1c96f7 0x1dca45bc8b70f72) (w 0x9243ea4a17942e 0xde45344b1d8efe 0x2dfe124849c86f3 0xe825c5c9410fb9)) (q (w 0xf5a1d0c0d503f2 0x28fc2174b9b85ae 0x15544ad442f8856 0x208406586d692b7) (w 0x2254621854a8daf 0x266a44ac0651296 0x14020d7c4fd035e 0x15140d781bd0976))))))) (q (q (q (q (w 0x2cf425b89b9112a 0x35e43cf41af80ca 0xef43f18b10896f 0x1dec047873c912b) (w 0x1c8a4cdcb9b07b2 0xdbc3c74a3f8c0e 0xc5e19883169623 0x9ac134803d0301)) (q (w 0x38e17880e28303 0x19f6261867d1709 0x13924a3cc15128d 0x2392272c2ff0a8e) (w 0x25143e74b9d800a 0x116c26e49458efa 0x1c9226ecb4708be 0x13942484baf892a))) (q (q (w 0x1caa26ec10709ba 0x64c0cb84e58b0a 0x79c47d8ad6977b 0x1cc43a8874b011e) (w 0x1cc43a582470552 0xa1c35787ec91f7 0x97c2e1857111f6 0x3bc154845108c6)) (q (w 0x1abe6108ab484bf 0x1abc11f85b70579 0x116c231810b037e 0xa1c1548b4708be) (w 0x2d1c26e825f01de 0x97e0df810b020e 0x1d2c1c981e70e91 0x1144231825f0ea2)))) (w 0x65c2ee8571168e 0x167407782a90326 0x25f977a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17531416866987303042629638),(14,7969894260934345695380),(17,114363102478471),(21,891813343278465159),(25,109963579162761),(33,1035928528602734689),(40,8302025711409318494346),(57,963221926042033300959301853199),(60,116560246309013),(64,74962256289190918019350625),(65,9003105606939358675099),(74,76473708761179823164465352),(86,65289410679054060817121415),(88,68010047175517434285293702),(91,1824007880823758854),(93,2139948428184489377798),(99,103372086837123639960862742),(100,8080516178031825715357),(109,132506923425997),(113,47189460052425859396275059923991371802),(114,9150620989088540393569),(115,68010047157495888950247560),(117,68726725247035),(118,1540294300586934294),(119,129),(120,113811198812313),(127,85772108308513),(129,15033630753),(130,222104838832168),(137,31131758528153741401669642),(144,50180425800181940729301195231133532202),(145,100616656707630),(146,792729753094529159),(148,824256599686324359),(153,139102986346675),(156,86321730240646),(157,1139547611097399374),(161,1058448728514699406),(169,623996742093032377855052742828),(177,13355924648406880313355),(178,32038452888361113923944458),(187,76473450479738993033724076),(188,8929278094396429271211),(192,6368939076971017257972522568499240),(195,4612122915973915607069),(204,1540294300586934342),(209,3288653839),(215,8892389116447922110639),(218,4464634536726974890016),(230,4132304886632685076520),(232,131955288260657),(234,9187564045424398033101),(235,299615645461810701747874029590),(242,93694038682141518159069203),(245,623994928667391393435467890744),(246,34456525915544702910005266),(249,102816485367922),(251,1094478076094898315),(255,508960090314203165),(259,136351656902713),(262,102816753819818),(263,126457729998987),(264,136355885326525),(265,1139543211641249949),(270,1139543212648267957),(281,842274847426166938),(289,1842038771873669164),(295,11806492700365566509081),(301,9187577554574280925337),(303,76473745582602677950718011),(308,1414163272303001642),(309,1414163272303001626),(310,1414163272302936090),(311,4722884429266077171738),(315,542264285573855104045215383574),(331,1085468127255675049),(343,11585118260682304167978),(345,824256598410469415),(352,1441185969645944864),(354,4243124977508542398470),(356,222656742391880),(362,3357685767219580559378),(365,10470228001),(366,103375185313602399072010312),(367,1058448727910498350),(368,1085481323139809415),(379,986402131404865678),(381,9150670557827942711495),(382,63173790476715710720688274),(386,6789158507985220305030),(388,27506161805062804009533446),(393,8929070911222122463402),(394,32039633637626512138633243),(395,55497418989722276008234279252146061382),(397,71032878418059848691335303),(398,1139539913509396685),(403,1053963823470985419),(412,1058448728716075162),(413,33853944816850376856010792),(416,1139531665762771132),(420,1117025214175879373),(422,31132791689943105130586126),(423,1504246261309063238),(424,1504246261309063182),(425,1504246261309030414),(426,1504245711217672206),(427,73450877631245545411035336),(436,13577366650333038239821),(440,15200626076826045120544),(441,467997858884264306003884032134),(442,8855274888140710928435),(444,76473450479738995181469876),(449,1008927826593300680),(451,594282251514012639668725186702),(453,70729798237272470224715911),(455,34759974995184208725999622),(458,123709622419609),(460,842273747645841542),(462,837755302798901281),(463,4722848421910810181674),(464,9003105611887026856083),(469,103375628089504462335557650),(472,7627107077052457967525339045756980),(473,129205167079563),(477,129207784128651),(479,1103514964714029275),(484,113809789468807),(487,13651108587333000847410),(489,13892796551),(491,188022394601542),(492,188022394601494),(493,188022394503190),(494,188021991850006),(506,1837521980254421017),(508,9150684072475383972018),(509,100615649837190),(511,1116992773347541015),(513,139103322177693),(514,139104395993304),(517,136903761952921),(518,136354476007629),(522,1558296054712647754),(523,1558308699163549722),(524,1558296054712582170),(525,1558295504352788506),(526,65289816381322892860866696),(527,8486322022507198136366),(529,1058466873409667279),(530,27717009470),(531,8117553800061904306330),(534,990912328102002771),(535,1089991519904153746),(545,76472675203001665087537184),(549,113809789436038),(550,126458401448087),(554,1139544312226996437),(555,9335169527061702992077),(560,136904298856605),(563,139103053611165),(566,71031291808897980798419078),(567,106394770402078995073736736),(568,12987052816778052313120),(569,100953940049995798590119950),(570,12765628834750780792858),(571,38689869460746877066993711),(575,856730678146176996341057290266),(576,12987084341976316444752),(577,12987084341976316444704),(578,12987084341976316379168),(579,12987084341976047943712),(580,136343133224992),(590,1441220604195176480),(603,1080990368231456839),(604,70730204160208885702017159),(606,7637848362908904669318),(610,279806186981668449480836743208),(617,500916914189722934589693033385873897816104),(619,1121528813870096557),(620,9335137995815923720368),(621,1751915099662180358),(624,9335137998015013953709),(625,69520134529876093897367686),(626,1139547610761625714),(628,1117024664621359272),(630,63145347830456800377835441619514777626),(634,34088887451680),(636,1058459724167897239),(643,1062978719843696715),(644,1058470170803527819),(650,8929282580404407320715),(651,37480722275694266527842348),(654,931007081019835655304376189044),(656,9335142501614574313625),(660,1139534414541709485),(661,68723436552224),(662,9298244509316563935374),(663,9298240006267967209642),(667,36574175444400737421295648),(668,9298244509318174744777),(672,792349331851433204911765389344),(673,15436734603),(678,842273747041992855),(691,1103515514066919578),(695,73450582456313818746601626),(703,7545373322991838050063338965524532),(705,921139219441970303187357696050),(706,1139547611231781052),(712,1139545409590984885),(713,9150688575525389566132),(715,6899911046515867697286),(716,13651153631026661310514),(725,9335169527061703041229),(733,927825094242844729),(736,1558357079218675738),(739,911200040096166724809433808943),(741,63140926257732844179407098236942032968),(746,12618090917005437296662),(747,4722875446807511941168),(755,12765845015779298992207),(756,1139547610761928917),(757,981870490875019297),(758,28455206974),(759,132503030833198),(760,235303877877822),(762,1089991518897430667),(763,4464621029226359275576),(765,4722830383870988599310),(766,4169401058206027333664),(767,11806479219253095694365),(768,96217603448967),(769,213856219643910),(770,1035941727305842822),(771,10469777441),(772,213308745809960),(773,213310893555784),(774,222652312666118),(775,123624987840968476690931730),(776,224853617901608),(777,120408805294214),(778,1896072624640409638),(779,129204361674891),(780,4722803382616404246560),(781,3547451),(782,8634008574435555172495),(783,76473450479738993235148974),(784,13208337187767436369967),(785,155582103371782),(786,3514653),(787,216057524879400),(788,576493741612023834),(789,220455571390504),(790,28992077886),(791,3187043),(792,9335147004664445804751),(793,3186983),(794,164380478373928),(795,1139544862318362829),(796,164378196393990),(797,38687840053155602192662542),(798,316949224232465717916531556384),(799,102816418226315),(800,16911933499),(801,3547439),(802,38690238436154151035953181),(803,205064556347464),(804,3383607),(805,10335936647),(806,3449143),(809,3547447),(810,940910601039015841510602686524),(811,3416379),(812,27717009467),(813,1121528812326690992),(814,8634112168222302503083),(815,14020088512500852293692),(816,130307833077937),(818,113809722327178),(821,3547457),(822,4722645736836559159318),(823,3099395317538511470598),(824,218258695880776),(825,61147003124512628533347499552801423432),(826,224306009833544),(827,3187015),(829,235850747658262),(830,316949224232528768312455593998),(831,73148092607368896418242694),(832,3481935),(833,3514703),(834,3318099),(836,11437526317883374059567),(838,3449175),(839,576494840922374176),(840,3514711),(841,11142887295272188502030),(843,37783101318056363772248104),(844,3416411),(847,3514715),(848,1085496717980950733),(849,1441220604195176496),(851,14698381499),(852,1121499673859096746),(853,13892796555),(854,13577744986237983137895),(856,4612122917624927993888),(859,3383655),(860,3449191),(861,9335169527061367455956),(863,33853797224871843798065196),(864,36271907132035531643879464),(866,9298240005718076661856),(867,1630433364417462346),(868,6125867125761287662362824324538382),(869,1139547609620979900),(870,576494841190875168),(873,76473708761182573151494313),(875,71031734548770148404281482),(877,3481969),(878,134702725243050),(879,828762947891413043),(880,1058470171944280203),(881,3449203),(882,792727003308638254),(883,9335137998013873062076),(887,38689574294820702202224702),(889,96217536282762),(890,33853797224871843798065199),(891,123709890977992),(892,623996742093032377856596467912),(893,7708172398800220013494626989596701),(895,4612231017210392854588),(896,4612208498113751007292),(899,4169401060405654708286),(900,8855419053355559501905),(901,76473708761182573487063239),(902,28186771518),(903,11806492700365767835677),(904,38689869442725882091921470),(905,4722875423716157022240),(929,626472622208528154501192302766),(932,4722888963653842223154),(941,9262120979),(944,12416393279),(945,927825094242934862),(946,6936818045462168944774),(947,138553095626845),(948,10469253145),(949,792357796324418884868403224608),(951,614091105900292572028834799814),(952,1139543212648112304),(968,139103322112200),(983,69290918202838283242896288751320285234),(989,1139547609688121532),(994,1008927827197239452),(1004,96718788444594050402025519),(1005,792356585258758943290813710368),(1007,16107552817),(1008,12322934004627232383050),(1009,14832836817),(1010,1058466322848489614),(1011,36573880323514957748928556),(1012,9150621011627119288416),(1013,102816619249798),(1014,576494841190809632),(1015,129207382007947),(1016,9335137990317962666160),(1017,3449209),(1018,3088705),(1019,12550791307),(1020,1135020366264647741),(1021,1058466323049865370),(1022,1116994972370288697),(1023,83022926962826),(1024,12617998490),(1025,1441214007192444960),(1026,4722911482202137542712),(1027,100615448510598),(1028,576493741612089370),(1029,38689611206323248063561770),(1030,4722803380417380991008),(1031,3481959),(1032,38689869460746876463071270),(1033,1139531116342124698),(1034,73450877460084016599351430),(1035,1117024664621293736),(1036,132506251927705),(1037,12987070831177367224352),(1038,93469629595694),(1039,10201538617),(1040,1058448728514674830),(1041,37480722275684918531293224),(1042,11142297321521979711530),(1043,1441214006924009504),(1044,8855419025868775497821),(1045,28723642430),(1046,1080949679992578107),(1047,1085463728806281351),(1048,8486322025257252274310),(1049,792352656434416219274521018400),(1050,8117274542246364078220),(1051,11142315338119512449038),(1052,8486322025807343861928),(1053,8855473083357954695207),(1054,1094477525801844870),(1055,1396182408629731366),(1056,819738705199775887),(1057,1089987120515678387),(1058,1139543212648366288),(1059,7490080713748104462364),(1060,123709823869082),(1061,1139543212648317130),(1062,123709018415257),(1063,132506252411087),(1064,13892968602),(1065,11806492700915725107232),(1066,34456525915544702910005271),(1067,3514721),(1068,2892097),(1069,9187577554574884929689),(1070,132506252411081),(1071,12987016787981637378080),(1072,4722780864068645797914),(1073,9335174029561348718773),(1074,1139540460647653546),(1075,76473708761182573486997692),(1076,10537361542),(1077,3099395317540793450536),(1078,59822521210098784730594229708680224808),(1079,139103322177743),(1080,1013431426891784399),(1081,139103322103961),(1082,139103322218696),(1083,3481903),(1084,4722803382616941117472),(1085,22482518078),(1086,4612231017210124419128),(1087,36574286084318489246695449),(1088,100065759912075),(1089,4722911452513108901913),(1090,3088727),(1091,4722830383871055749134),(1092,139103053766856),(1093,1117015865104736310),(1094,27918336062),(1095,842273747042099354),(1096,1117015865104793657),(1097,13893066891),(1098,1085495068377948360),(1099,8633923006042299809964),(1100,11745312907),(1101,10336018579),(1102,12550611091),(1103,680124364347875382),(1104,120409073827982),(1105,842269349062525062),(1106,102814740201606),(1107,12550627462),(1108,96217603424395),(1109,102816082477195),(1110,113811198787734),(1111,986402131471908998),(1112,1139543211977187537),(1113,4243165518151660650518),(1114,4243165518152600174618),(1115,931005871798895180185370263648),(1116,103375628089504463544025158),(1117,12765664871794136965146),(1118,123708951339183),(1119,639039),(1120,1035947768780996691),(1121,871585958027008468822969155616),(1122,1504253408134668358),(1123,1035930179346415677),(1124,1135035759427665981),(1125,13208413754460270542886),(1126,8634112177563386011744),(1127,68723436568618),(1128,856725237389638863760793190426),(1129,9150670557827942449320),(1130,73449918319471875046326406),(1131,1116994972370542650),(1132,1135030266030686301),(1133,109411541598346),(1134,71637525817823699488276651),(1135,1040445877024571527),(1136,8929070911221921120426),(1137,8634058125027579388042),(1138,8634058125027579117706),(1139,9298244509318241452204),(1140,70730646945145091490701512),(1141,623996742093032377854448730280),(1142,136351858475181),(1143,8634062630277010899082),(1144,11476877451),(1145,846779546565034131),(1146,101716705263788),(1147,995409880751382726),(1148,8486484158686758821927),(1150,113811735634063),(1151,4722911475605067776056),(1152,4722888963654916128830),(1153,102816753819802),(1154,98967926169768),(1155,1163287),(1156,8633918497494601515146),(1157,12282159242),(1158,17833685210871661313736710),(1159,1918659564040838266886),(1160,32340684347767820887670790),(1161,12550627418),(1162,12765709902292852490266),(1163,12013748371),(1164,3416435),(1165,14698127502),(1166,936862532081139847),(1167,13651153631026661179442),(1168,8633913992245169733770),(1169,103916399558813),(1170,136349642858551),(1171,9150639005139001606187),(1172,120960977617083),(1173,1261583),(1174,132505379938511),(1175,576493191117930525),(1176,1261591),(1177,128657558978707),(1178,13355827335),(1179,13208332681418425950255),(1180,91282533294834617466273806),(1181,129207784136843),(1182,1058466322848465038),(1183,8892393616199191724208),(1184,66524144861216),(1185,4464548963385447268384),(1186,6490985162156895723097137955078176),(1187,931005871429744086342015844406),(1188,1139543212648317098),(1189,1058448728581857422),(1190,1139514622124327080),(1191,139104597278781),(1192,139102985822269),(1193,1139544862318485724),(1194,233104854622267),(1195,96217066496138),(1196,2040035),(1197,15235211379),(1198,1859767),(1199,1139531116342493384),(1200,1117027414004408500),(1201,4722848401019082522671),(1202,3481963),(1203,139104060407989),(1204,130303873360014),(1205,14698127510),(1206,96218677321870),(1207,129758143275051),(1208,8633913992245169840270),(1209,11585073225236054728730),(1210,3416427),(1211,134706416476306),(1212,9335146996416699236506),(1213,1103514961828012178),(1214,1053958323832209555),(1215,84122774093958),(1216,10268893322),(1217,13355960682153647882282),(1218,4612194984014522073136),(1219,1135026963334570077),(1220,13892706350),(1221,123709756735695),(1222,932338592495231022),(1223,13892788359),(1224,563012079788089376),(1225,16106528815),(1226,14020088508102268911676),(1227,224306882355276),(1228,113810661916807),(1229,103371643899063401802514511),(1230,13577366650333239574576),(1231,1117016416606290072),(1232,114363102478511),(1233,9150670557827942711496),(1234,851282596235452572),(1235,136904298930380),(1236,995414828620832910),(1237,264950300866598327018450124818),(1238,38689869460746876731506730),(1239,4612122911575868964893),(1240,9335151511563212128465),(1241,4722645732437975711782),(1242,9335151511563212128460),(1243,123709286916303),(1244,113813011087535),(1245,132506252378321),(1246,15101264077),(1247,136354543018136),(1248,13892968595),(1249,1094477526070542490),(1250,106394622395765445926551584),(1251,15101296841),(1252,139104060383445),(1253,8486186851289478258712),(1254,1139539913039519898),(1255,1085491219818741936),(1256,1058466322915647686),(1257,53330273763357),(1258,544997681010171936),(1259,62126433886240),(1260,4722884429816101527578),(1261,76473450434699700440080590),(1262,38689574245281106435366974),(1263,4612122917624525439038),(1264,139104597278893),(1265,8634067138824709456076),(1266,11806479191216153165853),(1267,1080987619922960590),(1268,9298244509318241820880),(1269,120409141239986),(1270,623996742129952822722539536440),(1271,896344759033901351275193958474),(1272,576509135513174038),(1273,132502963167313),(1274,132505110650929),(1275,5111781311527983705351631355232316),(1276,86322065784966),(1277,103371644061172647422713878),(1278,114363102093451),(1279,109963579039878),(1280,1139539913106481325),(1281,1139539913509298381),(1282,13577312604388663763017),(1283,13577348635934797389872),(1284,871585959134110364017168752672),(1285,8670987639222433071242),(1286,4612122915973915475997),(1287,60154584807748857885839356254906302490),(1288,4722830402015078105110),(1289,103366643761299),(1290,9298212941231439978587),(1291,1116994974383554617),(1292,9335169526511208628397),(1293,1035942277397692616),(1294,13577312604388260962351),(1295,13208413754460270772294),(1296,8486322025807008301102),(1297,1360149213027319846),(1298,9335106458522226229425),(1299,297140974715045566830726447156),(1300,1058466323049701515),(1301,1612416766616289350),(1302,131955691233486),(1303,9335174030111171772494),(1304,9335137998014544224463),(1305,1139544312227045589),(1306,15101239504),(1307,1058470171944542347),(1308,12322888955985366753319),(1309,98416425255046),(1310,8634062628076712738963),(1311,15033663521),(1312,34760417753075722844979226),(1313,8634058125577939419334),(1314,224858516987944),(1315,10402971711),(1316,4206335084793312657414),(1317,1053937981860438159),(1318,1085495618402189489),(1319,1139543212648169641),(1320,16980074653),(1321,596758433233301074223443673120),(1322,981886983818403975),(1323,264944558653512676857186967592),(1324,9335137998015349202993),(1325,129205234262155),(1326,132505983983792),(1327,131956429406289),(1328,129207784521837),(1329,76171182131347190535807180),(1330,1540284404378034201),(1331,72844680538322124993282214),(1332,76473450479738995181469900),(1333,3911169165215450349574),(1334,15101296721),(1335,111225787599529900205940815),(1336,916148777717380262761379512370),(1337,8634112168221497196715),(1338,9335174027361318961352),(1339,1062978719844114637),(1340,1139540462862213293),(1341,37480832969660159670714408),(1342,9335169527061367455961),(1343,9150670557827942645841),(1344,132506990485703),(1345,132506990485680),(1346,2908499),(1347,1139543210836074669),(1348,139104932864207),(1349,188031051546646),(1350,1630361895557636173),(1351,198465338834984),(1352,1085491220087177392),(1353,106390194929469433955590176),(1354,7600842269375960531078),(1355,76473192009122789901680778),(1356,132506990739537),(1357,8929066404872709161106),(1358,1139543212648243401),(1359,1072094761824330511264897974286),(1360,916146356987535491015058538524),(1361,3506223),(1362,132506252443860),(1363,11806479223655571611689),(1364,846820508149536170097108516886),(1365,16912711741),(1366,7708107968796173888456230609338428),(1367,1139543212648308937),(1368,73148646149313139567640714),(1369,1058470169796796589),(1370,65289816507438526236926088),(1371,36271648864106050285371436),(1372,72845197015616696140071048),(1373,139100906021032),(1374,139104395993295),(1375,76473450479738445022986409),(1376,544988887400448062),(1377,1441220604195110944),(1378,986391133134340230),(1379,188029843734550),(1380,6936818045460759527558),(1381,7748560363537964843066),(1382,97318457401512),(1383,9335137998015416770772),(1384,842273747646120104),(1385,132502896615563),(1386,130306826453197),(1387,13651113095329869160503),(1388,4612231016110881308731),(1389,1540279455770402841),(1390,4722848400468722704410),(1391,1035947225267167434),(1392,1058466323519676623),(1393,8634062628076712550547),(1394,1540284403572727833),(1395,16624648679265192326086666),(1396,9335142475223409205418),(1397,1121523865061097589),(1398,1058466323519627465),(1399,9335169526511544565977),(1400,224857711607857),(1401,13208413748962376736809),(1402,12987084355170791555104),(1403,1094495119531794579),(1404,9334894775044209459368),(1405,1139543212648243404),(1406,9298244509318241714379),(1407,1094477525197996179),(1408,8670951612624504545455),(1409,139103322112157),(1410,626472622208523650349258932396),(1411,12987084355170791456800),(1412,70730646931628243079479430),(1413,842257253092409482),(1414,139104932864208),(1415,1035951624051876045),(1416,8855274878243026100282),(1417,1121520016837714127),(1418,100617059254407),(1419,986391135013691527),(1420,12282175630),(1421,623978908149531051570102501518),(1422,1117024661197946937),(1423,32038674276311596202786826),(1424,6899906538517656944782),(1425,11806479223652149010464),(1426,213308745850927),(1427,123709890822301),(1428,222104838873135),(1429,100616522227758),(1430,102816485294234),(1431,119861331779730),(1432,4722884447410435112986),(1433,120406792102030),(1434,1558308699096301594),(1435,896312544523829383),(1436,846779544618819726),(1437,12550643854),(1438,114363102445743),(1439,8855491099951259574315),(1440,8670987648019868237962),(1441,1094478076094660755),(1442,109413622153383),(1444,1049465169229701254),(1445,132503030800430),(1446,1139531116342476954),(1447,1085481323207401670),(1448,9335169526511208620205),(1449,96218677100583),(1450,1135011021960085660),(1451,995415378242396298),(1452,50179614501320403205255507223513284614),(1453,8929066404873044705419),(1454,1008892084880908347),(1455,96723215973956398866620448),(1456,1499250),(1457,11437499272096421175334),(1458,12766200791353097052186),(1459,138550948626493),(1460,139102919409821),(1461,8486511180284925698087),(1462,84122774159498),(1463,554653357373225287032911642656),(1464,123709555335325),(1465,127007553347719),(1466,76168082596386719910051872),(1467,1053963823470960778),(1468,8634058074443668545626),(1469,38690090862199910749888537),(1470,126458401448070),(1471,11806479223651947700256),(1472,1121528814205796553),(1473,129207784546474),(1474,1504258905759932430),(1475,1008892086827352125),(1476,12550643862),(1477,9298275974030614200352),(1478,120409074057386),(1479,11745280135),(1480,11745304711),(1481,14698094739),(1482,11745247375),(1483,102815948431406),(1484,6936818041062713081990),(1485,1540287703315791951),(1486,8634058125027579117703),(1487,846779546095444141),(1488,9335169527061300076717),(1489,102814606057614),(1490,1085463729074913426),(1491,1035941725024346262),(1492,986399381686542483),(1493,8670951612624236003466),(1494,76171476923427309207920729),(1495,126451555590243),(1496,1040445325188653191),(1497,1523775),(1498,1425471),(1499,6899893027718841974926),(1500,1491007),(1501,1008891537675518010),(1503,1139543212648366256),(1504,12322906976431257542726),(1505,1053944578930204827),(1507,120409141239978),(1509,5111736710019457214804648511569964),(1510,138554706436213),(1512,12617998475),(1513,9298172442927037055132),(1514,8486321992267675230262),(1515,9335151511563211866284),(1517,842274297670394003),(1519,842257253092442254),(1520,71032730812578761746538634),(1521,11208343687),(1522,1058470170803527855),(1524,12550561934),(1525,96768768532615),(1527,1139540462124204220),(1530,12987016787981905813536),(1531,8633913992795529773222),(1532,9335169527061702738093),(1534,9187564045973885362352),(1535,38689574240771459292577806),(1537,1085491220020134100),(1538,1139544862318485692),(1541,13355929156955920621615),(1542,15053101674829869383732),(1545,9335151509361906786461),(1546,1116992773347287094),(1547,123155503849561),(1548,136354475475033),(1549,927825092632322126),(1550,1053965468308422745),(1551,15033376857),(1553,132506252288153),(1554,128104850071694),(1555,8634058125027780444298),(1556,9298280541963685331113),(1559,123709756252314),(1560,972878684850552855),(1562,121510599188622),(1564,128657693171867),(1565,120410617364573),(1567,13208386729564038815782),(1568,1058466322848104590),(1570,1693419987324903479),(1573,1035911485299933273),(1574,74962293209700666021634215),(1575,12282208403),(1576,579425459663898580501503492230),(1579,96768432914478),(1580,9298276032309361516649),(1582,119857237205085),(1583,1058466873409658961),(1584,12282183833),(1585,132505044328583),(1586,936862533691826311),(1588,1058472370161959051),(1589,100615649910926),(1590,103371422700243763445039126),(1591,13355924648408021327914),(1592,103366643605651),(1593,1139543211641364653),(1594,1121528813467541680),(1596,13872496542763753201720),(1598,9335169527061367193780),(1599,12618117945200270843926),(1600,8080516174183870578843),(1601,11437499272096421175318),(1602,1139513522210095258),(1603,38688983890914605919617038),(1604,8486430115490425069607),(1605,126447528566823),(1606,126456051392551),(1607,8265123242997524987979),(1608,96768767647783),(1609,8633913996085943459883),(1610,554653358258817627955743113248),(1612,70729023428980979902242951),(1613,1630433370859986986),(1614,9150620988537844391975),(1617,11437526291494759424041),(1624,36272091640024608841080881),(1625,6126025544605040431963892701560870),(1628,36271648864101102483046444),(1629,10847144907794660253719),(1630,63145794043468081231188187460934246448),(1631,12617998493),(1632,10537345171),(1633,1058442681200525451),(1634,1914089222441812010),(1636,8892389113150192607367),(1638,37782510950181812616658984),(1643,162181455118376),(1645,136905372737756),(1647,11806479219253901197359),(1650,136189122091238943172161781766),(1653,1121528813467566281),(1654,136904298856652),(1655,1121520017106133149),(1657,61479310120983581885907971940762877992),(1658,8195009592078595304595239553302568),(1659,91276187042908412123127846),(1660,1139544311153205436),(1661,1139543212648169648),(1663,37782510950181812616699951),(1664,129206173704365),(1667,1139543212715114672),(1669,13429788193594314154028),(1670,1010270902270517682980094640178),(1671,15975555966604409176111),(1673,7261399777570449922909246547361830),(1677,1116992773615460380),(1678,13651153631026661253170),(1679,9298001285247925452954),(1680,932341891634348167),(1681,129205167022126),(1682,96768164479022),(1683,10469482555),(1684,96768433111086),(1686,13208332681419029930031),(1689,16644489273),(1693,842267148361449518),(1694,12215058489),(1695,10200997911),(1696,10201342041),(1699,16643465271),(1700,109412029908191688335450154),(1702,1062978719373934731),(1706,995412625906122888),(1707,1612345298024783910),(1709,1117005969499996217),(1710,1139540462795194525),(1711,109411734719758510718410799),(1712,13651108582384392953911),(1714,2039922),(1720,108203104088588605979025455),(1721,1823988087198466058),(1722,9150639005135377129515),(1723,8855491099955487432747),(1725,9150422813660022513722),(1727,9298275989428407902297),(1729,1035911484024823897),(1730,9298240005716868702286),(1731,71032730817082911062605962),(1738,9335142502161846821044),(1739,13892821131),(1741,100615851163782),(1742,113809789468811),(1743,114910240563337),(1744,9150666048179390709912),(1745,13893034119),(1746,8043618171438351753274),(1747,85770296336475),(1750,1085491220020142233),(1751,132506252443801),(1753,1504317181419708430),(1754,76171182140359338062487722),(1755,1053925883809448025),(1756,8486484144393913065499),(1757,139103322202320),(1758,1008908579233275962),(1759,1135030259722166361),(1762,128650578813027),(1763,1117024664016519257),(1764,1117015865373171770),(1765,9150566911255912357917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65c2c2818d15d1 0x97c2ce871d0326 0xb5c24a8a1e84bf 0x2bc10b80a889bb) (w 0x1616143874e842f 0x2b5a2dbc15f0c51 0x246432b897312a2 0x146c5198abe8d5f)) (q (w 0x2546123873891f7 0x2c7250fc87b08e5 0x2afe07782bf1006 0xeaa56bc1430e31) (w 0x6445e342d985b2 0x1f0a1d5c29d0bc2 0x2d1e3d687cb079e 0x71c29e4bbd8fa6))) (q (q (w 0x17b437186db177a 0x168c38c82ad0e1a 0x65c28580ef173e 0x28040c8827903b6) (w 0xd9414e85e10a4e 0x27842ce89610916 0x12421d5c3ab0216 0x74429e836515be)) (q (w 0x17b437186db177a 0xd2c45f80ef0e1a 0x9f413c81db1872 0x168c2858191053a) (w 0x42c6ca83ab08a2 0x16745d041d1853a 0x36520e8c1d11403 0x1e825cfc29d0216)))) (q (q (q (w 0x1e8645f8acb1662 0x1f343e0811b071d 0x218423a84190356 0x190c1b68913038e) (w 0x18b438c8a1f0d3e 0x14c05980ef1056 0x2cc208dc0f9176a 0x1f4c3d6876d055a)) (q (w 0x8dc0db87a10236 0x10c413180ef0472 0x9f40598279064e 0x1eac26e87a88237) (w 0xe9c08d42378f62 0x2e7c0cb81911426 0xeac228845b053a 0x46e2d181d11402))) (q (q (w 0x116c43a89bb17f9 0x2fe429389a704be 0xa7429483ab0236 0x205c248411b8b42) (w 0x317443c419189d2 0x74612a8730832f 0x182211cc2ed0ce9 0x9041228b2519ee)) (q (w 0x57402a85fa864f 0x79604881e4871f 0xcbe197833709e1 0x196a0eac2cf03a9) (w 0x33e21d3c2d1125a 0x88c35143ab88ca 0x10944b189b30cc6 0x1e2a20cc28902be))))) (q (q (q (q (w 0x1df2232c78d092a 0xfa440644e997aa 0x20c40148b9c8a53 0x209232dc065037a) (w 0x2bb4168476d82be 0x6c438c47a195c2 0x1f4e593848e8f9b 0xd52489c9fd1b39)) (q (w 0x293c0e949fd8d06 0x1ae46964a0199f6 0x17ec38684ef1597 0x2b8616b887b06aa) (w 0xce2031c0630e31 0x29dc534483d907a 0xf441174a778a36 0x126c35a824311fe))) (q (q (w 0x194c2f6880f095e 0xdf44c942438c5a 0x2e7648d8a3e95db 0x246a5cfc4371581) (w 0xf22325c0c50c96 0x23344f74ba18142 0x1d524f7c7b90f6e 0x1a3a5dec7c9052a)) (q (w 0x1b40014bc5837e 0x347439740038406 0x12325e4c7210e5a 0x2c4e2308cef1626) (w 0x1c9a3d7c7af1119 0x2f3e3908725079e 0x2c1e3e38b070f69 0xf623efc7df0d1d)))) (q (q (q (w 0x7c48e4bd58d22 0x8f42d081fc923b 0xe2e002838a83fb 0x1fea2d0cc1710fd) (w 0x138a3fdc07f00f6 0x232a02ec00500ba 0x14d407544e385ae 0x1c6229ac52b0c32)) (q (w 0x18f44a1487f97d6 0x173231ec1c7055a 0x14025ecc2bd0a66 0x2acc2974bdd9b6a) (w 0xc3405a8b348a5f 0x2f9e24e872e9567 0x2cea5f5cd830f69 0x313c4ab4bed80b2))) (q (q (w 0x2ecc5dc8bed1676 0x9fc11a8b1a97db 0x1640b780cf0eca 0x2fb42e2890b0142) (w 0x8f40d980fa8ecb 0xe6413f8d1f1206 0x1d942e28bed114a 0x1d944558765171e)) (q (w 0x1d965da8bb31772 0x17ce2f984370c31 0x155c2bfc6ed0afd 0xabc27988cf15e2) (w 0x186c4aa89650a1a 0xaa414487010c5a 0xaa4578857e914b 0x155c513853a8aff)))))) (q (q (q (q (q (w 0xabc27988cf114a 0x186c4aa89650db6 0xa2438083b50c5a 0x143407583350552) (w 0x155c1798a568aaf 0x261429d8245066a 0x19ac4aa86db0d46 0xa2438083b50c5a)) (q (w 0x155e28680eb0552 0x14ba452c019023d 0x1bdc6d7452f82e2 0x33ac37b49039846) (w 0x361a227ccdb089e 0xdac33a4955946e 0xfd443c880d0866 0xfd641588571526))) (q (q (w 0x123a4e7c9cf109d 0x29e45004a279522 0x2fe251bc51b19f6 0x2452500ca01150e) (w 0x18940714a57860e 0x20ac50689af0d9a 0x16b436040e3888e 0x208a223c14105ea)) (q (w 0x30444c4337866e 0x9400f88208c4b 0x208e126822e8d83 0x2b6a4d7c2550939) (w 0x1b431c4a0d87e2 0x26a64d484908c73 0x2ba253cc7710dcd 0xf1a548c1690236)))) (q (q (q (w 0x104c1a743c78b1e 0x183c46289968b1f 0xf441a9460f87a2 0x239256dc5fd06de) (w 0x309a58dc363009e 0xb9e1738605009e 0x4ac0fe81330479 0x1afa04ec007013a)) (q (w 0x4b402141fd85e6 0x29e467d412d8256 0x2c9a5f6c28114f3 0x110a42eca5d10ba) (w 0x20da52ec25507e2 0xe442b14bf19326 0x1b44301867103c6 0x14cc28c8a7b0d9e))) (q (q (w 0xec0098189027e 0x30fc0d689b305de 0x17b4407862d0c86 0xe7c199888d1232) (w 0x37432f403b892a 0x248438c40dd81be 0x78e2b9870081bf 0x1b321c8c87b1781)) (q (w 0x1c6228cc0ef040e 0x272420745338d82 0x9a2207c51b153a 0x194c30d8b631922) (w 0x167c395467183ce 0x18a415c89b28b3f 0x10cc21a860a8d83 0x12062c78480886b))))) (q (q (q (q (w 0x79c5b1819f04d1 0x182e04c82fc8b1f 0x1b363a0808f0efd 0x1ec2243c5f9090d) (w 0xf741c9873907e2 0x317424145f987b6 0x11744dd84608d9f 0x2af44ed840488bb)) (q (w 0x217402846d188a2 0x3d442080f680a3 0x21ee22884289083 0xd7a490c37d139d) (w 0xd5c39549cf86fa 0x276e486826886af 0x33ca2adc55b1ac9 0x10c43574bc18dc6))) (q (q (w 0x15962b2872a8d5f 0x2eda5f9c0d11131 0x50e0b88b2d0286 0x1caa5dbc5f51561) (w 0x78c3974aff95fe 0xaec47f4bfb8e4e 0x1b64266836d0a7e 0x32f21b6c0ef084a)) (q (w 0xaf412882530d2e 0x19d633a8af101de 0x1c62000c00105b1 0x3bc3ec42d98672) (w 0x175e07785d68d2f 0x60216ac2d506a1 0x60609e81e70482 0x1f66077808b0cd9)))) (q (q (q (w 0x16522c4c5890e55 0x155425145958aaa 0x15ae2b5872a8947 0xb0a2b6c56d0e55) (w 0x3bc15e42c381de 0x7ee2aa81fa857b 0x1caa241c0ef0905 0x3bc2d945878b0e)) (q (w 0x16d607785b48b67 0x16c22d7c0ef0b5d 0x15541d245b181de 0x14f6077853c874b) (w 0x14ea2e8c0ef0ba1 0x3bc2e6453b81de 0x121607784848b9b 0x16922e7c0ef0b9d))) (q (q (w 0x15a439545a58aaa 0x7e60fc872a8ad3 0x14fa15fc0ef057d 0x3bc429453f81de) (w 0x25de2aa897690a7 0x2582250c5550941 0x3bc43c49618aaa 0x19b6077866c90f3)) (q (w 0x1caa441c0ef1105 0x155435d4a339466 0x109607784248d77 0x2012322c0ef0c89) (w 0x3bc316480581de 0x1c36077870c8c5b 0x20aa446c0ef1119 0x3bc2f6482b81de))))))) (q (q (q (q (q (q (w 0x277607789dc8bdb 0x1bea22ac4550e55 0x2bdc39546fb81de 0x1c46077871095ef) (w 0x196253ec55514f9 0x3bc127465981de 0x18ee077863a849f 0x1caa406c0ef1019)) (q (w 0x15545ad497992f2 0x164e2aa859296b7 0x2ffa041c0830e55 0x3bc4084bfd81de) (w 0x2d0e5a1872a9023 0x2f32480c0ef1201 0x3bc4974bcd8aaa 0x18660778618925f))) (q (q (w 0x31f25fcc55517f1 0x15545824bff8aaa 0x20260778808960b 0x13b2600c0ef190d) (w 0x3bc4b144ed81de 0x1fb607787ec92c7 0x26b21d8c0ef0761 0x3bc4d949ad81de)) (q (w 0x221e07788869367 0x18a22e5c0ef0b95 0x3bc237462981de 0x11de077847688df) (w 0x27624e2c0ef1389 0x15540f549d981de 0x27b62aa89ec83d7 0x28224fbc55513ed)))) (q (q (q (w 0x3bc47f4a0981de 0x17d62aa85f491ff 0x202063c555018d 0x15543a1408181de) (w 0x115e2aa84568e87 0x19fa072c0ef01c9 0x3bc2fd467f8aaa 0x1f6e07787da8bf7)) (q (w 0x21820fbc1f70e55 0x2054395486181de 0x16ae2aa85aa902b 0x2cc2549c0ef1525) (w 0x3bc2694b3181de 0x270e4e1872a89a7 0x2ac20bcc55502f1 0x15541894ab18aaa))) (q (q (w 0x23862aa88e08627 0x2a7a347c0ef0d1d 0x3bc3644a9f81de 0xfe61fc872a8d93) (w 0x9ba4bdc55512f5 0x3bc387426f81de 0x2d7e0778b5e8e1f 0x28422b3c5670e55)) (q (w 0x3bc1cf4a1181de 0x235646a872a873f 0x20ca405c0ef1015 0x155428a483381de) (w 0x1bbe07786ee8a2b 0x9da57ac0ef15e9 0x3bc4f8427781de 0x230e07788c293e3))))) (q (q (q (q (w 0x2a6a538c55514e1 0x15541df4a9b8aaa 0x14862aa8520877f 0x2dba5bac0ef16e9) (w 0x3bc3a44b6f81de 0x15be2b7872a8e93 0x2ba23b5c0ef0ed5 0x15542174ae98aaa)) (q (w 0x287e0778a1e885f 0x1caa0cbc0ef032d 0x3bc33e48fb91f6 0x2b760778adc8cfb) (w 0x1caa5bdc0ef16f5 0x3bc4a243a18742 0xe3e077838e928b 0x1caa5e2c0ef1789))) (q (q (w 0x3bc2db43ab8756 0x2c1e0778b068b6f 0x1f7a389c0ef0e25 0x3bc29a47df81de) (w 0x2b860778ae08a6b 0x28022abc0ef0aad 0x3bc31e4a018aaa 0x155407787ae8c7b)) (q (w 0xfd607783f48f5f 0x1caa5ecc0ef17b1 0x1554421483d907a 0x18c6318872a9087) (w 0x15fa20cc0ef0831 0x3bc071457f81de 0x90e077824281c7 0x14a2395c5551521)))) (q (q (q (w 0x3bc01d452981de 0xe4607783908077 0x1202360c0ef0d81 0x3bc367448181de) (w 0x15562aa8bb681df 0x1faa367c82d0f1d 0x28fa3f5c05f00b2 0x2a4607a882d817e)) (q (w 0x1ef25dbc7650f7d 0x12546374c079b96 0x283e1868a0e9813 0x2e624fbcbb713ed) (w 0x1d943c14b439686 0x2e6664789ee8ecb 0x13d25dbc4250df9 0x13b41364c0f848e))) (q (q (w 0xa3605a8441051a 0x1402c81731061 0x30606088a889db 0x1642454c2070d1d) (w 0x16462f085df0a4a 0x30462f684951989 0x305e45f879b0f3a 0x30863d383e90f61)) (q (w 0x30ae3c688110f15 0x14ee29e8ab70a75 0x1dca55bcaf11a19 0x30b63c6878b1ae2) (w 0x1e12619c6e90b05 0x30de3c787890bfa 0x2b7261ec1e70cd9 0x117c2064c4383ce)))))) (q (q (q (q (q (w 0x311e02f8718881b 0x3126076868d0e19 0x30ba10ac21504c1 0xd142f04c2f818a) (w 0x28fc12481b498a7 0x17742b8872d0e46 0x10c42938a830326 0x6d6444845108b2)) (q (w 0x64c62ac59f1431 0x359429381b50bc2 0x18641b28b80836b 0x2e062938b8098b7) (w 0x11444448c5b0e45 0x28fc15585270862 0x157a62dc45908a2 0x119461f84f50446))) (q (q (w 0x1b8c35c878b0f1a 0x10b2633c2ab0e1a 0x79c4ec85610166 0x158451f8c668ac3) (w 0x15c41098a87067a 0x1304155870d0dc6 0x252460184df14ea 0xa0426b818f0942)) (q (w 0x6d463985270bc2 0x316c4f085bf0b16 0x316c2f081930a96 0x1b443c4433d8a4e) (w 0x1d3450b84f50202 0x249c34487c089bf 0x137c0f3826912c6 0x1c6431686530c36)))) (q (q (q (w 0x8842508b510e86 0xa8c14e82810556 0x15860da833d17f2 0x249c124858f0579) (w 0x194c33582ab0e32 0x162e0f3861b04d2 0x2fe414081930ce1 0x6d4155862d067a)) (q (w 0xaac316858b1a8e 0xcf45fc829d0502 0xaac11084df036a 0x2fe4151829d0502) (w 0x140226fc1b5067a 0x15842a584df096a 0xcf45fc8193031e 0x720dac527036a))) (q (q (w 0x41c110810b04c2 0x2cc4390401d8206 0x179407484310166 0x2a0c0c98195147e) (w 0xa8c3e240e98a4e 0xb342ca80e8832b 0xaac0da810b003a 0x65435d401d880a)) (q (w 0x6d4166852717f2 0x6566098a3e81d3 0x986293810b0b2a 0x3a413083c50329) (w 0x762028527003a 0xc0c2a9819317f1 0x1f8c1de840d05a2 0x744b089e10a4e))))) (q (q (q (q (w 0xa745ff401d8216 0x307c2d940e98216 0x15c4155870d0fe6 0x65639685270bba) (w 0x2012130c45f05a1 0x1cb44dd849107be 0x15c42c382ab032a 0x65600e85270bba)) (q (w 0x149c51989bb0a9d 0x6541518193147e 0x28fa00ecd47003a 0x22c458641958546) (w 0x740ca829d99b6 0x15c41c98748832b 0x139438e81e70bba 0x6543908a510a4e))) (q (q (w 0x740da8a3f0556 0x178200ec01d053a 0x656151852708c6 0xcf61098b8108cd) (w 0xd9421886190e45 0x654155801d067a 0x1db43e341958426 0x121439142138f26)) (q (w 0x13042a9833d86ca 0x1a9412485b1178a 0x7438684250fe6 0x15c42f084630862) (w 0xaac29382a30bba 0x1a3a0cac1950e5a 0x301c3ae43bd8556 0x103630c8529078b)))) (q (q (q (w 0x1d3c3c2828709e9 0x119e14389d888bf 0x1ba4361886d0b05 0x904122862b0c22) (w 0x13d41408d0689bf 0x171429884df178a 0x1ae400e852702fe 0x1586155870d0dc6)) (q (w 0x20e22c5c1c51a25 0x28ba0b4c10702d2 0x13862708a690696 0x13842d38dc50ac1) (w 0x13d22b0c1b50942 0x2fe40748a170502 0x158439245bf8a4e 0xaac00e82210b7e))) (q (q (w 0x36e423387548ac3 0x25245bc84de88cf 0x9a412480b502aa 0x14c4143870f12e6) (w 0x128400e817f0b8a 0x18b430d866b03ce 0xaac38686e30d72 0x6d40ca856108ce)) (q (w 0x1a2624a87568b7f 0x2fe42b884e11541 0x137a270c5270bba 0x13d44a482490d12) (w 0x16fc2708281031e 0x1c3435c86e308ce 0x14c4250856103ce 0x65400e817f0b8a)))))))) (q (q (q (q (q (q (q (w 0x2fe20c7c1b50556 0x22442a044678b36 0x19ac43a854089c3 0x21d444845618c5a) (w 0x88421886190ac2 0x9242d845618556 0x1cb42b089e10ae2 0x152c54183650982)) (q (w 0x119c26b8193150e 0x65400e852704c6 0xaac38687f3031e 0x1364242878888cf) (w 0x16c42b885db0862 0x199c33487f310ae 0x13043c98a17057e 0x2d43d844d78a96))) (q (q (w 0xd9423384d6816b 0x3a41408193150e 0x8840c7859b17f2 0x3a6155801d0a4e) (w 0x315205ac0b50eb9 0x63e0748d6501d2 0x740c781bf0fd9 0x2f142a9418f8556)) (q (w 0x1fcc39685b10982 0x15c4155801d0e1a 0x17842ee83c11376 0x149c0c7828109ca) (w 0x13941108d3301d2 0x149c0c7828101d2 0xa042728d4688cf 0xef40748527031e)))) (q (q (q (w 0x11a41a1854f037e 0x17842ee83c108ce 0x740ca818f0502 0x355200ec527036a) (w 0x3a61e180ab13fe 0x63e1168cbb0455 0x40a0cac3e90bed 0x3da0dac2db08c6)) (q (w 0x2d6c1d98a9b1496 0x182c0054343819e 0xef622d8261109a 0x33c63081fb0685) (w 0x28fc0da889d077a 0x79c29e878e8687 0x264c212866d0db2 0x177430b850b0e32))) (q (q (w 0x22c17e43c397ae 0xa941b280090786 0x25c07380f488cf 0x165423383bd01cf) (w 0x51412e87610e36 0x2ad41a1823f04b2 0x101c4268c23005e 0x116c0da810d04c2)) (q (w 0x2e54661402f947e 0x2f5c1e181318262 0x4240ec823f042a 0x4c20a2c2ab0016) (w 0xf0a098c00b0212 0x86c5eb81310492 0x4240ec81450162 0x2c2098c2ab0016))))) (q (q (q (q (w 0x2c60848219043e 0xd9461181310e59 0x26c38d80970116 0xc0410b80990162) (w 0x116c1308407109a 0x96c0da8a3f005e 0xc0410b80990162 0x984203884d05fe)) (q (w 0x6d451f802f08b6 0x2c414c8bd08163 0x85c04c80970016 0x984203884d0602) (w 0x28fc22d81b5005e 0xbf40b68b6c805f 0x42c08d889d15d2 0x39c00540b1909a))) (q (q (w 0x1c30540e78216 0x44426986968263 0x7a411781130f1e 0x194c36c81df03ce) (w 0x18b4212866d0cd6 0x5ac0dc41459326 0x97c0a2871900b2 0x26c38d88ed0b4e)) (q (w 0x2401a82fd0116 0x1d84058813101ce 0xd941808ab5047e 0xba4203884d1846) (w 0xbc085817f04c2 0xbe51f845b036a 0xd61c683b51201 0x9ba058c39305b9)))) (q (q (q (w 0x2d4c11540b98172 0x25cc13782b702aa 0x223432b870d0c9a 0xac43b240e783ce) (w 0x1ec4126887c8263 0x5160478c490f66 0x15cc43e82250e91 0x1d1c3a283931892)) (q (w 0x1c6a0b5c7330e72 0x320a0a2c16b028a 0x5ae3bc8789011e 0x2e920dcc0cf16b5) (w 0x856003810d025e 0x6f210bc28519e5 0x1e6210cc05f025e 0x3504391421b9836))) (q (q (w 0x89610c800a843f 0x32c50981b31671 0x6e4005894d04b3 0x976596810c84b7) (w 0x168c093812f04b5 0x97e51d80f484b7 0x2c0dc80cb0672 0x168c0dc81710432)) (q (w 0x32c12f827e84c3 0x17c0dc81b112ae 0x29f42458a5e84bf 0x142c1b284310a9e) (w 0xe4c4058bfd13ba 0x55439087270e3e 0x194029825f036e 0xafa12fc5a30556)))))) (q (q (q (q (q (w 0x24cc2aa42b18492 0x17c03288a704be 0x168c4a0871a84bf 0x97c12d81bb037e) (w 0x96c2cd871b04c2 0x26416d42fd8b46 0x3dc07c80c3114e 0x34c45d87b085ff)) (q (w 0x2e8c00586010166 0x1f3c44688a90d32 0x6e417f82fd0f46 0x97c0dd81bf0556) (w 0x96c2cd871b04c2 0x53c40b42fd8b46 0x2dcc17184bf0a8e 0x53c5f488a2829f))) (q (q (w 0x97c0de81bb05fa 0x1c6c12d82610946 0x96e38c85a30b36 0x2c5d8812f029d) (w 0x6e42cd84a31382 0x6bc297414f8b46 0x208410c84bd0976 0x53c2d1806502e2)) (q (w 0x6be33d882a829f 0x2f2212fc2590449 0x210c477870d0dc6 0x17c15588a70212) (w 0x4340ed85a300b2 0x229c13d800b03e2 0x5c42d1859b0e36 0x17c12d814f036e)))) (q (q (q (w 0x229c13e414f80b2 0x53e0a781b100be 0x229c13f89171535 0x40a0dbc05f0b46) (w 0x1d416d872900a2 0x2fec27a80f5113a 0x1cb41558b950492 0x9cc2d1859b0e36)) (q (w 0xa040db81710362 0x14602c825b029e 0x49c02f88a704b9 0xaf2028c0510366) (w 0x2f7a0a7c62d0cd6 0x9cc11241b19746 0x6ce07b80cb019e 0x5c44108a5b04bd))) (q (q (w 0x4bc12c800a82e3 0x76c4f5412f8fee 0x1c6c47f866d0f62 0x27c416984bf0982) (w 0x81c60c81b79892 0x5c42518bb91616 0x6420f8c1bd02de 0x17e416984bf149a)) (q (w 0x305433681db13d6 0x1a3410381b707be 0x2ee40f881b10e1a 0x6ec08481710946) (w 0x4be09780f90116 0x5bc07c8c7111b5 0x49c612896d097e 0x5c4251812f021a))))) (q (q (q (q (w 0x166c028c0510366 0x2a093c7190b46 0x110420b412f9982 0x6465db899482e3) (w 0x17920d8c50d1821 0xfa429b41b38862 0x16c3ff41b78492 0x7c644285b48377)) (q (w 0x1c4c3c7422587b2 0xd2c45f81ae84b3 0x96e04582d30712 0x121212ecdbf0fb9) (w 0xd8a12fc7230ece 0xee42464261865a 0x2cba17ec9b7076e 0x2134248848f0dee))) (q (q (w 0xbf448e807f0146 0xee41d28b6085ff 0xce617f807f0916 0x113445788fd06b9) (w 0x2cbc1db83a50b3e 0xbfc050807f0672 0xc8417b42fd85fa 0xc86418871885ff)) (q (w 0xc6616783190745 0x20ac348821f07b1 0xe24045834b117e 0x1fc45742fd85fa) (w 0xbf419189808673 0xcb402686aa8687 0xce41a1807f0632 0x247a026c2fd0132)))) (q (q (q (w 0x6ec1b142fd83ce 0x136026825b00fe 0x5120ddcc8d1365 0x2c9c55241318262) (w 0x208a0a2c2cf0596 0xc1c4d0425b811e 0x1fb41da8cb0859f 0xc66380819109ea)) (q (w 0xac216ac2d506a5 0x6fc5f643398512 0xd0e12482c30562 0x2c7a1a9c6b90e19) (w 0x1f944af435d8306 0x114454e8c02871b 0x2b1423643a3859a 0xe92095c12b0dc2))) (q (q (w 0x174c24543b793ce 0x16cc2ba86be8773 0x10844b343bd8b6a 0x4ce09981fa8787) (w 0x29ea203cbf70e31 0x11060c481c7038a 0x2fc00480071529 0x3f4387444d813e)) (q (w 0x1f5419c878e81fb 0x2afa19cc7d70efe 0x119e15684250cc6 0x11a63cf8d5b0e25) (w 0x180a236cd330e25 0x1e3a245c05700aa 0x6b40aa826504f2 0x1b41008b250916))))))) (q (q (q (q (q (q (w 0x8bc115894103b6 0x1dfc41d87d5163a 0x1c34326846908da 0x119c14085ed10ee) (w 0x119e4c989408403 0x132425682ed0b5d 0x11a653b821c85db 0x2eca236c1751291)) (q (w 0x17e5da805f0b2e 0x2ecc0de82750479 0x2c8402f80fb176a 0x17e5da8bb300be) (w 0x2ed45ed88a30a99 0x229c02f80a11766 0x17e5d9805f0142 0xd542ae80390005))) (q (q (w 0xc3424a8c6f079e 0x22fc16b82ab0552 0x16743e740038726 0x6f602f87611b6e) (w 0x1a044b286e30005 0xc3459a869d0d36 0xcc0154003917e 0x10f418482e905ca)) (q (w 0x6f404688b51482 0x2cc001873f0eae 0x291c00682d70186 0x33c25284a117c2) (w 0x22fc1a58bb301a6 0x2d92001c05f0ec2 0xc2ea868b0d32 0x12845f080b30726)))) (q (q (q (w 0x2ecc06980cf094a 0x34c39088bf0696 0xab438c8b611766 0xc2d187248007) (w 0x2eca015cb150007 0x201c07d40338fd6 0xac0b780330006 0x16d2015cbb51766)) (q (w 0xac11940338986 0x2ee4001805f1766 0xdc462866e8007 0xc2460084150836) (w 0xc1c983ed07c6 0x106c26d86948057 0x17e18483fd06aa 0x2360018353095d))) (q (q (w 0x6f6001821f16e9 0x1e8a10fc3e9090d 0x20aa119c0030a52 0xc31642758006) (w 0xaae001880c8553 0xde2156c3e10611 0x1b3c27a42e588d2 0x1b0c26843538006)) (q (w 0xc58e89ec86ab 0xff60018c0e86f3 0x96a20dc3e1088d 0x6aa21ec0030232) (w 0xc0d441ab8006 0x69e00181a68353 0xb0a0d6c0030359 0xc16042c38006))))) (q (q (q (q (w 0xaf600182bc8583 0x8ba116c0030459 0xc15f422f8006 0x8ae001822a857f) (w 0x21e2118c0030461 0xc4ef44478006 0x121e00189e488d3 0x1ac2251c00310f9)) (q (w 0xc33644bd8006 0x134e00188828993 0x2012212c0030849 0xc38344d78006) (w 0x136e001870c89b3 0x17b2272c0031119 0xc4ee45278006 0x151e0018a528a6f))) (q (q (w 0x1c422a9c0031559 0xc59145558006 0x61e00181868ac3 0x24022cac0031021) (w 0xc30c45978006 0x16fe0018cb28b6b 0x32522e9c00316b1 0xc37f45e58006)) (q (w 0x182e00189428bdb 0x1fb230cc0031309 0xc4d6462d8006 0x19b600189b28ccf) (w 0x17da0f5c00303d5 0xc47f45f78006 0x17f600185fc8cf7 0x1f6a221c0030885)))) (q (q (q (w 0xc43046898006 0x1a560018b308d17 0x2b02090c0030241 0xc347469b8006) (w 0x150600185408d1f 0x284234ec0031271 0xc38046ab8006 0xe7e001839e8d63)) (q (w 0x17c235dc0031065 0xc37745f18006 0x9de00182768dc3 0x2dba377c00316e9) (w 0xc3a446f78006 0x1c060018a1e8dff 0x13d20cbc003032d 0xc5bd44f58006))) (q (q (w 0x79600181e48e0f 0xc9a386c0031289 0xc38943278006 0x1c4e00187de8e23) (w 0x2b8229ac0030a69 0xc3d747498006 0xfd600183f48e9b 0x175a3b0c003173d)) (q (w 0xc5ec45d78006 0x168600185a08ecb 0x38a20cc0030831 0xc12140e38006) (w 0x1ebe0018a5c8487 0xea360c0030d81 0xc33a403b8006 0x146600185188ceb)))))) (q (q (q (q (q (w 0xe423ecc0030fb1 0xc56d43918006 0x14a600185288fb7 0x1a5a0f1c00303c5) (w 0xc1b646978006 0x1036001840c86db 0x6ea3efc0031151 0xc22f41bb8006)) (q (w 0x6de00181b688bf 0x652158c0030561 0xc0d841958006 0x6be00181ae8363) (w 0x31223f2c0031879 0xc07347eb8006 0x1fb60018c3681cf 0x6422f9c0030be5))) (q (q (w 0xc60841918006 0x1ffe0018c2a8fef 0x63a0a7c003029d 0xc01a418f8006) (w 0x9660018258806b 0xc6212dc00304b5 0xc1a143198006 0x138600184e08687)) (q (w 0x80219cc0030671 0x194c11740038006 0x1dfc38c883b0552 0x7de33f81f68403) (w 0x2fda22ec45d19b5 0x1b5c0a1467f9932 0x20164eb87288daf 0xafa403c1bf0c59)))) (q (q (q (w 0x202e154866b1a66 0x1f3a213c7e3084d 0x1f443be878d16fe 0x20366e287248fc7) (w 0x9d2408c3650b69 0x16c17f48178d22 0x203c29342ff81a2 0xa0427a4821987e)) (q (w 0x183e048860e9047 0x132413a855917a9 0x1c1e126808f0e0e 0x8b2415cb930015) (w 0x8b612485b30ab2 0x1b7a2accbe70e39 0x1b7e15f826b047e 0x2e3a10ec4510439))) (q (q (w 0xc440b148338142 0x9a401e826a82c7 0x203c37184de8623 0x136c3478495050a) (w 0x2504295862d0a4e 0x93439b48398f96 0x19438f48618f46 0x21e65f1800a90db)) (q (w 0x2c43ec0971521 0x28fc6cb898f1107 0x4e65c88138910b 0x25c0438ab905a1) (w 0x320c15b8268810f 0x136c154864d0c36 0xec3fb488d83ce 0xa54071862c8077))))) (q (q (q (q (w 0xb5c4fe827481c7 0x1d0425b8a0c8fef 0x5ce0b98d4c896f 0x32e21bac3750efd) (w 0x217c10288a385ea 0x198c35282c10586 0x129e253855e9153 0x16d2457c4310885)) (q (w 0x1a0c1b383510662 0x62c45448b184ea 0x73245ac53f0a7a 0x20fc1418285026e) (w 0x8c245dc2b11282 0x9342fb48bf8ca6 0x55c0ae890c849b 0xaa430d826b0c52))) (q (q (w 0x18a66d385ec84d7 0x2dac45fc8bf0551 0x236e045822e918b 0x19b2476c10f0461) (w 0x2e5438c48fd96d6 0xadc122826a91ff 0x24365b389d89203 0x264a05fc0bf1069)) (q (w 0x1f9241ac1bf0a9e 0x17323f2c9d9056e 0x16c2493c5730512 0x185426d47658eca) (w 0x88c13442438486 0x122c304832702ae 0x91412082b7153e 0x3e2111c6430576)))) (q (q (q (w 0x2baa30ac065009a 0x19ea37fc6ff0982 0x11a249cc2ab13e6 0x4c2ca4315862a) (w 0xfc1cf40138022 0x61c3d3403d807a 0x2c9201fc7510f66 0xb5c5f541878916)) (q (w 0x25162498a2a9287 0x8c24a6c28907f9 0x156e08c8d2d0ab6 0x1dea076c0ed0f61) (w 0x255e3ba87770aaa 0x151a457c8af088d 0xa14429496786ca 0x25ce21c844690a7))) (q (q (w 0x1c624c2c4590ea5 0x8b41ec41438286 0x8b63f9864d0d1a 0x1c621ecc2070991) (w 0x43c11746bb8d76 0x2c433b8434932b 0xaac348819905d6 0x1c92058c275088e)) (q (w 0x2aa20ccc7210aaa 0x23c34682eb8fd6 0x1c6221ac95709b6 0xad40c0467797ca) (w 0x1a3411680ec8303 0x85e10b82c081db 0xc5a116c5290e59 0x2fd41b783e107ce))))))))) (q (q (q (q (q (q (q (q (w 0x1fb418bc7e105ae 0x1a363c7878b0f0a 0x5a24abc5550e41 0x17f43e14169839e) (w 0xdd45a341cf8f36 0x1c7a1bac4e51232 0x127248cc72512ae 0x1094331852b0302)) (q (w 0x5c232bc4e50cae 0xe4c32240dd81ba 0x161e2c3892c82e3 0x301218cc2890631) (w 0x1b82322c5890542 0x1f543e387cf06de 0x12024abc7a30f62 0x1c7c3908b9b05ae))) (q (q (w 0x10943528a5f0e4a 0x120613a86910d06 0x63a4d6c3650459 0x2cfc0d5418f99ae) (w 0xa242db41ad835a 0x3f612a80fc9367 0x30142c9810903a5 0x42628d8bf914f2)) (q (w 0xa8c1608a590219 0x74e08482810542 0x63a150c1e71175 0x128c3ca42a3826e) (w 0x290a2c9c793142e 0x317439148bb91ee 0x1e246e4881a91ef 0x277e40c874693bb)))) (q (q (q (w 0x130456187f50b5d 0x15cc2a78549037e 0x2b0c4fa85ae8a9f 0x1c14381866b0fe6) (w 0xa242a7850b0b9a 0xbcc1de454f8ae6 0x1e9c6108c45043e 0x4821dec7b10492)) (q (w 0x22a429f412182be 0x111424245af86de 0x34cc347436786ce 0x14ac4a08782888b) (w 0x16be36c85ae890b 0xa1414181cb031d 0x198c42985ae831f 0x28c444484228b5f))) (q (q (w 0x173611f868e8847 0x1e22381c2871015 0x1e0a382c79315ea 0x63c15842a18542) (w 0x1fce0ad8268831f 0x2cc1838d4915b9 0xe240af8b4d12be 0x434b811e8feb)) (q (w 0x2bc430486870c66 0x198c0a781c90396 0x613a8691084a 0x1b441df89b11b75) (w 0x323c59a411f88a2 0x1a1e3db83bf8f4e 0xcb41af83650a51 0xd7e00282e1012a))))) (q (q (q (q (w 0x2fd423883f30ce5 0x1f02339c36f0bfa 0x27540c741218242 0x1dec0f389410492) (w 0x193421286630f86 0x43c6ab418f89b6 0xfdc2e54853847a 0x10dc2f984bd07e6)) (q (w 0x13ca1f9c4250dfa 0x7321fbc15b0a1e 0x342c1cf41cd8482 0x1bb42c1826509e6) (w 0xa0c14286110daa 0x13ca1cfc4db0dc6 0x20820adc15b0312 0x1a3c1cf813f026e))) (q (q (w 0xcda09bc49509ea 0xad4503853f0316 0x626261825104a6 0x62e12a87410e7a) (w 0x1d5419bc5210805 0xcdc0c486ce89e7 0x13ce275818b09e6 0x219c4d28a190549)) (q (w 0x23ea10ec3a3043a 0x62438842a58da6 0x24b41b0418993ae 0x143e22889848747) (w 0x172e4e6877112f1 0xec630886ed0761 0x10c10f82e114fd 0xd7e1af804285c3)))) (q (q (q (w 0x2112221c3df0885 0x1c62367c2e5128a 0xf7c2fb438b8716 0x87c2188c5e8da7) (w 0x1be44e746d595ea 0x13d2296c37d0a5a 0x1ec23aac71504aa 0xdb2410c7c70baa)) (q (w 0x15f43b2436d87da 0x72c161476584a2 0x1e1c2f987948587 0x22a658887849113) (w 0x29e2161c2450585 0x187c4a48177031a 0x146c18e893e82ef 0x4dc0ad84de831b))) (q (q (w 0x4f40e6431d892a 0x4f624e849507ee 0x1f220e6c6570fa1 0x22d4316461f919e) (w 0x20e245ac4250db2 0x2b542ed431d863a 0x158c2b88389136a 0x1d8c3d148fb8abe)) (q (w 0x1ecc2b987b08ec7 0x37438b493f8abe 0x1cd24afc795128b 0x271c1c249858e0e) (w 0x2cdc41849a5891e 0xc1c333483186c6 0x78414589628ccf 0x26ac0d8803a83c3)))))) (q (q (q (q (q (w 0x1ffc26381e903be 0x1e2c08c8c2d0462 0x1ae4326878d0ee6 0x7c450641b189b6) (w 0x21843b180328517 0xce3cf879b0f46 0x1e2c3c385d50f09 0x1e4a40bc81710c3)) (q (w 0x26ae08c873504b6 0x123c4cf830313d1 0x240c4c5844f0da2 0x9343c9498b86fa) (w 0x9363c5878f0e6a 0x22ec4d4835915bd 0xd661be884f091e 0x22ee0498a6b1ac1))) (q (q (w 0xc7c30a80650719 0x18563fd80f4871b 0x1944e0887912e1 0xb3c48a47fb90a2) (w 0x1e1c444879506ca 0xfce2b983f2859f 0xd6a43cc39308d1 0x24dc26082d315fa)) (q (w 0xd6e2328c2d0f16 0x24563c389dd0f29 0x214432d804b0ff5 0x2704276800a8097) (w 0x146c54089d09363 0x16d2211ca310846 0x12845a049b594be 0xeee49d83ba9383)))) (q (q (q (w 0x10ba4e8c0b31261 0x34600480d1064a 0x24fe0f38d61127d 0x17ca119ca5f0465) (w 0x17ce3d687d714be 0x2b943a083170bf9 0x215c348868305ae 0xa343ac49dd84ea)) (q (w 0x2fd445487090fae 0x215c34f89870b6a 0x1bf4154861b04ea 0xe1c4d04709884a) (w 0xd144d0406580ca 0xc7c4aa84ff14c6 0x19618f8064870f 0x1c6227fcc190945))) (q (q (w 0x125c2b149879342 0x1bbc5d689c49343 0x1cc437d87388ddf 0x29944cd87368df7) (w 0x96c254867a93c3 0x129c2d844a9941a 0x129e0f3857316c6 0x2142383c3f10e0d)) (q (w 0x9324f2c9b114aa 0x1abc34a424d91ae 0x279e05986948d5f 0x27a639a808f10c1) (w 0x2e4c38c8bf30de5 0xb5c50687148de7 0x130c310871e93db 0x1ca439684db0d72))))) (q (q (q (q (w 0x27ce0498a4893e3 0xaa4fac97f01d1 0x155416b80910126 0x1a0c3c3878510c2) (w 0x27f613a869f0d22 0x1f1c46082fd0f91 0x130c25b42fd8f16 0x141e285850693ff)) (q (w 0x33b21acc98b06b1 0x1e4a4c5c37d03aa 0x107246bc8d7130a 0x19a016c099005a) (w 0x6740bd4067833a 0x5be0b7871882f7 0x1c6202cc0590e31 0x67447a441d92e2))) (q (q (w 0x25a64b4871891eb 0x1c624b8c9b90e31 0x25b438c46178c2e 0x1ab60ce86ac92db) (w 0x282a4bec19d12f9 0x238c38c4985833a 0x26e65ad871891c7 0x1c62503c19d152d)) (q (w 0x2d4438c4a0b9722 0x28665f087189423 0x1c62456c8ad0e31 0x2cf438c4a1f989a) (w 0x28c663287189457 0x1c62520cb090e31 0x320438c467f8cfe 0x291e0ce8a4a9487)))) (q (q (q (w 0x25523a1c19d0e85 0xa5c38c4955833a 0x226644c8718852f 0xdca0bbc19d02ed) (w 0x22ac38c4373833a 0x29265ed87189157 0x2052484c19d1211 0x6745664815833a)) (q (w 0x293658087189497 0x5e2529c19d14e5 0x18fc38c4179833a 0x296656987188c7f) (w 0x225a428c8510e31 0x67451e4897833a 0x20be4178718947b 0x1c62092c1250e31))) (q (q (w 0x252c38c4a5d962e 0x298e53387189297 0x1c62300c6010e31 0x1b5c38c44f989f2) (w 0x28de0ce8a368daf 0x2802389c19d0e25 0x196c38c4a01833a 0x20f641e87188cb7)) (q (w 0x1c6202ec05d0e31 0x14bc38c46258c4a 0x299669087188a5f 0x1c62395c72b0e31) (w 0x19c438c409d813a 0x4b609687188ce3 0x1c62073c0e70e31 0x2d0c38c416982d2))))))) (q (q (q (q (q (q (w 0x13b6276871894cf 0x1c6210ac2150e31 0x14438c42198432 0x6e60dc871880a3) (w 0x1c62060c0c10e31 0x674226412b8256 0x8060ce8200889b 0x1c6209cc1390e31)) (q (w 0x2e3c38c417382e6 0x22f645e871894d3 0x1c62419c8330e31 0x21b438c40f181e2) (w 0xe361c6871890db 0x4220e9c19d03a5 0x1fec38c4109833a 0x1fee4d88718833b))) (q (q (w 0x1c62418c8310e31 0x2fcc38c404b8096 0x19603287189363 0x1c62167c2cf0e31) (w 0x16c634471993ca 0x1aac04c8c1893cb 0x3e4045807b0016 0x1ee5c2805301ee)) (q (w 0x27ce696838f13e5 0x12e02582ff0339 0x3fc535ca0b0015 0x29ce0628ab081ff) (w 0x2a37dc6fb0e8d 0x2dc0824a778432 0x43c0df8d2494f7 0xaa43298b630d1e)))) (q (q (q (w 0x2a0e534882a94ff 0x69a543c2210b49 0x90c32181570386 0x70e08c84c30552) (w 0xec254ac1b70e51 0x1bc40e581c90506 0x924212894109ea 0xec654a87228397)) (q (w 0x2a5e3fd8a0b0205 0xb7254ec2210762 0x1ba433c8581075e 0xa14141862b0c4e) (w 0x65426684cf0d2e 0x198c39482dd87d2 0x109433d84d70d22 0x133e1f4834b1546))) (q (q (w 0x1ee2313c2490b8a 0x189c33cc7b50386 0x1c7454384eb153a 0x1ba6381875c8c4f) (w 0xa2a313c6270e59 0x1ea145c73b1832 0x120203dc2750d06 0x1206505800b1726)) (q (w 0x220a381c3e90206 0xb5c14588839416 0x1ed43dc87990fd2 0x189c1d882490e06) (w 0xa2e396822109da 0x287426c83b50a2d 0x133434b82dd050a 0x7944f943b187d2))))) (q (q (q (q (w 0x1f0c41d879f0402 0x1b6432986b90762 0x19ec26b86910cc6 0x2a8c21282a909b6) (w 0xfa412482210e3a 0x189c14585c50763 0x1e22266c4eb150e 0x2a1c27584cd0cf2)) (q (w 0x87a145c72d0516 0x1c8c266c3e912ce 0x9241a1866910ae 0x1b3a28bc28b0a36) (w 0x22c08183651506 0x136c355807b0d72 0x282c09786068c4f 0x282c415412f8206))) (q (q (w 0x1ae41b28c190d9e 0xb5c26d807b0c4e 0x2a5c09787b50f32 0x88414584ed0a2e) (w 0x34b43cc407b8e5a 0x18b414088668c0f 0x2efc42281bf06f6 0x136c35c84af0982)) (q (w 0xa0431644af8f8e 0x1e8c56584da8c4f 0x145c3e38c9d095e 0x1ec0bb84930442) (w 0xd9434d44af8516 0x13044a988450862 0xfa426b867b0ae2 0x534618822e8a2f)))) (q (q (q (w 0x13043298bbf0296 0x1914086808d0552 0x1c940818a3f0232 0x5dc249801d150e) (w 0xa2c2578aef00f6 0x13d203dc72d0492 0x2a543df808d8512 0x52e03d82490e3a)) (q (w 0x1a8a0a6c221152d 0xfa40f584cf1326 0x53421286630492 0x2dac5b181c28517) (w 0x53414587b50f72 0x13ac11082a90ca6 0x52c03d871d0492 0x70e2768480829b))) (q (q (w 0x4140f2838f1ae5 0x1f0c41d879f0402 0x15f434b81c1038a 0x70c1d882890d46) (w 0xfa408181eb09ae 0x52c12484eb0442 0x1094331871d00f6 0x70e0a682a90ca6)) (q (w 0x15ec145c57d0ce9 0x22dc1b683690512 0x1ee43cc87e90f7e 0x1b6437886fd0386) (w 0x88438e84250cc6 0x52e0a6807b0296 0x88a0a6c2211015 0x52c39641c383ca)))))) (q (q (q (q (q (w 0x26240628c408297 0x1cbc046871c8447 0xa82046c24900f6 0x194c21286630442) (w 0x190427a42a18552 0x3cc02985fa871f 0x4ba133c0b304ce 0x994135412f89da)) (q (w 0x22c04982670d82 0x194c265883f045e 0x1f2408c82a90cf6 0x53a1d8c2490f2a) (w 0x1b40f682930382 0x132c2be883f045e 0x19ec25184d70ca6 0x9243c581190552))) (q (q (w 0x9ae133826a8903 0x20fc117808b0126 0x71415486530232 0x22e2257c249029e) (w 0xbbc17986850ec2 0x70425786bf1652 0x53c348857b0afa 0x9d433d84a309ae)) (q (w 0xbce144824907d2 0x14c403d83b10902 0x52c046812f07d2 0x2a141cd412f8442) (w 0x16cc24d8091075e 0x1bc469683db07ae 0x1944324880f0d22 0x220c081414b8c9e)))) (q (q (q (w 0xec611084ed0737 0x1ed43df8289095e 0x1ec046812f0f12 0x714135407b8e5a) (w 0x53c115808b0126 0x2361548653045e 0x4be20184630885 0x924135c70f0e2e)) (q (w 0x1094331871d00f6 0x100c40c840e87b7 0x272427d8970881f 0x3e44db8027083e) (w 0x1fec4c484031606 0x282c4bf81388887 0x126e12485588273 0x126a0b2c18502c9))) (q (q (w 0x616212866307b6 0x26241edc9a9091d 0x1e84235449b86fa 0x213c2478a350692) (w 0xfc40f8434986fa 0x27fa0f8c2d7141a 0x9d433d8a6b0d22 0x123442483df019a)) (q (w 0x8842768451071a 0x110e2218718871b 0x7241218a390e3d 0xf7c24883650a7e) (w 0x1b6412485f70986 0x1ca413a8683084a 0x884275838d0886 0x1ec2d287250492))))) (q (q (q (q (w 0x139c56742438442 0x146c1528aaf1466 0x1ec11085a50486 0x21bc36987408487) (w 0x194c21e89f110e6 0x1ec12182490552 0x28cc552438d8e4a 0x5dc55784a110ea)) (q (w 0x1ec121838d0a36 0x312c25387468487 0x134c37886530dc6 0x196415484db03d6) (w 0x1bcc103824d03ce 0x9321c6c2430442 0x263c059808b0fca 0x26243fd885101f2))) (q (q (w 0x1eca221c1850442 0x24404987a50056 0x320c5b184a70956 0x109437889fd127e) (w 0x1a7c34182a90ca6 0xbf426d86e304ea 0x110c26d81eb0dc6 0x7ae1248243071a)) (q (w 0xa2a17ec22305b5 0xf8c3a3828906d2 0x27fc2fb8c7903e2 0x1bc436c86630492) (w 0x1a4425b84250dfa 0x1d9400041f184ea 0x1cf4144808f04b6 0x12dc1b681f10f92)))) (q (q (q (w 0x1bf432986910066 0xaa413a86630de2 0x1bcc12682fd084a 0x92412181850822) (w 0x316429f400183d6 0x198c36c87290d46 0x9342128365037e 0x3e44c7891d10fe)) (q (w 0x90c11089890ff6 0x367c24841eb8492 0x1dc05480ab02a2 0x17dc07a80f907be) (w 0x282c0058729012e 0x12dc1b681f08153 0x1ec054824d0066 0x8842768243030a))) (q (q (w 0x1a4421286f10492 0xb22019c1eb04ea 0x154c082843b087e 0x1a8c3b2836d0392) (w 0x1ea43cd8289154e 0xcc3c587c30f92 0x109433186f10dfa 0x90c0c2800103d6)) (q (w 0x27d424640018492 0x289c1bf89bb072a 0x282c5b3814f037e 0x12a2019c8191846) (w 0xaa432987370ec6 0xcc4f682750d22 0x92424d82750d22 0x411084ed0e4a)))))))) (q (q (q (q (q (q (q (w 0x69a000c07b0486 0x264c38e814f04ca 0x194c08c822b0c86 0xce00082490552) (w 0x1e2c3e18cdf0f91 0x109433182490066 0x26aa019c0010486 0x20644ef81bf0d46)) (q (w 0xcc12183491242 0x421e824900f6 0x26ac5b384ae8153 0xaa43298903185e) (w 0xc246d284148157 0x20641f183ed079a 0x1cd424087850f0e 0x12ba0a8c0930f2a))) (q (q (w 0x54413386c104ca 0x1b404580a90156 0x1a7c21e822b045e 0xaa413a86630ca6) (w 0x61403d8119084a 0x92401980010486 0x2d7a000c72d0e4a 0x18c00540338512)) (q (w 0x2a630785d480f7 0x18b41b8828510d5 0x3bc1f083e70302 0x186c35280f100ca) (w 0xb0c4ac8a030552 0x29fc12084250cc6 0x46b289890e3a 0x24c3f5406589d6)))) (q (q (q (w 0x25444cb86af016e 0xa141118611020a 0x274c31683710e62 0x91c12080650302) (w 0x1394161871d14fe 0xaa430d84250cc6 0x262427580011aca 0x274c078875880cb)) (q (w 0x29fc12381810e82 0xaa430d80650f1e 0x262427580011aca 0x18b40788b5c80cb) (w 0x29fc12381810e76 0x186c4c480650f12 0x13ac0008d650552 0x22a40548bf480cb))) (q (q (w 0x1e3c3c287ed0d1a 0x1a0c21286a50f16 0x21b2054c2750d22 0x2d8c53f81a30fb6) (w 0xaa4329868f1906 0x12c2055c2750d06 0xf7c1e883cd0dfe 0x1ae41138a5f0556)) (q (w 0x18b20c2c23f09b6 0xaa430d85850302 0x6142ea83168347 0x1a4434184250d4a) (w 0x16ba0c2c5fd04ea 0x4e40d181850302 0x109427685a709d6 0x2ac0f382a90c36))))) (q (q (q (q (w 0x6ba0c2cd650442 0x1f844ee860f0826 0xdbc2fe8bf505ae 0x91c0c2873d0e6e) (w 0x1a946b284eb0156 0x1ca413a8683084a 0x46b284eb0152 0x150409c873a8153)) (q (w 0x2d72055c4ed02d6 0x60439d862d0272 0x2a43c480ab048e 0x198c329861b00ca) (w 0x13b427584250552 0xec411080011aca 0x79404985d280cb 0x994054c1190462))) (q (q (w 0x209401c835c8157 0x33ca0b5c78b110e 0x5ac0f382850152 0x275c1618711040a) (w 0x190c2128663038e 0x136c37182a90ca6 0x169c27587290153 0x35940c2c0010b8a)) (q (w 0x180a0d1c00100ca 0x7ae0f281a78126 0x3c0c1863902cd 0x2d8c115822f0072) (w 0x59e08c8887104a 0x2d8c141811119e5 0x59c3c581e7050a 0x33ca0f8c1c70d2e)))) (q (q (q (w 0x40a113c26902ae 0x9360d18243910a 0x1a5a132c053120d 0x1f820b3c1c702ce) (w 0x1e243c28a1d0a0e 0x55c57382308517 0x90414581e703ca 0xe40aa8167048a)) (q (w 0x13ac08c8887104a 0x89a01cc1c70942 0x7c415b82450482 0x13ac01c878b03ce) (w 0xe62e280010b4e 0x1e7c0e1c1c316c5 0xe43c782279076 0x109436c86630442))) (q (q (w 0xaa430d86530c86 0x136c37182750d06 0xe612681a300ca 0x3592032cd650001) (w 0x1c5a01cc0010072 0x23c38a81a38272 0x10943318c830e1e 0x88427682a90ca6)) (q (w 0x88427681a2849b 0x9340c0862d050e 0x68e27582a90c36 0x1cc420184630f75) (w 0x18b414082870346 0x13ac12682470302 0x438e82a90c36 0x142c28041a38072)))))) (q (q (q (q (q (w 0x9bc15c81550a7a 0x22c07a80b313b2 0x194c1b284a11906 0x9a40b2853c849b) (w 0x91412081810622 0xd94275824d056e 0x59639481e70c36 0x109415486d90e3a)) (q (w 0xe400081a3161a 0x6140d1c0011aca 0xb0c120816a830b 0x1e3c12c81c713ae) (w 0xaa432184250cc6 0x8c4007860282d7 0x182408c888703ca 0xc44134815719e6))) (q (q (w 0x7c415b82450482 0x89c007c1e7038e 0x8840c2871d1512 0xe42e285a709d6) (w 0x194c32184250cc6 0x136c37182a90c36 0x46b280010346 0x18b40788b668073)) (q (w 0x195c0c082470e8e 0x1cba078c98914fe 0xe427581858cae 0x264405441a38e3a) (w 0xa2440241f18b4e 0x5ac01c81f10fae 0x5ae0d1800109d6 0x262442880b301cd)))) (q (q (q (w 0x3d404b88fe81cf 0x27640aa80b30642 0x282c3978289119e 0x1c740f382210206) (w 0x1f5a0f8c16b0072 0x190c2128663001e 0x1b8c154861b0ca6 0xe5c4d0422789b6)) (q (w 0x184430486030d6a 0x90408c8117049b 0x24c42648231048a 0x276418881570166) (w 0x79c1138289119e 0x194c30d86e30e3a 0x5ac0f882a909b6 0xe400085a709d6))) (q (q (w 0xa2e0c2871c83e3 0x2dc217ec3fd0e29 0xe1c45e8719134e 0x1bcc617839c8613) (w 0x3d421889e6862f 0x27a40458409091a 0xc2418b8787102e 0x1e543c785f10d22)) (q (w 0x7c425080390442 0x1182184c1a30002 0x260416d416582ca 0x2d9c4ec80b301ea) (w 0xaa436c8165062f 0x68c2768309084a 0x7c401c80010442 0x24c188860282cb))))) (q (q (q (q (w 0x68e193823103ca 0x144c28885770989 0xd942e885cf0a7e 0x102424684910862) (w 0xadc12282410e6a 0x1e3c0b381c7048e 0x1b64331878b0f2a 0x194c32184250dfa)) (q (w 0x322c11843098552 0xa244ec80b31262 0x5ac18481e7044e 0x7c40b282a90ca6) (w 0xe400085a709d6 0x6fc0148d248073 0x2d9c066862d0016 0x26241118c41127a))) (q (q (w 0xe4032416589da 0x5ae285896e8073 0x269c67688710919 0x280c51741f1961e) (w 0x22c45942238696 0x261c45682d3060e 0x10dc1b280b31456 0x5943c38889059e)) (q (w 0x88c3ca82750d3e 0xf8418a41658942 0x12f417883930d2a 0x25543c38889086e) (w 0x8843c4879502ca 0x1284111834b09d6 0x3c20b2c0010072 0x2e2078c2a90c36)))) (q (q (q (w 0x794049860302ba 0x4645b18231064e 0x194c32187c90f66 0x69a05cc1e70552) (w 0x67c304823100d6 0x71412089d90622 0x127414488cf0382 0x3c44aa80b90a56)) (q (w 0x1284111816503ce 0x1094331803909d6 0x4154861b0ca6 0x91405540f180ca) (w 0x18b43478825040a 0x2ae15486530c86 0x1e243ca88790f0d 0x11a40b580ea82cb))) (q (q (w 0x10dc1c981e7119e 0x255438e80b90e42 0x3c454b84a10446 0x5ae00082210072) (w 0xa244ec89d11189 0x1c740f380b902d6 0x2a5c250822312aa 0x88401c800101e2)) (q (w 0xe44c580011aca 0x163460240f18002 0x9a45a589050502 0x252453a81550ee2) (w 0x186c0c286a10a36 0x79c25084eb0552 0x5ae01c80010e3a 0x2d8c14281150c21))))))) (q (q (q (q (q (q (w 0xfd412383fd049e 0xaa432984250cc6 0x5ac172828a822b 0xe425080f109d6) (w 0x884276839b02d7 0x188c05e406580ca 0x202418880910126 0x2f6154861b0992)) (q (w 0x61619381eb0461 0x6fc5cd841b0d1d 0xd941b58551058a 0xd3c02b80550982) (w 0xb5c3fb862106ce 0x14c43c587850f2a 0x1a4434184250d4a 0x15626d86b904ea))) (q (q (w 0x2d8c0f2848b064d 0x1e943e481190fee 0x7946b9823080af 0x9040ae819f1652) (w 0x15c24e88cf0a56 0x190c212866303ce 0x1e220d3c2a90ca6 0x261418381a700aa)) (q (w 0x12840bb80f101a2 0x35ca02ac0650072 0x2764594823100d6 0x14ac120815d033e) (w 0x2e424e88cf0512 0x1094331871d03ce 0x5dc02a82a90ca6 0x15603280390942)))) (q (q (q (w 0x11f40d283511911 0x142c49880eb0462 0x5544ec85010166 0xc1c02b88cf0512) (w 0x1c740f380d1130a 0xaa432986430442 0x12840bb82750d06 0x15401c80f100ca)) (q (w 0x24405d869480af 0x218421b830f0126 0x1e143c3879502ca 0x45c53d88f880d7) (w 0x320c11882450482 0x55c4ec80b31262 0x79c05c88cf0512 0x884080805700d6))) (q (q (w 0x9d434882a90ca6 0x194250817700aa 0x70a02bc03901e2 0x15c3c4879916d6) (w 0x186c329822100aa 0x15607880650552 0x15e3c58d2d0f09 0x15600080551ac9)) (q (w 0x69c18380d11309 0x1c74250803902ee 0x612032c0f102d6 0x233c24e8311033e) (w 0x19405c82890a56 0x194c30d871d03ce 0x109415486630c86 0xe4250816b02ee))))) (q (q (q (q (w 0xc5a032c0011aca 0xb9438e822109da 0x19407884a1089e 0x1174000803900aa) (w 0x19601c800100aa 0xbd45e983a900bd 0x23c04980910812 0xb5c31085550726)) (q (w 0x1e1c43089e908ba 0x11e42d3878b0f0a 0x9d434f86910d06 0x8c2035c4db0d72) (w 0x194c6dc89310232 0x276405981e70552 0x1ac05c828908ba 0x3c425082e500ca))) (q (q (w 0x401c8055089e 0x2c2000c0011aca 0x189409c403987d2 0x297c47b85b480ab) (w 0xa1414182a280cb 0x194c27a868f16c6 0x85a035c1e70552 0x92412282410302)) (q (w 0x186c371865700d6 0x196415484db0cc6 0x1294275871d03ce 0x20b400540b18002) (w 0x43c4988a0b0c2e 0x92441f84c90206 0x1cb40f382a90ca6 0x27e205cc0b10e3a)))) (q (q (q (w 0x1324045893114d2 0x2ee31281e70492 0x22c4988a6910d1 0x6bc00c80b681e3) (w 0x1acc07887e50462 0x1ec41c98d61092e 0x12942758c2f0176 0x136c37182a90ca6)) (q (w 0x349c404401983ce 0x92426489310166 0x400c872d03ce 0x6638e80b90162) (w 0x2c6290802f0919 0x2e61a188590999 0x2a05dca0b10d1 0x240c16d41399136))) (q (q (w 0x19c40df82bc82bb 0x27543c741658cd6 0x620b5c0190f26 0xa145e0418188ce) (w 0x275c26d82450482 0x6043ea87111322 0x6400084a509d6 0x2c20b5c16b03ce)) (q (w 0x69454f40b1866e 0x2cc404826f0572 0x22c0488b6301ea 0x79c15484c90ca6) (w 0x640c2c71d0303 0x10ba0cfc24902d6 0x163c35141a7863e 0xa2433586530c36)))))) (q (q (q (w 0x18341cb85628387 0x8c43178117092e 0x55c49881050c12 0x202413483110166) (w 0x904329861b0dc6 0xaa426d82b7048a 0x67c3c981e70302 0x425284eb02d6)) (q (w 0x2dfc397416b8032 0xa1c5af419f8686 0xcc3ee81d30eba 0x1c7432c8663033e) (w 0x5ac00c80010442 0x74e1be8a00833f 0x1e246e485170b25 0x8c20f5c793142e))) (q (q (w 0x33d210bc093022e 0x85c306872d1946 0xa04134831102ae 0x157c1cb8571180a) (w 0x194c30d86e30ac6 0x129427582a909b6 0x640bb849303ce 0x884000816b03d6)) (w 0x447 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,129208052826167),(1,74962256289203565623631904),(7,18582182966027898591056137637457220255980101790825381473148961),(9,517972787932028935),(12,9150643508734669021230),(14,139104395567159),(17,114363102478471),(21,57495885442121480643095486070796730374),(22,65289816583986525561307271),(23,1139532212229529633),(25,96723215973954749532069920),(26,63228496027733),(28,36574249253899980145016864),(29,307043890308155370335036063782),(30,58830448975883),(31,76170591758937146599866416),(33,1035928528602734689),(37,8634112168222302584878),(38,14161666199),(40,74961924054142260064706606),(42,10537345070),(43,886434588963856399784307253295),(44,9597706286),(46,8486434621845811585070),(47,258938448241298791826545500775206501218662569782427654),(49,113809051148334),(50,72543814300120751295701024),(51,927820147581829167),(53,34760380715454793553133600),(57,963221926042033300959301853199),(60,116560246309013),(61,932325396812218414),(64,9150666050926625734753),(65,9003029042994028437618),(67,596751179531057169777483210888),(70,31132053730108714426687526),(74,76473708761179823164465352),(78,626464157661498782070537773102),(84,38219077714048012317306156210920480800),(85,3800295021801973866528),(86,65289410679054060817121415),(88,9335110970914791907361),(90,9150566931048664883227),(91,1824007880823758854),(92,5132046388158102042517805734486048),(93,86322065907758),(94,27203044816361169608917020),(95,990878239953150092),(96,86321730248750),(99,103371644007129452095668246),(100,8080516178031825715357),(104,129207314243699),(109,132506923425997),(110,940939006552516691557272002589),(111,8633913987295756763182),(113,563003281882980378),(114,1117019163707097185),(115,7637469992912186359841),(116,66801121486524786490392710),(117,68726725247035),(118,127248593081348227166822422),(119,12987489698378708353056),(120,10536468503),(126,1441218405171699737),(127,5756041752415788449825),(129,15033630753),(130,222104838832168),(132,76473708761182570667728943),(137,31131758528153741401669642),(138,2332732149387843675983545589039129),(141,1139534413333717165),(143,1139539363686473843),(144,411099983824577139094696388581190034382892),(145,100616656707630),(146,792727004248072238),(147,1040434329803448366),(148,824256599686324359),(149,71032730817071915744944174),(150,824250549150687278),(151,9335065897532974891040),(152,623996741244247920398138277935),(153,9335043393282626437235),(155,60150082125198666234387639801284591648),(156,84672664125574),(157,1139547611097399374),(158,4036870463135221778425839948962500056539578400),(161,1058448727105191982),(162,132506252320925),(165,3467930593980750763121010901363451823384879151),(166,136343468826656),(167,4026990640),(168,2121162419362078466670982695278848389797188182565953134610),(169,623996742093032377855052742828),(173,13355924648405873598509),(174,1085491219952533537),(177,13355924648407215857675),(178,130870462994668978352611374),(179,53175408126124311449108911534423597103),(180,8892366574258851520558),(181,9150666053675605975095),(183,102815813951534),(184,4612208499212188868637),(185,1062978719373680686),(187,9335137998015013797935),(188,8634062609383940841519),(189,1053936882281431087),(192,4243016880121228681249),(194,6862706740167117758497),(195,2914819777767921565711),(196,911161350079068966706804547616),(197,7464521014881514695097006663639097),(198,626470506330021851826008735920),(199,594280738806770214743078035488),(200,563012083009683516),(202,544997684231807032),(203,981870487184015392),(204,1035947768780881999),(206,1053956124741550126),(207,9150643508734669021216),(209,52178487129268999821942292357006614566),(211,8670956116771672834163),(212,1360113478899417102),(213,1360113478899384334),(214,91282754872004453815599118),(215,5503500310),(216,4746653355894327899029280745971734),(217,1139544861982556253),(218,139103053217825),(219,544997683828809760),(220,842273195205484590),(221,1035927973074952234),(222,9298167905238253314080),(225,130870832177248432049020975),(229,307045703955184263449752821792),(230,623992506203507665308861448224),(231,72544035606949261717733408),(232,702645112874147868),(233,626472622171607639257175187503),(234,1121528814138679501),(235,299615645461810701747874029590),(240,4612203991212367454255),(241,4612231017211802509372),(242,1396148323769171987),(245,614091105937159020984558051386),(246,34456525915544702910005266),(248,1121522766153736399),(249,102816485367922),(251,8080520683831348519046),(252,102816350888050),(253,819754100241612915),(254,33853797224876791600390188),(255,508960090314203165),(256,72544035498868365467181078),(259,136351656902713),(262,102816753819818),(263,126457729998987),(264,136355885326525),(265,6125901788082387373775800200724527),(266,8892371074009248358446),(267,1396146124410445831),(268,127005002620974),(269,1008919576429928526),(270,5132063720829809803322679857987740),(271,1585333595798110240),(273,76473708734154925455335479),(274,4464580488582973030422),(277,1396146674501828646),(278,136345952059424),(279,1396146674501730326),(280,1396146124410372118),(281,74962256262181962155409440),(283,7261716727097430491967127309467727),(284,1837517581872365639),(289,15034081313),(294,61479127544630896919487209633535311878),(300,8855274856800871374880),(301,1396182408629633049),(302,1135043460572610649),(303,12987642858157554401312),(304,70730204160229230425260170),(306,188431),(307,45338518530570396226674715),(308,1414163272303001642),(309,96723400635048071581335584),(310,1414163272302936090),(311,517946396431958042),(314,428),(315,8080367511959618453526),(326,940939013525403961419945697309),(331,1085468126920122414),(334,139104932995297),(336,5111474265824213020057965588496416),(338,76473708761182573151199346),(340,432),(341,53332220182560),(342,240187873967636276871535149062),(343,11585118260682304167978),(344,1441218405239021600),(345,824256598410469415),(350,175925887434800),(351,175925887434784),(352,175925887369248),(353,1441214006856851488),(356,222656742391880),(362,100948663623589305692340238),(364,1058448728715903022),(365,10470228001),(366,31243165785979975715852341856876812216237648445487),(367,1058448727910498350),(368,479158783581195780647959141068336834289696),(370,9335137998015014060238),(371,579425459663898580503449682054),(373,103371644061222677013790742),(374,113652235457531251960594505),(377,37783396479479487960375343),(379,986402131404865678),(381,9150670557827942711495),(382,83566910693408),(383,14698537099),(386,6789158507985220305030),(392,1414163272303001611),(393,6936818046562150465651),(395,623978000606449449777618149409),(396,37783359595007339110293536),(397,71032878418059848691335303),(398,276899940642670960994690248978943539500857620267720736),(400,8486322022506594091054),(403,117276946601783268303298598),(407,1630361895557537869),(412,792357796619945124310748626976),(413,33853944816850376856010792),(414,1585390228163231776),(416,1139531665762771132),(417,96723400707168341942788128),(420,623996742093036881457364721820),(422,31132791689943105130586126),(425,8855274910680699306016),(426,15053047625036465766440),(427,70730462468694406227099762),(428,1085496168493621455),(429,32703909357245053949453923665505833452152568602671),(431,2821381867769849424746181357427188456946933792),(438,544997682620997665),(440,15200626076826045120544),(441,467997858884264295008499187759),(442,594281949503914148650256588912),(444,76171477301746171789574232),(449,1008927826593300680),(453,8634008573885799260206),(455,138542424981536),(456,481935193277063238),(458,123709622419609),(460,842273747645841542),(463,60150082125198666234387637052639764520),(464,9003069574291767058546),(465,1085484072321990798),(466,116562393710707),(467,9187564032779678744752),(469,1139527816330846322),(473,129205167079563),(475,8855450581309045489779),(476,9335156013512968044752),(477,15772434571),(478,34349213746028490758762490914143834482128923754528),(479,856722215075089790353680367642),(481,9335115471219240378523),(482,9150593986733705986141),(483,75263749811297729922900116),(484,113809789468807),(487,13651108587333000847410),(489,13892796551),(491,188022394601542),(492,9150404799258694139926),(493,123709018464398),(494,188021991850006),(505,309521584070644009649404862496),(507,13356005718149585920045),(508,9150684067525970772082),(509,100615649837190),(510,32989040082969),(511,1116992773347541015),(513,139103322177693),(514,139104395993304),(515,8633913992795328397358),(517,136903761952921),(518,74961665939322517894856736),(519,9335169526511544574109),(522,1558296054712647754),(523,1558308699163549722),(524,4612167936026800947247),(526,8633913987296629211182),(527,8486322022507198136366),(529,1139543212648259791),(530,413),(531,8080651302515938771098),(534,990912328102002771),(535,986399379404505203),(538,69521278336098901424799769),(542,11437526317883374034969),(544,4575283464424284102703),(546,136351656050720),(547,53332488683552),(549,113809789436038),(550,927842139089559599),(551,136905372737755),(554,1139540462795399282),(555,9335169526510470668403),(558,136905372737693),(559,7600896313666168094752),(560,136904298856605),(562,8634112156672665083962),(563,1080930434713772064),(564,563003285842837578),(566,9335137998015013806219),(567,12987642871347533324320),(568,12987052816778052313120),(569,100953940049995798590119950),(570,12765628834750780792858),(571,4243233078743476396079),(575,856730678146176996341057290266),(576,569508637734118009074925101103),(577,1585320401323098144),(578,9297978734806208741408),(579,1441220603993653277),(580,136343133224992),(589,132506252337198),(590,1441220604195176480),(592,15436898419),(595,62481221061005004897964556338986418231),(599,4464575969588639359023),(604,70730204160208885702017159),(606,563003285842886688),(612,30790016974870),(617,66524144877593),(619,66528238829624),(620,508960090381549647),(621,420),(622,108203325485551235583762511),(623,503677388511116232134092336718140674596908),(624,792356586808438597562869219360),(625,13208413754460270616614),(626,416),(628,8634112154473641828406),(630,1058472368484212782),(633,33617359029588504224500600326630740177600091987996),(634,4026990624),(636,1058459724167700526),(639,74961665642067901669072952),(644,1058470170803527819),(647,1139532216457232412),(650,8670811987839701573747),(651,9335137998007966638136),(652,1116992773347049504),(654,931007081019835655304376189044),(656,9335110970919087186035),(659,424),(660,66526963695648),(661,68723436552224),(662,623996742093032377857737351310),(663,9298240006267967332398),(665,1058448726903808046),(666,4612194978517769216032),(667,481935743771099215),(668,9298244509318174744777),(669,7464223873909382567510261274902572),(672,96722330548270654896406560),(673,15436734603),(675,72846488431799447536992288),(678,842273747041992855),(679,596749967690404270428586991648),(682,517970588104065103),(683,309521281765379585857793982512),(685,7261870236191087621675607182925846),(688,1441220608355901472),(690,16443531378),(691,1103502317779632242),(692,16443138162),(693,134705409581170),(694,124808731189362),(695,68312389427989571186147442),(703,309521281802300122541280624689),(705,921139219441970303187357696050),(707,9335156015710917484658),(708,139104664068210),(709,59485386977857125768472550465236992038),(712,9335137989766931775669),(713,76171477058551791911370810),(714,517972787932479526),(715,63779392733266),(716,13651153631026661310514),(719,1892466),(720,67705454253616972100272153),(722,136354878374003),(725,9335169526510873321587),(727,8356649896469834682729152777682976),(728,1693419988130267192),(729,1693419988130136120),(730,53332488618016),(731,481918149437284378),(733,927825094242844729),(735,747805852612901954708832616486),(736,1558357079218675738),(739,911200040096166724809433808943),(741,76473450479735144071774322),(742,12415533088),(743,1711436585662906428),(744,1711436585126035516),(746,12618090917005437296662),(747,62129386946608),(754,67706708771828323725033504),(755,12765845015779298992207),(756,1139547610761928917),(757,981870490875019297),(758,563016481593065532),(759,132503030833198),(761,623994323614131779297501519904),(762,986391132329042035),(764,103372308143979643743551510),(765,463901001343385614),(767,11806479219253095694365),(768,84672664100910),(769,213856219643910),(770,1035941727305842822),(771,886432775574753179074023579695),(772,213308745809960),(773,544988887132012576),(774,222652312666118),(776,224853617901608),(777,120408805294214),(778,1058466322848104595),(779,129203757473838),(780,563012083009585200),(781,3547451),(782,8634008574435555172495),(783,9298194897142962077738),(784,13208337187767436369967),(786,10537230382),(787,12683968544),(788,5755947167478973161532),(789,220455571390504),(790,4026925088),(791,3187043),(792,9335106467318923386994),(793,3186983),(794,164380478373928),(795,1139544862318362829),(797,2213825487468602064910),(798,4464621025927287398432),(799,102816417931310),(800,16911933499),(801,3547439),(803,205064556347464),(804,3383607),(805,14698127495),(806,3449143),(809,3547447),(810,940910601039015841510602686524),(812,3383355),(813,70730646931628243549503534),(814,8634112168222302503083),(815,14020088512500852293692),(816,130307833077937),(818,113809722327178),(819,914293953456300074),(821,3547457),(822,26391433527334),(823,3099395317538511470598),(825,61151627521332319459823603763085172768),(826,517290348698313165347014245000251636678708),(827,1058470170803527726),(829,66527433523256),(830,36574175471417938279792654),(831,8633913992795328143406),(832,3481935),(833,3514703),(835,856725237611053849034976133146),(836,11807033199947459985440),(837,50583642456090),(839,3758489632),(840,3514711),(841,11142887295272188502030),(842,63228093358106),(843,1441214007192518703),(844,3416411),(846,11142887365091109683214),(847,3514715),(849,1441220604195176496),(851,14698381499),(852,1121499673859096746),(854,13577744957100388048943),(856,563013732679901244),(859,3383655),(860,3449191),(861,11806974655894640771104),(866,9298240005718076661856),(867,1630433364417462346),(868,747786514375157185341655736334),(869,1139547609620979900),(870,1080963976328511511),(872,139104395993307),(874,106394143082204136831983648),(875,8670866033783203774510),(877,3481969),(878,134702725243050),(879,6491148554827686996450446789574682),(880,481941791085035599),(881,3449203),(882,792727003308638254),(883,9335137998013873062076),(884,9150404801462079545376),(887,106394770402078996684349472),(889,14698094638),(890,33853797224871843798065199),(891,8264979062936450842656),(892,623996742093032377856596467912),(893,63145348291008882482235116636753846296),(896,8634112174262502154254),(898,106394622720056504598609952),(899,66528171450393),(900,41875550185333850068399038789860319264),(901,76473708761182573487063239),(902,96723216208173269390852128),(903,1441184320109936669),(904,62126165450784),(905,131945153814560),(917,9335065914029139451950),(929,626472622171607639805521715247),(932,3948067145969863876622),(934,8634112174264918368306),(938,83571004375072),(941,9262120979),(945,1117005967486820430),(946,940948080690412007721328410677),(947,138553095626845),(948,10469253145),(949,96723363809133159824875552),(950,91277847448039477437923375),(951,614091105900292572028834799814),(968,139103322112200),(983,1139531660124225561),(994,1008927827197239452),(998,97318255845422),(1001,123709018407069),(1004,83016886444082),(1007,1116992773346951200),(1009,792357796619918102712984354848),(1010,4243016879569996300310),(1011,36573880323514957748928556),(1012,9150621011627119288416),(1013,63228026224662),(1015,129207382007947),(1016,9335137990317962666160),(1017,11585037196439035723821),(1018,7342858740377850935391221648416815),(1019,56630151036942),(1020,1135020366264647741),(1021,8671005656369452859438),(1022,1116994972370288697),(1023,70730646787462470421659686),(1024,12617998490),(1025,1441214007192444960),(1026,131945422250016),(1027,11878760480),(1030,128658296430691),(1031,3481959),(1032,114905475416096),(1033,1139531116342124698),(1034,70729060223369592003510319),(1035,69521278336101100447809558),(1036,132506251927705),(1037,12987070831177367224352),(1038,93469629595694),(1039,10201538617),(1040,846825948758500339643409096726),(1041,12684034080),(1042,11142297321521979711530),(1043,1441214006924009504),(1044,8855419025868775497821),(1045,120406792028294),(1047,1085460428459401262),(1048,69520872489714884996612142),(1049,12282028078),(1050,129756331122735),(1051,11142315338119512449038),(1052,4868357695575536308212293714706464),(1054,71031291678273249297186862),(1055,1396182408629731366),(1056,100065894138002),(1057,950359589014364275),(1059,7490080713748104462364),(1061,1139543212648317130),(1062,123709018415257),(1063,132506252411087),(1064,13892796462),(1065,886420685468344603951462367311),(1066,34456525915544702910005271),(1067,3514721),(1069,9187577554574884929689),(1070,1085491220086915229),(1071,12987016787981637378080),(1073,9335174029561348718773),(1074,1139540460647653546),(1075,76473708761182573486997692),(1076,10537361542),(1077,3099395317540793450536),(1081,139103322103961),(1082,139103322218696),(1083,3481903),(1085,1139534415481421978),(1086,123155571171361),(1088,100065759912075),(1090,123159195099169),(1091,463901001410535438),(1093,1117015865104736310),(1094,4243016879570600337430),(1095,842273747042099354),(1096,1117015865104793657),(1097,13893066891),(1098,1085495068377948360),(1099,8633923006042299793455),(1100,10335903790),(1102,12550611091),(1103,680124364347875382),(1104,120409073827982),(1105,36271648864110448331882540),(1106,10847144921538958262311),(1107,12550627462),(1109,102814404665390),(1110,113809789468718),(1111,9334597490184164933664),(1112,436892599731879950),(1114,297139765346468063436345835552),(1117,61479127544630898358373785825699840010),(1119,30239925518358),(1120,1035947768780996691),(1121,106394770266968805148852256),(1122,569520124632220564321810636822),(1123,1035930179346415677),(1124,1135035759427665981),(1125,13208413754460270542886),(1126,8634112177563386011744),(1127,68723436568618),(1128,856725237389638863760793190426),(1129,9150670557827942449320),(1130,62871780418786778531545202),(1131,9150422813661230219319),(1132,1135030266030686301),(1133,1396198901371297830),(1134,71637525817823699488276651),(1135,1040445877024571527),(1136,6936818044912748806259),(1137,8634058125027579084846),(1138,8634058125027579117706),(1139,9298244509318241452204),(1140,70730646945145091490701512),(1141,623996742093032377854448730280),(1142,1396207697397170198),(1143,8634062630277010899082),(1144,11476877451),(1145,846779546565034131),(1146,101716705247279),(1148,8486484158686758821927),(1149,7505118023555179703296150748282930),(1150,69521499588894111385903146),(1151,9799065646),(1152,17833759015864003459235846),(1153,132506252435609),(1156,8633918497493259206703),(1157,12282159242),(1158,76169189527141825707958298),(1159,1918659564040838266886),(1160,32340684347767820887670790),(1161,114363102052491),(1162,871585959134137421902708686880),(1163,12013748371),(1164,1035947774888009816),(1165,14698127502),(1166,114363102060679),(1167,13651153631026661179442),(1168,132506252337328),(1169,103916399558813),(1170,136349642858551),(1171,14020088512500852424763),(1172,120960977617083),(1173,1261583),(1174,132505379938511),(1175,32438814507037),(1176,1261591),(1177,128657558978707),(1178,13355827335),(1179,13208332681418425950255),(1180,72844274430684240670031904),(1181,129207784136843),(1184,66524144861216),(1185,8486511163791781781575),(1186,940939007696232841825919655969),(1187,931005871429744086342015844406),(1188,1139543212648317098),(1189,1058448728581586990),(1190,562982392705581081),(1191,139104597278781),(1192,981868287690743863),(1193,1139544862318485724),(1194,8670987648569691291695),(1195,614090803668837668371406192737),(1196,2040035),(1197,15235211379),(1198,1859767),(1199,63145348137484368047270409698361688097),(1200,1117027412326383731),(1201,481918149437308975),(1202,3481963),(1204,130303738888238),(1205,14698127510),(1206,93469830922286),(1209,436899197539844125),(1210,3416427),(1211,134704335569011),(1212,9335038901779036323954),(1213,1103481976277581939),(1214,1053958323831988271),(1215,84122774093958),(1217,13355960682153647882282),(1218,8670987639222432776239),(1219,114363102478382),(1220,13892706350),(1222,932338592495231022),(1223,13892788359),(1224,563012079788089376),(1225,16106528815),(1226,1396207697464320022),(1227,224306882355276),(1228,113810661916807),(1229,103371643899063401802514511),(1230,13577366650333239574576),(1231,1117016416606290072),(1233,9150670557827942711496),(1234,1080987620392681676),(1237,767597784620625276638343913519),(1238,136353468391456),(1239,11806479223651947511833),(1240,14697979950),(1241,563008781253206042),(1242,8855446074953323741216),(1244,6899902023371278147630),(1245,132506252378321),(1246,15101264077),(1247,136354543018136),(1248,71032878386531350281797747),(1249,842273747041992818),(1250,12987624804168506245152),(1251,15101296841),(1253,8486186851289478258712),(1254,1139539913039519898),(1255,1085491219147604110),(1256,221207),(1257,53330273763357),(1258,544997681010171936),(1259,62126433886240),(1260,517946946456313882),(1261,6368825186185023938097789209231366),(1263,9298244504365405536280),(1264,6937153599133337569513121891631159),(1265,8634067138824709456076),(1266,129208052998283),(1269,120409141239986),(1271,7342856270845887814182767992504394),(1275,623996741465770981068261556284),(1277,103371644061172647422713878),(1280,76473708761182572009906223),(1282,13577312604388663763017),(1283,76473192009122788559372335),(1284,106394770402113081544810528),(1285,10268762158),(1286,1540297597712261145),(1287,7343088965789655503642497999257626),(1288,9335169526511208603694),(1289,103366643761299),(1290,9298212941231439978587),(1291,1116994974383554617),(1292,71032730812578761746235438),(1293,1035942277397692616),(1294,13577312604388260962351),(1295,74962293209700666021568558),(1296,8486322025807008301102),(1297,1360149213027319846),(1298,9335106458522226229425),(1299,132506252345520),(1300,1058466323049701515),(1301,114363102445614),(1302,131955691233486),(1303,9335174030111171772494),(1304,936862532081082414),(1307,9335137998014611324975),(1309,98416425255046),(1310,8634062628076712517679),(1311,15033663521),(1312,70730646931628240596418606),(1313,8080516174183534911534),(1314,224858516987944),(1315,1053936882281472047),(1316,842274297670164526),(1317,97318256050223),(1318,8670951612624504545326),(1319,1139543212648169641),(1320,16980074653),(1321,8634112168221362970671),(1322,981886983818403975),(1323,12766061198457352970266),(1324,132502762119214),(1325,129205234262155),(1326,986391135013363758),(1327,131956429406289),(1328,129207784521837),(1329,72844680538322124657705006),(1330,932341891030114350),(1331,6936818029516498550830),(1332,10067435566),(1334,15101296721),(1335,111225787599529900205940815),(1336,916146359718113031114648567858),(1337,70730241049187936204046451),(1339,1040424982209970222),(1340,1139543212648005808),(1342,9335169523761758806131),(1344,132506990485703),(1347,136354877825079),(1348,139104932864207),(1349,188031051546646),(1350,1630361895557636173),(1351,198465338834984),(1352,123155369844769),(1353,12986944727088460570656),(1356,132506990739537),(1357,6899902032168378056819),(1361,3506223),(1362,132506252443860),(1365,16912711741),(1368,70730241049186286936604787),(1369,104576326629737570018746397),(1370,65289816507438526236926088),(1371,7504798598752878679705123849388081),(1373,139100906021032),(1374,139104395993295),(1377,1441220604195110944),(1379,188029843734550),(1380,6936818045460759527558),(1384,842273747646120104),(1387,1058448728111824942),(1388,4612231016110881308731),(1390,481917599077490714),(1393,8634062628076712550547),(1394,1540284403572727833),(1396,9334894774494520754291),(1398,1013424829015400495),(1399,9335169526511544565977),(1400,224857711607857),(1401,13208413748962376736809),(1402,1585333595798208544),(1403,986399381619105906),(1404,9334894775044209459368),(1405,1139543212648243404),(1407,842266599142613106),(1409,139103322112157),(1410,626472622134709627167352127603),(1411,106394622747098993755029536),(1414,139104932864208),(1417,136904298848413),(1420,12282175630),(1421,8634058125027579355278),(1422,1117024661197946937),(1426,213308745850927),(1428,222104838873135),(1429,100616522227758),(1430,102816485294234),(1433,120406792102030),(1434,1558308699096301594),(1436,846779544618819726),(1437,12550643854),(1440,8670987648019868237962),(1442,109413622153383),(1444,1049465169229701254),(1445,132503030800430),(1447,1085481323207401670),(1450,1135011021960085660),(1451,995415378242396298),(1455,11807033199941285961760),(1456,1499250),(1457,11437499272096421175334),(1459,138550948626493),(1460,139102919409821),(1461,8486511180284925698087),(1465,127007553347719),(1467,1053963823470960778),(1470,126458401448070),(1471,11806479223651947700256),(1473,129207784546474),(1475,1008892086827352125),(1476,12550643862),(1477,9298275974030614200352),(1478,120409074057386),(1483,102815948431406),(1484,492770742851743850281249112283767907377248),(1485,1540287703315791951),(1486,123160000315425),(1488,113811735658631),(1489,102814606057614),(1491,1035941725024346262),(1492,986399381686542483),(1493,8670951612624236003466),(1495,126451555590243),(1501,1008891537675518010),(1502,1135033560404377661),(1505,1053944578930204827),(1507,120409141239978),(1509,5111736710019457214804648511569964),(1510,138546586230899),(1511,13651644583316340760626),(1513,9298172442927037055132),(1515,9335151511563211866284),(1518,9298240006267967348906),(1525,1035951069798907993),(1527,1139540462124204220),(1528,11142914343258969989134),(1530,12987016787981905813536),(1537,1085491220020134100),(1538,1139544862318485692),(1540,109412029908202684592807978),(1541,13355929156955920621615),(1542,15053101674829869383732),(1547,70730646877534465519370282),(1548,136354475475033),(1549,927825092632322126),(1550,1053965468308422745),(1552,1117015867520663641),(1553,132506252288153),(1555,8634058125027780444298),(1556,9298280541963685331113),(1558,7261682063565781206096727329161263),(1559,15101288605),(1561,990463861641951598581708652594),(1562,121510599188622),(1564,128657693171867),(1565,120410617364573),(1568,1058466322848104590),(1569,4243233054552609906714),(1570,1693419987324903479),(1571,9597673518),(1573,1035911485299933273),(1575,12282208403),(1576,579425459663898580501503492230),(1577,1139531666031222972),(1579,96768432914478),(1580,9298276032309361516649),(1584,12282183833),(1585,132505044328583),(1589,100615649910926),(1590,103371422700243763445039126),(1592,103366643605651),(1594,1121528813467541680),(1599,12618117945200270843926),(1601,11437499272096421175318),(1602,1139513522210095258),(1605,126447528566823),(1606,126456051392551),(1609,8633913996085943459883),(1613,1630433370859986986),(1614,9150620988537844391975),(1631,12617998493),(1636,8892389113150192607367),(1638,37782510950181812616658984),(1650,136189122091238943172161781766),(1663,37782510950181812616699951),(1664,129206173704365),(1671,15975555966604409176111),(1673,7261399777570449922909246547361830),(1677,1116992773615460380),(1679,9298001285247925452954),(1681,129205167022126),(1682,96768164479022),(1683,10469482555),(1684,96768433111086),(1689,16644489273),(1693,842267148361449518),(1694,12215058489),(1695,10200997911),(1699,16643465271),(1706,995412625906122888),(1709,1117005969499996217),(1710,1139540462795194525),(1711,109411734719758510718410799),(1712,13651108582384392953911),(1714,2039922),(1720,108203104088588605979025455),(1722,9150639005135377129515),(1723,8855491099955487432747),(1725,9150422813660022513722),(1727,9298275989428407902297),(1730,9298240005716868702286),(1741,100615851163782),(1742,113809789468811),(1744,9150666048179390709912),(1745,13893034119),(1750,1085491220020142233),(1753,1504317181419708430),(1756,8486484144393913065499),(1758,1008908579233275962),(1762,128650578813027),(1763,1117024664016519257),(1764,1117015865373171770)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x932113c2490301 0x914120831102ae 0x1f740c08289119e 0x186c3718217044e) (w 0x13ac15484db0ca6 0x8840f5822303ce 0x5ac00c8001094a 0x257c3c34157833e)) (q (w 0x206405886fd0d3e 0x235c21282751206 0x55c0cf879302d6 0x240c40c80b483d7) (w 0x60449282491202 0x641548653042e 0x79c0ab819f02d6 0x2bec202401983d6))) (q (q (w 0x167c00040b58b56 0x33445640198032 0x55e05987e4819b 0x6000859b0031) (w 0x276200cca051999 0x5ae05980c51a4e 0x43c118808b115a 0xaa432982ff01be)) (q (w 0x67e4c481e70002 0x2cc456802705cd 0x196c0aa8b1b04de 0x8844c4819f03d7) (w 0x19cc3e0419f8002 0x1edc3e587cf0f3a 0x88e21286d90d4a 0x158c1c4816b0851)))) (q (q (q (w 0x5ae0f384db0dc6 0x1382113c18f0f8d 0x5ac2188459136a 0x8841118227092a) (w 0x67c2e284250cc6 0x320a126c0010e3a 0x1bac2c183cd0412 0x111c19782f10592)) (q (w 0x5ac1d784310b6a 0xaa432985630abe 0x1b8c0f384e512ea 0x2ebc2d385c509b6) (w 0x24bc1208ab68413 0x5ac22c850f0a82 0x1c9c10487b9119a 0x1094331824d0b4e))) (q (q (w 0x426d86e303ce 0x243a0b5c71d0b8a 0x47403781c90506 0x2d8c641868f09ea) (w 0x198c16182a90ca6 0x6dc4ab406f884a 0x11c40ad886a823b 0x20e43cf8af30aea)) (q (w 0x26d4546811d0faa 0x25d435c84250d4a 0x157c2b183af09ca 0x1b8c1108227092a) (w 0x1ba08ec1e709b6 0x22443dc879902c6 0x89c24a8563023a 0x136c37182210446))))) (q (q (q (q (w 0x4760f384e512ea 0x7fc39f80550ead 0x1e743e087ab022a 0x29c20adc7b70f96) (w 0x191a0dbc4db0dc6 0x1bc120858307ce 0x217c5fa8163151a 0x158c2af83af036e)) (q (w 0x25d421286a5092a 0x136c37181e709ca 0x10cc11c41b78b4e 0x2fd45788a930722) (w 0x16bc3d4824106de 0x6dc03581cf0f36 0x56c2d384250d4a 0x1ae418e87c2836f))) (q (q (w 0x136c37184e512ea 0x1ed41e787a683ff 0x169c0ad81ff036e 0x17140cf816b023a) (w 0x79c00084db0dc6 0x314486411d8e3a 0x22c476415b8166 0x262417f88ad01be)) (q (w 0x10c421640df8002 0x1cb20b5c563060e 0x351c3978227094e 0x194c21286f10442) (w 0x6de26d86e30552 0x10943528c3b17e9 0x1b8c24a85630712 0x620ffc1e709b6)))) (q (q (q (w 0xfdc28685350af2 0x12542af81ff0f4a 0x79c27289750db2 0x198c16184db0dc6) (w 0x7244514019884a 0x1f242d7824114de 0x6403581cf0f36 0x169c0e684250db2)) (q (w 0x1f5c09e88388033 0x198c0db80190f86 0x7342728975084a 0x56c154865301be) (w 0x1c74000811d03ce 0x27bc0b580ea8033 0x6436287bf119a 0x25d426d86e302b6))) (q (q (w 0x1c740f3800109ca 0x26240f54019823a 0x6438e80010442 0x45402a874681d7) (w 0x1f243d287b30e12 0x14d208ac001039a 0x6407581150ece 0x3ac2f9871d023a)) (q (w 0x7345cc811d0032 0x1c7408e801901d6 0x6600084e512ea 0x3ae49988ff1739) (w 0x3e407b808b02ad 0x14c52f8472822b 0x9d43418a71022a 0x3ac0f384db0dc6)))))) (q (q (q (q (q (w 0x88400c871d0096 0x440640198002 0x476123873c81d7 0x1b8c22880eb11f5) (w 0x79c00c800109b6 0x253438a40eb8e3a 0x194c0ad80de827b 0x3ac38e81e70552)) (q (w 0x18044d8882a81bf 0x58c123806e82af 0x13944ba87a50e8e 0x136c37184950ac6) (w 0x1c940ab813d03ce 0x3ac06f815b039a 0x1d0206fc71d0002 0x37c3eb894d02ae))) (q (q (w 0x37e38e80eb02b6 0x1c9a075c19f0e39 0xac4396413d8002 0xf3c11b8a7082af) (w 0x1b8c35c8221044e 0x5ae0f3800109b6 0x8fc4a884c110b5 0x58c16b806f095a)) (q (w 0x157c2b88a71079e 0x1b8c35c84950ac6 0x79c272897509b6 0x2304218853680df) (w 0x91c39e8409091a 0x1bc035879b0f52 0x1c74075813d02d6 0xdd4000801901be)))) (q (q (q (w 0x1be000822101be 0x1ffa06fc0e70e39 0x1e1416b83cf0452 0x1e2c3c68787102e) (w 0x79c5e740e78002 0x1b8c08f80df01ce 0x1bc00c800109b6 0x320c0ad89308033)) (q (w 0xaa43298d4701cf 0x1cba075c0190e3a 0xaec12087270aae 0x3d404587291906) (w 0x194c07585a702b6 0x1bc00c871d0552 0x1c740f38bcf0002 0x6600084db0dc6))) (q (q (w 0x244431581e91865 0x288c0c1801300df 0x131c4018241035a 0x1e3c12c81190986) (w 0x1e2c2328c2d0f1a 0x190c21286630442 0x136c37186b90552 0x1f2a075c0190002)) (q (w 0x1f2c4ea80190152 0x2d8a054c0010032 0x258c08c876d056a 0x357447c415b83ce) (w 0x41408b850b016e 0x1c441618a230a76 0x1f0c0c788c7038e 0xa04141828502b6))))) (q (q (q (q (w 0x2a40af8c4312c6 0x198c11080eb03ce 0x194c32184250db2 0x2a62e280190552) (w 0x24442b182030b2d 0x24c0488a2307aa 0x6c408c8937098e 0x1194616878d0f1e)) (q (w 0xaa432182210f16 0x426d86e30d72 0x9240b340eb8032 0x198c3e587c1001e) (w 0x186c3298643084a 0x426d86e30552 0x2a407585c50032 0x310c4e8888c801f))) (q (q (w 0x3c0b3c15f02c7 0x3e00c80a901d6 0x79c0af815b0c3d 0xa2408c81a28153) (w 0x2a43e887c10386 0x3c075815b83ce 0x190c329861b0032 0x1d72007c0010552)) (q (w 0x534492828700aa 0x66252806b0492 0x3ae007871d0b36 0x23fc0b5c87d0205) (w 0x24427788ba831f 0x9bc3f28b350082 0x1b8c6b082750d3e 0x4e41ec404189b6)))) (q (q (q (w 0x1c8402080b31262 0x166c020c1e70442 0x311c02c818f023e 0x1294000871d022a) (w 0x1cb209cc0eb001e 0x63c08a419f83c6 0x1020d6c71d0347 0x3c2528d4701ce)) (q (w 0x311c02c82a90ca6 0x4e438e80eb022a 0x285a073c00f0b36 0x198c3c788270b36) (w 0x39c0078221084a 0x1f2c0e3870c81d7 0x71c49588368273 0x1f520d8c2a90c86))) (q (q (w 0x310c05981b108ce 0x109433182210272 0x1b2c1d288128273 0x3c2cd81388363) (w 0x3e073800101d6 0xa0c142809119c9 0x258c01b888d1446 0x1c9c349815f1886)) (q (w 0x194c0f382170c86 0xde0e380010552 0xdc3e58d7702c5 0x3c00080e70e3a) (w 0x107201bcd65001f 0x3ae04580e7932a 0x1c9409cc4c30395 0x1c742e2872d02c7))))))) (q (q (q (q (q (q (w 0x1f9a0dbc729001e 0x39a0e4c335076a 0x415486530492 0x63c07b80f90116) (w 0x6ca073c1b70e5a 0xa0450e84d90a16 0x135c34b857105ba 0x84c62283e90492)) (q (w 0x3c11081c711fa 0x1bc436c86630b8a 0x1a441548643084a 0x1c74073815f04ea) (w 0x1db20d9c0010e4e 0x1f0c3ea84af0572 0x6dc39380e70366 0x438e82a90c86))) (q (q (w 0x6ce43480f681cf 0xdc007859f01cd 0x127462c81ca81cf 0xce40078d470e5a) (w 0x1c7411084250cc6 0x3c2cf80e7036f 0x3e407580f68397 0x194c6a381cf831e)) (q (w 0x72e00081cb0552 0x1f220e7c001039d 0x1cb40ca81c70832 0x1f5c17987d4832b) (w 0x6566a3871d032a 0x6543dc87e90b8d 0x72c21286d90e4e 0x3c2cf800101ce)))) (q (q (q (w 0x72e073872e832b 0x1ca42d383190e4d 0x1c740e5800f032a 0x264c20c41eb8002) (w 0x8263eb87cb03ff 0x2f2109c0550ebd 0x186415d857f03ba 0x14340c8847d086e)) (q (w 0x84c39482890202 0x1c8c39381010206 0x40608b822e817b 0x2f439381ff0395) (w 0x3c38e81950b4e 0x2f60f5800101ce 0xe541a380bf0015 0x18942018b0308c6))) (q (q (w 0x1ba205fc0bd1416 0xd4a073c22102c6 0x171405f80e7163a 0x3c110871d0b3e) (w 0xd4c09c88c6817f 0x81c27a872d025e 0x171438e859f017e 0xdc05e8221001e)) (q (w 0x283431988a4817f 0xb0c3a3860904b6 0x2d9c19c80550fba 0x1a441448283050a) (w 0x9d427a86630ca6 0x6dc25284250552 0x1c7405f82211a8e 0x39e312819c817f))))) (q (q (q (q (w 0x407c80eb10a1 0xdc05f40eb9312 0x2fc4c98488817f 0x1b8438f40bf806e) (w 0x21343c841178e4a 0x1c84393811706ca 0x271a09cc59f0de6 0x58e16d8da108c6)) (q (w 0x167c02580370272 0x2fc000800f017a 0x112433a404b8442 0xed438f871706da) (w 0x1cbc0c886b10eca 0x1c9c075805516ce 0x1b64331872d1a8e 0x194c21286fd0de2))) (q (q (w 0x402580bf0552 0xba42188ad881d7 0x1cbc4df8da1134a 0x2f407582db01ce) (w 0x12c05f872d0e3a 0x1c9a073c7290002 0x10c439782890322 0x15fa075c409091a)) (q (w 0x1a8c264850d03ba 0x4e621286630e4e 0xaec123899d0e7d 0x3c423083650272) (w 0x1c7407582db0e5e 0x3c07385a7017a 0x12c05f84250db2 0x2692025c7290002)))) (q (q (q (w 0x1c5c2318b0318a6 0x92434b8281050e 0x2c0c16d40e78e5a 0x1c7407388730c62) (w 0x2f42128663001e 0xdc0258001017e 0x24c080400f8e52 0x1cbc20c8726806f)) (q (w 0x4007871d038e 0x12c00782090096 0xe52007c0010e3a 0x12e2028a2706fe) (w 0x2f608781bf080d 0x2fe000883f1282 0x1f1c24a84df026d 0x53414280bf0f9e))) (q (q (w 0x194c00e85c50a62 0x13944ba86b90552 0x1c740f384db0dc6 0x6600c800f0002) (w 0x1c7205fc71d0346 0x371402040198032 0x311c02c87211ac2 0x1b4426d81150dc6)) (q (w 0x438e80bf0032 0x37244574019801e 0x8843c98a170f12 0xe8c33084548083) (w 0x207432d8b451456 0x262432e8c5712da 0x167c00e80010442 0x21c39d40bf801e)))))) (q (q (q (q (q (w 0xd94060821f0016 0x152c2a8808b0a4a 0x2d2412d822f028e 0x101c33f810f026a) (w 0x194c14081bf0756 0xaa427a89410d4a 0x167c00e8001084a 0x924110800f0032)) (q (w 0x2b9402a8744810f 0x1ef43e387a305ae 0x167c13a80870d22 0x24e2043c019017e) (w 0x198c0df84e107d2 0x3c11084251282 0x10404386e90492 0x2f0c20f40418442))) (q (q (w 0x167c0c780f901ee 0x7400082210082 0x1cd2020c019001e 0xb5c0df8a0d0096) (w 0x1e4c3c587851282 0x167c05f82750d22 0x21e00780410032 0x12c16b8a0d0e61)) (q (w 0x1c3c22f81bf118e 0x92409789410562 0x9d434884250cc6 0x10400c859f017e) (w 0x2a2a060c087001e 0x2492073c40301e2 0x24bc38781bf0096 0x1e8c16b80e70eba)))) (q (q (q (w 0x1a4404380c10f8e 0x2fc21282750cc6 0x3c02080190b3e 0x43c078822e8097) (w 0x15c42ed8545080e 0x2c0c20183df09ae 0xaa4329801d08c6 0x1e42043c00f0002)) (q (w 0x308c393811706ca 0x1b4400082db0e42 0x92404340c1801e 0x642cf80bf0182) (w 0x39a043c0410096 0x21c3e387a305ae 0x2fc13a86910182 0x64020804b0b3e))) (q (q (w 0x1066468b628033 0x924025c3e9115d 0x2fe3968723010f 0x7b448881c10cd9) (w 0x8bc101806d0126 0x46426b84cb107e 0x1e243c58dc9188a 0x194c21286f10492)) (q (w 0x12bc392406d8552 0xae43b6872481cf 0x1b4154864301ce 0x2fc3938249030a) (w 0x231a036c0190002 0x167a075c2b90eda 0x1b438e80f18302 0x1cb400c80bf0492))))) (q (q (q (q (w 0x194c110804080db 0x9ac38e40418552 0x92403684250cc6 0xa0407340bf8e5a) (w 0xf7c26b85710bbe 0x39e12484630806 0x36e408c88db04cd 0x1c9c07589630b6e)) (q (w 0x1b4400c871d01ce 0x194c3218249017e 0x3c000806d0552 0x2fc38e801901e2) (w 0x135200cc72d0492 0x704412406d951e 0x1fcc26f40bf82b2 0x2d8c05e868e81cf))) (q (q (w 0xaa4329801d0002 0xe7c07340bd801e 0x1ae4154861b092a 0x1b8c0f384e512ea) (w 0x1c94073c24509b6 0x642d385c50a62 0x1c7409e80bd001e 0x642cd80191aca)) (q (w 0x10638e8041017b 0x2ac30182b50621 0x8c4193809303ca 0x186c32986430232) (w 0x1ea2055c1e70552 0x3cc05b80970362 0x20dc33680530022 0xa1415a88c7020a)))) (q (q (q (w 0x2b744b180b30502 0x2ac3e0873d02be 0x1041208247048a 0xaa4321800103ce) (w 0x359405e80190e3a 0x4600c859b0032 0x1c7400881850345 0xadc4b181a28083)) (q (w 0x1c9c38e81e70082 0x253a020c0110002 0x37c060816508c6 0x1d342b882a90302) (w 0x104368871d03ce 0x2de0008011001e 0x14c581836508e5 0x37c40e80c114e2))) (q (q (w 0x55413a86830002 0x9a44988231021e 0xadc4ec80b30c36 0x1b8c38e81e7016e) (w 0x3c02086d109b6 0x10600882a90ca6 0x8c402081a50d91 0x276413480b31262)) (q (w 0x79c05b82bb056e 0x190c329861b0e3a 0x4400082210552 0x642cd80191aca) (w 0xb2c44a86368023 0x8846e485928033 0xa843ee40418022 0x14c4020814d0512)))))))) (q (q (q (q (q (q (q (w 0x1c72020c011001e 0x8843f180410152 0x194c32184250cc6 0x10600080110552) (w 0x1aa05bc0e70f91 0x1094331849d026e 0x2882035c4e512ea 0x233c0df81551852)) (q (w 0x1ae03580b70a56 0x88438e81e7039a 0x4008800f0a62 0x162a05bc0410b4e) (w 0x198c15f868f0522 0x2f626d86b9084a 0x2f412082451a25 0x1e2c3ca8119017e))) (q (q (w 0x3c298878d08ca 0x136c35c82a90c86 0x70a05ec0010022 0x2a43e887c10156) (w 0x1042d380b7017a 0x4415486430ca6 0x1c7405481ad0002 0x4415486430ca6)) (q (w 0x1232020c0010e4e 0xf7c5b381bf10ba 0x1e4c2c982b11282 0x2a600780110442) (w 0x2d9c3ee84d313bd 0x44007814d0512 0x169c03540ab83ce 0x1c740f381cd0156)))) (q (q (q (w 0x400885310442 0xc5a035c00f0082 0x164020800f08ba 0x1c74008806b022a) (w 0xdf41ad406b950e 0x104110846500ae 0x4426d86b9001e 0x1ac0ad806b0002)) (q (w 0xaa432186530c36 0x135a020c0010022 0x1546bd85e50b92 0x1e4c50b82b116ce) (w 0x1e5421286630442 0x215202bc7890022 0x8ac1178291038a 0x109433182bf0d1e))) (q (q (w 0x3592035c2a90ca6 0x72422340ab8082 0x35fc28e867b0c16 0xa145b3828300aa) (w 0x1f243ee82490562 0x1bc433182210f7e 0x2de38e8011084a 0x2dc05ecb7f0e59)) (q (w 0x2de38e84250cc6 0x2da05fc0110e5d 0xa343d840ab8156 0x1d1440c89030eba) (w 0x3c00082210fc6 0x25346b280b78022 0x10405580bf16fe 0x186c21286fd0cc6))))) (q (q (q (q (w 0x1c7413a869f0552 0x88401980be8157 0xce38e84250cc6 0x2ae0208d650156) (w 0x2de5bf894d016d 0xc82060c1190119 0x1074012826d02aa 0x3dc07c82b70166)) (q (w 0x194c110818f039e 0x2ac00082a90c36 0xaec04640258e3a 0x1db408c82b9011b) (w 0x30439240df8f92 0x37c14484190576 0x190c393871d004a 0x2ac00080110552))) (q (q (w 0x39e08b8720804b 0xd941c089bb06ae 0x3ae393849b144e 0x3ac0df8d470d45) (w 0x10438e84250cc6 0x44012872f0002 0x1060208d65001e 0xf7c048884f02a1)) (q (w 0x2944818481045e 0x26ac3c98a170232 0x3c110878b0f2a 0x9d434f82a90ca6) (w 0x29602080250022 0x1f443e78289095d 0x1db4144808c81e3 0x1c9408c80f101be)))) (q (q (q (w 0x4405282a90c86 0x23602080ab0002 0x10646dc82bb0181 0x1c7439380df0b6e) (w 0x3c22e844f16ce 0x400882a90c86 0x2ac0128041011a 0x15c054859e804b)) (q (w 0x1062128663004a 0x35fc30581fd0cf5 0xa145b3828300aa 0x1f7412482b1090a) (w 0x129429882210f7e 0x3c2128663004a 0x198c05e80410022 0x2da02bc041084a))) (q (q (w 0x186c21286fd0cc6 0x10413a869f0552 0xce01980bf00ae 0xa2412481650b3d) (w 0x44154871d0e5e 0x19b2020c72d004a 0x92c088867b027e 0x236522835480af)) (q (w 0x8846de85930b3d 0x3032052c011004a 0x70437a8611058e 0x2a64b1814f03ba) (w 0x1bb426882c70b01 0xa1414186110d86 0x31142d980570152 0x109437887bf04ba)))))) (q (q (q (q (q (w 0x276a02bc15f0492 0xde24c803d006e 0x7142db86110d6a 0x106414482af0382) (w 0x2940af818100ae 0x9425285310492 0x3c154861b0ca6 0x439380410022)) (q (w 0x18bc01b403d8066 0xaec0e081c50b6e 0xa241578167164a 0x1e4c3ee8d750832) (w 0x942528727007a 0x44154861b0ca6 0xde02080330002 0xabc038818705a9))) (q (q (w 0x57c2db89630e42 0x1c9c38f83a906ae 0x289c49083651376 0x2fc14486a3037e) (w 0x198c124871d0302 0x1a0c154861b084a 0x14e4020803304ea 0x40088025006e)) (q (w 0x92000c72d001e 0x3e2000c0010b36 0x438d84f91312 0x46000871a801f) (w 0x960008b610e35 0x42019c5a30021 0x33400540378b3a 0x207201ec2ff1216)))) (q (q (q (w 0x83c02788ad0476 0xe2c01e86051482 0x3e00780111312 0x3a020cc5111c9) (w 0x142c17d400f8066 0x273c1b0830709e2 0xdf41ed405786fa 0x2964c8818880e3)) (q (w 0x1cb2054c0690225 0x2ae38988050316 0x128439085c11309 0x255448580f50166) (w 0x3c13a869f0942 0x445b089e50022 0x1f2c05287c0816f 0x29621286d90f1a))) (q (q (w 0x1d0205ec81f0e21 0xbfc05e87ad18fe 0x22c04f809b0016 0x4413a869101f2) (w 0x6cc3ae40bd801e 0x1e4c3ea81c7125e 0x2a05ec00f017a 0x20dc0b0878b0152)) (q (w 0x201405282050306 0x264c0d48d750e26 0x2f4029805b0d3a 0x3c1548643016e) (w 0x1c441598a22814b 0x2946d180108153 0x2f60298bf0814b 0x29600880a516c1))))) (q (q (q (q (w 0xb6a05ec0bd0e39 0x440528b190366 0xaa43218727017a 0x446d1800f016e) (w 0x8c64d89a2814b 0x94c0e0833a816f 0x2b0c2b089270bda 0x2f63df8289093a)) (q (w 0x13ac29884a10e86 0x39439140bf8f7a 0x29403880110183 0x336072801080e3) (w 0x2d840e98d9b0691 0x1c402d80cd0e46 0x3360078011014a 0x4402b846516c1))) (q (q (w 0x1c5a02bc0a50f1a 0x37e212866301fa 0x240c4278b7d0edd 0x1cb46cd80df0e2a) (w 0x1c402d872306fa 0x44052871d01ca 0x28dc48a4071819a 0x1c1436a83650862)) (q (w 0x2943c48dc90dee 0x3c13a88570f26 0x1f4c6648a54819b 0x1b7a078cc6306fa) (w 0xd8438580290c82 0x3c406680b300c2 0x29403880a10792 0xaa430d84250cc6)))) (q (q (q (w 0x26b439140cd8022 0x2841e480f1019a 0x33605280710022 0x2d8417084650d8d) (w 0xc1c3c6827510ae 0x1e4c29483650046 0x25d403080570f12 0x1c4066801109ca)) (q (w 0x1fd44234057814a 0xd7c5b08411018a 0x13944ba8c630696 0xa436f82870046) (w 0xf2405982a90c36 0xfa41eb84250cc6 0x15c4d6836105a6 0x1c403080a50142))) (q (q (w 0x33400882750d22 0x8c63186f9001e 0x1c405280cd135a 0x35d405b87ce81e3) (w 0x29463189ad01e2 0x334272897500e2 0xdf439140b7801e 0xee2078c0b7014a)) (q (w 0x177c2c8875312c2 0x31436f8281050e 0x268c61c832d0052 0x254078802306c2) (w 0xf240598c6316c2 0x1405280610142 0x186c212866300e2 0x15c00880cd0552))))))) (q (q (q (q (q (q (w 0x26cc3db4029816e 0x2dc014852d0f7e 0x2841e480b300ae 0x294030800f019a) (w 0xd22007c0710022 0xa60058c4f157a 0x368c005809f1521 0x27946d1802900af)) (q (w 0x4007871b014a 0x150c1ac80568053 0x294007871b0052 0x3e00885a30002) (w 0x244c1b0808b158d 0xdc007402980b6 0x15e140863a801f 0x16e1a581d5145d))) (q (q (w 0x8b2038c00f0465 0x1674394807106de 0x22d2038c7230022 0x2561b781c70c7a) (w 0x2963d187af0e6d 0x1c5205bc7af0e29 0x198c379871701fa 0x1c4617872d0cb2)) (q (w 0x185c3ad40cd8e3a 0x232c00a810f0056 0x1c8416b85d50aaa 0x1a4434088330e3e) (w 0x149c40782750d3e 0xae007871e802b 0x5401584dd0e4d 0x1cb4293880f001e)))) (q (q (q (w 0x1d8c06340158e4a 0x312c4fd402b8f2e 0x17e401582d71042 0x440668014818f) (w 0x336419800a802b 0x9401b80150e51 0x313c31280cc802b 0x10ac024806681e3)) (q (w 0x114c062891b0c96 0x13cc356812081e7 0x814000872f1606 0x21dc4c986db0e22) (w 0xa1414389910a4e 0x1c5c038801513ae 0x275c38e82870e5a 0x1ca40088b61002a))) (q (q (w 0x5600885a3006e 0x14c0c781c70cf9 0x1cb43928a5f1632 0x1c6c007871f0206) (w 0x58a038c001002a 0x18a439640b18162 0xa2437980f10e42 0xb6a080c0b10e5e)) (q (w 0x3c38e810101e2 0x400a871b00e2 0x406000871b16c2 0x1c9c073802f14d9) (w 0x15608f816300aa 0x1cbc144819f0e4d 0x54007871d00aa 0x438d810116c2))))) (q (q (q (q (w 0x10844d2405580e2 0x5545a089851706 0x2c6402980450352 0x438d800f18c2) (w 0x207c35140e79326 0x1c7439680e70e5e 0x149c21288770cc6 0x5400784a10162)) (q (w 0x2c603880551326 0x92073c81f0e59 0x343c39340258162 0xa240f140b18136) (w 0x2c439381630e5e 0x1c6c154871d0e5a 0x264c00a800f0002 0x1c402a802516c2))) (q (q (w 0x1c6c2d180010e36 0x1c6c2ce87290002 0x33fc32f40158002 0x9629585610512) (w 0x2d2c08683c301f5 0x5cc0c687cd1216 0x146c172884b1292 0x15600a800f1422)) (q (w 0x1094352846f0e45 0x2c604d896b00e3 0x1c405dc0bb18c1 0x311c07240718022) (w 0x31413b808b01f6 0xa242b985a08203 0x1e243de87bf0e76 0x41408081bc820b)))) (q (q (q (w 0x40603880111832 0x1ef43df89af0e75 0x198c3528a090f12 0x1540388101084a) (w 0x27202ac0110942 0x2bd4021823f0862 0x1cb421286a50096 0x214a038c0110e46)) (q (w 0x26c4309409d83b6 0x41600881019066 0x2cac623817d1039 0x142c50f4111800a) (w 0x55427881bf1a52 0x954604830d0d1e 0x233439d87a70f6e 0x3943cc87bd0f6a))) (q (q (w 0x284403881050222 0x149c4b28011002a 0x1cb2038c055001e 0xaac1b2872f0a9e) (w 0x11bc05d8c190e3a 0x4421286a5002a 0xd43f384ac8177 0xb5c32f83f7151a)) (q (w 0x23343db82890ac2 0x1e643de87b50f7e 0x1bf433180bb0f12 0x149c4b2880f084a) (w 0x15602a8071001e 0x274c038c2510881 0x1ddc5b4874b0e1e 0x13dc6048333060e)))))) (q (q (q (q (q (w 0x13a43be8c931816 0x11c401287830e86 0x198c35286fd12ca 0x1dec3c086590a4e) (w 0x43b987790eea 0x9600784a1002a 0x14c43c480bd0f79 0x109437e8663002a)) (q (w 0x540bb80b08177 0x2c602a80250942 0x8411e823f09fd 0x247c05081db01f6) (w 0xe24397872d0086 0x271406284310852 0x1b8c05d80b10dde 0x5dc55184db10ae))) (q (q (w 0x94250801509d6 0x3f439f40b180aa 0x24ba05dc78d0eae 0x2da43a9854100e2) (w 0xb22038c7890b8a 0x15741768b29075a 0x15cc29582890b9e 0xc2c03887bf03c2)) (q (w 0x302c0af84f7060e 0x1ef43da88cd0f6e 0x1bc433187890f32 0x259440784250dfa) (w 0x3c26d86e30a4e 0x9a411f809c80e3 0x1c5c24a82870e1e 0x1c9c0af871f0e4a)))) (q (q (q (w 0xaa430d84250cc6 0x2760078527101e 0x1c050871d14e6 0x1c43968043000a) (w 0x154012800f0162 0x23346af87b6804b 0x1e243cc87a7017e 0x109437e8663002a)) (q (w 0x10e007852712ca 0x10c39683e91231 0xcc0078055004a 0x2c0248426804b) (w 0x123c552848d0c96 0x10e062844d1236 0x3c10e845713c5 0x16b42564055802a))) (q (q (w 0xb5c24a8b9b0e1e 0x29439a873d0e62 0x15405d83890f5e 0x3c22885a3043a) (w 0x54481801101e2 0x203c2128663004a 0x15613a86910a4e 0x154038cb670ea9)) (q (w 0x54481801101e2 0x114c0214055804a 0x2da021c015001e 0x9400a890308a2) (w 0x4402a804300e2 0x1cb401280151206 0x1004074848c80ab 0x26c6118a271376))))) (q (q (q (q (w 0x1c437d87fc80e3 0x18b427a81bf04aa 0x3c41982e516ce 0x3c425082a90c36) (w 0x109437e82750d3e 0x5401280550022 0x1a3c11f8304814b 0x3640df8b4b00ee)) (q (w 0x2c64505805900e2 0x2c600a809b18c2 0x2de00785bb08bd 0x1cc43a883f10aa9) (w 0x198c27a870f118e 0x1ce205ec0b7084a 0x2f412a81d11566 0x198c05280bb0e3a))) (q (q (w 0x9d434f80b1016e 0x9400880f1084a 0x1cb400885a300aa 0x2c640f838e814b) (w 0xf7c380826513f5 0x103c581840306ca 0x206438f871d0162 0x9d43488015001e)) (q (w 0x1cba012c055004a 0x1c845e6871702e2 0x26c38a40b18e3a 0x5dc38e80df013a) (w 0x5425080250162 0x168c02a8011014a 0x1c6a012c72d0022 0x28fc02ac00101e2)))) (q (q (q (w 0x1dc12b80a6813b 0x2d2c06c810d0062 0x2c6403880590bde 0xb6c04d8c611846) (w 0x20cc02a8101013a 0x4012871b002a 0x15663081028063 0xfa40cc4071818a)) (q (w 0x3c038871f0e46 0xcc39680010e36 0xb5c6254033804a 0xae01585f913f6) (w 0x16da038c04500cd 0x1c7439388370572 0x1140598329130a 0x22c07c80f500a6))) (q (q (w 0xaa434886430056 0x206400784a11546 0xcc0218015028a 0xc400080250e36) (w 0x1cb4000871b0b46 0xcc51f80248067 0x31840388b188087 0xc4000871b001e)) (q (w 0x3e019802505b6 0x28407a815d14a9 0x3c000871b002a 0x601280330086) (w 0x1cdc39c85d50e79 0x9d434882ea801f 0x2d8401b8000802b 0x4613180018022))))))))) (q (q (q (q (q (q (q (q (w 0xc7c4188af700f5 0x2d840008d2300ba 0x418f86770942 0xc64bd8bd6804b) (w 0x9fc4dc884311dd 0x2019c001165a 0x7cc000403783de 0x11614c80008087)) (q (w 0x2038c1750001 0x35c00040779a46 0x27606a800080f7 0x2052c0d30001) (w 0x9c400040b1819e 0x2ee0618000816f 0x205ec0cb0001 0x9f400040bf84f2))) (q (q (w 0x31613d80008187 0x2065c29f0001 0x2e5c00040cf84fe 0x3560b7800081a7) (w 0x206bc1f90001 0x5b400040d983ea 0x3a614d800081bf 0x2078c2730001)) (q (w 0x229c00040fd913a 0x41630e80008203 0x2088c6dd0001 0x2cec000411392fa) (w 0x45e4508000822b 0x208fcaff0001 0x26e400041219426 0x4d65038000825f)))) (q (q (q (w 0x209bcbc70001 0x2004000413991e6 0x5160088bba827b 0x20a3cba30001) (w 0xb7c000414d9432 0x56e106800082a3 0x20aecad10001 0x2ea4000415f9452)) (q (w 0x59e00885be82cb 0x20b6cc850001 0x2aec000416f9486 0x5ce491800082e3) (w 0x20bac5f50001 0x22ac000417786e6 0x606564800082fb 0x20c2ca490001))) (q (q (w 0x347c0004187997e 0x63648480008317 0x20c8c8150001 0x14240004195949a) (w 0x6764e180008333 0x20cfc3130001 0xecc00041a391c2 0x6b616c8000834b)) (q (w 0x20d8c9290001 0x2b8c00041b38c7e 0x6f62a68000836f 0x2064c0c90001) (w 0x219400041c38d4e 0x72e44b80008393 0x20e6c5670001 0x2b5c00041cf91aa))))) (q (q (q (q (w 0x77651e800083a3 0x20f0cc710001 0x223c00041e58d76 0x7ae28a800083cf) (w 0x20f6c6a90001 0x297400041ef94b6 0x7d64a5800083e7 0x20fcca630001)) (q (w 0x2a6c00041fd9672 0x80e4f5800083ff 0x2104c56f0001 0x46c000420d95d2) (w 0x83e1d080008237 0x2109c6d70001 0x1740004217907a 0x876297800080bb))) (q (q (w 0x210fc5330001 0x2cb400042218e56 0x89e52880008447 0x2114cb8d0001) (w 0x34ec00041f783ee 0x5a60b48000845b 0x2119ca670001 0x6e4000405180a2)) (q (w 0x8de44980008373 0x2093c1270001 0x4ac00042399712 0x8ee1cc80008257) (w 0x20a1c1430001 0x2be4000424b88da 0x46008806a8003 0x1ee43eb80e30eb1)))) (q (q (q (w 0x1e0c071874a80d7 0x2d2c3f8842a849b 0x11422b810d0656 0x201a127c0d500ee) (w 0x2e1c3df42538502 0x7e4250812a84af 0x4ae03b81ad033a 0x2c10f8b2b0479)) (q (w 0x2fc0b882a702b6 0x2740b785ef02ba 0xa5c064812b00f6 0x594558407b80ee) (w 0x115c06a824f0656 0x2740f38d28813b 0x27603d859d1422 0x23ac0a981230479))) (q (q (w 0x35455880d9036e 0x2742ce807b01a6 0x23342cc87be8193 0x33c694812d03b6) (w 0x1b8c04e80c90e5a 0x1ee03d859d09b6 0x2d2c0ae82530189 0x1ee5b0807b0bde)) (q (w 0x18e03184b914c9 0x1dec3bb8c090ee9 0x32649d814c813b 0xc60908031017d) (w 0x366064812f0299 0x362090cd85182d 0x19ac0f240d98942 0x1f74091c2a90492)))))) (q (q (q (q (q (w 0x48c3d8412b8f06 0x21e04387b08247 0x1d2c3bb888b12e5 0x170c08881ec825b) (w 0x4be6d180e48223 0x1c820a6c4390d29 0x24d402041538d2a 0x56e4c4805d11c6)) (q (w 0x13b410b8c470285 0x1e8c6ad804a82bb 0x5be49988fe82cb 0x2940ae885101ee) (w 0x87c5d3419d8b4a 0x2624190896d131a 0x2d5c2f141e580ee 0x15ac08685231a02))) (q (q (w 0x79e0b880bf0086 0xf2c40784b30f8d 0x12f4345852707d2 0x1a3a091c1230256) (w 0x79c46c81231122 0x311c0a881d1021e 0x79406484930016 0x2ec05e86e5037e)) (q (w 0x1dc276815d0166 0x48e0ce85a50e36 0x261c47483410659 0x309c5128989184e) (w 0x18e4c4804100c6 0x308412e8a57130d 0x9d422383650d3e 0x2ec05988d9081a)))) (q (q (q (w 0x9c45680f100c6 0x196c47189890082 0x1c8c0ce812300ba 0x76c41180c48257) (w 0x180407d82070fb2 0xa041584151988e 0x16940a882330e5a 0x54638d84250cc6)) (q (w 0x11d20f2c3e9032d 0x1e8c3ae81e78872 0x2ec0f287b10f9e 0x9d434f81510166) (w 0x1c8c091812b033a 0x4ae04b822c8247 0x3da0f2ca0b0201 0x7e609181ed831e))) (q (q (w 0x85e0ad821f0ff5 0x2ec05880bd01fd 0x3e207fc12303f2 0x2a091c989042e) (w 0x3f450581451132 0xb5c3488a0d0e76 0x1ef4091879904ea 0x67438d80ff0f6a)) (q (w 0x1ec040872281ff 0x3fc0f980a5007a 0x26c60c87ea807b 0x1e9c0a288ad0116) (w 0x1ee6d18b61025e 0x4be0508c4701f5 0x5343a7414581ca 0x2f4066414d8f2e))))) (q (q (q (q (w 0x165a066c1450162 0xe4c2aa84ad0b52 0x149c5b08495101e 0x1ed416b87a70f6e) (w 0x1ef43cc8195028b 0x3fc01e807b019a 0x20cc08080f6807b 0xf607f803d031e)) (q (w 0x259460e898317d5 0x2ccc104852704ee 0xc840058a3b02aa 0x22c012849f05fe) (w 0x1344c482f7060e 0x28c2012c0a5115a 0x10a421880251022 0x9605288ad009a))) (q (q (w 0x5740d6891703fd 0x1ee052804d80ee 0x29401989330459 0xf46b2802500f6) (w 0x9dc4a18c1a8067 0xe2404580cd835e 0x311c30088ef022e 0x9403d8033000a)) (q (w 0xff439d4025814a 0x9601287228067 0x50c47180270081 0x1064c4805d115a) (w 0x33a02ec3eb0869 0x22c51d800f0256 0x9d434881b901ea 0x3594012804100ba)))) (q (q (q (w 0x17400740ff807a 0x3ec0458d65001f 0x3fc3488c470c02 0x9401e804104ea) (w 0x25a42a281d88083 0x74403b84a10a02 0x84c5158d6503ea 0x2c403140779312)) (q (w 0x1eac333898680c7 0x16d434a83650f52 0x23646b2865b02aa 0x1dc32d80f100c6) (w 0x2ec0598025007a 0x3a031c0410162 0x1de534808b0132 0x18c13a81010d22))) (q (q (w 0xf46b280250082 0xd402f40258e46 0x24c047809105e2 0xe4429b86830d3e) (w 0x1edc13a88cd035e 0x1de406c83930aaa 0x1ed43cc82d70f4e 0x3dc03d816e806b)) (q (w 0x17e052804190a2 0x1a440f680770201 0x48c2d3803504ea 0xf4012805f1aca) (w 0x3492012c03d0b3a 0xd647388eb0292 0x1df201ec04302d9 0x78c3bf4063813a))))))) (q (q (q (q (q (q (w 0x1de3c0877d0f06 0x28a03dc1550185 0x24607a80f7188e 0x2c623821f01f1) (w 0x1694276815d017a 0x3f447f80f6813b 0x271c10883f881b3 0x2446d080d700fe)) (q (w 0x1dfa048c13d01ea 0x6fc34440d7928e 0x34fc117810f1a4a 0x35c15486530cd6) (w 0x311c21286f1040e 0x2f405881e50016 0x20c2ef40d782a2 0x1a3c0df80350b12))) (q (q (w 0x311c417810d0086 0x127c28c82810016 0x81c0b480bd0162 0x2740a880d703ca) (w 0x1f3407540358b4a 0x6dc015811f0122 0x9d434880d91082 0x1cb46238a3b035a)) (q (w 0x226407a80f70116 0x794015c02510a2 0xd405d82da8087 0x322015c0430056) (w 0x256402680a50246 0xbf403140358056 0x33c06281550502 0x2f3a021c52712ca)))) (q (q (q (w 0x1b8c021804d83b6 0xd402080d909b6 0x1060158d6510a2 0x10e3fc83fd0e6d) (w 0x10401a80a502b5 0x24621881528107 0x1e7424a83930b2d 0x19ba04ec79b0f2e)) (q (w 0xc3c39f83ef07ca 0x2cd4507899b0662 0x27439083930d2a 0x342b8874d03d2) (w 0x554078822d17ae 0x149c4b28691017a 0x2cc13a869f11a2 0xd404181e5014a))) (q (q (w 0x3601282210082 0x43400581bf0249 0xc414080450582 0x88400682a90cd6) (w 0x10401a80bd0162 0xc3450a400d804a 0x121a018c695166a 0xc43d9875112a2)) (q (w 0x19ac13a869f0086 0xa7400640438552 0x9446881e50086 0x9d434f80bb0166) (w 0xd402080a50106 0x360158d650056 0xac01281f102b5 0xa0403d4041806a))))) (q (q (q (q (w 0x11cc32a81210087 0x12341b28431036a 0x1a0c00a83df0922 0x22c21286fd04ea) (w 0x3d407b80531aca 0x104006802501b2 0xd6015803500be 0x10605d81e505b5)) (q (w 0xb6a01ac00d006a 0xd422e804101b2 0x36012802b001a 0x105a012cb2b0015) (w 0xae13a869f0862 0xb6c11f88230271 0x242c1168239030a 0x340978c6101aa))) (q (q (w 0x2072020c0cf006b 0x8ec0be8059046a 0x3409780350082 0x242c534822c806b) (w 0x3401a80b1017a 0x404623881c8083 0x2c405e80250082 0x1da006c00d006a)) (q (w 0x96061828102ae 0x43201acc21007d 0x105a01fc51b0392 0x3201ac03511b2) (w 0x1442cf40418b36 0x16600680d300a3 0x17e08381730185 0x68c0c984bb1a51)))) (q (q (q (w 0x1de093820d043a 0x1ee3df8b8713ed 0x1de006805900ed 0x1dc21286630049) (w 0x3402c8127041a 0x2c07e82da804b 0x49c02f80251132 0x9600680590432)) (q (w 0x9408f81b30015 0x9600680590432 0x34012810b00a1 0x340698a76804b) (w 0x14402cc0bd0162 0x342cd800d004a 0x81c41180c2804b 0x14609380d301fa))) (q (q (w 0x3f406180e905b5 0x10410a800b00a2 0x41c0698a5900b2 0x9400681270216) (w 0x106058800a804b 0x168c00680250b3d 0x18d40b3400d801a 0x90411540258306)) (q (w 0xec2ca405183be 0x16cc17a808c8077 0x198c37882b10b62 0x56403640598492) (w 0x17e44385fb027e 0x209c12280251445 0x19b2012c1c713ae 0x21dc0d4406d8232)))))) (q (q (q (q (q (w 0x2f740d140778a4e 0x1662b980588107 0x1da046c55b07b9 0x2a041b0809d80a6) (w 0xf040df82d1125a 0x29e4210833f16ae 0x55407885e10bba 0x252428d824b1096)) (q (w 0x1ba064c4a1001a 0x6844a0868f0282 0x1ae46b886e30026 0x14401d815909b6) (w 0x4e15486530232 0x8bc0f480170c19 0x2ca402f8249107e 0x14400981ab038e))) (q (q (w 0x58415486530c86 0x1ae46b882ef0076 0x4e08c859509b6 0xafa00bc0590e59) (w 0x218a01dc251051e 0x145584045808a 0xbfc11d818c80a3 0xc8c0cc4059801a)) (q (w 0x1ee40c487bc80bf 0x1be21286d90f6a 0x55400581e10151 0x344eb8281017e) (w 0xdc58240a98476 0x1f7201bc11b0396 0x34e3de87b11036 0x19a065c0cb0211)))) (q (q (q (w 0x35607b80f5003e 0x7ec06282811009 0x19c51d80fa81af 0x4d400380d9801a) (w 0x35e00680d70012 0x8a4062815500ad 0x7f40aa809c80af 0x354006409d8186)) (q (w 0x7fc0aa81ba818b 0x3160f580c481d7 0x316062804501ad 0x31405280bb00c9) (w 0x5ea032c59d0e46 0x6340ff81fb0216 0x3406c818c818b 0x3fe23b87b681af))) (q (q (w 0x7fc067800901b1 0x264c2cd81bb02aa 0x264c0754107801a 0x342cd8107000e) (w 0x1fe45fa825681d7 0x9d4035885713ae 0x29405d806b91b2 0x19400680eb0166)) (q (w 0x14c02b40658b3a 0x1d042ff873080af 0x3ae3b582470e8e 0x7fc0f580df14a5) (w 0x166c032800d0016 0x71c140809c81bf 0x37c083c72913ae 0x1b408e40df801a))))) (q (q (q (q (w 0x55438d89930e26 0x1c1e4809903fe 0x194006859b01be 0x19ac646802480cb) (w 0x3ba012c2a90c86 0x1c8c3088371132e 0x1140fd81cb02fe 0x1094161802509d6)) (q (w 0x81414082a90cd6 0x1c6c2cd8713100a 0x1eb2012c27510ae 0x1b63dc88290d2a) (w 0x1b40e380bd0049 0x19405980a50176 0x17fc3a84025801a 0x9446c86950f66))) (q (q (w 0x2ec154866b00da 0x3403280b3014a 0x7ac00540258b3a 0x1b61138a3e80cb) (w 0x1dc06fc15503fd 0x3dc02980ef838e 0x94006816b0e52 0x8dc4bf81028213)) (q (w 0x43605d8a3e8217 0x3d4084809b0205 0x51a012c025021a 0x1112084c00900ce) (w 0x94006810f9326 0xa040fb80a8822f 0x3415489d70c86 0x1e5a054c729022e)))) (q (q (q (w 0x129404a87a30072 0x9400687230102 0x25639480a9022e 0x8ec62081c700ad) (w 0x3417f80590e52 0x275c140818080af 0xd940144059801a 0x26c60c8c6d0556)) (q (w 0x1a4402c8d9d0116 0x25402b802504ea 0x129401c4029822e 0x1ee43ea87ad0102) (w 0x2541a580570052 0x1da014c117004a 0x264c02988050086 0x3401480a101f6))) (q (q (w 0x297c2064029822e 0xe41df806e8073 0x1ac34f85c50b46 0x45c059800d04ea) (w 0x9401480a50176 0x2c405e800b1b46 0x40a014c1170052 0x340ba800b0212)) (q (w 0x43407a80f7003e 0x25c07740398052 0xe426d80ed1832 0x3d40458025001a) (w 0x43438d80f700a6 0x371c1bc40398052 0xa4012806d0072 0x3dc00f80550216)))))))) (q (q (q (q (q (w 0x96014810d01ea 0x7fc005804f085d 0x1c9423b87268053 0x37c01cc0630e3e) (w 0x25d400581eb0b36 0xa6006802909ca 0x227a021c06701f5 0xf2c10d8beb011a)) (q (w 0x1a4404580cd04ee 0x1ae4154865304ea 0x10c006404f89b6 0xcc3bc40578012) (w 0x15c0f0804f0502 0x3401481090b36 0x10dc15684148067 0x24c1b585550726))) (q (q (w 0x1cdc39e87390e8e 0x17400788c30e66 0x9d442b869f0d22 0x1ed404785d4801f) (w 0x1e643bc87a70e76 0x166c4ac82e5001e 0x1cfa027c2750d22 0x15e399873d08ee)) (q (w 0x1743bc808f1189 0x136c3718a7100ae 0x1de407f87b480af 0x76c09a800f0f32) (w 0xcc027859b00ae 0xa400480690212 0x2a007c025001a 0x80a014c1ff11e2)))) (q (q (q (w 0xafc0d88281010a 0xaa4223866b0862 0x4240078c19040e 0xf12019c00d0052) (w 0x4c422385170196 0x9460c82070066 0x340148109001e 0xce014800901ae)) (q (w 0x10c44f083890361 0x1de4383873a809f 0xa408480330f7a 0x352007c00d001e) (w 0x3c014c00d000a 0x12d454c840c801f 0x34172851b0196 0x30640984033804a))) (q (q (w 0x1c943fb871e80af 0x3ec18380530b46 0xfec00380a1085e 0x282202cc00f01a2) (w 0x2574172405d98c2 0x9d442b805d00c7 0x3c012859d00b2 0x9543de40598e46)) (q (w 0x306413b873b09ea 0x3ec045809b0b3a 0x2c0fb828102ea 0x3c028800d03ba) (w 0x146006805903ba 0x3943cc81450f79 0x2f3a02ec5a30b3a 0x6340ed84db0dc6))))) (q (q (q (q (w 0x168c02e800500d3 0x3c02c8051001a 0x7841038822801f 0xa043734051812e) (w 0x19ac5008b5f06f6 0x3406d82a9145e 0x166012800f0696 0x1c8a02ec6270139)) (q (w 0xd9450d830708d2 0x1c8412f82cd0726 0x1740df83a70e5e 0x164006859b03aa) (w 0x19430a827510ae 0x1c82035c025001e 0x1cb4391872f07e6 0x19430a805900d6))) (q (q (w 0x13ac00780250a62 0x63202cc00f07a6 0x1f40c6406b9476 0x164006844b0012) (w 0x8dc005406f801e 0x1be03780f480fb 0x312034c59b00d1 0x1640378005000e)) (q (w 0x168c0604059801a 0x1645d080590b3a 0xd0c3de400f801e 0xaa433580330ef2) (w 0x942cd800f014a 0x1a540e083bc8067 0x236403d824d006a 0x34252859b0066)))) (q (q (q (w 0x2ec05980250a62 0x1bc413a88570d3e 0xce00780a5084a 0x1ecc01ac0e30ea1) (w 0x16646c86950f4e 0x2cc01280330192 0xce00780a50176 0xa040e580910265)) (q (w 0xaa4335801d16be 0x1be13a869f11a2 0x215c037846f00f5 0x2cc006859b04ea) (w 0x3c05280bd0176 0x4a040c033004a 0x4e39f873d092a 0x1d2c3bb81e70ef9))) (q (q (w 0xb22042c7790eea 0x90459481a11162 0xaa433584f50582 0x188434a87a8811b) (w 0x44409984c10862 0x23414081cb033e 0x65c1ef83e707c2 0x136c35c814d0072)) (w 0x1bc00e84e512ea 0x1a1c01c8155010a 0x9d434f84e512ea 0x73)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1139511322582794408),(1,74962256289203565623631904),(6,46),(7,123155638018080),(8,309519466273487145732711694368),(9,4746653345616318609960495877455896),(10,8486484171882576412694),(11,8356966812747148881835969451720736),(12,9335151512112833700045),(14,139104395567159),(17,114363102478471),(18,16107962483),(20,13825687687),(21,121503753134106),(22,65289816583986525561307271),(23,1139532212229529633),(24,856730678145897723134166556698),(25,8670978634221932666912),(26,65892213116151573176909850),(27,5132063720527541432392533626740783),(28,189339092571208422366094089797143140655726810892599322),(29,1441218404769071133),(30,139100368879730),(31,9335137998011389788328),(32,10403070086),(33,7600752195183584526383),(34,1139547611030438069),(37,1139477232688234528),(38,13651644583316341284979),(39,56829162316293997052841416809287188535),(40,1116992773280653344),(42,123157584494625),(43,623996741465770995364395900975),(44,76170591758937148277129242),(45,1139547611097555151),(46,693635159941308448),(47,129207784562827),(49,9335137998014477090999),(50,8670789454447865020531),(51,927820147581829167),(52,75264266329106552619687983),(53,8633769863861075230767),(54,16980377633),(56,15771984011),(57,963221926042033300959301853199),(59,26391433527310),(60,116560246309013),(61,76171477229708371712434272),(62,13892731014),(64,8523404681632256253984),(65,623994324019996164526555086963),(66,7018293146509753131331362149023770),(67,76473708657523906358730784),(82,1794203),(85,7464540824947335628395915510145056),(86,65289410679054060817121415),(88,1269899),(90,9335169526511544574067),(91,12685041819),(92,5132046388158102042517805734486048),(93,1286299),(94,1269907),(95,12617924778),(97,12617859226),(98,70728875755933253222948911),(99,846825948758500386924892413974),(100,9335137998015281979507),(103,11946770586),(104,129207314243699),(105,871585959134137421898279747616),(106,113260033556527),(107,1053955572838252678),(108,927839939864903814),(110,940939006552516691557272002589),(115,16644243513),(116,12684992669),(117,792357796324418898062475649056),(120,12684976283),(121,1013430326507315247),(126,1253523),(128,1269894),(129,15033630753),(130,1053956124540297359),(131,1080948582829645856),(132,927825645743947823),(134,15033655329),(135,1117024661197414432),(137,128657021624367),(138,1286286),(141,139103321907373),(143,93468824330354),(148,824256599686324359),(150,614085967375047192621712064544),(154,9335106441476708581423),(155,14698381482),(157,1139547611097399374),(158,1540250),(165,3467930593980750763121010901363451823384879151),(166,65894057930180428655345690),(167,4026990640),(169,119854485700634),(175,129207314825355),(177,76473708756673474690482209),(178,76473708603527440544415776),(184,16980091048),(186,120406120947827),(187,57128497300358411217584175),(188,8634062609383940841519),(192,846777345595490438),(195,1540253),(197,1135006074090520730),(200,8633769856713981050927),(203,981870487184015392),(209,846776797584769139),(210,15772041355),(211,8670956116771672834163),(213,1360113478899384334),(221,1035927973074952234),(222,100616723710103),(225,1794236),(229,1053945678844493871),(230,134704872505458),(231,7674777883151541780594),(233,626472622171607639257175187503),(235,299615645461810701747874029590),(238,1053962723153567791),(245,1058445978326098035),(247,15772123275),(254,103364428980366),(255,819748601005752435),(256,72544035498868365467181078),(259,136351656902713),(263,1099007516392710258),(273,12148097178),(274,4464580488582973030422),(275,2072733),(277,1396146674501828646),(279,1396146674501730326),(280,1396146124410372118),(283,1695883),(284,1286294),(285,100617327558790),(289,15034081313),(304,70730204160229230425260170),(306,188431),(314,428),(338,76473708761182573151199346),(340,432),(350,175925887434800),(351,175925887434784),(365,10470228001),(370,9335137998015014060238),(383,14698537099),(397,71032878418059848691335303),(414,1585390228163231776),(417,96723400707168341942788128),(422,31132791689943105130586126),(449,1008927826593300680),(458,123709622419609),(475,8855450581309045489779),(477,15772434571),(483,75263749811297729922900116),(484,113809789468807),(510,32989040082969),(511,1116992773347541015),(514,139104395993304),(517,136903761952921),(518,74961665939322517894856736),(529,1139543212648259791),(530,413),(542,11437526317883374034969),(554,1139540462795399282),(567,12987642871347533324320),(575,856730678146176996341057290266),(577,1585320401323098144),(592,15436898419),(612,30790016974870),(617,66524144877593),(619,66528238829624),(621,420),(625,13208413754460270616614),(626,416),(634,4026990624),(652,1116992773347049504),(656,9335110970919087186035),(659,424),(660,66526963695648),(667,481935743771099215),(675,72846488431799447536992288),(690,16443531378),(692,16443138162),(694,124808731189362),(707,9335156015710917484658),(719,1892466),(722,136354878374003),(725,9335169526510873321587),(741,76473450479735144071774322),(742,12415533088),(744,1711436585126035516),(747,62129386946608),(755,12765845015779298992207),(756,1139547610761928917),(757,981870490875019297),(765,463901001343385614),(771,886432775574753179074023579695),(787,12683968544),(801,3547439),(804,3383607),(806,3449143),(809,3547447),(818,113809722327178),(821,3547457),(829,66527433523256),(832,3481935),(835,856725237611053849034976133146),(839,3758489632),(840,3514711),(843,1441214007192518703),(844,3416411),(847,3514715),(859,3383655),(870,1080963976328511511),(880,481941791085035599),(881,3449203),(904,62126165450784),(905,131945153814560),(932,3948067145969863876622),(948,10469253145),(983,1139531660124225561),(994,1008927827197239452),(1007,1116992773346951200),(1015,129207382007947),(1019,56630151036942),(1020,1135020366264647741),(1036,132506251927705),(1050,129756331122735),(1056,100065894138002),(1063,132506252411087),(1067,3514721),(1075,76473708761182573486997692),(1082,139103322218696),(1085,1139534415481421978),(1088,100065759912075),(1090,123159195099169),(1091,463901001410535438),(1119,30239925518358),(1124,1135035759427665981),(1128,856725237389638863760793190426),(1129,9150670557827942449320),(1132,1135030266030686301),(1134,71637525817823699488276651),(1135,1040445877024571527),(1146,101716705247279),(1157,12282159242),(1166,114363102060679),(1173,1261583),(1186,940939007696232841825919655969),(1193,1139544862318485724),(1197,15235211379),(1211,134704335569011),(1212,9335038901779036323954),(1223,13892788359),(1225,16106528815),(1228,113810661916807),(1231,1117016416606290072),(1233,9150670557827942711496),(1234,1080987620392681676),(1246,15101264077),(1248,71032878386531350281797747),(1253,8486186851289478258712),(1254,1139539913039519898),(1299,132506252345520),(1302,131955691233486),(1307,9335137998014611324975),(1309,98416425255046),(1311,15033663521),(1315,1053936882281472047),(1317,97318256050223),(1319,1139543212648169641),(1321,8634112168221362970671),(1327,131956429406289),(1328,129207784521837),(1342,9335169523761758806131),(1348,139104932864207),(1361,3506223),(1365,16912711741),(1368,70730241049186286936604787),(1370,65289816507438526236926088),(1374,139104395993295),(1398,1013424829015400495),(1399,9335169526511544565977),(1402,1585333595798208544),(1411,106394622747098993755029536),(1414,139104932864208),(1417,136904298848413),(1420,12282175630),(1426,213308745850927),(1440,8670987648019868237962),(1447,1085481323207401670),(1450,1135011021960085660),(1451,995415378242396298),(1455,11807033199941285961760),(1456,1499250),(1461,8486511180284925698087),(1465,127007553347719),(1467,1053963823470960778),(1477,9298275974030614200352),(1493,8670951612624236003466),(1502,1135033560404377661),(1509,5111736710019457214804648511569964),(1511,13651644583316340760626),(1513,9298172442927037055132),(1527,1139540462124204220),(1537,1085491220020134100),(1538,1139544862318485692),(1548,136354475475033),(1553,132506252288153),(1562,121510599188622),(1575,12282208403),(1584,12282183833),(1585,132505044328583),(1589,100615649910926),(1594,1121528813467541680),(1605,126447528566823),(1606,126456051392551),(1614,9150620988537844391975),(1677,1116992773615460380),(1689,16644489273),(1694,12215058489),(1706,995412625906122888),(1714,2039922),(1745,13893034119),(1750,1085491220020142233),(1753,1504317181419708430)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x236423f80310069 0x1a7c343814d0072 0x34019808104ea 0x2f405d80b3004a) (w 0x11ba019c00f014a 0x167403d827510ae 0x29405d802500c6 0x65a01ac033001e)) (q (w 0x167401cc40d08f6 0x9d434f81530d0e 0x2ec0598033006a 0x2d7a019c00f014a) (w 0x16c46f8bef0502 0x318c00680c90a36 0xddc130403580c2 0x4a037c8df05c6))) (q (q (w 0x177c205828107fa 0x1c6c2dc8c350032 0x1bc2d2813b0b7a 0x2c400685c5006a) (w 0x294154866b0696 0x94080805900c2 0x3c05280bb0166 0x368c08040198066)) (q (w 0x3e00780330032 0x6600680d101a9 0x1b4032810900ad 0x3d407b801f001a) (w 0x15400c859b001e 0xeec06a4025801e 0x9600680250942 0xce0ee81751561)))) (q (q (q (w 0x2c01ac04703fd 0x1b42cd8057012e 0x9401980f5003e 0x154006800f01ee) (w 0x1d243924057801e 0x3dc029871b0e3e 0x94393805700aa 0x3c086800f001a)) (q (w 0x312007c00f0486 0x263c0804025806a 0x6ec1728992806b 0x166c02840558942) (w 0x300a02bc00d00aa 0x29842e84059878e 0x264c02c843116ae 0x128400a81bb07be))) (q (q (w 0x109402886fd0b36 0x1d403f808b001e 0x15c0c5800d0e5e 0x7f4067828102aa) (w 0x7ac03380d901f6 0x5600c800d00ca 0x264c005862703dd 0x3ea02bc00d00c6)) (q (w 0x14140248059837a 0x6940f78b550336 0x12602b800b00e2 0x10e004809f0085) (w 0x3400c80150092 0x340f58066802b 0x6f200cc015022a 0x313c005804980e2))))) (q (q (q (q (w 0x5600a82390032 0x1404041851f16a9 0x6611180cf0346 0x3410381d30e25) (w 0x16c0834057801e 0x1cba02bc00d00ae 0x1c440e2871b002e 0x12942cd820700ba)) (q (w 0x31d446e4017884a 0x2bb44c981bf106a 0x6402e85a5001a 0x3402b80170942) (w 0x5e00a8065001e 0x5c11c8b1300a1 0x5e007801500ca 0x1da00cc95b00bd))) (q (q (w 0x62c0e980519326 0x27c0aa805302ee 0x2c0678c6b189e 0x167400c823b0302) (w 0x3c0068015002e 0x5e646822e802b 0x1c6a00ccaab09e9 0x34f400c405781d6)) (q (w 0x28c01280fa80b7 0x35a02ec00d002a 0x17e00a805d0012 0x46c019817900b1) (w 0x11c02680ce80b3 0x164063808b01f6 0x136c34886e30b46 0x3c006859d04ea)))) (q (q (q (w 0x1660738018809b 0x3cc02c406d8472 0x31c045806c80df 0x9d434885a300de) (w 0x17c005804d0b3a 0x10c006800f002a 0x1a2021c00d00be 0x136089887b0012)) (q (w 0x1c6c38a84d30e59 0x2409a81db009a 0x17400a800f001a 0x10c589805a809b) (w 0x289a026c04d001e 0x1f7c0df899315da 0x3c021800d009a 0x17603e8042809b))) (q (q (w 0x13402e810518d5 0xa400ac0150086 0x19ac2f480568053 0xd8c1be84fb0552) (w 0x2c4c18d8027123a 0x7fc01480610792 0x54003800d0b36 0x1400680c5001e)) (q (w 0x1f7a021c015000e 0xfc4112404d9326 0x1eb43ea87410726 0x169425f84c10bae) (w 0xd941be8aed09fa 0x22c013891d06c6 0x1844cc83c9034e 0x3c00681ff0052)))))) (q (q (q (q (q (w 0x10c1038015000e 0x1c002800d018a 0x254c1db4027802a 0xa643d845112ee) (w 0x264c03b81551755 0x3ec029802900c6 0xf24003800500b2 0x9c2ce80a10472)) (q (w 0x1e006800f002a 0x4d40ed85a3179d 0xcc02c84db0dc6 0x3ec11c859d000e) (w 0x1401380a10792 0x92003c00d002a 0x3f407a809900ca 0x1c0068c6101ee))) (q (q (w 0x19c02481ea800f 0x3d407b801f001a 0x2c4c3b4873c802b 0x2c07e800f0b36) (w 0x554485871b0bf6 0x7c11b8a3b019e 0x3dc02980f5002a 0x1522003c00d000e)) (q (w 0xbe41818b4f09f6 0x1441be884f133e 0x55400580fd000e 0x5411b8a3b019e) (w 0x7c029800f001a 0x2202003c0f501ee 0x7c0338047037a 0x5600680f701ea)))) (q (q (q (w 0x2400a8c610049 0x3dc00f800d00ce 0x1aa004c00701ea 0x8dc07a80f7003e) (w 0x1e00680070012 0x166c4e040098202 0x5600380b1014a 0x540aa859d00a9)) (q (w 0x166c00380a5001a 0x1540aa8b40802b 0x7e2ce859b0942 0x962ce82db00b5) (w 0x294058800d003e 0x1c4a00fc0070176 0xb6c007800d016a 0x7c10380070176))) (q (q (w 0x2ec16d8712804f 0x1b640554029840e 0x9c2d18063084a 0x13ac052800d0b8a) (w 0x7c00380bb05b6 0x2ec16d801f00b2 0x23c00b401f800e 0x166c4688013048e)) (q (w 0x194c05d82db0b8a 0x7c551869f0552 0x3400380b3014a 0x1c05d82db00b6) (w 0xac3d740138b3a 0x2cc38a872d0e42 0xb6c0098007014a 0x16200bc0070176))))) (q (q (q (q (w 0x4c00b80bb05b6 0x6c6aa4013800e 0x2f4c00bc09901f2 0x102424680150012) (w 0x4c00380bb014a 0xb41c24015801e 0x26f42488009145a 0x2f405d8521080a)) (q (w 0x7e0078013000e 0xad414a8b8b0e35 0x19ac00c8b5f1a36 0x251439040278552) (w 0x1bf4015c72d0e5e 0x2a8c21280270d3e 0x8f42008078805b 0x62019c0af014e))) (q (q (w 0x1bf4019823f0056 0xb455184250d3e 0x26407c801b0042 0x3400a801f0012) (w 0x4c00380a50176 0x173455a4015801e 0xbc4c980450602 0x1234202845b10ea)) (q (w 0x1c05d8409161a 0x3c009800d002a 0x10142d58394803f 0xd144d2402b801e) (w 0xbc246848f14fa 0x3400380bb021e 0x4c00f802b001e 0x19c0948000805b)))) (q (q (q (w 0x46c58c80b701e2 0x7c015802d006e 0x4c00380b1001a 0x402000c015001e) (w 0x10242468bd3002e 0x4c00380a50176 0x1d3a00bc001001e 0x1cbc39080dd0062)) (q (w 0x1bf4013801f8e5a 0x2cc55184250d3e 0x7a013c0a50176 0x109400c869f0dfa) (w 0x84019823f1546 0x26c58c80670036 0x540008017004e 0x2cc007800d0026))) (q (q (w 0x1c05280bb0162 0x4544800e8003 0x3416d804c8027 0x4e00380130176) (w 0x560008abd001d 0x540098da30011 0x1c05d80250002 0x2c6d180288027)) (q (w 0x1c05e80b1001a 0x169200ac0130002 0x4c0048b731b46 0x4007801506fa) (w 0x60038001006a 0x45b040079aca 0x3e000859e8013 0x4e1fe82930021))))))) (q (q (q (q (q (q (w 0x3c08180030019 0x91c0094003800e 0x1cec3bc8b6b0f7e 0x42009c001001a) (w 0x4639e82930232 0x1ed421e82d70295 0x3439d87990f7a 0x181c58340158002)) (q (w 0xd9435b88570906 0xafc52786630cd2 0x40c14081710862 0x124c2b28c0512a6) (w 0x3064000800d05ca 0x40c0278482802f 0x13ac60c8207002a 0x9d434884250d4a))) (q (q (w 0x1c6c2088007001e 0x17241058bca802b 0x2bd40e08335076a 0x4c29484d70cf6) (w 0x1a9406984f50d1e 0x40c009c00d084a 0x3c60c8207002e 0x1c6c00a8003000e)) (q (w 0x13d414081c2802b 0x5e00382070206 0x8ac1ff804b16d5 0xa040e581db0992) (w 0x7415484f50ca6 0x6e00680010b3e 0x400d859f0025 0x5408180170e36)))) (q (q (q (w 0xc00382071832 0x1c4436682008007 0x234a00ac00d0027 0xa9400e803f1496) (w 0x5e000800d0a36 0x8bc0c381191779 0xaa427a86530502 0x146200dc00d011e)) (q (w 0x4600d87470022 0x342cf8015002e 0x1c10380030002 0x194c645822e802b) (w 0x34103808f0552 0x22c11c82da8037 0xaa408c8653045e 0x542cf801b0e7a))) (q (q (w 0x1c1038001001a 0x77442040158e36 0x6e052800d002a 0x1fe446485e70279) (w 0x1c4c006401f8502 0xa010c007040e 0xe003802102c6 0x17ac38b80e1003d)) (q (w 0x1ca434b8281030e 0x109413a86630d3e 0x3400a80210006 0xe00382070036) (w 0x1324115808f1395 0x3400e81cb03b6 0x2c9200fc2a90ca6 0x1fdc370843100e6))))) (q (q (q (q (w 0x1dec18687af0076 0x1ccc3c0874b0eee 0x61c00f87750efa 0x13d4331869f0502) (w 0x5421282750d1e 0x167c103801b001a 0xe00380030002 0x13d414081870031)) (q (w 0xe00382070006 0x3a44208a47023d 0xb6c05d8115030e 0x400680150006) (w 0x81c00940038012 0x45b0800d000e 0x10f45834009801e 0x19a41b2864910ae))) (q (q (w 0x1cb41a185470cc6 0x2e439d40138a36 0x146c60c80130e8a 0x1c103800d002e) (w 0x1c4c0008b61001e 0x2d840038207001a 0x45b0871b0002 0x13d4140801e8027)) (q (w 0x2d8400382070012 0x1c6c00780130002 0x42004c00116c2 0x45b08007040e) (w 0x1c6c007800d0012 0xb6a004c00116c2 0x2c4c16d4011830e 0x4e00180090206)))) (q (q (q (w 0x1ca2008c0110011 0x1a5c0df8aed144e 0x198c0088281057a 0x40c0098207084a) (w 0x340018b610012 0x5943cc40038002 0x8c41248c9c8013 0x4626d864d0992)) (q (w 0xbfc0c880990791 0x5611b86648027 0x400680a50025 0x176428140138006) (w 0xc943f780710ada 0x5e0d281ef02be 0x6e0068007021d 0x297c1a680bb1255))) (q (q (w 0x1c944c98a3f0e3e 0x3400d871b110a 0x2b200dc00f0006 0x64c47a800b0132) (w 0x25e42ee820f0112 0x73422a85cb007a 0x3405289cd002e 0x146c11380030002)) (q (w 0x1f141c189a28017 0x2c172856512a6 0x3594113851b15de 0x34cc00c400b8002) (w 0x76c008871a802f 0x35407a81a50116 0x359400580170176 0x3c006801b0002)))))) (q (q (q (q (w 0x1c8c025872c8017 0x19ac5af81bb056a 0x14da00bc00d0552 0x65c0438039079a) (w 0x21400887230e4e 0x30c05f80b303b6 0xa0400b8155026e 0xaa434c866b16be)) (q (w 0x34113800909ca 0x2600780070016 0xa540c3846f0ea5 0x1a943978b5f0502) (w 0x2e15484250cd6 0x2600680070012 0x344a98587146d 0x215c19e40118002))) (q (q (w 0x10c40068b5f0cd2 0x1f144d188670502 0x359421182270022 0x6c28d80090002) (w 0x2ddc2ef4011801e 0x73c2b480050046 0x741b28a530396 0x46b2812d081a)) (q (w 0x2d7c1408723001a 0x4400982a90cd6 0x400682271aca 0x1600d8009001e) (w 0x340028d650015 0x76c45f40058002 0x3dc0458047019e 0x2ec08c80f501aa)))) (q (q (q (w 0x1c9451f871b110a 0xc006800f000a 0x3dc04c8040800b 0x2600180fd01f2) (w 0x308c20288751b59 0x1c7c27187248017 0x6aa008c729191a 0x1af432181d704ca)) (q (w 0x1c7c392801105ae 0x9244c98729191a 0x1cb438d800d001e 0x140058007800e) (w 0x36cc38f400b8006 0x3e0df8725144e 0x3c0a788871779 0x1cb412485270d02))) (q (w 0x1c6c0048d6500a6 0x167c00188190016 0x40068005000e 0x2d8400180fd002a) (w 0x2 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  intro h8 h32 h55 h59 h61 h72 h79 h80 h95 h107 h123 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u43 := (R (R (R Z3907 u8 8) u72 72) u107 107)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1293 18),Z2262,(R u63 (R u32 Z3274 32) 63)⟩,⟨(R u65 Z449 65),Z1500,Z2456,Z3684⟩,⟨(R u32 Z793 32),(R u98 Z1838 98),(R (R Z2748 u119 119) u125 125),Z3875⟩,⟨(R u18 Z1077 18),Z2054,(R Z2990 u50 50),Z4048⟩⟩,⟨⟨(R u65 Z126 65),Z1341,Z2311,Z3445⟩,⟨(R u79 Z555 79),Z1545,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3745⟩,⟨(R Z941 u17 17),Z1893,Z2787,(R (R Z3908 u8 8) u72 72)⟩,⟨Z1132,Z2109,(R u127 (R u123 Z3057 123) 127),Z4111⟩⟩,⟨⟨(R u1 Z213 1),(R u32 Z1395 32),Z2339,Z3542⟩,⟨(R u79 Z646 79),(R u32 Z1630 32),Z2647,Z3799⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),Z2897,Z3936⟩,⟨(R u32 Z1184 32),(R u98 Z2160 98),Z3112,Z4153⟩⟩,⟨⟨(R u79 Z344 79),(R Z1442 u96 96),Z2370,Z3613⟩,⟨Z687,Z1779,Z2691,Z3835⟩,⟨Z1039,(R (R Z2009 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z4017⟩,⟨Z1242,(R u43 Z2224 43),(R (R Z3227 u125 125) u128 128),Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1303 18),Z2268,Z3323⟩,⟨(R Z510 u66 66),(R u32 Z1504 32),Z2472,Z3716⟩,⟨(R u82 Z907 82),Z1854,(R (R Z2752 u119 119) u125 125),Z3881⟩,⟨(R u18 Z1089 18),Z2064,Z2998,Z4056⟩⟩,⟨⟨(R u65 Z130 65),Z1355,(R (R Z2325 u111 111) u125 125),Z3489⟩,⟨(R Z613 u80 80),(R u63 (R u32 Z1557 32) 63),Z2604,Z3760⟩,⟨Z951,(R Z1900 u97 97),Z2799,(R (R Z3914 u8 8) u72 72)⟩,⟨(R Z1153 u55 55),Z2117,Z3085,Z4127⟩⟩,⟨⟨(R u65 Z233 65),(R u32 Z1401 32),Z2349,Z3572⟩,⟨Z654,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2655,Z3805⟩,⟨(R u82 Z1000 82),(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128),Z3943⟩,⟨(R u32 Z1197 32),(R u43 Z2171 43),Z3196,Z4157⟩⟩,⟨⟨Z406,(R Z1469 u61 61),Z2377,Z3618⟩,⟨(R Z718 u80 80),Z1799,(R Z2699 u114 114),Z3847⟩,⟨Z1051,Z2014,(R u123 Z2942 123),Z4025⟩,⟨Z1251,(R u43 Z2229 43),(R u63 Z3236 63),Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1322 82),Z2276,Z3328⟩,⟨(R u43 Z528 43),(R u32 Z1513 32),(R (R (R Z2486 u80 80) u111 111) u128 128),Z3722⟩,⟨Z922,Z1868,Z2767,Z3885⟩,⟨(R u82 Z1109 82),Z2074,Z3010,Z4062⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R Z1367 u59 59),Z2329,Z3496⟩,⟨(R Z617 u80 80),(R u63 Z1571 63),(R (R Z2619 u55 55) u59 59),Z3765⟩,⟨(R Z964 u81 81),(R u34 Z1910 34),Z2859,Z3918⟩,⟨Z1158,(R u34 Z2131 34),(R Z3093 u59 59),Z4131⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u32 Z1407 32),Z2358,Z3578⟩,⟨(R u79 Z659 79),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2670 u50 50),Z3813⟩,⟨(R u82 Z1010 82),(R Z1982 u55 55),(R (R Z2910 u119 119) u128 128),Z3951⟩,⟨Z1215,(R u43 Z2179 43),(R Z3201 u61 61),Z4161⟩⟩,⟨⟨(R u1 Z423 1),Z1479,(R u63 Z2390 63),Z3635⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u34 Z1810 34),(R (R Z2721 u55 55) u61 61),Z3858⟩,⟨Z1064,Z2025,Z2965,Z4032⟩,⟨Z1267,(R u43 Z2233 43),(R u63 Z3266 63),Z1267⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1329 82),(R Z2300 u61 61),Z3337⟩,⟨(R u79 Z543 79),Z1533,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3735⟩,⟨Z935,Z1880,(R Z2779 u50 50),(R (R Z3900 u8 8) u72 72)⟩,⟨(R u82 Z1119 82),Z2083,(R u127 (R u123 Z3045 123) 127),Z4105⟩⟩,⟨⟨(R u1 Z206 1),(R u123 Z1383 123),Z2333,Z3524⟩,⟨Z638,(R u32 Z1620 32),(R u123 Z2634 123),Z3787⟩,⟨(R u18 Z972 18),(R u34 Z1918 34),(R Z2880 u55 55),Z3930⟩,⟨(R (R Z1179 u95 95) u119 119),(R u98 Z2148 98),(R u123 Z3100 123),Z4137⟩⟩,⟨⟨(R u79 Z340 79),Z1428,Z2365,Z3593⟩,⟨Z669,(R u43 Z1764 43),Z2679,Z3826⟩,⟨Z1027,Z1997,Z2922,Z3957⟩,⟨(R (R Z1234 u72 72) u96 96),(R (R u43 Z2193 43) u59 59),Z3223,Z4165⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1495 u95 95) u125 125),Z2435,Z3644⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u98 Z1827 98),Z2732,Z3866⟩,⟨(R Z1071 u81 81),Z2042,Z2972,Z4041⟩,⟨Z1280,Z2241,(R u63 Z3270 63),Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z1297 18),Z2265,Z3317⟩,⟨(R u65 Z450 65),(R u32 Z1501 32),Z2458,Z3686⟩,⟨(R u32 Z796 32),(R u98 Z1839 98),(R Z2749 u119 119),Z3876⟩,⟨(R u18 Z1081 18),(R Z2059 u72 72),(R Z2991 u50 50),Z4049⟩⟩,⟨⟨(R u65 Z127 65),Z1343,Z2320,Z3446⟩,⟨(R Z562 u107 107),Z1546,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3756⟩,⟨Z948,Z1894,Z2788,(R (R Z3909 u8 8) u72 72)⟩,⟨Z1135,(R (R Z2112 u97 97) u107 107),(R u127 (R u123 Z3062 123) 127),Z4112⟩⟩,⟨⟨(R u65 Z226 65),Z1398,Z2341,Z3543⟩,⟨(R u79 Z647 79),(R u32 Z1631 32),Z2652,Z3800⟩,⟨(R u82 Z997 82),(R u98 Z1942 98),Z2898,Z3937⟩,⟨Z1186,(R u98 Z2161 98),(R Z3123 u128 128),Z4154⟩⟩,⟨⟨Z345,Z1447,Z2371,Z3614⟩,⟨Z694,Z1791,Z2692,Z3837⟩,⟨Z1043,(R (R Z2010 u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z4018⟩,⟨Z1245,(R u43 Z2226 43),(R Z3228 u125 125),Z1245⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1306 18),Z2269,Z3324⟩,⟨Z512,Z1507,(R (R Z2482 u111 111) u128 128),Z3718⟩,⟨(R u82 Z910 82),Z1855,Z2753,Z3882⟩,⟨(R u18 Z1094 18),(R u43 Z2065 43),Z3003,Z4059⟩⟩,⟨⟨Z139,(R Z1363 u59 59),(R (R Z2326 u111 111) u125 125),Z3491⟩,⟨(R Z614 u80 80),(R u63 (R u32 Z1560 32) 63),Z2610,Z3762⟩,⟨Z960,(R Z1901 u97 97),(R Z2802 u114 114),(R (R Z3915 u8 8) u72 72)⟩,⟨(R Z1154 u55 55),(R u34 Z2119 34),Z3086,Z4128⟩⟩,⟨⟨(R u65 Z237 65),Z1403,Z2354,Z3574⟩,⟨(R u79 Z656 79),(R u98 Z1735 98),Z2656,Z3806⟩,⟨(R u82 Z1007 82),Z1958,(R (R Z2907 u119 119) u128 128),Z3944⟩,⟨(R u32 Z1200 32),(R u43 Z2172 43),(R Z3198 u61 61),Z4158⟩⟩,⟨⟨(R u1 Z417 1),(R Z1470 u61 61),Z2380,Z3619⟩,⟨(R Z719 u80 80),(R u34 Z1800 34),Z2700,Z3848⟩,⟨Z1052,Z2016,Z2947,Z4028⟩,⟨(R Z1256 u17 17),(R u43 Z2230 43),(R u63 Z3246 63),(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1323 82),Z2281,Z3331⟩,⟨(R u43 Z532 43),(R u32 Z1515 32),Z2488,Z3724⟩,⟨Z924,Z1872,Z2768,Z3886⟩,⟨(R u82 Z1113 82),(R u43 Z2076 43),(R Z3013 u114 114),Z4063⟩⟩,⟨⟨(R (R Z193 u66 66) u72 72),(R u123 Z1371 123),Z2330,Z3498⟩,⟨Z618,(R u32 Z1607 32),(R (R Z2620 u55 55) u59 59),Z3773⟩,⟨(R Z966 u81 81),(R u34 Z1911 34),Z2872,Z3923⟩,⟨Z1167,(R u34 Z2132 34),(R Z3094 u59 59),Z4132⟩⟩,⟨⟨Z300,(R u32 Z1412 32),Z2359,Z3579⟩,⟨(R u79 Z660 79),Z1746,(R Z2671 u50 50),Z3816⟩,⟨(R u82 Z1011 82),(R Z1983 u55 55),(R Z2911 u128 128),Z3952⟩,⟨(R (R Z1229 u72 72) u96 96),(R u43 Z2183 43),Z3220,Z4162⟩⟩,⟨⟨(R u1 Z424 1),Z1481,(R u63 (R u43 Z2394 43) 63),Z3639⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u34 Z1811 34),(R (R Z2722 u55 55) u61 61),Z3859⟩,⟨Z1065,Z2028,Z2966,Z4034⟩,⟨Z1268,Z2235,(R u63 Z3267 63),Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1331 82),(R Z2302 u61 61),Z3339⟩,⟨(R u79 Z544 79),Z1534,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3737⟩,⟨Z936,Z1881,Z2781,(R (R Z3901 u8 8) u72 72)⟩,⟨(R u82 Z1120 82),(R Z2089 u33 33),(R u127 (R u123 Z3049 123) 127),Z4108⟩⟩,⟨⟨(R u1 Z207 1),(R u123 Z1387 123),Z2335,Z3536⟩,⟨(R Z639 u15 15),(R u32 Z1623 32),(R u123 Z2635 123),Z3789⟩,⟨(R u18 Z974 18),(R u34 Z1922 34),(R Z2881 u55 55),Z3931⟩,⟨(R (R Z1180 u95 95) u119 119),(R u98 Z2151 98),(R u123 Z3101 123),Z4138⟩⟩,⟨⟨(R u79 Z341 79),Z1436,Z2367,Z3594⟩,⟨Z671,(R u43 Z1766 43),Z2680,Z3829⟩,⟨Z1032,(R (R Z2005 u111 111) u119 119),Z2932,Z3958⟩,⟨Z1235,(R (R u43 Z2195 43) u59 59),(R (R Z3224 u125 125) u128 128),Z4166⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1496 u95 95) u125 125),Z2446,Z3661⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1828 98),Z2736,Z3868⟩,⟨(R Z1072 u81 81),Z2043,Z2977,Z4044⟩,⟨(R Z1285 u81 81),Z2242,(R u63 (R u32 Z3271 32) 63),(R Z1285 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1299 18),Z2266,Z3318⟩,⟨(R u65 Z452 65),(R u32 Z1502 32),Z2459,Z3704⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),Z3879⟩,⟨(R u18 Z1083 18),(R Z2060 u72 72),Z2992,Z4053⟩⟩,⟨⟨(R u65 Z128 65),Z1344,(R (R Z2323 u111 111) u125 125),Z3456⟩,⟨Z565,(R Z1547 u96 96),Z2594,Z3758⟩,⟨Z949,Z1898,Z2793,(R (R Z3912 u8 8) u72 72)⟩,⟨Z1141,(R (R Z2114 u97 97) u107 107),(R u123 (R Z3068 u107 107) 123),Z4113⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1399 32),Z2343,Z3546⟩,⟨(R u79 Z648 79),(R u32 Z1632 32),Z2653,Z3801⟩,⟨(R u82 Z998 82),(R u98 Z1943 98),Z2901,Z3938⟩,⟨(R u32 Z1187 32),(R u98 Z2163 98),Z3177,Z4155⟩⟩,⟨⟨(R u79 Z346 79),Z1452,Z2374,Z3615⟩,⟨Z695,(R (R Z1793 u97 97) u107 107),(R Z2696 u114 114),Z3839⟩,⟨(R Z1046 u17 17),Z2011,(R u123 Z2940 123),Z4022⟩,⟨Z1247,(R u43 Z2227 43),(R Z3229 u128 128),Z1247⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1316 82),(R Z2270 u107 107),Z3325⟩,⟨(R u43 Z516 43),Z1510,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3719⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1866,Z2755,Z3883⟩,⟨(R u82 Z1103 82),(R u43 Z2067 43),Z3004,Z4060⟩⟩,⟨⟨Z176,(R Z1364 u59 59),(R Z2327 u125 125),Z3493⟩,⟨Z615,(R u63 (R u32 Z1562 32) 63),(R (R Z2615 u55 55) u59 59),Z3763⟩,⟨Z961,(R Z1903 u97 97),(R Z2804 u114 114),(R (R Z3916 u8 8) u72 72)⟩,⟨(R Z1155 u55 55),(R u34 Z2122 34),Z3091,Z4129⟩⟩,⟨⟨(R u65 Z238 65),Z1404,Z2356,Z3575⟩,⟨(R u79 Z657 79),(R u98 Z1736 98),Z2664,Z3809⟩,⟨(R u82 Z1008 82),Z1962,(R Z2908 u119 119),Z3945⟩,⟨(R Z1205 u8 8),(R u43 Z2174 43),(R Z3199 u61 61),Z4159⟩⟩,⟨⟨(R u1 Z420 1),(R Z1471 u61 61),(R u63 Z2385 63),Z3620⟩,⟨(R Z720 u80 80),(R u34 Z1801 34),Z2710,Z3849⟩,⟨Z1057,Z2017,Z2958,Z4030⟩,⟨(R Z1260 u17 17),(R u43 Z2231 43),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1325 82),(R Z2297 u61 61),Z3333⟩,⟨(R Z533 u15 15),(R u32 Z1516 32),Z2499,Z3725⟩,⟨Z926,(R Z1875 u33 33),(R Z2776 u50 50),(R (R Z3895 u8 8) u72 72)⟩,⟨(R u82 Z1114 82),(R u43 Z2077 43),(R Z3015 u114 114),Z4064⟩⟩,⟨⟨Z194,Z1381,Z2331,Z3517⟩,⟨Z628,(R u32 Z1617 32),(R u123 Z2622 123),Z3774⟩,⟨(R Z967 u81 81),(R u34 Z1916 34),Z2875,Z3924⟩,⟨(R Z1176 u95 95),(R u34 Z2134 34),(R Z3096 u59 59),Z4135⟩⟩,⟨⟨Z316,(R u32 Z1413 32),Z2361,Z3589⟩,⟨Z663,(R u43 Z1751 43),(R Z2673 u50 50),Z3817⟩,⟨Z1023,(R Z1984 u55 55),Z2912,Z3955⟩,⟨(R (R Z1232 u72 72) u96 96),(R u43 Z2185 43),Z3221,Z4163⟩⟩,⟨⟨(R u65 Z434 65),Z1490,(R u63 Z2396 63),Z3641⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u34 Z1813 34),(R (R Z2724 u55 55) u61 61),Z3860⟩,⟨Z1069,Z2039,Z2969,Z4038⟩,⟨Z1273,Z2236,(R u63 (R u32 Z3268 32) 63),Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1332 82),Z2307,Z3341⟩,⟨Z546,Z1535,Z2525,Z3738⟩,⟨Z937,Z1886,Z2782,(R (R Z3902 u8 8) u72 72)⟩,⟨Z1129,Z2096,(R u127 (R u123 Z3051 123) 127),Z4109⟩⟩,⟨⟨(R u1 Z211 1),(R Z1388 u95 95),Z2336,Z3538⟩,⟨(R Z640 u15 15),(R u32 Z1628 32),(R u123 Z2640 123),Z3792⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R Z2883 u55 55),Z3934⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2154 98),(R u123 Z3105 123),Z4139⟩⟩,⟨⟨Z342,Z1440,Z2368,Z3595⟩,⟨Z674,(R Z1769 u33 33),Z2681,Z3830⟩,⟨Z1037,(R Z2006 u111 111),(R (R Z2933 u59 59) u61 61),Z3959⟩,⟨Z1236,(R (R u43 Z2196 43) u59 59),(R (R Z3225 u125 125) u128 128),Z4167⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1497 u95 95) u125 125),Z2450,Z3680⟩,⟨(R u32 Z789 32),(R u98 Z1836 98),Z2745,Z3873⟩,⟨(R Z1074 u81 81),Z2045,Z2978,Z4045⟩,⟨(R Z1286 u81 81),Z2249,(R u63 Z3272 63),(R Z1286 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1302 18),Z2267,Z3321⟩,⟨Z486,(R u32 Z1503 32),Z2460,Z3706⟩,⟨(R u82 Z906 82),Z1852,(R Z2751 u125 125),Z3880⟩,⟨(R u18 Z1088 18),(R Z2063 u72 72),Z2997,Z4055⟩⟩,⟨⟨(R u65 Z129 65),Z1349,(R Z2324 u111 111),Z3488⟩,⟨(R Z612 u80 80),(R Z1552 u96 96),Z2598,Z3759⟩,⟨Z950,(R Z1899 u97 97),Z2794,(R (R Z3913 u8 8) u72 72)⟩,⟨(R Z1151 u55 55),(R Z2115 u97 97),Z3071,Z4124⟩⟩,⟨⟨(R u65 Z232 65),(R u32 Z1400 32),Z2345,Z3559⟩,⟨Z652,(R u34 Z1720 34),Z2654,Z3803⟩,⟨(R u82 Z999 82),(R u98 Z1944 98),Z2904,Z3939⟩,⟨(R u32 Z1191 32),Z2166,Z3194,Z4156⟩⟩,⟨⟨(R Z349 u72 72),Z1464,Z2375,Z3616⟩,⟨Z704,(R (R Z1796 u97 97) u107 107),(R Z2697 u114 114),Z3840⟩,⟨(R Z1048 u17 17),Z2013,(R u123 Z2941 123),Z4024⟩,⟨Z1248,(R u43 Z2228 43),(R u63 Z3235 63),Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1319 82),(R Z2273 u107 107),Z3327⟩,⟨(R u43 Z522 43),(R u32 Z1512 32),(R (R (R Z2485 u80 80) u111 111) u128 128),Z3721⟩,⟨Z917,Z1867,Z2762,Z3884⟩,⟨(R u82 Z1107 82),Z2070,Z3007,Z4061⟩⟩,⟨⟨Z187,(R Z1366 u59 59),(R (R Z2328 u111 111) u125 125),Z3495⟩,⟨(R Z616 u80 80),(R u63 Z1566 63),(R (R Z2616 u55 55) u59 59),Z3764⟩,⟨Z962,(R u34 Z1906 34),(R Z2805 u114 114),(R (R Z3917 u8 8) u72 72)⟩,⟨Z1156,(R u34 Z2125 34),(R Z3092 u59 59),Z4130⟩⟩,⟨⟨(R u65 Z239 65),(R u32 Z1406 32),Z2357,Z3577⟩,⟨(R u79 Z658 79),(R u98 Z1739 98),Z2665,Z3810⟩,⟨(R u82 Z1009 82),(R Z1979 u55 55),(R (R Z2909 u119 119) u128 128),Z3949⟩,⟨Z1212,(R u43 Z2177 43),(R Z3200 u61 61),Z4160⟩⟩,⟨⟨(R u1 Z421 1),(R Z1473 u61 61),(R u63 (R u43 Z2388 43) 63),Z3632⟩,⟨Z722,(R u34 Z1802 34),Z2719,Z3854⟩,⟨Z1063,Z2019,(R Z2963 u125 125),Z4031⟩,⟨Z1262,(R u43 Z2232 43),(R u63 Z3265 63),Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1328 82),(R Z2299 u61 61),Z3335⟩,⟨(R u79 Z539 79),Z1532,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3733⟩,⟨Z934,(R Z1877 u33 33),(R Z2778 u50 50),(R (R Z3896 u8 8) u72 72)⟩,⟨(R u82 Z1115 82),(R u43 Z2080 43),(R Z3017 u114 114),Z4104⟩⟩,⟨⟨(R u1 Z205 1),(R u123 Z1382 123),Z2332,Z3521⟩,⟨Z637,(R u32 Z1618 32),(R u123 Z2629 123),Z3784⟩,⟨(R u18 Z971 18),(R u34 Z1917 34),Z2878,Z3928⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2145 98),(R u123 Z3099 123),Z4136⟩⟩,⟨⟨Z319,Z1423,Z2363,Z3591⟩,⟨Z664,(R u43 Z1763 43),Z2678,Z3823⟩,⟨Z1025,Z1988,Z2921,Z3956⟩,⟨(R (R Z1233 u72 72) u96 96),(R (R u43 Z2191 43) u59 59),Z3222,Z4164⟩⟩,⟨⟨(R u65 Z437 65),(R Z1494 u95 95),(R u63 (R u43 Z2399 43) 63),Z3642⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u98 Z1826 98),(R (R Z2726 u55 55) u61 61),Z3861⟩,⟨(R Z1070 u81 81),Z2040,Z2971,Z4040⟩,⟨Z1274,Z2240,(R u63 Z3269 63),Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1334 82),Z2309,Z3422⟩,⟨(R u79 Z550 79),Z1536,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3739⟩,⟨(R Z940 u17 17),Z1892,Z2783,(R (R Z3906 u8 8) u72 72)⟩,⟨Z1130,Z2097,(R u127 (R u123 Z3055 123) 127),Z4110⟩⟩,⟨⟨(R u1 Z212 1),Z1394,Z2337,Z3540⟩,⟨(R u79 Z645 79),(R u32 Z1629 32),(R Z2643 u119 119),Z3794⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R Z2884 u55 55),Z3935⟩,⟨Z1182,(R u98 Z2157 98),Z3111,Z4140⟩⟩,⟨⟨(R u79 Z343 79),(R Z1441 u96 96),Z2369,Z3596⟩,⟨Z675,Z1778,Z2690,Z3833⟩,⟨Z1038,(R (R Z2008 u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3960⟩,⟨Z1239,Z2223,(R (R Z3226 u125 125) u128 128),Z1239⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1499 u95 95) u125 125),Z2453,Z3683⟩,⟨Z790,(R u98 Z1837 98),(R (R Z2747 u119 119) u125 125),Z3874⟩,⟨Z1076,Z2051,(R Z2989 u50 50),Z4046⟩,⟨(R u18 Z1290 18),Z2261,(R u63 (R u32 Z3273 32) 63),(R u18 Z1290 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
