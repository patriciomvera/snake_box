import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2463446 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 466997) (lf 1085497268139327664) (lf 141838208024582)) (node (lf 12013756563) (lf 7181262859) (lf 3522863) (lf 12013756563)) (node (lf 8043618172539877081226) (lf 118761350283414) (lf 138548935098396) (lf 8043618172539877081226)) (node (lf 837765199746654346) (lf 106390194929471084095537232) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 110511187435657) (lf 103366643826842) (lf 7852597337) (lf 110511187435657)) (node (lf 2080563207) (lf 15906513101) (lf 3293533) (lf 2080563207)) (node (lf 87421510402190) (lf 121510733439179) (lf 138553498501216) (lf 87421510402190)) (node (lf 11142112670088899674150) (lf 7584161865) (lf 11142112670088899674150) (lf 11142112670088899674150))) (node (node (lf 86321394720907) (lf 516155) (lf 139104060407996) (lf 86321394720907)) (node (lf 972878684850667656) (lf 7583965201) (lf 3482023) (lf 972878684850667656)) (node (lf 1417385) (lf 51133398229021) (lf 1417385) (lf 1417385)) (node (lf 132503030849709) (lf 68727060930667) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 96217938927759) (lf 14027399367) (lf 3449251) (lf 96217938927759)) (node (lf 102814874558611) (lf 14698569875) (lf 3506559) (lf 102814874558611)) (node (lf 12416524425) (lf 139103053766813) (lf 12416524425) (lf 12416524425)) (node (lf 4094107701) (lf 1135039063399416012) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 9799024774) (lf 1531963) (lf 203417436438578) (lf 9799024774)) (node (lf 10182981059645284720658) (lf 119860459298954) (lf 3522875) (lf 10182981059645284720658)) (node (lf 121508719730837) (lf 6510288921) (lf 128653464518686) (lf 121508719730837)) (node (lf 3020251149) (lf 123709823844560) (lf 3020251149) (lf 3020251149))) (node (node (lf 5033385995) (lf 68723570860085) (lf 1693423836420833336) (lf 5033385995)) (node (lf 10671562903) (lf 5436432399) (lf 3424615) (lf 10671562903)) (node (lf 87421510402190) (lf 120960977617098) (lf 87421510402190) (lf 87421510402190)) (node (lf 97318524510375) (lf 15638003880) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 1140973575) (lf 178126521466952) (lf 210015311609918) (lf 1140973575)) (node (lf 32437673631771) (lf 123709085556881) (lf 3252619) (lf 32437673631771)) (node (lf 1368103) (lf 68725987057741) (lf 1368103) (lf 1368103)) (node (lf 132503030833297) (lf 68727060930637) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 114908697043081) (lf 15638077641) (lf 3383707) (lf 114908697043081)) (node (lf 120409073885339) (lf 6241820693) (lf 86871082516496) (lf 120409073885339)) (node (lf 58827831877675) (lf 123709890863261) (lf 58827831877675) (lf 58827831877675)) (node (lf 16443154611) (lf 1974385) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 10134610055) (lf 11584834534455804051498) (lf 958549) (lf 10134610055)) (node (lf 117110136283283) (lf 6241755211) (lf 3227973) (lf 117110136283283)) (node (lf 990895282651873428) (lf 15101272217) (lf 1523770) (lf 990895282651873428)) (node (lf 11879686315) (lf 123709823844560) (lf 11879686315) (lf 11879686315))) (node (node (lf 13624254603) (lf 139100906021045) (lf 14020102025498824900700) (lf 13624254603)) (node (lf 1253401) (lf 1504253957554880526) (lf 3441003) (lf 1253401)) (node (lf 18144022437905) (lf 990912328639266970) (lf 18144022437905) (lf 18144022437905)) (node (lf 96768768688270) (lf 1630362445917470762) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 3154239499) (lf 14228750536) (lf 1056881) (lf 3154239499)) (node (lf 50029859659795) (lf 132505178546321) (lf 3375485) (lf 50029859659795)) (node (lf 11275657350) (lf 123709890978005) (lf 11275657350) (lf 11275657350)) (node (lf 434227) (lf 13429788193594314162220) (lf 434227) (lf 434227))) (node (node (lf 936845489248239752) (lf 15638012041) (lf 3522847) (lf 936845489248239752)) (node (lf 120407194820747) (lf 14832836821) (lf 131951059927056) (lf 120407194820747)) (node (lf 10994520702001000833034) (lf 8265136760400524181660) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 12685058197) (lf 13577380161132188794928) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 7305658333200028598407) (lf 103916399648923) (lf 8389566517) (lf 7305658333200028598407)) (node (lf 954862087519248530) (lf 14027432139) (lf 3490127) (lf 954862087519248530)) (node (lf 86441664369572614550798358) (lf 1794139) (lf 1966192) (lf 86441664369572614550798358)) (node (lf 15906250925) (lf 196819561496614) (lf 15906250925) (lf 15906250925))) (node (node (lf 11476885643) (lf 139100905971869) (lf 139104127525053) (lf 11476885643)) (node (lf 828746454143238280) (lf 6510223433) (lf 3309933) (lf 828746454143238280)) (node (lf 53328528777241) (lf 53332555817037) (lf 53328528777241) (lf 53328528777241)) (node (lf 62125695688721) (lf 15839617194) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 87420906365067) (lf 13490512007) (lf 3187075) (lf 87420906365067)) (node (lf 87421711769747) (lf 6107603027) (lf 3383707) (lf 87421711769747)) (node (lf 11342766217) (lf 139103053766869) (lf 11342766217) (lf 11342766217)) (node (lf 3959840787) (lf 139104127639757) (lf 3959840787) (lf 3959840787))) (node (node (lf 5570453523) (lf 7181279307) (lf 3309867) (lf 5570453523)) (node (lf 8043492070650799079562) (lf 1777875) (lf 138548666662936) (lf 8043492070650799079562)) (node (lf 102816082649227) (lf 6376087583) (lf 102816082649227) (lf 102816082649227)) (node (lf 1396149973103820822) (lf 132506990739664) (lf 1396149973103820822) (lf 1396149973103820822))))) (node (node (node (node (lf 1138823) (lf 466985) (lf 7852417075) (lf 1138823)) (node (lf 14161240211) (lf 120410282221707) (lf 3424567) (lf 14161240211)) (node (lf 85835946946058649289785356) (lf 1777753) (lf 1294366) (lf 85835946946058649289785356)) (node (lf 1053937981860438154) (lf 106390194929471084095537184) (lf 1053937981860438154) (lf 1053937981860438154))) (node (node (lf 110512261177481) (lf 103366643761306) (lf 7852466233) (lf 110512261177481)) (node (lf 87421443301523) (lf 14027432077) (lf 3318163) (lf 87421443301523)) (node (lf 10671571094) (lf 121510733439131) (lf 131957099724906) (lf 10671571094)) (node (lf 11142112670088899674126) (lf 860233) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 95118293082253) (lf 4228341791) (lf 1139544861982818492) (lf 95118293082253)) (node (lf 1269787) (lf 62128917192781) (lf 3359091) (lf 1269787)) (node (lf 1482921) (lf 68725718605853) (lf 1482921) (lf 1482921)) (node (lf 97318524493969) (lf 62129722712141) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 96217938911371) (lf 14564270279) (lf 3482023) (lf 96217938911371)) (node (lf 120407060603027) (lf 119860996235410) (lf 3539327) (lf 120407060603027)) (node (lf 15637881001) (lf 139103322218709) (lf 15637881001) (lf 15637881001)) (node (lf 12416622771) (lf 1080994218401956012) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 1105927) (lf 33539064487979) (lf 203416228479026) (lf 1105927)) (node (lf 86321931657363) (lf 128656552321162) (lf 3350935) (lf 86321931657363)) (node (lf 121508719730829) (lf 15101272277) (lf 131951999451166) (lf 121508719730829)) (node (lf 7315234859) (lf 15101296856) (lf 7315234859) (lf 7315234859))) (node (node (lf 5033517067) (lf 68723570860077) (lf 1693423835615526968) (lf 5033517067)) (node (lf 10268893319) (lf 5033746447) (lf 3457383) (lf 10268893319)) (node (lf 18144022470681) (lf 990912328639266970) (lf 18144022470681) (lf 18144022470681)) (node (lf 97318524510351) (lf 1925227) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 2080514063) (lf 1679561) (lf 1056893) (lf 2080514063)) (node (lf 50029859676187) (lf 132505178579089) (lf 3375481) (lf 50029859676187)) (node (lf 335911) (lf 53332555702301) (lf 335911) (lf 335911)) (node (lf 132503030800529) (lf 68727060930605) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 792713258540826760) (lf 14027399305) (lf 3178773) (lf 792713258540826760)) (node (lf 102815008776339) (lf 14564368595) (lf 1179664) (lf 102815008776339)) (node (lf 32438747488267) (lf 139103322218653) (lf 32438747488267) (lf 32438747488267)) (node (lf 12685090997) (lf 62129722695729) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 11208351879) (lf 11584834534455804051482) (lf 958517) (lf 11208351879)) (node (lf 99516339658901) (lf 7315497035) (lf 3293509) (lf 99516339658901)) (node (lf 990895282651873420) (lf 14564270233) (lf 1785946) (lf 990895282651873420)) (node (lf 12684992683) (lf 876643) (lf 12684992683) (lf 12684992683))) (node (node (lf 10403045515) (lf 103916399599773) (lf 14020102025498824900668) (lf 10403045515)) (node (lf 48932092846103) (lf 1712209) (lf 3457387) (lf 48932092846103)) (node (lf 53328528793625) (lf 120410617757850) (lf 53328528793625) (lf 53328528793625)) (node (lf 96768768655502) (lf 1630361895557480490) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 2080497671) (lf 1630279) (lf 1056865) (lf 2080497671)) (node (lf 32437673615371) (lf 132506252353681) (lf 3391869) (lf 32437673615371)) (node (lf 3825541159) (lf 123709890977997) (lf 3825541159) (lf 3825541159)) (node (lf 3959857203) (lf 139104396091627) (lf 3959857203) (lf 3959857203))) (node (node (lf 1204243) (lf 8560262142083443769480) (lf 3178789) (lf 1204243)) (node (lf 120409073901723) (lf 16443449557) (lf 138548129792016) (lf 120409073901723)) (node (lf 102816082665643) (lf 6510338139) (lf 102816082665643) (lf 102816082665643)) (node (lf 16443220149) (lf 13577380161131920359472) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 84122371432583) (lf 103916399583387) (lf 139104664330421) (lf 84122371432583)) (node (lf 1237015) (lf 14832738507) (lf 3391835) (lf 1237015)) (node (lf 86441664369572614550798350) (lf 12765570287955625000986) (lf 2064508) (lf 86441664369572614550798350)) (node (lf 12684992653) (lf 196819561267238) (lf 12684992653) (lf 12684992653))) (node (node (lf 13624369291) (lf 139100905906333) (lf 139104597410012) (lf 13624369291)) (node (lf 972861642219094152) (lf 7583965257) (lf 3342701) (lf 972861642219094152)) (node (lf 53328528777233) (lf 68725987057755) (lf 53328528777233) (lf 53328528777233)) (node (lf 62125695672337) (lf 129758144315562) (lf 62125695672337) (lf 62125695672337))) (node (node (lf 96216999387275) (lf 13423403142) (lf 3293443) (lf 96216999387275)) (node (lf 87421711769739) (lf 6107586579) (lf 3408255) (lf 87421711769739)) (node (lf 15637749927) (lf 121510733455517) (lf 15637749927) (lf 15637749927)) (node (lf 102816485367955) (lf 139104127639725) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 10134659219) (lf 5167996939) (lf 3326251) (lf 10134659219)) (node (lf 8043618172539944263826) (lf 1777863) (lf 86871887822876) (lf 8043618172539944263826)) (node (lf 129205167055019) (lf 778271) (lf 129205167055019) (lf 129205167055019)) (node (lf 1396149973103722518) (lf 132506990739632) (lf 1396149973103722518) (lf 1396149973103722518))))) (node (node (node (node (lf 1204359) (lf 466969) (lf 203417436569682) (lf 1204359)) (node (lf 14161436819) (lf 129206375243915) (lf 3522871) (lf 14161436819)) (node (lf 85837127663781805736280076) (lf 6510288981) (lf 119857371365406) (lf 85837127663781805736280076)) (node (lf 1053944578930204810) (lf 106390194929471084095471648) (lf 1053944578930204810) (lf 1053944578930204810))) (node (node (lf 900812294115631238) (lf 102816283967642) (lf 1693423836420964440) (lf 900812294115631238)) (node (lf 10268893331) (lf 15906611405) (lf 3375457) (lf 10268893331)) (node (lf 10671571086) (lf 121510733373595) (lf 138554572243056) (lf 10671571086)) (node (lf 11142112670088899641358) (lf 860201) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 112710479126669) (lf 516143) (lf 1139544861982818492) (lf 112710479126669)) (node (lf 17044376608787) (lf 62128917192777) (lf 3391859) (lf 17044376608787)) (node (lf 1482925) (lf 68725987057749) (lf 1482925) (lf 1482925)) (node (lf 132503030849705) (lf 62129722712109) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 96217938911367) (lf 13490512009) (lf 3514795) (lf 96217938911367)) (node (lf 102814874558603) (lf 1744981) (lf 83572547584016) (lf 102814874558603)) (node (lf 1400875) (lf 123709890928797) (lf 1400875) (lf 1400875)) (node (lf 12685058227) (lf 1135037413930401964) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 1543626759) (lf 33539064422427) (lf 2007157) (lf 1543626759)) (node (lf 99516071190675) (lf 128657491845258) (lf 3547567) (lf 99516071190675)) (node (lf 846763051944411276) (lf 14564368537) (lf 138549069316126) (lf 846763051944411276)) (node (lf 7315267629) (lf 15101296848) (lf 7315267629) (lf 7315267629))) (node (node (lf 10403029131) (lf 68723570860061) (lf 2072701) (lf 10403029131)) (node (lf 10671546515) (lf 1504253957957566478) (lf 3359083) (lf 10671546515)) (node (lf 18144022470673) (lf 120960977617050) (lf 18144022470673) (lf 18144022470673)) (node (lf 96768768688294) (lf 59930564976683) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 3154255887) (lf 1745097) (lf 8658067569) (lf 3154255887)) (node (lf 50031738724379) (lf 132506252353737) (lf 3449251) (lf 50031738724379)) (node (lf 385063) (lf 68725987057693) (lf 385063) (lf 385063)) (node (lf 1466419) (lf 13429734148749316948012) (lf 1466419) (lf 1466419))) (node (node (lf 936828446616682632) (lf 15638143177) (lf 3375389) (lf 936828446616682632)) (node (lf 120407194820755) (lf 14832804051) (lf 123154966773776) (lf 120407194820755)) (node (lf 58827831894059) (lf 139103053717661) (lf 58827831894059) (lf 58827831894059)) (node (lf 12416622741) (lf 13577380161132188991568) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 13355835527) (lf 11584834534455803985946) (lf 8389566549) (lf 13355835527)) (node (lf 117108525703317) (lf 7315529805) (lf 3342661) (lf 117108525703317)) (node (lf 990895282651824268) (lf 123709622493337) (lf 1835104) (lf 990895282651824268)) (node (lf 15906218155) (lf 7047241767) (lf 15906218155) (lf 15906218155))) (node (node (lf 11476787339) (lf 139100906021037) (lf 14020102025498824769596) (lf 11476787339)) (node (lf 84122774184073) (lf 6510223437) (lf 3178861) (lf 84122774184073)) (node (lf 53328528793617) (lf 1810525) (lf 53328528793617) (lf 53328528793617)) (node (lf 96218677297294) (lf 130307900137643) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 3154239495) (lf 598087) (lf 8657969249) (lf 3154239495)) (node (lf 50029859659787) (lf 1080978823225868432) (lf 3416479) (lf 50029859659787)) (node (lf 7046897705) (lf 139103322218715) (lf 7046897705) (lf 7046897705)) (node (lf 483379) (lf 132507057873101) (lf 483379) (lf 483379))) (node (node (lf 3422740499) (lf 1663051) (lf 3309861) (lf 3422740499)) (node (lf 120409073868947) (lf 16443482325) (lf 85772107743256) (lf 120409073868947)) (node (lf 129204361732267) (lf 794719) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443154581) (lf 132507057856689) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 110511187370119) (lf 102816351084699) (lf 16913440948) (lf 110511187370119)) (node (lf 2080579607) (lf 15906480331) (lf 3490139) (lf 2080579607)) (node (lf 86441664369572614550765582) (lf 12765570287955624935450) (lf 128657893703776) (lf 86441664369572614550765582)) (node (lf 15906349229) (lf 1908841) (lf 15906349229) (lf 15906349229))) (node (node (lf 13624500363) (lf 1135011022429913260) (lf 139104597409980) (lf 13624500363)) (node (lf 972878684850667668) (lf 7584096337) (lf 3375473) (lf 972878684850667668)) (node (lf 53328528744465) (lf 53332555816989) (lf 53328528744465) (lf 53328528744465)) (node (lf 62125695639569) (lf 15772237994) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 87420906365063) (lf 1646665) (lf 3326211) (lf 87420906365063)) (node (lf 102815008792731) (lf 14698586323) (lf 3441023) (lf 102815008792731)) (node (lf 12416589993) (lf 139103053766861) (lf 12416589993) (lf 12416589993)) (node (lf 12081062034) (lf 139104396091597) (lf 12081062034) (lf 12081062034))) (node (node (lf 10403094675) (lf 7181393995) (lf 3359023) (lf 10403094675)) (node (lf 8043618172539944263818) (lf 1728711) (lf 1277980) (lf 8043618172539944263818)) (node (lf 129204361715851) (lf 1843297) (lf 129204361715851) (lf 129204361715851)) (node (lf 1396149972701069334) (lf 132506990543024) (lf 1396149972701069334) (lf 1396149972701069334))))) (node (node (node (node (lf 1204363) (lf 12416614568) (lf 203417436569650) (lf 1204363)) (node (lf 7748434236364146507923) (lf 129207314768011) (lf 3391803) (lf 7748434236364146507923)) (node (lf 121506572181645) (lf 6510288969) (lf 123155906297886) (lf 121506572181645)) (node (lf 4094009387) (lf 106390194929471083827036192) (lf 4094009387) (lf 4094009387))) (node (node (lf 2885804043) (lf 1548349) (lf 1693423836420964408) (lf 2885804043)) (node (lf 87421443301511) (lf 8707854109071898132620) (lf 3514795) (lf 87421443301511)) (node (lf 10671538318) (lf 120410684874907) (lf 10671538318) (lf 10671538318)) (node (lf 11142112669538808283150) (lf 132506789159081) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 1171471) (lf 516127) (lf 1056863) (lf 1171471)) (node (lf 17044376608779) (lf 132506252353741) (lf 3424627) (lf 17044376608779)) (node (lf 12081004712) (lf 53332555767837) (lf 12081004712) (lf 12081004712)) (node (lf 132503030849681) (lf 68726792478765) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 711647915559436422) (lf 14564335817) (lf 3547567) (lf 711647915559436422)) (node (lf 120407060603019) (lf 7852433491) (lf 85771570872336) (lf 120407060603019)) (node (lf 32438747504683) (lf 139103322218701) (lf 32438747504683) (lf 32438747504683)) (node (lf 12148170901) (lf 1135039063399170220) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 13355786375) (lf 32439015923739) (lf 1024117) (lf 13355786375)) (node (lf 117108257235091) (lf 5436448843) (lf 3178821) (lf 117108257235091)) (node (lf 990878240020267148) (lf 15101272265) (lf 1425454) (lf 990878240020267148)) (node (lf 7315365933) (lf 15101264080) (lf 7315365933) (lf 7315365933))) (node (node (lf 11476770955) (lf 103916399665309) (lf 68727329366109) (lf 11476770955)) (node (lf 10671546503) (lf 1504253957957533710) (lf 3391851) (lf 10671546503)) (node (lf 53328528793629) (lf 120960977551514) (lf 53328528793629) (lf 53328528793629)) (node (lf 792729753094504590) (lf 1630362445917470794) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 2080497675) (lf 1745101) (lf 8658067553) (lf 2080497675)) (node (lf 32437673615379) (lf 123709085524113) (lf 3187075) (lf 32437673615379)) (node (lf 96218610196615) (lf 105181121517887267174711324) (lf 96218610196615) (lf 96218610196615)) (node (lf 3959857203) (lf 13429788191944845393964) (lf 3959857203) (lf 3959857203))) (node (node (lf 936845489248256140) (lf 14564270217) (lf 3490079) (lf 936845489248256140)) (node (lf 102815008776331) (lf 16443416787) (lf 128652524994576) (lf 102815008776331)) (node (lf 58827831861259) (lf 139103053652125) (lf 58827831861259) (lf 58827831861259)) (node (lf 16443187381) (lf 13577380161132188991536) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 11208417415) (lf 11584834533905444192282) (lf 8389566517) (lf 11208417415)) (node (lf 954862087250813074) (lf 7315628109) (lf 3457359) (lf 954862087250813074)) (node (lf 1302559) (lf 123709622395033) (lf 1917034) (lf 1302559)) (node (lf 12685025453) (lf 196819561496646) (lf 12685025453) (lf 12685025453))) (node (node (lf 13624270987) (lf 139100906021021) (lf 14020102025498287898684) (lf 13624270987)) (node (lf 119307280490633) (lf 7583965261) (lf 3244397) (lf 119307280490633)) (node (lf 18143888220177) (lf 53332555817045) (lf 18143888220177) (lf 18143888220177)) (node (lf 1450033) (lf 15839617226) (lf 1450033) (lf 1450033))) (node (node (lf 3154370575) (lf 581639) (lf 3162371) (lf 3154370575)) (node (lf 50031738740763) (lf 1728595) (lf 3359103) (lf 50031738740763)) (node (lf 11879653543) (lf 123709890977949) (lf 11879653543) (lf 11879653543)) (node (lf 417811) (lf 132507057873069) (lf 417811) (lf 417811))) (node (node (lf 5570224147) (lf 6107537483) (lf 3326245) (lf 5570224147)) (node (lf 120409073868939) (lf 14832803989) (lf 1245208) (lf 120409073868939)) (node (lf 102815948431499) (lf 778331) (lf 102815948431499) (lf 102815948431499)) (node (lf 1396149973103820838) (lf 132507057660081) (lf 1396149973103820838) (lf 1396149973103820838)))) (node (node (node (lf 92919001391241) (lf 103366643826858) (lf 16443408564) (lf 92919001391241)) (node (lf 2080563219) (lf 14832771277) (lf 3244381) (lf 2080563219)) (node (lf 86441664369572064459407374) (lf 12765570287405265141786) (lf 131956428636256) (lf 86441664369572064459407374)) (node (lf 1433647) (lf 925801) (lf 1433647) (lf 1433647))) (node (node (lf 7453250302387237781643) (lf 1135011022027194524) (lf 139104597278908) (lf 7453250302387237781643)) (node (lf 7969822186296669536392) (lf 6510223377) (lf 3457393) (lf 7969822186296669536392)) (node (lf 160532187676712) (lf 51133398294557) (lf 160532187676712) (lf 160532187676712)) (node (lf 97318524526737) (lf 1941613) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 96216999387271) (lf 5973352521) (lf 3350935) (lf 96216999387271)) (node (lf 120407194837147) (lf 14295916691) (lf 3473791) (lf 120407194837147)) (node (lf 15637815465) (lf 121510733389981) (lf 15637815465) (lf 15637815465)) (node (lf 1482805) (lf 139104396091565) (lf 1482805) (lf 1482805))) (node (node (lf 10403111059) (lf 6107521035) (lf 3457327) (lf 10403111059)) (node (lf 8043618171440365453450) (lf 1728663) (lf 123155772080156) (lf 8043618171440365453450)) (node (lf 129205167022219) (lf 53332555800657) (lf 129205167022219) (lf 129205167022219)) (node (lf 1515577) (lf 132506722107568) (lf 1515577) (lf 1515577))))))
set_option maxRecDepth 65536 in
private def p2463446 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6e627581b90a1d 0x942293c26704a1 0x136423e45298626 0x14ae1cf842488fb) (w 0x14b623484d70891 0x135a297c4d90949 0x1124252853189b2 0x12aa29ac3870a67)) (q (w 0x14c426544ab88c6 0x149a29bc4490a63 0x136425e45398532 0x119c238453b89ae) (w 0x124426484b688e3 0x6d229ec249079e 0x5340d0453f82f6 0x150e0b282228a83))) (q (q (w 0x112223ec47d0979 0x11bc23284e189c2 0x151e12385028a8b 0x10ca2a4c0d70235) (w 0x8a622584190452 0x144c28a83550a35 0x152e1e983f88833 0xe2c1c682eb0a71)) (q (w 0xeda175c32f065a 0xc5c1c7453987a6 0x153e05481268a9b 0x2ea2a8c0a90245) (w 0x13422a9c3110152 0x130424b455588d2 0x155e166838e892f 0x120a24cc4a70931)))) (q (q (q (w 0x39c004448388c2 0x1354243455981c6 0x38407280088ab7 0x36406d80088abb) (w 0x92422f84948abf 0x1374224456188ee 0xd9c1b1825089bb 0x14a6186852886c7)) (q (w 0x3ee07e800701f5 0x3b407ec0f10011 0x11fc26084de8ac7 0x6960d2847f8892) (w 0x942240c4670901 0x1354269456586ba 0x1196232846e8acf 0x11da237c48f0491))) (q (q (w 0x49222fc13f08be 0x28c091447780c6 0x15ae0bc80088ad3 0x15b607780eb0011) (w 0x48a2b7c2450a1d 0x135424d457181da 0x15ce22985148937 0x7c417b81090131)) (q (w 0x15d61cf839a8213 0xea22bbc3930a11 0x15e61fe83fb04d2 0x12fa2bdc5450239) (w 0x1364256446388c6 0x94c16b8300895b 0x136626684c6897f 0xbe017803500d5))))) (q (q (q (q (w 0xffc1fd82a107c9 0xccc14d828a8afb 0x12b4268457f865a 0x10d42aa84c2895b) (w 0x111c0ea822d080e 0x58e0b182728aab 0x22215c4cb0855 0x3f22c0c0af015a)) (q (w 0x49c092807f015e 0x78c0f5822080ff 0x60e0c9818281fb 0x11cc267c4cf08ad) (w 0x13122c1c13f0002 0xb842bf44c589aa 0x161e207850c8b0b 0x22c4c3750a29))) (q (q (w 0x102222bc45908ae 0x12b41d94409881e 0x8941138165086a 0x150a22cc4470442) (w 0x12c421a83b3044e 0x131c234846109a2 0x11640e684070986 0xcb4199833504ea)) (q (w 0x5340fd4447888e 0x1186233848888b3 0x119e01c803b0779 0x10ea234c3d30771) (w 0x194004448987a6 0xd661ac8564895b 0xbf412c85630665 0x14a405283008963)))) (q (q (q (w 0x131e07a832c8987 0x6c2259c4c10965 0x6c20cbc193032e 0x5c0a844c182ae) (w 0x55e0d881b502ae 0x10ec2a1c1f3083d 0x135425745658882 0x162e0518008895f)) (q (w 0x1184108458d814e 0x164605681228b1f 0x14622c9c2f50881 0xf041f8459587fe) (w 0x12a626684a88b2f 0x13f2266c35304a1 0xbc41284599845a 0x16761bb85128b37))) (q (q (w 0x167403f837b0a05 0xff40af83a880ff 0xc3c128459f87f2 0x168e18085a18616) (w 0x1fc00a85630245 0xddc289837b0a06 0xa6c19085a2802b 0x168c14c838c80ff)) (q (w 0xbe41c5432180fe 0x5403f83210b4b 0xdd41bb85150a26 0x542d28328802b) (w 0x48a03fc59d0b12 0x144c1a985a30646 0xdd41bb85030a2a 0x1332190c07f06f6)))))) (q (q (q (q (q (w 0x144c25884cd86a2 0x541bd83770a06 0xbec1c440158642 0x167200ac321002a) (w 0x1fc14f825106a2 0x1624190801504c2 0x1fe1c98516802b 0x2bc2b182870665)) (q (w 0xddc28185130b02 0xbee00a82ff06f6 0x111c27e85550a21 0x10641ab8325081e) (w 0xdf400a82ff066a 0xccc28983930b12 0x144c0578563065a 0x145c1bd83770a06))) (q (q (w 0x5600a82ff05f6 0x92400084cf091d 0xb36166825085f7 0xe2a190c0590249) (w 0x4fa223c38f053e 0x99c1c5448f8ac2 0xbcc21d44b1871a 0x8e011825085e7)) (q (w 0xe32267c355087d 0x14c421445558592 0x14cc1c144298892 0x158624d84da8a63) (w 0x9de13b827f05f5 0xcb4194803b0515 0xbee0f4841e84ff 0x102a2c4c2a507c9)))) (q (q (q (w 0xeba107c3b3041e 0xc54128459d8782 0xb1c1664317862e 0xfe40cc8588858f) (w 0x32408c42cd87fe 0x13040da45a38486 0x169615e83848983 0x46226fc4df0891)) (q (w 0xaf41f645a78a8a 0xfe020803e8b53 0x11222d5c2b9070d 0xcec29845ad89b6) (w 0x134c26a84da8b5f 0x136e21884d38892 0x10ca24ac4950491 0x14bc1c045b189a2))) (q (q (w 0x1184271438189ae 0x121210bc449042e 0x8b41094485891a 0x135e29b852a891b) (w 0x14ae15282a10711 0xe5a297c53b0891 0x12441244537873e 0x121c26a85ac8923)) (q (w 0x49a26ac215090f 0x35c18e453b8136 0x92624982488b67 0x1122249c18d0a79) (w 0x129c24e43818702 0xedc01e8288893b 0x121c10944a78772 0x121e29983848427))))) (q (q (q (q (w 0x14ce22485610635 0x16ba29ec04b0235 0x116c000456186e6 0x622e800088b7) (w 0x4fa22ec473027d 0x138c224413f88ea 0x11ce26484908893 0x116a23ac4a30941)) (q (w 0x128c124445b8946 0x11ee245847a8493 0xbea000c48b0001 0x113c2b042fb85de) (w 0x5041d483fe8917 0x1232248c3e50332 0xe94247448d819a 0x60c11044a18746))) (q (q (w 0x60e0038083044a 0xf8a1f8c52f07e1 0xfb2251c43f033a 0x7c404b44c98a5e) (w 0x48c087811300f6 0x25e1b4855480f7 0xaba0f8c3c107e1 0x9da024c04904ae)) (q (w 0x134c21a427785b6 0x1234201831a855f 0x4c00442db886a 0x92612484b887e3) (w 0x49a1e6c18f079a 0x151429e405d80ba 0x123605580088807 0xb6a251c4a30875)))) (q (q (q (w 0x110216dc343019a 0xa6c1db41f383e6 0xebc0c583d089c7 0xe0615e83808a5f) (w 0x15561b6836f04a1 0xbca2b0c45f0975 0xfea179c56505e2 0xa2a134c3fd04d2)) (q (w 0x127c1a745af853a 0xa5c249449f88e6 0x124e1cf83ed07e6 0xa4614b8291075d) (w 0x7722dac0e90441 0x16de112822303ca 0x99e133826d0a95 0x60a136c2c70719))) (q (q (w 0xf241f64183810a 0x9b4185838a8793 0x16e613a832e8a97 0x9421eec3dd0ac9) (w 0x149a2ddc35f06b6 0xfe2293c2f1053e 0x2040ee45bd87aa 0x10122dfc21f0446)) (q (w 0x9da202c4dd09b2 0xb1c2de427785b2 0x16f604e811885b3 0x1706152829d0651) (w 0xb6a2e1c3df0879 0x16ec19742db845a 0xf661ec85648b8b 0xbec22145c784a2))))))) (q (q (q (q (q (q (w 0x23e047808685f7 0xe62221c40f0869 0x12420a5c3a50296 0xf72248c59f053a) (w 0x93c1f143dd849e 0x172e1cf83f28b93 0xe2a2e3c3630b8d 0xd541c645cd86c6)) (q (w 0x174606c80088b9f 0x222e9c17b0449 0x8b421b45d58072 0x176613e831c8baf) (w 0x33e06780d30001 0x176e1b4836504a1 0x8922eec29507a1 0x88a2efc22303ca))) (q (q (w 0x17c0d945e181d2 0x179607183308bc7 0x88a2f3c1c70361 0x79421f45e982f6) (w 0x6160c281ac8bd7 0xa222f6c27d0765 0x17be1de83b9053a 0x17c6089807d0229)) (q (w 0x87a2f9c15b02a1 0x6d2040c2230102 0xd6419645f58292 0x17e60f481dc8bef) (w 0x17ee0a081c10af1 0x15c22fec1e5047d 0x5e42db4571815a 0x180604580bc8bff)))) (q (q (q (w 0xeea301c2a507cd 0x682302c275077e 0x7540fb41a18902 0x18260ce83e68c0f) (w 0xa761dc829d0779 0x136026805709d1 0x69a1f9c2c107e5 0x5340d241a788fe)) (q (w 0x140c09a84ea834b 0x11fe03881358a2a 0x16a2274c2bd0559 0x182411145a988aa) (w 0x1122304c29d0772 0x15c281458f8b1e 0x5c422d84788c17 0x29c032812688f3))) (q (q (w 0x3b60768568814f 0x6c40d6803307e1 0x15a6111808107e3 0xbb619182ed05c5) (w 0x110421e82f5083d 0x12b603184ac8647 0x16fa306c1eb043d 0x164c20f460f846a)) (q (w 0x184600e80ba8b27 0xee2309c3df0bf5 0x88a1edc17507b6 0x18320cbc173032e) (w 0x164c20e41e383c6 0x164e18484f4883b 0x55a1ffc2c707fd 0x3642c840398072))))) (q (q (q (q (w 0x3ae075859081b3 0x49c09280af0ad9 0xf8a256c0eb095a 0x5ec2f742a5854a) (w 0x15be256856e8adb 0xa9621e82a5087d 0x53c2f141ef83de 0x15be2b785468b23)) (q (w 0x178e16482cf04a1 0x17be0e281c1028d 0xa7c1b1835906e1 0xcba17ac2f50aaa) (w 0x1836143837181ce 0x2ea1f7c39f07dd 0x8dc2f046158042 0xf4c0f984888bc3))) (q (q (w 0x10f417a844083e7 0x185e163838885eb 0x132230cc2d104a1 0xec2264c44d0782) (w 0xcd4220461b82da 0x187e01d81008c3b 0x1886126824f05a9 0xcaa311c4bd07d9)) (q (w 0x6b2195c3530506 0x9ac0124625806a 0x189631281b28c4f 0x18a612583170aad) (w 0xeea2dec12b0b79 0x16841c7462b82ca 0x106e20d82508c5b 0x16ca176c08305d9)))) (q (q (q (w 0x11342cb45b386f2 0x110e22584428b2f 0x152229ec37b0a79 0x11542d2437986f2) (w 0x11fe08b847e8a93 0xe0226bc45109ad 0x90c1bc438188aa 0xde61ba84e88487)) (q (w 0x17fa274c3750a91 0xdd41c04549800e 0x124e22884928703 0xe620cac19507c5) (w 0xafc27945a58726 0x18be15f84e68bff 0xea61d4824b07c9 0x49209cc13909f9))) (q (q (w 0xf3a1f2c06301b6 0xf40c0427b84f6 0x49a0c0c3b9076e 0xa741f343cf80c2) (w 0xe2428a43e78772 0x124614c84908c63 0xf7e1ef841d0b85 0x165a1b4c3690b41)) (q (w 0x5ec1dc441d8582 0x170e20785248b2f 0x15a2319c39f084d 0x314000463582f6) (w 0x3a419740c5818e 0x7be0a281ee818f 0xa9419185c9083d 0xf9c0cc83b88b93)))))) (q (q (q (q (q (w 0xea61d4857c8333 0x110a199c2750665 0xfc2269c44b09a6 0x7540fc43f181ea) (w 0x12c2a2824283f3 0x18de22984868a8b 0x13ea303c2410c0d 0x112227dc0cd01ae)) (q (w 0x113426f41a18342 0x90410946398482 0x18ee052848c8427 0x179a0dcc1b90a31) (w 0xb040f845e780c2 0x53c0d9463d889a 0xb0e16183c8829f 0x12521e4c19d0ad1))) (q (q (w 0xef22b4c349068a 0xc1c2d5463f850e 0x19060b3845e8b57 0x117e101820108bd) (w 0x18409246438796 0x191625983b080c3 0x14d206dc0db0641 0xd942f14321857a)) (q (w 0xeb418e43658716 0x28422b4647886e 0x6be0b281ae8c93 0x17ca325c26906b1) (w 0xba404445f38026 0xba62f183908113 0xe2c1c683150bc5 0x193e0ea82128c9b)))) (q (q (q (w 0x121a319c4510c65 0x1922328c241067a 0x5b42c74649813e 0xf4c1fe458f8482) (w 0xb4e169838c8ca7 0x61230cc2cb0c31 0x15841e841858c4a 0x18961d382508ac3)) (q (w 0x48a2a6c2cf0a99 0x5cc2be465581be 0x6ce0d9850e8caf 0x6c2157c33b055d) (w 0x81427b4659837e 0xf41da85ae8cb7 0xed615e8518807b 0x125225ac4570969))) (q (q (w 0xf321a3c34b068e 0xd2e2188435052a 0x44a0bbc1770445 0x1407c43cd8086) (w 0x8ec1e640f98006 0xa9c2f8861e8477 0xd6c04a810e879b 0xf361e681128863)) (q (w 0xc6e18e82770635 0xbc617882f70175 0x43a21ac239028d 0xcc20cdc23d0336) (w 0x4bc27e423d866a 0xcc619e84fc825f 0x57e0af8191028d 0x13da0c8c14d0b49))))) (q (q (q (q (w 0xc2427241338266 0xcf61c18385057e 0x602272c30909f1 0x14b421544f987a6) (w 0x10bc311442b873e 0xe7c26b83810a5a 0x1340d1442f857a 0x17fc1a6862e809b)) (q (w 0x16407881248347 0x6e60cf81b88b5f 0x84210ac2410429 0x7ac0f742118482) (w 0x7be12385bc83d7 0x16aa161c44d0585 0x11441f7437586ea 0xf7e0a283de87df))) (q (q (w 0x85a0d2c2450349 0x113c15742178482 0x135612084d4855f 0x100a16dc24105b5) (w 0x9040fc437b86f6 0xdd6229837483f3 0x7c2201c3770bb1 0xdcc15741f1889a)) (q (w 0xc6e1bb831a855f 0x106a1b9c3770a89 0xd661ac843f07ba 0x221bbc3c10a39) (w 0xc5c1c740db81b6 0x19341a883530bc6 0xe2c18a826c862f 0x6760ce83e684db)))) (q (q (q (w 0x13fa18ac3a90af1 0x12c27943538b26 0x16400443a98a1a 0x4ce099850287cf) (w 0x106e27b813d09d5 0x155411d84350221 0x2e221fc01f0042 0x22c21f44538116)) (q (w 0x4be0978502887f 0x144a27fc17d0c7d 0xd8419643318662 0x15e6010806c8a8b) (w 0x13e4234819307bd 0xa2614d82888327 0x192a14dc3d70bf5 0x7a42f544f98872))) (q (q (w 0x98c13280be83d3 0xe9c011827284c7 0x146c1a684fc8047 0x164e1c985ec84e7) (w 0x4ee27e813b09d5 0xca22d5c2e1098d 0xbca194c27f050e 0x172179c5a10542)) (q (w 0xc2c2e3405d815e 0x171e12c83008b7b 0x129a2ecc1490c0d 0x5429645eb87a6) (w 0x13dc09585028a5b 0x5340d3412b89fa 0xb3c1c741a7802a 0x121e00a84868be3)))))))) (q (q (q (q (q (q (q (w 0x16721bbc3770a3d 0x114428c451f84fa 0x4be09785148bf7 0x17fe04580a50175) (w 0x145230fc3d304d1 0xc3c1b1441b8836 0x18be225851a8c47 0xe3a0a7c1c5029d)) (q (w 0xddc290463f8622 0x137600a84dc86ef 0x167a290c0150a65 0x462299c3d305ea) (w 0x5408e4119802a 0xe1e00a8386823b 0x46a1c1c0150705 0x5408f411b802a))) (q (q (w 0xc7600a831c823f 0xc7a1c2c0150709 0x54156431f802a 0xac600a82b0855b) (w 0x14c22bdc0150af5 0x542d14531802a 0x10a600a84288b47 0x16b2224c0150891)) (q (w 0x5427045ad802a 0x137e00a84de89c3 0x169a10bc015042d 0x5416d45a7802a) (w 0x12600a804885b7 0x132229ac0150a69 0x5420244c9802a 0x135e00a84d6880b)))) (q (q (q (w 0x136a0f7c01503dd 0x5426944db802a 0x84e00a821289a7 0x18da31ec0150c79) (w 0x5431c4637802a 0x191e00a86468c73 0x7c22c7c0150b1d 0x5432841f1802a)) (q (w 0x68600a81a08c97 0x13520d2c0150349 0x5419e44d5802a 0x193e00a864e867b) (w 0x10ba215c0150855 0x54190442f802a 0x6c40098150802b 0x6b42f981b08027))) (q (q (w 0xc86020810e8363 0x17ce15a83390709 0x15e2328c0c90235 0x15e61b685550c32) (w 0x197605d852700e1 0x1122085c10b00e1 0x47e08f865f88e2 0xc02330c17b0981)) (q (w 0x4c427b466384b6 0x199e207851a8ccb 0xf5e1dc83d70c11 0x15be120856f0a21) (w 0x16fa25ac4b507a1 0x4c0d641e383c6 0x5bc0b484b48027 0x63c0c58214896b))))) (q (q (q (q (w 0x19a62d085728c13 0x18bc334836707b9 0xe2a334c5fb0ae6 0x17c42e6466b86d6) (w 0x155e2ab85cc8be3 0x17ec334862f0ae6 0x17360e281468ae7 0x11ba2f7c5ef0a1d)) (q (w 0x4cc28a43418682 0xbd61e982f48267 0xa661db8299094d 0x17ee20384d909b9) (w 0x1962317c24b094d 0x4b41bd417582ea 0x18a42ed826c86f7 0x19662b984e084db))) (q (q (w 0x1c208cc11908ca 0x14c2165c0450596 0xbdc04c46698ae6 0x15e02b811a8133) (w 0x16c2336c4b309bd 0x11361e0844d0a5a 0xd8a2d8c08503b9 0x14b2337c64d0a9a)) (q (w 0x5ec23446718ae6 0xfec1e4857c8ce7 0x81610284288793 0x46c08e80a10189) (w 0xfee19d8486818b 0xf22214c5730891 0x5a42c143c98cae 0x46c10a8027001a)))) (q (q (q (w 0x156c27084650b4e 0x125210ac2410b5a 0x121a15bc2bb056e 0x54215dc44f069a) (w 0x13720a8c1b50982 0x15cc29a41b58ae6 0x13062af8122890f 0x16f226dc40f09b5)) (q (w 0x7ac2e4430f861e 0x15cc2b785ac83d7 0x156e33683b289bb 0x85a2afc5730b59) (w 0x60c2bf45bd83aa 0x2fa0c1c00701ea 0xdac1c6401d803a 0x2f4137859a8caf))) (q (q (w 0x38408640b98172 0x166e1c985fa84df 0x1362b781b90099 0x17ee2b9856f09c1) (w 0xeea336c2ef05c5 0x39419043bb850a 0x90a190c12f026a 0x151c08f42438cbe)) (q (w 0x166c28b411f822e 0x86c1f845478ae6 0x183e0a2860e8b37 0x185a1ffc62507fd) (w 0xf8a312c3550b42 0x173a0cac1950c1e 0x72179c38b05e6 0x1514097401d8156)))))) (q (q (q (q (q (w 0x16d611b85b487c7 0x13f4281812d09d5 0xb6612782d8825b 0x15021aec35d07b9) (w 0x9043284541848a 0x6560ca83e08483 0x198a011c24d0045 0x91c06243e18152)) (q (w 0x91e2b78546818b 0x10aa217c455085d 0x9140d3442b88a2 0x91622584da834f) (w 0x8a00ac4550029 0x5ec1eb402385a2 0xf5e16e862485a3 0x68e29a81a30a61))) (q (q (w 0xfe2225c1e9028d 0xf5414c83fd02be 0xb408a415f853a 0x442016c10101f6) (w 0xcc08040fb8336 0x66e01b828c8203 0xa36002800700cd 0x17aa14cc4fb09a9)) (q (w 0x119402b415f82be 0x294229405789c2 0xfe629485fe87ab 0x144c27583730a21) (w 0xdce2b785030ae6 0x442043c0a5010d 0x26c22c402d805a 0x11462b781290cb6)))) (q (q (q (w 0x15a209dc13b0a29 0xe0e1c183870572 0x6fe0df81c3028d 0xd92137c08b04dd) (w 0x25e04b862d0b42 0xa64268849b0c8d 0xa6627d852d0b5a 0xd962b985cb0a31)) (q (w 0x2ea1c3c49b0abd 0x13520f6c0c103da 0x12cc1d7445382da 0x144c28b827d09be) (w 0xb642d044558ae6 0x13ac0dc841c85b3 0x1440d341b98a32 0xa541d7416b82d6))) (q (q (w 0x54c1cc428f851e 0x4e428a415382aa 0x5b42a0413989ee 0xa562ed838c82ab) (w 0x179c05380a30ba9 0x17aa20ec3cf00c2 0x133222cc3d309c6 0x4bc26dc54b0c52)) (q (w 0x3a428180570256 0x14642db80c301e6 0x144c288839f0306 0x145c13e816d0322) (w 0x137c2558275077a 0x15cc0d381650ade 0xe7c2ca4057833e 0x18b428a4183873a))))) (q (q (q (q (w 0x18c2271c2b3076a 0xcd4212830306fe 0x11a428d8245081e 0xee414e83bf09c6) (w 0xacc0c181910a2e 0x5940db8057055a 0x12ac24b81a7034a 0x15bc29684cb09be)) (q (w 0x174409140578ae6 0x153c07984508307 0x75429d81fc81e7 0x115c19f834086ff) (w 0x3740eb831b09fa 0x114428981f70186 0x14442a780f30cb6 0x144305805506fe))) (q (q (w 0x12740a68057008e 0x15cc224848509c2 0xe8c1cd40518ade 0x137c02884ab04aa) (w 0x1460a6856f0ae6 0x15e275826d0cc9 0x37615f813d0a69 0x3ce2e985fd0bd1)) (q (w 0xfea09ec19d0771 0x66431a419d889e 0x31a09ec17b027a 0x1dc18f40c786c2) (w 0x138424e80d10b4e 0x5c008853e81a3 0x5e2b781188023 0xbd208cc4f90911)))) (q (q (q (w 0x6c20ccc6530c3e 0xd5c1c541b187ea 0xc6e06684fc85eb 0x134a107c275041d) (w 0x103c226431f845a 0xd061c9851e867f 0x11ba1bfc3870805 0x152a19cc3370672)) (q (w 0x13da1c3c5570c46 0x3c012409d813a 0x3e18080bf04c6 0xeca012c3550659) (w 0x11da05fc16f0502 0x15cc1bd40f181e2 0x19840cb814682df 0x14620cbc17b0bbe))) (q (q (w 0x98e28d8517067e 0xdee09583170259 0x181428b43a3825e 0xd0c14c85d7063a) (w 0x14b426883a30a26 0x5942b785ad0936 0x19bc28d822d09aa 0x324097812b025a)) (q (w 0x14442b984fd0a06 0xa6629b8518845b 0x109201fc05b007d 0x15cc21343a38ae6) (w 0xfb62b983ec8767 0x10ca1fac573086d 0x15cc1c243fb8ae6 0x10962b9857a870b))))))) (q (q (q (q (q (q (w 0x85a213c57309bd 0x15cc16d42178ae6 0x10162b9840485b7 0x84a1f9c57307e5) (w 0x15cc2c742138ae6 0x10de2b9864a8867 0x6920d0c5730341 0x15cc1a541a58ae6)) (q (w 0x11262b984d48697 0x193a19ec5730679 0x15cc0d3444d8ae6 0x113e2b98520834f) (w 0x16f2228c5730be5 0x15cc10a44778ae6 0x12262b9855a842b 0x68a08fc573023d))) (q (q (w 0x15cc10241a38ae6 0x90e2b98242840b 0x5aa1c1c5730705 0x15cc229416b8ae6) (w 0x3762b980dc88a7 0x144a068c57301a1 0xd0c1bf449b8b26 0xafc31b437f8ade)) (q (w 0x18c0be815089ab 0xe4c32240038006 0x7541234063884e 0x17602e80da82a3) (w 0xc0206dc1910a2d 0xd3418f419185da 0x944151807a85db 0x12c41c6830b00f7)))) (q (q (q (w 0x1122185c0df06ae 0xbdc05c44df8c56 0x2dc17440b9849e 0x2de01085db012a) (w 0x8dc32b82a10881 0x754219851685d3 0x184c0c9850f0a22 0x8d61ef8235044e)) (q (w 0x4a17bc0a70a1d 0x144a009c14102e6 0x841fc41418636 0xdbc09981350aaa) (w 0x72402180708637 0xc6e18d812e87bf 0x41c020848d0175 0x2ac2ae81008867))) (q (q (w 0x8e404981ed021a 0x11fc2bc81cb028e 0x841ef83610866 0x94409a86190266) (w 0x4bc1b6836f0636 0xdb409982510626 0x406281812f06de 0xf8a02ec0d900b9)) (q (w 0x364004431b804a 0xdb62cc851a81b3 0x43a1b7c3c100c5 0x1442018c0310076) (w 0xc4097403b86da 0xdb6049810c8063 0x109a1e0c1650891 0x99c30b43df8ade))))) (q (q (q (q (w 0xb52133c24d06aa 0x19bc174838d04da 0x46a174c36b0962 0x122206ac04f01aa) (w 0xdae1d5856f00fe 0x102a1f1c61907f9 0x23a1cbc397097e 0x4c4281408f85be)) (q (w 0x7ca098c4f709d6 0xf42b243fd88b2 0x10a62b78428884f 0x121a219c56f0ce1) (w 0x192419c44598ade 0x19a423282b901aa 0xae62b78659090e 0x2f20afc3fd02bd))) (q (q (w 0x22c18885ff02c2 0xaee2b782ba82c3 0xc0219cc3930a45 0xc442a983e104ca) (w 0x18b41b3838c84cb 0x9f429785ec86cf 0x4762b7811c87c3 0x7ea08dc56f0235)) (q (w 0x15bc0fb41fb8ade 0x7f62b781fc83ef 0x19a21fec56f0849 0x15bc24544258ade) (w 0xe062b7838088ff 0x14f20dac56f0369 0x15bc26444878ade 0x10162b784048917)))) (q (q (q (w 0x135a246c56f0c6d 0x15bc26944bf8ade 0x134e2b7863c8993 0x6820f8c56f03e1) (w 0x15bc15741a18ade 0x10ae2b7842a855f 0x52217c56f085d 0x15bc22740158ade)) (q (w 0x5be2b7816e889f 0x1222122c56f0489 0x15bc0d144898ade 0x11562b784548347) (w 0x90a102c56f0409 0x15bc06e42438ade 0x3462b780d081bb 0xcfa131c56f04c5))) (q (q (w 0x15bc176433f8ade 0x13562b784d485db 0xc7a1b7c56f06dd 0x15bc0ce431f8ade) (w 0x18e2b78062833b 0xb4206ac56f01a9 0x113428842d187b6 0xebc0c5847887b7)) (q (w 0xf7a26bc27d0bda 0x7ca270c5a50956 0xdb40df41f386aa 0x138e0e3851886db) (w 0x101a0c1c0a70305 0x95c1584395872a 0x35c28842b180a6 0xcec12244fb8a26)))))) (q (q (q (q (q (w 0xae4182846e8a3f 0x17ec23280d50c92 0x2ac00d81ec8573 0x47e04d811e8a43) (w 0x13ce27981370a01 0x140618980ab0c21 0x143a296c2830b89 0x196032852f80a2)) (q (w 0x14c6275813709f9 0x1960578065024d 0x58a057c0970261 0x10c128814704b2) (w 0x5741034163808a 0x6c29080c100e2 0xe3c09a42598156 0x4ca12cc06504b2))) (q (q (w 0x19412c8535871e 0x14d6032853484b3 0xe442ed81070a01 0x2ec04a8162820f) (w 0x4d400d85210182 0x96429a80ab020e 0xe3c097410780ca 0x143a083c065020e)) (q (w 0x17c0db8163834a 0x1140368071008e 0x14a409781350036 0x17e08380650622) (w 0x41e09580af0265 0xe2a02fc06500be 0x4d409683110bb6 0x17c13580650262)))) (q (q (q (w 0x4cc04b812a834b 0x69603281a50036 0x194095c0af0255 0x176c17185c684b3) (w 0x1404a838b06ae 0x96418880ab0176 0x2641c5426b834a 0xc440f680bb04d6)) (q (w 0x69400282590156 0x5742c8852e8133 0x2ac0608521040e 0x26409a8133034a) (w 0x103c25f40ab80ca 0x149c181843b0a36 0x186428c85290542 0x4d409980ab061a))) (q (q (w 0x2ee032805f0132 0x2ea0d2c42f0a29 0x4cc055830d0a86 0x146a05dc0650132) (w 0xa841818441034a 0x4d418686190a32 0x17c29485270176 0x19404c81330156)) (q (w 0x44c113833e80bf 0x10430680e70a2e 0x1792032c135025e 0xdc4004409985c2) (w 0x266097805f0132 0xbc108822706d9 0x144287803f02ca 0x14440ea842908c2))))) (q (q (q (q (w 0x4bc02f80090082 0x16ec09a81330042 0x17c00480e70132 0x14a430a403f825e) (w 0x2ae052808b0b76 0x4cc04c835f007e 0x146a01fc135025e 0x4bc17080e30636)) (q (w 0x57417f80c08133 0x9440a3802100d6 0x24c04a823b0a52 0x39c01b82830652) (w 0x241b080410062 0x4cc02f80990a36 0xc601f8135025e 0x18640db81f10a31))) (q (q (w 0x84036806b0566 0xa0c218851704a2 0x4cc0208287006e 0x2aa01bc135025e) (w 0x79407d406b86be 0xb84043806b0222 0x17c01b80090116 0x10b409a812f0266)) (q (w 0x4bc01f80310ab2 0xc4417a403180be 0xfe02f8008806f 0xc405780370061) (w 0xe2a018c03106f6 0x13ca01bc3570616 0xcd41a885e30992 0x1ae27b838b071e)))) (q (q (q (w 0x1ac2d0832b0011 0xdc012857100be 0xdc01d81230152 0x158c01281230152) (w 0x17c2b1403780be 0x4dc2d784ea80d7 0x13f4004855109ee 0xa52043c57100be)) (q (w 0x15441ab84b100f6 0x266054865480f7 0xb74035807b010d 0x15c401f4037806e) (w 0x16bc20d403f8062 0xc401b803f0132 0x2a41f38120807f 0x17c01f81390276))) (q (q (w 0x158c01880370ae2 0x14ba018c05f0062 0x4e409d80a9079e 0xfe01d844c806f) (w 0x130202ec05d006d 0x17c06c406b80be 0x106c054806a80f7 0x13da01bc03700ba)) (q (w 0xf94297405d8a62 0x1f4132406b80f6 0x48c01980ff0106 0x1ac02e80a90a9e) (w 0xce01b803100be 0x144427e831f0a35 0xd9c1c6833506d2 0xb7c331405d871e))))))))) (q (q (q (q (q (q (q (q (w 0x17c2f18009015a 0x17416485a1059e 0x18201bc033006e 0x14bc02c83cf0072) (w 0x8b2019c033006e 0x189a01bc033012e 0x17c05285ff02c2 0x47c18040398622)) (q (w 0x111c16a82e304c2 0x13ec275804b0c42 0x9b418880310a06 0xdc098812d0072) (w 0x20c21f40378066 0x17c12d404b8bfe 0x20c331405984c2 0x1a4128829f021e))) (q (q (w 0x29402f85ff0c2a 0x89c1ed405d8116 0x14a429382a3022a 0x4bc099808b00ba) (w 0x4d4281803109f6 0x107a02ec033006e 0x89c01684450126 0xe0419d83db0a36)) (q (w 0x13ec28a8513025e 0x4cc18185030062 0x17430c85190066 0x14a41508527026a) (w 0x1a601980370266 0x594287805b02ad 0xb8c23b80510602 0x174004806900b2)))) (q (q (q (w 0xdc288813500be 0xcc281803109f6 0x119c201851680b3 0x104016810d066a) (w 0x144c09a812f000e 0x130a016c0330062 0x89c016800905be 0x96c2fd83db093a)) (q (w 0x140c01884fb00be 0x4cc04a824f049a 0xdc02c8033025e 0xde0198106805b) (w 0x16601b802d0c7d 0x180202dc51f0a29 0x129c14280090c76 0x7fc02d83bf076e))) (q (q (w 0x4bc01b805f0c66 0xc421984cb0a26 0x1760198059081e 0x17428c862f0b3d) (w 0x146c02d83bf005a 0x17602c80310a26 0x101c10582af0a29 0x12bc28b83930b26)) (q (w 0x1a620784dd098a 0x10040e381c90301 0xe8c25f839d0a32 0x4d4016805d0606) (w 0x16c03483bf081e 0x144c21984cb0a36 0xcc02c85110062 0x104c208848e80bb))))) (q (q (q (q (w 0x9540ea814b080e 0xe4c1e183c50a6e 0xc02034c1b50952 0x2431d825b0096) (w 0xedc25382850496 0x12e09a812f00be 0xe4c13e8069075d 0xefc2d4851480d3)) (q (w 0xe7c03485170096 0x12bc21984bd0a26 0x144402e84dd098a 0xc4019803700b2) (w 0x9342cf404b8a32 0x9f41d783bf0aca 0xf742f585170726 0x137425785130202))) (q (q (w 0x66c0df806e80d3 0x143c1e682a70472 0x164c1d7816d077e 0x144428b839304fa) (w 0x4bc09a80450a26 0xc4c294855507b2 0x174034804b061a 0x16409784dd095e)) (q (w 0xdc01680330062 0x6fc0238162805b 0x2d4038806d036e 0x143a018c0410126) (w 0x5740604033838e 0x43201bc01f00e2 0x5da025c093045e 0x8cc137800901ca)))) (q (q (q (w 0x4cc016805f0086 0xb2021c135025e 0x72c16540598446 0x144c1df805a80bb) (w 0xcfc28b852d0776 0xc4c294805d0a32 0x10c0a3801f01ca 0x146c11381350266)) (q (w 0x16e097802d046e 0xefc1fd856709b9 0x103c19f85170776 0x4cc00f805d0a32) (w 0x4bc09a8043028e 0xcd4264405d8a36 0xc401b40698642 0x1a404a825104c2))) (q (q (w 0x8dc02d805d0a36 0x10c0a38059044e 0x4bc072804b026a 0x1452018c02d0266) (w 0x19426485130676 0x94401880230a32 0x17403480950212 0x89c11b851b00b6)) (q (w 0x51c003813500b2 0x4cc09780e50096 0x682011c043005a 0xbc28781b7029a) (w 0x7c011816502f2 0xb4072804b028e 0x10c09a812f0266 0xf540ae865c8047)))))) (q (q (q (q (q (w 0x12c0878147003e 0x2407080a50116 0x4cc016805f0046 0x8e0218135025e) (w 0x9440a381db011d 0x2940458615003e 0x2429483f901c2 0x10c0118041008a)) (q (w 0x17c099812f026a 0x96c0c84023805a 0x17c07e838b005f 0x7b405e8021005a) (w 0x17c00480a5011a 0x178a010c0230622 0x81c00480a50172 0xc4402f838b071e))) (q (q (w 0x178a010c0210046 0xe3c00480a505e2 0x8400f805f0716 0xe3a010c0230622) (w 0x8409680090072 0x4ac011805f0622 0x2c409540218046 0x25c01140318046)) (q (w 0xc431f84f6806f 0x5fc1de40398046 0xdfc18e851704ea 0x144c2fd80cb093a) (w 0xcd401c82cf099a 0x19bc27e851b005a 0x13dc01b85030042 0x13dc32680230062)))) (q (q (q (w 0x6e201bc0230062 0x143c28b804d08fa 0x16dc0b2817902fe 0x3942818057000e) (w 0xdc09682e90a36 0x84011803109ee 0x3ac0044007805a 0x8602f802d000e)) (q (w 0x3bc09280350b6d 0xb400380eb0042 0x8602980ce800f 0x143a011c1730a1d) (w 0x704009402d832e 0xc616284588027 0x117201ac1c707c5 0xd241c240378c92))) (q (q (w 0xbbc2fb4039856a 0x66430f82510232 0xec221404186ba 0xcd41ab83550832) (w 0xe0a021c37d0632 0xe41ba8495060a 0x168c02786488073 0x11624f846f0482)) (q (w 0x5a025c0a10239 0x2010c3fd0042 0x8601080a1013e 0x12d2026c35505e5) (w 0x17b406883af00a6 0xebc2d982970486 0x1660d7850e80af 0x83a02dc421072d))))) (q (q (q (q (w 0xc1c249405d85ae 0x124a02fc4bd060a 0x542748375060a 0xc1c1a54065857a) (w 0xcec0ce847f060a 0xec2034c43309a2 0xa22035c169078e 0xf4c299844104ce)) (q (w 0xf5c13f406d82fa 0xfb2037c35d06aa 0x13aa038c28f0786 0x138c19a807b89aa) (w 0xf4c1f481990882 0x13f40e2843480fb 0x30c27d80c90082 0x59403e82270892))) (q (q (w 0x14440c984690536 0x61c01b801680fb 0xebc031802b041a 0x7840da84a902a6) (w 0xa3c14b848c806f 0x78401b818f0ac2 0x54c26e84af0a22 0x13ea043c1b50952)) (q (w 0x22e1b580c30b72 0x1094046c42302a1 0xcbc27d408f8a22 0xcd41ed80938186) (w 0xebc13a808f012b 0x145c03f84dd095e 0x62c04586088133 0x74c123408b8a22)))) (q (q (q (w 0xa4404585610826 0x21c04c808f066a 0x1f403f851702a6 0x12a41f4851b0a22) (w 0x12bc2148461036a 0x1734020408789ba 0x112406184fb03e6 0x14e40b2806d044e)) (q (w 0x14440c984690536 0x23e20c844080db 0x158414b82930b66 0x78401b83bf031e) (w 0x17ec24e851b044e 0x12a40a984dd095e 0xd540494037836a 0x74c10a409989f6))) (q (q (w 0x28600b821300ea 0x13ec04c805d0049 0xdc05080998186 0x1b403f851702a6) (w 0x146c28880870a2a 0x6d426c84a907d2 0x145201bc4dd095e 0x4fa036c07d00da)) (q (w 0x104c03b845b0296 0x46c123840b001a 0x8340c3820b002e 0x14441d780630056) (w 0x136425485fb08ca 0x1fc26e84af036a 0xc1412440778a2e 0x1094147825f0bba))))))) (q (q (q (q (q (q (w 0x63c30e807d891a 0xfa41138077077e 0x1fc26e84af0a36 0x19240fc40778a2e) (w 0xa3c12f830508de 0x6d4241848d084a 0x12bc1d7802b0a22 0x9d404a806309ba)) (q (w 0x1fc26e84af075e 0xd8427e402b8a2e 0x182404584fb0192 0xb942b240878a22) (w 0x144406b80c9069e 0x12d2045c3350a36 0x84c08d800d03b2 0x11d404580170892))) (q (q (w 0x1f414883d10972 0x1dc01583bf010e 0x17ec23283e90a22 0x1374257842908c2) (w 0x1b428b807f006e 0x133c22a402b8a36 0x18c1058247081a 0xde113851700fe)) (q (w 0x126a03bc08f0a35 0x1dc18c8057075a 0x14441138037077e 0x12bc2fd849d07d2) (w 0x1b428b807f09ba 0xde01585150a36 0x6d426c80990a21 0x138202bc4dd095e)))) (q (q (q (w 0x59402383a50bea 0x112408d80a10a1e 0x145401b805708a6 0x1b403f85170056) (w 0x146c28885fb08ca 0xde19b84728057 0x129428c80650a29 0xeac0158433097a)) (q (w 0x15c1b3851a80af 0x14641cf83ed0566 0x1b60158433097a 0xd5421d82ef0ac9) (w 0x21e06184fb004a 0x113c2d9825d04ed 0x1dc220833506c6 0xdf42fd849d0a36))) (q (q (w 0x5941dc408b877e 0x3404582270892 0xefc04380170236 0x146c288805700da) (w 0x24a02bc5fb08ca 0x13f41b0854500ba 0x144406184fb0192 0x137425781b509b2)) (q (w 0x12941ba82b880bb 0x12bc28b80710866 0x1fc21984bd09ba 0xc14022406d873e) (w 0x144400a84e906ea 0x12bc03884a500da 0xe7c21984bd09ba 0x145c02e80170a32))))) (q (q (q (q (w 0x17ec232851b00fe 0x18c0db8058808b 0x27202cc3ef0c36 0x5c08b83730cde) (w 0x1b603f851700ba 0x103405081530765 0xd5403b843b044e 0x1641df806d0632)) (q (w 0x46c02380450a2a 0x145c1cc814900ba 0x12a4257805700fe 0xe7c25e84cb08ca) (w 0x10cc2fd81b509ba 0x144428d802b0a32 0x34c01080388057 0x10cc252802b0a22))) (q (q (w 0xc1c22f8568808b 0x8ac25083b30746 0xfec1148349068a 0x132c2078511048a) (w 0x202bc43309a2 0xe4027805983b2 0xefc1dc8165042e 0x5c08d800d00ae)) (q (w 0x12940158511008a 0x1162fd84650866 0x30c27d804305d5 0xdca02ec43309a2) (w 0x144c16d84fd012e 0x10cc2688511022e 0x17ec2148461093a 0x121c16984ea80db)))) (q (q (q (w 0x145402e806d0086 0x10cc268802b008a 0x1252022c5fb08ca 0xc1418383cb08be) (w 0xe7c25e80570586 0x12fc21984cb0c66 0x15e015840f0a32 0xcb416b81d50811)) (q (w 0x144406184fb0086 0x6d426c843309a2 0x2dc1b9405d8a2a 0xb6c27e80bd0182) (w 0x134428881170a26 0x10a4230849d0866 0x5c04d85fb0a2a 0x51c048800880db))) (q (q (w 0x5d400f801b0bc6 0x13fc05e80c10722 0x182c243850f09d6 0x10c08d8047022e) (w 0x26c05984f700da 0x15c28a805d002e 0x12fc319830303fe 0xac20780450a32)) (q (w 0x119421984d10996 0xac20781510bf6 0xd4287401b8a22 0x5402f848c803f) (w 0x18141fa402b8866 0x1c00d4035863a 0x10e029804a8037 0xb5c25185c10875)))))) (q (q (q (q (q (w 0x116203840b081a 0xc2025c2d70479 0xa41bc4031860e 0x1a2014c04f0236) (w 0xccc244404f881e 0x6d426c840b05ae 0x139c1a980dc80a7 0xd3419e405789ea)) (q (w 0x15e0d1805709ca 0x103c30383950765 0xc3c1c5405d83aa 0x3c4053800880bf) (w 0x143a034c0ed0a1e 0x6b4287406d82f6 0x1de0e2850e80e3 0x143a043c1790a1d))) (q (q (w 0x70c287408b8356 0x2460d4850e811f 0x143a049c5490a1d 0xfc428740958ada) (w 0x2860cf81928133 0x143a052c4ff0a1d 0x17a4287406180c2 0x2a6168850e814f)) (q (w 0x143a055c5970a1d 0xf2428740ad8ce6 0x2c60a7850e815f 0x143a059c59b0a1d) (w 0xf9428740b5883a 0x2e609e850e816f 0x143a05dc0f30a1d 0x6c428740118022)))) (q (q (q (w 0x3062b5850e817b 0x143a009c0130a1d 0x12b428740038006 0x32e0c2850e8193) (w 0xaa067c1830a1d 0x6c281402b800e 0x14641da802a81a7 0xae21683ab0a2a)) (q (w 0x30c020808b0251 0xc288858108ee 0x57c050846902ca 0xae069802b0083) (w 0x15a41f6864300b9 0x118c265848509b2 0x10a40da8031091a 0x146c1cf86390866))) (q (q (w 0x144428a8519076a 0x1952050c0070056 0x13f4289865b0b1a 0xeac176804f00ba) (w 0x132c28a80a107d2 0x136421484850866 0x1444015851b036a 0x1902027c0d30006)) (q (w 0x341cd81a7074a 0x1d40e7800104ae 0x10a424281f703f6 0x5ac0a681b50952) (w 0x84402a805880eb 0x117c0b3822b034e 0xe4027816b00ea 0x10cc21484a508c2))))) (q (q (q (q (w 0xac28885150a36 0x33426f402b800e 0x10641aa8289044e 0xfb41df843b087a) (w 0x17c427e84eb0582 0x18cc181840d0cd6 0x12f4216837d0856 0x13e1cf84330996)) (q (w 0x12ec22d827b0559 0x49c22f813f008e 0x28c1f680490376 0x2416083f300e6) (w 0x80433782f709d6 0xe7c027865b0406 0xc21683ab0a32 0x17ec24c8433097a))) (q (q (w 0x10428880d30056 0x33a020c05101a6 0xd2024c2f70b16 0x144c0a083430782) (w 0x17ec24e843309a2 0x132c02e403589fa 0x136421484850866 0x13e28d8511036a)) (q (w 0x12401ac03b0069 0x146c027865b00d2 0x10406980030a22 0x26c18183008007) (w 0x10240fe84bf05ae 0x10a424281d5081e 0x12a42ba825309b2 0x144428d814d036a)))) (q (q (q (w 0xd2001c0030082 0x13c32d826d09b6 0x146401585110a36 0x123a001c0410006) (w 0x674289402b8742 0x1ea01ac51b076a 0x2dc024403b84e6 0x10dc18484fd09ee)) (q (w 0x14641da8513002a 0xd428a40158a2a 0x123419a8044806b 0x136428a83b500fe) (w 0x1942914041836a 0x10cc25e84a50a3a 0xc0ea8040808b 0x144406980150a22))) (q (q (w 0x30c06f803e802b 0x102c13a804a807f 0x145c03f859d09d2 0x129428a851b0a32) (w 0x12bc0da84d90866 0x34c001803f09ba 0xd400a851103aa 0x560268007002a)) (q (w 0x125415b83a10915 0x2fc20a82790042 0x145c03f81510b3a 0x12bc28d85190a06) (w 0x54288800309ba 0x122c0de802a8043 0x105416084d304f2 0x13ac035859d082e)))))))) (q (q (q (q (q (q (q (w 0x146428b807f02a2 0x18426e84af0a36 0xc00a8021007e 0x95424740158a22) (w 0xb9c29b814b0826 0x115420583c50786 0x146428b807f02a2 0x6d426c81d50952)) (q (w 0x5628880150006 0x146428983410a2d 0x1c00a40218a36 0x5541f5861a802b) (w 0x146428b807f01b6 0x12a421484810a22 0xc26e84af036a 0x196c2ec4015802a))) (q (q (w 0xc01980b50196 0x6c28180150a22 0x91c03f805a8037 0x26c15f84590606) (w 0x121428881d503f2 0x6d426c84a90852 0x23422c402b8006 0x13ac288802b057e)) (q (w 0xc21484850036 0x14540038015046a 0x560288015070e 0x75400dc667048d) (w 0xe00180150a22 0x10e42d540158412 0x29405580090102 0x1462015c00300da)))) (q (q (q (w 0x16dc04c81b707de 0x1b405c802b000a 0x12f400180ab077e 0x17e4152402b8866) (w 0xd840f485c8806b 0xfe00182370b6a 0x13a415580c5068d 0x13f414c83750083)) (q (w 0x140c28a807f06d6 0x11c421984a50a32 0x1261ef84ab0852 0x10b40228165007e) (w 0x151401e82fa807f 0x8dc06385b506c2 0xfa01ec00301d2 0xfe00180230056))) (q (q (w 0xf601f803d025d 0xd1c0c6847b02e1 0xe7c274836507da 0x12427e80290062) (w 0x14642818515076a 0x11c421984bd094a 0x4bc1ef84970852 0xfe0228029802a)) (q (w 0xc2f0812f085a 0x143201ec02b007a 0xdbc24485370082 0x11c421984a50726) (w 0xc41ef84ab0852 0x122415480c48063 0x149419c80390576 0x10cc25280310a16))))) (q (q (q (q (w 0x146a018c42908e2 0x170c202404186de 0x15fc16b80410672 0x145c01884fd01d2) (w 0xddc03140318006 0x10400380308083 0xc0b280870a2e 0x88c07480288063)) (q (w 0x145c0188263044e 0xa6015803d0006 0x89404985b10afd 0x1432015c0030bbe) (w 0x8c4001403186de 0x1061178002807b 0xa024c06d0005 0x3d4001404b81ee))) (q (q (w 0x13e0748002809b 0xa02ac21d0005 0x87c00140598432 0x176111800280b7) (w 0xa030c2210005 0x8940014065846e 0x8e011800280d3 0xa035c0870005)) (q (w 0x131c001406d8436 0x1ee040800280eb 0x11e2040c0930005 0x2540014087802a) (w 0x24e04c8002811b 0xa04ac1e30005 0x29c00140998b7e 0x28e05480028143)))) (q (q (q (w 0xa053c0ab0005 0x2bc00140a9815a 0x2b60ca80028157 0xa057c5ab0005) (w 0x16dc00140b38166 0x2de3078002816b 0xa05cc0b90005 0x4400140bb8176)) (q (w 0x2fe2ef80028023 0xa060c0c10005 0x32400140138026 0xe0168002818b) (w 0xcba00ac01509ad 0x51c145807709f2 0x1ac024803d06ba 0x17142488250805b))) (q (q (w 0x51c03b80ab074e 0x1242bf82dd0082 0x4c030802d00d6 0xee019803a8083) (w 0x8fa055c049062a 0xb402080ab0286 0xa400980610a2a 0xefc00f84ea805b)) (q (w 0x145c28183b1090e 0x934024816500fe 0x12cc214847106b2 0xa4061806d07be) (w 0x46c0318508803f 0xc8c05883bf008e 0xa4009801f028e 0x24214847102ca)))))) (q (q (q (q (q (w 0x30c036806b009a 0xaa4246401f8092 0x140c13984890236 0x10a4238807f0a2e) (w 0x30c0278165003e 0x7e01685150092 0x6d426c807f0815 0x1ac024857f05ae)) (q (w 0x7e00f8055039a 0x13c059803b0a29 0xb6054805b00d2 0x2ea020c10b047d) (w 0x564020861906b6 0x17bc0a3807500e2 0x2d405f828d010a 0x15a020c0030142))) (q (q (w 0x10cc18184a5001e 0x121c27640558346 0x10a402a84710a0e 0xcc03b801103ce) (w 0xc9c00481dd012a 0x13c02680590126 0xef401680410186 0xa400980a9014a)) (q (w 0xf40a34011803e 0x13c00985150076 0x44015809300ee 0x72016c029003e) (w 0x1294212833d0606 0x112c1ac83350866 0x145400d81e70026 0x16c04c81cd0012)))) (q (q (q (w 0xcc03b802d012a 0xac025804d0126 0x1c008801f0052 0x10b424d80448013) (w 0x7624d85168023 0x7e1ef84b302ca 0xa60048081011a 0x174032812f007d)) (q (w 0x10b4040808d0052 0x12cc01040298012 0xa405c802187be 0xcc427440298012) (w 0x146421984a500ca 0x1240088020805b 0x241ef84b302ca 0xee233808c8023))) (q (q (w 0xb403d803500b5 0xa401d8011016e 0x2401d80210012 0x4628a80070052) (w 0x8601d80810119 0x2428940298012 0x3440c58086805b 0x11542c980d50086)) (q (w 0xb428b807f04fa 0xf7c259842908e2 0x1f2016c0290012 0xf840c584b7006e) (w 0xdd413e8451075e 0x142428285770b26 0xf7c25284b3005a 0x441f480090866))))) (q (q (q (q (w 0x2008c42d0052 0xe402180d503ae 0x11c428d85130036 0x140c21984a50852) (w 0x145401480090022 0xac400a4001800e 0x354004c27d0726 0x606280008023)) (q (w 0x5602485850181 0xd44301808f07fd 0x2bc0a38067004a 0xa7405380a305c2) (w 0xac05a80bf0006 0xe0008081002a 0x561aa8427065d 0x1840e6839300a5))) (q (q (w 0x59428b8263044e 0x15fc00082dd002a 0x1404080b50092 0x24400c401b8006) (w 0xb3413482710116 0xb1c30b84cd0b12 0xbfc17c82fd0036 0x15fc16e80150046)) (q (w 0x1405a80810092 0x7a001c0010006 0x1422002c0030042 0x56c0d940158062) (w 0x141200cc57d062a 0x145a00dc5090b26 0x1cc28985030022 0x12642328005016a)))) (q (q (q (w 0x841ef84b30bf6 0x5428540038006 0xc4410284f6800b 0x1034056852b0606) (w 0x461aa82a50882 0xea4278836f09dd 0x121c04e8317002b 0x17ec232811b002e)) (q (w 0x13aa002c011000a 0x11c00c8033090e 0x462fd84650236 0x1e40e882810b05) (w 0x101c244814b078e 0x161c2bb8063080a 0x1bc00885090a1a 0x134060800b000a))) (q (q (w 0x8c0b280c30002 0xf7c255800300da 0x2e02481b509b2 0x3a00cc0830cd9) (w 0x19bc0fa80190286 0xc4415281eb0b92 0x153407c802e801f 0x5418880970c9a)) (q (w 0x119408d800f090e 0x5c04e809b0bf6 0xf7c259801b0186 0x3c1c38010801f) (w 0xf7c259800b0036 0x594024802300da 0x2e00180c30002 0xe22007c05f0001))))))) (q (q (q (w 0x2e405e83f705b2 0x29c0498325001e 0x13aa007c001077a 0x27433784fd02de) (w 0x30c0008503002e 0x98a00ac003009e 0x7bc0444019844e 0x61c0c481050206)) (q (w 0x9c22b808708d6 0x2640a281df000a 0x5c04f800d0032 0x11b406180010236) (w 0x3c2fd84650866 0x13c00a84fd0016 0x140a000c5030006 0x5400080130022))) (q (w 0x2c00180c3001e 0x145c01380088003 0x17ec24c801d0a26 0x27c01083df0966) (w 0x17ec23280170236 0x400180c30a06 0x2880c5000e 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2463446 : (runProg 5 (evenMask 217) (s2463446,get4 s2463446 0) p2463446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h32 h39 h43 h55 h59 h61 h80 h95 h96 h123 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u107 := (R (R (R Z4068 u32 32) u43 43) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u124 := (R u127 (R u123 (R u107 Z3050 107) 123) 127)
  have u121 := (R u127 (R u123 (R u107 Z3056 107) 123) 127)
  have u115 := (R u127 (R u123 (R u107 Z3061 107) 123) 127)
  have u91 := (R u127 (R u123 (R u107 Z3063 107) 123) 127)
  have u27 := (R (R (R Z4035 u32 32) u91 91) u96 96)
  have u51 := (R (R (R Z4073 u32 32) u96 96) u115 115)
  have u57 := (R (R (R Z4076 u32 32) u96 96) u121 121)
  have u60 := (R (R (R Z4077 u32 32) u96 96) u124 124)
  have u113 := (R (R (R (R (R Z2538 u81 81) u97 97) u114 114) u115 115) u121 121)
  have good : Claims4 f s2463446 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u60 (R u27 Z1398 27) 60),(R Z2911 u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z449 65),(R u39 Z1868 39),Z3543,(R u65 Z449 65)⟩,⟨Z670,(R (R u107 Z2218 107) u111 111),Z3960,Z670⟩,⟨(R Z1070 u81 81),Z2456,(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨Z185,(R (R Z1496 u95 95) u125 125),(R u60 Z3085 60),Z185⟩,⟨(R u27 Z529 27),(R u98 Z1943 98),Z3747,(R u27 Z529 27)⟩,⟨(R (R Z772 u80 80) u111 111),Z2307,Z4140,(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1151 u55 55),(R u51 Z2653 51),(R Z1151 u55 55),(R Z1151 u55 55)⟩⟩,⟨⟨Z275,(R u63 (R u27 Z1566 27) 63),(R (R Z3227 u125 125) u128 128),Z275⟩,⟨(R Z616 u80 80),(R u39 Z2021 39),Z3830,(R Z616 u80 80)⟩,⟨(R u82 Z906 82),Z2338,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1212,Z2755,Z1212,Z1212⟩⟩,⟨⟨Z334,(R u98 Z1826 98),Z3333,Z334⟩,⟨Z650,(R u107 Z2103 107),Z3885,Z650⟩,⟨(R u82 Z1010 82),Z2365,(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨(R u18 Z1299 18),(R Z2800 u114 114),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1447,(R (R (R u57 Z2935 57) u59 59) u61 61),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R Z483 u2 2),(R (R Z1900 u97 97) u103 103),Z3596,(R Z483 u2 2)⟩,⟨Z716,(R u60 Z2242 60),Z3976,Z716⟩,⟨(R u18 Z1082 18),(R (R Z2482 u111 111) u128 128),(R u18 Z1082 18),(R u18 Z1082 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1507,(R u60 (R Z3094 u59 59) 60),(R u1 Z212 1)⟩,⟨(R u107 Z545 107),(R u39 Z1962 39),Z3787,(R u107 Z545 107)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2323 u111 111) u125 125),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨Z1156,(R (R (R Z2697 u114 114) u115 115) u124 124),Z1156,Z1156⟩⟩,⟨⟨(R u39 Z307 39),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u39 Z307 39)⟩,⟨Z621,Z2052,Z3854,Z621⟩,⟨Z917,Z2343,Z917,Z917⟩,⟨Z1224,Z2767,Z1224,Z1224⟩⟩,⟨⟨Z392,(R u98 Z1837 98),Z3341,Z392⟩,⟨Z654,(R u34 Z2135 34),Z3897,Z654⟩,⟨Z1032,Z2370,Z1032,Z1032⟩,⟨(R u82 Z1323 82),Z2859,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1469 u61 61),(R u60 (R u57 Z2968 57) 60),(R u65 Z125 65)⟩,⟨Z495,(R u34 Z1910 34),Z3635,Z495⟩,⟨(R Z720 u80 80),(R u107 Z2256 107),(R (R Z4050 u32 32) u96 96),(R Z720 u80 80)⟩,⟨(R u82 Z1103 82),(R (R Z2487 u80 80) u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1533,(R Z3198 u61 61),(R u65 Z227 65)⟩,⟨Z565,(R (R u39 Z1984 39) u55 55),Z3805,Z565⟩,⟨Z782,(R Z2327 u125 125),Z782,Z782⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2722 u55 55) u61 61),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z316 39),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u60 Z3269 60) 63),(R u39 Z316 39)⟩,⟨Z631,Z2056,Z3873,Z631⟩,⟨(R (R (R Z967 u81 81) u91 91) u115 115),Z2356,(R (R (R Z967 u81 81) u91 91) u115 115),(R (R (R Z967 u81 81) u91 91) u115 115)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z2779 u50 50),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1841 98),Z3467,(R Z405 u80 80)⟩,⟨Z659,(R u98 Z2154 98),Z3914,Z659⟩,⟨(R Z1044 u17 17),Z2377,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u82 Z1331 82),(R Z2883 u55 55),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨Z139,Z1479,(R u60 Z2978 60),Z139⟩,⟨(R Z510 u66 66),(R u98 Z1932 98),Z3686,(R Z510 u66 66)⟩,⟨Z747,Z2276,(R (R Z4075 u32 32) u96 96),Z747⟩,⟨(R u82 Z1115 82),(R (R (R u51 Z2616 51) u55 55) u59 59),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1545,Z3223,(R u65 Z237 65)⟩,⟨(R Z612 u80 80),(R u39 Z2016 39),Z3816,(R Z612 u80 80)⟩,⟨Z790,Z2331,Z790,Z790⟩,⟨Z1192,(R (R (R Z2748 u113 113) u119 119) u125 125),Z1192,Z1192⟩⟩,⟨⟨Z328,(R u107 Z1781 107),Z3318,Z328⟩,⟨Z645,(R u57 Z2070 57),Z3881,Z645⟩,⟨(R u82 Z999 82),Z2361,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u57 Z1254 57),Z2787,(R u57 Z1254 57),(R u57 Z1254 57)⟩⟩,⟨⟨(R u1 Z426 1),(R u39 Z1855 39),Z3524,(R u1 Z426 1)⟩,⟨Z666,(R u123 (R u107 Z2199 107) 123),Z3939,Z666⟩,⟨Z1063,(R u63 Z2398 63),Z1063,Z1063⟩,⟨(R (R u27 Z1364 27) u59 59),(R (R Z2906 u119 119) u128 128),(R (R u27 Z1364 27) u59 59),(R (R u27 Z1364 27) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 (R u27 Z1403 27) 60),(R u57 Z2922 57),(R u65 Z24 65)⟩,⟨(R u65 Z450 65),Z1887,Z3575,(R u65 Z450 65)⟩,⟨Z692,Z2223,(R (R Z3966 u32 32) u96 96),Z692⟩,⟨(R Z1072 u81 81),Z2458,(R Z1072 u81 81),(R Z1072 u81 81)⟩⟩,⟨⟨Z186,(R (R Z1497 u95 95) u125 125),(R u60 Z3087 60),Z186⟩,⟨Z539,(R u98 Z1944 98),Z3756,Z539⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z2309,Z4158,(R (R (R Z773 u80 80) u95 95) u111 111)⟩,⟨(R Z1153 u55 55),(R u60 (R u51 Z2655 51) 60),(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨Z287,(R u63 Z1569 63),(R Z3228 u125 125),Z287⟩,⟨Z618,Z2025,Z3833,Z618⟩,⟨(R u82 Z907 82),Z2339,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1214,Z2756,Z1214,Z1214⟩⟩,⟨⟨Z340,(R u98 Z1827 98),Z3335,Z340⟩,⟨Z651,(R (R Z2115 u97 97) u121 121),Z3886,Z651⟩,⟨(R u82 Z1011 82),Z2367,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),(R Z2802 u114 114),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z88,Z1452,(R (R (R u57 Z2938 57) u59 59) u61 61),Z88⟩,⟨Z486,(R (R Z1901 u97 97) u103 103),Z3613,Z486⟩,⟨Z717,(R u107 Z2250 107),Z3977,Z717⟩,⟨(R u18 Z1083 18),(R (R (R Z2484 u80 80) u111 111) u128 128),(R u18 Z1083 18),(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1509,(R u60 (R Z3096 u59 59) 60),(R u1 Z213 1)⟩,⟨(R u107 Z547 107),(R u39 Z1971 39),Z3789,(R u107 Z547 107)⟩,⟨Z778,(R Z2324 u111 111),Z778,Z778⟩,⟨Z1158,Z2700,Z1158,Z1158⟩⟩,⟨⟨(R u39 Z309 39),(R u98 Z1735 98),(R u63 (R u60 Z3265 60) 63),(R u39 Z309 39)⟩,⟨Z622,Z2053,Z3858,Z622⟩,⟨(R u51 (R u27 Z926 27) 51),Z2344,(R u51 (R u27 Z926 27) 51),(R u51 (R u27 Z926 27) 51)⟩,⟨Z1227,Z2768,Z1227,Z1227⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z1838 98),Z3412,(R Z400 u80 80)⟩,⟨Z656,(R u98 Z2145 98),(R (R Z3903 u32 32) u96 96),Z656⟩,⟨Z1037,Z2371,Z1037,Z1037⟩,⟨(R u82 Z1325 82),Z2872,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1470 u61 61),(R u60 (R u57 Z2969 57) 60),(R u65 Z126 65)⟩,⟨Z497,(R u34 Z1911 34),Z3639,Z497⟩,⟨(R Z721 u80 80),(R u107 Z2258 107),(R (R Z4069 u32 32) u96 96),(R Z721 u80 80)⟩,⟨(R u82 Z1107 82),(R u57 (R u51 Z2499 51) 57),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1534,(R Z3199 u61 61),(R u65 Z231 65)⟩,⟨Z575,Z2011,Z3806,Z575⟩,⟨Z784,(R (R Z2328 u111 111) u125 125),Z784,Z784⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2726 u55 55) u61 61),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z318 39),Z1746,(R u63 (R u60 Z3270 60) 63),(R u39 Z318 39)⟩,⟨Z632,Z2057,Z3874,Z632⟩,⟨(R u18 Z972 18),Z2357,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R u57 Z1242 57),Z2781,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z406,Z1850,Z3488,Z406⟩,⟨Z660,(R u98 Z2157 98),Z3917,Z660⟩,⟨Z1051,(R u63 Z2385 63),Z1051,Z1051⟩,⟨(R u82 Z1332 82),(R Z2884 u55 55),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨Z172,Z1481,Z3010,Z172⟩,⟨Z512,(R u98 Z1936 98),Z3735,Z512⟩,⟨Z748,(R Z2299 u61 61),(R (R Z4078 u32 32) u96 96),Z748⟩,⟨(R u82 Z1119 82),(R (R (R u51 Z2619 51) u55 55) u59 59),(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1546,(R (R Z3224 u125 125) u128 128),(R u65 Z238 65)⟩,⟨(R Z613 u80 80),(R u39 Z2017 39),Z3817,(R Z613 u80 80)⟩,⟨Z792,Z2332,Z792,Z792⟩,⟨Z1198,(R (R Z2750 u119 119) u125 125),Z1198,Z1198⟩⟩,⟨⟨Z329,(R (R (R Z1795 u97 97) u103 103) u115 115),Z3325,Z329⟩,⟨Z646,(R u57 Z2083 57),Z3882,Z646⟩,⟨(R u82 Z1000 82),Z2362,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1267,Z2788,Z1267,Z1267⟩⟩,⟨⟨(R u65 Z434 65),(R u39 Z1856 39),Z3525,(R u65 Z434 65)⟩,⟨Z667,(R u123 (R u107 Z2204 107) 123),Z3940,Z667⟩,⟨Z1064,(R u63 (R u39 Z2402 39) 63),Z1064,Z1064⟩,⟨(R (R u27 Z1366 27) u59 59),(R (R Z2907 u119 119) u128 128),(R (R u27 Z1366 27) u59 59),(R (R u27 Z1366 27) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u60 (R u27 Z1404 27) 60),(R (R (R u57 Z2933 57) u59 59) u61 61),(R u65 Z25 65)⟩,⟨(R u65 Z452 65),Z1888,Z3579,(R u65 Z452 65)⟩,⟨Z695,(R u60 Z2235 60),Z3971,Z695⟩,⟨(R Z1074 u81 81),Z2459,(R Z1074 u81 81),(R Z1074 u81 81)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1499 u95 95) u125 125),(R u60 (R Z3092 u59 59) 60),(R Z190 u66 66)⟩,⟨(R u107 Z542 107),(R u98 Z1948 98),Z3758,(R u107 Z542 107)⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z2311,Z4164,(R (R (R Z774 u80 80) u95 95) u111 111)⟩,⟨(R Z1154 u55 55),(R u60 (R u51 Z2656 51) 60),(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨Z288,(R u63 (R u27 Z1571 27) 63),(R Z3229 u128 128),Z288⟩,⟨Z619,Z2028,Z3835,Z619⟩,⟨(R u82 Z910 82),Z2341,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1215,Z2757,Z1215,Z1215⟩⟩,⟨⟨Z343,(R u98 Z1829 98),Z3337,Z343⟩,⟨Z652,Z2117,Z3895,Z652⟩,⟨Z1023,Z2368,Z1023,Z1023⟩,⟨(R u82 Z1319 82),(R Z2804 u114 114),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1455,Z2965,(R u1 Z99 1)⟩,⟨Z488,(R (R Z1904 u97 97) u103 103),Z3620,Z488⟩,⟨(R Z718 u80 80),(R u107 Z2253 107),Z3980,(R Z718 u80 80)⟩,⟨(R u18 Z1089 18),(R (R (R Z2485 u80 80) u111 111) u128 128),(R u18 Z1089 18),(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1510,Z3177,(R u65 Z225 65)⟩,⟨(R u107 Z551 107),(R (R u39 Z1982 39) u55 55),Z3801,(R u107 Z551 107)⟩,⟨Z779,(R (R Z2325 u111 111) u125 125),Z779,Z779⟩,⟨(R (R Z1177 u95 95) u119 119),Z2710,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z310 39),(R u98 Z1736 98),(R u63 Z3266 63),(R u39 Z310 39)⟩,⟨Z628,Z2054,Z3861,Z628⟩,⟨(R u51 (R u27 Z935 27) 51),Z2345,(R u51 (R u27 Z935 27) 51),(R u51 (R u27 Z935 27) 51)⟩,⟨Z1235,(R Z2776 u50 50),Z1235,Z1235⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1839 98),Z3451,(R Z401 u80 80)⟩,⟨Z657,(R u98 Z2148 98),Z3909,Z657⟩,⟨Z1038,Z2374,Z1038,Z1038⟩,⟨(R u82 Z1328 82),(R Z2880 u55 55),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1471 u61 61),(R u57 Z2971 57),(R u65 Z127 65)⟩,⟨Z498,(R u34 Z1917 34),Z3641,Z498⟩,⟨(R Z723 u80 80),Z2262,(R (R Z4070 u32 32) u96 96),(R Z723 u80 80)⟩,⟨(R u82 Z1109 82),(R u51 Z2598 51),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1535,(R Z3200 u61 61),(R u65 Z232 65)⟩,⟨Z593,(R u39 Z2013 39),Z3810,Z593⟩,⟨Z786,Z2329,Z786,Z786⟩,⟨(R (R Z1181 u95 95) u119 119),Z2736,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u39 Z319 39),(R u51 (R u39 Z1752 39) 51),(R u63 Z3272 63),(R u39 Z319 39)⟩,⟨Z633,(R Z2060 u103 103),Z3875,Z633⟩,⟨(R u18 Z985 18),Z2358,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2782,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨(R u1 Z420 1),Z1852,Z3495,(R u1 Z420 1)⟩,⟨Z663,(R u98 Z2160 98),Z3918,Z663⟩,⟨Z1053,(R u63 (R u39 Z2390 39) 63),Z1053,Z1053⟩,⟨(R u82 Z1334 82),Z2898,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨Z176,Z1490,(R (R (R Z3013 u114 114) u121 121) u124 124),Z176⟩,⟨(R u27 Z518 27),(R u98 Z1937 98),Z3739,(R u27 Z518 27)⟩,⟨Z749,(R Z2300 u61 61),Z4136,Z749⟩,⟨(R u82 Z1120 82),Z2647,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z239 65),(R Z1548 u96 96),(R (R Z3225 u125 125) u128 128),(R u65 Z239 65)⟩,⟨(R Z614 u80 80),(R u39 Z2019 39),Z3826,(R Z614 u80 80)⟩,⟨Z795,Z2333,Z795,Z795⟩,⟨Z1201,(R (R (R Z2752 u113 113) u119 119) u125 125),Z1201,Z1201⟩⟩,⟨⟨Z331,Z1799,Z3327,Z331⟩,⟨Z647,(R u107 Z2091 107),Z3883,Z647⟩,⟨(R u82 Z1007 82),Z2363,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R (R (R Z1285 u81 81) u91 91) u121 121),Z2793,(R (R (R Z1285 u81 81) u91 91) u121 121),(R (R (R Z1285 u81 81) u91 91) u121 121)⟩⟩,⟨⟨(R u65 Z437 65),(R u39 Z1866 39),Z3536,(R u65 Z437 65)⟩,⟨Z668,(R u123 (R u107 Z2210 107) 123),(R (R Z3946 u32 32) u96 96),Z668⟩,⟨Z1065,Z2435,Z1065,Z1065⟩,⟨(R (R u27 Z1367 27) u59 59),(R (R Z2909 u119 119) u128 128),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R u57 Z2934 57) u59 59) u61 61),(R u65 Z28 65)⟩,⟨Z455,Z1898,Z3591,Z455⟩,⟨Z715,(R u60 Z2240 60),Z3972,Z715⟩,⟨(R u18 Z1081 18),Z2460,(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1500,(R u60 (R Z3093 u59 59) 60),(R u1 Z206 1)⟩,⟨Z543,Z1955,Z3763,Z543⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z2320,(R (R (R Z775 u80 80) u95 95) u111 111),(R (R (R Z775 u80 80) u95 95) u111 111)⟩,⟨(R Z1155 u55 55),Z2692,(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨Z300,(R u63 (R u27 Z1572 27) 63),(R u63 Z3235 63),Z300⟩,⟨Z620,Z2051,Z3837,Z620⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2342,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1218,Z2762,Z1218,Z1218⟩⟩,⟨⟨(R Z348 u103 103),(R u98 Z1836 98),Z3339,(R Z348 u103 103)⟩,⟨Z653,(R u34 Z2125 34),Z3896,Z653⟩,⟨Z1025,Z2369,Z1025,Z1025⟩,⟨(R u82 Z1322 82),(R Z2805 u114 114),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1464,(R u60 (R u57 Z2966 57) 60),(R u65 Z118 65)⟩,⟨Z489,(R u34 Z1906 34),Z3632,Z489⟩,⟨(R Z719 u80 80),(R u107 Z2254 107),(R (R Z4019 u32 32) u96 96),(R Z719 u80 80)⟩,⟨(R u18 Z1094 18),(R (R (R Z2486 u80 80) u111 111) u128 128),(R u18 Z1094 18),(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1532,Z3194,(R u65 Z226 65)⟩,⟨(R u107 Z556 107),(R (R u39 Z1983 39) u55 55),Z3803,(R u107 Z556 107)⟩,⟨Z781,(R (R Z2326 u111 111) u125 125),Z781,Z781⟩,⟨(R Z1178 u119 119),(R (R Z2721 u55 55) u61 61),(R Z1178 u119 119),(R Z1178 u119 119)⟩⟩,⟨⟨(R u39 Z315 39),(R u98 Z1739 98),(R u63 Z3267 63),(R u39 Z315 39)⟩,⟨Z630,Z2055,Z3866,Z630⟩,⟨Z949,Z2354,Z949,Z949⟩,⟨(R u27 Z1236 27),(R Z2778 u50 50),(R u27 Z1236 27),(R u27 Z1236 27)⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1840 98),Z3465,(R Z403 u80 80)⟩,⟨Z658,(R u98 Z2151 98),Z3913,Z658⟩,⟨Z1043,Z2375,Z1043,Z1043⟩,⟨(R u82 Z1329 82),(R Z2881 u55 55),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1473 u61 61),(R u57 Z2972 57),(R u65 Z128 65)⟩,⟨(R Z509 u66 66),(R u34 Z1922 34),Z3684,(R Z509 u66 66)⟩,⟨Z724,Z2267,(R (R Z4074 u32 32) u96 96),Z724⟩,⟨(R u82 Z1113 82),(R (R (R u51 Z2615 51) u55 55) u59 59),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1536,(R Z3201 u61 61),(R u65 Z233 65)⟩,⟨Z606,(R u39 Z2014 39),Z3813,Z606⟩,⟨Z788,Z2330,Z788,Z788⟩,⟨Z1182,(R (R (R Z2747 u113 113) u119 119) u125 125),Z1182,Z1182⟩⟩,⟨⟨(R u39 Z320 39),(R u51 (R u39 Z1765 39) 51),Z3317,(R u39 Z320 39)⟩,⟨Z634,Z2064,Z3880,Z634⟩,⟨(R u82 Z997 82),Z2359,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2783,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨(R u1 Z421 1),(R u39 Z1854 39),Z3496,(R u1 Z421 1)⟩,⟨Z664,(R u98 Z2161 98),(R (R Z3925 u32 32) u96 96),Z664⟩,⟨Z1057,(R u63 (R u39 Z2396 39) 63),Z1057,Z1057⟩,⟨(R (R u27 Z1363 27) u59 59),Z2901,(R (R u27 Z1363 27) u59 59),(R (R u27 Z1363 27) u59 59)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1495 u95 95) u125 125),(R (R (R Z3015 u114 114) u121 121) u124 124),Z184⟩,⟨(R u27 Z524 27),(R u98 Z1942 98),Z3745,(R u27 Z524 27)⟩,⟨Z750,(R Z2302 u61 61),Z4137,Z750⟩,⟨Z1129,(R u60 (R u51 Z2652 51) 60),Z1129,Z1129⟩⟩,⟨⟨Z244,(R Z1552 u96 96),(R (R Z3226 u125 125) u128 128),Z244⟩,⟨Z615,(R u39 Z2020 39),Z3829,Z615⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2336,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1211,Z2753,Z1211,Z1211⟩⟩,⟨⟨Z332,(R u34 Z1810 34),Z3328,Z332⟩,⟨Z648,(R u107 Z2094 107),Z3884,Z648⟩,⟨(R u82 Z1009 82),Z2364,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1288,Z2794,Z1288,Z1288⟩⟩,⟨⟨(R u65 Z443 65),(R u39 Z1867 39),Z3540,(R u65 Z443 65)⟩,⟨Z669,(R u123 (R u107 Z2212 107) 123),Z3952,Z669⟩,⟨Z1069,Z2446,Z1069,Z1069⟩,⟨Z1394,(R (R Z2910 u119 119) u128 128),Z1394,Z1394⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2463446 ok2463446)
