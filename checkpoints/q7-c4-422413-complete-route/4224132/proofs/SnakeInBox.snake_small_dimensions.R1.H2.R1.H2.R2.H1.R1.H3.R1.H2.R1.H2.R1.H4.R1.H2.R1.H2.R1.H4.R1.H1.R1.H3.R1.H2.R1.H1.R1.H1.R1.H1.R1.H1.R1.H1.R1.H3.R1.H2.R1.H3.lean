import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2570184 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 117659421818926) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003266567) (lf 15638012041) (lf 66528306077785)) (node (node (lf 17043571204107) (lf 983141) (lf 17043571204107) (lf 17043571204107)) (lf 12685025453) (lf 133605361361107) (lf 3309875)) (node (lf 47830836387863) (lf 93091568025198314593337364) (lf 12765570287955625001034) (lf 3457383)) (node (lf 86322065875085) (lf 4094124077) (lf 1612345848116297766) (lf 10201374744))) (node (node (node (lf 10134560903) (lf 12214730806) (lf 10134560903) (lf 10134560903)) (lf 8486285992611741450374) (lf 6241787981) (lf 3162371)) (node (lf 1187857) (lf 97318524510375) (lf 14564368595) (lf 3244349)) (node (lf 819738705199775878) (lf 30239992635415) (lf 6241869901) (lf 3391859)) (node (lf 18144022421519) (lf 12416589985) (lf 108807456308923179341512744) (lf 10469810204))) (node (node (node (lf 110511187435657) (lf 1876035) (lf 110511187435657) (lf 110511187435657)) (lf 15637815465) (lf 44535523106831) (lf 3211543)) (node (lf 7674638256168252833928) (lf 11879702673) (lf 12617996332616565440534) (lf 3359055)) (node (lf 7969822190145161576596) (lf 66524279136281) (lf 778271) (lf 3441023)) (node (lf 88521223381137) (lf 125358554317000) (lf 13429734148748914294828) (lf 1875998))) (node (node (node (lf 10403045515) (lf 126458199326806) (lf 10403045515) (lf 10403045515)) (lf 102816082649227) (lf 14027423944) (lf 3162407)) (node (lf 12013756563) (lf 133603213615283) (lf 5973401625) (lf 3391835)) (node (lf 120407060603027) (lf 1414163272303001642) (lf 13060754226330580041762) (lf 15369109520)) (node (lf 1384611) (lf 1646665) (lf 1666395090623021106) (lf 14631067738)))) (node (node (node (node (lf 1204363) (lf 126455514972206) (lf 1204363) (lf 1204363)) (lf 88859811120682653817520134) (lf 50033081278475) (lf 1693419988130267224)) (node (node (lf 25840603750411) (lf 15436021862) (lf 25840603750411) (lf 25840603750411)) (lf 15906349229) (lf 133605092909203) (lf 3473719)) (node (lf 47832446984211) (lf 16443154611) (lf 121510733439131) (lf 3309929)) (node (lf 103914386137229) (lf 11658617006051033448476) (lf 127558852821190) (lf 133051108442136))) (node (node (node (lf 11208351879) (lf 12482887738) (lf 11208351879) (lf 11208351879)) (lf 3288670247) (lf 14027432139) (lf 3285391)) (node (lf 97316511015053) (lf 96768768688270) (lf 14832836821) (lf 3178821)) (node (lf 84122774184073) (lf 1396146124410372118) (lf 761933) (lf 3424633)) (node (lf 10551960966121102950414) (lf 103366442483872) (lf 15906660555) (lf 133051376877596))) (node (node (node (lf 1138699) (lf 983107) (lf 1138699) (lf 1138699)) (lf 8560118009301034123400) (lf 12322848423588720590862) (lf 3359007)) (node (lf 3422740499) (lf 1466419) (lf 118211661586583) (lf 3490127)) (node (lf 1269787) (lf 11511308765289616048152) (lf 6376054863) (lf 83572547584016)) (node (lf 88521156264080) (lf 43435608825863) (lf 62129722695729) (lf 983070))) (node (node (node (lf 13624369291) (lf 14630559834) (lf 13624369291) (lf 13624369291)) (lf 6862972516324592599178) (lf 50033618231379) (lf 3424553)) (node (lf 1220629) (lf 133602945163411) (lf 5973385241) (lf 3375457)) (node (lf 120409073868947) (lf 103916399648939) (lf 1089997568963535010) (lf 9664659472)) (node (lf 1482921) (lf 5973352521) (lf 134156727763122) (lf 15435874339)))) (node (node (node (node (lf 1105927) (lf 102266795671606) (lf 1105927) (lf 1105927)) (lf 100616656707719) (lf 120410282221707) (lf 7852630109)) (node (lf 43433863667727) (lf 26941189349415) (lf 1089990970819895442) (lf 3211577)) (node (lf 84023517546404981246148614) (lf 12685058197) (lf 120960977617050) (lf 3375473)) (node (lf 6936696433977169445004) (lf 103916399665309) (lf 1908841) (lf 10940022812))) (node (node (node (lf 13356032135) (lf 15369453626) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 14832771277) (lf 3449251)) (node (lf 114910844559501) (lf 62125695688749) (lf 14832803989) (lf 3293509)) (node (lf 119307280507017) (lf 100617327796375) (lf 121510733389981) (lf 3187075)) (node (lf 18144022470673) (lf 811075) (lf 15839543498) (lf 11677319198))) (node (node (node (lf 5033287691) (lf 1876046) (lf 5033287691) (lf 5033287691)) (lf 10994466657705893576714) (lf 62127843434573) (lf 3490079)) (node (lf 5570453523) (lf 32439284424723) (lf 972895731106496662) (lf 3342675)) (node (lf 32437673615379) (lf 12416639129) (lf 6241853473) (lf 10939924496)) (node (lf 417827) (lf 98530627489893313900199942) (lf 1657386792527724592) (lf 12215148598))) (node (node (node (lf 95118293049483) (lf 133055537627226) (lf 95118293049483) (lf 95118293049483)) (lf 7315234859) (lf 50033618214931) (lf 3359023)) (node (lf 117108525703317) (lf 8929043885775664726162) (lf 8120901657) (lf 3490145)) (node (lf 981886983818403986) (lf 103366643826858) (lf 893029) (lf 10939990040)) (node (lf 1876149) (lf 14564270279) (lf 66528306159669) (lf 16241279011)))) (node (node (node (node (lf 4764852231) (lf 119858981978166) (lf 4764852231) (lf 4764852231)) (lf 127005875364007) (lf 1679437) (lf 208914994790460)) (node (lf 79174434898054) (lf 1360113478899417126) (lf 7852433491) (lf 3359035)) (node (lf 118207768879239) (lf 1499191) (lf 6241869909) (lf 3482023)) (node (lf 8117414155484147122316) (lf 851282596235411612) (lf 66527500755017) (lf 10469531676))) (node (node (node (lf 92918464454791) (lf 12483231802) (lf 92918464454791) (lf 92918464454791)) (lf 11342766217) (lf 14832738445) (lf 3383707)) (node (lf 7674566190327676371080) (lf 11879702701) (lf 48934106488855) (lf 3342663)) (node (lf 119309428007061) (lf 100617260679318) (lf 121510263619740) (lf 3416479)) (node (lf 2214846481) (lf 1876169) (lf 15168258218) (lf 639006))) (node (node (node (lf 9597722763) (lf 983118) (lf 9597722763) (lf 9597722763)) (lf 11745468587) (lf 62127843434513) (lf 3227941)) (node (lf 14161191059) (lf 102816619602099) (lf 5973401685) (lf 3473751)) (node (lf 50031738740763) (lf 833265998702641304) (lf 1585318752055656480) (lf 9664315408)) (node (lf 1466531) (lf 127007083520135) (lf 64329148424243) (lf 1335374))) (node (node (node (lf 112711552966797) (lf 917605) (lf 112711552966797) (lf 112711552966797)) (lf 11879686315) (lf 102158438020455122562727954) (lf 3506479)) (node (lf 17044108140563) (lf 3825639475) (lf 119311374647496) (lf 3309923)) (node (lf 51129237069837) (lf 1548349) (lf 1941733) (lf 10201096216)) (node (lf 56628003282983) (lf 15638077641) (lf 134706483601589) (lf 100067235512366))))) (node (node (node (node (node (lf 1138823) (lf 119858445107246) (lf 1138823) (lf 1138823)) (lf 56628540137479) (lf 8560262142083443769480) (lf 66528306077753)) (node (node (lf 25840603766799) (lf 1876088) (lf 25840603766799) (lf 25840603766799)) (lf 11879686285) (lf 133604958691475) (lf 3424565)) (node (lf 47832447000599) (lf 12416622771) (lf 12765570287955625000986) (lf 3506535)) (node (lf 103914386186389) (lf 4094124061) (lf 1612345848116068390) (lf 15369175064))) (node (node (node (lf 11208302727) (lf 133053121708086) (lf 11208302727) (lf 11208302727)) (lf 8486322021408760414342) (lf 7315529805) (lf 3187075)) (node (lf 26940249612303) (lf 97318524477583) (lf 14832804051) (lf 3277117)) (node (lf 963853893275631750) (lf 1396146674501828646) (lf 6241869853) (lf 3424627)) (node (lf 17044242358287) (lf 1515697) (lf 128108608430249) (lf 15369207836))) (node (node (node (lf 110512261243017) (lf 15435874371) (lf 110512261243017) (lf 110512261243017)) (lf 12416524425) (lf 12322848423588720623686) (lf 3244315)) (node (lf 1204243) (lf 11879686289) (lf 119311441748167) (lf 3408207)) (node (lf 7969822186296669536392) (lf 66524279119897) (lf 6376087639) (lf 3473791)) (node (lf 10805813401) (lf 1630279) (lf 15906480301) (lf 15435874334))) (node (node (node (lf 11476787339) (lf 14362214486) (lf 11476787339) (lf 11476787339)) (lf 12550791339) (lf 14027423888) (lf 3211559)) (node (lf 14161240211) (lf 133602810945683) (lf 66526426882121) (lf 3440987)) (node (lf 102814874558603) (lf 1414163272303001626) (lf 106994141352965631956762658) (lf 126453501706256)) (node (lf 1417379) (lf 5436416071) (lf 133605898215603) (lf 1876003)))) (node (node (node (node (lf 1335435) (lf 11677859886) (lf 1335435) (lf 1335435)) (lf 100617059377319) (lf 12175202411205714526218) (lf 1693419988130267192)) (node (node (lf 43432789794827) (lf 16241279088) (lf 43432789794827) (lf 43432789794827)) (lf 15906218125) (lf 133605361344659) (lf 3506487)) (node (lf 30238650327047) (lf 12685090997) (lf 121510733373595) (lf 3244397)) (node (lf 121506572181645) (lf 12685107381) (lf 127558852821158) (lf 10201530392))) (node (node (node (lf 13355835527) (lf 117660227125306) (lf 13355835527) (lf 13355835527)) (lf 3825541159) (lf 14832738507) (lf 3293443)) (node (lf 97316511015049) (lf 96768768655502) (lf 16443449557) (lf 3195205)) (node (lf 101715094462613) (lf 101717107957927) (lf 6241755165) (lf 3449251)) (node (lf 10551960965571011592206) (lf 581699) (lf 15906660523) (lf 10469965852))) (node (node (node (lf 1006739467) (lf 14362001486) (lf 1006739467) (lf 1006739467)) (lf 1400875) (lf 12322848423038629232654) (lf 3408159)) (node (lf 5570224147) (lf 32439284441139) (lf 118761685926086) (lf 3539279)) (node (lf 32437673631771) (lf 12416639157) (lf 6376054815) (lf 85771570872336)) (node (lf 1335331) (lf 56630687948871) (lf 62129454063665) (lf 11677319203))) (node (node (node (lf 13624500363) (lf 15369715802) (lf 13624500363) (lf 13624500363)) (lf 1417261) (lf 63227757764691) (lf 3162411)) (node (lf 86321931657363) (lf 133603213598867) (lf 66526426865689) (lf 3408225)) (node (lf 120409073868939) (lf 103916399648923) (lf 1876069) (lf 85772107743256)) (node (lf 1876137) (lf 7047094345) (lf 133605831098546) (lf 15436374118)))) (node (node (node (node (lf 1006706695) (lf 12214362166) (lf 1006706695) (lf 1006706695)) (lf 127005875314855) (lf 13758980235) (lf 7852630077)) (node (lf 81605370723237347941498886) (lf 26941189349391) (lf 1744981) (lf 3277113)) (node (lf 100615582834835) (lf 16443220149) (lf 120960977551514) (lf 3408241)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 66528037642343) (lf 95667980976156))) (node (node (node (lf 7305658333200028598407) (lf 126456320278586) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 89464347826477860678582280) (lf 15906513101) (lf 3482023)) (node (lf 114910844559497) (lf 62125695688745) (lf 16443416725) (lf 3342661)) (node (lf 119309428007063) (lf 101167352135846) (lf 121510666338508) (lf 3219847)) (node (lf 2214846493) (lf 11953940565911115726914) (lf 15839543466) (lf 12214255646))) (node (node (node (lf 2885902347) (lf 15435874382) (lf 2885902347) (lf 2885902347)) (lf 10994520700901422022666) (lf 5436465225) (lf 3522847)) (node (lf 10134659219) (lf 63225878470707) (lf 118761685827734) (lf 3359063)) (node (lf 50029859659795) (lf 101717107875993) (lf 6241787937) (lf 95667175669776)) (node (lf 811043) (lf 98531217821732469624815622) (lf 1657386792259289136) (lf 12482723875))) (node (node (node (lf 112710479093899) (lf 14630715482) (lf 112710479093899) (lf 112710479093899)) (lf 4094042157) (lf 63227757748243) (lf 3408175)) (node (lf 954862087250813074) (lf 8929061900174174208146) (lf 66526426767385) (lf 3514795)) (node (lf 981886983818403978) (lf 103366643826842) (lf 958565) (lf 95667712540696)) (node (lf 1026919682631073954) (lf 15638012103) (lf 7852679253) (lf 16241680498)))) (node (node (node (node (lf 2617434119) (lf 12214640694) (lf 2617434119) (lf 2617434119)) (lf 127005338427527) (lf 5436448843) (lf 208914994659388)) (node (lf 95667176464522) (lf 1360113478899417102) (lf 6241853525) (lf 3391803)) (node (lf 118209782161559) (lf 31339772796967) (lf 6241869901) (lf 3506545)) (node (lf 8117414157133615890572) (lf 1548473) (lf 66527500754985) (lf 10469621788))) (node (node (node (lf 92919001325703) (lf 639043) (lf 92919001325703) (lf 92919001325703)) (lf 15637749927) (lf 15906480269) (lf 3211529)) (node (lf 7674638247921714299016) (lf 97318524526737) (lf 12617996333166656897094) (lf 3162443)) (node (lf 119309428007049) (lf 1515577) (lf 778331) (lf 3359103)) (node (lf 2214830105) (lf 1745101) (lf 1941613) (lf 14362001438))) (node (node (node (lf 10403029131) (lf 119861129461846) (lf 10403029131) (lf 10403029131)) (lf 102815948431499) (lf 7583965261) (lf 3260709)) (node (lf 10403111059) (lf 100617462112403) (lf 66526426882133) (lf 3490135)) (node (lf 50031738707987) (lf 1531963) (lf 1585318752055590944) (lf 117657408552976)) (node (lf 1859747) (lf 127008023044231) (lf 1666395641519816786) (lf 14362001443))) (node (node (node (lf 918828891648401546) (lf 1876080) (lf 918828891648401546) (lf 918828891648401546)) (lf 12684992683) (lf 120410953392339) (lf 3522863)) (node (lf 30238247673875) (lf 4094074931) (lf 119311240331416) (lf 3342691)) (node (lf 85837127663781805736280084) (lf 33539064504349) (lf 2007269) (lf 10201186328)) (node (lf 56628540153895) (lf 14027399305) (lf 134706416615636) (lf 102266258800686))))) (node (node (node (node (node (lf 1204359) (lf 11677769774) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 1663051) (lf 66528305946681)) (node (node (lf 43432789811215) (lf 15435956326) (lf 43432789811215) (lf 43432789811215)) (lf 15906250925) (lf 133605361377491) (lf 3359031)) (node (lf 30238650327059) (lf 12685058227) (lf 12765570287955624935450) (lf 3539303)) (node (lf 121506572230805) (lf 4094074909) (lf 1612345298024710182) (lf 126454038577176))) (node (node (node (lf 13355786375) (lf 12214796342) (lf 13355786375) (lf 13355786375)) (lf 8486322024707295297670) (lf 5436448781) (lf 3195139)) (node (lf 82209907429036952849072140) (lf 792729753094504590) (lf 16443416787) (lf 3350935)) (node (lf 963870385950048390) (lf 1396146674501828630) (lf 761941) (lf 3252619)) (node (lf 10551960966121102983190) (lf 1515681) (lf 128108541542600) (lf 126454307012636))) (node (node (node (lf 900812294115631238) (lf 917571) (lf 900812294115631238) (lf 900812294115631238)) (lf 15637881001) (lf 100948774286038799349235726) (lf 3391773)) (node (lf 1543675923) (lf 11879653521) (lf 119311441748119) (lf 3440975)) (node (lf 7969822190145161576584) (lf 66524279021593) (lf 6376087631) (lf 3506559)) (node (lf 10805813393) (lf 47834058006599) (lf 130307430383788) (lf 917534))) (node (node (node (lf 13624270987) (lf 133055269191766) (lf 13624270987) (lf 13624270987)) (lf 11745452171) (lf 14027391120) (lf 3309863)) (node (lf 14161436819) (lf 102816619585683) (lf 66526426882073) (lf 3490139)) (node (lf 120407060603019) (lf 1414163272302936090) (lf 13060808269526108487714) (lf 9664593936)) (node (lf 1482915) (lf 5973286983) (lf 134156727894226) (lf 1335397)))) (node (node (node (node (lf 1335443) (lf 133052584837166) (lf 1335443) (lf 1335443)) (lf 96218610196615) (lf 12175256454401242972170) (lf 1693419988130136120)) (node (node (lf 25840603750407) (lf 983152) (lf 25840603750407) (lf 25840603750407)) (lf 8707709976289488486540) (lf 981902380739747986) (lf 3522871)) (node (lf 47830836371463) (lf 12416622741) (lf 120410684874907) (lf 3309933)) (node (lf 121508719730837) (lf 12685107373) (lf 127558852591782) (lf 10469228572))) (node (node (node (lf 11208417415) (lf 119859250413626) (lf 11208417415) (lf 11208417415)) (lf 3825606697) (lf 15906480331) (lf 3326211)) (node (lf 114910844559503) (lf 96218677297294) (lf 14564368533) (lf 3227973)) (node (lf 119307280507029) (lf 101717107957911) (lf 761885) (lf 3506553)) (node (lf 1318945) (lf 614467) (lf 15906463915) (lf 286750))) (node (node (node (lf 1812062219) (lf 14630469710) (lf 1812062219) (lf 1812062219)) (lf 32438747504683) (lf 1712209) (lf 3440927)) (node (lf 3422773267) (lf 63225610018867) (lf 972895731106496662) (lf 3162451)) (node (lf 50029859676187) (lf 101717107974297) (lf 6375989279) (lf 9663922192)) (node (lf 319523) (lf 47834057990151) (lf 1657386792527921232) (lf 11678277678))) (node (node (node (lf 7453250302387237781643) (lf 126458467762266) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3288703019) (lf 63228026200147) (lf 3309867)) (node (lf 99516339626131) (lf 6863008549520194945170) (lf 8120901705) (lf 3440993)) (node (lf 837755303000948874) (lf 103916399583387) (lf 827491) (lf 10200793112)) (node (lf 1482925) (lf 7047159881) (lf 2007157) (lf 917539)))) (node (node (node (node (lf 1543626759) (lf 12214452278) (lf 1543626759) (lf 1543626759)) (lf 127004935774343) (lf 14698504331) (lf 7315628093)) (node (lf 96216999387275) (lf 26941189316623) (lf 5973385299) (lf 3309881)) (node (lf 118207768879251) (lf 16443154581) (lf 120410617757850) (lf 3441009)) (node (lf 8117414157133615939732) (lf 12685058205) (lf 62129454243913) (lf 100066027552796))) (node (node (node (lf 9740205143287027277830) (lf 12483166266) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 11879653543) (lf 14027432077) (lf 3514795)) (node (lf 114910844690577) (lf 62125695688721) (lf 1761367) (lf 3162439)) (node (lf 101715094446217) (lf 101167352135830) (lf 121510666338460) (lf 3375485)) (node (lf 18144022437905) (lf 1679561) (lf 15839346858) (lf 12482723870))) (node (node (node (lf 5033385995) (lf 917582) (lf 5033385995) (lf 5033385995)) (lf 102816082665643) (lf 7583965263) (lf 3178789)) (node (lf 10403094675) (lf 63225610002451) (lf 118211594469526) (lf 3408215)) (node (lf 32437673615371) (lf 12416622745) (lf 5973352481) (lf 100065222246416)) (node (lf 1368227) (lf 127008023060679) (lf 13577312604388730732592) (lf 12483584058))) (node (node (node (lf 95118293082253) (lf 15435874405) (lf 95118293082253) (lf 95118293082253)) (lf 7315267629) (lf 63228026183699) (lf 3440943)) (node (lf 954862087519248530) (lf 8929061901273685835922) (lf 119311441764505) (lf 3539297)) (node (lf 981886983751221386) (lf 103366643761306) (lf 1876195) (lf 100065759117336)) (node (lf 1368103) (lf 13490512009) (lf 8121131093) (lf 983075)))) (node (node (node (node (lf 4765048839) (lf 15369420854) (lf 4765048839) (lf 4765048839)) (lf 127005875298439) (lf 6241755211) (lf 208914457788476)) (node (lf 95667176464518) (lf 1360113478899384334) (lf 7852466261) (lf 3506491)) (node (lf 118209782145171) (lf 31339772796951) (lf 761947) (lf 3539313)) (node (lf 18144022454295) (lf 1548465) (lf 66528037642313) (lf 117658213859356))) (node (node (node (lf 110511187370119) (lf 14362001475) (lf 110511187370119) (lf 110511187370119)) (lf 12416589993) (lf 8707854109071898132620) (lf 3244303)) (node (lf 7674638256168252850316) (lf 11879702697) (lf 12617996333166656897046) (lf 3244363)) (node (lf 6789122479188201341064) (lf 66524279136309) (lf 778327) (lf 3383707)) (node (lf 2214830097) (lf 1876173) (lf 7584194637) (lf 14630469662))) (node (node (node (lf 11476770955) (lf 14362124374) (lf 11476770955) (lf 11476770955)) (lf 12550774955) (lf 7583965257) (lf 3309861)) (node (lf 12013723795) (lf 133602945179827) (lf 5973401673) (lf 3539287)) (node (lf 85232590957988797898440714) (lf 33539064422427) (lf 1585318751787155488) (lf 119856431841296)) (node (lf 434221) (lf 117661167575174) (lf 1666395641519816754) (lf 14362632278))) (node (node (node (lf 918828892453707914) (lf 16241279077) (lf 918828892453707914) (lf 918828892453707914)) (lf 11611234445) (lf 133605092925651) (lf 3211569)) (node (lf 17044108140551) (lf 4094107701) (lf 1794139) (lf 3359079)) (node (lf 85837127663781805736280076) (lf 4094124085) (lf 1892455) (lf 117657945423896)) (node (lf 30239724199943) (lf 15638143177) (lf 134706416615604) (lf 11677491246))))) (node (node (node (node (node (lf 1335431) (lf 15369355310) (lf 1335431) (lf 1335431)) (lf 88859811084653856798556166) (lf 50033081294923) (lf 66527500640313)) (node (node (lf 43433863553039) (lf 133056342933606) (lf 43433863553039) (lf 43433863553039)) (lf 12684992653) (lf 120410953375891) (lf 3424567)) (node (lf 47830836371475) (lf 12148170901) (lf 121510733439179) (lf 3178857)) (node (lf 103914386186381) (lf 4094009373) (lf 127008828350631) (lf 10201464856))) (node (node (node (lf 10134610055) (lf 12482797626) (lf 10134610055) (lf 10134610055)) (lf 1384489) (lf 7315628109) (lf 3227907)) (node (lf 79724190736521) (lf 96768768688294) (lf 14295916693) (lf 3547567)) (node (lf 1253401) (lf 1396146674501730326) (lf 6241820701) (lf 3375481)) (node (lf 10551960966121102983182) (lf 1450145) (lf 128108407095464) (lf 10469900316))) (node (node (node (lf 900812294652502150) (lf 16241279043) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637749897) (lf 12322848423588720623630) (lf 3490077)) (node (lf 1812127763) (lf 797232803100295312) (lf 119311441649815) (lf 3457359)) (node (lf 7969822190145161560200) (lf 11511025036863824265240) (lf 6376087583) (lf 3539327)) (node (lf 10805780625) (lf 56630151028807) (lf 62129722695761) (lf 16241279006))) (node (node (node (lf 11476885643) (lf 14362280022) (lf 11476885643) (lf 11476885643)) (lf 12550758539) (lf 1728595) (lf 3326247)) (node (lf 7748434236364146507923) (lf 133603213631667) (lf 8120901717) (lf 3318163)) (node (lf 120409073885339) (lf 1414162721943142426) (lf 16309346531) (lf 133050571571216)) (node (lf 1417385) (lf 7047028807) (lf 134156727894194) (lf 1876131)))) (node (node (node (node (lf 89070240874630) (lf 11677925422) (lf 89070240874630) (lf 89070240874630)) (lf 127005338443943) (lf 14698520779) (lf 1693419987324829752)) (node (node (lf 43432789794823) (lf 16241328242) (lf 43432789794823) (lf 43432789794823)) (lf 1433647) (lf 1089988771796639890) (lf 3178809)) (node (lf 47832447049751) (lf 16443187381) (lf 120960977617098) (lf 3285391)) (node (lf 121508719730829) (lf 12685107357) (lf 127008761233574) (lf 10469269532))) (node (node (node (lf 13355901063) (lf 12483076154) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 13758980237) (lf 3350935)) (node (lf 97316510998665) (lf 1450033) (lf 16443482325) (lf 3260741)) (node (lf 101715094462601) (lf 101717107859607) (lf 121510733455517) (lf 3539321)) (node (lf 18144022470681) (lf 680003) (lf 15235375275) (lf 1335326))) (node (node (node (lf 2885804043) (lf 827470) (lf 2885804043) (lf 2885804043)) (lf 32438747488267) (lf 5436465229) (lf 3473695)) (node (lf 5570256915) (lf 63225878454323) (lf 118761685926038) (lf 3277139)) (node (lf 50031738724379) (lf 12416639145) (lf 6241853521) (lf 9663963152)) (node (lf 352291) (lf 56630151012359) (lf 1657386792527921200) (lf 12214255651))) (node (node (node (lf 86321394720907) (lf 14630649946) (lf 86321394720907) (lf 86321394720907)) (lf 4094009387) (lf 63228026216531) (lf 3326251)) (node (lf 99516339658901) (lf 8929061901273753084066) (lf 5973286937) (lf 3473761)) (node (lf 981870491076804746) (lf 102816351084699) (lf 860261) (lf 10200834072)) (node (lf 1876141) (lf 14027399367) (lf 8121131123) (lf 1335408)))) (node (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 100617059360903) (lf 119860459298954) (lf 208914994790492)) (node (lf 96216999387271) (lf 25841409253391) (lf 6241820755) (lf 3326265)) (node (lf 100615582834823) (lf 9002857885867424759956) (lf 1810525) (lf 3457393)) (node (lf 8117414157133615939724) (lf 12684992669) (lf 62129454243881) (lf 102265050841116))) (node (node (node (lf 84122371432583) (lf 133053390143546) (lf 84122371432583) (lf 84122371432583)) (lf 12416524455) (lf 15906611405) (lf 3547567)) (node (lf 6493974569610265067656) (lf 11215841098488869093392) (lf 48934106587159) (lf 3211591)) (node (lf 119307280490633) (lf 101167352037526) (lf 121510666272924) (lf 3391869)) (node (lf 2214846489) (lf 1745097) (lf 129757540335786) (lf 548894))) (node (node (node (lf 5033517067) (lf 16241279054) (lf 5033517067) (lf 5033517067)) (lf 96218878664843) (lf 5436465169) (lf 3195173)) (node (lf 12013707411) (lf 92487031319405306755432466) (lf 1777753) (lf 3424599)) (node (lf 50029859659787) (lf 12416524441) (lf 1585318752055656528) (lf 102264245534736)) (node (lf 1400995) (lf 118210990497927) (lf 1990771) (lf 639011))) (node (node (node (lf 112710479126669) (lf 15436914790) (lf 112710479126669) (lf 112710479126669)) (lf 7315365933) (lf 102157552558725185994768402) (lf 3457327)) (node (lf 1237015) (lf 1482805) (lf 119311441666201) (lf 3162467)) (node (lf 1286173) (lf 102816283967642) (lf 1908965) (lf 102264782405656)) (node (lf 30239724216359) (lf 14564335817) (lf 8121131061) (lf 1335416)))) (node (node (node (node (lf 9597689991) (lf 126456051843126) (lf 9597689991) (lf 9597689991)) (lf 6715398561535624495238) (lf 7315497035) (lf 3129438)) (node (lf 95667109314694) (lf 1360112928808026126) (lf 7852433429) (lf 3522875)) (node (lf 118209782145159) (lf 31339772698647) (lf 6241869853) (lf 3359091)) (node (lf 18144022454287) (lf 1548449) (lf 66528037642281) (lf 119857237147676))) (node (node (node (lf 92919001391241) (lf 14630469699) (lf 92919001391241) (lf 92919001391241)) (lf 11879653513) (lf 44535523139599) (lf 3490065)) (node (lf 7674638256168252850312) (lf 97318524493969) (lf 12617996333166656798742) (lf 3342667)) (node (lf 7969714099905612644488) (lf 66524279136297) (lf 778319) (lf 3408255)) (node (lf 2214797329) (lf 1876181) (lf 7584194605) (lf 827422))) (node (node (node (lf 13624254603) (lf 15369683030) (lf 13624254603) (lf 13624254603)) (lf 11611234443) (lf 7583965201) (lf 3326245)) (node (lf 14161207443) (lf 102816485367955) (lf 8120901719) (lf 3359067)) (node (lf 102814874558611) (lf 32439015923739) (lf 1859683) (lf 9664503824)) (node (lf 10773348927599370633250) (lf 126457260597382) (lf 1666395641519685682) (lf 14630469667))) (node (node (node (lf 1171471) (lf 16242221170) (lf 1171471) (lf 1171471)) (lf 15906218155) (lf 118211795902611) (lf 3277107)) (node (lf 30238650343447) (lf 7852204085) (lf 51133398212635) (lf 3424615)) (node (lf 121506840682651) (lf 33539064438813) (lf 1612345848116297798) (lf 119856968712216)) (node (lf 56628540203047) (lf 14564270217) (lf 134705476960436) (lf 11677581358))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1154448c53f0885 0xeac1d8857e9127 0x7340e98580912b 0x22661fb83c0912f) (w 0x1bf244dc0830535 0x1cf4324489d8e7a 0x19d639586748c93 0x13c43c2489f8dfe)) (q (w 0x1e1a451c5931143 0x692452c88d09e2 0x228444448a782b2 0x22a639587289143) (w 0x1c56394872b0e29 0x1622455c3f709f5 0x13dc1e048ad8ace 0x19c639e8670915f))) (q (q (w 0x1ca6394872b0dd9 0x164c30448b18aba 0x21b40ac88329167 0x22de32486e8916b) (w 0x1cec30f48b98352 0x1cf439348bb8c72 0x22fe39e86e8917b 0x1ba4460c73d0e75)) (q (w 0x1574462c61f1187 0x232644e8726918f 0x1d8a34cc73d0d31 0x1d32465c88508be) (w 0x1c02466c7c508be 0x230439348cf8c66 0x1a12468c61f1183 0x8ec2d348bd917a)))) (q (q (q (w 0x2356214889891a7 0xf0246bc73d0e21 0xba419a48d9887a 0x18dc32948db8226) (w 0x18fe379863e91bb 0xa6246fc2630559 0xb9c19a48e183fe 0x2396338871091c7)) (q (w 0x239e437851f0f4d 0x1d1a474c7450c3d 0x194e329861f0c6e 0x23ae33b87190c9d) (w 0x23b63d882630f69 0x1572477c0f70669 0x134a478c45f037e 0x14f442d48f38232))) (q (q (w 0x5640d348f58a76 0x23e610d858c91ef 0x23ee0ec82eb001d 0x11f426784ab0bc9) (w 0x23fe18785fe91fb 0x24062fb837d0c31 0x240e159859f0b9d 0x24161f783f709a5)) (q (w 0x16d237ec8d70df9 0x241e15488d780ca 0x6a2484c8eb034d 0xbb2485c1b701fe) (w 0x8642c5490d8606 0x24461aa81f2921f 0x1cd2489c7dd001d 0x1bcc37846398c72))))) (q (q (q (q (w 0x245e38c86c6922b 0x1b2248cc35f0651 0x246e33c86c98de6 0x156a318c6310d0d) (w 0x594007491d916e 0x1cf436f491f82c2 0x1a6a490c6e90dbf 0x248e325869b8e72)) (q (w 0x24963ea891f1059 0x58c3f0c7e1001d 0x2496492816702be 0x1aca3eac7d5001d) (w 0x249e32f83b30c5e 0x2442494c7410c3d 0x13d4457491186ae 0x24ae24284ca915f))) (q (q (w 0x5c2496c6330ced 0x212a0b8c1730012 0x5ce29f87b90a96 0xf043f3c7e7001d) (w 0x24c61648362925f 0x1b5a499c6350d15 0x24de32689358e56 0x1cf43694939897e)) (q (w 0x193249ec7271277 0x24cc194493f8c62 0x1f4400749338ca2 0x250638c87428fa3) (w 0xa7433bc61f0cee 0x19ee31b867a9287 0xce24a2c2570551 0x137c41249478432)))) (q (q (q (w 0x24ec3744949902e 0x253639c87369297 0x19fa31ac6350ca1 0x18a632d82d70c52) (w 0x194642f87dd03e5 0x197a33fc6a90765 0x179a317c1df0c5e 0xdc232fc5750af6)) (q (w 0x1ba23eec37300ce 0x133a338c29d0ce2 0x76419c494f890e 0x98c2da495183aa) (w 0x2556070800e92a7 0x156a4abc5670b65 0x1cf436049598a7a 0x11244aec6e912b7))) (q (q (w 0x1b8639c86e092bf 0x159c2f546d58daa 0x19d633a868692c3 0xc44258818d01e9) (w 0x1a1e49c81a88623 0x1ec249cc72b0d89 0x16324b1c7ff0a9a 0x164c2c149658432)) (q (w 0x25a63e6800e92cf 0x3a4a8c951001d 0xc1c07a47d98fb2 0x25b6298819292d7) (w 0x25be2ba857b0bc9 0x133a4b8c2610551 0x88223fc4f508fe 0x1bcc3a2422183aa)))))) (q (q (q (q (q (w 0x25d632981a892e7 0x25de1c582d906e1 0x25e608982e50669 0x16d24bdc6330e2d) (w 0x137c407497d80d2 0xa242da497f9002 0x10cc2e2498184f6 0x7b41ac49838af2)) (q (w 0x23942e7498583ce 0x1c8e395872291cb 0x261e02e8063016d 0x21b24c4c47b0999) (w 0x1c7a4c5c81903fe 0x1c9c30746398c72 0xc0c18583728e3f 0x19d633a829e931b))) (q (q (w 0x19544c7c7310c41 0x18324c8c1df0002 0x17bc3e4499389e2 0x1c8639c8720932b) (w 0x1124cbc4ad01e9 0x1884000499987fe 0x17bc2ef46218c46 0xc9c45e860e8c47)) (q (w 0x26761e184cc9337 0x1a7a4cfc3410ed9 0x14fc3dc46378c6e 0xd044c9469f8a82) (w 0x26860ff85849327 0x15a60ed85750ad1 0x185a4d1c6990e69 0x18cc34449a58a5a)))) (q (q (q (w 0x1a2603485b88c67 0x1942dc49a780ce 0x164c30749a980c6 0x26b622f85d29357) (w 0x133645781150999 0x77c36687310ca9 0x26c60b48510935f 0xa0613d82810551)) (q (w 0x2da319c6330e01 0x7fc19149b3858a 0x1b3639886cc936b 0x1cc435d49b78d52) (w 0x26e615785d08d77 0x14524ddc93b0e21 0x1cac37f49bd890a 0x2396472829c937f))) (q (q (w 0x2706016803109a9 0xf024e1c4a90781 0x16d24e2c4ab07fe 0x128c1e049c78b76) (w 0x18ce31983269393 0x8824e5c92d0535 0x273619c8335046e 0x1aa23b8c771001d)) (q (w 0x263e1d98001131e 0x273e16582d11321 0x6424e8c3130bfd 0x3a4e9c071072e) (w 0xb9c1bb41e183c2 0x275e1c6837493ab 0x14da493c92703bd 0x157229ac5350776))))) (q (q (q (q (w 0x1bcc38d453788be 0x276e24284ce93b3 0x1792479c8af11e5 0x120428889dd895e) (w 0x18a631481de93bf 0x15624f0c2c10551 0x10ac28849e3916e 0xb9c2f549e58a2a)) (q (w 0x27a62c3856893cf 0x18324f5c2db0669 0x17bc460c61f1182 0x27be462855893db) (w 0x14044f8c6e10e7d 0x27ce29d851d0c3e 0x27d62038409131d 0x24fe192893f0351))) (q (q (w 0x27de01283f5008d 0x11a44c749f98486 0x165c102446988e2 0xdc24fdc5850afe) (w 0x15724fec3090626 0x115c0d389ff916e 0x52c0d24a01810a 0x13c4458860e9407)) (q (w 0x7c02348b18b26 0x1412502c0c1017a 0x24842ac4a078a3a 0x276437849218a06) (w 0x282617385e693b3 0x282e2ca845d0b99 0x28362ae895d0885 0x283e18783030bd1)))) (q (q (q (w 0x692508c51f0f25 0x11542e649ff93fe 0x28560db87b09427 0x157250bc26713a9) (w 0x15942bf4a1988a6 0x1cfc30f4a1b8df2 0x287639b87390e7f 0x1b6a50fc1b70ee5)) (q (w 0x25ce25f861f12e6 0x1342510c653114d 0x14b44f74a2387be 0x1ec451087fa944b) (w 0x8441a98336944f 0x28ae28e89ee9453 0x1474516ca1d0c2d 0x1acc1d94a2f8bda))) (q (q (w 0x110c352844f0d67 0x166410289f50cce 0x15fc2c284710b36 0x1b5c37f86c70976) (w 0x1d0c2af872b0e32 0x28bc30f85e50e82 0x124c40287cb0ffa 0xdc09e4a318796)) (q (w 0x1624018858a9467 0x17140f385a7146b 0x289a51bc3bb0ace 0x289e3d88547036e) (w 0x15fc30f89410e01 0x1a12380c80b0b26 0x6dc1928559117e 0xb9c513468581fe))))))) (q (q (q (q (q (q (w 0x17a43b980dd0242 0x132c07b84ab09ea 0x1bf42bf48bf89aa 0x1bf62c984550b9a) (w 0x25ca36dc6f30db5 0x1fe43d88941821e 0x6aa4b9c3cb0a8a 0x28c4329810d011e)) (q (w 0x16ec2a287b102b2 0x25cc18c82e70ff6 0x16ec2a28a2f0bd2 0x289e13388fa92e7) (w 0x203c400897f12e5 0x28e631b87469463 0x28c251dc61f06ce 0x200c3ff83df117e))) (q (q (w 0xf7c26548bf9012 0xd8c4d1861c9463 0x3c0b587fb0706 0x1e4c0a482c901c2) (w 0x12bc2f487cd123e 0x22fc28a850f0a2e 0x25cc3ff48bf8b76 0x200c48fc809101e)) (q (w 0x14424b9c80112fe 0x28c44b9841512aa 0x17942f584ab095e 0x22fe45f85a90f9a) (w 0x164c45987150b99 0x1ec238ac8091016 0x1a9c34649738366 0x187c19287470d1b)))) (q (q (q (w 0x28f608183410d4f 0x1dcc28e8a1513dd 0x285608f84cf09ea 0x28fe265802f099d) (w 0x1fe41a086850f61 0x203c27a8773142a 0x12ac2f482c90a3a 0x28fc26b853b147e)) (q (w 0x1a1448f88008d0b 0x25fa48fc803117e 0x200c48f88bf0d0a 0x1ffc1e586fc8d0b) (w 0xd8a48fc5bb1016 0x247c4074a158706 0x1794400855f1012 0x143c25484af147e))) (q (q (w 0x1c52342c685117e 0x203c4bf880b08aa 0x12ac51f85bb0bda 0x1a142d485e50ffe) (w 0x27642ab45a9917e 0x9fc2e246858b9a 0x1b0c449880a8e2b 0x147430b87370e72)) (q (w 0x1c542dc84050b76 0xeec26583c30ffe 0x179425585ed100e 0x162238ac5a90ace) (w 0x159c0f385a707ba 0x247e3468328917f 0x200c38a88bf0b89 0x16a44038a370776))))) (q (q (q (q (w 0x143c03489548e2b 0x17ac257871513be 0x16a42b38a370bca 0x28c22d4c8070f9a) (w 0x155c26b8715947e 0x1d4a45fc7ff08aa 0x28c0d682af017a 0x156c2e880a380fe)) (q (w 0x1ffc1e584550892 0x1b0c38988bf1002 0x185c39b87390dd6 0x1b0e40485e50bda) (w 0x1a141e184d70995 0x115440785930dfa 0x1c4e404880b0ffe 0x1ffc1e586fd101d))) (q (q (w 0x202440587131002 0x1b0c2af851d0a76 0x202c21d84330b76 0x16a41e0851d0a76) (w 0x1d0c30f46c3900e 0x1c5c45fc7190e27 0x22ca518c5cd12ab 0xb41104a3791a2)) (q (w 0x200a520c333066a 0x10dc21686c30a1e 0x1b0e40385a90782 0x17942f583090bfd) (w 0x1b0c522c5671487 0x28c22d4c8070b52 0x16ec29d87ff08aa 0x2024405880f0b26)))) (q (q (q (w 0x17344dd84ba8d87 0x164c3ff84550796 0x11224ddc80f12fe 0x1b142ae85d10146) (w 0x1cf439586e90e22 0x14f425d86d30dae 0x43c0d240a388aa 0x14f44dd880a8d8b)) (q (w 0x1b0c40184851002 0x20242d484670b76 0x1bdc39886a88d87 0x164c2bf46a98766) (w 0x28c61a783329377 0x155a356c6ad0765 0x1ffc523c455118a 0x502524c51d0a76))) (q (q (w 0x1bac264855b035a 0x1cdc2d387390b12 0x17fc18a861703d2 0x87a39bc5ed11fe) (w 0x16242c582dd07b6 0xbb2525c5a703e6 0xf6c1098a27944e 0x7a42b385890b16)) (q (w 0xf6c19b8a26949b 0x293411d858f0992 0x179c52581e91222 0x1dcc3ff84550e6e) (w 0x135c4bf84f10912 0x170c2dc851d1492 0x201c3e683c1085a 0x1b0c2b385a90b76)))))) (q (q (q (q (q (w 0x1cde29d880f1016 0x16242c5803107b9 0x12ea513c5911223 0x1c5c1e187190db2) (w 0x169c11d85cd0b1e 0x1ffc22a89110b22 0x1cdc23e880112fe 0x16a423385bb100e)) (q (w 0x14ec40586c30ace 0x1624469858e8db3 0x10ec05187fe8e2f 0x20044bf83c10866) (w 0x1b6440184850902 0x202c2d484670b76 0x1b0c2b387170786 0x104c2db40a3900e))) (q (q (w 0x1b0e50f87b08b53 0x1b663e6800f022a 0x1cde12584050b69 0x1c5426b8a491015) (w 0x1d144b1861e91a7 0x135c2ab86f10de6 0x1ffc4b1871508aa 0x200c207850f0a2e)) (q (w 0x202c40383c111a6 0x27d408484c08e8b 0x15942c2820308d2 0xecc35886e70df2) (w 0x224c26e84d90812 0x1b5c37f86c70aae 0x1cf439587190dd2 0x14f439d87410e86)))) (q (q (q (w 0x1ffc30f84550796 0x106440287cb0ffa 0x202440588070782 0x1474400853d0ff2) (w 0x1ba44b9895891a7 0x115430f873b0e7a 0x145c29887930ffe 0x234c401840f0a1e)) (q (w 0x202c40383c10a7a 0x234e3a285d71002 0x15944fd80170b09 0x1ac437386f90cca) (w 0x112426e84d90766 0x1ba437f86c70aae 0x1d0c39e872b0e32 0x1f2c3fe873b0e82))) (q (q (w 0x11541e5853d100a 0x16543738a1a8e77 0x5400084690c56 0x12ec25f840908e2) (w 0x1b0436988930892 0x1ba4379873d0e06 0xf2c29e85570de2 0x1cec30f447188aa)) (q (w 0x202c20c85d70ffe 0x200429e83191012 0x14f430f45958a3a 0x145c3ff873b1002) (w 0x1654401840f0a1e 0x201c1e084190bae 0x202440587451002 0x14122cac8d30632))))) (q (q (q (q (w 0x252c2ab46d382b2 0x1ac41d9473b897e 0x15fc37383c70d63 0x17940ef855f0cba) (w 0x17b42fa85f7045a 0x1c6c459860f0ba6 0x1bc4379872d0e06 0x164c34285570b7e)) (q (w 0x103c28746f188aa 0x1d162a3861e8e5b 0x155a469c7290c11 0x4543b9494b8c22) (w 0x256626b84f1099e 0x214223895d0ab5 0x27ee462855a92e7 0x26de23c89b70765))) (q (q (w 0x1b924afc95f0ab9 0x5ac28a46e58de6 0x287e51c861e9437 0x1fee1b78a3b0ff5) (w 0x16d428a824b0292 0x22fc3634a398592 0x29260878324917f 0x11c628e85bd08e1)) (q (w 0x1a12380c7011011 0x11c437e4a4b8b7a 0x20143e587fd12fe 0x202c40083cb101e) (w 0x157c3ff88090bae 0x1ac20b46fd8bca 0x202a526c5b30b62 0x1f2c3fe87ff08e2)))) (q (q (q (w 0x1bf44bf8a2f100a 0x11c640088090bae 0x202a37eca1f06c5 0x292a50fc8091376) (w 0x1ffc2c986f108aa 0x20143e587fd1016 0x135c28e8809101e 0x1c52238c4710e2a)) (q (w 0x113c4db46f18956 0x15fc22180cb0b32 0x1bfc36384bf0976 0x1d0c39587190dae) (w 0x1b1e30f83cb0e82 0x20143fe8a39080a 0x1ffc40184930bae 0x17942f4855f12fe))) (q (q (w 0x202440785950146 0x1b1a36bc80108e2 0x124c2eb88050ffa 0x2024202880f0b2a) (w 0x92c3fd449388e2 0x157c2f585b30592 0x5243ff897f0926 0x1b5c257850f0a22)) (q (w 0x11c440185950146 0x24e437f44939002 0x1b1e4058a1f1126 0x3dc3d881b713fd) (w 0x52436383c309aa 0x143c2888773080a 0x115426b84a9115e 0xeec40387ff0e2a)))))))) (q (q (q (q (q (q (q (w 0x11c44018493101e 0x202c2f2855f0b2a 0x258c2ca84930de2 0x1d14461855a88e3) (w 0x27c428144938a3a 0xe3c1b945958c3e 0x1b5e1e588928d8f 0x1bfe1b4827b04d1)) (q (w 0x24444bf85910c11 0x3740074719901e 0x1c9c38c84cf147e 0x1ffc44986c10e7a) (w 0xf0c40584050f9a 0x12ac03588070e2e 0x255c2f585e50bda 0x11c405185670b62))) (q (q (w 0x155c0cc8a108e83 0x3c4ac80e101ae 0x1ba4393871907b6 0xf0c44986c10e7a) (w 0x201c3e6880f0e2e 0x17b43ff880b08aa 0x1f342f586ff0bca 0x10ac217880312c6)) (q (w 0x201c3a083c1081e 0x159c2d8806b080a 0x11c6051847112ae 0x25aa360c085034d) (w 0x76417946ff81ae 0x87e0ea821e85e7 0x17ea112c1d50449 0x76417845fb8af6)))) (q (q (q (w 0x9a60eb826885e3 0xbd2111c1d50445 0x15ec2fe42f583b2 0xbbe0ec82ee8bfb) (w 0x23fa176c1d905d9 0x15ec2ff47198af6 0x16962bb85a48bff 0x17122d3c5770b4d)) (q (w 0x76448645c58af2 0x1d062bd89c48e7b 0x9423a1c4af13a1 0x15bc2d04251839e) (w 0xf4e1d583d28b43 0x102a206c3ad0819 0x73c129440b875a 0xb5e0e882d684a7))) (q (q (w 0x1702102c1cd0409 0xebc23c45c18ae2 0x11de1d7847688f3 0x81a104c1cd0411) (w 0xeac1e84207839a 0x158e0e9856287a3 0x15922b0c1d30ac1 0x1504485456583a6)) (q (w 0x11fe08a847e8e8b 0x28a23e6c547114d 0x14ec50347fb822e 0x230e1d689f4914f) (w 0x280247fc53f1419 0x14ec515490b8a9a 0x11a61d78468921b 0x27fa39dc53d0e75))))) (q (q (q (q (w 0x14ec49049398a82 0x124e2a084929243 0x2315c62b0001 0x1894000462d8c5a) (w 0x631380008c4b 0x77a313c65503bd 0x19640ef46558cae 0x196632d81de8caf)) (q (w 0x8ca0efc65d03bd 0x1a0c18042338cd2 0x196e35583b28603 0x187a1d9c6af0765) (w 0x1ce4322461f8e8e 0x8ce39582328c8b 0x191a180c72b0601 0x1cc437b46478de6))) (q (q (w 0x19a639886b48cbb 0x19aa330c7310cc1 0x1ccc312466b8e62 0x195639986548c4b) (w 0x232dc7330cb5 0x1c9432b40018e4a 0x1a0e39286ac8caf 0xeca32cc70f0cb1)) (q (w 0x1b9c31543b38e1e 0x1aae37386b08c57 0x19ba333c6a50ccd 0x1a9434b466f8d4a) (w 0x18b6352862c8d2f 0x3a0eac1d5001d 0x76c00741e583ca 0x72e0e5800e83b7)))) (q (q (q (w 0x3a0ebc1d7001d 0x78c00741d983b2 0x1a963f2800e83c7 0x3a356c7af001d) (w 0x1fcc00746af8fd6 0x1ad63f7800e8d63 0x3a373c791001d 0x1d4400746f38fee)) (q (w 0x1e00381f2801f 0x7ca005c00b03e5 0xec42b1400d801a 0x15861d8856083e7) (w 0x7ca2b1c3b10ac9 0x15b42b041f38ada 0x158e2b685628ac3 0x1b122b2c57b0e85))) (q (q (w 0x19c4be46c58a96 0x1c3e0dc890a8def 0x1732392c54b1281 0x874176472b8c22) (w 0x7641ed848c8e63 0x53c50a473381ca 0x2c00381d88e73 0x1d1e1f489268e87)) (q (w 0x1d462cc859b124d 0x1e4600280df1399 0x12f2340c62b0d01 0x1b123d7c60d127a) (w 0x128c4ee47e5829a 0x179c25285ea8fd7 0xf341e2898e894b 0x1fce072848c8fdf)))))) (q (q (q (q (q (w 0x17a23fbc62d0da1 0x119c288490b88ce 0x250625e893d8292 0x6924abc3db09a9) (w 0x186a4acc8e90c6a 0x11d4461496b929a 0x26de39a861a92fb 0x186a3d7c1030f5d)) (q (w 0x9fc2e245d98bb2 0x134a4e8c5b9138b 0xa40ea49dd81ee 0x23be16488ee93e3) (w 0x1c323d7c3410f5d 0x1c3613b85c10d56 0x133c51f80db12d1 0x16fc2de892693eb))) (q (q (w 0x280615785d293ff 0x140a503c467099d 0x1e42506c14d0a46 0xb241b9479181ca) (w 0xac26a4a118292 0x287e35b83d2942b 0x162a514c01907a5 0x10142804a2b83ea)) (q (w 0x11c42b384670b62 0x20342f78a2c945f 0x182a051c5bb0146 0x28e62cf85d3045a) (w 0x177430585930ac1 0x28e40ef82fb05fa 0x16fc2de86ab0df2 0x13b427386170c36)))) (q (q (q (w 0x1c8c454894d12f6 0x24a439f8713148e 0xc92525c4550bde 0x77c06380cd067a) (w 0xf3c11482051186 0x174c38085810b7e 0x1be42c985630b9a 0x196c35588090cc6)) (q (w 0x139c2038a2f0a06 0x26fc370897b09da 0x1c4c52389f30d1a 0x115430f89290e7e) (w 0x203423884670146 0x1f2c28e880b1496 0x292a051c8050ffa 0x1ff43e5880f0a3a))) (q (q (w 0x37c24849f3900a 0x1702517c4d30996 0x27cc40545c18e16 0x27ce2af85dc8e17) (w 0x20242b383d50b11 0x25ec2e685910b26 0x182a527c4550e26 0x8140ef85f7067a)) (q (w 0xf3c2c085d30452 0x201440487010b26 0x24a445489bf0f96 0x198c405871312f6) (w 0x196c355855f0ace 0x16ec2df85bd149a 0x201405183b5149e 0x202c22a84fd0ffa))))) (q (q (q (q (w 0x20344bf84e709da 0x110a051c80f0e16 0x291a380c4471452 0x16c2051c80b0146) (w 0x1474051470b8ace 0x28a61ea858c8147 0x293e210841d0885 0x110c02880150c59)) (q (w 0x32c23c4a518892 0xeca065c4bb097e 0x119c367847107c2 0x1ff440284bb0196) (w 0x9cc30c40cb901a 0x77c2df84718ba2 0x1be42b085dd05f2 0x28e4304859d0d56))) (q (q (w 0x22a439185ef13da 0x25ec39f894d1252 0x184430446cf8e26 0x22b252ac5cd14a7) (w 0x1b3c40680cb0786 0x24d43e587fd100a 0x164c40588091252 0x14a42928a550b22)) (q (w 0x1c4c4bd89291152 0x20044bf880b08aa 0x1582065c0a3101e 0x22bc4fa48098df2) (w 0x143c2888415081e 0x5944b44a55900e 0x295e2878513090e 0x135252cc3950015)))) (q (q (q (w 0x1442064a5b8232 0x2e252ec4490886 0x7044578a5f885e 0x135407c80250ee6) (w 0x1fc04580f70c5a 0x154c35981a7034a 0x2014403844d08a6 0x149429487cb0ffa)) (q (w 0x2986008852d0f26 0x6dc1e18a5b0ee5 0x1d4c530855d0886 0x1ec44b489f50e1e) (w 0x10140a4806902c2 0x145c242850f0a22 0x202a3a9c52d0f26 0x22cc36749f588aa))) (q (q (w 0x20342f789f51016 0x201429485250ea6 0x200c40787cb0ffa 0x187c46e80cb0146) (w 0x245436489291152 0x46436146cf91d2 0x47c4ab46c38db2 0x23cc24389688db3)) (q (w 0x1054207880714aa 0x1d4c08c8a568ea7 0x153c52e83c309a6 0x1ff440286830d7a) (w 0x13c43b984ed09ce 0x14a4401851709ae 0x23a4364852d0f26 0x201e1e184d28ea7))))))) (q (q (q (q (q (q (w 0x1b3c05187530195 0x291c40540cb901e 0x201452546cf8196 0x32c40787cb0ffa) (w 0x26f23a9c80d1016 0x10143c987cb82ca 0xf0c3d888930366 0x121426784cb0d86)) (q (w 0x1b2448a855b0ea6 0x32c405845511d2 0x28c401897f09ae 0x1bfc0a140a38d9e) (w 0x163c1f9858a8197 0x1b3e1db85fe8d87 0x29323a9c3130bfd 0x1ff62b3870b0856))) (q (q (w 0xbc2402c3db09a5 0xddc1ba880b860a 0x255e48e81a4901f 0x25a634682c90649) (w 0xdd24bfc4151379 0x123a4fac26702c6 0x24c2525c51301c6 0x295628885e90292)) (q (w 0x295e20b80090919 0x171252dc33b1181 0x29862dc85b104ba 0x298e1c6825d06e9) (w 0x1144532c5bd0b99 0xedc1ea8a2e88a3 0x299e07b8a06945f 0xcca534c4050a25)))) (q (q (q (w 0x14b42ad4a6b85ce 0x29be125836094db 0x29c6298852f0781 0x16c42dc84371389) (w 0x297435d867e938b 0x1624018821e94e7 0xc0c1794a758b16 0xf0253bc339066e)) (q (w 0x47c4024a79881e 0x149426c855694f7 0x16241f8891094fb 0x12a4218889894ff) (w 0x292e525850e9133 0x121c540c1610a21 0xdd407082f09507 0x1c8c2ed4a8586e2))) (q (q (w 0xfc0a245db9252 0x2a262af85b2950f 0xdc2236c46d12f9 0x17aa4bec2e704ba) (w 0x3fc0d24a8b8916 0x2a3e21883c0951b 0x2da354c6a90ac5 0x1fcc2f34a9180ea)) (q (w 0xb9c52047f38bca 0x2a560d185029527 0x2a5e2b1865d0c4d 0x64254cc27f04d1) (w 0x29c42894a9b80ea 0x2a7e2f7861a953b 0x1ada550c7290ab1 0x7ec2c04aa38cb6))))) (q (q (q (q (w 0x43c0d44aa58b36 0x122408e84ce954f 0xed41dd84f89553 0x2ab618282ec9557) (w 0x2722557c2eb06ed 0x137c2ae49c98856 0x2a062458a809563 0x1c5a559c4a10921)) (q (w 0x157255ac58907fa 0x27642e948d391a6 0x2ade22f853713b3 0x174a55cc46f0979) (w 0xe540c84abb8b26 0x28e05187fe957b 0xd923ffc0ff127d 0x1a341934abf8c6e))) (q (q (w 0x17dc2fa89fe9583 0x2b16217807a9587 0x1712563c5670e2d 0x752564c5ff03da) (w 0x208a565c02d01be 0xf0c4af4acd8bd2 0x14fc26784d509ae 0x2b461318376959f)) (q (w 0x16e2569c06703ad 0xb041554ad58ace 0x2b661c1861c95af 0x2b6e2ce859f13fd) (w 0x2b362f685ef1599 0x25456ec2650551 0x5440aa862c95bf 0x54c0ab862a95c3)))) (q (q (q (w 0xdd4182837695c7 0x3400587d095cb 0x59c1ba4ae7903a 0x2b9e0038ae695d3) (w 0x2bae25584a10bc9 0x1b2576c0970555 0x159c5754aef84ca 0x2bce2f7860895e3)) (q (w 0x1a1a57ac5d713d1 0xb841b846878202 0x16cc216841695ef 0x25742234af98b72) (w 0x2b9e40e8ae695f7 0xdca57ec1b70f65 0xe545734aff85d6 0x23242c14b01872e))) (q (q (w 0x3540cd48c98c1e 0x100450240d5832e 0x2052502c0c1048e 0x159c4e84b0388aa) (w 0xff41e049d18e16 0x29fe2b38af114fe 0x2a2e3e888fb1515 0xa9a582c6010c2d)) (q (w 0x3841b84b07841e 0xd5c5734b0986ea 0x151c0d34b0b86aa 0x6f43c64b0d829a) (w 0x2c3e1c1878c837b 0x134a588c2d30bb9 0x266a589c4cb1596 0x16242c7859103ea)))))) (q (q (q (q (q (w 0x2c5e33d829a962b 0x2c661e084a90a21 0x762559cab309a5 0x128c5474b1b81ba) (w 0xbb2547c5150a26 0x2c762f585e50612 0x133c58fc3f107bd 0x12142f54b2189aa)) (q (w 0x179418485ea9647 0xbb42f54b25890a 0x203a593c485164a 0x279458c4b2984c2) (w 0x2cae10c83369633 0x2cb60eb81d50559 0x16242c7823b043d 0x2cc61d180b6965f))) (q (q (w 0xa72599c4370b89 0x2a642d84b3583fe 0xf541e04a998b72 0x8dc1798334966f) (w 0x2ce653b822103d2 0x189a59dc2b50ead 0x2a8c1e84b3d8cd6 0x1c842ef4aa38756)) (q (w 0x2d0633d8298967f 0x26425a1c2d30645 0x134a1d8c3b10ada 0x15825a2c3fd07e6) (w 0x184c1b04b4783fe 0x133c0158b1e9693 0xa242e24b1f89aa 0x201e26b88069697)))) (q (q (q (w 0x2d36014802b0b1d 0x2c625a7c5ef0c15 0x2d4626a84cf07aa 0x16925a9c3d509a5) (w 0xbc2c74b55968a 0x123e251848e96af 0xd825acc0df0bd1 0x8225adc2cb06fa)) (q (w 0x16e25aec6250cc6 0x1d325afc5b3085a 0x1d625b0c0870122 0x2d865b087b90106) (w 0x21324b1c9630145 0xf2c2244b63921a 0x2d9e22c85d296cb 0x15725b4c09112e9))) (q (q (w 0x12f257dc45515f6 0x1dc0604b6b821e 0x2dbe04887ba96db 0x20a43dc814b0f35) (w 0x1f140a587a696e3 0x14b42ac4b73906a 0x24fe087893e96eb 0x2d825bbc455088d)) (q (w 0x2d2c1ba4b798176 0xab25a5cb5f0b66 0xb043b34b7b84ca 0x2c00386b096fb) (w 0xae40034b7f90fe 0xae43a14b81857a 0x1c3ea4b83857a 0xa9a5c2c8310016))))) (q (q (q (q (w 0x2c00381d703aa 0x2e263e0800a970f 0x1ab25c5c7c1000d 0x2625c4cb8b1712) (w 0x1844f84b8b80c2 0x2e124f8c2a9054e 0x2c244f84b85801a 0x2e1e0068b86971b)) (q (w 0x9545c6cb8d06e9 0x12425c7c7c1170e 0x2e225c8c5090946 0x16ca5c4c7c1001a) (w 0x129438c4b93850a 0x2a843064b958bce 0x2e5e07285149543 0x163a5ccc6c307b9))) (q (q (w 0x159c2c54b9b8ace 0x2e7e1858370973b 0x8f611e8237054d 0x4fa5d0c4a30919) (w 0xa041ba4ba3807a 0xc0c5cf428184aa 0x115c22f8854973f 0x1eac278876a974b)) (q (w 0x21cc278877e974f 0x6fc22f88b09753 0x18bc37d81f29757 0x2eb62448b2083e7) (w 0x1e7a5d7c2170671 0x215a5d8c51d0a5a 0x17bc3b34bb38bde 0x2ede1e58814976b)))) (q (q (q (w 0x2dc05f843500f9 0x2eee03289bc9773 0x101e204840708d1 0x242a234c26315f1) (w 0x28fc090490b8bda 0x25c1524af9899e 0x11825dec2bf041a 0xaaa5dfc43307f2)) (q (w 0x2e3a5e0c027005a 0xa2414281e703da 0xbf421087469787 0x185c2e68273045a) (w 0x144a3a3c5cf0c32 0x16c25e2c41502ca 0x11925e3c5b300d6 0xdca231c463076a))) (q (q (w 0xc4c4fe846580ce 0x11542ad49fd8612 0x2f2e2c985ce9793 0x71c5e6c041027d) (w 0x2f460b38510979f 0x1ef25e9c3fd0b4d 0xfc44564bd58a3a 0x1f045214bd787fa)) (q (w 0x6625ecc56715e2 0x182a5edc78d06f2 0x2f643938143133e 0x17b43dc85451176) (w 0x2f663e485670bca 0xf745ec8b510f79 0x1b0c2c88245048e 0x2e24134820f0b16))))))))) (q (q (q (q (q (q (q (q (w 0x2f6603585670f82 0x2d4420b83bb1485 0x96453a83f307ba 0x3743d98bd903ce) (w 0xb8c17480e101ae 0x159c3e0800501ca 0x91419b43f380d6 0xeec3998a4297b3)) (q (w 0x1ac3e08733882e 0x6645874bdd8ace 0x28ec34d814906c2 0x2e2413e827b0e7e) (w 0x17e425982ed17b2 0xf043f584810bca 0x24440b98bdd081e 0xf6c1ec8031005e))) (q (q (w 0x1f043da83f30d5a 0xb24035824b0ace 0x103c4ef83c087e7 0x1ccc2b387c1161f) (w 0xfcc47d836f07b2 0xfce03585670f82 0x1cce1ee80050919 0x2f761ed84890d59)) (q (w 0x2f7e1e0840f0e65 0xf64526848b0d59 0x12945ee8bdf076a 0x16b403583f30bd6) (w 0x1ab21f9c5670f82 0x295c5efc48b082a 0x246e48d829c94af 0xf541ec8a571485)))) (q (q (q (w 0xfcc5af87c1076e 0x2d441ee4a578ace 0x2f8600280e101ba 0x171448881e70b4d) (w 0x12045f086ad07b6 0xf0425285b3082a 0x1f041f98b5f14ae 0x148c5ed4be18ace)) (q (w 0x22ec39a86170c32 0x11f42f285ed0966 0xc02f806907ba 0x2f843de84170a8a) (w 0x16ec52b83c10fd6 0x1f041f985b316be 0x27421f9c7b90ace 0x2e5419a4a578776))) (q (q (w 0x7a42d38a7505ba 0x84c5ec858a97b7 0x17fc5c485e705da 0x295c52184c917b6) (w 0x24132826707ba 0x1c2c13f87c10006 0x2f662b383f30b72 0x1f045ee8a571485)) (q (w 0x290a5edc3f30ace 0x2f6c52b85670e66 0x1cce1f987c117b2 0x1a0a52bc3bb0b89) (w 0x12ec35e84db09c6 0x1c444ad893b14ba 0x2ec3a684590b9a 0x169c521824108ce))))) (q (q (q (q (w 0x106421d84330f8a 0x2d340128a570782 0x5cc48883dd0b22 0x1efc3db87c10f76) (w 0x16ec3e487b90786 0xfcc2dc870b04fe 0x136e39984fd0ace 0x136c4de806717b5)) (q (w 0x159c1f985b90e66 0x2d8415780ba89b7 0x1ec433b829f0532 0x92c4d4826500ba) (w 0xfd41f783f30b72 0x1b0c0fa83d502e6 0x290a1f9c56709b6 0xcd43d947338916))) (q (q (w 0x50c3b684e50f5e 0x119c0728acb01b2 0x1fcc2f68a430e32 0x5cc1f986ad0e66) (w 0xf641fa86c30f76 0x136c1db83f107aa 0x5ce2b387c10f92 0xfce2d383b513a1)) (q (w 0x159c2c7823b00d6 0x9a226dc173115a 0x39417086ad0436 0xfca399c5e50bce) (w 0x159c2c7823b0b5a 0x18a21f9c173115a 0xc8c15882b301f6 0x19ec3468299064e)))) (q (q (q (w 0xd041ad860b0e5e 0x86c3d987b104d2 0x7d43df87ad043a 0x1db207dc7c90496) (w 0x1f1455a80fb0286 0x16442eb8b2f0046 0xc542f682f7115a 0x17e45218acb066a)) (q (w 0x1ccc184830f0f82 0x5cc2c784db03da 0x147428040fb8ace 0x18a626f86088b5b) (w 0x23d42d686e31152 0x2f7c24487bd0f76 0x119c07d821b0d5a 0x1f242f685f91486))) (q (q (w 0x163c3e081ed0e66 0x5cc45685910ace 0xfcc385840509b6 0xfce39886ac81f7) (w 0x12942ff45ad81ca 0x136c2d686e38bce 0x8ec07d8b8904ba 0x5cc45685670b1e)) (q (w 0x141748b2e8b5b 0x17aa1f9c58f07e6 0x96412e83f30b5a 0x8ec26d80fb1712) (w 0x5cc45685670b1e 0x8645e182ec81f7 0xad447244db83da 0x26a405d874d16c2)))))) (q (q (q (q (q (w 0x7d4456859107e6 0x16cc2dd81730b1e 0xfce3d8856701f6 0x94c19e833f1679) (w 0xa6414e8323009e 0x173c38e867b0d1a 0x2d3405d874d056a 0xd6c17387b3165e)) (q (w 0xb2426d87b107e6 0xfe420085ff0bce 0x1eb43e485a7076e 0x8ec0fa85910f7e) (w 0x16ec0b988ad0b1e 0xa1413581ed0f8a 0x16cc5af85c50516 0x2b1a1f9c56701f6))) (q (q (w 0x1f040728a43076e 0x5ce1f9856702e6 0x5cc2f384a51591 0x159c07d85b316be) (w 0x5ce034817481f7 0xcdc19980971635 0xfe42d343f38556 0x137c270878a89b7)) (q (w 0x1cbe278877c8b5b 0x219a398c0e505e5 0x17322d6c5ad0e5e 0x13c43e447338e22) (w 0x1fce03182a68f5f 0xcdc19980dd05e5 0x23963d7876c915b 0x1d343c6845f14d9)))) (q (q (q (w 0x23d60d681c70386 0x295e1cb83951711 0xaaa483c265120d 0x1cdc22347f38fe6) (w 0x1ee45b084570536 0x1cde34f87b10e9a 0x1f0c3d8c0fb0f8d 0x90411d82aa94bb)) (q (w 0x6be0d78a8c94db 0x2a3628b85111761 0x103449680570535 0x19fc28e86bb0e26) (w 0x23141d68a7d0aae 0x174c2e8856f0b7a 0x111c22483c512aa 0x15e22a853f117e))) (q (q (w 0xc445fc3f50089 0x205253ec4d3028a 0x2c0c4104b3d8122 0x2f0e21781969607) (w 0x2b9a03ec05f00f9 0x51a5ecc2c3058a 0x17b418b4bdb81de 0xd8c30d80e90592)) (q (w 0x191434d894d02f6 0x22431646458706 0x3bc27d4bdd8d66 0x6e43d94bdf895a) (w 0x2e460718b9097c3 0x2c2a02fc05f1589 0x137c3974ac586a2 0x1b4e2a386d28e5f))))) (q (q (q (q (w 0x2daa3a1c00d0e85 0x150c55c4b0b8a96 0x2dae08f8bae9573 0x1b02506c5471419) (w 0x151c47b46c18a9a 0x23de2a58aa68a8f 0x290a1d8c1d30761 0x15c44ff4a4392de)) (q (w 0x2a9e2b78ada93ff 0x1d42561c5711585 0x152c34347518ade 0x26c001809c8d0f) (w 0x27629f8b768137 0x2bea56dc53f1791 0x245944afb8a7e 0x291e29f8a469653))) (q (q (w 0x28525bbc8311709 0x140b64a15804e 0x145c2884b858006 0x81600e8204975f) (w 0x2f263a584570f35 0x2f8e1a7834b170d 0x2f9603f81f50555 0x8825f3c3050669)) (q (w 0x134a5f4c2f3000a 0x2641554beb87be 0x9c19b4bed8fe6 0x2fc61e587b897df) (w 0x169a5f9c06713e1 0x2f8a5fac58b0d86 0xf0c4b24bf784b2 0x1a441a34bf98b22)))) (q (q (q (w 0x1ac13446918caa 0x17125fdc5b30b62 0x223a5fec5b316be 0x2cb25ffc8870b26) (w 0xaf45c0800b001a 0x343574c018572 0xaf415c8b810016 0x2c00686f29807)) (q (w 0x301e4418c05800e 0x21925cccb990b1d 0x98c5c64c098bde 0xe341c58b869817) (w 0x303e06d8372981b 0xcd2608c345124d 0xb9c5ca4c138236 0x305e44c8510982b))) (q (q (w 0x29aa60cc02f0245 0x2f8a60dca93046a 0x17bc43f4be38aea 0x17bc5bf4c1d9106) (w 0x1c005800d0de6 0x340ed4c1f983a 0x30862ba80070016 0x752611c2d90e85)) (q (w 0x116442b4c25801a 0x17bc4454c278ece 0x195c35083889853 0x30ae2f788248d43) (w 0x5ba616c9950f8d 0x30be584837500d2 0xdca618c5930c15 0x28fa5cbc169172e))))))) (q (q (q (q (q (q (w 0x84c2b44c33890a 0x286e20a8a1a986b 0xddc1ba83931845 0xb0c1628c22986f) (w 0x290410e83329873 0xb419a4c3b9846 0xcd261ec2e714d6 0x30fe01682111846)) (q (w 0x133c26a83f11385 0x310e1f884fa9883 0x2fba622c5f7124d 0xe345fe4bef8052) (w 0x2e4e5c98bfc988f 0xcd2624c2b50e99 0x119c5d74c4b823a 0xcdc1098c22975f))) (q (q (w 0x84c5cc4c4d866a 0x287650e8a9e989f 0x242e281890b0c35 0x23a445d86e50e6a) (w 0x2872629c69f18a3 0xaf45834c558d3e 0x31660b489f098af 0x26da62dc5f703bd)) (q (w 0x2b0c30d49b79176 0x1c4439a84ed1426 0x1ee462ec8bb148e 0x1edc3e187c90b26) (w 0x2e2411383790f5a 0x14b434f838d0716 0x317e3e2838f0f1a 0x1f1c630ca1d0f91)))) (q (q (q (w 0x1a7c2968c5f01f6 0x317e1c7878d06f2 0x1822631c26318ad 0x138e4ff8aa709c6) (w 0xd0427281031335 0x319616983249337 0x319e5cf823d1841 0x31a6033806b1379)) (q (w 0x1e0c005800d0ee1 0x75a635c783000e 0x1b8a636c00d000e 0x31c61a78c6f9842) (w 0x3400580070fb1 0x7fc40a4c7390a2 0x52c3cf4c7590a6 0x31e60d3854718ef))) (q (q (w 0x1fca63bc15918ed 0x1df263dc1e30446 0x1ea63ec10f01fe 0x31fe0cd819500b6) (w 0x32060a781590f19 0x31f43ba8101102d 0x320e005800e98fb 0x2c00680070d5d)) (q (w 0x345bf4c8590ee 0x2d065a0861e990f 0x12144f28c410a21 0x2b6c04888b89913) (w 0x323658d84ce9917 0xe6c1a5897d18e1 0x30fe61f8336991f 0x1862648c2d10651))))) (q (q (q (q (w 0x1bec2f6862f0b7e 0x324e2af85630bce 0xd841b1805304a1 0xba45ac8334992b) (w 0x2d6658d8b58992f 0x77a64cc43b0b89 0x326e2b9822b05fe 0x327608a811903ad)) (q (w 0x17ea64fcc0f03a9 0x1dc2994ca18956 0xa9a651c1950322 0x17a2652c3710656) (w 0x3742674ca785ce 0x69a655c0e51953 0x32be0ac8cad8106 0x218c658c4551095))) (q (q (w 0x32d6449884a9967 0x2a5a468c8d10c15 0x9d454bc5ef0bee 0x1aaa65bc61b0c3a) (w 0x32c42e94cb98a4a 0x1a7c3898cbb92f6 0x32fe34f88ba997b 0x218c65ec5931979)) (q (w 0x1fec61d4cc190ce 0x16cc5e3825d1226 0x299261dc97910be 0x17bc3544a6588b6) (w 0x183c30584e709da 0xe3c1b0882a8d53 0x70c4ff83a905f2 0x28dc12585ad09da)))) (q (q (q (w 0x17342dd86110b66 0x14b4292879d1966 0x18dc2af87db196e 0xabc39f894d0c3e) (w 0x2994354822d0676 0x24a4454871312f6 0x219c43185930d3e 0x32ce660883d10ba)) (q (w 0x28dc27384ed0d55 0xbf413981df152e 0x2994354822d1966 0x24a44bd88a91982) (w 0x1f6c42e883d0e26 0x1a7c43388630b26 0x2e4c1448b8c952f 0x32ce13185b317fa))) (q (q (w 0x33062f68a091811 0x94a661c69f0c3d 0x14943594cc5809e 0x92c5fe4cc78a52) (w 0x32541b08cc984d6 0x333620a85b89997 0x331614c8cc50539 0x2b2a667cb950665)) (q (w 0x238c53586e313fa 0x305450482e713ce 0x27f62768a1893cf 0x2f1a504c5291971) (w 0xac5cc4a198b76 0x2ff260ac58f0556 0xd84176824b03da 0x179c2f282c901ca)))))) (q (q (q (q (q (w 0x87408b83369973 0x244c1748cce99a3 0x163c3f982ab0056 0x2a5c430855f0432) (w 0x17bc2fb81f2999f 0xa6c00b820883e7 0xb7c1b942098532 0x333c6044cd382be)) (q (w 0x16445fa860b057a 0x21842af890f0432 0x1752667c867152e 0x2fd266ac6a908b6) (w 0x1aa266bc58b14da 0x155a66accd50b7a 0xe043174b05960a 0xb2416588651926))) (q (q (w 0x162c0fa83231686 0x335437d85910b3e 0x21842af87db0ac2 0x1c9c39a861f0d1a) (w 0x218c4338cbf0e22 0x1a7c41e885d152e 0x1c9c667881719b3 0x16ec5164ccf997e)) (q (w 0x92c12685b303e6 0x167c50486670412 0x336437c86fb0b3a 0x157c3ed856119aa) (w 0x1c443938713125a 0x217454b8867197e 0x200434f8863107a 0x11742ea4ccf999e)))) (q (q (q (w 0x187430c8a090c06 0x18ba2eac3810b7e 0x2c6a66cc33f067a 0x335c199802f1352) (w 0x336e10c8b2b0b1e 0x164458d8a190b9d 0x162c19b8333005e 0x240c3174a198b1e)) (q (w 0x92c2d985bb1202 0x200450c81f50532 0x205c389892d19b6 0x1be437d85d519b2) (w 0x1f6c42e883d0ac2 0x1a7c54b88610abe 0x1cd4388886710c6 0x1756667833b197e))) (q (q (w 0x1aaa481cb6f1095 0x18342738a2d0b7a 0x217450488671982 0x92c5a04ccf907a) (w 0x29d40f38bfd19bb 0x16742c581f5199e 0x1c443938cd50b22 0x32cc37c8801197e)) (q (w 0x157c42e883d0ac2 0x218c34f8a9710c2 0x333e2ea882b10ce 0x205c2e785bf19b1) (w 0x21742c58a190b22 0x2a5c430855f0fb6 0x335619d886710c6 0x19dc14c8cc91989))))) (q (q (q (q (w 0x32fc3888cd503ea 0x32cc37d88010cde 0x17544158561199e 0x175634f8a970abe) (w 0x2862481c9030539 0x28662c58bf5048a 0x1aa2664ca090c2d 0x180451646a994ca)) (q (w 0x17242e58a090aae 0x158437c86a90b3a 0x1a7c54b885d107a 0x1ba42ea886710c6) (w 0x172e65f87270e22 0xb241698c931811 0x9cc2df8ccb0c32 0x205c31b833d19b2))) (q (q (w 0x32cc66d882b0c3e 0x157c3ed885d051e 0x219c431869f10c2 0x8b419d8cbf0e6a) (w 0x1bec33785d50b96 0x1822337ca970ac2 0x32dc2e48a0909da 0x16ec30c46a99202)) (q (w 0x1df4354882b1876 0x18bc40b82fd0686 0x20041588cd903e6 0x158437c86fb0cde) (w 0x157c3ed885d107a 0x1c9c4338863152e 0x8b419d8cbf0e6a 0x2c6a0f9c5d50b96)))) (q (q (q (w 0x1fcc59583330056 0x2fd4120824514da 0x172e48782190b1e 0x20ac2f68cb91811) (w 0x184e30985ce8bab 0x2c42337c0f70349 0x26c2354c8651812 0x1754305477d8916)) (q (w 0x187c49486371152 0x26ec10285808bab 0x25c48942058b26 0x2b72487c7f30556) (w 0x2d341ee4a6d9352 0x1e7256ec6c30b1e 0x1474296885b1502 0x1bc5774b118a2e))) (q (q (w 0x244c0b28415012a 0x14b4588885b0f3a 0x2544b84aef8a3a 0x243c10d891292e3) (w 0xfce3f983f2921f 0xfca4a2c0951289 0x1c8439f4c3b8432 0x219c34f81f30d52)) (q (w 0x1754300896a9927 0x1a7c4258a470e7e 0x86c577835b10ce 0x30542e588171926) (w 0x35c54d86508bab 0xea45ca830301c2 0xde41c1879d038a 0x291c3038c5c92d7)))))))) (q (q (q (q (q (q (q (w 0x25ac2ea884b067e 0x20f45368aef121e 0x86c433869f0fb6 0x172c40b8c93041e) (w 0x32cc41545d5982a 0x164c65d490f8baa 0x2a6e65e886692d7 0x32d2577c51d0ab5)) (q (w 0x16242d883c3080a 0x174c2e885910b76 0x1a7c389897b122e 0x2184487875b08be) (w 0xa845c9490f9536 0x218448782bd17ea 0x139c52d490f9536 0xb3c4ff8c3b14b7))) (q (q (w 0x1f6c41e86a9102e 0x1a7c39f87210bba 0x7cc43288671812 0x318c6068b8c9537) (w 0x167454d4c0d84c6 0x22a42e985d11472 0x1154389892912f6 0x219c604869f1096)) (q (w 0x3034415890f0ace 0x296c1994a9b90be 0xb2416789ff0432 0x1aa42ee859d102e) (w 0x22a42e985d11472 0x1cfc494897b0e42 0x2a6c3ad845f0e26 0x21946048c0d1056)))) (q (q (q (w 0x1f6c42f883d0ace 0x243c433869f03e6 0x139c2928556921f 0x24542e985d1154e) (w 0x20f438988e912f6 0x117c433869f0fb6 0x194417b82c10eb6 0x194648782bd0572)) (q (w 0x1944430896b0e25 0x335a328c8670d3e 0x6e43dd490f95ba 0x86c4898b1113f6) (w 0x1cfc39086a9121e 0x175440b875b08be 0x1a7c0f985cb14da 0xabc606882b10ce))) (q (q (w 0xa9a2eac85f0ca2 0xb2410c833317ee 0x1c8435485dd102e 0x159c4328c090e7e) (w 0x217c606882b0baa 0xabc433869f03e6 0x18b466345d58ca2 0x217e5fc84488d53)) (q (w 0x1acc19e86670409 0x28dc30584e713fe 0x212c50983c71586 0x29944dd85810452) (w 0x24a44bd88cf1152 0x1f6c42e883d0e26 0x1944147869f03e6 0x219c2ea88610b26))))) (q (q (q (q (w 0xcf427389fe840b 0x1174561860b0c12 0x164411385d30b9e 0x28642c58bf5102e) (w 0x175643387db107a 0x2ec05e81c713ed 0x117c2c8875b0b12 0xa2c2e885cf089a)) (q (w 0x16cc5fe85bb03ce 0xa6414e824b00fe 0x187c33d85d503ea 0x24a4454871312f6) (w 0x2ee34f82051002 0xcec1a8872f0c19 0x139c2ab45d58666 0x174451c859d13fe))) (q (q (w 0x149455346518ba6 0x11542e985d10ca2 0x1f6c41e82cd1096 0x24a4454871312f6) (w 0x21942ee88e9122a 0x302434f873f0e42 0x240a328c1f310ce 0x194440b85d503ea)) (q (w 0x3024328c5dd0592 0x7cc05d856710ca 0x1c8430f867b10ce 0x200449488a90e7e) (w 0x27205dc69f040a 0xed4513466796de 0x9fc2dd85c50b9a 0x199c20285b90b62)))) (q (q (q (w 0x245c4bd884b08aa 0x814400869f0e26 0x139c27689fe8ccf 0x1724305860905f2) (w 0xbec4d784769207 0x28b430c851d0a4a 0x176c2ee80d11206 0x199c2b388651812)) (q (w 0x22a405d82b30562 0x1cfc4948721129a 0x7cc3ed885d107a 0x81440088670d3e) (w 0x2a8c2738a368177 0x174c2e7845d1586 0x2a8a2edc59314ca 0x282a487c4e709da))) (q (q (w 0x2a8c41582c91692 0x30242fa8cc10bce 0xa444878a370bda 0x1f6c42e883d0bb6) (w 0x219c2c98a650d3e 0x7fc40b81f90402 0x272489c2051002 0xa542d8896b880a)) (q (w 0x115450985d30b76 0x233c4dd85811226 0x1c4c31b897b122e 0x200434f81f30c3e) (w 0x244e4338593040a 0x21824d7ccd90d65 0x11542ed49139226 0x282a2edc5930ba6)))))) (q (q (q (q (q (w 0x17d4551845d1296 0xd82487c90f146e 0xb9c4ff882b05fa 0x182c2ea890309ce) (w 0x284c1e38ac3146e 0x205c2ed8291121e 0x7d40ff820103f2 0x245453289bb0b02)) (q (w 0x18dc4bd88cf1152 0x187c389892911d2 0x7cc3ed885d107a 0x164c10288010d3e) (w 0x2184489856910ce 0x219205dc0bb0403 0x2b0c33385670ca2 0x174c2e8859f0b3a))) (q (q (w 0x7cc3ed883d1962 0x19ec05d82af10ce 0x1c84389897b0c3e 0x200449488a90e7e) (w 0x2ee100869f040a 0xaaa100c5a71221 0x218a102cbef042e 0xe9c5c640bb8176)) (q (w 0xae461045d5873e 0x19460aa86208bb7 0x25d22e0c6570b81 0x52c3ce465781ee) (w 0x1f6e55f861e8ccf 0x14b4400c45713f5 0x1b8448548178f3a 0x117c577483d929a)))) (q (q (q (w 0x117c29689fa90bb 0x42c31049038d3e 0x541f4898e9217 0x1094025849f018a) (w 0x6942ac855b0c36 0x1cd40be817b034e 0x1a643238635122a 0x52c29683630d3a)) (q (w 0x255a025c5410706 0x3162a081590a3a 0xaa20bdc2830321 0x23020bec54700fe) (w 0x1742212c69f0b5a 0x194c360449f88be 0x42c19f89908c8f 0x7dc1914699820a))) (q (q (w 0x68c194469d867e 0x544328490f853e 0x7f40fb86270ca3 0xd845ad890f0702) (w 0x18dc346867b1476 0x41448549118c3e 0x7f40fb89ce9217 0x155a489c24d049e)) (q (w 0xacc561494b89da 0x189c32e85609323 0x15842f885dc9433 0x18aa2f8c6f903be) (w 0xbb2513c08d0112 0x71c1d44a5b81ca 0x2afe63e87ba9537 0x20f256ec8eb0535))))) (q (q (q (q (w 0x2e6241ec51d02b2 0x24c441e4aef8ace 0xa142da483d82b2 0x114c221493184f2) (w 0x1afc359840d078e 0x1fcc5e08b1a878f 0x110e10c8b2b0666 0xcca588c8ef12b1)) (q (w 0x151a185c3050616 0x82c4564b498122 0x7d407b833696b7 0x1ea25b7c29f0352) (w 0x1a0416b4b998bde 0x1a0628e887285af 0x15725fbc45710b1 0x21442c4bf99172))) (q (q (w 0x30361e1858c9813 0x15642ad84df17ed 0x305656d885897ef 0x576000864302b9) (w 0x190e0d488eb053d 0x28a475c4671615 0x1fc0fa82950556 0x33416b4295855e)) (q (w 0x170c2da40cd83a2 0x94a61dc25d05af 0x137c3b442538cda 0x2ac262ecbf70ab2) (w 0x317429687ab1792 0x317620080449563 0x2e943ac84550ec9 0x1b2425c8448974b)))) (q (q (q (w 0x324e47488c712ea 0x27ea658c46f1419 0x115c4264cb588be 0x15642ae851d196f) (w 0x26de28e89b69973 0x1db259ecb3d0f65 0x32ee25a8c7d0206 0x31b265ec0910351)) (q (w 0x147c4f14c6d8016 0x12dc28147e58fca 0x2c0b744b78dca 0x25542e94cc1801a) (w 0x332e041829c92ab 0x2f72667c1ff1285 0x11d424a841b011a 0x23742818505161a))) (q (q (w 0x187c4f786e107d2 0x53428f873f13f6 0x23a425b895887d3 0x25bc43f447593de) (w 0x2f7643f8c86896f 0x2b6a643c1d50665 0x21ba4ecc45513b2 0x14743ae4cd58a3a)) (q (w 0x337e25986fe99b7 0x21ba670c06102dd 0xdda671c7a7029a 0x1aca660cc6d1982) (w 0x11d2293c52b0a4e 0x246c5b2447582b2 0xb2437e452b83fe 0x339610988ac9237))))))) (q (q (q (q (q (q (w 0x339e2b9856f0c11 0xa6a61acc351159 0x43c40c435d86ba 0x92c14f4ce990b6) (w 0x186c211870c99d7 0x1d40cb46178c2e 0xc002816e8e1b 0x33be01f80b699db)) (q (w 0x320a660c7431981 0x512641c007001a 0x140ba4cf189ae 0x5644084cf38006) (w 0x2fbe5f781e299eb 0x33de0b281610fb1 0xcda643c1d9190d 0x147423a4cf98472))) (q (q (w 0x2b846634cfb90e6 0x227e44f829e99fb 0x4421a9c353150d 0x19dc14f41118c82) (w 0x73c0e6829e8c83 0xd3416e8c128cef 0xd340778140950f 0xd364418353180a)) (q (w 0x313a1a9c6750651 0xb4c37e46758ace 0x313e01f813c980b 0x50267fc4390171) (w 0x114c4a54d0181ae 0x141423685029297 0x340e1e5858488db 0x2bca682c2e106e5)))) (q (q (q (w 0x2bce42b885909be 0x2c003800d0dcd 0x1c00686b49a0f 0x21144934d098016) (w 0x76a493c7ed10f2 0x261c1344d0b8226 0x343e22680bc9a1b 0x512537c37914dd)) (q (w 0xb241944cf999f2 0xed45634d1186e2 0x11ae235898e9a27 0x140a68ac35f053d) (w 0x6762378ab9033a 0x1e5a68bc27918d9 0x205c3ad4d198366 0x346e26f88c0902f))) (q (q (w 0x1e7c04881b318f1 0x3476416884d0f7a 0x347e28f891d1619 0x34860d981b90e95) (w 0x1f12691c21f17e9 0xa740d38c499892 0x3472692c67b11ba 0x6e43ab4b0d961a)) (q (w 0x46c0658c129a4f 0x7a40f682c68197 0x34840de874c9a53 0x20a404887b4837b) (w 0x2cee59d88349a57 0x34b642a82b50eb1 0x34be5fe857918d9 0x1e5a698c1b31405))))) (q (q (q (q (w 0x31e663c8d33961a 0x118269ac57917f5 0x2f405b84290082 0x1ee40dc87589a6f) (w 0x205e40b884a9a73 0x1d2a69dc1b90ec1 0x2dcc15a87570296 0x2c3439c87b49a7b)) (q (w 0x245468e855b1792 0x19cc33c869b0c6a 0x12c3cd467396c2 0x2d84339829c961b) (w 0x199c41546739762 0x20ec4278b0c8ccf 0x1d2c68f875c961b 0x1e9c68f886e9a7f))) (q (q (w 0x350e20a81e09a83 0x32ba3f2c1b30fc9 0x18d43698cdb0372 0x6e465a4caf8dca) (w 0x351e0dc80c49a8b 0x1dfc3bb8b490ed9 0x1c3f04d498ef6 0x31aa6a5c00d0016)) (q (w 0x6e40db87490586 0x6dc0d9876a9a9b 0x1db40dd878c9a9f 0x37460c41bb9a9e) (w 0x342643d8d089833 0x21626a8c3cb1109 0x1d726a9c77b09e2 0x2d726aac7571692)))) (q (q (q (w 0x174c14e859f039a 0x2d244374b5d856a 0x56441c4d57906a 0x21ac6a54d5990e6) (w 0x356e27888389a97 0x2ea46a98d491692 0x1da427887489a93 0x15642ad8d5308ae)) (q (w 0x320e3b08c829abb 0x357e56a827f0e15 0x34ce3da8d2b1a65 0x1eaa6adcd5b0eed) (w 0x14b43cd4d618a5a 0x359629687a69ac7 0x34226b3c51d1ab9 0x32b43dd4d698586))) (q (q (w 0x69c3de47bb8eb6 0x316a656c14902ce 0x1f4c413883915c6 0x6a40d3854701fa) (w 0x115445245478ae6 0x316e2ac855b1aa6 0x35ae0dc81bf0ed9 0x35ac3a681b70e91)) (q (w 0x2134043875c9adb 0x35bc15a829c9adf 0x2fd26b7c86f0eba 0x14745234d718656) (w 0x35d64f68bdc9ae7 0x214a185c30b1159 0x21643ac88551756 0x192c3374bab8ef6)))))) (q (q (q (q (q (w 0x19160a58645066a 0x6440cb84b101e5 0x14744f187cc8cdf 0x2340a886a89aef) (w 0x25d44ac845d0112 0x20ec3eb884f10aa 0x35ee16183a89af3 0xe545ee4d7d838a)) (q (w 0x256449a89409aff 0x8224a0c1011252 0x2a9c2e84d81849a 0x3ec3e14d838ba6) (w 0x361e2e386089b0b 0x362649488a9145a 0x362e1cb83951a95 0x35de4148d771099))) (q (q (w 0x36365b08ba517f1 0x363e5b48b7112b1 0x6dc4f785171281 0x159c4f3494189c2) (w 0x364e1c6897c9b23 0x6dc5b484e116c5 0x29025b1c9410202 0x30642c74d959872)) (q (w 0x84c2b383370666 0x14542f189c49833 0x7a461a4d978a26 0x23f41988b22986b) (w 0x25bc2b38bf5148a 0xc45904d99890a 0x316a6cdc33709aa 0x52428b81a5116e)))) (q (q (q (w 0x367e6cb8d9d8a1e 0x47c6cf84151635 0x36645208d9b01ee 0x36766ce85149b3f) (w 0x1bc26d0caeb1485 0x2bac27d46f1876e 0x1bc637887189b47 0x2d845d28acf1755)) (q (w 0x29c4256819b00ea 0x2c845c283d709f6 0xcb44ed8c8909aa 0x1bc42f285e91842) (w 0x3664242896f0676 0x367a567c3a50736 0x49c14780bb090a 0x231a5c2cb63036e))) (q (q (w 0x218c2d68d9f88aa 0xd2c5674da59096 0x6dc0938b851b4a 0x2d8c05d4acf96c6) (w 0x2c6c6348bfc970b 0x1b642b38a31066e 0x12141a781e70426 0x4746a18d9c8db3)) (q (w 0x1b646cd80f7023e 0x2e1436cc485069e 0x2b3e0db8127159e 0x19243748adb10c5) (w 0x20ac425851d1692 0x1f3468e485b90b6 0x316c37a88dd1a66 0xe840cd47cd9762))))) (q (q (q (q (w 0xe861cb8071051a 0x2e166aa82b51aad 0x1bd433d88dd053a 0x2d845d28bab0aba) (w 0x31e454a8d1c9a67 0x1bd437488dd0dbe 0x2a565d887cd18b6 0x1ba42ae8d671751)) (q (w 0x2d845d281a70c92 0x6640cd8149038a 0x14cc21b85a898f3 0xe5c038825f18f2) (w 0xa2c20b85b68b53 0x2ea220bc27d00f2 0x2eaa2dbcd5b018a 0x257e5b08ba512be))) (q (q (w 0x359c66d8ba91971 0x13c44904bab9aba 0x2ddc603851d02b2 0x1b2490c1b71a96) (w 0x1d0c6384cb98856 0x344c5644d1d8696 0x11f419a85e70992 0x16a2564c5790ace)) (q (w 0x2b2416e874301e6 0x8740ea8bc70af2 0x11f4244856717ea 0x2d8445c8baa9a27) (w 0x35566a98d769173 0x2a545b18d1310b5 0x49c0db8acf08ce 0x1d426d8a049a27)))) (q (q (q (w 0x3dc26488b90b1a 0xed42994d578672 0x134c03884fb18f2 0x874197858703aa) (w 0xd2c0798b951aae 0x35c263cc48908fa 0xe6c4908c790bc6 0x344c1a583a50746)) (q (w 0x216c0938467152a 0x31e60db8b63159e 0x159c47e833117e9 0xe5c6be4d13948a) (w 0xcdc2c384d49aaf 0x1f346ab88b88b0f 0x161c1ea8da29ab7 0x356c07b84d5099e))) (q (q (w 0x25bc4b082dd0e86 0x344c2b38b949abb 0x49c63c896f1aba 0x6dc5b18acf10b6) (w 0x20d42a38a3698f3 0x56411688331072 0x69c6b7829d1a66 0x19ec46e81f51a92)) (w 0x2eac07b86f5066e 0x355c1358d5b16c2 0x6dc0938a951242 0xa8f)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(37,247607957310040695734148522013),(43,34155401422926848578674702),(47,111611974123661),(62,918845935957803149),(77,11678122127),(78,1504264403250921486),(81,11677712430),(93,1753174),(98,3357667741823068790806),(101,534855084556336815274632355976),(102,282270278373146871828672757766),(106,8117414157133615882380),(125,16309346334),(136,118477903405421912725274630),(174,1825580289944514897476308764278790),(184,119859250954395),(185,981896331680506002),(189,56826044448500371395133588),(190,708154901664426648692720926751),(206,57496047686536682561383837842467463199),(215,86441664338046867269173273),(221,10470228001),(222,10470162465),(229,80273610948643),(234,91819019944070),(235,94018043199622),(236,98416089710726),(237,124804368777350),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(249,14362107990),(256,1040455773099458728),(258,828762948562706567),(259,10847144907794660253702),(260,747804643539490373091471999016),(271,819750800968704134),(272,1035923583082487942),(273,1035927981128999046),(274,1035927981531652230),(281,127243279689435022388150280),(286,101716571013289),(296,1342097980676988938),(297,1819486138248028170),(308,837765199746654346),(320,842269349196808334),(330,51680335159311),(363,112713499254954),(374,837769598330101906),(375,1089973376620331187),(376,1089971177462849682),(377,1089973376486105234),(378,1089973376620322962),(384,127243722429311588778786836),(389,8929075414271926919334),(392,121508719665298),(422,4381453612432853169435125130338424),(425,16624574905800796888285198),(430,91276150149420264703877134),(464,584374196288852817834090332299),(472,29922832695026112912244742),(473,14794739153262386675778),(483,555396320173131398206977776217816966905866),(488,12027664488512367419398),(489,12027736550504451858438),(500,19109680913128763723264251317411110941),(505,6789226074625692450961),(515,2028466291749516073564784185065478),(517,1486230763086635018),(518,1486237360156401674),(523,8338910201153777148042),(530,963853891262119992),(545,1040432681274704047),(552,1657386792259280973),(561,1712272),(562,846779546229629067),(564,1017933375103950986),(565,156546505898354161178027518096747805097990),(566,470969905499491962500187657180306317983750),(568,114861530189507708257435693),(570,28413151371728746969301023),(571,12470404365078758055954),(572,12470512453668838203410),(575,118211795427475),(583,1089992620221554834),(585,50033148035103),(591,1657386792527462417),(594,133605831123122),(603,15369650290),(614,68916704763853643288092819),(621,15638077608),(625,511804786775567017320404041085301027045410),(659,15052993575241854238749),(661,2089320948200596116642836349575182),(666,14832844956),(667,12987016786332369551377),(675,2564882454963260038123575855244993661277298713),(688,23757373539),(689,23757471843),(690,16443482301),(692,16242229475),(707,69823841872943679930818710),(714,423388948615282714),(720,13282160193960348811304),(722,15638249672),(723,15638003880),(724,2520280968885966607254495576018235397354291231),(726,14362542169),(731,539798077787248942869794512918),(736,277331515718200797126260490274),(738,15906472108),(741,127008761110703),(746,102816082641057),(748,14020043460559512240179),(749,1022416083339305128),(760,67133518578307852587661242631723483170),(765,16443654356),(766,16443654324),(767,16443408564),(777,13577330621536019128368),(779,7707602885330361681725441530462274),(783,3539038),(784,14351864145614343323654),(785,1666398390298755122),(786,14499438098204019736582),(787,14315123789751604543522),(788,1693419988130267223),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,3449143),(793,1616823056242884630),(794,3514655),(795,3547451),(796,3121523),(799,3514641),(800,423364206314962958),(801,232746933813729620145547165710),(802,255922915880577923152678862693395740221469),(803,3468343687822224605201),(804,3383583),(808,117570471193471488694116358),(809,2351198),(810,14499591230488700059682),(811,680095222927187982),(812,14794739135668052885538),(813,14499591248083033849922),(814,3187043),(815,16309330098),(816,3186983),(819,7896044218846057586715),(820,3187015),(821,3186987),(823,465519862336850895076083253388),(824,1589797059895279630),(825,36225235799606053802085461230392492064),(826,8966158068996791148678),(827,166029410197518),(829,3547439),(831,14315123807345938333762),(832,14630715485),(833,14647165200672710262850),(834,34156139369259239916372048),(835,26599578080260235488075790),(836,124256223715467),(838,3547447),(840,247605237042488134778759692312),(843,3350841),(844,164713282278461703394822068178980731805706),(845,3416379),(846,11437526291494759424041),(847,95),(848,247606446115881701997610811420),(850,80273610948709),(851,423369154989801494),(852,247616118039010497990624362502),(853,14942313105852063088706),(854,80273610948638),(855,1035908187906162790),(856,1089951383434608754),(857,15052993570294320398402),(858,80273610948720),(861,3187019),(864,10551893412126692425745),(865,127008761258150),(866,10551929453568162258970),(867,102816283861146),(868,3514703),(870,3187027),(871,16443318452),(873,12765561280205473407007),(874,2842967),(875,12322934004626561294410),(876,4929167816411077983388789933080607),(877,3514711),(879,3383643),(880,3416411),(881,133605830852786),(882,3514715),(883,702641815480746012),(888,1103508366973092025),(889,80273610948728),(891,15838961803),(894,423371354281492506),(895,116560246309013),(896,6775131975356348764950071230414920),(901,133606502359242),(902,66497856833787026402918545),(903,396360199998488593),(905,3473502),(906,1035946675981140168),(907,1040456873416392902),(908,16443408569),(911,1855549573910167608),(912,3416435),(913,3449203),(914,396364600662482975),(916,3088737),(917,13577330621536019390544),(918,120960977617101),(919,117657945710681),(920,1089987120784113843),(921,1855545176132223056),(923,100956448834187235892264990),(924,1414180314733232157),(925,3394597274163891191830),(926,837771247731761298),(927,3407966),(928,134704738697353),(929,1026919683100868776),(930,1288059732078305294),(931,4237642502641024136902981601790237691821367330),(936,2454431560583041301546289728946210),(937,16443408573),(952,684627416971264024),(958,1094495670428459155),(968,1035943925054292115),(983,5972934681),(984,15503081502),(989,708166385315672578778623901722),(997,8966104026352293486731),(998,4422025854444393512415914415611926),(1000,819735405792378934),(1002,837749804301860922),(1004,80273610948686),(1005,423371354281426970),(1006,103366643826827),(1008,981864992377716826),(1010,28413114464729800399642653),(1011,125903880405126),(1013,133605831188693),(1015,16617114724944771795730637837180223498),(1017,96768768655499),(1019,12507189738243388162054),(1021,100616656593031),(1022,1094504467327066330),(1023,232749654376493142173167067150),(1024,423388947809566737),(1026,1040450275608019079),(1027,118207567044679),(1028,27112816739),(1029,1089975025887764626),(1031,8929066404872709161106),(1035,7895909104260704026656),(1054,1032536902406387905875705028639),(1069,65894353213177650554863647),(1070,12987016786332570877969),(1071,6774896791232620848010111700557838),(1096,1504246261309063238),(1097,1504264403250921542),(1098,196819561537603),(1099,196819561537571),(1100,125359158403281),(1101,11142049619144025038865),(1102,3383655),(1103,1616818107568144398),(1104,126454038577241),(1105,8486186887577791701081),(1106,10201464921),(1107,190221619118106),(1108,3449209),(1109,119311240405144),(1110,8929061902373466046630),(1111,1026940026482163865),(1112,299615645461918801333137440793),(1113,13872496542763753201752),(1114,8486484160886587252763),(1115,2892063),(1116,539787801622656813198651678742),(1117,3383390),(1118,3088695),(1119,896308694488260742),(1120,544999332895195192),(1121,2028466290842674116885172300431366),(1122,2891870),(1123,51682952740896),(1124,36573843430029008950460454),(1125,126453501706321),(1126,9664339998),(1127,3481959),(1128,544999333566332984),(1129,36574286156393677350109216),(1130,1026940026280878283),(1131,129753781756043),(1132,584376615431939793531317059724),(1133,1094475876802961555),(1134,3547423),(1135,102816082608270),(1136,11142297321521979711530),(1137,1094477526137757846),(1138,10201276446),(1139,119857237327965),(1140,3506270),(1141,12618523254323059023903),(1142,94012136865822),(1143,101167351095319),(1144,12987016786332369494033),(1145,8412683683694915035271),(1146,12987232991551754584094),(1147,10551929453568162258958),(1148,1044962120431952007),(1149,1094477525801844870),(1150,1094498968695120022),(1151,3246987288378746650656),(1152,1711434386102509621),(1153,62124554690577),(1154,118211527385238),(1155,129754184671371),(1156,11179150264627227738126),(1157,117570471175457090184601610),(1158,6107627552),(1159,6288294709540321106910483858055195),(1160,16617256657240110539194005292897812511),(1161,2028404386284037923464322595741730),(1162,3514721),(1163,3481935),(1164,93693927983656080322551830),(1165,806196014372839450),(1166,1292584776276508704),(1167,1950088878576943126),(1168,539798078820640458148468219929),(1169,2580767),(1170,707150362641645626),(1171,33853022344527157685223464),(1172,3440734),(1173,1094495120471548102),(1174,3481903),(1175,7822338331537795268742),(1176,13557440685),(1177,1292563332980850710),(1178,3449175),(1179,2810143),(1180,3246987262537337356310),(1181,3383639),(1182,120960976576539),(1183,232759023588511171590498803726),(1184,986340001279369241),(1185,423364756406321166),(1186,792729753295659147),(1187,1040432131183337622),(1188,117659958714422),(1189,12987052815129657335881),(1190,3416445),(1191,986407080079573139),(1192,824241204979908742),(1193,129755929600175),(1194,508963938806399024),(1195,28413151322158912619364374),(1196,423355959239458838),(1197,3383631),(1198,2892111),(1199,4665330586136624843479198688731168),(1200,133606166642866),(1201,1425454),(1202,1044962120432017583),(1203,13208413754460270542886),(1204,1950157048700657686),(1205,1504313883555913742),(1206,66196252509633430609363084),(1207,16309330130),(1208,842269899086766219),(1209,232760535631337505000222089233),(1210,423355959239426062),(1211,102816619602090),(1212,842274297670213779),(1213,3481969),(1214,1094478076094898349),(1215,1094495120403939467),(1216,13557538989),(1217,15906513068),(1218,101717040799896),(1219,6494024117452704669832),(1220,8080646800016091431062),(1221,8486484158686758821927),(1222,102816753819802),(1223,2028448957264014187361744988487686),(1224,2454461274167221018898747011489826),(1225,1693419988129865753),(1226,7852679198),(1227,977380085656101010),(1228,977373487780929670),(1229,4464580488031405129753),(1230,972895731106103367),(1231,684613667639451678),(1232,13208332681418425950255),(1233,3121467),(1234,208914994790429),(1235,15167873163),(1236,15167774859),(1237,13872496541113814548536),(1238,1657386792259026961),(1239,20106601885204116591857456178595725346),(1240,990912328639144083),(1241,6235720152578331345032),(1242,11437445227251558137903),(1243,63777983389756),(1244,1657421977235587152),(1245,13208413754460270772294),(1246,1094495120404332698),(1247,3449191),(1248,118211594215559),(1249,1026942225639637192),(1250,15168413898),(1251,13557383277),(1252,1026942225236975816),(1253,1914056233065988110),(1254,8486326530506415587462),(1255,16616688732438838669006218255830958086),(1256,133606166593738),(1257,6383294111765882896523),(1258,1094477526070542490),(1259,102815948423322),(1260,4169432585602442068000),(1261,1094495120471548054),(1262,118761685827607),(1263,1094498968963555482),(1264,96218677125262),(1265,1292584776276574240),(1266,120410617782426),(1267,133605830910135),(1268,133056142303399),(1269,828762948898046099),(1270,544998783139381304),(1271,51683221241888),(1272,792729753094414482),(1273,1666456664482406450),(1274,103366643654795),(1275,109412682498185),(1276,109413823348873),(1277,51683221176352),(1278,12987052815128784871456),(1279,279807395206457740615961870370),(1280,1657421977235554384),(1281,86441664356061815668711446),(1282,70427603630808318149271692),(1283,118761685434451),(1284,1824012830908153922),(1285,1657386792527913033),(1286,1558295504352436253),(1287,133604757151925),(1288,103366642786331),(1289,1657386792527921231),(1290,118211594018951),(1291,1094477526070411403),(1292,30831298194872739230449698),(1293,120410617634955),(1294,544998783139414076),(1295,14462706768234112671750),(1296,3468397745861227175958),(1297,69521204589670402100478086),(1298,51682952347677),(1299,122406174417886809864421391),(1300,1044962121573015718),(1301,127558852821031),(1302,63778922938460),(1303,8929264583050610270409),(1304,100617260703910),(1305,55616491349509745386070151),(1306,127558852821127),(1307,4464634545523806421080),(1308,113652604392412726822567977),(1309,423370803921633306),(1310,4464535452035131523097),(1311,118761685926023),(1312,8486331036855090659496),(1313,133605831114962),(1314,1094501718346596562),(1315,62128581705807),(1316,11437373169657520209951),(1317,8929215044004330766538),(1318,129757540466892),(1319,12322848430735546228806),(1320,67963555842068352477073370509482319890),(1321,13872496538914858442840),(1322,777500098112323837167787278395),(1323,103915124400158),(1324,8412566572510404124811),(1325,950361788171845811),(1326,7651246110),(1327,62871706699349633019265160),(1328,124258505801915),(1329,12550774938),(1330,202317723664461),(1331,118761684885527),(1332,120960977158219),(1333,1094477526137757862),(1334,124256626532491),(1335,1414234198319259698),(1336,1026942225773822109),(1337,454633859463090455976202208202782331682882),(1338,8560329705972183711912),(1339,8929061901822569136274),(1340,1026941125792456904),(1341,1040450275608289415),(1342,4381532844222440085561630317002896),(1343,8966158076695654613196),(1344,1094495670428213395),(1345,990912328974442643),(1346,8929070911221921120426),(1347,1094492919233421465),(1348,15839084643),(1349,601707171482019217629267410998),(1350,115459191160925),(1351,8412701700842472407194),(1352,53199119357155448965939336),(1353,73450729886136926427529384),(1354,4422025854444393512435156875739167),(1355,117654657196118),(1356,1017924578943811722),(1357,846777896827822225),(1358,8412701696994047139994),(1359,1711434386572542012),(1360,36574286111356581564579872),(1361,247614002861602096447494873094),(1362,13208413748962376736809),(1363,299615645683329272013247643682),(1364,1094493471136735379),(1365,14564376781),(1366,851282596369686674),(1367,1094477525197996179),(1368,12987210468604540280864),(1369,73148055835491134084399250),(1370,1040456873416532166),(1371,34155991750267352478122001),(1372,12618090910408166268950),(1373,13577348635934461657136),(1374,6678442016945235722380),(1375,963870386016665623),(1376,1950089428668301334),(1377,299616854756740847033538379810),(1378,101716369547318),(1379,1094501718346498246),(1380,601710496470871132364099477682),(1381,116009685147786),(1382,7748452263954849112118),(1383,601705054644331720380252413977),(1384,102816284008602),(1385,94018647244934),(1386,133606166577322),(1387,96218408689806),(1388,1711427238203187229),(1389,1585329197416046624),(1390,1292559484488859662),(1391,96768768483467),(1392,123615100291544634567647238),(1393,122407096840658888262115334),(1394,102816485294234),(1395,819754099772031030),(1396,986391685037899933),(1397,133605831155925),(1398,792729752825897095),(1399,1094501717406695558),(1400,133606166700245),(1401,1693486507778302030),(1402,124807925784691),(1403,1094478076094881962),(1404,7969961829223346929810),(1405,4169360520861242884110),(1406,100059182276633),(1407,1094478076094660755),(1408,851280396406726710),(1409,12214476854),(1410,940940819793613608618845503568),(1411,1040428282691272873),(1412,103366643761299),(1413,12617969311018801094687),(1414,47150984922785904591110175),(1415,73450656274820259852648602),(1416,55617339633970324399448090),(1417,972895730300936330),(1418,571996609764109550677930729494),(1419,1950085030084952078),(1420,8412701705241055789210),(1421,98416425255046),(1422,8966135548799832473746),(1423,1035946125889290383),(1424,1035946125889290374),(1425,1094498968963571890),(1426,1094498968963571893),(1427,73450582456316567458594962),(1428,8929066404873044705419),(1429,1040432681274695830),(1430,788210208669253766),(1431,8523413684433464967302),(1432,6826015962937036996744),(1433,15906611372),(1434,11142297321521979711502),(1435,8523422700980582056135),(1436,599232499111764944048062873734),(1437,837748699420827695),(1438,100059182391311),(1439,1878064824006098994),(1440,423364756406353958),(1441,11437499272096421175334),(1442,128107534688406),(1443,1594328697606103079),(1444,86441553765684210439553055),(1445,124257364689050),(1446,127008760782983),(1447,1693419988063158328),(1448,69823878784448976383066262),(1449,1040450275608436886),(1450,128108541436054),(1451,1040455769877831815),(1452,9003105565702706249862),(1453,73146875104243433854066857),(1454,275397879692092934119077242691062033558739870086676486),(1455,15168282794),(1456,9664061455),(1457,423386196883005465),(1458,100949106390486919353589774),(1459,13577312602188029493265),(1460,3468343696068628963350),(1461,968374537145409671),(1462,62871706577752443885592712),(1463,50184158065644464861326854018845368334),(1464,102265051004955),(1465,102265051283483),(1466,1585318751786762269),(1467,837768498281513018),(1468,62870636513462784874635279),(1469,96218408665227),(1470,1089968428347703312),(1471,8929034874177625145458),(1472,1026919682966675591),(1473,8412526043962652614802),(1474,5801308944721869797233566612193311),(1475,8412526042313250930856),(1476,98967590600734),(1477,85221816000646),(1478,846779546095444138),(1479,56826413414915840278855710),(1480,133055739748507),(1481,15168053418),(1482,133605830893746),(1483,986399381686542483),(1484,1089956879851757596),(1485,133606166544550),(1486,133606233923750),(1487,102816753819818),(1488,995415378779332754),(1489,65289410570967669760229511),(1490,1179729),(1491,85772108242972),(1492,119856968712281),(1493,12987489696182839263264),(1494,8966153565944704819334),(1495,120406858768467),(1496,14631010397),(1497,133049028091982),(1498,1089950282781990928),(1499,819711762869313590),(1500,435806883542358030672054009992),(1501,8966104026349072146571),(1502,788223404620783751),(1503,15906709713),(1504,96768768532615),(1505,66498484158208914712928410),(1506,120960977182859),(1507,15839543435),(1508,85771571306524),(1509,13577348635934797389872),(1510,65289410570967669760229521),(1511,7969898747490334834833),(1512,990912328639144093),(1513,15638143144),(1514,14630494238),(1515,133606166700233),(1516,819754100107386934),(1517,65288783476248604570755208),(1518,1089970077414260850),(1519,977391082450165909),(1520,100059182276625),(1521,8375655076012326510764),(1522,96768767614991),(1523,851281496925184150),(1524,599232499111751435999570624679),(1525,8486475169636828758150),(1526,792729752825888902),(1527,6789226072974478663818),(1528,56630687883294),(1529,792729752087707787),(1530,127008760987814),(1531,12986931216839870775313),(1532,28413003748206322942918670),(1533,1062973769357050028),(1534,15168012458),(1535,1089997561312190569),(1536,1026919682966675598),(1537,8486529193589360418918),(1538,4243174508307478405146),(1539,98967590600824),(1540,65972778180623),(1541,103366643810479),(1542,127558852329543),(1543,846779546229465235),(1544,164713282643592123120496281013406914592793),(1545,968375087236792473),(1546,1585333047116136480),(1547,8412701705241055862938),(1548,73450766901222263785595032),(1549,73450729886136926427553966),(1550,16242221173),(1551,1089970077414260853),(1552,124806650757288),(1553,8412557571359201657000),(1554,68915413320611904489603206),(1555,1089950282312196177),(1556,133049028092016),(1557,100063410806838),(1558,16241303582),(1559,8043694750228364476572),(1560,13872496542763753201720),(1561,1094495120471548039),(1562,8929246551057766998185),(1563,68915671624569631903293594),(1564,8412557571359201697937),(1565,112713499369645),(1566,1094477526137757831),(1567,68915671629080378624622727),(1568,8412710711340798935190),(1569,119311240323224),(1570,20106946725783877926627040471493705762),(1571,124257499046058),(1572,79168125919262),(1573,968375087236792467),(1574,69823878640316744065187990),(1575,55616823422429918951276689),(1576,73448811005867911578877978),(1577,8965919311140156309530),(1578,66528171753532),(1579,127005338452137),(1580,8080516174183870578843),(1581,1585350638027112480),(1582,1049431081818857606),(1583,12685107230),(1584,517965640368619550),(1585,127006143799465),(1586,11437499272096421175318),(1587,8375664084311025746090),(1588,1094495120404078731),(1589,810742502202212376),(1590,1026919682631098536),(1591,1094473677444317352),(1592,8965950886371300622508),(1593,98967590600782),(1594,1035927975088218151),(1595,981870484633411611),(1596,4929197518207308635773837376741401),(1597,569507430690109531080629567622),(1598,963870386016215063),(1599,544755279439118145865691332752),(1600,85768014356507),(1601,810742502202146832),(1602,1035926881885814886),(1603,828762946549137542),(1604,8966144560948835467414),(1605,279802862029813605686598426646),(1606,7969961829223145488518),(1607,1094477526204866738),(1608,11437247068317056942099),(1609,28412966854744014114250766),(1610,94911671369464737698267180),(1611,1099011912090706067),(1612,15906209933),(1613,14905496164052754554914),(1614,968367938397724810),(1615,56826413405903691610931334),(1616,16443654361),(1617,539805937133561809179447034001),(1618,56826413437437686773571754),(1619,1099011913835569335),(1620,972895731106341011),(1621,118761685672083),(1622,708158225546280249926344769550),(1623,8701693505348492941553986485739551),(1624,12765664862997775114269),(1625,15168135343),(1626,508958441113649169),(1627,119852807888913),(1628,66800715464475091397607563),(1629,819738700904062999),(1630,86441664446142054620454934),(1631,413),(1632,68916815340722098231640220),(1633,432),(1634,91284893901607603404111910),(1635,1837523629790265410),(1636,122417759283954160312582210),(1637,11142049619143756603409),(1638,124259512172683),(1639,3800452647788931833870),(1640,1040432681274515591),(1641,846779546430840979),(1642,14630649949),(1643,1040455770481934478),(1644,123617129618052973334986786),(1645,119856431865872),(1646,770167216548470822),(1647,134702188167317),(1648,981870491076804751),(1649,981870488190181403),(1650,73148535320217816925634729),(1651,206716307021912),(1652,8043744286519219970071),(1653,1360181098864492558),(1654,119857237680263),(1655,53198971783200660266270860),(1656,6789122479188201242713),(1657,119859250946183),(1658,6863008500583537827867),(1659,986374640459890766),(1660,65288783485260751829147798),(1661,65890884810961178002194463),(1662,2028471238975574112137982964359174),(1663,66800826302568819349110920),(1664,65288783467241405047554195),(1665,13208332681419566997542),(1666,1094478076094881946),(1667,8412526040113757782044),(1668,98967590600816),(1669,8375646052318719328390),(1670,460566893770466156751975751816),(1671,6493974569610265067601),(1672,93698687838172068329078806),(1674,91276076326414622486913038),(1675,1026919682966642856),(1676,837755296490463263),(1677,544999332895187000),(1678,8966144542254990459048),(1679,28413114428670765200285710),(1680,85771570913311),(1681,8523413675636835025030),(1682,1072099598818845020645681741838),(1683,837748699420696607),(1684,99517682008208),(1685,102258474082319),(1686,79170072092719),(1687,1067477368581750952),(1688,10551960980964509982742),(1689,2564882454962610904430941080759843558422478879),(1690,1031448571965456556),(1691,61359479320016439129260172),(1692,9664315425),(1693,125903745327135),(1694,56220806644776541534543899),(1695,4421951574413119045384341448425486),(1696,539789009367884825252356939790),(1697,986399930166952070),(1698,508958441113640977),(1699,3357667741823001608209),(1701,981883686357368922),(1702,6641625096038660710431),(1703,85772107784223),(1704,1035889492785487943),(1705,10201276494),(1706,539798077787271459768419737622),(1707,101166680875153),(1708,981886981401468955),(1709,36225235868939462854279433069409853462),(1711,133606166577325),(1712,10469965917),(1713,10469744718),(1714,10469900381),(1716,810745250981224560),(1717,10200817681),(1718,10201727009),(1719,11142815284410213326886),(1720,8523413677286706536616),(1721,62128514596943),(1722,599217387022443343984284336184),(1724,1906776784074189905592131021692950),(1725,846777896626552977),(1727,8929075406574271570034),(1728,6126015639875689630828223567077416),(1729,7464226349788575595481029014847522),(1730,16308289566),(1731,113643491678320666631405649),(1732,36574286196926074264944721),(1733,981888633891168346),(1734,43524797890355115564720150),(1735,56220806419595459647758358),(1736,133606166454455),(1737,133603213631661),(1738,4665518766021869623972311095115921),(1739,1094495119531729050),(1740,8966158071747717816488),(1741,8486470663287348846742),(1743,508958440845598752),(1744,133605831155922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570184,get4 s2570184 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570184 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x366c3a180f71ab5 0xb742a3846712de 0x216c093828f1482 0x31e40db8b63159e) (w 0x5cc16b85328a8f 0x1d4651825f0336 0x3dc08f88b903c6 0x328c26b8d3282e7)) (q (w 0xc67980311626 0x5cc19c89cd03ea 0xd2c079833b051e 0x5d420b819082e7) (w 0x3cc0b985e30b52 0x122423e8a951242 0x2b3c42d812708ce 0xd2c63c81b716c6))) (q (q (w 0x5ce2a3839b074a 0x257c1dd8461017d 0x27dc1eb84d709f6 0x2c7c26a84cf0786) (w 0x1bc42f4832d1642 0xcec1d283a302e6 0x216c0938c790a8e 0x5ce0db8b63159e)) (q (w 0xb5e2f184c90b1d 0x15742c6844d1409 0x20d219cc4d7098e 0x112422a886f107a) (w 0xb5c19c84cb0786 0xde434d89170dd2 0xea4325864f0c92 0x1bc04881c50352)))) (q (q (q (w 0x35543e68b1b058a 0x47c07b8a311172 0xb5e1a78213066e 0x2dc19cc98311ad) (w 0x71420bc06f0182 0x8e414f824b0f9a 0xb140f38a3103ea 0x6a4327892d1172)) (q (w 0x24922a3cd550122 0x16a60a483630a3a 0xedc23e84ad0e29 0xde42d4819301e6) (w 0x145c0e2806f0752 0x151c1648c5b0f9a 0x192c324869b0dd2 0x78416280910352))) (q (q (w 0x47c08e88b91aaa 0xb5c1a781e901ee 0xa745c28d2c895b 0x2eac37a867b11ba) (w 0x22ac5f5454796c2 0x71403780c1120a 0x11f44a88a950a8e 0x8e4108823508ce)) (q (w 0xcdc6cd82e903ea 0xb5c1a784ad066a 0x49c42d81730423 0x5ce5678b63036e) (w 0x2ea4452885d0ed1 0x66216bc12709e2 0xe84033839700e2 0x27e41ff84d28333))))) (q (q (q (q (w 0x5643ab43a1808e 0x6a40d280830eba 0x151e1a58c70895b 0x2ec44ab80b71749) (w 0x5240b5805b00c2 0x285c11c839f071e 0x76c5208c1b0fba 0x2ec4f38c4b1b22)) (q (w 0x29ac61e833501ee 0x16a61738d930a8e 0x1bc608e811f03b5 0x6dc14785a902e5) (w 0x35d4603417396c6 0x1f361cb8a588b53 0x16a242dc4551ac9 0x1eaa2d4cc0709e2))) (q (q (w 0x21243fa88810096 0x27b444548ab9072 0x157422a8d629173 0x73c58648d78ab2) (w 0xa7414c80911a56 0x24960488afa9243 0x1e924abc9ed10ad 0x21ca4afcb991166)) (q (w 0x145c28e8d61178a 0x25bc645885892df 0x21524e6c88d0de6 0x35e441449e796d2) (w 0x15642ae89e708aa 0x273446284f113f3 0x23144fc49cd836e 0x47c07b89cc93f3)))) (q (q (q (w 0x27365b180bb023a 0x1ae453883e107a5 0x52c57085130f56 0x112407e88730292) (w 0x256c0d48b49034e 0x101437a86e911ba 0x24422a89250aba 0x1fd44418849036e)) (q (w 0x33f21e9c57d10b2 0x6a40d38c5b01fa 0x1b2c4ad88dd0dd2 0x354c04884550892) (w 0x135c27784d30786 0x1fd4440888d07a6 0x6dc09388391092 0x1884229867e87a7))) (q (q (w 0x1fb443c88550a4a 0x1aa235cc421108a 0x117442787d71076 0x1574354c6b908aa) (w 0x28c646286b98ab2 0x2a5653b821d12a1 0xe941d183a1017d 0x2e464c8bfa8743)) (q (w 0x2a344fb81c51aae 0x394070858709aa 0x11345d283a1066a 0x231400285590aba) (w 0x12454a8005013e 0x27e407c80fd1462 0x13c40db8127051e 0x5cc05d89cd07a6)))))) (q (q (q (q (q (w 0x14c0d343a196c6 0x367c42c43d3853e 0x19ec1e949f7911a 0x224474861f0c6a) (w 0x20dc19d89ec87a7 0x69c0fa8155066e 0x18d4354808907a6 0x231c4f780f901fa)) (q (w 0x6dc4fb89f911d2 0x2ce21e9c9cd02e6 0x134c3c88a770062 0xe841e984d7099e) (w 0x2d8c14780bb139a 0x7a467243a182e6 0x260c5bc829e87a7 0x92c134806300ba))) (q (q (w 0x187c33d8bfd17f6 0x22b40fa8239046a 0x7a40f3834f186a 0xe860b9828f0742) (w 0x2fe2354cb6910b1 0x218c425809108aa 0x255e4ab8858939b 0x25dc1c5846503c9)) (q (w 0x2ec44f1446585b2 0x298c0a4816b034a 0x3dc3788c211aae 0x1f741338c4692ef) (w 0x25dc5fa833103aa 0x363408e811f08ca 0x1bc45fa497781ee 0xe6c197832d0fba)))) (q (q (q (w 0x30845a5432d92ee 0x2acc2c3432f94c6 0x5ac03485b913d2 0x75416c8267065e) (w 0xcd41728337043a 0x16262bb85888b0f 0x1bc66848d9f18e5 0x298a4bbc8b91119)) (q (w 0x1bd446e81a70292 0x2444bb84550aba 0xcec1a585a912ae 0xe8405d832d0b0e) (w 0xcb60db8b6302e6 0x298c12e868903c5 0x278e16c86f10d13 0xcec1a586890b51))) (q (q (w 0x47c08e89e31482 0x2d8c0db80f7139a 0xcb40b985690742 0x14345304689851e) (w 0x13ec24883b514c6 0x1bc401884d30942 0x366c16c82e50442 0x6dc0938a41066e)) (q (w 0x2982286c28f0ad2 0x25dc49284051876 0xcec1a589570b52 0x6dc34480bb0a1a) (w 0x5cc2b483a116c6 0x22cc43b4173865a 0x34246038c23183e 0x2ed4459432d85b2))))) (q (q (q (q (w 0x14363b488cb0eca 0x308c60f8a3710ed 0x16a616c8d09180e 0x1a261c781c50751) (w 0x1a244f388c511ad 0x28c2462cd8d058a 0x30fc17289510092 0x3dc07c80fd066a)) (q (w 0xd3c0f581e7118a 0x5ce0db83a102e6 0x112420d8055131d 0x69c26983c30896) (w 0x24407b80f901fa 0x135c0db8d530d52 0x49c2d684ef09d2 0x13c444087f51092))) (q (q (w 0x5cc47486350d92 0x3f613385b881f3 0x5ce00580071849 0x21321d0c8bb0e3d) (w 0x6940488d2b02b2 0x310c26a44ef8352 0x164c1d046a9899e 0x24960e281948e3f)) (q (w 0x1f124a8c2c51b29 0x273607c87b91b3e 0x291c45d86110e65 0x1cce22a8593146e) (w 0x36124f1cd711729 0x3e43e287c90e66 0x2a9c4dc83a893cf 0x1c9c1e9860914ae)))) (q (q (q (w 0xcec1a185250e22 0x26544f68a471176 0x1ccc3e189e70f8e 0x6ec3e284550f92) (w 0x1edc09389cd035a 0x1ebc07c87b90f5a 0xac40ef49b981f2 0x24546c48556939b)) (q (w 0xb745c449e791d2 0x36c56949e99482 0x317c1b98371066a 0x8224fcc2e7187a) (w 0x186433282b104de 0x149450489ff03be 0xd0c33d873508ba 0x22ec46389ef068a))) (q (q (w 0x1f244ca89ed0c3e 0x49c18c88e50f8a 0x1f1c3df87ad0f6e 0x15f407c89b913f2) (w 0x334c10e81d68413 0x2e2419983710fba 0xea416182c51872 0x6ec6b5838f0e9a)) (q (w 0x1f040938209035a 0x28da093c9b901f2 0x1ebc3e287c9132a 0x27e43e381270f86) (w 0x1f1a093c0f91372 0xe3427889ed12fa 0xd2c1a78b890f92 0x26e407c81270676))))))) (q (q (q (q (q (q (w 0x31ac1ca81ba81f3 0x14dc15a8670824f 0x2b2409142098106 0x9a419a85eb0012) (w 0x31ac5fe8bfb05ba 0x8762b38bf5043a 0x1b8c3b582c90095 0x1d2410e81ed1aae)) (q (w 0x159c5fa81f50412 0x1de43b78781051e 0xd1607c87870eee 0x84660c86d90421) (w 0xa3c10e4345868a 0x19c60dd8d5701f2 0x9a402e8bbf1409 0x159c5fe858b17f6))) (q (q (w 0x19c436cc2c50426 0x6e40dd87491aae 0x3e41478345035a 0x19c614282c6868b) (w 0x1ebe0e187cd0751 0x2c1da8a870401 0x8062bc85670b8a 0x19cc69f82b51a81)) (q (w 0x19c43d78ba516c2 0x2a6a339c579051e 0x105416486730586 0x7b41448d5f0dc6) (w 0x7d40ea8bc70402 0x334446d856717ea 0x21e402587a68ce7 0x1ede41a88450fda)))) (q (q (q (w 0xcdc16481f50412 0x8260418657066a 0x2454083810d0d71 0x195e02488e91b1e) (w 0xea235cc6730689 0x2f1c1008289050a 0x236c2b38bf503aa 0x1ae40d6820199a2)) (q (w 0xe641d446b9868a 0xcdc08d86749373 0x334435c86758426 0x199c3dd4345868a) (w 0x22ac16486448ccf 0x20e46038d610f56 0xb3e16785f08c8b 0x1a540eec34703ba))) (q (q (w 0x18242ce859f1412 0x1cfc4f387270e42 0x1e2c2f789ed1176 0x1de43bb87870f12) (w 0x231a35cc7810ede 0x3dc4ac47bb974a 0x6540578149027a 0x34bc5fd49f98336)) (q (w 0x28161ca83971842 0x7d44968b610539 0xa3c69488ad0e26 0x5844394a31855e) (w 0x25bc28e81950de6 0x291c42c4a618a2e 0x2814668888d14c2 0x1962530c1c307a6))))) (q (q (q (q (w 0x1a3c34986611b02 0x30a43048231068e 0x19ec41a87ed1172 0x22ec3938ce70c3e) (w 0x2fec685813c8cc3 0x1a3e0378c99015e 0x22e65238bb313cd 0x22e24f5c11313d5)) (q (w 0x1984347819b0a2e 0x334417b80ef14c2 0xea45188d57055e 0x1ae40e1828f140a) (w 0xf4c18c80f90afa 0x33745c948b9868a 0x22e44568c2103ea 0xea41578a311aae))) (q (q (w 0x70c14783d3140a 0x3e42be83450d72 0x14b44f348b98632 0x8243a58765176a) (w 0x8246b089ee8413 0x235c3304209837a 0x15f407c831905ee 0x191437888bb0dd2)) (q (w 0xea416182af07a6 0x1ae445c8209038e 0xd1418c80f90afa 0x14943888d828c8b) (w 0x279c17b88bb0aa6 0x1e3c3cc8b991a0e 0x6cc3d387ab0f46 0xea415782c30c8a)))) (q (q (q (w 0x22e410481c707a6 0x3e42be83450d72 0x3dc6c746458632 0x27c05e466197ce) (w 0x231c5d8844d082a 0xe644c0828713de 0x8240e3828f0cc2 0x28241674209873a)) (q (w 0x18642ce85bf154e 0x1cd439086091472 0x22ec39f87110e4e 0x2e6450e85530a4a) (w 0x1e5c3c787a10f32 0x6cc3d387ab0f52 0x334432283790412 0x3e42be83450d72))) (q (q (w 0x29f2104c8b90632 0x20c5b743458236 0x101465746458372 0x366438d8d5f0efe) (w 0xad410885d1043a 0xa3c3a481b908be 0x2f1c2dd87870eee 0x29ec07c8aa90ee2)) (q (w 0x159c10484d70b5a 0x71436c821c8423 0x3e414782111aae 0x31c00d8b5c8423) (w 0x69c4ba829d049e 0x20c22f82b50c8a 0x1c442be83190372 0x19ec47486351176)))))) (q (q (q (q (q (w 0x155462d401b8c3e 0xea41578d830a9e 0x71463582f7072a 0x1c4400d87491aae) (w 0x1e2c27388bb0dd2 0x1dbc104821107a6 0x3e43c387770ef2 0x3dc645877a8037)) (q (w 0x14b402582c9066a 0x1e1c00d8d4f0ed6 0x1e043b787790eee 0x19d4100401b81f2) (w 0x20c4a140c799a2 0xd1405d84df0ed2 0xabc69488ad03ea 0x135c1478a050752))) (q (q (w 0x29c467d42018386 0x46c05d89f90082 0x301c1a680ef17b6 0x28141d488831072) (w 0xa3c06383d31aae 0x3bc17942118386 0x46c60981411956 0x1a44e385d0843b)) (q (w 0x644643871100ce 0x27ac2aa88bb0d1e 0x2234603821101de 0xabc10e80bb09be) (w 0x355c6688a050752 0x70c06383d30402 0x19ca100c4d7051e 0x31c66881ad0cea)))) (q (q (q (w 0x32d43b440c78036 0x50a108c88d1ac2 0xf541798045060e 0x46c60984d31956) (w 0x334410884df0176 0x6c10084d7037a 0x31e06383d30412 0x1eac455814b1621)) (q (w 0x129c37f421d9072 0x46c60984cf0282 0x1eac0d9821c85e7 0x71c17980bb09be) (w 0x135c00d8201018e 0xabc1d4401b8412 0x7d469e8920818f 0xcd419b81a70592))) (q (q (w 0x1bd407b867b11ba 0x174a100c55d1b1a 0x8262c9845f056a 0x1e1445d87110f0e) (w 0xd3607c878b0e92 0xcdc01880e51671 0x46c60984d3099e 0x198608d8d9a8a9f)) (q (w 0x1d943b487330eb1 0x6c3dd81b90ec6 0x117c64988588ce7 0x22343b481b90106) (w 0x178c33080bb09be 0xea416382791726 0x70c1478a41140a 0x1da44b78d448ceb))))) (q (q (q (q (w 0x46c05d84df111a 0x19d43fd81e119f2 0x70c33984d711b6 0x80233ac01b069a) (w 0x19d40de8b61174a 0xcdc01882208403 0x2ec08d822189a6 0x290416488ab09be)) (q (w 0x8e406546b989ae 0x46c267833708fa 0x2ec26f821c8197 0x80426b86b90196) (w 0xd341478675037a 0x9e45c940cb8036 0x80650283a9058e 0x6f433384df0421))) (q (q (w 0x1da412586448423 0x79c26f8bfd043b 0x8440e182010176 0x19ec33984d70a9e) (w 0x15a4474861f0c6a 0x6c1a6828f0196 0x8065b0829a8197 0x84652082dd18d5)) (q (w 0x19641d985bf1415 0x17d42fb83470d26 0x299439388b30742 0xd1e45d87110b26) (w 0x2aa46a187cb0ee1 0x1dfc26b85ad1866 0xea41bc883d068e 0x7141088227058a)))) (q (q (q (w 0x1dbc3c083191aae 0x187c31b873f0ef2 0x8463c3878b0f0a 0x1dac02588ef1a61) (w 0x1de43b787811a9e 0x1d1c2dd8bfa868f 0x17bc51b860b09ce 0x1e1c2b487890b26)) (q (w 0x18d41a38d570422 0x23a438887270e6a 0x1ddc3c587851176 0xa3c3c0876f0ef2) (w 0x846065801b01f2 0xb746108d350e85 0x261c20b43479482 0x1fec01f82c5190e))) (q (q (w 0x355c0e388db068e 0xece2c98954869b 0x22aa1a6c28f0699 0x2a3220bc7ab0366) (w 0x5b64f7865702da 0x1e943d387330f35 0x2ec20b816d0366 0xa242d985e30cc2)) (q (w 0xb2416183a904f6 0xd3446d8a41068e 0xa3c00d80cb038e 0xb144dc416d8422) (w 0x34da32bc1e903ce 0xa1c4c0841517de 0x2ec26f816c850f 0xa242d985e30cc2)))))))) (q (q (q (q (q (q (q (w 0xb0c20b83a904f6 0x195c52083470592 0x71c00d828f069a 0x22b20b6c0cb0422) (w 0x6421a3ca4117d2 0x2ff4134805d00ce 0x2ff2330c39501de 0xd1c01f82c51a1a)) (q (w 0x15a40e38d570cc2 0x34ac5b883668cc3 0x19ec31b829b0122 0xabc5c9861f0496) (w 0xd1c16483050752 0x15a433086571482 0xa3c10881c702da 0x1e9200dc0cb0036))) (q (q (w 0x1fa442188750096 0x12c3d140cb9066 0x2ddc2b587e31082 0x2ea0b6c2c90e86) (w 0x84626b84df0a9e 0x1cda07dc01b01f5 0x245c496828f0ce2 0x70c1d482af0e26)) (q (w 0x3e43b683d314ae 0x1bda1a3c01b01f6 0x1a3c0c8819b1666 0x2e2407789eb03ca) (w 0xea466883471aae 0x1db414781c314ae 0x3ec1e9801b01f2 0x14b41c18c60868f)))) (q (q (q (w 0x3ec3e383470f1a 0x1d3207dc01b0f6a 0x1c443e28209069a 0x3e43b687c91176) (w 0xd1e00d80fb0f86 0xea439c82870f79 0x290446d82c30592 0x8243a6865713d2)) (q (w 0x1ba4388863711ea 0x1f143e488bb0c3e 0x1db414783470f1a 0x3ec3e187b501f2) (w 0x84451b42878036 0xa3c3e489950f8a 0xa1c3e380f90eda 0x6e00d80fb0f86))) (q (q (w 0x6c1a7856713c5 0xa74009803481f7 0x77c0fc82b30466 0x196c35585f70c76) (w 0x13b41048a650c16 0x1c44393867b09ce 0x22ec30f89290742 0x1e1c07d87850b26)) (q (w 0x1de43b787810676 0xd2c635826b0f16 0x3e400d8351069e 0x282416789fe8027) (w 0x1cd42f78a1d0c32 0xd639f87211176 0x3ee0ef89ff1991 0x167c07d837d0069))))) (q (q (q (q (w 0x1c9c39a860b0b26 0x27b445d84e709da 0x4c3c485ef0f0e 0x1de43b787810676) (w 0xd2c635826b0f16 0x6c1a88777069e 0x8243e4401381f2 0xd607c878a8037)) (q (w 0x1ba446b8d6513dd 0xfa443741f99176 0x1fb443c888b0f4e 0x30e410e4211908a) (w 0x58c3ee83a906ea 0x220c1a8838f0386 0x8ce6b08c14843b 0x1ba431a867b043a))) (q (q (w 0x1bcc45d88e90c3e 0x4c4bc8cd1111a 0x1da2143c03506a2 0xcdc61c81f51996) (w 0xabc3fd81171482 0x70c10e83a90de6 0xa3c1a88979071e 0x18d433d82331106)) (q (w 0x22ec474861f0dd2 0x4c01a8287111a 0x30e43ee86f2806b 0x1da41c7868919a2) (w 0xd444bc88830f56 0x8ce4a88688843b 0x87444187ab0ed2 0x6cc0dc878b06a2)))) (q (q (q (w 0x4c07c828f006a 0xdcc0af8770806b 0x8761738c3d0fba 0x1914656824b186d) (w 0x792143c08310ba 0x31ac6078333005a 0x1a246ab8c39189a 0xe3c3c182870e92)) (q (w 0x11bc239815c850f 0x4408f808903e6 0x25d44ac85dd0bbe 0xccc07b82c91636) (w 0xa1c0f38213189a 0x1de43c1876f06b6 0x18d445d86e902ee 0x1c8430f867b11d2))) (q (q (w 0xe3c10e87890e7e 0x27d407c87870026 0xe3c10e87890bde 0x4a0aec0f90026) (w 0x1ba462d41f39b22 0x8763b5852d1176 0x57607c803502ba 0x1c4410482330e91)) (q (w 0x1e0c009828f1176 0x8ce07c87870f0a 0x3e401a815d043a 0x974584877082bb) (w 0xe1450e421d93ea 0x3ec10e876b0a5a 0x1cd453d860b0b3e 0x135c27384ed0e4e)))))) (q (q (q (q (q (w 0x17bc4f688bb084a 0x1e0401a81f30f12 0x9ac19d87790ede 0xd2c1a78c6b071a) (w 0x3e43c3801302ba 0x1e242f788d081f7 0x1e142c981f392fa 0x31ac1c6878701f6)) (q (w 0x57419d834b069e 0x3ee07c80350026 0xccc3ee802d193d 0xea46ab8c39189a) (w 0x29ec10e415d871e 0x27b42128c6b09ae 0x57419d834b069e 0x1e0c6c887890bde))) (q (q (w 0xe3c0d681b90e92 0x7cc635415d9a9e 0x8cc19d834b069e 0x1e1c0ae87850b26) (w 0x3e407d8d4f071e 0x275a07dc0350026 0x321a0aec25b02c6 0x25e41c781f393ea)) (q (w 0x161c3ad421d86a2 0x3dc22f84df038e 0x25644fd89ef0752 0x8446108289050a) (w 0x5ac2dc85b51762 0x99c197814900d2 0x364410e8465190e 0x3ec1a88cd112f2)))) (q (q (q (w 0x2312108c013006a 0x3dc08d80bb09be 0x8440f381eb189a 0x3ec1a880350026) (w 0x1ba455888168423 0x242414d42339176 0xa1e3d18d06850b 0x231c286845f1ac9)) (q (w 0xb3e45d872713de 0x1d6c43189030f39 0x292a197c2cf09be 0xd1e1dd840f138a) (w 0x3dc50b814912b1 0x25e461e88e3190e 0x974163434d86a2 0x70c1d443679726))) (q (q (w 0x135c11043d3871e 0xf4c19782cf0236 0x8862b4835106ce 0x1fec5fe8267190d) (w 0x25e411082cf83ce 0x8441a6856906a2 0xa3c009803501f6 0x45c01b8cf08443)) (q (w 0xe3c6ab81f3065a 0x7ce0e3835112f2 0x135c26f82f3152d 0x307c19688770bba) (w 0x25e41618c3916fe 0xb6416481c706a2 0xe341b48bfc85e7 0xd440f982f30752))))) (q (q (q (q (w 0xd4452081c70ad2 0x1c9c3908221059e 0xd444bc88bb0e7e 0x4c07d834d0ad2) (w 0x7ce01a8211051e 0x35ea108c979059d 0x18405b4221871a 0xf4c50b8d2100b6)) (q (w 0x36445498c1b0472 0x29ac61e897903aa 0x872167c1ad06a2 0xd9a10ec35119a2) (w 0xf4c10e85690422 0x7cc1678351037a 0xbce147801301f6 0x92405d85910c51))) (q (q (w 0x84c162803f0236 0x11943938d07189a 0x1e8c5cc8cd11176 0xb3c0d9821d12f2) (w 0xbcc110828f006a 0x3ec1a881f3035a 0x1c44500421d8026 0x155445d85930d12)) (q (w 0x16a468488770f46 0x88452082d91846 0x8441478013035a 0xb3c179821d0ad2) (w 0x3ec1a881f30366 0xd6009828f006a 0x3ee3b4849f1119 0x1ab413386f706e9)))) (q (q (q (w 0x17443e185bb19a2 0x117c45d87110412 0x25e43e28c490f92 0x1db41a8874d18be) (w 0x7ce01a801301f2 0x2e245208cd108c9 0x25e41d482c51872 0x1f040e3822118be)) (q (w 0xd43b681f306a2 0x4e14780f90026 0x27bc463852d1791 0xd3c0f18d1c806b) (w 0xfec02340f98fce 0x1ad2023c0b7017a 0x7ce35786f30e3e 0x326a104c28b1931))) (q (q (w 0xe446694211839a 0xa2e15d8944843b 0x35a215dc3191975 0x21dc60142cf858a) (w 0xc662a48b6485e7 0x303a196c5411a61 0x14fc4fe434d81ba 0xe460028b5886cf)) (q (w 0x24fa1fdc53b10b9 0x15c42e044258a96 0x127e0e8891288cb 0x322a2a0c53b0fc9) (w 0x6cc02545498a7e 0x152e0e889ce8097 0x2fda2a7c54d16d1 0x14ec68f453d8a7a))))))) (q (q (q (q (q (q (w 0x16a60f38c7a8b0f 0x6722a6c54d0c8d 0x14ec41e419d8a86 0xfa629d83e88a87) (w 0x26da2e0c53f1295 0x6cc2c3453b8a76 0x11b62a2846c8b0f 0xfa21e3c53f078d)) (q (w 0x117c28643e98366 0x28540158ab28a1b 0x9fe13f8c6c8a7f 0x151619a87311b35) (w 0x1f0a30fc1670d8d 0x404501462997e2 0x18ee1cb8c068203 0x19161c6838b180d))) (q (q (w 0x191e1c6838b17b9 0xea232bc38f15d1 0xa245fe4661872a 0x19ce10c8bf48ccf) (w 0x1cba33ac4df1055 0x2e9411988c70386 0x27b45ff4233835a 0x98c5fe468f8742)) (q (w 0x28944af4693871a 0x1e9a357c8bb0e4e 0x1ae63c387c50202 0x25da36cc379153d) (w 0x7143d2468f8d1e 0x1bde4638a251196 0x1e143d281010f85 0x20d238dc8611066)))) (q (q (q (w 0x1f2235cc8630d72 0x1e2c41c87ab0202 0x6b437b410190ce 0x1c861ca8d088def) (w 0x762c0801d1545 0x1cbe44282b50ec5 0x1d22398c3c313b9 0x173239bc4f108be)) (q (w 0x225c30585d31322 0x2d6a39cc593112a 0x1214287475b83d2 0xe0c0a583628f83) (w 0xd3c15e84428f97 0x1d3440087b88fcb 0x27644ad885e8fcf 0x2eac5d28d550dd2))) (q (q (w 0x2e940ac89388ff7 0x1fec41a88a510de 0x135c50347e78fce 0x1d6e1a7875a8ff7) (w 0x1f0a400c0130145 0x205e3e287c9146e 0x41c29380810c59 0xcb429e81a7021a)) (q (w 0x1f243b484dd0296 0x212444088390f56 0x1c6a040c8670fea 0xcb635c81010e3e) (w 0x149e44684df10c5 0xea233ac6751071 0x137c40b482b858a 0x20f63e487c7132a))))) (q (q (q (q (w 0x210e1cf83a71815 0x1a4c1318b930751 0x1a4e40088430ad2 0x1a4c1d1839b1815) (w 0x36c64346939002 0x31ba421c3730fba 0x82c421838b071a 0xb9c4718a6b187a)) (q (w 0x200434982e7191e 0xb9416c8b8285cf 0xb6610c83330886 0xe6c5f182551949) (w 0x172c2ba82d90746 0x1d2216cc80105ce 0x2e9446381b71ad6 0x79441e81170b5a))) (q (q (w 0x3744568b9304ca 0xb6440082c10662 0x2ff2173c0bb0ad2 0xae419b86938542) (w 0xb9e17385691002 0xb9c349c6930665 0xb9e2b488010572 0x1d264728c2d102d)) (q (w 0xa8419b811f1635 0x1a4c2b48b9304ca 0x200415c856905ce 0x1d844bd89ac85cf) (w 0x34243a185930e26 0xabc16e82f3180e 0xbce15e82c10572 0x6e406d805b001d)))) (q (q (q (w 0x6f440b81950336 0xc5446385570a2e 0x119c2f48ba50bda 0x23a436d8915097a) (w 0xb041d3869381ee 0x2ff46108217066a 0xb9c17983330542 0x137c40082bd0572)) (q (w 0x165c4ff48178176 0x136426e80fb0ba6 0x117c389869312f6 0x212444688890ed2) (w 0x308417b88170fea 0xccc10b82a117fa 0xabc05d82f3066a 0xaf416082b9074e))) (q (q (w 0x160207dc2e71002 0x26fc45088a51146 0x25bc2cbc929118e 0x157c5d28d6d13f6) (w 0x7540fa82a117fa 0x2dac6098c4b0666 0xb0417380fb05e6 0x358207dc8010572)) (q (w 0x14f4150c5ad0386 0x8cc44687690a6e 0x2ec0d688e9122a 0x22a428688c685cf) (w 0x9ac49342f39252 0x166c2cc85250686 0x10840e187871a12 0xd437b82f30b06)))))) (q (q (q (q (q (w 0xf0c34788c713de 0xcdc26a84d703ea 0x2c6c07282db1956 0x1d6c1028a6d190e) (w 0xb9c49489bf0ad2 0x200407d83a9035a 0x29b40ec42db85b2 0x223417984d71956)) (q (w 0x6b4400820505b6 0x3ec1d482e70ad2 0x14362d686ae85b7 0xf0c26984d703f1) (w 0xcc449489bf0b06 0x164c28683f303ea 0x1d2420b80cb0f6e 0xb2416d81c5038e))) (q (q (w 0x3ec1d481ad1002 0xa844fd40cb85b2 0x312c5368c868543 0x200410282e705b7) (w 0x32c2b480fb0752 0x1ae42868100882f 0x2a342ac86f511ba 0x16b409180df01b6)) (q (w 0x105c0e281c705b6 0xb642b480cb066a 0xea40d68801040a 0xa8446340cb81f6) (w 0x1ac15442a188be 0x133c2f18a6c85b7 0xcc40d688c709ae 0x2e941d487f305ce)))) (q (q (q (w 0x32c10282e903b2 0xea2173c80101f6 0x1da2119c0fb0466 0x6b4119888d0542) (w 0x16da119c0fb0752 0x165c472855f1646 0x5944bf42a1918e 0x1f2406288730663)) (q (w 0x321c5d282a11072 0x8cc6098c4b0392 0xcd419980f703ea 0x200410282d905ce) (w 0x32c07d83a9035a 0xa2c0b68b888393 0x5b617482dd03b2 0x1c6c08088b30d71))) (q (q (w 0x1bd437688dd1152 0x36c2f68a8d0ab2 0x16b40918c9701be 0x82c0b68335038e) (w 0x32c0e481c507e6 0x3ec10283a9035a 0x321a080c80105b2 0x404625812395be)) (q (w 0x7141f9820b02da 0x8140d680cb0392 0xb6440080fb0752 0xe5c1ca8b868197) (w 0xbcc1cb872081f7 0x1d6c05d84df065e 0x18d407d80808203 0x22ec47486e905e6))))) (q (q (q (q (w 0xe740808883111a 0x1d845c340818eb6 0x6f40dc8397072a 0xb643ad8081107a) (w 0x2ec40080cb073a 0x2ec26f87ba8103 0x5b62dd89068203 0x321c5c3820b0fe5)) (q (w 0x358446d8397072a 0x117c3dd89fb0b5a 0x404441888d0ed2 0x32c1ce8081040a) (w 0x34ec5c341019002 0x1fcc0e4c20b14ae 0xe5c1ca88db190e 0x20408081bd1ada))) (q (q (w 0x2004065839d040a 0x321c541876a8103 0x29b428b852d1752 0x1db439b89fb0926) (w 0xbcc26b84f1068a 0x15a43ad839f040a 0x32c1ce80810616 0x2e1a080c80105b2)) (q (w 0xc143db8233872e 0x29b46438c4b0592 0x814080887b0f8a 0x1d6c0658081073a) (w 0x4062b4880105b2 0x117c4fd80fb1ac1 0x404441888d0ed2 0xe7416c88010eb6)))) (q (q (q (w 0xba462540fb8196 0xaa44f88bba8203 0x18dc2a142a198d2 0x1dfc249876c85cf) (w 0x231c26b84f1068a 0x1fcc1058ba5073e 0x4041028c870542 0x32c1ce808101f6)) (q (w 0xb9c37542f39002 0x1da43e483fb0dea 0xbcc439888d1072 0x3ec0808c870542) (w 0xe74102837905b2 0x3ee06580811002 0xe5408d81c9066d 0x3ec0de8d6d072e))) (q (q (w 0x32c1ce88010102 0x231c02e8d0e8103 0x1bc207dc0950552 0x137c0fc8397072a) (w 0xb9e2b48a6c8393 0x321c0898d010669 0x1e2c4fb84d705ce 0x20e441e8cfb1282)) (q (w 0xe7c16c875b0392 0x2004065839d040a 0x8cc0fc41c98176 0x321c64b857b0626) (w 0x82c102839f01f6 0x2ec26f839d07e6 0x200406580810392 0x1e2c46d812281f7))))))))) (q (q (q (q (q (q (q (q (w 0x20e43e48cfb1282 0xb6405d81c901f6 0x2004065839d040a 0xc142a240fb8102) (w 0x2b7c643811d1896 0x321451b8d088247 0x81409141c9983e 0xe7404080fb0247)) (q (w 0x7e616c88010196 0x11345c484931a95 0x17402380bd150e 0xa2c04a82a10552) (w 0x82c0fc8101190e 0x8141cf80fb07e6 0x20440080cb073a 0x1e5c63b87da81f7))) (q (q (w 0x11841de87af151e 0x1ac02e8041017a 0xaa4125898700ce 0xde41458095024e) (w 0x6cc0db839f073a 0x49c4f581c883f3 0x1e9451b87a6824f 0x321c09383971732)) (q (w 0x20f40db81b303f2 0x204065839d040a 0x200416c875b01f6 0x18ea093c0bb09be) (w 0x6cc3c587ab13d6 0x2b7c41e8c87036e 0x81416c875b024e 0x20440080cb073a)))) (q (q (q (w 0x1ee2093c0bb01f6 0x7e43e187c50e66 0x6ea0e4c0bb09be 0x236c2bd83130466) (w 0x1f22119c39d192e 0x8cc64381f90392 0xb6409383f30416 0x2004065839d040a)) (q (w 0x48a07dc0fb0102 0x5643ed4123873a 0x2a1c5c48b771a96 0xaa4125805d008e) (w 0x321c14580950542 0xfcc10581230202 0xe7c102808101f6 0x20040658379073a))) (q (q (w 0x46c3f3408185b2 0x144c4b28bb107ba 0x17141da84370b4e 0x1940c885b5037a) (w 0x99403f805900c2 0x3dc16c8c8716f6 0xae41d382af0fca 0x2e0c183839d0582)) (q (w 0x110c59580dd0aea 0x200410c85cb0666 0x2d9c61440958102 0x1bbc4bd88d3176a) (w 0x2adc3b440cb8aba 0x22a457980cb111a 0x2e942ae85910dda 0x35b42d680bb12ca))))) (q (q (q (q (w 0x254668811f005e 0x2e0c16e82c1055e 0x110c59580dd0aea 0x200410c85cb0666) (w 0xcec34740818102 0x25604083510b5a 0x27c4104866f0069 0xa2c12b89071ada)) (q (w 0x3e43f9832b0a8e 0xe6c1d283a30696 0x1eea01ac3510b5a 0x2041a885ad1ada) (w 0x328c0dd832c8197 0x120c24580e301b2 0x23a42f686350bd2 0xba406585ad1a36))) (q (q (w 0x200405d8095006a 0xd441d2833b05b2 0x2d3a01ac0810736 0x229439387890b26) (w 0x1a3c45d84f11142 0x32e0eb8bfc812b 0x2041a8833b0129 0x2e946b68596812b)) (q (w 0x2e542a3855f0516 0x3e43f981f50656 0x2041a883a31002 0x12ac35440fb812a) (w 0x2aa4174811d0bd2 0x25407d81018912 0xd60408351006a 0x16e420286d712ad)))) (q (q (q (w 0x15a405d85ad04b2 0x25644488e90d92 0x78c03881650cdd 0x3ec08e894e81f7) (w 0x135c16b89fb1ac2 0x1da422f88f1037e 0x301c446839b074a 0xd443c5834f0696)) (q (w 0x3ee45d86e90102 0x1e2c4fb81b70e91 0xaa413e80468237 0x6dc2498872808f) (w 0x354c3a4848708aa 0x1bcc08e811b1642 0x200404a80fb0516 0xd3c1a58c070676))) (q (q (w 0x223404083510f16 0x115418c4095806a 0x11c03f885901f7 0x1ba436488f10ed2) (w 0x2ec2d688bb11d2 0x1f22023c8890f16 0xa8412b887302fa 0xd2c60383a301f2)) (q (w 0x1da40df8653069e 0xd2c60380470f16 0xe941a8834f111a 0x40407c828b0746) (w 0x20e46038095008e 0xb644008035111a 0xd441d283a30696 0x231a01ac081069e)))))) (q (q (q (q (q (w 0x231a023cd6d0b5a 0x2f0402384d309ae 0x25c5d28d6d0056 0x20041d182170556) (w 0xd60408351006a 0x19cc153825917c5 0xe8c40080350432 0x2b0a01ac081069e)) (q (w 0x28dc5e585d308ba 0x1c442c98895112e 0x11e49489bf1176 0x4f2040c9f503b1) (w 0x2ea04ac0eb0382 0x3e626b84df099e 0x2152080c09110a5 0xabc0b6411b8122))) (q (q (w 0x48e1328ccc823f 0x4f2093c1c10321 0x17820b6c1411332 0x29b20bec1d103a6) (w 0x1b8a0dfc2651726 0x7260ed81e503b2 0x1d720fcc3e30b05 0x38c2f54205996e)) (q (w 0x12a438a420b81c2 0x8663f58532842f 0x155c453841b0ea1 0x1ba437085f70bea) (w 0x22ec39f88c10742 0x11cc23542338a3a 0xa86002853e8517 0x2ad216bc4c90a29)))) (q (q (q (w 0x1f2c41442d98b12 0x143a173c7b90f36 0xaec55f42e9882a 0xbce45e8c648577) (w 0x1fac52189c91389 0xc4e272877a8617 0x2fd2065c1e30195 0x32a0eac1d503c2)) (q (w 0x2cdc49540cb83b6 0x3ce06c80f28633 0x3d2195c2090b69 0xcb609f8145061a) (w 0xcbe015802709a5 0xcce34f81590a05 0x314219ac3411629 0x14ca19bc69f1236))) (q (q (w 0x19021a2c3b5076e 0x8621a5c69f03fe 0x8663fe8567086e 0x1a7c22b891d0d81) (w 0x1406e8a22869f 0xe0c0a78336874f 0xf3c1018966829f 0x1ccc2e084e71186)) (q (w 0x1f0c3dc87ad0f66 0x14040ad87c50f7e 0x1c5423383330a06 0x1b841a28517006a) (w 0x26fc47489150e7e 0x56e34f82191252 0x1c5423383330f91 0x145c39f86e102b6))))) (q (q (q (q (w 0x56e34f8219068a 0x27fc30d82fd0c15 0x158c2c082291586 0x174c273867f0cba) (w 0x11543998a130b82 0x1c4439389bf08a2 0x22ec494894d122a 0x175c28b873f11d2)) (q (w 0x21343ef8869107e 0x21bc10c886d0b26 0x56e34f815b10e6 0x1522114c69b0a85) (w 0x27ea1e7c1b701fe 0x115443743dd8d3e 0x11c42a43f3909a 0xcec19f83a9055e))) (q (q (w 0xcdc1bc83810466 0x1a7c0ac87d71076 0x21643dc8853102a 0x8cc34c81aa808f) (w 0xdf41c08409087e 0x20840ac85430da6 0x21e43f68845110a 0x11c52387c5111a)) (q (w 0x18d439f86e10d36 0x1a7c47489150aae 0x2134523886e808f 0x13ec01a81c3008e) (w 0xd1410c869f09ae 0x145c0ad84a90a6a 0x56e1eb88f2808f 0x8ce34f8ba913dd)))) (q (q (q (w 0x133c58e80dd0bd5 0x3ac08a813e866f 0x1ee422a87c487af 0x20940a681ae87f7) (w 0x1a7c3c587ab0f92 0x1e6c50687b88813 0x106e048834a882f 0x110e3b181ff0ea9)) (q (w 0x2be2230c45712e5 0x1a7c230446b9952 0x11ce10d8aec88c3 0x23e2241c15f03b5) (w 0x86c2c7450d87b6 0x75c1b8453787b6 0x120a29ec8fb02be 0x58c29e448382c6))) (q (q (w 0x12a408c84fa8a7b 0x118229fca3f09aa 0xd5c1e944618372 0x98613081d68a87) (w 0x196c2df867d056d 0x11442e685d3154a 0x1c444df84e709da 0x22ec4948a470372)) (q (w 0x20bc40887b50926 0x164c22a828f104e 0x157c01a869f106a 0xd1410c830b1066) (w 0x20e441488310a2e 0x85a2a2c69f008e 0xac44d742178946 0x291c1d9873909ce))))))) (q (q (q (q (q (q (w 0x14cc20c883508aa 0x1c9c4df85c1042e 0x22ec49489150e22 0x20cc009881111d2) (w 0x151405183450432 0x20a441788271072 0x1a7c02385170fa6 0x10dc21589528a8b)) (q (w 0x151c10b85328a8f 0x15ee2a283450432 0x1c6401284c70279 0x1c542f4853f09f6) (w 0x61429e850308ce 0x145c1b9814902fe 0x5fe34f8217071e 0x150c05c82af0401))) (q (q (w 0x14fc27d80250386 0x178c3a18715142a 0xc2c61d85b50496 0x10e421b8431042e) (w 0x27d447d82e10856 0x1b84496817f071e 0x1a7c051873f0e26 0x8641a282170a66)) (q (w 0x28e2bd85350a8a 0x5fe1de83bf0a65 0x80625184af194d 0x2082051c17f0145) (w 0x1f120bfc88503fe 0xef644288210836 0x7fc048889f0b01 0x151c2da88030496)))) (q (q (q (w 0x157c29984370856 0x1ef443682170b26 0xd1410c886f0616 0x20b4426886b10e6) (w 0x8660518819008e 0x14cc2a380131005 0x28c41682190402 0x642009c69f008e)) (q (w 0x1a7c2ca40478256 0x8065d988588147 0x8661b189a3153d 0x692185c69f1541) (w 0x1a7c0d441a58d3e 0xefe34f84ba8353 0x156220dc69f0ab9 0x1a7c0d344398d3e))) (q (q (w 0x6ae34f81aa834f 0x140225dc69f0a09 0x1a7c2ad44c78d3e 0x140634f855689f7) (w 0x130225fc69f097d 0x1a7c25e44c18d3e 0x111e34f8446897b 0x1112224c69f0891)) (q (w 0x1a7c22544458d3e 0x140e34f89748897 0x27b2282c69f13dd 0x1a7c50145338d3e) (w 0x14f634f88b08a6b 0x28f229fc69f0d4d 0x1a7c34245458d3e 0x155e34f88c08a8f))))) (q (q (q (q (w 0x1cfa2acc69f1251 0x1a7c474455b8d3e 0x15ee34f87128abb 0x29422c4c69f0e01) (w 0x1a7c51d45958d3e 0x166e34f89588b2f 0x29ca2dbc69f149d 0x1a7c46345cb8d3e)) (q (w 0x190634f8a368c77 0x23d20d7c69f035d 0x1a7c51646538d3e 0x19be34f86fc8cbb) (w 0x2c12339c69f1221 0x1a7c5a046858d3e 0x11d634f84748d1f 0x14aa349c69f199d))) (q (q (w 0x1a7c14a452b8d3e 0x1a6634f87da852b 0x3492353c69f18b5 0x1a7c3ff46af8d3e) (w 0x1b0634f8c048d73 0x1c7a142c69f0509 0x1a7c39946d38d3e 0x190e34f86428dc3)) (q (w 0x12b20f9c69f03e5 0x1a7c5ba44ad8d3e 0xe8634f83a08ddb 0x2892277c69f09dd) (w 0x1a7c01a46ef8d3e 0x1bc634f8d9e806b 0x28821d9c69f0765 0x1a7c65e46f78d3e)))) (q (q (q (w 0x1bf636d84be8d3f 0xaee63e82bb0f65 0x1ee2380c9370981 0x10964258815084a) (w 0x131a389c0290445 0x2140d4471b880a 0xa8601382a08e3f 0x13ea390c7310891)) (q (w 0x30342244731916e 0x1cde04888568e67 0x1c4427d84270ba1 0x1f1a213c45b0dd2) (w 0x244224473f8e6e 0x113c28d84fa8e93 0x1d6e0a581a68ea3 0x111c66380550c59))) (q (q (w 0x2b6c42b476189f6 0x1ede56e81a88f5f 0x115432486e90835 0x33c4c747bb8d3e) (w 0x8ac14c47db892e 0x1f964ae84fa8533 0x1e4600287911641 0x1f9e2ae89150a01)) (q (w 0x26cc5ee47fd89be 0x1ffe1cb8395030e 0x157431a87370355 0x20060a487c701ee) (w 0x2f72401c9e10ecd 0x3bc05b8d57058a 0x203240bc1290256 0x18403388031002)))))) (q (q (q (q (q (w 0x200e1aa8bdc9003 0x226416182c5028e 0x205c05c80b70336 0x35cc42b482790fe) (w 0xbd46508316907b 0x135c41e887102ce 0x222c5ee8355028e 0x60403a87ff058a)) (q (w 0xd5c401483f8f52 0x1d441f83a91007 0x45c01087ff104e 0x36c40086b1004e) (w 0x1ffe3d487670f12 0x144138c2710a95 0xd8c1b284bb0c3a 0x18dc36f894d0356))) (q (q (w 0x1bd437486eb11ba 0x21c40ac851d0a02 0xfdc27c84a10a22 0x2fc226814709ae) (w 0x45c01081191046 0x3dc423887d0022 0x14400c8270822f 0xd8c1b284bb0c3a)) (q (w 0x18dc36f894d0356 0x1bd437486eb11ba 0x56428e85010e76 0x208c288886510e2) (w 0x37c08a844d09ae 0x1ac405f81470226 0x2f741138117007e 0xde41ca8189031e)))) (q (q (q (w 0x21f434483a9106e 0x200c03780f7108e 0x24402b405180ea 0x135c457886510ae) (w 0x20344458bdd17b6 0xabc16082c5015e 0x1d403b880300a2 0x1463d487c710fe)) (q (w 0xe545ee82c519dd 0x14440b8191072e 0x22640a340518f52 0x260c2da41138326) (w 0x1ac40318338822f 0x21fc060811301a6 0x18d42ae40d3804e 0x56419cc1ab04e3))) (q (q (w 0x1ac406f851110e2 0xfc0698059031e 0xea441b839517ba 0x9c03f80f70d12) (w 0x3bc55e40d39006 0x34c05482c517ba 0xe5c0238d5681a7 0x1ffc02880d300ea)) (q (w 0x6cc3c487670f52 0x6b43e381b70372 0x24143fe8864808f 0x30422684310782) (w 0x145c2588135111e 0xe5c6ab81970322 0x14643f82c300ea 0x2a3c445883d10e1))))) (q (q (q (q (w 0x30426b83f711aa 0x2f74162803f028a 0x200c43f80f101de 0xfc6bf40d380a2) (w 0x200c069813d0322 0x20ac5ee40d380a2 0x200c077818906cb 0x2bc3308bdc8e77)) (q (w 0x34c39d813d007e 0x1d9c3d480511006 0x6b43e381b90366 0x2bc09e4051808e) (w 0x34e0c381810752 0x145c0c0ca4710ad 0x135c5ee83950336 0x222c09e8141007e))) (q (q (w 0x3bc1b246619006 0x200c06986610306 0xf2c0ff88c881a7 0x163426f888717fe) (w 0xa4406886510ae 0x1ac404b832f0056 0x2dc060806109b6 0xcec09a80eb0272)) (q (w 0x3021b2c88f1116 0x602330c13f1132 0x4ec267886509be 0x66c28b8b910cc2) (w 0x222c447882306ca 0x1d41cb8d5706a2 0x21fc06981e70586 0x6066278bdc81a7)))) (q (q (q (w 0x6cc3b380d30f51 0x14402381ad0372 0x6dc3e340478f8e 0x11e02380518f12) (w 0x3112069c0b10335 0x245f943518b3a 0x64c09b80c086cb 0x1ffe0f485a68e77)) (q (w 0x115420d895d0891 0x205e27884389003 0x237a413c2b51135 0x11bc051482b804e) (w 0x1b2c46e81a6907b 0x20fe5cf8a848d97 0x258a421c2d30651 0x1b2c223484991be))) (q (q (w 0x212e28b84fa8d97 0x53a42ec97b0af5 0x1b6c260414f8a46 0x218659f855a90bf) (w 0x6ba435c0910355 0x147421c4887829a 0x225e1c78374912b 0x9541c682b91719)) (q (w 0x90403f873284ab 0x1cce1078b07055a 0x1c4e1548713054d 0xbc2112c0290449) (w 0x117c27d489b81ca 0x228622a841a913f 0x128c28480e30919 0x136426e86b28a13)))))))) (q (q (q (q (q (q (w 0x121c24282f09157 0x22c629683dc915b 0xf2c37ec6fd0ab9 0x22ee2f7865c9173) (w 0x22f60af81630d69 0x208c3e3804711ed 0x21bc0ac88349183 0x231648f8cc29187)) (q (w 0x165a463c5ef0bb9 0x248c3e548c985a6 0x130424a84789197 0x10a452f48d1897e) (w 0x2356048809c91a7 0x56a46bc1c11799 0x8d446f415b876a 0x100a46dc2630552))) (q (q (w 0x38467045a38b46 0x5041ff89c291bf 0x57c0c848e3827a 0x23be22a853c91d3) (w 0x34a478c8b70349 0x71c06040b5816a 0x43c38088f681a7 0x1f0c0db87848e03)) (q (w 0x14145d784bc91e7 0x1f247ac559126a 0x104c2da407d885e 0x23e613185b2885f) (w 0x11d2481c5670415 0xf9c2e644758a3a 0x40c25f43e787c6 0x14d2488c4e11213)))) (q (q (q (w 0x137c21c48cb9196 0x246e26f841a9227 0x9fa48ec9970289 0xd5c1d4427f8af2) (w 0x241c8491f858a 0x247e0e3891e8723 0x85a1a7c1b9069d 0x3941d34217876e)) (q (w 0x1f6e1d787da874f 0xaa2145c3af0515 0xee40ad43af84c6 0xee608e879082b7) (w 0x1e461ab8355000d 0xca490c09112c5 0xf2c38049238136 0x249e23786228e03))) (q (q (w 0x1ba240bc8170f91 0x17145264929997e 0x24e65c982a8926f 0x24fe3bf80ff1031) (w 0x5d40b8805b0335 0x5040e3804482e3 0x6dc11949418286 0x20a2119c7bd0efe)) (q (w 0x250e3dc884d02b2 0x17aa12cc2590e25 0x2362389c48905d6 0x1840ba48d98806) (w 0x140048098928b 0x253e5ea83dc9297 0x21343ac81b90925 0x228c30547598f72))))) (q (q (q (q (w 0x228e2ac88a90aae 0x25463e18c310f91 0x1a9a4aac6f11119 0x12ac2ff46a79252) (w 0x255e08a80949253 0xf5a4acc4550f35 0x46c3e243d7915e 0x23be1a088ee8237)) (q (w 0x652073c11501cd 0x1474426417182e2 0x25761e583be92b7 0x14524afc077032d) (w 0x16e2247c513091e 0x304213fc5b104fe 0x13ae27584f30686 0x1f0a279cd5110a9))) (q (q (w 0x20d24b2c81f021e 0x76c2f5496f88aa 0x133c2888b1b01b6 0x1f042428a3f082a) (w 0x10741d685ca92e7 0x2edc4b249759122 0x18a425e83bf1616 0x114c66343bf877e)) (q (w 0x247a20dc4390836 0xe3c0dd497798be 0x25f63468cc292f3 0xb04605497f8646) (w 0xd545c7497992f2 0xe345c449818752 0xb044bb89810716 0x23a24bbc1ad12f2)))) (q (q (q (w 0xdc54848e981d6 0xbd24c0c09712f3 0xad4295498f81ba 0x245c225452b810e) (w 0xc3409f49918af6 0x237c1b84997828a 0x32043cb48df86ea 0x33d440c4999829a)) (q (w 0x1eac32087a49347 0x236c4b149ad8f4e 0x20f45088860935f 0x742bf483d88de) (w 0xd0401a8794803b 0x25564aa88588aff 0x2eb24d9c9bd0025 0x147c10249b7800a))) (q (q (w 0x816282863b1792 0x324228fc57f0ed5 0x119c26341098212 0x8c411585808aff) (w 0x227c0bc80a49373 0x29622f863f122a 0x5e623e84f5099d 0xf545eb8b130d85)) (q (w 0x2bac646463f8ace 0x28524e1c47d094a 0x9c40d349c7890a 0x273e36d855c9393) (w 0x34124ecc8fb15a1 0xe2c57b49dd8716 0x278e1238c5c93c3 0x279e5788bd70781)))))) (q (q (q (q (w 0xf724f4c51d0ff9 0x21742e949eb8a3a 0x27be250813e93db 0x249e3ae89270ed1) (w 0x16c24fbc99512a1 0x65a4fcc05f0412 0x27ee03c828d086e 0x1b2253c4a713dd)) (q (w 0x2b444b1432b8656 0x27f64ac87a693df 0x2ec2500c10f0a05 0x284a501c5170a26) (w 0x47e22a85d3023e 0x47c2c9840d0b11 0x162622a80490f56 0x258c3c6890b0d3d))) (q (q (w 0x19fc33486bb0b12 0x1474294852509be 0x1e841ee863b06ce 0x1243d587990f1e) (w 0x245c4bd84550f2a 0x157448a86350af6 0x99c1954669806a 0x1e34024840d1332)) (q (w 0x203a195c149080a 0x266403183770bc6 0x103419584cb1352 0x1ff452380bb09ae) (w 0x242c19c81491406 0x1eac3cc878f0d76 0xf0c3ca80490012 0x27420284550e92)))) (q (q (q (w 0x15ec48b878d0122 0x139c523432b806a 0x294c1f3469f8a4a 0xf9e2e084ed0b3a) (w 0x1e643d0832b0cfd 0x1e343a483e70d3e 0x157448a8455122e 0x15ec4bd85591152)) (q (w 0x1a14228432b8f56 0x274195841d083e 0x11543d5878d0122 0x245c4bd855b129a) (w 0xcae2ae89150af6 0x241c17b87330bb5 0x16ec5538265037e 0x11543cc878f0d0a))) (q (w 0x245448b855b129a 0x164c3d2869f0aba 0x25ec1958793023e 0x155a20fc7ab0af6) (w 0x11462df8ac319b2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,133605495619799),(13,13577312601636126048273),(14,59485062437019639940397353020015870024),(26,183),(35,16241279009),(37,30225580726323327115976733),(40,133051108442145),(43,34155401422926848578674702),(47,111611974123661),(62,111611974221965),(64,6936818043261937664134),(74,55616380669045303061651592),(77,11678122127),(78,1504264403250921486),(81,50583642456090),(82,1062186707632291951346557526030),(90,66498631664601462463430801),(93,1753174),(98,3357667741823068790806),(99,103366442352689),(101,9799024774),(102,282270278373146871828672757766),(105,7674638252319962136712),(106,8117414157133615882380),(115,64987511238522682488291475),(121,954879131560116373),(124,115458788237401),(125,12322934004626561294350),(126,124258371461259),(128,1035883992542601231),(132,11437373171306787553299),(136,118477903405421912725274630),(137,37887237359087562859652910133361606792),(139,114912522502314),(141,7516577807),(143,13577591844608662110287),(145,124259512213643),(147,56825306493165181198278796),(167,133596770164765),(173,118210990121095),(174,102815948316811),(182,455612715245090992391564951686),(184,544759510679549847462585991314),(185,1026919682631073959),(188,1094492921246458006),(189,56826044448500371395133588),(190,203417369329699),(191,1035927977369919527),(192,40212879281571180919325734689263722610),(204,71334740757916602867024011),(206,7018560508610361091499881717309471),(210,1288047087694594070),(211,1288047087694594062),(212,1288047087694561294),(213,1288046537603203086),(215,10551785325185745502233),(221,10470228001),(222,10470162465),(223,15168037003),(228,133600461799558),(229,80273610948643),(234,1040455768535548038),(235,94018043199622),(236,98416089710726),(237,124804368777350),(238,36907042405159527673421349802114545581133043875864),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(249,8486159875327285461048),(252,13208337187767570735142),(256,16241303630),(258,981870490338132000),(259,10847144907794660253702),(260,1941645),(261,133605830647955),(264,1819518574713471015),(267,126458670014677),(268,36574249208843640758485018),(270,102816485187731),(271,819750800968704134),(272,842274296999182481),(273,1035927981128999046),(274,1035927981531652239),(276,15385678982215023157279),(281,119856968728666),(286,101716571013289),(296,1342097980676988938),(297,1819486138248028170),(298,12550791341),(300,8486322025807343886504),(304,842269349062525062),(308,837765199746654346),(312,287),(319,124258371403944),(320,842269349196808334),(322,14508844018487257410519054),(323,810742502202245148),(325,2332724718724998253256490438705158),(330,3288653839),(332,11142090152090762821673),(336,1089990971020664967),(349,117659959230487),(359,98967925956720),(363,8080642289268698595479),(364,127008761389254),(365,914327493124669579),(371,1414232548045340722),(372,120960977617035),(374,837769598330101906),(375,1089973376620331187),(376,1089971177462849682),(377,13909362977973501091862),(378,1089973376620322962),(384,127243722429311588778786836),(389,4464634533977927385120),(392,121508719665298),(393,684613669787197518),(396,601708682971479263127449272524),(405,5756010213473293557788),(406,534854175943384603354314457224),(407,118761685377159),(408,1094495120403964043),(409,12765561280206010277919),(410,571996609764109550677863374870),(411,73450582442805770187129014),(412,17044175241230),(418,14832845001),(419,1089995369336193229),(421,463901001343385614),(422,103366643605651),(423,414374598507970577),(424,164716107841344853558048101618971715108898),(425,16624574905800796888285198),(430,91276150149420264703877134),(434,96768768565387),(435,1585333594590093344),(456,134156727279763),(464,66527433523256),(467,8486475169636828995731),(471,102816149790862),(472,29922832695026112912244742),(473,544997684231667760),(476,1035946124077547667),(478,8486321990616528314410),(479,12618608874393092939858),(483,67797402364884203735086739887042871306),(487,34155548960837447029350425),(488,12027664488512367419398),(489,842274297200484505),(491,564565645203929936007949082760),(494,6174670880),(499,931042143705063338182359720007),(500,284756435538732513787516280861),(505,14630469713),(509,663582),(515,2028466291749516073564784185065478),(516,10552357351066153451611),(517,1486230763086635018),(518,1486237360156401674),(523,1558331239084736590),(525,123323420558928413895180320),(527,5756010213474166235164),(530,64684246315537051739750414),(531,1855545174051389472),(535,129756130787467),(540,193520221224992),(545,8486322008206566809616),(546,12322785372643846045710),(547,1504246261309063182),(548,1504246261309030414),(549,1504245711217672206),(552,556722059148273759446253940264289933000738),(560,414374601393692689),(561,1712272),(562,33853944681719847509622818),(564,1017933375103950986),(565,7969961829223347151000),(566,57491443542417847953778846112267059206),(568,114861530189507708257435693),(569,1040428282691068039),(570,409875398806208543),(571,12470404365078758055954),(572,12470512453668838203410),(575,118211795427475),(577,1022419930287661190),(583,8929210537655118545042),(585,50033148035103),(591,247607957310063223079140941863),(594,133605831123122),(595,7859263322892843270280),(598,708167595791243854139286085654),(603,15369650290),(605,1558296054712582170),(606,1540279456911474710),(607,1540279456911376406),(608,1540278906820018198),(611,1558296054712647754),(614,68916704763853643288092819),(621,15638077608),(625,511804786775567017320404041085301027045410),(629,2454419176951112886146214660423705),(631,86446239720557494717898774),(633,126451354099783),(637,193520221159456),(640,193520221225040),(641,17594266599438),(642,6174736416),(644,121510397894811),(646,1044962121572802695),(655,702645112874147868),(659,14362214489),(661,279805581928444819058503049233),(665,66528171720760),(666,10551803340134145040406),(667,1040455773166362759),(669,7785373756),(670,36574175471417936736157721),(671,30790016974870),(672,3357703786014794047517),(673,842269898684211353),(674,544983387359035417),(675,4169450606598894059600),(676,34155548960833047976206358),(677,2028404386284037923462673126735878),(678,355801964828901393),(679,355810211233259542),(683,66528238829624),(684,420),(685,416),(686,428),(688,23757373539),(689,23757471843),(690,16443482301),(692,16242229475),(701,424),(703,1558361475721683018),(707,409871548636438542),(708,275400805026085401878727513346394666212629360302161948),(714,8296332496021207130562548075782162),(715,32438948806682),(717,17594266632214),(720,13282160193960348811304),(721,69823436013043914066174088),(722,15638249672),(723,15638003880),(724,69519950035413761118060678),(726,14362542169),(731,1504253408134668358),(736,1585333595462557769),(738,15906472108),(741,55497297287835200326191574136708972610),(746,102816082641057),(748,14020043460559512240179),(760,67133518578307852587661242631723483170),(765,16443654356),(766,16443654324),(767,16443408564),(777,13577330621536019128368),(779,7707602885330361681725441530462274),(783,120409074057373),(784,14351864145614343323654),(785,1666398390298755122),(786,14499438098204019736582),(787,14315123789751604543522),(788,126449676247070),(789,14942159955973048975366),(790,15089733908562725388294),(791,15089887040847405711394),(792,3449143),(793,1616823056242884630),(794,3514655),(795,3547451),(796,3121523),(797,5906235424),(799,1094501717474091146),(800,544999334170386520),(801,14206428078128464511811598),(802,103916399558776),(803,1089975026223218802),(804,3383583),(808,117570471193471488694116358),(809,1585355589789032478),(810,14499591230488700059682),(811,120409073991837),(812,14794739135668052885538),(813,14499591248083033849922),(814,7785513052),(815,16309330098),(816,37887480728195765903539943364824760456),(819,130307296043178),(820,5756010213473293434908),(821,3186987),(823,32989308665882),(824,1067450430144184464),(825,2028404386284037918960722901221407),(826,117660227149882),(827,166029410197518),(829,3547439),(831,14315123807345938333762),(832,14630715485),(833,14647165200672710262850),(834,114860939916212598708338768),(835,26599578080260235488075790),(836,842274297200484497),(838,3547447),(839,26391433527334),(840,247605237042488134778759692312),(841,463901001410535438),(843,3350841),(844,32989308600346),(845,3416379),(846,11437526291494759424041),(847,66528037478479),(848,247606446115881701997610811420),(850,80273610948709),(851,10201301024),(852,968390482211307670),(853,14942313105852063088706),(854,80273610948638),(855,130871532847266911867846670),(856,1089951383434608754),(857,15052993570294320398402),(858,80273610948720),(860,16926990841650492131713038),(864,517946946456313882),(865,127008761258150),(866,10551929453568162258970),(867,102816283861146),(868,3514703),(869,24181431311140196295327758),(870,3187027),(871,16443318452),(873,544997684231733304),(874,2842967),(875,12322934004626561294410),(876,1711471770370728028),(877,3514711),(879,3383643),(880,544997684231733327),(881,133605830852786),(882,3514715),(883,702641815480746012),(886,193519952330781),(887,5905842205),(888,62128313196576),(889,80273610948728),(891,409860003831472150),(894,48384350666774),(895,116560246309013),(896,255041945254986797511415685134),(901,133606502359242),(902,66497856833787026402918545),(903,396360199998488593),(905,1094498968694907027),(906,1035946675981140168),(907,1040456873416392902),(908,16443408569),(909,1558357077675171922),(911,10551893412126692392977),(912,100953275899579284265820174),(913,3449203),(914,396364600662482975),(916,3088737),(917,13577330621536019390544),(918,120960977617101),(919,1035907085977919535),(920,157786093256736),(923,1089933785140813839),(924,62481180615026832144998639187232489519),(925,36558171682005433899783182154179158156),(926,837771247731761298),(927,133048557756431),(928,134704738697353),(929,1026919683100868776),(930,1288059732078305294),(931,4237642502641024136902981601790237691821367330),(932,12322785372643577421855),(936,1585317101915709472),(937,16443408573),(940,119856431759438),(941,10551803340134145040398),(944,32156760381854259465367579331458244371956751253510),(952,684627416971264024),(958,1094495670428459155),(968,1026922431410020487),(983,12987597761681094836256),(984,15503081502),(987,14508844018487257410486286),(989,34155401386880458299793430),(992,1094495670428688586),(997,1414162721943052317),(998,1026924630164873355),(1000,819735405792378934),(1002,837749804301860922),(1004,80273610948686),(1005,2028471242300489109506482273075206),(1006,103366643826827),(1008,981864992377716826),(1010,184174372323360),(1011,6174736464),(1013,133605831188693),(1015,16617114724944771795730637837180223498),(1017,96768768655499),(1019,12507189738243388162054),(1021,118207567044691),(1022,66526628208720),(1023,15638003893),(1024,4169360520860974448654),(1025,1089972826193207410),(1026,1040450275608019079),(1027,118207567044679),(1028,27112816739),(1029,1089975025887764626),(1031,8929066404872709161106),(1035,1585317648517021721),(1043,11142342353119804121105),(1045,842269348727021703),(1054,56826413126651923451830359),(1055,8929070911222122463402),(1057,11437499272096353927190),(1060,102815478431790),(1061,193528878202912),(1069,85768148754511),(1070,369),(1071,1932092074401251350),(1072,63779392602162),(1077,10551893420373029634070),(1091,10551947467966604615705),(1096,1504246261309063238),(1097,1504264403250921542),(1098,193520154116128),(1099,102815746990234),(1100,125359158403281),(1101,1089987120515678387),(1102,3383655),(1103,1585329197415661585),(1104,1585329197147611168),(1105,8486186887577993093176),(1106,10201464921),(1107,190221619118106),(1108,3449209),(1109,15052993573043837698114),(1110,8080642294215360282803),(1111,1026940026482163865),(1112,5368971293),(1113,13872496542763753201752),(1114,8486484160886587252763),(1115,2892063),(1116,463919145969901590),(1117,66528171884636),(1118,842259452384034928),(1119,896308694488260742),(1120,10552627581334896435214),(1121,981886980864598043),(1122,30239925518358),(1123,1666398390298886194),(1124,517946396431958042),(1125,2176940998273362272278),(1126,9664339998),(1127,3481959),(1128,846853145309220564801958363154),(1129,7564079388915934544008),(1130,12322933991431549083679),(1131,65289410557456870878118033),(1132,321265106610177820609422879338280969666696),(1133,102816082632846),(1134,3547423),(1135,8043627195683057139855),(1136,11142297321521979711530),(1137,564567458592767445992035500180),(1138,10201276446),(1139,119857237327965),(1140,56826413324833400894414988),(1141,12618523254323059023903),(1142,94012136865822),(1143,36574175471417386913234969),(1144,1589788262728417302),(1145,126454038577185),(1146,8080367507011749019670),(1147,10551929453568162258958),(1148,129757540212911),(1149,1094477525801844870),(1150,1094498968695120022),(1151,3246987288378746650656),(1152,1711434386102509621),(1153,133606166192275),(1154,118211527385238),(1156,12617969311017995788313),(1157,117570471175457090184601610),(1158,6107627552),(1159,6288294709540321106910483858055195),(1160,1540278906014588953),(1161,1585333595462623264),(1162,3514721),(1163,3481935),(1164,93693927983656080322551830),(1165,1585333595127021600),(1166,3732409073848838952774638649884808),(1167,103365435662481),(1168,95662813470735),(1169,59848248285541806252294279),(1170,8117414155484147122321),(1171,111833681743350910123655184),(1172,16443449524),(1173,1094495120471548102),(1174,3481903),(1175,7822338331537795268742),(1176,13557440685),(1177,1292563332980850710),(1178,3449175),(1179,124259445342380),(1180,124256559382670),(1181,3383639),(1182,120960976576539),(1183,8043600154838469697559),(1184,534850550051423518200377278598),(1185,119859250315291),(1186,981886983751221391),(1187,1040432131183337622),(1188,117659958714422),(1189,9866182799),(1190,3416445),(1191,119852136398878),(1192,13872987435123136200734),(1193,129755929600175),(1194,8053784608),(1195,64986551913254707258335368),(1196,85769490931740),(1197,14630494286),(1198,12618036865563303231567),(1199,66498484090639526938230929),(1200,133606166642866),(1201,1425454),(1202,1035927976699158551),(1203,13208413754460270542886),(1204,1950157048700657686),(1205,1504313883555913742),(1206,66196252509633430609363084),(1207,102260017848378),(1208,842269899086766219),(1209,1094495670428696791),(1210,6774572423738361095973112252006470),(1211,842269347316768798),(1212,435807185773817442327222927495),(1213,3481969),(1214,311),(1215,30790016974886),(1216,435807790716356108556700885127),(1217,15906513068),(1218,101717040799896),(1219,6494024117452704669832),(1220,8080646800016091431062),(1221,8486484158686758821927),(1222,102816753819802),(1223,1089973376620322967),(1224,43435675926542),(1225,1693419988129865753),(1226,7852679198),(1227,7969808679346279465096),(1229,4464580488031405129753),(1230,972895731106103367),(1231,684613667639451678),(1232,13208332681418425950255),(1233,8043618185727237677083),(1234,208914994790429),(1235,15167873163),(1237,13872496541113814548536),(1238,1035913683987529756),(1239,102815679758382),(1240,990912328639144083),(1241,1094496219915960474),(1242,11437445227251558137903),(1243,1094501167717859475),(1244,1612345298024603689),(1245,13208413754460270772294),(1246,1094495120404332698),(1247,3449191),(1248,118211594215559),(1249,8966135551550423122054),(1250,15168413898),(1251,1094495120403849351),(1252,17594266632206),(1253,1914056233065988110),(1254,1000289707586574404256400736290),(1255,343),(1256,133606166593738),(1257,6383294111765882896523),(1258,1094477526070542490),(1259,102815948423322),(1260,8965959889170763694214),(1261,1094495120471548054),(1262,133603213615258),(1263,1094498968963555482),(1264,133603213615274),(1265,128102769434758),(1266,120410617782426),(1267,1094501718346637516),(1268,66526561099856),(1269,6107562016),(1270,62129386946608),(1271,102816283836462),(1272,792729753094414482),(1273,1666456664482406450),(1274,103366643654795),(1275,13872987434573380386846),(1276,124256357843085),(1277,507612242114560930430376452250),(1278,10469646364),(1279,279807395206457740615961870370),(1280,391843406298734606),(1283,118761685434451),(1284,1824012830908153922),(1287,133604757151925),(1289,1657386792527921231),(1292,30831298194872739230449698),(1293,120410617634955),(1295,14462706768234112671750),(1299,122406174417886809864421391),(1300,1044962121573015718),(1301,127558852821031),(1303,8929264583050610270409),(1305,55616491349509745386070151),(1306,127558852821127),(1308,113652604392412726822567977),(1311,118761685926023),(1313,133605831114962),(1314,1094501718346596562),(1315,62128581705807),(1316,11437373169657520209951),(1322,777500098112323837167787278395),(1323,103915124400158),(1324,8412566572510404124811),(1325,950361788171845811),(1326,7651246110),(1329,12550774938),(1330,202317723664461),(1331,118761684885527),(1332,120960977158219),(1335,1414234198319259698),(1336,1026942225773822109),(1338,8560329705972183711912),(1340,1026941125792456904),(1343,8966158076695654613196),(1344,1094495670428213395),(1346,8929070911221921120426),(1348,15839084643),(1349,601707171482019217629267410998),(1350,115459191160925),(1351,8412701700842472407194),(1352,53199119357155448965939336),(1356,1017924578943811722),(1358,8412701696994047139994),(1359,1711434386572542012),(1361,247614002861602096447494873094),(1362,13208413748962376736809),(1363,299615645683329272013247643682),(1365,14564376781),(1366,851282596369686674),(1367,1094477525197996179),(1372,12618090910408166268950),(1373,13577348635934461657136),(1376,1950089428668301334),(1377,299616854756740847033538379810),(1378,101716369547318),(1379,1094501718346498246),(1381,116009685147786),(1382,7748452263954849112118),(1384,102816284008602),(1386,133606166577322),(1387,96218408689806),(1388,1711427238203187229),(1389,1585329197416046624),(1391,96768768483467),(1392,123615100291544634567647238),(1393,122407096840658888262115334),(1394,102816485294234),(1395,819754099772031030),(1399,1094501717406695558),(1402,124807925784691),(1404,7969961829223346929810),(1406,100059182276633),(1407,1094478076094660755),(1408,851280396406726710),(1409,12214476854),(1411,1040428282691272873),(1412,103366643761299),(1413,12617969311018801094687),(1415,73450656274820259852648602),(1419,1950085030084952078),(1420,8412701705241055789210),(1421,98416425255046),(1422,8966135548799832473746),(1424,1035946125889290374),(1425,1094498968963571890),(1426,1094498968963571893),(1427,73450582456316567458594962),(1428,8929066404873044705419),(1429,1040432681274695830),(1430,788210208669253766),(1431,8523413684433464967302),(1432,6826015962937036996744),(1434,11142297321521979711502),(1437,837748699420827695),(1438,100059182391311),(1441,11437499272096421175334),(1442,128107534688406),(1443,1594328697606103079),(1445,124257364689050),(1446,127008760782983),(1448,69823878784448976383066262),(1449,1040450275608436886),(1450,128108541436054),(1451,1040455769877831815),(1455,15168282794),(1456,9664061455),(1459,13577312602188029493265),(1462,62871706577752443885592712),(1464,102265051004955),(1465,102265051283483),(1467,837768498281513018),(1469,96218408665227),(1470,1089968428347703312),(1472,1026919682966675591),(1473,8412526043962652614802),(1475,8412526042313250930856),(1476,98967590600734),(1477,85221816000646),(1478,846779546095444138),(1479,56826413414915840278855710),(1480,133055739748507),(1481,15168053418),(1482,133605830893746),(1483,986399381686542483),(1484,1089956879851757596),(1485,133606166544550),(1486,133606233923750),(1487,102816753819818),(1488,995415378779332754),(1489,65289410570967669760229511),(1490,1179729),(1491,85772108242972),(1495,120406858768467),(1496,14631010397),(1500,435806883542358030672054009992),(1502,788223404620783751),(1505,66498484158208914712928410),(1506,120960977182859),(1511,7969898747490334834833),(1512,990912328639144093),(1513,15638143144),(1514,14630494238),(1516,819754100107386934),(1517,65288783476248604570755208),(1518,1089970077414260850),(1519,977391082450165909),(1520,100059182276625),(1522,96768767614991),(1526,792729752825888902),(1530,127008760987814),(1534,15168012458),(1536,1026919682966675598),(1539,98967590600824),(1540,65972778180623),(1541,103366643810479),(1547,8412701705241055862938),(1550,16242221173),(1551,1089970077414260853),(1552,124806650757288),(1555,1089950282312196177),(1557,100063410806838),(1559,8043694750228364476572),(1560,13872496542763753201720),(1561,1094495120471548039),(1568,8412710711340798935190),(1572,79168125919262),(1575,55616823422429918951276689),(1577,8965919311140156309530),(1578,66528171753532),(1579,127005338452137),(1580,8080516174183870578843),(1583,12685107230),(1585,127006143799465),(1586,11437499272096421175318),(1587,8375664084311025746090),(1588,1094495120404078731),(1589,810742502202212376),(1590,1026919682631098536),(1594,1035927975088218151),(1599,544755279439118145865691332752),(1601,810742502202146832),(1602,1035926881885814886),(1604,8966144560948835467414),(1610,94911671369464737698267180),(1614,968367938397724810),(1616,16443654361),(1617,539805937133561809179447034001),(1621,118761685672083),(1624,12765664862997775114269),(1625,15168135343),(1628,66800715464475091397607563),(1631,413),(1632,68916815340722098231640220),(1633,432),(1634,91284893901607603404111910),(1635,1837523629790265410),(1642,14630649949),(1643,1040455770481934478),(1644,123617129618052973334986786),(1645,119856431865872),(1647,134702188167317),(1649,981870488190181403),(1651,206716307021912),(1652,8043744286519219970071),(1653,1360181098864492558),(1654,119857237680263),(1657,119859250946183),(1659,986374640459890766),(1663,66800826302568819349110920),(1665,13208332681419566997542),(1668,98967590600816),(1672,93698687838172068329078806),(1674,91276076326414622486913038),(1675,1026919682966642856),(1676,837755296490463263),(1681,8523413675636835025030),(1683,837748699420696607),(1684,99517682008208),(1685,102258474082319),(1686,79170072092719),(1692,9664315425),(1697,986399930166952070),(1699,3357667741823001608209),(1701,981883686357368922),(1702,6641625096038660710431),(1707,101166680875153),(1708,981886981401468955),(1711,133606166577325),(1713,10469744718),(1718,10201727009),(1719,11142815284410213326886),(1729,7464226349788575595481029014847522),(1731,113643491678320666631405649),(1733,981888633891168346),(1739,1094495119531729050),(1744,133605831155922)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570184 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9454688eb0f19 0x162422885d1055e 0x196c34186b70d7a 0x14742948cc70aa2) (w 0x47c2ce859f083e 0x19a434f832b0f26 0x15644bd8917126a 0x1e643c787a10af6)) (q (w 0x115401a87950f56 0x290a08fc7a70f36 0xcae105848b13be 0x1e3458586d50665) (w 0x2ec44ee84df0f2e 0x1eac01a87950dc6 0x119c195879f0416 0x107e07284890f3a))) (q (q (w 0x137c4f48d870cb9 0x22a43cf87ab1762 0xcac2f687a70ab2 0x17942ff89c30f3a) (w 0x1420f85eb05c6 0x368451f441f823e 0x16260168b5688a3 0x176e5a6821b19ad)) (q (w 0x19a62c5824517e9 0xbb41b78b0f1b2d 0x27a43718bfd0f3e 0x2fd43ce81e903ce) (w 0x1e8c01883db07b2 0x1b9c01a89fd0f56 0x1eea1b7c11f083e 0xcb43c681ad021e)))) (q (q (q (w 0x266c3cd84df0ed6 0xedc5a281f50f3a 0xdbc38b82d90b1e 0x1e9c3d587a30b22) (w 0x1b9c2ed87930b12 0xd43ca811f083e 0x47c20f86e7146a 0x12fc087878c86df)) (q (w 0xd43ca87ab09be 0x6b41968ba687b3 0x1e6c5d883dd148e 0x114447e84c3090a) (w 0x273c1ec80bb13fa 0x1b9c01783c30f4e 0x14f2017c11f083e 0x46428f876b0376))) (q (q (w 0xcb63d387ab13fa 0x1eac26f88b90f35 0xf6419680ba87b3 0x1f9a196c03301ee) (w 0x134c4e384d71762 0xbc196802713fa 0x107c373836f0f4a 0x25ec395432d823e)) (q (w 0x164c2bd87fd135a 0x1eac26f87a70f4a 0xcb43ce895907b3 0x16c2196c36f0f4e) (w 0x1ba42dd86df0e36 0x1e7c5d885010a8e 0x134c233848509ae 0x25641ec80bb08a2))))) (q (q (q (q (w 0x164c017832d005a 0x1b9c3d5836f0f4a 0xbe3d3811f083e 0x134c3cd84d70dc1) (w 0x163c3d283d90176 0x94011802112b2 0x107c37387a7005e 0x169a010c11f0f56)) (q (w 0x30c2017c401048e 0x1acc56185bf19b2 0x13b453285cd154a 0x1a7c3888727137e) (w 0x164c65f85590dc2 0x1e3c3d085670f4a 0x842af87ab0f32 0x1e6c22a80350f2a))) (q (q (w 0x46437340218f4e 0x14a42e5432d822a 0xdbe2ae83dd0d92 0x1e643d0878d0926) (w 0xf0c3d3879b08aa 0x13b405d832d09a6 0x47c26f8ba709ce 0x21821ecc4d70f56)) (q (w 0x28e44ff440188ce 0x2184388872705f6 0x119c65f8c551176 0x154405d832d099e) (w 0x137c27384ed0aaa 0x1e3c5d38b990f4e 0x843d4811f0f32 0x47e1ec84d70f56)))) (q (q (q (w 0x331c553847119b1 0xcf422a8a470d3e 0x18242ce87350e22 0x22ea17dccbf0e4e) (w 0x32fc37485010b8e 0x9cc4fe85d0865b 0x331c5538cd90c32 0x18242ce832d0a4a)) (q (w 0xcf438887270e6a 0x2e643d38533197e 0x1ea408f80350f2a 0x1e3c3d087ab0042) (w 0x199c2d940218f32 0x2ab42b285e8823f 0x107e0d987c287b3 0x11c61ca83970019))) (q (q (w 0x300449c89e10ad1 0x331a1d7c263075e 0x130e282863b08ba 0x153228fc85d1b05) (w 0x52442b87c7008e 0x191c605837516fa 0x32cc2b4826318c6 0x145c20284608a7b)) (q (w 0x161c43885110a2a 0x3fc3c481c30f52 0x20c01a88230a9e 0x203442b8c27035a) (w 0x1d9c07280e10f8e 0xd0444744619116 0xd441186b90a8f 0xf4c58c82048a9b)))))) (q (q (q (q (q (w 0xffc26b8045047e 0x81643f813d0282 0x8141ffca631005 0x1184023854d0f12) (w 0xb2440687670106 0x37407080050f8e 0x602102c0d701ca 0x6060e383ff0442)) (q (w 0x2a3444583cf10ad 0x8845ee82c50d12 0xf3e3c480351046 0x18d442b80910e89) (w 0xf3c19d83250d16 0xd4411878901fe 0x151c39b86b8864b 0x6043c48325035a))) (q (q (w 0xb7c07280d7040a 0x208c40680e101ba 0x6063e382c9006a 0x223c27887bb10ad) (w 0x208c07f80471116 0x1cdc3db4205806a 0xc9601a880f0496 0x8163e382051019)) (q (w 0x209c14280a50cf1 0x222c052c083056a 0x1d9c3d4880f0496 0x1f1c01a81c70386) (w 0x28cc3584285808e 0xb1c192826701ee 0xa141d482af101e 0x20341028789008e)))) (q (q (q (w 0x7b40f4880b0f8e 0x60417883070606 0x1cdc0d34181806a 0x52466188dd040b) (w 0x6043e3880d008e 0x203402382048303 0x121c07a420584e2 0x4f445784f513ca)) (q (w 0x6a443280f7028a 0x9c6023887f1182 0x9c432486e90f5d 0xfc4c38bb900fe) (w 0x2940a6876710e2 0xe6c1ce824b0a5a 0xe34323838b073e 0xdcc1bb888b0f52))) (q (q (w 0x8140a480470d8e 0x1f1c0c08035101a 0x208c07f8502814b 0x2943e38789006a) (w 0x203439f80a500a2 0x10741f2867e80a3 0x27456d87490936 0x222c04884550de2)) (q (w 0x245408581a70ca2 0x157428186350d92 0x1fc43e38091008e 0xd4411887d108e) (w 0x215c4068051106e 0x145c534809c80a3 0x6060e0873a814b 0x8161e584df097d))))) (q (q (q (q (w 0x101428b87e5088d 0x143a138c5150a22 0x192420286e91096 0x9c40a481a70d96) (w 0xb6016882a850b 0x22c2192c341064d 0x1394484439d88aa 0x77c1be8836873f)) (q (w 0x18641bc82731816 0x21f43f8822f0b92 0x2a9c447422f80a2 0x208c41b8c950596) (w 0x18542df80350a7a 0xa3c42387f10ba2 0x1a6c65f871100a2 0x180444743cf8ab6))) (q (q (w 0x32fc39a83cf045e 0x2824336863b0936 0x21f402383dd108e 0x20dc1658c94845f) (w 0xa3c01a853d1046 0xf3e2ad869b00a2 0xf3c3178a39111d 0x174c30a82750c22)) (q (w 0x331c336822f0b9a 0x21f442387f11412 0x32fc38885591152 0x223a117c04707ba) (w 0x11c31d822f09da 0xbdc553422f9116 0x222c5ee85d30ba2 0x211c3f882b9057a)))) (q (q (q (w 0x32fc38882af00a2 0x18ec11783dd0936 0x1412023c88f008e 0x1154445405189ce) (w 0x2342023c04710ae 0x6d438f422f8da2 0x9d60ac81aa836b 0x31521e7c48514a9)) (q (w 0x1c8438f43ff8706 0x101c4484461810a 0x22e426084dd0aaa 0x157436d86c90796) (w 0x146428d867e880f 0x139604e8786897f 0xca419c835f0695 0x13543bd80f70122))) (q (q (w 0x1e140ff85850786 0x14593855f0ace 0x1a3424287770eea 0x143e2bd88cf1986) (w 0x10143bd809109c9 0x143c3b88161137a 0x139601a855d0d92 0x2182287cb23008d)) (q (w 0x146616988c9127a 0x2a6420288d50ef5 0x1b2439185dd0abe 0x146e3b9855d0ab2) (w 0x6b46a683590751 0x2444b54359806a 0x15ec3bd89170b6a 0x594104877304d2))))))) (q (q (q (q (q (q (w 0xea4492819b0582 0xc2418783150c3e 0x2be229ec78703da 0x151e2428a810956) (w 0xd429e85fd0bfe 0x17f229ec1ad0eda 0x14f41ca87530a8e 0xcc4272453d806a)) (q (w 0xea430f82c10ee6 0x17fc38c85fb0612 0x1db429e852f0aca 0x291c3bd4309835a) (w 0x17a4235853d89ae 0x151e28b8035090a 0x263c17a84870d51 0x3dc19d853e8a9b))) (q (q (w 0x121c0768c41062e 0x2be2076c5310f06 0xb4c2a680ed0802 0x14f4023852f0eee) (w 0x11aa076c7750a2e 0x59c1b982c90802 0x11c2f7853d01da 0xd43c587870a8e)) (q (w 0x2a9c34240ed8a2e 0x182c2aa855109ce 0x1c9c37485ef0a66 0x146a29eccbf0e6a) (w 0x1a8c1c4835b05a6 0x197413b8bc50cb2 0x5dc3c0876f18aa 0x9de2f780350eea)))) (q (q (q (w 0x9dc2a985250a3d 0xcfc1d482af0582 0x1de43b7853d0676 0xd43ba81ad0f0e) (w 0x13943b94277808e 0x1cf40b283a90582 0x2a0428885e917a2 0x1e2c0768277090a)) (q (w 0x6b4184876d006a 0x2f4439e40ed85ee 0x271c09042779502 0x310444c8391017e) (w 0x17a423582770a62 0x162a13bc783090a 0x1c8c166838993e6 0x17bc2ac853d1146))) (q (q (w 0x9141218277008e 0xb141d4833b046e 0x1e1c076878b06b2 0xd43ba87790ede) (w 0x3b618481ad0eda 0xf6429880dd1881 0xde424283cf0bd2 0x177c0a48bae84ef)) (q (w 0x17bc16986c118aa 0x18dc3918277008e 0x1ddc3c58cc30ab2 0xc240768379071e) (w 0x35b401a87750f06 0x26743a440ed8376 0x119c36484d701ee 0x28c2ae8a470672))))) (q (q (q (q (w 0x1dec3b6809108aa 0x1db4076877f02b2 0x8a402342778f0e 0x564184c6c10453) (w 0xadc2c9861286b3 0x2e7433e87851146 0x89c12282370caa 0x32fc38887810ede)) (q (w 0x283c63542b78676 0x261429e8047056e 0xe041be83a90676 0x28c233835906f2) (w 0x1dcc16087870a3a 0x56405087790ede 0x3b43bf855b0eda 0x6b401a87750f16))) (q (q (w 0x28428e82768143 0x1da2050c0ed0efe 0x6e43b442779812 0x18c468842b78f92) (w 0x6a4321864d0496 0x11bc05d435983fe 0xf3e0018b2e8723 0x9d2272c5eb008d)) (q (w 0x1164295451b8122 0x147e160876888b3 0xddc5578b83054d 0x1c7a295c88315ca) (w 0x178c5a545479266 0x3dc08788671642 0xe3c3d581b10a8e 0x88c11a89710ed2)))) (q (q (q (w 0x21643e4852b03ea 0xb244ea882506ea 0xa9a0d8c00306ee 0x220c5c08645041a) (w 0x6c447d837515ca 0x270415641b186ee 0x14ae2b48cb28447 0xa0460341b18362)) (q (w 0xa061318ae511b6 0x151e131864506e9 0x252c0168b2b1015 0xa041ba83770132) (w 0x83c1208b9d047a 0x151c0d88b07057e 0xd4594423d84c6 0x83c1208b9d047a))) (q (q (w 0x98c0d88547160e 0x237407f81b48363 0x2d9c0a1871d0f16 0x16342c8888d17a6) (w 0xb460582af10b2 0x7a4412883f0ed2 0x98c5cd8a85060e 0x2e0a0dac7c9006a)) (q (w 0x384441852b05c2 0x6d40d8836b1816 0xa8c04b802b003e 0xdac0708c0b0de6) (w 0x2e020dac1b100c2 0x2644a589f10716 0xdc40d880611106 0x69a04cc263036a)))))) (q (q (q (q (q (w 0x1eac2ae86350366 0x26404b86f302be 0x1f24030814900fe 0x2abc02340978362) (w 0x6c64db80468133 0x179c252875315fd 0x17620dac2eb0416 0x32fc33780a30e6a)) (q (w 0xa0604889c8847b 0x73c0e881cd06a5 0x14842de865c83a3 0x115c398871e8547) (w 0xb4c14b88c486a7 0x21c63a436b9192 0x121402344a58886 0xb7616e8046890b))) (q (q (w 0x11a170c2e1008d 0x17e402342e385c6 0x14ae2f380468a43 0x11a2a3c5e5008d) (w 0x159c023454d8bd2 0x16162eb85fa8acf 0x11a2c3c8fb008d 0x175c178458b8bc6)) (q (w 0x12462eb849085e3 0x11a23ec47d008d 0x122c02344818902 0x122624480468917) (w 0xbba17ac5d705e9 0xbac02342ef8bae 0x163e4de804685d7 0x11a2b4c5d70ad1)))) (q (q (q (w 0x290c02345c793be 0x174e52280468b97 0x11a2ecc7eb008d 0x175c51745e38e16) (w 0x179e49580468bcb 0x11a2f4cac7008d 0x2c9402345eb964e 0x17ee4e880468bf3)) (q (w 0x2ca22fec5d7101d 0x2a2c02346018bae 0x185653f80468c27 0x11a321c5d71721) (w 0x2e54023464595fe 0x195637180468c8f 0x307232ccc33008d 0x175c60f46678bae))) (q (q (w 0x19f658e80468cf3 0x11a341cc69008d 0x276c023468598a6 0x1a8e64480468d17) (w 0x11a354cad5008d 0x175c54246b18efa 0x1aee6af80468d73 0xd1a36acd97008d)) (q (w 0x175c15043478bae 0x7260e480468543 0x11a105c20b008d 0xcdc02340138026) (w 0x1b8e3e08046866f 0x11a18cc319008d 0x175c100414f829e 0x1b9e2eb883e8403))))) (q (q (q (q (w 0x11a379c961008d 0x175c650470b973a 0x197e32f80468e37 0x11a247c5d7091d) (w 0x26cc023471d92e6 0xcc619880468e43 0x11a389c713008d 0x2774023463f8c7e)) (q (w 0x1cce4f080468e63 0x11a39bc903008d 0xf64023473b93ce 0x1cfe4ec804687b3) (w 0x11a3a2c9c3008d 0x175c44d417982f2 0x114622880468baf 0x11a195c32b008d))) (q (q (w 0x2bbc0234767938e 0x11e0da80468ed3 0x6d6322826106e9 0x9863e288cd0ba1) (w 0x5d606a8175032d 0x1dae41a86f11051 0x1eca3b8c08f0355 0x1bc441047738366)) (q (w 0x14b41ff4779902a 0x135c3b986ee87ff 0x273c55c477d8f2a 0xcb428b8bd08f07) (w 0x188c410860908ce 0x209430f82c91856 0x32fc393877d09ae 0x18223bec5590e46)))) (q (q (q (w 0x208428e8c2b065a 0x32fc393882509ae 0x1a423bec77d1032 0x1824118838106fa) (w 0x206c615853318aa 0x6dc41284d70f9e 0x32fc28287270f13 0x20443d984d70a2e)) (q (w 0x1e24282478f8efa 0x1e2665f872709ae 0xe0430c85bf1041 0x18ec1f586b30c5e) (w 0x1f3c40d81b70686 0x182411887351026 0xd0e26b8cbf0e4e 0x1acc355869703b9))) (q (q (w 0xd0c41086410b3a 0x14a429286090462 0x206c3c48c2b0a66 0x209426b88130f9e) (w 0x15643918cbf0e4e 0x7763be88110f66 0x1e52118cafd0ee9 0x2f843aa43438ee6)) (q (w 0xeec25888e287d7 0x205459e80568963 0x2ec16088210ff2 0x20740a384d7115e) (w 0x2f62317c2af035a 0x1dc317869781de 0xd0c0d680b9017e 0x6b40c483a88c5f)))))))) (q (q (q (q (q (q (q (w 0x61c60b47738686 0x27a425088190752 0xfdc05d88250782 0x20743b98147115e) (w 0xd0c21a844d035a 0xe545ec40b18162 0x51c44c80b5030f 0x1a5c1a181ad103a)) (q (w 0x6b431780b1016e 0x17a42d240b58686 0x9240a283f903ba 0x2074014802b004e) (w 0x6b41d483431602 0x56462a86848053 0x19428988190a3a 0x2ab441280290fa2))) (q (q (w 0xde40c681831022 0x3ac3d983a90d12 0x6b41a180b5015a 0x36c01387d08053) (w 0x44c09e80ad80c2 0x6b440e80b10052 0x49a014c0b50686 0xd0c0d680c1030e)) (q (w 0x61e114855a8163 0x144440c87b303ba 0x1a241bc818f1022 0x36c05880a90752) (w 0xa41a187d101be 0x6b409e8027028e 0x1e3c39040a9816a 0x19403081250326)))) (q (q (q (w 0x9c054800900de 0xd0c0d68147027a 0x1dcc06040a9816a 0x2f640548029035a) (w 0xa61a180a901de 0x2f6458086610335 0x6b440e835506ae 0x1d409c81330686)) (q (w 0x2a60148343158a 0xa41a180751589 0x2dc05681908163 0xd541ab8bd91602) (w 0x2c40958343035a 0x14a41a840ad8052 0x1ff41d085570566 0x1f3c40d80570d3e))) (q (q (w 0x1fe405d89491026 0x209419d8981065e 0x11340148ac504d6 0x205441080b700fe) (w 0x2c44cb8bd90182 0xd0c05481ad015a 0x24143fe80ba816b 0x27ec0cb83c10a2e)) (q (w 0x2d43e8806300c2 0x2c0406080b7089a 0xd5c5628bd9104a 0x4fc4cb80f101d6) (w 0xa405480b1015a 0xa61a181ad103a 0xf043e8806313f5 0x20740c880f101d6))))) (q (q (q (q (w 0xd0c5808343035a 0x3bc1ca812680c7 0x18e1a1806315ce 0x2a62a684af0bfd) (w 0x1c9c49d86df033a 0x2b3405d89490c1a 0x4ec1aa8517099e 0xea40cd88190676)) (q (w 0x38c0b080e11602 0x1ecc3e880eb01b6 0x6b4412806300c2 0xfc01b80410686) (w 0x18e01480a70156 0xa401f8b010685 0x52459e8338814f 0x2bc16081910ff2))) (q (q (w 0x3dc09781290752 0xd0c05381ad0f66 0x1ca430640ab8052 0x133c22689490a02) (w 0xcec56282c3017a 0x1e3c3218c2b0282 0x2ac28b882500c6 0x6b405383430322)) (q (w 0x120c070873c815b 0xf0425785d90a9a 0x2b1416180bd0862 0x2c61a181ad103a) (w 0x2c44a084b109f1 0xd0c0c8881d0a12 0xdc0568013035a 0x29c40538063007e)))) (q (q (q (w 0xa4020881d0686 0x2b1447140638156 0x2074031807700ea 0x18e0558343035a) (w 0x3bc09a8bd90751 0xea2055c343035a 0x66c03a80af158a 0xa405380ab00c6)) (q (w 0x8c41f58343035a 0x18e2b38cb28053 0x1a4a053c1490d81 0xd5c00540ab8106) (w 0x6e400740ad86aa 0x2c61b58338801f 0xa7205ac1b30f3d 0x242c31381f70566))) (q (q (w 0x8442ee418f8342 0x2d1c2ee419d8ac2 0x3d406c84e48343 0x3d6259831519be) (w 0x143c10580dd0d45 0x1154410420b8bd6 0x8c647886ec8423 0x14443ca81490f66)) (q (w 0x135407b802917a2 0x82c2f384d7090a 0x12142e5426b903a 0x84447f43158bb2) (w 0x196426b8211902a 0x10140b583c30c26 0xc54371851104d6 0x121440e80290416)))))) (q (q (q (q (q (w 0x13541e1821084d7 0x1b8c20284850052 0x1eca108c65909ae 0x84407b80290b36) (w 0x84624285110292 0x15341f884ab14f1 0x36c07084d50d16 0x144403482110fa2)) (q (w 0x846242881d0dc6 0xa426b86f11029 0x253456c43159042 0x16d429a85bb0c96) (w 0x1a0c40887b30f2a 0x36c3e88a1b0662 0x84428b80290a16 0xc5434580f70cb2))) (q (q (w 0x13a430b4331890a 0x1cd427d843915b6 0x206c1a1ccbf0dd2 0x84428b80291026) (w 0x159c1ef83e1102a 0x76c08a87750bce 0x2c6c2a685ed04d6 0x1a2c198858f082a)) (q (w 0x84624283150cb2 0x18ec26c84dd06dd 0x13f401488131036 0x208422a82110176) (w 0x208401486f084d7 0x9ac10880bb0972 0xc1c06b82f084d7 0xbba18ac373032a)))) (q (q (q (w 0xa43bc4305860a 0xd4639185588663 0xea201dc03b0279 0x21821b5c0350dce) (w 0x15d453a436f88de 0x258a1f5c57703d6 0x296c25b43f18a9e 0x1ce21fbc1f10cbe)) (q (w 0x1a7c1f386b319b2 0x29944b3885108aa 0x23842c981ff0562 0x258c1f5824b190a) (w 0x19ec4df88f90b66 0x156437487110e4e 0x15ac2ba8cbf1986 0x207442087e30af2))) (q (q (w 0x7c40f781eb006a 0x14ca0f5c87b1106 0x21043f1856b05f6 0xfdc3338883103a) (w 0x21ec428803503d6 0x181c4ff8a1283df 0x207442087e3067a 0x1c443938a390d3e)) (q (w 0x7ac1fb8667197e 0x21ec4288455006a 0x7be44181ef09da 0x30c45a18a2b10ed) (w 0x330c393868d03de 0xfdc4418667197e 0x15d443d81eb1062 0x7ae01a881d0aee))))) (q (q (q (q (w 0x1572055c2b50155 0x9d459d41ef90be 0x6e43ae41f19892 0xf9e0e1819284eb) (w 0x140a007c00f0d59 0x20e3b181b90106 0xcce3ab83330eb9 0xd41f383d90321)) (q (w 0x1cd430c43d98386 0x351c3b143eb997e 0xfde3e1886d1066 0x7fc19482d31a4d) (w 0x18d404184ad0052 0x20e2ac86310aba 0x1ecc3da81ff1085 0x156431880830f86))) (q (q (w 0xfe64b388388107 0xe542ff80f107b1 0xf6601a8aad0a9a 0xa440c80c51021) (w 0x1d4c2a640c58f66 0xd40098171155a 0xb1452c8170886b 0x355c05c80b70862)) (q (w 0x58c0b2806100e6 0x15a42dc446f83d6 0x19c21b842e8943 0x1b0419c87b4886f) (w 0x83c5bd44ab96c2 0x47c61084ab12c6 0x5c41bc8395072e 0x10d40ee84a1086e)))) (q (q (q (w 0x1a40308149006a 0x11bc0b1806702ca 0x7ac45784f50386 0x135c5d287e6886b) (w 0x22bc03983e70a2e 0xb14069443783d6 0xe541cb800b086e 0x1cc21a81910226)) (q (w 0x4b40998131115e 0x70c09280f7098a 0x7ac01a80030242 0x250c36484488227) (w 0x4b65b084ab0aba 0xf0c09687f312c5 0x2e9406281318996 0x51c01f8239047e))) (q (q (w 0x4c056800b0922 0xde41ca838f072e 0x1cc4b6819107ce 0x7ac0e180350776) (w 0x20c1528962886b 0x16341f3805d00b2 0x3dc01a84c90946 0x1c5202cc0f70262)) (q (w 0x16423e83370ace 0x49421a83c1018a 0xc090811301ee 0xba202cc1eb006a) (w 0x2e9402c847b14e2 0xf041e983a906f2 0xfc1238239047e 0x44c21a81c30086))))))) (q (q (q (q (q (q (w 0x48409780f7024a 0x1660f580350006 0xc5a098c1eb0f99 0x91e2f382f50b0a) (w 0x91a174c4910025 0x1c841a280350bfa 0x1141db83f500be 0x1bc0e181950322)) (q (w 0x644038805d0016 0x49409780590262 0xd400181210386 0x2b202cc1eb0226) (w 0x70c02c814713a6 0x44c01a80030242 0x1794041405983d6 0xd40098a6300bb))) (q (q (w 0x1b421583c1082a 0x355c4b1809b032e 0xea415c807104f2 0x350a041c1eb0386) (w 0x62c5e242478006 0x118c16b84028317 0x91c0c5819714e2 0x2c120891f0252)) (q (w 0x70c09583a901de 0x32e40cb418b83d6 0x1741e0424780e6 0xa6c1258375048e) (w 0x3dc01a8cc30cf6 0xa7202ec1eb0386 0x1b2433d844918ea 0xf54123c55d1986)))) (q (q (q (w 0x2e941e084030786 0x4c0cb807308c6 0x26c5b0818b00ba 0x247c12082bd12c6) (w 0xea415780830016 0x44c0e1812501ee 0x3c407781290256 0xd4001812100b2)) (q (w 0x7c46b7405d83d6 0x3141fb869303fe 0x330c31a867b178a 0x2d8407b80350aba) (w 0x20e5d2838f12c6 0x4c404183d50b45 0xf0c096408388c6 0x10f42d586550e2e))) (q (q (w 0x26c4b1841300da 0xd45d280c508c6 0x146c6b7406d83d6 0x2cec69686350cf6) (w 0x7fc2ae8cc31892 0x31403683f70d26 0x2e9404183c1178a 0x3dc01a896316c2)) (q (w 0x1b60f5838f06f2 0x20e429d86050dc1 0x20e414882d106a 0x180c3e482b70a05) (w 0x23642c085bb07d6 0xf6432a84c90abe 0x1fc032808305a6 0xc9c19482650552))))) (q (q (q (q (w 0xde407b80c507ee 0x8ec0fa8ba508c6 0x83c2ac89bf0c62 0x62403682bd0fe6) (w 0x44c09480ef01e2 0xc0908131024a 0xd45568059031a 0x20e0f5805d071e)) (q (w 0x20c289806505b5 0x44c092806d057a 0x48407880ef0252 0xd41c78aad0006) (w 0x1740c4818d0262 0x45c069406d80b2 0x2dc0328397058a 0x62403682c5130e))) (q (q (w 0x164094805d0262 0xd400181210386 0x1ef45ea868480b3 0x258c5b084ab0672) (w 0x8fc5d280c5054a 0x2b40a3803f0472 0xe5c55681310306 0x5240e1803506f2)) (q (w 0x58c033816500c2 0xa4281405d83d6 0x1a4c3e140658f66 0x11243dc406d8672) (w 0xf0c2ae83390d92 0xd4032806d0b1a 0xabc4b18b61174a 0xaf411a80838752)))) (q (q (q (w 0xd5c48f83a90482 0x1ed204dc1490386 0x4c19c853f05a6 0xcec0958199018b) (w 0x58c0b2814901ee 0x70c16386710106 0x26c001821f0292 0x5c2041c03501ee)) (q (w 0x3dc19d812b018a 0x1141a28170818b 0x45e0058bdb01de 0x3141d480830572) (w 0x17404d81490386 0x44c02c816502c6 0xd400181250242 0x3dc03281eb01ee))) (q (q (w 0x2b408b4083806a 0x70c00182a90572 0x179435d411783d6 0x1b4231843d0782) (w 0x2f6c0c280f10016 0x16c04189e3028e 0x3141d48671055e 0x5244b18b6100ca)) (q (w 0x1a404d81170386 0x19c07b805d024a 0x164030816502c6 0xd400181210226) (w 0x12bc2c2406583d6 0x5c400982f5062e 0xb0c1d181290016 0x1840e180bd0172)))))) (q (q (q (q (q (w 0x58c02e809b00b6 0x484089805902ca 0x3dc01a8003024a 0x2f6c005406783d6) (w 0x70c1d48d570166 0x4bc598406d83d6 0x1840e1806700da 0x16402e809b00b6)) (q (w 0xd400181210226 0x195202cc06501ee 0x129458b405d8ace 0xf02032c68f1986) (w 0x7ac457406783d6 0x20e0f584cc80db 0x3204dc1eb0ba5 0x7ac005400d83d6))) (q (q (w 0x1e0f580068017 0x29c2059c1eb1131 0x7ac2f440b983d6 0x3160f58a8e817b) (w 0x2d42089c1eb0e85 0x7ac5c1411783d6 0x4b60f58b808253 0x2e1a097c1eb0c29)) (q (w 0x7ac620413183d6 0x62e0f586a2830b 0x2a720c6c1eb18d9 0x7ac18c419983d6) (w 0x8ee0f5866083e3 0x345a13cc1eb1981 0x7ac47142a983d6 0x5ce0f58172858f)))) (q (q (q (w 0x1cea16bc1eb0f21 0x7ac23842db83d6 0xebe0f583ae8633 0xf5a1e0c1eb0961) (w 0x7ac05643d783d6 0x7ae0f5820a815b 0xc92105c0ef0321 0x1fdc23c41038206)) (q (w 0x22e40f78495019e 0x166c026808f0796 0xd442ee40cf8a06 0xdc42af89950592) (w 0xa3c4768cb30e66 0xae45c487b50716 0x15942a641ef857a 0x2e40b08194864b))) (q (q (w 0xf66361806686a3 0xeb41d586c91125 0xeae2ae883b108a 0x18e2b3806303d5) (w 0x29d21d6c48d0135 0xb762b381e905ba 0xb7413f821305d9 0x8ba109c5670e16)) (q (w 0x55c0d342dd8c5a 0x47408b43eb8116 0x61208ec3b9090e 0x2cb449043b98a0e) (w 0xfde03f87d90d5a 0x1412201c8170ed9 0x79c12c442b89e2 0x10d63ed84bc84b3))))) (q (q (q (q (w 0x10de03382db16a5 0xc1ed863f0179 0x12243a2809a817b 0x84a21ec5670012) (w 0x348a109c2ed0ffe 0x994109865503d2 0x10dc1da8b5f085a 0x32c2b3867d08fa)) (q (w 0x133a109c0bd087a 0x10de16d843708fa 0x32c21680fd0425 0x2f421e84370ace) (w 0x75c03585e3006a 0x10dc5af80bd087a 0x162c26a406b8ace 0x3f640283db05b2))) (q (q (w 0x7340e98d030fd1 0xfac48584be83af 0x18ec282863508a6 0x287a109c3ab0aba) (w 0x111c225862508a6 0x157428186c90216 0xeac3f742d98756 0x10de28b8912885b)) (q (w 0x302225cb451451 0x118e5ef8137059e 0x22f4009801108d9 0x118c093819b0292) (w 0x6cc3d3838f00ee 0x1704280844d0f8a 0x21bc43c87ed0a3a 0x223403684f709ae)))) (q (q (q (w 0x6e43e24011835a 0x44236c76508c7 0x15743728915121a 0x2154008c4d710de) (w 0x2e45e1819888df 0xe3c0e1846f02ce 0x2152238c06d09ee 0x11e63e28149069e)) (q (w 0x265c24988ad10dd 0x28fc2698025174a 0x1b1c65580810232 0xd41c781c30f8a) (w 0x2063b2846308e2 0x2040b38cd508f1 0x97435c40818eca 0x1a45a543938726))) (q (q (w 0x1a613386a90ace 0x118e0b4816b0d69 0x11c63d381b30f89 0x1f1443c87ed0095) (w 0x58441a82d30f4e 0x12e41083ab02d2 0x7ec5a1833f1119 0x42c02786210c4e)) (q (w 0xdec238859b0eb6 0x232431a863106fe 0xb4c2ae85590cde 0x52443c87ed0186) (w 0x1e9c0b488350f8a 0xd4410888502c2 0x36c0d8437b8756 0x22c04782dc86ff))))))))) (q (q (q (q (q (q (q (q (w 0x193449a885509e6 0xdfc431810f0d8a 0x52427e87ed0186 0xdec01a88210f8a) (w 0x1f140a489c90756 0x12a16ec16108e2 0xb7407080db128e 0xb7639b82dc8097)) (q (w 0x12c4b1828110a9 0x11c43e2814905ba 0x6dc185404b82c2 0x145c26b888d0682) (w 0xc2e0db87c485bb 0x19c1f088550686 0x1e1c2a685ed095e 0x21e40c5811501ba))) (q (q (w 0x12c288851713ca 0x21521a1c3ab0916 0x1c642a6435386a6 0x71446b814701ba) (w 0x8ea1bdc04101d6 0x4cc1678d0900ea 0xdfe0e2835506ae 0x11921f0c9290a99)) (q (w 0x108c19f861b0702 0x1ff42ab865d129a 0xe5418b85ed0ab6 0xb1c06e83e105ee) (w 0x3ac020837b06fe 0x71444685170fda 0x43c18588f4858f 0x6e41a9437b8f8a)))) (q (q (q (w 0xdec3c382c70eca 0x145c4f2852f0172 0x20d4245804b0a22 0x149c43187c5021e) (w 0x22dc48942c78686 0xb1c3d384710a6a 0x122c02585110a2e 0x1f14087888d106a)) (q (w 0xd4410834310c6 0x13942d78376858f 0x145416380050b0e 0xb1e004804b0916) (w 0xd0e37e84410c75 0x2dcc2888517069d 0x70c3b288550f8a 0xd3e025800502da))) (q (q (w 0x6b40e088cb0f4d 0x1e9c23888ca8383 0x70409e804106a2 0x2458d80d70592) (w 0x1f1408787c5000a 0x2458d80d7069e 0x208441a80e5000a 0xbbc18181e9060a)) (q (w 0x7064318035058e 0x1e1c16485451119 0xd443181c11042 0x70408b8b208383) (w 0x140048b1b0096 0x2c6c0c241c181ca 0x244f289b1000a 0x6160e0804b01ca))))) (q (q (q (q (w 0xa6c19d81ad018d 0x1f1408d8a4911ee 0x156431a892d0c62 0x98c4b1855d0af6) (w 0x2084164824b06d2 0x11c450040c785ca 0xbbe4b187c50236 0xbbc2d98c630ad1)) (q (w 0x34242e280c7112e 0x279416f82c714c6 0x12c07282e51042 0x31e0c288630382) (w 0x2232072c61f08e1 0x31c1b94185886e 0x92c1de41c18096 0x12c08b811d06ee))) (q (q (w 0x26c208bc28f10aa 0x3dc08b8863030a 0x32fc37487c50a9e 0x12c4f780e510aa) (w 0x208423888f681cb 0x46c3e28035071e 0x218c56889630382 0x157431a80e5090e)) (q (w 0xf72072c0c70096 0x81c22783cb0b6e 0x18ac31686651156 0x140c0aa808f0686) (w 0x1574364854f0b36 0x2b5c4b141178756 0xd8208ec07f0236 0x29bc1d4418586f2)))) (q (q (q (w 0xb7e16081c1854e 0xa2c2278cc70a01 0x1fb437e84bd078a 0xeac2ae86db10f2) (w 0x258c0fe8ae10a4e 0x47419c815505be 0x45c0d681b90eca 0xcec19481f50456)) (q (w 0x14fc374869b0c62 0x30c65f855b0ab2 0xb4c42a88790fda 0x43c16380e5106a) (w 0x30e1d587c510c6 0x45e1ab83551a11 0x30e06180351041 0x3fc29f83411119))) (q (q (w 0x208416987c50f0e 0x3ac3e587a6823b 0x2084169811d01ce 0x12c2ad869b006a) (w 0x1f1416380e5106a 0x12e0618487018e 0xce2061c1ff0205 0x2252063c7c50236)) (q (w 0xf82072c6490dd2 0x2540a380df01ba 0x7a40e180eb007e 0x39e07286c481bb) (w 0x1d02081c7650372 0x36c04a81411556 0xb8c18b85211946 0x40c06e83191a12)))))) (q (q (q (q (q (w 0x15043d381c301d6 0x2084025886f0a4e 0x2563e28863006a 0x5b41d480db02f5) (w 0x2540f38d57072e 0x1e9c0e180eb000a 0x12c43785270a82 0x1f1443180351042)) (q (w 0x38407180a8812b 0x1d9403a819b0322 0x45c18c80e70372 0x70c04a835706aa) (w 0x149c2a087a701d6 0xd4410804b10de 0x39a04ac7c510c6 0x149c04a8787036e))) (q (q (w 0x1f14025886f10c6 0x69204ac0351042 0x243443740a981ca 0x4c06a40e58096) (w 0x6e43b280770096 0x122408a84cf00da 0x1e9c0db8787012a 0x3940d687c50366)) (q (w 0xc6408b80dc81cf 0x1d943d380e7072e 0x6dc0dc81b30f0e 0x133a06ec7c501ca) (w 0x37426b88a5022a 0x204ac0950912 0xeac31540018756 0x3961d5862c81bb)))) (q (q (q (w 0x19fa073c3ab0d55 0xeac35941038756 0x4761d5865a822f 0x18920a3c3ab0c41) (w 0xeac2ca417b8756 0xb1e1d589fe8457 0x2b0a16fc3ab15c5 0xeac57042e38756)) (q (w 0xbbe1d5874685cb 0x2822182c3ab09c5 0xeac663434f8756 0xda61d583c686a7) (w 0x289a1bdc3ab0ce5 0xeac485437f8756 0xf1e1d5854a877b 0x127a1f0c3ab0ca1))) (q (q (w 0xeac30b44238756 0xfa61d583e8886f 0x1d82066c3ab0199 0xeac45544418756) (w 0x11e61d584ea88cb 0xbea20dc3ab0835 0xeac26142fb8756 0x127e1d584be8927)) (q (w 0x63a250c3ab0a79 0xeac067418f8756 0x5fc5608cc2819f 0x338a1d5c82112c6) (w 0x12c04a84a58d8e 0x36e35a858701b6 0xdda255c7c500d2 0x166a256c4630d06))))) (q (q (q (q (w 0xde434244af8366 0x21bc67185230fba 0x2402c87a7095a 0x12ba256c7c501b6) (w 0x2402c87a719c6 0x14e2257c0f701b6 0x118c28889e5042e 0x12bc1758059090a)) (q (w 0x1f1425584ad01b6 0x85e231818a81b7 0x21bc67188e70145 0x225c167898688c7) (w 0xfd423181c30102 0x4423384d307be 0x1cc410b88551642 0x1fec28242cf81b6))) (q (q (w 0x12ae47384630366 0xb244b1817f0651 0x1e9c1c786c7036a 0xb3c3c380ff110e) (w 0x157431a886f1042 0x36c10b8cc30d1a 0x12ac3d341b5806a 0x36c10b81b5117a)) (q (w 0x2540a484a4836b 0x6d204ac6b50b0e 0x36c10b809500d2 0x10c467f40958f8a) (w 0x71c46986e301b7 0x1d9c036870f0eca 0x9442a865909ae 0x1bb20dac48509aa)))) (q (q (q (w 0x1ba404a865909ae 0x6d43c381af0c92 0x6be04a80351042 0x135c0d780f70461) (w 0x1e9c0b7865908e2 0x52404a80050006 0x6dc45280a882df 0x3dc08c80a98f0e)) (q (w 0x281c05141af812a 0x21bc28e88550022 0x1e1c07f80a88023 0x59c43781af0022) (w 0x52401a882102de 0x257c04040118f8a 0x4c231838f0386 0x19c23784cf08ce))) (q (q (w 0x56c08c87c502f2 0x302a040c0950022 0xeac671812d071e 0xd0439880ff0152) (w 0x20843c3886f111a 0x2f400887c5006a 0x1532040c081012a 0x10e42f686f512d2)) (q (w 0x2234185834105ba 0x46428b87870f8a 0x62c28884d701ee 0x4404084850cb2) (w 0x4601a8821012a 0x2e8202cc00900b1 0xd42fe408185d2 0x2a60f68392812b))))))) (q (q (q (q (q (q (w 0x1f143a6801b0f85 0x5be458878c8037 0x7e20d7c4850a21 0x1c4c0f541b58b32) (w 0x1b4c403896683f3 0x3dc3198966842f 0x8c62f3868b0786 0x1f6a167c5b708c9)) (q (w 0xd8a16ec3e30842 0x1dea174c36100a6 0x1e1a185c8590682 0xd8e3bf851d148e) (w 0x320a1c9c2c11ad9 0x19f21d5c397072a 0x115414244318ace 0xf2c2708686850b))) (q (q (w 0x118e1e589908873 0xe7e3c384f3073d 0x28a131c26312c5 0x10741ee446f8292) (w 0x1574364844f088e 0xf940a3849e894b 0x13fc44884470032 0x22ea255c3eb02a6)) (q (w 0x14408144ad8a3a 0x84c273810280a3 0x157431a83eb077a 0x12be68c87b48427) (w 0x12c63c581b70f91 0xa4259c3410a65 0x1ec447944b7806a 0x12c447287b90dc2)))) (q (q (q (w 0x239425b81b70f8a 0x63a258c1b70962 0x232433d837d049e 0xa40588cc30d82) (w 0xe04360418f806a 0x63e01a8029031e 0x26146ab44b782b2 0xde40c344bf806a)) (q (w 0xb1434483a90eee 0x126405141878efe 0x64551819f1166 0x15542a9845508b6) (w 0xecc2c18693036a 0x32fc39381ff0b26 0x178a0dac559137e 0x2742e884050b76))) (q (q (w 0x1e143bd809108aa 0x157438886c9036a 0x1dfc3c084b5197e 0xea41608963055e) (w 0x61c63583950f0e 0x1db401a80290f16 0x35b425f81ad01da 0x28a0c3c4b10376)) (q (w 0xc0c2a641b588ce 0x119c2374303861e 0xc0e1868303032a 0x3cc05181491945) (w 0x1532079c46708fa 0x3cc23587150d9e 0x31ac12282370e16 0x4c1b184d70606))))) (q (q (q (q (w 0x12fc01a81ad0ef6 0x14740c38d6d0376 0x3ce25880ed0efe 0x3cc1c780a10eed) (w 0x2866b681bb0962 0x564169851d0431 0x3ce1bc838f0eee 0x139c61880e70be1)) (q (w 0x1c8c2df82cd09da 0x128415185330e4e 0x17bc65f8559095a 0x1dbc3c0833b0f0e) (w 0x3b43bf878b0142 0x31ac11380350052 0x35b425881bb097e 0x6b463582c50752))) (q (q (w 0x2840798d6d097e 0x1dfc0dd876d0f16 0xd401484b101da 0xcfc2df86a0830f) (w 0x14742508c55095a 0x1e1c0bb876f0f02 0x12dc01a80290376 0xea4160878712c6)) (q (w 0x35b43b78781035a 0xa40dd876d01e6 0x1dbc25040f3806a 0x28417b80f30676) (w 0x61c076877f0f16 0x2f2050c4b10f0e 0x15cc31340ed8542 0x93412785dd028e)))) (q (q (q (w 0xec4079c1cf05a6 0x64418387dc830f 0x29d210cc39500de 0x5ec35b42378ace) (w 0x2c46958338848b 0x46402c81e08547 0x7844c3842e859b 0x10cc21480c50542)) (q (w 0x1b403b80b70182 0x1baa0f0c03f09ee 0x21cc41c85010452 0xce2114c7c90d02) (w 0x178c43642a1877a 0x256c28e886f0dc2 0x8a465f86e90a02 0x10cc21480c503c2))) (q (q (w 0x135c27b806d089a 0x51418881890302 0x255c166813d0306 0xfc1ab854306f2) (w 0x6b405082c5123e 0x1dc482892e818b 0x2dc05f80ad05ae 0x3c409a812b1522)) (q (w 0x18405bc3a902e2 0x1d40cb817501aa 0x362c1d483551a96 0x3140d680a10a3a) (w 0x4e419740618a2e 0x60603a81e30336 0x5cc19d866903e5 0xd540c08c2105ae)))))) (q (q (q (q (q (w 0x6260b281610752 0xa944b1818f0d69 0x5cc0f586a50396 0x308416b8b77031a) (w 0x2841aa80351712 0x7860b281610292 0x6240f0897903c5 0x3140b081650aa2)) (q (w 0x6b41d480610a2e 0xa9c04f41898142 0x19c26983ef017e 0x4ac16b818d02e6) (w 0x1bc0788139026a 0x65c492807700ea 0x2841d483550312 0x4ae28b80c5035a))) (q (q (w 0x119c169867910c1 0x5cc053851082e7 0xe5c6108b7703d6 0x1840958379072a) (w 0x31401a80290a2e 0x7ac62a8c0680c3 0xde41ca83971842 0x29e03080c5006a)) (q (w 0x14fc43084d714cd 0x2ddc16985ef0aae 0xa46108c0703d6 0xd5419d80c5006a) (w 0x2840d680a70752 0x2a4405c81808257 0x5ce0f1803702b6 0x2e409a89050181)))) (q (q (q (w 0x1640b281970322 0x284095807502e6 0x4ae0d680a70752 0x3ac1a884f7179d) (w 0x284053812b022a 0x4ec26740a7835a 0x5d4093823b01c6 0x454075800d00ea)) (q (w 0x128c04041278012 0x2db2095c171099e 0x4ac036813b0166 0x1c3461040b382e2) (w 0x20405b8655128a 0x3c409c84cf0922 0xd54093873d0166 0xcda059c0350752))) (q (q (w 0x5644b1818f036a 0x1a940e58d090262 0x78c3ea86ad03b6 0x46402c81330fc2) (w 0xea41aa81270166 0x3140d680350142 0x8f2059c0a700c2 0x2ddc610865502b2)) (q (w 0x295c18c8d8b155a 0x2cc1bc8395072e 0x31401a8061014e 0x44c1b5864680c3) (w 0x2a2053cc21031a 0x4c0c040b3806a 0x2cc0f180371522 0x5cc1c7815d07a6))))) (q (q (q (q (w 0x29c03a815d11d2 0x1841e9838f06aa 0x18606281ad0142 0xb0c154811306e1) (w 0x29e08c8a3280eb 0x29c0f281630431 0x6b403a835501de 0x1d60508061018a)) (q (w 0x31403a821d0019 0x4a03ac0610586 0x64407083170e36 0x104057835101aa) (w 0x3bc08a89570282 0xbd438d8316815f 0x6440cd81650026 0x79402c806f0282))) (q (q (w 0xd5407780a7015e 0xaa45c9406f806a 0x1d403780a79842 0xb0c06281ad0142) (w 0xe54053406f80c2 0x31403082c300de 0xa1c0d98b8880c3 0x6cc030802080df)) (q (w 0xffc3d8825880eb 0x29e3c68b8f095e 0x1b4c3de84d70461 0xb244bf40af829e) (w 0x2bc3da825d06e2 0x1f243d887c303fe 0x12841c28c548167 0x258c05980b78a5a)))) (q (q (q (w 0x1eb419d87c5014e 0x1f2401a80290f1a 0x6b403a82c30752 0x184050891f00de) (w 0x1f0c0ff80ae80df 0x1d63d680b70f62 0x7fc10b80f7064d 0x2a7c31c85dc814f)) (q (w 0xb4c54487c9132a 0x11fc24485ca815f 0x62a059c655155a 0x153455680e1022a) (w 0x1ef430d84850bda 0xde465f814f0e6a 0x12bc29680af016f 0xa41c6827b0512))) (q (q (w 0x1bc1bc80a1006a 0xe62057c0610f1a 0x2bc037806118be 0x2be0d9802080df) (w 0xb1a037c06100de 0x1d41d9833f08ba 0x187430d87c30bea 0x32fc1ff87350f62)) (q (w 0x14b41c187ad0f92 0x3161ff87c880eb 0xabc160807512c5 0x14b406280b70752) (w 0xd401481ad0f6a 0x284037835505ee 0x6cc030802108e2 0x1f0a03ac0610042)))))))) (q (q (q (q (q (w 0x1ccc12587b111c2 0xc6c0d040b792c6 0x189c37d866b198a 0x12841c3833f19b2) (w 0x1c8c05b85ef18aa 0x14b466185590cf6 0xa43df87ad0f92 0xabc1ad82f7006a)) (q (w 0xea416089630042 0x1d423881ad0716 0x184050806f06aa 0x1a7450c85dc80df) (w 0x840d9806e80eb 0xf84150406180c2 0x9340fb81fd0c4e 0x19ec14d829d049e))) (q (q (w 0x34a41d4406f9986 0xd5403081bd072a 0x79205bc1ad0142 0x3160f4816d022a) (w 0x2e4040802509a9 0x4640ad813d0782 0x1640624081800a 0x3bc1aa81e902da)) (q (w 0x10ec02f8952818b 0x3140408c7f0336 0x2840778355016e 0x6f41ca81ad03da) (w 0x15a44fc40d580c2 0x17c06a8cf30dc6 0x169c0ca819b0a1a 0x2dc062815b0102)))) (q (q (q (w 0x7b41aa80ef072a 0x6f405081ad03d2 0x9f44f8408180c2 0x3c09683a905ae) (w 0x6540cd816502c2 0x1a05bc1bd035a 0xee08c82d70076 0x4f415e823917d9)) (q (w 0x3a062c1ad02da 0x6f4050811500b2 0xe6c06240d580c2 0x2dc1cb803b01aa) (w 0x1840de80a1035a 0x31405040b78102 0x133a062c0d500c2 0x34071807900da))) (q (q (w 0x6540cd805b001e 0x35406283570736 0x1840de80a1035a 0x9f45c640c58102) (w 0xec1cb819b02e2 0x2dc0628005025a 0x1840de80a1035a 0x9426940b78102)) (q (w 0x1e4036813f018b 0xea2093c1190076 0x4ae1ab813d047e 0x1e41eb88bf0105) (w 0x3c071812b001a 0x66c02d812701aa 0x6f405081ad032a 0x16d202dc08100c2))))) (q (q (q (q (w 0x2f52041c05f0876 0x49e62a86c11a4e 0x52407180e10a9a 0x24a415b80830326) (w 0x9a41ab814100da 0xd401480090632 0x3541c78379016e 0x6f402d83970076)) (q (w 0x6b4050808100c2 0x2f5409386848107 0x6f41c783790f7a 0x1d7205bc0350052) (w 0x2dc0dc87570612 0x1cc0c981490ab6 0x2b40a0806d056e 0xa4041800f155a))) (q (q (w 0x3541c78379006a 0x6f402d83970076 0x6b4050808100c2 0x5940b0800e80b7) (w 0x17c0cc4073837a 0x4f4021807307ce 0xec06a839b02da 0x6f405081ad072e)) (q (w 0x10e02d808100c2 0xf4012898900cd 0xec03c806d027e 0x6540cd80730232) (w 0x2840d6805b0086 0x960408061037a 0xf627b81191745 0x4fc021c3f509a5)))) (q (q (q (w 0x2e427b803d01aa 0x1840de80a1035a 0x13dc021403d804a 0x145c54f80128087) (w 0xde415b8cbf0e6a 0x6b402180450256 0xf401280610142 0x14cc009404381aa)) (q (w 0xadc26b833b007a 0x10c09e8025027e 0x28403081ad01aa 0x33cc05480128087) (w 0xf401a82830322 0x6b4040803b072e 0x10c03081bd004a 0x6e43b1405b8142))) (q (w 0x1c9c40289511862 0x1d645238cbf09ae 0xcec28b8ba508da 0x9401e80130bde) (w 0x16c1d482b70232 0x204021803b072e 0x18405081ad037a 0x4b)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787947744971800582),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413281),(8,118210050277488),(9,121510666362994),(13,1657451116373598238),(14,59485062437019639940397353020015870024),(16,1277980),(18,14429618209),(20,12214255649),(22,102816082485383),(23,1908873),(26,183),(35,124257364500594),(37,14698045552),(40,117270269065095413030780960),(43,34155401422926848578674702),(44,10537328779),(46,127005674061938),(48,14429593633),(49,8523382168581922218098),(50,8486322008206633984042),(51,14228750536),(52,127006143504498),(53,127008022642802),(54,119311441690777),(55,2028387053914451414550603089829902),(58,33800682143498843958449921802457903283449052364834),(62,111611974221965),(64,14429888545),(74,842266599142604915),(75,102816082419832),(76,842266599142613106),(77,127007821807730),(78,1504264403250921486),(80,14429650977),(81,50583642456090),(82,100953386305342292135370766),(83,7261870225915882372859095769604143),(85,4169428061659701960721),(86,101716369547403),(87,10469253151),(88,34758794277445106609111062),(89,559613884493503200033085005938),(90,981870486713802783),(92,121510733349021),(93,1753174),(94,127008022519922),(97,93696215596118192817561625),(98,972895727079465095),(99,61575805485078),(101,9799024774),(102,34456525915544701768908806),(103,2312449737668424247267662166745110),(105,7674638252319962136712),(106,118207634522145),(109,8154384206473894936712),(110,1823976541990764550),(114,1841990940500246534),(115,1824012830304206920),(118,1040451375119589511),(121,503637012683250568798615480422418822086662),(122,1103506163989913714),(124,115458788237401),(125,12322934004626561294350),(126,8523364134390055624818),(128,1035883992542601231),(129,1747451636638908488),(132,11437373171306787553299),(136,118477903405421912725274630),(137,98968060395688),(139,1837523629186318408),(141,7516577807),(142,1769969634775760968),(143,15168151722),(145,124259512213643),(148,810746351097077906),(151,1040450825297166450),(163,1751918947952836614),(173,118210990121095),(182,455612715245090992391564951686),(183,85767275937822),(188,968391028141899890),(189,1769933346462318598),(190,203417369329699),(191,1035927977369919527),(194,1414234190802993194),(195,4125794401421121043079227024865435404541706246),(197,986406526230118514),(198,98967590625448),(204,986399382491603098),(206,8195009662498524279108251458830375),(210,1288047087694594070),(211,1288047087694594062),(212,1288047087694561294),(213,1288046537603203086),(215,990912328974418034),(216,1035946121862733938),(221,10470228001),(222,10470162465),(223,15168037003),(224,777481961752963220729441509426),(228,80273610948722),(232,247723820377620494),(234,1040455768535548038),(235,1612415116274950179),(236,98416089710726),(237,124804368777350),(238,119309226369078),(239,14905419600110310195234),(245,8338914727845095194738),(247,97318523584542),(248,69823546729544850863652978),(252,8338914727844826472562),(256,7852679246),(258,12618117938602933084182),(259,10847144907794660253702),(260,1941645),(261,56826191963904516446953612),(264,986406528108871734),(265,164713282785576419195440857789105092943895),(271,819750800968704134),(272,842274296999182481),(273,7933045803835532099719),(274,1035927981531652239),(277,1012735900393213761052850970642),(279,1010262439420710375717817466898),(281,119856968728666),(283,8560329681782390980722),(290,1472695771055865862),(291,69519949603010464140615694),(296,1342097980676988938),(297,1819486138248028170),(298,12550791341),(300,1035927981665935533),(304,1657403834957692958),(305,12550758446),(309,8080493622094429863959),(312,66196436950010233708871694),(314,981863889644036127),(315,79172890517519),(316,8043622688235273388188),(319,124258371403944),(320,355810211233259546),(322,66196436765362096076742670),(325,2332724718724998253256490438705158),(330,3288653839),(332,11142090152090762821673),(337,56219293610941029929926678),(347,9664659489),(349,117659959230487),(355,34156176172663297475412002),(359,1010260021052575824295135666246),(363,101716369547399),(364,138849496507191171376971297960972481839114),(365,127008157302898),(366,2028471242300673572443619741220870),(367,14942272545964605792262),(368,102816485367922),(369,36574323090422466678685730),(370,15089702383366206349318),(371,1414232548045340722),(372,1414163272303001611),(373,102816350888050),(374,837769598330101906),(375,517290344560671891711789746312284874416162),(376,819754100241612915),(377,13909362977973501091862),(381,2454458798286810478809611841757218),(384,127243722429311588778786836),(386,62476170260689333168994633920605913122),(389,83568118669367),(393,684613669787197518),(394,544750443698991235197847158899),(402,995410979054829682),(405,124259511984242),(406,4464630041924313251928),(407,118761685377159),(408,12214534198),(409,856720400505489511869548060688),(410,571996609764109550677863374870),(412,17044175241230),(417,3247018813573319278607),(418,14832845001),(419,1017933926671949939),(421,463901001343385614),(422,103366643605651),(423,222657816272968),(425,224307083714632),(428,3813556026193075980536481566605326),(430,91276150149420264703877134),(434,96768768565387),(435,1585333594590093344),(436,8276050093369653776255705552617482),(439,522480784801194034),(445,247605841542282424690913067039),(447,14942074387581001416719),(452,111834198644026181065531442),(456,117655462436947),(457,97318524354593),(462,62127708831773),(463,103371643763938372161822775),(464,66527433523256),(467,8486475169636828995731),(469,851272699087028240),(470,8523377664434552062066),(471,126456387985550),(472,29922832695026112912244742),(476,8154447287109207810198),(478,14351814606019314769930),(479,12618608874393092939858),(483,247605841542286926641138581510),(487,8523413684433464967307),(488,12027664488512367419398),(489,842274297200484505),(492,1040455772965273766),(494,6174670880),(496,14351832620417824284678),(500,34760307072588737579048989),(501,10551947481160811274251),(504,783669768019501078),(505,14630469713),(507,80273610948623),(508,108205723553268118529196070),(509,663582),(511,66528171483165),(512,116006262300722),(513,1585350637892403230),(515,2089335804690251615226250368565254),(516,10552357351066153451611),(517,1486230763086635018),(518,1486237360156401674),(523,1558331239084736590),(525,15054128486197316149280),(527,126450682568733),(529,30225322453892447301099559),(530,64684246315537051739750414),(531,1855545174051389472),(533,66526627758105),(534,2028456387322359838346022978994186),(536,8523341620242357043314),(538,3813563557349565451057300626683036591835922438),(539,940869492838178916226250186824),(540,31133049944347491539558414),(542,1040449721288671346),(544,3925385788800568782393502155759018305137000454),(545,8486322008206566809616),(546,12322785372643846045710),(547,1504246261309063182),(548,1504246261309030414),(549,1040449724912812182),(552,1017931727379685490),(556,34155954825249060334985233),(560,6775032974612055878588697816588305),(561,463918595677175822),(562,1837523629521952844),(564,1017933375103950986),(566,9664593953),(568,10469900321),(569,1040428282691068039),(570,409875398806208543),(571,12470404365078758055954),(572,299611715936415142285970522137),(576,120410819158130),(577,1022419930287661190),(578,120410953375858),(581,120410684416114),(583,8080637785666051260531),(584,981901281160478835),(585,1837530777085739040),(591,1747451637243011144),(594,43435876941838),(595,7859263322892843270280),(597,3724613747799608054975243769990684050920300571),(601,544998782736457753),(605,1558296054712582170),(606,1540279456911474710),(607,95118293139601),(608,1540278906820018198),(611,1558296054712647754),(621,15638077608),(626,124258908258418),(631,86446239720557494717898774),(637,193520221159456),(640,193520221225040),(641,17594266599438),(642,6174736416),(647,1017933926738837618),(652,66499000275189672045895722),(655,97318524092432),(659,14362214489),(661,134155586650226),(665,66528171720760),(667,1040455773166362759),(671,30790016974870),(673,842269898684211353),(675,134155586912370),(676,34155548960833047976206358),(679,355810211233259542),(684,420),(685,416),(686,428),(688,23757373539),(689,23757471843),(691,15504007282),(692,15436898419),(701,424),(703,1558361475721683018),(707,842271545871089778),(708,127008760848519),(715,32438948806682),(717,17594266632214),(720,13282160193960348811304),(722,15638249672),(724,69519950035413761118060678),(726,14362542169),(731,1504253408134668358),(738,15906472108),(739,1017933926604423282),(746,102816082641057),(747,950359589014364275),(749,127008761045127),(764,1017933926738862194),(765,127007284871282),(768,6899902034917157068915),(783,120409074057373),(785,1666398390298755122),(787,14315123789751604543522),(788,126449676247070),(792,3449143),(794,3514655),(795,3547451),(797,5906235424),(800,544999334170386520),(802,846779544618819698),(803,124257230536818),(804,3383583),(809,1585355589789032478),(810,124256894992498),(811,120409073991837),(812,986407080079450226),(826,117660227149882),(827,166029410197518),(829,3547439),(830,8338874179505261527154),(836,842274297200484497),(837,986407080079573106),(838,3547447),(839,26391433527334),(840,247605237042488134778759692312),(841,463901001410535438),(844,32989308600346),(846,11437526291494759424041),(851,10201301024),(854,80273610948638),(855,130871532847266911867846670),(856,990912327095312498),(860,6936818044912748806259),(864,517946946456313882),(865,127008761258150),(866,10551929453568162258970),(867,102816283861146),(868,3514703),(869,24181431311140196295327758),(870,3187027),(874,986399381082292338),(875,12322934004626561294410),(876,1711471770370728028),(877,3514711),(881,990912328974811250),(882,3514715),(883,6936818046562150465651),(887,5905842205),(888,62128313196576),(889,127007687327858),(891,409860003831472150),(894,48384350666774),(895,116560246309013),(896,255041945254986797511415685134),(901,127558852329586),(905,1017931725836279922),(910,990912329042026610),(911,10551893412126692392977),(913,3449203),(914,396364600662482975),(917,13577330621536019390544),(918,120960977617101),(919,1035907085977919535),(920,102816485163122),(921,102816485294194),(923,127003996086386),(927,6899870498173819601010),(932,12322785372643577421855),(936,1585317101915709472),(941,10551803340134145040398),(947,986406525491798130),(948,1040449172807925874),(949,102260487438368),(952,10551893411576601034759),(961,517963990832963606),(984,15503081502),(989,34155401386880458299793430),(1000,819735405792378934),(1002,837749804301860922),(1004,80273610948686),(1005,2028471242300489109506482273075206),(1011,6174736464),(1017,96768768655499),(1022,66526628208720),(1024,4169360520860974448654),(1026,1040450275608019079),(1028,27112816739),(1043,11142342353119804121105),(1054,56826413126651923451830359),(1057,11437499272096353927190),(1060,102815478431790),(1069,85768148754511),(1072,63779392602162),(1077,10551893420373029634070),(1097,1504264403250921542),(1099,102815746990234),(1102,3383655),(1103,1585329197415661585),(1104,1585329197147611168),(1107,190221619118106),(1112,5368971293),(1114,8486484160886587252763),(1116,463919145969901590),(1117,66528171884636),(1121,981886980864598043),(1123,1666398390298886194),(1124,517946396431958042),(1127,3481959),(1134,3547423),(1135,8043627195683057139855),(1136,11142297321521979711530),(1138,10201276446),(1143,36574175471417386913234969),(1145,126454038577185),(1146,8080367507011749019670),(1147,10551929453568162258958),(1152,1711434386102509621),(1158,6107627552),(1159,6288294709540321106910483858055195),(1160,1540278906014588953),(1162,3514721),(1163,3481935),(1164,93693927983656080322551830),(1165,1585333595127021600),(1166,3732409073848838952774638649884808),(1167,103365435662481),(1169,59848248285541806252294279),(1170,8117414155484147122321),(1171,111833681743350910123655184),(1174,3481903),(1176,13557440685),(1178,3449175),(1179,124259445342380),(1181,3383639),(1183,8043600154838469697559),(1185,119859250315291),(1188,117659958714422),(1190,3416445),(1191,119852136398878),(1193,129755929600175),(1194,8053784608),(1197,14630494286),(1198,12618036865563303231567),(1201,1425454),(1202,1035927976699158551),(1203,13208413754460270542886),(1207,102260017848378),(1210,6774572423738361095973112252006470),(1211,842269347316768798),(1214,311),(1217,15906513068),(1221,8486484158686758821927),(1222,102816753819802),(1225,1693419988129865753),(1226,7852679198),(1227,7969808679346279465096),(1231,684613667639451678),(1232,13208332681418425950255),(1233,8043618185727237677083),(1234,208914994790429),(1235,15167873163),(1237,13872496541113814548536),(1239,102815679758382),(1240,990912328639144083),(1242,11437445227251558137903),(1244,1612345298024603689),(1245,13208413754460270772294),(1247,3449191),(1250,15168413898),(1253,1914056233065988110),(1254,1000289707586574404256400736290),(1259,102815948423322),(1266,120410617782426),(1268,66526561099856),(1269,6107562016),(1270,62129386946608),(1271,102816283836462),(1272,792729753094414482),(1274,103366643654795),(1275,13872987434573380386846),(1277,507612242114560930430376452250),(1280,391843406298734606),(1289,1657386792527921231),(1293,120410617634955),(1315,62128581705807),(1326,7651246110),(1329,12550774938),(1330,202317723664461),(1331,118761684885527),(1338,8560329705972183711912),(1356,1017924578943811722),(1365,14564376781),(1373,13577348635934461657136),(1381,116009685147786),(1387,96218408689806),(1389,1585329197416046624),(1391,96768768483467),(1394,102816485294234),(1402,124807925784691),(1409,12214476854),(1411,1040428282691272873),(1412,103366643761299),(1413,12617969311018801094687),(1424,1035946125889290374),(1434,11142297321521979711502),(1437,837748699420827695),(1438,100059182391311),(1441,11437499272096421175334),(1445,124257364689050),(1446,127008760782983),(1450,128108541436054),(1456,9664061455),(1464,102265051004955),(1477,85221816000646),(1481,15168053418),(1483,986399381686542483),(1487,102816753819818),(1490,1179729),(1496,14631010397),(1500,435806883542358030672054009992),(1502,788223404620783751),(1514,14630494238),(1522,96768767614991),(1530,127008760987814),(1534,15168012458),(1541,103366643810479),(1552,124806650757288),(1557,100063410806838),(1559,8043694750228364476572),(1560,13872496542763753201720),(1572,79168125919262),(1575,55616823422429918951276689),(1579,127005338452137),(1580,8080516174183870578843),(1583,12685107230),(1586,11437499272096421175318),(1587,8375664084311025746090),(1594,1035927975088218151),(1602,1035926881885814886),(1614,968367938397724810),(1617,539805937133561809179447034001),(1624,12765664862997775114269),(1625,15168135343),(1631,413),(1633,432),(1645,119856431865872),(1651,206716307021912),(1652,8043744286519219970071),(1653,1360181098864492558),(1654,119857237680263),(1659,986374640459890766),(1674,91276076326414622486913038),(1685,102258474082319),(1686,79170072092719),(1692,9664315425),(1708,981886981401468955),(1713,10469744718),(1718,10201727009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570184 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee003800b001d 0x35201ec3d500cd 0xcca021c0a10232 0x10440cc405b99b6) (w 0x16e0dc805a80bf 0x1b944df89bb14ba 0x157c236855d0ab2 0x60c02f84910166)) (q (w 0x11411f85430752 0x119c1e183f500ce 0x3c404084cf09a6 0x10c0a28035056e) (w 0x94075800f035a 0x31403081bd0142 0x10c05081ad028a 0x17dc1be8300808b))) (q (q (w 0xa740fa892280e7 0x1e65b08cc30cf6 0xf6c5d28b61048d 0x258c01a80610786) (w 0x11409b804300f2 0xea415c8963055e 0x3ac01d8397035a 0x1840de8081004a)) (q (w 0x104c49840798142 0xe5c1d48079001e 0x3ac04081ad0076 0x11403681bd004a) (w 0x1ca03cc0610142 0x1d5c0378423067a 0x73c14e85590e9a 0x1be661867b0536)))) (q (q (q (w 0x108c3d886110711 0x1ed43e182610a02 0xa7403781b908be 0x11b45b086930536) (w 0x1c9c33d872319ce 0x330c2ac86e90e22 0xabc1208235197e 0x27b2039c4d7056e)) (q (w 0x7d422f82490b22 0x19ec673829d00de 0x11b465f8cc30e4e 0x172037c0350052) (w 0x16445aa86090bde 0x17bc035872e80bb 0x77a041c6090b02 0x1724480861d069e))) (q (q (w 0x2ff42af80830b3a 0x9240fa829f0496 0x1cd433d89bf00ba 0xac43af874f0e4e) (w 0x6e465f8cc30ab2 0x1bc6248b3b08da 0x1cc1d4837916c2 0x3ac07481ad05da)) (q (w 0x10c01a8029056e 0x18426b8081037a 0x940508045026e 0x17603c822703ce) (w 0x6e3b181b90035 0xdc40b1858701fa 0xa6c12583750d72 0x330c34987110cf6))))) (q (q (q (q (w 0xd40148081197e 0x1840de838f0086 0x1741e98b61055e 0x17603081bd0142) (w 0x2d3407685af0331 0xa9c1558b55001e 0x1be0de82490fe6 0x1404233805b17a9)) (q (w 0x3c02f8ba51642 0x94075820d041e 0x1ba402181bd0142 0x1842ae86e5197e) (w 0xea41e9818300de 0x1e402e8963057a 0x135c27b806d026e 0x9407581ad008a))) (q (q (w 0x10c03081bd0142 0xaac197800e808b 0x1124696405b8fe6 0x2d842ae82470d92) (w 0x18401a8805174a 0x11409c84d30786 0x17602180a1004a 0x170c033844b0035)) (q (w 0x26fc053825f051a 0x330c2ac87110d1a 0x1740078071197e 0xadc078805b12c6) (w 0xcec02180350052 0xd5c01d81390736 0x6f4050802501d6 0xe8c030846d0102)))) (q (q (q (w 0x27ec033401b808a 0x16a41b2825707aa 0x6c018800f043e 0xd40d683a309a6) (w 0x4e41cd804301e2 0x3ac02283570076 0x2040de80a1004a 0x76432a400f80c2)) (q (w 0x4540d8401b83b6 0x154c139861c804b 0x39c2e685cf03be 0xc62fa8a6505c6) (w 0xc422e872b0ff9 0x1c9c19f833d0c12 0x32fc1d0894d0e22 0x1232018c4df0ab6))) (q (q (w 0x10e00781ad094e 0x1162cd8a670145 0x166a02dc08f05c9 0x8b414c405d82a6) (w 0x41c25c822a80c3 0x1c612a896280df 0x14ca039c3430a05 0x108421a407985f6)) (q (w 0x1b6c1f18019009a 0x1bf42cd85030a0a 0x1f7c434863b0aba 0x1f5c16e40818f06) (w 0x1cc282863b109e 0x166c281804d0032 0x1bf42ae86db097a 0x20c31486fc8107)))))) (q (q (q (q (q (w 0xd415c82588143 0x69c02a8462814f 0x114c4ae828b0116 0x237449a89170b6e) (w 0x15ec282863b021a 0xf2c45c8cc30ab2 0x22c0aa83388153 0xcfc103866302f6)) (q (w 0x1a341698c650652 0x43c42140b39986 0x1f3c0548814816f 0x2a6087881b021e) (w 0x31603782cf15b5 0x18ea050c0a90141 0x252419840a988ba 0xee006803a81ab))) (q (q (w 0x2052070c5930061 0x3a608780e384d6 0x2162075c93b077d 0x137c3fa8889019e) (w 0x1bc23240fd8106 0x41e07286fa80df 0x339c440410d8ac6 0xf7421f84ba822b)) (q (w 0x20441b38212824f 0x24543a8882f1072 0x1474093412b8aba 0x49e2ae8635034e) (w 0x2ea096c4d708c1 0x4c607b810f00d6 0x5642ae86e5024d 0x113c29484fa824f)))) (q (q (q (w 0x94406e866c8267 0x2374364812c826b 0x4b6661855d0c76 0x23c22983c90889) (w 0x158437c80dd069e 0x144c23384050bc2 0x119209bc5170a22 0x23c37482e50266)) (q (w 0x140c0398cbf0b36 0x120439b84308273 0x4e209dc5670b8e 0x22043fa8825021e) (w 0x4b622b812c829f 0x54e2b785711425 0xd9c08b84e70835 0x5240d7415d8266))) (q (q (w 0x586282859b0a2e 0x2ea0b8c10b0351 0x52447a41738316 0x16c2cd41758b36) (w 0x414072405b8a06 0x5d20c0c05b0216 0x60e05d84df021e 0x189a0c4c1af0175)) (q (w 0x63e0ac83e110d2 0x10da0c8c08b034d 0x27ac48684e709da 0x64e65f87350a3a) (w 0x65622a84ab15b5 0x5ce07b810f02e5 0x2232074c0e90175 0x145c38e4197850a))))) (q (q (q (q (w 0x6664508adb09ae 0x147448684d70089 0x344072822e8343 0x6ac3b884c10116) (w 0x20a2068c6db0c6a 0x23c0b841ab92de 0x6c60ac81a082e3 0x17a0dac9c50a25)) (q (w 0x314378405f82ca 0x20d40d583cb019e 0x32fc374882f1066 0x26fc0eb855d0d92) (w 0x4cc03740c58ab2 0x1f3c1988b030272 0x1ba440a881b1022 0x1be2ae86c9197e))) (q (q (w 0x32fc02d86e902b9 0x213437b88690fbe 0x15fa067c6f710e6 0x147433e86e5087e) (w 0x10f42ae850313d6 0x20a42b380bd105a 0x642067c035019e 0x21a40ae818105ca)) (q (w 0x1ba409388730fbe 0x5962ae8635197e 0x2132067c131019d 0x1bdc3ef88690272) (w 0x19d403988288273 0x33c05d810f0272 0x20540938810819f 0xd406781279032)))) (q (q (q (w 0x1f7c00b80b2819f 0xca46ac894302a2 0x140c2cd86f709de 0x1564318855d0c6a) (w 0x594426413985a6 0x43c08580bb0362 0x33e067857d0272 0x1740a3849f00a1)) (q (w 0x1d440b883eb0256 0x20e4416882906ce 0x18d4067882f0fa6 0xd465f855d0dd2) (w 0x14401a812680a3 0x9bc027813480a3 0x1b040d3804f839e 0x18d408581051192))) (q (q (w 0x17cc081405d8aba 0x11241f0857308a6 0x119c1e1817d0bbe 0x157436484cf09a6) (w 0xd4a067c5590e46 0x45422987ed05ca 0x135c378863b0a0a 0x1740d184a5019e)) (q (w 0x1c9c169810b01ee 0x103416c405d997e 0x129417281550d7e 0x17404886770502) (w 0x13f42be8cc30cf6 0x1760858105021e 0x22c0d381ab0881 0x1f4c417815d01ca))))))) (q (q (q (q (q (q (w 0x1ba431a86c906ce 0x42c0828cbf0aba 0x43c05d805d1072 0x11ec01e405d80a2) (w 0x147a01ec4cf09a6 0x7d40e682ab0166 0x23c0a889630652 0x153c318807f010a)) (q (w 0xb4c2ac85030b36 0x3940ae40b38afa 0xaac0fa832905aa 0x23c4b187570582) (w 0x18c403f808b010a 0x1564281854f0dd2 0x20e43e9882f197e 0x279202ec05d0166))) (q (q (w 0x133c29b806d19ee 0x188c2ee84670abe 0xb4c42c820105ce 0x18dc2ac87231052) (w 0x93c08340859986 0x8041bd85dd0ac2 0x1c8c16987d7109e 0x2144b180b38ab2)) (q (w 0x42c07f80bb0ef6 0x15f407b810f020a 0x21602e882900a2 0x5ec33180b3040d) (w 0x1340a8833f002e 0x140c2cd853f0652 0xb4c2ac8631010a 0x17442c88290fae)))) (q (q (q (w 0x216098805d8afa 0x53a031c03500c5 0x18c05d807309be 0x19d2031c051006a) (w 0x18ec0a48517035e 0x18c0d5859b07ba 0x21402e83f100a2 0x2ce26f817480c7)) (q (w 0x279426b852f03e1 0x2ec2428161035e 0x166c0a48b710166 0x174042806310b2) (w 0x14c4289405d80a2 0xd941ff80638f2a 0x21620880350582 0xa043ad814900c5))) (q (q (w 0x10440428963167a 0x133c3aa84870fa2 0x2054402812d007a 0x157431a882503ba) (w 0x14406a80f7006a 0x18e02e80351022 0x1ba4031805b02b9 0x206c40a8825197e)) (q (w 0xd402e87cf1022 0x14402e80e300b7 0x20544a48073006a 0x17402d82110176) (w 0x2162028c03500a2 0xed402f405b8626 0xf6036803c80bb 0x45c3ec804901c9))))) (q (q (q (q (w 0x20142678419090e 0x3dc082810b007a 0xb6a01ec7d7109e 0xbcc4c940499556) (w 0x21cc3bf85ef0682 0x1584079405f927e 0x19ec2ac87230536 0x6141d440639986)) (q (w 0x1772039c2af0522 0x1cc031856105fe 0x7f40fb82e50df6 0x18dc19d81d1016e) (w 0x67c0a886310e46 0xa8c2ac8cc30a7e 0x43c0d6857d05a6 0x3c05d80350052))) (q (q (w 0x10743ed406380a2 0x291c1e283cd1616 0x1542ae86db0e4a 0x1b2404e8675010b) (w 0x34ac15180b38aba 0x20bc3e98829106a 0xd4014810f00c6 0x18e028800f0176)) (q (w 0x2fd415b855f118d 0x7d40e082bd0582 0x1c8c31b833b016e 0x1564661853f0c62) (w 0xa408781ad05a6 0x33e00780bb006a 0x20e433a85ef00f1 0x20bc3e98829106a)))) (q (q (q (w 0x144014800f019e 0x18e0318963006a 0x93406e86fb0339 0xba41b0815105ca) (w 0x156439182d30d82 0x7f40e68cc30c6e 0x2c40cf835c80f3 0x19ec0d6807300f2)) (q (w 0x14fc19d8cc30c6e 0x18c405b82d3021e 0xa400780bb0ab2 0x56413a4073806a) (w 0x7d468a832880f3 0x6d420780670d86 0x18c40878149033e 0x2ec661867b0ab2))) (q (q (w 0x2b2c0a240b1801e 0xc9c164833b09ca 0x1b0c02081f50652 0x1054207812f00ce) (w 0x17454c40418ace 0x1e6c3bd80410bf6 0x21ac5b081b3036e 0x43c0d680b10672)) (q (w 0x157431a856712c6 0x3c05d85590c62 0x18c028813b0052 0xf3c54c4041806a) (w 0x2743a484050786 0x564461894307e6 0x10c202ec963033e 0x10142338a990012)))))) (q (q (q (q (q (w 0x159c4ad88a70146 0x21ac426855d0dca 0x157431a86c900ba 0x2ec01a8029021e) (w 0x159c4b18051001e 0x702020c04100c6 0x14fc194833b03ea 0x330c31b85590c62)) (q (w 0x2c2c0a085ac80bb 0x1bcc23380df01b2 0xca419382c90676 0x15742ac86db0c62) (w 0x176c3b480cb03ea 0x1042b381bf0092 0xd4014810f035a 0x18c028800f0176))) (q (q (w 0x3c05980ba8083 0x1f4c41780350052 0x43c19c80510082 0x3c05d80350052) (w 0x20d44148d2b00a2 0x27a2051c9630082 0x1f54195882d0356 0x11cc41c856715be)) (q (w 0x6e43ab80a30582 0x14400780bb0082 0x7fc05b404180c6 0x3c05d802900e6) (w 0xac41e34051806a 0x126423b40638566 0x24a039c5e10bba 0x18f41a98adb113e)))) (q (q (q (w 0xab2049c00101ca 0x232405b824b03ea 0xce403f85590c62 0x4dc56d40a3821e) (w 0x5540a482d310a6 0x22143f4887502a2 0x15743648cbf0dd2 0x214a058c5590e46)) (q (w 0x1ba444481830332 0x10401a881f197e 0xd440f88850162 0x1462058c041116a) (w 0x68c1dc809d0402 0x10142ae86c901ee 0x2e9455d82768167 0x1fc0fa829515ae))) (q (q (w 0x1c4405985030652 0xb4c2ac8631197e 0x137404940b38496 0x2840e68017109e) (w 0x2ec47b80b70dae 0x5440aa828f0166 0x18d465f86e90162 0x1564318855d0d92)) (q (w 0x10140538bfd006a 0x15a40a481b5081e 0x57444640a18082 0x1fb443c88550302) (w 0x32fc37481550142 0x119c07c86088143 0x164c31185ef193a 0x2ff41328d5900be))))) (q (q (q (q (w 0x1c9c2b480b1014e 0xd42ac8723197e 0x28446182d30082 0x5c049405f82b2) (w 0x20447b80b709ba 0x21a402f80bb19d2 0xa3c05088c30fbe 0x1ba40a8815502b2)) (q (w 0x18c42ae8635197e 0x24a00bc0350ab2 0x274047889307ca 0x6d420288150662) (w 0x206c3e788211346 0x157437486c9002e 0x10401a8569197e 0x5440aa8149051e))) (q (q (w 0x56c01283f6802f 0x145c05c85030d4e 0x6bc01080f700b2 0x43c07e40598316) (w 0x16602080590176 0x158c27684e70039 0x59417286fb0926 0x21a43ef8559137e)) (q (w 0x1c442c98a6502b2 0x644b3401d997e 0x26fc08582030a06 0x119424940198ab2) (w 0x299400c82e5003a 0x1f7c4348d590b26 0x52c0a480591186 0x32fc38880b102b2)))) (q (q (q (w 0x84406a4019802e 0xd400b80191346 0x2324082804e802f 0x44200cc0150d82) (w 0x139c23c84ed023a 0x164c3048c3114ca 0x1f3c40d88251856 0x3241c0806f006a)) (q (w 0x2ff412585970d32 0x1c9c3888569014e 0x208440f8015197e 0x157431a81a70032) (w 0xa3c00b80410b36 0x88c5904019806a 0x141428b86e30b5e 0x7ac242868b09ae))) (q (q (w 0x3dc0d3807f01d2 0x642ae859b0c6a 0x6600b8041006a 0x59400ec1a11099) (w 0x5400c810f0176 0x166c2ae8635034e 0x68405d4015802e 0xd400a881908ea)) (q (w 0xca200ac019002e 0x65a00bc54f18ea 0xcf417f88590802 0x2d0c126822d0762) (w 0x15840ff834b0d26 0xb9437d86d100e6 0x5540a881a30cee 0x13f4661867b0e46)))))))) (q (q (q (q (q (q (q (w 0xb4c00b810f0216 0x544b185590c62 0x216200cc0350082 0x2d0c17e86270d3a) (w 0x31d4044824d077a 0x1b0446487d7109e 0x5c00c8281034e 0x157431a8963006a)) (q (w 0x10400a85590c62 0x47c1d4401985a6 0xcec0e38693055e 0x1d740d1893f0496) (w 0x2ac194890f1686 0x56445a88c31316 0x15643188963006a 0x1042b48cc30cf6))) (q (q (w 0x102c453404f85a6 0x1664468873084e 0xbf402c869d030d 0xa4c0008b430d7a) (w 0x2240e7824d052e 0x1b0446481050216 0x13c140859b034e 0x32fc4b182d30032)) (q (w 0x18c42ae86e50c6a 0x600a85590e46 0x661af806311c1 0x5c429884f10aa) (w 0x5cc281854f011a 0x1564318814902aa 0x1dea00bccc30cf6 0x141428b872d00da)))) (q (q (q (w 0x2ec345848509ae 0x166c36280f701fe 0x157431a80170502 0x63c19e8d58802f) (w 0xd7c12682b30646 0x68c085834b0d26 0x262c45a85590c62 0x5643ef80350082)) (q (w 0xca40468018809f 0x262c434804f0a06 0x5640aa88b51186 0x19ec2ac8631006a) (w 0x43200cc0411986 0xa0400e404f83a6 0x5c00c86c50176 0x18d44b180350002))) (q (q (w 0x602080150aba 0x205459e80a515b5 0x5e4b181491346 0x205200cc4ed0151) (w 0x1ba436480170502 0x20844b18cbf0aba 0x60008015006a 0xeac01d807b0415)) (q (w 0xaf41608393037a 0xa40d6805d035a 0x28a00ac0a7006a 0x48c1a380150292) (w 0x6e400780bb021e 0xd401482d30ad2 0x258c4be8050802b 0x21404e4015802a))))) (q (q (q (q (w 0x2214444885309be 0x216200bc8750fd2 0x3ec3eb884f01c2 0xd4014800f0176) (w 0x215201dc55d0d92 0x5c01d85271172 0x1b2401480bb021e 0x67c01a800f0aba)) (q (w 0xb44294842c8077 0x1c9425e805d092e 0x137c523808b0582 0x221444488530ec6) (w 0x43c0d688750fd2 0x1b6c0dc80290176 0x16601a800f0aba 0xb041e580d100b9))) (q (q (w 0x6b43fa82b710b2 0xa400780bb021e 0x2ea02fc55d006a 0x3c014806381c2) (w 0x4543eb8855006a 0x17c037c4df040a 0x1b6c65f872700b2 0x2ec08783390aba)) (q (w 0x17e01a8029001e 0x400a84fd0076 0x24641a5403b8082 0x5c05d407383fe) (w 0x3c2ae86c90052 0x1cc0cf8041006a 0xa405d810f033e 0xec2ac863112c6)))) (q (q (q (w 0x5e01a8001001e 0x16044dc85930691 0xb2c1bf804f0d2a 0x31d419483270212) (w 0xd406388530fae 0x21ac2ac89bf0c62 0x224046855d0c6a 0x5c039c10f0672)) (q (w 0x6dc00a803b12c6 0xa400780bb0082 0x1e200ac0350002 0x258c051805d0582) (w 0x43c0d682d300a2 0x18c400a80290176 0xd4000800f0ab2 0x21a40708872802f))) (q (q (w 0x56445a88c30fbe 0x3c00a80290176 0x5602080350002 0x220442c8771080d) (w 0x18d400780bb0fea 0x17c02c806f0aba 0x157436d8cbf0e4e 0x3c05d810f0672)) (q (w 0x18a01dc0350052 0x1cc4b14051801e 0x10400b80150076 0xd4014800f0176) (w 0xca2000c001036e 0x1564318850317ca 0x20b40628188802b 0x1bc456d81950a2e)))))) (q (q (q (q (q (w 0x1ba43e9882f1052 0x15743648635197e 0xf4200bc149106a 0x43c0858105048a) (w 0xc9c17c80cc8077 0x13541e183f880b3 0x20b40ab81a080bb 0x1742c08485009e)) (q (w 0x20b2027c559137e 0x1a2c072801d02ae 0xb8c26b81171426 0xc7c61883a1093a) (w 0x164c532804f03f6 0x41405d88390032 0x20bc07b810f0216 0x20d440888330fa6))) (q (q (w 0x465f87270e22 0xca200ec041006a 0x1340ff808d00b2 0x7400b859a809f) (w 0x20e200bc0010082 0x1f4c417883500a2 0xd440880411066 0x94a00bc001002e)) (q (w 0x1a4c029826d01ba 0x41408581a30696 0x1540728368803b 0x27425281950936) (w 0x68c414876b15b6 0x20d441987d3105e 0x1b2431a8cbf0dd2 0x41408580410aba)))) (q (q (q (w 0x14e01a80011022 0x156072815d1071 0x14c0d388290116 0x32fc37487d3105e) (w 0x414085855d0c6a 0x14e00080351022 0xb0400a82d500a9 0x1c7c0b889630eae)) (q (w 0x140c02688291a56 0x1f4c41780530b36 0x32fc37480171022 0xd4000855d0c6a) (w 0x20a433a88b8802b 0x5400780bb021e 0xd440880411066 0x13c0d440018002))) (q (q (w 0x5646e868d034a 0x2164185805b1355 0x64a00bc85510a6 0xb1c50940418bde) (w 0xd9c2c9833d067e 0xf7424d87c913ee 0x1bc437487110e4e 0x1f0c3e28cbf07f6)) (q (w 0x13600087ad0f72 0x2b6c1e5815312e9 0x13e26e84d908aa 0x26541a788090bb9) (w 0x156400c83dd0e46 0x1f243e283fb05a6 0x15f400087bf0f6a 0xfec4a7404d809a))))) (q (q (q (q (w 0x39c24a850480a7 0x17742b086f9069e 0x1f241b389950c46 0x4cc2ac87230f7e) (w 0x2ea02ac55d122a 0x14c4f58199009e 0x1bc436489150e22 0x1f141fd855d197e)) (q (w 0x1343d887c30f72 0x1a34061404d8002 0x1343d940598dba 0x2cd2026c001006a) (w 0x1d2c3d28087056a 0x12ca02dc79b0f4e 0x1763b687c911ca 0x258a02fc967073d))) (q (q (w 0x76c0ea40638582 0x1ce10d896280df 0x258a03cc20d12c5 0xab44b1407b854e) (w 0x21615e89628103 0x258a043c28f013d 0xa3c53a408b857e 0x23e4a98962811b)) (q (w 0x258a049c60112c5 0x2c1c4b1409d8252 0x2864f88962813f 0x258a051c46912c5) (w 0x31644b140a598ce 0x2ae2ea89628153 0x258a058cadf12c5 0x302c4b140b3977a)))) (q (q (q (w 0x30e1478224816f 0x258a062c97712c5 0x32cc4b140c78e7e 0x3361d789628193) (w 0x258a016c02d12c5 0x7bc4b14097812e 0x34662b8962819f 0x258a06cc28f046d)) (q (w 0x3c05d40a7814e 0x1efc3d6805081bb 0x37e3e487c30f8a 0x142070c04d0002) (w 0x213c42a88590fae 0x244402f878a81c7 0x38c49a89bf0796 0x231a02fc0dd0ab2))) (q (q (w 0x15f43d8856105a6 0x1674391834f0df2 0x1ee452380310ab2 0x137c3e287bf0f5a) (w 0x43da80dd0f92 0xd43d980e1009a 0x15b42ee40018002 0x1644385404d8ae6)) (q (w 0x8e404640e183ea 0xbe2b3802f0e16 0x2046c6ef0f35 0x15a406440e586b6) (w 0x105436a40e98002 0x2a403c80c713de 0x1ccc610808500f6 0x4064826300e2))))))) (q (q (q (q (q (q (w 0x6cc062407981d2 0x195c000407b837a 0x1ee03d8000818b 0x2063c2e10001) (w 0x97400040e98716 0x3e6133800081e7 0x207ec2630001 0x5ac00041038b0e)) (q (w 0x4260b48000820f 0x2086c1670001 0xe3c000411182c6 0x45e0af8000822b) (w 0x208ec3710001 0xddc000411f86e6 0x49e1c680008247 0x2094c2eb0001))) (q (q (w 0xdb4000412b84b6 0x4be4fa8000825b 0x2098ca630001 0x26c4000408f811e) (w 0x26604c80008267 0x209acb090001 0x25400041379696 0x24e0498000812b)) (q (w 0x209cc6450001 0x28c000413b93ae 0x50642480008147 0x20a3c98d0001) (w 0x286c000414b973e 0x5461a68000829f 0x20a9cc2f0001 0x317c0004155972e)))) (q (q (q (w 0x296052800082af 0x2054c0a90001 0x1ac400040ab8156 0x576344800082b3) (w 0x20afc2210001 0x150c00041618906 0x59613c800082c7 0x20b3c6e70001)) (q (w 0x225c00041698d72 0x5c6363800082d7 0x205bc0b70001 0x1c40004173935e) (w 0x5d646f800080e3 0x20bdc7130001 0x1cc4000417d907a 0x60e39980008303))) (q (q (w 0x2064c0c90001 0x187c00040cd819a 0xb60168000830b 0x2023c0470001) (w 0x25c000418795ca 0x6261ac8000812f 0x33a0c5c3150001 0x1a400040cf81ca)) (q (w 0x6008800080d3 0x52008c0e50039 0x3ac374401581ca 0x216200ec91b09be) (w 0x7444482770e02 0x114400d401d974a 0x39624281f90bf2 0x1ea075c6f10119))))) (q (q (q (q (w 0x24c051407b82ee 0x2062049c56900f2 0x820c7cb0313d6 0x5a042c08502c6) (w 0x3c47982bb040a 0x6a00bc02901ba 0xf745d280b30162 0x4ec04e8bb102ca)) (q (w 0x61c04c807902d6 0x6e04980fd0246 0x1ec049c16b0041 0x28a00dc0fd0036) (w 0x2762b48099934e 0x14c0d3807f0199 0x52403c8cc311ba 0x21400b40a38036))) (q (q (w 0x3340c180971842 0x1ec07e8099014e 0x1b6c04e8cbf0e4e 0x6c03c80a30aba) (w 0xb40a5813c802f 0x13c450401b81fa 0x5e01a8016805b 0x7e00f80230281)) (q (w 0x32409881871841 0x8e07e801701a2 0x13e245832502b1 0x3dc0d3807f0065) (w 0xce2ae859b0c6a 0x1e608b81110195 0x41c084806f002d 0xcc067407b8046)))) (q (q (q (w 0x1cc00f80810056 0x52400b80a900f6 0x5ca03dc0fd0046 0x21604f808b1716) (w 0x22e03880e91841 0x3f404c8017010a 0xaea04bc07b0046 0x166c07b84d502da)) (q (w 0x124403180ab019e 0x23c57a85c50776 0x54c0f683070282 0x47409a816702ea) (w 0x21404b80b702d2 0x3f40a4801700f2 0x1e6011807b0132 0xcc3de899506dd))) (q (q (w 0x2ec08a811d0592 0x7c040802b01da 0x1ec03c807319da 0x3f40118149002e) (w 0x58400f801a8057 0x18c1838d6d037a 0x29404583a9023a 0x34403880c91842)) (q (w 0x3f401181ad002e 0x2e4c050401b8056 0x6c00b87370ace 0x5e01a802301fa) (w 0x6e26b814d0089 0x31240bf88270885 0x24b45b08065053e 0x1024439401f8af6)))))) (q (q (q (q (q (w 0xe9c1c884c68047 0xd142548233080a 0x24946518517138a 0x15743728569038a) (w 0x35c079800d123e 0x1dbc1f4402b823e 0x6ec21584030466 0xac01080231762)) (q (w 0x247c2ae89150c6a 0xb2402680f3001a 0x8e2ac8723023e 0xa7a015c2c705dd) (w 0x113403f844718ea 0x1f420280c11772 0x22c442d8d628067 0xcc0e380458d4e))) (q (q (w 0x15742bd86c9125a 0x34c35340338042 0x6d410489831762 0x55c0d980330b62) (w 0xe4019c0210ad2 0x3e41258017058a 0x47c0b880f3031a 0x92c00f80f90196)) (q (w 0x1f9a01cc2f1002e 0x2fc590844d0b5a 0x62c12185d70a2e 0x58c0ae817102a2) (w 0x240438115038a 0x3cc00682c5000a 0x112031c24b003e 0x55c01981b3007e)))) (q (q (q (w 0x5c00f82c50012 0x92c079800d0042 0x2600b803900c6 0xf7c26885ad01d5) (w 0x279429c84a9076e 0x8c0dd804b0266 0x3448f8063000a 0x544125801f01e6)) (q (w 0x5c004811f0bae 0x15a409b40058072 0x71c6274005800a 0x440d3400986ae) (w 0xdfc4e6400d8a06 0x24b41a5868f00c2 0x32008c1ff0af6 0x24b42ae86350cee))) (q (q (w 0xb7c23b400d8af6 0x168438387090d9a 0x182c430849507da 0x7dc18f83210a66) (w 0x42c2f78cbf0e4e 0x21543eb8010803f 0x2441918329020a 0x1564318800d03fe)) (q (w 0x125c21080e68023 0x173c45d86f90b3a 0xac42df85610ba2 0x17bc31180750bba) (w 0x1343188cbf0e22 0x2224011c5590e46 0x44019c7e9110a 0x1564391804d05ee))))) (q (q (q (q (w 0xea40e3805c8023 0x1f0c47082af1892 0x47c12582c90022 0x140748187028e) (w 0x4600b857b125a 0x16f42df84790d21 0x1904030849505de 0x30ac2c986231862)) (q (w 0xb2440d87cf104a 0x3a40c3811f0496 0x1cd4393871105ee 0x1c8c2bd892d197e) (w 0x4440f88210ab2 0x1a3a008c017000a 0x272c2bd403983fe 0xabc01c8032808b))) (q (q (w 0x51c08f83a90592 0x61c12582f701d2 0x4401481ad000a 0xf9401d4005802e) (w 0x21643eb864112ce 0x214c0ff811b0402 0x166c140857b119e 0x157431a81a70112)) (q (w 0x205400b80050292 0x5c00281490502 0xf94273802a8023 0x164c4b3833f0c82) (w 0x7fc3e4899513ee 0x1efc3e187b30f8a 0x1cd446780110f5a 0x32fc2bd87110e4e)))) (q (q (q (w 0x27da015c2f7002e 0x312448f87c9133e 0x4b40798039031a 0x1c9c3e287c30496) (w 0x55c0b44033997e 0xac00887b30066 0xb2008c005002e 0xae36489150e22)) (q (w 0x1ba016ca010175 0x133c243809501f2 0xc740114033900a 0x25201dc533067a) (w 0xec025801f19d6 0x52401984d712aa 0x3dc0828677034e 0x330c281867b11ba))) (q (q (w 0xb400b857d096a 0x1154224401f8022 0x5c2016c55d0d92 0x216431184170592) (w 0xf0c233802d109a 0x157437284d3099e 0x2552016c5590e46 0x3dc01684d70076)) (q (w 0x52433d86770a06 0xb666188dd034e 0x21e4446804110dd 0x140c08780bb005a) (w 0x4400b857d003e 0x5bc1648184803f 0x1ee402983fb00aa 0x442be801f005b))))))))) (q (q (q (q (q (q (w 0x47c6b186d8803f 0xcf4011404182e2 0x52402082c90a7e 0x157431a87d7034a) (w 0x2132011ccbf0e6a 0x68426b84e7007a 0x1dec01181a30076 0x1f5c2be80191326)) (q (w 0x660488cbf0e4e 0x6405d810f0045 0x804008857d0236 0x7c00b809110b2) (w 0x442be802c8033 0x4340c540198032 0x1744d286530f1a 0xcc06a401f82ae))) (q (q (w 0x5240c780f703ba 0x5c40a82810a9e 0xd400c87b30022 0x16bc0aa848e8023) (w 0xca405c81f50d86 0x31408a82c90316 0x3c0d6810d030a 0xa408780af0052)) (q (w 0x4406e8cc30d1a 0x2d465880208033 0xcec0ae402381ba 0x11429f8927055e) (w 0x24c0b8824b0592 0x43c048886b0292 0x1564391855d0c6a 0xb60dc817701ba)))) (q (q (q (w 0x804426895b02f9 0x8c08a80dd005a 0x642ae86e50052 0x214a00cc0170022) (w 0xce4048802381c6 0x4406e8029021e 0x640028149002e 0x1444394005806a)) (q (w 0x663ef886d10de 0x2f542928305003d 0xcb42cf833d0a2e 0x1c9c39a80310a66) (w 0x1eb42ae8cbf122a 0x265401a80290f7e 0x1f1406e87c909be 0x482002c011000a))) (q (q (w 0x2f42b3806b02f6 0xc9c070860e8023 0x1b7449d868d0e4e 0x159c19a83c31222) (w 0x54080401f89c2 0x330c00280170a06 0x214c0488284802b 0x2232016c0170f86)) (q (w 0x1e1a018c8590f76 0x7a019c77b0f76 0x208200fc0050682 0xcc00f88150f76) (w 0x2ec15d85ad0062 0x1400b87b10022 0x2440064011806a 0xc63bd8785003f))))) (q (q (q (q (w 0x52019c211031d 0x4400b803101fe 0x1f0c47787c88063 0x44018876d0f72) (w 0x1401980050002 0x10e440f4031806a 0xce59e88150eea 0x1f0c3e480591221)) (q (w 0x5c041876d0c52 0xec01987b28077 0xc405d82bb0b5a 0x460088035002e) (w 0xf62018c12b0275 0x44c2e3840f042a 0x61408680c70daa 0xeb2019c0050ace))) (q (q (w 0x72401989370776 0x3c0028567008e 0xce08a812f0022 0xcc47981ff00bd) (w 0x12fc01a8029002e 0x4600881bb1ada 0x143c05e814f0205 0xce0028567090a)) (q (w 0x145c35685490fb1 0x2274015403b81ee 0xec38e402b8e06 0x53c00b868b0cb2) (w 0x5201dc005090a 0xf605d8015821e 0x159c05e817b0195 0x7c4364041800a)))) (q (q (q (w 0x136c05f401f909a 0x5141ab83a301b2 0x140178011038e 0x1092022c035002e) (w 0xb2420281490d96 0xb5c323827f0262 0x5144cb833b06ae 0xd401787b10022)) (q (w 0x16245a6804516c2 0x12e00b80050ace 0x14ac2a384810dfd 0x70c1d2814301ea) (w 0x312026c011000a 0x12c16b81bd01e6 0x1145d2804d028a 0x1240178589169a))) (q (q (w 0x1a4019832b0392 0xd400880170ace 0x6040054033800a 0x2472005c005020e) (w 0x247c01f8009022a 0x604018800b015a 0x1409281c9020e 0x2600881c7006a)) (q (w 0xdc03680db0e59 0x40e4803b0ece 0x3c2428025029e 0x440e38033000a) (w 0x4a402781388017 0xff42d24031800a 0x30c0138249028a 0x9e01a8011002e)))))) (q (q (q (q (q (w 0xb14013815d1771 0xc01b82d7000e 0x22001c011038e 0x4c40c080030062) (w 0xac2c14007800a 0x1f1431481ff0b26 0x1ecc3dc87c30f92 0xd4019801709fa)) (q (w 0x9c00a80d4804f 0xd400580bb0066 0x1a344da8964802b 0x4741648cc30a7e) (w 0x49c0af80f30676 0xa400881c7002e 0xe420f402b806a 0x60c1d4824b055e))) (q (q (w 0x2416b800301d2 0x434084802b0042 0x71c00b8005000e 0x2c05d80330022) (w 0x1e01a80150052 0x1ba402d852d09f5 0x263278649125a 0x1ee43e184590f89)) (q (w 0x2d8400488f70e9a 0x1abc38289a08013 0x279426a81490786 0x7fc036855f0232) (w 0xb401d80e50392 0x12140128001029e 0x44002800f0422 0xcc00b800716c2)))) (q (q (q (w 0x9c4429400b806a 0x45408684670312 0x2d84004810f003a 0xd400b8007174a) (w 0xf2c40040098066 0x2054410881f1292 0x2ec5b080270012 0xd400b80070016)) (q (w 0xabc0b140098066 0x15c06380f3031a 0x34e426f8185018a 0x2415b81bd08da) (w 0x44002800b0176 0x1e00b800716c2 0x1242c48b4d0089 0x1a402380410392))) (q (q (w 0x214a004c0050ace 0x2132005c00d073a 0x365d8808d0036 0x34048800b002d) (w 0x2e00380170042 0xb0c07985c30519 0x1dc0cd80ef0006 0x4640ad817900ce)) (q (w 0x2c08a812f0392 0x1401280010026 0x63c0298011038e 0xf401a80070012) (w 0x240038053031e 0x1443e44001806a 0x6cc3d687bf0f86 0xd401484710042))))) (q (q (q (w 0x4c40c08c848007 0xce4364814901f6 0x2e08780050aba 0x2c44285271171) (w 0x3c00b810f0122 0x37c01a802901ba 0xc08a891f0046 0x2400880010052)) (q (w 0x28040c74001806a 0x400b8b61000e 0x1a402080bb0f62 0x26a001c035000a) (w 0x6f4021813f01e2 0x1242c48003035a 0xbc023804100de 0x1400b856700d2))) (q (q (w 0x400380350022 0x2e944f5801e8007 0xc000818f00a6 0x1601a8007002e) (w 0xadc4f488690031 0xc00280dd0052 0x40038035174a 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h48 h55 h59 h61 h62 h79 h95 h96 h97 h103 h112 h117 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2570184 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4023,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z936,(R u98 Z1841 98),Z3085⟩,⟨⟨Z302,(R Z4149 u124 124),Z302,Z302⟩,(R u82 Z1113 82),Z2096,Z3560⟩,⟨Z519,Z1311,(R Z2297 u61 61),Z3789⟩,⟨Z702,(R u62 Z1509 62),(R (R Z2616 u55 55) u59 59),Z3932⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4046 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,Z966,(R u34 Z1916 34),Z3317⟩,⟨Z353,Z1156,(R u98 Z2145 98),Z3601⟩,⟨(R Z559 u79 79),Z1355,(R u62 Z2337 62),Z3835⟩,⟨Z729,(R u96 Z1649 96),Z2670,Z3953⟩⟩,⟨⟨⟨Z185,Z4088,Z185,Z185⟩,(R u82 Z1009 82),Z1965,Z3424⟩,⟨Z405,(R u96 Z1216 96),(R Z2196 u59 59),Z3680⟩,⟨Z614,Z1404,(R u63 (R u48 Z2392 48) 63),Z3883⟩,⟨Z814,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2776 u53 53),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4118,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1063,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3498⟩,⟨(R u65 Z449 65),Z1268,(R u48 Z2230 48),Z3735⟩,⟨Z651,(R (R Z1469 u31 31) u61 61),(R Z2511 u53 53),Z3911⟩,⟨(R u82 Z901 82),Z1799,(R (R Z2938 u59 59) u61 61),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4028,(R u65 Z28 65),(R u65 Z28 65)⟩,Z941,Z1867,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z314,(R Z4156 u124 124),Z314,Z314⟩,(R u82 Z1120 82),Z2106,Z3577⟩,⟨Z528,(R u82 Z1323 82),Z2309,Z3799⟩,⟨Z714,(R Z1521 u32 32),(R (R Z2641 u119 119) u123 123),Z3937⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4053 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z971 18),(R u98 Z1932 98),Z3324⟩,⟨Z382,(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3632⟩,⟨Z593,(R (R Z1367 u31 31) u59 59),(R u62 (R u48 Z2343 48) 62),Z3860⟩,⟨(R Z749 u31 31),(R u96 (R Z1653 u95 95) 96),(R u117 Z2732 117),Z3958⟩⟩,⟨⟨⟨Z194,(R Z4099 u124 124),Z194,Z194⟩,Z1021,(R Z1983 u55 55),Z3460⟩,⟨(R u1 Z420 1),Z1235,Z2211,Z3686⟩,⟨Z618,(R Z1420 u32 32),(R u63 Z2399 63),Z3895⟩,⟨(R (R Z825 u79 79) u112 112),Z1753,Z2872,(R (R Z3979 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4125,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1070,Z2065,Z3510⟩,⟨Z459,Z1277,(R u48 Z2236 48),Z3758⟩,⟨Z663,Z1478,(R Z2538 u97 97),(R Z3916 u124 124)⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),(R (R Z2961 u123 123) u125 125),Z4005⟩⟩⟩,⟨⟨⟨⟨Z88,Z4034,Z88,Z88⟩,Z951,Z1887,(R u62 Z3194 62)⟩,⟨Z320,Z1130,(R Z2115 u97 97),Z3582⟩,⟨Z536,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3826⟩,⟨Z718,Z1532,Z2647,Z3942⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4058,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R u98 Z1942 98),Z3333⟩,⟨Z395,Z1186,(R u98 Z2161 98),Z3639⟩,⟨Z600,Z1381,Z2364,Z3866⟩,⟨Z779,(R u34 (R u1 Z1669 1) 34),(R (R (R u117 Z2747 117) u119 119) u125 125),(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4107 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1046 u53 53),Z2014,Z3465⟩,⟨(R u1 Z426 1),Z1247,(R Z2220 u123 123),Z3706⟩,⟨Z630,(R u96 Z1426 96),(R u48 Z2448 48),Z3899⟩,⟨(R u18 (R u1 Z838 1) 18),Z1768,(R (R Z2883 u55 55) u64 64),Z3984⟩⟩,⟨⟨⟨Z281,Z4130,Z281,Z281⟩,(R u18 Z1083 18),Z2077,Z3536⟩,⟨Z498,Z1285,(R u48 Z2242 48),Z3762⟩,⟨(R Z667 u79 79),(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3921⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),Z2969,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4040,(R u1 Z101 1),(R u1 Z101 1)⟩,Z961,Z1905,(R (R u62 (R Z3199 u61 61) 62) u64 64)⟩,⟨(R (R Z348 u79 79) u103 103),(R (R Z1151 u31 31) u55 55),(R u34 Z2125 34),Z3589⟩,⟨Z547,Z1341,(R u48 Z2330 48),Z3830⟩,⟨Z722,(R Z1551 u126 126),Z2655,Z3947⟩⟩,⟨⟨⟨Z173,(R Z4063 u124 124),Z173,Z173⟩,(R u82 Z999 82),(R u98 Z1949 98),Z3341⟩,⟨Z401,(R u96 Z1210 96),Z2179,Z3651⟩,⟨Z607,(R (R Z1393 u95 95) u123 123),(R (R Z2381 u112 112) u126 126),Z3875⟩,⟨(R u48 Z786 48),(R u98 Z1737 98),(R (R (R u117 Z2752 117) u119 119) u125 125),(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4112 u103 103) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u117 Z1053 117),Z2021,Z3491⟩,⟨(R u65 Z441 65),Z1262,(R u48 Z2224 48),Z3721⟩,⟨Z634,(R Z1444 u124 124),(R (R u48 Z2458 48) u64 64),(R Z3906 u103 103)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1782,Z2922,(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z293,(R Z4145 u120 120),Z293,Z293⟩,(R u82 Z1103 82),Z2089,Z3542⟩,⟨Z513,(R u18 Z1290 18),(R (R Z2270 u112 112) u124 124),Z3773⟩,⟨Z680,Z1500,(R u98 (R u82 Z2586 82) 98),Z3926⟩,⟨Z924,(R u98 Z1837 98),Z3001,Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4024,(R u65 Z24 65),(R u65 Z24 65)⟩,Z937,Z1850,Z3086⟩,⟨⟨Z308,(R Z4150 u124 124),Z308,Z308⟩,(R u82 Z1114 82),Z2100,Z3566⟩,⟨Z522,(R u82 Z1316 82),(R Z2299 u61 61),Z3791⟩,⟨Z703,(R u62 Z1510 62),(R (R Z2619 u55 55) u59 59),Z3933⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,Z967,(R u34 Z1917 34),Z3318⟩,⟨Z361,Z1161,(R u98 Z2148 98),Z3602⟩,⟨(R Z560 u79 79),(R (R Z1363 u31 31) u59 59),(R u62 Z2339 62),Z3837⟩,⟨Z735,(R u128 (R u96 Z1650 96) 128),Z2683,Z3954⟩⟩,⟨⟨⟨Z187,Z4091,Z187,Z187⟩,(R u82 Z1010 82),(R Z1979 u55 55),Z3445⟩,⟨Z406,(R u96 Z1222 96),Z2198,Z3682⟩,⟨Z615,Z1410,(R u63 Z2394 63),Z3884⟩,⟨(R u96 Z815 96),Z1746,(R u117 Z2789 117),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4120 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u117 Z1064 117),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3500⟩,⟨(R u65 Z450 65),Z1271,Z2231,Z3737⟩,⟨Z652,(R (R Z1470 u31 31) u61 61),Z2512,Z3912⟩,⟨(R u82 Z902 82),(R u34 Z1800 34),Z2958,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4030 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,Z948,(R Z1875 u53 53),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z315,(R Z4162 u120 120),Z315,Z315⟩,(R u82 Z1121 82),Z2109,Z3578⟩,⟨Z529,(R u82 Z1325 82),Z2311,Z3813⟩,⟨Z715,(R u96 Z1527 96),(R (R Z2642 u119 119) u123 123),(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4054,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z972 18),(R u98 Z1936 98),Z3325⟩,⟨Z385,(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3633⟩,⟨Z594,Z1369,(R u48 Z2344 48),Z3861⟩,⟨(R Z750 u31 31),(R u34 (R u1 Z1663 1) 34),(R u117 Z2733 117),(R Z3959 u124 124)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4103 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1023,(R Z1984 u55 55),Z3462⟩,⟨(R u1 Z421 1),Z1236,(R (R Z2217 u111 111) u123 123),Z3688⟩,⟨Z621,(R u96 Z1421 96),(R u63 Z2401 63),Z3896⟩,⟨Z830,Z1763,Z2878,Z3981⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4126,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1076,Z2067,Z3517⟩,⟨Z486,Z1280,Z2239,Z3759⟩,⟨Z664,Z1479,Z2541,Z3918⟩,⟨(R u82 Z909 82),(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4036,(R u1 Z89 1),(R u1 Z89 1)⟩,Z952,(R u117 Z1888 117),(R u62 Z3195 62)⟩,⟨Z323,Z1132,Z2117,Z3585⟩,⟨Z541,(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3827⟩,⟨Z719,Z1534,Z2652,Z3943⟩⟩,⟨⟨⟨Z139,Z4059,Z139,Z139⟩,Z995,(R u98 Z1943 98),Z3335⟩,⟨Z398,Z1189,(R u98 Z2163 98),Z3641⟩,⟨Z601,(R (R Z1389 u95 95) u123 123),(R (R Z2376 u112 112) u126 126),Z3868⟩,⟨(R u48 Z781 48),(R u34 (R Z1729 u2 2) 34),(R (R (R u117 Z2748 117) u119 119) u125 125),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4108 u103 103),(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1048 u53 53),(R u48 Z2016 48),Z3467⟩,⟨(R u65 Z434 65),Z1248,(R (R Z2221 u111 111) u123 123),Z3716⟩,⟨Z631,Z1428,(R u48 Z2450 48),Z3900⟩,⟨(R u18 (R u1 Z840 1) 18),Z1770,(R (R Z2884 u55 55) u64 64),Z3985⟩⟩,⟨⟨⟨Z282,(R Z4131 u124 124),Z282,Z282⟩,(R u18 Z1087 18),Z2080,Z3538⟩,⟨(R Z509 u66 66),Z1286,Z2243,Z3763⟩,⟨(R Z668 u79 79),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3922⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),(R u62 Z2971 62),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4042,(R u1 Z102 1),(R u1 Z102 1)⟩,Z962,(R u34 Z1906 34),(R (R u62 (R Z3200 u61 61) 62) u64 64)⟩,⟨(R (R Z350 u79 79) u103 103),(R (R Z1153 u31 31) u55 55),(R u34 Z2128 34),Z3591⟩,⟨Z548,Z1343,(R u48 Z2331 48),Z3831⟩,⟨Z723,(R u128 (R u96 Z1645 96) 128),Z2656,(R Z3949 u103 103)⟩⟩,⟨⟨⟨Z175,(R Z4079 u103 103),Z175,Z175⟩,(R u82 Z1000 82),(R u98 Z1950 98),Z3352⟩,⟨Z402,Z1211,(R Z2191 u59 59),Z3661⟩,⟨Z611,Z1394,(R u63 (R u48 Z2385 48) 63),Z3880⟩,⟨(R u48 Z790 48),(R u98 Z1739 98),Z2753,(R Z3970 u79 79)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4114,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1057,(R u48 Z2025 48),Z3493⟩,⟨(R u65 Z443 65),Z1264,Z2226,Z3722⟩,⟨Z637,Z1447,(R (R u48 Z2459 48) u64 64),Z3907⟩,⟨(R u82 (R u65 Z866 65) 82),Z1792,(R (R Z2933 u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4146 u120 120),(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1107 82),Z2091,Z3543⟩,⟨Z515,(R u18 Z1293 18),(R (R Z2275 u112 112) u124 124),Z3774⟩,⟨Z694,Z1506,(R u98 (R u82 Z2587 82) 98),(R Z3928 u103 103)⟩,⟨Z926,(R u98 Z1838 98),(R (R Z3012 u124 124) u126 126),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4026,(R u65 Z25 65),(R u65 Z25 65)⟩,Z938,Z1852,Z3087⟩,⟨⟨Z309,(R Z4154 u120 120),Z309,Z309⟩,(R u82 Z1115 82),Z2102,Z3572⟩,⟨Z524,(R u82 Z1319 82),(R Z2300 u61 61),Z3792⟩,⟨Z704,(R u62 Z1519 62),(R (R Z2620 u55 55) u59 59),Z3934⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4048 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,Z969,(R u34 Z1918 34),Z3319⟩,⟨Z377,(R Z1176 u95 95),(R u98 Z2151 98),Z3613⟩,⟨(R Z564 u79 79),(R (R Z1364 u31 31) u59 59),(R u62 (R u48 Z2341 48) 62),Z3854⟩,⟨(R Z747 u31 31),(R u128 (R u96 Z1651 96) 128),(R (R Z2694 u120 120) u124 124),Z3955⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4095 u120 120),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1011 82),Z1980,Z3452⟩,⟨(R u1 Z408 1),(R u96 Z1225 96),Z2200,Z3683⟩,⟨Z616,Z1414,(R u63 Z2396 63),Z3885⟩,⟨(R u96 Z817 96),Z1751,(R (R Z2805 u120 120) u126 126),(R (R Z3977 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4121,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u117 Z1065 117),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3505⟩,⟨(R u65 Z452 65),Z1273,Z2233,Z3739⟩,⟨Z653,(R (R Z1471 u31 31) u61 61),(R Z2513 u53 53),(R Z3914 u120 120)⟩,⟨(R u82 Z903 82),(R u34 Z1801 34),(R (R Z2959 u123 123) u125 125),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4031,(R u65 Z31 65),(R u65 Z31 65)⟩,Z949,(R Z1877 u53 53),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z317,(R (R Z4163 u120 120) u124 124),Z317,Z317⟩,Z1126,(R Z2112 u97 97),Z3579⟩,⟨Z530,(R u82 Z1328 82),Z2320,Z3816⟩,⟨Z716,(R u96 Z1528 96),(R (R Z2645 u119 119) u123 123),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4055,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z981 18),(R u98 Z1937 98),Z3327⟩,⟨Z389,(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),Z3635⟩,⟨Z595,Z1370,(R u62 (R u48 Z2345 48) 62),Z3863⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),(R u117 Z2736 117),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4104 u103 103),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1025,Z2011,Z3463⟩,⟨(R u1 Z423 1),Z1239,(R Z2218 u111 111),Z3697⟩,⟨Z622,Z1423,(R u63 Z2402 63),(R Z3897 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1764,(R (R Z2880 u55 55) u64 64),Z3982⟩⟩,⟨⟨⟨Z244,Z4127,Z244,Z244⟩,(R u18 Z1077 18),Z2070,Z3524⟩,⟨Z491,Z1282,(R u48 Z2240 48),Z3760⟩,⟨(R Z665 u79 79),Z1481,(R u34 (R u18 Z2551 18) 34),(R Z3919 u79 79)⟩,⟨(R u82 Z910 82),(R u34 Z1813 34),Z2965,(R Z4009 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4038 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,Z953,(R u117 Z1898 117),(R u62 Z3197 62)⟩,⟨Z329,Z1135,(R u34 Z2119 34),Z3586⟩,⟨Z542,(R u82 Z1334 82),(R (R Z2328 u111 111) u125 125),Z3828⟩,⟨Z720,(R u96 Z1538 96),Z2653,Z3944⟩⟩,⟨⟨⟨(R Z163 u2 2),(R Z4061 u120 120),(R Z163 u2 2),(R Z163 u2 2)⟩,(R u82 Z997 82),(R u98 Z1944 98),Z3337⟩,⟨Z399,Z1192,Z2170,Z3642⟩,⟨Z605,(R (R Z1390 u95 95) u123 123),(R (R Z2378 u112 112) u126 126),Z3873⟩,⟨Z782,(R u98 Z1735 98),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4110 u103 103) u120 120),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1051,(R u48 Z2019 48),Z3488⟩,⟨(R u65 Z437 65),Z1251,(R (R Z2222 u111 111) u123 123),Z3718⟩,⟨Z632,(R u96 Z1432 96),(R u48 Z2453 48),Z3901⟩,⟨(R u82 (R u65 Z859 65) 82),Z1780,(R Z2885 u64 64),Z3986⟩⟩,⟨⟨⟨Z287,Z4141,Z287,Z287⟩,(R u18 Z1089 18),Z2083,Z3539⟩,⟨(R Z510 u66 66),Z1287,Z2253,Z3764⟩,⟨(R Z670 u79 79),(R (R Z1497 u95 95) u125 125),(R u98 (R u82 Z2577 82) 98),Z3923⟩,⟨Z917,(R u98 Z1829 98),(R u62 Z2977 62),(R Z4013 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,Z963,(R u34 Z1910 34),(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨(R (R Z351 u79 79) u103 103),(R (R Z1154 u31 31) u55 55),(R u34 Z2131 34),Z3595⟩,⟨Z554,Z1344,(R u62 (R u48 Z2332 48) 62),Z3832⟩,⟨Z725,(R u128 (R u96 Z1647 96) 128),Z2664,Z3950⟩⟩,⟨⟨⟨Z176,Z4081,Z176,Z176⟩,(R u82 Z1007 82),Z1955,Z3385⟩,⟨Z403,(R u96 Z1213 96),(R Z2193 u59 59),Z3665⟩,⟨Z612,Z1398,(R u63 (R u48 Z2388 48) 63),Z3881⟩,⟨(R u48 Z792 48),(R u98 Z1740 98),(R u62 Z2767 62),(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4116,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u117 Z1058 117),(R u48 Z2028 48),Z3495⟩,⟨(R u65 Z446 65),Z1265,(R u48 Z2228 48),Z3724⟩,⟨Z643,Z1455,(R (R u48 Z2460 48) u64 64),Z3908⟩,⟨(R u18 Z894 18),(R (R Z1794 u97 97) u103 103),(R (R Z2934 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4147,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1108 82),Z2093,Z3546⟩,⟨Z517,(R u18 Z1299 18),Z2276,Z3784⟩,⟨Z695,(R u62 Z1507 62),Z2594,Z3929⟩,⟨Z934,(R u98 Z1839 98),(R (R Z3013 u124 124) u126 126),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4027,(R u65 Z26 65),(R u65 Z26 65)⟩,Z940,Z1854,Z3091⟩,⟨⟨Z310,Z4155,Z310,Z310⟩,(R u82 Z1119 82),Z2103,Z3575⟩,⟨Z525,(R u82 Z1322 82),Z2307,Z3793⟩,⟨Z705,(R u62 Z1520 62),Z2636,(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4051,(R u65 Z125 65),(R u65 Z125 65)⟩,Z970,(R u34 Z1922 34),Z3321⟩,⟨Z380,(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3620⟩,⟨Z565,(R (R Z1366 u31 31) u59 59),(R u48 Z2342 48),Z3858⟩,⟨(R Z748 u31 31),(R u128 (R u96 Z1652 96) 128),(R (R Z2699 u120 120) u124 124),(R Z3957 u120 120)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4097,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1012 82),(R Z1982 u55 55),Z3456⟩,⟨(R u1 Z417 1),(R Z1231 u120 120),Z2205,Z3684⟩,⟨Z617,(R Z1415 u32 32),(R u63 Z2398 63),Z3886⟩,⟨(R u96 Z820 96),Z1752,Z2871,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4122 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u117 Z1069 117),Z2064,Z3506⟩,⟨Z455,Z1274,(R u48 Z2235 48),Z3756⟩,⟨Z654,(R (R Z1473 u31 31) u61 61),(R u117 Z2525 117),Z3915⟩,⟨(R u82 Z906 82),(R u34 Z1802 34),(R (R Z2960 u123 123) u125 125),Z4004⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4032 u124 124),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z950,(R u117 Z1886 117),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z318,(R Z4165 u124 124),Z318,Z318⟩,Z1129,(R Z2114 u97 97),Z3581⟩,⟨Z531,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3823⟩,⟨Z717,(R u96 Z1529 96),(R (R Z2646 u119 119) u123 123),Z3941⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4057,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R u98 Z1938 98),Z3328⟩,⟨Z391,Z1182,(R u98 Z2160 98),Z3637⟩,⟨Z599,Z1375,Z2362,Z3864⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),(R u117 Z2745 117),(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4106 u103 103),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1037,(R u48 Z2013 48),Z3464⟩,⟨(R u1 Z424 1),Z1242,(R (R Z2219 u111 111) u123 123),Z3703⟩,⟨Z628,(R u96 Z1425 96),(R u48 Z2446 48),Z3898⟩,⟨(R u18 (R u1 Z836 1) 18),Z1765,(R (R Z2881 u55 55) u64 64),Z3983⟩⟩,⟨⟨⟨Z275,(R Z4129 u120 120),Z275,Z275⟩,(R u18 Z1081 18),Z2076,Z3525⟩,⟨Z497,Z1283,(R u48 Z2241 48),Z3761⟩,⟨(R Z666 u79 79),Z1490,(R u34 (R u18 Z2557 18) 34),Z3920⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),(R u62 Z2966 62),(R Z4010 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4039,(R u1 Z100 1),(R u1 Z100 1)⟩,Z960,(R (R Z1900 u97 97) u103 103),(R (R u62 (R Z3198 u61 61) 62) u64 64)⟩,⟨Z332,Z1141,(R u34 Z2122 34),Z3587⟩,⟨Z546,Z1337,Z2329,Z3829⟩,⟨Z721,(R u96 Z1540 96),Z2654,Z3945⟩⟩,⟨⟨⟨Z172,Z4062,Z172,Z172⟩,(R u82 Z998 82),(R u98 Z1948 98),Z3339⟩,⟨Z400,(R Z1203 u32 32),Z2174,Z3644⟩,⟨Z606,(R (R Z1392 u95 95) u123 123),(R (R Z2379 u112 112) u126 126),Z3874⟩,⟨(R u48 Z784 48),(R u98 Z1736 98),(R (R u117 Z2751 117) u125 125),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4111 u103 103),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1052,(R u48 Z2020 48),Z3489⟩,⟨(R u65 Z440 65),Z1260,Z2223,Z3719⟩,⟨Z633,(R u96 Z1437 96),(R (R u48 Z2456 48) u64 64),Z3902⟩,⟨(R u82 (R u65 Z862 65) 82),Z1781,Z2912,(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z288,Z4142,Z288,Z288⟩,(R u18 Z1094 18),Z2086,Z3540⟩,⟨Z512,Z1288,Z2258,Z3765⟩,⟨Z671,(R (R Z1499 u95 95) u125 125),(R u98 (R u82 Z2583 82) 98),Z3924⟩,⟨Z922,(R u98 Z1836 98),(R u62 Z2978 62),(R Z4014 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,Z964,(R u34 Z1911 34),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R (R Z352 u79 79) u103 103),(R (R Z1155 u31 31) u55 55),(R u34 Z2137 34),Z3596⟩,⟨Z558,Z1349,(R u48 Z2333 48),Z3833⟩,⟨Z726,(R u128 (R u96 Z1648 96) 128),Z2665,Z3951⟩⟩,⟨⟨⟨Z184,Z4083,Z184,Z184⟩,(R u82 Z1008 82),Z1962,Z3397⟩,⟨Z404,Z1214,(R Z2195 u59 59),Z3670⟩,⟨Z613,Z1403,(R u63 (R u48 Z2390 48) 63),Z3882⟩,⟨(R u48 Z795 48),(R u98 Z1742 98),(R u62 Z2768 62),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4117,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u117 Z1059 117),(R u48 Z2031 48),Z3496⟩,⟨(R u65 Z447 65),Z1267,(R u48 Z2229 48),Z3733⟩,⟨Z650,Z1464,Z2488,Z3910⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1795 u97 97) u103 103),(R (R Z2935 u59 59) u61 61),Z3997⟩⟩,⟨⟨⟨Z300,Z4148,Z300,Z300⟩,(R u82 Z1109 82),Z2094,Z3559⟩,⟨Z518,(R u18 Z1303 18),Z2285,Z3787⟩,⟨Z701,Z1508,(R (R Z2615 u55 55) u59 59),Z3930⟩,⟨Z935,(R u98 Z1840 98),(R (R Z3017 u124 124) u126 126),(R Z4022 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
