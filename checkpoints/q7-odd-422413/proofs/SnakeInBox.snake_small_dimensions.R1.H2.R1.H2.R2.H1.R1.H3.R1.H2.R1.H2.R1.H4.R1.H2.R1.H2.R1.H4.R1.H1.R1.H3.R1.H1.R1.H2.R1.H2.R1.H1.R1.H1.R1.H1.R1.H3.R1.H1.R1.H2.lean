import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2084432 : Store4 := (node (node (node (node (node (lf 155655) (lf 16711622839) (lf 127558852821190) (lf 136349911810076)) (node (lf 1237015) (lf 1745101) (lf 134706483585203) (lf 119859250413626)) (node (lf 121506840682651) (lf 7852466261) (lf 3391773) (lf 128657893703776)) (node (lf 129204361715851) (lf 14698504347) (lf 3514795) (lf 129204361715851))) (node (node (lf 13355835527) (lf 103366643761306) (lf 1925227) (lf 133051511095326)) (node (lf 87421443301511) (lf 1663051) (lf 139104933028053) (lf 131954281152576)) (node (lf 10805829775) (lf 1540279456911376406) (lf 3522863) (lf 136355146301546)) (node (lf 792729753094504590) (lf 139103053766869) (lf 3252619) (lf 792729753094504590))) (node (node (lf 13624500363) (lf 139101174472861) (lf 139104396091627) (lf 11677491246)) (node (lf 7969822190145161576596) (lf 15906480331) (lf 136904768684216) (lf 16107724912)) (node (lf 1008911880453079196) (lf 53332287348761) (lf 3440961) (lf 1008911880453079196)) (node (lf 133602945163411) (lf 1843359) (lf 95667712540696) (lf 133602945163411))) (node (node (lf 10134659219) (lf 106115221553312) (lf 647215) (lf 13087719478)) (node (lf 102814874558611) (lf 63228026216531) (lf 3162371) (lf 126458199326806)) (node (lf 15503515783) (lf 136904298930377) (lf 3359063) (lf 15503515783)) (node (lf 101717107859607) (lf 128658297348290) (lf 138548666662936) (lf 101717107859607)))) (node (node (node (lf 1597575) (lf 136902151184537) (lf 1908841) (lf 102265185058846)) (node (lf 47830433718279) (lf 47834057990151) (lf 134156727763122) (lf 128655343566906)) (node (lf 8117414157133615939732) (lf 14564368595) (lf 3440927) (lf 138553498501216)) (node (lf 128655344099466) (lf 53332555817037) (lf 3342691) (lf 128655344099466))) (node (node (lf 891803995751956615) (lf 35738222026797) (lf 7181262891) (lf 12482723875)) (node (lf 100615985488019) (lf 50033081278475) (lf 138555110105300) (lf 639043)) (node (lf 720663361889681550) (lf 119311441748119) (lf 3408183) (lf 138554572243056)) (node (lf 96218677297294) (lf 123709890928797) (lf 3506553) (lf 96218677297294))) (node (node (lf 96217938911367) (lf 138551351550108) (lf 131957302051020) (lf 119858445107246)) (node (lf 1269787) (lf 647243) (lf 1711436585663037532) (lf 14630469710)) (node (lf 417827) (lf 123709622509781) (lf 3178821) (lf 417827)) (node (lf 133053122240658) (lf 123159933796510) (lf 10201096216) (lf 133053122240658))) (node (node (lf 12013723795) (lf 680003) (lf 16175169768) (lf 123157516910646)) (node (lf 120409073885339) (lf 133605092925651) (lf 3293443) (lf 136353804124246)) (node (lf 127005875298439) (lf 9150593986187843240136) (lf 3539287) (lf 127005875298439)) (node (lf 101167352037526) (lf 860261) (lf 100066027552796) (lf 101167352037526)))) (node (node (node (lf 106662426919046) (lf 1414163272303001642) (lf 16175145191) (lf 10603839518)) (node (lf 47832446984211) (lf 127007083520135) (lf 66528306159701) (lf 138550948364346)) (node (lf 157232243359766) (lf 14832836821) (lf 3227941) (lf 16912449637)) (node (lf 7315365933) (lf 68725987057749) (lf 3285391) (lf 7315365933))) (node (node (lf 5033517067) (lf 35738221977629) (lf 129758144512202) (lf 14630469667)) (node (lf 7895918115861830975622) (lf 129207314768011) (lf 1693419988130136120) (lf 14631329882)) (node (lf 106113677910169) (lf 14430134471) (lf 3359035) (lf 106113677910169)) (node (lf 16174817457) (lf 139103053717661) (lf 3375485) (lf 16174817457))) (node (node (lf 1543675923) (lf 175926223011896) (lf 925799) (lf 128654538260526)) (node (lf 50031738724379) (lf 7584096335) (lf 139104664527069) (lf 15704342606)) (node (lf 30239724199943) (lf 136904298930391) (lf 3342661) (lf 30239724199943)) (node (lf 7852204085) (lf 15101305049) (lf 119856968712216) (lf 7852204085))) (node (node (lf 14161436819) (lf 1728707) (lf 16175136944) (lf 131953610063926)) (node (lf 120409073868939) (lf 133605361344659) (lf 3514795) (lf 126458467762266)) (node (lf 1515697) (lf 1558296054712647754) (lf 3490139) (lf 1515697)) (node (lf 35737953558553) (lf 7047274595) (lf 10469621788) (lf 35737953558553)))) (node (node (node (lf 4764917767) (lf 103916399648939) (lf 136905372803273) (lf 10604027934)) (node (lf 47832446984199) (lf 14564270279) (lf 112434676543674628493180980) (lf 119859653066816)) (node (lf 157232243359766) (lf 1761367) (lf 3162407) (lf 136354877866086)) (node (lf 97318524510375) (lf 68725987057693) (lf 3506547) (lf 97318524510375))) (node (node (lf 11476787339) (lf 68723839311901) (lf 129207784521898) (lf 16912449571)) (node (lf 119307817394327) (lf 6241755211) (lf 136905641107641) (lf 15435874371)) (node (lf 123705863938201) (lf 1777753) (lf 3522875) (lf 123705863938201)) (node (lf 92484965266054652776169490) (lf 9298167940976811344028) (lf 3383707) (lf 92484965266054652776169490))) (node (node (lf 3422740499) (lf 106115557105825) (lf 876623) (lf 138550143057966)) (node (lf 50031738740763) (lf 925793) (lf 139104597410012) (lf 16912449614)) (node (lf 11745419399) (lf 136903762043033) (lf 3162443) (lf 11745419399)) (node (lf 1396146674501828630) (lf 123709823844512) (lf 128653061865496) (lf 1396146674501828630))) (node (node (lf 86321931657363) (lf 1679555) (lf 1666395641519816754) (lf 105565599039546)) (node (lf 10478164998020038606868) (lf 1744981) (lf 3277077) (lf 136354072559706)) (node (lf 58827831894059) (lf 14832853203) (lf 3375457) (lf 58827831894059)) (node (lf 12953526455) (lf 6913024071) (lf 126454307012636) (lf 12953526455))))) (node (node (node (node (lf 9518817198302440800262) (lf 136901614297241) (lf 127558852821158) (lf 138548935098396)) (node (lf 47830433718291) (lf 116561924391106) (lf 133605898215603) (lf 123157785346106)) (node (lf 121508719763613) (lf 5973385237) (lf 3490077) (lf 131956428636256)) (node (lf 129205167022219) (lf 990912328639266970) (lf 3539297) (lf 129205167022219))) (node (node (lf 11208417415) (lf 102816283967642) (lf 7315742819) (lf 136350046027806)) (node (lf 100615985504407) (lf 50033081294923) (lf 138555110105330) (lf 133053792796736)) (node (lf 10671579287) (lf 1540278906820018198) (lf 3162419) (lf 138554169589866)) (node (lf 96768768688294) (lf 139103053766861) (lf 3375481) (lf 96768768688294))) (node (node (lf 7453250302387237781643) (lf 105565801365660) (lf 132507057873101) (lf 13087653934)) (node (lf 972878684850667668) (lf 13758980237) (lf 1121530463204868280) (lf 16644595832)) (node (lf 1008911880453062808) (lf 66526426882073) (lf 3506497) (lf 1008911880453062808)) (node (lf 133603213598867) (lf 1794263) (lf 100065759117336) (lf 133603213598867))) (node (node (lf 12013707411) (lf 1597507) (lf 1974385) (lf 12214452278)) (node (lf 120407060603027) (lf 50033618214931) (lf 3187075) (lf 128657222615126)) (node (lf 100617059360903) (lf 123709622395033) (lf 3408215) (lf 100617059360903)) (node (lf 100617327796375) (lf 133056343859394) (lf 86871887822876) (lf 100617327796375)))) (node (node (node (lf 1204363) (lf 16711622809) (lf 1621357445551800420) (lf 105563719991326)) (node (lf 47832447000599) (lf 12027736546106338197510) (lf 133605831098546) (lf 131953878499386)) (node (lf 8117414155484147122316) (lf 14832804051) (lf 3490079) (lf 16107044965)) (node (lf 1053944579064422538) (lf 68725987057755) (lf 3178857) (lf 1053944579064422538))) (node (node (lf 1138699) (lf 35738222026781) (lf 130307900334283) (lf 1597475)) (node (lf 118209782145171) (lf 99740291179273090748661770) (lf 2039929) (lf 1597518)) (node (lf 88521357631641) (lf 14564384967) (lf 3424567) (lf 136355683172466)) (node (lf 12953460911) (lf 139103322218701) (lf 3539321) (lf 12953460911))) (node (node (lf 86871016292486) (lf 1581121) (lf 138554371817676) (lf 123156980039726)) (node (lf 17044376608779) (lf 647239) (lf 1711436585663037500) (lf 15033172046)) (node (lf 811043) (lf 136903762043093) (lf 3195205) (lf 811043)) (node (lf 133053390676114) (lf 1843297) (lf 13087473688) (lf 133053390676114))) (node (node (lf 14161207443) (lf 811075) (lf 132506990739632) (lf 12214640694)) (node (lf 102815008776339) (lf 133605361361107) (lf 3326211) (lf 138552827412566)) (node (lf 1450151) (lf 8265118743802991411352) (lf 3359067) (lf 1450151)) (node (lf 100617260679318) (lf 893029) (lf 102265050841116) (lf 100617260679318)))) (node (node (node (lf 319495) (lf 1414163272303001626) (lf 136904835915977) (lf 117658348077086)) (node (lf 30238650327047) (lf 127008023044231) (lf 68727329415253) (lf 13087801408)) (node (lf 157232243359766) (lf 16443449557) (lf 3260709) (lf 128658296356966)) (node (lf 1433647) (lf 53332555767837) (lf 3359091) (lf 1433647))) (node (node (lf 11476770955) (lf 68723839311925) (lf 129758144512170) (lf 15033172003)) (node (lf 7896026205551422750854) (lf 981896882577490058) (lf 13872496542763149099064) (lf 15033172035)) (node (lf 123705863954585) (lf 14430134423) (lf 3391803) (lf 123705863954585)) (node (lf 131954281685166) (lf 139103053652125) (lf 3391869) (lf 131954281685166))) (node (node (lf 1812111379) (lf 21475369020) (lf 925775) (lf 131953073193006)) (node (lf 32437673615379) (lf 794703) (lf 139104664527037) (lf 16107044942)) (node (lf 56628540203047) (lf 123709622509721) (lf 3162439) (lf 56628540203047)) (node (lf 7852171285) (lf 15101304993) (lf 123155503644696) (lf 7852171285))) (node (node (lf 7748434236364146507923) (lf 1859779) (lf 1990771) (lf 133053121708086)) (node (lf 8043492070650799079562) (lf 8929206034056162730178) (lf 3547567) (lf 128657491050586)) (node (lf 1908913) (lf 1558296054712647706) (lf 3539291) (lf 1908913)) (node (lf 66524816023607) (lf 7047274567) (lf 117658213859356) (lf 66524816023607)))) (node (node (node (lf 4765048839) (lf 102816351084699) (lf 16712081641) (lf 126454441230366)) (node (lf 87421443301523) (lf 15638012103) (lf 139104933028083) (lf 123158187999296)) (node (lf 88521357615247) (lf 48934106587159) (lf 3309863) (lf 138553901154406)) (node (lf 97318524510351) (lf 68725718491165) (lf 3539315) (lf 97318524510351))) (node (node (lf 13624270987) (lf 106115557187741) (lf 1941613) (lf 100067235512366)) (node (lf 119307817394325) (lf 761933) (lf 136905574121688) (lf 15436636262)) (node (lf 123708011454621) (lf 53332287348821) (lf 3350935) (lf 123708011454621)) (node (lf 92487031319405306755432466) (lf 9298167940976811278492) (lf 85772107743256) (lf 92487031319405306755432466))) (node (node (lf 5570224147) (lf 106115490054320) (lf 876591) (lf 102266795671606)) (node (lf 87421711769747) (lf 1728595) (lf 139104597409980) (lf 119861129461846)) (node (lf 15503581351) (lf 136904298930389) (lf 3342667) (lf 15503581351)) (node (lf 1396146674501730326) (lf 1859683) (lf 131951596797976) (lf 1396146674501730326))) (node (node (lf 117108525703317) (lf 1745091) (lf 1666395641519685682) (lf 13087752250)) (node (lf 1279072875734867994) (lf 6241820755) (lf 3375385) (lf 138553095848026)) (node (lf 90068884478223274941366282) (lf 14832853147) (lf 3408225) (lf 90068884478223274941366282)) (node (lf 106115288719513) (lf 6912794663) (lf 128653330300956) (lf 106115288719513))))) (node (node (node (node (lf 1138823) (lf 12953526425) (lf 127558852591782) (lf 95668115193886)) (node (lf 30238650343447) (lf 1630279) (lf 134156727894226) (lf 12483076154)) (node (lf 121506572181645) (lf 6241820693) (lf 3359007) (lf 133055940280416)) (node (lf 102266259726474) (lf 1810525) (lf 3162467) (lf 102266259726474))) (node (node (lf 13355901063) (lf 1548349) (lf 7315742795) (lf 138549069316126)) (node (lf 100615582834823) (lf 58829979623499) (lf 136355885498580) (lf 136352327729216)) (node (lf 10671579279) (lf 14564384979) (lf 3277107) (lf 133057014022256)) (node (lf 96768768688270) (lf 139103053766813) (lf 3424633) (lf 96768768688270))) (node (node (lf 13691363466) (lf 138551351550138) (lf 139104127639757) (lf 11677581358)) (node (lf 972878685320454294) (lf 15906611405) (lf 2072701) (lf 16913031292)) (node (lf 319523) (lf 66526963769429) (lf 3522881) (lf 319523)) (node (lf 102266796662930) (lf 1794207) (lf 102264782405656) (lf 102266796662930))) (node (node (lf 14161191059) (lf 581699) (lf 925801) (lf 117659958689846)) (node (lf 102814874558603) (lf 102158438002440724053245970) (lf 3260675) (lf 131955757547606)) (node (lf 127005875364007) (lf 136904298930329) (lf 3424599) (lf 127005875364007)) (node (lf 101167352135846) (lf 133056612294850) (lf 10469269532) (lf 101167352135846)))) (node (node (node (lf 1597579) (lf 1531963) (lf 136905372803303) (lf 10603749406)) (node (lf 30238650327059) (lf 127008023060679) (lf 2007157) (lf 133053390143546)) (node (lf 1302559) (lf 16443416787) (lf 3522847) (lf 16241279077)) (node (lf 4094009387) (lf 53332555816989) (lf 3309929) (lf 4094009387))) (node (node (lf 2885902347) (lf 68723839311931) (lf 130307900334251) (lf 639011)) (node (lf 100615985488007) (lf 129207314784459) (lf 1693419988130267224) (lf 14362001475)) (node (lf 106113677910173) (lf 14564384919) (lf 3506487) (lf 138555109113976)) (node (lf 16174686383) (lf 123709890863261) (lf 3187075) (lf 16174686383))) (node (node (lf 95668115988618) (lf 175926223011896) (lf 138554573168844) (lf 11677769774)) (node (lf 32437673631771) (lf 5302214727) (lf 1711436585662906428) (lf 827470)) (node (lf 1315106070263595042) (lf 119311441764505) (lf 3260741) (lf 1315106070263595042)) (node (lf 3557187605) (lf 6510321753) (lf 10201186328) (lf 3557187605))) (node (node (lf 12013756563) (lf 1630403) (lf 132506990739632) (lf 126456051843126)) (node (lf 102815008776331) (lf 133605361377491) (lf 3350935) (lf 123159932829786)) (node (lf 1515687) (lf 9150593986187708924056) (lf 3391835) (lf 1515687)) (node (lf 1515577) (lf 958565) (lf 105563585773596) (lf 1515577)))) (node (node (node (lf 581639) (lf 1414163272302936090) (lf 16712016103) (lf 119857371365406)) (node (lf 47830836371463) (lf 963880284776317062) (lf 68727329415221) (lf 12885540928)) (node (lf 19193389082) (lf 16443482325) (lf 3309861) (lf 131956831289446)) (node (lf 3154468903) (lf 68725987057741) (lf 3391859) (lf 3154468903))) (node (node (lf 13624254603) (lf 35738221912093) (lf 129758144315562) (lf 16107044899)) (node (lf 1253401) (lf 1053954476615417994) (lf 1693419987324829752) (lf 15033983072)) (node (lf 123708011454623) (lf 14430036119) (lf 3440955) (lf 123708011454623)) (node (lf 1466419) (lf 9298167940976811344076) (lf 3416479) (lf 1466419))) (node (node (lf 3422724115) (lf 21475369016) (lf 925743) (lf 133052584837166)) (node (lf 32437673615371) (lf 925775) (lf 139104664395965) (lf 16241279054)) (node (lf 10847144907794593103878) (lf 136903762043081) (lf 3211591) (lf 10847144907794593103878)) (node (lf 1499191) (lf 15101272225) (lf 10201374744) (lf 1499191))) (node (node (lf 10182981059645284720658) (lf 1459221260487196738) (lf 64329148424243) (lf 136351656640566)) (node (lf 8043618171440365453450) (lf 8043744303020015894674) (lf 3383707) (lf 131956025983066)) (node (lf 1908921) (lf 1558296054712582170) (lf 3178845) (lf 1908921)) (node (lf 66524279136281) (lf 7047274535) (lf 119857237147676) (lf 66524279136281)))) (node (node (node (lf 10134610055) (lf 103366643826858) (lf 16175145161) (lf 128653464518686)) (node (lf 100615582834835) (lf 15638143177) (lf 136905641320661) (lf 126456722931776)) (node (lf 10805829787) (lf 1540279456911474758) (lf 3244331) (lf 131957099724906)) (node (lf 97318524477583) (lf 105181121531399715324264476) (lf 3309941) (lf 97318524477583))) (node (node (lf 11476885643) (lf 139101174472891) (lf 68727060930667) (lf 102266258800686)) (node (lf 828750302635278484) (lf 893005) (lf 136905574121656) (lf 15705071722)) (node (lf 123708011454617) (lf 66526426882133) (lf 3375425) (lf 123708011454617)) (node (lf 102816619585683) (lf 1843419) (lf 86871619387416) (lf 102816619585683))) (node (node (lf 5570256915) (lf 106115490054304) (lf 843855) (lf 105565330604086)) (node (lf 87421711769739) (lf 50033618231379) (lf 139104597278908) (lf 123159664394326)) (node (lf 12282290311) (lf 123709622493337) (lf 3162451) (lf 12282290311)) (node (lf 1396146124410372118) (lf 106993846205060452603936802) (lf 133051108442136) (lf 1396146124410372118))) (node (node (lf 116558434312338) (lf 1679561) (lf 1666395090623021106) (lf 12482887738)) (node (lf 88521223397525) (lf 5704933397) (lf 3424537) (lf 15033213024)) (node (lf 102816082649227) (lf 121510733439131) (lf 3440993) (lf 102816082649227)) (node (lf 136902151184567) (lf 128108608643239) (lf 131951865233436) (lf 136902151184567))))) (node (node (node (node (lf 1204359) (lf 16711688377) (lf 127008761233574) (lf 100066161770526)) (node (lf 47830836387863) (lf 56630687948871) (lf 134156727894194) (lf 126456320278586)) (node (lf 6936696433977169445004) (lf 7852433429) (lf 3408159) (lf 136354475212896)) (node (lf 128654538793098) (lf 53332555817045) (lf 3309923) (lf 128654538793098))) (node (node (lf 13356032135) (lf 35738222026805) (lf 7315742763) (lf 11677319203)) (node (lf 118209782161559) (lf 58829979639883) (lf 138554908754132) (lf 138551351017536)) (node (lf 10671546511) (lf 119311441748167) (lf 3359031) (lf 136355548954736)) (node (lf 96768768655502) (lf 139103322218709) (lf 3449251) (lf 96768768655502))) (node (node (lf 96217938911371) (lf 138551150198940) (lf 139104396091597) (lf 117659421818926)) (node (lf 972878685320454292) (lf 14832738445) (lf 68727329235005) (lf 14362001486)) (node (lf 352291) (lf 66526963769369) (lf 3547567) (lf 352291)) (node (lf 133053390700723) (lf 1761439) (lf 105563317338136) (lf 133053390700723))) (node (node (lf 10403111059) (lf 614467) (lf 132507057856689) (lf 119858981978166)) (node (lf 120407060603019) (lf 102158438020455122562727954) (lf 3285391) (lf 133055269191766)) (node (lf 127005338427527) (lf 136903761928345) (lf 3490135) (lf 127005338427527)) (node (lf 101167352135830) (lf 827491) (lf 95667980976156) (lf 101167352135830)))) (node (node (node (lf 1597587) (lf 33539064487963) (lf 132506789404873) (lf 13087522846)) (node (lf 47830836371475) (lf 118210990497927) (lf 68727597867123) (lf 136351925076026)) (node (lf 157232243359766) (lf 14295916693) (lf 3195173) (lf 16643981413)) (node (lf 7315234859) (lf 68725718605853) (lf 3309933) (lf 7315234859))) (node (node (lf 5033385995) (lf 68723570860061) (lf 130307900137643) (lf 14362001443)) (node (lf 118209782145159) (lf 129206375243915) (lf 1693419988130267192) (lf 14362894422)) (node (lf 123705863954589) (lf 119311441649815) (lf 3522871) (lf 123705863954589)) (node (lf 132504104607919) (lf 139103322218653) (lf 3219847) (lf 132504104607919))) (node (node (lf 95668115988614) (lf 175926223011896) (lf 925803) (lf 126455514972206)) (node (lf 50029859676187) (lf 7583948877) (lf 1711436585126035516) (lf 15435874382)) (node (lf 1368103) (lf 123709622509769) (lf 3293509) (lf 1368103)) (node (lf 7852171315) (lf 193520556802136) (lf 117657945423896) (lf 7852171315))) (node (node (lf 14161240211) (lf 1663171) (lf 16175169712) (lf 128655075131446)) (node (lf 120409073868947) (lf 133605092909203) (lf 3449251) (lf 14630559834)) (node (lf 1908903) (lf 1794139) (lf 3440987) (lf 1908903)) (node (lf 35737953558581) (lf 1892455) (lf 13087506460) (lf 35737953558581)))) (node (node (node (lf 2617434119) (lf 1414162721943142426) (lf 15638257865) (lf 123155906297886)) (node (lf 47832447049751) (lf 1035937878814244998) (lf 112434528969722038816768052) (lf 117660629778496)) (node (lf 19193389078) (lf 14832803989) (lf 3326245) (lf 133056342933606)) (node (lf 166029410254886) (lf 53332555702301) (lf 3424627) (lf 166029410254886))) (node (node (lf 10403045515) (lf 68723839311917) (lf 1062978719843958954) (lf 16643981347)) (node (lf 10330573028832560988180) (lf 630859) (lf 136905641238745) (lf 1597541)) (node (lf 106113677893785) (lf 972895731106496662) (lf 3506491) (lf 106113677893785)) (node (lf 63225878470707) (lf 8265136760400524181660) (lf 3539325) (lf 63225878470707))) (node (node (lf 1812127763) (lf 106115557171361) (lf 876647) (lf 136351119769646)) (node (lf 50029859659787) (lf 794701) (lf 139104127525053) (lf 16643981390)) (node (lf 12282355879) (lf 119311441666201) (lf 3342663) (lf 12282355879)) (node (lf 1396146674501828646) (lf 123709890961569) (lf 126454038577176) (lf 1396146674501828646))) (node (node (lf 10182981059645553156114) (lf 1646787) (lf 1666395641519816786) (lf 138550679928886)) (node (lf 1286173) (lf 8929188018558074372242) (lf 3178773) (lf 133055537627226)) (node (lf 1400875) (lf 1558295504352788506) (lf 3318163) (lf 1400875)) (node (lf 66524816023577) (lf 57731273252903) (lf 123155772080156) (lf 66524816023577)))) (node (node (node (lf 11208351879) (lf 103366643826842) (lf 16712016073) (lf 131951999451166)) (node (lf 118207768879251) (lf 127557845983430) (lf 139104664576213) (lf 128655746220096)) (node (lf 10805829783) (lf 1540279456911474710) (lf 3326251) (lf 133056611369066)) (node (lf 96218744414351) (lf 123709890978005) (lf 3342709) (lf 96218744414351))) (node (node (lf 13624369291) (lf 139100906021021) (lf 110016382146554406048989228) (lf 105564793733166)) (node (lf 972865490711134356) (lf 14832738507) (lf 136905573990584) (lf 16107044931)) (node (lf 1008894837821505688) (lf 66526963769431) (lf 3408193) (lf 1008894837821505688)) (node (lf 133603213631667) (lf 1843415) (lf 10200834072) (lf 133603213631667))) (node (node (lf 5570453523) (lf 106115489988768) (lf 843823) (lf 12214362166)) (node (lf 102815008792731) (lf 63228026200147) (lf 139104060407996) (lf 14362124374)) (node (lf 15503646887) (lf 136903762026649) (lf 3277139) (lf 15503646887)) (node (lf 101717107957911) (lf 133606435250403) (lf 136349643374616) (lf 101717107957911))) (node (node (lf 116558702747794) (lf 1745097) (lf 134706483716275) (lf 117660227125306)) (node (lf 103914654638235) (lf 6241853525) (lf 3522841) (lf 126458870415456)) (node (lf 129205167055019) (lf 14698569931) (lf 3490145) (lf 129205167055019)) (node (lf 12416639129) (lf 127008828350631) (lf 133051376877596) (lf 12416639129))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c9c38382d10dad 0x114422986ce8e5f 0x1c5422a864e8e63 0x114422f86528e67) (w 0x16e428247338e66 0x44c39ac53d0a0b 0x1ce62dc853c8e6f 0x176a39dc73504a5)) (q (w 0x1cf63938703068e 0x1a3c39fc0d90225 0x15123a0c6f90c46 0x1d0e12a854589e6) (w 0x142c12a84f10a85 0x1d1e064821e8e8b 0x15043a4c5a70b49 0x1d3612a84af0e97))) (q (q (w 0xa0a3a7c3df0801 0x169c2be475186ae 0x15e23aac5a50ea7 0x1d6608b87578a0a) (w 0x15e23adc5b90b45 0x16e4298475d8b72 0x13bc2a082548a63 0x15023afc4b10b4a)) (q (w 0x1d6c29347618b4e 0x9bc13984308eb7 0x1d960f681e68ec7 0x14323b3c4f10b51) (w 0x5fc0d4450d89e6 0x2940b181e88ed3 0x1db60df821c8ed7 0x1dbe37a838d0bf9)))) (q (q (q (w 0x17f23b8c0970e7d 0x5fc30447738456 0xb6434547758c0a 0x2040f347778d06) (w 0x113c22b87148ef3 0x1df606c81148ef7 0x148a3bfc1c30021 0x7cc0eb45238b5a)) (q (w 0x1e0e116824e8f03 0x45a3a3c2250e8d 0x14c429e4785810a 0x1e2612882110f0f) (w 0x142408b478b845a 0x1e3e22084688f1b 0x10c23c8c3590981 0x1cd408b47938882))) (q (q (w 0x16442a6479584a6 0x16d42bd479789f2 0x8fc10f47998b66 0x1e7635780108f37) (w 0x15fa3cfc4f50b61 0x1e862a1857f8b02 0x14aa3d1c1b104c1 0x16d429f44ef89de)) (q (w 0x1e9e12987a58b66 0x38e07180e70021 0x15e43d4c5b90ad5 0x1eb627885368f57) (w 0x141c299c5b50a65 0x1eb63d685708f5f 0x1ec6341823f0e11 0x38e33d80e30d01))))) (q (q (q (q (w 0x3943d9c6b10021 0x38e07180e901c2 0x423dac7a90b61 0x1ad400847b78d8a) (w 0x19ee33d80108f73 0x1d613a879700e9 0x145c13a84ed0aa1 0xeac1d382828f2f)) (q (w 0xd361a687508f77 0x76a3a8c5b90a4d 0x1d9c25847bd8eb6 0x1efe3a584b08ecf) (w 0x84a3e0c7510a79 0x13c429647c3836a 0x1f1e28581db0f8b 0x14243e4c5a70ac9))) (q (q (w 0x15823e6c3210f97 0x1f462d187cf8b72 0x423e9c4ef0a11 0x13cc29047d58cc2) (w 0x1d9e3b385668a43 0x1a5c33281f30dd1 0x1f660b281ea8faf 0x19d21d1c3a30505)) (q (w 0x1f6e3348665067e 0x16ca3eec7cf0af1 0x13c428547df8b6a 0x142e39c856089e3) (w 0x19a434d81f30e0d 0x1ce63e681108ac3 0x144c0dd84e70a49 0x144e2a4827489cf)))) (q (q (q (w 0x1f8630f84530c21 0x1f8e35084530d29 0x13b60a684ed0a2d 0x130228bc49b097d) (w 0x8f410f47e582de 0x87c01e821c8fcf 0x1fae3d082528fd3 0x1fb6325817d0f71)) (q (w 0x10d23f7c17f0345 0x6bc12d47f182fe 0x1fd61ef84328fe7 0x158c3fbc5b50ad9) (w 0x1fee1ef848a8ff3 0x43a3fec7d3021d 0x6bc39447ff8a1a 0x126c25d48018cb2))) (q (q (w 0x1b9420686e09007 0x56c2088404900b 0x14ac2d3878c900f 0x193c20686528a57) (w 0x20263e681168f1b 0x202e35d84510d81 0x203630f844f0c39 0x6a2407c1650809)) (q (w 0x1174308481182ca 0x116430e48138c36 0x8ac30148158c22 0x8ac3464817845a) (w 0x8e439148198bfe 0x118434a481b8bf6 0x9cc203481d8c7e 0x1d1408b481f84da)))))) (q (q (q (q (q (w 0x204c20687e09043 0x1b1c22e86e09047 0x209e3558010904b 0x20a62fb80cf0dd9) (w 0x1c72415c16f08e1 0x69a416c45708a2 0x20c60ab882f8356 0x20ce04e81bd03cd)) (q (w 0x194a41ac29d08e1 0x194241bc71d08b6 0x20de41b8455089e 0x20e6323833f0cad) (w 0x192c41dc45b0e01 0x1c241c786ec907b 0x14f412a483f8bee 0x169c2cb484189ea))) (q (q (w 0x164a421c5350b2f 0x5d423848458b72 0x13343d28250908f 0x16542da85289093) (w 0x21360da821c9097 0x1b923cfc79f0b25 0x14f4128484f85b2 0x214e0c3822290a3)) (q (w 0x12c242ac5ad09c1 0xd1c25844918922 0x2166112821e90af 0x168a2cac5b50b29) (w 0x10ec234485b908a 0x43e278810e90bb 0x8e442fc53d04a5 0x138c270800290c3)))) (q (q (q (w 0x138e0d7884e89c3 0x132a427c1af08e1 0x123c23d4863891a 0x76c3ad84b490cb) (w 0x219e3c382528eb7 0x1332434c22d04a5 0x6240d4486b8f4e 0x2106420852690db)) (q (w 0x21be0f881f30bbd 0x18fa438c7870429 0x196a439c63b03e6 0x1fcc325487583e2) (w 0x13cc29c48778e06 0x14e624784cc89e7 0x16c242bc1f510ad 0xfc21c48798a62))) (q (q (w 0x4c42e9487b807a 0x1c1c0ea856103ea 0x21fe16a870290fb 0xee01c803b0871) (w 0x1b4a440c1f304a9 0x1d5425a488385b2 0x221e2208432910b 0x1372444c17f0349)) (q (w 0x1362445c48d044a 0xe841d1488d8882 0xe8e44186ca8743 0x214447c7fd03b1) (w 0x123426e489183ea 0x5ac0d24893870a 0x225e0db8212912b 0x96a44cc30d05ed))))) (q (q (q (q (w 0x1d84128489b83f2 0x227618a84de8ec3 0x15762a485ad0ab9 0x171a2acc5ad0ab1) (w 0x123c36c489f84aa 0x228e20484b49143 0x187a452c23d09b9 0x10f426748a788e2)) (q (w 0x22ae0fa86a49153 0x17b2456c2d50d41 0x1ef425748af845e 0x22c618882828f7b) (w 0x22ce234817308dd 0xd3e1a4834f0505 0x11ea45ac3610505 0x22de24784b110b6))) (q (q (w 0x13d627a859308ed 0x12c22c9c4a70975 0x22ee24788b98686 0x6a245ec1730981) (w 0x172c00848bf8302 0xc42a85489183 0x1354254454984ea 0x97c0b8825c90ab)) (q (w 0x23160df82229187 0x1b923cbc7970299 0x89426f48c785aa 0x232e18984d89193) (w 0xf3a466c2990529 0xa041dd47eb8fd6 0x6fc0f543b98772 0x79c0b681ea8777)))) (q (q (q (w 0xb5432948cf837e 0x1212469c64511a3 0x5d425f48d5862a 0x139c0a648d78976) (w 0x1d5e3ab83ce89cf 0x21c08948d98226 0x23760df848a91b7 0x45246fc5b50a0d)) (q (w 0x1522470c2130f5e 0x852471c2a30552 0x1ebe06688db0f5e 0x942295c52b03b1) (w 0x120425248e58472 0x1efe3df82508903 0x12b2473c2c50895 0x1992474c409091a))) (q (q (w 0xf141e3866705c2 0x23b60d8846a91d7 0x972477c40d08e1 0x237c2b648f1826e) (w 0x3641ba873f11bf 0xd8c1ae828291e7 0x23de0fb825491eb 0xdd245ac35b1169)) (q (w 0x11a247cc2a7019e 0x33408948fb91ce 0x21c1a087cc91fb 0xe2c1ba47cd91b6) (w 0x225644a81a891ff 0xdcc3d5c7ab079d 0x240e0df84869203 0x88423884d30899))))))) (q (q (q (q (q (q (w 0x122c0af81c502d6 0xa6c17a8403090a 0xf7c219829504fe 0x241e168864a920b) (w 0x1004484c16f080d 0x942486c3df1217 0x8ec112863f10e6 0x18f42f388cf0442)) (q (w 0x15ac47f80d9019e 0x16c42da85b90a7e 0x19641c584c90b66 0x123424e849f0cae) (w 0x1814242864b0506 0xcc41df828d066a 0x19244868905078e 0xac4157803f0876))) (q (q (w 0x190c21c84330542 0x71201fc00b07be 0xf7c01f848b0306 0x1f142b3403f8016) (w 0x192a2dcc1d90ad7 0x894110463d85a6 0x21ce0da81d88f8b 0x193a3e9c7d303b1)) (q (w 0x1d4c1e7490588ba 0x241432247538aca 0x45a01fc03f121b 0x244618f890f8f96) (w 0x2312489c0970e71 0x104420148c58306 0x127c226815f122b 0x245e14083df090a)))) (q (q (q (w 0x24322a8c55104e9 0x191201fc03f122e 0xf7c486491785a6 0x246e2bd83ce9233) (w 0x13242d9c5b30b6a 0x1dfc0c2491d8716 0xfc48c848b0872 0xa5448549198c86)) (q (w 0x10ac159890d0786 0xa04321803f1232 0x5740ff81e8807f 0x247e11d88f09233) (w 0x58622681611229 0x58248ac0270805 0xf7c490c485093e 0xfe01f890d0502))) (q (q (w 0x133a293c75d0a4d 0x1e64264475d8f4a 0x248e16c86528f33 0x159a492c41b0979) (w 0x60c3bf45678b02 0x7140058184924f 0x160c2a288e49253 0x14be2a3852e9257)) (q (w 0x1912496c203097d 0x1d842d24907920e 0x44a3b0c4b50b4b 0x15962b285a70a12) (w 0xfc14184430e65 0x249c494492f8c86 0x1004201802702be 0x122c21c84a9082a))))) (q (q (q (q (w 0x111449783df090a 0x190c01f82830582 0x241e4838652807f 0x1672494c0970225) (w 0x9d424c854f0aee 0x24c60b881e8925f 0x792499c7c9063d 0x940f5493583f2)) (q (w 0x5b42604937880e 0x100a49cc4150806 0x24f620a893b82be 0xdc249fc579079d) (w 0x9c14a49418f56 0x10244a1c4010806 0x251e198803e928b 0x13744a4c2190389))) (q (q (w 0xacc0b084870872 0xbd4140830d0616 0x14003802503d2 0x250c14a816f02ea) (w 0xfc321836f128e 0x251e48683df1216 0x251c4a5c3bd0c91 0x12ea4a3c9230c96)) (q (w 0x10444a1494d881a 0xa0c17483df129f 0xfc32189470886 0x126c26c403f921a) (w 0x254606c8374928f 0x12122a7c54f04e9 0x157413a49538952 0x15c62c085708abb)))) (q (q (q (w 0xf3a4aac09703b1 0x104159492b9256 0x13624abc4330862 0x10c24acc49f074e) (w 0x89412d495b8542 0x257e11d821e92bb 0xaca4b0c2190309 0xa040208643077a)) (q (w 0xefc20a894292c7 0xa0c15f84df12a6 0x1044b0864312c6 0x1fd41ef848b0862) (w 0x253a4b1c03f121a 0x10432182b30786 0x1fd432582811246 0x243401f83df0862))) (q (q (w 0xcac49c492392c6 0x254c20a84011286 0x122c020896109be 0x248c14182bf0fea) (w 0xfc1ef84310c86 0x10342344923921a 0x25862838114929f 0xdcc2b6c56d0b6a)) (q (w 0x4524b1c5e7019e 0x7c412a4965819e 0x25a60fe84be92cf 0xbd21f1c27307c5) (w 0x9b414a42f584e2 0xace13782b2852b 0xbda179c27105e5 0x9b414b42f784e2)))))) (q (q (q (q (q (w 0xad613782b4852f 0x233244cc2711131 0xc5442a48cd84da 0x5ee0a3817a90ab) (w 0x1262205c3e90815 0x99c155449987da 0x125e1f684968557 0x6e20ddc1490375)) (q (w 0xfac21f41b98292 0xb9e13482e6887f 0x552172c26905c9 0x9941454155828a) (w 0x52e0a583dc8517 0x24621eec047117d 0x99c47148bf814a 0x13a6274800291c7))) (q (q (w 0xa275c4eb0005 0x143c0a6400389ca 0x143e288814c89cb 0x9d20a6c5150299) (w 0x153413a45118a96 0x14062da850084eb 0x140a27ec5a709f9 0x151c27f45038b02)) (q (w 0x14562d6858489ff 0x14622a3c5ad0aa5 0x16bc27245198b5a 0x14462d7851089cb) (w 0xa287c5a10a1d 0x164413a40038b22 0x13a62bb84e884eb 0x147a2a5c5770a9d)))) (q (q (q (w 0x14ec275451f8a76 0xf9c135814a89d7 0x9ae13983e08297 0x421f0c30d0901) (w 0x18ac00843e784e6 0x98e13180108903 0x4229dc6b70021 0x1aec008454d8c1e)) (q (w 0x154e36080108a9f 0x422bbc5ef0021 0x1af400845818d86 0x164619e854a8b0b) (w 0xbd22d0c54504a5 0x169e03880110526 0xbd400382951211 0xef44a182b30502))) (q (q (w 0x1fd42188041077e 0xfc491890d07be 0x14cc109403f8c86 0xbd403884868b5b) (w 0x36446d45af890a 0x18ae11582508b6b 0x14aa35bc2c508dd 0xf40c34919810a)) (q (w 0x12c43e8831e9247 0x25b6043811692d7 0x12d22d6c5ad0a0d 0x24a24b7c5090e92) (w 0x111c4594971819e 0x235618588d492e7 0xc36243830d0915 0x19424bac0970a55))))) (q (q (q (q (w 0x112c234497788b2 0x25404784ea92f3 0x2a41f3497b822e 0x1164322497d815a) (w 0x15ca01fc03f0ca2 0x1e9c26745a18b42 0x25161ed89448f4f 0x13024bfc06b05e9)) (q (w 0x1034477898182e2 0x261627585889307 0x261e29e85050229 0x1d2e12a874b0969) (w 0x1e0a4c4c4690812 0xb6c244498b8a7a 0x10124c7c1b5131b 0x57c1dd4991829e))) (q (q (w 0x3d600380f49327 0x17042f380cf11b5 0xdd24cac13d0276 0x2a40f3456d8ada) (w 0x103447d49978382 0x1d960da87649333 0x1034234843b0f4d 0x14241a189328f4f)) (q (w 0x266e11e84de9267 0x20824aec1ed12b9 0x1fe418f499d812e 0xb841a1808706e6) (w 0xf6c21d89568ff3 0x165c2d884770992 0x267e1b9856f0f52 0x25da4b5c08b12d5)))) (q (q (q (w 0x181417080cf133e 0xefc1e086470c8a 0x19641c28657091e 0x19241d485e7074e) (w 0x19543218283073e 0x2534486439f807e 0xa0c18a831111a6 0x9521cfc39f0c86)) (q (w 0x7dc043831f0a16 0x18fc2e086050686 0x4be09d8139025e 0x123c1c7823910d5) (w 0x21ae11f84dc8a17 0x24ca486c39f07b1 0x18141708995010e 0x24ce09e85c1026a))) (q (q (w 0x424cac08b063d 0x7d44b5499f803e 0xd0c043891092d7 0x268e2ca84769343) (w 0x251623b89450959 0x2514247888d0cb1 0x117422c864f0ca2 0x158c3e785950b46)) (q (w 0x19143028087063e 0xb8419c86430782 0x170401f86550c8e 0x24341a4835d0626) (w 0x195c1cf86430506 0x23c471434991a6 0xddc1668323012a 0x141c28487f70f92)))))))) (q (q (q (q (q (q (q (w 0x18142f380cf022a 0xd0c2e081330272 0xc72486c6270c9a 0x1fdc3e48377059a) (w 0x33c08a85070a12 0x4cc09c86050bce 0x21c18f4133921a 0xf043e78605128b)) (q (w 0x7dc24784b10b46 0x94444584b0934b 0x15a43e785450b46 0x21c1e08604934f) (w 0x269432c89a7063e 0x243409985c103ee 0x191417089330c7e 0x10fc2a5858e8267))) (q (q (w 0x24ce4c2814a921b 0xbe409983bf0c8d 0x19541cf86430506 0x4ce32b8349007e) (w 0x252a1a4c2870e71 0x14f447b41338266 0x45247bc505073f 0x260c327494b819a)) (q (w 0x4cc1ad88d308ba 0x4ce32286430506 0xd6e27585570515 0x155e250844909b1) (w 0x260e067838f06e5 0x179e2f3838f12c5 0x23c24b1c1b5043d 0x22ca4c2c23b03f6)))) (q (q (q (w 0x234c4bb89a58886 0x1362469c6450266 0xafc21849a9894a 0xb962ae82e49357) (w 0x15bc3e482cb0639 0x157416483708abb 0xecc141455d85c2 0xc44465456f8762)) (q (w 0x13340c8843e9197 0x103c200443f8992 0x102442e49ad851a 0x26be25684c910bb) (w 0x26b24d8c2db06e5 0xf7c4a949ad87be 0x26d61ef84309367 0x126625a81d10931))) (q (q (w 0x26de24f82e90909 0x7a224cc4990959 0x16c17349b982be 0xad202dc31d0642) (w 0x102c25642b58582 0x110c15684309377 0x26fe207878e937b 0xf3a4e0c5b30999)) (q (w 0x271612889c38f42 0x10fe2a5858f087d 0x163e07882b10705 0x271e203829b0805) (w 0x45a4e4c23d0441 0x8ac3f549cb812e 0x273e1cc83ce939b 0x255a4e8c4d10909))))) (q (q (q (q (w 0x274e1ef89b5057e 0x1e3a4eac1c90445 0x39411049d7853a 0x193a4edc18313b3) (w 0x5ac23849dd8802 0xf7c20789c713bf 0xacc00582f493c3 0x11741ed89dc93c7)) (q (w 0xc7c2b1859508ee 0xa6414e85c1010e 0x179a4eec33906c6 0xb4c3258657025e) (w 0x238a097c64705c2 0xc8c19e8059012a 0xdc423d82cd063a 0x16c43e787a9108a))) (q (q (w 0x103c234843b0992 0xf641c2845d0c9e 0xb8446989dd025e 0xf041de86050c92) (w 0x189c3268655091e 0x192c32386590cae 0x27844bc405985a6 0xfc13e8905081e)) (q (w 0x2344169864b00b2 0x4be226843080b3 0xcf613e840f12f1 0x179e3ef8749135d) (w 0xb4c32583bf00b1 0x255c20783e280b3 0x25dc313c4410f1e 0x164469827d0c86)))) (q (q (q (w 0x2344169864b077a 0x195e0df81e48c9b 0x116432789bf0ca1 0x193401f864f88ba) (w 0x16602c82d30c96 0x314063806100fd 0x16602c88d080c3 0x1936229864f0ca5)) (q (w 0x5ea327c4411311 0x253a287c50f0a3a 0x7f412d451d8882 0x234e0e581ea8ca3) (w 0x9524bcc339097d 0xd2c14149af83da 0xa644a1434b86aa 0xd7c14149bf8802))) (q (q (w 0x82413049dd86ce 0x253418a859293c3 0x10642c9494d881a 0x110c23449e584fe) (w 0xa0a4f4c34b13cf 0x82426049eb888a 0x88403681c893db 0x102420049ef843a)) (q (w 0x27ce0b8847093e3 0x10544fac2010981 0x106c4c0846a93ef 0x103448249818882) (w 0x279409982810b26 0x4ce46880590c7a 0x1e3622e84530f19 0x4cc02c851d11a1)))))) (q (q (q (q (q (w 0x1faa099c977120a 0x944664905845a 0x27e63c6805893cb 0x190c45a89e711a1) (w 0x27e409980590c7a 0xbc4245413392ee 0xe861d0894691a3 0x160a4bbc22d0f4d)) (q (w 0x21408949f98e86 0x27f64fc83ce93f7 0x13024ffc1bf043d 0x194c20c8a0193e6) (w 0x4cc01f836105aa 0x15ca02cc0590c7a 0x15c1ad41338e86 0xdc41b98019005e))) (q (q (w 0x1e121adc31f063a 0x1564155463d8a0a 0xd044ca45598a26 0x155e2ab82828ca7) (w 0x32e08a80cb12f5 0x25ee14184451351 0x15f21adc2e106b5 0x179e1e7857b0bce)) (q (w 0x10fe26482bd087d 0x98227ac3db09e9 0x1d541e74995827e 0x26a613f83b68eab) (w 0x972501c0c90229 0x167424b4a0583fa 0xafc4584a078a96 0x282607888c49163)))) (q (q (q (w 0x11044eb88cb0505 0x133c21382109417 0xb042254427845a 0x10444764a0d9166) (w 0x283e0e1822291db 0xd6a08cc8df0231 0xf3c2bc87cf0f52 0x149629281b886b7)) (q (w 0x1012508c54b0b39 0x82c2604a1382d6 0x94a50bc415142b 0xa042244a198456) (w 0x2876170831e9437 0x1efa50fc2e10639 0x1dfc10f4a21891e 0x21c17089109447))) (q (q (w 0x289e47b8116944b 0x7dc3af4a29810e 0x28ae3d682148ebf 0x19124bdc7bb12f5) (w 0x214479405980b2 0x268e4d18562945b 0x11a2517c2070981 0x111e22384d9096e)) (q (w 0x12f4518c313094d 0x28d61cc89c09467 0xdca161c2c30089 0x1ac0084a3781a2) (w 0xb4c3314a398046 0x198a51ec6691477 0x241251fc66f08b2 0xe344e64a418716))))) (q (q (q (q (w 0x290e16a8670939b 0x19a2522c2d50cc5 0xe644954a4785a6 0x8e41cc87ea9257) (w 0x292e0fb86749493 0x10e2526c17f0445 0x8bc2674a4f87be 0x294e3ae886894a3)) (q (w 0x271252ac1830445 0x4524e2c34703ee 0x3542754a578e76 0x74426640d381a6) (w 0x21a20e8c23304a2 0xa0a275c22d10e2 0x882438c3ad0752 0xd845234a5981d2))) (q (q (w 0xd8c3af85c294b7 0x6bc32e82d30cd2 0x123c230863b0672 0x1e3c33b8a5b0cea) (w 0x1d3c33984530ce2 0x117433684590cde 0x19c4238829d0532 0x296e331829d08a6)) (q (w 0x179e247838b0bcd 0x27c252ec38d1201 0x168c23b84ad07b6 0xc7c2b187cf0b2a) (w 0x19b447a85c3010e 0x181c170845d134a 0xefc1e086650cc6 0x19d424785e70cd2)))) (q (q (q (w 0x179e51f83390cc2 0x279c22e840d0cd9 0x27c633088b50cc6 0x19b4332840d13d1) (w 0xce4330845d0aba 0x27c4334838b0cc6 0x179e3398a3f0bce 0x27a633183bd148d)) (q (w 0x28f22f3c5e70cce 0x232c3308a5b12f6 0x26ac44648cb8882 0x232c20684b707c6) (w 0x19dc3c784411416 0x179e51f86610bce 0x1212465c45d0cc5 0x19b24d5c3130612))) (q (q (w 0x5bc0d148cb9196 0x664230863a93e3 0x110c23787f50cc6 0xf7c20389ab0506) (w 0x296c33085e71196 0x291433845e7947e 0x5fc11045e78bce 0x297e1ef89aa948b)) (q (w 0x2022530c38b079d 0x279c45a4809810e 0x19842068a4714c7 0x117433684590cde) (w 0x291e33184530ce2 0x11a2532c15b0805 0x19c422e866d0822 0x1972533c66308a6))))))) (q (q (q (q (q (q (w 0x123c0d381af0ebe 0x170c3398021004e 0x23d433b8a5f052a 0x110c2208283069e) (w 0x19d451d866914ce 0x19b4338863b148e 0x117422984610cde 0x296c2f3866308b2)) (q (w 0x25fa013c3390cc2 0xb0415943098612 0x12621a7c4390866 0x81413044999422) (w 0x1d7e22689b48bcf 0x19843ea877f11a1 0x28460ad81a292ff 0x291e110806d0439))) (q (q (w 0x14da52dc1af08dd 0x6dc23c4a67821e 0x11dc42581da94d3 0x12ec260848d03da) (w 0x10240a7875a9097 0x42535c401080e 0x7142454a6d80d2 0x1c0c16a86ca94df)) (q (w 0x29ce176848a94e3 0x7a253ac17d13a9 0x6bc0a14a7782ca 0x29e6162844c8287) (w 0x19f253dc1850871 0x29f60da81b70446 0x3ea53fc29d0809 0x2a0610985370a06)))) (q (q (q (w 0x137426d82c5076d 0x2a160db847a9507 0x75a543c1b703ad 0x101a544c53d0ea2) (w 0x29b2545c01f0042 0x2a360f481e5015a 0x100a433c8670421 0x10642344a8f881a)) (q (w 0xafc4a484369523 0x10de22284d909b6 0x10e410c837909b9 0xd2c2d781c506fe) (w 0x1214038843704e2 0x235c4d5849b090e 0xb0421c43798936 0xb5433e42c18866))) (q (q (w 0x252619285ae886f 0x2a4e36982d30e05 0x71454ac17f0e65 0x2a5e243848500e2) (w 0x208254cc2d10d41 0x25c3ca4a9b810a 0x2a7e04b831e953b 0xa741418a970581)) (q (w 0x2a5e4d5848504e2 0x2a8613e820b06d5 0x2a8e33882d10cd1 0xef4550837f025d) (w 0x12f44d5837905da 0x198a097c485152e 0x4bc4a442ed9546 0x17c2097c9ab090a))))) (q (q (q (q (w 0xdfe33e8611019a 0x9c41928415137d 0x12f2097c12f090a 0xa0c20f883502e2) (w 0x4bc19285af137a 0x4be24282711356 0x235a4a4c2d10c2d 0x25d430b412f825e)) (q (w 0xb042268432952f 0x68c01b899e9543 0xb84480499f834a 0x2a96169867c9547) (w 0x267a553c0ed0441 0x1292554c221148e 0x2aae26f84db062a 0x2ab60b180a503d5))) (q (q (w 0x2abe243830d0951 0x1a6c558c2d30d29 0x1d563aa84b09567 0x101a55ac9c70529) (w 0xf7c2014ab787be 0x5c40b681a29573 0x2af614284069577 0x1a0a44ec89d0949)) (q (w 0xb4c36c4abf954a 0x2b0e16a87269583 0x682562c2d30d05 0x128a0d0c17102da) (w 0xb4c44144a3913a 0xe2c1c686029107 0x227616988268c07 0x1bd2563c2d50aa5)))) (q (q (q (w 0xd1c2e84ac985a2 0x10dc3454acb8df2 0x2b362388882886f 0x2b3e341838d0bd5) (w 0x1bb2568c44108d5 0x2b043844ad385a6 0x4d416986b495ab 0x58c0f54ad78d56)) (q (w 0x2b6e441887e95b3 0xb4c36443a38746 0x2b7e16885cc95bb 0xb4c36b4ae1868e) (w 0x1bea570cae115c7 0x2b8439e4ae58732 0x180c57285f48e7b 0x228645086d495c3))) (q (q (w 0x17323a9c7531439 0xb142244ae585aa 0x174c16985cc95cf 0x3ac04d812895d3) (w 0x2bb616985d295d7 0xd3a05ec0790179 0x5fc21c4aef82fe 0x2636246898c95e3)) (q (w 0x1bb2579c2d30d8d 0xb543644af595ba 0xf041d14af78dea 0x20fe570883e95f3) (w 0x982570c17f1575 0x2b9c26e4afb840e 0x59c0d34ae789b6 0x2a241274afd9516)))))) (q (q (q (q (q (w 0x7401181a69513 0x794580ca6d15ff 0x117c3024b0383d2 0x2c160b481630c36) (w 0x1f92583c16f0979 0x2c2658384a70626 0x622585c17108d5 0x2aec586c1a70072)) (q (w 0x2962587c17102da 0x8f412d4a59847e 0x2c4e206846a9623 0x187258ac2d30c21) (w 0x81c5884b1788ae 0x2c6e20d84709633 0x27ce20d89f30979 0x22d258ec1ad08e1))) (q (q (w 0x140407d4b1f888e 0x140622084da81f7 0x1842590c2a706e9 0xa643a74b2388c2) (w 0x2c53d4b25853a 0x2c9e0af815b038a 0x100a594c4150805 0x1d7c4938411164e)) (q (w 0x2c9e1ef860f0872 0x2cae2018173034d 0x56c20184110fc1 0x2cb602083df030a) (w 0x2522597c4610c09 0x254a4a4c611077a 0xacc14085a709be 0x104430f894913a6)))) (q (q (q (w 0x1dfc14982911286 0xf7c3078b2d0432 0xbd24a4c041085e 0x1532596c295000e) (w 0x2cb2598c29305de 0x1532599c283055a 0x9f4148895705e2 0x122c1868b311666)) (q (w 0x183c21780411292 0xac42a6494987be 0x1f824abc9e305e2 0xa444ab89530882) (w 0xb04219827f051a 0xa524abc3df1292 0x15324f1c0070786 0x121424f89e302c2))) (q (q (w 0xa0c21982b105d6 0x183c4a482c112ae 0x56c59749e387be 0x26dc22684110806) (w 0x278c1598005052a 0x10cc16089570506 0x18441ef860f1292 0xc344db8b269293)) (q (w 0x254a4abc3df0502 0x255c14184450662 0x26d43078005052a 0x254a4f1c3df1292) (w 0xa4c598895713d6 0x25244da83df0c1e 0x2cb4222895292af 0x26d24f5c3df0506))))) (q (q (q (q (w 0x2c9e1ef828102c2 0x1f3c2d182cf0931 0x30c2de8343063a 0x12140ba82db061e) (w 0x1314220849f0c3e 0x27ac17c8a5f164e 0x250c14a8409004a 0x183c4f189570c26)) (q (w 0xf7c23986190c1a 0x26d43118611050a 0xbac49042cf9292 0xb5430f42eb8502) (w 0xbac14189bd061f 0x26d4308860f052a 0xf0c16783df1292 0xb5445342cf859e))) (q (q (w 0x18440c08b2e85d7 0xc761ef89490872 0x254c03684d10705 0xbc617884850916) (w 0x16f4306c34312d5 0xb6c51c80650186 0x181c53d81c30916 0x183c0b6815f02b6)) (q (w 0xbc42d7848d07be 0x271c309831d0a9a 0x9fc14c828d0522 0x188c4a489b5059e) (w 0x5ac175406587be 0x19420a84030c22 0x103c141406587be 0x24243a741c38886)))) (q (q (q (w 0x792032c3df00ca 0x20e4325429183fa 0x1a3c1a185c4859f 0x19d41a185c285d7) (w 0x23041a1858085e3 0x16060fe84c0863b 0x186619f83430ba5 0x18642ef83410e0d)) (q (w 0x1b741a385ce8c33 0x6ac0fc82609073 0x186441c86e8914f 0x17341a086c68c33) (w 0x230616885da9073 0x72a01cc0390345 0x24260f481e500d2 0x69a01cc039034d))) (q (q (w 0x1862490c17302de 0x9aa4a4c3390982 0x5f4536495782b6 0x156a4b5c21f0442) (w 0xa041b5451f8a3e 0x9cc1f2455b84fa 0x278e1388a3887cb 0xb0a184c3290611)) (q (w 0x11843c64035806a 0xca613788b08587 0x2b62326c4610c99 0x9c42d3478d815e) (w 0xb9613482e48b4f 0x1562458c3ed140d 0x9dc313455984ce 0x134002804e8c4f))))))))) (q (q (q (q (q (q (q (q (w 0x10cc02082b2809b 0x2c53a404f8862 0x189e13e862693d7 0x1d9a503c16311a5) (w 0xa523b3ca1f091e 0x24563a783df122a 0x28e61c680d11545 0x17c207ac00501e9)) (q (w 0x2c340d14a7585a6 0x228e3a488a29547 0x11c0d2803d0251 0x10c4020818495b3) (w 0x103425e4b278866 0x2ad655a8406965f 0x2cc600483c70f39 0x1c143768a1d0db9))) (q (q (w 0x1b9c24786ea9667 0x2cde033821e966b 0x185a491c923043d 0x6c444d4b39962a) (w 0x2cee220846e9137 0x9aa59ec1bf155d 0x6fc32b8aaf02be 0x2d0620e8470967f)) (q (w 0x1fe6067838f0ff1 0x2d0e39282d50da9 0x1c925a2c79f08f5 0x68a5a3c729091e) (w 0x96c10c8b4982ae 0x6ac12d4b4b8356 0x28725a7c207169b 0x5fc5544b51810e)))) (q (q (q (w 0x2d560af83e296a7 0x6fc32b802303cd 0x2d66169861696af 0x28725adc3cf0c2d) (w 0x286c2524b5d8686 0x101250dcae71556 0x7a25afc26b0526 0x129a5b0c01f003a)) (q (w 0x58c0d44b63837e 0x2d9e0d681a296cb 0x1da25b4c0670445 0x5940f24b6b8076) (w 0x2dbe0af8ab496db 0x7a405c832d0161 0x9740b9816b0b02 0x1e7c29c432d8ca2))) (q (q (w 0xdcc4c684cc8f3f 0x2dc60d88470931b 0x28422c0ca330b01 0x1dd43028a338356) (w 0x2dce30f880d08aa 0x187c5b984510c35 0x18740bf8b6696e7 0x186c22f84570c0a)) (q (w 0x6c4238816f0822 0x267a5b3c20d16e6 0xa1c308499f81de 0x1884032861c96e7) (w 0x12f451884c096eb 0x2de6103841516ef 0x982519c17f1465 0x2df61028b7b827a))))) (q (q (q (q (w 0x7d41a1808b0eb5 0x2dfe0db81d88eb7 0x2e0612987a50a71 0x2e0e0ff815703d1) (w 0x1c4a5c2c3c30d91 0x17d25c3c45f08b6 0x4543be8b89819a 0x2e3651285c49717)) (q (w 0x12f25c7c1b11635 0xa9c3764b918936 0x3645c44b938d96 0x23ce15388f29713) (w 0x68a5cac23d09b5 0x19925cbc14f02ee 0x173a5ccc5cf1232 0x178a5cdc097010a))) (q (q (w 0x17aa5cec0d101b2 0x21c33f4b9f819e 0x19925d0c5c50c12 0x2e8e5cd85c3010e) (w 0x76a5d2c3431449 0x7c41284ba7812e 0x28be20a8a2e9753 0x192c5d5c4610d95)) (q (w 0x2ebe21d87f4975b 0x260a5d8c4610c95 0x17dc414811311be 0x1bfa478c6ed11e2) (w 0x25c36e4bb388be 0x2ed61e283c30c2e 0x21da542c2e11509 0x1c0a43bc45108be)))) (q (q (q (w 0x1c0441e844f0fe6 0xf3c2468978976f 0x1d743c14979899a 0x2ee622d86d08ebb) (w 0x9ec4a94bbb88c2 0x12225dec27304e2 0x28ac1ba4bbf837e 0x2f0e282877c9783)) (q (w 0x15425e2c3910a95 0x10e25e3c3950722 0xe545e24bc98562 0x2f2e15e84c8978b) (w 0x2f360b480a503d1 0x5525e7c4731211 0x1d445bf8a87002e 0x2f4e4e3828297a3))) (q (q (w 0x29a63738b3514d1 0x5525eac1150c25 0x6040d241558a32 0x2a2c55a45198076) (w 0x1b6c06c861297af 0x65e0a7819697b3 0x1b1a5edc0d909d5 0x8b44334bdd88b2)) (q (w 0x199437381b70d2e 0xf7c0ad8b2890cf 0x20941ef8aaf17bf 0x5dc43386e3098a) (w 0x1e0a5f0c67f17ba 0x123426585b70a8a 0x1fd41ef843b090e 0x1a5c3eb8825045a)))))) (q (q (q (q (q (w 0x2f9646386c697c7 0x1b8c5f18bdf1049 0x52c069858897c7 0x2dfc1098a69002e) (w 0x1d4429888450f02 0x8b4262862f0d5a 0x1f5c4c586e7036e 0x162633286970dd2)) (q (w 0xb4274851b17a1 0x84c00b808d005b 0x14c40eb8b7f0422 0x1ab442881b70ea2) (w 0xfbc373822d0c5e 0xab421a44e9904a 0xe2c4ee86db0886 0x1abc20687a70982))) (q (q (w 0x214622986c68a37 0x146e116851b17c9 0xd9426088511009 0x7c42e7851b0dba) (w 0xfbc2c484e903da 0x19943718697104a 0x64c5f1861309d3 0x146e33f8be117ba)) (q (w 0x16261168bc310bd 0x84c29b84f10ef9 0x1b741c588489317 0x121c1e086db091a) (w 0x8b441283df078a 0x20144df84c094d3 0x209422e845307be 0x29a40f687d70d8e)))) (q (q (q (w 0xb2402c6970d5e 0x84c1088057002e 0x1d442988b7f150e 0x5e0db82510a7a) (w 0x114c1c587a70dc9 0xf0436386db0dba 0x1ab400b87d7078a 0x1a5c11686650c5e)) (q (w 0x2014373882507de 0x5e5ee81930dc6 0xb604d80db0251 0xc36245830d05e9) (w 0x18be36382d30db9 0x5e28d80170cfd 0xe2c41287a717c9 0x2ad228dc22d0db6))) (q (q (w 0x6bc402cafd02b6 0x114c37186e507be 0x5c363882508b2 0x1f7c3fb898c94d3) (w 0x2bf609b85e6931b 0x452586cb0d1421 0xb7c2ac4bd18a1a 0xc421482c9056e)) (q (w 0x1fdc10b88ff06e6 0xe2c3be85070a66 0x36433281b70dbe 0x19940db898a85bf) (w 0x97a4c5c67f01b2 0x17cc09d8be18356 0x1b744c58225045e 0x1d216fc67f05be))))) (q (q (q (q (w 0x124c24a82bd00a2 0x133426780f90226 0x14dc2db850309e2 0x3341cc821317a2) (w 0x1ab405a8afd0be6 0x2e5c0ee40758dbe 0x142429984ef0422 0x173c5d187850a0e)) (q (w 0x1d633281b700ea 0x6ac03a83bd0db9 0x1b9c16f86db0cfe 0x124e27186dc80eb) (w 0x96c57e81ed1731 0x19fc33286e7036e 0x12541de8492892b 0x1d4112822f0be6))) (q (q (w 0x1b9c33f82df0db6 0xb7e0d58afc80eb 0x29a403ac0750c25 0x11643714493802e) (w 0x138e5338214892b 0x1ab606c83bd0db5 0x18ba36fc1ab002d 0x211c37246e7826a)) (q (w 0x1b9c13086c708a6 0x5e36f8493002e 0x1b1c22981ad0dc9 0x1b8c1ef88048927) (w 0x124c363882508b2 0x13a40bb88668dbf 0x19fc0c986df17ba 0x24c27044e98c26)))) (q (q (q (w 0x5dc5d786e28dbf 0x1f7c1088427099e 0x94429e853f0a62 0x8b428d88250fae) (w 0xf1436d838b0d2e 0x109c1e086dc884f 0x13a400b867f036a 0x2a02213c017038e)) (q (w 0x13a611780cd0732 0x11643748bdf0dc5 0x14ac363882503ea 0xb7c5d185cf0cca) (w 0x6d430984e90be6 0x1d4213867f002e 0x16b40894075884e 0x2e8c5f082250d5a))) (q (q (w 0x6d433f82df0276 0x1b743098427002e 0x334470407580ea 0x1d42f9822f0c26) (w 0x5e00b81b50cfe 0x5e00b83c10c5d 0x1b8a03ac41115a1 0x56c370442797ba)) (q (w 0x11043718aa308ae 0x295a28dcbe508de 0x1ab606686658456 0x932373c8df11f1) (w 0x2d04141424d8e6e 0x219e1c68a36900b 0x1baa07dc0fb0a0d 0x5e24980170a36))))))) (q (q (q (q (q (q (w 0x261a28dc13907b1 0x123444648e181b2 0x262e24d84dc91f3 0x295e0ba8ad1161d) (w 0x1b1a2f3c1310bcd 0x29a63238a6788c2 0xb141414017802e 0x1b7a540c46f106a)) (q (w 0x117c37046df811a 0x6560ca878895fb 0x7121bcc3df06f1 0x654544407180e2) (w 0xf7c24f8bd2832b 0x2a265d186128f13 0x2632540c3111501 0x13aa5ccc38b01b2))) (q (q (w 0xfc40a54baf82ee 0x2ad21f8c5870846 0x1f0c5cc458787be 0x2043ca4b9981b2) (w 0x79401c8b0097a3 0x295a580c16514ee 0xe45814a57835a 0x1e725e9c1571607)) (q (w 0x5cc5c84be1813a 0x24ee0ba893a97c7 0x1e3a5f2c0810185 0x11143c44be78822) (w 0x104c1b384c08f13 0x5d42354be98406 0xf041de8bd897d7 0x14f428283c117aa)))) (q (q (q (w 0x18bc34b867f10d2 0x2f0c36d4bd58dd6 0x107620e82828db7 0x19fa468c1c111a1) (w 0x184c34b885f0db6 0x1b6e31783bd0782 0x1b1c46384410929 0x8ac2f983af09be)) (q (w 0x2f5431786970cfe 0x242236dc6db044a 0x292436c48c782ae 0x16440e84610be2) (w 0x1c8422c86d69787 0x1dec416871297ab 0x20b60f982508ef7 0x1c7e38f84590da9))) (q (q (w 0x2f6634a84590d3d 0x292412a81f30bd1 0xf3c2c1854517b2 0x1a9c440867697db) (w 0x8840bf8bd517da 0xf3c2c185450492 0xcfc5714bed9786 0xf1441f8bed17df)) (q (w 0x2fc623086d897db 0xcfc16784610dad 0x2fb45c183191786 0xb3e0a0811d023e) (w 0x2f0e396838b0df1 0x12c25f6c9cb0c15 0x2fce2d18251098e 0x25ba5fac3190791))))) (q (q (q (q (w 0x272c58a496f8812 0x2ac25fbc53d0a0a 0x2b8c51d8bf71102 0x2fee170847a97f3) (w 0x9525fec50d1395 0x2fe25fbc1f317ee 0x2e0a5ffc2cf0256 0x65a600c1170102)) (q (w 0x20411081e902ee 0x45408b82250192 0x1514290850d04a6 0x6422f828a832f) (w 0x123c263805b0f2a 0x10242af8555095a 0x161200cc2750a22 0x2f4a02dc54f08ae))) (q (q (w 0x62263c2d30d56 0x220c23886cd0d52 0xf3c1ca839105a6 0x65c2b485830b56) (w 0x2c541b784c700b2 0x665718ab117ea 0xe4600481631605 0x276200cc0191581)) (q (w 0x6b436944c782fa 0x11e2290c2d905a6 0x123c19089bb07f2 0x7a436a81b50102) (w 0x16340b5865703ca 0x1b5c36686a9178a 0x166c2d583cf05a6 0x1640cb85690b06)))) (q (q (q (w 0x148458a81b308c6 0x665588ac10032 0x62290c02f0ab1 0x15660958bff17de) (w 0x2fbc1e742cf859e 0xb3c0ff8bfe93b3 0x2b8e124821e859f 0x272a5e2c2db177d)) (q (w 0x894128853d0a0a 0x2a5c0da8617043e 0x3243a28928952f 0x185c3348561152e) (w 0x60c5c347458d36 0x7943dc87ed02be 0x88c0ff88bf1066 0x11846008058952f))) (q (q (w 0x59455a4bef8d96 0x16437f876b17ff 0xf6c365846108ba 0x141c2ca8c0188f2) (w 0x1c1424781ff17de 0xc6454b81b5037e 0x300e09586170e0e 0xb8423d81970b35)) (q (w 0x6d4382864b091e 0x2940f38b570ed6 0x261e4c3825488f7 0x1bb423d8c0583da) (w 0x39407080e90f72 0x185c3a28c030192 0x1c24383869b0256 0x5fc3fa447b859e)))))) (q (q (q (q (q (w 0x16437f87010876 0x118422e8459099e 0x14fc24787df0e0a 0x1c1c2b088e51092) (w 0x14e2601c69b0472 0x1c1424782e1168a 0x300c57181b5037e 0x474365883f0dda)) (q (w 0x17dc0a08239078a 0x1c24383869b08f6 0x60c41e42cf859e 0xc644228c0088f7) (w 0x1c14247885f168b 0x8e457181b5037e 0x3006384869b0bee 0x132c257859107e1))) (q (q (w 0x123c510839b08f2 0x1f7c3a487050a72 0x15040da81bf108a 0x2394571853d0a7e) (w 0x1acc37e8c0103da 0x1c2434d85f70472 0x14e44c687048737 0x3c43ef883f0dda)) (q (w 0x29408987b90a0e 0x32438481e70102 0x106c33843f19066 0x9c50b84c10e62) (w 0x25e22c8c9cb0a73 0x14142bc85070fbe 0x99413483228dfb 0x164639d859084cb)))) (q (q (q (w 0xb3a4bcc21f044a 0x2a543bd45918b22 0x2a562608a170836 0xe0c2aa86ef09c9) (w 0xfec16d80350516 0xc7c08582cb0036 0x2a5419c80bb0642 0x13bc3e481dd028a)) (q (w 0x25c11089cb0a12 0xce449f4035836a 0x272c54a85050177 0xb3c01a838b09cb) (w 0x89411982370442 0xd62c882cf12f2 0xd449fc0271529 0xb3c2c882250442))) (q (q (w 0x16465e383ce806b 0x18c454a84ed0672 0x2a524bcc0e90dde 0x25e41c583cf0672) (w 0x87439d82370466 0x1f2413285050af2 0x25c06489290a12 0x2f1c5e5855092f3)) (q (w 0x164419d84970676 0x167e37784ed0b3e 0x22c426483eb0f2d 0x23fc1e782b70676) (w 0x94c11b859f0716 0x764239814503de 0x25e40da81c903ba 0x1fdc07480e10956))))) (q (q (q (q (w 0x14f427785070fbe 0x1f2413285050af2 0x25c06489290a12 0x1094486414581fe) (w 0x23fc1b984c905ba 0xb5c16c87f70fbe 0x7be1c581130a0e 0x44c0f782370df9)) (q (w 0x12345f281ef8716 0x197c3338027097e 0x3a407e81450cd6 0xd616780350192) (w 0x16207ec45b0c39 0xce4061414588b6 0x13040328a30846f 0x20544118813097a))) (q (q (w 0xd60958035059e 0x99604b87d31251 0xd6167820b0069 0x1e522cfc2251539) (w 0xd4560465f844a 0x5a422f86f0806b 0x2943b581e900b2 0x7ba3cbc8330f66)) (q (w 0xc6c16b870d1162 0xf3c13382dd05c2 0x15e411988ff06e6 0x141c28286fd0fee) (w 0x80c3cb838b0956 0xc6e50181bf0192 0x98c29d848d03dd 0x2e405284bf01c6)))) (q (q (q (w 0x3a418d81e70102 0x20cc10680c901ca 0x5bc0f440e38406 0x12fc0f7c4bd0172) (w 0x42a29dc2030637 0x1332019c2210066 0x2f440f4470d8716 0x1e5e019822502de)) (q (w 0x1ec26088bf0022 0x14ec5b18a3104f6 0x1f4e1018833037e 0x79c0f280b90fc9) (w 0x80c07187d31163 0x7a2071c035059e 0x3942a680a5160a 0x68c39947d39066))) (q (q (w 0x5bc20a81730836 0x22fc2a680330432 0x2d8c518807b0982 0x20cc09581bf0a76) (w 0x38c3e988b10406 0xb3c01a82030256 0x38e22f871a8067 0x1dac0f4805902d2)) (q (w 0x20cc07287b7014a 0x1e5c3db47d38406 0x28c403d84c1117e 0x20cc0df853b16c6) (w 0x22c409586250406 0xd410180330fa6 0x8e42f84033859e 0x1c6c1ef8722806b)))))))) (q (q (q (q (q (q (q (w 0x19623cbc45d08b2 0x1164230872302fe 0x205403288128cb3 0x89437e89ca80cb) (w 0x5fc12482208dfb 0x1f4e0da89748493 0x22c6019810d0281 0x17ec02c815b0ed1)) (q (w 0x117422c84610bf2 0x25e62f181210be2 0x130424683391469 0x1e9c3694a03897a) (w 0x16422f84550d9e 0x28d611c8a031242 0x118402c89211405 0x8e40a08121146a))) (q (q (w 0x1034367497992f2 0xf142fa4a038da6 0xf1456e4a358bc6 0xcc4bc82ce952b) (w 0x25e6167820b1162 0x180e30183991469 0x2b0401988b112f2 0x22c60f689748067)) (q (w 0x1c02019c0331561 0x844664979889e 0x53c26084050352 0x1c040ee840d02fe) (w 0x13bc02c86ff0e06 0x118422e845308b2 0x272c295850903da 0x25c18c81b50d96)))) (q (q (q (w 0x2c72582c6690c2e 0x1c0c37f8bc7881a 0x2f2e380844f08ae 0xf24074865f043d) (w 0x185c0a08097160a 0x19a434d82cf0632 0x924380465f8066 0x1b2c230805908b2)) (q (w 0xcc32f812b023a 0x260c1708704823b 0x25c428387f7131a 0x1c2441f86ed1052) (w 0x2943dc42498bee 0x20cc54b81e701ca 0x28c445e8b028cbf 0x2eac02c853b02ae))) (q (q (w 0xcc35a865f037e 0xb3e08e82cf0406 0x47c3658b831761 0xcc08e82cf0282) (w 0x476272893e8067 0x103428280bb13d9 0x1b3c36983991396 0x117c22a85f10cc6)) (q (w 0x2ee02c8bf108c2 0x2d3a167c44f0de9 0x28cc2fd44e58dfa 0x17c422e84590bf2) (w 0xe6427285388dfb 0x82609b82090dfa 0x114c38d88011421 0x82436c865908ba))))) (q (q (q (q (w 0x2ee09b80bb0326 0x2c52104c2190345 0x160a05dc1310176 0xcfc1e744e597fa) (w 0x196628689648a73 0x1bf622c844f0da5 0x276453a83991581 0x20042728a3a9003)) (q (w 0x4c458a80bb026e 0x19b420686708177 0x20a616986ce89cb 0x27b245ec39914e9) (w 0xf3c44183390836 0x12340f78968927f 0x22fc1968225099a 0x1f7c0fd88330262))) (q (q (w 0x4dc45e893f0af6 0x5bc4f641ef9582 0xcc0f780ba865b 0x118422f86ce83df) (w 0x55c49fc059117b 0x45c04081e91372 0x25a640085830a1a 0x2ef400888c5167d)) (q (w 0x2043ac8800918b 0x33c46c475983ce 0x4dc0f7896891b3 0x2d9c01980bb03f6) (w 0x1fca0f7c0330262 0x16438181af0412 0x7740a7846108a6 0x1b2c4e5850909de)))) (q (q (q (w 0x6d430b8669012e 0x19a430b81b51162 0x1bfc3fd87048413 0x23c443b82db05c2) (w 0x1bb41248225176e 0x88a124c0970e12 0x1c0c0bf81af133e 0x116422980590e02)) (q (w 0x1fee36586b508c2 0x92243bc3df1651 0x92630b86690ff6 0x4dc09881ef0412) (w 0x1fee01982050066 0x1b2c2308b4b00b1 0x11ec11148b183f6 0x1fa40ab822507e2))) (q (q (w 0x20cc0f380a50f72 0xcb438381fb03ca 0x22c40f381e50172 0x7bc30b87fb03f6) (w 0xce01981370262 0x4720f7c4150809 0x40c0808221070a 0x4765fc80330282)) (q (w 0x2c4a196c2d70a91 0x239c22b861b035a 0x1643ba861d101a 0x404110820d1646) (w 0x47401981410206 0xcfc0f989fc87e3 0x181c1f8847b8c46 0xcc1c2811d0c16)))))) (q (q (q (q (q (w 0x4ac1e283b8823b 0x40c080821e87e3 0x4723fdc1410eeb 0x82c08ec03307e2) (w 0x2b8c1bd83b891cf 0x1f6c4fe48f18eea 0xe1418c89750cba 0x239c0da81ed0066)) (q (w 0x151444048e7823a 0x82c23d49ed8b06 0x239c303860b070a 0xcc1f8811d11e2) (w 0x11ee18a8b62823b 0x14ee019811d0a76 0x47429d81ff0ab1 0x1fec01983f10282))) (q (q (w 0xc6a08ec03307e2 0x25a45b3431b83f6 0x4dc1f8847b0636 0x47405d81fb0066) (w 0x2d9c3f287588637 0xc6c0f381e50172 0x47409b80bb03f6 0x129a05dc03307e2)) (q (w 0x21dc4a68b2f0622 0x20f422a86ff0e06 0x13bc0ee814f02a6 0x6d432589cb0a12) (w 0x5fc5e5411d812e 0x40c0808221023a 0xcc1f880bb0c2e 0xcc1f88140823b)))) (q (q (q (w 0x7ec105811c83f7 0x1640b187ec823b 0x4045d581e90442 0x12fc0a080b90206) (w 0x19a40de847b0406 0xcc1f880bb023a 0xcc1f88744823b 0x276c38041fb8176)) (q (w 0x11e445f84230f72 0x16c428384c90b2a 0x123c30b8b4517de 0xe1408181ff0e0e) (w 0xee41bd839a8637 0x6fc0de87050636 0x6d408e870703f6 0xcc1f880bb0e12))) (q (q (w 0x47601983f10ff6 0x2eea0fdc8b10411 0x22fc3dc87ed0306 0x87c12b82491066) (w 0xee41bd81fb0446 0xfc405d811d026e 0xe2c56e40338066 0xa741b540bb879e)) (q (w 0x47625f84bd0622 0x1cca0fdcbbb00b1 0x1b4a104c41b082a 0x170a124c46108aa) (w 0x171a12bc86f1496 0x16f218dc86f1156 0xdee18c8ba30116 0x2d8a1cdc4590bb1))))) (q (q (q (q (w 0x103459784c10626 0x92436782010627 0x117c1ad43f188be 0x18b436486d50716) (w 0x16423086d90d52 0x11ee23085cc8847 0x129e0ab8931034d 0x61c08584450089)) (q (w 0x137c0e4800b00f2 0x126c2d7410b9316 0x25c41c68756897f 0x156624d88d68a77) (w 0x15fc2588893079d 0x22042a085430e92 0x65a2d8c33f03e6 0x1c820cbc545135e))) (q (q (w 0x1872325c7270882 0x115422d861f0882 0x1d160ff81e68e0b 0x1c0a3abc38d11b1) (w 0x2aac41e84550882 0x197a3acc059037e 0x8343d8875903fe 0xd14196465f898a)) (q (w 0x15fc08a83cf01ae 0x150c049808d0a0a 0x24e44088210a7a 0x8fc074810b043d) (w 0x42e0a08a59074a 0x872196c7cb1395 0x42c1e447599246 0x1b4a085c0330632)))) (q (q (q (w 0x11845dd84550882 0x117c1bc86ce8f63 0xd6a1bcc4611776 0x1b4c4c0838d0672) (w 0x18b436485f10daa 0x2eec22a845f0d52 0xcc02c837908c2 0x2eac08583c50256)) (q (w 0xe3453a410b80b2 0x1b244f6837993b2 0x1fb616986630dae 0xf240958bab1562) (w 0x1fee08580590632 0xe0c020842f030d 0x137410f84df07c2 0x29641d2823f01d2))) (q (q (w 0x20f64e5861e87c3 0xf14437c3e10281 0x42e019810b0ff6 0xe0c020842f0569) (w 0x13744c584df1132 0x29641d2823f01d2 0x1fee1588434856b 0xc641e482b50281)) (q (w 0x42c10188330066 0x5ac0b78acc90ef 0x47c0f480591756 0x21de085820310ee) (w 0x118422f89b90d9d 0x47c0ff80591127 0x42e08583190792 0xf14019887710dd))))))) (q (q (q (q (q (q (w 0x117c501410b8216 0xf1c31742d985b2 0x2bca43bc14110df 0x8e439448998786) (w 0x33c37a48ab8bfa 0xb4c16c48b18bfa 0xf24105879100b2 0x2eac08588990256)) (q (w 0xb66085887700b2 0x24a14bc297066d 0x1b341c5809383e6 0x1a5436b86a90c5a) (w 0x2e1436c86110cc6 0x18bc5d582d3078e 0x1e4602c810b05b2 0x92243bc10b15e5))) (q (q (w 0xd6402c8bbb1302 0x137a43bc79110ee 0x1b3404983850f62 0x1a5436b86a90c5a) (w 0x24e5c286110cc6 0x8fc1f083c905a6 0x2bca46cc14100b2 0x42c43b88d9078e)) (q (w 0x1e4602c8bab0f22 0x1b9e1c686e712c9 0xe5e1cb83930aa1 0x2aba085c10b0c5d) (w 0x6e22a8c1bf07be 0x11e423b823300be 0x154436a848f1702 0x117c22d86cf0296)))) (q (q (q (w 0x1b5c0ea820d1776 0x144c28a85230db2 0x166c05d834505ae 0x1b641c581970b06) (w 0x1aa43668b850c22 0xb4c1e383c30dae 0x2ee02c8bab00b2 0x1b3c26f89d31555)) (q (w 0x1aac5dd845f0f62 0xb4c02c83c30297 0x1e4405d865f047e 0x42c1e3814105b2) (w 0x19642db40bb9566 0x154428586d48217 0x1b645dd845f0d9e 0x6e636b8b850be2))) (q (q (w 0x130216cc22d1539 0x1a0a23cc20b0412 0x1456384866905b2 0x1c1430f894f0c35) (w 0x1b622a8c45508be 0xb4c331867d05b2 0x19f216cc6db0a2a 0x180c4bb451588c2)) (q (w 0x184436c86cf0256 0x2eac230845f0492 0x137a301c2d90a2a 0x11843d886630b3e) (w 0xf240a0859f874a 0x9244a786ce8283 0x18be230845f0f62 0x180e05d80590c06))))) (q (q (q (q (w 0x1b6c086814105b1 0x188c5fb86168283 0xf143f68baa8cb3 0x199a32cc6590256) (w 0x4ac1e285e9139a 0x19a432d86070fb6 0x1b6c02c81410cb2 0x50655986030176)) (q (w 0x26e2301c40d0de1 0x1b3c20684c10172 0x80c230845f0492 0x186a05cc14100b2) (w 0x57c484465996ea 0x45406985908cbf 0x150c04a85050afe 0x34e43487950a7a))) (q (q (w 0xf7c32f4591845a 0x1b643d88b2703fe 0x2eec0a08aa50b22 0x1b3c366862d0d52) (w 0x118436b833f08be 0x2ec36d80b900b2 0x1b4c59d86d08283 0xfb41f484ac8f23)) (q (w 0x1640a08baa87d3 0x17c44e686c88283 0x19f419f812b078a 0x50416986d70c22) (w 0x2eac05d86db0172 0x242205ccab300b2 0x251c593814196aa 0xd6423c43ed8882)))) (q (q (q (w 0x2e14470888088f3 0xb4c3f6c6630dae 0x274c0f6865e90ef 0x1ec429e84df04aa) (w 0x1cec36c8505044a 0x2e1436785890efa 0x11845dd845f0d56 0x11e443b88818786)) (q (w 0x2e405d8059154a 0x1cea05dc0591756 0xf1c58a473b8456 0xf1c05d8b3890ef) (w 0x216205ccab30172 0x14f40ee8253036a 0x2ee284850509de 0x1e9a42cc40d0981))) (q (q (w 0x10b420147a78716 0x220c4a7840d1776 0x54c11086d70d9e 0x2ec11281f3029e) (w 0x25c4e587951042 0x57c0f240bb8cc6 0x16422f83f10d9e 0x80c41982b50406)) (q (w 0xcfc0ff8018856b 0x2ec15a86d707c2 0x4341e486c701d2 0x14144b2401980b2) (w 0x152c19d83ce8177 0x13b40a682d7072e 0x1e542bc8231046a 0x198c4e580970a0a)))))) (q (q (q (q (q (w 0x1aa431686cd0be2 0x28c20a6c0190d8e 0x2cbc26089150f1e 0x9243678be9081a) (w 0x1641018bbb08be 0x94c3d888c88463 0xe5c06585050a7a 0x8c44ec8801070a)) (q (w 0x1b342f881970b06 0x53436386a90c5a 0x100200cc0590032 0x28c2065c27304da) (w 0x2cbc2608367122a 0xf9c186414d881a 0x620cbc1bf16ae 0xf7c41b401985a6))) (q (q (w 0x106c26042318e66 0x167c00c82d8846b 0x1b6c02c810d0792 0x103445e42b58032) (w 0x164419c82490982 0x1b3431686a900b2 0x6436d86d90cfa 0x2eea16cc2b50406)) (q (w 0xf241d2824907da 0x6402c810d05b2 0x16423082b50406 0xdfc33285f0856b) (w 0x16408684610cfa 0x1e5215ac019056a 0xcfc06942d9845a 0x22cc12440d3845a)))) (q (q (q (w 0x1b6402c83978f62 0x18b436686d701a6 0x164230867d0d52 0x6600c82b50db6) (w 0xdc41b982b70a41 0x1b541ef848505b6 0xd1421f848d091e 0x1b34354838b079e)) (q (w 0x14fc3ef853d0f52 0x17c2069c5430afe 0x24c15ac23f12ca 0x14f428280d30db2) (w 0x2eec22d8455021a 0x1b5c22f86cf170a 0x198c0f9825508c2 0x209a049c4610dae))) (q (q (w 0x9540f68833179a 0x6e436c89db01a6 0x116c22a83c30296 0x117c3678b851776) (w 0x52e02c84610dae 0x34c28282b50db1 0x52c11282530a7a 0x2e145dd845b08aa)) (q (w 0x118436b845f0d9e 0x16423c809300b2 0x104423840938032 0x52e0ff89b881a7) (w 0x16423084790dad 0x1fb433e41b98032 0xad602c84610956 0x16215bc51500b1))))) (q (q (q (q (w 0x6e415a82b71102 0x16200cc0190126 0x1de43ca409388c2 0x16400c8baa8373) (w 0xad61ed8abc8033 0xade0ba816d0805 0x1b221a2c9d309bd 0xb4c1f0c611078a)) (q (w 0x209a1f8c01907db 0x37c4ed81290142 0x29242f8443f95d6 0x1b6436b843f067e) (w 0x10fe2308bbb0d8e 0x53223cc36f0791 0x2eec12486cf0416 0x198a276c45f08c2))) (q (q (w 0x2a2c493452188c2 0xb8445b459187be 0xcfc0f985910daa 0x1aac33186cf0dae) (w 0x118422f8bbb0d8e 0x49410f8221036a 0x245c23c84ed087e 0x145456083f10172)) (q (w 0x11841f040b9922e 0x181c1e2866687e3 0x11e63178916887f 0x1ec435583450d9d) (w 0x1b5a1a2c46108be 0x11e423086c70b62 0x2e605c8a3b122e 0xfc2276cbf50c25)))) (q (q (q (w 0x1b3a1f8c4ed06de 0x118422f82490626 0x80c1f880a303ce 0x6f445f80108627) (w 0x276c27680e9043e 0xcfc52485e301fa 0x184c30786250c46 0x7fc44943138626)) (q (w 0xc4e18983f18146 0x294276c09d0a99 0x1db40df81830e8a 0x16443828aaa8b23) (w 0xfc418980fd0aa2 0x2e428a8019122e 0xf1c59140b9922e 0x2e600c89170172))) (q (q (w 0x3f600c8b23122d 0x153a11ac20b0469 0x1b4a189c00d001e 0x245a1f8c6d1087a) (w 0x1e9c367443d8492 0x894230845f0d92 0x10f448b8bf1078a 0x198c0f986d6887b)) (q (w 0xe2c19f87ea8a2b 0x118436386c90dae 0x10f45f88225078a 0x10f607e80b9122e) (w 0x154611f84610be1 0xe343f583390469 0x15461f682250aa2 0x150c2bf837907d9)))))))))) (q (q (w 0x299c11f822504a6 0x6448b82490aa2 0x2e621e80b9154a 0x2e605c801910ed) (w 0x3061af807b0181 0x1b64367838b12ed 0x118422f82490d92 0x2e448b835f878a)) (w 0x37981fa 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(11,117660227911766),(12,8265006131818114064415),(19,14564114486),(22,5903674262249740066958),(25,9298167922281287983191),(26,702630266581557309),(28,96768768655499),(29,129207784038539),(31,1094498417932353582),(38,11678236815),(39,1062978719844090060),(44,1425454),(45,1053968766440915078),(48,7969948304129337295001),(50,16308748318),(56,116010960470195),(58,1139543212648358064),(73,1425487),(92,67706930231853992563449914),(93,227055258296349),(94,6789122481387425939603),(96,75263491412736369298186390),(101,15571148995),(105,16175128752),(113,138553901154351),(122,981886983818403975),(125,1292583674616979482),(126,67706930231856745100877889),(133,209463072251933),(135,235847324745750),(140,190767348006934),(142,75264635291046463315312792),(151,9187577560622870315190),(153,23287308344),(160,1089995916877168823),(161,72846045570359781772984472),(162,1425515),(165,127005875183766),(166,623997044324491785663675826329),(170,1751956333227466758),(176,9298226493270062104711),(189,10994736874783114616842),(202,19647258443769737267003439),(203,601704753445912548736354107530),(208,101716571013262),(220,6789226075717821235231),(221,11289920815357093109778),(225,72846525446946367144100034),(232,14020966716625669070901),(247,136904701427878),(253,1917102),(260,16712016046),(280,133606770761902),(282,136905372663961),(283,828746454143238233),(292,1966127),(294,2398346976348290105366),(299,1116992773347090489),(305,80273610948675),(306,3209985700644520189978),(309,15705358563),(314,1805998431794724930),(325,1468229558850871302),(328,1121502422369714342),(330,117661167575174),(331,69521204589670402100478086),(341,12175328513094859710474),(345,119860459298954),(346,127004733890631),(347,15503999161),(352,129207784546474),(353,136904835448911),(359,131956025942106),(364,562985691508891670),(367,106114617417881),(370,34458075595187426402336786),(371,12470512453668838203410),(373,9150422813659485626426),(374,131956429209654),(376,9150404799260976144438),(377,1089990970954121427),(378,981902380739747986),(379,1089988771796639890),(388,119861331779735),(390,8966135553199758000274),(391,131951999180830),(393,126456924520550),(397,1116998270905163831),(398,74959009283906837427200087),(404,121510599155912),(406,188572083085343),(414,1135039612953878729),(418,9335147005213731684399),(420,31133086873890274500886550),(421,1121515618656944322),(422,977399330331181209),(423,1058470171877130378),(429,19109721485375914416294164928947306530),(431,76171513830396016791609391),(444,623997043697108801033398394945),(445,6715326495140123959319),(447,837756402579128347),(456,828762948562706567),(459,2072623),(461,128653061644312),(463,226507516026905),(464,76473745663678469178458306),(465,1966304),(476,1135030266232520860),(477,1094477526070509718),(494,1058442130840871051),(496,6040436766),(497,16242229475),(498,16242262243),(499,124804368777350),(500,206716307021912),(502,6510297118),(504,1080992561818869838),(517,197919610052710),(526,1085495617529675970),(529,76171255841733696218136663),(531,15705227350),(539,16107651130),(543,100061598367774),(547,9335174030110165246157),(572,139104932446305),(573,10200932376),(576,80273610948643),(584,13872496542212319518776),(585,117659623874646),(586,128657222451279),(587,13724918087124272185396),(588,62476231120297846563905720427876024386),(593,1117027414004564156),(595,100617059221646),(607,76473745663672971553325268),(611,846779546028187787),(624,14351864145614343323654),(625,2213875024314985824278),(626,9187527987483609186358),(627,282280554242613596177798807570),(628,4612122900030191558685),(629,562985691508981786),(630,55314186107630342338822174),(631,3449143),(632,3514655),(633,3547451),(634,1860111448459337810),(638,3449113),(639,3547417),(640,1139544862318485692),(641,3514653),(642,3383583),(645,4612231017210325770269),(646,3547423),(647,262473513392659557448776171530),(648,1769969634775760962),(649,1747451636638908482),(650,1116992768381034553),(651,1139547611231617208),(652,1058470169058599051),(653,1013430876934217881),(654,1139547611097555175),(655,2711851),(656,12214255663),(657,3186995),(658,14757656497436332810258),(659,2892087),(661,252231819058208790),(663,3547447),(664,3383611),(665,3416379),(668,1585333595798208599),(669,29319808829440772280672285),(674,3547457),(675,3187015),(676,247613398103490317664657686534),(677,1824012830304206914),(678,711649014735487006),(679,1035908187906162790),(681,1080944184179867760),(683,626472924366164548418442690754),(684,139104933011672),(685,1008925627905581208),(686,4243165518152600313935),(688,9150593972441799458873),(690,188568324751382),(691,3514711),(693,2810167),(694,414381198463459354),(695,1139532215182966941),(696,3514715),(699,702641815480746012),(703,3514721),(704,76171514204269011489194167),(706,1053922586415644778),(707,8966176092743229816966),(708,562999985562935327),(711,8670960626972128403595),(713,9298280542513307254996),(714,3416435),(715,3449203),(720,23287308348),(722,207262304403512),(723,69823509818040105039192202),(726,1292566082363998234),(727,9003105606939157643476),(729,209463475404888),(730,10551947485560669724697),(732,1544765462205054998),(755,106114684543129),(769,9187564044325288198234),(774,4464634531228745654297),(780,1117015867252736089),(787,9335142504913780293833),(789,1441187618846343197),(791,16980582447),(798,227052842377241),(805,9335169524304802873450),(806,139101711220815),(807,76473450479681262095704120),(808,1121502422705299632),(809,12618009843415447429145),(811,1094477526137757862),(812,711631420401696798),(815,1089998115900424375),(829,837749804301860922),(854,35738087579677),(859,132505983885488),(877,117660630597718),(879,117570471175457090184601610),(883,3948040130970779901981),(894,1966187),(902,14020088509750865256508),(911,16242262130),(919,136355549806712),(920,1884273),(921,16108011694),(922,2629919),(923,176473696845846),(924,3247018808625449877526),(925,157784281145373),(926,9150666047626010173529),(927,1288079525166702614),(928,86447346669393529881427990),(929,29058670648),(931,102816283074587),(932,3449209),(933,544992735422586936),(934,544999333566095416),(935,1094503917638443206),(936,3383607),(937,34760196396652087829258262),(938,4464634536726975152184),(939,3579078226246335963158),(940,1053945679448522926),(941,4464580488031405129753),(942,37782916774043986845720632),(943,76171292834334579537576138),(944,4464580488581832212536),(945,15839617219),(946,100615380738099),(947,309521584070549424160954171448),(948,1058448728514674830),(949,828762948495417479),(950,1094478076094898346),(951,8855419025868775497821),(952,10551947485560669921311),(953,8855139778499468304443),(954,995398333932773533),(955,131956429242426),(957,16108044518),(958,157236270161951),(959,8965991420966902775942),(960,11437526296992653131814),(961,1441220604597854264),(962,157233854013465),(963,2629947),(964,626471715551038917278556504230),(965,4611978784842518511658),(966,968374537145409671),(967,139104396075240),(968,1139507470265040974),(969,1139543212648317130),(970,35738154688534),(971,1135040711994867791),(972,1589839395724034140),(973,1139513522008596634),(974,963850593868234838),(975,13688047119174080364604),(976,2892097),(977,132504104665248),(978,3121473),(980,3383643),(981,190771777732696),(982,2842939),(983,26296350451642499535708185),(984,16980484143),(985,981864992377716826),(986,3121499),(987,1134987379708313724),(988,1008886590141939808),(989,1139534415615557826),(990,36574286156372784414244886),(991,4464634531777360658488),(992,2629943),(993,1414228693312036890),(994,102815746965565),(995,1292563883072208918),(996,3449175),(997,2810143),(998,3579060201952221806617),(999,3383639),(1000,3088727),(1001,806192165813674015),(1002,819735405792378934),(1003,9150548936445525671993),(1004,1040432131183337622),(1005,9150593984536427307062),(1006,2892119),(1007,3416445),(1008,16107421726),(1009,16107700288),(1010,136903694680231),(1011,1139516821147631770),(1012,103366643826827),(1013,436899747295928380),(1015,1058448728581857446),(1016,1062978718233223343),(1017,1085473625686343855),(1018,1094504467595583658),(1019,3416411),(1020,309521584070549423607439925273),(1021,1062978719373934731),(1022,170976138706966),(1023,238046348001302),(1024,12987642871347533324375),(1025,1139547611231748312),(1026,1085484072120631472),(1027,132506654916783),(1028,396364600662286361),(1029,16108011715),(1030,131957100101662),(1031,1044962120432017583),(1032,1040432130981970062),(1033,15436333086),(1034,15704768542),(1035,1134992872366907451),(1036,8929061886975671803965),(1037,9298212941231439749181),(1038,12886327360),(1039,15503745190),(1040,35737886253078),(1041,136904835317790),(1042,15436791894),(1043,80273610948686),(1044,15435874401),(1045,16174678183),(1046,1441218405574606903),(1047,106114617491598),(1048,106115154436238),(1050,132505715417264),(1051,16108044462),(1052,963853889651286094),(1053,128657893621807),(1054,10552618560941367943223),(1055,1135030266030686301),(1056,20871389240),(1057,3039547),(1058,3383667),(1059,16174751920),(1060,4612208486566060326968),(1061,5050894460773731803735194545209366),(1062,103366643761203),(1063,132506721984687),(1064,14362222678),(1065,8633918497494601515146),(1066,136355885326525),(1067,13872496542762679066649),(1068,1121528813870317752),(1069,3088755),(1070,16174129257),(1071,27649384508),(1072,226507784462365),(1073,1711502556964683836),(1074,13651153631026661179442),(1075,12765583798204147130397),(1076,175930249584699),(1077,1139544860908806301),(1078,8633913992245169733770),(1079,15033688150),(1080,1013431425616593053),(1081,1396214294534086678),(1082,6863008486290155315225),(1083,14429200414),(1084,3121467),(1085,129207784136843),(1086,74961665682618988334882871),(1087,131956428505167),(1089,1966177),(1090,1589837195895308344),(1091,1139543212648317098),(1092,1058448728581857422),(1093,139102985822269),(1094,1139544862318485724),(1095,2066283061724846440470),(1096,4464359791307088150553),(1098,11745443982),(1099,11585073225236054728730),(1100,14697635926),(1101,132504104698039),(1102,80273610948705),(1103,1441257444075831320),(1104,1135040155125456974),(1105,1896143544348508216),(1106,1139544860908855483),(1107,106115154436256),(1108,14020088508102268911676),(1109,9298239962829606625341),(1110,131954280882240),(1111,7084252354570109820987),(1112,8855419025868774957083),(1113,1974508),(1114,1121520016837673154),(1116,13872496542762007986201),(1117,113643639274792352479641625),(1118,1884207),(1119,12282175623),(1120,1080947479962837016),(1121,12953551008),(1122,5111781311828849948086294111469702),(1123,1089973376754573487),(1124,139104060407869),(1125,15436529718),(1126,119311374540934),(1127,133603213631638),(1128,1094498968963309715),(1129,8929061901822569136274),(1130,133605831188693),(1131,16712106200),(1133,1288077324264357913),(1134,1094498968359362743),(1135,2842911),(1137,247615514018881117781284241414),(1138,1441220604597829661),(1140,1693488165703065688),(1141,819742551074037814),(1142,132506990731457),(1143,136905372786864),(1145,32342160285471893740576790),(1146,1013429226861772953),(1147,157788039290905),(1148,1139543212648267893),(1149,1135039612953886941),(1150,1288061931101593622),(1151,12765709902292852490266),(1152,3579082731499056414746),(1153,1099011914909311159),(1154,4612122918174683832379),(1155,131956429144110),(1156,1089973376754573478),(1157,15503999174),(1158,277331515939669829996165742636),(1159,23018594326),(1160,396364601467592726),(1161,3247018808627060531226),(1162,8966176093294126874824),(1163,11677737006),(1164,252231819058208793),(1165,228704928890968),(1166,4612208495364301086808),(1167,869297544769020057),(1168,15637799054),(1170,136905574195384),(1172,1288077325875011610),(1173,4612122915974116999197),(1174,1121530462130856089),(1175,307044495029306091031446962228),(1176,100617193570454),(1177,262474119589653374185372729350),(1178,106115154460838),(1179,8523413676186859257991),(1180,136904701657304),(1181,127008761127095),(1182,136904701657271),(1183,1884334),(1184,3579082731499056414794),(1185,8560329705974331408578),(1186,12617969311018800898073),(1188,8560298174177856389209),(1189,157234122448925),(1190,76171514204273961841959128),(1191,136905372827879),(1192,12765561280205473407007),(1193,9298276039463033012434),(1194,11437373169657520209951),(1195,128658095595687),(1196,1139544312227045589),(1197,129758144512075),(1198,106114683740217),(1199,869297544366366874),(1200,27917541402),(1201,103366643630131),(1202,157236269932573),(1203,175926222970905),(1205,58639839069350577686372486),(1206,157236001497113),(1207,1292661194280861752),(1208,10551947485560401289245),(1209,16980517069),(1210,391843957598208031),(1211,75264524642054433703206971),(1212,128657893761120),(1213,626472622208501127404930531522),(1214,1022417731398590602),(1215,601707171482019217629267410998),(1216,1139547611097555160),(1217,12765709898993713274909),(1218,869297544701911193),(1219,35737886253082),(1220,8892393559566422908984),(1221,1139547611231649980),(1222,1032515441575152628765896966170),(1223,134156726722611),(1224,127558852591655),(1225,1094501715594895510),(1226,67706967170390784734363800),(1227,1094475876803010707),(1228,9298280541963685781725),(1229,1139540462862344379),(1230,391848905467682847),(1231,66195846802871445708161179),(1232,544983389170819097),(1233,1544798451580813394),(1234,16175161549),(1235,103674724075314193145274424),(1236,8265136760399987286172),(1237,133605831155925),(1238,8966203116541158547657),(1240,1558361475721682970),(1241,76171477315286115515269330),(1242,1094504467595583690),(1243,1139544311555875029),(1244,127005942538390),(1245,113652309244507547402813528),(1246,1085496717980950733),(1247,8560329705974532849858),(1248,4612208489316651565116),(1249,176478126571608),(1250,4464548965583463874585),(1251,127008761258150),(1252,1139516821147566234),(1253,157236001693727),(1255,1585335794821431325),(1256,9335147006313780453586),(1257,73450951463264434129682626),(1258,8929066404872709161106),(1259,1139543212648243401),(1261,1058449279075721355),(1262,1121515617918664857),(1263,16175136935),(1264,1121502421899804825),(1265,116009685147786),(1266,119311374540951),(1267,132506923630797),(1268,14698332214),(1269,8929066404873044705419),(1271,1089974476467519658),(1272,128104917229738),(1273,16712106225),(1274,136904768684215),(1275,136904701575351),(1276,23689961528),(1277,1288059732078313497),(1279,1094478076094898330),(1280,136905372795096),(1282,1121502422705299616),(1283,73146875099735434166681735),(1284,8966176086144348250251),(1285,9335137998014409965762),(1286,138554640253131),(1287,1094477525197996179),(1288,127005405601962),(1289,127558852591793),(1290,136904768684185),(1291,136904701575321),(1292,175926223003677),(1293,9335169527061636006076),(1294,12618090910408166268950),(1295,12618090910408166268998),(1296,37783396492985339442855992),(1297,73449401725068866288173190),(1298,4243161012903637934105),(1299,544971291120312342),(1300,544983388029968409),(1301,1562782060006162458),(1302,27808651491856697866313753),(1303,136904701575361),(1305,1058472918978617519),(1306,85767947010076),(1307,12765561280206010277917),(1308,34760196392146838867107869),(1309,12214607926),(1310,15033876534),(1311,15704965174),(1312,4612122917624928018491),(1313,131953609793590),(1314,1058449279075868826),(1315,103366643761299),(1318,1058448728716075162),(1319,1094503917571096746),(1320,14020088505352482938909),(1321,4612172457769041363003),(1322,1058448728715903115),(1323,1139543209359646895),(1325,132506990420143),(1326,3579078226249758515226),(1327,1094503917571219669),(1328,1585335794821455960),(1329,75264524660127665011499202),(1330,127558852821167),(1331,14362001455),(1332,14362722390),(1333,571996609764109550677930729494),(1334,873796744135131270),(1335,8966135548799832473746),(1336,16107962464),(1337,1094498968963571890),(1338,10469777436),(1339,1040432681274695830),(1340,138554573168861),(1341,8670987639222433071242),(1342,6272586602631016144947),(1343,1040450824424702118),(1344,1085489020795371696),(1345,76473561110659443088392348),(1346,111829918476942290041921591),(1347,11437499272096421175334),(1348,7896026205551489368087),(1349,127008760782983),(1350,7158165463547197513866),(1351,1121528813870399654),(1352,136905372827849),(1353,16107962480),(1354,10671104090),(1356,1080969470195392576),(1357,292764765795901465),(1359,12617969311018801094687),(1360,1135039063265132714),(1361,1053944579198673062),(1362,12483043386),(1363,846779545692659851),(1364,7158183480145401471146),(1365,1139547061408858300),(1366,824256600088977543),(1367,1135043461848514738),(1368,12885696576),(1369,15033958464),(1370,1040455773099180166),(1371,1094503917571063974),(1372,1094503917638443174),(1373,12416573610),(1375,15033909306),(1376,16912449633),(1377,136355548954703),(1378,123157785206842),(1379,1080944184179867727),(1380,1080983763846643791),(1381,9150566928848098377817),(1383,8264979100320718872634),(1384,1139543212648366256),(1385,123159932780623),(1386,16913268860),(1387,107215337037983),(1388,6494042131852153766027),(1389,16107962447),(1390,14630527066),(1391,83570467807256),(1392,129205167136943),(1394,10201473048),(1395,1139544862251368636),(1396,15033630744),(1398,123155503505432),(1399,8670987648018593210506),(1400,1058470170803527855),(1402,15034171482),(1403,16107913306),(1404,1966239),(1405,136902151110816),(1406,126458199195695),(1407,96768768532615),(1408,8523269561548874842287),(1409,7158165463547868733606),(1411,136905573728423),(1412,1135044011536875687),(1413,132506990739641),(1414,8634116660276386717862),(1415,128655344214191),(1416,1139516821147680944),(1418,10603995166),(1419,128653464494110),(1420,1139547607875936432),(1421,16712081584),(1422,16175136943),(1423,76473745654665222677012674),(1424,12765628834750780792858),(1426,1094503917571219657),(1427,1062978719843827886),(1429,1040455770481934478),(1430,8043744303020015943879),(1431,1121530463808970936),(1432,878289348310679638),(1433,846824135148410040490903928854),(1434,9298249001915302977622),(1435,846779546229465235),(1436,15033679902),(1437,139104396075184),(1438,9298276039463032807607),(1440,16174882992),(1441,16242311282),(1443,9298249016208954138736),(1444,100617126535338),(1446,106115490054319),(1447,136902151209135),(1448,103367400738063698075312153),(1449,8670843516337842946223),(1451,1094477526137757831),(1452,123155906158622),(1453,12987516721075648659486),(1454,103367622207080622914215958),(1455,8634121186418619629703),(1456,101167351849095),(1458,824254950485901447),(1459,106115422732318),(1460,842270998262898835),(1461,8670987630975357599883),(1462,1040432681274720431),(1463,1040455773099319430),(1464,16175136961),(1465,711625371812421662),(1467,1135044011537268920),(1468,1135044011537260737),(1469,1013416031379914905),(1470,123708011577497),(1471,11437499272096421175318),(1473,100617059246230),(1474,14429143118),(1475,15705358383),(1476,981870484633411611),(1477,1288149350664855583),(1478,460559638038467831074751201311),(1479,16712081601),(1480,1139547611231748280),(1481,1008926170479853643),(1482,1139544861982597307),(1483,96768767647783),(1484,8458542304514273450104985848602655),(1485,963853886832238615),(1486,711654509138894875),(1487,6862891406993494630427),(1488,7896044219949998620695),(1489,963870386016215063),(1490,4464630029828476887065),(1491,11437373169657520111647),(1492,1441187618913443865),(1493,15033172015),(1494,15033811040),(1495,770184260119650330),(1497,126458870366255),(1498,1008926719497134103),(1500,15704113199),(1501,1916975),(1502,138555110088899),(1503,1099011913835569335),(1504,27808651491857247890653210),(1505,9298276025712023183453),(1506,1099011912292032595),(1507,136905372786863),(1508,1058470171944239243),(1511,837770698042949747),(1512,83017490464799),(1513,873799495061995695),(1514,16644915320),(1515,1040455773099180175),(1516,15705047104),(1517,4612095881731566288927),(1518,14362173526),(1519,1121529913650503855),(1520,64684283546847403920375894),(1521,1139547611231355057),(1523,139104396075239),(1525,132506990354608),(1526,10552402388157576249399),(1528,16912449583),(1529,1020159311048953521966351392824),(1533,13651113095329869389874),(1534,238050106335263),(1535,8523413693229625106566),(1538,101709187899418)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084432,get4 s2084432 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084432 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe2c3b0885d0eb9 0x1b5c28a833f045a 0x118412486c90db2 0x6dc170847c887b) (w 0xf141bc843c8aa3 0x2e410686db01fa 0x10f623c8379922e 0x1b54258885b1509)) (q (w 0x136c1a2833f091a 0x1b2433186d70a2a 0x10f423087b11776 0x245c07e83c506f2) (w 0xde605c820d0db6 0x2eec124814d0d9d 0x245c101846108be 0xcfc520414d86f2))) (q (q (w 0x11841f086d70db2 0x6448b814d06f3 0x53605c820d0db6 0x136c1a2894f0945) (w 0x1ec45dd82490d9e 0x3f41e2846108be 0xde20a6c917029a 0x245c10686db06be)) (q (w 0x3f605c801901fa 0x198c0f981b70329 0x5ac36a81711212 0x83459383df00ea) (w 0x9245dd87b1044a 0x1b5c230845f0d9e 0x121a03ac4610c5e 0x3f2038c48500e2)))) (q (q (q (w 0x2e448b814d00ea 0x2acc5d6801910ee 0x1d63be860a8033 0x1b2c05ccb8f10fd) (w 0x5363be861c81fb 0x100a0cac77d0c21 0x5ac0f4435f82d6 0x10f63d1801886f3)) (q (w 0x10f621e8a711106 0x243223cc44111d9 0xf3c18082bd031e 0xe6426684cf042a) (w 0x15e423c86d9045e 0x141c28285330fbe 0x17c41bf86cf022a 0x19f435486cd0c22))) (q (q (w 0x118422a845f0492 0x4c409b81fb0842 0x2eac00c8059087a 0x63e00c820500b2) (w 0x97a15ec2d50e51 0x10f611d8301826e 0x17c45c2810b099d 0x11bc21d84610db2)) (q (w 0x89444c83c9107e 0x179c21e825b16ce 0x2eac59d82610066 0x1640fd81b1040a) (w 0x661d1818f0032 0x8bc08b80cd0b59 0x9bc15880108067 0x63e22a87028217))))) (q (q (q (q (w 0x2422158c11d09b9 0x10f60af84151722 0x1b5a243c1b11329 0xb4c26dc5cd068e) (w 0x118447686ce8b23 0x167e12487b108be 0x2ac22d6c591079d 0x47c1bc459f8b3e)) (q (w 0xde60fc825d04b6 0x1b622d8c2850809 0x15e41e786138716 0xb4c33e81950a0a) (w 0x17841a3872c832b 0x642c881948c5f 0x1b1a0cac3cb0326 0x19961698591970a))) (q (q (w 0x11841f0896d0b99 0x18641e18aca8e0b 0xdfc46d47458796 0x25b42dd475d8b9a) (w 0x17c41cc86d88ec3 0x1c1423085908733 0x922382c5830a1a 0x1de60fc825b0362)) (q (w 0x9223d3c8a308e1 0x218c24247ed971e 0xb6c1c18a0d0856 0x14243ef87c9063e) (w 0x2b0404081170a0e 0x3fc0f489090cca 0x11c4130843b02de 0x7e411281b108de)))) (q (q (q (w 0xf3c1c287790476 0x64c00c87ed0e8a 0x6438288830796 0x2b7458a83cb0326) (w 0x1de411d87ed032a 0x5cc32b858081ff 0x121a0cac1f902d6 0x64c00c80ff03f2)) (q (w 0x1b2207fc2490796 0x1cf41e7448788c2 0x7e43d146658796 0x220c07f812d0e0b) (w 0x1d161a085d68e7b 0x108e0c9842314cd 0x7a40f381bf1611 0x7e40ca8afb023e))) (q (q (w 0x65c07688c48ef3 0x1864211899716ae 0x7e41bc82470ef2 0xf2c0c980190e7a) (w 0x2ac407f83c7078a 0x32446d40ff8b3e 0x108e286896c86f3 0x145c4d5841f06d5)) (q (w 0x92c07f459f9722 0x1de62208b268e7b 0xf9a3d1c01d0775 0x1cca3f6c0ab015e) (w 0x126c58348338326 0x2176567868090b7 0x2332431c1b101a5 0x175a197c025065e)))))) (q (q (q (q (q (w 0x1cfc2fa487788be 0x5cc201488191fa 0xd04372489382be 0xd0433f48998bb6) (w 0x5a454648a38b8a 0xef45da48b78022 0xdee0ea837a918b 0xb246cc00d1661)) (q (w 0x1a459b402d8256 0x10f6100843c91c3 0x16021a2c3451775 0xfa424c458183fa) (w 0x239e1ef84848933 0x4246cc00f11b1 0x2972478c0ad0152 0x116c379490d81a2))) (q (q (w 0x248e22886fe922f 0x257a493c73d1075 0x2dcc30d494781d2 0x25a657285da92bf) (w 0x63a4b6c2710909 0x16d437d49958e7a 0x16d631285e10d22 0x15922c0c1730b01)) (q (w 0x55c3f74565819e 0x248e4918702935f 0x19fe33f833f0d05 0x1cc438a845d0da5) (w 0xe0018524939b 0x14960b2881f1601 0x1b2a4ecc7df14a1 0x1b624f6c6ff08ba)))) (q (q (q (w 0x1bca4fec71b08ba 0x2a8a501c6f108ae 0xe2c3784a0d82ca 0x84c4c78a369463) (w 0x1624c7c5310f52 0x7e432f4a3788aa 0x292e06682129493 0x162528cac7104d)) (q (w 0x11643674a59970e 0x8940bb821094bb 0x1d763ae8610951b 0x9822b2c56516b9) (w 0x19c4b54a978356 0xe2033c0b1001e 0x1144350496b82ae 0x11442a74a9d8d3a))) (q (q (w 0x16cc3864ab18aa6 0xe343a945b38716 0x55c0d08656957b 0x6fc0be8223006e) (w 0x2b1e0538be09583 0x2f22276c0a309d9 0xba42444acb8302 0x5fc0de822285d3)) (q (w 0x1d2e232874a959b 0x1922567c2870da9 0x11743644ae388be 0x42575c6f115cb) (w 0x2b340bf843904de 0x2b3657186f08873 0x28741908acf0e2d 0x115c22e86d0959f))))) (q (q (q (q (w 0x2b8c52e871295c7 0x25ae0d6896a8e27 0x1df252ec22d0b65 0x6b45a448f791ee) (w 0x1a7422e869495c7 0x1a1c22e867c95e7 0x17e422e85f09603 0x2c1e58b861a960b)) (q (w 0x2c2630e8b210c21 0x2e62589c8d50769 0x1b5a58ac533045a 0x1d941094b1788ba) (w 0x1d962a1853704a2 0x69a58bcb170e31 0xfc42654b2182e2 0x2c8e0be822287e3))) (q (q (w 0x122a174c49f05d1 0x242a0e0c1c105de 0x210c44b449f84da 0x22460db88909087) (w 0x10c2544c37b1511 0x154a594c2bf058a 0xa0a075c0eb01da 0x3c5374b318d82)) (q (w 0x2fa59bc27304e2 0x11040274b3f80fe 0x2d2e18d865c968b 0x2d5637e84530e39) (w 0x161441388f30f65 0x23ce04080af0a9a 0x237c5b1c0d906e5 0x28b430b4b738e7e)))) (q (q (q (w 0x19a438085d31726 0x143422c814c945b 0x53651685ad0b06 0x5360a684590de5) (w 0x22a2516c8830dd9 0x185c11689510f6a 0x1c0c37687011726 0x8bc5e047b58d36)) (q (w 0x290454c48a981a2 0x7d45354a999592 0x2ea4042873696eb 0x1f0e3e1898c8e6f) (w 0x2e0613e827f0769 0x1b225c9c3bf15a9 0x25825d4c6f308b2 0x2b4c5c24961962a))) (q (q (w 0x11644b0870095a7 0x14fc434496181b2 0x25843658b85962a 0x2c4a4b0c06517b2) (w 0x2c4e4e983df058a 0x14f429f85310f85 0xe1459c80d910d2 0x14c61df83c7045a)) (q (w 0x14c629883bf1565 0x14c43e1c3bf15e9 0x2ec622e86f08a63 0x28ae06c8a2b16c5) (w 0x2ed60d78bb900b1 0x1fca5dbc2c51165 0x164382810303f2 0x1c4a081c3b90e7a))))))) (q (q (q (q (q (q (w 0x1a414b4bb990c6 0x40c0e24297800e 0xc2c18a8489052e 0x1640d786b7076a) (w 0x2ee458988bd13da 0x8341df85311702 0x14c620d89f48207 0x1b42081c1031725)) (q (w 0x205237ec6fd16aa 0x40c37e4bc196c6 0x2f2e0f987829793 0x2f241df8b131399) (w 0xa9417241038206 0x2f362998b989793 0x1ed25f0c8b31399 0x2c5448d47b59532))) (q (q (w 0xe14482491b8c22 0x246c34a49058672 0x1a6248dc6cb0d92 0x160c286890500ea) (w 0x6ac57d4075879e 0x19445da8882920b 0x44c11280850cc6 0x15ec28684f31732)) (q (w 0x184406c83cf0b06 0x194619c83850b9a 0xf441e3896115a5 0x81454b49618206) (w 0x25845898be0952f 0xee41b6801905be 0xf441da82c51702 0x12121dcc1030622)))) (q (q (q (w 0x2664234826b096e 0x1ed63da891a92c3 0x2b6c36586510d91 0xed416289610f6a) (w 0xe1419c83250622 0xf441e383b906b2 0x2f6c30b43b98206 0xe1403a86ed0d36)) (q (w 0x10d40bb83c70672 0xb145c083290772 0x40c18883d1076a 0x2a040d7893e80eb) (w 0xee45898075139a 0x254203ac10307a2 0x1d45c941038f56 0xca612b825480eb))) (q (q (w 0xee636584590e01 0xf3c028830305c9 0x13c42bf80f91102 0xa9410a85370a06) (w 0x2e745e083750852 0x17c4368822b0b42 0x1941dc82d30d9a 0xc64239838517b2)) (q (w 0x2e0a028c3c7077e 0xefc00c80a7814e 0xa963e3811281f3 0xcdc16d813316c5) (w 0x145433182a50102 0x203c0a7861101b2 0x103c37e4133880a 0x7ec1e3828d0266))))) (q (q (q (q (w 0xe1434a856f0e26 0xee4169805100ea 0x27c05f4133877e 0x4cc3e1409f80f2) (w 0xb144db83b68267 0x27b4172c9d307be 0x26b443f430380ea 0xc0c2b789ed0d96)) (q (w 0xc0e0998075077e 0x22ca207c27d1351 0x140e4e684298882 0x168603a83cb05ca) (w 0xa344e3816f0e9d 0xecc1d8828307be 0x1d409983030b42 0xec60d680588607))) (q (q (w 0xc0c03a85030265 0x2732099c0750ab2 0x162181c4190826 0xffc55146518492) (w 0xba40e28069066e 0x6bc35b83b711aa 0x1a610681fb077e 0x9ac53782970915)) (q (w 0xefc207820d00d2 0x6bc00c814c80d3 0xc2c1db86b7176a 0xf1c099838500d2) (w 0x1d421483bf00ea 0x5362d08a7080d3 0x1a603483bf0dfa 0x1a41208a570fe5)))) (q (q (q (w 0x7ec10680750266 0x6c459d42978dfa 0xf7c16d89d085d3 0x1944e68b6313a6) (w 0x29c433285790f52 0xefc16f8075070a 0x194403a82e9078e 0xba4516807505d2)) (q (w 0x4cc03a8069052e 0x28341354069877e 0x6bc35b83b711aa 0x249c02c4297877e) (w 0x10a41df820d052e 0x2e2c584429780ea 0x160c2bc850d0f52 0xf1c5ce8a710cca))) (q (q (w 0x29c57a8385077e 0x3fc41d40a7877e 0xefc12580a700b2 0x4cc0348297029a) (w 0x90444d40a7877e 0xa5e1a28058829b 0x4cc053814d00d1 0x15641df83a300ea)) (q (w 0xebc1dc406980ea 0x4ce3b986a0814f 0xdb40a6cb251399 0xb945db89cc85d3) (w 0xc441db807500a2 0x1463e1806907a2 0x13442428a1304d5 0xa7437e8a8108d2)))))) (q (q (q (q (q (w 0xcac19280510ade 0xba214ec07500d2 0xf44188829d13ae 0x1441d9834d0ade) (w 0x6214ec06900ea 0xedc1b686b7035e 0x1a418883d1081e 0x1d405382e9853a)) (q (w 0x2edc50540a78dfa 0x29c1df86cb10fe 0x1bf2053c07500d2 0x19345da42e985d2) (w 0xa742b78835035e 0x1bf403482e900ea 0xa742d080a6853b 0x282c0a6856e814f))) (q (q (w 0x1d414e80a70766 0x3444c740a780d2 0xa765c78ac8829b 0x1a6c068898f10bd) (w 0x89424d83510bee 0x5343f585ec85d3 0xce417483cf0af2 0x3f20a6c2250936)) (q (w 0xd440a68b8f1106 0x1bb414e805081fb 0xe1454180fd0d92 0x1d424d83510622) (w 0xd542b78069014e 0x14603a8069014e 0x9e413d83bf076d 0x9ec1df83b480d3)))) (q (q (q (w 0xce4081407584f2 0x9b413888f3066e 0x2364307800f001a 0x1af415386b50632) (w 0xebc21886ab0d62 0x1214034807509a2 0x9cc138826f166e 0x1461c2820d00a2)) (q (w 0x1a2a034c2530d29 0x1b62053c689089e 0x33c4fd4035806a 0x17c44c1861081fb) (w 0x53620888fa8207 0x2b1213cc4c71445 0xa76028867d077e 0xeea153c77f10a5))) (q (q (w 0x42174c169015e 0x27fc01e833781c2 0x53438943458eda 0x19f422c8688829b) (w 0xf9a1a8c051069b 0x53437e435581c2 0x57c19983ba829b 0x56c0f7436d977e)) (q (w 0xa4c0b3840683df 0x131c19b82788527 0x17344e1896684f3 0xcde36586950cc6) (w 0x42072c0e506a9 0x5cc0d1435582fa 0xefc5898b0087ff 0x1fc2028c051029a))))) (q (q (q (q (w 0x68a207c2c5057e 0x2734263c1ad1056 0x5340bf83bf1626 0xefc589893f00a2) (w 0xc545df4051829a 0xc5446b414d8616 0x193622c87208b43 0x2f22332c1ad0d6d)) (q (w 0x44c1b98375011a 0x95429e85050f52 0x191433283b705f2 0x145430880cf1776) (w 0x1b2434a85f10da2 0xe1423983190d9a 0xee2046c3bf078e 0x1bf404683bf05a6))) (q (q (w 0xf1c3738606811b 0x19bc33386690bd2 0x2361df808d0cc6 0xb9602883bf05c9) (w 0xb944e6842900a1 0x116438e408d811a 0xa4c20b8b5e85cb 0x7ec11f827902ce)) (q (w 0x23414e856f0e26 0x4545ad42f980a2 0x14f42a185050afe 0xa7c19c83570652) (w 0x88414780c902e6 0x8fc0bf82791552 0xebc1c282f9052e 0xa7411f856f078e)))) (q (q (q (w 0xebc5598051011a 0x230a046c051011a 0xa74046823d027e 0x9e61e383bf00a2) (w 0x640d582051621 0x14414e808d04f2 0x6c45a04279877e 0x14404682790ade)) (q (w 0x81448f42978dfa 0x11fc2168b9485f3 0x26dc59483b68653 0x5fc0d58aa886af) (w 0x1dd44614417847a 0x5bc0144665847a 0x12141928333053e 0x134194804f09a2))) (q (q (w 0x230c14781011392 0xecc1e386650efe 0x105c11e89db0ade 0xa74046829704f2) (w 0x5c45f1402980a2 0x40618885a0811b 0x9e620d8b0b1721 0x235c19c8adb066d)) (q (w 0x2a0c26b82790936 0xefc24d83850202 0x4041ac88d68203 0x40602880290936) (w 0x2e54162834b11ad 0xa424d829d0202 0xebc1d1410180a2 0xecc1a584bb0832)))))))) (q (q (q (q (q (q (q (w 0xa4080856f0936 0x2084308402980a2 0xf43b641018d2a 0x1fb4485427993fe) (w 0x59456083bb066a 0x1fa426a836c851f 0x2ac0794297837e 0xa3c14b82a71326)) (q (w 0x3ca147c3c705d2 0x240c42a89ff04f2 0xf1c147826b0382 0x3ce014835100a2) (w 0x1db413c878d030d 0x6fc079823f068a 0x3ce014805106a2 0x10d40c187ed119d))) (q (q (w 0xd5c1db82c5057e 0xefc0288029029a 0x2bc0ae83ba829b 0xa740a6823f068a) (w 0x2be014805101e6 0x79a079c44114b5 0x2efc10085170612 0x2bc14e849b037e)) (q (w 0x1af2014c0510052 0x9cc13784590862 0x1aac03a848509a2 0xa6014827304e2) (w 0x1c8a028c8a10dad 0x15b203ac6d908b2 0x2ac00840af8592 0x6a2055c1eb0f1a)))) (q (q (q (w 0x6f40f18011003a 0x70600e8b64829b 0x181a0f5c27312d9 0x22a2147cba31512) (w 0x1f2c1914297871e 0x198c4ba8610853b 0x25d4336429f8d8e 0x170a153c6e10c36)) (q (w 0x40a15fc5bd12ea 0x1b1c36c86c905c2 0x44c39f8b9e8207 0xb260b888c6858b) (w 0x17617d805d0a91 0x14e18280530a91 0x137a076c0ed14a9 0x6f45b442e98486))) (q (q (w 0x123c3e888b885f7 0x5f444a430596ba 0xca62468bc48613 0x1a6a199c165080d) (w 0x5a449b433781fe 0xa1c20286fe868b 0x334132434b850a 0x277411a4265836e)) (q (w 0xd4620d8a00846b 0xd5e1a883d1163d 0xf8a1b6c41d0f1d 0xb841bb43b397ce) (w 0xcb61968322876f 0xdda1ddc8431509 0xa14404441791be 0x10760db868a8833))))) (q (q (q (q (w 0x1356067841712e1 0x2d2a26bc40d0195 0x1d8c35e454984ae 0x15be06589428adb) (w 0x26041f245a1881a 0x199620d88031272 0xdca35bc1b71231 0xb1434046bd85c2)) (q (w 0x6b456842c59102 0x1c4c45e86450836 0x8045e946658cca 0x198c28a8ba68dcf) (w 0x52a38ec14f02ca 0x2e9c331476d813a 0x16ba3b9c14f02ca 0xef44e983a709a2))) (q (q (w 0x1a22d7c3df077e 0x1a52034c225047a 0xd0c4a247758a2a 0xd3c0ad8b6a8f1b) (w 0x1e3e0bf83bd07be 0x7b44ed8b610095 0x1a543ca8101044a 0x21323d5c611130a)) (q (w 0x14f4081847d00d2 0x141c28287f70b2a 0x1eac2f880cf0226 0x1b2436382e10c22) (w 0x2040a5410382fe 0x5945eb83db0206 0x1a52081c17f1022 0x7b428a85f1123e)))) (q (q (q (w 0x14bc0898955019e 0xb8423e859b0a1a 0x14228ac663012e 0x165429e847700d2) (w 0x32408985070a0a 0x14540da8a7d043a 0xb843b48bd707b6 0x5fc36a8ba50b9a)) (q (w 0x1b1c33180970dae 0x9240ad864480d3 0x17340818069139a 0x1b243c786d5174a) (w 0xf0430886c7077a 0x273437e83bf0dae 0x43a034c2490c8a 0x2f5c0d4410381b2))) (q (q (w 0x11f40a7817707b6 0x14dc2cc81dd042e 0xb840db81030a5a 0x25c1de86c901b2) (w 0xf0430883bf0d8e 0x14565eb8b2a821f 0x2c1308199069d 0x6d42e6830d027a)) (q (w 0x77434a81ed03ea 0x1b5c1de871d0ee6 0x18441df86c7012e 0x1ff40a783df0782) (w 0x43c36a83df0a2a 0xefc3638663012e 0x92432289cd0dfa 0x1844034867d01b2)))))) (q (q (q (q (q (w 0x1c761de86c90782 0x13643d5c42d1575 0x2db408c8b63070a 0x11f42468051036a) (w 0x364081859908ee 0xb841ed83c10c22 0xefc36383df0daa 0x1732081c3bd0d92)) (q (w 0x2040438a7703fe 0x1c740b285150206 0x273432280690cfa 0xefc36382490dfa) (w 0x5ea034c3c10c22 0xc415c82ab0a3e 0x84c5b18377031a 0x16642798571042e))) (q (q (w 0xc606c847d0b36 0x198a081c20116d9 0x6d4081817b836e 0xf6c1f284210062) (w 0x1b1c36a82e10c22 0x43c33141038326 0x2ad4003802511a6 0x1b241e08103080e)) (q (w 0x1b5433e83bd00d2 0x1ff40ee4103877e 0x5943318097036e 0x19f406c8103029e) (w 0x1b1c36a83c10c22 0x1cc41de86c9077e 0x2732081c6510da6 0x63637e810f87be)))) (q (q (q (w 0x1e0c112898b0db1 0x80c2e642ab84a2 0xae649488db0cc6 0x8ac36c83af0be1) (w 0x14f412887830556 0xaae0f682b90a0a 0x1b1c15582070d29 0x19f406c8069077e)) (q (w 0xef436483c10c22 0x156412342ab8206 0x2d3c13083d50276 0x40c03486510356) (w 0x8b41f842b98556 0x26fc24686d907be 0x1aac26084bd1722 0x141c3ef8731082a))) (q (q (w 0xefc36386d311b6 0x184433e80d900d2 0x40c1de86c90782 0x40e15c86950556) (w 0x17341b28a170e61 0x40e03486d30206 0x1732155c7310da5 0xce41b28a1d010e)) (q (w 0xf6c0a7884a8573 0x100a1f8c401080a 0x2e9c23b814f07b6 0x15a42b1852f0b2a) (w 0x25c1f882850646 0x80c25d8663091a 0x7b41e0861106ca 0xefc36386d505c2))))) (q (q (q (q (w 0x16c21f8c3bd0d92 0x159c32283230ee6 0x166c2cc82490a5e 0x123415b83db08ee) (w 0x147e36386d503da 0x6d432283791499 0x14342ca847d0492 0x15a42b183db07ca)) (q (w 0x147c25d82b9137e 0xb841f885cd010e 0xef436486ab0daa 0xf0430883bf0d8e) (w 0x40e155810300d2 0x236a1bcc9150df9 0x151428682510e8e 0xaac1ef86fc87e3))) (q (q (w 0x1e3c37e41038206 0xaac08182b68977 0xb844d182b88207 0xae41bc86d48573) (w 0xd844df848d07b6 0xaac08184c1097a 0x1b1c1de86c90d56 0x1a41e08611077e)) (q (w 0x40c20a87308207 0x402034c6d300d2 0x7f410185cd010e 0x452080c1ed0c22) (w 0x7e45a6410389e2 0xae601c804a8557 0x6ac1c8883102ae 0xde609e876086c3)))) (q (q (q (w 0x147e003800b0095 0x16c60f489e50981 0x5fc322c1ad1421 0x1fe18b807e8e3b) (w 0x298218bc23b0441 0x4f400c47318f32 0x111415687f08e8f 0x109c0bf88868ee7)) (q (w 0x1e6600b88510dca 0x21443728bc70dd1 0x21ec0748aee8f6b 0x89411c8a450be6) (w 0x95429f87df0996 0x12ac0d786970fae 0x5c0bf84330876 0x5fc50888510dca))) (q (q (w 0x2cd43758427002e 0x132e41287990f6a 0x132c1f2871d07c5 0x132e42886e5002e) (w 0x1bae23484090e99 0x29a21d9c3b307c9 0x3a41c144cb8996 0x1d3622d86468e3b)) (q (w 0xbd23ccc84704b5 0x1be185837d00de 0x2144372841115f9 0x133c21283748617) (w 0x5fc0d689f086eb 0xc2c02c8bdd0dc6 0x5e42886e5002e 0xc2e37184930e99))))))) (q (q (q (q (q (q (w 0x132c37083df06bd 0x191c22f830b002e 0x11c4372430b8926 0x5e185801710a2) (w 0xba2185c45d0cd9 0x2ebc0d442e98882 0xdf653b89cc86bf 0xdf2249c1f91605)) (q (w 0x5fc37e437d9576 0x3ac591437d86fa 0xdf405480ad0aa6 0x68401b82228153) (w 0xd0c40440ad82fa 0x101405582850dca 0x2a430f80ad0ef6 0x1b040b88175135e))) (q (q (w 0x176c1be81df03c2 0x2a6100872703fe 0x6a40e080370aa5 0xbec111815706fa) (w 0x1e5430f40ad86fa 0x5340d580470d42 0x2b40f181a90346 0xdf404086c1044a)) (q (w 0x6a401b814c815b 0x87411080eb83c6 0x2b61be86c1015a 0x5fc0548b6d0ef5) (w 0x23720a6c0ad0432 0x195c0b289e304d6 0x19a0d0c17d02fe 0x29b42a980ab013a)))) (q (q (q (w 0x5f4478819f003a 0x1dea033c37d0d82 0x6841f281a71126 0x19c0bf837d0152) (w 0x1dea033c0ad029a 0x2b40bf806702ca 0x27dc19781ee80cf 0x1c8c1c785fa8153)) (q (w 0x1a3c0f98678815b 0x18844898672829b 0x1bd406c868a8343 0x7f40ca826083c3) (w 0xc842b58b7e832b 0x199217dc08b0447 0x1f043c1432f9416 0x7c454d437d96fe))) (q (q (w 0x6940b587688997 0x21043c0455382fe 0x294563464783e6 0x1ed60f889188e9b) (w 0xd761ae836312f5 0x194a1b1c183154d 0x25c19647c18f9e 0x117c5788642865b)) (q (w 0x9bc1f383ef00b6 0x16c40f831280b7 0x16e0de801103c6 0xf9444981ad0ef5) (w 0x78c0df87690722 0xc4e0ef805b16c2 0x1942321cb8f0e65 0x2dda1abc00906ae))))) (q (q (q (q (w 0x1a23e1c1bf0412 0xd5c3e147c788c2 0xd5e0ef805b0626 0x1c323e1c313127d) (w 0x241a3d2c2530f4a 0x1f0c202840d0492 0x940f1831306ae 0x5f4571405b80b6)) (q (w 0xf94547805b14b2 0x21620f1c1e3037e 0x10d41f182af1416 0x78c0c188870882) (w 0x77c02d800d037e 0x16c20d8b7680b7 0x1c0a02dc1df037e 0x2a44e641839132))) (q (q (w 0x94a054c05900b6 0x2a20efc6a11156 0x2eaa02dc05b0492 0x241a054c0590e7a) (w 0x78e44d89950556 0xabe10c8ae30151 0x241a189c1ab1691 0xabc1898357932a)) (q (w 0x10ca0f1c1e30432 0x1cf45d9421982fe 0x7940ab815f00b2 0xa20f1c1f903c6) (w 0x55c24940298786 0x1d8c0c442af8356 0x7e401c81a31606 0x78c0c4c1ab02ae)))) (q (q (q (w 0x231c0f58b028627 0x134c0d5815703f2 0x124e3a986f4886b 0xc4c0f184350555) (w 0x231c5de8b028627 0x7e60d5815703f2 0x7e239ec0d9015d 0xa8414b41f98626)) (q (w 0xa5e219843102ee 0x7e41e381fd06c1 0x78c0fc42a183c6 0x3c09b80b083f3) (w 0x91c1c881e9024e 0x20c40c482af086a 0x7f415581ab02ae 0x78c45382a103f2))) (q (q (w 0x5ac04689088163 0x2a605880a88313 0xc82058c0b106ad 0xa861a081f98116) (w 0x656502823d0329 0x1a2a155c8b50981 0x20401943138882 0x7f414881e9036a)) (q (w 0x2d8c23a870c8067 0x14cc3fb87df0426 0xe2c3be80d90a0e 0xd864ec850686af) (w 0x4ec123845b0f21 0xabc44d870500b2 0x6c405486ab08c6 0x116e03480b08723)))))) (q (q (q (q (q (w 0x16c0f443918722 0x1c160fe829100b7 0x7f43f283d503c5 0x6561c88705032a) (w 0x6c45be89a10b99 0x1b5c30886c905c2 0xefc1de86c70daa 0x116c1c881e30782)) (q (w 0x20ac49a4195832a 0x6540df845b0362 0x7c3d141958722 0xf9c13888dc83c7) (w 0x116e47083918022 0x34a382c41b1639 0x16c0f2470d835a 0x5760ae820100b7))) (q (q (w 0x13b213cc27908b5 0x126c242445b814a 0x10d611e843489db 0x143a3c8c0cb137d) (w 0x86c0754147828e 0xd761b2835c81d7 0x172287c0870ac9 0x11c184405d84d2)) (q (w 0xc2620a826a84d3 0x87c452806f0911 0xcfc3aa406f847a 0x3c60788b22843f) (w 0xa2a2b2c7a10a71 0x123445247a387ee 0x1f2e06885f68f87 0x24a3ebc3bd0151)))) (q (q (q (w 0x24fa3f4c195035e 0x1fa423882af0822 0xc3c05481350c1e 0xc3e0548135032a) (w 0xefc09d83790be5 0x2ef4157437992ca 0x17ce0ca846100b2 0x1c642eb87f90e2d)) (q (w 0x209438d85f90de2 0x59440f82ae8fd3 0x4f43eb85f30fd2 0x11741df830f0276) (w 0x2a40ca846100b2 0x17ce21486e4855f 0x1084393864b1165 0x1fa6157819505aa))) (q (q (w 0x1c923f5c2d50329 0x176c2fe86e50a1e 0x964251450f8dea 0x143c4468b3b0882) (w 0xc3c09d813d0fae 0x2a41e983bf055e 0x1d3a12cc7eb0fd2 0xa1438a88e711d2)) (q (w 0x20241a482db0e92 0xd0c04389a10a12 0x1bd445885db06f2 0x17cc214813b027a) (w 0x6543f487eb04b2 0x2a41df830f0fae 0x10245b84259855e 0x1d241cd8343095a))))) (q (q (q (q (w 0x17421a4c1950a12 0x4f408b8379010e 0x10d43d8805886f3 0xd2424684d909ba) (w 0xc3c09e87d706f2 0x96415780a907a6 0x2a41df8195092a 0x9643268b5504b2)) (q (w 0x229c04940a9832a 0x622054c0a9032a 0x29220c4c0a903fa 0x2a40fe84151722) (w 0x1fac22e871484b3 0x5cc25e847f127a 0x9840b585810522 0xa460ca80a903fa))) (q (q (w 0x187c01981650125 0x6542fe868b0e52 0xa4409d81350152 0xce0ca82d5139a) (w 0x16c0b783d513e9 0x2a40fe82910066 0x7f40b5805a8067 0x4d601981890152)) (q (w 0x273409a8b1104b1 0x2c405481fd0066 0x2ce2019c0a9171e 0x2ba054c3c7077e) (w 0xec2a940b1819e 0x293423f803b95de 0x118402c8bdf1602 0x2aec49241358786)))) (q (q (q (w 0x1644e68b0102fe 0xccc097418988c2 0x62447383df0662 0x4d62308059026a) (w 0xf7c198815b080d 0x53c323418991ce 0x68c0da866d15e6 0x5fc52681bf062e)) (q (w 0x32406c85f91602 0x1940d680af0162 0x11744e6846100b2 0x1bfc214871b0716) (w 0xf0c38c89cd0de2 0x65622e83c7077e 0x24820fec41114c9 0x29940ad81730572))) (q (q (w 0x118402c8293078e 0x235a0cac19507be 0x11aa12cc485064a 0x6b420d84bd0f56) (w 0x6545ef89cd04b2 0x4d212cc46100b2 0xe2c05780c901b2 0x1bfc12c849b0e36)) (q (w 0xf0c0ca8bdf0de2 0x11741e38065077e 0x1c4a09ac46100b2 0x96637e81958e1a) (w 0x4d62308059026a 0x162148c88514c1 0x1b62157cbbb04b2 0x1df436442b98852))))))))) (q (q (q (q (q (q (q (q (w 0x8940ba825a861f 0x11c41878507179a 0x1b245c28695035e 0xabc33e82b90d96) (w 0xf1c1df8065026a 0x5fc26342b98786 0x13a15cc2af0572 0x254c140830f889a)) (q (w 0xf0c41382ef17be 0x27341ef8293026a 0x2a82149c2af0572 0x27341ef82930302) (w 0x1732149c2af0572 0x138c03180850186 0x122c537822502ee 0xcc426f87f50cc6))) (q (q (w 0x149406c83350656 0x19f4203878902e6 0xec0ad8a65056e 0xf1c03280290526) (w 0xf0c09a86c90d56 0xae44e6818907be 0x10443a74029855e 0x92415788bd0662)) (q (w 0x1cc20c4c02900b2 0x1b6424e838b09b6 0x13c5a282830876 0x624242848d134a) (w 0x22f412483df135a 0xabc014801900b2 0x4d435586c90d96 0x34a014c3bf0786)))) (q (q (q (w 0x62655c813582d6 0x8861a7887b0441 0x1cb42f088570ced 0x91408442938e12) (w 0x17140fb868e8573 0x29940b98a1085df 0xc962788784862f 0x184436480d90cf9)) (q (w 0xcd60b589308663 0x1c9a0a6c14d0cb5 0xd2633886a103e6 0x27c21bcc9a51689) (w 0xf562378471085a 0x2b8c581842d17d5 0x10d60d6827302ae 0x6ac13589571619))) (q (q (w 0x125606489b08917 0x205c2f582390d21 0x12b630986c88947 0x162a263c22d14a5) (w 0x1eb410b44e38a8e 0x143e17081b706ee 0x15ae0ee856b0645 0xf8c23e81b50fb1)) (q (w 0x5a2c0c47307b6 0x188a2c5c6db0066 0x2f4a2f9c5bd03ee 0x19431045f9835a) (w 0x1836170860c8c27 0xdb2323c84704c1 0x1c4c21084410ada 0x15b64e683ab074e))))) (q (q (q (q (w 0x1eec22986270bf9 0xebc1de85ef0be2 0x189e22c85fa8bdf 0xf4c1d3817100c1) (w 0x182326c3af07a2 0xebc1e883d3074e 0x1b6e0b681a680c3 0x11be3d8846f0491)) (q (w 0x18423786db00b1 0x7fc030446f8c9a 0x147c59f801d0166 0xe9c1d783bf08de) (w 0x761e083d107a6 0x1a040678b9d0bd5 0x4641b940619712 0x114c1b686f48233))) (q (q (w 0x1b241d583a71752 0x4621b9c3bd0d62 0x176c392808705c2 0x1a406784530dca) (w 0x271c1f2836d0bde 0x1640ad881f0f76 0xe141df856d072e 0xdcc00e83ab074e)) (q (w 0x20541b687e0803b 0xeac1d3801d0c1e 0x6b40fd401d8782 0x22cc26881eb100a) (w 0x741d583a70dfa 0x16bc1ef849e8233 0x762b68119003a 0x180208cc6270be1)))) (q (q (q (w 0x141429e82ef1432 0x7dc030858b11b6 0x162c39d88da86e7 0xe9e121898a872f) (w 0x17fa1d5c01d0d1a 0x741d58397074e 0xefc1de837300c2 0x18ac34743738782)) (q (w 0x262c24688b90c02 0x944112881909ba 0x14243a4801d06e6 0x162c46d85050a7a) (w 0xf041de8061077e 0x1a433286d684a3 0xddc1918339059a 0xdce1708a1d16ba))) (q (q (w 0xdcc2fa8a190d01 0x141c3fb808704a2 0x141429e85090f92 0x1841df858b11b6) (w 0xdca128c3c1077a 0x1f2428387f7010e 0xefc2c588db0a12 0xf7c1bc86a0872f)) (q (w 0x1a8c5798bd908a6 0x94434c8695072e 0x9461e083bd00c2 0x114c2ec82e90bb5) (w 0x7412885cd08b2 0x656220819484a3 0x19c428a81ff0281 0x1c944e6815b0776)))))) (q (q (q (q (q (w 0xef422981950dea 0x137424683bf0b16 0x7426f87b100b2 0x1c4c32f8662874f) (w 0x1b5422083bb161e 0xef41d380690d92 0x137424683bf0b16 0x7426f87b100b2)) (q (w 0x17c41158694874f 0x114c0ca81328757 0xef403083a70756 0x137c3d8805904a2) (w 0x1a22099c3c1003a 0x19f422c84530626 0x4ce00e84df0266 0xde20cac35d07b1))) (q (q (w 0x4ca128c71307c6 0x56c3c441338486 0xc4e23089cd00b2 0x1bf21aec0690892) (w 0x2ac21aec35d088a 0x340078b3716de 0x137c1ae82730012 0x7412184dd077e)) (q (w 0x1c3402c41338266 0xebe5dd8713074f 0x90c26f83bb8882 0x2052099c133003a) (w 0x741e087e105d2 0x11e440941338266 0x4cc1e087e1102a 0x5d4238835c85d3)))) (q (q (q (w 0x137c0198b3704b6 0x1621aec01d0266 0x6ac0d883d18f8e 0xd76099835d07a7) (w 0x2c9c237c15b0a29 0x273437e849f87be 0xefc1ae84d31166 0xf7c245809286bb)) (q (w 0x9aa268c03300e2 0xcc03884d10a06 0x1732268c13306ba 0x2df402c81790f5e) (w 0x11040d8848b0da2 0x13442f880690cfa 0x136426e8071044a 0xefc2c5801d06ba))) (q (q (w 0x5e617481330066 0x9941aec1f50dad 0x1b5433185cd171e 0x162c2f880690cfa) (w 0xba40998033077e 0x257444b426582f2 0x13bc283853316fe 0x2d7433a448b8a12)) (q (w 0x1f24019848b0cce 0x10444c844d18a12 0x6845678ba7050a 0x19cc395834303ea) (w 0x13bc3e484d10dee 0x68601988fd0a12 0x6842ff84d10225 0x177424582c48343))))) (q (q (q (q (w 0x1842c581a10b86 0xa3c1de817905d2 0x2df41df83c10066 0x28920d0c133171e) (w 0x1714340868d05d6 0xefc2c58b8f0342 0x2df41de817905d2 0xe5c34641a18266)) (q (w 0xba403085c50d02 0x2df41e08179077a 0x122c52144d18266 0xa3c1de8061058a) (w 0xefc1e0803316fa 0x9940d084d11686 0x5e4174813316fa 0x2a12030c13307a6))) (q (q (w 0x165429988971116 0x1c7c1b98ba88267 0x1fdc1df858b077a 0x5e628487c90a0e) (w 0x68602c843506f1 0x1b5422984610e4a 0x11840d086f484cb 0x9941b986c908a6)) (q (w 0x1fdc1df858b077a 0x99628487c90a0e 0x99433383730ce5 0x1fdc1df858b077a) (w 0x5e428487c90a0e 0x11840d081e082f3 0x3643338ba908a6 0xef41e081790662)))) (q (q (q (w 0x1cfc2e84179822e 0x99616683228343 0x14243fb87c906ee 0x36417081a10a0e) (w 0x5e42e685d10bba 0x5e61df858b077a 0x176402c858106f1 0x114c22c84610bb6)) (q (w 0x287a0d0c5cd0b32 0x15d41ce82ff059a 0x2d8c15182a909c2 0x6842b3857106ee) (w 0x17242ee80d905c2 0x23c2e685d10b7e 0x2041478095010e 0xf041e584c502f2))) (q (q (w 0x162c1de806101ee 0x10d4302408f877e 0x1f8440a846106f2 0xef404786070c22) (w 0x904461408f8782 0x1641ef846e812b 0x22343d889cd02f3 0x1b0418941a189b2)) (q (w 0x1a44e6849f08a6 0x10a41df801d0342 0x23e04782a3855e 0xb16220895906d9) (w 0x3645bf81330a51 0x1cda099c5d10bba 0x1c9406c84411192 0x1adc37b86a30e3e))))))) (q (q (q (q (q (q (w 0xba600e83bd08a6 0x1b2419883970da9 0xc6c00e813305d2 0xefc2c5837b0546) (w 0x4ce1e083bd011e 0x1f8440a88f90c19 0x18542de86210c46 0x23c00e83bd0266)) (q (w 0xa8c1e083bf0b16 0x90409d88c28267 0x4ce030813305d3 0x97426e84b907b1) (w 0xbfe00e82410276 0x69c4e6842d17ad 0x1645878a571576 0xc4e0b681710f62))) (q (q (w 0x111403484531661 0x137c09984a10882 0x7c434c431b803a 0x1684389436d8ba2) (w 0xefc18d83e50dfa 0xaaa18dc1330546 0xc6c13b827d0606 0xefc00e84df0626)) (q (w 0x78439b42ab8266 0x1f8422986a10bb6 0xc0e1de83c100d2 0x134c181894f04a1) (w 0x23c1de82ab044a 0x18409982ff0546 0xc0c59782508557 0x136426e8313044a)))) (q (q (q (w 0x4cc17f801d0556 0xef404782a300c2 0x1474345408f877e 0x2c0422c84530d12) (w 0x1a32099c08f0cfa 0xbbc4d38a1d0546 0x19e409982eb0d1e 0xef4340858b003a)) (q (w 0xf041df808f1742 0xeba047c06105d2 0x4ce1de825117ce 0x1b040ca42518546) (w 0x4e400e84530dfa 0x1a41518061011e 0x106c4e6406184a2 0x57c02d408f882a))) (q (q (w 0x22cc1dd8068832b 0xb34196425180d2 0x27bc11f85fd09aa 0x19c0bf82e10ce2) (w 0x1f8437286f50e4a 0x118402c81330dfa 0xefc1e0825108a6 0x2d12099c3bd00c2)) (q (w 0xebc1de82c504e6 0x2734128c9730266 0x12ec230803e8547 0x94413e80690546) (w 0x112201fc13300c2 0x944269803f0342 0x6861df8133003a 0x13a151c2510df9))))) (q (q (q (q (w 0x4cc0d082a3021e 0xfe01f8251077a 0x137c220817f07a1 0x43e00e8061007e) (w 0x43c10e847f0441 0xfc26e8061077a 0xa7a00ec133003a 0x74157403f8eea)) (q (w 0x188c1a185bc803b 0xa2c2a384f680c3 0x2dc17e81cd00ee 0x2684284805f09fa) (w 0x246400a8343022e 0xc8200ac1f5010a 0x17e28487c90596 0x2c62087c4f11295))) (q (q (w 0x1e405f408d811a 0x4ce2478a84817f 0x68652f8b250505 0x1b8c30e88db0bb1) (w 0x177c5a88622839b 0x876374872b0df2 0x8863c187350e7d 0x233a128c007140d)) (q (w 0x6fc46e830d00d6 0x2a2c0b38b2a80d7 0x1f3c2a28bf28547 0xb4c2fb42ab8ad2) (w 0x29412842c58be2 0xba63ff859a84a3 0x1cfa177c7a10f05 0x1d1437f42fd810a)))) (q (q (q (w 0xc0e1a0894085ff 0x12405080f50251 0xc4e0d5888881eb 0x1b52148c3470521) (w 0x5fc550431b88c2 0xc6e18d865486e7 0x102a1bbc3bd0031 0xa440a887a309c6)) (q (w 0x22c0fa82a103b6 0x15e43e785830a5e 0x31a0a8c38b0a72 0x50c0d340c7820a) (w 0x50e0fa81da820b 0x79a0fcc34303f1 0x17c08b437b8406 0x1c94386831a80bf))) (q (q (w 0x1b5422e871708a6 0xe5e16587388637 0x2d4a1cec0a314ed 0x5cc50943af847e) (w 0xf460f888208777 0x1f8a1e9c46713e1 0x10d6019817f0c8a 0x22b2224c2cb1011)) (q (w 0x11b634a842d08da 0x2ae40b981750a49 0x10d621a82c902ca 0x68c49d817508d9) (w 0x18fc0b284350a4a 0xcc5ec84358066 0x11fe0d6852488db 0x176224fc13b0b75)))))) (q (q (q (q (q (w 0x10ac20144a1889e 0x2adc18d442b88d2 0xe1c1c485128977 0x134e539831a89a3) (w 0x1f9a250c4a10bb5 0x135608d80490efe 0x1cba271c23d0f31 0x7428487491172)) (q (w 0x138c573848d03da 0x96c103801716a6 0xa3c064823d0222 0x2d4c271880d0066) (w 0x2d4c27184a1047a 0x290a250c029047a 0xa1c15344e38066 0xbc427188071012))) (q (q (w 0x6d415f82071232 0x96c0f68029002e 0x257a143c033047a 0x14b42b38321080a) (w 0x188c303834303b2 0x8414f82bf050e 0x1f9c0da877f02ea 0x5f40f6819f0942)) (q (w 0x96c10380171552 0xa4019828f047a 0x5f40b681a709aa 0x8f412f825b1552) (w 0x5f611e825b040a 0x14241fb87490965 0x183c0888913054a 0x1bc08d86bb091a)))) (q (q (q (w 0x5b410d81a7080e 0x1b0c136825f03da 0x13b4004800d063a 0x22c007827304e2) (w 0x8f412d82050b96 0xcc0be8661002e 0x2b5c307406f8192 0x1bc3f381b51232)) (q (w 0x7b410285cb1576 0x198411e825f04b6 0x1be0d5817d0066 0x446139826f15e1) (w 0x27bc0bf88471435 0xcc0d5825b1632 0x1cca037c06f047a 0xf5c1b582990776))) (q (q (w 0xc540378b8f0982 0x230c58c817302e2 0xf5c1d1411b847a 0x5c40b988c30986) (w 0x2e3c11e811b1632 0x10b420186428237 0x27bc4cd806f0eb2 0x5cc11e808d0066)) (q (w 0x5f608d8b1902d6 0x61c21684030e65 0x5ac0be81c90016 0x266c4f78b1902e6) (w 0xcc5c7808d0236 0x19b2046c06f047a 0xcc037805908be 0x176c04586708237))))) (q (q (q (q (w 0x1bc43b805882fb 0x61c045811a830f 0x1620c3c033002e 0x726037801d1766) (w 0xf3c25883850f85 0x1d442bf85a30dae 0xb4c1ae81db0a5a 0x23430c805902a6)) (q (w 0x7240c3806f003a 0x16443b81c91052 0x924431811b00de 0x2cca046c06f00b2) (w 0x124a08dc5d30116 0x54e381817d0ede 0x234102874704b9 0x44a037c23d00de))) (q (q (w 0x6dc295408d8916 0x7261c28b72830f 0x1542102c097002d 0x86e04b80d905d2) (w 0x2e6a11ec1b116f9 0x1914561425d877e 0x97e0bf8b170dae 0x2072143ca0f0635)) (q (w 0xa7e5ec8af30f1e 0x19743b8843b06c1 0xf7c21a8679009e 0x1a5c5798461053e) (w 0x1a641c786950052 0x2f6400e86a7077a 0xa962f68ab30c16 0x245435081c3052d)))) (q (q (q (w 0x2bcc229867907be 0x1a543498029053e 0x7435383bd0d32 0x9f41408ab317b2) (w 0x17ea14bc5ed054a 0x2b406780fb12ca 0x2b622c85fb1036 0x3ee3fb87df06e9)) (q (w 0x7b4331808114ed 0x141c47289710226 0xe3c06780fb0a7e 0x2b401a85f10da2) (w 0x1d45d48059084e 0xa5c01487131776 0x2b6032801d077a 0x2b9205dc0bb10c1))) (q (q (w 0xa5c05d86f1077a 0x2ee5828065077a 0x27f2067ca4d00b1 0x19f205dc01d0176) (w 0x118436c86c90b12 0xa7e1ef82a281f7 0x7401480fb02f1 0x1e3c3284179877a)) (q (w 0xa8c20881888547 0x2b403280bb02f2 0x1c1402c4065852e 0x1f2413283b6815b) (w 0x2ee28385090fee 0x22e20bcc1af0c8d 0x15a42d5878d0652 0xc1418d81bf07e2)))))))) (q (q (q (q (q (q (q (w 0x2bca0c4c08703ee 0xd0402f426588da 0xb4c4f64297810e 0xa963fa831a8547) (w 0xa9e02884ad0ea9 0x1d5215fc48d0a01 0x72a174c0510732 0x121418d41cb88e6)) (q (w 0xc76244831a85e3 0x1292194c3df0635 0x1dfc18d435d88e6 0xdd623983e486c3) (w 0xc6a1ccc4830635 0x11cc17943d78936 0xbde23982f685e7 0x71a0dfc1bf0635))) (q (q (w 0x127418d41c788e6 0xf8e23983e287bf 0xc6a1f2c4730b25 0x1d3c18d43f19366) (w 0x10d64cb831a87ef 0xc6a241c4731299 0x26ac18d4485936a 0x122e23988d28913)) (q (w 0xc6a097c12f0635 0x11cc4f544938ebe 0x12764bf831a8937 0xc6a250cb3d0635) (w 0x245418d44a5955e 0x130e2398b468967 0xc6a26acb570635 0x2ef418d44e38cae)))) (q (q (q (w 0x14062398aaa89db 0xc6a281c47316f1 0x2e4418d451d977e 0xe861d0831a8a57) (w 0xc6a28bc5170635 0x263418d430d861a 0x15b6527831a8a7f 0xc6a2bacbdf0635)) (q (w 0x1e5c18d4197832e 0x8c6118831a8b27 0xc6a2d0c47313dd 0x167c18d407180e2) (w 0x16be42d831a8b3f 0x231a0a0c4730281 0x234418d45c988e6 0x17b659b831a8bbb))) (q (q (w 0xb22028c47300a1 0x12fc18d42c988e6 0x7ae0f5831a897f 0xc6a2f7cab90635) (w 0x11cc1d945f593fe 0x17fe2398b768767 0xc6a1c8c3910635 0x9e418d4605919e)) (q (w 0x183e23989d484f3 0xc6a0f1c1e30635 0xa418d45598ab2 0x6860d0831a8053) (w 0x94210ec4730439 0x282418d425188e6 0x1ae035831a8c3b 0x46a2c3c5870635))))) (q (q (q (q (w 0x2f8c18d411b88e6 0xa7e14f831a8c43 0xc6a032c0650635 0x11cc153418d831a) (w 0xba623982e8854f 0x1c2218dc45300d1 0x116441344738c5e 0x103438945858b0a)) (q (w 0x60444a46278dfa 0xdd455a462b808e 0x255c186462f8302 0x1f7450f430d838a) (w 0x18fe1c6833f0a72 0x19c2167c2cf0de5 0x452321c66f089e 0x31c1ec464581ae))) (q (q (w 0x1c3431d40c791ea 0x198c22984610ce2 0x7b441046479196 0xdcc194866c8c9b) (w 0x115432184510c76 0xca41b9463b8ce2 0x2ea41c6811886e7 0x19fc29d86088233)) (q (w 0x5c2f586810d06 0x12d45ea45eb83aa 0xcfc48646558b56 0x1f2c376465785c2) (w 0x1a542d284ae8cbf 0x29fa257c7750dae 0xca418545a58532 0x18b4354835a8617)))) (q (q (q (w 0x19ce0a984530d92 0x19fe02c87b111d9 0xe8c33f815b105d 0x1b2a33fc3c10242) (w 0x114c2f886c91472 0x46a0a9c1530eee 0x1a362b3857f1002 0x14dc543895d0421)) (q (w 0x2afc0db868d0a5a 0x17a2108c033002e 0x10fc4758669121a 0x53c0bb82110cb6) (w 0x54c0d78105034a 0x5c1e083c5021a 0x4c409683c70066 0xb3431f41058242))) (q (q (w 0x19d42f485c30606 0x10fc47586630cd2 0x20fc1e38017021a 0x2ee20d2c3c50782) (w 0xcc33981af1112 0x22ec3834211907e 0x844384887d0ba6 0x4140d2868d0b52)) (q (w 0x5c1e083c507de 0x4c409683c70066 0x19fc281867f0242 0xce45178618820b) (w 0xf0409883c7020a 0x84633f8502820b 0x173436c81510dad 0x118422a86c90d96)))))) (q (q (q (q (q (w 0x41402c8211034a 0xfbc09681310cfe 0xcc00b83c1078a 0xba436b4105878e) (w 0x69654b801882a3 0x8461e3837508dd 0xbec0be8adf0ba5 0xa143bb82ed0446)) (q (w 0x9840f68175080a 0x1c340ad81ab0c32 0x4140d285031466 0xf041e38033002e) (w 0x14430642118422 0x88e23086c90dae 0x140c00b847b0a42 0xf140d2821100b2))) (q (q (w 0x4141e380330782 0x16454b8968834b 0x41415784790492 0x11e40a94211834a) (w 0x5c1038619055e 0xf0404a806f0066 0x84405a83c5078e 0x194204ac105034a)) (q (w 0x25413081b10356 0x1c343454095820a 0x171400c82d1020b 0x54e1e0867d0d06) (w 0xdc4048809911c5 0xb843a887a916fe 0x18dc3c1870f0a7a 0x157419f833b0fb6)))) (q (q (q (w 0x15720d2c3c1078e 0x2540d286a5067e 0x114c3868702834b 0xf0400c81a50423) (w 0x162c0f681ff0416 0xe2c10841a5878e 0x6961e08019034a 0xba6229870d0e51)) (q (w 0x6961e08019034a 0xc0e229870d0de9 0xf0400c83c5034a 0xdc63cf8132834b) (w 0xdc436b89771105 0x198c36c84ad045a 0x69436486cb0d2a 0x2541e083c503fe))) (q (q (w 0x176a0d2c3c70b16 0x1574229861912ee 0x174c2e685d10716 0xf040d285c70bc2) (w 0xf1c2c58095078a 0x295c2ed415382a6 0x696230845300b2 0x14021b8c1530416)) (q (w 0xadc5088b0f085a 0x4446680be887f 0xe42028049024e 0x5d40958273034e) (w 0xf1c12182b702da 0x25421f83c10032 0xe60b883c10032 0x2fe0a98371034a))))) (q (q (q (q (w 0x2fc2e6820b0071 0x5fc1ba403982a6 0x2fe0b882b71422 0x176a0a9c3c10032) (w 0x2fc2e0845501a6 0xe601c815302e2 0x18620a9c38b0ab9 0x176c0a9833910b2)) (q (w 0x17442e985e105a2 0x10544a441a58b9e 0xdc620a84c08487 0x12dc3c883b31181) (w 0x17342e983710562 0x168452388b68563 0x15bc1ba842d06c6 0xf1c280835d04fe))) (q (q (w 0x15142a4889e86bb 0xf3c04085831372 0x104446043638ea6 0xd8c1c284dd06ba) (w 0x172c2e982b10c32 0x17340d285cf0ba2 0xf1c1e08039012a 0x152424842b1878a)) (q (w 0xa244dc874911c6 0x18fc04080570afa 0x2af448083cf1282 0x17542df86190bbe) (w 0x174c1c685cf05c2 0x15e424684f480af 0x10541e784bd0f22 0xe3402b824306e2)))) (q (q (q (w 0x694158823f0b76 0x17342e885cf05c2 0xf141e083c70ba6 0x6202bc039012a) (w 0xf041d183c10e1a 0x244499405780ae 0x165c19185510132 0x14d415482cd0ace)) (q (w 0xb8410b850f0a6e 0x2a543764091836e 0x24204cc3c1078a 0x19a432f809188b2) (w 0x18cc35986cb0d06 0x6dc115865c834b 0x15cc2798217042a 0x17f2068c0d110ce))) (q (q (w 0x8562f884530e1a 0x34433e84530209 0x5dc2c582e1042a 0xf141f78177034a) (w 0xe41e08019073a 0x15c2c58099012a 0x4ac082c3c7016a 0xf0400c8121112a)) (q (w 0x1b2c1088018842b 0x62144c3c10487 0xbca154c3c1112a 0x26c03c80730182) (w 0x2ad2039c3c7078a 0x124023819d07ce 0x1cc44a80c1878e 0x641ce81c7042a))))))) (q (q (q (q (w 0x2d401c80570782 0x1cc09282a880e7 0x15c44338a7480e7 0x2ad41ed85510b32) (w 0xf1407a82a9033a 0x26417083c10032 0xf1c05a80570b16 0x30207ac289042a)) (q (w 0xf0400c8127017a 0x37606e889c8183 0x114c3258467061d 0x100421084330582) (w 0xcfc1ed8bd50dae 0x159c2ca8a1d0aa2 0x15ac2968529050a 0x374094808103ba))) (q (q (w 0x6a4016814f02ce 0x6dc07a80730182 0xe41e08019078a 0x15c2c5809905c2) (w 0xa2410a83c7016a 0xf0400c839d1476 0x2a9414480b50072 0x1ce05a80570512)) (q (w 0x30640f862f0021 0xf0405a8057157d 0x287c15a847c81bb 0x85c27985690b36) (w 0xb8419c8027036e 0xe7409480c9018a 0x2d402b858b0072 0x6640bb8099078e)))) (w 0x3d61e080190336 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1338782651207984607975840436797446),(10,2454424128106880927353192260534297),(11,14362787926),(12,15033811097),(14,2072801),(19,14564114486),(20,1761394),(22,716158662683549838),(24,19109802617489906538005272892369387551),(25,1581239),(26,1134992873239355453),(28,1040433229419405336),(29,1058470171877269679),(31,74961296887361751136976946),(38,11678236815),(39,1062978719844090060),(40,1135043453391888462),(41,2028471240184499819158772492877830),(43,1040434328931033112),(44,1425454),(45,1121499123901980838),(46,247616118444883903609112182790),(47,396364601266266134),(48,9150296712869919252510),(50,1013415479879106674),(51,1080966727188471920),(52,16107970638),(53,8338910223695779127410),(55,139102583791803),(56,1099002566376079474),(57,8523192992657017348211),(58,16913350780),(63,121506505072786),(70,477898052143236709364611104790),(71,2040041),(72,156546838286492650248389681054937531039770),(73,1425487),(74,127006546321523),(76,1302618),(79,7969961801733878522003),(83,131957100331066),(84,1761310),(85,64986920965243517535568010),(86,16712081454),(87,414381198799003674),(88,414381198799003677),(92,1121519465470361679),(93,710612342524821478048868286486),(94,6789122481387425939603),(95,1040434330676355187),(96,571992982138325702268129689715),(99,557134680053386920694725681293),(101,15571148995),(103,1058448728715903022),(104,3894673288835616991961473981169693),(105,16175128752),(110,1040418935365591098),(113,138553901154351),(114,1022419930287661190),(117,58639802157850232190361751),(118,1058448728715944075),(120,986391134678147211),(121,1139543212648046767),(122,4685674900904925355334577070956603),(124,14429905049),(125,9298140900127324626975),(126,10551947467966604615705),(127,100611824025647),(128,9187311815254338101326),(129,28789956634),(130,8523165965011737845875),(133,1058466322579603590),(135,235849203834909),(136,129205704024239),(140,1053962170041901149),(141,56829040619362911808916063675453464631),(142,75264635291046463315312792),(151,9187577556224219463794),(153,916113412467674390415538610231),(154,16175128743),(160,1022419382344015987),(161,11437526291493953937430),(162,1425515),(163,32040223802814887383883786),(165,127005875183766),(166,9150449853955188408377),(168,623996738956549883844738269240),(169,37783175050993312446734415),(170,1751956333227466758),(174,136901748514951),(176,9298226493270062104711),(188,132504104591520),(189,819718359335002163),(190,8855256894083166822423),(193,8855446079355061403737),(195,4243016880121228550166),(196,3793263719720637203357147699863577),(198,16107987058),(199,131956428505135),(202,1121523313359126711),(203,539806541559686229030786383986),(208,8671010165468115255410),(210,304929225997024845826581029802944645226538),(220,6789226075717821235231),(221,11289920815357093109778),(223,102816619585650),(224,824254950485975175),(225,72846525446946367144100034),(228,8153870753229648945174),(229,102266595065971),(230,86446830142529673938944026),(232,14020966716625669070901),(239,11807051246234491912304),(240,8855419042361449373723),(241,842273745229897842),(245,16376160370),(247,136904701427887),(252,12618117929805699014681),(253,1917102),(254,132506655146159),(258,963870379506655255),(260,16712016046),(264,1040454670969733199),(266,1040420035280183411),(268,1062978719843836079),(269,34760233285634434651316255),(270,6937198168602709920719459677266008),(271,4464634536726975143992),(272,37782289463144991978414102),(273,623996741243946143484949684249),(280,131956630470770),(282,1121528812058198169),(283,828746454143238233),(286,132506252222617),(289,127008626647136),(292,1966127),(294,2398346976348290105366),(296,6863013050369298194547),(299,1116992773347090489),(300,1917103),(302,1013393482733314071),(303,1117021912754937976),(305,80273610948675),(306,105565397712942),(308,102816082550923),(309,15705358563),(314,1805998431794724930),(316,6936818045460558168178),(323,842266599142613106),(325,1468229558850871302),(327,963870386419859479),(328,37783396443450693088903193),(329,931007081019835655304376189044),(330,117661167575174),(331,436896997912600601),(334,1292580927314640918),(335,1058472917770231922),(336,12618009843414642122777),(337,15436873807),(338,1062978720179241074),(339,5111781304270628294481474390442040),(341,103670001262959567227592760),(343,234),(345,119860459298954),(347,15503999161),(348,623988277804297944960393756820),(350,138554572243023),(351,1139543212648005749),(352,129207784546474),(353,136904835448911),(354,15033663516),(356,837770147884556403),(359,131957100593242),(364,562985691508891670),(367,106114617417881),(370,131957099724879),(371,12470512453668838203410),(372,1135034111435440207),(373,9150422813659485626426),(374,131956429209654),(375,1589839392301080632),(376,134155586912370),(378,981902380739747986),(379,963886882650996851),(380,106115422724249),(381,284752808613717738307371589657),(382,10551947470167238500377),(383,8486511163792654278743),(384,869298093987963033),(385,1040451372434800719),(386,309521584070549423609117614102),(388,136904903041251),(389,8670992131822111547446),(390,4746623653796013662932944276308082),(393,1058452027854938254),(395,127008761045162),(397,16107970673),(398,134154512908402),(402,235848935399449),(404,129208120270962),(406,391858252256043039),(407,76473745654670719161221198),(408,981886983951990811),(409,1040455772025577647),(410,12282372246),(411,1008911881928704047),(414,1135039612953878729),(418,1040455771018903687),(420,9150666030035837517881),(421,70125962426643834552836167),(422,15704997946),(423,1058470171877130378),(424,16712081624),(426,7158178969948368552070),(427,37783175050993310567456799),(429,19109721485375914416294164928947306530),(431,52896629566752368890437658),(432,7158178972145177116786),(438,8043645190834743615543),(440,136904701575352),(441,76171182131349937167130738),(442,15705333875),(443,14698266777),(444,1139543212648317146),(445,1121496924475826326),(446,37783174906860530037088278),(447,837756402579128347),(456,6899906522572792053874),(459,3247018813573252202518),(460,124808731189362),(461,128653061644312),(462,8523224525002308313241),(463,226507516026905),(464,76473745632143924662911090),(465,1966304),(467,16175128622),(469,864776895597092923),(471,76473228934141082649092253),(472,16174686254),(475,12765664862997775466522),(476,15705309280),(477,15503769777),(488,292764214429425686),(489,1085497817961980074),(490,1085496718047707311),(491,139104933027954),(494,1058442130840871051),(495,136905641074802),(496,6040436766),(497,15436898419),(498,9298280537014675341427),(499,124804368777350),(500,206716307021912),(502,6510297118),(504,76171477279255118197964914),(507,1058473471284658290),(511,128104850079910),(517,197919610052710),(519,1058467422225785007),(523,1292583126337929242),(524,896264710197075993),(526,8855274888140710928435),(529,238050106138649),(531,15705227350),(532,16980517099),(533,8892389116999288578214),(538,828762947421626482),(539,16107651130),(540,581900129672843494267743715462),(542,1139547610426065079),(547,9335174030110165246157),(548,396364601266266137),(557,824242854582894622),(566,127005874454574),(569,9298276029012705771609),(575,1085494516138827951),(576,80273610948643),(577,76171514199764863985320051),(578,1062978720179503218),(579,14630469679),(580,124259378307186),(581,6863013045421294633075),(585,76171182131349938308202610),(586,1558361479949549659),(587,13724918087124272185396),(588,7626493056676983223126425174900802),(589,6899902034917157068915),(590,559615093345517799776568885302),(591,8301904116418267545624),(592,9298276030114566692978),(593,1135009371148263485),(594,1135043460707270770),(595,100617059221646),(598,1135026959375114318),(599,74960485185550224135405628),(601,8671014676764995158130),(605,1058472919313989746),(607,76473745587107379573063794),(609,9298239943588489093232),(611,563009333223759931),(613,35737819144217),(616,14315123814493904920642),(617,1017933926738837618),(618,842274297670066290),(619,136905372786883),(621,1116976276981882958),(624,14351864145614343323654),(625,842274297670320242),(626,9187527987483609186358),(627,282280554242613596177798807570),(628,4612122900030191558685),(629,562985691508981786),(630,138555109695602),(631,3449143),(632,3514655),(633,3547451),(638,3449113),(639,3547417),(641,1135044010798751859),(642,3383583),(645,4612231017210325770269),(646,3547423),(647,284753715308100463677694885914),(648,1769969634775760962),(649,1747451636638908482),(650,1040455773099253926),(651,1139547609419415666),(652,1058470169058599051),(653,1013430876934217881),(654,1098993770350174322),(655,10604404879),(657,3186995),(658,1040432681274704047),(659,2892087),(661,1139547610493157490),(663,3547447),(664,136905372663991),(665,3416379),(668,1585333595798208599),(669,29319808829440772280672285),(671,1032495794575179479632694444058),(674,3547457),(675,3187015),(676,1116998272919207993),(677,1824012830304206914),(678,711649014735487006),(679,1035908187906162790),(681,129205167054990),(683,626472924366164548418442690754),(684,139104932790386),(685,1008925627905581208),(686,4243165518152600313935),(688,9150593972441799458873),(690,1445722007349723223),(694,1058472919582457970),(695,1044962122311319752),(698,1121525515335098482),(699,702641815480746012),(703,3514721),(704,111834013960417611940257874),(706,128652659474566),(707,8671010163816297185394),(708,562999985562935327),(709,14362820694),(711,8670960626972128403595),(712,6040502350),(713,1135031908989550671),(714,3416435),(719,626472923849610675058424086642),(720,846779546498056307),(722,127008157278374),(723,69823509818040105039192202),(726,1585403418477600860),(727,1139547607271792754),(728,75264192524140601371189414),(729,4612208489316584456252),(730,708177872841491411419981119575),(732,1544765462205054998),(740,837770698043023475),(750,1017933924591100018),(755,106114684543129),(757,4543799557759496850596632258363447),(758,107214867447922),(759,1058473471284396146),(761,9150296712868308394014),(762,846779546565034098),(764,1085474175173714095),(767,1135044010865786995),(769,9187564044325288198234),(770,102816619348082),(775,6899902032168378056819),(777,10604134430),(780,1117015867252736089),(782,8670956105778502656114),(784,1139547607271874674),(787,16712024297),(789,129204361617547),(797,9298239979876734877750),(798,227052842377241),(801,131957100298294),(802,157236269932555),(803,1490998),(806,101709187899414),(807,76473450479681262095704120),(809,12618009843415447429145),(810,15939103901042480971832),(811,36574249231378683204689949),(812,711631420401696798),(818,1139547611097399374),(829,837749804301860922),(854,35738087579677),(862,12765664863547799822362),(879,117570471175457090184601610),(883,1121502972125511855),(885,8892393559568301957176),(894,1966314),(898,16712081583),(902,16175128751),(905,1917158),(910,8117553796212875288733),(919,136355549806712),(921,16108011694),(924,3247018808625449877526),(925,157784281145373),(926,414381198799233055),(927,1288079525166702614),(928,86447346669393529881427990),(929,29058670648),(932,3449209),(933,544997683224911928),(934,824242854582894678),(936,3383607),(937,34760196396652087829258262),(938,4464634536726975152184),(939,3579078226246335963158),(941,4464580488031405129753),(942,86445059002895919177457742),(944,10552240255272455757852),(945,15839617219),(946,129361814882671981649944602),(947,309521584070549424160954171448),(948,1058448728514674830),(949,828762948495417479),(950,127005875183763),(951,8855419025868775497821),(952,10551947485560669921311),(953,9335110967619747274927),(954,1116998272918601785),(955,131956429242426),(956,9335137998015013798062),(957,16108044518),(958,157236270161951),(960,11437526296992653131814),(963,2629947),(965,4611978784842518511658),(968,1044962122311344342),(969,1139543212648317130),(970,35738154688534),(973,1139513522008596634),(974,963850593868234838),(977,12027750056905220087814),(978,4612208489316584267836),(979,15533243974338782887992),(980,3383643),(984,16980484143),(985,981864992377716826),(986,292764215704543257),(987,1134987379708313724),(988,1008886590141939808),(990,36574286156372784414244886),(991,4464634531777360658488),(992,15237447501882203758617),(994,102815746965565),(995,16107970607),(996,3449175),(998,3579060201952221806617),(999,3383639),(1000,3088727),(1001,806192165813674015),(1002,819735405792378934),(1007,3416445),(1008,16107421726),(1010,136903694680231),(1015,1058448728581857446),(1019,3416411),(1021,1062978719373934731),(1024,12987642871347533324375),(1027,132506654916783),(1028,396364600662286361),(1029,16108011715),(1030,131957100101662),(1033,15436333086),(1034,15704768542),(1038,12886327360),(1039,15503745190),(1040,35737886253078),(1041,136904835317790),(1042,15436791894),(1043,80273610948686),(1046,1441218405574606903),(1049,16108011567),(1051,16108044462),(1052,963853889651286094),(1054,10552618560941367943223),(1055,1135030266030686301),(1058,3383667),(1060,4612208486566060326968),(1063,132506721984687),(1067,13872496542762679066649),(1068,1121528813870317752),(1070,8265123232005697019962),(1073,16175128769),(1074,13651153631026661179442),(1076,175930249584699),(1077,1139544860908806301),(1078,8633913992245169733770),(1079,15033688150),(1080,1013431425616593053),(1081,1396214294534086678),(1082,6863008486290155315225),(1084,3121467),(1085,129207784136843),(1088,10552519480646496935958),(1089,1966177),(1092,1058448728581857422),(1095,2066283061724846440470),(1096,36574249060222102396944409),(1098,11745443982),(1099,11585073225236054728730),(1105,7896044216647773003834),(1111,7084252354570109820987),(1112,8855419025868774957083),(1116,13872496542762007986201),(1117,113643639274792352479641625),(1118,1884207),(1119,12282175623),(1122,120402966142999),(1125,15436529718),(1131,16712106200),(1133,1288077324264357913),(1143,136905372786864),(1146,1013429226861772953),(1147,4464521929141889785881),(1150,1288061931101593622),(1151,12765709902292852490266),(1152,3579082731499056414746),(1154,136902151102624),(1157,15503999174),(1159,23018594326),(1160,396364601467592726),(1161,3247018808627060531226),(1163,128657490919471),(1164,252231819058208793),(1166,4612208495364301086808),(1168,15637799054),(1169,131956832206944),(1172,1288077325875011610),(1173,4612122915974116999197),(1174,1121530462130856089),(1175,307044495029306091031446962228),(1180,136904701657304),(1183,1884334),(1184,3579082731499056414794),(1187,986394433817034909),(1189,157234122448925),(1197,129758144512075),(1201,103366643630131),(1205,132503433502859),(1207,1292661194280861752),(1210,391843957598208031),(1212,128657893761120),(1214,1022417731398590602),(1217,12765709898993713274909),(1219,35737886253082),(1220,8892393559566422908984),(1230,391848905467682847),(1231,66195846802871445708161179),(1232,544983389170819097),(1245,113652309244507547402813528),(1246,1085496717980950733),(1248,4612208489316651565116),(1250,4464548965583463874585),(1251,127008761258150),(1253,157236001693727),(1254,1966310),(1255,1585335794821431325),(1262,1121515617918664857),(1263,16175136935),(1264,1121502421899804825),(1267,132506923630797),(1268,14698332214),(1270,15436873824),(1273,16712106225),(1274,136904768684215),(1275,136904701575351),(1276,23689961528),(1278,16913318012),(1281,128658297274458),(1285,9335137998014409965762),(1286,8634116660276856488111),(1288,127005405601962),(1290,136904768684185),(1294,12618090910408166268950),(1295,12618090910408166268998),(1296,37783396492985339442855992),(1298,4243161012903637934105),(1299,544971291120312342),(1300,544983388029968409),(1301,27808651527886044909617183),(1303,136904701575361),(1304,8486484127351483146333),(1306,85767947010076),(1307,1425521),(1309,12214607926),(1310,15033876534),(1311,15704965174),(1312,4612122917624928018491),(1314,1058449279075868826),(1317,11584825526706189361181),(1318,1058448728716075162),(1320,131951194357894),(1323,1139543209359646895),(1326,37783211944481459865657403),(1328,1585335794821455960),(1329,75264524660127665011499202),(1330,127558852821167),(1331,14362001455),(1333,571996609764109550677930729494),(1338,10469777436),(1339,1040432681274695830),(1340,138554573168861),(1341,8670987639222433071242),(1344,1085489020795371696),(1350,1414234198319259698),(1352,136905372827849),(1353,16107962480),(1355,106114617442457),(1358,131956831944768),(1359,12617969311018801094687),(1361,1053944579198673062),(1362,12483043386),(1366,824256600088977543),(1373,12416573610),(1374,34760196392146838866862102),(1381,1058470171944280203),(1382,126458468352090),(1384,1139543212648366256),(1386,16913268860),(1388,6494042131852153766027),(1390,14630527066),(1392,129205167136943),(1393,132503433502890),(1396,15033630744),(1397,15436824666),(1398,123155503505432),(1399,8670987648018593210506),(1400,1058470170803527855),(1401,15436611648),(1403,16107913306),(1404,1966239),(1407,96768768532615),(1408,15436562490),(1411,128658296782878),(1415,128655344214191),(1419,16644882552),(1421,16712081584),(1422,16175136943),(1424,101716570980494),(1430,8043744303020015943879),(1437,139104396075184),(1447,136902151209135),(1449,8670843516337842946223),(1450,16108044367),(1452,123155906158622),(1456,101167351849095),(1459,106115422732318),(1462,1040432681274720431),(1465,3394610782212584628246),(1466,571996609764109550677863374870),(1469,1013416031379914905),(1471,11437499272096421175318),(1473,100617059246230),(1475,15705358383),(1478,460559638038467831074751201311),(1479,16712081601),(1483,96768767647783),(1488,7896044219949998620695),(1489,963870386016215063),(1492,15705260122),(1493,15033172015),(1494,15033811040),(1496,126458467663951),(1500,16175153345),(1501,1916975),(1505,9298276025712023183453),(1507,136905372786863),(1509,11806479223652350386231),(1511,837770698042949747),(1512,83017490464799),(1514,16644915320),(1515,1040455773099180175),(1516,15705047104),(1526,10552402388157576249399),(1528,16912449583),(1533,13651113095329869389874),(1534,238050106335263),(1535,8523413693229625106566),(1538,101709187899418)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084432 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d404d80a10181 0xf1c039819901ba 0x1ce10a83c10032 0x1cc093815b034d) (w 0x2f5204dc3c10032 0x312050c3b9067e 0x26c05a8039042a 0x59c03981a68183)) (q (w 0x98c04840dd8092 0x3d633d88270902 0x99c2f885e50121 0x246170850f01a2) (w 0x694048885d1201 0x32401e80f501b6 0x2f201ec17705c2 0x41456c83e70256))) (q (q (w 0x1cc094819f17ae 0xf141f7803d042a 0xf1c02b858b012a 0x9c19c809b0132) (w 0xf0400c839d0182 0x6406e80b50072 0x23bc1b440398782 0xe40398a10807b)) (q (w 0x1b2a01cc3c10032 0xcdc23640579072 0x2461e0886e80e7 0x2661e080d30745) (w 0x69c0bf837517ad 0x10a4256409b8346 0x2eec31686a906b6 0x2eac1f683ef08c2)))) (q (q (q (w 0x30423080568183 0x4340c981b30122 0x25401c83c5078e 0x2be201cc0990782) (w 0x26401c8059035a 0x2465e187068073 0xf9204ac11116a5 0x1a9a04cc27f0826)) (q (w 0x1af2060c4a3115e 0x159441640d1871e 0x36e11689c481a7 0x37618f87d10969) (w 0x3d639f80d9082d 0x30606084a30cf1 0x199c34c836d1041 0x4a60458142820b))) (q (q (w 0x50e0968b0f04c1 0x14e15d8053016d 0x1640a2845f0cb1 0x66e5ac83e082cf) (w 0x1aa4230870d0c81 0x4d609a85ee833b 0x1aa20cfc7cf073d 0x6760ce86b908ba)) (q (w 0xc5a0d2c2d50d51 0x1afa0d9c32902fe 0x292a0cec19d034a 0x3bc00841a58456) (w 0x58c56581110872 0x1c24037869a81df 0x12ec0b783f6838f 0x7449c83f0842b))))) (q (q (q (q (w 0xa34159800b05ea 0xb040d0856d0506 0x8ae10a826d0652 0xa940b080290529) (w 0x8ac13f82150582 0x2cb20b0c01d0652 0x12dc259422b864e 0x8ac17883f1077e)) (q (w 0x8ae00e82150652 0x8ac130c3291271 0xfc42d384a48457 0xca4027827d0456) (w 0x1214020801d042a 0xa04027404182c2 0x12ca020c3290082 0x124c13f80290822))) (q (q (w 0x104217801d0502 0xa4596404f82c2 0x7410a822b07e2 0x277c249404f809e) (w 0xca413e89c70536 0x104217801d042a 0x2bca020c04f02c2 0x8042ff404f80e6)) (q (w 0xa41e44161882a 0x8ae033868a842b 0x7a412980eb0f89 0x14140f6853d03ca) (w 0x11b40bf8115130e 0x3ae0b2881f0326 0x78433880970119 0x1043f0801708a6)))) (q (q (q (w 0xef41e083bf00d2 0x7964e6820d0066 0x53c12d8a8d0345 0x13bc5bf81dd03da) (w 0x45c28385090a66 0xcc2298671036e 0x4dc3b780ae83d3 0xf0c4f081e10dea)) (q (w 0x25c042858b0bb6 0x4de01984530ce2 0x1c0c09b81e90ae9 0x7944e6820d08a6) (w 0x15d44e641378fc2 0x96c120850283cb 0x794046837f040e 0xcc4e681370cc6))) (q (q (w 0x15d402c408d841a 0x114412482cf0de2 0xd4209bc4630dea 0x4d20f2c41b14c6) (w 0x192456689170836 0x1bd438281370dea 0x107c4384135826e 0x1941b284c107b2)) (q (w 0xc3209bc20b0782 0x5641aa80110302 0xa40d38895005a 0xae4163810683d3) (w 0x6b41d14263848a 0xa1c00842678032 0x9f60bf8049024a 0x31213fc1111112)))))) (q (q (q (q (q (w 0xe8a062c1270242 0x1b02133c2671636 0x19409c813708a6 0x1304034817316f6) (w 0x99c1e0836506a2 0x16c420240658416 0x4de20a820102be 0x99e45e83b11399)) (q (w 0x2b645e80ad1399 0x20ca140c2af0082 0x156c22687630342 0xa40328281171e) (w 0xa0c51788328507 0x8c42cf4283971e 0x2e3c10381930506 0x8c601480650502))) (q (q (w 0x16426c842d0345 0x167c2d78621023a 0x476014820707ae 0x2414123812d0429) (w 0xa0408e8059169e 0x4fa08ec23100ca 0x4742a9823b0242 0x8c402c8905169e)) (q (w 0x1bf208ec28100ca 0x14aa08ec11d171e 0x155a090c59f0612 0x16941b5831113e6) (w 0xf5c0f585590ab6 0x194140812102da 0x122425f41218052 0x484135412d8052)))) (q (q (q (w 0x2732090c559025a 0x484505812d8342 0x15641eb855b03d6 0x48614080650052) (w 0x156c25c81eb0259 0x4b601480650502 0x11ac21681a3127d 0x156c09781a1025a)) (q (w 0x5d401480650502 0x12e40f5817102da 0x7bc41b412d855e 0x684056412f8ef6) (w 0x9dc5488299025e 0xf7c264836b0876 0x4fe014855b091a 0x1f7c09f808f0979))) (q (q (w 0xce41c58a610af6 0x4d40328281025a 0x1643828702811f 0x4fe37f845f08a2) (w 0x1c0c0b6c1ef146d 0xf7c1b58a910532 0x10540d084bd0896 0x156c04786b5027e)) (q (w 0x1941408121025a 0x5b4394408f8052 0xf7c1b58a910532 0x10540d084bd0896) (w 0x23c36280290ab6 0x1941408121025a 0x1643828728825b 0x4b438d845f08a2))))) (q (q (q (q (w 0x1ca2047c121011e 0x117c22880590bf2 0x3b4135412d8d8a 0x4fe03581bf032e) (w 0x804090812d0e35 0x23c0148137011e 0x5b60148136825b 0x4fa0cbc2810429)) (q (w 0xe8a09fc4350052 0x131c34141a18502 0x42441f84a31382 0x10ec091811f066e) (w 0x17e4548833500b2 0x1f413b81a108e2 0x12341ef836b076a 0x10d40968339097a))) (q (q (w 0x5b40cb813f048a 0xa403282810ab6 0x474090808f0402 0x1f420d83a280fb) (w 0x1b9c104407d8502 0x14c426081731016 0x23e03e820113ee 0x113c38d85750e45)) (q (w 0x1ca422a805908a2 0x95443a85c4823f 0x29842c185451482 0x1a742ba869e8247) (w 0x114422a80590246 0x15d437f4123889e 0x16422784510e02 0x47c091818f025b)))) (q (q (q (w 0x171c11687a48247 0x5b600b88a30682 0x48c0b684550259 0x1a2a091c029023e) (w 0x60c38186a114ba 0xd44014811f0246 0x1c8a08fc8d7091a 0x1144227871b06e6)) (q (w 0xd44394845500b2 0x48403e808f023e 0x4d40328281023a 0xb8c0a484e68247) (w 0x22c0f8865303b2 0x98454e412d8466 0xa84142812f025a 0x15e429787cf0c76))) (q (q (w 0x16cc1f581910b06 0x12341a0891d14c2 0x834014801711ae 0x175c1b98058825b) (w 0x17642ed845108aa 0xd4409685db089e 0x48403e808f023e 0x48c0328281023a)) (q (w 0xffc2604123826a 0x4b6570817f0fca 0x1c0c22a805912f2 0x23c08f812306a2) (w 0xa0408e812100fa 0x24ba032c13500ca 0x1f60ce8389070e 0xf3c05b808f83a6))))))) (q (q (q (q (q (q (w 0x1c4438484730526 0x267205ac4ab016a 0x8444f6411d83e2 0x27b208fc2d30782) (w 0x47c04941218072 0x48e1e28064823f 0xcfc36b820b00ad 0xf1c00b83c10d96)) (q (w 0x4bc0628920825f 0x6419f86d7142a 0xce408f80570d96 0x3161e380170782) (w 0x8e42fd80df0399 0x32447f853f084a 0x14342bd838b0052 0x37e2bc87a90b06))) (q (q (w 0x51423f81ed0e85 0x1472053c0a70d12 0x123405385f5092a 0x133c2648225045a) (w 0x1f7c2bc87a90b06 0x2db40fd411f8af6 0x17d4112824f03da 0x160c2a281bf01be)) (q (w 0xf2c0198073023e 0x21a405340df8716 0xf2c019807301be 0x1862053c5830a8a) (w 0xa405383cf00ca 0xa61c583cb06de 0x27b2053c2ff0dc1 0xe8a06fc3bd0486)))) (q (q (q (w 0xb4c06f411f877a 0xeac0878764825f 0x25c33180330d2a 0xf841e1858b0102) (w 0xdfc2f8867d06de 0x10a4389410f878a 0x11d41128212826b 0x424682e709ba)) (q (w 0x4d41f7828b1376 0x14442c6855f0aaa 0xe141c9854b04ea 0x15e418f88010a72) (w 0x141429987490f92 0x44c39c85070a12 0x47c23182d7021e 0x19f41b783e10d9a))) (q (q (w 0xcfc1e2837f0be2 0x162c06f812f0dae 0x1a52000c19d0786 0xdec01981b5034a) (w 0x23f449480810cc6 0x125a087c50d09e6 0x12340e7892d02f6 0x167411784cd09d2)) (q (w 0xf34332854b15aa 0x1b3425583390676 0x277208fc19d05ae 0x1b641c28665088e) (w 0x17c408f89cf079e 0x160c2db83a30d56 0x19f42f8837f021e 0xf0c2c5836f07c2))))) (q (q (q (q (w 0x406f83bd078a 0x1d8451a4001825e 0x45c4a58ba081bf 0x37e3ae80df16b2) (w 0x41e1858b06de 0x1a6a087c3c5077a 0xb4c341873b0172 0x1a5205cc3bd021e)) (q (w 0x19f4441873b171e 0x43c1de80b90d96 0xe5a05cc3bd058a 0x1b2c34185f7019a) (w 0x1e8a087c58b010e 0x4a40fa86550036 0x151c01986630852 0x1ce4289869509de))) (q (q (w 0xe4c39d85090a1a 0x19f41bf875d0dae 0x200453a82d70d9a 0xe8c08782d30b5a) (w 0x162c1b7819b010e 0x405c8619078a 0x2e60ce83c3077a 0xdbc2c1850d01bd)) (q (w 0xef400083c50b16 0x2e457440df8786 0x2e600083bd01be 0x37e577887b0935) (w 0x8044fa816f00b5 0x1c4c06f8058821f 0x157208fc3e308c2 0xe2c1e386e1018a)))) (q (q (q (w 0x1c4c4e6837913fa 0x186a097c6f107c6 0x27f41c5812f0e7a 0x273408f868706f2) (w 0x4be37883e30e26 0x127426985dd0f39 0x14f40ef413586c2 0x187c12581150a0a)) (q (w 0x5b61de8a928293 0x1c0c37282970bb5 0x2d5423080ce82df 0x25c11b8910819f) (w 0x63e35685fc82f7 0x6460f8808506f9 0x5be30f816f0da5 0x1c0c0cbc0410df9))) (q (q (w 0x66e4e6816d1106 0x68644183c10e05 0x5b40cbc1971399 0x7360fb8986834b) (w 0x4ec35083d10bb5 0x1dc434541d384ba 0x162430f41df8dea 0x1a2c0b686f50342)) (q (w 0x1a20f7c0330d42 0x7bc07081bd019e 0x6f600e8728819f 0xd2425840cf819e) (w 0x7408484c30476 0x14342d181df01c2 0xb8454f85690f9e 0x23d43728727075a)))))) (q (q (q (q (q (w 0x3c19c835306ca 0x68430f816d0dea 0x1e40d280cf0ce2 0x154c02c40e18272) (w 0x68417284610a3e 0x7220efc0690213 0x25c37a81a505c2 0x77c34580cf0ce2)) (q (w 0xf640b681a10c3e 0x1b920e4c0e10272 0x4e407081c9013e 0x1a2c08486d2813f) (w 0x19c412e838516e6 0x68430f809f019e 0x6941df86e505c2 0x2892070c16d0dea))) (q (q (w 0x1b9407083d90672 0x6940b686f5077e 0x68430f809f0bb6 0x19c404f81d281c3) (w 0x68430f80e1019e 0x1bd406881bc813f 0x44c28387f70bfa 0x187c0b6809f1162)) (q (w 0xefc37240cf8342 0x342067c0cf01a3 0x68430f80cf012e 0x187c4588148819f) (w 0xcc350816d01a3 0x27c06786710342 0x1f204fc1a5003a 0x12c41e78a61039e)))) (q (q (q (w 0x142428287490af2 0x9d203ec113111e 0x6742a540cf833a 0x4260ce84e081c3) (w 0x1b7a089c19d0931 0x6740014149833a 0x5b60ce84d08007 0x1bf2029c19d00a5)) (q (w 0x1ca0cec9cd0366 0xf5413540738066 0x46e08d86dc8343 0x122a0d2c3030d91) (w 0x63c34541b382d2 0xa74494418f8d42 0xef456a41bd812e 0x14e0fa80528393))) (q (q (w 0x1d4250832901c5 0x2b8402c40e38d22 0x80403a869101c6 0x6fc11281b901c7) (w 0x6e610680330d4e 0x6fc26a827903cd 0x6e610681b901c6 0x724271815f027d)) (q (w 0x6e4312820d01c6 0x4fe020807481c7 0x5d420284711399 0x7c0108b6102e2) (w 0x2944d085e0803f 0x1cb409f81b305c2 0xef400e80070c4a 0x861df858b0782))))) (q (q (q (q (w 0x5a402c835f08d9 0x3ee07d881c827f 0xcc06c813f0326 0x4fe00f83bd003a) (w 0x116c03085f30f7d 0x184c116848f0366 0x8409f860b0c46 0xf0400380050066)) (q (w 0x2e32010c3bf0b16 0x10402c825105d6 0x162c1de834d08c2 0x84304867d077e) (w 0xef424340218782 0x1045e881b280c3 0x8b4030805910da 0x1bec34086990c2a))) (q (q (w 0x1401981690042 0xf041de801d000e 0x18645e8021803e 0x5dc57984eb13f9) (w 0x18402c81630352 0xef40198aeb01b2 0x204c010801f003a 0x8458080210782)) (q (w 0x6cc0208bba8043 0x1c2538059127e 0x1a2003c01f077a 0x94202840d0586) (w 0x248401080070046 0x8c012801f080a 0xb24140401f800e 0x24fc01083bd15fe)))) (q (q (q (w 0x11b2003c007003e 0xcc34a801f88c2 0x8e052814a8043 0x17340c4815d0dad) (w 0x8c5f884610c22 0x8400383c1003a 0xef424383bf14ce 0x1a4229822a8043)) (q (w 0x8402c809b035a 0x5a4003820d077e 0x138c0f18b208043 0x7ec010800702d2) (w 0x861de80210082 0x843894023917a 0x1da41f181e2804b 0x1640b1802515de))) (q (q (w 0xef400380210046 0x16ac45d4007800a 0x8a40a340218e86 0x14cc44b8217044e) (w 0x8e0db81150a0e 0x960ad81810345 0x8b43ca83c30409 0x5ea030c6710e52)) (q (w 0x2cc16d82f700f6 0xe941e18383002e 0x132c07385db00c2 0x2c002810b031e) (w 0x1a2c338861f0d42 0x140f08022800b 0x1a2c0e58b6d0ce2 0xac00584210e16)))))))) (q (q (q (q (q (q (q (w 0x5c430f86a10326 0x940b985ef07ba 0xdc307400582b6 0x17bc002876900ce) (w 0x2c0ad802502e6 0x11d448040058302 0x33c0dd80d70712 0x13dc27c85230212)) (q (w 0x4c02a830700ee 0x13ea005c1cf016e 0x215c0ed800b0c7a 0x246419285a90a5a) (w 0x1732005c347010a 0x86a011c6d703ea 0x42012c32907b6 0x69c016818102b2))) (q (q (w 0x42015c1ad112a 0x9b4203402d8bda 0x1b0c24784c8806f 0xe141d284830f6e) (w 0xef41c18a51007a 0x36406686b10aee 0x14cc3ef82170192 0x25c21d81dd0a52)) (q (w 0xe42c2854d0862 0x5dc01b814f0332 0x9ec138827707ce 0xb40db801104de) (w 0x75418c867b0faa 0xf653d818a806f 0x3642648879042d 0x1ee42a6843b0716)))) (q (q (q (w 0xefc1e384310f66 0x1b0c3db848f0786 0x161452884d70f26 0x6dc01e80370b16) (w 0x19ec13783e702ee 0xccc01e40378022 0x9b41f380370cc2 0x61201bc01104de)) (q (w 0xf9c01b802d0666 0x242a016c01104da 0xde008826d07ce 0xdc2a7845d104d) (w 0xf60c087fa806f 0x198a02ac41d0ce1 0x8540da81b70156 0x1861df83c70786))) (q (q (w 0xf0c10a84c50bfd 0x1a52033c3bf078e 0x1de11680d9015e 0x89412d8095086e) (w 0x1ee12480590dfa 0x25606f83fd0fdd 0x1ec04a8357086d 0x92402c852500ce)) (q (w 0xf0c10a88ef0dfa 0x19e05483bf078e 0x19e0338b1b1399 0x117437a88ef0de1) (w 0xf0c03386c908a6 0x17f41d781e080cf 0x114c05880af0e52 0x10dc1d785f080f7))))) (q (q (q (q (w 0x14342e682fd01fa 0xd6401383cf0b06 0x16437e80a90672 0xdc41e18af70492) (w 0x19c054807b0db2 0x92402c85250dfa 0x9e1e188ef15ee 0x3c088802d069d)) (q (w 0x9c1398009001a 0x23bc37e824900b2 0xde44e640278786 0x9c38983e313fa) (w 0xf1c1e1821500ce 0x28ac5754027877e 0x8b4424878b08ea 0x2bbc57981771602))) (q (q (w 0x27f428c8207069e 0x22f44e6837900b2 0xb60f6871307c6 0x854054802711de) (w 0x19e1e183bf078e 0x1a542e680610f69 0x60421b807b0cc6 0x28440ad8ae104e6)) (q (w 0xb410082b70416 0xf1c10a80a9004e 0xf0c57b86fd077e 0x81c033824900b2) (w 0x1dc1ab402d804e 0xb41038ae1086e 0x1bf41248af700b2 0xf0c10a802700ce)))) (q (q (q (w 0x9e05483bf078e 0x85c02a845300c1 0x1b9c3be85070a66 0x56c06581770302) (w 0xf1c10a84151422 0x36437e89cd077e 0x2a41e18af7086e 0x273437e8a1102fe)) (q (w 0x1561f1803a805b 0x1861ba8a650e25 0x12b44fe845d1461 0x1843868ad100cf) (w 0xf0c10a802d0836 0x9e01383bf078e 0xb612488ef1179 0x2bdc1c582bd0959))) (q (q (w 0xb4013805880ef 0xb644181ad004f 0x5c41dd832b10b1 0x9c0168059117a) (w 0x2f1c02c40279106 0x27b422984610e06 0x9e1df80270d96 0x118402c870d13d9)) (q (w 0xefc36584530e06 0x6b403dc883005b 0x118419881cc812b 0x224433140a5841a) (w 0x1b5c19880a500e6 0x6423088bd0b9a 0xf0c10a809500b2 0x9c05483bf078e)))))) (q (q (q (q (q (w 0x29407f4095841a 0x1b5c19888910cc6 0x16400c84610b9a 0x1732052c20d042a) (w 0xcc34a86d711ee 0x2a4013859101f2 0x283438940ab8632 0xde403380ae8163)) (q (w 0x11741f189cd0de2 0x149460280728197 0x85405580b10196 0xb404a80a5041a) (w 0xf0c1df80a9004e 0x1c3437840ab878e 0x3641988af708ba 0xb4052820d0156))) (q (q (w 0xf0c1df80a9004e 0x1c3409740ab878e 0xcc4058caf708ba 0x20b2065c20d01b2) (w 0xc02066c8970f0e 0x176c03b876f0482 0x2a8a03bc70d0d42 0x5240b640cf82b6)) (q (w 0x1c44278864501af 0x85a073c38b0c72 0x14b429b8781172e 0x1c2c31a80d681f3) (w 0x13c407386451676 0x7cc44780cf01f2 0x8340db889100ee 0x2bc22e812f08a6)))) (q (q (q (w 0x29405580cb0162 0x8540548027012a 0xb41e183bf078e 0x2be386867080ef) (w 0x2bc03b870d0e4d 0x2ac229845d025e 0x2a4013802d014a 0xf1c1e183bf042a)) (q (w 0x1a5408180f880ef 0x2be33181b70dae 0x68c0f6814f03ad 0x85c112817704b6) (w 0x6dc2968537112e 0x1dc33180af0206 0x25405280ab0196 0xefc1e383c3042a))) (q (q (w 0x1de01680270152 0x5fc37e841100c1 0x15438940619422 0xf0c10a805580c2) (w 0x1dc33e83bf078e 0x89412d869480c3 0xa9c2d981ed03ee 0x136c59d86d900a2)) (q (w 0x645dd82490b9a 0x164436b806100b2 0xf1c1e182150632 0x1860168027077e) (w 0x184230805500b1 0xf0c1df83c7042a 0x10dc3868b0080ab 0x184230805900aa))))) (q (q (q (q (w 0xb4c016405580ee 0x2560d6805480c3 0x1d5411282bf054d 0x173426d89c503ee) (w 0x25402c80191776 0xefc1e383c3042a 0x1a5401386d7005a 0xb444180610066)) (q (w 0x1ee04a807a814b 0x8c04287570015 0x1ec00c85cd09b6 0x18b436b80a50cc6) (w 0x2a41df80610d9a 0x2b7403b802d004e 0xec2011c3c3005a 0x9e3648af708c2))) (q (q (w 0x29142d080c901d5 0x1644e686fd02fe 0x1640d684df0f62 0x17c411f84df0f62) (w 0x9c1c68061095a 0x1545528023070a 0xf0c10a802d00ee 0x8e05483bf078e)) (q (w 0x58421e82010329 0x114c04f8a50804f 0x14bc439831c805b 0xf3c10f8583091a) (w 0xf3c293812880ab 0x50c5518119029e 0x552030c1af00de 0x12d4009816d07ea)))) (q (q (q (w 0x15e42d181290a72 0x7e42b487cf0a5e 0x15e44e7407783ea 0x99c1e9847080f7) (w 0x5fc10c8317139a 0x173451386d6810b 0x1b2c07f819306ee 0x3a44b14095877a)) (q (w 0x24ac33e85f112ea 0xef436581f106fa 0x27e01186c7010e 0x2024282807b0029) (w 0xfbc04a8663022e 0x1b2c36b833f0db2 0x8c3638087077a 0x6c40fb8694802b))) (q (q (w 0xf240208471060a 0x2eec12480150d92 0x1b1c043810d0db2 0xf9a00ac6d70046) (w 0x4e406380e50086 0x198c33e876d117e 0x10b42c485cd0be2 0x1b5c00a850b065a)) (q (w 0xa14201842b0d2a 0x7944f38059009a 0xeec0b5886302e2 0x1aac1578267035a) (w 0xf04308801d0db2 0x1b1c1de86c905c2 0x1a423484710046 0x1c4c19e856e802b))))))) (q (q (q (q (q (q (w 0x10e00e802306ea 0x60c02c870d014d 0x15c229846108ba 0xb340de404d8046) (w 0x1b5c17080d901ea 0xe9c37240578df2 0x1b1c412845308c2 0xe9c393407b8046)) (q (w 0x1b5c58b845308c2 0x16438685d6812b 0x114c230845d0bb6 0x2541a180a58b9a) (w 0xd440f0409580f6 0x29c05d88da814f 0x29e170808708a6 0x29c054c35100d1))) (q (q (w 0xd4457b40ab877a 0x27d2055c3bd0156 0x2aa057c3c11046 0x13419c80af021e) (w 0x2c02055c07b012a 0x2be06c81e1081a 0x141c16687f7076d 0xb8405788db037a)) (q (w 0x180c57b40af88a6 0x114c22e84e5015e 0x6f41fc8030815f 0xb840db88bd0d9e) (w 0x1b2433e8663081a 0x1084057833100d2 0xc61de83c10c4e 0x2be02c81a50de1)))) (q (q (q (w 0x54230845d014e 0x1f82018c3bd0062 0x2fc26040a786a2 0x118408f8059082a) (w 0xef41e080a70062 0x13404a807b0156 0x13404a80a90672 0x2f1c2eb40318672)) (q (w 0x118422e85db00b2 0x25401885cd08a6 0x256231831a8063 0x29e5ea8041162d) (w 0x2a621380411049 0x2a41a18281014d 0x1762053c023077a 0x117422c85d70082))) (q (q (w 0x1341de80a70b9a 0xe441240318062 0x8c1e4404d8046 0x2b8a026c04d014f) (w 0x109c230805902fe 0x1b94026836f0b22 0x162c34b81f70e96 0x13601980230dd2)) (q (w 0x2fea054c039162d 0x1e6c43581b5091a 0x3241c280910c02 0x16543a98abd0e82) (w 0x158c043850d11b6 0x2a410e86230ad2 0x13401187070df2 0x36c4fe40ab8062))))) (q (q (q (q (w 0x2bcc1bc80b180ce 0xf8c38989cd1602 0x2ac01980a70072 0x2ee01d80588157) (w 0xe41f188bd0e26 0x185a055c0ab014e 0x2ac3768121144a 0x188a055c031009a)) (q (w 0xcca05fc6d7052e 0x1641ba8713050a 0x1f3c3d884410642 0x2fc0fb839f1312) (w 0x840e440c7878a 0x2fc0fb80c70197 0x11841d340c7878a 0x21c1f08813019f))) (q (q (w 0x7dc3a5816f018e 0xf1405f836f0046 0x31e018804d0156 0xd2a027c033009d) (w 0x16ac19084b50812 0x1640b287430ad2 0x27b404381f708c2 0x31c30b87070d96)) (q (w 0x13405583c5009e 0x152448c404d8062 0x1a3c3cd806f036a 0x244494873f0192) (w 0x14ec3a9850d0c02 0x874311808b0ad2 0xc437c86750152 0x246011804d002e)))) (q (q (q (w 0xa9c054c45d025d 0x2734465837903ea 0x29c01c83e30e26 0x24602680310122) (w 0x19a4147890f0235 0xc404881210c2e 0x1b5a048c023009a 0x28f2055c6230892)) (q (w 0xf1405580c783ea 0x8c02680170122 0x112433e40c98062 0x35c0c38a3a81af) (w 0x5c04883c5051e 0x3240188023009a 0xa140cf82a081af 0x3945ba871281cb))) (q (q (w 0x27a073c64f06ea 0x39c0e48a21044a 0x1d2c14b816f0cc6 0x2441e280ab051e) (w 0xc4011804d002e 0x1f4c4a3409f8192 0x112434a806f02a2 0xc406b809f147a)) (q (w 0x244011804d002e 0xb2c17d409f8192 0x32e32780ca81af 0x18240658b670c15) (w 0x18443f0881501ae 0x2ac064809f0c0e 0x2441e280170062 0x71a04fc04d0046)))))) (q (q (q (q (q (w 0x1d2429e88bb04aa 0x1a0c4e585090a0a 0x1c1c33481f5030e 0xf14147809f0c2e) (w 0x8c02680170122 0x2461778a60809b 0x118419481fd00b1 0x1b5c5ea872f013f)) (q (w 0x7dc32740c9962e 0x35e02682148197 0x7dc3a580cb0335 0x36a065c031055e) (w 0x36e33e86d9095a 0x1452058c0b11601 0x594073c0230652 0x2ea4014807481d3))) (q (q (w 0x118402c80b101d2 0x1812075c0cb01b6 0x3b60df80ed12fa 0x3b438980291751) (w 0x3ac03580cb01c6 0x8c06480d7009e 0xd1409a4029809a 0x6fc35781d50652)) (q (w 0x1ae011858b0c3a 0x209205fc0bf0dd1 0x28a4011842700d6 0xf140278613017e) (w 0xa602680230052 0x27b41dc80e91759 0x29aa014c029009a 0xca41bc404f8652)))) (q (q (q (w 0x1cb45ea872f162e 0xc437c868f0122 0x1ae0148257009a 0x17ac30480f70015) (w 0x2e32d86290d0a 0x1de5ba828500ed 0x22c19480bf88c2 0x196c3428b010cfa)) (q (w 0xde2064c023002e 0xbb4065c6630616 0x924385807681af 0x35c32789cd031a) (w 0x1de3a58023002e 0x1dc04580cb02f9 0xc43a58023002e 0x1c4404580be80ef))) (q (q (w 0x19dc06d80b10b26 0xc4064809100ee 0x2dd2048c023002e 0x22c378832901ca) (w 0x244364866708ba 0x8c00b804d0062 0x1ae035802904ae 0x1542bc82db0f81)) (q (w 0x1ac1574055879e 0x1cbc04f8b1680d7 0xfcc20540918dae 0x384089858d08ca) (w 0xf3c53082dd0712 0x1d243e48579063e 0x36428485050f9a 0x199c32d86070e7e))))) (q (q (q (q (w 0xfa204fc1f50cd6 0x364284807d0e92 0xfec3ad407d8e7e 0x4c02940b187e6) (w 0x14bc2bc81db079e 0x15a43e780d509fe 0x31a009c2a11226 0x23c45c40538052)) (q (w 0x2dc1e78a6107d2 0x1f3c27f85790b46 0x23e04582a10ad2 0x764267820f11fd) (w 0x1ea43ef843b059a 0x15ec23586cf0a5e 0x10241f985830af2 0x27f4033829114c2))) (q (q (w 0x2bcc02c81af01e6 0xa1402788bd139a 0x5c04580c9011e 0x117405740b78046) (w 0x2dc057c6c908c2 0xc40488053147a 0x14e0358029009a 0x1c644898285100d)) (q (w 0x115c0a280d90e4e 0x1a3c3908623089e 0x8c00b86f90cea 0x14240d787a68123) (w 0x19bc321873f028a 0x199c32d865d0c0e 0x59c4038b06816f 0x23c03e8285101a)))) (q (q (q (w 0x5c04f80b70016 0xff4551400b8046 0xa140d78a6b109e 0x1bcc5018013028a) (w 0x185434c8681059e 0x2dc00586310dde 0xc41478091013e 0x8c0148017009a)) (q (w 0x1d2005c05300d6 0x7d402a80610716 0x28fc5ec80590116 0x2ea45ea86fd1776) (w 0xc403580530016 0x8c0148017009a 0x15fc53080b48017 0x15042a1874909fa))) (q (q (w 0x118419480ba8027 0xea029c6d7162e 0x16433680618652 0x1ae331846108ba) (w 0xc403b801304a9 0x1ac045805304ae 0xa400b804d0016 0x18437840138046)) (q (w 0x1b24230845d00b2 0xabc005804d0026 0x6d42dc82a08027 0xca402784a5050a) (w 0x28f2030c1f50116 0x18ac13f406b8052 0x27345798059035e 0xa140278215117a))))))))) (q (q (q (q (q (q (q (w 0x1ac04581f5011e 0x5c026803100a6 0x4c00580230052 0x19745dc864280a7) (w 0x113c5dc872680d7 0x1d203bc6a50e42 0x1541c58bd900de 0x1ac045807703ea)) (q (w 0x5c026803100a6 0x4c00580230052 0xc40308aea80a7 0x199c37c8017009a) (w 0x2ea4011806f0052 0x2c00980530d32 0xa7c0a785868017 0x118429780590252))) (q (q (w 0xa140fc86cb0ad2 0x5c04589ed009e 0xee433481f50046 0x134018800b0e0e) (w 0x1064027400b8052 0x53c27781288027 0x6bc4e581a30a12 0xa5c331405382fe)) (q (w 0xf143098023002e 0x13c05886ce80ab 0x202415781f5050a 0x184c05580550892) (w 0xa3c00b804d0062 0xa4011800b078a 0xee400989ec809f 0x1c1c334861703ea)))) (q (q (q (w 0x2c1e2828f009e 0xa400b804d0062 0x108c2b4400b8046 0x2bca009c21d0c46) (w 0x7dc2a48695003e 0x287445d86fa803f 0x1a02014c5690b56 0x45c308404d860a)) (q (w 0x992027c3c108c2 0x1514286804f04aa 0x4c00e801f0052 0x2c1de83c100f6) (w 0x7e01980230062 0x189430585f30041 0x191c019801f010e 0x741de80230026))) (q (q (w 0xc4005807b0782 0x865138612803f 0xf04465803315e6 0x184a027c3bd0082) (w 0x10458b804f010e 0x1ec1e083bd003e 0x9545f6401f8016 0x1342da404f83ea)) (q (w 0x20f40d787ee809b 0x4a40a7804f009a 0x1514286852f16fe 0x25402c81f50052) (w 0xef401182230026 0x7c04583c1003a 0x4e018800b00f6 0x8604583c10041))))) (q (q (q (q (w 0x4ec238896f1101 0x14c0bc81af1602 0x65c30988bd00b2 0x2c5c0fa802115e6) (w 0x7c04580130082 0xf041de803100f6 0x1604199400b8016 0x168c1428059108a)) (q (w 0x2c157401388c2 0x7b45b682568017 0x168c43284b1036a 0x158c3e780590b2a) (w 0xb8450e848f08c2 0x177c22e85d70082 0x29dc049401f8ba2 0x1d9c00984b08043))) (q (q (w 0x123c2eb802103da 0x177c01882e108ba 0x2c2f080230b9e 0x8622e85d68027) (w 0x20414780130082 0x742f085cd003e 0x173c01885d1014e 0x4e00585c70046)) (q (w 0x2c00983bd15d1 0x117401c85d68027 0xca4010401f8b9a 0xf1416885db06f2) (w 0x7c2e683c10ba6 0x175a010c00b0026 0x118422e805901d2 0x2c009801f0b9a)))) (q (q (q (w 0x17844fc8a60803f 0x174400f85490042 0x4c1e083c50ba6 0x4e00580310b8e) (w 0x1734005801d15d9 0x260c24f401f8016 0x176c02c87f702f2 0x287404a84610ac6)) (q (w 0x11742eb804105c2 0xc42de828f0792 0x4c01980230b9e 0x2c00f85d10bc2) (w 0x4c1e08aec8027 0xef457640138016 0x2c2e6800b0026 0x2c2e6800b0736))) (q (q (w 0xca43c882608017 0x29a009c023082a 0x1de42ff401f821a 0x1643998209170e) (w 0x8040a085c9004e 0x9e07d80588043 0x2b40058023026d 0x289408240298016)) (q (w 0xa45d180170062 0x10c37e40298046 0xa4032404d8c4e 0x1ed434a40298016) (w 0xbb43bb8453036e 0x2f3a027c10d02de 0x14e03981650c9a 0xef4029870d009d)))))) (q (q (q (q (q (w 0x8c2c580870052 0x4dc1e88662809f 0x16440e846100a7 0x8c2c58087009e) (w 0x40402d404f8016 0x474331405582ca 0x1b1c34a805500b7 0x8c386816f08a6)) (q (w 0x13c1de810d0016 0x21c029404f8052 0x16440e84610d8e 0x13e0058023009e) (w 0x2c040c880210cc5 0xf8c4de832f0392 0xa5c35587130016 0x8c41283bd13da))) (q (q (w 0xa402789cd15e6 0x1c4c45e8059010a 0xaba010c04f07c6 0x8400580138026) (w 0x16413386e68043 0x16c027c6ab117a 0x20944f68af3052e 0x8c01483bd0042)) (q (w 0x33c3f040218016 0x8401c80298c22 0x11740a986f080a7 0xc107825280ab) (w 0x2241fc802f08fa 0x250435e86530106 0x1b3c1708a1d143e 0x74402a862d07c2)))) (q (q (q (w 0x1f3c3d488450fbe 0x160c2bc857b0a8a 0xde403389fd079e 0x27341e083c50242) (w 0x204c412871315e6 0x14c1f180210062 0x48c30940038046 0xe00180210016)) (q (w 0x2c053803900c9 0x1640d5808c8043 0x1bc3f082490eee 0x2c1578503171e) (w 0xf140198023051e 0x2c00980030042 0xbe5c789cc8043 0x86001800b0042))) (q (q (w 0x8400e85030015 0xc005802f0006 0xbc5c78196805f 0xc0058021077a) (w 0xcfc12f4003814a 0x1c341d1400b8142 0xbe00180190043 0xc62a9851f0c1d)) (q (w 0x5c04b805f007d 0xb6c38e4039836e 0x15e44e7831f0be2 0x142428281c90f92) (w 0x272c3b9840f055a 0xc3a68b82807f 0xc0ff8bce80a7 0x8c029801680ab))))) (q (q (q (q (w 0x1560ab805480a7 0x2e0c0e0804b0ed1 0xc02a817f01de 0xe04018405b9596) (w 0x2a94018c17f15e2 0x43402d810d07c6 0x2745c1405f87c6 0xda030c0030022)) (q (w 0x944030800f801e 0x232a030cacb0006 0x18458b833f0072 0x2b2c029805f041a) (w 0xf8c011810d0792 0xe60018019005e 0x27b2029c05b0061 0x8d201cc02f0072))) (q (q (w 0x3a02dc0030d56 0xa8c02d40098012 0x4341e48039137a 0xe8c01783e30046) (w 0xe60518b82801f 0xc00c80230792 0xf8c001801900c2 0x1dd4153405f805e)) (q (w 0x3141bc80a90dae 0xf8c02f80230792 0x17e01789ed005e 0x17c030c3c51025) (w 0x172202fc00f005e 0x19e00180190406 0xb84221895b1281 0x2a4364805b095a)))) (q (q (q (w 0x8c2c583e306f2 0xf2403380c513da 0x18402f8023005e 0x37a007c02f001e) (w 0x6401183c90072 0xf1402940398006 0xc00c800f0072 0xbc4e6802f07c6)) (q (w 0x3c0178712801f 0xe61de803a801f 0xd9404c887107b1 0x162029c01d0006) (w 0x7436c846105d2 0x104400a405b801e 0x3c386805908c2 0xb4002805880bf))) (q (q (w 0x1c02f80690492 0x1a3a002c00f012a 0xb6230805904be 0x11dc02fcbfd0b35) (w 0x191c012802d091e 0x16c03d82e107b6 0x15c3474025800a 0x534410402d812e)) (q (w 0xb402f81330cf2 0x9406f8647012e 0x16c03d800f077a 0x2f1c2308059000a) (w 0x146a012c46100b2 0x70c19c80350752 0x1b5c37580dd095e 0x103404b877500a2))))))) (q (q (q (q (q (q (w 0x1a5400a86630812 0x7400180250d56 0x1403d82e1001e 0x25c41086a0802b) (w 0x1ec00780950ce2 0x34409c8052804b 0x1b0435080250692 0xef40018005002a)) (q (w 0x3c04a83c1003a 0x8c0038bfe800b 0x119c0a7809a800f 0xdf437587bd069a) (w 0x1c51f809703e6 0x164021848f0812 0x1d45ec86fd17aa 0x141ba804d1776))) (q (q (w 0x1ec007801d0046 0xf8c01c8054800b 0x1438988bd00b2 0x3343234007801e) (w 0x2b458b4015845a 0x37c58080d9002a 0x27f45798059000e 0x141f188bd0e26)) (q (w 0x16007801d077a 0x1400783bd015d 0x1e0148812800b 0x1600783c1000a) (w 0x3e001813d152d 0x860108015800a 0x8400c823d0009 0x6402c87c70006)))) (q (q (q (w 0x2e2010c0030042 0x1400f802585be 0x1c4a014c0030032 0x641f180330062) (w 0x84014801f0006 0x24fc00a8005021a 0x195c31140158042 0x185c30a86090bc6)) (q (w 0x5c0d785e7171e 0x5401180050066 0xb7c1d180030032 0x940018019000a) (w 0x7e0018019000a 0x8600c8131152d 0x9605380050006 0x7c01283c516cd))) (q (q (w 0x3c00fc015000a 0x543088093000a 0xda002c01f0782 0x2e0c45f896b013a) (w 0x6c02e40158006 0x1d441908a9f03b6 0x14f4155839501aa 0x8b45e580d3049a)) (q (w 0x34c465401b83e6 0x20fc0608af3162e 0x6400a81ad1676 0x8c017858b0006) (w 0xbc4f6802f0e26 0x49c05e8010803f 0x17b40f48049008e 0x1400a81ad14ae))))) (q (q (q (q (w 0xc053812b0032 0x41c1318044804b 0x11c092801100f2 0x4ac01582450092) (w 0xc5415c40298006 0x12a40e2806d00c6 0x9ac00a8071094a 0x4ac01284ed0052)) (q (w 0xc00c8005003e 0x841d1802f014e 0x140328003014e 0x9ac13e8552803f) (w 0x962010c00504e6 0x29c13480210076 0xc00c801f005e 0x8600a83a2803f))) (q (q (w 0x640ad800501cd 0xf1400340258006 0x8400c4029803e 0x25c4f440218006) (w 0xb621483a28057 0x19f436b833f0035 0x28ec16986cd0c5a 0x162c014802b15e6)) (q (w 0x724010802f0046 0xbc4f6801f005a 0x277422283a08037 0xf5c28b81eb06ce) (w 0x13a010c0050006 0xa600d802f05a6 0x62004c00d0011 0x248a006c0031706)))) (q (q (q (w 0x440c08ae30052 0x80c3b5800d013a 0x6c01780030032 0x82c01040098012) (w 0x2c02006c01f0006 0x340e48af305b2 0x24015802f0036 0x184c00f80230b16)) (q (w 0x1c4c00f83c5000a 0x141c84009805e 0x3404e8604801b 0x140df80f1155a) (w 0x3600f80030032 0x2c72008c02517b1 0x7cc3a186550812 0x6740088a3f17aa))) (q (q (w 0xc00c80050016 0x940068023002e 0x2e01283b90012 0x2e00580050025) (w 0x1a5433187751339 0x34011801705a6 0x7c1b783ed0012 0x158446288208023)) (q (w 0x4434d86170cd2 0x24006801f078a 0xce41a889cc8023 0x4b2009c0110016) (w 0x64009803f13ba 0x25c35580110006 0x5c00f82d30cc6 0x1c4c0118009001a)))))) (q (q (q (q (w 0x7c1b783ed0016 0x62004c00b13da 0x4004800305be 0x30a000c01f0006) (w 0x163c03f8a791502 0x2cc565803d0732 0x267c0ac8a4d0096 0xbe40d5851f0fde)) (q (w 0x140bf83131576 0x1bc019801f078a 0xc00c80090046 0xc00c81110002) (w 0x601787130002 0x41de8041055d 0xf040034003800a 0x540cb40078002))) (q (q (w 0x9c0028001077a 0x184c000801d077a 0x2600280010782 0x9341108bb10661) (w 0x2c5c4fe822d03e6 0x1c04b8af31602 0x741de80090c8e 0x8c2c580010782)) (q (w 0xef400280650006 0x10445e40078002 0x1400780591776 0x1e0038001077a) (w 0x16401d81ad0341 0x65c00188bd0e26 0x1c00083bd000a 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h55 h59 h61 h84 h90 h95 h103 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u20 := (R u84 Z970 84)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2084432 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u84 Z1429 84),(R (R Z2641 u119 119) u123 123),Z3959⟩,⟨Z512,(R u98 Z1739 98),Z2948,Z4055⟩,⟨Z701,(R u34 Z2131 34),Z3452,Z4136⟩,⟨Z1065,(R u111 Z2317 111),Z3763,Z1065⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1497 u95 95) u125 125),Z2700,Z3978⟩,⟨Z543,Z1852,Z3003,Z4075⟩,⟨(R u111 Z759 111),(R (R Z2195 u47 47) u59 59),Z3543,Z4160⟩,⟨(R Z1176 u95 95),Z2361,Z3854,(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z239 65),Z1542,Z2781,Z4020⟩,⟨Z614,(R u98 Z1937 98),(R (R Z3122 u123 123) u128 128),Z4096⟩,⟨(R Z827 u72 72),Z2230,Z3616,(R Z827 u72 72)⟩,⟨Z1277,(R u127 (R u111 Z2418 111) 127),Z3922,Z1277⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1657 u95 95) u128 128),(R u63 (R u55 Z2826 55) 63),Z4037⟩,⟨Z650,Z2076,Z3317,Z4118⟩,⟨(R u84 Z953 84),Z2266,Z3716,(R u84 Z953 84)⟩,⟨Z1375,(R (R Z2537 u81 81) u114 114),Z3939,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1439,Z2647,Z3965⟩,⟨Z521,Z1764,(R (R Z2961 u123 123) u125 125),Z4060⟩,⟨Z720,(R u98 Z2145 98),Z3463,Z4140⟩,⟨(R (R Z1074 u81 81) u86 86),Z2331,Z3774,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R Z139 u68 68),Z1502,(R u55 Z2716 55),Z3985⟩,⟨Z550,Z1867,(R (R Z3017 u90 90) u114 114),(R Z4079 u103 103)⟩,⟨(R Z771 u95 95),Z2200,Z3574,Z4164⟩,⟨(R (R Z1181 u95 95) u119 119),Z2368,Z3863,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z343,(R (R Z1552 u86 86) u90 90),(R (R Z2802 u86 86) u114 114),Z4024⟩,⟨Z618,(R u55 (R u40 Z1961 40) 55),(R (R Z3198 u61 61) u64 64),(R Z4104 u103 103)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2250,Z3632,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1285 u81 81) u90 90),(R u111 (R Z2430 u103 103) 111),Z3926,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z446 65),(R u34 (R u1 Z1668 1) 34),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4041⟩,⟨Z654,Z2093,Z3325,Z4122⟩,⟨Z963,Z2270,Z3724,Z963⟩,⟨(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3944,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R (R Z1469 u31 31) u61 61),(R u84 Z2680 84),(R Z3969 u103 103)⟩,⟨Z528,Z1782,Z2968,Z4064⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u98 Z2154 98),Z3491,Z4151⟩,⟨(R u18 Z1094 18),Z2341,Z3823,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z213 1),Z1512,(R (R Z2747 u119 119) u125 125),Z3997⟩,⟨Z560,Z1898,(R (R Z3094 u59 59) u64 64),Z4084⟩,⟨Z809,(R u111 Z2207 111),Z3589,Z809⟩,⟨(R u84 Z1226 84),Z2374,Z3873,(R u84 Z1226 84)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u63 (R u55 Z2811 55) 63),Z4029⟩,⟨Z628,(R u40 Z2019 40),Z3220,(R Z4109 u103 103)⟩,⟨Z934,Z2255,Z3641,Z934⟩,⟨(R u18 Z1303 18),(R u111 Z2462 111),Z3930,(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z452 65),(R u98 (R u65 Z1694 65) 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4046⟩,⟨Z664,Z2109,Z3337,Z4127⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z2297 u47 47) u61 61),Z3739,(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1400,(R u55 Z2595 55),(R Z3949 u103 103),Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1478,Z2690,Z3973⟩,⟨Z532,(R u98 Z1827 98),Z2990,Z4069⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),Z2170,Z3498,Z4156⟩,⟨Z1156,Z2345,Z3840,Z1156⟩⟩,⟨⟨(R u65 Z232 65),Z1516,(R (R Z2752 u119 119) u125 125),Z4015⟩,⟨Z598,(R u34 Z1910 34),Z3113,Z4091⟩,⟨Z816,Z2223,Z3596,Z816⟩,⟨Z1256,Z2378,Z3881,Z1256⟩⟩,⟨⟨(R u1 Z420 1),Z1646,(R u63 (R u55 Z2820 55) 63),Z4033⟩,⟨Z634,(R u40 (R u8 Z2031 8) 40),(R (R Z3224 u125 125) u128 128),(R Z4113 u103 103)⟩,⟨(R u84 Z949 84),Z2259,Z3661,(R u84 Z949 84)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2487 u104 104) u128 128),Z3935,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z486,(R u98 Z1731 98),(R (R Z2934 u59 59) u61 61),Z4050⟩,⟨(R Z694 u16 16),Z2117,Z3417,Z4131⟩,⟨Z1038,(R u111 Z2303 111),Z3758,Z1038⟩,⟨(R u84 Z1425 84),(R u55 Z2606 55),Z3955,(R u84 Z1425 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1430,(R (R Z2642 u119 119) u123 123),Z3960⟩,⟨Z516,(R (R u98 (R Z1745 u66 66) 98) u114 114),Z2958,Z4056⟩,⟨Z713,(R u34 Z2132 34),Z3456,Z4137⟩,⟨Z1069,(R Z2327 u125 125),Z3764,Z1069⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1499 u95 95) u125 125),(R u55 Z2701 55),Z3979⟩,⟨Z544,Z1854,(R (R Z3013 u90 90) u114 114),Z4076⟩,⟨(R u111 Z763 111),(R (R Z2196 u47 47) u59 59),Z3553,Z4161⟩,⟨(R (R Z1177 u95 95) u119 119),Z2363,Z3858,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z244,(R (R Z1547 u86 86) u90 90),Z2782,Z4021⟩,⟨(R Z615 u68 68),(R u98 Z1938 98),(R Z3123 u128 128),Z4100⟩,⟨(R Z829 u72 72),Z2233,Z3618,(R Z829 u72 72)⟩,⟨Z1280,(R u127 (R u111 Z2420 111) 127),Z3923,Z1280⟩⟩,⟨⟨(R u65 Z440 65),Z1659,Z2859,(R Z4038 u103 103)⟩,⟨Z651,Z2077,Z3318,Z4119⟩,⟨Z960,Z2267,Z3718,Z960⟩,⟨Z1381,(R (R Z2538 u81 81) u114 114),Z3940,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u84 Z1440 84),(R (R Z2670 u20 20) u36 36),Z3966⟩,⟨Z522,(R Z1769 u36 36),(R (R Z2964 u123 123) u125 125),Z4061⟩,⟨Z722,(R u98 Z2148 98),Z3465,Z4145⟩,⟨(R Z1075 u81 81),Z2332,Z3793,(R Z1075 u81 81)⟩⟩,⟨⟨Z194,Z1503,Z2732,Z3990⟩,⟨Z554,Z1875,Z3071,(R Z4080 u103 103)⟩,⟨Z804,(R u111 Z2201 111),Z3575,Z4165⟩,⟨(R u84 Z1213 84),Z2369,Z3864,(R u84 Z1213 84)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z1606,(R (R Z2804 u86 86) u114 114),Z4025⟩,⟨Z620,(R u55 (R u40 Z1964 40) 55),(R (R Z3199 u61 61) u64 64),(R Z4105 u103 103)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2252,Z3633,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1286 u81 81) u90 90),Z2435,Z3927,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z447 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2907 u119 119) u128 128),Z4042⟩,⟨Z656,Z2096,Z3327,Z4123⟩,⟨(R u84 (R u82 Z997 82) 84),Z2271,Z3733,(R u84 (R u82 Z997 82) 84)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3945,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z1470 u31 31) u61 61),Z2681,Z3970⟩,⟨Z529,Z1792,Z2971,Z4066⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z2157 98),Z3493,Z4153⟩,⟨Z1129,Z2342,Z3833,Z1129⟩⟩,⟨⟨(R u65 Z226 65),Z1513,(R (R Z2748 u119 119) u125 125),Z3999⟩,⟨Z564,(R Z1900 u103 103),(R Z3095 u59 59),Z4085⟩,⟨Z810,(R u111 Z2209 111),Z3591,Z810⟩,⟨(R (R Z1232 u72 72) u86 86),Z2375,Z3874,(R (R Z1232 u72 72) u86 86)⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u63 (R u55 Z2814 55) 63),Z4030⟩,⟨Z630,(R u40 (R u8 Z2020 8) 40),Z3221,(R Z4110 u103 103)⟩,⟨Z935,Z2256,Z3642,Z935⟩,⟨(R u18 Z1308 18),(R u111 Z2465 111),Z3931,(R u18 Z1308 18)⟩⟩,⟨⟨Z455,(R u98 (R u65 Z1695 65) 98),Z2912,Z4047⟩,⟨Z666,Z2111,Z3339,Z4128⟩,⟨(R u84 (R u82 Z1009 82) 84),(R (R Z2299 u47 47) u61 61),Z3741,(R u84 (R u82 Z1009 82) 84)⟩,⟨Z1401,(R u55 Z2600 55),Z3950,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1490,(R u84 Z2691 84),Z3975⟩,⟨Z539,(R u98 Z1828 98),Z2992,Z4070⟩,⟨Z752,Z2174,Z3505,Z4157⟩,⟨Z1158,Z2349,Z3841,Z1158⟩⟩,⟨⟨(R u65 Z233 65),Z1529,Z2753,Z4017⟩,⟨Z604,(R u40 (R u34 Z1916 34) 40),(R (R Z3118 u123 123) u128 128),Z4092⟩,⟨Z819,Z2224,Z3613,Z819⟩,⟨Z1260,Z2379,Z3918,Z1260⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1654 u95 95) u128 128),(R u63 (R u55 Z2821 55) 63),Z4034⟩,⟨Z645,Z2064,(R (R Z3225 u125 125) u128 128),Z4114⟩,⟨(R u84 Z950 84),Z2261,Z3670,(R u84 Z950 84)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2488,Z3936,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z498,(R u98 Z1732 98),(R (R Z2935 u59 59) u61 61),Z4052⟩,⟨(R (R Z695 u6 6) u16 16),(R u34 Z2122 34),Z3432,Z4132⟩,⟨Z1046,(R u111 Z2306 111),Z3759,Z1046⟩,⟨Z1426,(R u55 Z2613 55),Z3956,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u84 Z1437 84),(R (R Z2645 u119 119) u123 123),Z3963⟩,⟨Z518,Z1746,(R (R Z2959 u123 123) u125 125),Z4057⟩,⟨Z715,(R u34 Z2135 34),Z3460,Z4138⟩,⟨(R (R Z1070 u81 81) u86 86),Z2329,Z3765,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z129 65),Z1500,(R u55 Z2703 55),Z3980⟩,⟨Z546,Z1860,(R (R Z3015 u90 90) u114 114),Z4077⟩,⟨(R u111 Z765 111),(R u111 Z2197 111),Z3559,Z4162⟩,⟨(R (R Z1179 u95 95) u119 119),Z2365,Z3860,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),(R (R Z1548 u86 86) u90 90),Z2787,(R Z4022 u103 103)⟩,⟨(R Z616 u68 68),(R u98 Z1948 98),Z3177,Z4102⟩,⟨(R u18 (R u1 Z833 1) 18),Z2235,Z3619,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1282 u81 81) u90 90),(R u127 (R u111 Z2424 111) 127),Z3924,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z441 65),(R u34 (R u1 Z1663 1) 34),(R u55 (R u40 Z2865 40) 55),Z4039⟩,⟨Z652,Z2088,Z3323,Z4120⟩,⟨Z961,Z2268,Z3719,Z961⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2539 u81 81) u114 114),Z3941,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1447,Z2678,Z3967⟩,⟨Z524,Z1780,Z2965,Z4062⟩,⟨Z724,(R u98 Z2151 98),Z3467,Z4147⟩,⟨(R u18 Z1081 18),Z2333,Z3799,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1504,Z2733,(R Z3993 u103 103)⟩,⟨Z555,Z1886,(R (R Z3092 u59 59) u64 64),Z4081⟩,⟨Z806,(R u111 Z2203 111),Z3578,Z4167⟩,⟨(R u84 Z1215 84),Z2370,Z3866,(R u84 Z1215 84)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z2805 u86 86) u114 114),Z4026⟩,⟨Z621,(R u55 Z1970 55),(R (R Z3200 u61 61) u64 64),(R Z4106 u103 103)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u20 20),Z2253,Z3637,(R (R u18 (R Z900 u2 2) 18) u20 20)⟩,⟨(R u18 Z1296 18),(R u40 Z2446 40),(R Z3928 u103 103),(R u18 Z1296 18)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 (R u65 Z1689 65) 98),(R (R Z2908 u104 104) u119 119),Z4044⟩,⟨Z658,Z2102,Z3328,Z4124⟩,⟨(R u84 (R u82 Z998 82) 84),Z2275,Z3735,(R u84 (R u82 Z998 82) 84)⟩,⟨Z1394,(R u34 (R u18 Z2561 18) 34),Z3946,Z1394⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z1471 u31 31) u61 61),(R u84 Z2682 84),Z3971⟩,⟨Z530,(R Z1794 u103 103),Z2972,(R Z4067 u103 103)⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u98 Z2160 98),Z3495,Z4154⟩,⟨(R u55 Z1142 55),Z2343,Z3835,(R u55 Z1142 55)⟩⟩,⟨⟨(R u65 Z227 65),Z1514,(R (R Z2750 u119 119) u125 125),Z4009⟩,⟨Z565,(R Z1901 u103 103),(R (R Z3096 u59 59) u64 64),Z4086⟩,⟨Z813,(R u111 Z2214 111),Z3593,Z813⟩,⟨Z1235,Z2376,Z3875,Z1235⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R u63 (R u55 Z2815 55) 63),Z4031⟩,⟨Z632,(R u40 (R u8 Z2021 8) 40),Z3222,(R Z4111 u103 103)⟩,⟨(R Z940 u20 20),Z2257,Z3644,(R Z940 u20 20)⟩,⟨Z1341,(R u111 Z2468 111),Z3932,Z1341⟩⟩,⟨⟨(R Z483 u2 2),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2922,Z4048⟩,⟨Z669,Z2112,Z3341,Z4129⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z2300 u47 47) u61 61),Z3742,(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1404,(R u55 Z2601 55),Z3951,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1495 u95 95) u125 125),(R u84 Z2692 84),Z3976⟩,⟨Z541,(R u98 Z1839 98),Z2994,Z4073⟩,⟨(R u111 Z754 111),(R (R Z2191 u47 47) u59 59),Z3521,Z4158⟩,⟨Z1161,Z2355,Z3848,Z1161⟩⟩,⟨⟨(R u65 Z237 65),Z1530,Z2755,Z4018⟩,⟨(R Z612 u68 68),(R u40 (R u34 Z1917 34) 40),(R (R Z3119 u123 123) u128 128),Z4094⟩,⟨Z822,Z2226,Z3614,Z822⟩,⟨Z1273,(R u127 (R u111 Z2411 111) 127),Z3919,Z1273⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1655 u95 95) u128 128),(R u63 (R u55 Z2823 55) 63),Z4035⟩,⟨Z646,Z2065,(R (R Z3226 u125 125) u128 128),Z4115⟩,⟨(R u84 Z951 84),Z2262,Z3697,(R u84 Z951 84)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2511,Z3937,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u98 Z1735 98),(R (R Z2938 u59 59) u61 61),(R Z4053 u103 103)⟩,⟨Z698,(R u34 Z2126 34),Z3434,Z4133⟩,⟨Z1063,Z2309,Z3760,Z1063⟩,⟨Z1427,Z2624,Z3957,Z1427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u84 Z1438 84),(R (R Z2646 u119 119) u123 123),Z3964⟩,⟨Z519,Z1763,(R (R Z2960 u123 123) u125 125),Z4059⟩,⟨Z718,(R u34 Z2137 34),Z3462,Z4139⟩,⟨(R (R Z1072 u81 81) u86 86),Z2330,Z3773,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z130 65),Z1501,(R u55 Z2704 55),Z3981⟩,⟨Z548,Z1866,(R (R Z3016 u90 90) u114 114),Z4078⟩,⟨(R u111 Z768 111),Z2198,Z3572,Z4163⟩,⟨(R (R Z1180 u95 95) u119 119),Z2367,Z3861,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z340,(R (R Z1551 u86 86) u90 90),Z2793,Z4023⟩,⟨(R Z617 u68 68),(R u98 Z1949 98),Z3196,(R Z4103 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2242,Z3620,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1283 u81 81) u90 90),(R u127 (R u111 Z2427 111) 127),Z3925,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 (R u1 Z1666 1) 34),Z2898,Z4040⟩,⟨Z653,Z2089,Z3324,Z4121⟩,⟨Z962,Z2269,Z3722,Z962⟩,⟨(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z3943,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1453,Z2679,Z3968⟩,⟨Z525,Z1781,Z2966,Z4063⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 Z2152 98),Z3489,Z4149⟩,⟨(R u18 Z1083 18),Z2339,Z3816,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1510,Z2736,Z3995⟩,⟨Z558,Z1888,(R (R Z3093 u59 59) u64 64),Z4082⟩,⟨Z807,Z2205,Z3579,Z807⟩,⟨Z1217,Z2371,Z3868,Z1217⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R Z1628 u24 24) u31 31) u64 64),(R u63 (R u55 Z2808 55) 63),Z4028⟩,⟨Z622,(R u40 Z2014 40),(R (R Z3201 u61 61) u64 64),(R Z4108 u103 103)⟩,⟨Z917,Z2254,Z3639,Z917⟩,⟨(R u18 Z1297 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3929,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z450 65),(R u98 (R u65 Z1692 65) 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4045⟩,⟨Z663,Z2106,Z3333,Z4125⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2276,Z3737,(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1395,Z2594,Z3948,Z1395⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1473 u31 31) u61 61),(R u84 Z2683 84),Z3972⟩,⟨Z531,(R Z1795 u103 103),Z2989,Z4068⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 Z2161 98),Z3496,Z4155⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2344,Z3837,(R (R (R Z1150 u7 7) u24 24) u31 31)⟩⟩,⟨⟨(R u65 Z231 65),Z1515,(R Z2751 u125 125),Z4013⟩,⟨(R Z588 u16 16),(R u40 (R u34 Z1906 34) 40),Z3111,Z4089⟩,⟨Z815,(R Z2220 u123 123),Z3595,Z815⟩,⟨Z1248,Z2377,Z3879,Z1248⟩⟩,⟨⟨(R u1 Z417 1),Z1644,(R u63 (R u55 Z2817 55) 63),Z4032⟩,⟨Z633,(R u40 (R u8 Z2026 8) 40),Z3223,(R Z4112 u103 103)⟩,⟨(R u84 Z948 84),Z2258,Z3651,(R u84 Z948 84)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2474,Z3934,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R Z484 u2 2),(R u98 Z1730 98),(R (R Z2933 u59 59) u61 61),Z4049⟩,⟨Z671,Z2114,Z3412,Z4130⟩,⟨Z1023,(R (R Z2302 u47 47) u61 61),Z3756,Z1023⟩,⟨Z1413,Z2604,Z3952,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1496 u95 95) u125 125),(R u84 Z2693 84),Z3977⟩,⟨Z542,(R (R Z1850 u68 68) u104 104),Z2997,Z4074⟩,⟨(R u111 Z757 111),(R (R Z2193 u47 47) u59 59),Z3525,Z4159⟩,⟨Z1167,Z2356,Z3849,Z1167⟩⟩,⟨⟨(R u65 Z238 65),Z1536,Z2776,Z4019⟩,⟨(R Z613 u68 68),(R u98 Z1936 98),(R (R Z3120 u123 123) u128 128),Z4095⟩,⟨(R Z825 u72 72),Z2229,Z3615,(R Z825 u72 72)⟩,⟨Z1274,(R u127 (R u111 Z2414 111) 127),Z3920,Z1274⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1656 u95 95) u128 128),(R u63 (R u55 Z2824 55) 63),Z4036⟩,⟨Z647,Z2070,(R (R Z3227 u125 125) u128 128),Z4116⟩,⟨(R u84 Z952 84),Z2265,Z3703,(R u84 Z952 84)⟩,⟨Z1370,Z2525,Z3938,Z1370⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u98 Z1736 98),Z2947,Z4054⟩,⟨Z700,(R u34 Z2128 34),Z3439,Z4135⟩,⟨Z1064,(R u111 Z2313 111),Z3762,Z1064⟩,⟨(R u84 Z1428 84),Z2636,Z3958,(R u84 Z1428 84)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
