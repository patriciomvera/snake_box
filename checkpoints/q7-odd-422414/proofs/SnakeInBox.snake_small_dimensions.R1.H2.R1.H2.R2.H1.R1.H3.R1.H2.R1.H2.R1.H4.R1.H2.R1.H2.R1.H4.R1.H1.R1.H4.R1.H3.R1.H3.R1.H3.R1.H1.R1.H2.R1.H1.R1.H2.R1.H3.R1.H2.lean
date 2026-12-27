import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2500905 : Store4 := (node (node (node (node (node (lf 90119) (lf 4094074931) (lf 119311374647448) (lf 3514795)) (node (lf 47830836387863) (lf 33539064504349) (lf 1908965) (lf 100065759117336)) (node (lf 53328528777233) (lf 7047159881) (lf 8121131093) (lf 11677859886)) (node (lf 90068884532266470469812234) (lf 53331750395921) (lf 3457327) (lf 15435874405))) (node (node (lf 5033517067) (lf 11437260579666835947542) (lf 120960977617050) (lf 3178861)) (node (lf 119309428007049) (lf 4228341815) (lf 66528037642343) (lf 10469531676)) (node (lf 1876137) (lf 99740291179273090748661770) (lf 134156258083004) (lf 117660227125306)) (node (lf 11879686315) (lf 14698586323) (lf 3522875) (lf 11879686315))) (node (node (lf 81605370651179753903570950) (lf 66524279136297) (lf 14832803997) (lf 3375481)) (node (lf 14698127515) (lf 811075) (lf 1630361895557480490) (lf 14362001438)) (node (lf 127005338443943) (lf 14027432139) (lf 3383707) (lf 917571)) (node (lf 96218744414351) (lf 1761367) (lf 3211591) (lf 96218744414351))) (node (node (lf 1728661) (lf 94902964506261946789871642) (lf 53332287299617) (lf 95667175669776)) (node (lf 17044242358287) (lf 98530627489893313900199942) (lf 62129722695729) (lf 1876003)) (node (lf 15637749927) (lf 12322848423038629232654) (lf 3522847) (lf 128657222615126)) (node (lf 91882494582086001678942224) (lf 53332287348821) (lf 3490135) (lf 91882494582086001678942224)))) (node (node (node (lf 2617368583) (lf 4094074901) (lf 51133398278219) (lf 3342691)) (node (lf 47832447049751) (lf 11658617006051033448476) (lf 57731273482279) (lf 117657945423896)) (node (lf 6509830161) (lf 14564335817) (lf 66528306077785) (lf 113261912113206)) (node (lf 129205167055019) (lf 101553310987325458780586000) (lf 3309875) (lf 917605))) (node (node (lf 112161730035853) (lf 101717107859607) (lf 53332555817045) (lf 3285391)) (node (lf 7969822186296669536392) (lf 4228243487) (lf 66527500754985) (lf 10469769244)) (node (lf 1368103) (lf 129207314800843) (lf 3187075) (lf 15369453626)) (node (lf 12685025453) (lf 6241820755) (lf 3440961) (lf 12685025453))) (node (node (lf 13825605775) (lf 8120639529) (lf 6510338135) (lf 3219847)) (node (lf 1286173) (lf 1745097) (lf 129758144512202) (lf 1875998)) (node (lf 126455515512999) (lf 14832771277) (lf 3293455) (lf 13825212494)) (node (lf 96768768655502) (lf 12617996333166656798742) (lf 3244363) (lf 96768768655502))) (node (node (lf 1466523) (lf 11584834533905444192282) (lf 12986944728738332016672) (lf 113259361976336)) (node (lf 86441664369572064459407374) (lf 127007486189767) (lf 1657386792527921200) (lf 983075)) (node (lf 12416524425) (lf 936862535504150670) (lf 3260709) (lf 14630559834)) (node (lf 1466419) (lf 53332287348761) (lf 3391835) (lf 1466419)))) (node (node (node (lf 4765048839) (lf 16443154611) (lf 12765570287955625000986) (lf 3457383)) (node (lf 12282175639) (lf 12685107373) (lf 1612345298024710182) (lf 126454038577176)) (node (lf 319523) (lf 1663051) (lf 1693419988130267224) (lf 12214640694)) (node (lf 1417261) (lf 114912791199944) (lf 3424567) (lf 128658296356966))) (node (node (lf 43432789811215) (lf 828762948696850582) (lf 53332555702301) (lf 3506545)) (node (lf 50029859676187) (lf 3825606689) (lf 108807751456828358694338600) (lf 10469900316)) (node (lf 30239724199943) (lf 1679437) (lf 3293443) (lf 12483231802)) (node (lf 26941189349391) (lf 5973385237) (lf 3547567) (lf 26941189349391))) (node (node (lf 6493974569610265067656) (lf 101717107875993) (lf 6376087631) (lf 3408255)) (node (lf 8117288054694580748428) (lf 125358554317000) (lf 1941613) (lf 983070)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 3277079) (lf 128656685744206)) (node (lf 3288719401) (lf 118211661586583) (lf 3490127) (lf 3288719401))) (node (node (lf 10537345173) (lf 103366643826858) (lf 15436906723) (lf 15369109520)) (node (lf 2214846493) (lf 126457663258823) (lf 7852548147) (lf 113261375242286)) (node (lf 58827026571307) (lf 1712209) (lf 3211559) (lf 14630649946)) (node (lf 3959873587) (lf 66526963769417) (lf 3178845) (lf 3959873587)))) (node (node (node (lf 2885804043) (lf 31339772796951) (lf 121510733373595) (lf 3391851)) (node (lf 1253401) (lf 516155) (lf 1044962122311188646) (lf 10469269532)) (node (lf 368681) (lf 50033081278475) (lf 1941725) (lf 12214730806)) (node (lf 4094042157) (lf 6107619411) (lf 3211577) (lf 15704457322))) (node (node (lf 25840603750407) (lf 3825655861) (lf 121510733455517) (lf 3277173)) (node (lf 50029859659787) (lf 1441185969377509408) (lf 59930565173323) (lf 12214255646)) (node (lf 88858040197222780681601030) (lf 6241787981) (lf 3449251) (lf 786499)) (node (lf 11142112670088899674126) (lf 16443416787) (lf 3260741) (lf 11142112670088899674126))) (node (node (lf 7674638256168252850312) (lf 33539064487979) (lf 6375989279) (lf 3539327)) (node (lf 8117414157133615890572) (lf 56630687899719) (lf 13429734148748914294828) (lf 13825064995)) (node (lf 7046897705) (lf 43435743043599) (lf 3359007) (lf 14362083414)) (node (lf 7583703085) (lf 972895731106496662) (lf 3293523) (lf 7583703085))) (node (node (lf 117108525703317) (lf 1548349) (lf 860261) (lf 85772107743256)) (node (lf 53328528793625) (lf 5973286983) (lf 203417436569650) (lf 11677769774)) (node (lf 58827026554891) (lf 62127843434569) (lf 3244331) (lf 15435874400)) (node (lf 12550840499) (lf 103972048106303450790821912) (lf 3318163) (lf 12550840499))))) (node (node (node (node (lf 1161964990027087878) (lf 7852171315) (lf 119311374549144) (lf 3539297)) (node (lf 47832447000599) (lf 33539064438813) (lf 1941733) (lf 102264782405656)) (node (lf 6509830173) (lf 14027399367) (lf 8121131061) (lf 11677925422)) (node (lf 102816082665643) (lf 62128917192777) (lf 3506479) (lf 15436914790))) (node (node (lf 95118293082253) (lf 11437260579666835849238) (lf 120960977551514) (lf 3244397)) (node (lf 6789122479188201341064) (lf 4228341791) (lf 62129454243913) (lf 113260167282716)) (node (lf 1876141) (lf 120410416455883) (lf 778303) (lf 119859250413626)) (node (lf 12684992683) (lf 14698602707) (lf 3277117) (lf 12684992683))) (node (node (lf 81605370723237347941498886) (lf 66524279136281) (lf 14832738461) (lf 3424633)) (node (lf 120409073885339) (lf 630857) (lf 130307900334283) (lf 14630469662)) (node (lf 127005875314855) (lf 14832738507) (lf 3162383) (lf 983107)) (node (lf 96768768688294) (lf 48934106587159) (lf 3293511) (lf 96768768688294))) (node (node (lf 1269911) (lf 11584834534455804051498) (lf 12986944728738600517712) (lf 100065222246416)) (node (lf 86441664369572614550798358) (lf 98531217785703672605851654) (lf 62129722499121) (lf 15435874339)) (node (lf 12416589993) (lf 114912858300615) (lf 3178789) (lf 14362214486)) (node (lf 97318524526737) (lf 66526426882133) (lf 3539287) (lf 97318524526737)))) (node (node (node (lf 4764852231) (lf 7852236853) (lf 51133398212635) (lf 3359079)) (node (lf 47832446984199) (lf 103916399665309) (lf 1612345848116297798) (lf 119856968712216)) (node (lf 88521223381137) (lf 15638077641) (lf 66528306077753) (lf 117659958689846)) (node (lf 102266259734699) (lf 101553901283135817486237712) (lf 3326259) (lf 1876080))) (node (node (lf 1171471) (lf 828762948696850582) (lf 53332555817037) (lf 3375473)) (node (lf 1269787) (lf 4094107697) (lf 66528037642313) (lf 10469810204)) (node (lf 30239724216359) (lf 119860593524939) (lf 3195139) (lf 126456320278586)) (node (lf 12684992653) (lf 7852433491) (lf 3473729) (lf 12684992653))) (node (node (lf 13825851535) (lf 8120639513) (lf 6510338127) (lf 3416479)) (node (lf 85837127663781805736280084) (lf 1876169) (lf 129758144512170) (lf 15435874334)) (node (lf 126456052383911) (lf 15906513101) (lf 3326223) (lf 13825253454)) (node (lf 96218677297294) (lf 12617996332616565440534) (lf 3342667) (lf 96218677297294))) (node (node (lf 1728667) (lf 103916399648939) (lf 1859683) (lf 117657408552976)) (node (lf 1318945) (lf 127008023060679) (lf 1657386792527724592) (lf 100067235512366)) (node (lf 15637881001) (lf 114363102478478) (lf 3309861) (lf 15369715802)) (node (lf 32439284441139) (lf 66526426882121) (lf 3440987) (lf 32439284441139)))) (node (node (node (lf 92919001391241) (lf 12685090997) (lf 12765570287955624935450) (lf 3309929)) (node (lf 14429659287) (lf 12685107357) (lf 127008828350631) (lf 10201464856)) (node (lf 352291) (lf 50033081294923) (lf 1693419988130267192) (lf 15369420854)) (node (lf 3288703019) (lf 1728595) (lf 3473719) (lf 15435956326))) (node (node (lf 25840603750411) (lf 101167352037526) (lf 12839352759550854397980) (lf 3539313)) (node (lf 32437539397643) (lf 1441185969646010416) (lf 108807751488355205353373736) (lf 10469965852)) (node (lf 56628540203047) (lf 5436448843) (lf 3326211) (lf 13825065027)) (node (lf 26941189316623) (lf 7852499029) (lf 3178821) (lf 26941189316623))) (node (node (lf 7674566190327676371080) (lf 101717040857256) (lf 6376087583) (lf 3441023)) (node (lf 8117414157133615939732) (lf 1630279) (lf 62129722712141) (lf 11677319203)) (node (lf 3825606697) (lf 1695823) (lf 3490073) (lf 13825343566)) (node (lf 3288719377) (lf 118761685926086) (lf 3539279) (lf 3288719377))) (node (node (lf 14295441557) (lf 103366643826842) (lf 15705342179) (lf 126453501706256)) (node (lf 53328528793629) (lf 126458200129735) (lf 7852417075) (lf 117659421818926)) (node (lf 58827831877675) (lf 53331750412365) (lf 3309863) (lf 14630715482)) (node (lf 11289668611578937106466) (lf 66526963769369) (lf 3244381) (lf 11289668611578937106466)))) (node (node (node (lf 5033287691) (lf 31339772698647) (lf 120410684874907) (lf 3441003)) (node (lf 84628054252200188107210772) (lf 516151) (lf 127558852591782) (lf 95667980976156)) (node (lf 10773348927599370633250) (lf 58829174300683) (lf 1941693) (lf 12214796342)) (node (lf 3288702989) (lf 12470404365078758056002) (lf 3359035) (lf 983152))) (node (node (lf 43432789794823) (lf 3825655849) (lf 14832853197) (lf 3309941)) (node (lf 50031738740763) (lf 581699) (lf 1630362445917470794) (lf 12482723870)) (node (lf 88859811084653856798556166) (lf 7315529805) (lf 3482023) (lf 1876035)) (node (lf 11142112670088899641358) (lf 14832836821) (lf 3293509) (lf 11142112670088899641358))) (node (node (lf 7674638256168252833928) (lf 33539064487963) (lf 53332555800657) (lf 83572547584016)) (node (lf 18144022454295) (lf 56630687948871) (lf 15906726093) (lf 14362001443)) (node (lf 11879653543) (lf 12322848423588720623686) (lf 3408159) (lf 14362124374)) (node (lf 3288670225) (lf 118761685827734) (lf 3359063) (lf 3288670225))) (node (node (lf 1237015) (lf 4094124085) (lf 893029) (lf 10200793112)) (node (lf 2214846481) (lf 7047028807) (lf 203417436438578) (lf 15369355310)) (node (lf 58827831861259) (lf 62128917192783) (lf 3309867) (lf 15704342624)) (node (lf 12550856883) (lf 119311441764505) (lf 3375457) (lf 12550856883))))) (node (node (node (node (lf 1006706695) (lf 4094107701) (lf 119311240331416) (lf 3162467)) (node (lf 30238650327047) (lf 4094074909) (lf 2007269) (lf 10201096216)) (node (lf 53328528744465) (lf 14564270279) (lf 13724918087123332661300) (lf 102266795671606)) (node (lf 129204361732267) (lf 53331750363153) (lf 3522863) (lf 15704342629))) (node (node (lf 112710479126669) (lf 11437260579116744491030) (lf 120410617757850) (lf 3309933)) (node (lf 7969714099905612644488) (lf 4228309039) (lf 62129454243881) (lf 117658213859356)) (node (lf 1876149) (lf 129206509478091) (lf 25636356158) (lf 12483035194)) (node (lf 11611234445) (lf 1744981) (lf 3350935) (lf 11611234445))) (node (node (lf 113811198713999) (lf 3825639449) (lf 53332690034767) (lf 3449251)) (node (lf 14698373275) (lf 11953940565911115726914) (lf 130307900137643) (lf 786462)) (node (lf 127005875364007) (lf 15906480331) (lf 3211535) (lf 117661569302606)) (node (lf 792729753094504590) (lf 12617996333166656897094) (lf 3342663) (lf 792729753094504590))) (node (node (lf 1466519) (lf 11584834534455804051482) (lf 12986944728738600517664) (lf 102264245534736)) (node (lf 86441664369572614550798350) (lf 98531217821732469624815622) (lf 62129454063665) (lf 15704342563)) (node (lf 11879653513) (lf 113813078204559) (lf 3195173) (lf 14362280022)) (node (lf 97318524493969) (lf 53332287348809) (lf 3211609) (lf 97318524493969)))) (node (node (node (lf 2617434119) (lf 12416622771) (lf 50033349713947) (lf 3408231)) (node (lf 10256632915856673923078) (lf 12685107381) (lf 1612345848116297766) (lf 10201333784)) (node (lf 10805805208) (lf 14027399305) (lf 66528305946681) (lf 119858981978166)) (node (lf 128654538801323) (lf 114912858316945) (lf 3359031) (lf 983141))) (node (node (lf 17043571204107) (lf 101167352135846) (lf 53332555816989) (lf 3457393)) (node (lf 17044376608779) (lf 4094107681) (lf 66528037642281) (lf 15369207836)) (node (lf 56628003282983) (lf 128656686547147) (lf 3227907) (lf 128655343566906)) (node (lf 15906349229) (lf 6241853525) (lf 3506497) (lf 15906349229))) (node (node (lf 1187857) (lf 94300641405253634983526424) (lf 6510338079) (lf 3359103)) (node (lf 85837127663781805736280076) (lf 1745101) (lf 129758144315562) (lf 15704342558)) (node (lf 1384489) (lf 14027432077) (lf 3162391) (lf 15369617486)) (node (lf 1450033) (lf 119311441748167) (lf 3359055) (lf 1450033))) (node (node (lf 1728691) (lf 103916399583387) (lf 7181492323) (lf 119856431841296)) (node (lf 18144022470681) (lf 127008023109831) (lf 1657386792259289136) (lf 102266258800686)) (node (lf 1400875) (lf 114363102445710) (lf 3326245) (lf 126458467762266)) (node (lf 3691421747) (lf 66526426882073) (lf 3490139) (lf 3691421747)))) (node (node (node (lf 110511187435657) (lf 1499191) (lf 12765570287405265141786) (lf 3342697)) (node (lf 118209782161559) (lf 12685058205) (lf 127558852821190) (lf 10201530392)) (node (lf 417827) (lf 58829979623499) (lf 1693419988130136120) (lf 126456051843126)) (node (lf 4094009387) (lf 5839167571) (lf 3506487) (lf 15436021862))) (node (node (lf 43432789794827) (lf 100617260679318) (lf 12839366271999003951132) (lf 3391859)) (node (lf 50031738724379) (lf 1441185969646010400) (lf 128108407095464) (lf 286750)) (node (lf 56628003266567) (lf 6241755211) (lf 3350935) (lf 14362001475)) (node (lf 25841409253391) (lf 14564368595) (lf 3195205) (lf 25841409253391))) (node (node (lf 7674638247921714299016) (lf 101716906541208) (lf 6376054863) (lf 3473791)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 62129722712109) (lf 12214255651)) (node (lf 3288670217) (lf 44535523139599) (lf 3391773) (lf 13825409102)) (node (lf 7583703087) (lf 972895731106496662) (lf 3178833) (lf 7583703087))) (node (node (lf 14295474325) (lf 103366643761306) (lf 1876069) (lf 9664593936)) (node (lf 18144022437905) (lf 1646665) (lf 6644457523) (lf 119858445107246)) (node (lf 32438747488267) (lf 62127843434573) (lf 3326247) (lf 827488)) (node (lf 102816619602099) (lf 66526426767385) (lf 3277149) (lf 102816619602099)))) (node (node (node (lf 2885902347) (lf 30239992635415) (lf 120960977617098) (lf 3457387)) (node (lf 84628054252200188107210760) (lf 516143) (lf 127008761233574) (lf 100066027552796)) (node (lf 1417385) (lf 58829979607051) (lf 1810621) (lf 12482797626)) (node (lf 7315267629) (lf 120410953392339) (lf 3391803) (lf 7315267629))) (node (node (lf 43433863536647) (lf 3825655833) (lf 121510733389981) (lf 3342709)) (node (lf 50031738707979) (lf 614467) (lf 1630362445917470762) (lf 548894)) (node (lf 88859811120682653817520134) (lf 5436448781) (lf 3514795) (lf 15435874371)) (node (lf 11142112669538808283150) (lf 16443449557) (lf 3342661) (lf 11142112669538808283150))) (node (node (lf 1269909) (lf 33539064422427) (lf 53332555800609) (lf 85771570872336)) (node (lf 18144022454287) (lf 47834057990151) (lf 1067481769849749676) (lf 14630469667)) (node (lf 12416524455) (lf 12322848423588720623630) (lf 3440927) (lf 15369683030)) (node (lf 7583703081) (lf 118211594469526) (lf 3408215) (lf 7583703081))) (node (node (lf 17044108140551) (lf 4094124077) (lf 958565) (lf 10200834072)) (node (lf 53328528793617) (lf 5973352521) (lf 203416228479026) (lf 126455514972206)) (node (lf 90067113590792198824411146) (lf 53331750412305) (lf 3326251) (lf 917600)) (node (lf 1482805) (lf 119311441666201) (lf 3440993) (lf 1482805))))) (node (node (node (node (lf 1543626759) (lf 3825639445) (lf 1794139) (lf 3309923)) (node (lf 47830836371463) (lf 4094009373) (lf 1892455) (lf 113259898847256)) (node (lf 6509830169) (lf 15638012103) (lf 134705476960436) (lf 12214362166)) (node (lf 129205167038635) (lf 62128917192721) (lf 3211569) (lf 15705350250))) (node (node (lf 112161729937549) (lf 101717107957911) (lf 1810525) (lf 3342701)) (node (lf 7969822190145161576596) (lf 4228309023) (lf 66527500755017) (lf 119857237147676)) (node (lf 125356406571176) (lf 129207314784459) (lf 3162371) (lf 12483076154)) (node (lf 15906218155) (lf 5973385299) (lf 3375425) (lf 15906218155))) (node (node (lf 11678122127) (lf 8120639541) (lf 6510338139) (lf 3187075)) (node (lf 119859250954395) (lf 1679561) (lf 129207851638955) (lf 827422)) (node (lf 100067236446375) (lf 13758980237) (lf 3244303) (lf 119860592590926)) (node (lf 96768768688270) (lf 12617996333166656897046) (lf 3162443) (lf 96768768688270))) (node (node (lf 1728663) (lf 11584834534455803985946) (lf 12986944728738600452128) (lf 9664225296)) (node (lf 86441664369572614550765582) (lf 118211393167559) (lf 1657386792527921232) (lf 917539)) (node (lf 15637815465) (lf 114363102478534) (lf 3227941) (lf 14630518874)) (node (lf 97318457409704) (lf 66526963769431) (lf 3359067) (lf 97318457409704)))) (node (node (node (lf 4764917767) (lf 12685058227) (lf 12765570287955625001034) (lf 3424615)) (node (lf 10256777044238889312262) (lf 103916399599773) (lf 1612345848116068390) (lf 10201374744)) (node (lf 10805805200) (lf 15638143177) (lf 66527500640313) (lf 12214599734)) (node (lf 128655344107691) (lf 114912858284177) (lf 3408183) (lf 1876088))) (node (node (lf 25840603766799) (lf 101167352135830) (lf 53332555767837) (lf 3482023)) (node (lf 32437673631771) (lf 4094042145) (lf 108807456308923179341512744) (lf 126454307012636)) (node (lf 56628540153895) (lf 128657491853515) (lf 3260675) (lf 12483166266)) (node (lf 1433647) (lf 7852466261) (lf 3522881) (lf 1433647))) (node (node (lf 44533509398543) (lf 101717107974297) (lf 6376087639) (lf 3383707)) (node (lf 6936696433977169445004) (lf 1876181) (lf 129207784521898) (lf 917534)) (node (lf 3288670247) (lf 15906480269) (lf 3211543) (lf 126457662455886)) (node (lf 3288719405) (lf 119311441649815) (lf 3457359) (lf 3288719405))) (node (node (lf 945853788618670228) (lf 102816351084699) (lf 106993846205060452603936802) (lf 9664462864)) (node (lf 18144022470673) (lf 117661570236615) (lf 7852548179) (lf 11677491246)) (node (lf 32438747504683) (lf 113813011087502) (lf 3162407) (lf 128657491050586)) (node (lf 3959857203) (lf 66526963769429) (lf 3539291) (lf 3959857203)))) (node (node (node (lf 1812062219) (lf 31339772796967) (lf 121510733439179) (lf 3359083)) (node (lf 14429905047) (lf 12684992669) (lf 127558852821158) (lf 10469228572)) (node (lf 811043) (lf 58829979639883) (lf 1693419987324829752) (lf 128655075131446)) (node (lf 7315234859) (lf 6107603027) (lf 3522871) (lf 15704391786))) (node (node (lf 43433863536651) (lf 1515577) (lf 14832853205) (lf 3424627)) (node (lf 32437673615371) (lf 1441185969645944864) (lf 1925227) (lf 11677319198)) (node (lf 56628540137479) (lf 7315497035) (lf 3416479) (lf 14630469699)) (node (lf 11142112670088899674150) (lf 14832804051) (lf 3227973) (lf 11142112670088899674150))) (node (node (lf 7674638256168252850316) (lf 1531963) (lf 6376054815) (lf 3506559)) (node (lf 8117414155484147122316) (lf 56630151028807) (lf 13429720636300764741676) (lf 12482723875)) (node (lf 7046832169) (lf 44535523106831) (lf 3490077) (lf 119861129461846)) (node (lf 62125695688721) (lf 118761685926038) (lf 3244369) (lf 62125695688721))) (node (node (lf 99516339658901) (lf 102816283967642) (lf 827491) (lf 9664659472)) (node (lf 2214846489) (lf 5436416071) (lf 203417436569682) (lf 11677728814)) (node (lf 58827831894059) (lf 53331750412361) (lf 3162411) (lf 1876064)) (node (lf 12282405043) (lf 103971162662587912732344344) (lf 3342685) (lf 12282405043)))) (node (node (node (lf 5033385995) (lf 11437260579666835947558) (lf 990912328639266970) (lf 3539307)) (node (lf 119307817394327) (lf 516127) (lf 1908841) (lf 102265050841116)) (node (lf 1482921) (lf 99739700883462732043010058) (lf 15906611389) (lf 113262180548666)) (node (lf 7315365933) (lf 14430150867) (lf 3473723) (lf 7315365933))) (node (node (lf 43433863667727) (lf 8120639543) (lf 14832853149) (lf 3252619)) (node (lf 12550643867) (lf 680003) (lf 1630362445917274154) (lf 13825064990)) (node (lf 100617059377319) (lf 7315628109) (lf 3547567) (lf 15704342595)) (node (lf 97318524510351) (lf 9003002018649834406036) (lf 3162439) (lf 97318524510351))) (node (node (lf 1466517) (lf 32439015923739) (lf 53332555735073) (lf 9663922192)) (node (lf 18144022421519) (lf 56630151012359) (lf 62129722695761) (lf 786467)) (node (lf 11342766217) (lf 12322848423588720590862) (lf 3490079) (lf 126458199326806)) (node (lf 7583703057) (lf 1777753) (lf 3424599) (lf 7583703057))) (node (node (lf 30238650343447) (lf 4094124061) (lf 1876195) (lf 95667712540696)) (node (lf 6509830175) (lf 7047094345) (lf 2007157) (lf 128654538260526)) (node (lf 90068884478223274941366282) (lf 62128917192781) (lf 3359023) (lf 983136)) (node (lf 3825639475) (lf 119311374647496) (lf 3490145) (lf 3825639475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6a3cec47b09ad 0x1dcc3aa844506f6 0xd6a222c79b0efe 0x122a3cfc37b0896) (w 0x12323d0c2bb0582 0xb423d1c111022e 0xdc41b547a58612 0xdbc181836a8f4f)) (q (w 0x1eae01781b88f53 0x15623d6c64f0c15 0x1ebe2d385598c9e 0x1ec63bc84a10efd) (w 0x169a3d9c3f30d21 0xfcc34947b58c9e 0x38a3dbc79b0efa 0x3fc3dcc29f0176))) (q (q (w 0x1dcc3688731088e 0x1ef61c6836a8f77 0x14fc2d747bf808a 0x1de23e0c2b90b5f) (w 0x16b23d9c7950f66 0x1f0e2af82b90a7a 0x190a3e2c0ab04e5 0x1f1e2d486438c8a)) (q (w 0x1c923e4c1df0571 0xff416847cb8176 0x1f3e327857e8f9b 0x1f4607f844d08d1) (w 0x17ea3e9c4a10a21 0x193429247d58ab2 0x193c32047d78a82 0x1f6e32785fa8fb3)))) (q (q (q (w 0x17ec3eec64f0c99 0x1f8623487df8a4a 0x19ca2cdc64f0b35 0x18423f1c793070e) (w 0x1f9e24887e58a76 0x14943eec7dd0c81 0x15fe3da857e8fd3 0x10723ecc7d90b19)) (q (w 0x8dc11747eb8652 0x1fbe0b084b48fdb 0xdb43f8c3410f49 0x1fd6327862a8fe7) (w 0xe3c16847f78c9a 0x14fc2b047f9871a 0x1ff631f86228ff7 0x16da3ffc4d70ace))) (q (q (w 0x135e16284d70ffa 0x6da3fec1890395 0x75415c48018266 0x1dc421686b09007) (w 0x201e32b8524900b 0x1584292853f0cb1 0x2026169836e8ac3 0x1a9a405c27f0d61)) (q (w 0x392406c2b504fe 0x204607f880f8176 0x1b0a3f9c7f306dd 0x1b12409c447089a) (w 0x204e409876708a6 0x1aec40ac1770371 0x3ec33748178d6e 0xa64376481981fe))))) (q (q (q (q (w 0x1f8240ec29d1037 0x1c84392873107ce 0x208628784ec903f 0x17ec31582b908d2) (w 0x8fc10f48238b4e 0xc0c18483da904b 0x182e3fa860a904f 0x39a3e2c2790f89)) (q (w 0x1fd615380f900fe 0x1fc2414c59b0b4d 0x18fc2db47f1876a 0x20b60a284969057) (w 0xa7c15b87af01cd 0x20be14982728f5f 0x17fa418c299056d 0x20d62d688338c02))) (q (q (w 0x17422e7c62f0b9d 0x160e2c185d18c02 0x179a29cc5390b21 0x179e2fd85918c9e) (w 0x156c2cec64b0b39 0x2fc0608722906f 0xb1429a85bc9073 0xbb41b3483b8ada)) (q (w 0x194e3298524907b 0x20fe21d83230845 0x16023e6c3fb0f99 0x193c2c648418a76) (w 0x177e32285de8b1b 0x193c2ed48438aba 0x157629c855c8bb7 0x1604422c62f0ca9)))) (q (q (q (w 0x211e0dd85818a4a 0x1d922c2c53f0b09 0x8d2424c70b047e 0x10ec168484b828a) (w 0x213e0f88224909b 0x1c3c38583e70e35 0x14f629e855e90a3 0x157e387823f0efd)) (q (w 0x1592150c2a1109d 0x166608d85990c92 0xb12427c75d024d 0x14d42b648538b66) (w 0x81c2de85358236 0x18d427d4207858a 0x1a413845378a6e 0x21560c1856d84ea))) (q (q (w 0x1b1242bc29b0d71 0x119a42cc4570892 0x20d415b485b8fbe 0x1c94224872090bb) (w 0x21861d183d690bf 0x17ec2a085cd06bd 0x1ffe3ff811a8a83 0x992431c59d0b1d)) (q (w 0x193c2e6486583e2 0x192c2f445cd8bf6 0xdb22eec5dd0bd3 0x51424d486785ce) (w 0x21ae0a281ca90d3 0x1932436c3990ed9 0x1ed629282b70f6a 0x21be395827f0d5d)))))) (q (q (q (q (q (w 0x21c614f829d0d6d 0x932439c4a1091d 0x1b02126c78d0b32 0x166642c8759089a) (w 0x21663bc844d0d95 0x1dea43ac46d0d99 0x21d4226887788da 0x1b24226877690f3)) (q (w 0x21f621e80d090f7 0xfec43fc39f07ad 0x195e30086569103 0xffa441c56101cd) (w 0x8ba165c2cb059e 0x18b2442c09103f6 0xf9c38148878a76 0x6b426648898de6))) (q (q (w 0x193c30b488b8346 0x18de32286368c2f 0xcb2327c341065d 0x223621084250686) (w 0x1db2447c1fb04e5 0x163a448c70d0266 0x145a449c6350c96 0x84c13948958c82)) (q (w 0x191c2934897841a 0x46c00185631133 0x22760b881791137 0x18d244fc5010a29) (w 0x5dc0de46358c96 0x6e42bf82b69143 0x228e0f4822a8aff 0x149e29485270005)))) (q (q (q (w 0x145a294c30305e5 0xdaa3ecc2230fb2 0x63a294c36f0a52 0x7c411048a58342) (w 0x8f411f8694914f 0x1cc40bb87029153 0x148c0f882689157 0x14fe29f85a0915b)) (q (w 0x11c22d0c1330921 0x14ec2c9447188fe 0x22be194836e8b27 0x145a458c23f0571) (w 0x14ec2d548b38942 0x112c22686be8a77 0x1d2422c86c4916b 0x204c19488b5916a))) (q (q (w 0x22e60c481c6916f 0x1a3229dc53b0c59 0x1ae2316c67b089a 0x132245dc70f089a) (w 0x10dc42648bd8a3e 0x1092426c41d086f 0x141a45fc0c50746 0x113435b48c1877a)) (q (w 0x31421048c38dee 0x1dec22686cc918b 0x1876317861c918f 0x5dc45684c10b3e) (w 0x6a40e3459f8e4a 0x56c0e3462f8346 0x84610885069193 0x124410f85930c21))))) (q (q (q (q (w 0x192c30c45938a46 0x232e0f281c88c33 0x171a466c53f04c5 0xca421245c78c8e) (w 0x1f2629187c8919f 0x75438081d30ce9 0xc1417848d1835e 0xf6a469c3dd07ae)) (q (w 0x191430748d585ce 0x5240ae822e8c1f 0x235e176836e8c8b 0xf5c46cc3bb05a1) (w 0xd9a413c349104e 0xc141eb48db85ce 0x237e1a1842091bb 0xf6a470c0630841))) (q (q (w 0x7a411a47f18fe2 0x218e431822091c7 0x182e276860b091d 0x522472c61d097d) (w 0x191411a414982ba 0x22b40f888628c8b 0x22642d948638a46 0x226a2d9c2c50006)) (q (w 0x20ec08d489983d6 0x217642e84649077 0x18c2473c38708d1 0xc9c21146318c02) (w 0xca41b3443b8876 0x237646e83dc91d3 0x23ae07187d508c9 0x11c246fc8df0849)))) (q (q (q (w 0x7dc11748ed8926 0x14943ee851483ef 0x1f7e3ef84648fbb 0x103c477c5e90ca1) (w 0xc642d948f18a4a 0x97c27e48f38626 0xf3c1df48f58982 0x20ac2eb43d187a2)) (q (w 0x104a1c4c389058a 0x38a2ebc3170162 0xcaa415c2a3015e 0xf7247bc2d1073a) (w 0x23240e548f985da 0x194632885249193 0x23ee20885e708c9 0xc8429985a50b95))) (q (q (w 0x136c26445cb8006 0x18c42ff44db864a 0x18c613986ec8bff 0x139a47ec55d0441) (w 0xddc23448ff86f6 0x240e07c867e9203 0x195e29286570bc1 0x10b4482c2930d35)) (q (w 0x16f62de82c4920f 0x122c29288450c21 0x118a308c7010942 0x1782326c64d0fb6) (w 0x14fc32c45e18c02 0x211629282690fb7 0x19642cbc5b10b2d 0x8922d8c5250442))))))) (q (q (q (q (q (q (w 0xbcc1b349098b2e 0x24361bd84ea9217 0x38a3f4c7e90fa5 0x1fdc292490f8112) (w 0x2446250848a8fef 0x12722dbc5b70589 0x1ada3f7c4950fde 0x9a2481c0931206)) (q (w 0xc9448549138176 0x245605d84129217 0xf4c1ee80950809 0x16ee2dd82c4922f) (w 0x1ada48cc19d09ad 0x24c33f491b81fe 0xf7c1f983d7123b 0x19363268524923f))) (q (q (w 0x2ec05889050dd9 0x15062a08468920b 0x14922f6c6010bd9 0x22411047db8fb6) (w 0x248e3f487009243 0x1bf2308c6110df9 0x1e41df49239246 0x249e19584c8924b)) (q (w 0xad23edc7db04c9 0x23bc20849298f8e 0xb6c1ad48ef8a4a 0x24b616d879e9257) (w 0x11a2497c49f0a21 0xbb41e9493186e2 0x24d601880e49267 0x1372283c4850a0d)))) (q (q (q (w 0x120425a44dd8906 0x230624288c0896b 0x5fa108c4850421 0x11e4257417f8226) (w 0xb9615d82e4895f 0xc7a190c2bd0641 0x44c0c0431f857a 0x12c623c84b08303)) (q (w 0x1412259c4790965 0x4540f9450588fa 0x4e6088813883e7 0xe6a26cc47b09b1) (w 0x44c0be439b857e 0x4f6088813c82fb 0xb8a09dc1110275 0xaec17042e38576))) (q (q (w 0x11be08b846e85c3 0x22023fac44d0fe9 0x114c3dc48818126 0x209614d88248f73) (w 0x2042487c2a7121d 0x1ba41264811889a 0x172e15e85ca849b 0x227240bc81d102d)) (q (w 0xaf4479481d8226 0x23ce22388fa913b 0xa298c5310005 0x14ac00145338a66) (w 0x14b629680028a57 0x46a001c52f0005 0x159408d452f8ac6 0x15962b3811a8ac7))))) (q (q (q (q (w 0x46a2b3c5690235 0x16d4162411b8ad6 0xb162dc82c48ad3 0x14922b5c6590a49) (w 0x192c2aa45258caa 0x154e30085528aab 0x18122abc6010aad 0x191c2df45b58c8e)) (q (w 0x150e32385428b73 0x15ba2a6c6470a99 0x191c2bb456f8c8e 0x14ae324852a8aef) (w 0x15a22b1c6490ac5 0x18fc29645698c92 0x159631f85648a5b 0xa2dbc63f0b6d))) (q (q (w 0x18a42b340038c52 0xb1631482c48acf 0x170a2a4c5f90a91 0x17e42ec45bf8bf2) (w 0x14c62fc85308b87 0x152a2ddc5f90b75 0x16942ba454b8b4a 0x15f62d2857c8aeb)) (q (w 0x14ca2c5c5a50b15 0xb0423745338b4a 0x11fc239446f88ee 0x16961dc821088e7) (w 0x20422ecc457121d 0x217c40f45f98546 0x181618b892a8c03 0x20ea314c27f0569)))) (q (q (q (w 0x191231fc4a70952 0x68c0c6464780ce 0x1ac324c27704e6 0x19563eb85a68c97) (w 0x176229dc53b09d5 0x39435b46598162 0x39c04385329023 0xb7416a85b2903f)) (q (w 0x217e32a82b885bb 0x14d229dc53b056d 0x1f1c28b48fb82ae 0x7a43f647c78572) (w 0x2ac1c98420921f 0x38a49bc3c71257 0xd6a49cc8070a7a 0x16bc15a493b85a6))) (q (q (w 0x24fe32a82b4927b 0xf4a4a0c0e30d6d 0x24ee1c984091276 0xf5a4a1c5bb0c25) (w 0x18c117494580c6 0x14cc2e282e2928f 0x252e1c983d69293 0xf72323c06d0c8d)) (q (w 0x65c26c494d85a6 0x1bec093494f8976 0x23c618b88f092a3 0x1106220844305a1) (w 0xad24a9c5350c4d 0x246c2334955820e 0x1f4435b495786f6 0x13ec10082b492b3)))))) (q (q (q (q (q (w 0x77408d8503048e 0x24ec2dd882303b2 0xf7c44483f108ba 0x255c215842912b2) (w 0x20cc2e887d706f6 0x18dc2b585af100e 0x1bbc36987030ca6 0xe4c1e9445d8df2)) (q (w 0x255e03383d29277 0x1174380495987b6 0x256e1cb840e88bb 0x126a4aec09507b5) (w 0xcd41ad495f85d6 0x92408d49618672 0x25961a2832c92c7 0x10824b3c21903e5))) (q (q (w 0x10ca4b4c3930182 0x13da2f9c5b70be6 0x246c234496b8736 0x25be1a3805292db) (w 0x20cc380837b12d9 0xcfc48c496d900e 0x246625084e709da 0x12ea4b8c2d307b5)) (q (w 0x18524b9c33f066a 0x20d423249758a6a 0xe8c48f4835856a 0x25b422e88890dea) (w 0xc1c24b445d8e06 0x30c139491f893a 0x25de2d382b892db 0x108a4bcc07100dd)))) (q (q (q (w 0xb6c1e2497b80d6 0x192e036864a92fb 0x252a4bfc2eb12b1 0xc44211498180f6) (w 0xcb619684229307 0xb4222ec45d0ded 0x5fa21ec43d0872 0x12c22bcc5650af2)) (q (w 0xd243d249439286 0x25ec20e47a58776 0x14bc2bb817c930b 0x194c31b84f6930f) (w 0x262e24f84949313 0x25c4c6c1fb0469 0x250603d8940931f 0x195e32b839912f9))) (q (q (w 0xb424bec07f01c5 0x8c02849918692 0x104406d86b680a3 0x264e2f085ed078e) (w 0x1ada4cac2ed0929 0xed43f5499781f2 0x201c4c987de9333 0x266e19189849327)) (q (w 0x20424c9c3991325 0x69c0c548118156 0x267e44082d0933b 0x7860f085630b0d) (w 0xc8642985c70641 0x13dc27e82030a09 0x42c01180ce8407 0xb4c48183da8b0f))))) (q (q (q (q (w 0x25622e3c6f30916 0x194139490385da 0x394056881e9343 0x268e21e8422815b) (w 0xf7403d80e70d6d 0x1fec2c8840f0726 0x265c23286030bf6 0xc9401587cd0cfe)) (q (w 0xbb441e836d0622 0xf7c22e86f10df6 0xf1400782e2932f 0xb9c4ac49a5878e) (w 0x26661dd8998934f 0x117437889971205 0x23e403d80e6932f 0xe34168839f0d6e))) (q (q (w 0x14824d4c02b0df6 0xf7c32649ab8b4a 0xdc422e86f11206 0x265e37b86f5132e) (w 0xf7c1f9891d07b5 0x19fa4d6c64d123b 0xf7c1f989a7133e 0x1bec26d891b08ca)) (q (w 0x20cc238845d0de2 0x1c0c37b8997100e 0x1c0c4d686f689b7 0xca441e837105da) (w 0x265e22e86f109b6 0x133c0d388bf0315 0x265c23883290992 0x136e22e86f109b6)))) (q (q (q (w 0x22fe194897b0fd5 0xca41b382e9086e 0x1bc437d89930dea 0x19324bdc6f308ba) (w 0x22fa326c97b06e2 0x1bd419484c90a32 0x222432684711326 0x117437884db0de6)) (q (w 0x25c47c44db8dee 0xc8c1688147073a 0x1bec481883d061e 0x1cc037451982c2) (w 0x25ee1b1841c8c9b 0x240c4c9c30f0fdd 0xbb44ca86fb132f 0x222448d87de933f))) (q (q (w 0x1bdc22e86f1133e 0xb824cfc4db08e6 0x12342b480110b82 0x12841c1837f0a02) (w 0x1be438086111246 0x183c37e845d0dde 0xdfc2b449ad8ca6 0x64c25e49af8b82)) (q (w 0x54408d84d509d2 0x140c28b848d0b76 0x12841c1837f0a02 0x1bbc37c87011246) (w 0x1904315846d0da6 0x1864329860f0fae 0x118a4d8c6fd0ca2 0x26ce3eb85fb135a)))))))) (q (q (q (q (q (q (q (w 0xb824dac5690b81 0x171c0088467135e 0x1c0430884a1091a 0x1bf422e86ef0df2) (w 0x194c30787d70bf6 0x171e1f783f107be 0x26be1c9809307ad 0x171e1e085c71365)) (q (w 0x171c44489b108c5 0x1bf423687d70bf6 0x1bdc26d86ff133e 0x77429a44db8e06) (w 0x4bc24645c783b2 0x22407344a98952 0x26ce188836a933f 0x1ef21a1c34311b1))) (q (q (w 0xc941b347bd864a 0x242e163890a936f 0x1ada3e0c7c10c05 0x26e647c807b0f72) (w 0xffe16382cd07fd 0x2ac48280bb0c61 0xf741b2841e8c63 0x26f621388be9377)) (q (w 0x26fe22e86f109b6 0x1bb24e0c17b0981 0x130c4dc8521120e 0x1fcc3f783b5077a) (w 0x1fec21386fb0612 0xef6176836f0c06 0x1bb437581fb0c61 0x130e072880f0fea)))) (q (q (q (w 0x1f34015867f0d6e 0x20f4481836d064a 0x1bc417686f70df6 0x26a4023463188ba) (w 0x18c44818309077a 0x1bcc26d86030ff6 0x1bdc37a845d0de2 0x19fc2b084c2877b)) (q (w 0xc9401586b70f9a 0xdc441e890306da 0xbb437d83bd08d2 0x1bd422e86f10de6) (w 0x265c24a43bd8dee 0xbb437d83bd08e6 0xef6379845d0de2 0x1586035806311f1))) (q (q (w 0x2414038810b01a5 0x1adc26180e50cfe 0x8cc37544c38056 0x8dc3e6867f0486) (w 0x145c1df83d10252 0x248c25084ff091e 0xb441cf80750e06 0xdb419282d305ce)) (q (w 0x109c37d84c306d6 0x1bc426d842d0d36 0x14f432086fd08ba 0xdc4329860f100e) (w 0x17ec473866108d2 0x1d637b87010fae 0xefe37b89b10e05 0x9a427a89ad0e05))))) (q (q (q (q (w 0x14cc1888019082a 0x1ee4015800706d6 0x2ac37686b701ca 0xefc37f8075017e) (w 0x11a41b883830b7a 0x17ec29e85ed0b3a 0x1c043eb88070ca2 0x10ac36986ef0df2)) (q (w 0x136c216869b0852 0x117437886f30dee 0x240a03ac6f5077a 0xfc448c43bd87be) (w 0x1f5c315870308b6 0x12dc1de86fd0e02 0x1bd421486ef0df2 0x117437884db0dee))) (q (q (w 0xf464bf87ee877f 0x18c61ef86fb05da 0x1bf423686110e05 0x128449d82028cff) (w 0x18ec1708011091a 0xbe442985bb0b72 0x1be4380867f05a6 0x136c214842b0dde)) (q (w 0xf7c22e86f30dee 0x183c328863508da 0x11cc31886fd0ca6 0x1bcc03a83bf0dfe) (w 0x1d637a845d0de2 0x130a101c9930929 0x26921dfc02b1022 0xdb2261c8530b72)))) (q (q (q (w 0xdc433082d3077e 0x178423488e7078a 0x1f5c40385fb0a7a 0x109c22e86f10e02) (w 0x1bdc26d842d0d36 0xefe37a80750732 0x178423483830985 0x1c043eb88070bf6)) (q (w 0x130e22e86ef0df2 0x1d41e08889077d 0x2ac4a040758dee 0xefe1d1842111f2) (w 0x15642fd83bd08d1 0x127428c8371077e 0xbb44df8473132a 0x1d426d84270dee))) (q (q (w 0x1d21dfc45d0de2 0x9fc1334519937e 0xac408463182f6 0x1bb431880428cc3) (w 0x1adc06280e5010e 0x17cc169854b0792 0xce41c1836d0b7a 0x11a4473866106e2)) (q (w 0x17ec29e85e10b3a 0x1c043eb88070ca2 0xe4c1ca84210156 0x109c37b86ef0df2) (w 0x1bc403a840709b6 0x1bfc1df86f308ba 0x1404497454b8a32 0xce416984c3092a)))))) (q (q (q (q (q (w 0x19042f08469078a 0x1c0c3eb88070bf6 0x121c26d86f70a96 0x146423983bf0de6) (w 0xefe37b83bf1112 0x22fc37f89b10fc1 0x1bdc22e86f10e06 0xefc03a84db084e)) (q (w 0x11744de86f08987 0x1844169891c88bb 0x222422e86ff08da 0xefc37e80750e06) (w 0x1d626d84c30dee 0xae21dfc2470a69 0x169c234851709ca 0x194c3eb88330c86))) (q (q (w 0x17fc276445d900e 0x1d2261c38711ce 0xf1a03ac6f71236 0xe641e244db8732) (w 0xd9c19284728a33 0x162e2c585bc8a97 0x10422ffc53f04cd 0x157c2894611816a)) (q (w 0x1986277848a8c63 0x19fe21682930d39 0x66c19e83b1040d 0x32e06680cb02a6) (w 0x33613f86551061 0x15020cdc24b0e35 0xf5c1ee83df05a6 0x62413b42078896)))) (q (q (q (w 0xfcc1258834867b 0x150605b85328763 0x19560e781d10a5d 0x91613d82450569) (w 0x1ade0e781d10235 0x1b4e13a820f04ed 0x9d2375c713024d 0x62413a46ed8186)) (q (w 0x23240a581ca8de3 0x1bde00d85ca8deb 0x1be60e488a50395 0x225237dc141092d) (w 0x179c20746fd8bb6 0x17741e245e788ca 0xd1419545dd882a 0x100a195c4cf0996))) (q (q (w 0x34a200c4010592 0x201a201c293017e 0x1140e446ff853e 0x75425087c68fdf) (w 0x35402e80d88f8f 0x20460a081c28feb 0x34406981ab004d 0x2c422980e4804f)) (q (w 0x20d617482d08357 0x10dc4c24889907e 0x21ec3e688a58646 0xf5c45a83dd05ce) (w 0x204c2cc83a300c6 0xb9c43d88a4920b 0x22d41d1806307ba 0x72a452c8130b32))))) (q (q (q (q (w 0x164c0b688c30252 0x21e4431859f03e2 0x231c121831106ca 0xeec4cc877f130a) (w 0x18b403f88a505a2 0x21ec3628725120a 0x21641eb80c50156 0xf7417382d30ac2)) (q (w 0x22d440983a300c6 0x230a431c8bb0b32 0x164c09481330df2 0x18c1ee82d306ca) (w 0x204c20d88b50b32 0x95c45b88c708da 0x18b4368824303e2 0x204c45a83230f9a))) (q (q (w 0x164e226887b0b32 0x10642c988c50d75 0x106622688130836 0x166420c85610d95) (w 0xada20cc44d116a 0x40434b441b84f2 0xf74413897a8203 0x229603184248b27)) (q (w 0x204c168839d0b26 0x241643d8599116a 0xd8c1e987a511c1 0xe7445a8593120a) (w 0x204c2cc887b05a2 0xd8e45a838d071e 0x21321c6c063083d 0x166446d881310f6)))) (q (q (q (w 0x204c1d18363116a 0x10dc21043638b32 0x164e1dd8420883f 0x4a40dd48db85a2) (w 0x169c36587cf0936 0x23860ea82b90f8e 0x2382482c0970b31 0xac02288c3020e)) (q (w 0x241445d82430fe6 0xff4187862d0da2 0x148c1e983dd07be 0xb2436786c510f6) (w 0x23862cc88b505ce 0x2382483c9051175 0x238640985990746 0xf4c1ee8419120d))) (q (q (w 0x1fb445949078b32 0x128424587ad0c82 0xe741eb83df10f2 0x1b2a48dc8130b32) (w 0x1b4445d891b05da 0x18c03483d70832 0xe74210890705a6 0x21ec47082d1086e)) (q (w 0xc8c45b86c50b32 0x1b3c45a881306c6 0x2386307848c86c7 0xe363d2838d1025) (w 0x22941eb490786ce 0x204c1d18598914b 0x23a43d283d29237 0x15942e447eb8fd6))))))) (q (q (q (q (q (q (w 0x108420c89448acb 0x10664098599083a 0xf7409482d30c15 0x18b445d80950466) (w 0x1f2411b824b047e 0x77c27686330b5e 0x1b441c384a10212 0x197c36285990d9e)) (q (w 0x26521b1c91b06c6 0x106421b830f08e6 0x24cc3f589051176 0xbb4362887b11f2) (w 0x166445a83630d96 0x204c2cc83a31026 0x127c09487d886c7 0x90c2398495093a))) (q (q (w 0x148c1fd862d0efe 0x22ec1ef807b0fd6 0x11341768933120a 0x23e443d881306c6) (w 0x20f220cc8b50b32 0xc3c1688323071a 0x1fac20c8473092a 0x21ec17688f91266)) (q (w 0xe3640988b50b32 0x16641e9890707b9 0x1df220cc87b116a 0x1634305c6411166) (w 0x1f2628e82728c67 0x7c439287d9918a 0x18c03286330442 0xf7c1c688590a46)))) (q (q (q (w 0x22ec3bf824300f6 0x1f3431683dd120a 0x204c45a84190646 0x113443d859907a6) (w 0x164c1eb441986c6 0x230a2c9c06500d2 0x1c94057859f0dea 0x113442c8879118e)) (q (w 0x167e13b88bb06c6 0x72413981cd0835 0x2bc456441b8a46 0x4cc461841b0e4a) (w 0x14fc30784910252 0x130430f861b0b5e 0xc441b2859f02da 0x241407684251176))) (q (q (w 0x10e41eb86a900c6 0xd8c22682d30776 0xe3442c8879118e 0x10642c988810c5a) (w 0xeee2cc8813116a 0x4a424887ad0c15 0x1dfc1178235046e 0x18c43183d707be)) (q (w 0x204c2c983bb0842 0x21e41b1844d05a6 0x166420c838d10b2 0x22dc4cc88a486c7) (w 0x22d42cc881306c6 0xb44191884c86c7 0x166420c82e706c6 0xe8c45a881310f6))))) (q (q (q (q (w 0x26421b1c5991026 0xc0c2128423076e 0xede08e818e871b 0xdb21ddc64f06d9) (w 0xe8c46944198fe2 0x10e60ca889a8837 0x8ca2c9c8df11b5 0x5840a34599828a)) (q (w 0x87a0a3c495093a 0x2674264459f83e2 0xbb424e460b899e 0xdbc1c6836a8c37) (w 0x187e1768146871b 0x226a316c39309f9 0x13ea319c135025a 0x15dc297464f83e2))) (q (q (w 0xaec4da82e08aef 0x1fc62c281b68fd7 0x11fc24089950f05 0x235c20c88f89027) (w 0xf343f9441985da 0x11dc44d484d876a 0xbb424d48598582 0xc3c18383da90c7)) (q (w 0x130430c860c860f 0x11c4305430f8922 0x21ee1ef897090f3 0xf741eb82eb0b25) (w 0x2296100883a8b27 0x13aa456c279111d 0x19411648b386e2 0x8ba45bc233116b)))) (q (q (q (w 0x1de245dc06700da 0x4a447148c38266 0x235e23684f8918f 0x236e2658345099d) (w 0x220a471c2db06bd 0x230c3874905807e 0x241e04483c69187 0x1c7c35f80af0d45)) (q (w 0x1b3c05786b09237 0xdec1ae491d8e5e 0x1e4c16d83609247 0x23342b5492f8ea6) (w 0x5f4298857a919b 0x24ce0d1818e82fb 0x24ee3648855024d 0x49a42bc29f10ad))) (q (q (w 0x93c438893b0522 0x215c14c86bb04a2 0x1b2409349418d92 0x250614f8940928b) (w 0x9c24b8c91f05dd 0x5740e1497b8426 0xa442b6499182c6 0x60c31782749327)) (q (w 0x25ee106897a8c5f 0x265e35983f30cf1 0x26763b983f30d15 0x25424d4c31706b5) (w 0xb6c3844951853a 0x26c62368714935b 0x1baa195c1890655 0x62426749b58536)))))) (q (q (q (q (q (w 0x109403682729373 0xc5c36189bd818a 0x123436549bf8622 0x27161bd84669387) (w 0x7544e3c4a109d1 0x272e00a80a49393 0x259a376c2930dd9 0x16e4297496783fe)) (q (w 0x201c2e8835c939b 0x104a4e7c451062e 0x30c21049d1862e 0x27560bb84bc93a7) (w 0x14924ebc32906d5 0x1a323f3c46d0fce 0x1dfa4ecc3e707da 0x27664ec869507d2))) (q (q (w 0x276e3ac83f30d11 0x10524eec3f30cf5 0x276c3b249df8732 0x5840e449d993b2) (w 0xcbc3d4416182ce 0x3b44be432f858e 0xaec16a894281db 0x42436242d588f2)) (q (w 0x1c2240cc8190cbe 0xcc2994943807e 0x114c48a497d8b7a 0x241e22b8906922b) (w 0x175a26dc44f09b5 0x114430245d788a2 0x24d622c89348c0b 0x912407c453101d)))) (q (q (q (w 0x115c4cf42458532 0x1bfe22686fe933f 0xc8242cc11710b1 0x114432b4321857a) (w 0x5f6089817c8caf 0x177216ac2db05a9 0xa742bf45dd889e 0x18ce08886328aff)) (q (w 0x207a31fc4790c7d 0xa743e3481f88ae 0xa8e151880e8f8f 0x267a227c44f0a31) (w 0x112c4914519854e 0x248e22589c4901f 0xec2478c45111e1 0x69c26e43b1820e))) (q (q (w 0x14b42a38042834f 0x27162138420933f 0x20ea4edc5db089d 0x11b424649e1833e) (w 0x2796194838c93c7 0x4e24f3c4d31075 0x4a40e449e98022 0x61423949eb8056)) (q (w 0x83e107822e93db 0x12d24f7c32f05e5 0x8aa25ac497123e 0x1bf41e449f180f6) (w 0x27ce022836c8dfb 0x132a4fac143116d 0x25d4258418b8316 0xb6c43486ca93ef))))) (q (q (q (q (w 0x1e3c093486985a6 0x25c64b8849c93f3 0x1d624edc9db0bf5 0x13024fdc76709b6) (w 0xed405449fd862e 0x15b2039c07300de 0xee41eb49ff8312 0x280602280548773)) (q (w 0x9ca501c13f0455 0x2541174a0580c6 0x28261cc84f6940f 0x49a505c47f024d) (w 0x159c2d14a0d83ea 0x283e25085128b47 0x9da508c0c30845 0x16f2509c22f00c6))) (q (q (w 0xfb437e4a158b8e 0x25c368807b0d82 0x127424f82d3131a 0xa6435d8523092e) (w 0x148e4a0867b046e 0x283411a8063112d 0x215c0c186c9128a 0x1bf643882990d76)) (q (w 0x285e28b84a10d9d 0x286636885db0c82 0x286426d87d90d85 0x18c03d86c107da) (w 0x7ec4c6809700ce 0x1b2c4a0867b046e 0x62442b84730a46 0x1b4443882990d76)))) (q (q (q (w 0xa644df86ba8a47 0x1b4411b8a16937f 0x7cc280858a942f 0x7ce14c84fd09ee) (w 0x26fc27bc36f0d7d 0x124426082d30622 0x285c32087ad0c2e 0x4fc0e089450426)) (q (w 0x60c0b685230252 0xa6435d81890d9a 0x1b2a2c5c85710e2 0x11cc42b858b105a) (w 0x21c414c86bb0312 0x5143d689c28b17 0x145c37e86410252 0x21c442b849f02d6))) (q (q (w 0x162c37ec6d1046e 0x215c0a286cb10ea 0x21c414c86bb0312 0xc5431a81f28b17) (w 0x124418786c30c1a 0xf5c16983930746 0x162c1ef83f507b6 0x1b2c0fe88750da2)) (q (w 0x4fc0a28229128a 0xa6c36386bd0252 0x624366818302da 0x19ec43882990d76) (w 0x7ce29188571282 0xb4c434831109ed 0x1eb430b84910982 0xfb437e8a170c82))))))))) (q (q (q (q (q (q (q (q (w 0x70436588750da2 0x215c2918129028a 0x1aec0c486cd02da 0x250433d88710532) (w 0x23620f9c1f30d82 0xc3e1eb83dd060a 0xa6435d81f304e1 0x21c40fa893a862b)) (q (w 0x25120fac2990d76 0x7d41fac2130522 0xfd418a82990d76 0x70a0fac2990d76) (w 0x21c40b1815d03e6 0x284c0f9c85703ea 0xa6435d885703f6 0xc560fd827083eb))) (q (q (w 0xa6435d826f128d 0xfd60fa885703e6 0xa6435d888f10ad 0xc4421243f587ea) (w 0x4fc146894489ef 0x215c0f9826b045a 0xfd40fa88710306 0x8ba0f9c2990d76)) (q (w 0x51411641f5812e 0xfd61c989c4845b 0x8bc11981431419 0x162e16d86be8a47) (w 0x18364bd89911415 0x125c0b588b50a45 0xa3413945238286 0x201c2e883608c2f)))) (q (q (q (w 0x1d3c09987088dfb 0x206e40d807490d3 0x1db2438c0af0d4d 0xc5c3b348d988da) (w 0x2ec43849418e92 0x22403f868890e3 0x1c140bb8716928f 0x167e14c859e92f7)) (q (w 0x2d605a80bb0d2d 0x251c34080810e15 0x3d407c866e928f 0x270e3bb8126937f) (w 0x12fa4e2c783024d 0x1fc42b54a0d8622 0x1c6c09987948fe3 0xb6c01f83609427))) (q (q (w 0x28660448222942f 0x6ec0db80190871 0x1f6e14c87da9437 0xada50ec79d09d1) (w 0x740bf4a1f83aa 0x288614c826304ca 0x27ea511c03f0e91 0xe6432749fb8bc2)) (q (w 0x289614f81f28c9f 0x79a513c2a903e5 0x5940f34a2982c6 0x217a0f3c05700a6) (w 0x1941eb485f847e 0x13243b04a2b80da 0xc4423584d10972 0x28b607f86c08973))))) (q (q (q (q (w 0xada4aac24b12a9 0xd8c2b585af145a 0x10a44ad4a2f8eb2 0xca431187570b6e) (w 0x67c3a284c90f3a 0xdfc1bd84d10972 0x17b427684e90706 0x1cd42928807110e)) (q (w 0xd8c3b0846b0eb6 0xdfc4f044b98eb2 0x28ba2dbc4ed09d2 0x1d943b184a10972) (w 0x256e1b187d68c47 0x212412588850d11 0x28b449e4a31846e 0x28ce1b187590ad6))) (q (q (w 0x16f41bf891908cd 0x16f251ac3ef07e2 0x1f84280838306fe 0x20cc3218a350fa6) (w 0x14944038653110e 0xac42e383630eb2 0x1d6c39a8a33048e 0x1d8c31187650db6)) (q (w 0x28d410585348fa7 0x20cc32185170a26 0x14944038653110e 0xabc15583630eb2) (w 0x1b6c3ad87350fa6 0x7740ec87650942 0x15b2311c7630c46 0x1f4e0c484cb0a36)))) (q (q (q (w 0x28ce1f783f10b75 0xa743e9c7d30de5 0x1d8431182990e42 0x5b4506462388d6) (w 0x283602281c706d6 0x28d615c84610a2d 0x139c3f084d31465 0xae2519c525110e)) (q (w 0x28b415a4a37945a 0x188e23686229473 0x283251dc0190301 0x1662506c74506e2) (w 0x28f60a288b5916a 0x28ee0db8a3b0375 0x70a480c3f11201 0x148a1dbc4b5076e))) (q (q (w 0x148e0a284b5023a 0x28364918a0d08cd 0x6dc0dc80090279 0x2fc0fc8272947f) (w 0x12d40b588b49483 0x11ac45ac82d028a 0x4ea521c6230ebe 0x167c0068a210232)) (q (w 0x166c2c688a703e2 0x290c424870b035e 0x11bc304857d0aea 0x212415c85a70c46) (w 0x15f63ac8a2d1486 0x12d4510c1290b3d 0x9f413d8535029a 0xae42d3858d0afa)))))) (q (q (q (q (q (w 0x1d7c23586db0eb6 0x21243858759145a 0x188c23786091486 0x2916006813a8afb) (w 0x169c2c688250442 0x171c13d81eb056a 0x18242ba857d03ba 0x188c36d875b08de)) (q (w 0x28b40d787650ec6 0x290c424870b0eb2 0x73451083b683d7 0x12dc329885f0a72) (w 0x290c385884903d6 0x188c3af846b145a 0x1c843b2875906c6 0x1bcc0ea8a2e83d7))) (q (q (w 0x12e21dbc76303d6 0x9f413d8535095a 0x1d6c2378609076e 0x1c843b286230db6) (w 0x1d8c0f586f303aa 0x28d445b8848876f 0x12d424f816b09da 0x16140db8129092e)) (q (w 0x15ac2d3862b0c82 0x7541db81770fae 0x11ac39081eb0de6 0x1d641b186230ebe) (w 0x28da0f5c7650ec6 0x256c2d383b79462 0x12e63ac81eb0eca 0x1d8425c81d50fa5)))) (q (q (q (w 0x15d60f5876308d6 0x16dc1f785010a21 0x8842b78a448afb 0x82c278852f104a) (w 0x7740ea81d90a26 0xfbc452882489e3 0x12fc3f08129066a 0x13842728497141a)) (q (w 0x1874278849f0956 0x1cd42b585250b2e 0x28b41b186db0eb6 0x1c2c0ee81d90aea) (w 0x15b40b686410bf6 0x256c2d38a3904f2 0x1d7c29188490eca 0x19ac3ae846b0c46))) (q (q (w 0x7ac0e6875903be 0x1d8c25c81d50de6 0x125c0b084b483d7 0x7ae51281ea82c3) (w 0x275a25cc237116d 0x15bc51f44f18056 0x131c1b545238a5e 0xe1c335804510d6)) (q (w 0x1144eb457586e2 0x188e04886888b6f 0x15d61bd85750e89 0x1f7a3e9c02b1365) (w 0x143c2dd89890752 0x9242be811b0a16 0xdfc1c1820504fa 0x28b441182b70572))))) (q (q (q (q (w 0x7ac36d875b0e6a 0x256c320862b0b4e 0x15f63b2875906c6 0x1d942be83b70e41) (w 0xede4ad85a70eb2 0x128448889e90919 0x4a43f787448afb 0x7ac488848d05ae)) (q (w 0x15bc09d47ef8942 0x9ec00688a58a5e 0x16bc2cb82b50b3e 0x26ce0f8856b0b62) (w 0x121c45a870b1092 0xd8c3798759145a 0xedc0ec81d503ba 0x135a4f4c75b0db6))) (q (q (w 0x28361f784d7867e 0xdec47f89230fc2 0x4a40e480450e8a 0x18ac3f2848d0fde) (w 0x1cd43eb85250bf6 0x7640e681eb0eb6 0x28b41b181df0cd6 0xedc0ea86f30eb2)) (q (w 0x119a510c7650942 0x1fbc28b84e7141a 0x1eb432188871066 0x169c2d485ab0b5a) (w 0x16a6250875b0e6a 0x27a43d6ca210ebd 0x16f419a880e93d3 0x1141f783f10e8a)))) (q (q (q (w 0x7243f0885b0056 0x9ec0a285750b8e 0x1cd44d982b50e16 0x7640e686db0eb6) (w 0x28b40ef866b03ba 0x121c1db81d50de6 0x14942e7856b0b5e 0x92c31185988aeb)) (q (w 0x1bcc2ba82371092 0x15d63b283b703aa 0x1eb2311c37b05c1 0xd8c3b089e90aea) (w 0x16a451c45758eb2 0x4fc1bd875f1092 0x11442787450282 0x71c13c8291051a))) (q (q (w 0x1c840c4856d0386 0xd8c3ac8a2d0aea 0x1bcc0ec81cd0eca 0xedc0ef866b03aa) (w 0x11417745758ec2 0xbbe0e4891f093a 0x15cc2df86231465 0x1fbc2be848d0022)) (q (w 0x149451687e51222 0x1d6c39a83630eb2 0x19ac0ee81cd03d6 0x128410a857503be) (w 0x75437988b50ebe 0x26ca2bec765076e 0x1d6c1b18759145a 0x7540ee81d90db6))))))) (q (q (q (q (q (q (w 0x15f4424870b076e 0x16f41bf8a328b53 0x16fe28085c70236 0xad43f7851304f6) (w 0x28b42d787e50c86 0x1d642b585250ca6 0x1cd42d484a106c6 0x7640e686db0eb6)) (q (w 0x19ac0ea86f303ba 0x1d942ba83b703be 0x216a2d4c57d1092 0x1a943ab84e3085a) (w 0x5b405f80c5097a 0x9e40f4856d04e6 0x165c30e8a39104a 0x7ac2b585250b5e))) (q (q (w 0x212438587650aea 0x4a42d487210afa 0x7340ef866b05de 0x1bcc3ac8a2d06c6) (w 0x16fa0f5c3b703aa 0x190c3f785130a06 0x1cd429286530fca 0x7640e686db0eb6)) (q (w 0x15d40ef866b03ba 0x1d7c250857d1092 0x28b41b1876503d6 0xedc0ea86f30eb2) (w 0x7ae2ba84b708e6 0x1d8a177c61d0979 0x7ec13b41eb83d6 0x7ae51281ea876f)))) (q (q (q (w 0x15aa2bac0b70a4d 0x3fc49f457d8bfe 0x21429345a9889a 0x7160b681c48b7f) (w 0x7122ffc37f1429 0x10b430846238056 0x14161d585048c23 0x11ba335c56f0a5d)) (q (w 0xa6443246db8c12 0xa0e141852e8de7 0x12ca385c1f10fb5 0x1d16246849105f6) (w 0x1d66120812b043d 0x23323d6c5750a5d 0xe6a3f7c29902ee 0x169c159439b8b86))) (q (q (w 0x13e428284fc9093 0x16d431e846f0a0b 0x13e231ec52f0a6a 0x181c08d846f0a06) (w 0xe4019853090cb 0x13a417f84b0919b 0x12c60cc819f09d6 0xfe24d9c9470d81)) (q (w 0x13f21fcc5690bca 0x9243ff49e988da 0x28860948230941b 0xda24a9c95309b1) (w 0x186426043698622 0xa8a516c46d0ca2 0xa643eb4a2f807e 0x1f4e3e984be9463))))) (q (q (q (q (w 0x1a72186c30d0149 0xb4c24d4a33847e 0x28de29886b6946b 0x28e615d82bf0795) (w 0x4a40d981c900e9 0xae251fc1cd0056 0x17620edc23b03b6 0xa2247ec08911fa)) (q (w 0x168e10082898b46 0x23aa521c2390a5d 0xf9c3cd48eb8162 0x291e2338465070e) (w 0x60c524c1e3038d 0x250e4a186b89497 0x66e454819b0d01 0x19ea51ac1291469))) (q (q (w 0x20e1e089470106 0x2936040803f01cd 0x293e0f2813f0391 0x1042528c1d50f69) (w 0x13b2529c5ed0786 0xcd42e547f78fee 0xa4414689c294ab 0x211e099884694af)) (q (w 0xe9c199803912f9 0x1fec20884130356 0x15ac3ef85e905fa 0x2c4216865110b6) (w 0x25f61438534874f 0x1f7c4038a531271 0x23ae21688ea94a7 0x296633b823f0cc5)))) (q (q (q (w 0x2432262c4c512c9 0x10bc2de490d83aa 0x2ec52949658862 0x297605d893894b7) (w 0x297e23e84790a21 0x91c124827d0235 0xefc15a4a618b76 0x8dc11943bf92ca)) (q (w 0x298e0dd82b90252 0x1b4435c823f127d 0x1d5c044870c927f 0x299e29e81aa94cb) (w 0x216c2f483330825 0x352534c42b0ca2 0x2ec38240d58046 0x29b601280d094d7))) (q (q (w 0x34a06ac29701a9 0x1e62537c077052a 0x1d0451b4a719156 0x23a51bc1d50f12) (w 0x16040de454f8a9e 0x29ce0ea885e8b03 0x145a53ac2511385 0x14c253bc23f07ce)) (q (w 0xa2c4a24a798032 0x28cc3594a7b851e 0x1c2411f87549467 0x1bac11f89f894fb) (w 0xf941bb87e08dd7 0x33608180cc94ff 0x1da436e87371075 0x73401580569077)))))) (q (q (q (q (q (w 0x2a0e21485bc9503 0x262e169898b11fd 0x16f2542c3950b65 0x37c070853314d2) (w 0x244a543c0330072 0x10b42eb491382ee 0x2e418e84148baf 0x6860d08126863b)) (q (w 0x2a2639685d70d3d 0x1cc2545c13313c5 0x2a36395872f141e 0x2a3e07980fd0cb9) (w 0x2a4639781770f2d 0x40654781010cbd 0x1aa2547c0f31055 0x41c33d40ef81de))) (q (q (w 0x2043af410781fe 0x2a563c581269527 0x1d5254bc2db0f25 0x1f8254cc68707e6) (w 0x28bc3b84a9b86f6 0xfcc3984a9d8e5e 0x19c63388126953f 0x19ea54fca9f0d05)) (q (w 0x196a082c0fd020a 0x416082865f01f2 0x194c49c85df126d 0x3e43ef84270102) (w 0xfc48d493787d2 0xf6a550c0e701c6 0xb342024aa38406 0x10165138aa0859b)))) (q (q (q (w 0x2a8617688131545 0xbb4409820307a1 0x121c55043d1890e 0x2a8e24084949543) (w 0x2252552c2ed07b5 0x23ac35148958fae 0x2a9e402837b0e8e 0x2aa635788eb0ed9)) (q (w 0x141a555c4a11129 0x7da1dcc8c10772 0xca430541f78122 0x1fde25087f68a0f) (w 0x130a460c6330fe1 0xe9c3b844c383ae 0x1d0437387890d62 0x50c0b38496955b))) (q (q (w 0x2ac63568126955f 0xfa634983e90ec5 0x2ace32e83870d61 0x992041c2150105) (w 0xa6413342658532 0x9a614c826884cf 0x98a130c29904c1 0xa6440a42638532)) (q (w 0x238e22a88e2902b 0x18424d4c4511351 0x11345474611888e 0xc76229831c889b) (w 0x3b2229c0651409 0x115450b40ed854e 0x112e2258900940b 0x83a0edc29b03b5))))) (q (q (q (q (w 0x11e44fb420f8426 0x261e08989869203 0x23f226bc47b09ad 0x115452648fd854e) (w 0x211e152884688ab 0x254a4fbc2a514e5 0xa64422495388f6 0x217e14d885e908b)) (q (w 0x226208cc1190961 0x111c47544b1822a 0x116622c89049133 0x291a2bec2990af9) (w 0x114437e44498892 0x2b622b80ac8dfb 0xe9a22bc1f3127d 0xa9c50c43a7888e))) (q (q (w 0x229e14c88a6888f 0x1d62401c29d1005 0xa9c4904759854a 0x114622889d091d7) (w 0x244a22ac2a908a9 0xa7c2d449058532 0x226607988988b53 0xe9a22cc2a908b1)) (q (w 0x10b432e43a781e6 0x162c365465d8cda 0x244e51c87348b17 0x1c8639083e70e49) (w 0x40433780ef0d89 0x123400887ea81df 0x24fe05782649243 0x252a4e8c5851029)))) (q (q (q (w 0x7cc3f4494b87be 0x285e36786d10d96 0x270a40bc8170d99 0x270e42789f907ce) (w 0x1e6c3b183e70ef9 0x1c8639087309433 0x28e6169812910e5 0xb4c27e88c70921)) (q (w 0x231e1eb83db0726 0x291e16981290fcd 0x239a526c1fb03e9 0x7540db4a7381fa) (w 0x180c2d78802951f 0x25c3224ab588d2 0x5244c6464583f6 0x1b3a0a4c091110a))) (q (q (w 0x1b411a4ab781fe 0x3fc3fb86ca9573 0x196a55dc1d508c2 0x12843e384c30496) (w 0x1f8c1258ab48987 0x1afa261c4c30d22 0x79c014890b154e 0x1ec033810d118a)) (q (w 0x16232dc371084e 0x434514825502d2 0xdc41bd865b0456 0x20cc0db84690252) (w 0x169c2d6802b0f9e 0x130c15b885d0afe 0x61c0b682790526 0x192413b861704e6)))))))) (q (q (q (q (q (q (q (w 0x1d40ea81fb0c8a 0x2264345410d944a 0x1b2a0b4c67b0cf2 0x5a412587c71552) (w 0x19e41d3868a82d3 0x1a3c33e86850cf6 0x1f1c54986ca84ab 0x2fc0b482550496)) (q (w 0x1d40868645018a 0x20fc168410d944a 0x19144ec416985ce 0x4360a48107021a) (w 0x108212ac293111d 0xec421388050c8e 0xec40a486928763 0x289444782790526))) (q (q (w 0x2ab43674149821a 0x1d40a480c5017e 0x43455b810d144a 0x5264378a50821b) (w 0x1cac3658a5d0ed9 0x130e1c18a828763 0xfcc23484650a66 0x91c23d89e08aff)) (q (w 0xdfc3d087a30492 0x208c30788031392 0x194c52885a70c56 0x196e25081d50fae) (w 0x217233ec44101a9 0x1a2e213843f10de 0xf9c52d84c308d1 0x14cc0018551011e)))) (q (q (q (w 0xa8c01c80330afe 0x201c53485fb0a7a 0x130e05d8a5d0fae 0x1fa22bfc09510c1) (w 0xe0c32d83ef0a02 0x28a32dc1d50fee 0x1d2347c0710216 0x130c36547c78cb6)) (q (w 0x1e0439e86e3042a 0x1a42261c76d0e56 0x200c069824b0216 0x169c13c886f0fc6) (w 0x1843eb8a510fc2 0x1a2e0ea868b0842 0xf9c3d9857f03d5 0x1f1c261868b07be))) (q (q (w 0x130e5128075021a 0x3540698295024d 0x4c00a857f8882 0x244347868b80e2) (w 0x41c40c86c90d2e 0x12840758895046e 0x3fc36587f708c2 0x1d40ea84c30206)) (q (w 0xf5c0f544c3944a 0x200a3e3c3df07ce 0x10a41c185bb12c6 0x29a42d3827d04f6) (w 0x1f5c52887df0fc2 0x1cac3c0873d0dc6 0x52242ec0750cb6 0x1f1c42e876d0182))))) (q (q (q (q (w 0x2ac32d806300d6 0x289403a810d0986 0x196e55d80748293 0x104c20883ab0641) (w 0x1a5c06086c28757 0x15f40ba81770756 0xdec1bf83830bda 0x1fdc40382ad08be)) (q (w 0x1aec3638a171556 0x754055865b0d96 0x52407f810300ea 0x526512810d0986) (w 0x80413e8a371181 0x1e5c548890504ce 0x14fc3c487410dce 0xeae39780bb0ad6))) (q (q (w 0x1f8428882f70cc1 0xe4c54387c7094e 0x172c48a84150852 0xcc53483ab096e) (w 0x17e405d807b0072 0x1dc43678a9d14ba 0x1cbc3c487410dce 0x17b429e87d70c82)) (q (w 0xeae329860f100e 0x23a43cb8a911459 0xf1450282d30ea6 0xc441c983a303d6) (w 0xdc421384230842 0x17842e887e10fbe 0xe8c3e344c3900e 0x130c3db8a190122)))) (q (q (q (w 0x23a1d5c3ab0d9e 0x122c12584ef078a 0x129c17b88950a22 0xc2ea85510716) (w 0xfc01c80330a4e 0x1b3c49c80e5005e 0x14f42f0860f0672 0x194c3f087df0c82)) (q (w 0x1d0437387d7100e 0x18c03587c70156 0x289403a82150756 0x2adc0a48793021a) (w 0x150c429410d8292 0x10c1c184290293 0x2a6c3f087df11ce 0x271a1c5c7d70bf6))) (q (q (w 0x171c29a87b5033e 0x92412383b30b7a 0x1e843d18aab0fd2 0x194c307862b0942) (w 0xeae3eb864114be 0xa8c1c580070761 0x1cf439586cb0eda 0x297c1bf83830756)) (q (w 0x1f5c32087e10fbe 0x10a1c5c8070a7a 0xeaa0a4c3830292 0x1f843ef837f0706) (w 0x49c11b8a028757 0x185c13c8291056a 0x1d740fd888f0122 0x8dc52644c38d12)))))) (q (q (q (q (q (w 0x130c4478279056a 0x169c1d583e707e6 0xe0c1df44c38fae 0x1f843ef85a703b2) (w 0x281a1dfc7d70f6a 0xf9c3d9875f04a2 0x49c357814d077e 0x185c13c82930522)) (q (w 0x1e043c181fb111e 0x130e26186e30e7a 0x1f1c1ed8a391571 0xf7c1f381eb012e) (w 0x13be329860f0756 0x99c0f4897910dd 0x14cc0728019108a 0x20404386910aea))) (q (q (w 0xea442985bd0d96 0xf241e2807b0726 0x1d3c022836d05a6 0xdc41bf83830fc6) (w 0x2a6c29e85e10a7e 0x201c2b587e10fbe 0x1e0439e86e303d6 0x92c3ee45438e56)) (q (w 0x1534422808f09e6 0x17e420a88530032 0xec400080bd0852 0x1e0439e838b0eda) (w 0x17b429e87df0e56 0x1f841c1837f100e 0xe8c20f40018d96 0xdb418882e70002)))) (q (q (q (w 0x1f8c3a7804506d6 0x6bc3f08a9b06e2 0x8542a183c10f06 0x9e42c386728003) (w 0xad44e286af03be 0x8dc12786110572 0x7d43b685a70bda 0xe8c3eb8807027e)) (q (w 0x2ae41c9806100da 0x1ecc0f580950f8e 0x13bc395800107ce 0x60868a250986) (w 0x24c205ec189076d 0xb4c2c8836d0bf6 0x14a418885dd082a 0x1c2a6808e8717))) (q (q (w 0x29a40d5893910a6 0x1d5c3ad86a50d82 0xfc41eb88070a7a 0xf7c1f383f307de) (w 0x194c30787a10756 0x23ca047c2150942 0x1db43af83e710da 0xf5c1ef87de8357)) (q (w 0x1db4357842d0356 0x2ac06280bf011e 0x4512806b00c6 0x114436838a811f) (w 0x1f8454d87e30e9e 0x18c3e380ab0eda 0x13bc3af800100d6 0xefa0d5ca25021a))))) (q (q (q (q (w 0x1abc43780cd03ba 0x18c3e381ab0182 0x1cf4371800100d6 0x2894277872b0f02) (w 0x8dc22e408f811e 0x1ac3e3808f03ea 0x4512806900c6 0x40c07f86968003)) (q (w 0x6ae07f86be811f 0x25121c5c43f0841 0xff407f86c90cfa 0x4fc24782d307b6) (w 0x23c40c80eb0252 0x1b2a1d5c107012a 0xb2c2bf43b181fe 0x1a3c0538013002a))) (q (q (w 0x7ac1f38aab046e 0xeac11942cb80e2 0xefe083809103ee 0xeac1f9cab90f8d) (w 0xefc11b824f1556 0x1284329860f0596 0x41c048808f1032 0x43451283b101d6)) (q (w 0x1fb455542cb8002 0x18c03587c70762 0x451282cb00d2 0x29fc1c280428597) (w 0x14cc29685bd0a8e 0x9f431f4043800e 0x92c4aa8245112a 0xae2122c7d70b4e)))) (q (q (q (w 0x13c1c287b514c2 0x8aa027c7d70b4e 0x92c09f86930122 0xa442d48a95046e) (w 0x223c0fd8279051a 0xeae16586cf021a 0x2a5411b80130d1d 0x34c13c82950b52)) (q (w 0x19d4038810b01aa 0x1ec122804f0d26 0x201452e85f90852 0x1e243a086e70ee2) (w 0xce421388070a7a 0x3921dfc7df0fc2 0x1e5c015846d11ea 0xb6c3a9832906da))) (q (q (w 0xe8c3b183c505a6 0x261421083110726 0x1f842138371077e 0x201c2f0853d0fbe) (w 0xefe32886350c32 0x1c44e801b0641 0x2ec2fc8a69082a 0xe8c236877114ba)) (q (w 0x2443e388c70726 0xfbc1f887b71432 0x18d430783bf07be 0x1944329853d0bda) (w 0x1cbc3c486e7100e 0x1f344d382d08643 0xeac19043bf9102 0xb2c3678793144a))))))) (q (q (q (q (q (q (w 0xf7c1eb8a188643 0x31440287de8757 0x6c4ef448f817e 0x6bc3b180430987) (w 0x24e43c487410dce 0x3942f6877114d2 0x25ba021c8070a7a 0xf5c1b583bf0142)) (q (w 0x42c0218a0711a6 0xac02786930cea 0x10a41b880e5048a 0x29a43ef87e10a7a) (w 0x1b9c3b880c7100e 0x1b3c3c587890e82 0x123c39780690156 0xc84031806b0756))) (q (q (w 0xb2c512810d0f26 0x46c0038a788087 0x9240c980e5009f 0x16a42be853d048e) (w 0x9fc4038939019a 0x1cbc02180c10d62 0x18c03583ab091e 0x1e243a086e7144a)) (q (w 0xc8405582cb0d9e 0x2942021c2cb156e 0x1e6c381829d115a 0x12944558a1c8143) (w 0x18cc312811b036e 0xa8c5348033119a 0x1d0c37486d10176 0x14f43eb862b0f1a)))) (q (q (q (w 0x9f42b58585100e 0xa743988a5104f6 0x28b2063c70303aa 0x1d54194879914e2) (w 0xc441d18765125a 0x1dcc21f89850842 0x3342e886b3018e 0x1c0c0ea829d100e)) (q (w 0x1e543cd80a10e62 0xa7c36840a18086 0x293c30b89f8818f 0x1d5433b80451496) (w 0x10b442d8923070e 0x1aca086c7d70bf6 0x7ec3cd810d04aa 0x8ac09f8126821b))) (q (q (w 0x1a54126809103fa 0x29343688765126e 0xad40ec81dd046e 0x9dc13c81830f6a) (w 0x169c0868773111e 0x1e6c3c782150fae 0x28402180c703f6 0xb6c4b085f2818f)) (q (w 0xeb440385d114fe 0x2a6c3eb85fb1246 0x128c2f9410d8532 0x7f627584ed067e) (w 0x14d20a4c3870291 0x10fc359424584fa 0x14a418889de849b 0x1b4405d82a30056))))) (q (q (q (q (w 0x201c2f6853d0eca 0x31c39887730532 0x1c1e542cb8086 0x248c1f08409113a) (w 0x29fc16d88e3125a 0xb2c3aa837b1536 0x1d943c686e90ee6 0x17842e887d70bf6)) (q (w 0x31c3988299100e 0xb2e021879b0f2a 0xdb43cc8a470df1 0xc8633b804513ae) (w 0x17ec42d844906e2 0x1cc414c87950fae 0xdc41c383208757 0x171a190c7310532))) (q (q (w 0x25942d487db03fe 0xa6413f80cd015e 0x34c1948932877f 0x1140858529038e) (w 0x1c40e681df0cee 0xf941df86b303fa 0xc843f089d907c2 0x1ba436883ab084e)) (q (w 0x1d94050878d0e86 0x1cc414c87d70c56 0x10c3cd8795018e 0x1b420fec2cb080e) (w 0x29fc0868923077e 0xb2c20381fd0eaa 0x1ba43b287d70bf6 0x1e6c3ca878d0e86)))) (q (q (q (w 0x10c06387310532 0x1f7c4a58410821b 0x122a0fec8070bda 0x9ec27a8535094a) (w 0x10542be884504fa 0x16f43f5801b0032 0x201c2f683830292 0x52614c86530c1e)) (q (w 0x231c20a846d0ded 0x1f841ef83d70726 0x1c0fe84290292 0x17b431a860f0546) (w 0x194c52e8a690a7a 0x1d0c37488070ca2 0x25c1e082990f1a 0xb9c20f41498176))) (q (q (w 0x5243b983a307ba 0x6bc3c783530da2 0x2272165c79b012e 0xd7c22282f50076) (w 0x256416982f10da2 0xe8c1ef83ad0ee6 0x234c1bd8a9b1246 0x17ec2e882cb0eaa)) (q (w 0x43404b87d7100e 0x28406387310532 0x1e6c3ca878d0dd2 0x1ec0fe40a18086) (w 0xf943f040c79272 0x31c368410d8706 0x1f6c03d890e83fb 0x1b4414c89390b52)))))) (q (q (q (q (w 0xb2e39886b304fe 0x7f417aca530ec9 0x1acc3b9829f085a 0x2ac05f80c50da2) (w 0x14ca0fec0a10086 0x21c21485bd0986 0x1b443dd82f50546 0x29a4086853d0bda)) (q (w 0x1d0c3748765100e 0x1cc414c80ab0f1a 0x2a1c151410d8ee6 0x297429e84290706) (w 0xa6440380c70fc2 0x1e343a186e90e06 0xf5c1ef86d10156 0x1e6c086806300d6))) (q (q (w 0x7f402187310ee6 0x6bc0a440c78142 0x234c1a986d1018e 0x1e543cd8773021a) (w 0x1cc4050806b00c6 0xb2a063c04303fa 0x10c0fe80c70182 0x1b42050c0a10156)) (q (w 0x10c05080c781fe 0x45408b84fc8087 0x4361cc89e88143 0x526031806b0f8d) (w 0x1b220fec46d13f9 0x7ec32442cb81fe 0xc86236891085eb 0x80a1d5c0970835)))) (q (q (w 0xe8c46242039546 0x10260ea84e8877f 0x2092041c0831365 0x1c0438c87930266) (w 0x1afc47886cc8823 0x26fc362441b8d86 0x1d22082c1050d1a 0x3fc3bd41ab8356)) (w 0x112607f86c2888b 0x1a9a222c4450d99 0x1602247c6c301e2 0x261c3630266)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,69519986681169839070625824),(1,1805979736741068806),(19,66498447071048940483936400),(33,126456118911070),(39,2028404384168011874736454016098319),(40,53199119357155448965939336),(57,64382089098023535004270728),(58,95663820357678),(65,963870386016411671),(71,10469777441),(80,24830951459),(86,67962582269071984779177599206112337934),(90,85768014356507),(94,1058448729051619482),(99,8053858337),(101,212523165492200682788326650029407069528578917757329434),(102,3579091722753446117405),(106,8117346603139205382289),(118,86441664338046867269173273),(119,10470162465),(128,85771571437601),(130,10201727009),(131,10201341985),(134,13651072556336153288754),(140,111234457600773039487164461),(141,14905419600110310195234),(156,10846928735012546469894),(157,10847144907794660253702),(158,10847144912192706764806),(163,1040455772025569454),(164,85220272119897),(176,1040455770481934478),(180,68916852360328629752225946),(190,19949416053143706691256326),(191,10994736874783114616842),(192,10994736881380184383498),(197,8707921672960638042284),(205,12215058489),(208,1026919682966642856),(211,130307833036971),(213,13825064993),(226,792729752825872427),(237,1441182120080048145),(240,2271877479334687806636249575604240),(243,62870562861605474578579596),(245,1753174),(249,516126),(250,118209849516210),(251,101167352160409),(254,13355924651156800397354),(257,127008761389254),(259,532377691032703401500782886926),(263,103916131229846),(264,16443408563),(278,1040432681274720431),(290,123616354679162591376637986),(294,121510732693532),(298,102816619405466),(304,11584825526706189451290),(305,1414163272303001642),(306,1414163272303001626),(307,1414163272302936090),(308,1414162721943142426),(321,960671695881713977011655163933),(324,247606446115881701997610811420),(336,1396148323769171990),(337,10551947470165694996494),(354,14794739153262386675778),(357,15368724513),(358,119310770569368),(362,297137346941367964621597106216),(366,2028456387322359838346025126608906),(368,12027664488512367419398),(369,12027736546106405347334),(370,12027736550504451858438),(375,1914089222441812010),(378,1053945129424240794),(387,128107534688406),(390,65289705903524282327285908),(391,8412710711340798935190),(394,103366643867818),(398,12765628834200420605963),(399,12175256455500821782538),(400,13208413754460539248710),(405,8670987648019868377263),(406,8634067138824441004186),(407,1053962173465305230),(414,1058448728716075162),(417,1026942225639629000),(433,95),(436,936862535235256395),(452,2028478670243140771177216585777168),(453,120410617389210),(454,8412701699742960402574),(461,1824007332880351315),(467,2028481148238286051867616646258717),(469,1035948325248549047),(472,126450683093025),(475,102816619511962),(476,134704604283030),(477,8634058125027915120782),(478,127008023109721),(479,120960977658043),(488,127008761372879),(500,963853890657984601),(505,6752256010987332444249),(506,120406858768467),(508,2434136767347830231678982132613144),(511,14564376781),(512,14564376728),(513,990894733097410708),(514,5801279234161369737517631954739222),(516,1657386792527921199),(520,93700237342158465247608882),(524,8523422700980246069390),(525,70730204155664050361450526),(527,1026941125658214554),(539,125359158419656),(540,2028404386888390116774549011906566),(541,129207314784410),(542,1026942225773822109),(544,125359158263965),(546,15704342561),(547,11437373169657520111647),(548,119853277724705),(549,12987052816778052313120),(550,10551974491763392094230),(551,1540281106246066246),(552,12765628834750780792858),(553,12617998487),(554,86441406191725022686732313),(555,819706813254729758),(556,355810211233259542),(558,299615645240557876847072182304),(567,194620672491619),(568,1884387),(569,1917155),(583,119857237147681),(596,13208413748962376736809),(599,13282160193960348811304),(600,2028404386284037923462673126735878),(601,13282196226605859799080),(602,127008760987814),(604,12282282041),(609,3800308532600788828174),(610,130305953980587),(619,32947139713123221101887532),(620,1639371844329504812),(621,1540281106246066198),(622,130307833036972),(632,1058466322915647503),(635,120410617364555),(642,13726043988679308247090),(643,8670987648569691291822),(652,10551929453568162258958),(657,3367551376800435427685103380448792050972033058),(658,28454928446),(659,1751936541212622854),(660,1035945575932575886),(661,1769950939722104838),(662,1787965338231586822),(663,14315123789751604543522),(664,1823994135250550790),(665,1842008533760032774),(666,15089887040847405711394),(667,229255959691314),(668,3449143),(669,34156139261155254525624352),(670,3514655),(671,3547451),(672,123615100291544634567647238),(676,3318031),(677,1022431478515605702),(679,14462634693044667080710),(681,3514649),(682,3416349),(683,3514653),(684,3383583),(686,2547999),(687,12214599737),(688,127008023109787),(689,14499591230488700059682),(690,12212194965348715659298),(691,14794739135668052885538),(692,14499591248083033849922),(693,28991799358),(694,12617998506),(695,3186983),(698,117570471193471488694116358),(699,11031603344631304355874),(700,2150183021712667094620374800023562),(702,423371354281426970),(705,2744623),(706,3547439),(709,1035941169831927838),(710,3383607),(713,69823878784448976383066262),(715,3547447),(716,1040432681274695830),(717,3383611),(718,3416379),(719,1396148323836420134),(720,13208332681418425950255),(721,247606446115877198397983440924),(722,16443400371),(724,53330340937759),(727,3547457),(728,3468267139824309649430),(729,247613398103517356855681695750),(730,3187043),(731,8670956117324985655441),(732,3187015),(733,14942313105852063088706),(734,15052993570294320398402),(735,117570471175457090184601610),(737,3318099),(739,15089945614031377539106),(741,32039412254177977467748358),(742,2892111),(743,3481935),(744,3514703),(747,104576031436796394391986205),(748,10551929453568162258970),(749,3383639),(750,27506309415048039130251290),(751,3449175),(752,3514711),(755,240188780772735502628699062304),(756,3416411),(758,3514715),(761,247616118703174372530829410332),(767,18777373921608059924081185396179214370),(768,7896044177063005339680),(770,100949254004974105169363023),(773,1058470170803519662),(774,8375664084311025746090),(775,3449191),(779,102816485359770),(780,3416427),(781,1040455773166624934),(782,3481963),(783,8523413693780991590574),(785,792729752825061391),(788,11806195462790361382941),(790,203423811911730),(791,842269349196808334),(792,13872771265090003206240),(794,3416435),(795,3449203),(798,61479228956678916948735770943967002658),(801,3449209),(802,1035946124346056878),(803,126457998663854),(804,1053945129088696474),(805,128657021952174),(806,7859258829188887683222),(807,13651113082135461191735),(808,27918057534),(809,28186492990),(810,14315123789751940145186),(811,3800439155134609088574),(812,86441553801710807428620317),(814,8043483056850581823504),(821,10884029392041627942946),(824,810742502202146832),(831,57128644878783260614418486),(837,68914675383287264176119945),(839,6789108968389319205000),(859,14905419600110645796898),(873,102816485294234),(877,224307486441571),(885,819754099772031033),(886,120409073991837),(888,1058449279075868826),(889,1414163272303042586),(890,1035927981598785678),(891,32039412254177977467789318),(892,1053944579131490446),(893,1044962122311000233),(894,3357663246472329019406),(895,28723388447),(901,423371354281533466),(912,117660227149882),(930,891425031574052344718489354278),(940,11437526291494759424041),(974,1639370194860736556),(975,12322934001327489499206),(977,196819561537571),(978,125359158403281),(979,113813010628689),(980,113813011112078),(981,91276186993368266130579473),(982,16616688732437931716369072554770653190),(983,28411970586423007132172302),(984,126451421356128),(986,423372453860212768),(988,10551947470165694996502),(989,10552519497143265533974),(990,1058459725644046478),(991,932357836364963985),(992,1589804757080735776),(993,1292567181674283040),(994,102816283074587),(995,945838393240854617),(996,121508585685146),(997,837722313356206107),(998,1026940026482163865),(999,3383599),(1000,1585320401054597151),(1001,109415461452963107158966287),(1002,2892063),(1004,986403779665871002),(1005,423371354281492506),(1006,4464634535077439062072),(1007,3579091739248066805792),(1008,3579091737048506679328),(1010,3481959),(1011,3948067154217207840806),(1012,36574286196931022201487422),(1013,247614002861602096447494873094),(1015,3948026603128125538351),(1016,3468267135425726201894),(1017,8412692695292820635790),(1018,990895282853224588),(1019,36574175471425634928410672),(1020,1026937277300465809),(1021,3547423),(1022,1058448728514674830),(1023,269902968788123804504984715298),(1024,91277699689437103546294314),(1025,1441214006924009504),(1027,28723363902),(1028,113813010628679),(1029,85769423659067),(1030,792347517355601882278124781600),(1031,12322934001327489499150),(1032,1040428282691272873),(1033,125908511481958),(1034,11142315338119512449038),(1035,91282533294896190184472590),(1036,1179681),(1037,102266259095598),(1038,264949393987766175309473579014),(1039,67962582269071984779177599206112215050),(1040,111225640025567413313937456),(1041,8356652372349728772538716555444256),(1042,1396182408629731366),(1043,8412710711340798976150),(1044,2629947),(1045,86441664356061815668711446),(1046,1044962122311065775),(1047,102816283861146),(1048,1441184870067208224),(1049,3514721),(1050,8523422699330979070151),(1051,2580767),(1052,86322065391674),(1053,539769061058762446553242501160),(1054,1040449725382910154),(1055,120410416455834),(1056,3481903),(1057,2810143),(1058,423370803921633306),(1059,3800452647788931833870),(1060,1855517135364096048),(1061,1040432131183337622),(1062,8412692696942356586638),(1063,963869287847886934),(1064,117659958714422),(1065,14315123807345938333762),(1066,103366643802285),(1067,1491007),(1068,3652689537967054733318),(1069,3579091739247529934880),(1071,544987235649716256),(1072,120411020517526),(1073,1044962121573064870),(1074,67133518578305132504567109716080394274),(1075,968388282987126926),(1076,8486430115490425069607),(1077,1040432130981970062),(1080,981870484633411611),(1081,13208413754460270542886),(1082,128649773473822),(1083,128649773473888),(1084,1058472369826775214),(1085,118207567044679),(1086,66196252509633430609363084),(1087,118761685950614),(1088,14430150809),(1089,3468267126628559273998),(1090,102816686727321),(1091,3481969),(1092,69823878784447326914666650),(1093,129206173802669),(1094,1053962723422486682),(1095,103366643867802),(1096,8486484158686758821927),(1097,3039543),(1098,4464580491881910616120),(1099,102816753819802),(1101,247607957051759260403119505414),(1102,247615514018881117783834509318),(1103,1693419986251063352),(1104,91277847263391892178780174),(1105,828762947891413043),(1106,2069053383298060412922936460328966),(1107,1396148323836420118),(1108,10201014327),(1111,1058466322848465038),(1112,11806461176817576706080),(1113,1657439569421631536),(1114,127008761110703),(1115,12349530278),(1116,1058448728581857422),(1117,14161477815),(1118,1058470172078719165),(1119,129207382008015),(1121,1035927976296177703),(1122,120960977617083),(1124,96218677321870),(1125,788222854663643278),(1126,14942159963120948469775),(1127,1058466323049865370),(1128,9664077871),(1129,1035946125889749142),(1130,972895730905194646),(1131,1666395640982986802),(1132,1035947768244101210),(1133,129207784546474),(1134,118211594494102),(1135,120410617782426),(1136,1896072624640639014),(1138,1914089222441615402),(1139,106389641527148872540094481),(1140,1058466322915647686),(1141,11437373169657520209951),(1142,15235342503),(1143,3468402267056396288026),(1146,916185040805901156987932467227),(1147,68916704768358342830153928),(1148,1040449725517127830),(1149,123616539322239865447612450),(1150,26296202859679909463449626),(1151,13577312604388730871887),(1152,297137347494716228791800496162),(1153,127008090284239),(1154,94904624852840169098043423),(1155,12617969311018801094687),(1156,15975159621249294188566),(1158,13577312604388260962351),(1160,13208413754460270772294),(1161,1540348726613663766),(1162,12765561280205473407007),(1163,7933054830278254051511),(1164,500915750973232424705161973518060919259202),(1165,927843788289327131),(1166,102265051283483),(1167,127008761258150),(1168,487301631484064890391735115939970007236679),(1169,12987016787981905813536),(1170,73752592536779443454320793),(1171,8707921672962785788108),(1172,1697891148406128672),(1173,120960976576539),(1175,827013467077824878019646930958),(1178,86441110967250403264249873),(1180,3468267126628559306774),(1181,6936818043812901617694),(1182,1950092727538876448),(1183,11584825526706189361181),(1184,981897975645864011),(1185,927841582420713487),(1186,98967590600734),(1187,963870386016215063),(1188,252563344724350999822212349958),(1190,118211594076231),(1191,901329760518984575619112189995),(1192,810743601982406719),(1193,33853944681719847509622818),(1194,11806461196059500052505),(1195,118761685827735),(1196,14497276102),(1197,3383358),(1198,972895730301067417),(1199,1044962121573015718),(1200,12322848430735546228806),(1202,123314123386407213708361757),(1203,1378133375638200343),(1204,120960977182803),(1205,111838108835818465202454612),(1206,986391685037965469),(1208,1040455773099507878),(1209,1630361895557636173),(1210,13318999609771288756258),(1211,1855517135095595040),(1213,8633913996085943459883),(1214,123616354679158742280585245),(1215,127008090284233),(1216,118761684885527),(1217,120960977158219),(1218,14765744330),(1219,247605539200129040543652315146),(1220,522471439153643582),(1221,911193692718559914615343013959),(1222,102816619479190),(1223,118210050842790),(1224,101716571013289),(1225,12550774954),(1226,1044962122311327951),(1227,702645111263797276),(1228,1058466323519676623),(1229,120960977592525),(1230,981868288160776281),(1231,193138595101796550231355113478),(1232,103366643630231),(1233,8412701696994047139994),(1234,6937391252185562137352696987500616),(1236,12322906976431257542726),(1237,1062970472500002995),(1238,7600878270131204579382),(1239,118761685459027),(1240,1035927977034801206),(1242,819754099772031039),(1243,1058460275534569670),(1244,1058470170803527855),(1245,544759813907237043329574289551),(1246,120410080772283),(1248,13355924648406880313355),(1249,963869287847886937),(1250,1035926881885814886),(1251,13577348635934797389872),(1252,13577348635934797389871),(1253,65289410570967669760229521),(1254,12064621012759039246370),(1255,3948013103325701980174),(1256,15975362285431414972430),(1257,990912328639144093),(1258,13355929156955920621615),(1259,1058466322915647630),(1261,1589820702147141702),(1262,684613670324084766),(1265,1612347497450889254),(1266,8670996655768945770638),(1267,153825742750172195952898288667683769876514),(1269,96768767614991),(1270,124806315221163),(1271,70730646931632093518160014),(1272,828762948696850455),(1273,936862535235526801),(1274,127005942538409),(1275,4464621024276342235168),(1276,98967590600824),(1277,15828288317615749398550),(1278,13355924648408021327914),(1279,129205234262191),(1280,62871780364736984255660168),(1283,968375087236792473),(1284,1666395640378908759),(1285,124806650757288),(1286,2454441465010640245104871706296354),(1287,13872496542763753201720),(1288,990912328102273181),(1289,1035927977906790439),(1290,2292159898610742275262896285294626),(1292,14362214489),(1293,3367548648892281095422663763606074239930875910),(1295,11806425148020893278240),(1296,828762948696719399),(1297,927794302950825999),(1298,63),(1299,516143),(1301,14497276083),(1302,3948067154217476276266),(1303,86441553765684210439553055),(1304,27716730939),(1305,100066027577372),(1306,127558851551271),(1309,6126025544605040431963892701560870),(1310,127005942538415),(1311,423372453121941519),(1312,103366643851421),(1313,117269494108169190139822114),(1314,10847144907794660253719),(1316,788225053955334286),(1318,118210050850999),(1319,824254950418817166),(1320,4169387533112218869792),(1322,32039965665507388009037830),(1323,103916399558752),(1324,100065222270992),(1326,28413114347620815381717014),(1327,206716307021912),(1329,6491118844266153455190125421264910),(1330,8043744286519219970071),(1331,129660651740331165289259022),(1332,29319919523410516331724826),(1333,6863008500583537827867),(1334,66498483964537087903039633),(1335,8117382631936224346265),(1336,1053944579064004651),(1337,106389641527148872540086289),(1338,6826119564971933376608),(1339,13872496536165609562167),(1341,851283145185796126),(1342,113261912113209),(1344,7674566190327541407759),(1346,2028456387020017684960776139390982),(1348,7018293135022669957784852675117087),(1349,13208350699117684908079),(1350,13872987473606244515896),(1351,11142342361366476963878),(1352,1053944574902657067),(1354,98967590600816),(1355,1035889492785487943),(1356,927825092632322126),(1357,34155733495850322625019936),(1359,837753100084912186),(1360,1040455773166624918),(1362,1040450275608486038),(1365,36574175471425635465281592),(1367,1040455771018895529),(1368,810742502202245148),(1369,702640713217220636),(1371,7516987425),(1372,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2500905,get4 s2500905 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2500905 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc2224c4490ecd 0x1b12277c74706f6 0x1b122a1c767145e 0x23e04786a901e2) (w 0x151e03880930149 0x153635f837b0d9d 0x1b2a2bfc1d50565 0x66c15c45819222)) (q (w 0x164614e8a1e8b0f 0x1b4438d80b101d9 0x3b61b186950d66 0x198a2eac03f0985) (w 0x1e5a2fcc6730266 0xd841af831706f6 0x9e42b6461186c6 0x4cc38c4625856a))) (q (q (w 0x175436746338f26 0xa222eac7930e32 0x31c3bf463f8416 0x1c3c07f86b8818f) (w 0x19861b188ee8cb7 0x38a33ec0970469 0xd8c07340e386c6 0xf161b183c481cf)) (q (w 0x1192234c36308d1 0xd8c072446586c6 0x3a61b180e881cb 0x103a209c3630825) (w 0xd8c233440f86c6 0x118e1b1846288cf 0xf2a1e4c3630791 0xd8c1e343cb86c6)))) (q (q (q (w 0x10561b18414878f 0xd72344c3631045 0xd8c1af435d86c6 0xd6e1b1835a86bf) (w 0x1eba1b0c36306c1 0xd8c441469186c6 0x1abe1b187de8d4b 0x20aa380c36311cd)) (q (w 0xd8c2d8470386c6 0x1d7e1b187dc8b63 0x194a2b5c3630ad5 0xd8c328465386c6) (w 0x1e861b188068ca3 0x2112292c3630a49 0xd8c49c47af86c6 0x1ede1b189608f67))) (q (q (w 0x1d23ebc3631461 0xd8c4d2407586c6 0x1f7e1b1892e8fbb 0x1f9a3f0c3630fc1) (w 0xd8c4c447e386c6 0x1fb61b1885a8fcf 0x206a3f4c3630fd1 0xd8c3ed480586c6)) (q (w 0x201e1b1885e8fb7 0x1ed23f7c3630fdd 0xd8c51647b586c6 0x1fc61b187f09037) (w 0x211a22bc36308ad 0xd8c51f482386c6 0x21161b18a689057 0x3322bec3630af9))))) (q (q (q (q (w 0xd8c4fb40cd86c6 0x216e1b18a50908f 0x2aaa385c3630e15 0xd8c44a485d86c6) (w 0x10161b1840490bf 0x10a436c3631225 0xd8c000404386c6 0x21be1b18a9a8003)) (q (w 0x1fda22ec36308b9 0xd8c52e47f786c6 0x22561b18a729107 0x1e821b1c3630bcd) (w 0x17b43d045e794ce 0x22ae0e380749133 0x1ae2456c5e10791 0x1d2041c9470106))) (q (q (w 0x210c1e548c18392 0x231e16d83ca9087 0x119a471c03101cd 0x28f403a47d58faa) (w 0x239e2c882b5046e 0x78c0e189ed12e1 0x21fe04b887e91df 0x18ac233833f09d5)) (q (w 0x119a478c37f0bf6 0x392479c3730856 0xea42d9490b815e 0x6de0a881b6921f) (w 0x7400681510871 0x39c07281bb0372 0x10e610287fb0b0a 0x119a489c3a311f1)))) (q (q (q (w 0x191c46945cd8b9a 0x24be0bb879c925b 0x148a480c1591201 0x10e415b41b7836e) (w 0x298a21cc5af0572 0xaca498c5af0b0a 0x14c408d823904f6 0x4ac098816f02ea)) (q (w 0x16bc2c281bb0372 0x20cc23149338536 0x16a231c3e70f42 0x15aa02dc0a50f4a) (w 0x24e607489378ff6 0x2122266c34b0999 0x844290484992b6 0x216e14e885a8423))) (q (q (w 0x1eba4a3c1cd0f69 0xc14474494b82ee 0x75c3d543098612 0xeec1b741d7944e) (w 0x314033888c8777 0x25860c486f48f57 0x23f24b1c3990cc1 0x1784227496f815e)) (q (w 0x26261cc841492f3 0x3924d2c46d0f31 0x1cba2e9c5d30ff6 0x65c13349a783e2) (w 0xe641e54267833e 0x174e2e9835c9367 0x1aa24bbc95b12ed 0x249a4dfc7250c52)))))) (q (q (q (q (q (w 0x194a4ecc4c90682 0x109c23349df8c6e 0x13b44ad862a93c3 0x27b60c4862493d3) (w 0x122a4fbc1df056d 0xe643ee42d985b2 0x2082502c5b91407 0x20862928977110e)) (q (w 0x1eca0c2c1851491 0x7544bb4a178112 0x14de29b8650943b 0xfc0744a1f8732) (w 0x24f649e856a9453 0x342472c8e50a49 0x18742924a2d80e2 0x28c60a581c2945f))) (q (q (w 0xdac1b683231069 0xe1c23348358ff2 0x28e61bd8468946f 0x1e8210bc2170e89) (w 0xc5c47247458ba2 0xa3c145812691cb 0x291e18b8414947f 0x1c2438b8a498732)) (q (w 0x29243664a4b8e1a 0x193a524c6bf0d86 0x22448388a70a1a 0x18dc2ef85ef0b2e) (w 0x16f22f5c3990bd6 0x18121f0c3e107ca 0xdd42de45ef8e8a 0x19419e460586f2)))) (q (q (q (w 0x22b645687a08c9f 0x82444d4a5185b6 0x26c0aa80050332 0x16073809d0572) (w 0x26e1c0838510a5 0xdac1b683050685 0x5562368792813b 0x82651280f10c51)) (q (w 0xc160a280430ef9 0xd0e14682911529 0x70c4c881a91529 0x94454a43818426) (w 0xc144c64385849e 0x1600282b4860b 0x5c2a9853d0b4e 0x1a943d0895b0f66))) (q (q (w 0x1d043678a2501ee 0x1d8a314c7890dce 0x1ec31483ed0cfa 0xc141138229046e) (w 0x19f61c286930f36 0x19f40c1838104e1 0x89e1828229044e 0x1d8c1f6824b0c51)) (q (w 0x1ec0488a4d0d26 0x89e18282270f36 0x1e82114ca250ca1 0x28bc26043058bc2) (w 0xf2453286c28703 0x8fc39843c9889e 0x18a6512897687db 0x2894391848f1019))))) (q (q (q (q (w 0x19f62c2856a891f 0x1cba406c0f10d65 0x15aa44dc7710176 0x7c43d749099212) (w 0x9f43d680e4945f 0x1fec04282390476 0x15ac35289770f6a 0x99413d852e8f5b)) (q (w 0x290a529c0e10b7e 0x294c3d985b10aea 0x12c62b5853f0962 0x9f411d80350076) (w 0x169c15b82b90f5a 0x96415a47ad92b6 0x290e0a78153043e 0x272a153c2a703e5))) (q (q (w 0xca43d449cb8216 0x71c0ad87fc8f53 0x2fc067415b8312 0x294e01f83608ffb) (w 0x23060e681d51181 0x296e24284830a41 0x210e04488430a31 0x1ed2470c8e10ca5)) (q (w 0x3dc3624a5d84f2 0x1de207bc1070d1a 0xfd41e3410790ee 0xfd632985df0d5e) (w 0x1332346c2db1365 0x235c3b743418682 0x21de14e87a0899b 0x1d4a1f4c3e90ef9)))) (q (q (q (w 0xb2c3bb48d783aa 0x132e0c484ca8597 0x220a151c9370545 0x225c09348838532) (w 0xdc43f0415d82ba 0xa9e15389389367 0x137249cc1431319 0x11920d3c1a71326)) (q (w 0xe7420f44dd87ce 0xe2c04742c98592 0x25b6149896c94c3 0x20020fbc24f03ed) (w 0xa644854801854a 0x298e14e8a8e9217 0x332164c2cf0591 0x44c2bc40cd8532))) (q (q (w 0x7ce0f9841a859f 0xf2220dc2bf121d 0xafc54243c98782 0x243e0cb892e8af3) (w 0x10e2154c2a9074d 0xa74498429f853e 0x10e615284c2874f 0x1752261c0971259)) (q (w 0xa3450545d5944e 0x8fc35c492d8522 0x231e04488c6925f 0x111a498c98306b9) (w 0x256c2fd4a0b9056 0x1de408388e0944f 0x1a0c125873091c3 0x1bec0b3881094cb))))))) (q (q (q (q (q (q (w 0x1d1c05d871e94cf 0x2ec5234a698d7e 0x3f41be87ec948f 0x1dfc3d8863094e7) (w 0x24bc36846318efa 0xfb61f6870494f3 0x29fe38c823f0f35 0x197a541c86f0f35)) (q (w 0x1a3a32fc6cf03be 0x1f342a34a858126 0x2a3e0ef87b4950f 0x1d4a511ca230d89) (w 0x1ba549c6cf007e 0xb6c1e24a9b8126 0x2a8e0488598953b 0x11c427e81e91095))) (q (q (w 0x2a5c3a94aa788d6 0x1c5404486ca952f 0x2aae04487029553 0xf1448389ad1551) (w 0x26b61e2858b078e 0x98c00e8193059d 0x92c3684aa984ca 0xbf4065467b8cf6)) (q (w 0x78c0f289448197 0x9ac4c880a2955b 0x7ca55ac06500be 0x1643608399008a) (w 0x110c3d287cd0d86 0x100c0528427087e 0x27fc364807108a6 0x4c556808f0526)))) (q (q (q (w 0x47e08f80eb01ee 0x23c08f8a7b1481 0x23c08f8a7b1276 0x7ce03887fc823f) (w 0x110e38b88b10f31 0x1ba43a189e70f31 0x11e425084a50946 0x1142252c4ed09d6)) (q (w 0xb6c19044519132 0x2c405a869e8643 0x1b264388723016b 0x15f23fec27f0d45) (w 0x17c068487182ee 0x29ac38648b180d2 0x19d407d829e9277 0x1b9c3c4874111a2))) (q (q (w 0x1b442c5858093cf 0x3c435845818d9e 0x754275458b8d9e 0x1d5c190876c9483) (w 0x122a190c7730ede 0x2a0c3bf47579242 0x32c23249218eaa 0x17ec41882b508ce)) (q (w 0x156c2ac85550b4e 0x19e22aac27f0532 0xcec25d455b8496 0x11b439543338666) (w 0x26c438b46798e5a 0x29ae1f387e09363 0xb4253dc1771001 0xd824ccc9990612))))) (q (q (q (q (w 0x15ec0c04a838ba2 0x2aee2508a8a955b 0x2af633a80fb0d9d 0xe6455fc0bb0829) (w 0x277e4ef84fc9583 0xf2a49bc93701c9 0x159418f48099012 0x159623d8337033e)) (q (w 0x74e0e9802f053d 0x11dc3b48a090eb5 0xf9c1e2475b88fa 0x19d401786ce9413) (w 0x1e843f089fa805f 0x2b0e07f877c93f7 0x74c2b54ac58d9e 0xede06283b683a7))) (q (q (w 0x233a49cc93908e1 0x1a92563c06700c6 0xc141e54ac98112 0x7340ea88aa9597) (w 0xa7441087e09157 0xac4214acd83aa 0x22ec519484385a6 0x5ac25a4acf846e)) (q (w 0x282c28c416b892e 0x16bc3fd85970572 0x9ec4228a149417 0x9e4139869f016a) (w 0x289434b893d12ee 0x1a8434c86ab159e 0x1ac41d186a700d6 0x7ac04987c71456)))) (q (q (q (w 0xf9c4cb83ef07e2 0x23c35483df0d66 0x289450e86b0816b 0x1acc22e86a88f8f) (w 0x2d63588a25016a 0x2442cc80430d51 0x2d411b855b1466 0xe9c2b540b58d66)) (q (w 0x46c46686b103aa 0x10c4fa8ab10322 0x1a6435581f70122 0x8dc34b8a250d42) (w 0x1acc12482470ab6 0x2d434d86a91466 0x23c05a869b0f8e 0x156e03f87b8816b))) (q (q (w 0x1b9234cc02b1171 0x45e089811713fa 0x11463bd84510e91 0x1f4a34dc3d103d5) (w 0x1ee629286a50c3a 0xd723e3c43f1421 0x108418884270b9a 0x278420e45cd884a)) (q (w 0x174c2ac83110bf6 0x10762e680ab01ca 0x3922acc33b0ffd 0x1ed43fd81cd0d32) (w 0x83442545cd8ad6 0x174e0d4860c841b 0x1ecc49e825b0b61 0x1a66285893c8c1b)))))) (q (q (q (q (q (w 0x70c11685d304e1 0xc4447a45d3828a 0xe2c21f83930846 0x18823ffc0ab0fa7) (w 0x67427084d90a4e 0x6f43f8801b0016 0x1f942b5858513c6 0x11b41c083370a4a)) (q (w 0x13663a289a8833b 0x28f245cc2371439 0x117c20948f5846e 0x10ac429445f86b6) (w 0x24ac29b49978852 0x1dfa495c1f1145e 0x3f6368867701fa 0x1976380865d08c9))) (q (q (w 0x1e643f1806b1299 0x23c4bb494d8312 0x73452680bf046e 0x263c094894d038e) (w 0x25362b08795144a 0x1dfc07e842d0d5d 0xf5c1ef87cd0f7e 0x3b41888a250f1e)) (q (w 0x1e84236853d0702 0x28940b681890f32 0x1acc031806b0f2a 0x15840628773017e) (w 0x15b413c85cc81db 0xbca2e6c6d1144a 0x1bd41dd832f129a 0x1e8429e80e50056)))) (q (q (q (w 0x18c51280ab0b9a 0x203424386d1018a 0x1c6a179c0bf0da2 0x15844258765142e) (w 0x1b4440682f30f2a 0x2ac0318069017e 0x39c36842f3944a 0x1b42073ca250056)) (q (w 0x1736512802b0d4a 0x9e42e68947038d 0x17361798275144a 0x7345128a5d0ad9) (w 0x19dc36881c301f6 0x1aca4a3c8c9008a 0x237c3b985e70526 0x2ad405480eb0f9a))) (q (q (w 0x22403f87650d2a 0x17c0368a250f1e 0x3d405186948153 0x165429e80e701d6) (w 0x19402f80a9044a 0x28942b6827703d2 0x19dc368802b1322 0xbcc0af8129008a)) (q (w 0x251c09f871b1192 0x173404487648153 0x1b44518880d11f2 0x27e438d81a9051e) (w 0x1b4c0fd806500da 0x2a4179856d04ee 0x1e644e787728153 0x3d607d87b481cf))))) (q (q (q (q (w 0x4343b280a911a5 0x18dc3ca806d00ca 0x1dca09fc1e90ca6 0x1b43cc813f111a) (w 0x147c1df413f8152 0xac1b082db0eca 0xc440d689f902b6 0x4fc4dc832b0996)) (q (w 0x1e543aa87a10ba2 0x15b40fc84710152 0x9dc0fd871b0536 0x9d414889f8827f) (w 0x18bc4fc41a98da6 0xbce0c486d302b6 0xbca0d4c1890351 0x4fc40881e50092))) (q (q (w 0x6a60c480a90352 0x1e8429e880d01c9 0x1b44055802b017e 0x1c6a0d4ca250352) (w 0xad428c82370456 0x7042d3853d018e 0x9dc4ad87a104f2 0xe8c036876504e6)) (q (w 0xac062888d0f56 0xbce0d486d1144a 0x39c3cd837b0efd 0xbcc3aa8a250056) (w 0x93c09340e78352 0x1a540fd822b04a2 0x1e3c04480810e36 0x3ec4fb42f380f6)))) (q (q (q (w 0x19dc3cd827304f2 0x169c4c780ed008a 0xbcc3b28a2512b6 0x2a40e086d10306) (w 0x3ec072436181ce 0x13f42128773081a 0xc441b081e900da 0x1e841c086370a7a)) (q (w 0x186c3ca846d0ca6 0xbcc3b2898f01da 0x1b4451287990056 0x2a40e0818302da) (w 0x11cc07380450cee 0x3f435240ed8352 0x39c02280ed0da2 0x18a2073c02b144a))) (q (q (w 0x3f653c80ed8cbe 0x1cbc405858b0f69 0x13b4158885e8353 0x256c31584ab06f2) (w 0xbce01f89368383 0x10521b0c5d91495 0x1caa18cc0b90632 0x2aa21dfc72f1222)) (q (w 0x147e0a981f10472 0x28bc0f881b51211 0x277436842a5854a 0x9840c982b68b9b) (w 0x8e410c852f04fa 0x98629f85af0476 0x21f230dc80b0e5d 0xe8c446465f8216)))))))) (q (q (q (q (q (q (q (w 0x1a560cd89768cef 0xbba3b2c1f10b61 0x1d44177c52508da 0x12f23d5ca250e9e) (w 0x149430e88e511b2 0x1d9c1f387729017 0xf9c4ed84dc901b 0x12844f1487d885a)) (q (w 0x17fe1c185fe91b3 0x1c7a484c4270d5d 0x24de397872510de 0x1a4c38c823d0ec9) (w 0x251e0f8894a847b 0x1c62166c2c70599 0xa1c3da494d90de 0x92412385ff0a6a))) (q (q (w 0xe0c4b2871b08ba 0x1b5438884690e32 0x10bc42b83df0e0e 0x263e42b8a270d3a) (w 0x1a744c780f30d71 0x1a7408186ae931f 0x1c3c1ef8857131e 0xc1618284da931f)) (q (w 0x263c061806101a5 0x24244c789d30526 0x1c3c1ef868101f2 0x1c420144db90ae) (w 0x1c3c1ef86af084e 0x3fc201c98f10ae 0x262226dc4db0e1e 0x2e407289098036)))) (q (q (q (w 0x1abc17b89970a4e 0x14f418280870fc2 0x3fc4dcc7a10bda 0x7ac3d085e10792) (w 0xf7c38386d50e22 0x273e38686b90e1e 0x1fd24e9c0ff0e1d 0x1c6444a8663004a)) (q (w 0x274c35784270cfe 0x273c3e687a11066 0x1c3c4c783df0e26 0x273e38686b910ae) (w 0x66c4e9c45d0e31 0x1a0407c83df0e36 0x136c4e7870f10ae 0x11ac34d44db8d72))) (q (q (w 0x16f41d487e70fba 0x9f42b185350b82 0x139438a8709056e 0x1c4438c87e91472) (w 0x169c38287070daa 0x1e842f0895b0bf6 0xf7c38786af0672 0x142c124824705fe)) (q (w 0x91415b43a98e36 0x1c641c185ff0b7a 0x9241d485110a02 0x1b5438889d3048e) (w 0x169c38d87050e0e 0x1abc19c895b0c82 0x25da122c3df0e1e 0x142c2de827d11f6))))) (q (q (q (q (w 0x1a6628085030d32 0x17ec07f82450fa1 0x215c38783df12b6 0x94a122c4db0d72) (w 0x2ac3d942138426 0x111c2cf86ba84a7 0x185410b85048d37 0x8ec2b385350c72)) (q (w 0x157c4df42178472 0x8fc49485128acf 0x3c405882f28c73 0x884522821e8fa3) (w 0x1c3415186b88fbb 0xf9c42e47e98e0a 0xa9615282a691f7 0x1c3c1ef865b1365))) (q (q (w 0xe541d987e69253 0x17cc17f82d88fcf 0x1c4438a89b10fce 0xce44c780c90e0e) (w 0xf7c32d87e10d5e 0xb66329860f0e1e 0x100c1d983a90a21 0x32438387110be6)) (q (w 0xe0c19c86530c86 0x198c200810b08ba 0x1abc4c787e1070e 0x289438787190e36) (w 0x265a1d4c3df0cb6 0x1c440f583a9140a 0x194c2ef86af0e0e 0xf7c32d87e10706)))) (q (q (q (w 0xea63878719144a 0x1f405c8527132d 0x266435280e50e1a 0x1a04239802b0d72) (w 0xbb43e683d106da 0x24a429e83830752 0xf7c35787a10fc2 0x1c1c36a8711090e)) (q (w 0x289438787130cb6 0xf2203ec7190e12 0x1a6431f43a99372 0x1d7c0ab819905fe) (w 0x66c2c3895510be 0xea40f587cd0d02 0x177c2d3871b0d72 0x194c4ad87e10856))) (q (q (w 0xf7c38688570d5e 0x196c38386d50e22 0x1c3c4c780c90e26 0x217c17f85f28753) (w 0x1c1c388819b113e 0x194c321898f0192 0x1c3c35787e10672 0x1f3438d865b07be)) (q (w 0xbfe1d484070e26 0x1c2403e899905b1 0x914085866306fa 0x1c4c17f81eb0802) (w 0x1f841d48407131e 0x215c38783df0cb6 0x263c085824480fb 0x1f216cc07d059a)))))) (q (q (q (q (q (w 0xe1c38c42ff859a 0x1c3c32d83df0fc2 0xbfc085866310ae 0x253217fc4db131e) (w 0x1c5a1bec3df0cb6 0x10543de84f50702 0x6c331870904d2 0x2ec01680350032)) (q (w 0xac32885e90b3a 0x26ea134c65b0546 0xd9c1b580c1079a 0x914384809f0646) (w 0xb341ff898f06fa 0xdc4357842700fa 0xf7c42b865b0fc2 0x149c04d409f8e1e))) (q (q (w 0x10a400382d90cc6 0x1c34151888304d2 0x1c1435787e1013e 0x1c441ef86b905fe) (w 0x1c3c32d87070daa 0x34a03ec85700fa 0x1c3a04dc27300be 0x27e32d8709129a)) (q (w 0xad2122c07b074d 0x10c3bb4269847e 0xb3623f8481105a 0x49409089b512a2) (w 0xbfe49e82d98246 0xdf616c82cb0f69 0xea611f83e708b9 0x201c1ffc5ff0fd9)))) (q (q (q (w 0x9e413d8521084e 0x121422e82ff07de 0x1cec370848308ea 0x1e3c3c5877705b2) (w 0x85409081250dd6 0xb3438942ff8246 0xb3639482cb05fe 0x1dac086825b12c5)) (q (w 0x125c213843f138a 0x9e431b81290a42 0xdf432987f10d5a 0x1204242847f019a) (w 0x4840ea87770906 0x5dc3c58123024a 0x1c4a086c2d900ea 0x121c3f881330086))) (q (q (w 0x5dc3c581d50eee 0x26a217fc2d900ea 0xb4c1bd8a630b06 0x125c24a874d0252) (w 0x1dac17f87831026 0x1e2c3bb848108fe 0x1d7416c807502ee 0x10fc290410d821a)) (q (w 0x3341be86ad04f2 0x62c0ea8787021a 0x121423f82cd00ea 0x1ddc16c81230906) (w 0x201a086c7290f16 0x40a587131182 0x1d343388995008a 0xb642408923146e))))) (q (q (q (q (w 0x251437f88330f1e 0x11fc09181250242 0x62e16587770f16 0x1bac166c82d0001) (w 0x109c52d8279127a 0x48416584810316 0x11fc3bb8123024a 0x62e3c782d90f16)) (q (w 0x26543c780010dd5 0x120423f89230e9a 0x4940908a1d0eee 0x256c2fd82cb0246) (w 0xb643c5818b00ea 0xdf6213852085ff 0x1d442d827905fe 0x120c24282cb0316))) (q (q (w 0x1d20c5c78b05b2 0xea442d8713059a 0xa4c356878f0206 0x121423f852104f2) (w 0x1ddc16c84830902 0x62c427810d0f16 0x43609081250246 0x432166c07101a5)) (q (w 0x4944e1410d884e 0x1abc0c581230242 0xb2c086877705b2 0x3ac01380ee821b) (w 0x1b3c53c8a1c804f 0x4860bb843881df 0x4341e783fb0fe5 0x49608682d08247)))) (q (q (q (w 0x209a0c5c10d0f99 0x43421b42cb821a 0xb6608688f685a3 0x1e92093c10d024d) (w 0x43421e42ff821a 0x10060868440879f 0xe32201c10d0831 0x43420f438d821a)) (q (w 0x107e08685928833 0x222221bc10d1099 0x434187443d821a 0x110608689a2861f) (w 0x16a0b4c10d02d1 0x43451f405b821a 0x276086809c88eb 0x1fe20d0c10d0341))) (q (q (w 0x4340ae447f821a 0x1206086883482bb 0x1a2a241c10d13c9 0x4345434485821a) (w 0x149c1408282821b 0x251c0f880b30fde 0x23aa059c12b0262 0x86c4bb42818abe)) (q (w 0x1cd4044886c8507 0x20140bb838089b7 0x1c7414c82c1057a 0x160e3a28a528533) (w 0x161e15f82bd157d 0x160e15e82bb0b05 0x3fc35e45938e66 0x1d0c3a088470e72))))))) (q (q (q (q (q (q (w 0xaec50445e98dde 0x24443a1463f857e 0xb0415d86530c1e 0x19c639e8a250e82) (w 0x1af214dc29b0f41 0x136e14d85e109b6 0x1c7435e80f90ab5 0x193c34287370e72)) (q (w 0x17a42018123115e 0xbb4481829b0a7a 0x3e633884db0ac2 0x1af433388950e71) (w 0x17a43a080f9008a 0x240c1ef829b1066 0x80a07cc67109b6 0x240c17680f908e6))) (q (q (w 0x1ce207cc67109b6 0x1ccc14d85d10f3e 0xaf415d874101f2 0xafc16089de81f3) (w 0x24fa14dc1e90407 0x22642c342c184fe 0x8c226dc6bd144a 0x22bc47687411172)) (q (w 0x1af407f8a250056 0x8c607c87070e72 0x39412d88e70e81 0x14f40f485af0462) (w 0x289437f82030ad6 0x3e438386bd01fe 0x136c39b86710e72 0x19c12988ce8407)))) (q (q (q (w 0x3fc512820300f6 0x136c39b87390d7a 0x6bc26d87370a0e 0xb6421042038e3a) (w 0x80c2c94231864e 0x160a101c6bd144a 0x20f2129c6bd144a 0x57216cc90305fe)) (q (w 0x223c4c688bb1116 0xca407c8707119e 0x80c1298733018a 0x1a8414b812682bb) (w 0x10b44478143112e 0x26340fd81f50ac2 0xaf448183df06c6 0x1ce435e80ff057e))) (q (q (w 0x1cdc07c87070ce2 0xaec01f86fc83eb 0x1cdc35e8a25057a 0x2ac447425382ba) (w 0xf9c35085dd0526 0xaf415d874310fa 0x1ce435e80ff057e 0x1cd407c87070e6e)) (q (w 0x574129873303ea 0x25c383415d8406 0x2b2c39a41f581f2 0x289415f82bb03ea) (w 0x2b2a0aec15d00f6 0x1cd20fac2bf0576 0x7d603d81f5012e 0x1cfc2b082f50531))))) (q (q (q (q (w 0x19c407c8707035e 0x178431f87428407 0x1ce410187350f42 0x1af42c9815d144a) (w 0xa6c425415d944a 0x19c40ae86ef144a 0x28940fa80f90e0e 0x2f207cc0f90e0e)) (q (w 0xc94092415d818a 0x392101c2e903eb 0x25da129c0350172 0xf6207dc1df01f6) (w 0x122c27e82d30726 0xa6e3e180e48533 0x119a15dc2270e5d 0x25c20f42bd86e6))) (q (q (w 0xc3a15fc4c30746 0x1b4c09342ff882e 0xc3e0c4815b0c5e 0xf1a193c39f0c99) (w 0x1f0451b43638836 0xabc1ff41098212 0xa2421683d981f2 0x244a1ffc1d903ba)) (q (w 0x261220dc61f012e 0x11b41c084678622 0x10b427744c3944a 0x24f2216c6af0fc2) (w 0x256c2d3859114fe 0x29f450e429d853a 0x1c4414f44db8ea6 0xfc0dd81110506)))) (q (q (q (w 0x1494420856b08b2 0x28740ea8a7901f2 0xdc293455b89b6 0x1cba2c1c0f9007a) (w 0x6f40b6825904e2 0x7a410086550b06 0x1e6c53f821f100e 0x1e2437387190c66)) (q (w 0x194c29c84db0ab6 0xa7413c85251082 0x6f400e80e48ab7 0x1adc07785bf119a) (w 0x104411182010caa 0x201c29c88410a7a 0x194c29287a1053a 0x1b9c3c481af0c66))) (q (q (w 0x3e453f879b0e32 0x62c23f854a8823 0x1a4c55282ed076a 0x1fc0f588f91542) (w 0x1c64352851900f6 0x14ba176c7a10a7a 0x88c10f85bf0402 0x74417681b30066)) (q (w 0x201c29c81cf11a2 0x1b9c3c48653053a 0x104453f879b0e32 0x1ec20141cf81f2) (w 0x25221dac1eb05db 0x2b2c1f280170016 0xe6418286a50f66 0xbe4288441181f2)))))) (q (q (q (q (q (w 0x16ca253c4a70916 0x103c20a80170f6e 0xfac1f1889d0dfa 0x103e51280f90732) (w 0x14465128a6b0da1 0x15aa2a5ca250f41 0x28943f04587944a 0x94c2df89968b27)) (q (w 0x1f84357853d06ee 0x16ce51280f90f42 0x116c4cb82f909b1 0xb722eec0f9144a) (w 0x157407142dd81f2 0x1df2071ca250442 0xe122aec42709ba 0x31445d8277030e))) (q (q (w 0xc1c4af45e983f6 0x289430d893c860f 0x54c027890a8c7f 0x6a429e81ef0326) (w 0x1ecc3ed857d0c7e 0x1b3c3c486e70f42 0x162c30d86b10e5e 0x2ac027ca2501f2)) (q (w 0x19220a9c0c1018a 0xd5c3f041a9844e 0xfa40f7ca25115a 0x1d8c34980810d4a) (w 0x206512877d01fe 0x1cbc30d891d0fb5 0x1b40f481530716 0x186e26381c287d3)))) (q (q (q (w 0x5aa31fc41f0755 0x180a0b5c599028a 0x29fc3b1855d1416 0x106453088dd0f36) (w 0x231451286cf0e32 0xfa4032815303f6 0x2a4c56443e980da 0x241a301ca250d9e)) (q (w 0x19263b183931432 0xba4474838f008d 0x54c20b838d05a2 0x2cc21f86b08c9b) (w 0x1e5c29288411142 0x105c1c6802b0c9a 0x1cbc0a987890dce 0x2ce51280f900ea))) (q (q (w 0xd944678473028d 0x6a20a3c153084a 0x2284397864f83f6 0xd940a3849d0252) (w 0x1e5c21280750056 0x233c292884108e6 0x13a0a3ca2502a6 0x118c3be404f923a)) (q (w 0xba41b6879b06e2 0x108421381470832 0x289420d876302a6 0x12fc2688520828f) (w 0x14dc21184ff0622 0x18740a383930166 0x2a443f7852504f2 0x7c40a9879708e6))))) (q (q (q (q (w 0x2ce51280750e5e 0x2cc45f864d119d 0x12643c940b382a6 0xd9620b838c828f) (w 0x11b4094830b028d 0xb4c27e822506da 0x194c56586350a72 0x1d8c1c980890ca2)) (q (w 0x11cc3cb86cf0746 0x51e51281530906 0x5ac3c9846d13bd 0x19c1c981470e32) (w 0x54c24184730f2e 0x28941d08323024a 0x73407a899e828f 0x9643f181c70016))) (q (q (w 0x206c094816d02f6 0x5ac15d87930df2 0x6bc1a986e70c9e 0x11cc3cb80670d9e) (w 0x51c18881530906 0x3d607c8a250056 0x1df40138a1908d1 0xdb42ed83710bf6)) (q (w 0x1e4c24082e90c92 0x1cbc13b816d1036 0x51c07a871903e2 0xe8c1888323024a) (w 0x1b3c03680610742 0xac241879706ca 0xd942118a2502a6 0x108a07ac1530056)))) (q (q (q (w 0x51e0a98365028e 0x178c3fd80270a31 0x206c3c984810c92 0x266c13b831102da) (w 0xe840f8872f0846 0xe8c3b1806d00c2 0x1e5c1b280f50d9e 0x28940a381530906)) (q (w 0x2af423f836c804f 0x14f43f180e505a6 0x130c3d0812904be 0x89c15d87930df2) (w 0x51c01387191096 0xe8424183650f2e 0x19c0a986cf00da 0x392013ca2501ea))) (q (q (w 0x14f430e86350ffe 0x1e842928651009e 0x28943c986cf08da 0x1df42aa890a828f) (w 0x109c21f86b1123a 0x2af40a38797117e 0x1b9c42582270576 0x19c367806d0f12)) (q (w 0x3e4013804501ea 0x3d455e86a4828f 0x1c640448027008a 0xe8c3b186cf028e) (w 0x120c3254027944a 0x3d60138153008e 0x51e241884311d1 0x22f20b5c3930c96))))))))) (q (q (q (q (q (q (q (q (w 0x22fc0d18a951272 0x223c1078329076e 0x1b403381530352 0x1b3c562816a8347) (w 0x1d8c1d0815308fe 0x68c38c80270746 0xbc03a40f581ea 0x2052017ca25004e)) (q (w 0x289403a87970cfa 0x5ac023848282d7 0x9c03a815311a2 0x289401780f50e5e) (w 0x120401588a0805f 0x19c11a86470252 0x289403a806d0742 0x21043978797005e))) (q (q (w 0x289407a80270a4a 0x2cc0aa84fc82d7 0x18d40b5871903e2 0x9c1c987970ca2) (w 0x2ce51280f50e5e 0x141c474843d08e1 0x3d4017847f0166 0x9e0a983a1004e)) (q (w 0x1e6a017c1530716 0xbc02740b38aba 0x54c01387d8805f 0x9ca013c3e9005e) (w 0x1752017c15307d2 0x107c15f827702da 0x6bc013875302a6 0x1d8c05988c481eb)))) (q (q (q (w 0x1b3c22c807b01ea 0x9c3a9895b0bf6 0x2232059cac5144a 0x9c0598075067a) (w 0x1a4a059ca2502a6 0x180c22a87190bd2 0x14f43b182930b16 0x1d436787530f42)) (q (w 0xe8c0178a25067a 0x3d60a980270166 0x232a0aac343005d 0x1d401586750282) (w 0x1d4c30186a511c6 0x1b3c04487a10a7a 0xa4c2c5416b944a 0xf2c54b815502d6))) (q (q (w 0x3d432787190112 0x1d8c1c9802f0d9e 0x1e842f080b30746 0xfa45128153004e) (w 0x2ce2368796805f 0x20636780810ea5 0xdcc16d87b70fd9 0x14cc2b983e10276)) (q (w 0x2dc01d81ef0a62 0x174422c87b30d4a 0x3fc07c8a250f42 0x16c429c822502a2) (w 0x1d4c3c486e70ca6 0x1cbc0f880270efa 0x1b3c3b18089005e 0x20dc16040f5944a))))) (q (q (q (q (w 0x1441c24155889a 0x42c00a868f039a 0x12c54989e7053e 0x1b3c3c486e700ea) (w 0x14651280f90122 0x197a0b5c84b0085 0x49454989e7004a 0x5ac1d0807500a2)) (q (w 0x15ac027807100de 0x3d438c809101fe 0x9c0a9877d0102 0x28941f486cf005e) (w 0x54c04b863e80a3 0x1be02883a3004e 0x1b3c349807f0479 0x13a040ca250e32))) (q (q (w 0x1bc0408a9b00e2 0xfa4017872f02a6 0x256a017c0510746 0x2894357404f944a) (w 0x1be512896280a3 0x38a040c0bf04a9 0x3d6397889b03e2 0x54e18b894f13f9)) (q (w 0x6ea0b5ca250c01 0x28940dc41a3944a 0x6e651281bc8353 0xada0ddca250571) (w 0x289415941bd944a 0x39651280e483df 0x882074ca2501d1 0x2894111420f944a)))) (q (q (q (w 0x88e51282b48443 0x87a11eca250d11 0x2894112421f944a 0x95651286a4844b) (w 0x16c212fc0f91039 0x28943af42b3944a 0xade5128652856b 0x14b215cca250a49)) (q (w 0x3e400142bb81f2 0xafe07c85308007 0x207a185c0f90a65 0x2462191ca2501f2) (w 0x3e42f9434381f2 0xb1607c82c486cb 0x214a1c2c0f90b75 0x3e42de43a181f2))) (q (q (w 0x105e07c856887d3 0x14aa20dc0f90a4d 0x28943d9441f81f2 0x11565128934887b) (w 0x1d2234ca250cad 0x3e42a04075944a 0x5f607c817c8933 0x1fb225fca250fc5)) (q (w 0x289451d44c3944a 0x289407c8a1a8a4b 0x14ae51286fc8a4f 0x2332296ca250f69) (w 0x3e42df453181f2 0x14de07c85748a67 0x135a2a0ca251035 0x28943f844d781f2)))))) (q (q (q (q (q (w 0x157607c89648aab 0x21122b4ca251055 0x3e4154456b944a 0x3e451280ac8553) (w 0x15d6512885c815b 0x217a291ca250a45 0x2894437458b944a 0x1176512845c8b63)) (q (w 0x18922ddca250fed 0x289433045bd944a 0xa7e07c829e8b7f 0x239a0dbca25036d) (w 0x289423145d5944a 0x176e07c893288c7 0x12c651280f90961 0x1651280f90009))) (q (q (w 0x29422f1ca251041 0x28943d645e9944a 0x3e41c445f381f2 0xfe607c83f88713) (w 0x179a300ca251485 0x3e41f045e7944a 0x180e07c860487c3 0x23921c0ca250701)) (q (w 0x28944f64605944a 0x17be51285ee8c4b 0x22b21faca2507e9 0x3e44cf463f944a) (w 0x192651288e08c8f 0x2a3a325ca251241 0x289449e464d944a 0x17fe07c85fe8c9f)))) (q (q (q (w 0x14ea065c0f90195 0x2894151453b944a 0x110e51284428547 0x74e51280f903a5) (w 0x2872228ca2508a1 0x28945394651944a 0x195e51289e88ca7 0x282a32fca251155)) (q (w 0x28944604661944a 0x19c651289fa8ccf 0x107233aca250f71 0x28940ce441d944a) (w 0x2894179419d81f2 0x986512826085e7 0x183233ec0f9132d 0x2894495460d944a))) (q (q (w 0x136651284d88d03 0x15fa342ca2514d5 0x28940e0457f944a 0x3be51280ee8383) (w 0xea2344ca250d29 0x289431c43a9944a 0x9a651282688c73 0x1fa2345ca2511f5)) (q (w 0x2894565468f944a 0x1a6651287648d2b 0x24da182ca250609 0x289451446a1944a) (w 0xbbe51282ee8d4b 0x2282356ca251015 0x289442446af944a 0x1b8651287dc8d7b))))) (q (q (q (q (w 0x26e204fca25013d 0x1f4207cc0f9144a 0x28943f346eb944a 0xa0e51282828ddf) (w 0x3ea129ca2504a5 0x289414d40fb944a 0x159e51285668537 0xf62084ca250211)) (q (w 0x28941ff43d9944a 0x10b6512842c87ff 0x156a26dca2509b5 0x28940e7455b944a) (w 0x1bf65128a1e839f 0x193a208ca250821 0x9740d447078f8a 0x161407281bd04bb))) (q (q (w 0x21dc2c3853d0b5e 0x1c76057857c8e27 0x296208ec11d0295 0x52e296822303be) (w 0x1f52394c5870b5e 0x51e0a3851906e2 0xe82399c0890879 0x1ac06847358836)) (q (w 0x15d443d88728e6f 0x12ec0cb817c8e73 0x83a0bec31713fa 0x65e11f851509e6) (w 0x88c13282371145 0xc6e18d89c08e77 0x4e609c841f0ae1 0x9ec39ec41b0a5d)))) (q (q (q (w 0x1cfe37387890e5e 0x76131801d04c9 0x8663ed82190879 0x9f43f28637042d) (w 0xae415b862908da 0x1e243cb88070a5a 0x23f41da42178dce 0x226c39781f101ea)) (q (w 0x99600c82ce84c7 0x165c0bd86010961 0x161c51782a30b4e 0x1e4c10b83b58fae) (w 0x85e3cb86e70f12 0xf443a983b50be5 0x1e5c3738789042e 0x9f4327421788e6))) (q (q (w 0x3d40428771042e 0x7c444d88fd03d6 0x3fc35d42178e5e 0x8c14b80d8876b) (w 0x10761bd841c852f 0x1be20cec19d05dd 0x152a08ec18f023a 0x1a520c7c2db1506)) (q (w 0x269c38c440d881a 0x1d0e11b86288e83 0x28e410283011201 0x169c2fd81bd0376) (w 0x90c03f80e28e8b 0x83610685988487 0x9a2121c1f10485 0x19f23a6c6f31052))))))) (q (q (q (q (q (q (w 0x155c065475d8a66 0x14426185a90a5a 0x2c605880cb8dfe 0x15a410d870701c9) (w 0x155e2a5853d0506 0xdcc1ae83350985 0x1d121b9c54b0ba2 0x1c1e27684eb033e)) (q (w 0xd7a3afca3d00e9 0x19f2277c61109de 0xd7400582f90836 0xd6e129840b06b6) (w 0xe821aec41f0a9d 0x94c29985b307de 0x782205c54b0a7a 0x209413d827d029e))) (q (q (w 0x1d20f0c269100e 0xa7c2c3454f85e6 0x78e0f188188c23 0x17023b2c5310235) (w 0xa5c093476b883e 0x1ec110429780e2 0x240a3bbc1330e72 0x492091c4030246)) (q (w 0x27442c3478385d6 0x1d23c3c77b0e4a 0xec43bc478b8df2 0xed61da87248763) (w 0x7240e581630341 0xe8c0608a608f1f 0x5408647a1811e 0x1eb623f836a8f4b)))) (q (q (q (w 0x29c05280130425 0x1c2c1568698814b 0xd241a68a2c814f 0x84c43f81248427) (w 0x1ac07b808f01d6 0x12121a4c3cd0606 0x13621e6c54700d6 0x6ac3d0844906e2)) (q (w 0x22c411a47b385a6 0x1ecc22289d90926 0xb2c0c5834d0696 0x3ac04a834907ae) (w 0xbc43d0808f01ee 0x1ac10942cb8606 0x28bc05582128693 0x3ac1c8834102da))) (q (q (w 0x196c26c8445076a 0x11240d5837105a6 0x1e8407b808f0606 0xd241ee42138596) (w 0x3dc0c5808f01d6 0xb2e07b82130126 0x541cf83490249 0xb2c049854707aa)) (q (w 0x23c07b80eb0426 0x19c05240159032 0x13fc2008521124a 0x19042738a0f09a2) (w 0x29e4250804f0c56 0x206407580c70086 0x3fc04780f700f2 0x3da03cc3b1156e))))) (q (q (q (q (w 0x5440c847f1102 0x2964d785be802b 0x84e11b8a070abd 0x197c165c04500e9) (w 0x5b410986bd0afe 0x169c3ed857d03d2 0xeb41c44213809e 0x13a42ba833b05fa)) (q (w 0x84c15782ad09da 0x18ac02683530f62 0x2943be8775009e 0x31c40c80ff0176) (w 0x7d408e40a58762 0x11437a807906d6 0x1ddc2ba807508c2 0x10c32d8a79156e))) (q (q (w 0x165c30780a50d8a 0x5440c8587056e 0x31c3d08449076a 0xb1c3d240798762) (w 0x2064075808f00f2 0x9f4488895280f3 0x11b41778201025a 0x5dc48284bf10e2)) (q (w 0x183c114859d088a 0x21e2052c0bb056e 0x1b1416980a5064a 0xed402189170dbe) (w 0x49419887a10892 0x31c03a83fd07f6 0x236a052c0790762 0x10e4248816d08d6)))) (q (q (q (w 0x1ef44db802b05a6 0x47609982b70c1e 0x111453d8a810d5d 0x29432d8133023a) (w 0x3ac03a85870b0a 0x49401283b1076a 0x5440c83fd07f6 0x49a052c079011e)) (q (w 0x4c0f187f5052a 0x1140298057013a 0x49401280eb014a 0x5440c83fd07f6) (w 0x342029c079011e 0x14c038806b0802 0xff40478125004a 0x2064075807907f6))) (q (q (w 0x14d41f4405381ee 0x13e4281850100af 0x257432d81f10952 0x135448882d305ae) (w 0x12843d1846d09a6 0x1e623d82b70c1e 0x24c17883cd07a9 0x23c0758927058e)) (q (w 0x1e425d409d9032 0x179203cc46d062e 0x144c1d783f7082e 0xac41ba83790aea) (w 0x23fc4e384e70eea 0x1e4222809d09a2 0x11c404c83c10942 0x190431580c70892)))))) (q (q (q (q (q (w 0x8a431a8619009e 0x3dc1da81ab0762 0x1e656287a100a6 0x24c038873711a5) (w 0xff40c58401004a 0x3ac047881900f2 0x29b2029c0f700a6 0x22041eb812500d6)) (q (w 0x272a03cc09300e2 0x12c0f3409d87fa 0x6b4385865b1096 0x288a025c27901d6) (w 0x14ac2e885ed08be 0x1c2c32d40a58a96 0xc4405280751096 0x6ac169804b06a2))) (q (q (w 0x9e41da844907ba 0x2ac03580690ac2 0x100401280d101b2 0x1e84075809d024a) (w 0x14c4408093002a 0x3dc047881900e2 0x1dc14580ce802b 0x8c14781f28097)) (q (w 0x23c07b801501d6 0x58c02d40239032 0x3440938013150a 0x2fc04980710096) (w 0x23c07b801501d6 0xc9a025c0231032 0x4c092812703f2 0x2fc04980711396)))) (q (q (q (w 0x12c012818b021a 0x3dc04788190046 0x184200ac01501d6 0x10dc1ee402383aa) (w 0x224453402587b6 0x220c479840a8097 0x130a029c04f0bf6 0x16e4171405b86f6)) (q (w 0xec24c40778742 0x2960b784d6813b 0x142426b84e70f2d 0xfbc1f8804f0c56) (w 0x122423740d188b6 0x10ac144896b0b3e 0x170c1c286090aba 0x13ea06cc11b0a6a))) (q (q (w 0x3640f6820f1302 0x1b94068851302ae 0x18d402786410f0a 0xf7c2c385970452) (w 0xf9c3b083ef07e2 0x13943cb40d18332 0xf643cb410d8a26 0x344261810d0a06)) (q (w 0x1b941f784430c9e 0x19042d382150f0a 0x2c25f40d1809e 0x60c03a410d8012) (w 0x58e3178074823b 0x6da0adc15b00e9 0x9f4418416f84fa 0x66621f86a88307))))) (q (q (q (q (w 0xf1a0d6c30f00e9 0x190c29c85df032e 0x1bfc07c8978832f 0x5c19c836281f3) (w 0x1442f082f70016 0x152c31f843d04aa 0x1b743b486710ece 0x189403a41e7860a)) (q (w 0x280c2dc867c83e7 0x164c2f0844f05ee 0x63a0fac54b00a2 0x15e401a80e5003e) (w 0x173c3db8377153a 0x164c04387fb0bbe 0x161c15b82b900a2 0x1d9a109c2db0bd2))) (q (q (w 0x1bdc072428b8f96 0x17b429e856b1312 0xaac28f428f8a96 0xd405b82a6852b) (w 0x90409d8571083e 0x165c0f888a7044a 0x22415042418b0e 0x29e422e86ce8543)) (q (w 0x21c18542c78da2 0x7d4208856b07c2 0xbde1c1859285e3 0xbf608981110371) (w 0x24ec17889090545 0x152c2f6870f0e0a 0xe6411486350142 0x1764208828a8607)))) (q (q (q (w 0x1d6c05083030112 0x152c114853d0c6a 0x27a181c1eb0732 0x1e3c2cc430f90a2) (w 0xc961d48794862f 0x1e543cc837b0bdd 0xc9e3aa87730f36 0xd0649184dd0ea9)) (q (w 0x1d21a4c66b0dc1 0x297c3c641c7838e 0x51410683168697 0x130c1aa8412862f) (w 0x1ec0158316869b 0x152c29e843d01ca 0x1c14225840a86a3 0x20cc47987270e62))) (q (q (w 0x14cc2ee43558a96 0x1e3438d87990b66 0xd8e2a5853d04a6 0x188423b81530f09) (w 0x9ec31c813c82a7 0x19542b884af0a02 0x106c20f861507d2 0x7460e8800d0616)) (q (w 0x1cd21aac3550e49 0x152c29e82530e22 0x14c299815286ef 0xd8c214844b06ee) (w 0x45c41988f3069a 0x39401d843d04a6 0xc5a08bc54b0a7a 0x2541f941538092)))))))) (q (q (q (q (q (q (q (w 0xbb601582ec869b 0x1bc4c480a114a9 0xe420181eb0732 0x18d403d802b0066) (w 0x8a444182a30bda 0x12c21b1c0bb0a96 0x21413e814f02f6 0x1d344038a2f0b3e)) (q (w 0x1c2453e88830546 0x1c7c53487550ea2 0x161c2cb874b0db2 0xde61de81ea86ef) (w 0xbb644182ed0545 0xd363aa834d1531 0x174403a835b06a1 0x152c56684c30a7a))) (q (q (w 0x1c94397837b0b62 0x1c9c36b871f0e62 0x2ec1a8435b8e46 0xe4605d854f0713) (w 0xc5a1cfc35100e9 0x2ae410343af812e 0x5141d7802b012e 0x92c178835c840f)) (q (w 0x194444180330072 0x1d541c480750046 0xe443a9874b0db2 0xd7605d8215090e) (w 0x1d241c4c2f3073d 0xfca1aec0bb06ba 0x1d40f58095028a 0x16c45668685133a)))) (q (q (q (w 0x1dcc3b8876706f6 0xd6e1ad835d0e8e 0x193c15981ed07fd 0x1cbc1f7880706aa) (w 0x1cc438283ed0e4a 0x1c9c36b86a10e3e 0x774299852e86bb 0x220c13e827b0032)) (q (w 0x1f6c3d785f30546 0x1ba438d879b03e2 0x16ca1c8c0bb0f1a 0x1e2029c05307e2) (w 0x3d203cc10b12fe 0x1b9c3c48a7f00a6 0x227207ac3910e32 0x28426b88ff08f2))) (q (q (w 0xb4c1c984d90f3e 0x7ac0ec83db07ae 0x18ac31a803b00f6 0xfc41f785e30ba2) (w 0x220c261868507be 0x152c02782290546 0xe4407a837b0b62 0x424016875c81eb)) (q (w 0x1e433481df0536 0xf7c1f8897f0802 0x38c34387fd03d6 0x90c3a683a908ba) (w 0x1d543848a7d03e2 0x3d43a9874b0db2 0xb61ad835d0176 0x201c01a81dd0961))))) (q (q (q (q (w 0x38c13e80850546 0x1dfc3be81f10e9a 0x1c3c2af86df0eea 0xd7405d802d0e92) (w 0x109c03c402d86b6 0x123c0f5866d00f3 0x77c26183df133a 0x16c411f83a90b5e)) (q (w 0x1c342c3880706f6 0x1d1c3b987710ece 0x8f2016c35b005a 0x12071c1df070e) (w 0x48c3418a65153e 0x954208802b03d6 0x1b5c3938353090e 0x16bc2a5853d0aa6))) (q (q (w 0x11418b40058b0e 0x1ec070802300ea 0x1b5c39380b9000a 0x1cc402780e30cca) (w 0x100c17881ea800b 0x1d403d802b0066 0xd4421e80e50173 0x121c2a5853d000a)) (q (w 0x1636b872706a6 0x3d61ef89030e41 0x1639780050e49 0x74c07d88f500e9) (w 0x1cbc36b87270cca 0x42e263886a8213 0x1601680050e45 0x2e204bc0970805)))) (q (q (q (w 0x121c151888306a2 0x1dfc05cc0bb06a6 0x2e20e9c78d0dd2 0x2e63be86e70f12) (w 0x252c0bb8115036d 0xd8c123827d0eb6 0x200c2c8840303aa 0x18d4015807b00ea)) (q (w 0x220c1a885af0b0a 0x121c2c382290546 0x45605d821506a6 0xf7c1f3890303d5) (w 0x2e2121c45d03bf 0x1401681d3022a 0x18a428681e68173 0x199c27c807b03d6))) (q (q (w 0x11ac12d8317075e 0x51445a8351008a 0x1dbc1d28202822b 0x5dc1b6836b1076) (w 0x6dc47883710706 0x754566802b0492 0x45403a80230ca2 0x1754336827d04f6)) (q (w 0x16bc2c280e30c6a 0x121c2c3804f0452 0x1b740028215005a 0x1d9c3b887730ed2) (w 0xac15140058172 0x1c643978a7f04c6 0x1c9205cc005005a 0x45639883ed08ba)))))) (q (q (q (q (q (w 0xc0c48183df05da 0x140168353090e 0x3d408a40b98172 0x8fc1bc845c81eb) (w 0x1dc43b3870d0752 0x1401680b90ee6 0x2882016cac3000b 0x288c35281a300f6)) (q (w 0x1f6c0f4822d00ea 0x3fc11b82ad0562 0x2e62c387fb0b0a 0x1bbc03d82dd0d29) (w 0x7ac45a846b154e 0x1b6c27e41d3802a 0x6a404382590616 0x288c0ea86a50afe))) (q (q (w 0x121c05c81d300ea 0x3fc3ba86df03d6 0x161c3fd85850b5e 0x22405341d3802a) (w 0xc6418981d30cb6 0x17b431a8415148e 0xe642a5822900de 0x6ac1da84490516)) (q (w 0x1400a80ff03d6 0x6c20d402d805a 0x1a5407485f10016 0x2a9c377807b086a) (w 0x161c3fd88b508d6 0x17b420a83350142 0x2ec03783990a96 0x2c1f18076814f)))) (q (q (q (w 0x1a5418280e905f2 0xcd42c387fb0d4a 0xe642a585ed082a 0x842e5407780de) (w 0x37c04388150352 0xcd403a81d500ee 0x17b431a8415014e 0x152c114806f0b0a)) (q (w 0x3c407f84870b0e 0xd4c00a81eb0732 0x1dd436f80c7076a 0x2022010c0ff0efa) (w 0x1d418885e1008a 0x229c15284150b2a 0x196c2af80890bd6 0x206414583990042))) (q (q (w 0x7ac1da80c70892 0xb4002801501fe 0x860298882800b 0xb61bd874509d9) (w 0x14e23c847b09d1 0x117203bc177036d 0x1be2053c70f10a2 0x15ea06fc045028a)) (q (w 0x224c37041b7857e 0x11020e9c57310ca 0x81c03a41e78462 0x16c456687210407) (w 0x1c7c392837b0e62 0xe6c0e942078e5e 0x142406c820109f6 0x7640ee84d711fe))))) (q (q (q (q (w 0xfbc31585970c6a 0x1a14403864f07e2 0x13c2c382290986 0x1b5c3938847022a) (w 0x1c14392837b0e62 0x101c243820707da 0x1cbc38f84b7000a 0x1d408588b481b3)) (q (w 0xb2085c02b007e 0x9f43eb802d8c56 0x74e3cd86e9090e 0x135c1b280af04cd) (w 0x28e418083ad067e 0x221c41984ed1246 0x169c2d585ad0b36 0x101c0e985d50a76))) (q (q (w 0x1e6c1bd878d096e 0x1acc21f898483a7 0xd440e180af098e 0x75403a88b5028a) (w 0x74e3cd81d3039a 0x108a100c02f0009 0x73445a81450c36 0x178c03a84270156)) (q (w 0x16c456684c30712 0x140e9820106f6 0x9ec32741d381b2 0x14fc31a82950c7a) (w 0x8a40ea81d903ba 0x1e6c0f885f30b0e 0x81e3c686e90e36 0x170434086d50ac5)))) (q (q (q (w 0xd401d82e5059e 0x9ec1b283730f6e 0x143c284864f0412 0x77426b88ff08f2) (w 0x169c31585d103b2 0xfc41f785e3084e 0x130c3eb854b0d0a 0x8041bd85b1159a)) (q (w 0x101c24381d3040e 0x74e06c8005096e 0x1d541f3834d03d5 0x80425c845c8403) (w 0x8063aa8753028a 0xe4019827d0e79 0x8c42d82470492 0x3040f342078ca2))) (q (q (w 0x1ec3518307087e 0x167c45382c10252 0x79e0f8858d0b36 0x18d4116c96909f9) (w 0x15bc23786e10b1e 0x1ff4297843f0b6a 0x9a40ec81dd04f6 0x7ac0f385a70376)) (q (w 0x1c2453e81f10752 0x1d5410380750402 0x74c3a9874b0db2 0x36400284b7090e) (w 0x79e1bd8acc83a7 0x8c100c8b500e9 0x108c27e810b08d6 0x1aa41c5843f0726))))))) (q (q (q (q (w 0xe2413f80ab04b6 0x169c3ba86df0baa 0xd22085c77d0fae 0x8c613e827b03ba) (w 0x7c442382690be6 0x18d4085870f0abe 0x161c11485a70b2e 0x1dd43bf87490fae)) (q (w 0x3640e9877d0dbe 0x12c206cc005090e 0x7640ee80350076 0xb2085c5f304aa) (w 0x233a016c5a70306 0x5144258ab900d2 0x60e1e788be80d3 0xe32034cac700d1))) (q (q (w 0x33401586b30182 0xca403a81d50046 0x1a439886e90f1a 0x364002877f0f36) (w 0x2b3401587a683a7 0x1c9c36b872f0046 0x1c4c1b884f084b7 0x96c01781d5159a)) (q (w 0x1a403a81d30652 0x1aa20e9c00501b2 0xac13f838d0182 0x1dd43be802310b6) (w 0x1d40e987250dbe 0x1406c832900d2 0xac1c9814680d3 0xf3c06087a9084a)))) (q (q (w 0x7ac04481550d66 0x7c44c2842705b2 0xca4398871b0efe 0x5560448196828f) (w 0x17f40aa87d70e09 0x7ac1f384dd0bf6 0x22fc194842705b2 0x7ac4b78198832f)) (w 0x157c0f8898505b2 0x51c0cb87250e1e 0x1406c832900d2 0xd3))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8486326499166240120864),(1,220454363152390),(2,127008224264223),(10,1761313),(14,1414163272303001611),(16,20106601917395091343323788918999220255),(17,34155843964615892427595790),(18,968387732626915470),(19,14698537072),(22,68457675951880885720917219554778955808),(23,1794160),(33,15436537953),(37,11437373171306854801439),(39,413),(40,53332488683552),(41,202317723639856),(43,247613398103517349159771635746),(45,508960090381475872),(52,1058472918507585567),(55,50583642497050),(57,64382089098023535004270728),(58,1425454),(59,3367558182780851589346452151154772564425146402),(60,69823436044544919181860957),(62,14564114486),(64,12550856861),(65,117659959230487),(71,1277985),(75,1040449725315604622),(77,8117414171977224265882),(78,123615579906890551015989263),(79,113261912195126),(80,24830951459),(82,269902968529905427266192924715),(83,64684246509223172200906784),(84,932347938948333688),(86,1012721393541430119660534341646),(88,2028481148541439834960613202976797),(89,128650377486435),(90,1277980),(92,4685746705050992543281720649310234),(94,1058448729051619482),(99,983073),(101,2028481148540296019733353320390682),(102,53330273763357),(104,579392512302747952907630862368),(106,8117346603139205382289),(111,70730683775565250262589585),(113,15200662114420499152913),(114,1288047087694594062),(115,102816082419832),(116,1288046537603203086),(118,79168595558430),(119,100058712506398),(122,69823103872560944426467360),(123,1245217),(124,247617327665905495750696239135),(125,62126165319697),(126,100065222066206),(128,85771571437601),(130,10201727009),(131,128658296299616),(132,69822329095778155331059743),(133,2292159897098957734867316498489366),(134,58830784421895),(138,6863008512680447655968),(139,4036905870613471920035940812973628471053115418),(140,111234457600773039487164461),(141,14905419600110310195234),(142,102815948431406),(143,842269347316768798),(144,3948067134974747598862),(145,1040449725315358862),(146,14228750536),(147,12081004712),(156,16322195845417702990626822),(157,10847144907794660253702),(158,10847144912192706764806),(159,8486344543255389225080),(164,85220272119897),(165,11806735941478715457568),(169,8523323604194110390416),(170,15532703494002704834591),(173,1058448728111824942),(174,1058466321506164911),(176,1040455770481934478),(177,842268248410013742),(180,8080642294766793973914),(181,963872580207853600),(183,3367551376800415157656411500290138221190660130),(190,7342497225312352008643822783381510),(191,10994736874783114616842),(192,10994736881380184383498),(193,1058466322848481437),(194,1058442131310518414),(197,119311441690777),(199,463918595677175822),(204,121510732496924),(205,12215058489),(206,32342566023751929476464674),(208,98967926169768),(209,1360113478899384334),(211,130307833036987),(212,1360113478899417102),(213,13825064993),(214,1058448727105191982),(219,164379270135814),(220,1360112928808026126),(221,175925618933792),(222,175925887369248),(224,4464621020979418177569),(226,792729752825872427),(227,96768432914478),(231,7637771763223741333535),(232,90553181084859544609938703693874585354345996773154826),(235,11142342353119804121105),(237,1441182120080048145),(239,1040445321497026649),(240,3568541202006726980068712615176941253043683344),(241,97318524526625),(243,4464621025927220289568),(245,1753174),(247,175925887434800),(249,11806974655894640771104),(250,252569994738786168058883457056),(251,12282405017),(254,13355924651156800397354),(256,127008761110574),(257,571993284664595197448853766176),(259,299615645351080692760503910431),(260,1441184320109928477),(262,1040432131384664214),(263,1396146674501828630),(264,1062970472567111859),(265,2089335806503677274189877647507487),(267,579421831705420195311047147551),(268,18136064266755552825303066),(271,1396146674501828646),(272,1396146674501730326),(273,175925887434784),(274,1396146124410372118),(275,102816619552880),(276,416),(278,13651581526870149840946),(280,3456769330351780189388082839087760980436172834),(286,124523824041332732282142752),(288,20106642437638784940331756005447876614),(289,69823103579789034422468640),(290,130872971697813208642543630),(294,121510732693532),(297,10551947481160811274251),(298,17594266599438),(302,91276150149420264703877134),(303,32342455257719094366240774),(304,71952335094390630085134960507564015639),(306,262473513392659557448776220687),(308,1441218405239021600),(320,93698466067369987991289887),(321,247724370401951767),(324,247606446115881701997610811420),(325,981886979790856219),(327,17614238563213073692367610128567058438),(330,777458384895053158769477689390),(331,66497561663363848913232017),(332,7505377983709173423876106913333298),(334,100059585044512),(335,1072086298937728802744458010638),(336,11437373171306787553311),(337,409860003831472142),(339,247715023680618510),(340,30226724568569435916591133),(345,30790016974870),(346,66528238829624),(347,420),(348,424),(349,218255339896838),(350,12986944727638216384544),(351,222653386407942),(352,1414162721943052317),(354,1805998431794724936),(355,819708464401219614),(356,120410953392282),(357,113809185431598),(358,8117414157133615939737),(359,262473513392659557448776220682),(360,14832853192),(362,297137346941367964621597106216),(366,247614305093061503704348508170),(368,12027664488512367419398),(369,12027736546106405347334),(375,59380809392170),(376,138851823021309267479844529586994787074058),(377,355810211233259546),(378,1053945129424240794),(379,508960090112991264),(382,166029410197518),(383,8154447287109207810198),(386,50033685356566),(388,1058466323519627465),(389,224852409663494),(390,65289705903524282327285908),(391,117661570089014),(394,103366643867818),(397,13355924648407215857675),(398,12765628834200420605963),(399,12175256455500821782538),(400,886435798775263908914981978191),(401,1012721393541430119660534218762),(402,69517404051422330048929824),(403,70730646931627689632342103),(405,8670987648019868377263),(406,8634067138824441004186),(407,1053962173465305230),(409,1630361895557537869),(414,1058448728716075162),(416,106393072693605826090950688),(417,61146942257474661218891842470466420808),(420,421967084667289578646179748031015021772834),(421,25233760344),(426,3772978823959487820298184087035927),(431,1504246261309030414),(432,57494912166266088324436131545224568858),(434,30226576990133590396829724),(436,936862535235256395),(441,436892599731879950),(443,4746623651378162023657500464906271),(446,134156257820765),(448,58830449360938),(450,1824012830304206920),(452,8523219964218478682138),(453,120410617389210),(456,55010552420914318501216287),(464,1747451636638908488),(467,130872972157180921396854798),(468,4464621025927757226016),(469,1035948325248549047),(472,15435874337),(474,12482723873),(475,120409074098346),(476,134704604283030),(477,1053962173465280654),(479,108207347195519275251580986),(482,1540279456911474758),(483,1540279456911474710),(484,12618554831197564493894),(485,1540278906820018198),(487,121510733349021),(488,127008761372879),(492,2292159902540341538861246558117922),(496,15052993577442018517068),(500,1837523629186318408),(502,102266795671609),(506,66194370657973198062354454),(508,297135835857889432578000748568),(511,18777373921610175654896431445544673314),(512,14832697501),(513,1040449725315334286),(514,708163969013839053447290413078),(516,1657386792527921199),(517,1349331213576606419231832020547063060069867543),(518,3357699275819103510550),(519,471006293541822031227059696517468152676358),(520,2069045967446364228017054028128278),(522,1558295504352788506),(523,1769969634775760968),(524,120410617741466),(525,213857293385734),(526,542281209981927381692559122446),(527,216056316641286),(534,8043708210992822616093),(540,463901001343385614),(541,129207314784410),(542,17594266632214),(545,11806970149549589790752),(546,15704342561),(547,11437373169657520111647),(548,14630469665),(549,12987052816778052313120),(550,10551974491763392094230),(551,1540281106246066246),(552,8634004020802041372698),(553,12617998487),(554,10551893412126692425745),(555,100059584921630),(556,355810211233259542),(558,4464621025927824343072),(561,544988887400505424),(562,1585320401323098144),(563,14765744203),(564,463920795304517711),(567,194620672491619),(568,1884387),(569,1917155),(570,103916399558813),(575,116562259992721),(576,8523382166934332252302),(577,1058466322848104590),(578,5903665253401217867913),(588,15089702383366206349318),(594,7464506124238155085720052270759980),(595,113652235457531251960594505),(596,13208413748962376736809),(600,136122750940485778154724214206602305159174),(601,13282196226605859799080),(602,127008760987814),(607,58830784872486),(609,53332488618016),(610,130305953980587),(613,1062978719843836079),(614,111834272372428192084607026),(621,927841584031326240),(622,12987052816778924843040),(631,827014676446789690431554240526),(635,120410617364555),(642,13726043988679308247090),(643,8670987648569691291822),(648,436896997979717662),(652,10551929453568162258958),(657,411078048925814595148352666896638757109794),(658,747805852612901954708832616486),(659,50180385232885341968731617219062284294),(660,1035945575932575886),(661,409871001766641678),(662,4026925088),(663,14315123789751604543522),(664,1823983689890258959),(665,14351814606019314769930),(666,15089887040847405711394),(667,14351832620417824284678),(668,3449143),(670,3514655),(671,3547451),(672,58830784905258),(673,86446239315251122252668960),(676,3318031),(677,428),(678,113256207884318),(682,26391433527334),(683,56523849355593576647745559),(684,269902968788146322503121567778),(685,1035941176207073312),(686,15052993577442286829597),(687,12214599737),(689,14499591230488700059682),(690,2211005499581924213504224828604426),(691,11806753976770831843360),(692,3288653839),(693,436899196801646618),(694,12617998506),(695,3186983),(698,544997684231733304),(699,11031603344631304355874),(700,247614305056154502556540813318),(703,1441214007192518703),(704,13208904697946609213470),(705,1751943688910815247),(706,3547439),(707,432),(709,66527433523256),(712,1441214007192444960),(713,53332220182560),(715,3547447),(718,3416379),(719,1396148323836420134),(720,13208332681418425950255),(721,247606446115877198397983440924),(722,16443400371),(724,53330340937759),(727,3547457),(728,508960090113040416),(731,8670956117324985655441),(733,544997684231667760),(734,1441254696504721440),(735,50583642456090),(739,15089945614031377539106),(742,83569393999902),(743,3481935),(744,3514703),(745,69823841746828046554751146),(747,104576031436796394391986205),(748,10551929453568162258970),(749,1072086299343593208860675162126),(752,3514711),(753,4464621021529240895520),(755,409845160357371918),(758,3514715),(761,247611886318976968973818789919),(764,8486322008206566809616),(767,279804675603033005058632851490),(768,792375319070627035314632597536),(769,15053052125886106181711),(770,486447589735653418),(773,1058470170803519662),(774,2176968032515577339926),(775,3449191),(779,102816485359770),(780,3416427),(782,3481963),(783,8523413693780991590574),(785,792729752825061391),(788,3758489632),(790,203423811911730),(792,1693479915943264352),(793,1035927977369919527),(794,3416435),(795,3449203),(802,1035946124346056878),(803,23575750736071234615853062),(804,1053968763621998630),(805,113257751445536),(806,62126433763345),(807,4026990624),(808,62126165450784),(809,436899746691670033),(810,14315123789751940145186),(811,62129386946608),(812,86441553801710807428620317),(813,12214255649),(814,871575679870109442291643645984),(815,93468018745393),(816,15975272211790069760031),(826,515045622238861879591110434838),(827,1053962723758031002),(828,1053968769124950074),(829,10201014302),(830,14315123814493904920648),(831,57128644878783260614418486),(834,544988887064903712),(836,100065759068192),(837,4464621029226963460152),(838,12618036867212570648598),(839,8043618185727237685262),(840,2213825479221526577166),(842,47834259308566),(844,32439351566358),(845,11437819043063127269414),(848,927843783725760544),(850,10551893420373029634070),(854,8486484118005969707050),(855,11142315338119445266446),(859,14905419600110645796898),(862,4026990640),(868,981886983817388059),(873,102816485294234),(880,767611684168065468537604784168),(885,409870999954382877),(886,120409073991837),(887,53882311598165),(888,1058449279075868826),(889,1414163272303042586),(891,32039412254177977467789318),(893,1044962122311000233),(894,63777782030386),(896,12987016787981636993041),(897,10551803340134145040406),(899,4594454426482128090202614201080814515964362784),(901,32989308706842),(905,2176931999320511864846),(910,270248416054075421),(916,819734304602423328),(921,391843406298734618),(924,886430053425704782943010357286),(925,6491148554827686996450446789574682),(926,30225064149929771279663110),(927,56219182957496536773246982),(928,102266796113971),(929,12415533088),(939,59485062437019639940397353020015870024),(940,11437526291494759424041),(941,203424282624101),(943,127005942538286),(946,247603725626923168463912689679),(949,179772432924678),(961,1040449725651321031),(963,8633913948806540812302),(965,1053944578527313966),(974,1639370194860736556),(975,12322934001327489499206),(977,196819561537571),(980,1058466322848489614),(981,8634112167667311427626),(982,954876934013198478),(983,32438948806682),(984,126451421356128),(987,1504253408134668358),(989,10552519497143265533974),(991,932357836364963985),(995,120410080764061),(996,121508585685146),(999,3383599),(1001,7505387888134042267332775120429083),(1003,3383355),(1007,100953792367898544210264078),(1010,3481959),(1013,247614002861602096447494873094),(1015,481918149437308975),(1021,3547423),(1022,927827290380279867),(1024,11142297321521979711530),(1025,1441214006924009504),(1027,66524144861216),(1030,119852807954519),(1031,12322934001327489499150),(1032,1040428282691272873),(1034,11142315338119512449038),(1035,91282533294896190184472590),(1036,1179681),(1041,463901001410535438),(1042,1396182408629731366),(1047,102816283861146),(1049,3514721),(1052,86322065391674),(1055,120410416455834),(1056,3481903),(1059,544997681010171936),(1064,117659958714422),(1066,103366643802285),(1068,3652689537967054733318),(1069,62126433886240),(1072,120411020517526),(1073,1044962121573064870),(1075,968388282987126926),(1076,8486430115490425069607),(1080,481918149437284378),(1081,13208413754460270542886),(1082,128649773473822),(1089,409860003831472150),(1090,102816686727321),(1091,3481969),(1094,1053962723422486682),(1095,103366643867802),(1096,8486484158686758821927),(1098,12987016787981636984849),(1099,102816753819802),(1101,981886980864598043),(1103,1693419986251063352),(1106,2069053383298060412922936460328966),(1107,1396148323836420118),(1108,10201014327),(1113,1657439569421631536),(1114,127008761110703),(1115,12349530278),(1117,14161477815),(1119,129207382008015),(1121,1035927976296177703),(1122,120960977617083),(1123,103366957998188231465033759),(1124,96218677321870),(1127,1058466323049865370),(1128,9664077871),(1129,1035946125889749142),(1130,972895730905194646),(1131,113254932553775),(1132,13208413754460539248678),(1135,120410617782426),(1140,1058466322915647686),(1143,69823362217046124644319377),(1144,15200626076826045120544),(1148,1040449725517127830),(1151,13577312604388730871887),(1153,127008090284239),(1157,10551803340134145040398),(1158,13577312604388260962351),(1159,13429720619805338624043),(1160,13208413754460270772294),(1162,12765561280205473407007),(1165,927843788289327131),(1166,102265051283483),(1167,127008761258150),(1169,12987016787981905813536),(1174,124807254859944),(1175,100063678767134),(1176,100953423491586954449510414),(1181,8043618185727237677083),(1184,981897975645864011),(1185,927841582420713487),(1187,481917599413035034),(1193,33853944681719847509622818),(1195,118761685827735),(1196,14497276102),(1200,8671005645374336917646),(1203,1378133375638200343),(1206,120409074057373),(1208,1040455773099507878),(1209,1630361895557636173),(1210,13318999609771288756258),(1213,8633913996085943459883),(1214,123616354679158742280585245),(1217,120960977158219),(1218,14765744330),(1219,247605539200129040543652315146),(1220,1558295504688332826),(1221,911193692718559914615343013959),(1224,101716571013289),(1225,12550774954),(1232,103366643630231),(1234,128650914357347),(1236,12322906976431257542726),(1237,1062970472500002995),(1238,103371644007166285533864018),(1240,1053968768856514614),(1246,120410080772283),(1251,13577348635934797389872),(1252,13577348635934797389871),(1254,12064621012759039246370),(1258,13355929156955920621615),(1259,1058466322915647630),(1269,96768767614991),(1271,70730646931632093518160014),(1272,828762948696850455),(1273,936862535235526801),(1279,129205234262191),(1280,62871780364736984255660168),(1281,846849518089044367295929499720),(1282,963220717485148571653146001480),(1283,968375087236792473),(1286,2454441465010640245104871706296354),(1289,1035927977906790439),(1292,14362214489),(1297,113256140496911),(1301,14497276083),(1303,32439284351002),(1305,100066027577372),(1306,127558851551271),(1312,1657386792527724591),(1315,104576031409769848825667615),(1316,104580717454789893985386522),(1319,824254950418817166),(1321,12322780866295170981919),(1323,103916399558752),(1324,100065222270992),(1329,1360149213027319846),(1331,1040455770481967273),(1332,981897980947316763),(1335,8117382631936224346265),(1336,1053944579064004651),(1338,6826119564971933376608),(1339,13872496536165609562167),(1340,12214280222),(1342,113261912113209),(1343,12214730809),(1348,7018293135022669957784852675117087),(1349,13208350699117684908079),(1350,13872987473606244515896),(1353,113257214238735),(1358,12618036865563303231567),(1360,1040455773166624918),(1361,1040432681274695833),(1365,86441406101657428185833501),(1366,14905446625006609326090),(1367,1040455771018895529),(1369,702640713217220636),(1372,116010759012502),(1373,108203325476540737525309487),(1376,12765556774406822780959),(1379,129207314800791),(1382,4464621025927287398432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2500905 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb7206cc03b0481 0xe4c34a83c707c6 0x1a9405580b70842 0x51e2a585e10a7a) (w 0x29d20cbc43f011d 0x51447788b703ee 0x2ac1ba893083a7 0x174429e86a5028e)) (q (w 0xf0c2c541478a96 0x11bc09e84fd095a 0x7bc303857304b2 0x36c04380b9057e) (w 0x6a40d18175028e 0x74c03a8a2303aa 0x169c31b8585032e 0x1df43eb82b70b0e))) (q (q (w 0x1425b8487042a 0x31c1da80f703d6 0x1dd436f80151032 0x2e603481ab01fe) (w 0x196c2af80890d31 0xed40f580b901b7 0x2e603480ff002a 0x4f6174838f06cd)) (q (w 0xca409e83cf1309 0x206404780050172 0x16c397406980d2 0x1aa202dc71f0e4a) (w 0xe24057891d1246 0x246c3fe80ca8173 0x1d2c36c87490d46 0x16c3eb85fb0172)))) (q (q (q (w 0x2aac35940b9884e 0x159c02884dd10a2 0x152c2d385fb0a7a 0x1a72065c1eb0fae) (w 0x28435986a301b2 0xe4c2268255080a 0x14f41ed83d300f6 0x36615b86370a96)) (q (w 0xf7c06c82eb05a1 0x169c2fd856708ca 0x2e402d87d70196 0x2e62138005090e) (w 0x32e39884dd0e49 0x51e26e83410f35 0x65c002843f0171 0x7c416040b9800a))) (q (q (w 0x74e398871b0d66 0x75401687cf0351 0x1dfc3cd8a71007e 0x1d437487550e62) (w 0x1c940f3872e805b 0x74435741e78e3e 0x2dc0ea87890f2e 0x112c38982fd06e6)) (q (w 0x121c01f838908b2 0x13c2fd85870b0a 0x1b64103875283a3 0x8a0e8c1d10e96) (w 0x1dd43be81ef9446 0xb40f381d10dbe 0x11cc24388b500ea 0x21840f5402d80d2))))) (q (q (q (q (w 0x42c1ef807b0112 0x1cc438d879b0c96 0x7463c686e90eaa 0x79e2ae82850b8d) (w 0xd9441c83310659 0x9a41d681e70d3e 0x1a8402d844b100e 0x1c7c392872f0e0a)) (q (w 0x169c20387270dae 0x1b82120c04f0bf6 0x14bc2b7853705e6 0x9f413d8085029e) (w 0x201c134860d0b3e 0x1e2438c8a7f0e82 0x13c2d387530dce 0x1e7a12dc2b70a72))) (q (q (w 0x121c06c82d308ce 0x16c41ef854b0ba2 0xcfc4c587b681b3 0x11e423d88fe84c7) (w 0x364064836484cf 0x17ec49183ad080e 0x13c31582670b62 0x16c41f381eb04c6)) (q (w 0x11cc002844b1246 0x1744027862b0bf6 0x121c034825b0a96 0x6ec0f8823081b3) (w 0x29f438484db0b52 0x169c06c874b0db2 0x96c15b8539009e 0x8c413440d9890e)))) (q (q (q (w 0x211c40381f10463 0x1b7c3ba870f0abe 0x744120825b01b2 0x13c15b85a70a72) (w 0x1a40028487005a 0x36c0f5402d8172 0x1e1a05cc015076a 0x22d403a803f03aa)) (q (w 0x6ac07f80b90efa 0xb60348473005a 0x242c38180350a65 0x1d9206cc3650742) (w 0x36e296829f050e 0x1ba43988a7102dd 0x74610280750f1a 0x36c24083a506c9))) (q (q (w 0x8c47883830056 0x1c94084816b0196 0x7ac20387270dae 0x924102804f0bf6) (w 0x8540ea885b03a2 0x194424385870b0a 0xb41e88005005e 0x1a423988b500ea)) (q (w 0xb4c1ca83c48197 0xe0c1a5836d06ca 0x13741f388f106e2 0x13c32085fb0d0a) (w 0x1da06dc54b0bc2 0x36c3bd86df0eea 0x1c4c13e827f0056 0x216c10281d10196)))))) (q (q (q (q (q (w 0xbc03a865103aa 0x101c2438215116a 0x161c2c281eb000a 0x1a4239802d07a2) (w 0x32e07a872e80ef 0xe4c1f282e30795 0x12641c583f50b8a 0x176428c80090156)) (q (w 0x1c6c0e980890542 0x178429e86e90efe 0x14fc15b85390a96 0x33406d40f58b0e) (w 0x101c24083a50bfe 0x13c32083e70696 0x8c03a40cd8d0a 0x198c066802b008a))) (q (q (w 0x1c6405380e3048e 0xf9c1a581550daa 0x29e0278641056e 0x29c387855f0095) (w 0x14e403b80cb01ea 0x121c1e881eb056e 0xd4c0348473000a 0x374438404b805a)) (q (w 0x754069881504f2 0x37c03a80710182 0x161c05c81970b0a 0x206422280ff0efa) (w 0x3ac07b83b5011e 0x1401680690096 0x9fc10c8208800b 0xb602785a7015e)))) (q (q (q (w 0x12e0888a630dcd 0x1de12a809d0879 0x27603b80850615 0x1d543cd803f0045) (w 0x1c92053c78d0dd2 0x32e391871f1512 0x1eaa066c4510ecd 0x9fc38e40d38d5a)) (q (w 0x1a9c355802081eb 0x28bc01687fd0226 0x32c2b381d30de6 0x13c2d382150d92) (w 0x161c29f854b0bda 0xacc0c985a28043 0x201c13481fd0952 0xfb4395867906aa))) (q (q (w 0x1b5c38f87310e5a 0x169c10a87230e4e 0x186415b860f009e 0x8406480050452) (w 0x17b405d81168043 0xdcc06c40cb8a96 0x112c28080310ca6 0x1dcc3b684cd03c2)) (q (w 0x85406586dd0ed2 0x14f402785fb0b4e 0xadc31b85390a96 0xddc3a3403183e2) (w 0x1dbc01f812081b3 0x85406580310eda 0x150c22a81e08063 0xa2c36f87750efe))))) (q (q (q (q (w 0x840f880d90062 0x14f402785a7042a 0x186415b85390a96 0xaf2018c0050452) (w 0x46c29a83850aba 0x71403a40cb850a 0x2bc12684228213 0x1f4c35441178156)) (q (w 0xffa090c0ab015e 0x9a454683ef0a06 0x1c141f68115100e 0x169c320800102ab) (w 0x1c943978723009e 0x1439386d70e62 0x5ae021871a8003 0x112c1f7837b0685))) (q (q (w 0x1c4404f87191246 0x5ac02187150e12 0x14027862b0bf6 0x1dcc1c88754813f) (w 0x14dc133852e83a3 0x28ba104ca691136 0x53c10480e50c46 0x9f40948111001a)) (q (w 0x20940e6860d04f6 0x744403823f04d2 0x8540f8855b00ea 0x13c31585a7013e) (w 0xadc29c854b0a7a 0x8dc39c409f800a 0x234c55c88bb0252 0x2a7416d840e8413)))) (q (q (q (w 0x180416742198732 0x28bc40385030326 0x7ac104870f0c62 0x94c01d807b0432) (w 0x150c3be82a31106 0x1dd43bf87790e92 0x27c3b3828b0dbe 0x14f402786410b4e)) (q (w 0x152c2f685e10ba2 0x1415b860f0a72 0x984401817e813f 0x9f415f841b0af6) (w 0x1c6c517870b0032 0x2ec15180070086 0x1ba43b9879b0f76 0x13c2d385870f1a))) (q (q (w 0x1d5a0bfc54b0a7a 0x10a427a84f3094e 0x6448a84150f5e 0x17b402786410036) (w 0x82615b860f0a96 0x272413d827d1419 0x824323829d0ca2 0x15ac0718007051e)) (q (w 0x1c6425082a31106 0x1c4436a870d1276 0x14027862b0e2a 0x14dc3b4852e8413) (w 0x6cc08442198176 0x8640728a2f0056 0x4a4088800d029e 0x734306827b04fa))))))) (q (q (q (q (q (q (w 0x201c11f8269104a 0x5fc021820903e2 0x152c29e804f0b4e 0xd4c00282b70a72) (w 0x15a43a18232801b 0x9416988730252 0x9601582b70c1e 0x1bc56083350ded)) (q (w 0x7741324109800e 0x28bc423850303b2 0x943878631100e 0x220c03d810903d6) (w 0x1dfc3bc877d0546 0x1d9c14586df0eea 0x17b404f8353001a 0x14027854b0c82))) (q (q (w 0x392000c001096e 0x14bc2998537006a 0x774042864f04f6 0x17cc085829503b2) (w 0x1d5405380430e36 0x1e6c39886e90f1a 0x161c29f854b0a7a 0x5b4517816a801b)) (q (w 0x3419484cf022e 0x12dc23887310efe 0xfbc1f88342801b 0x13c02d85b10c56) (w 0x1cbc38f837b0e4e 0x1cac000800d096e 0xdc42db4025800a 0x18ac07184e70cca)))) (q (q (q (w 0xca426484d1009e 0x1cac25080250a0e 0x400684710e5e 0x2dc39f4025800a) (w 0x9f4042812f08aa 0x9a4306859f03c2 0x156c38c8a7f0e82 0x1b9c3c487930086)) (q (w 0x14f43eb85a70ea6 0x1415b85390a96 0x1d2c36c8206814f 0x229205bcacd06f6) (w 0x7640ee808504f6 0x201c0858269104a 0x1e04371871503e2 0x14e43eb85a70e9e))) (q (q (w 0xfbc1a14109856e 0xdec2d889230896 0x17fc1a1410b84ce 0x9ec1f783f107b2) (w 0x29f4403826908ba 0x1e8c085874b0e12 0x2dc02181090942 0x400684b7014e)) (q (w 0x1f5c31585fb0b4e 0x1401282b70c1e 0x1140558482814f 0x2de38a8673145e) (w 0x22fc022843f1565 0x1284273837113ae 0x9c0718043016e 0x133c268816d01ea))))) (q (q (q (q (w 0x29c28383290992 0x11c401287d70c56 0x960028001001a 0xc4434a80e1031d) (w 0x10fc1c584230726 0xb6c05580af0d52 0x18841ba879c814f 0x106c32b89c704fa)) (q (w 0x21c01a85690e76 0x29c21e80e500f6 0x7ac16d88730252 0x128436f84b70756) (w 0x1f5c31585a70ef2 0x183c2a5853d0e4a 0x1d242c3853f056e 0x1dd436f81ee814f))) (q (q (w 0x134430184e6815f 0x140413c85210b8e 0x9a421f84ff0a06 0x1c3c2b38631100e) (w 0x1dd436f8749014e 0x400687790942 0x190431585a70efa 0x1401287250fae)) (q (w 0x1aa421f88be801b 0xca4267816d01ea 0x11c40128725001a 0x10a000c001000a) (w 0x744398400d800a 0x40108704804b 0x401887188043 0x4e429980768063)))) (q (q (q (w 0x25cc16f83a107d2 0x4440ee831b0916 0x178c1f784a108da 0x16c4491810911b2) (w 0x27c018826706f6 0x364012844b0042 0x18ac2fd800d0ab6 0x186415b860f009e)) (q (w 0x8600280010452 0x1cc439781550e45 0x19042d387270dae 0x76c2584025809e) (w 0x28bc0b9817b0c8e 0x2ec1518085128e 0x1dcc3cc87bb0e36 0x13c2d3878d0dd2))) (q (q (w 0x1c62018c54b0a7a 0xeea03bca7f042e 0x27e48882d30056 0x183c38a89b10d1e) (w 0x940188077056e 0x40108353001a 0x5ec32340a7800a 0x34410c8a2f01ca)) (q (w 0x117413d8111010a 0x209410781d903ba 0x201c11f884704d2 0x1dc07180a703e2) (w 0xd4c00680250062 0x14f402785a70042 0x415b85390a96 0xe5c1d04021800a)))))) (q (q (q (q (q (w 0x291c16b89730836 0x17b43a480cd0636 0x1b7c3bd87670a96 0x4401583bb0eea) (w 0x244415188d905a6 0x1c943bf87790efa 0x41c3b3828b0ef6 0x186415b860f0042)) (q (w 0x8600280010452 0xfbc0ec80cb06c9 0x25cc40382690952 0x16c38286a10896) (w 0x1cbc39586790e3e 0x1c9c36b87310e5a 0x183c02785fb0b4e 0x2742fb4025856e))) (q (q (w 0xb418d89730866 0x1c6c2368923075a 0x1e643cd87550c96 0x13c2fd86e90f2a) (w 0x21413e873e805b 0x183432784a90636 0x1e5c53f871908da 0xadc30787530f26)) (q (w 0xc600282290c32 0xc6c0ee80110271 0x23641bd86571222 0x186438b87091362) (w 0xadc30784a10f46 0x344236829880b7 0x11740f5807b07be 0x8fc1d4820f00ef)))) (q (q (q (w 0x424250805b03e2 0x156c012802d0062 0x18dc3078539001a 0x41148619056e) (w 0x960108407000a 0x76410589cd05c1 0xea454683f10022 0x2364254880704d2)) (q (w 0x1c141f68115077e 0x1cb4397872b0cf2 0x169c39386d70e62 0xadc307804f0c82) (w 0x7c421f822c805b 0x1e6438d81d308da 0x14fc15b86370f2a 0x211c11840318b0e))) (q (q (w 0x1c540f88807047e 0x169c3c987810dc6 0x16e15b8539009e 0xe941f889730fd5) (w 0x11fc2c986850986 0x159204ec35306e2 0x4b41c0827b0066 0xa7401189c9014f)) (q (w 0x2744f9807512f6 0x236448882d30022 0x1c5c38886631362 0xd4c11486190c56) (w 0x12843d1804f01c6 0x1415b860f00b6 0xea403b860c8023 0x128400881f1047e))))) (q (q (q (q (w 0xb4018805b004e 0x183c0128353001a 0x1400082b70c6e 0x712006c021080e) (w 0x1d427684c1039a 0x1d24057835706b2 0x46015804f0c56 0x27240bb80a710b5)) (q (w 0xd4c3c5804f0c56 0x394094802b0022 0x48448888d90f62 0x1b7c3bf87790efa) (w 0x34083877b0e4a 0x18dc30c8021080e 0xadc114853d0c1e 0x600280010a96))) (q (q (w 0x271c276819f0ab1 0x128412382490556 0xccc26984e6801b 0x86188836e8023) (w 0x9623f88670249 0x9e0c588d50249 0xb6c3468087081d 0x17b42f085d108d2)) (q (w 0x114305402d8a96 0xc640c80150a52 0x106c086808701d1 0xc7437784350be2) (w 0x6ac018877b020e 0x26241888335005a 0x152c037853d0bda 0x141d8847101e2)))) (q (q (q (w 0x3fc3ba86df018e 0x400a81eb0732 0x407f84490516 0xb0c19c83428063) (w 0x10d416285f4808b 0x7ac1f581c080b7 0x94414b406f802a 0x12140488a6f0146)) (q (w 0x3dc07580c100e2 0x66405c8819011e 0x401880ff01e2 0x161417e829e8003) (w 0x8ec0ee81ba8063 0x614527812680e3 0x21e1d1841c80ef 0x14b204ec3e10425))) (q (q (w 0x29e027862b0e0e 0xbac52982d11305 0xe743c140b785a6 0x2e60c583d707b6) (w 0xc3205dc8150889 0x233c474810500c2 0x3041748309027a 0x2b1c19480eb079e)) (q (w 0x30606e825c80c3 0x4dc12a800b10e5 0x2e15b860f010a 0x1161bf80450985) (w 0x892065c3f105ed 0xadc29c825513d6 0x276191809c819b 0x224042876b05c1)))))))) (q (q (q (q (q (q (q (w 0x36615f8aac81a3 0x116027862b0089 0xd4072801f101d 0x62c4ab8026806b) (w 0x1442013c12505ce 0x13dc1c040e98a9a 0xadc31b84fd0726 0x15e17c805681eb)) (q (w 0x7c4453807b0531 0x183c2c3859710ea 0x1d2084c2b70c6e 0x6bc02341158312) (w 0x45e0e18074808f 0x632090c1c900e9 0x72c03a4125835e 0x4de0a28074825f))) (q (q (w 0x1d209cc1bf00e9 0x79403a41418282 0x5563df8074828b 0x187a0b5c8c900e9) (w 0x204403a4173835e 0x5fe4c8807482f7 0x1d20c2c32b00e9 0x215403a41899402)) (q (w 0x63652780748317 0x19120c7c1af102d 0x2f403a4199835e 0x6fe4ff8074817b) (w 0x1d20e0c6f100e9 0x23bc03a41c3867a 0x6be0d782f4838b 0x1d20e4c22700e9)))) (q (q (q (w 0x1bec03a41cb8996 0x47e08f807483a3 0x1d20e9caa300e9 0x174c03a41db94ce) (w 0x4fe09f807483bb 0x1d2073c0e700e9 0x58403a40a98152 0x5760ae807482c3)) (q (w 0x1d20f0c96100e9 0x83403a41e383c6 0x54e0a9807483cb 0x1d2066c0cd00e9) (w 0x37c03a407780ee 0x37e00a81ea80eb 0xe140ec820b0235 0x1c42898269008a))) (q (q (w 0x37c1f783f10376 0x1a2c2ba85a70c82 0x1b1c35a86bb0fae 0x1b1425b86cf0942) (w 0x453c86cb0da2 0x7340904045842a 0x81e094812e83df 0x82623e847709f1)) (q (w 0x1c089819501b1 0x20042cf82210032 0x7542bf81331046 0x36609982248033) (w 0x1b4436283e7058d 0x1b12107c1eb041b 0x240c1ef8213858e 0x114034820e842f))))) (q (q (q (q (w 0x85410b820f842a 0x1aea10bc04500d2 0x1e434b421980d2 0x9fc26183df0b9a) (w 0x115c2a6821301da 0x854368892f0d8a 0x85c10c804500d2 0xd2203cc20f008a)) (q (w 0x9f413d814f0222 0x165c32786290b3e 0xadc31b82090b0e 0x9f400e40ed83e2) (w 0x4ec2b8841f0ac6 0x22c25685030d36 0x162c15a859d0b2e 0x7c411485870566))) (q (q (w 0x18603088be803b 0x1b1400ec3e70039 0x24bc03c80df090e 0x1aec36782150da2) (w 0x11403486c70d6a 0xafc00b8a2e80f3 0x1d642ed811b036a 0x22c13e827b0b3e)) (q (w 0xacc06f86bd0b2e 0x19440ea81f10b0e 0x1b3c35d86b50d8e 0x1a410a86d1125e) (w 0x892022c079008a 0x422034c08b0262 0x1b3c0f583df0942 0x1aec53c820d0426)))) (q (q (q (w 0x85400086d10d96 0x1a2c3674079808a 0x40638a790d8a 0x85403c80df0762) (w 0x1d44085879080f3 0x17ec3bd87970f32 0x1e4a045c04f0c56 0x1435d40b38166)) (q (w 0x1453c410980f2 0x42424380ed042a 0x7436740ed80f2 0x31c53c86c50d6a) (w 0x1e42438215000a 0xed40f8820901be 0x7615b863701da 0x1e400e800501dd))) (q (q (w 0x44c0254005842a 0x1e5c0ea84428097 0x3b621f82cc80f3 0x9ec13e812b0e79) (w 0x251c3f7801714c6 0x161422280bb02ee 0x1a415b86370412 0x1142c3859703e2)) (q (w 0x1b3a00bc1d501be 0x251c3f782af0182 0x4240f880170f2e 0x742c385850096) (w 0x1a2a002c005008a 0x1b1436580c714f2 0x76367801781be 0x12ca022c3df1129)))))) (q (q (q (q (q (w 0x10c362406992ea 0x400286b90177 0x8dc0e9867a8183 0x1b3c36886c50486) (w 0x30400080050d72 0xb2c0fb80768213 0x42432d881901ee 0x78c093410b800a)) (q (w 0x15040b681c703ee 0xec416585290622 0x63400a881901ee 0x42c22288190596) (w 0x42e00281090cb6 0xb2c03b824f03a5 0x206203bc81901ee 0x1432d807700ea))) (q (q (w 0xeea03ac1090216 0x11cc100407793de 0x42e315800c8213 0x1b543eb829d0ca2) (w 0x196c38c871b0e22 0x42a088c0050e0a 0x42e14e8651009e 0x1d400281110e29)) (q (w 0x405d4111896e 0x1502088c1110177 0x1c3c07180410036 0x161408d88150a92) (w 0x4d4096827b04fa 0x7542aa804f0b0e 0x1c6c38a8717053a 0x1c4432d871912f6)))) (q (q (q (w 0xd4c00287050daa 0x2ec08880750002 0x195c19d890e8177 0x11bc27c850b0812) (w 0x14d412c86090c4e 0x18ac2c286370a46 0xadc13d827d0492 0x216c328804f0b0e)) (q (w 0x1b1c25b86cf03aa 0x1403a84870d6a 0x405d86d10d76 0x161413d816e8223) (w 0x7542c3885b0ca2 0x1b1c35a84870d9e 0x1d408886cd02ee 0x435d80050176))) (q (q (w 0x1b0c50283a08223 0x60c1d2833f0956 0x11fc52084630cae 0x1b1c1a98371071e) (w 0x18ac2a585e103aa 0x5d40014113809e 0x23401585510352 0x113c169800f06da)) (q (w 0x44c03086c3060a 0x2064362809903be 0x1b4424380f7011e 0x2ec06f86b50d76) (w 0x16142a585e103aa 0x1408880750b0e 0xe00086cf0002 0x127c02c83710cad))))) (q (q (q (q (w 0x12d424b8aaf0026 0x195c255841680b3 0x1041b883a50a8a 0x6c19b836b0f5a) (w 0x11ac1c089d50622 0x3dc40c804d00b2 0x3ac36386d106a6 0x4a40ea82290c32)) (q (w 0x1b3c53180090056 0x63c2c3858502ee 0x1aec05d86cf03aa 0xc36685870b0a) (w 0x1435c811100ea 0x4f402340038002 0xca44c282d10f52 0xbc407084108013))) (q (q (w 0x7ac10180428037 0x1b3c36280e906f6 0x1400086b90d7e 0x71409340418006) (w 0x4dc001815303ca 0x68c51a835e808f 0xdec56686d0809b 0x436786c50d7e)) (q (w 0x29a020c0030082 0xdec0ea8acd0dd2 0x1d7c128804680b3 0x1432d80150122) (w 0x292023c04101ee 0x4a423585550dde 0xf14169849b092a 0x13401b803d0af2)))) (q (q (q (w 0x243432b833f093e 0x173c2f0804703aa 0x1bc231862b1082 0x12dc3eb82b90a96) (w 0x1afc36386b50d76 0x1b141f380030a9a 0x196a01bc04101be 0xf602080050212)) (q (w 0x148c123827b0d79 0x5dc32b84d5095a 0x210401e81d5121a 0xdc22282b9110e) (w 0x1b4400286c50a9a 0x1b1c35a86bb0082 0x121c00180010d7e 0x600086cf0182))) (q (q (w 0xb541fc400384ae 0x13ac17d81570a1e 0x2641338431085e 0x23fc3cf85b11246) (w 0x66c2af8a3306f6 0x173c0f98a7f14fa 0xae42d385fb0c56 0xca40478001009e)) (q (w 0x133c26886ed0622 0x408a84710396 0x254a002c00102ba 0xa1c1c08337050a) (w 0x2cc25482ef04d2 0x1e4c3cd86b10f2e 0x13c2d387190dce 0x148201bc2b90fca))))))) (q (q (q (q (q (q (w 0xe2c41f85a5034e 0x30c149896d087e 0xf7c4ac403d8002 0x9cc108842700a2) (w 0x9c0cd864f04f2 0x441f82c902d2 0x1cc23f8188804f 0x8dc0cd801300ce)) (q (w 0x1ca40938421039a 0x9ac28e852d0c9e 0x408e8279051a 0x150426e87988083) (w 0x1b44628311084e 0x7ac023c001137a 0x1c52030c00104e6 0x7ac0208061064a))) (q (q (w 0x20fc0d38029004e 0x4740b6804f0bf6 0x140628001007a 0xbe43f540278002) (w 0x198400889110a02 0x41c318800b0aea 0x1dd43bd855f0f62 0x1c3c362877f0ef2)) (q (w 0xd4c01e8037004e 0x1f9402786410c56 0x142c382b90c3a 0x79c491402782da) (w 0x1d3c40382690896 0xe2c26289aa8053 0xa4c3e3896d087e 0x108a020c0010186)))) (q (q (q (w 0x3d418881e90f92 0x1e52030c0010702 0x11dc4d8846d0052 0x22341c980a100c2) (w 0x18dc02785fb0b4e 0x2d40b680c5056e 0x15a014c0010082 0x122c2818501050e)) (q (w 0x1c413485750022 0x157c3d881070c62 0x1dfc3bc87750dbe 0x2d401b80290e1e) (w 0x169c013808b0082 0x1f9402786410c56 0x5b400282b90c3a 0x23c01e80408023))) (q (q (w 0x81a008c0050022 0x1c5c33188d90596 0x157c11f80e30e2a 0x169c05485bd14fe) (w 0x23c15c87e5009e 0x1b542e340278002 0x8fc123823d0aba 0x1e52014c04f0196)) (q (w 0x8e42968287094a 0xa4073871b0cbe 0x248c133837b075a 0x29fc2af8a7d0b62) (w 0x23c01380b50b7a 0x17ec2d380110dda 0x4002804f0c56 0x404079811e8023))))) (q (q (q (q (w 0x7e4000403d8002 0x186146800080af 0x203ac1870001 0x314000408d822a) (w 0x28606180008123 0x2052c26f0001 0x9c400040a7817e 0x2fe13a80008177)) (q (w 0x2060c2730001 0x9dc00040c38526 0x32e0018180818b 0x2071c11d0001) (w 0x9ac00040e983f6 0x406148800081e7 0x2084c26d0001 0x19fc0004111910a))) (q (q (w 0x45646280008227 0x208ec56d0001 0xc4b3412d830a 0x4d60b180008263) (w 0x209bc6ed0001 0x2684000413b912e 0x53e2298000827b 0x20a9c003130d)) (q (w 0xc292415d937a 0x5a630b800082c7 0x20b7c3150001 0xc14441758316) (w 0x60652b800082ef 0x20c1c1990001 0x2f40004185911e 0x61e0df8000817b)))) (q (q (q (w 0x20c4c1c10001 0x6bc000418b8386 0x63e23a8000831b 0x20ccc1c90001) (w 0x56c00041af8396 0x69e0d3800082b7 0x20dfc96d0001 0x264c00041c1925a)) (q (w 0x47e08f80008387 0x20e2c3b70001 0x4fc00041c783ba 0x7263698000827f) (w 0x2073c0e70001 0x26c00040a98152 0x72e0f080008137 0x20d6c1ad0001))) (q (q (w 0xc0be40818102 0x5f641780008007 0x49a000c5570001 0x1934331416b82d6) (w 0x4d40b541d38e32 0x32401e41358392 0x8dc033822a807b 0x9e4188864f084a)) (q (w 0x192406083810252 0x2443bd87b1020e 0x5b40cc804301d2 0x440e28011000a) (w 0x6fe0df808e80cf 0x11b407a816d0389 0x28422281bf03d2 0x4403383b1011e)))))) (q (q (q (q (q (w 0x157c3274005800a 0x1e5446387548023 0x26b442883e70da2 0x11c3ca406783d6) (w 0x13c02885fb07ce 0x7ac0368115084e 0x33604480cc808f 0x3d63bd810701e9)) (q (w 0x6ba0e2c9a50f29 0x6be23881890a36 0x9423f834700a9 0x24c00980730f5a) (w 0x52c11b819b0596 0x9e401b81270446 0x16bc060817d02d2 0x4e071816d0b0e))) (q (q (w 0x55406b865d006d 0x14840d38345069e 0x13c2fd8051084e 0x1dfc2ba8778804b) (w 0xf7c012855f0efa 0x19402f8a2b0772 0x5b400980f300ae 0x198a009c005035e)) (q (w 0x1c6438788510e02 0x83401582cb0a32 0x17ec00981eb00ee 0x6bc2c387fb009e) (w 0xb2c03b4013800a 0x6bc00980151032 0x11452c4013800a 0x15c0d081451456)))) (q (q (q (w 0x4e402785fb00ee 0x29e42af82790182 0x16bc0dd852d14fe 0x6bc00981cd0b0e) (w 0x100404d4025800a 0x94075808f0186 0x6bc0098139065e 0x30c0134013800a)) (q (w 0x4e0d78013017e 0xdec49180290ee5 0x28cc53e85d704ce 0x4422b8223006e) (w 0x161c2d782790186 0x17b4027862b0bf6 0x832012c08b0a96 0x234c0f5830f019a))) (q (q (w 0x3040f4813d00da 0x11c4096816d004a 0xfe2013c0050026 0x8f41d68301064e) (w 0xdec2d889230cae 0x29fc2af8a7d11e2 0x73434481bb0132 0x3040f48209004e)) (q (w 0x13c2fd85af004a 0x4b42c382b70c6e 0x5b400284710026 0xec40fe8448804f) (w 0x5b401384450356 0x4c09682b90c3a 0x54a013c00508e2 0x29fc53e8247006a))))) (q (q (q (q (w 0x115c0de82230326 0x23c10480250022 0x9e406181e9029a 0x2fc06281c3024e) (w 0x18dc013813f0392 0xadc2d787fb0ba2 0x4c09685870a96 0x2fa009c471000a)) (q (w 0x44c058402584f2 0x1b54388870d0d3a 0x9e4061826908ae 0x2162013c5870b5e) (w 0x2c12980710416 0x1de43bf870f0022 0x462c387fb0b5e 0xa611f814908b9))) (q (q (w 0x1c544d8809f01c9 0x1f942c387fb0d72 0x23405580290572 0xa405380368053) (w 0x12fa014c08d02da 0x10f41dd800105a6 0x39c3ca871b0f32 0x2ac00280290da2)) (q (w 0x60468013014a 0x401e80a70169 0x9c08e40018026 0x400280a9004f) (w 0x7404483048053 0xf9c32d80df0892 0x401480a901be 0x7f43844001800a)))) (q (q (q (w 0xdf2014c7150e1a 0x138c28984c309fe 0x1344027864109c2 0x1dc40fe8752806f) (w 0x8fc01b403d8f26 0x7f43b94037900e 0xf401b87950eaa 0x42404580d30052)) (q (w 0x1874009816d011a 0xa600080050572 0x10f404280350005 0x1c6c3aa81c50ee6) (w 0x22c013879b0da2 0x17442c387fb0156 0xa415c861d0a96 0x4c0008471025a))) (q (q (w 0xc843b84027800a 0x11c41cc812d0e8e 0x1f942a585e100ce 0x9c00a80df0572) (w 0x21ca000c0050002 0x157c16986290ad2 0x39401581cb0776 0x161c15c87fb0fca)) (q (w 0x1dfc36280ab000a 0x43be80130ef2 0xa6053808e804f 0x4b2009c013004e) (w 0x44001402788e2 0x6ec129863103b2 0x16bc3fd86410c3a 0x13c15c800b0abe))))))))) (q (q (q (q (q (q (q (w 0x1df4387877b0b0e 0x1d243b387790efe 0xb4362400b804e 0x1d9c36f87750ef2) (w 0x4c00580df0e92 0x1400086c50efe 0x95404481d28003 0x179c015815a8017)) (q (w 0x2ec04786a90302 0x405e80e9014e 0x143b386c5011a 0x27c2008c0010086) (w 0x3a407d8255046e 0xac165866f1032 0x236416981290776 0x1b1415c87e51222))) (q (q (w 0x1dfc08381990ef6 0x1400880430ef2 0xf9c07c40138002 0x60218000804f) (w 0xc01d82df0a55 0x1d2401680df04a6 0x1dec3bf81071282 0x1de43ba86df0ece)) (q (w 0x1fec30e80010d8a 0x4400985870572 0x4040ba4001800a 0x23433b4003824e) (w 0x2e00580fc800b 0x2a008c2690e19 0x45a005c02b0596 0x10f2009c16502be)))) (q (q (q (w 0x152c29e80e5000e 0x4840e681bc800f 0x5a4093402d8282 0x161c2d7800b005a) (w 0x41e881eb01c6 0x30413c818b08e6 0x19644284035837e 0x63c1e48a33101a)) (q (w 0x193c1dd82d3005a 0x14f410682790016 0x161c2d7854b0bc2 0xb623983d103d6) (w 0x21441cc80890d29 0x17840f583c9101a 0xb406040378a96 0xb4c1dd402d8316))) (q (q (w 0x206408f82cb006e 0x41e88035005a 0x7ba016c18b08e6 0x83428c852d0056) (w 0x7ac187854b0a7a 0x39c2f38010806b 0x1405a81610056 0x5f40938141006a)) (q (w 0x11cc071800102d2 0x9e422b85870b5e 0x16060818b005a 0x314002817d011d) (w 0xb4c20c8036800b 0x7ac24e891f041a 0x1b4046847307a2 0x1402b81270282))))) (q (q (q (q (w 0x1c3a008c00101c6 0x13bc2af402d8502 0xb4c1ef858b14fa 0x28ac24f802b01ce) (w 0x25c40e88161093a 0x15c44681270282 0x11cc071800100da 0xd6046854b0ba2)) (q (w 0x582008c0050022 0x49c40c81410596 0x38c000803500ae 0x440468473000a) (w 0xd605181048023 0x43c05180830d21 0x23e401dc1eb041a 0x4c0e681450092))) (q (q (w 0x30c001817b02fe 0x9e40d6802b0002 0x17c0e4806d0312 0xe002801100ca) (w 0x2fc09a82790015 0x4400083d103d6 0x49a001c00308e6 0x2e00881c30392)) (q (w 0x5ec09781450091 0x4001800b0282 0x19401a40038022 0x5fc009814500be) (w 0xc075800b02f6 0xe00880050002 0x1c34387885103e9 0x121c0f587330e22)))) (q (q (q (w 0x83423983d106a6 0x2441e881eb0156 0x4001808d08e6 0x2e0488002800b) (w 0x145c4d484df0c09 0x1dec2af87490ece 0x152c2e8864b0efa 0xf7c216804f0c82)) (q (w 0xf7405a83d705a6 0x5b403180a700d6 0x2c04680050006 0x7ac1b08a488023) (w 0x14f42f6800b0022 0xc05580050a96 0x160018029011a 0x4c0e6805d0075))) (q (q (w 0xac165817b02fe 0x9e4030816b024e 0xc03181c3014e 0x59c43180050002) (w 0x184093814102f6 0x1400081870386 0x514024815a8023 0x7040c3401382f6)) (q (w 0x44009800b025a 0x472005c001000a 0x11cc0ed812700c2 0x2c00281c30002) (w 0x140148002800b 0x23407481c68007 0x4001820108e6 0x30c047829d0003)))))) (q (q (q (q (q (w 0x42c38a400384f2 0x19440298a13047e 0x18ac0ea8a630096 0x5b415c8841009e) (w 0x156a002c001096e 0x3bc002800b839e 0x22406c40058002 0x30400b83b103d2)) (q (w 0x400182b70a72 0x46002865b01be 0x1b3c3198a7f088d 0x37c32d80110027) (w 0x415b8539000a 0x4613c829c800b 0x45446f82ff008d 0x1b403280f502ba))) (q (q (w 0x5b400880c103d2 0x49406a808e8023 0x4600880eb032e 0x230c10282a902ed) (w 0x12c32881511122 0x2104077885b14c6 0x33c04740178572 0x5c005402981d6)) (q (w 0x6440d2802901de 0x7a402f8209024a 0x18d400880030182 0x5b400080050452) (w 0x75c40c80ee8007 0x155442086330bf2 0xc00088d10572 0x9414e400382da)))) (q (q (q (w 0x62001c0030002 0x407f87790abe 0x24bc00c40058cb6 0x14e400286cb0da2) (w 0xae415b85a71082 0x1632d8001009e 0x3fc3bc87b11515 0x2aec368400b8002)) (q (w 0x4c002800b0d96 0xae415b87e50a72 0x400180df0cb6 0x6542bb81628007) (w 0x7b411c821e800b 0x4606180ec8017 0x201c32a85330441 0x29f43a586d90016))) (q (q (w 0xcc01f82b70a72 0x55c0b880688027 0x149a00bc8230872 0x298a00cc04b0f1a) (w 0x216c401823b000a 0x3438d400583aa 0x9617d80d0801b 0xb4c1b883690701)) (q (w 0x236448885bb036a 0xa601582b90fca 0xd615c88410351 0x149a01dc1b70195) (w 0xf603882390436 0x1e4c401859103aa 0x62022c6e30f02 0x2c42381d500e2))))) (q (q (q (q (w 0x11409981cf053a 0x210402785a7000e 0x10f415b85390572 0x6600180ab0002) (w 0x298c2c881950195 0x2a4c36c85310af6 0x394019801910d2 0xae429e85a71082)) (q (w 0x4179854b009e 0x6625b80030156 0x14e400580050d9d 0xae415b85a71082) (w 0x1b1c35a84b7009e 0x400c86cb0266 0x1944006885a8033 0x1b5425b804f0c56))) (q (q (w 0x1c6400087150e22 0x128c068400d8032 0x123200cca8b097e 0x1b9c05985a1004a) (w 0x9609982b90fca 0x12fa022c0450001 0x4cc00c4047833a 0x1e1400580048033)) (q (w 0x4cc012804b0032 0x1c0728033008a 0x169c055843d05e6 0x165c3fd8585009e) (w 0x415b860f0b0e 0x18a40ac825e800b 0x183c545810d0362 0x4cc0058047056e)))) (q (q (q (w 0xafa003c5870b2e 0x5c11f8221001e 0x1c0d181d50d6e 0x161c2cb85850016) (w 0x2a2c17d804702f2 0x4cc25f82b70c1e 0x1b2c35a86c70d9a 0x340008003000a)) (q (w 0x8140148504800b 0x200c42d81d50262 0xadc31b804f0b4e 0x1c5c38a89b10e32) (w 0x18ec2c482f30e12 0x2ac072843d0a62 0x42c387fb0006 0x1435c86d5001a))) (q (q (w 0x200c01e885a8007 0x100c3a5875311ae 0x10f42ec807b03d6 0x169c01f80390056) (w 0x161402587fb009e 0x14c29340058b0e 0x169c42d807103aa 0x161c2c2804f0c56)) (q (w 0xe4112822103fe 0x161c2c2804b0b2e 0xc7c169840c800f 0x12f4188833706de) (w 0x3611486190702 0x13c31588b30ce9 0x7b411c82b2801f 0xaec2e4800d10b2))))))) (q (q (q (q (q (q (w 0xfc01c80330056 0x409581b501c2 0x6cc0da800f09aa 0x161c2c2804b000e) (w 0x7ac0e780e10002 0xc002847307a2 0x46408d40058002 0xfc26d40078c26)) (q (w 0x340028078801b 0x1602785a70002 0x1d5400981b3100d 0x5cc000400d807e) (w 0x2c3c486b6801f 0x68c0bc82bf03aa 0x95404285970372 0x42c3858505fa))) (q (q (w 0xb4c05b84ee8017 0x162c32540138002 0x126c1ed849f07be 0x200c46b877d0026) (w 0x87410d82090062 0x13c2d3800b0252 0xadc31b854b0ba2 0x1fec07280ab00f6)) (q (w 0x2240f5800f0b0e 0x2e239800104aa 0x2c3cb87850045 0x42c3858505fa) (w 0x3e14181a28017 0x3bc00180050015 0x3bc00040058002 0x1c4436a80228017)))) (q (q (q (w 0x1ae4009c7190002 0x157200cc005002f 0xe0c01380db12fa 0x9243878acd09ba) (w 0x75438886d50e36 0x4328885b040a 0x9602785fb0e32 0xac4a1890303d6)) (q (w 0x1403e86b90032 0x2e2002c0030002 0x112c20587710876 0x1e6c349877d06e6) (w 0x7ac0ea80ab0f12 0x22400782f305fa 0x17ec2c2807b00fe 0x13c2c3825509b6))) (q (q (w 0x2c00180050002 0x16000800b001a 0x12c0298531000d 0x8ec11c85850c56) (w 0x194442d8587009e 0x1614007400783aa 0x73c0ea82550b0e 0x73c4548650801b)) (q (w 0x4006802b0246 0x36002800b0006 0x340f5808904a9 0x211c003400d8016) (w 0x121c000800d039e 0x16002800b0006 0x1ae400089430025 0x1400b4007800a))))) (q (q (q (q (w 0x2c01580248017 0x1ae4003890303d6 0xe001800500fa 0x4da002c08703d5) (w 0x2440c240078082 0x401f80048017 0x92c5038686800b 0x363aa8651046e)) (q (w 0x40068005015d 0x16074802f03d6 0x442d82790015 0x51c225855c8017) (w 0x1d4c3be879b015a 0x1400587891526 0x14f441985850096 0x2d4000854b0b0e))) (q (q (w 0x162002c003000e 0x29c0c24007890e 0x216c15482790d46 0x1c3a586d90e8e) (w 0xc00080af0002 0x3a40be4007800a 0x1bac1c486b10156 0x400387530ee2)) (q (w 0x1dc2002c0050006 0x1e3be879b004e 0xfc2c3824508b1 0x50c03a81268017) (w 0x8bc11a80c50276 0x2e0ea800a801b 0x1afc24380590d89 0x1600080050d9e)))) (q (q (q (w 0x1400081830005 0x15540ca803a801f 0x8c09480330072 0x75411b8053116e) (w 0x18ac25b865110b6 0x7c04e4013809e 0x1e4c3ef837301ca 0x2a4c3a9877d0ec6)) (q (w 0x161402580130f12 0x152c2c3853d0ba2 0x3c00280030002 0x1b2c2dd86d0801f) (w 0x436781d5000a 0x3c362800f0a9a 0x8dc0888686801f 0x2c3aa86510496))) (q (q (w 0x632005c0010006 0x43a982f30156 0x2e00780030016 0x1b041ab8095074d) (w 0x19ec2c089110b76 0xadc328860f0da2 0x14365846d0b0e 0x1afc36786cd03aa)) (q (w 0xc000800f0016 0x298c0b6816e800b 0x8dc13c88b70252 0x1dc2005c65110b6) (w 0x2007c77d0036 0x7a4316400b8016 0x2a8400688f908d6 0x260048000801b)))))) (q (q (q (q (q (w 0x16140258023000d 0x7ac004875b0b0e 0x1ec07280ab001a 0xadc12a853d0c6e) (w 0x1400180010a96 0x3a40a7822e800f 0x194442d823704f2 0x3c009c001001b)) (q (w 0x161431b875b0096 0x7ac2c382b70012 0x1c0158033012e 0xc24383530002) (w 0x6340004007800a 0x14f407280ab0013 0x24400440178a96 0x7ac006800e8013))) (q (q (w 0x161c2c2804b06a6 0xadc31b875b0066 0xf4400b80010012 0x14003848708e6) (w 0x2c3be40058006 0x142c385850086 0x4c36740058006 0x42001c003000a)) (q (w 0x3ac04780f70142 0x6540bb40058006 0x1e0f6812b006a 0x1bf418983b300b5) (w 0x2ac0f484150b7e 0x17b406180bf0176 0x31c03783990a96 0x288c0ea803502da)))) (q (q (q (w 0x23c0d584490efa 0x37c15b86370eb6 0x1407880ff002a 0x82004c0030002) (w 0x17b415384150056 0x374003400b8a96 0x2c01684470afe 0x12c3ad81d5047e)) (q (w 0x18dc1698a1907ce 0xc142d785850b2e 0x542c382b7006e 0x11241cc808f0192) (w 0x37c32d8089018e 0x2e040808e800f 0x140018001000e 0x160c02640078012))) (q (q (w 0x17442c2849f0cfa 0x161c32b806f08c6 0x1b4400286c30a96 0x1b1c35a800301be) (w 0x1afc00086cf03aa 0x2600386c50a9a 0x1704275837f082d 0x11240bb8a03033e)) (q (w 0x12b4255820b000a 0x29dc2bf8515113e 0x1b1c35a865b14f2 0x152c2f081d50206) (w 0x190431585870b5e 0xf9c1a98001009e 0x1b1400180df0da2 0x121c004800b000e))))) (q (w 0x600386cf0006 0x1c000801d0005 0x1c36280010086 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h55 h57 h59 h61 h62 h73 h79 h95 h96 h97 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2500905 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1293 18),(R (R Z2272 u112 112) u124 124),Z3763⟩,⟨Z519,Z1506,(R u98 (R u82 Z2583 82) 98),Z3923⟩,⟨Z792,(R u34 Z1813 34),(R u57 Z2968 57),(R Z4030 u120 120)⟩,⟨Z1048,Z2026,Z3540,Z4141⟩⟩,⟨⟨(R u1 Z213 1),(R Z1364 u59 59),(R (R Z2325 u111 111) u125 125),Z3810⟩,⟨Z611,(R u63 Z1566 63),Z2652,Z3947⟩,⟨(R u82 Z909 82),Z1875,(R u126 (R Z3228 u125 125) 126),Z4054⟩,⟨(R u82 Z1103 82),(R u73 Z2097 73),Z3596,(R u82 Z1103 82)⟩⟩,⟨⟨Z322,Z1403,(R u126 Z2374 126),Z3858⟩,⟨(R u73 Z651 73),(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),(R Z3970 u79 79)⟩,⟨Z950,(R u98 Z1932 98),Z3341,(R Z4095 u120 120)⟩,⟨Z1167,Z2170,Z3644,Z1167⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1468,Z2453,Z3900⟩,⟨Z735,Z1768,Z2872,Z4002⟩,⟨(R u82 Z1000 82),(R Z1984 u55 55),Z3467,Z4119⟩,⟨Z1205,Z2224,Z3722,Z1205⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u18 Z1305 18),Z2281,Z3774⟩,⟨Z531,(R Z1525 u62 62),Z2598,Z3929⟩,⟨(R u32 Z797 32),(R u98 Z1836 98),Z3085,Z4038⟩,⟨Z1064,Z2033,Z3560,(R Z4145 u120 120)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1375,Z2330,Z3823⟩,⟨Z615,(R u63 Z1573 63),Z2656,(R Z3952 u112 112)⟩,⟨Z917,Z1892,Z3318,Z4058⟩,⟨(R u82 Z1113 82),(R u34 Z2122 34),Z3616,(R u82 Z1113 82)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u69 69) u79 79),(R u32 Z1412 32),(R u63 Z2388 63),Z3868⟩,⟨Z671,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),(R Z3974 u79 79)⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z1942 98),Z3388,(R Z4105 u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2195 u59 59),Z3665,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R Z1473 u61 61),(R Z2460 u64 64),Z3906⟩,⟨Z750,Z1778,(R (R Z2881 u55 55) u64 64),(R Z4013 u124 124)⟩,⟨(R u82 Z1010 82),(R Z2006 u111 111),Z3493,Z4125⟩,⟨Z1235,Z2230,Z3735,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1323 82),(R Z2299 u61 61),Z3789⟩,⟨(R u73 Z541 73),(R u126 Z1535 126),(R (R Z2620 u55 55) u59 59),Z3934⟩,⟨(R u18 (R u1 Z833 1) 18),Z1852,(R (R Z3092 u59 59) u64 64),Z4042⟩,⟨Z1076,(R (R Z2058 u112 112) u120 120),Z3575,Z4153⟩⟩,⟨⟨Z309,(R Z1391 u123 123),Z2344,Z3831⟩,⟨Z622,(R u32 Z1623 32),Z2671,(R Z3957 u120 120)⟩,⟨Z934,Z1905,Z3325,(R Z4063 u124 124)⟩,⟨Z1132,(R u34 Z2132 34),Z3620,Z1132⟩⟩,⟨⟨Z400,Z1428,(R u63 Z2396 63),Z3882⟩,⟨Z719,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,(R (R Z3979 u79 79) u124 124)⟩,⟨(R u18 Z972 18),Z1955,Z3427,Z4109⟩,⟨(R u32 Z1187 32),Z2211,Z3686,(R u32 Z1187 32)⟩⟩,⟨⟨(R u73 Z486 73),(R (R Z1495 u95 95) u125 125),(R (R (R Z2538 u81 81) u97 97) u121 121),Z3911⟩,⟨(R u32 Z780 32),(R (R Z1795 u67 67) u97 97),(R u57 Z2921 57),Z4022⟩,⟨Z1027,Z2011,Z3500,(R Z4129 u120 120)⟩,⟨(R u57 Z1248 57),Z2240,Z3742,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1344,Z2311,Z3803⟩,⟨Z565,(R u63 (R u32 Z1557 32) 63),(R Z2643 u119 119),Z3941⟩,⟨(R u18 Z890 18),Z1867,(R u128 (R u126 Z3217 126) 128),(R Z4046 u120 120)⟩,⟨(R u18 Z1087 18),(R u57 Z2076 57),Z3582,(R Z4160 u124 124)⟩⟩,⟨⟨Z317,(R u32 Z1395 32),Z2362,Z3847⟩,⟨Z633,(R (R u32 Z1631 32) u64 64),Z2706,(R Z3964 u79 79)⟩,⟨Z938,(R u34 Z1916 34),Z3333,(R Z4085 u112 112)⟩,⟨(R Z1153 u55 55),(R u98 Z2151 98),Z3637,(R Z1153 u55 55)⟩⟩,⟨⟨Z404,Z1452,(R u63 Z2402 63),Z3886⟩,⟨Z723,Z1754,(R Z2779 u62 62),Z3993⟩,⟨(R u18 Z985 18),Z1971,Z3460,(R Z4115 u112 112)⟩,⟨(R u32 Z1197 32),(R Z2220 u123 123),Z3704,(R u32 Z1197 32)⟩⟩,⟨⟨Z498,Z1500,(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨Z784,(R u34 Z1801 34),(R (R (R u57 Z2934 57) u59 59) u61 61),Z4026⟩,⟨Z1039,Z2017,Z3521,(R Z4135 u112 112)⟩,⟨(R u73 Z1267 73),Z2247,Z3756,(R u73 Z1267 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R u18 Z1297 18),(R (R Z2274 u112 112) u124 124),Z3764⟩,⟨Z522,Z1508,(R u98 (R u82 Z2586 82) 98),Z3924⟩,⟨(R u32 Z793 32),(R u98 Z1826 98),(R u57 Z2969 57),(R Z4032 u124 124)⟩,⟨Z1051,Z2028,Z3542,Z4142⟩⟩,⟨⟨Z287,(R Z1366 u59 59),(R (R Z2326 u111 111) u125 125),Z3813⟩,⟨Z612,(R u63 Z1569 63),Z2653,Z3949⟩,⟨(R u82 Z912 82),Z1880,(R u63 Z3246 63),Z4055⟩,⟨(R u82 Z1107 82),(R u73 Z2103 73),Z3602,(R u82 Z1107 82)⟩⟩,⟨⟨Z323,Z1404,(R u126 Z2375 126),Z3860⟩,⟨Z654,(R u34 Z1719 34),Z2732,(R Z3971 u79 79)⟩,⟨Z952,(R u98 Z1936 98),Z3382,(R Z4099 u124 124)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2174,Z3649,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R Z1469 u61 61),(R Z2456 u64 64),Z3901⟩,⟨Z747,Z1769,Z2875,Z4005⟩,⟨(R u82 Z1007 82),Z1985,Z3488,(R Z4120 u120 120)⟩,⟨Z1211,Z2226,Z3724,Z1211⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u18 Z1306 18),Z2285,Z3784⟩,⟨Z532,Z1532,(R (R Z2615 u55 55) u59 59),Z3930⟩,⟨Z814,(R u98 Z1837 98),Z3086,Z4039⟩,⟨(R (R Z1070 u69 69) u81 81),Z2034,Z3561,(R Z4146 u120 120)⟩⟩,⟨⟨Z300,(R Z1388 u95 95),Z2331,Z3826⟩,⟨Z618,(R u32 Z1617 32),Z2664,Z3953⟩,⟨Z922,(R (R Z1900 u69 69) u97 97),Z3319,Z4059⟩,⟨(R u82 Z1119 82),(R u34 Z2125 34),Z3617,(R u82 Z1119 82)⟩⟩,⟨⟨(R (R (R Z352 u67 67) u69 69) u79 79),(R u32 Z1413 32),(R u63 Z2390 63),Z3875⟩,⟨Z694,(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),(R Z3975 u79 79)⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z1943 98),Z3390,Z4106⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2196 u59 59),Z3670,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1478,Z2488,Z3907⟩,⟨Z777,Z1780,(R (R Z2883 u55 55) u64 64),Z4017⟩,⟨(R u82 Z1011 82),(R (R Z2008 u111 111) u119 119),Z3495,Z4126⟩,⟨Z1236,Z2231,Z3737,Z1236⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1325 82),(R Z2300 u61 61),Z3799⟩,⟨(R u73 Z542 73),(R u126 Z1536 126),Z2636,(R Z3936 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1854,(R (R Z3093 u59 59) u64 64),Z4043⟩,⟨(R u18 Z1077 18),Z2064,Z3577,(R Z4154 u120 120)⟩⟩,⟨⟨Z314,(R (R Z1392 u95 95) u123 123),(R Z2354 u62 62),Z3832⟩,⟨Z626,(R (R u32 Z1628 32) u64 64),Z2673,(R Z3959 u124 124)⟩,⟨Z935,(R u34 Z1906 34),Z3327,Z4079⟩,⟨Z1135,(R u34 Z2134 34),Z3632,Z1135⟩⟩,⟨⟨Z401,(R (R Z1442 u96 96) u124 124),(R u63 Z2398 63),Z3883⟩,⟨Z720,Z1746,Z2756,Z3981⟩,⟨(R u18 Z981 18),Z1958,Z3437,(R Z4110 u120 120)⟩,⟨(R u32 Z1190 32),(R (R Z2217 u111 111) u123 123),Z3688,(R u32 Z1190 32)⟩⟩,⟨⟨(R u73 Z489 73),(R (R Z1496 u95 95) u125 125),(R (R (R Z2539 u81 81) u97 97) u121 121),Z3912⟩,⟨Z781,(R (R Z1796 u67 67) u97 97),(R u57 Z2922 57),Z4023⟩,⟨Z1032,Z2013,Z3505,(R Z4131 u124 124)⟩,⟨(R Z1256 u9 9),Z2242,Z3745,(R Z1256 u9 9)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z1349,Z2320,Z3805⟩,⟨Z588,(R u63 (R u32 Z1560 32) 63),(R (R Z2645 u119 119) u123 123),Z3943⟩,⟨(R u18 (R Z900 u2 2) 18),Z1868,(R u128 (R u126 Z3218 126) 128),(R Z4048 u124 124)⟩,⟨(R u18 Z1088 18),(R Z2086 u9 9),Z3589,(R (R Z4163 u120 120) u124 124)⟩⟩,⟨⟨Z318,(R u32 Z1399 32),(R u126 Z2363 126),Z3848⟩,⟨Z634,(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),(R Z3965 u79 79)⟩,⟨Z940,(R u34 Z1917 34),Z3335,Z4088⟩,⟨(R Z1154 u55 55),(R u98 Z2154 98),Z3639,(R Z1154 u55 55)⟩⟩,⟨⟨Z405,Z1453,Z2446,Z3895⟩,⟨Z725,Z1763,(R u126 Z2787 126),Z3995⟩,⟨(R u82 Z997 82),(R Z1979 u55 55),Z3462,Z4116⟩,⟨(R u32 Z1199 32),(R (R Z2221 u111 111) u123 123),Z3716,(R u32 Z1199 32)⟩⟩,⟨⟨Z512,(R u32 Z1501 32),(R u34 (R u18 Z2560 18) 34),(R Z3919 u79 79)⟩,⟨(R u32 Z785 32),(R u34 Z1802 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4027⟩,⟨Z1043,Z2019,Z3524,(R Z4136 u112 112)⟩,⟨(R u73 Z1273 73),Z2253,Z3758,(R u73 Z1273 73)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R u18 Z1299 18),(R (R Z2275 u112 112) u124 124),Z3765⟩,⟨Z529,(R u32 Z1512 32),(R u98 (R u82 Z2587 82) 98),Z3926⟩,⟨Z795,(R u98 Z1827 98),(R Z2991 u62 62),Z4034⟩,⟨Z1053,Z2029,Z3543,Z4143⟩⟩,⟨⟨Z288,(R Z1367 u59 59),(R (R Z2328 u111 111) u125 125),Z3816⟩,⟨Z613,(R u63 Z1571 63),Z2654,Z3950⟩,⟨(R u82 Z914 82),Z1881,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z4056 u112 112)⟩,⟨(R u82 Z1108 82),Z2117,Z3613,(R u82 Z1108 82)⟩⟩,⟨⟨Z336,(R u32 Z1406 32),Z2384,Z3861⟩,⟨(R u73 Z663 73),(R u34 (R Z1729 u2 2) 34),Z2736,(R (R Z3972 u79 79) u112 112)⟩,⟨Z961,(R u98 Z1937 98),Z3384,Z4103⟩,⟨(R Z1178 u119 119),(R Z2191 u59 59),Z3651,(R Z1178 u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),(R Z1470 u61 61),(R Z2458 u64 64),Z3902⟩,⟨Z748,Z1770,Z2878,Z4007⟩,⟨(R u82 Z1008 82),Z1997,Z3489,(R Z4122 u124 124)⟩,⟨Z1214,Z2228,Z3726,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1316 82),Z2294,Z3786⟩,⟨(R Z533 u9 9),(R u126 Z1533 126),(R (R Z2616 u55 55) u59 59),(R Z3931 u112 112)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1838 98),Z3087,Z4040⟩,⟨(R (R Z1072 u69 69) u81 81),Z2041,Z3572,(R Z4149 u124 124)⟩⟩,⟨⟨Z302,(R (R Z1389 u95 95) u123 123),Z2333,Z3829⟩,⟨Z620,(R u32 Z1618 32),Z2665,Z3954⟩,⟨Z924,(R (R Z1901 u69 69) u97 97),Z3321,Z4060⟩,⟨(R u82 Z1120 82),(R u34 Z2128 34),Z3618,(R u82 Z1120 82)⟩⟩,⟨⟨Z353,Z1418,(R u63 Z2392 63),Z3880⟩,⟨Z695,(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),(R Z3976 u79 79)⟩,⟨Z970,(R u98 Z1944 98),Z3422,Z4107⟩,⟨Z1182,Z2198,Z3680,Z1182⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1481,(R u57 Z2499 57),Z3908⟩,⟨Z778,Z1789,(R (R Z2884 u55 55) u64 64),Z4018⟩,⟨Z1023,(R (R Z2009 u111 111) u119 119),Z3496,Z4127⟩,⟨(R u57 Z1239 57),Z2233,Z3739,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨Z185,Z1341,(R Z2302 u61 61),Z3800⟩,⟨Z548,(R u126 Z1545 126),(R (R Z2641 u119 119) u123 123),(R Z3938 u124 124)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1860,(R (R Z3094 u59 59) u64 64),Z4044⟩,⟨(R u18 Z1081 18),(R u57 Z2067 57),Z3578,(R Z4156 u124 124)⟩⟩,⟨⟨Z315,(R (R Z1393 u95 95) u123 123),(R Z2355 u62 62),Z3835⟩,⟨Z628,(R (R u32 Z1629 32) u64 64),(R (R Z2699 u120 120) u124 124),(R Z3961 u79 79)⟩,⟨Z936,(R u34 Z1910 34),Z3328,Z4081⟩,⟨Z1141,(R u98 Z2145 98),Z3633,Z1141⟩⟩,⟨⟨Z402,(R (R Z1446 u96 96) u124 124),(R u63 Z2399 63),Z3884⟩,⟨Z721,Z1751,Z2757,Z3983⟩,⟨(R u18 Z982 18),Z1962,Z3452,(R Z4112 u124 124)⟩,⟨(R u32 Z1191 32),(R Z2218 u111 111),Z3689,(R u32 Z1191 32)⟩⟩,⟨⟨(R u73 Z492 73),(R (R Z1497 u95 95) u125 125),Z2541,(R Z3914 u120 120)⟩,⟨Z782,Z1799,(R u57 Z2932 57),Z4024⟩,⟨Z1037,Z2014,Z3506,(R Z4133 u112 112)⟩,⟨Z1262,Z2243,Z3746,Z1262⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1355,(R (R Z2323 u111 111) u125 125),Z3806⟩,⟨Z590,(R u63 (R u32 Z1562 32) 63),(R (R Z2646 u119 119) u123 123),Z3944⟩,⟨(R u82 Z906 82),Z1872,(R u128 (R u126 Z3219 126) 128),Z4051⟩,⟨(R u18 Z1089 18),Z2091,Z3591,(R u18 Z1089 18)⟩⟩,⟨⟨Z319,(R u32 Z1400 32),Z2364,Z3849⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),(R Z3967 u79 79)⟩,⟨Z941,(R u34 Z1918 34),Z3337,Z4091⟩,⟨(R Z1155 u55 55),(R u98 Z2157 98),Z3641,(R Z1155 u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1455,Z2448,Z3896⟩,⟨Z726,Z1764,(R Z2802 u120 120),Z3997⟩,⟨(R u82 Z998 82),(R Z1982 u55 55),Z3463,Z4117⟩,⟨(R u32 Z1200 32),(R (R Z2222 u111 111) u123 123),Z3718,(R u32 Z1200 32)⟩⟩,⟨⟨Z517,(R u32 Z1502 32),(R u34 (R u18 Z2561 18) 34),Z3920⟩,⟨Z786,(R u34 Z1810 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4028⟩,⟨Z1044,Z2020,Z3525,(R (R Z4137 u112 112) u120 120)⟩,⟨Z1288,Z2258,Z3760,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R u18 Z1302 18),Z2276,Z3773⟩,⟨Z530,(R u32 Z1514 32),Z2594,Z3928⟩,⟨(R u32 Z796 32),(R u98 Z1828 98),(R (R Z3015 u121 121) u124 124),Z4036⟩,⟨Z1058,Z2031,Z3546,Z4144⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1370,Z2329,Z3817⟩,⟨Z614,(R u63 Z1572 63),Z2655,Z3951⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1886,Z3317,Z4057⟩,⟨(R u82 Z1109 82),(R u34 Z2119 34),Z3614,(R u82 Z1109 82)⟩⟩,⟨⟨(R (R (R Z347 u67 67) u69 69) u79 79),(R u32 Z1407 32),(R u63 Z2385 63),Z3866⟩,⟨(R (R Z668 u69 69) u79 79),(R u98 Z1735 98),Z2745,(R Z3973 u79 79)⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z1938 98),Z3385,Z4104⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2193 u59 59),Z3661,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R Z1471 u61 61),(R Z2459 u64 64),Z3904⟩,⟨Z749,Z1777,(R (R Z2880 u55 55) u64 64),(R Z4009 u120 120)⟩,⟨(R u82 Z1009 82),(R (R Z2005 u111 111) u119 119),Z3491,(R Z4124 u112 112)⟩,⟨(R (R Z1230 u96 96) u120 120),Z2229,Z3733,(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1319 82),(R Z2297 u61 61),Z3787⟩,⟨(R Z536 u9 9),Z1534,(R (R Z2619 u55 55) u59 59),Z3932⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u98 Z1839 98),Z3091,(R Z4041 u112 112)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2044,Z3574,(R Z4150 u124 124)⟩⟩,⟨⟨Z308,(R (R Z1390 u95 95) u123 123),Z2342,Z3830⟩,⟨Z621,(R u32 Z1620 32),Z2670,Z3955⟩,⟨Z926,(R (R Z1903 u69 69) u97 97),Z3323,(R Z4061 u120 120)⟩,⟨Z1129,(R u34 Z2131 34),Z3619,Z1129⟩⟩,⟨⟨Z363,Z1423,(R u63 Z2394 63),Z3881⟩,⟨Z718,(R u98 Z1742 98),(R (R Z2752 u119 119) u125 125),(R (R Z3977 u79 79) u120 120)⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),Z3424,Z4108⟩,⟨(R u32 Z1184 32),Z2205,Z3684,(R u32 Z1184 32)⟩⟩,⟨⟨(R u73 Z455 73),Z1490,Z2511,(R Z3909 u112 112)⟩,⟨Z779,(R (R Z1794 u67 67) u97 97),(R u57 Z2920 57),Z4020⟩,⟨Z1025,(R (R Z2010 u111 111) u119 119),Z3498,Z4128⟩,⟨(R u57 Z1242 57),Z2235,Z3741,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z1343,Z2307,Z3801⟩,⟨(R u73 Z554 73),(R u126 Z1546 126),(R (R Z2642 u119 119) u123 123),(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1866,(R (R Z3096 u59 59) u64 64),Z4045⟩,⟨(R u18 Z1083 18),(R u57 Z2070 57),Z3579,(R Z4158 u120 120)⟩⟩,⟨⟨Z316,Z1394,(R u126 Z2361 126),Z3837⟩,⟨Z632,(R (R u32 Z1630 32) u64 64),Z2700,(R Z3963 u79 79)⟩,⟨Z937,(R u34 Z1911 34),Z3331,Z4083⟩,⟨(R Z1151 u55 55),(R u98 Z2148 98),Z3635,(R Z1151 u55 55)⟩⟩,⟨⟨Z403,Z1447,(R u63 Z2401 63),Z3885⟩,⟨Z722,Z1752,(R Z2778 u62 62),Z3985⟩,⟨(R u18 Z983 18),Z1965,Z3456,Z4114⟩,⟨Z1192,(R (R Z2219 u111 111) u123 123),Z3691,Z1192⟩⟩,⟨⟨Z497,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),(R Z3916 u124 124)⟩,⟨(R u32 Z783 32),(R u34 Z1800 34),(R (R (R u57 Z2933 57) u59 59) u61 61),(R Z4025 u112 112)⟩,⟨Z1038,Z2016,Z3517,(R Z4134 u112 112)⟩,⟨(R u73 Z1264 73),Z2245,Z3749,(R u73 Z1264 73)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z1363 u59 59),(R Z2324 u111 111),Z3809⟩,⟨Z598,(R u63 (R u32 Z1563 32) 63),Z2647,Z3945⟩,⟨(R u82 Z907 82),Z1874,(R u126 Z3223 126),Z4053⟩,⟨(R u18 Z1094 18),(R u73 Z2094 73),Z3594,(R u18 Z1094 18)⟩⟩,⟨⟨Z320,(R u32 Z1401 32),(R u126 Z2365 126),Z3854⟩,⟨(R u73 Z650 73),(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),(R Z3969 u79 79)⟩,⟨Z948,(R u34 Z1922 34),Z3339,Z4093⟩,⟨Z1158,Z2166,Z3642,Z1158⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1464,Z2450,(R Z3897 u79 79)⟩,⟨Z729,Z1765,Z2871,(R Z3999 u112 112)⟩,⟨(R u82 Z999 82),(R Z1983 u55 55),Z3465,Z4118⟩,⟨(R u32 Z1202 32),Z2223,Z3719,(R u32 Z1202 32)⟩⟩,⟨⟨Z518,(R u32 Z1503 32),(R u98 (R u82 Z2577 82) 98),Z3922⟩,⟨(R u32 Z787 32),(R u34 Z1811 34),Z2965,Z4029⟩,⟨Z1046,Z2025,Z3536,(R (R Z4139 u112 112) u124 124)⟩,⟨(R u18 Z1290 18),(R (R Z2270 u112 112) u124 124),Z3762,(R u18 Z1290 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
