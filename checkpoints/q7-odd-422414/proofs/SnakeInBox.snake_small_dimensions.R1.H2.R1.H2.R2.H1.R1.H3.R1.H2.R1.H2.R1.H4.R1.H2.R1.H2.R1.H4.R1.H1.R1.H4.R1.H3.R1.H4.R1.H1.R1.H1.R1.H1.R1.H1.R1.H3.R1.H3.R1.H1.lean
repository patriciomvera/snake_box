import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2573931 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 2031736) (lf 90119) (lf 90119)) (lf 26941189316623) (lf 62128917192777) (lf 16309313715)) (node (node (lf 3422773267) (lf 138551351017536) (lf 3422773267) (lf 3422773267)) (lf 1482931) (lf 8120901657) (lf 8658067569)) (node (lf 102814874558603) (lf 12550774941) (lf 139103053652125) (lf 3309881)) (node (lf 96218610196615) (lf 15638012041) (lf 58830516477995) (lf 3424615))) (node (node (node (lf 13355786375) (lf 100066027552796) (lf 13355786375) (lf 13355786375)) (lf 62125695688749) (lf 63228026200147) (lf 139104933028083)) (node (node (lf 810733705035423890) (lf 126458870415456) (lf 810733705035423890) (lf 810733705035423890)) (lf 828762948696850582) (lf 51133398278219) (lf 3350935)) (node (lf 10537361557) (lf 1441222253865271328) (lf 123709823778976) (lf 3227973)) (node (lf 12416524455) (lf 129207314800843) (lf 68727060930637) (lf 3309933))) (node (node (node (lf 1138699) (lf 131953073193006) (lf 1138699) (lf 1138699)) (lf 1080961229026328744) (lf 5973385299) (lf 70926621122665)) (node (node (lf 100615582834823) (lf 136355548954736) (lf 100615582834823) (lf 100615582834823)) (lf 106115288719541) (lf 120410617757850) (lf 3178789)) (node (lf 4362346525) (lf 5302198343) (lf 1612345848116068390) (lf 3244369)) (node (lf 58827831861259) (lf 14832738507) (lf 1974385) (lf 3375481))) (node (node (node (lf 3154239499) (lf 119859250413626) (lf 3154239499) (lf 3154239499)) (lf 11289920815357093109778) (lf 9003002018649834406036) (lf 16711884985)) (node (lf 1946378251) (lf 32439015923739) (lf 105181121517887267174711324) (lf 3506479)) (node (lf 1417385) (lf 1646665) (lf 66528037642281) (lf 3539291)) (node (lf 1417261) (lf 114912858300615) (lf 132506990739632) (lf 3473791)))) (node (node (node (node (lf 1204363) (lf 100065759117336) (lf 1204363) (lf 1204363)) (lf 1360113478899384334) (lf 132505178595533) (lf 2007157)) (node (node (lf 10403094675) (lf 128656685744206) (lf 10403094675) (lf 10403094675)) (lf 1482901) (lf 53332287234073) (lf 8658034785)) (node (lf 120409073868939) (lf 16980123829) (lf 53332555735073) (lf 3473723)) (node (lf 127005875364007) (lf 58829174317131) (lf 1630361895557480490) (lf 3178857))) (node (node (node (lf 11208417415) (lf 119857237147676) (lf 11208417415) (lf 11208417415)) (lf 62126769446957) (lf 7718199315) (lf 136905641074869)) (node (node (lf 1677910035) (lf 136354475212896) (lf 1677910035) (lf 1677910035)) (lf 35737953558569) (lf 1558296054712647754) (lf 3547567)) (node (lf 2214813719) (lf 12953526433) (lf 63229100089443) (lf 3211591)) (node (lf 11879653513) (lf 981897982156300426) (lf 13429788191944845393964) (lf 3457393))) (node (node (node (lf 2885902347) (lf 102266795671606) (lf 2885902347) (lf 2885902347)) (lf 1466419) (lf 7852466261) (lf 66528305946681)) (node (node (lf 100065692762246) (lf 138555109113976) (lf 100065692762246) (lf 100065692762246)) (lf 136902151184567) (lf 68725987057755) (lf 3309861)) (node (lf 6510092321) (lf 6912860231) (lf 15638257831) (lf 3342675)) (node (lf 102816082665643) (lf 14027432077) (lf 70926084153393) (lf 3539321))) (node (node (node (lf 5301723143) (lf 131953878499386) (lf 5301723143) (lf 5301723143)) (lf 133603213631667) (lf 5570617367) (lf 68727329366109)) (node (lf 50029725442059) (lf 1414162721943142426) (lf 123709890977949) (lf 3162419)) (node (lf 1368103) (lf 5973352521) (lf 132506789404873) (lf 3318163)) (node (lf 7315267629) (lf 114363102478534) (lf 1085497268139327664) (lf 1277980)))) (node (node (node (node (lf 2617368583) (lf 119856968712216) (lf 2617368583) (lf 2617368583)) (lf 96218744414351) (lf 132506252353741) (lf 68727329415253)) (node (node (lf 12013723795) (lf 138552290541646) (lf 12013723795) (lf 12013723795)) (lf 31339772796951) (lf 136903762026649) (lf 8657838145)) (node (lf 981886983818403978) (lf 16980025501) (lf 12987084341976316379168) (lf 3375425)) (node (lf 1384489) (lf 58829174300683) (lf 129758144315562) (lf 3359083))) (node (node (node (lf 1122313) (lf 131951865233436) (lf 1122313) (lf 1122313)) (lf 106114751783085) (lf 120410819158163) (lf 2040051)) (node (node (lf 3691175955) (lf 133056342933606) (lf 3691175955) (lf 3691175955)) (lf 66524279136281) (lf 121510733439179) (lf 3244315)) (node (lf 1288047087359016974) (lf 630857) (lf 15705358563) (lf 3342667)) (node (lf 8560118009301034123400) (lf 5436448843) (lf 132507057873069) (lf 3424627))) (node (node (node (lf 11476787339) (lf 123157516910646) (lf 11476787339) (lf 11476787339)) (lf 63225878454323) (lf 14832804051) (lf 13872528070710125199448)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 68725718605853) (lf 3309863)) (node (lf 106113677893785) (lf 12027736546106405347334) (lf 1044962122311188646) (lf 3473751)) (node (lf 129205167055019) (lf 44535523139599) (lf 13577312604388730732592) (lf 3391869))) (node (node (node (lf 113811198697611) (lf 113262583201856) (lf 113811198697611) (lf 113811198697611)) (lf 1089971177462849682) (lf 188021991850006) (lf 1711438235534458972)) (node (lf 3959644171) (lf 102816351084699) (lf 121510733389981) (lf 3391797)) (node (lf 30239724199943) (lf 14564270279) (lf 132506789159081) (lf 3490145)) (node (lf 1450157) (lf 113813011087502) (lf 63228563054643) (lf 1572928)))) (node (node (node (node (lf 4765048839) (lf 131951596797976) (lf 4765048839) (lf 4765048839)) (lf 96768768655502) (lf 1080987069898653896) (lf 66528305913909)) (node (node (lf 14161436819) (lf 131956025983066) (lf 14161436819) (lf 14161436819)) (lf 1396146124410372118) (lf 136903761928345) (lf 3227907)) (node (lf 10478164982626875818004) (lf 1135012671294636188) (lf 123709890896033) (lf 3522881)) (node (lf 3825606697) (lf 12175328519691929477130) (lf 62129722712141) (lf 3506539))) (node (node (node (lf 92369178402950) (lf 100067235512366) (lf 92369178402950) (lf 92369178402950)) (lf 132504104607919) (lf 119860996235410) (lf 1990839)) (node (node (lf 188423) (lf 133056611369066) (lf 188423) (lf 188423)) (lf 66524816023593) (lf 990912328639266970) (lf 3440927)) (node (lf 157232310435854) (lf 1745097) (lf 57731273482311) (lf 3457359)) (node (lf 58827831877675) (lf 7315529805) (lf 139104396091565) (lf 3277173))) (node (node (node (lf 13624500363) (lf 136351656640566) (lf 13624500363) (lf 13624500363)) (lf 63225610002451) (lf 16443449557) (lf 16712114409)) (node (lf 7969822190145161576584) (lf 136901614182553) (lf 53332555702301) (lf 3359023)) (node (lf 105563922071704) (lf 126457663258823) (lf 62129454243881) (lf 3391835)) (node (lf 1053944579064430763) (lf 12322785372643846045710) (lf 132507057856689) (lf 3359103))) (node (node (node (lf 1204243) (lf 128655746220096) (lf 1204243) (lf 1204243)) (lf 7852171315) (lf 6510288969) (lf 16980484317)) (node (lf 50031738707979) (lf 12953542813) (lf 139103322218701) (lf 3506487)) (node (lf 10846928735012546469894) (lf 15638077641) (lf 1117020816129196200) (lf 3260771)) (node (lf 1941677) (lf 53331750412361) (lf 1666395090623021106) (lf 1884262))))) (node (node (node (node (node (lf 141838208024582) (lf 2064508) (lf 141838208024582) (lf 141838208024582)) (lf 25841409253391) (lf 12396644407632502292552) (lf 16309182643)) (node (node (lf 5570256915) (lf 119860592590926) (lf 5570256915) (lf 5570256915)) (lf 12148170901) (lf 66526963769429) (lf 8658067553)) (node (lf 120407060603019) (lf 16980074669) (lf 9298154428528259072156) (lf 3359035)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 1630362445917470794) (lf 3457383))) (node (node (node (lf 10134610055) (lf 102265050841116) (lf 10134610055) (lf 10134610055)) (lf 35737416622121) (lf 63227623530515) (lf 139104664576213)) (node (node (lf 954862087519248530) (lf 128657893703776) (lf 954862087519248530) (lf 954862087519248530)) (lf 1515577) (lf 51133398278171) (lf 3449251)) (node (lf 14832378013) (lf 1441222253865205792) (lf 123709555343520) (lf 3293509)) (node (lf 11342766217) (lf 120410416439435) (lf 68727060930605) (lf 3342701))) (node (node (node (lf 1812062219) (lf 133052584837166) (lf 1812062219) (lf 1812062219)) (lf 1080969475564880044) (lf 6241820755) (lf 70926621122649)) (node (node (lf 83573018345606) (lf 138554572243056) (lf 83573018345606) (lf 83573018345606)) (lf 101717107974297) (lf 1810525) (lf 3195173)) (node (lf 6509830173) (lf 56630151028807) (lf 1612345298024710182) (lf 3260753)) (node (lf 10994520702001000833034) (lf 15906480331) (lf 70926084186217) (lf 3408249))) (node (node (node (lf 5301723147) (lf 123157785346106) (lf 5301723147) (lf 5301723147)) (lf 102816619602099) (lf 5973368903) (lf 136905641238745)) (node (lf 3959660571) (lf 172627285393450) (lf 123709890978005) (lf 3522863)) (node (lf 1482921) (lf 5436416071) (lf 13282196222757367775272) (lf 3178845)) (node (lf 3288703019) (lf 114912858300559) (lf 1085497268139327664) (lf 3506559)))) (node (node (node (node (lf 9799024774) (lf 102264782405656) (lf 9799024774) (lf 9799024774)) (lf 1360112928808026126) (lf 123709085573321) (lf 68727597867123)) (node (node (lf 12013707411) (lf 131955220676686) (lf 12013707411) (lf 12013707411)) (lf 2007221) (lf 66526963769369) (lf 8658034753)) (node (lf 837755303000948874) (lf 12953428125) (lf 12987084341976316444752) (lf 3506491)) (node (lf 127005338427527) (lf 58829979623499) (lf 130307900137643) (lf 3211625))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (lf 62126769446953) (lf 63228026183699) (lf 1117027414004367540)) (node (node (lf 3691192343) (lf 138553498501216) (lf 3691192343) (lf 3691192343)) (lf 35737953558553) (lf 1558296054712647706) (lf 3383707)) (node (lf 2214813711) (lf 12953460897) (lf 194620672491619) (lf 3342663)) (node (lf 15637815465) (lf 1053955576194228362) (lf 13429788193594314162220) (lf 3482023))) (node (node (node (lf 5033385995) (lf 105565330604086) (lf 5033385995) (lf 5033385995)) (lf 32439284441139) (lf 5973385237) (lf 70926621024345)) (node (lf 1253401) (lf 101717107875993) (lf 53332555816989) (lf 3326245)) (node (lf 35736342732825) (lf 5302181895) (lf 128108608413863) (lf 3359063)) (node (lf 129204361732267) (lf 15906611405) (lf 62129454063665) (lf 3187075))) (node (node (node (lf 43433863536647) (lf 133053390143546) (lf 43433863536647) (lf 43433863536647)) (lf 133603213598867) (lf 188022394601542) (lf 14020102025498824900700)) (node (lf 50031738724379) (lf 12550824107) (lf 139103053766869) (lf 3277107)) (node (lf 30239724216359) (lf 7047094345) (lf 132506789404841) (lf 3375457)) (node (lf 11879686315) (lf 936862535504150670) (lf 1990771) (lf 1425454)))) (node (node (node (node (lf 4764852231) (lf 123155503644696) (lf 4764852231) (lf 4764852231)) (lf 792729753094504590) (lf 132506252353737) (lf 68727329415221)) (node (node (lf 14161207443) (lf 123159932829786) (lf 14161207443) (lf 14161207443)) (lf 1396146674501828646) (lf 136904298930377) (lf 3162371)) (node (lf 981886983751221386) (lf 16979959965) (lf 12987084341976047943712) (lf 3408193)) (node (lf 3288670247) (lf 58829979607051) (lf 129207784521898) (lf 3391851))) (node (node (node (lf 92919001325703) (lf 133051376877596) (lf 92919001325703) (lf 92919001325703)) (lf 132503030849709) (lf 133604958691475) (lf 2040039)) (node (node (lf 188435) (lf 136354877866086) (lf 188435) (lf 188435)) (lf 35737953542169) (lf 121510733373595) (lf 3490077)) (node (lf 1288047087359016974) (lf 696393) (lf 16242229475) (lf 3359055)) (node (lf 1400875) (lf 6241755211) (lf 139104127639757) (lf 3473779))) (node (node (node (lf 13624270987) (lf 126456051843126) (lf 13624270987) (lf 13624270987)) (lf 63225475784723) (lf 16443416787) (lf 13872528070710125199416)) (node (lf 7969714099905612644488) (lf 106115288604825) (lf 68725987057749) (lf 3162411)) (node (lf 123705863938201) (lf 127007486189767) (lf 1908841) (lf 3490135)) (node (lf 129204361715851) (lf 44535523106831) (lf 13577380161132188794928) (lf 3416479))) (node (node (node (lf 113811198697607) (lf 119859653066816) (lf 113811198697607) (lf 113811198697607)) (lf 1089973376486105234) (lf 1777753) (lf 139104664527069)) (node (lf 6107127819) (lf 102816283967642) (lf 139103053766813) (lf 3408183)) (node (lf 56628540203047) (lf 15638012103) (lf 1117024664621465800) (lf 3514795)) (node (lf 11879686285) (lf 1712209) (lf 1666395641519816786) (lf 1687630)))) (node (node (node (node (lf 9597689991) (lf 133051108442136) (lf 9597689991) (lf 9597689991)) (lf 96218677297294) (lf 1728595) (lf 13724918087124272185396)) (node (node (lf 7748434236364146507923) (lf 133055537627226) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416639143) (lf 1117015867454554312) (lf 3260675)) (node (lf 10478164982626875817996) (lf 1581121) (lf 123709622460577) (lf 3547567)) (node (lf 7046832169) (lf 120410416455883) (lf 62129722712109) (lf 3539307))) (node (node (node (lf 109961364447366) (lf 119858445107246) (lf 109961364447366) (lf 109961364447366)) (lf 132504104607917) (lf 133055135768722) (lf 1892535)) (node (node (lf 450583) (lf 136355146301546) (lf 450583) (lf 450583)) (lf 66524816023577) (lf 120960977617050) (lf 3473695)) (node (lf 157231907782670) (lf 1745101) (lf 57731273482279) (lf 3490127)) (node (lf 32438747488267) (lf 5436448781) (lf 1080994218401956012) (lf 3309941))) (node (node (node (lf 94568470126730) (lf 138550679928886) (lf 94568470126730) (lf 94568470126730)) (lf 63225878437907) (lf 14564368533) (lf 16712114393)) (node (lf 7969822190145161560200) (lf 9150449853405433594024) (lf 68725987057693) (lf 3408175)) (node (lf 123156108116120) (lf 113263121064070) (lf 66527500755017) (lf 3440987)) (node (lf 1053937981860438154) (lf 1504246261309063182) (lf 132507057660081) (lf 3383707))) (node (node (node (lf 1812127763) (lf 131954281152576) (lf 1812127763) (lf 1812127763)) (lf 3825639445) (lf 8120967257) (lf 139104597410012)) (node (lf 85232590957988797898440714) (lf 16980123835) (lf 123709890863261) (lf 3522871)) (node (lf 10847144907794660253702) (lf 14027399305) (lf 1117024664621220008) (lf 3309923)) (node (lf 1433647) (lf 62127843434569) (lf 16443662563) (lf 1917034))))) (node (node (node (node (node (lf 1138823) (lf 85772107743256) (lf 1138823) (lf 1138823)) (lf 1360113478899417126) (lf 12396716465226540220488) (lf 133605898215603)) (node (node (lf 5570453523) (lf 123159127523406) (lf 5570453523) (lf 5570453523)) (lf 1515701) (lf 53332287332377) (lf 8658067521)) (node (lf 120409073885339) (lf 16980074653) (lf 1843297) (lf 3391803)) (node (lf 100616656707719) (lf 1663051) (lf 1630362445917470762) (lf 3506535))) (node (node (node (lf 11208351879) (lf 105563585773596) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 7718264915) (lf 139104933028053)) (node (node (lf 954862087519273109) (lf 131956428636256) (lf 954862087519273109) (lf 954862087519273109)) (lf 35737953558581) (lf 51133398212635) (lf 3482023)) (node (lf 14832345237) (lf 11806492703664302850080) (lf 1013430876934635680) (lf 3342661)) (node (lf 15637749927) (lf 129206509461643) (lf 62129722466349) (lf 3285391))) (node (node (node (lf 2885804043) (lf 136351119769646) (lf 2885804043) (lf 2885804043)) (lf 1080969475564880040) (lf 7852433491) (lf 66528306077785)) (node (node (lf 100065759912082) (lf 136355683172466) (lf 100065759912082) (lf 100065759912082)) (lf 106115288719529) (lf 53332555817045) (lf 3227941)) (node (lf 4362346521) (lf 43435608825863) (lf 15638257891) (lf 3342673)) (node (lf 10994736874783114616842) (lf 14832771277) (lf 62129722695729) (lf 3424633))) (node (node (node (lf 43433863536651) (lf 126456320278586) (lf 43433863536651) (lf 43433863536651)) (lf 133603213615283) (lf 5973368855) (lf 1121530463204868280)) (node (lf 6107144219) (lf 172627285393434) (lf 123709890977997) (lf 3178801)) (node (lf 1482925) (lf 5973286983) (lf 13282196226605859799080) (lf 3244381)) (node (lf 7315234859) (lf 114912858267791) (lf 132506990543024) (lf 3539327)))) (node (node (node (node (lf 1105927) (lf 105563317338136) (lf 1105927) (lf 1105927)) (lf 97318524510375) (lf 132505178595529) (lf 66528306159701)) (node (node (lf 14161191059) (lf 133054732320846) (lf 14161191059) (lf 14161191059)) (lf 1499191) (lf 136904298930389) (lf 8657969249)) (node (lf 981870491076804746) (lf 16980123821) (lf 12986944727638820388896) (lf 3522875)) (node (lf 1035923583082487942) (lf 58829979639883) (lf 129758144512202) (lf 3309929))) (node (node (node (lf 13356032135) (lf 126454307012636) (lf 13356032135) (lf 13356032135)) (lf 11216124826914795126824) (lf 12470512453668838203410) (lf 1135041812513849524)) (node (node (lf 204823) (lf 128658296356966) (lf 204823) (lf 204823)) (lf 66524816023607) (lf 1558296054712582170) (lf 3244303)) (node (lf 2214780943) (lf 106115288670369) (lf 194621209362531) (lf 3162443)) (node (lf 15637881001) (lf 1053962173263995018) (lf 139104396091627) (lf 3359091))) (node (node (node (lf 9597722763) (lf 113261912113206) (lf 9597722763) (lf 9597722763)) (lf 63225610018867) (lf 7852499029) (lf 70926620893241)) (node (lf 84628054252200188107210760) (lf 106115288703129) (lf 68725718605909) (lf 3162407)) (node (lf 53330676293661) (lf 56630151012359) (lf 15504007335) (lf 3408215)) (node (lf 129205167038635) (lf 8707854109071898132620) (lf 13577380161132188991568) (lf 3219847))) (node (node (node (lf 5301985295) (lf 136351925076026) (lf 5301985295) (lf 5301985295)) (lf 837769598330101906) (lf 188022394601494) (lf 1711438235534524524)) (node (lf 3959644179) (lf 12550824091) (lf 121510733455517) (lf 3309875)) (node (lf 56628003282983) (lf 7047159881) (lf 136905372803273) (lf 3408225)) (node (lf 1417387) (lf 114363102478478) (lf 64329148555315) (lf 1490998)))) (node (node (node (node (lf 2617434119) (lf 126454038577176) (lf 2617434119) (lf 2617434119)) (lf 96768768688294) (lf 1008921229322191048) (lf 68727597867093)) (node (node (lf 12013756563) (lf 126458467762266) (lf 12013756563) (lf 12013756563)) (lf 1396146674501828630) (lf 123709622395033) (lf 3187075)) (node (lf 1286173) (lf 864793395117523100) (lf 123709890961617) (lf 3440961)) (node (lf 3825541159) (lf 12175256455500821782538) (lf 1941613) (lf 3441003))) (node (node (node (lf 110511187370119) (lf 136349911810076) (lf 110511187370119) (lf 110511187370119)) (lf 106114751783081) (lf 133605361344659) (lf 2039991)) (node (node (lf 3691175955) (lf 138553901154406) (lf 3691175955) (lf 3691175955)) (lf 66524816023605) (lf 120410684874907) (lf 3359007)) (node (lf 157232310468630) (lf 178126521466952) (lf 16242262243) (lf 3408207)) (node (lf 32438747504683) (lf 7315497035) (lf 139104127639725) (lf 3506547))) (node (node (node (lf 11476885643) (lf 128655075131446) (lf 11476885643) (lf 11476885643)) (lf 32439284424723) (lf 14295916693) (lf 13872528070710125068344)) (node (lf 7969822190145161576596) (lf 136902151184553) (lf 53332555767837) (lf 3244331)) (node (lf 123708011454621) (lf 113812943986823) (lf 66528037642343) (lf 3539287)) (node (lf 129205167022219) (lf 43435743043599) (lf 13577380161131920359472) (lf 3441021))) (node (node (node (lf 95667109314694) (lf 123158187999296) (lf 95667109314694) (lf 95667109314694)) (lf 1482805) (lf 6510288981) (lf 16980549869)) (node (lf 6107389979) (lf 12953542837) (lf 139103322218709) (lf 3424567)) (node (lf 56628003266567) (lf 13490512009) (lf 1117024664621465768) (lf 3539297)) (node (lf 15906250925) (lf 53331750412365) (lf 1666395641519816754) (lf 1785946)))) (node (node (node (node (lf 10134560903) (lf 136349643374616) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 6107603027) (lf 13724936101522781667380)) (node (node (lf 46732801122323) (lf 136354072559706) (lf 46732801122323) (lf 46732801122323)) (lf 12282388647) (lf 1117012018828214424) (lf 3293443)) (node (lf 10805813403) (lf 35737953509409) (lf 123709823844560) (lf 3178821)) (node (lf 7046897705) (lf 129206509478091) (lf 68726792478797) (lf 3178861))) (node (node (node (lf 109962438189190) (lf 126455514972206) (lf 109962438189190) (lf 109962438189190)) (lf 132504104607913) (lf 133055538421906) (lf 136355684073654)) (node (node (lf 3691175943) (lf 138554169589866) (lf 3691175943) (lf 3691175943)) (lf 94300641405253634983526424) (lf 120960977551514) (lf 3490079)) (node (lf 1318945) (lf 14228750536) (lf 1612345848116297798) (lf 3539279)) (node (lf 58827831894059) (lf 7315628109) (lf 1135037413930401964) (lf 3342709))) (node (node (node (lf 112161729912970) (lf 105565599039546) (lf 112161729912970) (lf 112161729912970)) (lf 11289668611578937106450) (lf 16443482325) (lf 16712016089)) (node (lf 1269787) (lf 9150418326558640242840) (lf 68725718556701) (lf 3440943)) (node (lf 123158188531868) (lf 1035941177416278150) (lf 66527500754985) (lf 3473755)) (node (lf 1053944578930204810) (lf 1504246261309030414) (lf 132506789224625) (lf 3408255))) (node (node (node (lf 3422740499) (lf 133053792796736) (lf 3422740499) (lf 3422740499)) (lf 7852204085) (lf 6510288921) (lf 3129472)) (node (lf 102814874558611) (lf 12550840477) (lf 139103322218653) (lf 3178809)) (node (lf 10847144912192706764806) (lf 15638143177) (lf 1925227) (lf 3342691)) (node (lf 26941189349415) (lf 62128917192783) (lf 16443662547) (lf 1966192))))) (node (node (node (node (node (lf 1204359) (lf 95667712540696) (lf 1204359) (lf 1204359)) (lf 1360113478899417102) (lf 123709085573325) (lf 1099011914909499570)) (node (node (lf 10134659219) (lf 126457662455886) (lf 10134659219) (lf 10134659219)) (lf 12416622741) (lf 66526963769417) (lf 8658034801)) (node (lf 120409073868947) (lf 12953493661) (lf 53332555800657) (lf 3440955)) (node (lf 100617059360903) (lf 50033081294923) (lf 1630362445917274154) (lf 3539303))) (node (node (node (lf 13355835527) (lf 113260167282716) (lf 13355835527) (lf 13355835527)) (lf 62126769446959) (lf 6107586579) (lf 139104933028021)) (node (node (lf 1237015) (lf 133055940280416) (lf 1237015) (lf 1237015)) (lf 66524279136309) (lf 50033349713947) (lf 3514795)) (node (lf 8117288054694580748428) (lf 12953526449) (lf 1859683) (lf 3162439)) (node (lf 12416589993) (lf 129207314768011) (lf 13429734148749316948012) (lf 3375473))) (node (node (node (lf 5033287691) (lf 138550143057966) (lf 5033287691) (lf 5033287691)) (lf 1080969475564863656) (lf 6241853525) (lf 66528306077753)) (node (node (lf 100065759912070) (lf 138554706460786) (lf 100065759912070) (lf 100065759912070)) (lf 106115288719513) (lf 53332555817037) (lf 3260709)) (node (lf 6509830169) (lf 6912811079) (lf 15638257863) (lf 3293523)) (node (lf 10994736881380184383498) (lf 15906513101) (lf 62129722499121) (lf 3449251))) (node (node (node (lf 3154239495) (lf 128655343566906) (lf 3154239495) (lf 3154239495)) (lf 102816619585683) (lf 5973270551) (lf 2072701)) (node (lf 50029725442067) (lf 172627285327898) (lf 139103322218715) (lf 3211569)) (node (lf 12081004712) (lf 7047028807) (lf 136905372803303) (lf 3342685)) (node (lf 3288702989) (lf 113813078204559) (lf 132506722107568) (lf 1245208)))) (node (node (node (node (lf 1543626759) (lf 113259898847256) (lf 1543626759) (lf 1543626759)) (lf 97318524510351) (lf 132506252353743) (lf 66528306159669)) (node (node (lf 10403111059) (lf 136353267253326) (lf 10403111059) (lf 10403111059)) (lf 31339772796967) (lf 123709622493337) (lf 8657969217)) (node (lf 981886983818403986) (lf 16980123805) (lf 12987084341976316444704) (lf 3350935)) (node (lf 1035927981128999046) (lf 50033081278475) (lf 129758144512170) (lf 3342697))) (node (node (node (lf 7305658333200028598407) (lf 128653330300956) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11216124835161333661736) (lf 133605361361107) (lf 1135043461982617780)) (node (node (lf 3691192343) (lf 131956831289446) (lf 3691192343) (lf 3691192343)) (lf 66524279136297) (lf 1558295504352788506) (lf 3424537)) (node (lf 1812127759) (lf 106115221553312) (lf 194621209395299) (lf 3244363)) (node (lf 15637749897) (lf 1053962173398212746) (lf 132507057873101) (lf 3391859))) (node (node (node (lf 10403045515) (lf 119858981978166) (lf 10403045515) (lf 10403045515)) (lf 32439150206995) (lf 14564368595) (lf 66527500640313)) (node (lf 101715631349911) (lf 136902151184565) (lf 68725718605901) (lf 3211559)) (node (lf 53330676293657) (lf 6912794631) (lf 15503777959) (lf 3424599)) (node (lf 102816082649227) (lf 1695823) (lf 13577380161132188991536) (lf 3375485))) (node (node (node (lf 9961593105863866925062) (lf 138550948364346) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 1089973376620331187) (lf 188022394503190) (lf 1711438235534524508)) (node (lf 6107127827) (lf 12550758555) (lf 139103053766861) (lf 3326259)) (node (lf 56628540153895) (lf 14027399367) (lf 136905372803241) (lf 3440993)) (node (lf 15906218155) (lf 114363102445710) (lf 64329148424243) (lf 1523770)))) (node (node (node (node (lf 4764917767) (lf 128653061865496) (lf 4764917767) (lf 4764917767)) (lf 96768768688270) (lf 1080978823360118984) (lf 68727597867061)) (node (node (lf 14161240211) (lf 128657491050586) (lf 14161240211) (lf 14161240211)) (lf 1396146674501730326) (lf 136904298930329) (lf 3195139)) (node (lf 51129505521691) (lf 1135009372759752860) (lf 123709890961569) (lf 3506497)) (node (lf 7046766631) (lf 12175328513094859710474) (lf 68727060930667) (lf 3457387))) (node (node (node (lf 110512261243017) (lf 138548935098396) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849705) (lf 133055538430163) (lf 1990887)) (node (node (lf 3691175943) (lf 131957099724906) (lf 3691175943) (lf 3691175943)) (lf 66524279119897) (lf 120960977617098) (lf 3408159)) (node (lf 157232310468622) (lf 1679561) (lf 1892455) (lf 3440975)) (node (lf 58827026571307) (lf 6241787981) (lf 139104396091597) (lf 3178869))) (node (node (node (lf 13624369291) (lf 131953610063926) (lf 13624369291) (lf 13624369291)) (lf 63225878470707) (lf 14832836821) (lf 13872528070709319761976)) (node (lf 7969822186296669536392) (lf 136902151184537) (lf 68725987057741) (lf 3309867)) (node (lf 123708011454617) (lf 127007486173319) (lf 62129454243913) (lf 3359067)) (node (lf 837765199746654346) (lf 1504246261309063238) (lf 132507057856721) (lf 3473789))) (node (node (node (lf 113259295359110) (lf 126456722931776) (lf 113259295359110) (lf 113259295359110)) (lf 3825639475) (lf 8120901717) (lf 16980549853)) (node (lf 50031738707987) (lf 12953542829) (lf 123709890928797) (lf 3473719)) (node (lf 56628540137479) (lf 14564335817) (lf 1080992019110232232) (lf 3162467)) (node (lf 1417357) (lf 62127843434573) (lf 1666395641519685682) (lf 1835104)))) (node (node (node (node (lf 11208302727) (lf 138548666662936) (lf 11208302727) (lf 11208302727)) (lf 35737416622125) (lf 7718215763) (lf 13724936103172250435636)) (node (node (lf 99516071190675) (lf 138553095848026) (lf 99516071190675) (lf 99516071190675)) (lf 12282290327) (lf 1794139) (lf 3326211)) (node (lf 121506840682651) (lf 1441222253865271344) (lf 123709823844512) (lf 3195205)) (node (lf 11879653543) (lf 129207314784459) (lf 68726792478765) (lf 3244397))) (node (node (node (lf 109962438312073) (lf 128654538260526) (lf 109962438312073) (lf 109962438312073)) (lf 864788446912544936) (lf 1744981) (lf 2039929)) (node (node (lf 100615582834835) (lf 133057014022256) (lf 100615582834835) (lf 100615582834835)) (lf 94300641436780481642561560) (lf 990912328639266970) (lf 3522847)) (node (lf 2214830105) (lf 1630279) (lf 1612345848116297766) (lf 3178833)) (node (lf 58827026554891) (lf 14027432139) (lf 1135039063399170220) (lf 3252619))) (node (node (node (lf 1171471) (lf 113262180548666) (lf 1171471) (lf 1171471)) (lf 11289920813158069854226) (lf 14832803989) (lf 16712016057)) (node (lf 1946378259) (lf 1531963) (lf 105180088500219139439820828) (lf 3457327)) (node (lf 160532187676712) (lf 126457260597382) (lf 66528037642313) (lf 3490139)) (node (lf 1053944579064422538) (lf 1504245711217672206) (lf 132506990739664) (lf 3441023))) (node (node (node (lf 5570224147) (lf 136352327729216) (lf 5570224147) (lf 5570224147)) (lf 11363716797751741530132) (lf 8120901705) (lf 8658067577)) (node (lf 120407060603027) (lf 16980074677) (lf 139103053717661) (lf 3211577)) (node (lf 100617059377319) (lf 14564270217) (lf 59930564976683) (lf 3408231)) (node (lf 26941189349391) (lf 62128917192781) (lf 16309313747) (lf 1982578))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x232e3f582270fe1 0xcf2466c3fd07ad 0xdbc1f648cf86ee 0x1f6c35a48d187e2) (w 0x1b7246ac71111a7 0x23663c088d78f8e 0x236e45085551151 0x4d246ec7db0e21)) (q (w 0x21b40a488df81ea 0x14403a48e1913a 0x1c66354871891c7 0x1f12245c48b0fcd) (w 0x122c40048e58f8e 0x239e07a88628917 0x1dbe3e287c70edd 0x19423e2c1490a25))) (q (q (w 0x3d443248e98aaa 0x234c3b548eb912a 0x1aac3ec867c91db 0x1daa478c7c111df) (w 0x1f6c3ec48f38fb6 0x144c47ac67d0ed6 0x1c0e3ed870291ef 0x150c3c1c6a50f05)) (q (w 0x23ee47888e891f3 0x12da36cc8dd0db1 0xde42bd48fd8742 0x24061df88ce91ff) (w 0x1f6c3d3490387de 0x1aa435f49058fb2 0x1c843df879e8d7f 0x86a2d4c3350b52)))) (q (q (q (w 0x5cc102490783a2 0x226426588309213 0x23c647886549217 0x1a9c486c7e30cf9) (w 0x1eac35d490f8d7a 0xcfc1f749118dbe 0x86c0cf818e9227 0x3d409b4915842e)) (q (w 0x240e48183f0922f 0x1fda48cc1bd040d 0x9ac005491b8292 0x1ba63e586e8923b) (w 0x97e0af825f0d82 0x15e248fc2ad0525 0xcf2490c3730a96 0xd761b7835d0812))) (q (q (w 0x248e10b80530b21 0x21d2492c7030e21 0x2202493c15102a6 0x24a6439887509ce) (w 0x2402495c5ad0bbd 0x12ec28f8521089e 0x1efc390492d897a 0x137c19a8765125f)) (q (w 0x24c62d6858c89bf 0x24ce44082f910dd 0x217249ac2cd02cd 0x24ce499830f060a) (w 0x1db63e887d30ed9 0x1f3a49bc40f0a45 0xb2c06849398d56 0x24f63b987709277))))) (q (q (q (q (w 0x1eac39c493f8e2e 0x250611e832e8e73 0x1cea4a1c4130a45 0xc240b3473b8ee6) (w 0x1a8e35186f4928b 0x144235ac9390d69 0x2a49cc13311da 0x1d5a4a3c0fd0202)) (q (w 0x252e3b589498fb6 0x1c2a4a6c6b50265 0x1f4c382494f8d4e 0x1d7a4a9c6b712a3) (w 0x1a44431494f929e 0x1a14455495590ba 0x224c348887292af 0x256e4a487ce92b3))) (q (q (w 0x1b2c19a86a10e49 0x257e205833c92bb 0x147c29184f909ea 0x258e272895e92c3) (w 0x14823efc7df0cf9 0x123c19e84f9080e 0xcf24b2c961092a 0x24d24b3c4f909ea)) (q (w 0xe6c25e493585a6 0x62410a496989de 0x25b635286de92d7 0x43e0888009021d) (w 0x1be2088c4070679 0x1be635e82970d4e 0x1ae43a7c7c70e9d 0x1d2a4b8c46f12df)))) (q (q (q (w 0x1a8c35c474b8fb6 0x18ac1e3867a92e7 0x1eac3f04975867a 0x82436fc67d0dbe) (w 0x1b8e35486e292ef 0xcf24bcc74f0e6d 0x11ec42c497b89de 0x1d2c3b5497d90a2)) (q (w 0x26063e987d092ff 0x22a235ec6a70d79 0x260e4288875055a 0x57c37f87cd0d85) (w 0x1a9c3b885108dff 0x1dc611a81668d4f 0x59a4c2c2f71269 0x1c7419a49878462))) (q (q (w 0x262e16981669313 0x1a860af86a10d95 0x9ee19a827b0e4a 0xc8a365c235130d) (w 0x73c0054987927e 0x263e0e88214931b 0x1bca4c8c1d10b21 0xa64172899392a2)) (q (w 0x1cce3ed8732932b 0x1d624cbc41312cd 0x266e3a689998fa6 0x2676343868f10fd) (w 0x22a24cfc7390d75 0x22a24d0c6830cfe 0x21fa4d1c6870d1a 0x22a24d2c8750d12)))))) (q (q (q (q (q (w 0x26964d286910d16 0x28a37ac8d70de9 0x496144845f024a 0xfbc1f4805300e9) (w 0xfa41e0833c91af 0x25c409c49a78a42 0x269e20389a69353 0x86a4d5c0870249)) (q (w 0x109444a49ad8312 0x23743ec49af9162 0x21f246ec67d0646 0x8524d8c873084a) (w 0x103c11985e503de 0x26d62aa85409367 0x228a15ec6ff0579 0x39444946ff8a52))) (q (q (w 0x73c10b49b79056 0xd742f349b980e2 0x17841bc857886bb 0x8d410c49bb8bca) (w 0x38c41649bd82fe 0x1dcc3f149bf90ca 0x270648781388fc7 0x268c45286891181)) (q (w 0xddc1be85e69347 0x1a9635287a89387 0x20ac45584d11125 0x1e463ed87908f53) (w 0xd5c1f749c58f82 0x27260de82e6938f 0x272e0b0816505b9 0x1ec21f0c3e10bbd)))) (q (q (q (w 0x273e38389cd8f8e 0xfbc1f883bf0759 0x1eb63ed87ac93a3 0x179c2f083c70b79) (w 0x179a4e9c1ad0fb7 0xcdc1e389d58af2 0x274c4ebc9bb0b7a 0x13041e083aa93b3)) (q (w 0x69c11f49db8976 0x213c0b9889493bb 0x27863c887ce93bf 0x195a4f1c285062d) (w 0xfcc1f749e58f82 0x27a64c087c293cf 0xc824f5c1eb02cd 0x69c0b349ed8e22))) (q (q (w 0x86410d81c913df 0x1bd637a820a93e3 0x27ce17981ed03b5 0x1b044fac7cb0d25) (w 0x6fc4fbc15f0006 0x1f4c3d749f9836e 0x27f60de820a93f7 0x1dfe3d787d30efd)) (q (w 0x1ebe03980710015 0x21e24ffc37f0079 0xc8a500c8bb055a 0xa8236cc2070db2) (w 0x1a4c0014a038492 0xdbc1af46938d2a 0x77c17b81da8d2b 0x281601583ee83bf))))) (q (q (q (q (w 0xa62503c60b0bed 0x264e12b82e31326 0x1a561f8869507d9 0x1b6a504c1eb03b9) (w 0x282410c4a0b8fa6 0xbf40b34a098436 0xaac156881c941b 0x5840b18316941f)) (q (w 0x21b40de88449423 0x285614082709427 0xcf24f0c9e10b11 0x1aa43864a17881a) (w 0x1c36305866e8d53 0x1f3a50cc1730a85 0x15c2c94a1b8e06 0xe841f84a1d80aa))) (q (q (w 0x17941bc8414943f 0x14c2c94a218bc2 0xab41924a2380a2 0x289e2d6858e944b) (w 0x862514c6090cf5 0x74410b4a2b805a 0x28be2d6867a945b 0x14ca518c19f0319)) (q (w 0x14ca519c6330c62 0x28de31c8a358c76 0x25ea322c6450be5 0x28e625b897b89d6) (w 0x28a251dc4590c55 0x12ea51ec5f30b2a 0x1eac3cb4a3f820e 0x290e145867a9483)))) (q (q (q (w 0x29160f681f1042d 0x63a523c19f042d 0x85c10d819f0052 0x292e02a821a9493) (w 0x293633d828b0c55 0x161a527c25705c9 0x1f4c3c94a51837a 0x9b252ac6f314a7)) (q (w 0x114c21d426d8502 0x296620683ee94af 0x162252dc5db0b75 0x1f1c3ca4a5d8a52) (w 0x1ec62f985830f62 0x1e4a52fc6a905c5 0x1f2c39647939416 0x282e30588908e5b))) (q (q (w 0x258a530c30d02cd 0x147c291896389c6 0x2996207851c94c7 0x299e1ba83730361) (w 0x1ff2534c2270ff9 0x165c3384a6b9196 0x29be0d982f294db 0x29c633d828b02cd)) (q (w 0x1e02539c2b110fd 0x139419e47818f8e 0x29de22b833c94eb 0x15e253cc165048d) (w 0x29ee2ef85e50356 0xcf253ec40f0bc9 0xdc419e4a7f8926 0x2a0e1a789f89503))))))) (q (q (q (q (q (q (w 0x1952542c4e314e9 0x5841214a878902 0x14a443c4243848a 0x1f4c39a424590ee) (w 0x28f42c147058e0a 0x2a2e52085869513 0x7e42dd47d78fae 0x442547c67b151b)) (q (w 0x103c1f44a918816 0x2a56142832e9527 0x1aae35587cf0ce1 0xcd400189f50e39) (w 0x92c12a89f68e3b 0x19dc145862e93eb 0x2a5e209833c8c5f 0x2a6629183c50a3d))) (q (q (w 0x2a6e19b833b093a 0x57a134c26905e5 0xddc28f495d92ba 0x116433d4a9d8a42) (w 0x299e533835e953f 0x2a8634186911101 0x59a4c3c9870a1d 0x940054aa38342)) (q (w 0xe841f44aa5809e 0x13041e084ba954f 0x2aae05681349553 0x23c2556c7d30d6d) (w 0x23d42874aaf8c16 0x2ace4cc87dc9563 0x1c7255ac67d0952 0xb9a55bc387071e)))) (q (q (q (w 0x38c5558ab992a6 0x2af60fc867a9577 0x12ec25b80570755 0xa544b98138957f) (w 0x2b0e34283209583 0x16f2562c4170a39 0xb842fc4ac78796 0x1aac3ab4ac98b12)) (q (w 0x182432846ab8952 0x8f42f047578aa6 0x2b362cb85829597 0x144a567c5670bcd) (w 0x1d62568c46f12fe 0x24bc3a04759955a 0x1c72201c403066a 0xcf2497c427083a))) (q (q (w 0x29fa556c495091e 0x104454b4a7f891a 0xe3407284ac952f 0x177c0fa8ac695a7) (w 0x1eac3ae4ad58bce 0x1e5e2c484a90f2e 0x4d23d5c8ed0a25 0x132425648ed81c6)) (q (w 0x291e523821a95af 0x2b661f7802511ad 0x2b6e02b804f07d9 0xe5c34f870f0e61) (w 0x16cc2c643978006 0x173256fc39d15bb 0xa522abc5570802 0x16c40b3497392e6))))) (q (q (q (q (w 0x2b8e16a816695c3 0x2b96236896f0271 0x17323d5c7ab0269 0x132c5584ae787fa) (w 0x25c64b8813495d3 0xfe42894aeb8176 0x19f43f1875295db 0x19f2577c46f0fc7)) (q (w 0x7bc0eb4af18fba 0x2bd626d8ab095e7 0x1f7257bc4c91561 0x19f43e8c7d10fa6) (w 0xcd257cc66b0fbb 0xb140b347258e4a 0x2bf60ab896495f7 0x2bfe2df81ef0b25))) (q (q (w 0x1f663ec88f30a15 0x2bba3a9c7730ea5 0xec0d848f38176 0x2c0635487e48077) (w 0x1bea581c67d05d2 0xa543f286fb8e36 0x9c1f4471b8cfa 0x1f443364b0587da)) (q (w 0xa8c19747d18cfa 0x179c0d6832e960f 0x103c5824b09847a 0x2c3637d82989617) (w 0x2c3e1f48b0506bd 0x1472588c0bb0269 0x19f2589c3cb078e 0x1da43dd4905920a)))) (q (q (q (w 0x2c5619a861d0e46 0xcd258bc5550a79 0x941f747218e42 0x1886310867a9633) (w 0x2a4458dc39d161d 0x139425b4b1d867a 0x3d42564b1f873e 0x2c8e02383989643)) (q (w 0x16a2391c7230669 0x1dbc32845a983d2 0x186e3dd861a8edf 0x14f42a181970ac9) (w 0x1f663ec867c832f 0x109c592c41d156d 0x1d7e3b9875e964f 0x19f2594c1090981))) (q (q (w 0x2ec14a4b019602 0x2cb619d84169657 0x163c2c680590751 0x2c0658082e4965f) (w 0x188c598c4f50cf5 0x19f455984aa9667 0x148422b85229567 0x2cde2a985e0966b)) (q (w 0x233259cc34907ad 0x7b40eb4b3b8692 0x159c2ef4b3d85d6 0x2b162288ac4967f) (w 0x18ba535c31b14d5 0x1a1c474462f88ba 0x1f1634887c491d3 0x269a4c3c691130d)))))) (q (q (q (q (q (w 0x1a1446e49a7866e 0x1a7634e80029683 0xa34fc69f0005 0x1a6400146978d2e) (w 0xe34d80028d33 0x57a34dc6c102bd 0x1b140af46c18d86 0x1b16363815e8d87)) (q (w 0x9fa0afc6c902bd 0x1c7c19a427f8de2 0x1b1e3f2867c866b 0x9fa33ec7e10cf9) (w 0x1f1c357427f8fa6 0x1ace3b986b28d5f 0x1c9a364c7cb0eed 0x1f2c36646f18f96))) (q (q (w 0x1b4e3e586d28d9b 0x1b0234bc7cd0d2d 0x1f3419a46c18f9a 0x1a663df8698866b) (w 0x1c82361c7bf0d85 0x1e943bc471f8f7e 0x1c9e3d287428e43 0x1b12001c7a50005)) (q (w 0x1da43a346c58f4a 0x1a763b4869c8e87 0x1bba391c7690e45 0x1c3c34f46ef8e1e) (w 0x1c3e0d289208d3f 0xc7a3a3c3c714b5 0x4fc55d47698d0a 0x1dde3418af68ee7)))) (q (q (q (w 0x1de623f84770e45 0x12bc238812f07bd 0x19f44cc874f0e72 0x59a3d2caf10fbe) (w 0xe3459c47bf83da 0x7d40b089d48f8f 0x1f3653d87cb8b7a 0x25723e9c3cb0bc9)) (q (w 0x27ca3f0c55b0aba 0x1c423f2c009012e 0x24142e9492191de 0x296e11e816693ab) (w 0x296a55dc69d0dd9 0xe6c5874af78476 0x25e64bc83de9673 0x29ea5a1c0e51621))) (q (q (w 0x16e40b34b458b6e 0xfa402983ac968f 0x7d42de4b4987de 0x2cc25a5c5df0bce) (w 0x2cc34f4b4d951a 0x2d4609c80b9169f 0x3ac338895b0959 0xd0438e4b5389a2)) (q (w 0x26645784b558696 0x2d662688ad296af 0x14b45adc69f0ef9 0x2d7e02881da96bb) (w 0x1d225b0c9210649 0x3945554b638d3e 0x27562cb89d496cb 0x17942b581f1047d))))) (q (q (q (q (w 0x12ea5b3c5b70bbe 0x2da623680dd0836 0x2aaa5b5c3bf096d 0x15ac0b34b6d921e) (w 0x243435e813496df 0x17cc4e6873696e3 0x2dd62158ab696e7 0x19ba5bbc95b0955)) (q (w 0xb3c5714b798f9e 0x2486490832095c7 0x19ba583c21d160d 0xfba5bdc0eb16ee) (w 0x2df6029800506be 0x2e065878b7f875a 0x4ca5c1c5ef0cdd 0x7bc2df4b8592de))) (q (q (w 0x2bfe57f858c970f 0x2ada5c4c0af08d9 0x1e325c5c34b0682 0x1a7c3c74b8d8e46) (w 0x2e464fd85f2971f 0x1e825c9c5ad165d 0x1d423d0c5a70e46 0x14a423585831482)) (q (w 0x2e56212838d0692 0x14a447489c51599 0x17c48949c58c16 0x2c14005491388de) (w 0x2e6625a8adb172f 0x14825cdc03d01ad 0xed41cb4b9d87e6 0x1b04373822c973f)))) (q (q (q (w 0x1b9e2688b7a845b 0x25725bdc30702cd 0x9022d1c5a30b42 0x17325d0c32f03e2) (w 0xa140b34ba3920a 0x1a7c3958350974b 0x2ea63128a8e974f 0x12f25d5c0dd0975)) (q (w 0x189433d4bad81ba 0x2ec61d08afe975f 0x2ece07284d10955 0x16aa5dac3c10b19) (w 0x2ad25dbc58303ca 0x1a438e4ab5871a 0x2eee1fe87d89773 0x13fe27f85010679))) (q (q (w 0x1e8a280c98b065d 0x115c54f47a38d42 0x19aa54fca4d1317 0x1e7c2d34bbd8b2e) (w 0x2efe29585f48b4f 0x2f061b9836f0bbd 0x2f0e2f283790bc1 0xd2c237800f07bd)) (q (w 0x195c13e861c978b 0xecc1eb461d8ca2 0x3c34f4bc7876e 0x2f261ee83d7008e) (w 0x11ac237807f0859 0x2f361e183aa9797 0x13825e7c29104b9 0x14aa3b2c71f0eca)))))))) (q (q (q (q (q (q (q (w 0xe7c2c64bd18ef6 0x2c8c1eb4bd38b5e 0x8ec5bd4b2387ba 0x2f560a8832f047a) (w 0x17342ea83bd0b51 0xecc2c145a98aaa 0x1db42874bd7877a 0x2ef63058bbc97b3)) (q (w 0x2f6e08483a70979 0x76a5eec6d102f5 0x2f725efc2f30606 0x17ec2c74bdd8d3a) (w 0x2f8650a82f28bf7 0x2f8e1bb837d1255 0x2f9625e80970875 0xcec272839f163e))) (q (q (w 0x2fa654b852097cf 0x2fae11582b90ed1 0x19ba5f6c34908d5 0x2643f24bef8c92) (w 0xae4115831e8fcb 0x19bc30b86150b46 0x26ac06d4bf18ce2 0x16842e649ab81b2)) (q (w 0x2d2a5fac3f717e7 0x12f25fbc3370ad2 0x2404b8bf98756 0x14ca5fdcabf0876) (w 0x16b44958b2f0ad2 0x36c04380a297fb 0xc0c0b3408781b2 0x13b419e4bff85fe)))) (q (q (q (w 0xf2c5c344ed89e2 0x7125c3c58d0b26 0x78c36181c58daa 0x2c8c39689888dab) (w 0x1a9e353890c8e5b 0x158a600c2d71355 0x1db43384563971a 0x30162db867a9807)) (q (w 0x12f420d83851511 0x106c25b4a898976 0x10a40598470980f 0x302e2d7858c9813) (w 0x303624c84910679 0x233a607c2d7065d 0x177a467c457078a 0x2f9425b4c118b5e))) (q (q (w 0x304e16c816697cb 0x1b4260ac25b13ed 0x2b7260bc1790d3a 0x41c0054add873e) (w 0x306e34f87309833 0xf74591806300d2 0x70a591c3491812 0x17ca60ec69b0da6)) (q (w 0x150260fc7df139a 0xa2c3164c218aa6 0x308e027800a8c5b 0x2dd2612ca971255) (w 0x99c0054b758842 0x30a61318166984f 0x3042615c42517d9 0x1f8c6154c11952e))))) (q (q (q (q (w 0x30b605581348fc7 0x30be1e583c3096d 0xcf2618c30b16f5 0x306c1cc4c33878a) (w 0xcf42db86209837 0x2f92310c42f12f6 0x30d65d88b870676 0x30de1f48371161d)) (q (w 0x2f9261cc44f11f9 0x9e430f4c3b8736 0xcf261ec5f30bf2 0x114c47e4c3f8c4a) (w 0x11f45c44c4188ba 0x2ea65d4833c9713 0xcf2621c33b1875 0x2d425d7c97b175e))) (q (q (w 0x30d2622c13701c2 0x8406b4c358742 0x12f2010c35f0056 0x5c1a84c4789da) (w 0x2932624c46d08d6 0xfb2625c33d0b66 0xe942c98c4d80a2 0x30e622b8c38989f)) (q (w 0x2e62605c39d1815 0xe8447e84bd012e 0x1ca619a87289733 0x1a82628c30d1289) (w 0x14fa629c2290456 0x19422aec55d02de 0x2ec09c4c5593d2 0x41c084800a98af)))) (q (q (q (w 0x316e1c283ec98b3 0x29da30dc7230c35 0xdcc1f44c5d8782 0x10d408384c098bf) (w 0x318e1e185de98c3 0x2d2a50bc409142d 0x319619e840d0ada 0xcf258dc3371635)) (q (w 0x319e2d68be31316 0x126e19b833b0935 0x178a634c0bb11bd 0xf0c3e545e38b2a) (w 0x31ae6318b4a8f97 0x2b2a3e5c7cb14f5 0x9ac1794c6d8ad6 0x31c617684ba98df))) (q (q (w 0x712639c6eb04b9 0x1ab403741c58d32 0x31de05c8c758d32 0x162263cc7230f75) (w 0x1dbc2894c7b8382 0xcec2db8a4c8edf 0x31fe1e3833c98fb 0x320633d83c71519)) (q (w 0x144c32b85cb0649 0x23bc49e88e50e22 0xfba2e5c90d0fbe 0x7dc02e4c8386aa) (w 0x109423641f7824e 0x321e212846a990b 0x2b96056842515c9 0x3226254899b08e1)))))) (q (q (q (q (q (w 0x2f92645c94f05cd 0x312a646ca7f09ca 0xdc45a44c4b92ce 0xdc45f18b48991f) (w 0x1bbc3924be3866e 0x9e4649c25d1923 0x14842498966992b 0x1cec3cc4c978a46)) (q (w 0x2e465c8874c9933 0x177a64dc6a905cd 0x2b8a64ec33d0796 0x101c53f4c9f8b72) (w 0x328e34e87ba9943 0x177a652c4e714c9 0x329e2db867b0cc6 0x59a601cc030a1d))) (q (q (w 0x5941204ca985ea 0x6ac2bd4cab82c6 0x185c30a85a2995b 0x32be07584aa8c2b) (w 0x2082658c2f715c5 0x1324265885b060a 0xeec225827a9967 0x46c08c819903ce)) (q (w 0x46e15d88588233 0x168a0f3c1d105e5 0x283213dc55f0ac2 0x3c434f43bb8602) (w 0xad4190444b81da 0xc8413e866e8ac3 0x87c111869a941b 0x3bc079869c996b)))) (q (q (q (w 0x13ec27b833c996f 0x87c111815e9973 0x32f614082f29977 0x15e265fc5490429) (w 0x177410c4cc1834a 0x1c41f84cc38a92 0x331e2278438998b 0x86a664c047072d)) (q (w 0x115c53a4ccb805a 0x12f404b84b694eb 0x26a605689a8812f 0x33362468c1114fd) (w 0x333e22b844f0975 0x334629886070c79 0x12a2669ca9d0939 0x132c4a5c50f1296))) (q (q (w 0xd244bc8c2a99ab 0x12bc4cd846a92f3 0x163c1e183a899af 0x31e430e4cd98b26) (w 0xfbc1e08a8098f3 0x1a444864a8187da 0x151c1b98b0e99b7 0x337e0d2818e99bb)) (q (w 0x32a2670c1830429 0x7c42f24ce385ee 0x339e072813699cb 0x18ae2fe84530c55) (w 0x29b2611c08f1845 0x12ea50dc9c91436 0x1e0429f4ce992f6 0x16e0f9805a99d7))))) (q (q (q (q (w 0xfa20f9c0730015 0x1dfc2f94ced881a 0x33be0db86a08eff 0x33c60b082331375) (w 0x7c4679c2810631 0x12f42288c3299eb 0x167c3364c338982 0x33e60e78be099ef)) (q (w 0x14ba67dc1871411 0x2bcc2c64b5b96b6 0x1e4c2c34af38b26 0xfb41b78c3299fb) (w 0x5b44fb4cff87e2 0x95c2fb416d82ea 0x340e369869a9a03 0x812682c9fb0bed))) (q (q (w 0x95c1494d078dc6 0x342e1c285889a13 0x16fa316c6770c59 0x6a406b467783f2) (w 0x10ec22884bc9a1b 0x6ec4fb4d0f9652 0x27a43364d11836a 0x344e228843a93d3)) (q (w 0x296268ac1731141 0x10bc6744a5986aa 0xdcc1f74d17867a 0xb8a68cc40d1696) (w 0x13dc5484d1b8496 0x161268ec51f0a46 0xd4c4b34d1f8a52 0x233c64789669a43)))) (q (q (q (w 0x349665085209a47 0xd7a693c529112d 0x165c3364d2986e6 0x34b614082729a57) (w 0x17d2697c37106bd 0x15b42ef4d318a52 0x163c1e185929a67 0x34de03687f29a6b)) (q (w 0x82a69cc34907b9 0x1b44e046df8dbe 0x34f63bb88729a77 0x11b268acd1510a1) (w 0x38c4134d3f8176 0x38c4184d4190be 0x38c4154d4390d2 0x351e26d850e9a8b))) (q (q (w 0x1fc26a4c5b10b1d 0x2ec5604d4b9236 0x148c08f85029a9b 0xff41ed411f8a3a) (w 0x354611388709a9f 0x163a573c68d15cd 0x1b1a33bcd350cee 0x1b44384a5f94be)) (q (w 0x70c34e86d69aa7 0x85c55282149aab 0x109430586e6954b 0x355e1a488768dcf) (w 0x8526acca3719b1 0x59c6adc1a70342 0x357e22884389abb 0x358610d81cb1411))))))) (q (q (q (q (q (q (w 0x163a6b1c5b919e1 0x59a6b2c1cb0b6a 0x132c41b4d67948a 0x16c44dd4d698992) (w 0x35b60e487ea9ad7 0x179a6b7c2c102cd 0xc2c0b34d71952e 0x218c26588229ae7)) (q (w 0x35de2d685e09aeb 0x35ba6bcc38d07ad 0x136c44f4d6f858a 0x22326b4cd691052) (w 0x182c3ff4d7b9416 0x182c44d4d7d9006 0x360613882f29aff 0x214a6c1c3491099))) (q (q (w 0x8d46544d858a52 0x68410c4d878462 0x362e0e88cd89b13 0x33426c6c1d10b25) (w 0x2a8c1974d8f8c6e 0xce42814aa385ea 0x35a43d44d91866e 0x364e6c88a9c8f53)) (q (w 0x2a8e17b8aa30429 0x1f6a6cac2d5065d 0x8626cbc21503a2 0x59a6ccc0230052) (w 0x367611b8d9b8466 0x19b26cfc1cb1a91 0xff42884da18d02 0x86402881dc9b47)))) (q (q (q (w 0x6840b08d5b1b4b 0x15542e74da7834e 0x9dc03e8bce9b53 0xce454b8bf6979f) (w 0x36ae1458a2e97ef 0x42a6d6c5670bc1 0x2a5c28e4daf80ae 0x36ce2eb867a9b63)) (q (w 0x12b26dac6e30ea9 0x41425d4db7871a 0x1dfe3bf853c9b73 0x2e8e34085971745) (w 0x16126ddc37d0af5 0x15c0894dbd837a 0x37061d083ec9b7f 0x23226e1c0970015))) (q (q (w 0x26864d088ab0d12 0x255e550895710e9 0x23e629488f90cf9 0x202a550c4251911) (w 0x2112644c86d0902 0x20e440386350902 0x21642408808900f 0x37160fc89ba9073)) (q (w 0x371e23d84811025 0x371c40e847d1151 0x8d4162832e9b93 0x2cb619c8b2c9b97) (w 0x22f26e6c3bf17f5 0x1e9c2e64dcf871a 0x228c23e88169ba3 0x206c23e88a69ba7))))) (q (q (q (q (w 0x375e02882149bab 0x376631a847b10fd 0x248a6edc37b0079 0x375c10c492383a6) (w 0xcdc55689429baf 0x377e2078d369bbb 0x37860d581a50431 0x234268cc3371a31)) (q (w 0x1f6a6f1c337075a 0x4fc6164de58ade 0x158e1a08562985b 0x379e42b83fd1099) (w 0x24b26f4c0e31041 0x7401e4deb89d2 0x37be036884c9bdb 0x1a7a6f8c0ad1011))) (q (q (w 0x1d1a6f9c72500c2 0x1174316474783ea 0x37d634283228c5b 0x1c326fbc40d1a65) (w 0x1a04536470d8cfe 0x2d9609f8b649bf3 0x15825f1c37717c5 0x1a346d145618cfe)) (q (w 0x269e19d89a69b47 0x2a0250dc6811435 0x5846b54a8188ae 0x37960b08de49ad7) (w 0x23ea2b1c3490ac5 0x19fc55748fb8d0e 0x2ce619b8b38955f 0x28325ddc68d1775)))) (q (q (q (w 0x1a243b74a0d8d0a 0x32362468c8c8edf 0x31a6fdc67f0fa1 0x155a062c0c5000e) (w 0x1a045fa40c78d1a 0x2ef63438bbc8aaf 0x33e25fac8cf1501 0xcdc5fe4cf98012)) (q (w 0x37f63428a5e97fb 0x16ea2d4c6870b51 0x12cc1d64dff83de 0x50c41b4e0180ae) (w 0x1c0854e039156 0x13443864e05800a 0x382626184ba9c0f 0x33fa705c5290a7d))) (q (q (w 0x152c66f4e0d8742 0x7bc0ee454b805a 0x383e2c5805903df 0x7ba708c6350af1) (w 0x36c20f7c2151bae 0x38565538e139b22 0x385e02f81690431 0x25e270cc77d0a5d)) (q (w 0xc2c6b74979871a 0xd2445a4e1b865e 0x18ec0c64e1d9122 0x375c03b4e1f82c6) (w 0x7b44b58cf09c43 0x5fc4dd4e2383f2 0x18e46964e258312 0x1c0118d2d8542)))))) (q (q (q (q (q (w 0x38a66f1835e9c4f 0x59a715c0590d29 0x85c3f54e2d937a 0x38c602a8aa49c5f) (w 0x38ce45a85551191 0x2a6c2908a770a45 0x38de26587f49c6b 0x2b1619c833b1589)) (q (w 0x75a71cc3f31731 0x38ee2c7858d00b2 0x24ba71ec6cf02f1 0x33ec0054e3f868e) (w 0x39061f683a30742 0x2342721c0731409 0x34d42df4e458742 0x15544624e478b1e))) (q (q (w 0x155445d4e499162 0x28740054e4b915a 0x141d286949c9b 0x394664288929c9f) (w 0xe342574e53914e 0x395e1c685889cab 0x43272cc3f30f8d 0x72c10a4e5b811e)) (q (w 0x397e207815a9cbb 0x1794730c3e30b19 0x23c0c682a09cc7 0xbdc6b74e65800e) (w 0x182c45f4d6f865e 0x134444e4e679186 0x28ac1f84e69906a 0x182c42c4a2b80e6)))) (q (q (q (w 0x15dc1bc8c5e9cd7 0x39b628d8c3698bf 0x16542cb899110a9 0x39c60c080769cdf) (w 0x39ce07080df0d3d 0x2ca273ac1050979 0xc046144e77874e 0x314c3924e7985e6)) (q (w 0x308e0118c229cf7 0x1c3273ec4811909 0x2dde21284d116ee 0x163a73fc0230541) (w 0xa82740ce4703ea 0xe142604c239846 0x382620d8e089d07 0x3a1633f87dd0e19))) (q (q (w 0x3a1e287876d0e19 0x3382744c23d14f9 0xf8c03b4e8b846a 0x2a92746c5931446) (w 0x23bc5bc4e8f820e 0x147c0d489aa96f3 0x1942748c157065e 0x19fc2d1827b08fe)) (q (w 0x3a560ab832e9d27 0x145c3324e9785a6 0x95c14a4e998c5a 0x35761428d5c9d37) (w 0x3a76486873b07bd 0x105274fc9e10e19 0x3a862f085e70b6e 0x3a8e44381731099))))) (q (q (q (q (w 0x1fe2752c1bd0fdd 0x3aa63f68ea782e6 0x245c755c0e31051 0x33f448c4ead826e) (w 0x2ec6f84cfd837a 0x3a82757c1391be3 0x2182750c6650932 0x219c435886512f2)) (q (w 0x3ac60de87fa92f3 0x56c75086751595 0x314411e856f1b2a 0x30343324ea1861e) (w 0x179c20485e10cea 0x3654187815b1d42 0x3a86628856f047a 0x224a759c5291129))) (q (q (w 0x3aaa75ac885071a 0x146c3324eab81ea 0x3a842f085e70cea 0x314411e856f1b2a) (w 0x178264fcc9f1d43 0x3a8432f8c9f064e 0x36f452a8292864f 0x295612b852902e6)) (q (w 0x15941da84451719 0x17e42fa83670336 0x81429f85430b12 0x25b429481bd14aa) (w 0x27ec37b8a410f06 0x5cc12b82930de6 0x5a40d982148de7 0x32144bf850c8def)))) (q (q (q (w 0x1a9a286c0af08fa 0x1a2447b4a558d12 0x940ee8216971b 0x3944114c9f800a) (w 0x3ade056880a9d43 0x1b1a75cc1470fed 0xedc38e4d079a0e 0x3aee1b180830886)) (q (w 0xf7a75ec6810cf9 0x3b061a48ebf80da 0x30b2761c0bb052d 0x89c1914ec581c6) (w 0xaac0a283209d8f 0x3b2e12a82989d93 0x3b360ca827d02bd 0x255e4ab86271349))) (q (q (w 0x394a767c06d1109 0x10946804ed18ea6 0xd241c688ac9a03 0x21ea769c3dd07b6) (w 0x230276aca691196 0x36f276bc68f0d16 0x13ec5564ed98b2e 0x3b760a288149db7)) (q (w 0x304a76fc2ad16c1 0x116424e4c1385a2 0x322e64584ac9dc3 0x19b2771c1810431) (w 0x134c3914ee583d2 0x2fce1ff8bf29dcf 0x3ba626b84d30e49 0x2bb2775c3a70b25))))))))) (q (q (q (q (q (q (q (q (w 0x135c7734aed890e 0x3bb63bd852c9dcf 0x3bbe2e786470cd9 0x316a778c435147d) (w 0x6cc6854c5b80be 0x3bce52085849a17 0x168a77ac3a1012d 0x2c1277bc483090e)) (q (w 0x61c10c4ef987e6 0x2fbc5584efb80e6 0x1a8477488ef0f9e 0x1dac2b0832115da) (w 0x3bf6477871111de 0x4da77fc3a11609 0x342c25e4f018896 0x7a43d04d0b85e6))) (q (q (w 0x3c0e07886928f43 0x169a782c3a11615 0x3bcc75e45a78d86 0x326c36346c38b2e) (w 0x319659c8c649937 0x164275ec1491241 0x1642783c5af073a 0x12b21cfc5af073e)) (q (w 0x59a2bfc6710afe 0x17c10c4f09952a 0x13a40aa892c9e17 0x3c3e2038b389e1b) (w 0x3c460ab8aad14c5 0x30ee19d84e51875 0x4ea789c1690425 0x1a4a78ac2e712a6)))) (q (q (q (w 0x101c5564f17816e 0x3c6e1c0803c9e33 0x179a78ec56b1aed 0x39ea78fc38106f6) (w 0x7c4ff4e7b87fe 0xa1414480d501a2 0x3c8e5e1897a9e43 0x2ab2792c02519bd)) (q (w 0x2a4428e4f27878e 0x3cae2658cae9e53 0x1992222c4450c3d 0x35c230fc2d90ade) (w 0x123428f4f2d8ada 0x35dc6d34f2f97d2 0x25445274f31835a 0x3cd66ca8a609e67))) (q (q (w 0x14fc2a183670ac9 0x270c1e5833c9e6f 0x4bc14c4f398bca 0x2dc4fb4f3b8416) (w 0x3b47814f3d8162 0x2efa79fc69b1e07 0x1a743be8bbf9d9a 0x3d0e0588f169e83)) (q (w 0x297a7a2c4c90cdd 0x29fc4a14f47837a 0x3d2e53f85229e93 0x3d3627b84fb1522) (w 0x148429184fb14fd 0x3d3e3128a1689f7 0x11162fa84450bf1 0x1a8436487bd0a56))))) (q (q (q (q (w 0x18434e4f518d36 0x6d41024f5380ce 0x3d5e2d685e49eab 0x57a79cc4571e71) (w 0x3c9c54f4f599ea6 0x3c9e27385210a3e 0x147a7adc40f0bcd 0x1a42254f5d92ce)) (q (w 0x288c02a8cfe9ebf 0x3b9c65d4f618b26 0x3d960de82e29ec7 0xe641a183f907ad) (w 0x1b0a1ccc7310e4a 0x8dc79846c38a52 0x3cc629485f88e63 0x2ac27b3c0bf0015))) (q (q (w 0x1e8c2d54f698986 0x16227b5c2b90f47 0x14a47b6caf114a6 0x3dc63c78f369edf) (w 0xef47b9c1e90b4d 0x3dde1138b409eeb 0x245a7bccaad0a39 0x3d4c65d4f7b80da)) (q (w 0x3dfe2b8833c9efb 0x161a528c38d14a1 0x3c841504c5b98b6 0x20da7c0c28102c6) (w 0x22027c1c8330c16 0xab44104d3d9a7a 0x3e1e2128a069f0b 0x2272130cabb04c1)))) (q (q (q (w 0xc6255dc8c90992 0x3ea7c4c2f303da 0x82a07dc6990d62 0x32ea358c1391222) (w 0x1cc10c49118d3a 0x3e360e887ea9f17 0x8047c7c2190fd5 0x3e4610e805f02d2)) (q (w 0x1ff2130c08104c1 0x2ec3f64f938b9e 0x3e5e26487f49f2b 0x2c427ccc2150fd5) (w 0x3e6e05d897392e6 0x1a6a7cec071148d 0x29143f54f9f854a 0x18c03480fa9f43))) (q (q (w 0x7e40f88dac9f47 0x11e41fc8ad09b5b 0x98c18c4ad18682 0x3e9e039821a9f4b) (w 0x315a7d4c0e50fd1 0x2d0c3f44fab80be 0x3ebe23d88009f5b 0x136c4014fb18a1e)) (q (w 0x1ff27d8cfb10fd2 0x1faa7d9c7f307fa 0x10945d94fb58d96 0x3ee60338cb69f6f) (w 0x1faa132c2650ffd 0x1a04452498d931a 0x2de62648b789f77 0x46e507811b1011)))))) (q (q (q (q (q (w 0x20265078a731019 0x2372507c06d0271 0x11942554a73844e 0x24142ea4fbd8ebe) (w 0x1fdc34887f09f7f 0x25de0b989769f83 0x11041d880671be5 0x12ac2568ce70856)) (q (w 0x2ac44cc83690d7e 0x132c57886a70d8e 0xab44004df381ca 0x22e46f9882e9f87) (w 0x24347de8b709f8b 0x3ecc47b4fbd9562 0x200415687ec9f8f 0x3f2e2b885e69f93))) (q (q (w 0x2f3602c858b1799 0x22627cbcf971005 0x1e727e6c83101ca 0x1c8c65d4fcf8d26) (w 0x136426a87249fa3 0x3f5624189889fa7 0x3ef27ebc2b51fa1 0x3d45b84fbd81ea)) (q (w 0x3f6e34887f69fb3 0x1f1428783f91fa5 0x311635e893d188a 0x2f2a7eecf970a1d) (w 0x7fc48b4bcb86c6 0x24345a08c9b0d7a 0x3c0c65a4fdf81ea 0x222c7ab88889fc3)))) (q (q (q (w 0x20c47ab882e9fc7 0x3f9e05d884e9fcb 0x339a7f4c0ef0e39 0xec42564feb8d7a) (w 0x2bc435389991fdb 0xbfc0b34fef898e 0x3fce62b87ec9fe3 0x1fba7fac77710b5)) (q (w 0x3d44244ff781ea 0x3fee2658fbc9ff3 0x2dc2509ca131175 0x3d0c3c44ffd8166) (w 0x40067a18cb49fff 0x19c7a98cb71ff9 0x3ff613a8cba996f 0x3f7a37ac6f50531))) (q (q (w 0x1a3c5394fdf8d0a 0x400e12b8b0094e7 0x12aa802c0c11ecd 0x150a5bac4ad16ea) (w 0x11434e50078692 0x22242cb888aa013 0x3e167c28834a017 0x403642682ad111d)) (q (w 0x23da807c2a50d41 0x17e2808c47907f2 0x2372809c257084a 0x1ffa80ac691029a) (w 0x7e43ed50178c62 0x132444b50198bc2 0x24cc412501b917a 0x12fe20d84bea03b))))) (q (q (q (q (w 0x1c722b2cb8f0ac9 0xfe40ba901f883e 0x23e423583910712 0x11ec7608d391812) (w 0x1d3c33e87390692 0x38fc23750218fbe 0x156c30e4e3f88da 0x1a7c26287bb0e4a)) (q (w 0x2cc3bb8ab1196e 0x19c0308e3f025a 0x1d3c47787c108f6 0x4ac7f647bb8fbe) (w 0x1eec2638ab10a16 0x23bc578876b1332 0x50c412450b88f6 0x32de26588248f77))) (q (q (w 0x2b4a71fc5b7167d 0xe4c2574ad38996 0x6ac4f54fed81e6 0x219c569882293d7) (w 0x408e0b98e0a95a7 0x40964448c2b1159 0x50c813c0e3026d 0x40ae4c2832ea053)) (q (w 0x2224417806d2051 0x50c756502990ce 0x2184441882900da 0x3ac675887eea05b) (w 0x2722817c1430fd1 0x40c6436883501c6 0x40ce4018af50fd1 0x230a816cce72059)))) (q (q (q (w 0x222281ac68d0d06 0x21ba81bc85f1232 0x296c2805039922e 0x296e036885e8a03) (w 0x208a799cf330d6d 0x2122816cead205a 0x38c3f44de99bd2 0x40f66a08b70a077)) (q (w 0x36f281fd03b0fdd 0xbdc0b350418a52 0x3eb67d687f4a087 0x41160a481471019) (w 0x2252823c1470fcd 0x4126432882d1ff6 0x2012825c0e316e1 0x31b2826c1470286))) (q (q (w 0x3d4436504f8b5a 0x122c2875051913a 0x38de71b87e88917 0x1f9a829c2fb0fdd) (w 0x34dc4e050559556 0x203c6a08aaaa0af 0x416e26d8834a0b3 0x417646184db1061)) (q (w 0x232282fc47d103d 0x397c2f2505ba0b6 0x207c5b28836a0c3 0x41961628940a0c7) (w 0x415a805d00b1121 0x1d3c5b45057815a 0x244a5b4c7df16e2 0x244e3ef89c10e9e))))))) (q (q (q (q (q (q (w 0x313c833c3a115e5 0xfcc0568912a0d3 0x1ca41a85057a0ae 0x51c82b88f68e53) (w 0x23dc1f98912a0af 0x37402f8cfe9227 0x40f669d903ca0d7 0x31e282bc47d20ad)) (q (w 0x10041db88e5089a 0x2ac43ef855511f6 0x16b471d4c79971a 0x18ec186853320db) (w 0x32144b788dea0df 0x41ce5118e4ea0e3 0x2a83ac3a115e6 0x18145c34ef99df2))) (q (q (w 0x19ea83bc4bd0982 0xff447b50798986 0x122e7cb848aa0f7 0x227a81cd039113d) (w 0x1fd283ec86f01ea 0x3d43fa507f91be 0x420e7fb87f4a103 0x40c445d5085826a)) (q (w 0x23d647a8fdca063 0x3f764618aaf117d 0x421e7c188e91059 0x422643781bd1179) (w 0x22ec50986c31181 0x422e46488c51166 0x4102846c60b0cd9 0x1ffc40187ef0b2e)))) (q (q (q (w 0x2302847c7fb0ffa 0x35f44744fdd9fba 0x424640087f90ffa 0x164a849c8ef0f82) (w 0x23bc4f2509583aa 0x374284bc55513cb 0x23ec5dd88ef0cd2 0x1f6a6e8c3fd0aaa)) (q (w 0x58411e90998ad6 0x4276110815ea137 0x40b284fd0570fcd 0x394430502d9a6e) (w 0x632851c8232143 0x1dac7d850a5805a 0x42a681790a791de 0x393c69b4bd597aa))) (q (q (w 0x6cc0eb8051040e 0xcbc185821d1d02 0x3ec2028c1fb02a2 0x1dac3718051205e) (w 0x28dc5ea88ef0d8e 0x2f5631a863b213e 0x1fec3fe85971b51 0x399c6984e4f9006)) (q (w 0x34aa733c8bf116e 0x22d445888ad0c16 0x107c3f04fb1915e 0x194413b83b50b3e) (w 0x3dbc6de8c1f0bea 0x6f4294860b155e 0x20546e4881b103a 0x1f04405881f102e))))) (q (q (q (q (w 0x2bc44fd8a5311de 0x422c72787f8883f 0x1e9c0fd8d73047a 0xc1c197821d11de) (w 0x415c20f90a902a2 0x18d431d86390a0a 0x2bdc197441f97aa 0x107c16387e697ab)) (q (w 0x35ce187841fa0ae 0x20a2727c47b1f8d 0x20027e3c8ed11be 0x113438e50578c6a) (w 0x4124474840100c2 0x2bcc1d0890b1d5a 0xedc05c80b3189e 0x2ac447b891307e6))) (q (q (w 0x1af447787c108f6 0x2182485c1fb121a 0x23dc6ba83f320d2 0x393c23d890b1562) (w 0x41bc0fd85330a0a 0x415c6b9841f03f6 0x2a22485c6390c76 0x3744df8a898a52)) (q (w 0x34dc81687ff026e 0x2a244174af3a052 0x3744df80e31066 0xe140de8a5c9aeb) (w 0xfb43fd87f90ffe 0x35d409b4e4f80be 0x2bcc3f78e4f1d5a 0x2ac447b83f30986)))) (q (q (q (w 0x1af452989fb08f6 0x18ec485890d15e2 0x18e46b9841f20ae 0x424a20fcd73205e) (w 0x25c5cb490b88f6 0x242e31f890a95e7 0x18fc20f82f9214d 0xbe48174b97a0ae)) (q (w 0x107c17d841f172e 0x2e5e6fc8898883f 0x209a6b9c47d1009 0x2946414882f14a2) (w 0x3b52700c3c11c01 0x947134e4f83f6 0x3a461698e909c4f 0x36a25f9c68117e5))) (q (q (w 0x58c7904da98d0e 0x2b162278ac49dab 0x3e02732c0951cc9 0xce47964f21850a) (w 0x3af63488ebc9e5b 0x39025bcc68316f1 0x1a3c5f847af8f5e 0x2bb63448aec97e3)) (q (w 0x2d32720c6831e89 0x1a2c76f4b4d8c46 0x275634089d49dbf 0x22ba6f9c1431be5) (w 0x4242733c8c11cce 0xcec5fc4f4591ca 0x2fe64ed843b08a2 0x59a71bce371561)))))) (q (q (q (q (q (w 0x228a7c0c30d20ca 0x9ec33650298b2e 0x23944c084dd0ca2 0x1f7c5788e85056e) (w 0x17ca13dc60b155e 0x239464386510a72 0x1f3c3ea874b0f5a 0x107c3fb42b7884a)) (q (w 0x1eb60538e5289bb 0x38c40989271055 0x18ec84947d5815a 0x394e24087e6924f) (w 0x2702493c801124e 0x1bb40018f530172 0x17d413b825d0dd6 0x1f9a816c7df139a))) (q (q (w 0x14e42379049815a 0x38c31d87f9205a 0x1fa482a80df01c2 0x1afc3a788f10ca2) (w 0x1b1c3ef8d7d0f82 0x394c3ff828d11de 0x5540ab880101bf 0x2002816c13d09ba)) (q (w 0x18e481650579ca6 0x38c3f7502d85f6 0x1af481f9054a0d3 0x5540ab902d121a) (w 0x4da816c13d09ba 0x1af409e89c10faa 0x2b447647d5921a 0x40b631a902ca07f)))) (q (q (q (w 0x24162cb89051b51 0x26044178e07112d 0x182c47487c3120a 0x134415b870c920b) (w 0x182c48288311132 0x2a6c20b8e34856f 0x10945ab8cae920b 0x32be44e8e6910da)) (q (w 0x381e1408e1f0541 0x32be41a8caf1191 0x243270fc4e3152d 0x372440980ad1da2) (w 0x27945578e32a0ab 0x418e831889ea0df 0x2d9640d8b651065 0x2d9474284d10fd1))) (q (q (w 0x1af483188010fea 0x424e17c9091921a 0x229c45587a91d09 0x18ec7d8509f9152) (w 0x81c0d98591056e 0x19f44b68f191a6e 0x240447787cf08e6 0x19b42908595091e)) (q (w 0x1f3c742860b0986 0x227215bc80311de 0x1ffc15b88351f6e 0x8745d08e911006) (w 0x2bc44cc82c7065e 0x424c17c81fb213e 0x3ec215bc41f205a 0x14cc71d8fb7a11e))))) (q (q (q (q (w 0x23bc3e781fb0c76 0xc2c2df8af114a6 0x2a6c15b88012122 0x16fe816841f20aa) (w 0xc5c0288fb72115 0x7ec31d8cab0a66 0x2bc452988ef0f9e 0xcbc0f8867d12da)) (q (w 0xadc2df902d058e 0xade09f883080a3 0x16fe290890117c9 0x3a4424a848f14ea) (w 0xb1c19781f10482 0x29d655685228483 0x1440fd824109b9 0x38ea028d02d124e))) (q (q (w 0x1fa2120c161146e 0x37c493c7e7027e 0x14481690651862 0x123c5f440df9002) (w 0x130c5f44cab8a3e 0x123c40187ff1d0a 0x3c84060803d01b6 0x32a46ee83170512)) (q (w 0x1fdc832832f03e2 0x14406f82c7083e 0x1448328c31205a 0x2e82028c801205a) (w 0x18d402840df83f6 0x16ec6918a9e80a3 0x32141a48894883f 0x39644084ba188de)))) (q (q (q (w 0x12042918817102a 0x2e742e94ca988e6 0x25825cec5950cf2 0x409444b441f883e) (w 0x284c65489791232 0x7ec69b8207206e 0x1ff45ce8241083e 0x1e9c3a7896d0e72)) (q (w 0x18ec47787df0cfa 0x1d1a120ca9b03f6 0x16fc54f89051872 0x139c290851f153a) (w 0x107c12087fe883f 0xcbc18684dd043a 0x906028902d05f6 0x123c4b389750a41))) (q (q (w 0x13741208e91092a 0x314481680510612 0xb14628424180a2 0xc247c080510482) (w 0x14631a902d00a2 0x9062918c8f1c69 0x90220fc5971b51 0x18e402842419536)) (q (w 0x1376240881680a3 0x1d1e41680eb1129 0x1faa5cec4e70a41 0x3d9c0ad4c8f846a) (w 0xbac17c82a11b32 0x5fc6eb821503ba 0x14464781610fd6 0x27a44744ca9858a)))))))) (q (q (q (q (q (q (q (w 0x201c305859713d3 0x211441f8847107a 0x2e12403c8431082 0x227c642883d81ca) (w 0x2534338483f8c16 0x226c2cb84d101ca 0x20fe7c1883f118e 0x32142c28597113d)) (q (w 0x34ac46348418a52 0x1d2c3c889811082 0x20fc32887c10f86 0x2ddc44c47c38aaa) (w 0x22fc4618fcd1062 0x21060728b76907f 0x22d4458882d112a 0x20bc42088969087))) (q (q (w 0x211e45c88bd108b 0x206c40f88411021 0x211c3e18481100a 0x305a3e1c83f1086) (w 0x11bc29f80e1069e 0x1afc3a787810266 0x20dc2c4879b0f2a 0x3862aa89c50a52)) (q (w 0x22d47d885970fad 0x14a474f40e181c2 0x38607088af1186 0x15543058c550e19) (w 0x38445688b7117a 0x14a44f08df881c3 0x137440c8815103e 0x37e2070c0e10902)))) (q (q (q (w 0x22fc45c85970fae 0x130c1c280e1118e 0x1e43e18a3f0982 0x130c25d8e6881c3) (w 0x16143c887cf1bf2 0x22ec45985970a52 0x38446288c91182 0x29c6cc80c30126)) (q (w 0x6cc17582ef0542 0x5fc4de821500be 0x3a5c0aa8317100e 0xa3431d8c8f1952) (w 0x5840b1813d00a2 0x323a070c2c50322 0x3d1435c413380a2 0x92452f47918272))) (q (q (w 0x1e440538eb70542 0x74418b81511b92 0x86410a805f0366 0x58c09e87eb02fe) (w 0x263a3c8c2c502c2 0xc5c3f587c382fe 0x58c028879102aa 0x18ec09980e102c2)) (q (w 0x4ce23d886281c3 0x224c43186e71055 0x1b9e48588ab114e 0x429c47b81511b8d) (w 0x30d43fb813d1f66 0xe0018c728f23 0x1f5e4f2906f1c91 0x226a403c4811029))))) (q (q (q (q (w 0x20fe831860b16ca 0x21841a48c3510bd 0x1f043a58c8508de 0x3adc240860b11d2) (w 0x21bc435886910ca 0x1d2e299886d1016 0x207a421cd7d11f5 0x211e240881b0e1a)) (q (w 0x17541f9851d0986 0x155447787a70f9e 0x38c5b6494d88e6 0x20aa4c7c81d106a) (w 0x229c452881304f6 0x27166e4890b1156 0x228c30585971b41 0x242c45588a7114a))) (q (q (w 0x278640088ef0f9e 0x297e17b81d11c8d 0x30c429987910dcd 0x368c61a888e8dcf) (w 0x2304462905b195e 0x22a461888ef0ed6 0x14cc4f08a5f0dce 0x1443f5863b027a)) (q (w 0x182c4f446e781c2 0x21a443285971912 0x1e46433886f10d6 0x23b42948467162d) (w 0x137424088051036 0x1af43ef87811086 0x40fc418481b921a 0x3ec440d89e19032)))) (q (q (q (w 0x23bc48687cf0d7a 0x21b23c8cce30f22 0x20740568ce32096 0x20523c8c791106a) (w 0x210c45a88b104f6 0x394c47787c1210e 0x20646a18b6c84f7 0x338c3a5898f04f6)) (q (w 0x55c31d827b8f22 0x4f407086e702aa 0x1b9e17c815a81c3 0xbac1508d991ecd) (w 0x338c0bf82151bae 0x1b9c19583290fd6 0x423445346e780a2 0x23bc81987cf1156))) (q (q (w 0x416c601474b8b2a 0x16543a588a91192 0xcac4dd813d0e97 0x3843738a111b92) (w 0x175c206803a8f23 0x299c731858b07d2 0x375c713807703ba 0x59c0bf89bd042a)) (q (w 0xcac3c883070616 0x1b9c3f5863b0a66 0xee070832900a2 0x375c1508e271ecd) (w 0x1d2c4dd47918432 0x3c7c01e474b8c76 0x206c14f80d69037 0x1d2c2398791030e)))))) (q (q (q (q (q (w 0x7e418b82810512 0xec0a88a111376 0xcac37387eb0c76 0x38409e80510652) (w 0x2a4c72f87ca8077 0xa846cc8a6700ee 0x8546eb857105d6 0x1f0c0bf89bd0fb6)) (q (w 0xca417b8ce30c76 0x1b9e11c815702aa 0x2a4c72f8d290bcd 0x375c2c58e2700ee) (w 0x384a3a5c2150432 0x15e455383391386 0x1c3e72f85e70e1e 0x1f3c35e883f0cd9))) (q (q (w 0x3e0a3c8c8ef121a 0x35fc338866d09a2 0x130c6e147c38cda 0x21b240dc7dd0ce2) (w 0x20fe41a881d0ee6 0x20fc401881b0f21 0x1fac0d981d30b16 0x1da3c8c59500a2)) (q (w 0x1c3c3c882171446 0x7e44eb874b030e 0x18ec50885331376 0x1fac11c86e70652) (w 0x38401d815502ae 0x361c6b7403b80a2 0x386028803b0fd6 0x23b2373c9c51001)))) (q (q (q (w 0x243441588630d7a 0x40bc3fb470f9216 0x1d2c38788008e97 0x1b9c18b8f21014e) (w 0x29b2373c2310c76 0x22a446488bb20b6 0x23bc7ee87cf0fae 0x7b40fc85330b1e)) (q (w 0xb1c0f6896b1b92 0x2a5419783170546 0x8d45bd86e78dce 0x3843738e1b0462) (w 0x1b9e01d80510fd6 0x1c32387c0510fd5 0x147c45f88c30986 0x20b23c8c473129a))) (q (q (w 0x1f9c15b8843027e 0x1fac31d823504f6 0x1f743c8427b80a2 0x874373827b100e) (w 0x30c4400803b0c76 0x9ee02887eb046a 0x36a15bc8430ff9 0x1fe23c8c5231bb6)) (q (w 0x3043c88473056e 0x8d418b82891e42 0x1b9c61882c70462 0x3843f5863b046a) (w 0x200401d827b00a2 0xade3eb8fdc84f7 0x147c26187dd108d 0x40fa15bc2b708e6))))) (q (q (q (q (w 0x243435e8791827e 0xadc40e886d106a 0x3843738afb0616 0xcbc16382a3152a) (w 0x38631d803b04f6 0x41943f582391e11 0x8ec71187ea84f7 0x14401d80e104f6)) (q (w 0x40fc416403b8c72 0x21a2028c865102a 0x40fc41a40e193c2 0x208a13dc81d10da) (w 0xade437886315ea 0x275a163c47b1155 0x4fc41546e79b8a 0x85c0d982e68faf))) (q (q (w 0x20fe10783ec9037 0xb92421c5a31b41 0x14a43fd484781c6 0xcb46b581669217) (w 0x21bc8138836929b 0x263e17d803a92d7 0x8524e2c1b305c5 0x27a60bf89e19b4a)) (q (w 0xc344a28a5f846a 0x29b64c7870f0076 0x38413d909700a1 0xec187815a81c3) (w 0x41cc04b8ef895f7 0x38dc7d984c30742 0x2d9629988f71562 0x1f5402f83091c59)))) (q (q (q (w 0x544387831b16ca 0xec536830d0fde 0x1f564c7813d15f6 0x2292536cfaf0fed) (w 0x1f5257dc8c108f6 0x20f473e47d594da 0x2d9675b89c0907b 0x92415080a71381)) (q (w 0x17c0d98b6505c6 0x31440bf89bd042a 0x1aa407082a30656 0x4f448686c70d7a) (w 0x1c3c4c7815702aa 0x9ea070c7d50076 0x38409e8e53121e 0x263c3ea815502ae))) (q (q (w 0x4ce099886c81c3 0xcba070c63901c1 0x372c0b3427b846a 0x384184870f061a) (w 0x5a450440e18076 0x2d96476882c8fab 0x389c2d68e6300ed 0x5fc4de8a5f1bae)) (q (w 0x18e40b38533058a 0x1c3c11c8d630612 0x18ec01d898f01c2 0x3860bf8dd68077) (w 0x3922387c3fd1a71 0x32ec46e498f990a 0x39025b6cab11dce 0x311a5bbc4c917b2))))))) (q (q (q (q (q (q (w 0xec3f84b7b8206 0x2f6615d87e6970b 0x20b444a8df31161 0x305e03690209807) (w 0x11343928c5311b9 0x311e84b88fb056a 0x311a62ac1d31dd5 0x2e3455883ff0802)) (q (w 0xec3f887f908f6 0x74413382f2988f 0x32a665b887298e7 0x5243dd4caf9562) (w 0x32de0a488708f77 0x21da691c4f30975 0x14146a54d2b8292 0x21cc72a88709ad7))) (q (q (w 0x27fc0684d6f90f2 0xec6b549ff81aa 0x206a623cc471ad7 0x311c3fe481b8d52) (w 0x237410e8dd6988f 0x1ba6bfcbff02fe 0x1a6439286ad2022 0x368600780b30d3e)) (q (w 0x36960af800f2011 0x20d2623cc471001 0xcfc5a44dc789e6 0x305c6438c7d104e) (w 0x132c6b483f31066 0x2ac43a98b8d0986 0x24346018fc508f6 0xbcc6a48fa49b97)))) (q (q (q (w 0x1faa6edc1d5144e 0x11ec5744dcb9b96 0x35fc6b44ae9904a 0x384e23d8ab09be7) (w 0x376c6e58ae91be6 0x372e31c85330076 0x2e405983470e39 0x231a6f9cc85190e)) (q (w 0x1ddc3a98df3060a 0x24f428784c7098a 0xd8c38e4e1b921a 0x321464380b90166) (w 0x2e343a98e1b1162 0x24f428784c7098a 0x18e4020847b121a 0x3f4a6e5cc471b96))) (q (q (w 0x2cc1af869f06c2 0x220c4898b490172 0x35fc63e87eb182e 0x2e3444f84c307e6) (w 0x20a444b8af51562 0x14cc0208c471bb6 0x21cc31c889b112a 0x376e6e5847b0076)) (q (w 0xfb4202836116f9 0x3ec3a2813700be 0x244c05c80b30d3e 0x1042e08c171106) (w 0x2ac45eb890d0d7a 0x294c44b88950a52 0x11ec5c683f315e2 0x156c0428c929227))))) (q (q (q (q (w 0x182c32885f50be6 0x35fc44f856109a6 0x294c5eb89131076 0x2ac438887c1139a) (w 0x23bc29487df15e2 0x225416f828d112e 0x182c3e8483b88f6 0x163c5138595113e)) (q (w 0x376c08a883b03aa 0x14cc6e588731136 0x20ee623803b0c72 0x3352489c0591899) (w 0x305e43e8825084a 0x99c5ef87a91c25 0x1dda626c5050016 0x324a66ac8811bb2))) (q (q (w 0x307c2fc83630c1e 0x14a4212846b00f2 0x406c46388b50016 0x2e343bb84c5098e) (w 0x273448687531562 0xa34649c47b0fbe 0x372e2128f309aff 0xb7c62683051afd)) (q (w 0x3f5c1904c4d9076 0x1094235836311ba 0x1ddc26284c7118e 0x24343a98ab1171a) (w 0x335423d88ef0e22 0x8747f24cd58fd6 0x305c26583f311ba 0xc1423d8ab1171a)))) (q (q (q (w 0x33542d6858d070a 0x311c2e08c4d0afa 0x2a60bc03b0a66 0xc145744c4d98e6) (w 0x2d241518a6695d3 0x209c190823702fe 0x1f8c0b3871907e6 0x20b417f86c7171a)) (q (w 0x130c2658c7d1066 0x324c5748d631562 0x311c626828d05be 0xc1401d8c171076) (w 0xb7c41d8c4d1926 0x18e423d8c17051a 0x19442ad8b6c9077 0x1f7c472860b0ac2))) (q (q (w 0x1fd2574c8ef0e22 0x2fc150483b9076 0x231c6f988b4817f 0x131448687530082) (w 0x3dec4434c17898e 0x2d246f988651927 0x104643833f18fa 0x21ac285891699ab)) (q (w 0x1d4c35e8cd51162 0xfcc26384c50986 0x2ac460b890d171a 0x20ec3f5847b0eee) (w 0xd8c497450b988e 0x22c4237846d069e 0xc4c8364c17990a 0x35fe463883319ab)))))) (q (q (q (q (q (w 0x37cc70e8cd51805 0x1046278d7f190e 0x131c1f9847b0a66 0x2e343a984c50996) (w 0x1fac48687771562 0x311c41d850b08f6 0x300e6d089168a17 0x1d4c35e8df310d6)) (q (w 0x2ac426384c5121a 0x33560fd8041189f 0x305c66a8c0310c9 0x1af43a984c5098e) (w 0x1044868ab1171a 0x142c41d847b03f6 0x20ee3bb88028a17 0xcf2285c6390a15))) (q (q (w 0x1d5c4954b45968a 0x239426183f3145e 0x1d5e3ef8ab1171a 0x3252070c23701c1) (w 0x321c2fc8c1f06c6 0x27344868753084a 0x13142638c038fbe 0x1dac146850f0a26)) (q (w 0x219c294807911de 0x2c282813310ca 0x3fb46f94c9590d6 0x223266ac425204a) (w 0x245a66accd51ef6 0x324a6bfc69500be 0x33566bf8c9399aa 0x41b46bfc1ed144d)))) (q (q (q (w 0x300e2948c029bb7 0x2c435886700f2 0xf0c53d4e1390ca 0x386e5a483e9066e) (w 0x4094711cfed0d25 0x5c1b189891c36 0x10946428c87067e 0x2c3ff807907e6)) (q (w 0x1d4c3af84c5098e 0x311c4868ab111ee 0x20ea285c50b08f6 0x398c10c4e2d88f6) (w 0xea471bc23702fe 0x16346d58c7d02ce 0x1d5c7164e498b5a 0x142e623847b0a16))) (q (q (w 0x38b619d84091689 0x220a285c6390a15 0x34a429e83e90692 0x165444a85df0aa6) (w 0x14a47b78585070a 0x1e0452983f3037a 0x1f7c57888f7112e 0x2254574889f0eae)) (q (w 0x394e23d889b10c2 0x194433681e90fc1 0x134c3058b410ac2 0x23bc3e787c10e22) (w 0x1f8647b8ab1076e 0x396611b817f0429 0x2f2a285c50b0fe9 0x158465d8b6d0e86))))) (q (q (q (q (w 0x23dc5588b4109a6 0x1d4c477871108f6 0xd8c2a04743921a 0x31341d38d0e9797) (w 0x3bf46bd4c7398e6 0x19441b58b6c9cbf 0x87c3e088f71cbe 0xc8415a88dd0446)) (q (w 0x11aa5b6c8ef0e22 0xe8c5b68e699c3a 0x1f94005890d0ea6 0x130c25d84bd0836) (w 0xbca5b6c7eb1562 0x1640708a451852 0x39f60048d0f00a6 0x194433685530bc5))) (q (q (w 0x161c1338a6e8bc7 0x182c33488b90016 0x1f3c529821d0bc6 0x2bc446e83f30f82) (w 0xe1455888f711de 0x142c6238b85097a 0x294c6854a6f9ed2 0x2bc413385290986)) (q (w 0x22d446388bd1562 0x2db473e8a6f0016 0x29be5c2850b188e 0x12f42f183a11cbd) (w 0x1f3c10e821f0446 0x237426183f30f82 0x1fac55888f711de 0x106c1d08e6896db)))) (q (q (q (w 0x130c3a984bb097a 0x2db4685cab1121a 0x142c6238a6f18e6 0x21e2537c47b170a) (w 0x27345298b6d9512 0x1f7c57887570986 0x2e1643b887d1562 0x14a435083991fc5)) (q (w 0x3b044464e5f8bf2 0x1b46224e5f9cbe 0x92472f8887105a 0x1041d1805905e6) (w 0x10fc1c2873b093e 0x87c182841b0876 0xae400588dd043a 0x12f449087e5056a))) (q (q (w 0xedc1f989cd0976 0x23dc48687df0986 0x1fac5c285c11562 0xec623850b14de) (w 0x11ec5378c470eae 0x397e33c8f22988b 0xeac19e8a171f95 0x12ec25e8c7d0862)) (q (w 0x8dc070800b1cbe 0x358c17f8c7302ce 0x311c2858a6f188a 0x307c29c846a81c3) (w 0x194426184bb0836 0x23bc3e0860b1562 0x22046ec890d0ea6 0x22f229cc87710fa)))))))))) (q (q (q (q (q (q (w 0x29be57490891ede 0x22d46fa85611ec5 0x29bc3a188c6988b 0x2ac42358363188a) (w 0x24343a9871111ee 0x12f420d838511de 0x127c55884c30976 0xec07085390fd6)) (q (w 0x2ba444647438a16 0x38741b18c450692 0x12f420d83a108d6 0x1c443a984c30976) (w 0x23bc4868ab111ee 0x142c29c87430fd6 0x23723a1c47b0076 0xdac77486a11dca))) (q (q (w 0x1f3c15a82b90ca2 0x2ac447b8aaf0f82 0x3b9a537c60b11de 0x8540af81691796) (w 0xe142c381b30372 0x12f415c86690c8e 0xfcc2b083210bc6 0x1f3c3c08a530986)) (q (w 0x23dc10e87110f82 0x23bc3ef8af11562 0x21ac45888b91682 0x3dac190464794de) (w 0x16242c1860f0372 0x12f420d8385183e 0x294c26183b70976 0x2ac447b85290e22)))) (q (q (q (w 0x21bc45e88ef15e2 0x170432388b5118e 0x14e453787fe8c8f 0x1d0c29c86471a16) (w 0xec623850b01c2 0x29c236453988f6 0x1d9408a83148c8f 0x19ec21f85b91c0e)) (q (w 0x130c3338a570876 0x6345188fca8e87 0x26421882a1168a 0x127c23583630e86) (w 0x191c20d83b707e6 0x12ec490841b0546 0x2e1455888f70986 0x14e448687530a16))) (q (q (w 0x11ec01d80e1188e 0x28bc6d5862a8c8f 0x21dc5b6887c8e87 0x59c1888d749173) (w 0x77402f8e59026e 0x2224537c3a307de 0x12f41a48a8910ce 0x10fc4c44a89867e)) (q (w 0x24020843b0d26 0x17c780872a95d3 0xeac1e783ef1892 0xcfc43280b315d2) (w 0x106c236846b002e 0x21ac537888c95d3 0xd8c57483491512 0x31f420d846b067e))))) (q (q (q (q (w 0xfcc1db84bb097a 0x1d4c4e68a530986 0x1d5c55888f70d7a 0x358c48687df15e2) (w 0x311c323853908f6 0x21c2070c0e10a16 0x18e4070450b9aae 0x14e650b83e881c3)) (q (w 0x225444d87e1113d 0x11ec01d883b10e6 0x220426d88248c8f 0x422457a882e8eaf) (w 0x141415b8c9b037a 0x20ee08190328fc3 0x17c4b5860b0bc5 0x6cc0f1821704be))) (q (q (w 0xc8413b821d0332 0xfcc58088dd1936 0x1f043e786bd0eae 0xadc55888f70e22) (w 0x1fac28288ef121a 0x2c03c80ff0fc2 0x316406e828d1076 0x311c01d864708f6)) (q (w 0x394c43942b781c2 0x191e23d88f48bc7 0x287400580ff2065 0xadc323847b0a66) (w 0x37cc41642b781c2 0x191e26284cb1066 0x1b439783950b11 0x2cc6d0869913f2)))) (q (q (q (w 0x2dc409b84d50172 0x226c44b88290a52 0x1d4c35e8647112a 0xedc5788a53121a) (w 0xae415a8ab111ee 0x1040808caf1242 0x38401d800b01ba 0x191e29980e11c9a)) (q (w 0x20cc4168c03105d 0x1f861db84c50996 0xcfc1a48b491105 0x225444d889711f2) (w 0xa8c15081690fc2 0x130c1f98c7d1242 0xb7c1468ab111ee 0x1f8601d8caf00f2))) (q (q (w 0x1f8429982ef144d 0x191c04a808f01fa 0x11ec15b80e1188e 0x221a323c0e118b2) (w 0x40946f984af071a 0x324c62747e1884a 0x1a543f088b110d6 0x3743fa8c17098a)) (q (w 0x44c02780411b7e 0x1d7c3a986bd01c2 0x2ac447b83b7121a 0x384a3f0c47b0c8e) (w 0x110c1d6876519aa 0xd7c235833706c2 0x1d7c3a986bd067e 0x324a41dc3b7121a)))))) (q (q (q (w 0x1d4c35e8c95098a 0x386c1db890d0ebe 0x45455887eb1076 0xa343338009021e) (w 0x11ec47b83f3056e 0x311c32380e10fc2 0xec62387eb0bc6 0xc440b345e38c8e)) (q (w 0x358c0ee8e591077 0x43c00482b70bc6 0x191c62380e10fc2 0x1f8614282a08bc7) (w 0x26ec10688b182ce 0x39241e08b2f1c6e 0x33c40058095011e 0x289c6ed8a1d0b1a))) (q (q (w 0x14cc07085e30b5a 0x178e3238c47056e 0xc543918ffd11b9 0x19ec28583630b72) (w 0x106c52b843f08d6 0x40c56d84b717ca 0x1d4c261800b00ae 0x23dc1db83f3121a)) (q (w 0x33040f748f59562 0x142c46e821d0bce 0xce420d8a7b08d6 0x1fac3d78bfb157e) (w 0x1d4c1f98c7d11ea 0x2ac448688f70986 0xadc2f18c4701c2 0x3d7c6470076))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17531416866987303042629638),(16,69521204522110359302250644),(29,136352395354240),(40,86446682442475195184496672),(45,97317249196170),(67,534854176828936409132123234440),(75,120960977551507),(95,6789226075724599992467),(98,12215058583),(99,13577312604388663763017),(111,8855306451275012636719),(112,5030607089437723988162086133571616),(125,27202970889757340920266758),(135,119859250954395),(136,1013426478418354376),(140,47189460052425859838996917693020610586),(141,1116992773347090489),(143,623989789920938291659305222299),(146,14832279698),(153,1117015865373171770),(175,222104838832168),(182,31131758528153741401669642),(203,891425031574052344718489616454),(226,32038231518424478720802822),(239,1053948427355119754),(243,1058448728716075162),(247,8744810635517526139046),(249,932341339932188810),(251,66498447071048940483936394),(278,4132304886632685076520),(288,614088989948012804407853056152),(289,131954281685166),(290,8634112159971199967296),(303,34456378341592113233592338),(304,34456525915544701768908806),(306,102816485367922),(308,1094477526070542490),(310,102266796662930),(317,869295894897696928),(319,15385107005820423782420),(347,41875712504039054611598839250500198432),(350,36269877760486248263516184),(355,1135030259722166361),(403,139104932995265),(410,216059672625224),(430,72846340956976084891861126),(459,32039412254177976394006534),(460,67797402372312750923445173886997069834),(463,1085496717511073962),(477,12550733981),(496,8892393620597305336007),(513,3542153209056389070920),(527,111225787635561995961163824),(546,921139219441970303187357696050),(549,224854087524358),(581,871585959134110364017168752672),(589,136354476007629),(607,990912328102002771),(622,1053925883809448025),(623,29017651170518961222123548),(630,121510733349021),(637,1121520016233332893),(639,139103053611165),(640,8892199937223676919961),(645,1035941176878358592),(646,284755528881373899097089769497),(668,1085484072322023622),(677,128106460790951),(683,13577366650333038239821),(686,13208413748962376736809),(688,11806479223652350337056),(689,36271648783040158756298792),(690,297139463225581012236298698758),(703,7708172342585058639872490431930394),(721,37783101318056363772248104),(723,33853944816841031007174696),(724,61147003124512628533347499552801423432),(735,73148314112430563477061792),(741,316949224232501751111798423584),(753,41210976781974787044816421551749210144),(765,1103515515208163498),(778,37783396502006285545832488),(781,36272091640008665385730100),(782,7627107077052457967525339046019156),(783,9187577559522083152025),(784,76473745663681217957617864),(789,136355885244596),(790,16443654365),(791,16645005533),(802,111830102944390724457275474),(803,41210976781965417869714408175645237280),(827,1135039063265132714),(830,3473536),(841,213856219643910),(842,1035941727305842822),(843,216055242899462),(844,218254266155014),(845,213308745809960),(846,222652312666118),(847,224851335921670),(848,224853617901608),(849,3449143),(850,3481969),(851,576514084792041504),(852,3547451),(853,38690238400125904376971338),(855,3449113),(856,1734183115005916004366),(857,3514653),(858,3121439),(862,3514655),(863,3547423),(864,216057524879400),(865,4612203994514123972650),(866,220455571390504),(867,3539072),(868,3187043),(869,106114953126063),(870,3186983),(873,3186987),(874,32038452901873012317683722),(876,38688024520596339288178702),(879,576486593645559822),(881,3547439),(883,76171477306278366437310632),(884,3186995),(887,3350835),(888,3187015),(889,2434173912501107104681488659439663),(890,16624574905800796888285198),(891,96768767647783),(892,1292563883072208918),(893,3547447),(895,8634085096041432768608),(897,3383611),(898,2744635),(902,1711436585998639196),(903,12322934004627232382990),(908,3547457),(909,576491542320398358),(910,3099395317538511470598),(911,218258695880776),(912,3285347),(913,222656742391880),(914,224306009833544),(915,3285329),(916,30830707804499984368852998),(918,6774587278111916776881606179225670),(920,9335137971074227364009),(921,3383631),(924,3481935),(925,3514703),(929,9335169526511544533203),(931,8486484144393913065499),(933,15033663521),(935,3449175),(937,3514711),(939,9298023790046486437952),(940,2842911),(943,3514715),(946,37480131907821365445066780),(948,1441220604597829680),(950,3121505),(951,36574286156395326617550880),(952,869293696008708268),(953,32438411829273),(955,563003285842886688),(956,222659225526348),(959,35063091988392191936053318),(960,3449191),(961,3481959),(968,157234122432537),(969,2973999),(971,32342381650910976496189482),(976,33853944816845430664527921),(977,37480832969660159670714408),(978,4722776355521014874182),(980,1135030266030686301),(981,38689205292379183065022486),(982,103372086810108643293003864),(983,2765621836833561022030875894231308770749382688),(984,35063092006408789468790858),(989,105563586043937),(991,12080996520),(993,7707939644315490162491626085097580),(994,1585320401054597185),(995,12322906983029065515087),(997,623996742093032377856596467912),(998,623996742093032377856596476104),(1000,70377133736044),(1001,1085489020191482032),(1002,8633913992243559088167),(1003,1008892084880678937),(1004,576514084792107088),(1005,9298244509318241452204),(1006,3121280),(1007,3440768),(1008,824258249557852310),(1009,4722884453457749278799),(1010,1053958323832209555),(1027,1035911485299933273),(1028,1116998270905163831),(1037,15975673097583686279194),(1052,1116992773347287094),(1053,139099765014685),(1054,299616249481827499662171619342),(1055,7674777890848593273003),(1056,563016481593057309),(1057,940872213068905544127873450024),(1058,70730203930502213552463978),(1059,172627285393437),(1112,6752310066280643477654),(1116,503678055741847056802576998222240935002176),(1125,105564794134577),(1126,12322934001327489499206),(1127,14832836817),(1128,113813011112078),(1129,3383583),(1130,2629919),(1131,936862535235518598),(1132,2941231),(1133,9150621011627119288416),(1134,70373106647072),(1135,1288079525166710806),(1136,708176663915671775896394014742),(1137,95668988403846),(1138,3449209),(1139,1008908577555570715),(1140,13872496542763753201752),(1141,1035947773545725979),(1142,1288061931168702486),(1143,3383424),(1144,576527280542253112),(1145,70374650331191),(1147,576514084523606048),(1148,4722884455657577693222),(1149,544999334170386520),(1150,1058466873409683663),(1151,1117024664621293736),(1152,119311240405195),(1153,977397681265098894),(1154,74962256266685568695664792),(1155,1058448728514674830),(1156,11142297321521979711530),(1157,128650578813027),(1158,3506304),(1159,2351232),(1160,19646963250823611354791942),(1161,114363102224523),(1162,8486322025257252274310),(1163,1288079525166710798),(1164,11142315338119512449038),(1165,15032918049),(1166,1094477525801844870),(1167,11437526296992653131814),(1168,70373106712608),(1169,1062978716488294539),(1170,2629947),(1171,10470228001),(1172,8154325639884241059904),(1173,1139543212648366288),(1174,1013430877135569050),(1175,3357681261970483920902),(1176,1139543212648317130),(1177,86319984803898),(1178,106115288629401),(1179,1085491219751624864),(1180,316941969902744220258340618254),(1181,55314591967526261657600136),(1182,3514721),(1183,2892097),(1184,1085473625417785504),(1185,1085491219751575712),(1186,139101174333608),(1187,102814874558598),(1188,3383643),(1189,316941969902793790644325793824),(1190,5030634339837428092361235093586081),(1191,2842939),(1192,3416379),(1193,2580767),(1194,1008911882130563130),(1195,1103505066894467201),(1196,1008926176184377434),(1197,3121499),(1198,3099395317540793450536),(1199,1013426478418354380),(1200,1139534415280070816),(1201,1013431426891784399),(1202,1139534414675706009),(1203,139103322218696),(1204,1139531116141191322),(1206,3481903),(1207,2810143),(1208,396355252263272470),(1209,2066283061724913549334),(1210,626472622208433566263493066932),(1211,4722830383871055749134),(1212,4908922549543368046539117016072206),(1213,139103053766856),(1214,1117015865104736310),(1215,2892119),(1216,3416445),(1217,9150593972441799458873),(1218,106115422953625),(1219,3579082729848245190688),(1220,213310893555784),(1221,139104060383445),(1222,842267148361449518),(1223,6937198175856854931529769729851414),(1224,1062978718233223343),(1225,4243016879570600378390),(1226,2176963526167573512214),(1227,1139543211977187537),(1228,3416411),(1229,2842967),(1230,136352327802993),(1231,2744607),(1232,138555109933185),(1233,136355549806721),(1234,136354475802753),(1235,1013423729370775712),(1236,396355252263264270),(1237,8154433759264942268552),(1238,1040432130981970062),(1239,1089997568291422291),(1240,1089990969476669504),(1241,8892344067255361183910),(1242,13208413754460270542886),(1243,1008926173768187931),(1244,932347939015483531),(1245,9150670557827942449320),(1246,869295345141883022),(1247,1035930179346415643),(1248,70370891841550),(1249,132505715417264),(1250,172634801659954),(1251,1040445877024571527),(1252,1414189110826229786),(1253,1116994424628682904),(1254,3449203),(1255,3039547),(1256,8634058125027579117706),(1257,76171219020309195453202601),(1258,563012083009585200),(1259,623996742093032377854448730280),(1260,623996742093032377855052742828),(1261,8634062630277010899082),(1262,864792845160399020),(1263,8486484158686758821927),(1264,8633913992795529773222),(1265,1135009373095297180),(1266,576527279736946744),(1267,113812742193233),(1268,70729023460506727251017897),(1269,128105185681579),(1270,1855553419583356960),(1271,101716906614956),(1272,6899915548466227757198),(1273,8633918497494601515146),(1274,17833685210871661313736710),(1275,1918659564040838266886),(1276,32340684347767820887670790),(1277,3416435),(1278,11142315338119445266446),(1279,55616786528941771532173446),(1280,9150639008432972570679),(1281,828762947891413043),(1282,936862532081139847),(1283,13651153631026661179442),(1284,8633913992245169733770),(1285,9298086821201158496334),(1286,114859759342597481028821024),(1287,1288072927291637782),(1288,138550948733084),(1289,9150639005139001606187),(1290,133053122240658),(1291,132505379938511),(1292,13208332681418425950255),(1293,37783101309053561691562010),(1294,129207784136843),(1295,1058466322848465038),(1296,8892393616199191724208),(1297,129207784038539),(1298,96718788480624496352821280),(1299,1139543212648317098),(1300,139104060407925),(1301,932356185352691847),(1302,1058448728581857422),(1303,1139544862318485724),(1304,1035925232752582790),(1305,2040035),(1306,16242204855),(1307,1859767),(1308,1139531116342493384),(1309,1117027414004408500),(1310,111834973357709642949214290),(1311,990912328639144083),(1312,3481963),(1313,139104060407989),(1314,11745468558),(1315,96218677321870),(1316,8486322025257252348046),(1317,788221204657979531),(1318,9335169527061367455956),(1319,1414193508872806426),(1320,7342811698354348181614135569932316),(1321,3416427),(1322,544988887400448032),(1323,134706416476306),(1324,1085481323139809415),(1325,927843781712404495),(1326,13355960682153647882282),(1327,70729281728438406357549225),(1328,139101174399144),(1329,1013430327178813600),(1330,1085491220020134095),(1331,69520577260741613749321862),(1332,131945757810735),(1333,131953072807985),(1334,16644833369),(1336,1139540462862172328),(1337,62126769430560),(1338,1013424279059169433),(1339,121510599164104),(1340,1080969475833340072),(1341,9150670557827942711496),(1342,1085497267669557424),(1343,136904298930380),(1344,995414828620832910),(1345,264950300866598327018450124818),(1346,123709890977992),(1347,13872528070710124806169),(1349,1914089222441615402),(1350,131957302051020),(1351,9335151511563212128460),(1352,123709286916303),(1353,1085491219147604166),(1354,106115020226720),(1355,132506252378321),(1356,123709555318944),(1357,1117016416404635800),(1358,123709823721632),(1359,9335169527061367455961),(1360,4243165518151660650518),(1361,7121285482350973894816),(1362,792729753094414482),(1363,1058466322915647686),(1364,120410617782426),(1365,157232310468633),(1366,123709622419609),(1367,563016481593032760),(1368,576514084792107040),(1369,576511335945879578),(1370,4722848418613416312911),(1371,27506161805062804009533446),(1372,157783878352922),(1373,9298276025712023183453),(1374,139104597278893),(1375,8634067138824709456076),(1376,2066283061724913516558),(1377,1441220604597829664),(1378,1080987619922960590),(1379,1135037413930541228),(1380,7505387856700126030729720984199195),(1381,1085497268139204777),(1382,13356005721448725102666),(1383,1121528813870252208),(1384,4722803375469108658198),(1385,856725236208822016331158773818),(1386,9298244509318241820880),(1387,12765709902292852490266),(1388,936862535235518631),(1389,114363102093451),(1390,1139539913509396685),(1391,1139539913509298381),(1392,1085497818096238760),(1393,136902151184556),(1394,4243161012899946897422),(1395,13577312604388730871887),(1397,396355253806825498),(1398,12987052816778052313120),(1399,70374650331158),(1400,3408000),(1401,8117553795113699328138),(1403,132504104632497),(1404,576529479565672540),(1405,1117024664016519257),(1406,1139534414675976345),(1407,9298240006267967471818),(1408,70372704010266),(1409,576493191252230170),(1410,114363102478471),(1411,106113609965617),(1412,1085481872358973600),(1413,1085491219147604103),(1414,1950088878576943126),(1415,1035942277397692616),(1416,157233854021658),(1417,130307229155533),(1418,37481017459623294560436276),(1419,13208413754460270772294),(1420,936862535235461255),(1421,1058472370229600461),(1422,8671005666267071373512),(1423,1058469622188753101),(1424,1558296054712582203),(1425,6937411063155642406598052764311628),(1426,27506124911574656590430214),(1427,3357681263619953197062),(1428,986403780672577675),(1429,170428060852274),(1430,131955691233486),(1431,8707921672962785788108),(1432,1139544861982859477),(1433,1139544312227045589),(1434,123709354016928),(1435,132506990280809),(1436,1035948324778795213),(1437,12322934004627232383050),(1438,98417969029258),(1439,1121528814205984976),(1440,68723839205408),(1441,1288079524898275357),(1442,76473708761179823500034248),(1443,1139543212782157992),(1444,8634058125577939419334),(1445,9298244509318241714380),(1446,76473524289237686672859340),(1447,224851671465990),(1448,1842129479904903178),(1449,38690238400125353480118301),(1450,3099408830539973672970),(1451,2842752),(1452,12765709907790410670109),(1453,4206335084793312657414),(1454,4206317070394803175430),(1455,1053937981860438159),(1456,576496490189815840),(1457,186368428949510),(1458,86446682307337513307734038),(1459,76473450461714700194807982),(1460,8117553751125246869526),(1461,990912328639324365),(1463,1085495618804547756),(1464,70370891874326),(1465,1508769654561849426),(1466,856689267197407851383156326406),(1467,38690238436157450175053856),(1468,68727262158939),(1469,986399382491603083),(1470,8486439136441965019275),(1471,579425459663903088503338655944),(1472,70730646931628794983317704),(1473,114852675792885822756905011),(1475,9298240006267967611082),(1476,1540284404378034201),(1477,3357685767219580559378),(1478,544988887132012576),(1479,198463056855046),(1480,1544798451580813394),(1481,76473450479738995181469900),(1482,34760602292582301121052751),(1483,114856808282398597606768730),(1484,1058466873409667279),(1485,534850550051423518200377278598),(1486,1139534415481405600),(1487,32947139645564275264667654),(1488,103371644061172647422713878),(1489,563012083009781840),(1490,12416549032),(1491,30830486416546749686562822),(1492,76473745650166570851860680),(1493,120960977616923),(1494,120960977551387),(1495,9335174027361318961352),(1496,76171182131347190535807180),(1497,1558314196654506013),(1498,1062978719844114637),(1499,7383693401798483610300883088785451),(1500,25390357139784014084825098),(1501,508960090381549647),(1502,114852565094406983399596124),(1503,67133519155187911042231414372339908647),(1504,132506990485703),(1505,132506990485680),(1506,12619077197076688879623),(1507,1504253408134668358),(1508,123624987840968476690931730),(1510,130305953980587),(1511,1378133375638200343),(1512,222108463186019),(1513,1085496717980950733),(1514,1085473625417875616),(1515,1630361895557636173),(1516,83571004416057),(1517,1058466873409495179),(1518,30829305680793252013359110),(1519,76473192009122789901680778),(1520,8929066404872709161106),(1521,9335137988668561154249),(1522,1089992070801293514),(1523,1090000317541212365),(1524,1085491220020101280),(1525,11806479223655571660841),(1526,1540287703315791951),(1527,114852675792889121291837497),(1528,940931148534689195368192213057),(1529,13577366650333038387277),(1530,121510599188622),(1531,9298244509318174744777),(1532,73148646149313139567640714),(1533,73148646153823889913397452),(1534,626470808782878213465190285513),(1535,16980074664),(1536,75263786704774878870053000),(1538,1139544862318362829),(1539,120960977551443),(1540,188024206442515),(1541,1085496717980852429),(1542,136903761952921),(1543,1121502421899804825),(1544,8892389116998885998797),(1545,136901614207129),(1546,284744042610167870445854998534),(1548,986391133134340230),(1549,32039854976035745423245318),(1550,17531343052985563827470346),(1551,576524531696156754),(1552,1612416766616059942),(1553,6789226075724600008847),(1554,9335137998015416770772),(1555,842273747645841542),(1556,842273747646120104),(1557,12618090917005437370447),(1558,1288059731944095769),(1559,130306826453197),(1560,12953387165),(1561,986403230916870298),(1562,76171255940846431783051471),(1563,1035947225267167434),(1564,1058466323519676623),(1565,1089994819580321997),(1566,921139219441970303187357958226),(1567,1139547611365736648),(1568,1103511116020621519),(1569,1089992070801252557),(1571,9150666050926625685601),(1572,103375185313602399072010312),(1573,76473708765686172778922184),(1574,71031291808897980798419078),(1576,16980123816),(1577,1842034374364004401),(1578,1058470171944280203),(1579,157233854021646),(1580,120409073868934),(1581,109415461452963107158966287),(1582,121510599155912),(1583,8855486620551492485288),(1584,1094495119531794579),(1585,1085495067505434827),(1586,5111783787106199810167835981381839),(1587,1139543212648243404),(1588,1288079525166899232),(1589,9298244509318241714379),(1590,1085497268072095913),(1591,1094477525197996179),(1592,990912328639144115),(1594,2877899250978160459782),(1595,2877899253727140896778),(1596,2596455474971368998528150712025120),(1597,13355924648406880313355),(1598,9335169527061703000269),(1599,130306356682952),(1600,9335151511563212128465),(1601,936862535436583047),(1602,1540294300586934294),(1603,1540294300586934342),(1604,1116994972370542650),(1605,3394610777814538207258),(1606,9187568543526937108682),(1607,106114751733806),(1608,168780672630856),(1611,1139547610023592096),(1612,2974031),(1613,70372703944730),(1614,8892375600151817486536),(1615,70729023428980979902242951),(1616,1121520016837714127),(1617,205060126621702),(1618,9335137992516986142927),(1619,76473745654662473696542925),(1620,8043645193034236928064),(1621,1085491220019675289),(1622,1117024664621220017),(1624,136902151200953),(1625,6899901992032109551670),(1626,1747432393037717551),(1627,927847082864787489),(1628,123709890822301),(1629,1819489987075645487),(1630,102816485294234),(1631,1049465718582927530),(1633,8892380109248801398926),(1634,932356186829086859),(1635,119861331779730),(1636,32039412254177976394047494),(1637,896312544523829383),(1638,9187564045425740357849),(1639,120411087610010),(1640,74962403881183749829214386),(1641,74961702841851407391522968),(1643,3357703783267290365978),(1644,8670987648019868237962),(1645,28723388481),(1646,1049453076279804103),(1647,1049465169229701254),(1648,1040428282691272873),(1649,12953542824),(1650,132506990543021),(1651,1288079523354746894),(1652,1139531116342476954),(1653,1896072624640639014),(1654,1085481323207401670),(1655,15089918566044998656040),(1656,9150670557827942441133),(1657,1135012671227527324),(1658,1135012671227568284),(1659,14020102025498824892461),(1660,8929066404873044705419),(1661,70729023460506175280332935),(1662,32644945066125572801159182),(1663,986402131404865678),(1664,13651113095329869160503),(1665,164380478373928),(1666,1878064824006098994),(1667,576487143736950822),(1668,11437499272096421175334),(1670,65288783458239153595138196),(1671,73148092670419289255329931),(1672,17833574512392270791196678),(1673,133055739748498),(1674,8486511180284925698087),(1675,9335146996416699236506),(1676,9298244509316563935374),(1677,1414162722278776874),(1678,1013428677307007133),(1679,13355960682703672369194),(1680,9335092956520846581959),(1681,1139531116342124698),(1682,9187491979584358441120),(1683,8634058074443668545626),(1684,128108541304966),(1685,1035933474257379361),(1686,6863017558367844614290),(1687,126458401448070),(1688,13651113095330943262770),(1689,1121528814205796553),(1690,129207784546474),(1691,13824811023),(1692,1504258905759932430),(1693,576504186167099414),(1694,76170370280882236046180384),(1695,188022394601527),(1696,927843788289327131),(1697,1080966175620202523),(1698,1008892084880891931),(1699,106390195055573522660458525),(1700,1085496717980573866),(1701,15033958433),(1702,252231819058216974),(1703,12322934001327489499150),(1704,7600923311624432263215),(1705,927847080649941007),(1706,17531121683048928624328710),(1708,8670951612624236003466),(1709,101716571013289),(1710,101716571029674),(1711,121510666330258),(1712,6862977020473640075402),(1713,9335169526511208620205),(1714,1139539913509036205),(1715,98967791927438),(1716,1135026963334570077),(1717,1116993321492553761),(1718,102815948431406),(1719,856725237389638869256136818714),(1720,1085495068646342832),(1721,702645111263797276),(1723,1139543212648366256),(1724,12322906976431257542726),(1725,9298248997517256466510),(1726,138554706436213),(1727,1139543212648317101),(1728,73146911988722732079726738),(1729,927841585709244470),(1730,8486321992267675230262),(1731,106115422888111),(1732,833262699832221838),(1733,71032730812578761746538634),(1734,1058470170803527855),(1735,74962403921718345498804402),(1736,1135028616763613340),(1737,9298172442926029996188),(1738,1121502421899878560),(1739,623994626140594960057253593254),(1740,96768768532615),(1741,1085466478122492072),(1742,132503232192687),(1743,1085496717980590253),(1744,2596388615025281502228171704098826),(1745,12987016787981905813536),(1746,15717659162145441464860687),(1747,1053944579802652841),(1748,13577348635934797389872),(1749,1139543212648267957),(1750,136905372786861),(1751,914332989407846546),(1752,1085491220020134100),(1753,9335151512112900833489),(1754,2810159),(1755,12765628834750780792858),(1756,990912328639144093),(1757,1117024664621359272),(1758,13355929156955920621615),(1760,1058466322915647630),(1761,990912328101871750),(1762,9150670554525783662760),(1763,9335169515515353694236),(1764,136354475475033),(1765,13651108587333000847410),(1766,599233709292125306170753269963),(1767,9298212923638247186507),(1768,316950433453541336762848837711),(1769,1053965468308422745),(1770,1089994265327452249),(1771,96768768655499),(1773,9335137998015013798062),(1774,1085491218744606873),(1775,1085491219280551951),(1776,128104850071694),(1777,8634058125027780444298),(1778,9298280541963685331113),(1779,8855364996965891448886),(1780,837769596718465051),(1781,1013430323420307610),(1782,109962438303881),(1783,927841582420713487),(1784,12215058455),(1787,1121528814205788361),(1788,1711436585461702748),(1789,68727597858924),(1790,562985691509047338),(1791,1080994218401956011),(1792,128657693171867),(1793,1135030261869674529),(1794,102265051635847),(1796,120406858768467),(1797,13208386729564038815782),(1798,1058466322848104590),(1799,130305752514731),(1800,1049465170437791912),(1802,343044673616602386927390417769985681703068),(1803,96768767614991),(1804,224308023345251),(1805,614091105900292572028834799814),(1806,1135033563760001095),(1807,1085491220087267537),(1808,7600851288121161146502),(1809,117580801586356887660675078),(1810,74962293209700666021634215),(1811,837770698042761351),(1812,579425459663898580501503492230),(1813,8486434613047034208390),(1814,76473708761179823164465352),(1815,96768432914478),(1816,792729752087707787),(1817,9298276032309361516649),(1818,9150598484838728335512),(1820,1058466873409658961),(1821,8707921672960638042284),(1822,14462490573459618586630),(1823,9335174030110903369933),(1824,1711436585662947419),(1825,936862533691826311),(1826,1058466322848489614),(1827,9298240006267967209642),(1829,9150639029324163661929),(1831,131954280636463),(1832,103371422700243763445039126),(1834,12765628834200420999194),(1835,13355924648408021327914),(1836,1085468127255675049),(1837,981870491076845706),(1838,1058442681200779430),(1839,1139543211708735664),(1840,8707921672962181816463),(1841,72846488553454369823391887),(1842,69520023853914703256576147),(1843,7505115550093248009750285254524978),(1845,9150404784419448447030),(1846,8486515703133456908449),(1847,500184299868763656465291255862),(1848,7600846781223066001546),(1849,224852074258438),(1850,990912328102273181),(1851,1058466323049701515),(1852,6899906535768945041562),(1853,279803768429039432424491483185),(1855,6789226075724599910535),(1856,9298240006267967250602),(1857,120410617364555),(1858,68727597850716),(1859,316950433453550340663233151008),(1860,8892393616749014556841),(1861,1040437628540108969),(1862,8670987643069649772678),(1863,8080516174183870578843),(1864,1013428676367556761),(1865,7626495532557135621407211329585192),(1866,1013416031379914905),(1867,1013416030842986649),(1868,75264561540101164989087905),(1869,11437499272096421175318),(1870,576504187979350030),(1872,837755298705260571),(1873,8486430115490425069607),(1874,102261762416683),(1875,126447528566823),(1876,126456051392551),(1877,119857236893723),(1878,10552519480646496944142),(1879,1288129559186898958),(1880,128655343083563),(1881,8486484121854260568154),(1882,8265123242997524987979),(1883,102264782405655),(1884,15032655897),(1885,28110587830386968389304326),(1886,6510092344),(1887,1504245711217672239),(1889,170428060852262),(1890,1288061932712206361),(1891,11806492730053185888288),(1892,1441222253865263129),(1893,11437247068317056942099),(1894,1819518574713471015),(1895,1008919572671488015),(1896,129666223386726824151810070),(1897,100953940049925979601756174),(1898,815243352513650838),(1899,136355549028417),(1900,109412398870107956040917039),(1901,1013431426757140633),(1902,1035911484024561697),(1903,544971292731113504),(1904,1117027412326547608),(1905,792729753027199111),(1907,1824026575072108616),(1908,1837537373954220104),(1910,222109000056931),(1911,7708226811946787259666526789640240),(1912,1094495670428459155),(1913,1914089222441812010),(1914,1058466873409659027),(1915,309521583996843517607345029160),(1917,932345739992227975),(1919,1058466322915647623),(1921,213858971246598),(1922,8892389113150192607367),(1923,1085496716705767594),(1925,96768768655375),(1926,1013430325634900122),(1927,1035951624051876045),(1928,8302021235300837630105),(1929,792729753094307879),(1930,265735469504053262),(1931,1751930493160538122),(1932,1013429227197423769),(1933,128104380047494),(1934,9335137998015349260457),(1938,1049465169229701263),(1939,76473708765680674817704089),(1940,1013430876934668495),(1941,12765583798204147130397),(1942,1121528813467541680),(1943,1121528813467697312),(1945,1292596318933803034),(1946,9335174003719201489056),(1947,891425031574052344718489354278),(1948,1085489020795486384),(1949,767614100285683728870908674075),(1950,2029376059480614297610),(1951,2176950012070290743302),(1952,4549855657513092737182362124116101405744381958),(1953,213858702778378),(1955,576519580135342127),(1956,9187564039926302974112),(1957,1121520016233693344),(1958,9187491980133442781341),(1959,9335174032310597722319),(1960,61479310120983581885907971940762877992),(1961,222654258888719),(1962,11142099159290017587238),(1963,1139543212648169648),(1964,1918673077040220094479),(1965,1085495068646301872),(1966,1139534415280013472),(1967,1842015682263474191),(1968,8670987648569691422859),(1970,1414189110826254383),(1974,576519582752784426),(1975,4722884455657577725994),(1976,1010267275345448851108805279782),(1977,33853944816841031007215656),(1978,33853944816850376856051752),(1979,563012080190742560),(1980,1013430876397731993),(1981,10551947481162623344672),(1982,2398310943704054120463),(1983,1085495617529675945),(1986,9150404801458388541468),(1987,13651153631026661253170),(1988,76169411027718040785748122),(1989,932341891634348167),(1990,129205167022126),(1991,96768164479022),(1992,3288653839),(1993,13577884572536791695408),(1994,1490967),(1995,138553095626845),(1996,96768433111086),(1997,252231819058216986),(1998,932341341543014539),(1999,14314966166514163875880),(2000,11610996782),(2001,27203745788116975902408719),(2003,932341341542989959),(2004,10469728283),(2005,157239759790112),(2006,1288149350664822816),(2009,131955220553809),(2010,106114953125934),(2012,1824007880018452495),(2013,1080987064529297504),(2014,4722803382617142419488),(2015,576522881690370096),(2016,15033958529),(2017,136343804387383),(2019,10552519480646496944150),(2020,136351656190009),(2022,1080983767806246939),(2023,200662080110598),(2024,25390246441301327309316143),(2025,1837521980522823709),(2026,14315218390085811142728),(2028,576510784042172438),(2029,15033442369),(2031,4612095881731566329888),(2032,19647221518752543628550150),(2035,119858981978135),(2036,27506161791550352840015878),(2037,1932094270068727822),(2038,1558304301049856011),(2039,4722803382066446860314),(2040,139100771680424),(2041,157242376847374),(2042,76169041687463665823301664),(2043,12482994203),(2044,837769592356388891),(2045,4722803382065238900765),(2047,198465539989514),(2048,19647073944799953952104458),(2049,576523978181894170),(2050,100615582834826),(2051,1612345298024783910),(2053,9298240005716868702286),(2054,9150512902143969075257),(2055,15089729417609965043752),(2057,13651108582384392953911),(2058,53330676416541),(2059,2039922),(2060,1135039612953886896),(2062,864759302471499804),(2063,34759679815749979865169926),(2065,108203104088588605979025455),(2067,1288061931168702478),(2068,8634085101539662078048),(2069,869297544232173721),(2071,10469777441),(2072,94909827478753528008081455),(2074,138554572284001),(2076,86447494243346117275418638),(2077,10469466139),(2078,62266542601580736218923030),(2079,1288061931168702489),(2080,109412029912708484048576559),(2081,106115422912680),(2082,105563317608481),(2083,10201341985),(2084,1245207),(2086,85772108308513),(2087,9335137998015349399721),(2088,1117012566838542363),(2089,16980123706),(2091,16644243545),(2092,86445796998759657125822496),(2094,9298239962829606887517),(2095,1134990677303369817),(2096,72846488427326089379152024),(2098,1085473625350676640),(2099,71032730817082911062605962),(2100,12482486299),(2101,986402131403825167),(2104,4243161012901758894102),(2105,1058472371437559947),(2106,71032878422567296609763502),(2107,623995230898868868974619549850),(2108,139104597409885),(2109,4722875442959758254112),(2110,1135026965348057115),(2111,1288149344155074582),(2112,14630215707),(2113,14631256091),(2114,1288149352677900310),(2116,9298212957725321977899),(2122,1058470170803527819),(2123,4722911480553876947000),(2124,76171219020334484220641449),(2125,9298244509318174482601),(2126,14905478146905801613352),(2128,981886977240703003),(2129,981886983817609243),(2130,1035937327380496551)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573931,get4 s2573931 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573931 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21f443c81bd1edd 0x179a47ac87710ba 0x399415081a51462 0x2484151808f012a) (w 0x3682047c7eb11ea 0x2da409b84d50382 0x21f443c88251ede 0x1af4261887710ba)) (q (w 0x2ac447b83b7121a 0x85c10e88dc91eb 0x29be02f813692d7 0x358c0ee88f512d6) (w 0x25c1c2808f03f6 0x23dc26186bd07e6 0x2407f8ab1121a 0x311c07080dd0f5e))) (q (q (w 0x191c01d82b70bc6 0x15c0278694811f 0x2174820887c8f5f 0x23a47ac87910ee) (w 0x3fc18a408f88f6 0x33c4259800b1b56 0x16b46ed8a1d0b1a 0xadc32385e3011e)) (q (w 0x384623803b0a66 0xf8c1d4408f8c72 0x3fe0a787e681c3 0x2004047cd6b011d) (w 0xade214901e829f 0x29fa259c38514b9 0x69c12345e38736 0x13a40aa85208c8f)))) (q (q (q (w 0xe84177859292d7 0x61c0398a089513 0x2bd61338bde95d3 0x2da600481091a1d) (w 0x2f925b6c1691bad 0x31aa5c2c33b0786 0x30dc1d087cb06fa 0x300e0e8823e9797)) (q (w 0x35044e489530261 0x2b6c25e413190be 0x2b6e6e189c98746 0x2da24e7c9cf149d) (w 0xd5c0054b698746 0x101c5a68a90982f 0x5cc48f4b4d881e 0x225c50d8860923f))) (q (q (w 0x3116542851c9437 0x313e19d842f157d 0x1fa2639c481101d 0x6a401c414b8296) (w 0x161a01cc5e70706 0x7ac6014c938b2e 0x17942c785df0356 0x32566fc88569807)) (q (w 0xeaa657c1cf1229 0x272c4f14cc1877e 0x2a1462749e3865e 0x36414380a299ab) (w 0xf1c2c640a381a6 0x52e0a587e681a7 0x212a143c67f1005 0x2e5c44b43c79012))))) (q (q (q (q (w 0x2e5e15888169013 0x12aa685c1410fd1 0x343e46f875901ea 0x355e8238eb91025) (w 0x21e265bccb71109 0x21ca6b5c8a30292 0x4fc4064d758292 0x3ac6454da1904a)) (q (w 0x1faa6dfc38d1917 0x3fc3fb4dc38466 0x376611e8d9481ff 0x2fba6f9c7591b6d) (w 0x2bc45588ebd1302 0x1b7e0b986de97df 0x1f4a6bacd751125 0x1a0c3fb47d3878a))) (q (q (w 0xf141e58a7a9beb 0x11241fc861a878b 0x37e44ad8db68893 0x256e0aa84fa8c37) (w 0x2292703c0ab1041 0x8d46ca4e13a052 0x220c1fe88989c6f 0x9ee169827a9c93)) (q (w 0xc1c1858e4d82ce 0x2b32732c1511ca7 0x1a2c4474e69871a 0x1a2c4394e7d90e2) (w 0x3b5c43d4e9f913a 0x504415499d933a 0x4d23ddc7bb10ea 0x16b45e146f98df2)))) (q (q (q (w 0x3b06113831e9d73 0x3b5e346869110f5 0x1aa43fd81bd05d1 0x1a1c44c4ee58ec2) (w 0x1a1c4004eeb913a 0x18d44274ef98ffa 0x381e70388049dfb 0x200a0a5c14b1b41)) (q (w 0x209a6d0c7f10d0a 0x1a043fe4f019766 0x21dc36f884a9e13 0x58484c4f1f9aa6) (w 0x37ce6f981369e43 0x22aa791c2371dc5 0x2ac3f34e139c26 0x22bc0b988569e63))) (q (q (w 0x40d47dd88aa9e8b 0x1fc434588009ec7 0x3da6058869e9ecf 0x24d27b5c1491151) (w 0x15bc2ef4f818616 0x35ee6bd888e9f07 0x2d627d2cfeb1219 0xc9c4634faf96ae)) (q (w 0x3ec63468683117e 0x179458783c316fd 0x196c33d4fb7881e 0x101c587851d0786) (w 0x1a0446389671752 0xf045324fbb917e 0x2df463583ad0cba 0x3eec193840f161e)))))) (q (q (q (q (q (w 0x29fa7d8cfb1114e 0x103c4b38a65194e 0x1a1445388bf118e 0x3ec443e86910d1e) (w 0x29fc32e8c629f63 0x2cfc5874c63881e 0x25c605689709f77 0x178e20785e3186d)) (q (w 0x1bd27e2c2390fd5 0x5a47c746f582e6 0x150402f8ddf1f97 0xfcc39c87831a72) (w 0x25bc2384fd78692 0x3f8e1a484709fbb 0x3f96013801b0705 0x22226a6cd4d10a5))) (q (q (w 0x2a1479741318262 0xcac7968a849fd7 0x1cf435f81389ffb 0x34dc3f983db0e7b) (w 0x12dc1c286351be2 0x59c2b7866508a6 0x1d44238500985ee 0x1dca808cfd70692)) (q (w 0x20b443288ad037a 0x4c60989011102a 0x178455f85530836 0xc5c0f681f91a92) (w 0x18cc51983272012 0xcec31a8df10656 0x36c428e83f31a6e 0x4f40aa81571ffa)))) (q (q (q (w 0x106c71d8130a013 0x199423085530bae 0x594314828905ea 0x28cc0fd8d372012) (w 0xcac0aa813d0c66 0x36c431a81571be2 0x34e2098cffd0a3a 0x106c808473d8e7a)) (q (w 0xa2433284610aa6 0x17c52281670c52 0x5541938a110e7a 0x1fac3fc83f31b62) (w 0x37c47fe851d0262 0x18cc09e832b02ae 0x2f6c73850098c6a 0x15bc6f28d97145a))) (q (q (w 0x2f6e19382f719c6 0x350442f8f3320b1 0x1fac5ed9009109a 0x55409e86350262) (w 0x405c7fe832b02ae 0x1992098cffd14ca 0x3cbc291862d0bba 0x405c2f58131065e)) (q (w 0x2f6e2498fea8263 0x145c2ef8b8514fd 0x4c432e8bdb0a36 0x63a098d0170bd6) (w 0xca40984bdb804a 0x3cbc4a18a849b2f 0x4c609886611b2e 0x63c6eb80770431))))) (q (q (q (q (w 0x219412b8d4c8cc3 0x1dcc42f4d4d90a6 0x20b26cbc827101e 0x327a3b9c8650ee6) (w 0x9410b81ed19c6 0xc9c6f28633031e 0x7b467181dc9ce3 0x37947388dd7042a)) (q (w 0x175c5974dd7864e 0x1dcc40a4e718822 0x3fae7558f148ee7 0x39435b89990955) (w 0x208c4248b43084a 0x14742618feb10c2 0x405c32e8df11ce2 0x2c3a738c13d0366))) (q (q (w 0x3fae20790610b16 0x21827fecccd0cc9 0x10944148811207e 0x1e1435f875308e2) (w 0x8640b485410f0e 0xd242a98e7100be 0x1dcc7f58d971ffa 0x55c18b828b1be2)) (q (w 0xc9c197813d02aa 0x6cc31985331e5a 0x17ac0988dd703a2 0x288c6c54541a02e) (w 0x63c66f8a111eb6 0x55410a8217004a 0xc9c571832f0a82 0x4c46eb86330a66)))) (q (q (q (w 0x85a2a0d0170bd6 0x17843c2c2151e4a 0x375c2a085b10396 0x109478045418c66) (w 0x22522d8c8911106 0x293c77e47879a72 0x204481f86b712a2 0x55c80b8eab1052)) (q (w 0x365e098813d02aa 0x375e09a88df1d41 0x38741a48bb31059 0x12a25d9c4250b62) (w 0x299454984c3070a 0x11c4239833f1766 0x1ae44cc874f190a 0x10943198dd70d6e))) (q (q (w 0x55480b8131064e 0x365c4304e71827a 0x18d46f84d978262 0x365e0ab8d971ce2) (w 0x1ce410583dd1d45 0x2ecc44a4e7192da 0x266439c8e711a72 0x1ac435b86bb1d46)) (q (w 0x246c046b18272 0x1ac40d98cd9143a 0x3d6c2f38d3707e6 0xbd40b3856f1bca) (w 0xc9c0aa813d0656 0x365c31a8df10262 0x28cc0ab90170bd6 0x1fac6cb82f70c66))))))) (q (q (q (q (q (q (w 0x1ac411c85408d63 0x3c2440145418c6a 0x121424487248d63 0xc9449f8512890b) (w 0x2ece2088e3e8913 0x1e9c28883bd0ba5 0xf721ffc3ff0ed6 0x131c2884cd980da)) (q (w 0x130c6fc4d8187ea 0x38fe0828e789b2f 0x39c600280090185 0x39e622180830e39) (w 0xc8a672c5b919c9 0xa9418f4ea18e32 0x6d40dd869d02be 0x824103816b02e2))) (q (q (w 0x59a77ec7190dc6 0x11ec3ec4f01835a 0x243c09d47d98d12 0x1c643e78bf09e13) (w 0x1a145f8c6c711de 0x38c60048e309e4b 0x382796c1bd1605 0xdc455340e1877e)) (q (w 0x61c4834feb86ee 0x402664288729ffb 0x4046083809313b5 0x220280dc08f10fd) (w 0x1274589501f8c16 0x40961a7871ca043 0x29621b80a50135 0x2aca21bc60b150d)))) (q (q (q (w 0x1d646164a87884a 0x40a612b8f9a985b 0x1044608856b1689 0x30925a2c3370676) (w 0x1d4c6434c119efe 0x3d4072901c984b 0x40b61f983d6a03b 0x59a819c425095d)) (q (w 0x3402521ca4319ca 0x14a445d49cf939e 0x40d611b87ea9a03 0x26a23acc759095d) (w 0x2a4c1f6833f00be 0x40fe7e785aaa06f 0x11c2820c3c10751 0x1a3c43a4db59b6a))) (q (q (w 0x212a823ced7114a 0x21dc43c887d0de6 0x3682379c7eb1fb6 0x1a2c42e504b97fe) (w 0x1a2c462505590da 0x20fc0ed505b90fa 0x20fe0f58913075a 0x368427a84f912be)) (q (w 0x19940d38ba492bf 0x7ac2ee8a170c4a 0x16dc1e08fbaa0c3 0x411c830883f066e) (w 0x30124afcda112be 0x411c2db85df0cb2 0x20fe6d0851d107e 0x19927ddd0611b41))))) (q (q (q (q (w 0x83c6f081a7187e 0x90c123840b080e 0x257c41f8fbb208e 0x90e7b38da103d6) (w 0x101c19e84f51751 0x20fe6d090470816 0x77400280711c55 0x15bc82541d983b2)) (q (w 0x14715495f8bc2 0x21da5afc1db16be 0x374a715c8a10d22 0x3ec268fcc851a3e) (w 0x294c3a78d1f0c62 0x17c09c86b70d72 0xb6434a8d4b1be2 0x18d41d686651456))) (q (q (w 0x26e40b385950bae 0x7645af82ff12be 0x18943198e2b03da 0x10342048959142e) (w 0x3d9c6d0883f081e 0x2c3a41fc2430366 0x244c2db856d075a 0x2d7e56785e50bce)) (q (w 0x22fe45f868f10f9 0x7b40b382d902b1 0x148c7b38665050a 0x3684823851d09fa) (w 0x3ec621289289a3f 0x3ec434784251131 0x3ec676b8da10cce 0x65c2388015171d)))) (q (q (q (w 0xe4c3c187530a86 0x17cc3cb87b30f6a 0x226445b88af0a52 0x1ecc2e18ef28727) (w 0x21dc29485f30efe 0x3ec41c9868f10f2 0x18c445f8d1f0c12 0x34a4005836100f2)) (q (w 0xeb419f8b05161e 0x6cc31f89131692 0x411c28e84f90986 0x3d9c121883f16be) (w 0x34845a443939b42 0x147427c83930b87 0x90c41f8b5f208e 0x343a121cf671b42))) (q (q (w 0x217442583938176 0x130c6d086671252 0x21a41c988568f2f 0x7443cb868f1132) (w 0xe4e09e84c31dae 0x81437086bd1685 0x24a4425879782e6 0x3b5c3338877104a)) (q (w 0x4f46d0904709fa 0x22bc3cb88568f6b 0x1ed434788991062 0x3ec41c987eb1c9e) (w 0x18cc31a8631117e 0x147429184fd027a 0x90c0d98f671b42 0x29ac3cb4393a08e)))))) (q (q (q (q (q (w 0x19923cbc13d0fd6 0xc540b1828518be 0x215c457879703a2 0x6cc7b386350c66) (w 0x1e5e347883103da 0x21a407a82ab2051 0x215c0a983051032 0x4f434788990f2e)) (q (w 0x18d433d858b12c2 0x90c27a8631117e 0x101c19e8da10c4a 0x3d9c1c990470816) (w 0x2c444a982e28f2f 0x199c499825701ea 0x232a3dac13d1b42 0x58c2e8831503a2))) (q (q (w 0x1aec2a985770d4a 0x5646098b430cca 0x209443d8633027a 0x22fc31a884b0f6a) (w 0x17460d981ed0c62 0x1a960b182471455 0x16543cb85d110e5 0x189427a89610cf6)) (q (w 0xfcc2058407067a 0x90c7b390470726 0x322c4aa43939b42 0x304c332856f2096) (w 0x1d6c3a78b89101a 0x21f41c284250952 0x28cc318884b0b1a 0x259c41288750c6a)))) (q (q (q (w 0x7b451784c309fe 0x17466d085ad0366 0x285c19e8b3f1635 0x21cc2e886250eb7) (w 0x17466d085ad1bee 0x257a3adcdf70eb5 0x322c4aa8c031f76 0x2564519858d070a)) (q (w 0x130c27f89671056 0x6cc3ad8625145e 0x3d9c2e886911bee 0x90c6d083930b5a) (w 0x228c34888788487 0x21f4814884a8727 0x229c81488508ba3 0x14322e8c5d10d22))) (q (q (w 0x212c406904d0996 0xc147ed8875104a 0x1fc42078fda8a1b 0x15bc0d385e68f2f) (w 0x16dc2b68b808f6b 0x3d5c2f28acf0bce 0x36846728ba4907f 0x3d9c3cb87b5117f)) (q (w 0x14a434888a69197 0x38ac2c288f51227 0x23d64aa8393037a 0x24ce42886911095) (w 0x36842ec86750cc9 0x290e5218da092bf 0x2df451383ad0782 0x177c58785330ade))))) (q (q (q (q (w 0x18c44af8df7167e 0x36843cb883f1196 0x21a2121c2431ece 0x1a3c3fe479784ae) (w 0x90e3f882431197 0x2d0a567c9531621 0xc5258dc0e50eb2 0x47400581d70d4a)) (q (w 0x12f404b85931512 0x2ebc83983a10b6a 0x147c787840b1752 0x368482384e70a3a) (w 0x3d9c1218a330c66 0x9e467787bc83af 0x17cc61e85f90b0a 0x1d3c2368dd50a52))) (q (q (w 0x1adc35c8a5313f6 0x352c6f887eb026a 0x368433382ef1d1e 0x369c379431581ba) (w 0xc52352c2a312aa 0x368451c8c330836 0x12d40508460862b 0x10c450a40a1820e)) (q (w 0x8640508ce913e6 0xc145b4831507c6 0x64416c81a10d4a 0x176c332828502ce) (w 0x18c431a863f0bae 0x10fc3198e2b0b82 0xce45d78595157a 0x189451783930676)))) (q (q (q (w 0x90c0eb8ca51ece 0x1ed433240a19b42 0x37c423843158ade 0x1bce1f7833f0d4b) (w 0x17c3decd4b1d5d 0x32947b386350de6 0x2a266d0824303ae 0xfbc011815d01a9)) (q (w 0x1afc3a78a890042 0x2c47a879b0f2a 0x1e1420d84310fd6 0xc442ec81d908c2) (w 0x59c33282ff0512 0x2844e48315117e 0x2ebc55e8a2f0b2a 0x18d419c833b0c4a))) (q (q (w 0x32947b386310c66 0x2866d0824303ae 0x255c168c2d10cc9 0x59c3da8d0c917f) (w 0x160a3dac5e7117e 0x29044fd88b91226 0xf9c37987510e9a 0x1c04987b50072)) (q (w 0x12ec20d843b011a 0x285c3198e2b0c6a 0x15b41d08393070a 0xcf46fb85b90b2a) (w 0x2843188be50736 0x36847b38243194a 0xa8c2e8403983ae 0x28fc4aa8d4b12be)))))))) (q (q (q (q (q (q (q (w 0x1a4443e408d81ba 0x3f9452c45d1914e 0xe425a808d0016 0xcf46fb856d0bce) (w 0x2f9450b839b0746 0x3d9c31886350142 0x368412181d7194a 0x3d9c33c8df68073)) (q (w 0x3684121803912f6 0x124c823403983ae 0x564290408d933a 0x12546d084e706ee) (w 0x1a2c43c40a18072 0xc1482a41d79176 0x8746d087eb19fa 0x8dc41d424380be))) (q (q (w 0x124c05081d70486 0x165419c89031386 0x16e41c28371154e 0x36841bb837d0bbe) (w 0x1ef2050c039011a 0x14a42c1879b0d7e 0x16542e886331c56 0x2a9c1c9838500be)) (q (w 0x12641b883391206 0x177c05089a50c6a 0xe41be808d06ee 0x2f8c05089a50c62) (w 0xce41b8808d0a72 0x1faa046c0391b42 0x37c409a40a1954a 0x33a406e86351a96)))) (q (q (q (w 0x36842278c0d091a 0xe4046839b067a 0x14a431885d08487 0x90c35b8a530b06) (w 0x123431983931c56 0x262c2ca83a1070a 0xe4046839b067a 0x4740ac42439b42)) (q (w 0x26942078521155a 0x113c674897b0486 0x23401c839b067a 0x86c3f542439b42) (w 0x267453f90468933 0x90e01c839b0486 0x139c246863117c9 0x368401c899d208e))) (q (q (w 0x188421d45398486 0x25ec51c8097089e 0x90c6d0808d0072 0x2c2c56d46218a72) (w 0x18844d2840f09ce 0x90e6d082430a72 0x26a440e868b1019 0x11cc0388b67155a)) (q (w 0x148409e805f0072 0x103c0468da112ce 0x26a440e4539934a 0x4f402f8473091e) (w 0x16c2f246218d16 0x12742db83cd02a6 0x203202dc967067a 0x16c24786211352))))) (q (q (q (q (w 0x2c3c01c84730a72 0xfb402f8a93067e 0x36844b38521027a 0x16e4d2840f011a) (w 0x12345878bb30679 0x18cc58743cd881e 0x328a29cc08d00b6 0x3dc07c8621802e)) (q (w 0xb9c6428c87187a 0x1e54354874f139a 0x255447a81bd0f36 0x14a42128da10cce) (w 0x143471583930ba2 0xfcc01c84731b42 0x3de12189590ba2 0x37c43de896f08d9))) (q (q (w 0x1fac515869500be 0x262c2ca85db01ee 0x319c31f84730c6a 0x285c21f8409181a) (w 0x174421285390c66 0x23402d83cd12b2 0x18c41218da10072 0x444823405b80b6)) (q (w 0x411c046848d186e 0x18cc02d899d0072 0x411a02dc05b133a 0x319c19e899d091a) (w 0x23401c8da1073a 0x38b45bf40f780b6 0x26944ce840f01ee 0x16c121808d1b42)))) (q (q (q (w 0x44463180388223 0x1fc434787fd00b6 0x30f40548620873b 0x1d3c4e68c85190e) (w 0x16544c540a9884a 0x14a405487950b06 0x204c02086310ba2 0x102421f8491075a)) (q (w 0x11cc6d086671202 0x411c088868b070a 0x16c715824312b2 0x1a4407b88a30072) (w 0xeb2054c39d0fe2 0x3dc0548b7d194e 0x4441ce904718ba 0x90c04680391b42))) (q (q (w 0x18cc4d240a980b6 0x18ec5f041118152 0x109407a8cd6873b 0xf362f5839d20aa) (w 0xcfc1e6863720b5 0x14c02b840f07de 0x267474f800900b2 0xcec24680f7075a)) (q (w 0xe14121803908e6 0x3de08880a900b6 0x90e4ce8b671b41 0x15ac121823314e1) (w 0x31741e185e50bbe 0x267424e840f155a 0x16c04680391b42 0x18cc07b81110152)))))) (q (q (q (q (q (w 0xdcc5a440398152 0x7040dc903e80b7 0x30f422687b0811b 0x160c3ca89cd0946) (w 0x3f0453f81d68153 0xe453f8e7c81ef 0x29fc45941119f82 0x90e7e088770d16)) (q (w 0x3d9a1e6c98b17d1 0x2fa2204cfc1091a 0x10247e085150a36 0x181c51b8d8e8813) (w 0x2034057884a8923 0x207405788588947 0xa52251c4a30d16 0x143643f88590236))) (q (q (w 0x1a2c42583c70529 0x11bc3aa86fb0a1a 0x18e412183490946 0x11cc24882490c6e) (w 0x444247844f08b2 0x12346d0833b18ce 0x1c1ad450d9f82 0x179c0cf839d0aa2)) (q (w 0x59c12181b30ad6 0x16e417f8b950b0e 0x3d482a8a9f0b2a 0x29044cc84af01ba) (w 0xce423987510e9a 0x3dc088838d0812 0x14343ff84250a6a 0x113c6338abf1d3e)))) (q (q (q (w 0x368401c84570676 0x128a07bcfc1091a 0x90c2478c850c76 0x11cc08880f71856) (w 0x2afc74f850d0ffe 0xe422b844f18ce 0xcec7e0848d1b42 0x44676f880081ef)) (q (w 0xf1a1cec1e505cd 0x139c5fd411b8236 0x2a7c26184a8878f 0x10943a685951332) (w 0x3a7c1c68c2b172a 0x11cc6d08243078e 0x75c01c8e7d1f82 0x90e27c8c7c83af))) (q (q (w 0xa5c42c868b1095 0x128c64287550df6 0x3a7c31d81690236 0xdf41b883c70aa2) (w 0x75c19e8aad0a6a 0xe46d0824318ce 0x3f043ff80f708e6 0x75e7e08a7f01ef)) (q (w 0x75c27c8409194d 0x3de7e080f71b42 0x3dc2f590171ecd 0x75e46587f081ef) (w 0x2e4423540f781ee 0x128e55e81668813 0x10943e3852916e5 0x145648387ea8a1b))))) (q (q (q (q (w 0x177a28dc9431eb9 0x196454b8db10ce6 0x16b455f45398c4a 0x36743f546218b6e) (w 0xf047c18a428de7 0x36842c68b93077e 0x1a4a3a6c9a50072 0x35e41ed834d0086)) (q (w 0x130c3db851d07e6 0x12bc25480810152 0x273439d875f0bf2 0x14a42c187950f32) (w 0x1fe2054c38d0c7e 0x189459847958c66 0x1e2c0cb47999b62 0xe243d983350f06))) (q (q (w 0x1ec42f9864b06da 0x14a41a4877f0812 0x259c28c8bfc86db 0x39441a438989ce) (w 0x18cc5a188528c97 0x165431a87e90152 0x3dc33389671a66 0x1d8435f8da109fa)) (q (w 0x3d9c80b84250952 0x4f4261838d03ae 0x11c2054c7f50a32 0x26643a784af025e) (w 0xd243e387350e6e 0x1fd42128795071a 0x3dc054851d07e6 0x28ba054cf67202e)))) (q (q (q (w 0x104420987fb187e 0xe243fd47378a3a 0xe46d080a90e6e 0x3d9c80b85eb01ee) (w 0x3dc6d0851b03ae 0x59a054cfc103ae 0x176c33282851b12 0x1fac31285b90bae)) (q (w 0x104c6ef8a97175e 0x17c273851d0822 0x1dfe2b685e68e6f 0x368405487371f81) (w 0x2a67b381d701ee 0x1cde6d084e71f81 0x128a3c5c38507bd 0x2ebc2eb8665050a))) (q (q (w 0x189428e84110826 0x1cdc0eb80f71b62 0x128e6d08f671f82 0x564182873d1a99) (w 0xa8c25182d91be2 0x2ebc2eb86650c6a 0x104c09e86250c66 0x147c6d883f30822)) (q (w 0x1cdc7e090170a3a 0x3d9c0eb80f71b42 0x1ce476944a38152 0xfcc31286bb145e) (w 0x214c28e8db118ae 0x128c0548e2b112a 0x75c6d080f70c6a 0x54c41047379ece))))))) (q (q (q (q (q (q (w 0x37c449980e50a3e 0x4e462b81371fce 0x3dc31a84a30152 0xe341c9473d9ece) (w 0xfcc28e892b12b2 0x1aec39c8d3907be 0x3dc6d083490e7a 0x75c2b784a30152)) (q (w 0x3d9c31987371ece 0x256427a8d708e6f 0x4e435d87391da6 0x179c6bb8df107e6) (w 0x15bc05481a705b2 0x128c39b86330c6a 0x1cf66d081d71ece 0xe4c2ef83f30a19))) (q (q (w 0x25642e88e2b0e9a 0x199430485390ce6 0x18c431985330e7a 0x3d9c25187370ade) (w 0xe4e6d080f703ae 0xe4c09e851b1a96 0xe4e0eb80f71b42 0x75c07b851b1b41)) (q (w 0x34ca286cd4b027a 0x174627a8967152e 0x75c7e085b91ece 0x36842dc87991b42) (w 0x75c7b38fc101ee 0x1cf614286648e6f 0x175c0b3874d8c4e 0x17443ccc51d0f32)))) (q (q (q (w 0x1e6e21284aa8ba3 0x39467386b71332 0x13f42e885ad105e 0x36c22e8c7990986) (w 0x2e9433247998cf2 0x13d428e85d70f63 0xe4c7e087370c4a 0x368407b81d71ece)) (q (w 0x3dc0eb8fc10f32 0x130c51447999b42 0x26644fd84a90be6 0x14a41a483df0e6a) (w 0x245a39ac425071a 0x21923d9c0f50eb2 0x1eca3dac16705fe 0xe3431987b5084a))) (q (q (w 0x143439b90170ba2 0x3d9c7e080a90726 0x1cd46d080f703ae 0x143439b85d10f32) (w 0x75c7e090170726 0x368407b8f670152 0x14741f983da8153 0x1aec261873901ef)) (q (w 0x75e1c681371be6 0x1fd21c9cdb30cc9 0x1fca054c4a30152 0x1fea01cc0a90072) (w 0x3aac3f740a99232 0x21ac55088608947 0x3aac55c8fc68a1b 0x37c40a5850d0ba3))))) (q (q (q (q (w 0x83c1f7833f0042 0x6cc0b382ff1bb6 0xeb419e8a2708be 0xf0426184ff19ca) (w 0x2c3c33d838516fa 0x15bc32c865f0bb2 0x28cc31a86310ada 0x189c39e84ff907e)) (q (w 0x1cd621284708c4f 0x16e40b386750629 0x13fc2ef86270e6f 0x37dc5d744ff8c66) (w 0xcfc01086a48c4f 0x1a9602f8ff28043 0x1d3c35e802107de 0x118420d87df121a))) (q (q (w 0xa1418882890f76 0xc54652803902ce 0xcf44bd85b90c4a 0x8659c86270c6a) (w 0xc562588e010135 0x842b6874d0e6d 0x18cc27f8b390c4e 0xe419088748043)) (q (w 0x23bc4f6887489ff 0xfcc35387f68c4f 0x375c4304737881e 0x352c01c87368e7b) (w 0x3f1c39e4737881e 0x1cde39b80208e7b 0x59c23e82d91019 0xa8c01c8ebd11ee)))) (q (q (q (w 0xfcc01c8abd0c4e 0xa14151840f1a96 0x1cdc2618f4f0726 0x11f447b40218042) (w 0x16341df8b2e85b3 0x189e01087f28727 0x15d202bc0572081 0x403443847378356)) (q (w 0x1204056846c8e9b 0x1ed63a984708f33 0x2bc23dec22716c1 0x3fb47f447c79a0a) (w 0x266426784cd095e 0x2bc455a834b0682 0x388241dc38d0f4a 0x20ea41fc9bd02fe))) (q (q (w 0x1b409d483b884a 0x4ec1ea84709173 0x8e455148bf895e 0xe8426048cb83a2) (w 0x240e545867c91eb 0x244e6ee8cb91955 0xce01980c11275 0x1faa499c4c90a1d)) (q (w 0x15ac2f3493b9dc6 0xd6e013835a92ab 0x1f462cb86810fa1 0x255e10b8bdb0429) (w 0xc824acc09904e1 0x62c7d3495f8e32 0x26760b18a7892df 0x8642f383e50aa1)))))) (q (q (q (q (q (w 0x26a60e88a26934b 0x259c27a85691ae1 0x15441b7835a8ad3 0x15ac0c189550432) (w 0xdbe0a9891286b7 0x2432489c28f1e6d 0x31b40b349c98e76 0x28a66ec8ce293db)) (q (w 0xf6a481c38d1205 0x38c403b4a2b870a 0x26c46b74a39842e 0x21542128e549363) (w 0x19c2521c84f109a 0xcdc02d47dd8fba 0x2c3c1e08b7e80b7 0x29e61e083e894e3))) (q (q (w 0x27da544cb1710ed 0xb9c022800f0372 0x243435e8b71026e 0x1c92545caf112a2) (w 0x4da550c47508f2 0x2a8e197813d1572 0x2a9631b85350aa1 0x2b6e34184db0d4d)) (q (w 0x14644b385170705 0x145e79c85208707 0x49a587c34915dd 0xf260fb85210792) (w 0x2642598c60b15f1 0xd3c34949918b5a 0x12dc6d784ba967f 0x2d9e0a0832096bf)))) (q (q (q (w 0x2bc214ec29d05e5 0x13444174b698072 0x3f9c2374b73917a 0xab442e4b7d990e) (w 0x3d44344b7f90da 0x411443a4b819132 0x2e3e034869c9713 0x18c42fe862f0975)) (q (w 0x7e433c8ac68c5f 0x2c3658686c69723 0x26ea5cac60b0be9 0x1faa5d9c1610b72) (w 0x95c5814bdb92ae 0x2ff611382049607 0x300e3f382b11001 0x33824a9c953108d))) (q (q (w 0x79c2484c2b846e 0x30fe08384350c5e 0xaac40086350fd9 0x319c3134c5f8576) (w 0x11c4220842c98c7 0x16bc3ad4ca388de 0x329e09782e48eb7 0x2dc438d8f031f3d)) (q (w 0x1b1c35489f5194e 0x164a653c31b0072 0x376a0e9c3a503a6 0xe446e4cd78a66) (w 0x2312677c31b19c3 0x28ba462c67f202e 0x103450b897b1882 0x33f61d08f609883))))) (q (q (q (q (w 0x2408387e513b5 0xd601a80d69a0b 0x24ae7ab81ab1255 0x1482686c1531539) (w 0x241a68fc4fd02a6 0x34860e88217033e 0x29da6a6ca330b1d 0x29de06880d506fe)) (q (w 0x3c72070c05301c1 0x12546254d6f843a 0x233c79c4c4b891e 0x33ae67587de9b13) (w 0x8526c7cfb30fed 0x366e1318e591b36 0x221a4eac3fd13a9 0x220c44688891b96))) (q (q (w 0x1bfe37f88a0911b 0x1d3c5588e0908d9 0xd2439a4d9d8fbe 0x25846508c968e6b) (w 0x36be80e88729b43 0x226c6d9cd31112d 0x375601c890c9137 0x226e2fb84251135)) (q (w 0x21ea6f9cba11105 0x89c4404df78646 0x35444454e019186 0x388630789f89aa3) (w 0x10ea715c1d10b1d 0x243c48b4e3188aa 0x89c2cb88789cfb 0xe42ea85cd1c02)))) (q (q (q (w 0x3a7e01689d09c03 0x1472757c6350075 0x143d74ed786e2 0x1544d687ae9e3b) (w 0x1ebe4f4816680ab 0x26b61f883bf07dd 0x37e24a9c95311d9 0x3be475749e98f52)) (q (w 0x200a7a7c6351e73 0x19fc4004df59bea 0x1fa27b0c8031ebb 0x429458c4f67a04e) (w 0x3aac4b8418d831a 0xb924b8c7ef0fce 0x2c6675686b712a2 0x55c0aa905712e1))) (q (q (w 0xe8458e8b35027a 0xfbc19f83550f96 0x25c64d0840f07da 0x34640aa83a10a05) (w 0x24dc53283370672 0xfb44b88d2f06be 0x25c64d0840f07de 0x34bc1af8d9114c9)) (q (w 0x3aac58c4f83804e 0xb044a64b198fde 0x8c58c82490542 0x6347c18e1b11ae) (w 0x55409e805f081e 0x2314463494d9342 0x4e47b38eb6918b 0x22f484484b2918f))))))))) (q (q (q (q (q (q (q (q (w 0xdcc33f83e9116a 0x26842078ad52062 0x1adc4a88a5320ea 0x2f2c5328a85118e) (w 0x4f40ab8155129a 0x231402f840f0fd6 0x30c46c944b39342 0x148461b8bcb18ba)) (q (w 0x103c4b884b3126e 0x18ec51b8eaf1342 0x12ce7a786390c6a 0x231631a89a11d5d) (w 0x12cc508906502aa 0x1a243fb44b39e9e 0x25c601d894d9002 0x28dc6ed4b19864e))) (q (q (w 0x3d3c58c84b29797 0x103c5a385e49633 0x12725a3c2c50582 0x25845ce8b3517c6) (w 0x2bf41938b47065a 0x2f8c4b3432d881e 0x103c4b08b9d0a42 0x381453388d6968f)) (q (w 0x15e47db8ccf034a 0x17942db863b067a 0x259c532832b1eb6 0xcb42078327061e) (w 0x270a2dbcb471796 0x120481b4a678656 0x2f8e207889d1022 0x12aa62ec6bf1d59)))) (q (q (q (w 0x109462e80f50ec2 0x202c6448ae498bb 0x14c5f187ff18ba 0x3b942564ae580be) (w 0x14325f1c7f501ea 0xfb41c28be31d6e 0xa84124800b15ca 0x30e20787eb0186)) (q (w 0x30c00480751bc5 0xd4c1aa85e71462 0x130c5a4833f06e6 0xcdc5338a65194a) (w 0xcb45a3813d0b6e 0x2c64207830f15fa 0x12cc31c83271796 0x223a061c7f31e9e))) (q (q (w 0xa6c4d9432d8cfe 0xd4e16082c502ce 0x59c1a9830d1341 0xb0416482c50076) (w 0xb1662888c48583 0xec4d085ad1cc5 0x1ebc31c86350a66 0xb140b18161137a)) (q (w 0x1eba162c2390c76 0x8e40b18a110b5a 0x270c1b98e148593 0x3d6c31a85790672) (w 0x18d44eb4353881e 0x7e41648c5106a6 0xb1420781550bca 0x1fcc160832f0c76))))) (q (q (q (q (w 0x30e7a780c30472 0x200c31a8f5d0075 0xea061c0c305f6 0x106c23542c19ec2) (w 0x21f46e58872858b 0x310a164c87910ee 0x114c5fd435389de 0x3a3a259cc7d157e)) (q (w 0x3dfc6b8450d85de 0x21f627387f68b6f 0x2fa462c47b0a1d 0xd2416240bf84ce) (w 0x26862b785e6858b 0x3040c282cb0541 0x270e0c387ea9367 0x116628f84590b7d))) (q (q (w 0x1fc22dfc41b157d 0xc9c3134a119a16 0x15062a080388c4f 0x351a0e6c1cd1a91) (w 0x13bc63e4a318d06 0x1a3e3478ec689df 0xe2533cae30071 0x1a0c49941318262)) (q (w 0x16e1bc805a9267 0x2dda047c689011d 0xf2c5c24ae58d06 0x297e0b08a5e8797) (w 0x10da58cc4d11b7d 0x1a341ff44378cfe 0x2dde004901087ff 0x38aa57ac00915e9)))) (q (q (q (w 0xcdc1e24b8583f2 0x2f8e01c901a878b 0x312a621c32718c5 0x13c02a4c4b892e) (w 0x15600288d6809f 0x20f246bc67f1d0d 0x8dc1ad483d815a 0x317601c8df686b7)) (q (w 0x1f0a631c68d1ba1 0x1a442e547c38cfe 0x1a463488bee8b97 0xc8a345c68b1241) (w 0x23a5f7c31b0072 0x1a1c84b408f8c7e 0x2cc633f8b3098fb 0x30fa342c6850fb9))) (q (q (w 0x1402747dd84d6 0x20f609f883c809f 0x3c7a61fc68d20f5 0x8d441f4ca58072) (w 0x351e0fc85bc907f 0x3b8a317c62f0c0d 0x29b42364d4980e6 0x374605d8fe29b7f)) (q (w 0x82a6fbc21d1e15 0x147a3c9c5870f26 0x106c2044e1582aa 0x14a41a484e70976) (w 0x20bc4df88331056 0x16fc204483381ba 0x219429484e70692 0xf3c435886710c6)))))) (q (q (q (q (q (w 0x2a8c07188328813 0x1ebc3f581bd00da 0x30c28d83290656 0x16fe184830d0c76) (w 0x16542df836d1141 0x106c227867b087e 0x170455f84b317f6 0x13bc20483cf061e)) (q (w 0x21f4061803b0c76 0x1e4440b45bf8ffe 0x146c3aa81570d7e 0x2afc20d844f08d6) (w 0x20bc27383c70692 0x10242df88a3115a 0xf3c18784ef0c76 0xdb440344098186))) (q (q (w 0x18ec2e0840909ba 0x1a243ff81570836 0x19ec2ca843f0076 0x13bc55f83c70966) (w 0x139c06183cf0c7e 0x3f5c3a8846a86db 0x190432187f90692 0x113c28e832b06da)) (q (w 0x106c31d803b078e 0x18fc27784e7157e 0xbec28d80c3079e 0x139c55f83c7089e) (w 0x18fc27780c3079e 0x10261c2902c86db 0xa1a21fc70505c5 0x20044b8803b09ce)))) (q (q (q (w 0x12ce17d82c0850f 0x2d7c4dd8007107d 0x16b45e587430472 0x12cc14380c3079e) (w 0x2002259c2c10c76 0x55479c84b306da 0xdb631c89710582 0x10442278c67157d)) (q (w 0x25d2208cb9d17d2 0x2a742088b2d0c72 0xf3c5ce851f0612 0xa1c4b882c10186) (w 0x18e43ff428786da 0x14cc6d589ec86db 0x16b41218b930712 0x30c1e7830d1df2))) (q (q (w 0x17ac160828712e2 0x3b4c3c3438986da 0x205c41e88968967 0x3aac52882e7037a) (w 0x11cc54f89790b2a 0x13762f583cf0a3a 0xfcc26e86790bc9 0x254452987390966)) (q (w 0x30c46386b70d76 0x5540ab813d050e 0x1fac11e863b12e2 0xdb416082fb14be) (w 0xb0418689450712 0xec40086870ffa 0x8640c48bb2850f 0x8e44de830902ce))))) (q (q (q (q (w 0x1b43f5803b1df2 0x30c160828700be 0x41944a28f608187 0xc347b040c38186) (w 0xee01d8ef90186 0x30e41a86871061 0xea143ceab2141 0x1a343fb403b8c6a)) (q (w 0x5fe0bf87ea8583 0x23dc82f8adb1ae5 0x13761a4878a8713 0x3fc3fb82d90fcd) (w 0x229c37f8cea81ff 0x23dc3fb42d99142 0x27ec44d89ae8b7f 0xe343fa46418f8e))) (q (q (w 0x417c26488108c87 0x1a1e289851108fa 0x1d0e82687d71025 0x59a3a8ca231a41) (w 0x1d446c547878502 0x17944f585de8ea3 0x16be69a85af0726 0x1e2e40880ab109d)) (q (w 0x1e4640582bb10d9 0x217a3ebc2b111e1 0x3952403c88301ea 0x2ae4756483381ea) (w 0x72c4ab483d9d56 0x3ab48518136907f 0x1c004807690d7 0x21f6487813680ef)))) (q (q (q (w 0x98244dcdcf113d 0x3dac43f426184ee 0x243e5bf8848914f 0x215c43d82ad1181) (w 0x25d62d78b9292e3 0x23024bcc15d010d 0x26be44788a9187e 0xf6a4dec2ad1585)) (q (w 0xaec5b049eb9932 0x2946264889093db 0x220a52fc06d1115 0x344c2604a5194a2) (w 0xc1c3a54aa3897a 0x2dee1d18b7a9573 0x95c257894f05d1 0x17ac51a494f884a))) (q (q (w 0x2dfe05d8852946b 0x3272043c037010d 0x21c25e5c457119e 0x352a633c87b07fa) (w 0x268264cc13d04f6 0xecc39649a1846e 0x34fc6c18b7e8e5b 0x237264ec46d08d6)) (q (w 0xfe47744ceb94d6 0x1a6a689c50f0a26 0x6643388a0d03d2 0x1b52191c3230642) (w 0x1b5617282e30092 0x355a08cc3690231 0xc140a543699932 0x4146f54c9985f6))))))) (q (q (q (q (q (q (w 0x137e1de84de9ae7 0x2512622c5e31889 0x259a6c1c30d04f6 0x58c1698aad010e) (w 0x21e27c84f509fa 0x21c18689451421 0x21e27e89271422 0x25161bc85dd0aed)) (q (w 0x21e442a8a251175 0x373e5ab8db6944b 0x2c5a72ac38d07b5 0x4102743c3490a52) (w 0x2d5c4d84ead80a6 0x3e545b849b18072 0x3abe0de8c9a96af 0x149275bc23d12a9))) (q (q (w 0xec3f64ec787e6 0x3b8e2958c1e9da7 0xe443f8ec91039 0x16b45998c109d93) (w 0x204415588729dcb 0x3c7e4e484b29e17 0x1faa79ccff9109d 0x1a3c4b84f4f9bc2)) (q (w 0x1faa347c0390642 0x89c2e94f5d9a42 0x317e62f87e69ecf 0x23fe6dd88ff0a45) (w 0x3f4a6ddc1450fcd 0x3dfe28887c508f2 0x3e0e3fb86831f5d 0x3d843408a290ff9)))) (q (q (q (w 0x2d62340c6671f5e 0x55c3f380e5185a 0xec3f68f830d02 0x2d4c2b38f608d03) (w 0x17942f385950f0a 0x85c02f8e5507e6 0x1ff43ae82390e72 0x6f430d8db70fd6)) (q (w 0x1fbc58c80eb0366 0xe34333803b0d02 0x3ac6e7456789a2 0x159e2b3803909a2) (w 0xaa465a8f550d35 0x19436f461b854a 0x2d476546818376 0x124c3198b1c8ebb))) (q (q (w 0xee42c1448d891a 0x65429f43b98762 0xcec3ad4b53833a 0xcf450b877e8eb7) (w 0x16be5e985ae8eff 0x2d66433852910c9 0x23da5e9cd8510a9 0x3e6c4284c2d88f6)) (q (w 0x3b2e0de89089b0b 0x30e661c8feb0679 0x8fa107c20f0fd5 0x71a7aacf571256) (w 0x1cc3f546d78dae 0x3e7e48e81e69f07 0x306e02583b11835 0x2ed62d68bb51725))))) (q (q (q (q (w 0x39862d68e611ea9 0x1f9a78dc1af1e35 0x1fc40a28faf86de 0x32e41b08bf09f63) (w 0x1ff401c88011006 0x352c27e84c31f62 0x8625f8c7f11422 0xec3f84e259c4a)) (q (w 0x13b627688fc9f67 0xce4706842f1c0a 0x109407a84ae91fb 0x3f060398ffc9f77) (w 0x12227e3c28513e1 0x22cc45084898576 0x12244514fd3902a 0x3f4c7b788bb102e))) (q (q (w 0x103c1c2891b1b92 0xac72183f107e6 0x98c12382a10182 0x6cc01d803902c6) (w 0x86410e8fa70392 0x18d47e0863b00e6 0xac1504489830e 0x18e455183f105e2)) (q (w 0xbc60c38fa700e6 0x27b27e9c2eb0541 0x3dbc45988151dba 0x390c1f985d51c96) (w 0x23bc3d38fd30182 0x12240b382370ffa 0x7240d9803b0072 0x1cc10c821d1f4e)))) (q (q (q (w 0x61c31a8fc10c76 0x3f1c17883850ffe 0xbc631c8073030e 0x414244cd0b11b9) (w 0x338601d8ce093db 0x13a425d8e3103ed 0x338409e8d4b1422 0xe44f68aa30736)) (q (w 0x27b631c803b1f66 0x2dc409b8061169d 0xfcc68587e91efe 0x2c1406e81050fee) (w 0x2d3e0068aa31616 0x7f42ca8b370a7d 0x2d3c1c28f6f0b06 0x29a43ff87f90a52))) (q (q (w 0x24f435e89ed043a 0x19f452087831baa 0x3ecc17887eb0c76 0x1fec31c803b0072) (w 0x24f45a78cea93db 0x1fac01c8dd50d7a 0xe8455181051a16 0x3ecc01d82f113da)) (q (w 0xbc600380050c72 0x33b41d681cd1749 0x3844002833706aa 0x6b431c853305e2) (w 0x18d42ba49ed8c76 0x27b631d81ad13da 0x6cc2c785951f25 0x17c37187a7040e)))))) (q (q (q (q (q (w 0xfbc5a486c711de 0xd541bc87eb14d6 0x15cc39b8d49066e 0xec01c86350aea) (w 0x15ce2a986390a66 0x11b413c807d0005 0x11ec2948fed0be6 0x1fdc3fd84251b96)) (q (w 0x1fe43ff87f51002 0x24343af8753051a 0xec01c8af113f6 0x15e40d58fb70aeb) (w 0x18e416f800d1bc6 0x3ecc31d85730c6a 0x15d239bc2f1000a 0x1cdc0138e1b081e))) (q (q (w 0x18d431c82df001a 0xbc47d9863b0ae6 0x20047c388028aeb 0x27ec3ff87378fea) (w 0xa841248a6995e2 0x3d541f78023004a 0x18d401d8039081e 0xbc44f68573039a)) (q (w 0x18e431d85331f66 0x3fa59bc5751f82 0xfcc2bc8b3d1366 0x289c7308f5514b2) (w 0x3fe002803b0072 0xbc6e486870f59 0x15e40d281af1366 0x175c1bc85dd1cc6)))) (q (q (q (w 0xbc401d803907e6 0x2b6473f41af8a66 0x29a412481af07de 0x24343a9893d01fe) (w 0x73431a803b0072 0x14cc17889ed0ae6 0x15d47e086390c76 0x3fe59b8fb31236)) (q (w 0x29a40028b3d144d 0xb401582a10492 0x18d42ba8fc101fe 0x3ecc01d80390ae6) (w 0x18e431d853305e2 0xec6a5402d93da 0x3d34650851e81ff 0x1b1c38c831e835f))) (q (q (w 0xec01c8e4f0ae7 0x191a2bac2a31f66 0x61c7d382190392 0xec2ba87eb00e6) (w 0x175e3208af08aeb 0x190601d803914d1 0x3f044e8802b1fa5 0x1403981871f4e)) (q (w 0x1fea323c57505e2 0x27ec3fa87f91b96 0x18ec01d803915e2 0x1a1e31c87ff05e2) (w 0x14011802b13a1 0xa840128e9e8f5b 0x1434382490f5a 0x1ff2343c57505e2))))) (q (q (q (q (w 0x6cc2c785951ece 0x6140c68d0707e6 0x18e429982a102d2 0x23bc3d38a6b0fd6) (w 0x32620c2c03b0072 0x19dc09e80ff12ca 0xec01c8b3d11ba 0x191c3438a6b000a)) (q (w 0x3ecc31c863b0a66 0x415c4c787f4831b 0xfbc1f987fd1f7e 0x29c01180c10056) (w 0x1a1c31a818d030a 0x191c535890d0ea6 0x3ecc01d80390aea 0x61631c863b05e2))) (q (q (w 0x63648688f71da1 0x103c07f86351b92 0x30401583ef07e6 0xec01c80a70046) (w 0x15d60c2863905e2 0x103c07f83f30b7d 0x29b401d8039030a 0x16fe31a8185081e)) (q (w 0xa8412486390c81 0xeb431a819f1256 0x7d41e189dd047e 0x16fc58285e70bbe) (w 0xbc4002803b0aea 0x31aa0cfc185005a 0x3fc585840f168e 0x30a415041f5827a)))) (q (q (q (w 0xec01c8b610546 0x8747d381c91f66 0xac0c38219046e 0x1cc178800513a2) (w 0x6140cf8fc103ea 0x1d4c236402d805a 0x207c83e8aaa830b 0x7d60118a04833f)) (q (w 0x9ca11fcfdf1129 0x2ba2139c2a10c72 0x1c465742f1800a 0x8cc10a4575800a) (w 0x28422dfc1870392 0x33cc0f346398076 0x191e6cc87ea8c83 0x2484558864916f1))) (q (q (w 0xc7c2e2866c8d0f 0xad415c88428f5b 0x23765c28e469087 0x147a255c99b0955) (w 0x3bb248dc5211e32 0x6f448c89091ea6 0x3d4c36f852c92cb 0x89434d815f0d92)) (q (w 0x6f476c89650442 0x259656188028d93 0x159e3fa85670fd1 0x2adc3bd86111dc5) (w 0x18461c7838d0d3a 0x28b24c7cf1b0cc9 0xbdc780499b9b0e 0x22124d9c32f152a)))))))) (q (q (q (q (q (q (q (w 0x1a9a4eec8a31b9e 0x1dba341c6830992 0x1dbe2e285c71dee 0x2ac45c684011dd1) (w 0x23760e888dc93db 0x20f2502c47b1461 0x3a42518c1bd00da 0xc1c2804a69892e)) (q (w 0x2a1465545018616 0x3d245424a6b9bba 0x419a536cf2f09ca 0x290462d4ad999fa) (w 0x283a574c67d1382 0x13cc73a4a0f8156 0x145e28b89369617 0x3bc5b8807f095d))) (q (q (w 0x11ba59bc90d0ebe 0x3d5259ec34908f6 0x1acc08c4b4f99ca 0x60c11b89a48233) (w 0x8c48346b38ad6 0xac414b49a58052 0x15362a68d9e970b 0x28ba5d2c3fd15b5)) (q (w 0x55c48d4c5b9cbe 0x2a0654085229933 0x32860b081a513c1 0x22fe21380b3117d) (w 0x119c5e48bc71541 0xfc402c89d088cf 0x1f4413e89209793 0x61c6964cab98a6)))) (q (q (q (w 0x31d2657c0070182 0x6240474ce18026 0x152c1f74189830e 0x33ae2f3854b8432) (w 0x250e6c489431971 0x32e618d80391241 0x29d2676c4fd1a19 0x17643c24a7582ae)) (q (w 0x33ce07588248bb3 0x12f4564c3851591 0x33f669184f30836 0x2b341c28d970979) (w 0x94c21185f89a1b 0x1e743cf86930e3e 0x66c2e285ab0f46 0xd9c023801303d2))) (q (q (w 0x1b8c705820b1a0e 0x27ec33e87830d8e 0x14a47b683b515e2 0x45e08b870c84a7) (w 0x1faa211c155065d 0x182c3e8479f9412 0x27264e48d788f47 0x1752696c4fd0a3d)) (q (w 0x24826bcc653063a 0x248640680390236 0x39a26c4c9a50fd5 0x1bdc1714d978a52) (w 0x1bec3548d090def 0x18dc3ff4dcf84ae 0x131426389889c23 0x390e0fe82e29c63))))) (q (q (q (q (w 0x1b22723c2571a12 0x290412b824b04aa 0x1b1c33e8f470dc6 0x16ec19b902084ab) (w 0xb0616087fc8b77 0x1b2642b868d10a1 0x392e44c868d1125 0x144a730c03b1be1)) (q (w 0x139c2e14e638d12 0x2044240889c8b87 0x39a62378471084a 0x39fe3f4906916e1) (w 0x13de27b8a9709f5 0x139c5a384110a35 0xe417d8eb08823 0x3b4657b803889f7))) (q (q (w 0xe276cc2f50071 0x3b647b082d52086 0x1ac276ec4fb0072 0xcbc27d8ed915ee) (w 0x224227dc0391dba 0x2514291432d865a 0xe4197862d0cca 0x96412689f89db3)) (q (w 0x1fec27d8ea49dbb 0x3a9617d803889f7 0x1fec0de87ef0d62 0x3ac47528df49dc7) (w 0x3bde2a08f609ddb 0x13ec7588ea51dda 0x3b4c01c44fb9dc6 0x3b8e1938df49d63)))) (q (q (q (w 0x236648488d92045 0x14a42fc84690a85 0xa643c086db13f6 0x5cc48486dd0d46) (w 0x17c1f78d369ddb 0x216c33f88589e03 0x3c6e193894c8cff 0x1ac27a4c6311df1)) (q (w 0x9ba7a6cf610a82 0xec17d82811e92 0x9ba7a4c6b10072 0x150480b85eb1452) (w 0x3d2414080390076 0x231e49388c69453 0x7e413786371375 0xe401d816705ee))) (q (q (w 0x3d565148f490502 0x22c0aa89430791 0x9b418b8009012a 0xe40b082810076) (w 0xe401d867e862f 0x20b409f88148793 0x1b479886f51582 0xa8c0d68f5b065a)) (q (w 0x3a5c1e48f4d065e 0x13ec18b82f90072 0xe47aa909b0492 0xe457b8a291e92) (w 0x12ea18bcf490502 0x1ce472a432d89ce 0x1aec433886110be 0x123c49388c7107a)))))) (q (q (q (q (q (w 0x2a5c4b3862308c2 0x104c20783f309f6 0x37c437a87728793 0xe401d87ed1d2e) (w 0x22c12483c912aa 0x2547688167065a 0x9b404c84fb061e 0x3d2401d82fb04de)) (q (w 0xa0401c8317061a 0x4f46018f9a8793 0x377c3f68b091d2e 0xcb425181670792) (w 0x9b404a80991da2 0xbec187830d064e 0xe401d8f49062e 0x37d204ac2810492))) (q (q (w 0x9b604a80391e36 0xc5e431868910d9 0x3d8c17d863104dd 0xa0401c803b1346) (w 0x342204ac09504da 0x25b43518909160e 0x95c17187090e0e 0x59a136c1730072)) (q (w 0x3a5c6078a951b8a 0x14dc6fa803902ae 0xb744e589d28503 0x21321e4c0390076) (w 0x20844278b1914fa 0x216c6188a6d03f2 0xb543fd826d02ce 0x13ec01d83c9202e)))) (q (q (q (w 0xa1401c83291bea 0xe419782810fde 0xcba136cdf51dee 0x37d477b826d1962) (w 0x9b63ca8f610072 0x3d82140c40f0a2d 0x103c1f6426d84da 0xec3198ea88793)) (q (w 0x2a4c42645178072 0x213c1c2838d067e 0x2f4c53685890a86 0xe401d885510a6) (w 0x2f2c7974623a02e 0xb3c14586650926 0x23642a981670072 0x188c3fd87f9202e))) (q (q (w 0x1b6c36e8a530f02 0x8f43198517040a 0x37d410e8ef70476 0x3d8427d803904da) (w 0x242420d8db48477 0x8743fc87ed19a2 0xdcc6f8867306ba 0x170c19f8bc106aa)) (q (w 0x25427d803b1692 0x259c27a84e7064e 0x8ec27c803914ea 0x9b611d89970fe6) (w 0xe45a3832b1eb5 0x18f21aac7f30476 0x124455e830916de 0xdf424e8ee1089e))))) (q (q (q (q (w 0xd543f98afd14ca 0xc9c04a803b04da 0x8ea04ac0390476 0x254136c0391e36) (w 0xd567998134812b 0x15e41b9840d1c35 0x1036628803886bb 0x21aa248c9eb0b0d)) (q (w 0x8ea28bc6e10d7a 0x17a22bcc03918a2 0x2e444b38a970ae2 0x15e411e826d09ea) (w 0x21922b8c0390476 0x1e4c1f981731d6e 0x218452d838d0922 0xe401d88671092))) (q (q (w 0x15e404a83cf09f6 0x148409e883c8b87 0x1fec32184908c47 0x170c036862307e6) (w 0xbec136809509f6 0x19ec2ca8039061e 0x3ac2248c23b0ae2 0x28c443245c382e6)) (q (w 0x145c10585c3115a 0x31b427d8be9027a 0xc3c248867500da 0x15c42bc803905f6) (w 0x15c604a826d0476 0x128c41e81d710cd 0x4f428b820b13be 0x1b42b8898b0a36)))) (q (q (q (w 0xec248867518da 0x15e4136809509f6 0xe411d830f05f6 0x1f9c5078eb083af) (w 0x4f410586e10d7a 0x1f9a248c03902ae 0x95c7084517941e 0x15c678a82e3137e)) (q (w 0x6c415880310199 0x15ac436880b1912 0x1abc6f887730ae2 0x145c35b86b912a2) (w 0x8f4193803b02e6 0x124475881690072 0x4f40ab832900da 0xbec18781d70822))) (q (q (w 0x9b404a84fb0072 0x1ffa018c5790476 0x1a34431409599aa 0x1a3441540cd90d2) (w 0xc477c41b19062 0x8ee4fa82e283af 0xe2136c5f1202d 0x3bb2248cf631e6a)) (q (w 0x1a34457451784ae 0x1a34445456b9142 0x145c3fc4571910a 0xb5c33245178fde) (w 0x172481187f88af3 0x1e0c31987fd0a2e 0x13ec12b82e30e12 0x1ffc75882fb0062))))))) (q (q (q (w 0xe227dc0390c62 0x13ec3fd4517a0a6 0xc435881d70a2e 0x29fc33c851e8063) (w 0x325c6d083930b66 0xc431986310a66 0x240464641d78d62 0x2e746d0851f165a)) (q (w 0x75c358863109ce 0x2cbc1678ae083af 0x376449b8a991db2 0x18cc29980390262) (w 0x3332098d0170bd6 0x75c79781310cba 0xde420b41318062 0x19d453f851d0cca))) (q (q (w 0xca471d85b30cf2 0xc451981fb061a 0x4c42a086b11d4a 0x3ccc39e41d78072) (w 0x1ffc0eb8ad91d56 0xec3188df11466 0x1fbc018815503f6 0xe42a086b11d4a)) (w 0x98c131027a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17531416866987303042629638),(16,9335174030109896728768),(22,113812004331655),(24,15704530991),(25,6752269527285920596103),(26,65289410679054060817121415),(28,1572993),(29,1581239),(39,932345739924955275),(40,86446682442475195184496672),(42,936862535235518603),(43,995415378242396315),(45,1053970420540760265),(59,13825630351),(67,1139534415615229985),(70,2515296122368783587787465577086982),(71,1035928528602734689),(74,70730462468694406227099762),(75,120960977551507),(80,792727003308638254),(81,534854175943384603354314457224),(82,40213568962728286106120015399418511507),(84,11142887295272188502030),(95,6899911046515263742099),(97,1117024659453255708),(98,12215058583),(99,13577312604388663763017),(102,1080987068354535482),(105,1058470171273437386),(111,8855306451275012636719),(112,119860794843279),(123,100953607963565375965708302),(125,27202970889757340920266758),(127,15033884705),(135,119859250954395),(136,1116928445407166496),(139,114852565094406978030247963),(140,8701381527835383237541511267852314),(141,1116998272919207993),(143,623989789920938291659305222299),(146,14832279698),(152,9187491942195056271407),(153,1117015865373171770),(165,105563586494497),(167,9150620989088540393569),(175,222104838832168),(182,31131758528153741401669642),(191,100616656707630),(194,235851150409750),(196,824254950284402785),(198,599230686903379397558508191766),(203,891425031574052344718489616454),(207,86447494243346119155220512),(215,9187491973536373014685),(216,1080987066341269532),(226,32038231518424478720802822),(230,1085496717980688557),(233,1058470171138973835),(236,8634112168222302503083),(239,1053948427355119754),(243,1058448728716075162),(247,8744810635517526139046),(249,932341339932188810),(250,114363102060679),(251,66498447071048940483936394),(263,97318255845422),(278,4132304886632685076520),(285,777444178356398158001060528134),(287,569518309140589345071086034976),(288,614088989948012804407853056152),(289,9335169527061703041229),(290,8634112159971199967296),(297,21270163236108662985882585866734747686),(298,38690238422652146703327279),(303,34456378341592113233592338),(304,34456525938062699905761286),(306,102816485367922),(308,1094477526070542490),(310,136895842115635),(313,56221839838157080735432850),(317,869290946692645017),(319,15385107005820423782420),(320,1085491219147391136),(323,981886983817371675),(334,842273747042099354),(347,4243124977508542398470),(350,36269877760486248263516184),(352,16107962497),(354,1540347077950373967),(355,1135030259722166361),(356,916148777717380262760439873586),(360,9187577554574280925337),(364,599233709661082659456545456166),(376,8634008573885799587975),(394,579422739617679909790434885779),(395,1117015865373499450),(401,960756330244811219745385226272),(403,139104932995265),(406,1139534415481421978),(410,216059672625224),(425,1139543761330233549),(426,4243016879569929191446),(429,8892371099300566261929),(430,614091105900306089425457766568),(436,123157047746593),(438,1499250),(439,132506251927705),(449,76473118393306922014220424),(452,76168082704490154001301536),(457,8707921672962785812686),(459,32039412254177976394006534),(460,67797402372312750923445173886997069834),(462,1414190210337841178),(463,1085496717511073962),(476,1630361895557537869),(477,12550733981),(482,1117025214175879373),(483,626470808524578760987007107276),(484,1085491219147604110),(485,133056813555917),(486,76473450484242045187334304),(496,8892393620597305336007),(511,15200626076826045120544),(513,3542153209056389070920),(516,1504317188130594886),(518,16979918977),(520,1139543211977171104),(527,111225787635561995961163824),(529,1013416031379914909),(539,13872514559911175585817),(543,184172157485098),(546,921139219441970303187357696050),(548,2434178864865358158090130040651828),(549,224854087524358),(556,9039994590937327820960),(563,826973266125254940452681080850),(578,1837521980254421017),(580,85770497433648),(581,871585959134110364017168752672),(582,1121525514932789455),(584,75264487717071331100196993),(588,93469629595694),(589,136354476007629),(593,119859250954267),(597,1544785255830536218),(601,100953940049995798590119950),(607,990912328102002771),(622,1504313882884825102),(623,32946770778245046251094044),(630,8670956118424497488029),(631,9335169527061702992077),(635,9187564039927443488925),(639,11806925119050203201568),(640,1085473623807074457),(645,1035941176878358592),(646,986391134543929499),(650,1058448727910498350),(653,1139543211977146528),(668,9335174032310597853400),(672,1121528813467213953),(677,70427603770432002836521102),(678,8892389116445774422183),(683,13577366650333038239821),(686,13208413748962376736809),(688,11806479223652350337056),(689,36271648783040158756298792),(690,297139463225581012236298698758),(691,8043483046405892333627),(692,9335137995815923720368),(693,1080990369439555686),(696,1080987069696712782),(697,70373106712624),(698,8486434621845811880075),(700,9187577554574281023641),(703,7708172342585058639872490431930394),(721,37783101318056363772248104),(723,33853944816841031007174696),(724,61147003124512628533347499552801423432),(727,8892389113699075989684),(728,104581381537576552160452686),(731,8892344070006086434985),(733,614090803779536151060866760856),(735,8892172917275381571719),(741,36574175444400737622622240),(744,8043483010117646155798),(747,599233709661055637859586695218),(748,72846525437937515333279914),(753,75264524637605818181296335),(765,1103515515208163498),(776,174245343383684304297806255406904695209990),(778,37783396502006285545832488),(781,960732746783178471124440047654),(782,7627107077052457967525339046019156),(783,9187577559522083152025),(784,76473450488742895968469198),(787,1139547611097399374),(789,136355885244596),(790,16443654365),(791,8966135553749245378714),(796,12282200097),(800,623992811276126011666770133146),(802,111830102944390724457275474),(803,96767157788718),(805,1116978477548658715),(816,69520835506151446830973062),(827,1135039063265132714),(830,3473536),(832,38689426612764127604891659),(833,563003285842821152),(834,68726725247041),(835,316950433453469273121094115360),(837,66524816015392),(839,792356587398761429513231786016),(840,4612231007314788229152),(841,213856219643910),(842,1035941727305842822),(843,216055242899462),(844,218254266155014),(845,213308745809960),(846,222652312666118),(847,224851335921670),(848,224853617901608),(849,3449143),(850,157242377756704),(851,576514084792041504),(852,3547451),(853,38690238400125904376971338),(856,16913399937),(857,8892371099300633370793),(858,3121439),(862,3514655),(863,3547423),(864,216057524879400),(865,4612203994514123972650),(866,220455571390504),(867,3539072),(868,1080987068086100022),(869,106114953126063),(870,3186983),(873,3186987),(874,777458383382388615679209488424),(875,14905446625006609326090),(876,38688024520596339288178702),(879,4722830383870988599310),(881,3547439),(883,76171477306278366437310632),(884,3186995),(887,3350835),(888,3187015),(889,132503232192558),(891,11585348008035242885159),(892,2066283055127843782678),(893,3547447),(895,8634112177563386011744),(897,3383611),(898,2744635),(902,1711436585998639196),(903,12322934004627232382990),(908,3547457),(909,576491542320398358),(910,3099395317538511470598),(911,218258695880776),(912,3285347),(913,222656742391880),(914,224306009833544),(915,3285329),(916,30830707804499984368852998),(918,55497418989722276008234279252146061382),(920,9335137971074227364009),(921,3383631),(922,12618090917005437296662),(923,13651725658005238079538),(924,3481935),(925,3514703),(926,10552519497145680920598),(929,123155772538913),(931,8486484144393913065499),(933,15033663521),(934,9150512907648506642489),(935,3449175),(936,71032730812578761746538665),(937,3514711),(939,9298023790046486437952),(940,1292583126337929242),(941,1121528814138679501),(942,1396148323769171987),(943,3514715),(946,37480131907821365445066780),(948,1441220604597829680),(950,3121505),(951,20771641892937597656682705808196436000),(952,869293696008708268),(955,563003285842886688),(956,222659225526348),(959,9187564032779678744752),(960,3449191),(961,3481959),(962,8597218666330316988586),(963,12013895848),(965,981884784526180375),(968,9150422813657874776121),(971,8855274888140710928435),(972,188024609194009),(973,1558308699163549722),(975,8633913987295756763182),(976,33853944816845430664527921),(977,563016481593237611),(978,4722776355521014874182),(980,1135030266030686301),(981,38689205292379183065022486),(982,7708107969703015840642138135601208),(983,70729023460508926341406892),(984,9187577554574280851624),(985,3357676757270472687630),(986,235850747658262),(989,123158188490785),(990,4722875425365424463904),(991,12080996520),(993,940910601112730732725827215468),(994,1585320401054597185),(995,576524531696025650),(997,623996742093032377856596467912),(998,623996742093032377856596476104),(1000,68727262290027),(1001,132505983885488),(1002,8633913992243559088167),(1003,4722911482202137485337),(1004,66526963794000),(1005,9298244509318241452204),(1006,9150679555678462664851),(1007,3440768),(1008,824258249557852310),(1009,4722884453457749278799),(1010,1053958323832209555),(1027,981897980947316763),(1028,114856808354507320143347802),(1037,15975673097583686279194),(1049,12765628834200420999227),(1052,1116992773347287094),(1053,4722929496052166516815),(1054,8043483010117646155790),(1055,71032878224385271357874344),(1056,563016481593057309),(1057,7707625170971742303089255634182201),(1058,70730203930502213552463978),(1059,172627285393437),(1077,10552519497145680920590),(1086,70370891874318),(1094,916148777717380262761379512370),(1101,9298212975317508284491),(1107,1117015865776078881),(1112,6752310066280643477654),(1116,1288072927291588630),(1119,104584702257691367454228499),(1122,12987084355170791555104),(1125,8892389095555858817184),(1126,12322934001327489499206),(1127,14832836817),(1128,113813011112078),(1129,3383583),(1130,2629919),(1131,37783396492990289057349664),(1133,9150621011627119288416),(1134,9298240006267967332527),(1135,1288079525166710806),(1136,708176663915671775896394014742),(1137,95668988403846),(1138,3449209),(1139,1008908577555570715),(1140,13872496542763753201752),(1141,1035947773545725979),(1142,1288061931168702486),(1143,3383424),(1144,576527280542253112),(1145,70374650331191),(1146,1058466323049865370),(1147,576514084523606048),(1148,4722884455657577693222),(1149,544999334170386520),(1150,601709891565230457882338771079),(1151,9150666052578712027296),(1153,4722852930459380867114),(1154,74962256266685568695664792),(1155,1058448728514674830),(1156,11142297321521979711530),(1157,128650578813027),(1158,3506304),(1159,9150449853955188408377),(1160,19646963250823611354791942),(1161,59822521210098784730594229708680224808),(1162,8486322025257252274310),(1163,1288079525166710798),(1164,11142315338119512449038),(1165,1013430876330262681),(1166,1094477525801844870),(1167,93696215596106098189680687),(1168,9150449851754151673880),(1169,1062978716488294539),(1170,2629947),(1171,10470228001),(1172,8154325639884241059904),(1173,1139543212648169641),(1174,1013430877135569050),(1175,3357681261970483920902),(1176,1139543212648317130),(1177,12987070831177367224352),(1178,106115288629401),(1179,1085491219751624864),(1180,316941969902744220258340618254),(1181,792726452680319022),(1182,3514721),(1183,2892097),(1184,1085473625417785504),(1186,1049465171041722536),(1187,102814874558598),(1188,3383643),(1189,316941969902793790644325793824),(1190,16644833409),(1191,34759974954640815620964378),(1192,3416379),(1193,265739867953274902),(1195,8486322025807343861928),(1196,1089987120515678387),(1197,1121520016233603229),(1198,3099395317540793450536),(1199,1950129011758137376),(1200,1139534415280070816),(1201,1013431426891784399),(1202,1441290423586193440),(1203,139103322218696),(1204,1139531116141191322),(1205,1013430326641827997),(1206,3481903),(1207,1040445325121503367),(1208,9150666030035837517881),(1209,2066283061724913549334),(1210,76473450479738995181469876),(1211,4722830383871055749134),(1212,4543794605395098277303889389887624),(1213,139103053766856),(1214,1117015865104736310),(1215,2892119),(1216,3416445),(1217,9150593972441799458873),(1218,106115422953625),(1219,3579082729848245190688),(1220,213310893555784),(1222,842267148361449518),(1223,9187577545776040059014),(1224,9335137998013403193519),(1225,4243016879570600378390),(1226,2176963526167573512214),(1227,1139543211977187537),(1228,3416411),(1229,1058452027854938254),(1230,131954281717937),(1231,2744607),(1232,1121528812326477993),(1233,136355549806721),(1234,1058448728514551943),(1235,1013423729370775712),(1236,9335137998015013806255),(1237,8154433759264942268552),(1238,113813212414094),(1239,74962256262181963698995232),(1240,73148646144809542489735194),(1241,1049444828600205472),(1242,13208413754460270542886),(1243,1008926173768187931),(1244,932347939015483531),(1245,9150670557827942449320),(1246,11806479223652350353440),(1247,1035930179346415643),(1248,70370891841550),(1249,100616522227758),(1250,172634801659954),(1251,1040445877024571527),(1252,4722848418062922276934),(1254,3449203),(1255,4280162589089502519322),(1256,8634058125027579117706),(1258,4612194984015663063088),(1259,623996742093032377854448730280),(1260,623996742093032377855052742828),(1261,8634062630277010899082),(1262,579423645832091459789945266202),(1263,8486484158686758821927),(1264,8633913992795529773222),(1265,5111781296717240300404234865836184),(1266,576527279736946744),(1267,113812742193233),(1268,940910600448647946072283291755),(1270,1010197762295328988562492948512),(1271,101716906614956),(1272,6899915548466227757198),(1273,8633918497494601515146),(1274,17833685210871661313736710),(1275,1918659564040838266886),(1276,32340684347767820887670790),(1277,3416435),(1278,11142315338119445266446),(1279,55616786528941771532173446),(1280,9150639008432972570679),(1281,828762947891413043),(1282,12987070844371908952093),(1283,13651153631026661179442),(1284,8633913992245169733770),(1285,9298086821201158496334),(1286,114859759342597481028821024),(1288,12886179873),(1289,9150639005139001606187),(1290,133053122240658),(1291,132505379938511),(1292,13208332681418425950255),(1293,4746623645331282112059538298757146),(1294,129207784136843),(1295,1058466322848465038),(1296,8892393616199191724208),(1297,129207784038539),(1298,6490985162157264901185089604812832),(1299,1139543212648317098),(1301,1504313881341321230),(1302,1058448728581857422),(1303,1139544862318485724),(1305,2040035),(1306,15235211379),(1307,1859767),(1308,7600851288121429680262),(1309,1117027414004408500),(1310,111834973357709642949214290),(1311,990912328639144083),(1312,3481963),(1313,856725237389638863760793190426),(1314,11745468558),(1315,96218677321870),(1316,8486322025257252348046),(1317,788221204657979531),(1318,9335169527061367455956),(1319,1414193508872806426),(1320,9298140911124588765262),(1321,3416427),(1322,544988887400448032),(1323,134706416476306),(1324,1085481323139809415),(1325,927843781712404495),(1326,13355960682153647882282),(1327,1080977167783157775),(1328,139101174399144),(1329,1013430327178813600),(1330,1085491220020134095),(1331,136901614207105),(1332,1121520015226773657),(1333,1085491219952566425),(1334,1121528813467689120),(1335,157239759601690),(1336,70730646945145091490701512),(1337,62126769430560),(1338,1013424279059439769),(1339,66800678634040638034854036),(1340,995409880751382726),(1341,9150670557827942711496),(1343,136904298930380),(1344,8302030243050049241230),(1345,264950300866598327018450124818),(1346,123709890977992),(1347,576523980396781594),(1348,886434588447054839993682411584),(1349,316944990999682051575329800210),(1350,131957302051020),(1351,9335151511563212128460),(1352,123709286916303),(1353,1085491219147604166),(1354,106115020226720),(1355,132506252378321),(1356,123709555318944),(1357,1117016416404635800),(1358,123709823721632),(1359,9335169527061367455961),(1360,224306882355276),(1361,1089991519904153746),(1362,1053969871657287846),(1363,1058466322915647686),(1364,120410617782426),(1365,157232310468633),(1366,123709622419609),(1367,563016481593032760),(1368,576514084792107040),(1369,576511335945879578),(1370,4722848418613416312911),(1371,27506161805062804009533446),(1372,123158255804449),(1373,9298276025712023183453),(1374,139104597278893),(1375,8634067138824709456076),(1377,1441220604597829664),(1378,1080987619922960590),(1379,1135037413930541228),(1380,7505387883296789250697935456788507),(1381,1085497268139204777),(1382,13356005721448725102666),(1383,173176772624410),(1384,4722803375469108658198),(1385,856725236208822016331158773818),(1386,9298244509318241820880),(1387,12765709902292852490266),(1388,8670987648569691291822),(1389,563003285104230429),(1390,1139539913509396685),(1391,1139539913509298381),(1393,136902151184556),(1394,4612208489316584456224),(1395,13577312604388730871887),(1396,515045622976736181873918869526),(1397,396355253806825498),(1398,12987052816778052313120),(1399,70374650331158),(1400,3408000),(1401,8117553795113699328138),(1402,76473192009125538680750227),(1404,576529479565672540),(1405,1117024664016519257),(1406,1139534414675976345),(1407,9298240006267967471818),(1408,70372704010266),(1409,4722884429266077171738),(1410,114363102478471),(1413,1139531115805499549),(1414,576490992228941846),(1415,576517383058481174),(1416,157233854021658),(1417,130307229155533),(1418,37481017459623294560436276),(1419,13208413754460270772294),(1421,3357676757270204252189),(1422,8671005666267071373512),(1423,1058469622188753101),(1424,1558296054712582203),(1425,6937411063155642406598052764311628),(1426,27506124911574656590430214),(1427,3357681263619953197062),(1428,986403780672577675),(1429,170428060852274),(1432,563016481593196636),(1433,1139544312227045589),(1434,123709354016928),(1435,576510785048805395),(1436,1035948324778795213),(1437,12322934004627232383050),(1438,12618117938603604172822),(1439,1751956884660830218),(1440,68723839205408),(1441,1288079524898275357),(1442,76473708761182573151494313),(1444,8634058125577939419334),(1445,9298244509318241714380),(1446,9335147004664445804751),(1447,9335137998013805887662),(1448,1842129479904903178),(1449,1612345298024603689),(1450,3099408830539973672970),(1451,100064148324378),(1452,8634112156672665083962),(1453,4206335084793312657414),(1454,4206317070394803175430),(1455,8117553796211801292946),(1456,576496490189815840),(1457,186368428949510),(1458,86446682307337513307734038),(1459,1441222253865271325),(1460,3408064),(1461,990912328639324365),(1462,96768768434215),(1464,70370891874326),(1465,9298212941231439978587),(1466,856689267197407851383156326406),(1467,8634062628076712550547),(1468,68727262158939),(1469,986402131270672523),(1470,12618554831199376441414),(1471,126456051843095),(1472,1080983769819512859),(1473,114852675792885822756905011),(1474,11437526291493953937430),(1475,9298240006267967611082),(1476,1008911879848329249),(1477,3357685767219580559378),(1478,544988887132012576),(1479,1824001281002430474),(1480,15906717917),(1481,76473450479738995181469900),(1482,13651153631026661310514),(1483,8633760840166997958711),(1484,1058466873409667279),(1485,534850550051423518200377278598),(1486,1139534415481405600),(1487,32947139645564275264667654),(1488,103371644061172647422713878),(1489,563012083009781840),(1490,4612194978516896579613),(1491,30830486416546749686562822),(1492,76473745650166570851860680),(1493,120960977616923),(1494,120960977551387),(1495,9335174027361318961352),(1496,76171182131347190535807180),(1497,9335169526511208628397),(1498,76473450479738995382894798),(1499,7383693401798483610300883088785451),(1500,25390357139784014084825098),(1501,508960090381549647),(1502,114852565094406983399596124),(1503,67133519155187911042231414372339908647),(1504,132506990485703),(1505,132506990485680),(1506,12619077197076688879623),(1507,1504253408134668358),(1508,8634058125027579355278),(1509,1085495068377948360),(1510,130305953980587),(1511,1378133375638200343),(1512,222108463186019),(1513,8634112154473641828406),(1514,1085473625417875616),(1515,1630361895557636173),(1516,83571004416057),(1517,8486322025807008301102),(1518,30829305680793252013359110),(1519,76473192009122789901680778),(1520,8929066404872709161106),(1521,74961887183172657987985472),(1522,1089992070801293514),(1523,1090000317541212365),(1524,1085491220020101280),(1525,11806479223655571660841),(1526,1540287703315791951),(1527,175926222913568),(1528,136354274476065),(1529,13577366650333038387277),(1530,121510599188622),(1531,9298244509318174744777),(1532,73148646149313139567640714),(1533,73148646153823889913397452),(1534,11142342363015744405542),(1535,16980074664),(1536,75263786704774878870053000),(1537,136349642858551),(1538,1139544862318362829),(1539,120960977551443),(1540,188024206442515),(1541,1085496717980852429),(1542,136903761952921),(1544,76473450479738445022986409),(1545,136901614207129),(1546,284744042610167870445854998534),(1547,1040445326731919498),(1548,986391133134340230),(1549,32039854998553744164143110),(1550,17531343052985563827470346),(1551,576524531696156754),(1552,1612416766616059942),(1553,6789226075724600008847),(1554,1932107468168167494),(1555,842273747645841542),(1556,842273747646120104),(1557,1085494515534741673),(1558,576527279267119136),(1559,130306826453197),(1560,12953387165),(1561,986403230916870298),(1562,76171255940846431783051471),(1563,1035947225267167434),(1564,1058466323519627468),(1565,1089994819580321997),(1566,921139219441970303187357958226),(1567,508960090113040416),(1568,9335137998014544224463),(1569,9335174030111171772494),(1570,616566985831266862540575596744),(1571,9150666050926625685601),(1572,103375185313602399072010312),(1573,9335142501614574313625),(1574,71031291808897980798419078),(1575,8966171583096624423118),(1577,1842034374364004401),(1578,1058470171944280203),(1579,157233854021646),(1580,120409073868934),(1581,9335151512113035042992),(1582,11806997176645314805792),(1583,10201079865),(1584,1094495119531794579),(1585,37783396483986388673036367),(1586,5111783787106199810167835981381839),(1587,8855365002463449587776),(1588,1288079525166899232),(1589,9298244509318241714379),(1591,1094477525197996179),(1592,990912328639144115),(1593,927825094242934862),(1594,2877899250978160459782),(1595,2877899253727140896778),(1596,2596455474971368998528150712025120),(1597,13355924648406880313355),(1598,544997684231733304),(1599,130306356682952),(1600,9335151511563212128465),(1601,936862535436583047),(1602,1540294300586934294),(1603,1540294300586934342),(1604,1116994972370542650),(1605,3394610777814538207261),(1606,9187568543526937108682),(1607,106114751733806),(1608,168780672630856),(1609,13356005721448724906026),(1610,114856808120269011021430838),(1611,1139547610023592096),(1612,1013430876330533017),(1613,70372703944730),(1614,12618608887593540714578),(1615,70729023428980979902242951),(1616,8634125667475641458857),(1617,103375628089504462335557650),(1618,69520835551190734189486122),(1619,1318502717786347765770225310580742),(1620,8043645193034236928064),(1621,1012673642373863717014589546528),(1622,1117024664621220017),(1623,6863017558368448618631),(1625,6899901992032109551670),(1626,1747432393037717551),(1627,1008919579114192929),(1628,4362534944),(1629,1819489987075645487),(1630,102816485294234),(1631,1049465718582927530),(1632,1053957225595887754),(1633,8892380109248801398926),(1634,932356186829086859),(1635,119861331779730),(1636,32039412254177976394047494),(1637,896312544523829383),(1639,120411087610010),(1641,74961702841851407391522968),(1643,76473487400253688972263598),(1644,1504246261309030447),(1645,28723388481),(1646,1049453076279804103),(1647,1049465169229701254),(1648,2878011856362208878602),(1649,12953542824),(1650,139104395853997),(1651,1288079523354746894),(1652,1139531116342476954),(1653,72845455409661261185933454),(1654,1139534414273028249),(1655,4362469408),(1656,9150670557827942441133),(1657,7084252335878412132379),(1658,1135012671227568284),(1659,14020102025498824892461),(1660,8929066404873044705419),(1661,70729023460506175280332935),(1662,503678055741790088286143465109240276279323),(1663,986402131404865678),(1664,9150638968851158327395),(1665,164380478373928),(1666,8634062628076712738963),(1667,576487143736950822),(1668,11437499272096421175334),(1669,10469515297),(1670,940943845723931660218104897634),(1671,3394610782212584636438),(1672,17833574512392270791196678),(1673,1010265462251925877840346210336),(1674,8486511180284925698087),(1675,9335146996416699236506),(1676,9298244509316563935374),(1677,1414162722278776874),(1678,1013428677307007133),(1679,1139534414742790297),(1680,1058448728514699406),(1681,1139531116342124698),(1682,9187491979584358441120),(1683,8634058074443668545626),(1684,128108541304966),(1685,1035933474257379361),(1686,1139534415279685789),(1687,126458401448070),(1688,13651113095330943262770),(1689,1121528814205796553),(1690,129207784546474),(1691,13824811023),(1692,1504258905759932430),(1693,576504186167099414),(1694,76170370280882236046180384),(1695,188022394601527),(1696,927843788289327131),(1697,1080966175620202523),(1698,1008892084880891931),(1699,138554371817676),(1700,932341891634372743),(1701,15033958433),(1702,136905037275306),(1703,12322934001327489499150),(1704,8855365002462174257199),(1705,927847080649941007),(1706,17531121683048928624328710),(1707,15033630753),(1708,8670951612624236003466),(1709,101716571013289),(1710,101716571029674),(1711,121510666330258),(1712,6862977020473640075402),(1713,9335169526511208620205),(1714,1139539913509036205),(1715,98967791927438),(1716,1135026963334570077),(1717,1053965470992777249),(1718,102815948431406),(1719,9335137998015349202993),(1720,1085495068646342832),(1721,1013430325232271517),(1722,1008926176184057889),(1723,1139543212648366256),(1724,62481180045574414184449226366842839073),(1725,9298276038911934242894),(1726,138554706436213),(1727,1139543212648317101),(1728,106390194929469433955590176),(1729,1139516820342177945),(1730,67706560945638417969184794),(1731,106115422888111),(1732,1058448726903808046),(1733,71032730812578761746538634),(1734,1058470170803527855),(1735,131956429406289),(1736,1135028616763613340),(1737,9298172442926029996188),(1738,1121502421899878560),(1739,896306371617738378730550288463),(1740,96768768532615),(1741,72844680538322124993282214),(1742,66194370797589734380273686),(1743,1085496717980590253),(1744,1139547610023583904),(1745,12987016787981905813536),(1746,15717659162145441464860687),(1747,1053944579802652841),(1748,13577348635934797389872),(1749,1139543212648267957),(1750,136905372786861),(1751,981890280205058075),(1752,1085491220020134100),(1753,916146359274931756155043266610),(1755,12765628834750780792858),(1756,990912328639144093),(1757,10201079841),(1758,13355929156955920621615),(1759,1540367427035611158),(1760,1058466322915647630),(1761,132503030833198),(1763,9335169515515353694236),(1764,136354475475033),(1765,13651108587333000847410),(1766,599233709292125306170753269963),(1767,130872714015390714592428087),(1768,1540287702913114167),(1769,1053965468308422745),(1770,3506368),(1771,10552375365460568571926),(1772,1121528811319795872),(1773,9335137998015013798062),(1774,1085491218744606873),(1775,1085491219280551951),(1776,128104850071694),(1777,8634058125027780444298),(1778,9298280541963685331113),(1779,8855364996965891448886),(1780,837769596718465051),(1781,1013430323420307610),(1782,109962438303881),(1783,927841582420713487),(1784,12215058455),(1785,846820508149536170097108516886),(1786,16913268865),(1787,96218407903247),(1788,1711436585461702748),(1789,68727597858924),(1790,562985691509047338),(1791,1080994218401956011),(1792,7464550728467797665528642026471471),(1793,1135030261869674529),(1794,102265051635847),(1795,819740904289173527),(1796,120406858768467),(1797,13208386729564038815782),(1798,1058466322848104590),(1799,130305752514731),(1800,1892466),(1801,9298240005718076661856),(1802,1013430876934512797),(1803,96768767614991),(1804,224308023345251),(1805,614091105900292572028834799814),(1806,1135033563760001095),(1807,1085491220087267537),(1808,2454461274771610029127131088437254),(1809,117580801586356887660675078),(1810,74962293209700666021634190),(1811,837770698042761351),(1812,579425459663898580501503492230),(1813,1062978719843836079),(1814,76473708761179823164465352),(1815,96768432914478),(1816,1747449987975569480),(1817,9298276032309361516649),(1818,9150598484838728335512),(1819,1121502421832769696),(1820,1058466873409658961),(1822,14462490573459618586630),(1823,8080516178031825715357),(1824,1711436585662947419),(1825,11584821018158692687911),(1826,1058466322848489614),(1827,777520040665255826518918438959),(1828,8855419053355559501905),(1829,1080987070502019162),(1830,7121253956603625078937),(1831,131954280636463),(1832,103371422700243763445039126),(1833,869290946088640665),(1835,13355924648408021327914),(1836,1085468127255675049),(1837,981870491076845706),(1838,1058442681200779430),(1839,1139543211708735664),(1840,12953255959),(1841,12987052816778656350240),(1842,106114617417881),(1843,7505115550093248009750285254524978),(1844,103372308143979643743551510),(1845,9150404784419448447030),(1846,8486515703133456908449),(1847,500184299868763656465291255862),(1848,10201784459),(1849,224852074258438),(1850,990912328102273181),(1851,1058466323049701515),(1852,28110587807869520008265734),(1853,279803768429039432424491483185),(1854,576510784042172430),(1855,837755301188075542),(1856,9298240006267967250602),(1857,120410617364555),(1858,68727597850716),(1859,108203325485551235583762511),(1860,8892393616749014556841),(1861,1040437628540108969),(1862,8670987643069649772678),(1863,8080516174183870578843),(1864,1013428676367556761),(1865,7626495532557135621407211329585192),(1866,1013416031379914905),(1867,1013416030842986649),(1868,75264561540101164989087905),(1869,11437499272096421175318),(1870,576504187979350030),(1871,70730204160208885702017159),(1872,1950129011758071840),(1873,8486430115490425069607),(1875,126447528566823),(1876,126456051392551),(1877,119857236893723),(1878,995415378242396303),(1879,576519580135317530),(1880,1056822),(1881,8486484121854260568154),(1882,8265123242997524987979),(1884,1139543212648112304),(1885,28110587830386968389304326),(1886,6510092344),(1887,1504245711217672239),(1888,11806492730053185962031),(1889,170428060852262),(1890,1288061932712206361),(1891,1013430876934242385),(1892,11807033205445018714167),(1893,91277847448039477437923375),(1894,1819518574713471015),(1895,1008919572671488015),(1897,1581110),(1898,815243352513650838),(1899,1013430876397707463),(1901,1013431426757140633),(1902,284758549830683712087677796358),(1903,544971292731113504),(1905,1121528813400367233),(1906,76473524293741836055969961),(1907,1824026575072108616),(1908,1837537373954220104),(1909,1117024663614005338),(1911,7708226811946787259666526789640240),(1912,1094495670428459155),(1913,1914089222441812010),(1914,1058466873409659027),(1916,16644964481),(1917,932345739992227975),(1918,8782600290678451883182326737420302),(1919,1058466322915647623),(1920,114362497228815),(1921,213858971246598),(1922,8892389113150192607367),(1923,1085496716705767594),(1924,70370489188366),(1925,8043645190834743615543),(1926,1013430325634900122),(1927,1035951624051876045),(1928,8302021235300837630105),(1929,792729753094307879),(1930,265735469504053262),(1931,1751930493160538122),(1932,1013429227197423769),(1934,126457729998987),(1935,70730646931584805994356750),(1936,9298244509318174343337),(1937,1085463728806281351),(1938,4612231016110881308737),(1939,76473708765680674817704089),(1940,1013430876934668495),(1941,12765583798204147130397),(1942,4722848400468722704410),(1943,1121528813467697312),(1944,10200997911),(1945,1292596318933803034),(1947,891425031574052344718489354278),(1948,981886985562406939),(1949,767614100285683728870908674075),(1950,2029376059480614297610),(1951,2176950012070290743302),(1952,4549855657513092737182362124116101405744381958),(1953,213858702778378),(1954,8855473083357954695207),(1955,576519580135342127),(1957,1121520016233693344),(1959,128104447197230),(1960,61479310120983581885907971940762877992),(1961,222654258888719),(1963,1139543212648169648),(1964,1918673077040220094479),(1965,1085495068646301872),(1966,1058448728111824942),(1967,1842015682263474191),(1968,16913465473),(1970,1414189110826254383),(1972,1842002485707882502),(1973,1117015860943790113),(1974,576519582752784426),(1975,4722884455657577725994),(1976,1010267275345448851108805279782),(1977,33853944816841031007215656),(1978,33853944816850376856051752),(1979,563012080190742560),(1980,1013430876397731993),(1981,10551947481162623344672),(1982,2398310943704054120463),(1983,1010265462251799767703387111453),(1984,106115288506521),(1985,113809051148334),(1986,9150404801458388541468),(1988,76169411027718040785748122),(1989,932341891634348167),(1990,129205167022126),(1991,96768164479022),(1992,3288653839),(1994,1490967),(1995,138553095626845),(1996,96768433111086),(1997,252231819058216986),(1998,932341341543014539),(1999,73450914353572713774268550),(2000,11610996782),(2001,27203745788116975902408719),(2002,576510782230208526),(2003,932341341542989959),(2004,10469728283),(2005,157239759790112),(2006,1288149350664822816),(2007,132506251927576),(2008,1085491218140602401),(2009,1499200),(2010,106114953125934),(2012,1824007880018452495),(2013,1558308699096301627),(2014,4722803382617142419488),(2015,576522881690370096),(2017,136343804387383),(2018,132504104607790),(2020,136351656190009),(2021,96766553079847),(2022,1080983767806246939),(2023,200662080110598),(2024,25390246441301327309316143),(2026,14315218390085811142728),(2028,576510784042172438),(2030,157785422086166),(2032,19647221518752543628550150),(2035,119858981978135),(2036,27506161791550352840015878),(2039,4722803382066446860314),(2040,139100771680424),(2042,76169041687463665823301664),(2043,12482994203),(2045,4722803382065238900765),(2047,198465539989514),(2048,19647073944799953952104458),(2049,576523978181894170),(2050,100615582834826),(2051,1612345298024783910),(2052,103371201222221288081719318),(2053,9298240005716868702286),(2055,15089729417609965043752),(2057,13651108582384392953911),(2058,53330676416541),(2059,2039922),(2060,1135039612953886896),(2062,864759304283488283),(2063,9298023770806375309376),(2065,108203104088588605979025455),(2066,31132939250394243316989962),(2067,1288061931168702478),(2069,869297544232173721),(2071,10469777441),(2073,1558308699096301594),(2074,132503030800430),(2076,86447494243346117275418638),(2077,10469466139),(2078,62266542601580736218923030),(2079,307042983687456023622700843014),(2084,1245207),(2087,9335137998015349399721),(2088,1117012566838542363),(2091,16644243545),(2092,86445796998759657125822496),(2094,9298239962829606887517),(2101,986402131403825167),(2104,4243161012901758894102),(2107,623995230898868868974619549850),(2108,139104597409885),(2110,1135026965348057115),(2111,1288149344155074582),(2112,14630215707),(2113,14631256091),(2114,1288149352677900310),(2122,1058470170803527819),(2125,9298244509318174482601),(2126,14905478146905801613352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573931 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ac20ebc25105c9 0x13ee7b081318262 0x145e27d83090071 0xe22d9c1311df1) (w 0x4c47b0851714c2 0x13ec8278ef88a2f 0x4c401c80310a2e 0x172611089f48b87)) (q (w 0x2d1477282fb19ad 0x145c27d85c30b66 0xc40fd80390262 0x259c1e6851a8263) (w 0x4c40ab85ad1bba 0x3d840188ef90072 0xf3611e8e968063 0x1c00e812501a9))) (q (q (w 0x148c4d5837b007a 0x125c0ab8e910a3e 0xe4098803105ae 0xc477182c10063) (w 0xc6018894d0072 0x20442518f331d89 0xec427882910c2 0x28cc2c6403d8072)) (q (w 0x1f4c1e089a30263 0xc5a160c67909f2 0xe417d830f107a 0x304477c431780be) (w 0x28cc09e831709ea 0x1634184830d02ce 0xc5e33c80390582 0xf0672f84e71345)))) (q (q (q (w 0x19e42c68a33062e 0x13ee7ab8ef8862f 0x28844d1451781c2 0x19e428b84e70742) (w 0x95c21f8d388a2f 0x3346c785710ad6 0x139c1d086330d92 0xe419382fb0076)) (q (w 0x16ce2128b1a887f 0xec3648e4b0362 0x31405245c38072 0x2c2e1815709ea) (w 0x10fc7568073021e 0xc9c31887ff04de 0x17c18b83850a2e 0xbec184830f0076))) (q (q (w 0x1fac33c80391246 0x6cc160813d0062 0x14642a58e98814b 0xca401887eb0076) (w 0x322c0d8410f8072 0x18c40878e4b019a 0xbec18783850752 0x1fac33c89230986)) (q (w 0xc9c0d982c10062 0x19e4098410f8072 0xb8c38283d68263 0x15c42b582570692) (w 0x18cc36480cd1b1e 0x18c427383a10ffe 0xc9c0988385021e 0x6cc01c82fb0076))))) (q (q (q (q (w 0x37846bb40cd814a 0xc2418681671346 0x43e01887eb0072 0x334087851909f5) (w 0xf9c1c140a5814a 0xf042f08ead1346 0x59c51981a50346 0x85410b85910b1e)) (q (w 0x1fac33c8309061a 0x29605280390062 0x294197830d14cd 0x43e77c80cd8072) (w 0x1fac39885691375 0x19e401c82fb0062 0xe4052832f021e 0x1cc44d1410f819a))) (q (q (w 0xcbc066810f02ce 0xc3401887eb014a 0x29601c82fb0612 0x14cc5c9807716bd) (w 0x3a24772862b1bc2 0x28bc2d68d77209e 0x59c17d830f168a 0x2534184830d014a)) (q (w 0x29601c80310fd6 0x3be2066c5fb0cf5 0x1af462b40a5814a 0x8540d982e30e16) (w 0xc340b38d95027a 0xe418480310fd6 0x18c43ff825700be 0x30340ad410f814a)))) (q (q (q (w 0x34d433a866514fe 0x43c10881a51a9a 0xc240b38d95061e 0xc43f5830d15c6) (w 0x1fbc05280391466 0xec3f6803905f6 0x264c3f7410f8072 0x5a410b81b30176)) (q (w 0x1ffc17d810f0432 0x29401887eb0c62 0xe401d87ed0072 0x29411a840c814b) (w 0x29601c80310fd6 0xc4087c7710fd5 0x4c601c8309061a 0xf2c0b48eab1329))) (q (q (w 0x1fac547867b03de 0xe417d830f0062 0x1ffc12b8131014a 0x3aac4e7803c82b7) (w 0xf601c82fb061e 0xf45f28f291b99 0x1824312865b0a3a 0x1ffc74c80bb02b6)) (q (w 0x29417d86311942 0x365416a8a69064e 0xc43f58131081a 0x1dc10b403d8072) (w 0x343a0adc0310fd6 0x3d6c77585bb20f2 0x37c40ad8ca10bfa 0x2421a843303ba)))))) (q (q (q (q (q (w 0x29417d830d0076 0x4f474a841b007a 0x4c401887eb065e 0x327c005415b8072) (w 0x1fac0ec82151f3a 0xe417d830d0062 0x1934447426f814a 0x1d3c39c8d3f0966)) (q (w 0x2c4437c86b90d76 0xfcc28c8c4f1d56 0x5a42f38d7100be 0xc3c10a8785042e) (w 0x3be474a8df1014a 0x4c4197813d0076 0xf401c86370836 0x1742160c0310fd6))) (q (q (w 0x179c6b88519189e 0x3be41608ca10366 0xc3c01d8df104de 0x18dc01e80a505f6) (w 0x1fac197813d1d2a 0x56c01c81310062 0x56c3988ef882b7 0x1fac01e840d05f6)) (q (w 0x369a0adc0390062 0xe401887eb05f6 0xf477c426f814a 0x3aac12489948583) (w 0x7bc310860702d2 0x17846f885190cea 0xb046508f5b0bce 0x14c40ad826f065e)))) (q (q (q (w 0xbec187803b0c6e 0x1fac2068e97014a 0x56e09880390062 0x17840f781830c79) (w 0xc43f5803b1942 0xf420680a505f6 0x7be01c815b0262 0x30c79880e306a9)) (q (w 0x3a5c187813d03de 0x4c401c803d081a 0xcba01ec15b0ffe 0x29417d803d1b4e) (w 0xe401887eb081a 0x2964a6803d8262 0x293a061c6bd1621 0x4c4248813d159e))) (q (q (w 0xf419386310ffe 0x38c01c8309014a 0x294193830f0362 0xec3f68039007a) (w 0xe417d87ef0072 0x4062052cf61007b 0xf0c54941319366 0x6c601e86b082b7)) (q (w 0x179c6f28a331d19 0xf401d878512ae 0x85c10a8025014a 0xe401887eb0472) (w 0xf435880a50c66 0xcbc0f68ae283df 0xe411c81ef014a 0x37d2018c0310fd6))))) (q (q (q (q (w 0xf40d880310a82 0x19a460f4031814a 0x19f45208583156a 0x359a01cc031071a) (w 0xf60e88cbd1a42 0x21ea052cc6f0ffd 0x6c644088790f46 0x7be018848910f5)) (q (w 0x2c0455987cf1705 0x3bba137c03111de 0xc7c15a82b90b46 0xb063928c530062) (w 0x21f20f3c1e70fd5 0x1faa18bc03100da 0xc2c3a143559342 0xc4760430b9712))) (q (q (w 0xea60188fbe8707 0x307a1e0c6610fd5 0xf2e01884250c16 0x2be2206c0f505c9) (w 0x10ce01884cf0b42 0x10fe079838f095d 0x21ea244c0ef117d 0x2e2c1ed44919512)) (q (w 0x95c15286d48967 0x8cc72e44f58332 0x95c1018b0c89f7 0x1ffa28bc0311606) (w 0x17ac29a4519923a 0x150630287fe8a6b 0x1ffa2a5c5ff0ffd 0xc4192456b8c02)))) (q (q (q (w 0xc7e018831e864b 0x144a138c5eb04e1 0xc428745138062 0x15c601886548a1f) (w 0x19422c8c0310cad 0xc432945a18062 0x10be21787fe8b47 0x10f221dc5eb0875)) (q (w 0x10d43ff443d8bd6 0x16ee30187fe886b 0x17322e1c0310ba5 0xc433545cd8062) (w 0x174e01886708ba3 0x19b22e7c0310b9d 0xc428845fb8062 0x17fe018866e8a23))) (q (q (w 0x1ffa300c5eb0c79 0x9ac3ff45fd8bfa 0xc86018832084d7 0x24e22eac0310ba9) (w 0xc44e046038062 0x181e2f58a568c0b 0x28ea299c5eb0a65 0xc435546218bd6)) (q (w 0x18ae0188ab08c47 0x1eaa318c0310e35 0x2ccc3ff46378062 0x190e01888f28c7b) (w 0x1e92326c5eb1499 0xc447746518062 0x195601888f08ca7 0x1f7a32bc0310d8d))))))) (q (q (q (q (q (q (w 0xc457846618062 0x19b6018890c8cd7 0x2ad2337c0310cf9 0xc430e46718062) (w 0x19ce0188b708c3b 0x2f9233ac5eb17f5 0x31843ff467d8bd6 0x1a262f58be68cff)) (q (w 0x2a7a346c0310fc5 0x17ac64646ab8bd6 0x1ac62f58c348d5f 0x23da35dc0310db1) (w 0x345c3ff46c78062 0x1b662f58cf88d93 0x23e2316c5eb0c59 0xc460f46db8062))) (q (q (w 0x1b862f58d7c8dbb 0x3a62353c0310d4d 0xc458046f58bd6 0x1c160188e9c8df3) (w 0x15fa383c5eb1e4d 0xc47a3457f8062 0x1c2e2f58c3a8e13 0x3dba38dcef10ffd)) (q (w 0xc468347318062 0x1dc60188fbc8e87 0x34ea3b9c03112ed 0xc47f747938062) (w 0x1e960188c9a8f2b 0x400a3d5c03115a1 0xc463c47d38062 0x1f0e2f587c28fbf)))) (q (q (q (w 0x122a3f1d0770ffd 0x17ac733448b8062 0x21f601889e4907b 0x311a45fc0312079) (w 0xc47ec48c78062 0x13be2f584ee91b3 0x53a477c0311295 0xc436f414f8062)) (q (w 0x23c62f58a148dbf 0x35ea479c0311565 0x17ac12148f78bd6 0x23e60188d808487) (w 0x2a1a480c0311d41 0x9a43ff490d8062 0x24762f58bf884d3 0x2d821e3c5eb078d))) (q (q (w 0xc477e49238062 0x250e0188b669273 0x2a2a4a5c0311605 0xc4587494d8062) (w 0x20ee018883a92ab 0x3db24bbc0311f49 0x1f743ff498b8062 0x240e01889028fbb)) (q (w 0x23124c9c0311ff5 0xc46ce48c58062 0x26860188f08932b 0xb224d1c03115dd) (w 0xc44af42c98bd6 0x22362f5888c92bf 0xd4a1c4c0310711 0x17ac5f043538bd6))))) (q (q (q (q (w 0x11662f584589367 0xb6601885eb05b1 0x1f1a4e0c5eb1895 0x18bc3ff47c78062) (w 0x272e0188cf68c5f 0x3c7a4e7c5eb1545 0xc45ab49d38062 0x26c62f589b093cb)) (q (w 0x1f5a4f5c0311e59 0xc473e47d78062 0x28560188d12941f 0xc8a514c0311efd) (w 0xc451243238062 0x1a060188680944b 0x2772518c0311d5d 0xc43de49dd8062))) (q (q (w 0x1a1e01886868f7b 0x175e2f580310bad 0x1ffa3d6c0310f59 0xc42b94a3b9f3e) (w 0x184601886108ae7 0x1ffa4acc5eb12b1 0x23f43ff4a4d969a 0x27b601889ec91fb)) (q (w 0x63601885eb0319 0x2cda2f5c03115d1 0xc46554a578062 0x299e0188c2c94c3) (w 0x2722129c03104a5 0xc46bc49c98062 0x2a1e0188eee94fb 0x39fa12ac03104a9)))) (q (q (q (w 0x3343ff40318062 0x1ffe7e487f0819b 0x395a544c6a30cc1 0x21cc4388a8b8a52) (w 0x8e40984a9390ee 0x2a7e32987ce8263 0xb9a551c2ab1971 0xb9e07584d10afe)) (q (w 0x143c10e881b0ee9 0x14a4779457f930e 0x221c444881b8cde 0x240c7598584930f) (w 0x2272558c66f1482 0x17ea559c89308f6 0x240c4264ab58bda 0x1b6c4324ac190aa))) (q (q (w 0x9447b24acf90ce 0x3cc2568c6570d52 0x15547054ae182ae 0x279e02f89e695c7) (w 0x219c43290231091 0x2bbe2008e7a95d3 0x21dc43c90231095 0x218c61f885e95e3)) (q (w 0x95c3184af790d2 0x2c060a1882e95f3 0x4ea4f5c25713d5 0x13e424d4b0380d2) (w 0x12dc227867c8937 0x2c1e0ab8df089f3 0x182c38684df0bf5 0x2c263a7866089bf)))))) (q (q (q (q (q (w 0x11c8194b0d990a 0x38c434980f3026e 0x2e45c6862b06c6 0x1d7c35e8b0d0166) (w 0x39bc3f54b0f8cda 0xcec22f8a769633 0xb6e14282da88bf 0x17ea58dc13d1ca5)) (q (w 0x256a389c7131302 0x2eca0d7c155035e 0x405c0f8895b9c22 0x1a9c1f98d32965b) (w 0x130c273897b0fee 0x13cc27387bb0b72 0xa3c2fa4b2f861a 0x219c5ac8e0b1972))) (q (q (w 0x27343c0886510ba 0x37425f4b338cc2 0x12fe12b87d30bee 0xefc25f87bb1665) (w 0x2734304831319ca 0x2ebc2a9830d0cc2 0x14cc5138db10ada 0xc0c2dc8dad03da)) (q (w 0x2af43318625165a 0x16e40f885e1165e 0x5342088862897f 0x208c4878cb9027a) (w 0x247c456414d90ba 0xb8c3848a1310f2 0x1bec354814d04ae 0x358c6ed87eb0cae)))) (q (q (q (w 0xc0c186828d0a66 0x17de59684bf0626 0x284c1568e47063d 0xb8c37d87190fd6) (w 0x373a18fc2570d52 0x3f0c596865703e2 0x12fc1818657063e 0x32fc3f5431f965a)) (q (w 0xc7c43c87090c4b 0x17840f6830d04ae 0x2cb40f885b90bee 0xc0c186828d029a) (w 0x163a0a6c4bf0626 0x17dc2f0814d0a8a 0x5362dc81f103da 0x146c18683130f75))) (q (q (w 0x7c42f4431f827a 0x115c24d833d06fa 0x188455e85b9119e 0x179218fc165063e) (w 0x1eec2dc863d152e 0xc7c189830d03e2 0x3cbc4cb8c96863f 0xc9c6a54457827a)) (q (w 0xc7e18f8457063e 0x1ee43c789130889 0xa9415486c50d42 0x170424dccb908af) (w 0x1e0418f81e10cce 0x255a25fc661139a 0x12fa0e4c1610392 0x14cc6bf863f1216))))) (q (q (q (q (w 0x12fc181885c897f 0x32e442e44bf861a 0x1fe22a2c303121e 0xc7c1468545097e) (w 0x1d1c3e944bf861a 0x289c69384568a8b 0xb8c15680eb0366 0x199c2e08321149e)) (q (w 0x95c299831f03c2 0x1e0432b86a90e32 0x12fc2a28661139a 0xc343f8814d0626) (w 0x115c294882e81d7 0x7b465c8a27055a 0x27342a280eb104a 0x14cc25f86610f02))) (q (q (w 0xc7c0f086670b82 0x3ae0a6830d0626 0x13fa0f0c98309fd 0x7b632b871912ce) (w 0x1a9c0f689671305 0x21ca0f6c28d0986 0x18242d182ad19e6 0x154c40081ed157a)) (q (w 0x293c2f08bc307e6 0x16e46d681f119ca 0x1aa40758313063e 0x53433088e50cae) (w 0x1444431414d861a 0x182433d84c30ad2 0x1c5c472893d0b46 0x243c42e83210e2a)))) (q (q (q (w 0x5342f0855310da 0xc0c0f88ce507e6 0x16e414680eb0c66 0x256c075c30d063e) (w 0x3ae0f880eb202e 0x5364248a0f109d 0x31f20f6cab91a95 0x145c4d0430d88f6)) (q (w 0x1d2c09e8086863f 0x10942558c84810f 0x20a40a188928957 0x1c240da8bbe897f) (w 0x5c434e877b05c6 0xa6407880ed02e6 0x1bec12b831f0c62 0x19844e686570d52))) (q (q (w 0x13fc09487d289ff 0x145e33c8a3e89ff 0x15161b583470a79 0x252a2b4c4251891) (w 0x11e455b40f981f2 0x17a64bf8e628b73 0xc822fbcabb1151 0x1ed43364621855a)) (q (w 0x21cc42088248c7b 0x6c443f46639102 0x1b16268879a8363 0x231238bca9f1bf1) (w 0x71a3a3c621127e 0x13a46dc479b83ca 0xab423d85ca8f6b 0x4f40938a109047)))))))) (q (q (q (q (q (q (q (w 0x1d6607a87589083 0x237a467cdbb0fe1 0x415c23647598eb2 0x29c31a86610e9e) (w 0x246a487d0050836 0x18e46a5891389d2 0x3fa48fc13d0076 0x331c6af813d0a3e)) (q (w 0x1d6443140ff923e 0x10f41b6491f9126 0x2eb4339493f8126 0x29c1b6843b08a2) (w 0x24fc1d18e7101fe 0x10ba07fc093121e 0x3240fa8a910c02 0x3de2228c0ff0126))) (q (q (w 0xfae1f584b10736 0x9c4487cf890061 0x4f40a98163151e 0x12d428f857b0c0e) (w 0x102c4b18f19081e 0x26b47888aa51c22 0x29c22889c707e2 0xac50f8029018a)) (q (w 0x3fc04980c90046 0x380472781ee88a3 0x194c6f087a70fd6 0x154c3198ba90aee) (w 0x114c0a980cf0cca 0x103c2038c990a3e 0xfcc20589631522 0x314228849707d6)))) (q (q (q (w 0x324011802b143e 0x1fea1f5c0ff0126 0x101e3f687f92046 0x33c13881f7121d) (w 0x101c2a9866505a2 0x32400280c5014e 0x2822067c6610f02 0x101e33282d113e2)) (q (w 0x1fac20385dd1f15 0x140628d4b019e 0x189c06480230052 0xbcc01840cf879e) (w 0x17747c581df11e2 0x36c332813d02a2 0x1405380cf05ae 0x12c425a801d0052))) (q (q (w 0x181c0628c0d07e2 0xce420c8455143e 0x26b41f581f50876 0x24c064802b0046) (w 0x59413840cf81fe 0x5964d989f303b6 0x2322067c0cf202d 0x3b463a41db858e)) (q (w 0x1d4c6df41df8086 0x33c20d80a70cda 0x17a423640cf87d6 0xb1e45d88a308f6) (w 0x4cc0de825705c5 0x1d4c354846d12fa 0x1fac0b2866d0cae 0xfcc16384191986))))) (q (q (q (q (w 0x59670883790c66 0xb1e09e81f70e95 0x384421d845502ca 0x12d425880cf154a) (w 0x29c0fa83f1135a 0x287c01480050836 0x24c06480230056 0x1cf2067c3eb01fe)) (q (w 0x69c42080db02a6 0x7ac123811300ba 0x29c6cc8fa7134a 0x17600e8029000a) (w 0x1fb475487ff052d 0x1bec80b805d0fd6 0x115433686570d7a 0xcec1d68e111932))) (q (q (w 0xac011800507e2 0x357c21e84390192 0x3140678093198e 0x7d202ec0a701fe) (w 0x3fc064805d0832 0x33c21c833b0672 0x11ec55d405d8126 0x1d3c3b5846d0a22)) (q (w 0x21fa0b2c6b911a6 0x59448f41a791c2 0x44c1639017210a 0x10f422a833b0836) (w 0xe1421c8453145e 0x331c6af8a6507e2 0x1fdc7cb85108227 0x7ae329876b02cb)))) (q (q (q (w 0x4f46a5898501b5 0x7d41f9811303d6 0x7400280c5014e 0x331c53284550046) (w 0x10e4229805d145e 0x32401580cf1abe 0xfc200ec0ff0126 0x8c0158005075a)) (q (w 0xcec07f80c9003a 0x7604980cf0872 0x1fbc015c8d90fe9 0x160c0f28d5480bb) (w 0x1fec12a8802818b 0xe8c67f40cf8fde 0x3fe69b89a081b7 0xb4c4a041138fd6))) (q (q (w 0x7d660585ae83d7 0x2a1a163c0af1709 0xb4e151832f043a 0x10b2098c2fb0261) (w 0x18f4220808316c6 0x10c034834912aa 0x2caa1f5c6050ce6 0x12cc1ee44079306)) (q (w 0x10b61838e4c8833 0x10e627385bb0975 0x4e2228c4eb1751 0x1c6435f83251bee) (w 0x315460c8c4c8963 0x2b1421d44b3830e 0x12d6003832d0877 0x13ae03180f3026d)))))) (q (q (q (q (q (w 0x16be09a88d50641 0x3bfa2f4c4e90a49 0x34e5d883a101a6 0x42e25e80970215) (w 0x1fac4838d21031d 0x5860b0883e8c0f 0x98241fce7908d9 0x315c14c8ec30086)) (q (w 0x210635f86fb1622 0x2142487c9e10fd5 0x1db42e8491f9fea 0x2c522e8c4c91266) (w 0x190a263c4c7098a 0x1c44347493f867e 0x194349468f8ca6 0x1247a1406580d6))) (q (q (w 0xc6c347406b862e 0x4e47dc81348d1f 0x3bc0098ba69283 0x19cc31e84790086) (w 0x256e2128b0d0c0a 0x156c29e83650b41 0x25fe5da8daa8ab7 0x16424c2cbcd0c99)) (q (w 0x2f1c38e49978aaa 0x1c1425484af0086 0x109423f8477156e 0x26b623d8e62934b) (w 0x195a4e3ca67111d 0x3d0c71849f18d7e 0x1af41fc84eb150f 0x2a7e33686c70c56)))) (q (q (q (w 0x141c71883651391 0x11e423a8ab68a0f 0x25d64bf89749393 0xf211bc2370bcd) (w 0x315c588805f01ba 0x336439d8dd4956f 0x1ad635a85d29573 0x409a55eccb910f5)) (q (w 0x9440f181991b4a 0x1e9455e81ef0d7a 0x21a433686730df2 0x7be43d8d0b1062) (w 0x1b1a55ecd8f07ad 0x1a72562c9a307a6 0x2cac14c8ecd02ee 0x350c0f74b158176))) (q (q (w 0x27f47be874283df 0x3262596c66f12da 0x14a445b4b2f89d2 0xd245e386a69667) (w 0x1b44550817b07ea 0x1a4562869d0d3e 0x1e4c339860501e2 0x852368c66d0e76)) (q (w 0x12845f64b37938a 0x19b439d8418968b 0xb1a5a3c3f30833 0x235462b4b4d82e6) (w 0x3b6c48d4b578c42 0x1faa5b0c1531a3a 0x297c4d04b63956e 0x269e19f89a694bf))))) (q (q (q (q (w 0x2d9e1c68bb71cad 0x24cc13c836b098d 0x1dac2b885910a1e 0x25cc35c88d311ca) (w 0x10121b5c1350c6e 0x1c7c7a1874109d6 0xa5a263c4c51c62 0x1fac7a286570df6)) (q (w 0xf4409b459190ae 0xa1e08a82868c6f 0x2c1a38fd0170fb9 0x13dc79747418076) (w 0x1f0e33387c289ef 0x13ea3eec1431325 0xec4f144fb8a9a 0x264e15183248a9b))) (q (q (w 0xe8c0048f1d139d 0x3ec450849e386da 0x278a5b7cd4b160f 0x29cc3fe49e38c76) (w 0x2e0e67787f096e3 0x38c3d24b85843a 0x1c647e483209713 0x292c67f4b8b8cae)) (q (w 0x1c434a8cc50a9e 0x2c42038c3a3000a 0x18f22a7c0bb1fba 0x33c3fe4a4b8176) (w 0x2e4e74288ba819f 0x1fdc23d8b0908d5 0x355c06c82d71002 0x278c064813d1a96)))) (q (q (q (w 0x106c1ba8d2f067e 0x2e9e002835f0012 0x28e09e80a3124d 0x28c2f48ba70981) (w 0xd7c697833906ea 0x32409e83a307ca 0x36c4f180050012 0x3247c080d88147)) (q (w 0x240028d4b13c6 0x32609e8d570e96 0x15206cc0371861 0x2dec06c80c906ee) (w 0x1c46a58d570e96 0x115466940558146 0x12e40938e15035e 0xe8c48984e9119e))) (q (q (w 0x15409e80db009a 0x258c2728a74809b 0x28e49380719932 0x13602a804d1422) (w 0x2402689cf1c21 0x3e54302404d8746 0x36c064c05f00ab 0x1812026c9e3009a)) (q (w 0x96414c40d98176 0x134081874a81b7 0x1340818a110146 0x49e06e89e48147) (w 0x13605189e3009a 0x28e0268ef50015 0x2f1c23c84750ec9 0x19bc39c86a70f8a))))))) (q (q (q (q (q (q (w 0x395a1bac6530ed6 0x19ba062c38d018a 0x119a1bbce0b0f06 0x2fd449643a3816a) (w 0x17bc0c243e594c6 0x2bc3eb86310cda 0x17bc14a40af8562 0x22720c2c2ad0ae2)) (q (w 0x28dc6c5429591b2 0x1f8222ac073000a 0x72c233c1670f0e 0x61c03980051ab2) (w 0x412430244b98046 0x58c13982cb119e 0x61c02f803b0972 0x115622a80070046))) (q (q (w 0x1c4435f8ac3033d 0x37f225cc6530cae 0xa8c3c882a10492 0x3a0410a44b98972) (w 0xb2c4678cb88ae3 0x17be01d82a302ce 0x17bc16188cf12c9 0x61c01d85710396)) (q (w 0x72e15186530e22 0x4741658a9d1209 0x139c702828502ce 0x1cc0e584b51aca) (w 0x18ec22a85330c6a 0xec3f88e2706da 0x203c26e89ce8397 0x4dc05680dd102a)))) (q (q (q (w 0x1cec32b86bf0c0a 0x1c1b788cf0cda 0xd244df81368597 0x409c41344b587be) (w 0xe1425ac4b510be 0xb2c5088e05139e 0x195c33686bf0e76 0xa8c50142cb800e)) (q (w 0x115226ec32105ca 0xdb431d81cb0596 0x72e01d805f00e6 0x16fc72c8d9b1161) (w 0x28d446e42cb830e 0xdb46ad81670606 0xec01182cb133a 0x61c0e581d1042a))) (q (q (w 0x10ec2738c708ae3 0x18ec150853311ba 0x7441b682cb0ae2 0x8c03984550396) (w 0x9ca011c187000e 0x26720e5c21913de 0x35840e582190076 0x61c0118907000a)) (q (w 0x176c1c941d1800e 0xdc40174273881e 0xb2e2918e3506fe 0x195c25c86bf033d) (w 0x86c0d9803b0fe2 0x14cc13982cb027a 0xdb431a82190c76 0x61c01181d1120e))))) (q (q (q (q (w 0x29642c58a7a833f 0x28445c143718792 0x87401d819f06de 0x8c0c381d10432) (w 0x86c139837112fe 0x146b081cb0432 0xdb431a863b0a66 0x8c483800703a2)) (q (w 0x139c6d5419f830e 0x29ec1be85de84e7 0xdc628e84f90b16 0x33bc3e3901f10fd) (w 0x2d7c150841b0492 0xfc1b782c31422 0xdc42098359005e 0x86410e821b0076))) (q (q (w 0x3c1431a863b02c6 0x35840e5819f04e6 0x8c4838007000a 0xfe0e8836d030e) (w 0x2ab415082830069 0xb2a139c1870586 0x2a14274827302b2 0x67c344803f1c3e)) (q (w 0x72c0e8836d0c6a 0x241c6b080070076 0xfe0c38023000a 0x1cd41a48c091f45) (w 0x8746778fb2833f 0x233c0c380230432 0x8e01f80c10076 0xfe32b86bf0e79)))) (q (q (q (w 0x9fa0e5c39118f5 0xad430c809d049e 0x1b3c34b83350d82 0x17fc2d5409d82f2) (w 0x195429d84471b7a 0x262415a86190b46 0x204349816d0f3a 0x194c3e787091462)) (q (w 0xb920bcc66f1482 0x19ca0e8c2e30092 0x3e6a127c6f90522 0x9ce43482571702) (w 0x203a13fc39d0ba5 0xb72141c88f0562 0xcbc54a85e7035a 0x4f428042918472))) (q (q (w 0x106c27642c39aae 0xb760a4885c8597 0x243219ac1491101 0x165c48143598986) (w 0x94e129881a86e3 0x109424489c90ca1 0x1d4c35e83490d1a 0x1c121bec66d0ebe)) (q (w 0x1e5c42b437f8692 0xac405589728727 0x2494310441384ae 0x2bb4543443b949e) (w 0x115635e893d09d6 0x11c21084870e39 0x3cac28785110762 0x1d7c49e81371642)))))) (q (q (q (q (q (w 0x21ba1d8c4cb0d7a 0x12e626184c91b56 0x1a9c75e811919dd 0xe5a08cccdb0c56) (w 0x2b5c47980470856 0x19b43af889114a2 0xf6c1d986a6872f 0x13b6336873b07ea)) (q (w 0x140609b806916e9 0x143e034834d07bd 0x15c643980f510b9 0x131e33984c70a01) (w 0xd94280c6931c61 0x12941eb83db0026 0x2a7a1ebc4eb01de 0x1af42758f431faa))) (q (q (w 0xff426344a58cda 0x1d7c35e83f507f2 0x7b40b344c78cda 0x162e0a3881c83db) (w 0x13fe01d84ff0fd9 0x27d22d5c2b118f9 0xb943d281b50376 0x1fd2172c6570d52)) (q (w 0x3c5406e80f51bd6 0x85410c81b300be 0xcbc0d082f90fde 0x1fea10acc31046a) (w 0x296c4d045bf8e2e 0x7942d3431f863e 0x17be58088a28bb7 0x186645281431061)))) (q (q (q (w 0x170a161c2c30e95 0x34ac45046519b1e 0xb7616e88628df3 0x1f4a19ac3351155) (w 0x2d8450847059d56 0x3744a5471d919e 0x1e4630585fa8f0f 0x11223cbc7ad0b45)) (q (w 0x39041378687141a 0x1e5426486830eee 0x194c388866b1302 0x1a1e01682f08893) (w 0x18542e685090ba5 0x1f6433485cc8a13 0xabc2d085090802 0x21f44c087a70f82))) (q (q (w 0xabe23d866b0ca6 0x186c0da828f05c5 0xa9449c80650d36 0x196371831d0552) (w 0x1dac46c88f90949 0xd8c289428f8ca6 0x135c7748aa108de 0x17c3ea8298894b)) (q (w 0x142632b86050df6 0x1b6a30ac0ef0ce5 0xe523cec0110026 0x12c4c543318662) (w 0x95c14c43958092 0x6640ca82048f5b 0x3b40ca86d08f8b 0x1f565888e9b0532))))) (q (q (q (q (w 0xa523ecc2a31971 0x225214ac481015a 0x321444e47e187d6 0x241e562860490fb) (w 0x18aa2c5c58b1151 0x13cc41549138996 0xc8446a8ab6924b 0xf43f549398fd6)) (q (w 0x321421b889e807b 0x223a3e4c7550f92 0x227445d88c91076 0x1a7c70c854492cb) (w 0x6142364545964e 0x61647286a30e9e 0x239666d8b0f1849 0x4c02183b7107d))) (q (q (w 0x1814315875306c6 0x224c33689a30ce6 0x1b1a0c6cb0d031a 0x10c009862b1d76) (w 0x1d4c23686730c0a 0x1d4c442846f0cda 0x228241fc66d12aa 0x25ce41f8887120e)) (q (w 0xd8c2b486f11c61 0x18ac3638753190e 0x2c346f945698cda 0xec11881608de3) (w 0x4dc025837e82c3 0xfe45f682b700c6 0x1afc3a78739178e 0x19bc31586c70172)))) (q (q (q (w 0xd244aa86570cc2 0x26766c687ea92ff 0x224a4e4c25913ed 0x332409b48e791ce) (w 0x1d7c35e87952066 0x13d474d49e38cda 0x1d3c0c2887c93df 0x21f63a79009030b)) (q (w 0x280e400847b12e5 0x2c8a3d6c0bb0f59 0x368c1fe8349178e 0x11ec57d88b3146b) (w 0x1d4c39d8c3f146f 0x25fc4574a4f8cda 0x1d4c39d8a4f146e 0x5bc3684a378cda))) (q (q (w 0x1fe43f680bb0f5a 0x279432b80ed0df6 0x11d423c872c82df 0x2cec1a48da307fa) (w 0x2ec4f78cee8da3 0x254443a886310a2 0x1cb632b86fb0cd6 0x1dda527c47b11c9)) (q (w 0x2ec8384a7588f6 0x217c099897e950f 0x2ec4bf884c956f 0x72611981c8958b) (w 0x8ce44a8b7f12b5 0x256e4438c3f115d 0x38c405980b91c45 0x69c45d84250ee2))))))))) (q (q (q (q (q (q (q (q (w 0x11e423d81331566 0x21ec4728898834f 0x2c062b488948ee3 0x34e2587cac512e5) (w 0x2f1c60483911772 0xd2459d83fd146a 0xffc15b4a359b46 0x25cc562895a87ff)) (q (w 0x2d0427a8ac292b7 0x19ac4a886530e22 0x216c634886e958b 0x20ec4274b23913e) (w 0x2ec39a4b2790aa 0x2dd67bb8ac496bf 0x11cc09483590a49 0x1d4c09e8c870c7a))) (q (q (w 0x1b121acc4250cda 0x2c445214b7b822e 0x2e0e23d87de9487 0xdaa5d3c2ad1971) (w 0xdae42d80bb055a 0x1f7e42987df10b1 0x33ba157c555055d 0x5744ff4bad843a)) (q (w 0x23143b685d293ff 0x368c462888e8edb 0x22cc1f5888e9767 0x2ede4b9847b176b) (w 0x213a5dcc255112d 0x2efe42488210fba 0x2f0e35383d10959 0x59a5dfcbbf10a1)))) (q (q (q (w 0xc441898bef1ade 0x2a7c7a1850697c3 0x1af427588591176 0x115442d45078cda) (w 0x19cc5e185f70992 0x115633686bd026e 0x26241c68a570d25 0x19b435e84eb10aa)) (q (w 0x1314576828f153f 0x24f447c8bc30a0e 0x1af409b80690ce6 0x1884426428f8cda) (w 0x141e438888f098b 0x201c447843b1099 0x224221dc87110be 0x21c4447884d137a))) (q (q (w 0x32241b78dd697cb 0x1c540c288d30266 0x212431080bb0e22 0x361238ac85d10da) (w 0x25f423d8257055a 0x2f9c54387ec97cf 0x29e45a44a8781ea 0x76c1b588aa94f3)) (q (w 0x11dc394436b9192 0x2c3409d83650026 0x195c35f88b90c7a 0x19b43af84af0766) (w 0x233a394c90d084a 0x2f9e31c8b4996c2 0x215446c80b31299 0x3d415682b50572))))) (q (q (q (q (w 0xfd426b851097f3 0x1a842428a148a23 0x33a2159c5110566 0x3ae419e8c5b08a6) (w 0x1ffc491448589de 0x302e27987e897f7 0x303e5a08edf10b5 0x1a41fc834507b1)) (q (w 0x14ac3bd869d1dce 0x12f420d83850bf2 0xd162be84c30976 0x82a1ecc3fd14cd) (w 0x2a82608c17d0092 0x1a43b5844b0a22 0x181448386530ce6 0x18c0348ca6920f))) (q (q (w 0x33bc30282290456 0x31044bd8b989833 0x235c3a3885a983f 0x16b4326474788f6) (w 0x30b65d387ec984b 0x258425e811d0215 0x42e02683a109ce 0x1fb43ff8af90fdd)) (q (w 0x384431d87ed0176 0x30d605d8906823b 0x2ece4628bb31181 0x211a61dcaa11429) (w 0x21b442c883504ae 0x3126310885a988f 0x1e82625c2b90459 0x2ec57c47a189a6)))) (q (q (q (w 0x1c942418a1495f3 0xb8a50ac51115da 0x95c5954c4f8372 0x38c127894298a3) (w 0x4e2127c6530e22 0x3744ca4c53816e 0x3d7c3394c5b8ce6 0x2dc7b44c618c0a)) (q (w 0xb8414c4c6198c2 0x11ec05d8c5a98db 0x4dc7f08bee98df 0x11646408b9c98e3) (w 0x330222cc4e70822 0x147c6f584f90206 0x2844081c4e90a42 0x29365268b9c89f3))) (q (q (w 0x219c43487a310dd 0x20463a4b9d90da 0x2b4c4314c798086 0x224a569c86110be) (w 0xec441749dd93ba 0xec644b88a31176 0x31ee4498eb52065 0x31ec0a7800519f5)) (q (w 0x2cc1d88a310fd6 0x1cf4007805f0946 0x1d7c56986bd10d6 0xec65df811d0cda) (w 0x2d9c52b800d1f9d 0x23e41c684eb011e 0x218c433884916b2 0x1dac430885f10da)))))) (q (q (q (q (q (w 0x1cf633686bd0ca6 0x2aca435cab1130d 0x19b435e897311be 0x1841b1850091bf) (w 0x19b43a98a0f190e 0x220a280c6c70c56 0x1fac280889512fe 0x61c72c84668a03)) (q (w 0x53c00281dd0a02 0x1d7c35e81a70626 0x2cc05c80a70cda 0x474299897511be) (w 0x119e63d88a2830f 0x19b43af818711ce 0x61e08e853312ea 0x21444268f39051d))) (q (q (w 0xec439e8187109e 0x19b45b4875f14a6 0x199c08e853312ea 0x2eb471241878b82) (w 0x1af439d84b500be 0x16341c2811d0cda 0x4742998ddb0b5a 0xce420a8a7a8763)) (q (w 0x13bc1d884f3184a 0x1e921d8c11d0b5a 0x28bc2298d2301ba 0x2e2441084f3184a) (w 0x289c0d987ef0762 0xec60c3811d0a66 0x218c20acab710c9 0x2bb40ba817888a7)))) (q (q (q (w 0x20bc41a821f13fa 0x38c07884ed19de 0x47418b806d137e 0x1b8c32987c10ed6) (w 0x350451841798cae 0x5e46a244b59112 0x25fa0bcc4b5062e 0x38c41a84b588f6)) (q (w 0x12d44564501937e 0xee455044b59176 0x20d44bf8a290a52 0x18ae329876b1166) (w 0x23c0c480051411 0x18c34f84b50c56 0x4dc05c80b300be 0x19b435e85010ce6))) (q (q (w 0x62406084dc896b 0x223c6a09059011e 0x1af43298711096a 0x294c32b86a90cda) (w 0x150a060c11d16d2 0xd2467790271f22 0x1bfc45088851056 0x17040bc87eb0182)) (q (w 0x19843c0866d0d7a 0x30608e83b108a6 0x1a4c45d8ad11969 0x3afc0028017011e) (w 0x33bc25e83850756 0xc5c06e80f101da 0x12d6336873b0f26 0x6f42948a3d1035))))) (q (q (q (q (w 0x273425a8889110e 0x12d655f841b0cc2 0xc4c1888bad0f5d 0x27f40ba8c708627) (w 0x228c4508ecf15a2 0x13cc18987eb096a 0x1af432987110182 0x114c32b86e30cda)) (q (w 0x4740c384ef0762 0x2e240f18c4a8183 0x4054071894303ae 0x194c388882102f2) (w 0x216442886570d52 0xae4170894c82f3 0x19ec2ca8ebd1036 0x17cc12d82510c12))) (q (q (w 0x13cc55f841b0bf2 0x216442a8bd302f2 0x114c060885310a2 0x13bc1d88661139a) (w 0x3062e0811d030e 0x2fea0bcc5ad1441 0x2b741468179043a 0x47429989750182)) (q (w 0x1c44310886c82f3 0x3d414741878ca6 0x22720ebc66d0ebe 0xa340eb828f8c42) (w 0x22a20ebc6530e22 0x61c21d81d70c42 0x75e3298711051a 0x1c441468621188d)))) (q (q (q (w 0xc4e32b86a90ca6 0x188450085291165 0x2afc20d85f91972 0x19844e686530e22) (w 0xec427983128763 0x75c277818704ae 0x30608e80c102f2 0x59c21284b911dd)) (q (w 0x23c0398f230266 0x21841c28ddb1b3e 0x21b429989310742 0xe84430871510c6) (w 0x30408e85331262 0x8344c982a082f3 0xba47128249043a 0x1c64354805f014e))) (q (q (w 0x10943b087b30eb2 0x61e0d980f51f76 0xc4426184a30afd 0x1cc79181671b56) (w 0x22744498ab3011e 0x376c6cf8a27030e 0x24c41d083850b5a 0x2a1c42740738a66)) (q (w 0x14cc49883a110b2 0x3d44a7407380e6 0x24c41c28a270366 0x1c0c17141878a66) (w 0x61c44e86210e22 0xe840bc807304ae 0x14cc51389310366 0x232039c0c1023a))))))) (q (q (q (q (q (q (w 0x3c4c5858314ae 0x1b1a046c8d9141e 0xe141f683f3034e 0x1af43af8a53011a) (w 0x14a45b4879500be 0x22ec07a8a0f0cda 0x170408e889d1166 0x61e1f98a6682f3)) (q (w 0x296471683ad07da 0x245c3fa41a7800a 0x375435e81a700be 0x199c08e8179011e) (w 0x69e3f780730182 0x2e3429e84a10c89 0xfc41f9833f14aa 0x294c046838507da))) (q (q (w 0x2da43ca8781139a 0x2f4c0a6805f0cc2 0x214c4278f3910aa 0x4743fb8179034e) (w 0x1cc06085c10cce 0x6cc109408d8fde 0x5e20ebc7eb034f 0x1cc0608667174e)) (q (w 0x31d20bcc7ef011a 0x1e7405881c18382 0x283c46c894b13d6 0x224c47388a31142) (w 0xf3c08e808d02f2 0x2363f780730182 0x165472c8bad1375 0x262c2c181b31426)))) (q (q (q (w 0x371c25e41799176 0x65a109c0dd01c6 0x1e24397833f0662 0x11c349869907e2) (w 0x4dc05c80b300be 0x17041c282130ce6 0x19b435e849f079e 0x2162109c6610f02)) (q (w 0x262c0bc81b90936 0x1e044e68a530426 0x22ec294866116d2 0x1704333811d1166) (w 0xccc398835082f3 0x106c27081b908d6 0x12ec3b1869b0e56 0x3740718f030896))) (q (q (w 0x2cc4a684c3093e 0x316c15a82b90172 0x11ec46283b70d16 0x1dac1e7866714ce) (w 0x1fec33687530ca6 0xfcc2618af28427 0x84c1c28a67118a 0x5e4329876b009a)) (q (w 0x30403987ef011a 0xba620d8ac88427 0x3740718cfd1055 0x27c18889fe8627) (w 0x282452381670536 0x358c17881dd0016 0x28c43f5409f809a 0x228c5558813013e))))) (q (q (q (q (w 0x4dc02f8673014e 0x27e08e866d0d7a 0x87414dcf130fd5 0x3b7c4f58d0903ba) (w 0x27c428898301d6 0x294c189813700be 0x2da435e86a3139a 0x1bfc451866d0cc2)) (q (w 0x23402681790426 0x47406080730fde 0x236310884880e7 0x2384507800f06f9) (w 0x1af444e88b3111e 0x2394724409f8cda 0x27c060ca6708f6 0x26920bcc11d00e6))) (q (q (w 0x2cc2128bed0692 0x221450788d900d2 0x5e444988a91142 0x19b43af87530e76) (w 0x2cc4f14179823a 0x3d450781dd801e 0x19b435e889d11c2 0x40543b24213879e)) (q (w 0x18341c28aef1f76 0x23a45828401056a 0xedc3b88b010b96 0x299c23d88c507e6) (w 0x194c3e0876b011e 0xbc61e7866d0ebe 0x3ce450781dd11b1 0x84c1788621109e)))) (q (q (q (w 0xf3c08e86530e22 0x2cc1d98cc883bb 0x2364007890d1f76 0x77444988e7141e) (w 0x19b43af8179079e 0x1fbc2be80730cce 0x776031813682f3 0x194c3b58a371115)) (q (w 0x32bc4074213823a 0x20fc63e80ad0546 0x23c51b847b110e 0x1c44310885285e3) (w 0x120c2d443118ca6 0xff461f8da315da 0xbc418884c50663 0x199c1098a730fd6))) (q (q (w 0x5e4400849f0afa 0x1e9c3b5871100e6 0x3bfa178c11d0ca6 0x2e620c3c08f030e) (w 0x15542e683f31816 0x6cc5c487fd0ff2 0xe842c685930b2a 0x1fbc32987a705e2)) (q (w 0x1cc0bc88010a66 0x4bc1bf42f1823a 0x12f420d83850c7a 0x38c41584f31a46) (w 0x1372199c34901ba 0x5a41998673014e 0x1c444508349136a 0x19843c088630ca6)))))) (q (q (q (q (q (w 0x78444286570d52 0x1cc45281791002 0x47417886530e22 0x20ac2798b9883c3) (w 0x6cc2e68b8907e6 0xe842c685930b2a 0x194c2aa87a703c2 0xbc443188a1114a)) (q (w 0x1cc08e85331002 0x27c436417982f2 0x27e039811d0182 0x30608e8073118d) (w 0x194c388808d10d9 0x27ac0e0894a811b 0x3d450780b70162 0x227445d88e110b2))) (q (q (w 0x215a0e0c66d0d7a 0x31d20f0c97104e6 0xfc4020838514ae 0x17c1e781fb13a2) (w 0x1fac5fc87bc8083 0x2c5c3ce833f0082 0x214c4278bd3029a 0x784330878110aa)) (q (w 0xf3c060808d0382 0x1cc08e8179013e 0x30404681c10c42 0x194c388809f079e) (w 0x10844c4409f82f2 0xd0c5eb8a570d26 0x277475a81cb1066 0x224c336875f110a)))) (q (q (q (w 0x1043f5414d9146 0xcfc00c814d14e6 0x229458b8a0f15c6 0x228c43188a91142) (w 0x27c37f889311ce 0x2da452986610f02 0x10608e807302f2 0x1d9a04fc11d118d)) (q (w 0x72c5eb84e118c2 0x14a46d18447049e 0x230444789af10b2 0x194c3b588b31176) (w 0x7064b88cb8829b 0x8a411580190139 0xea458b81cb17ae 0x2b8c57683fd1b46))) (q (q (w 0x1dac42a884d17a6 0x1e042aa8a530ca6 0x70418888230cc2 0x304347808d029a) (w 0x5e45b48a530cce 0x10424f811d00e6 0x21a44118848811b 0xe6c547409d90da)) (q (w 0x17e4304841b096e 0x14a412b84f30bea 0x22cc45d8859188e 0x195c3548661139a) (w 0x1ff441187ec8183 0x23404f809d0182 0x10408e807302f2 0x162410e81a6811b))))) (q (q (q (q (w 0xf4c1ea87eb0baa 0x194c3d3888514e6 0x29cc3cf409d80be 0x5a402f809d009a) (w 0x2c5c57188db026e 0x22a445088a50626 0x23437f88a310c6 0x1e044e68a530082)) (q (w 0x19b43308b690d7a 0x10608e807302f2 0x21bc430860b1c81 0x1ce32987cf10da) (w 0x232444780f50891 0x1124401408d913a 0xae42ed409d81ea 0x15842fd844b0f4a))) (q (q (w 0x182c2888a151586 0x1c442e0809d113e 0x27632987cf0ed6 0x274528870d1121) (w 0x1cc046808f001a 0x312a04ec6530f9e 0x2b0c5a08561073a 0x22ac4428f7b0f22)) (q (w 0x224c47388631152 0x1af432987cf0e22 0x10432b86a90cda 0x1d7c07a8454813f) (w 0x26f442740c18cda 0x2345f280c1113e 0x170404f8073013a 0x10408e86530e22)))) (q (q (q (w 0x23608e841480e7 0x2761508169200d 0x27e44780a7120d 0x9242fa86130da9) (w 0x19844e68781013a 0x17ea04ec6570d52 0x30636a85ed1ee6 0x59c6fe81b31cb1)) (q (w 0x274060827504a2 0x14cc0fd8d9f013e 0x1aa43e785c10afa 0x223c28888b30cae) (w 0x2b0c0cc82a30ed6 0x2765a086530e22 0x9445068e090f8d 0x37415982bd0c26))) (q (q (w 0x2743f58317043e 0x223c5618b410332 0x1f3c3b587111192 0x17ea04ec28d0ca6) (w 0x14445a085ff0f42 0x15f457688030c16 0x194c3e7876b0b82 0xae426b8f72813f)) (q (w 0x2d042b085ff0bf6 0x224447b80c19586 0x17042be809d013e 0x27632987cf0e22) (w 0x37f43c9806b1969 0x2d0412b8ac5054a 0x1c4446488591586 0xae47b9406b8ca6)))))))) (q (q (q (q (q (q (w 0x2b0c2b0809f8bf6 0x303c624860b0a22 0x23404e8be500d6 0x1f3c3b587110b82) (w 0x15f403980410ca6 0xae47ba406b823a 0x2d042b085ff0bf6 0x22a4455860b1586)) (q (w 0x1c443e7806b00e7 0x17042be80410ca6 0x2aec07a826e80d7 0x28a046c8c9113a) (w 0x21643428efb0986 0x7ec2c68ac50b2a 0x8740468ad90742 0x15f443688c91682))) (q (q (w 0x276527889e811b 0x1c4404e860b0181 0x3122060c6530f9e 0x61c2c685950f22) (w 0x14cc04680c10742 0x194c3e787110afa 0x1c443e78073023a 0x17042be80410ca6)) (q (w 0x104401406b80d6 0x121c42185a280e7 0x23ec3e087cf0906 0x21942aa860b0ca6) (w 0x236436886910de 0xcc444886b10139 0x230c329876b0f4e 0x15f429988b51192)))) (q (q (q (w 0x2dd44638858813b 0x23ec44c40c19182 0x213a0a6cae5112a 0x5320bcc89916ea) (w 0x474060860b08f6 0x171c51b89c6829b 0x2d043b587cf0bf6 0x23c06982130ca6)) (q (w 0x127c060860b0a66 0x474046809d029a 0x536020857d00d6 0x25c447d84871085) (w 0x32e418887cf09a6 0x53430586530d22 0x474046809d0182 0x276035857d0082))) (q (q (w 0x8ac22382b51d25 0x2d047428cb90f82 0x182c47d8dfb0ca6 0x22a445088a51156) (w 0x10408e806b013a 0x1a9c2ce840480d7 0x1c9c7738a151662 0x27637586ed0dde)) (q (w 0x21404e862104b9 0x27342b0855b0bea 0x1c6449e87c10f02 0x1b7432986610b82) (w 0x23432b860b0cda 0x219c437886516b2 0x167c2c2408d90da 0x2b4252409d8372))))) (q (q (q (q (w 0x17fc12882bd0d42 0x8b2056c28d0bea 0x27340fd80ad0c26 0x2cb2056c1990cc2) (w 0x3c4076825102da 0x1fac5098a310e12 0x2b465c40c19176 0xa9411640ad9682)) (q (w 0x3040fd80ad10b2 0x1f3c5298199013a 0x2d0465c8753127a 0x19b4329852916d2) (w 0x1cc2e088b31176 0x474020806b011a 0x135c15a809e815b 0x2d043488cb90f9e))) (q (q (w 0x33c44f0409f8ca6 0x3cfc51840c18312 0x7a404f80c10fd6 0xad415c85fb0b2a) (w 0x2d0465c87cf043a 0x1704047800d0ca6 0x214c2ad895c8183 0xad415c89cb17a6)) (q (w 0x1e0426b84d3055a 0x32e404f87c10f9e 0x182c32986610d22 0x1cc056860b0182) (w 0x104035808d0b82 0x31c7744073823a 0x23046fc8a610b2e 0x1f3c3d388b31176)))) (q (q (q (w 0x1dbc45b408d8ca6 0x2574294855a813f 0x7a404f87a3115e 0x1a442fd84d709a6) (w 0x664046860b0ac2 0x1e044018b411586 0x198438887c10f9e 0x10408e80730ca6)) (q (w 0x110c4ae407380d6 0x272c0cc8bd7011b 0x32e474285610ab6 0x1f043e7878114a6) (w 0x2da45a086dd0e22 0x22ac30586530cc2 0x1bfc45188a91142 0x474020806b00e6))) (q (q (w 0x6e40f485848083 0x20b41b7881480d7 0x1140078c1480e7 0x23b4813884703c6) (w 0x19b435e87e91712 0xad467786570d52 0x3ebc04fccb90572 0x1043f78cb90576)) (q (w 0x54c69640ad9002 0x96c0e240c19382 0x7fc0f18045001e 0x2e244769027108e) (w 0x195c354866d0d7a 0x53406087e8829b 0x15f465c8cef17b2 0x3063f780411002)))))) (q (q (q (q (q (w 0x1b0458b80191c79 0x14a4571806b044e 0x53640b8819102a 0x147c2478c7f0d55) (w 0x13f40a98ced1a3e 0xaec15c814d013e 0x32e46778621056a 0x200402087ef0182)) (q (w 0x1e043298711015a 0x4745b48a530cc2 0x1c4c19040419006 0x57c3bc85a0813f) (w 0x3060f488af0b8a 0x169c47484471d25 0xad40cc87c10182 0x7a474283bd1972))) (q (q (w 0x182c32987cf0bf6 0x232060cb411002 0x22bc29486dd0ab6 0xef40f480c10b2e) (w 0x1e040cc82b50bf6 0x32e474287c10f9e 0x182c32986611682 0x10408e80ad1002)) (q (w 0x12f42b840418fe2 0x13cc69182e901ba 0x3742b880e3104a 0x294c33089cd10ba) (w 0x8740eb408d96d2 0xff41eb8da2815b 0x53650b83ee8183 0x2fb423583470809)))) (q (q (q (w 0x3c0c20d873f030f 0x130c1db80b90976 0x11ec53388c5132a 0x1dac06e836d0622) (w 0x170433687530ca6 0xcb4691882a834f 0x1ce03988a0838b 0x1fda0ebc4e71249)) (q (w 0x106c3cc87e91f5e 0x10408e81a7038a 0x19b43a980e301ba 0x106c3a28186834f) (w 0xedc09784bb16a2 0x299c46289950986 0x1dac06e850503b6 0x19b43a986bd0ca6))) (q (q (w 0x1e620c3c8b50b82 0x13a440f84bb0836 0x20dc0c388ab06de 0x1d4c07880e3034e) (w 0x3743f788010cda 0x25c20c3c11d2106 0x113432a836d0fbe 0x106c23583630eca)) (q (w 0x130c1db80bb0976 0x11ec53388c5132a 0x194c3b580e3093e 0x1fbc400866d0ea6) (w 0x474020908301ba 0x29cc3f541a7830e 0xe84026800b0d0e 0x22944508333110a))))) (q (q (q (q (w 0x37407181d7097a 0x37ac0a987e683af 0x10d408e903b03ae 0x71420d80410f32) (w 0x19b43a980dd01c6 0x1fbc40081a7185a 0x54e40181872106 0x18c1158229194d)) (q (w 0xdb44f2418799de 0x1041b641a78082 0x54e0a981a68083 0x69e23d87df10ad) (w 0x38e20e2c0bb1679 0x75e46289ad0986 0xf220f0c14f1151 0x84e2078d190f96))) (q (q (w 0x15847a98cbb19dd 0xf7a127c6530e22 0x94605c8d391836 0x10465c8fc310b1) (w 0x96c4de87ec84b7 0x54c02086530e22 0x383421a81f28083 0x38320a9c04d11ea)) (q (w 0x315c06e81f380be 0x1043f8425b9622 0x19b43af8bc28083 0x2092137c871141e) (w 0x37407184bb09d2 0x1cd405c89a484e7 0x1af434683490912 0x19b43af87530e76)))) (q (w 0xae66a580408567 0xaee45987351139 0x11dc475873509bd 0x34b483e82bb08fe) (w 0x128c4038ba108e6 0x5240a0813d0252 0x19b43a986530f9e 0x577)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17531416866987303042629638),(14,14161666199),(16,9335174030109896728768),(17,1058469619772547207),(21,119850727112726),(22,113812004331655),(24,102265050628118),(25,6752269527285920596103),(26,65289410679054060817121415),(28,37783175096033157212422223),(29,1581239),(30,1058448727105191982),(31,981886983817396246),(32,136352328269856),(38,14698537099),(39,932345739924955275),(40,86446682442475195184496672),(42,12214075406),(43,995415378242396315),(45,1053970420540760265),(46,119859249938454),(50,71950834144088291674063033848939421714),(53,13355924648405873598509),(56,1013430326574719129),(57,8892366527523834789912),(59,13825630351),(67,139103053250593),(70,626455695180450689506892840987),(71,1035928528602734689),(74,70730462468694406227099762),(75,120960977551507),(78,13356005718149585920045),(79,4612208495362153316384),(80,792727003308638254),(81,1058466873409659014),(82,842266599142613106),(84,11142887295272188502030),(86,747675606757785643),(87,544998782736457753),(95,6899911046515263742099),(96,58492806847479776270408966350062223387),(97,235848935407642),(98,60149737269758787654810196241998233606),(99,13577312604388663763017),(100,12214984736),(102,9335115480016474161266),(103,9298240005715526082607),(105,76171182131347190535807111),(108,3691249678),(109,11437499269896189689875),(111,8855306451275012636719),(112,119860794843279),(117,139104395567159),(123,100953607963565375965708302),(124,4243160996958571937803),(125,27202970889757340920266758),(127,113252851990550),(129,70730462468690554849042547),(133,76473229073770265968238778),(135,869293696008683566),(136,1116928445407166496),(137,113261374816278),(139,114852565094406978030247963),(140,3579082717201646723098),(141,1116998272919207993),(142,136354945564858),(143,623989789920938291659305222299),(146,14832279698),(147,12215083040),(152,8892384591956231446688),(153,1117015865373171770),(165,105563586494497),(166,1085484072321990798),(167,1117019163707097185),(169,8670956116773082185842),(173,8892398120348642025670),(175,222104838832168),(176,1058472369222705325),(178,12987642858157554401312),(182,31131758528153741401669642),(183,69519949760651296586031136),(188,39881261889489029726236577530265428000),(191,100616656707630),(194,1042420474522404676951280640022),(195,279798327561775803252376461318),(196,824254950284402785),(198,8265123192968470331414),(203,891425031574052344718489616454),(207,6936868841790661624317707458625551),(211,41210936217144697232324686803599015968),(215,1121520016166494365),(216,76171477301774764259303488),(224,74962256118053580946546720),(226,12618117938603604172855),(228,8892366574258851537069),(229,13355924648407215857675),(230,1085496717980688557),(232,172627285393419),(233,1058470171138973835),(235,106394143082204136831983648),(236,8634112168222302503083),(237,1135043460572610649),(238,1288072926284955659),(239,2877957813167284412422),(240,9150621011631817146488),(243,1058448728715903022),(245,1085473624411078809),(246,123156846411809),(247,72542633564357355266506770),(249,1058466322848104463),(250,1085496717980836020),(251,66498447071048940483936394),(263,97318255845422),(265,623996742093032377857737351310),(266,8301904124115386867734),(278,4132304886632685076520),(281,569518311243576736612646240288),(283,1085495067505189033),(285,777444178356398158001060528134),(287,569518309140589345071086034976),(288,614088989948012804407853056152),(289,9335169526510873321587),(290,8634112159971199967296),(295,37783396267782815871025167),(296,55497419014481076609429379425966899214),(297,307043890308155370335036063782),(298,4612194984013112729647),(301,10552596076484710817824),(303,34456378341592113233592338),(304,34456525938062699905761286),(306,102816485367922),(308,842273747041992818),(309,102816350888050),(310,136895842115635),(311,4178651776647175429785769495232538),(312,819754100241612915),(313,68010157973088655020351515),(317,869290946692645017),(319,114859537981668596111482906),(320,1085491219147391136),(321,9150512885651294593079),(323,119859249913883),(327,96723216136065095066640416),(328,614091104940895227216301129880),(330,9150566894210931490841),(333,792727002435403815),(334,842273747042099354),(343,37783396483986388672765985),(345,544998783743385679),(347,4243124977508542398470),(348,136354475802810),(349,41210733380680143680701938856420974619),(350,36269877760486248263516184),(352,517290348698313165347014245000251636719668),(353,132506185113633),(354,1540347077950373967),(355,1396182408629633049),(356,916146359718113023418067058738),(357,8670956116774759931987),(360,9187577554574280925337),(361,7708226831593123118508207439183929),(364,70730646958599258543751206),(365,1116998273120780456),(366,1008911882129981473),(370,2176963524518440288262),(371,940939013525403961419945697309),(389,1008901434487865377),(390,544997684231807032),(394,579422739617679909790434885779),(395,43433863675930),(399,62266542416893019322269718),(400,175926222979104),(401,117279825469335655615569952),(402,1441187618644951072),(403,139104932995265),(406,1139534415481421978),(410,1135030264285593633),(418,276897381643281205193869022672223656170091971063463946),(425,1139531116141191283),(426,1121528812326428718),(428,8301971645119817367585),(429,8892371099300566261929),(430,614091105900306089425457766568),(436,123157047746593),(437,41875712459458703910683880769037008922),(438,1499250),(439,132506251927705),(440,4612194984015260409898),(442,2515258978424211272546597380292636),(443,517972787999858726),(446,4243215061047237533702),(447,56630151036942),(449,1441214007528063023),(452,9297861658260877738016),(457,8855274924974552252467),(458,58830448975883),(459,2810190655468767205212252371668176793111748614),(460,67797402372312750923445173886997069834),(463,1085496717511073962),(465,826973266125254940452681342999),(476,1630361895557537869),(477,12550733981),(480,69520835506151446360932398),(482,1117025214175879373),(483,626468390340871112955428175987),(484,1085491219147604110),(485,563016481593114715),(486,1085491218207809689),(492,544997683829006368),(496,8892393620597305336007),(498,8302021235297884520590),(501,4206321569050722041878),(511,68457574539831355788750216222407213062),(513,3542153209056389070920),(515,767597786022758013658624090162),(516,1504317188130594886),(518,172629432950834),(520,1139543211977171104),(521,36574249060222102464053273),(524,3357685767769604374542),(527,111225787635561995961163824),(529,1013416031379914909),(534,7121231436955415453849),(535,120410819158130),(537,563013732679770189),(538,120410684416114),(539,13872514559911175585817),(540,9335065931621728469106),(542,119860928594035),(543,1558295504352829451),(546,921139219441970303187357696050),(548,309514329630133965006055931930),(549,224854087524358),(552,626472924366164547869290889416),(555,4126125166683064173642484422395012804478689324),(556,9335106467319594090611),(559,8154420248466060157078),(563,856725237611053849034976133146),(578,626472622171607635956560248947),(580,12766687287315840753683),(581,106394770402113081544810528),(582,1121525514932789455),(584,886437612163876186140134916160),(588,93469629595694),(593,119859250954267),(597,4243165518152599814166),(600,130872677081342682534772758),(601,71032730817071915745009831),(607,1008926173768138785),(611,284755528844435374403641147418),(629,1288079526508888075),(630,436892599731879950),(631,9335169526510470668403),(634,6368961373794592712843636861444142),(635,1121528813467205789),(636,579423948543513042915743916065),(637,1085496718316134573),(639,869257953960910881),(643,96723216082077982483136544),(644,579412159893152001696259637270),(645,1035941176878358592),(646,986391134543929499),(647,1504258905692782599),(648,12987070831176561827872),(649,1585320401054597152),(650,1058448727910498350),(651,9335119974819337560211),(652,842271545871089778),(653,1139543211977146528),(665,15436898419),(666,15705333875),(668,9335174032310597853400),(672,124808731189362),(674,3991988576910657747943719657078734842891419654),(677,15235440754),(678,623996740321928744308330168472),(679,369333656042602522),(683,13577366650333038239821),(685,113652235457531251960594505),(686,13208413748962376736809),(688,11806479223652350337056),(689,36271648783040158756298792),(690,297139463225581012236298698758),(691,8043483046405892333627),(692,34760380886610823061553184),(693,15235178610),(696,981890284365807643),(697,4362534960),(698,8486434621845811880075),(700,9187577554574281023641),(709,1117015863091724321),(712,72544035498902454085812246),(720,1693419988130267224),(725,4464621029226359218201),(727,292764764252356630),(728,104581381537576552160452686),(729,4243161005204909064221),(731,8892344070006086434985),(732,240187873967658797068896583686),(733,14161436786),(735,128651249983580),(737,1657386792527724592),(740,2292058378761886241077369967296518),(742,1657386792527921232),(743,1657386792527921200),(744,37783211994024354503131168),(745,208915598770268),(746,1657386792259289136),(747,8634112174264918368306),(748,72846525437937515333279914),(753,75264524637605818181296335),(756,8302021240248908120221),(757,62871780058454819286024214),(759,1053965468576858145),(763,9298276029017134923869),(765,208915598835820),(766,16443400306),(768,136354878374003),(769,29319845686869884164816910),(770,2147663886),(771,71032878246906565814698030),(776,20771520163811004558456401839370944518),(778,50029926727699),(780,1080987066341130273),(781,960732746783178471124440047654),(782,931043344219167655751412547668),(783,9187577559522083152025),(784,1441218405574565920),(785,4612172457770786373706),(786,1049465718582886446),(787,1139547611097399374),(790,16443482227),(791,8338914725095779025010),(792,30790016974870),(795,10551902445167423258650),(796,12282200097),(798,5503500310),(800,623992811276126011666770133146),(801,5906153527),(803,96767157788718),(805,1116978477548658715),(806,9335169523761758765171),(808,111230030850620838470582320),(809,413),(811,432),(816,420),(817,76170370280914673854210112),(821,416),(822,428),(823,424),(824,481935743771099215),(825,2147696662),(826,70730278001253119375802483),(827,1135039063265132714),(830,990912328773484659),(831,986399381619105906),(832,3800385095994014294027),(833,563003285842821152),(836,1058469622188712051),(838,517970588104065103),(839,9150666024530427109408),(841,213856219643910),(842,1035941727305842822),(843,216055242899462),(844,218254266155014),(845,213308745809960),(846,222652312666118),(847,224851335921670),(848,224853617901608),(849,3449143),(850,157242377756704),(851,53332488618016),(852,3547451),(853,9335169523761758806131),(855,9187491979034602586227),(856,76171182131347190535807091),(857,8892371099300633370793),(858,157788308078684),(861,2398292928205697581070),(862,3514655),(863,3547423),(865,4612203994514123972650),(866,12765709912188456771610),(867,53332220182560),(868,9335038901779036323954),(869,106114953126063),(870,3186983),(872,58492806419150407278871016666615636000),(873,3186987),(875,14905446625006609326090),(876,6899902034917157068915),(877,517972787932479526),(878,63779392733266),(879,463901001343385614),(880,138546586230899),(881,3547439),(883,76171477306278366437310632),(884,3186995),(888,103371644061222677013790742),(889,132503232192558),(890,75264192573692291899990131),(891,11585348008035242885159),(892,1035951072483262497),(893,3547447),(895,8634112177563386011744),(898,981870488391737399),(899,76473708689116178658041971),(900,58827831918639),(901,1013430326574817395),(903,12322934004627232382990),(907,68727060914268),(908,3547457),(909,990912327095312498),(910,123708951232545),(911,986391134476591218),(912,3285347),(913,222656742391880),(914,224306009833544),(916,36574249253896678656917526),(918,4543735176414825505885070159101984),(920,517972787932512298),(921,3383631),(922,12618090917005437296662),(923,13651725658005238079538),(924,3481935),(925,3514703),(928,123708011454487),(929,26391433527334),(931,623976790389254157303955333152),(933,15033663521),(934,9150512907648506642489),(935,3449175),(936,71032730812578761746538665),(937,3514711),(939,9298023790046486437952),(941,1121528814138679501),(942,1396148323769171987),(943,3514715),(948,1441220604597829680),(950,4612231013362437947424),(953,463901001410535438),(955,563003285842886688),(956,222659225526348),(959,9187564032779678744752),(960,3449191),(961,3481959),(962,8597218666330316988586),(963,698121168120897578),(965,981884784526180375),(968,1711436585998639212),(969,43433863675926),(970,436899196801646618),(971,7708246677015855167254775164575800),(972,188024609194009),(973,10994750418568285085706),(974,517972787932028935),(977,563016481593237611),(978,3959767066),(980,1135030266030686301),(981,436892599463444502),(982,1396179110363324454),(984,9187577554574280851624),(986,1013430326775996573),(989,123158188490785),(991,12080996520),(993,114855996346436178429239404),(994,1360118426701742121),(995,63779392602162),(996,8762624936448243253829228864675862),(998,623996742093032377856596476104),(1000,68727262290027),(1001,63225878470682),(1002,51513385890567662854378196748065832982),(1003,544999332492271641),(1004,12415672352),(1005,9298244509318241452204),(1006,53332421337117),(1007,41210733274188887150868609200074178592),(1008,69521277921717155755458582),(1009,623994324019964650324212531314),(1010,1053958323832209555),(1023,136352328237113),(1027,981897980947316763),(1028,114856808354507320143347802),(1037,517973337956999210),(1041,4464621025926280831008),(1052,1116992773347287094),(1053,563013182521303119),(1054,7505115550093174195750185911320626),(1056,1072090530547068366416802660358),(1058,70730203930502213552463978),(1077,579425459663894030720105799722),(1086,1042420474522751468967538647062),(1094,916146359718113031114648567858),(1101,9298212975317508284491),(1107,1117015865776078881),(1112,6752310066280643477654),(1116,1288072927291588630),(1119,7600896313664087523350),(1122,1585333595798208544),(1123,1117024664419754081),(1125,8892389095555858817184),(1126,12322934001327489499206),(1127,12886147105),(1128,113813011112078),(1129,3383583),(1130,2629919),(1131,37783396492990289057349664),(1132,50031738748950),(1133,9150621011627119288416),(1134,9298240006267967332527),(1137,95668988403846),(1140,13872496542763753201752),(1141,1035947773545725979),(1142,1288061931168702486),(1144,100067571810419),(1145,50583642456090),(1146,1058466323049865370),(1147,9298276019114752237646),(1148,12986944727088460570656),(1150,581898015011997952937150177394),(1151,9150666052578712027296),(1152,238048629882912),(1153,486447589735653418),(1154,74962256266685568695664792),(1155,4612122911025911824406),(1156,11142297321521979711530),(1157,128650578813027),(1158,63228093358106),(1159,8633913992795328397358),(1160,19646963250823611354791942),(1161,436899197539844125),(1162,8486322025257252274310),(1164,11142315338119512449038),(1165,1013430876330262681),(1166,70730241049186286936604787),(1167,76170591596771825752129568),(1168,9150449851754151673880),(1169,35737886392352),(1171,10470228001),(1172,8154325639884241059904),(1173,1139543212648169641),(1174,1013430877135569050),(1175,3357681261970483920902),(1176,1139543212648317130),(1177,12987070831177367224352),(1178,106115288629401),(1179,1085491219751624864),(1180,71031291277407797182316576),(1181,792726452680319022),(1182,3514721),(1183,13355384887),(1184,14943150779229098213398),(1186,1049465171041722536),(1187,102814874558598),(1188,3383643),(1192,3416379),(1193,265739867953274902),(1194,56630755057686),(1195,8486322025807343861928),(1196,950359589014364275),(1197,4868347825001918953369756634906656),(1199,238048629948448),(1200,1139534415280070816),(1201,1013431426891784399),(1202,76171477274744371341623411),(1203,139103322218696),(1204,1139531116141191322),(1205,1013430326641827997),(1206,3481903),(1207,1040445325121503367),(1208,9150666030035837517881),(1209,8486511193478528237590),(1210,9335137998015014060238),(1211,50029926785038),(1212,4543794605395098277303889389887624),(1213,139103053766856),(1214,1117015865104736310),(1215,4243215061047036207136),(1216,3416445),(1217,9150593972441799458873),(1218,626472621396740794924316057715),(1219,70730646877534465519370282),(1220,213310893555784),(1221,58830449360938),(1222,842267148361449518),(1223,9187577545776040059014),(1224,9335137998013403193519),(1226,8080367511959618453526),(1227,13872496541113814548536),(1228,3416411),(1229,1058452027854938254),(1230,1058470170803527726),(1231,2744607),(1232,1745010702),(1233,5906153494),(1235,1013423729370464327),(1236,9335137998015013806255),(1237,8154433759264942268552),(1240,70730204155719028157448218),(1241,6899902032168378056819),(1242,13208413754460270542886),(1243,1008926173768187931),(1244,932347939015483531),(1247,1035930179346415643),(1249,100616522227758),(1250,172634801659954),(1252,284742833684348255816680292358),(1254,3449203),(1255,986399379404505203),(1256,8634058125027579117706),(1257,8634112174262502154254),(1258,4612194984015663063088),(1259,623996742093032377854448730280),(1260,623996742093032377855052742828),(1261,8634062630277010899082),(1263,8486484158686758821927),(1266,12214075418),(1267,113812741693455),(1268,940910600448647946072283291755),(1269,4243233054552609906714),(1270,123315045831708287037014048),(1271,52178486666293327997505573863945519126),(1272,287),(1273,8633918497494601515146),(1274,17833685210871661313736710),(1275,1918659564040838266886),(1276,32340684347767820887670790),(1277,3416435),(1278,11142315338119445266446),(1279,4543735175809846271917118574461062),(1280,9150639008432972570679),(1281,74961887327300487964000278),(1282,12987070844371908952093),(1283,13651153631026661179442),(1284,8633913992245169733770),(1285,9298086821201158496334),(1286,114859759342597481028821024),(1287,50031738748942),(1288,12886179873),(1291,132505379938511),(1292,13208332681418425950255),(1293,4746623645331282112059538298757146),(1294,129207784136843),(1295,1058466322848465038),(1297,129207784038539),(1298,792356587177400500631468638240),(1299,1139543212648317098),(1300,123323420545413216026755101),(1301,1504313881341321230),(1302,1058448728581857422),(1304,58827831894042),(1305,2040035),(1306,3925396716716939097658544245706516263925776416),(1308,7600851288121429680262),(1309,71031291772857637833588850),(1311,990912328639144083),(1312,3481963),(1313,7018421895296153359916521843064858),(1314,11745468558),(1315,96218677321870),(1316,8486322025257252348046),(1317,5503500343),(1318,76473192180282117944770674),(1319,4464630033127280484384),(1320,9298140911124588765262),(1321,3416427),(1323,50032745381907),(1324,1085481323139809415),(1325,927843781712404495),(1326,13355960682153647882282),(1327,8855364958479628582934),(1329,1013430327178813600),(1330,1085491220020134095),(1331,66526963695648),(1332,1121520015226773657),(1333,1085491219952566425),(1334,1121528813467689120),(1335,157239759601690),(1336,70730646945145091490701512),(1337,62126769430560),(1338,563016480385097760),(1339,66800678634040638034854036),(1340,8634071641874446803142),(1342,7627097171416228316218063256559649),(1343,136904298930380),(1344,8302030243050049241230),(1345,264950300866598327018450124818),(1346,123709890977992),(1348,311),(1349,109412029908202684592807978),(1350,131957302051020),(1351,9335151511563212128460),(1352,123709286916303),(1353,7342801794834034060705374474338346),(1354,106115020226720),(1355,132506252378321),(1356,123709555318944),(1357,1117016416404635800),(1358,123709823721632),(1359,38883610500587131393532508961075625990),(1360,224306882355276),(1361,35737819152409),(1362,1053969871657287846),(1363,1058466322915647686),(1364,120410617782426),(1366,123709622419609),(1367,563016481593032760),(1369,1117015867520663641),(1370,14020088509201847705651),(1372,864735114222420015),(1373,9298276025712023183453),(1374,100954161383896488203599942),(1376,70729761325728686972256298),(1377,1441220604597829664),(1378,309519770349661499355042267168),(1379,1135037413930541228),(1381,1085497268139204777),(1382,13356005721448725102666),(1383,70730646787462470421659686),(1386,9298244509318241820880),(1387,12765709902292852490266),(1388,8670987648569691291822),(1389,563003285104230429),(1391,1139539913509298381),(1392,1013416029835419671),(1395,13577312604388730871887),(1396,7261682063565781206096727329161263),(1397,396355253806825498),(1398,12987052816778052313120),(1400,7261682063566002567025611843829807),(1402,76473192009125538680750227),(1403,72543814246066556087255072),(1404,63225878478903),(1405,1117024664016519257),(1406,1139534414675976345),(1407,9298240006267967471818),(1409,1288072925882269703),(1411,132506252214305),(1412,343),(1413,1139531115805499549),(1414,63228026224662),(1415,4665508868243878890837843884310560),(1416,157233854021658),(1417,130307229155533),(1418,767558189237436502995233816586),(1419,13208413754460270772294),(1420,500184299868538469886584078382),(1421,869290945887281185),(1422,8671005666267071373512),(1423,1058469622188753101),(1424,1558296054712582203),(1425,86447494243346121168486432),(1426,27506124911574656590430214),(1427,70730204047595803461148726),(1428,986403780672577675),(1429,170428060852274),(1431,8302021235300099137689),(1433,8855491060922825105507),(1434,123709354016928),(1435,11585348008042423607346),(1436,1035948324778795213),(1437,12322934004627232383050),(1438,12618117938603604172822),(1439,1751956884660830218),(1440,68723839205408),(1441,1288079524898275357),(1442,103366958025214777635758155),(1443,7711148896561473404942),(1444,1013423728498024481),(1445,9298244509318241714380),(1446,11437526317883374034969),(1447,9335137998013805887662),(1448,1842129479904903178),(1449,1612345298024603689),(1450,3099408830539973672970),(1451,544971292730982414),(1452,8634112156672665083962),(1453,4206335084793312657414),(1454,4206317070394803175430),(1455,12618090917005437296695),(1456,123708950945945),(1457,10552596058882324152352),(1458,86446682307337513307734038),(1460,3408064),(1461,990912328639324365),(1462,96768768434215),(1463,16174809121),(1464,131945757794336),(1465,9298212941231439978587),(1467,8634062628076712550547),(1468,68727262158939),(1469,940939006552516691557272002589),(1470,12618554831199376441414),(1471,126456051843095),(1472,1080983769819512859),(1473,37481165033591828967596064),(1474,12886351904),(1475,9298240006267967611082),(1477,136351656189984),(1479,1824001281002430474),(1480,15906717917),(1481,9150638971599937421404),(1482,13651153631026661310514),(1483,8633760840166997958711),(1484,1058466873409667279),(1485,534850550051423518200377278598),(1486,76171477301774763856650298),(1487,32947139645564275264667654),(1489,563012083009781840),(1490,4612194978516896579613),(1491,66524816007200),(1492,76473745650166570851860680),(1493,120960977616923),(1494,11878801440),(1495,9335174027361318961352),(1496,76171182131347190535807180),(1497,106394622792125094088638496),(1498,614087780320775510529333788694),(1499,5030607101831132010506663909130262),(1500,579421829454921940610075516975),(1501,508960090381549647),(1502,114852565094406983399596124),(1504,132506990485703),(1506,12619077197076688879623),(1507,1504253408134668358),(1508,8634058125027579355278),(1509,1085495068377948360),(1510,130305953980587),(1511,1378133375638200343),(1512,222108463186019),(1513,8634112154473641828406),(1514,1085473625417875616),(1517,8486322025807008301102),(1518,30829305680793252013359110),(1519,76473192009122789901680778),(1520,792358098593123117675305246752),(1521,74961887183172657987985472),(1523,1013423728498237473),(1524,1085491220020101280),(1525,11806479223655571660841),(1527,175926222913568),(1528,136354274476065),(1529,13577366650333038387277),(1530,121510599188622),(1531,9298244509318174744777),(1534,11142342363015744405542),(1535,16980074664),(1536,75263786704774878870053000),(1537,136349642858551),(1538,1139544862318362829),(1539,120960977551443),(1540,188024206442515),(1542,136903761952921),(1544,50184320121860138040179832348880232454),(1545,136901614207129),(1547,1040445326731919498),(1548,34155069282443335357956118),(1550,17531343052985563827470346),(1551,9335137998014544208072),(1552,1612416766616059942),(1553,6789226075724600008847),(1555,842273747645841542),(1556,842273747646120104),(1557,1085494515534741673),(1559,130306826453197),(1560,12953387165),(1561,986403230916870298),(1562,4612122911025912012832),(1563,1035947225267167434),(1564,1058466323519627468),(1565,123323420671523352381849632),(1566,921139219441970303187357958226),(1567,508960090113040416),(1568,9335137998014544224463),(1569,9335174030111171772494),(1570,616566985831266862540575596744),(1574,71031291808897980798419078),(1575,1414189110826254381),(1576,1396179110363332663),(1577,1288059732145324039),(1578,1058470171944280203),(1579,157233854021646),(1580,120409073868934),(1581,986341650613927958),(1582,11806997176645314805792),(1583,10201079865),(1584,15089792469104259760138),(1585,37783396483986388673036367),(1586,5111783787106199810167835981381839),(1587,8855365002463449587776),(1588,1288079525166899232),(1589,9298244509318241714379),(1590,93693927983656080322551830),(1591,986354845357629472),(1592,6491079194518227291931805820764166),(1593,927825094242934862),(1594,2877899250978160459782),(1595,2877899253727140896778),(1596,2877921784370265448454),(1598,544997684231733304),(1601,936862535436583047),(1602,1540294300586934294),(1607,106114751733806),(1608,168780672630856),(1609,13356005721448724906026),(1610,114856808120269011021430838),(1612,1013430876330533017),(1614,12618608887593540714578),(1617,103375628089504462335557650),(1618,69520835551190734189486122),(1619,1318502717786347765770225310580742),(1620,8043645193034236928064),(1622,1117024664621220017),(1625,6899901992032109551670),(1626,1747432393037717551),(1627,1008919579114192929),(1628,4362534944),(1629,1819489987075645487),(1630,102816485294234),(1632,1053957225595887754),(1637,896312544523829383),(1639,120411087610010),(1646,1049453076279804103),(1647,1049465169229701254),(1648,2878011856362208878602),(1649,12953542824),(1651,1288079523354746894),(1653,72845455409661261185933454),(1655,4362469408),(1658,1135012671227568284),(1663,986402131404865678),(1664,9150638968851158327395),(1665,164380478373928),(1666,8634062628076712738963),(1668,11437499272096421175334),(1669,10469515297),(1670,940943845723931660218104897634),(1672,17833574512392270791196678),(1674,8486511180284925698087),(1676,9298244509316563935374),(1677,1414162722278776874),(1678,1013428677307007133),(1681,1139531116342124698),(1682,9187491979584358441120),(1684,128108541304966),(1685,1035933474257379361),(1686,1139534415279685789),(1687,126458401448070),(1688,13651113095330943262770),(1690,129207784546474),(1691,13824811023),(1692,1504258905759932430),(1694,76170370280882236046180384),(1695,188022394601527),(1696,927843788289327131),(1697,1080966175620202523),(1699,138554371817676),(1700,932341891634372743),(1701,15033958433),(1702,136905037275306),(1703,12322934001327489499150),(1704,8855365002462174257199),(1705,927847080649941007),(1706,17531121683048928624328710),(1709,101716571013289),(1710,101716571029674),(1713,9335169526511208620205),(1716,1135026963334570077),(1717,1053965470992777249),(1718,102815948431406),(1721,1013430325232271517),(1722,1008926176184057889),(1729,1139516820342177945),(1731,106115422888111),(1732,1058448726903808046),(1733,71032730812578761746538634),(1735,131956429406289),(1736,1135028616763613340),(1737,9298172442926029996188),(1739,896306371617738378730550288463),(1741,72844680538322124993282214),(1744,1139547610023583904),(1745,12987016787981905813536),(1747,1053944579802652841),(1748,13577348635934797389872),(1751,981890280205058075),(1752,1085491220020134100),(1753,916146359274931756155043266610),(1755,12765628834750780792858),(1756,990912328639144093),(1758,13355929156955920621615),(1760,1058466322915647630),(1761,132503030833198),(1764,136354475475033),(1765,13651108587333000847410),(1768,1540287702913114167),(1769,1053965468308422745),(1772,1121528811319795872),(1773,9335137998015013798062),(1775,1085491219280551951),(1777,8634058125027780444298),(1778,9298280541963685331113),(1779,8855364996965891448886),(1780,837769596718465051),(1781,1013430323420307610),(1782,109962438303881),(1783,927841582420713487),(1784,12215058455),(1788,1711436585461702748),(1790,562985691509047338),(1791,1080994218401956011),(1793,1135030261869674529),(1794,102265051635847),(1795,819740904289173527),(1798,1058466322848104590),(1799,130305752514731),(1800,1892466),(1801,9298240005718076661856),(1803,96768767614991),(1805,614091105900292572028834799814),(1806,1135033563760001095),(1807,1085491220087267537),(1808,2454461274771610029127131088437254),(1812,579425459663898580501503492230),(1813,1062978719843836079),(1815,96768432914478),(1816,1747449987975569480),(1817,9298276032309361516649),(1819,1121502421832769696),(1823,8080516178031825715357),(1825,11584821018158692687911),(1826,1058466322848489614),(1827,777520040665255826518918438959),(1828,8855419053355559501905),(1831,131954280636463),(1832,103371422700243763445039126),(1836,1085468127255675049),(1837,981870491076845706),(1839,1139543211708735664),(1840,12953255959),(1842,106114617417881),(1844,103372308143979643743551510),(1845,9150404784419448447030),(1846,8486515703133456908449),(1849,224852074258438),(1850,990912328102273181),(1851,1058466323049701515),(1852,28110587807869520008265734),(1857,120410617364555),(1858,68727597850716),(1859,108203325485551235583762511),(1861,1040437628540108969),(1863,8080516174183870578843),(1864,1013428676367556761),(1866,1013416031379914905),(1867,1013416030842986649),(1869,11437499272096421175318),(1871,70730204160208885702017159),(1873,8486430115490425069607),(1875,126447528566823),(1876,126456051392551),(1882,8265123242997524987979),(1884,1139543212648112304),(1887,1504245711217672239),(1889,170428060852262),(1891,1013430876934242385),(1892,11807033205445018714167),(1893,91277847448039477437923375),(1894,1819518574713471015),(1895,1008919572671488015),(1897,1581110),(1898,815243352513650838),(1899,1013430876397707463),(1902,284758549830683712087677796358),(1903,544971292731113504),(1908,1837537373954220104),(1920,114362497228815),(1921,213858971246598),(1922,8892389113150192607367),(1923,1085496716705767594),(1925,8043645190834743615543),(1926,1013430325634900122),(1927,1035951624051876045),(1928,8302021235300837630105),(1930,265735469504053262),(1931,1751930493160538122),(1936,9298244509318174343337),(1938,4612231016110881308737),(1940,1013430876934668495),(1943,1121528813467697312),(1944,10200997911),(1947,891425031574052344718489354278),(1948,981886985562406939),(1949,767614100285683728870908674075),(1950,2029376059480614297610),(1951,2176950012070290743302),(1952,4549855657513092737182362124116101405744381958),(1953,213858702778378),(1954,8855473083357954695207),(1957,1121520016233693344),(1959,128104447197230),(1960,61479310120983581885907971940762877992),(1961,222654258888719),(1964,1918673077040220094479),(1965,1085495068646301872),(1966,1058448728111824942),(1970,1414189110826254383),(1973,1117015860943790113),(1976,1010267275345448851108805279782),(1984,106115288506521),(1985,113809051148334),(1986,9150404801458388541468),(1988,76169411027718040785748122),(1989,932341891634348167),(1990,129205167022126),(1991,96768164479022),(1994,1490967),(1996,96768433111086),(1998,932341341543014539),(2000,11610996782),(2004,10469728283),(2005,157239759790112),(2006,1288149350664822816),(2009,1499200),(2010,106114953125934),(2018,132504104607790),(2020,136351656190009),(2021,96766553079847),(2022,1080983767806246939),(2024,25390246441301327309316143),(2035,119858981978135),(2036,27506161791550352840015878),(2040,139100771680424),(2043,12482994203),(2047,198465539989514),(2048,19647073944799953952104458),(2053,9298240005716868702286),(2055,15089729417609965043752),(2057,13651108582384392953911),(2059,2039922),(2060,1135039612953886896),(2062,864759304283488283),(2065,108203104088588605979025455),(2066,31132939250394243316989962),(2069,869297544232173721),(2071,10469777441),(2073,1558308699096301594),(2074,132503030800430),(2076,86447494243346117275418638),(2079,307042983687456023622700843014),(2088,1117012566838542363),(2091,16644243545),(2094,9298239962829606887517),(2101,986402131403825167),(2110,1135026965348057115),(2111,1288149344155074582),(2112,14630215707),(2113,14631256091),(2114,1288149352677900310),(2122,1058470170803527819),(2125,9298244509318174482601),(2126,14905478146905801613352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573931 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd64223812d168d 0x243439a84890d1a 0x22cc44e888f0692 0x19b43af87530d7a) (w 0xbc608e87f885d3 0xbc4188c2b30fe9 0x10415c82bb05d2 0x233a15dc7f3023a)) (q (w 0x2434261813d1236 0x10415d90830fea 0x2dbc3fe42bb8572 0x255423f892e8627) (w 0xdfc096806900c6 0x1de430e4331895e 0x23cc256841d070e 0x19b43af86530f82))) (q (q (w 0xcce39087b90ef6 0x2f1c19887791689 0x1d4c39d877b0666 0xcce1a4866d0ebe) (w 0x36dc1c68bc70661 0x444da43318692 0x11fc231813b125e 0xc746d4413b88ca)) (q (w 0xd0e4748c7d0cd2 0xd4615a86170f2d 0xd241bf84a708e1 0x2e42a28d3886b3) (w 0xcc44aa838f025a 0x1e04336875f0e76 0x17521b1c4270cc2 0x11cc1f98c7d063a)))) (q (q (q (w 0x4f427e8d2d0a42 0xccc297431d8aaa 0x19b43af873b0662 0xc744488e1d162e) (w 0x1e9c50887fd0aaa 0xcc633087810ca6 0xd8a189c3130081 0x1e9c2ab838f0276)) (q (w 0x1e042aa86bd0ca6 0x1d7c25688f30cc2 0x2dbc19887f30cda 0xae417888011fee) (w 0xc4c08e80410576 0x11fc1a882c08277 0x4ec26784cd0686 0x1f3c3e087a70e22))) (q (q (w 0x3fdc5b783310ca6 0x200418982bb0572 0x4ee08e804105e2 0x28443fe831d1005) (w 0x20045b786530f4e 0xb0602082b905e2 0xd1c23f864304bd 0x1034792827f06a2)) (q (w 0x23cc21387ef17d6 0x194c3e787c10e22 0x29f212fc6570d52 0x11fc20185cd0cd2) (w 0x97c26784cd0686 0x194c3e087a70292 0xb043fe8555079e 0x20047fb8b6f0276))))) (q (q (q (q (w 0x1fd402082f10576 0x17a420484b68277 0x11bc23884730836 0x11cc162425f89d2) (w 0xfcc1c285e9096e 0x97c0968d3906fe 0x1d4c39d813d0692 0xbc43f984e90cda)) (q (w 0x4ec02082b91422 0x10415c8a111692 0x4ee12284908083 0x18cc020c0410fe1) (w 0x1d9c27684e084bf 0x30646308447025e 0x3c407a86c70d4e 0xc9213fc2871e72))) (q (q (w 0x1f4c42b422b8456 0x8aa143cb8110d2 0x1a4629422b8552 0xaee31a80408573) (w 0x217c42482b906f9 0x19b435e886510c2 0x1b41528c708583 0x227c56282b91586)) (q (w 0x194c3888883109e 0x2c8a162c66d0d7a 0x3c3ca83970892 0xb1446c8a0f01ea) (w 0x14cc2be89750582 0x2c42162c66d0d7a 0x21a44248af70182 0x194c3b5886110be)))) (q (q (q (w 0xbc6336873b0d7a 0xae40c3827f026d 0x3924441884f1132 0x5e633686bd02f2) (w 0x11d405985b91099 0x3c05d903312b6 0x5e446c8a0f01ea 0x19b43af82c505e2)) (q (w 0x405c2be82bb04be 0x3d452141798082 0xb04336875f0d7a 0x17e42148b14830f) (w 0x14a40e5806b1b66 0x213c44b8cef04ae 0xb040c388951106 0x294c33089cd0d46))) (q (q (w 0x5e415d825f16d2 0x1ae3fb8041202e 0x30ea0bccb870979 0x241c28880b90896) (w 0x2a844bf41879186 0x4dc05c844b0397 0x19b435e84ed0c0a 0x4541fa837484ff)) (q (w 0xd2460481ef0396 0xdd20f7c66d0ea6 0x1dac0f783fd1452 0x72a0f7c3490ca6) (w 0x18c34f81ef0a22 0xd24604827f00d2 0x19b43a986530ed6 0x106c23a8c3c8397)))))) (q (q (q (q (q (w 0x3c0c69189730f6e 0x217c06e8d41025e 0x7be3338661139a 0x1a7c15b83f51451) (w 0x302431e8063033e 0x315c58882b908f2 0x212458783490176 0x194c3b5886510be)) (q (w 0x9fe33687530d7a 0x1af412b80bb0fa9 0xade33086a30cda 0x221c3138473161d) (w 0xaec12f827f02de 0x2b1445e416f8082 0x112c0ee869e8583 0x241c5508c090172))) (q (q (w 0x216c58783490a22 0x194c3b582b710a6 0x77633687530d7a 0x17c0b48ea30159) (w 0x315c3d68b411bfa 0x774426889104ae 0x1a8c0b780ad84fe 0x97c33686610d7a)) (q (w 0x186c684416f8576 0x2a3c617867a83bb 0x17d42fc86090836 0x214c0e5884c858b) (w 0x27bc2d285ce8397 0x14a429d89f71542 0x7bc443888b1d46 0x44152869f056e)))) (q (q (q (w 0x32e402180ed032a 0x2ec62b8b110f5a 0x1aa44ad827f0396 0x195c3d386bd0d46) (w 0x97c329866d0cc2 0x1ac24f80410c7e 0x31d20e5c16f0576 0x2b20f7c0ed0022)) (q (w 0x19b433086bd0d46 0x2b615d81cb04be 0x5ea12fc19517b9 0x65434b86cf1a6e) (w 0x10c07687ad0022 0x198430286730d46 0x1fbc05d82570c62 0x5ee01d87ed0a6e))) (q (q (w 0x22fc13fc0dd1e19 0x5ec70842bb8ce6 0x2224173882682f7 0x144c4998e4885cf) (w 0xc4e23d8c5a85e3 0x3a6c076825f0531 0x2ec02e425f84ae 0x18144f386c6863b)) (q (w 0x246c4b18a80864b 0x21b4163880b02ae 0x1424504825702d2 0x17c06e8e0d0fee) (w 0x198430286730d46 0x24fc1924331809a 0x142412b8133064b 0x19cc02f80dd1c1a))))) (q (q (q (q (w 0xcc4282804d0c0a 0xcc605d831d02f6 0x11cc531815720ad 0x103c19680ce8667) (w 0x24fc69f83ef0836 0x37470687f70666 0x1814339875300be 0x2ec18e817b0cda)) (q (w 0x1c22199c3310fd6 0x1414099834384ae 0x37470687fb064a 0x5ec302867300be) (w 0xcc43f580bb063a 0x5ee76986330666 0x3842198c4951509 0x2d744c5417b82f6))) (q (q (w 0x75c4004333837a 0xd1e5cb88ba83af 0x223a1a8c15714d5 0x554120436398e6) (w 0x1f22120c40f06de 0x12041588e9b0df6 0x254c4148b611022 0x128a158c0bb04ae)) (q (w 0x2bf44088413061e 0xac644e88930562 0x26044cc895105cd 0x87409580a885cf) (w 0x3a6c151832f0fa6 0x198435180bb027a 0x5ec3f686570dc6 0x17ba054cb9d0076)))) (q (q (q (w 0x1aa412b830f1eca 0x1fbc01d87ed0cae 0xd1a054c17b0152 0x3a6c3858f111eca) (w 0x198435180bb04ae 0xec3f686570d52 0x326440543758152 0x182c23984c30fae)) (q (w 0x219c4378a63177a 0x11641ba886d10d2 0x194c3e7813d0152 0x2a601d817b0fda) (w 0x24fc31e84251565 0x32b21bac0bb067e 0xa8c2a8832f00b6 0x2ec3d68e9b02d2))) (q (q (w 0x4cc586437d8a6a 0xdd41be838790c2 0x198435180bb027a 0xdd601d817b0fda) (w 0x128c44c8a1b113d 0x2bf45b084250986 0xcfc734863d1932 0x1fb433687530176)) (q (w 0x11cc68e438f8076 0x21843948b0d0946 0xe3c1be839790da 0x198435180a906ea) (w 0x1fb405d813d0a6e 0x2a63f5817b0076 0x9f447a8d110f0d 0x5c40b5841b0852))))))) (q (q (q (q (q (q (w 0x27343d685f90bea 0x95c33086310d46 0x30e453143758176 0x1fba1bec13d0d12) (w 0x2b6429387ed06ea 0x2a605487eb0076 0xe1c1bac4ff02f5 0xe1e01d87ed0176)) (q (w 0x14dc1c38375072d 0xec3f680bb027a 0x2a63f580a902f6 0xdd65318a851a49) (w 0x7b2054c6330151 0x4f419782350462 0x95c31882a303db 0x8c601d87ed0176))) (q (q (w 0x2a63f780a902f6 0x1fa2043c4f3010d 0x1f4c06e80e31bd6 0xe1e01d87ed027a) (w 0x1f3c2cb82d3155d 0x11cc329886f0f4e 0xdf4531886708b2 0xe1c09e886d10d2)) (q (w 0xb4e319817b0152 0x1f4a185c30b02cd 0x1fb41698387a102 0x2dec3f4438f8076) (w 0x11cc4b08d1d10de 0xe3c4368861161a 0x194c33687cf0ebe 0xec3f680bb027a)))) (q (q (q (w 0xe3e05482d302f6 0x1f4c1cbc1af0945 0xb4c05487ef071e 0x81a054c03b0fda) (w 0xb4e32b86e31a22 0xb4c295827d0be9 0x112c3be8e431232 0x1aa43d6817102d6)) (q (w 0x3b435189cd0dc6 0x198432b86310256 0x2ec29b8257063e 0x2a40bd803b0fda) (w 0x34fc1d98e7884fb 0x190c5dd83410696 0xb4e025866d0ea6 0x353c16986330265))) (q (q (w 0x218c18f866d0e76 0x9f442f886914b6 0x2a401d87ed0176 0x5ec11887ee8267) (w 0xb54167830a863f 0xc7c3f542cf85ae 0x9f43f741338266 0xf74618882684fb)) (q (w 0x268c239852307e6 0x97c1978019046a 0x38c07882a30f5a 0x18c439d86a30256) (w 0x4f433686610fa6 0x1fb412b87eb0176 0x2a7420b40198076 0x14dc00c42d78a42))))) (q (q (q (q (w 0x9f409980a902f6 0x6d47a040198fde 0x74417180ed0896 0x273412b87d31eca) (w 0x5c432b86a90cc2 0x1eb412b80bb0c62 0xec3f686610d46 0x1fac11c8b368153)) (q (w 0x1aa43d681690152 0x95c33086570d46 0x12aa099c03b0fda 0x11cc26187f501ea) (w 0x4f420789370a42 0x5ee01d87ed0176 0x1fbc00c85370265 0x8840b8823a8033))) (q (q (w 0x3c410389fd0326 0x195c35486e30256 0x647084133837a 0x2e045dc907c8033) (w 0xec3f6830f01ea 0x13cc09986188327 0x5c41998385097a 0x4ac07880ed13fa)) (q (w 0x4ce32b86e301ba 0xa620c9c1930945 0x1aa433086a30dee 0x37b422f423b8cae) (w 0x2ec10a427d9356 0x85609e803b0fda 0x95c4f58ea71e75 0x198435181bd1da6)))) (q (q (q (w 0x1fec00c86570dc6 0xc7e0b987ac8617 0x2a601d87ed0152 0xa6212ac2551169) (w 0x5cc112822113ea 0x88607882551d96 0x346c380847d057d 0x3d4c4ca83130f8a)) (q (w 0xc6c11088a50b22 0x1a8c3fd81bd0076 0x195c35486e30cc2 0x2c4407680dd0176) (w 0x19b435e8c5700ce 0x8942e442218fd6 0x5cc14c8d43044b 0x884187882d1d96))) (q (q (w 0x315c47680f100ce 0x1fec76980bb1622 0x1a8c33686bd0fd6 0x6432b86e30cc2) (w 0x1b7c12a88ae8443 0x4ac5184255837a 0x95601d87ed04aa 0x6f409586df0265)) (q (w 0x8843f682551462 0xc2c3fd80190076 0x64c51841338fd6 0x4ce3fd87eb0266) (w 0x64e1f88ccb1229 0x3b342cd81b91035 0x1a7412f85290bea 0x181474d82990022)))))) (q (q (q (q (q (w 0x273435181fb0176 0x95c07680f10cc2 0x27458a85f48443 0x88445788c30a52) (w 0x19844e686a304ae 0x3c400c866b14a6 0x405c459422181da 0x130c2e9430b8032)) (q (w 0x1f3c2c38385097a 0x165c3358a530ca6 0x6e458a87d08667 0x1984351833305c2) (w 0xcce06e80ed01e2 0x1fec199901703b5 0x3743fb80bb132a 0xccc80b8afa8667))) (q (q (w 0x2ec18989950616 0x4cc3fb87fb0442 0x2022110c0dd1da6 0xc2e32987cf1dd2) (w 0xc2c22580b720fd 0x2e0483e8597018e 0x1fec07a822111d6 0x1af432987a70fee)) (q (w 0x88600c8ed30cda 0x1ab47748da300dd 0x2c42037c6990d3e 0x3b4c33686bd0442) (w 0xc2e00c87f88443 0xe142c481b91629 0x17e42fa841b0982 0x273435182570a52)))) (q (q (q (w 0xcce3358a530cc2 0x77e07a83eb03bd 0x18f4136830f1069 0x5dc1a782990a86) (w 0x77c33087810d46 0xccc05d8c570626 0x3b4078866d0d7a 0x7ec18580dd01c6)) (q (w 0x20b20efc0f50fea 0x225440a87dd1cca 0x30e061866c84db 0x1af411081df1621) (w 0x1fdc3fd8ed30cda 0xc6c16741df8266 0x2c6c41a422183da 0xa8c18682210b16))) (q (q (w 0x2062167c14303da 0xb3c0f686191f02 0x77c3fb87f9028e 0x368a099c0190266) (w 0x5e41d08887068a 0x3c406e853304ae 0x194c3b588af01da 0x19844e6866d0e76)) (q (w 0x31bc45941df916a 0x6401d8853202e 0xb3c18781de859f 0x23ac01d8853137e) (w 0x4cc00c88a10032 0x224423c806e83bf 0x1eb459d8b0f0022 0x3b407881fb18ae))))) (q (q (q (q (w 0x1af4329876b03be 0x1984351866d0e76 0x5e41d083850076 0x4cc00c853301ba) (w 0xb3c0c3888a859f 0x37409981790742 0x64329876b0a66 0x11e4008806e82f3)) (q (w 0x3f9c0c68c570f5a 0x7ec0bc8b8120fa 0x1dac07680f101ea 0x1a8c33686bd0ca6) (w 0xec3f6803b0cc2 0x2ec0a98bb681db 0x26d20bcc019202e 0x2dc0bb86050026))) (q (q (w 0x27b2009c6610f02 0x2fcc009844b1542 0x2e0483e90510aaa 0x77c07a80dd02f2) (w 0x3b480b86530f4e 0x3b601d87ed0266 0x1b2c37e8275057d 0x65423e82191e06)) (q (w 0x316c02f81690022 0x315c3d68b2b0626 0x1af418d82570176 0x1fb433086a30cda) (w 0x61e07a87f50076 0x215c0cac97d0fbd 0x2e045c19050859f 0x61c80b82cf02f2)))) (q (q (q (w 0x6401d80ed0cce 0x77c07a80dd0266 0xec4f240ed8fee 0xa62076c0ed02f3) (w 0x24220c3c7931d46 0x222c0efc2e1044a 0x19c7068187110e 0x2ec302879300be)) (q (w 0x198435180dd01e2 0x1af458886570dc6 0xec7f342258cda 0x19c0ef42cf81ea) (w 0x277c16786050532 0x3d407888eb1702 0x1b8c33086a30076 0x89458880190cae))) (q (q (w 0x1af43f581330076 0x3b4c00c80ed0cda 0x1fac54480a881db 0x353a112c23103bf) (w 0x22cc443847b05a6 0x2c6c4134231915e 0x19b439d870f101e 0x2bec4aa888a859f)) (q (w 0x1fb405d8231059e 0x19b439d81470286 0x3740a9812b0076 0x2cf43f94153a02e) (w 0x19b43a987f91002 0x8c601d87ed0176 0xcfc70282cb0c79 0x38347228a1f0d2a)))))))) (q (q (q (q (q (q (q (w 0x17c11882cb8742 0x1fb405d81531342 0x3b411290170076 0x1b7a0a9c1330032) (w 0x1fe4118c17318da 0x1fb4167c0bb0256 0x54c33086a30fd6 0xb4e00c803b01da)) (q (w 0x14fc5a98555057d 0x92c7a98b5b0e02 0x3a8c14c82970eba 0xec18d8a5f110e) (w 0x22e433087810d46 0x184033866d0d7a 0x17c16580bb1342 0x54c3f582d31342))) (q (q (w 0x4cc2be8147044a 0x3b43f680bb0032 0x4ac11841538076 0x54c3fb42258176) (w 0x54c1c387ec82a7 0x54c840424b8076 0x51e0a3826c857f 0x9b610b81b30f49)) (q (w 0xc2440182af0ff9 0x51c13686cb1002 0x2ec4d0805f202e 0xb920a3c03b0fda) (w 0xa5c3ae8b5b16a6 0x1843fc81730597 0x51c3f582d380ce 0x1e0412582bf1342)))) (q (q (q (w 0x4cc2be86610d46 0xec3f680bb0032 0x3b63fb80ed02a6 0x287c19e88fd06bd) (w 0x2db414c41339c8a 0x198435180bb0a12 0x1fb407682570472 0x405c50141478076)) (q (w 0x51e00c81470176 0x17c10b8a4503b1 0x6411c81470c0a 0xec3f680ed0176) (w 0xc4c80b8800828f 0x19b435e80bb210a 0x51c3f687eb0686 0xa620a3c03b0ff6))) (q (q (w 0x198435186051c2e 0x8e412b80bb02a7 0x2acc363421781da 0x2edc6758e0d07e6) (w 0x2ec80b860500be 0x8e40a3803b042e 0x3d406e801901da 0x277a10bced30186)) (q (w 0x1fac0c3829915b2 0x198435180bb030f 0x92e12b853301ea 0x1fd402f8e0d1a6d) (w 0x1fac07a80dd0c0a 0x19cc0a382170176 0x1fdc01d87ed0176 0x2ec11c823a828f))))) (q (q (q (q (w 0x95c0ef803b0fda 0x3b40efc03b0fda 0x369c3df8956842f 0xec11c81ed152a) (w 0x2720f6c13d0032 0x1b943be822f0a5a 0xc3c781844b116a 0x27f44df816b02e2)) (q (w 0xc6c0958225040e 0x198435181bd0fda 0x19ac52986570dc6 0x1fac51880190076) (w 0x3b42e087fb03da 0x59a0b5c217028e 0x8e40b08a9506d2 0x1a8c1674171827a))) (q (q (w 0x1fac01d87ed0cc2 0x3b40b5801902e2 0x1e0416941bd828e 0x2ec33089a10d46) (w 0x1fac0de803b0fda 0x85c0b5857d02e2 0x3b60a380ed0032 0x134284825918e9)) (q (w 0x1e745ac839503f6 0xf3c43288670c0a 0x3b607687ee828f 0x3b720b5c6c304a5) (w 0x1a8c302829900ce 0x2a0c0b541718cc2 0x2b3c2ac8259049a 0x21940b98ae90532)))) (q (q (q (w 0x1e0435188671092 0x98414b416b8cc2 0x10c0b980670532 0x78c34e86d6837b) (w 0x4bc36f87730092 0x353a0f6c0b1016e 0x18e03181370096 0x1bec09a81bd0271)) (q (w 0x2c4c5d841bd8d7e 0x42e1d0858d0216 0xe8408586af0c01 0x6429980ed0076) (w 0x85e01d8f948217 0x3b428288d90561 0x8bc1cb8672845f 0x85c08587ef01da))) (q (q (w 0x8bc79c8672845f 0x42e01d810b042e 0x37c4117c05f0c09 0x3c3c788813304c3) (w 0x3b408580190076 0x85c5b0803e8267 0x16aa01fc0ed0266 0x23ac8288811052a)) (q (w 0x1fb433988d91702 0x405c0998217007e 0x42c3f780190076 0x5a44e2821a807f) (w 0x198435182570532 0x181402f86570d52 0xaec3f587ed0217 0x209a099c0ed0076)))))) (q (q (q (q (q (w 0x37ac3fc829587d6 0x37424f80ed02ae 0x142158c0190ce6 0x38c1588f0d052a) (w 0x19b433986bd01ba 0x4cc076849f0032 0xfc10b802b00a3 0xd8c4cb402b8fde)) (q (w 0x222c443888f0506 0x1d411c8f5a807f 0x2a9c5cc8a8506e6 0x103c0268f051b82) (w 0x1441a88e608267 0x3b401581330fde 0xae01d87ed063a 0xdf43f790830fa5))) (q (q (w 0xec01587ed01da 0x3d2c4a2866480a3 0x8d416b862d14fe 0xa8c3f5823b0c02) (w 0x1fbc12b8e9b0152 0x2ec09e80ed0d12 0x14432b86fb0fda 0x4ce00c803b0056)) (q (w 0x2194430873510bd 0x1d4c09983870477 0x2ec00c80510cda 0x1fba028c03b0fda) (w 0xac076837d02f6 0x3b453686008267 0x6401d802b027a 0x2c2411d417b80a2)))) (q (q (q (w 0x144099817b03be 0xec3f680bb0032 0x298c7878c3880a3 0xc3c57e89268267) (w 0x2c745fa827c82f7 0x249c6c98c99059a 0x9b43658235060e 0x1fd407a89a100be)) (q (w 0xec3f680bb02f6 0xb2a0bdc13d0266 0x18403387f91d52 0x1fac3fa80f51342) (w 0x198437d878102f6 0x1fb405d857d0cae 0x1fbc09e81330076 0x64076802b00a2))) (q (q (w 0x249c49a89aa8267 0x2a6420b84e906f6 0x5ee09e85230a3e 0xb5c55684e9124d) (w 0x11cc236841b163e 0x4f4076816102f6 0x19b43a987ed0176 0x6401d802b0266)) (q (w 0x894786882c82f7 0x34dc4d080dd01c6 0x1fbc3f680bb01da 0x6401d86570df6) (w 0x38c0bd87ea81c7 0x2b2a0bdc1330056 0x356c21784b71c1e 0x59c54b8e1f035a))))) (q (q (q (q (w 0x584148832f152a 0xd4400c803b0472 0xac09e80ed14da 0x249c13f89a0835b) (w 0xd440d687eb1a6e 0x1fb405d80ed02f6 0x4cc028803b0056 0x23cc5928b2082f7)) (q (w 0x12241b084c31606 0xfc48282d701ea 0x2ec09e8a9b0fea 0x19b43af87530d7a) (w 0x86a01fc6530f82 0x1e940d98a491daa 0x268402f826d0d96 0x1fbc01f842d0946))) (q (q (w 0x4f40768161202e 0xec01587ed0176 0x4cc00c817b00a2 0x201c1ac87f480a3) (w 0x2ec69b89a111d6 0x19b43a9817b0fda 0x6b600c803b0266 0x1460d680510fd5)) (q (w 0x6cc07a805f1e29 0x6846ad87f50432 0x1fbc1978a9502ce 0x2ec00c823902c2) (w 0x1440bd803b0fda 0x2182028c02b027a 0x23ac4038359044a 0x195c4d087530df6)))) (q (q (q (w 0x1443f58d370cda 0x2ec00c813302f6 0xae01d802b0fda 0x116c33980dd03ed) (w 0x2ec13f867280a3 0x4ce01d80ed0fda 0x181406e805f07c9 0x1fb407680bb0ce6)) (q (w 0x5a416341618076 0x201480b8a09106a 0x1814476825700be 0x19b435e80bb0a12) (w 0x13401586570df6 0xec0b081570fda 0x58609987ef01da 0x42c5b283eb1a81))) (q (q (w 0x1af424f80bb0ce6 0x4cc3f780190cda 0x42e01d87ed02c2 0x3c3c5568215124d) (w 0xb5a099c13d14c6 0x11cc69f841b16d6 0x19b43a9851f0a42 0x1ff42df880282c3)) (q (w 0x58426184e702f7 0x42c09e87ed0266 0xac00c803b01da 0x2a6c028849c8217) (w 0x6bc68e80bb153a 0x1fb40aa84e9165e 0x146026803b01da 0x14401d8f950061))))))) (q (q (q (q (q (q (w 0x2a452680ce80a3 0x3b432b86fb0fde 0xec3f6813d0056 0x2a608587eb00a2) (w 0x1fac07680bb0575 0xec3f680a90216 0x42c3f580a901c6 0x25ac49380508153)) (q (w 0x3b40548351081e 0x2fa4081809480a3 0x2a40aa84e9153a 0x256015805101da) (w 0x4da067c2390a99 0x22fc69b8f311bd2 0x29b420880cf0fd6 0x19b435e80a906a2))) (q (q (w 0x254076803b00a2 0x1443a0803080a3 0x254493809501da 0xc607680a906a2) (w 0x21a440585ab10d9 0x1448a405190ca 0x25601d89d11792 0x3aa4054cc03052d)) (q (w 0x268402f80950fd6 0xcfc02887f501ea 0x11cc32b86430df6 0x6bc5b08d1d1e62) (w 0x3b401d87ed02aa 0x14601580190062 0xc402884a302f1 0xe140ec8192812b)))) (q (q (q (w 0x130c3f584ad148a 0x1fbc57e8c9904aa 0x1d7c3fa89270ff6 0x2ec4d0866d00be) (w 0x14425180950fda 0x6401880ed0076 0x85c02e40518056 0x8c447540958062)) (q (w 0x1bec3f581131a6e 0x1f4c80b40cf8cae 0x39943fa803f01ea 0x25405d87ef019e) (w 0xc4076803b0fda 0x30a01fc0510032 0x1fb4018803f0946 0x2b8433940958076))) (q (q (w 0x2242067c7ed01da 0x200a071c88305ce 0x44c6c180e30ace 0x19ac49387fb0fde) (w 0x25409e87ed0176 0xac028803f0946 0x90201fc0310076 0x201a028c15509ee)) (q (w 0x25609588eb06b2 0x1fac11c826d0fdd 0x38e4d0805f1a6e 0x1d4c02e87f5012a) (w 0xdbc79880510cda 0xec01580190fda 0x17601f803101da 0x29e454083e7186d))))) (q (q (q (q (w 0x25620789370a42 0x2543f680bb01c5 0x3b401d802b0032 0xc402e84a3007e) (w 0x128c01d80ce8033 0x6409e803100ba 0x16b45e08aa68033 0x230a015cc41183e)) (q (w 0x17dc23d82f1187e 0x34c2018cbb314a2 0xfe443888f1416 0x17e420d8e831315) (w 0x2ba02ec661139a 0x155440c40958902 0xcc464c40af969a 0x298c2498374819f))) (q (q (w 0x3b6239895481c7 0x40e207875b1e95 0x311428e856d15a9 0x59a085c40f0bc6) (w 0x62c3f541139d22 0x4ce0c087ea8257 0x238a03ac1fb00e9 0x73c3f5416183f6)) (q (w 0x60610887ea82f3 0x1faa0c1c1830fd5 0x26e43f5418b841a 0x6b652387ea8343) (w 0x1faa0e7c1fb0fc9 0x7ec5ef41d98db2 0x7de6b187ea83bf 0x1faa106cd5b0fd5)))) (q (q (q (w 0x361c3f542119b16 0x85e6ae87ea842b 0x1faa10cce8f0fd5 0x7ec56c421b9f3a) (w 0x8c672c87ea844b 0x1faa11ac1fb1bb5 0x31343f5423998aa 0x9060fd89f28477)) (q (w 0x2bd212ac7850fd5 0x9ec3f5426d83f6 0x9f646587ea84f7 0x1faa13fca390fd5) (w 0x26a43f542839c56 0xa561ad87ea8523 0x1faa0e9c1d30fd5 0x1c7c3f542b19322))) (q (q (w 0xafe0fd8d048577 0x1faa163cc2b0fd5 0x13c3f542cb92de 0xb3628687ea809f) (w 0x1faa167ca2d0fd5 0x35243f542d39b36 0xb863a887ea85af 0x1faa172c6b30fd5)) (q (w 0x7ec5a742e789f6 0xc2651d87ea85e3 0x1faa185c5750fd5 0x266c3f5430d91ba) (w 0xc7632087ea861f 0x1faa198cf8b0fd5 0x6243f543338bb2 0x7260e487ea8313)))))) (q (q (q (q (q (w 0x1faa098c1310fd5 0x12cc3f543418962 0x8de11b87ea868b 0x1faa1a7c5090fd5) (w 0x8c3f543519d16 0x51e0a387ea8047 0x1faa125c1fb0495 0x7ec0c3415382a6)) (q (w 0x64e0c987ea830f 0x1faa0fdc2210fd5 0x2abc45d42219c6e 0x38c23980cf068e) (w 0x3e621a3c8bd14c6 0x6402043599f8a 0xd7e00c87f086b7 0x1921b0c21d1f1d))) (q (q (w 0x34b450840658eba 0x2a042904363827a 0xf1461c850286d3 0x103c49b8521166a) (w 0x3740f9857086e7 0xdd600c8b1118ae 0x315c595817718f1 0x1bec35f88651622)) (q (w 0x1bec7618c510cae 0x18f20bbc3cf0cae 0x2184077842519c2 0x374021805f1c1a) (w 0x1afc5888c570176 0x7ba1bec3cf0cae 0x2c4462b87ad0086 0x1afc1be81ef879e)))) (q (q (q (w 0x2a1bec6570df6 0xdf480b438f9f06 0x72c396437d86b6 0xd7c2be828d0032) (w 0x352c1ad901706fa 0x2dc41ba41cb8032 0xdf60e586570d7e 0x30fc6d183a30531)) (q (w 0x21c4633825702e6 0x217443b887510f6 0x1bec329876b0032 0xe5e336873b0cae) (w 0x1d7478b439d94e6 0xa6430d86810747 0x3d1444583931a12 0xe5c1ce88af10d2))) (q (q (w 0x195c37d86e3051a 0xd6c0e5837d202e 0x72c00c8d4a8397 0x1960328d088397) (w 0xd6a1becf451116 0x13d46774393a02e 0x195c3548177072f 0x5de2be835f0fde)) (q (w 0x18f42b8841b04e5 0x195c35f80bb1622 0x64285801910ba 0x3cfa0bbc1770396) (w 0x315c3d68b110022 0x1aa41cb8cb884e7 0x5dc3f7857d0cae 0xd8c24b88ce82ef))))) (q (q (q (q (w 0xd6c00c8177072f 0x5de1ad90170396 0x641cecb710fe1 0x1a4a1d6c1770753) (w 0x1dcc3ae8299001e 0x6d47a8869b02e6 0xaa415281d105c6 0x6d612b82270706)) (q (w 0x1fbc6d087f106fa 0xa3400c83ad027a 0x72c333863f0afa 0x1aa437d86530e22) (w 0x5dc33089cd0cae 0x5de1ad901706b6 0x72e32b86bf06e9 0x1a0c2698c610731))) (q (q (w 0x319c2888da300c6 0x21ec44081cb10e2 0x15f400c887710ea 0x1afc329876b02ee) (w 0x1fbc336873b0cae 0x22ac0f780ac8397 0x1afc37d81cb158a 0x5dc2be80190cae)) (q (w 0x2e1c05141cb8fde 0x200a051c3a101a6 0x92c18b40d3958a 0x7be146801910e2) (w 0x1f4a0e5c3a90395 0x301a07acd7501ea 0x2ec1c2863d170e 0x1cec43a887b119a)))) (q (q (q (w 0x6cc33b424b8cda 0x32dc1a4824b1bfa 0x95c19a80f50d62 0x5dc00c86f905ba) (w 0x1f4a07ac1cb0a66 0x1fba0e5cac520fa 0xd7c0bb857d01a6 0x147c2748a1082ef)) (q (w 0x4f400c868914fe 0xd6c07a87ef070e 0x1a4a0bbc17701eb 0xa643ae80bd03a2) (w 0xea40bb424b8c36 0xb8e18f887682ef 0x96a07ac0f502ed 0xe4a0bbc6570d7e))) (q (q (w 0x2b7c62140f581ea 0x2ac1a0425b879e 0x5dc0e542ab8556 0x3d4299825b0afa) (w 0x3d0c0ee417786b6 0x227c46c817300c2 0xa620e5c8b52072 0x88c15281d11e7a)) (q (w 0x2d045618173043e 0x5dc11281cb047e 0x194c38887ef04ae 0x1aa437d86bf0dc6) (w 0x14cc12d835f0cae 0x3e20bbc35b01ea 0x1d7405e86930376 0x5cc68482990c36))))))))) (q (q (q (q (q (q (q (q (w 0x1bec37188b5113e 0xe4a07cc2570cae 0x165431141bb82ee 0x72e2c9858f070a) (w 0x6ea07cc0f91101 0x40a0ddc0191a96 0x3d40dd8177027a 0x40e1ad901706b6)) (q (w 0x64431816f10b9 0x5de4e28a2682df 0x21d44388c351101 0x224415b88aa8377) (w 0x1aa40bb81bb158a 0x95c299857d0cae 0x3d4081801902de 0x9ba0ddc0191a96))) (q (q (w 0x21cc2b888810992 0x1fc20eec01910ea 0x195c354817701a6 0x1fbc12b85330afa) (w 0xe4a069c0f50032 0x5bc0f781778376 0xa620ddc0f50206 0x61a0f7c61b0746)) (q (w 0x195c37d849f0176 0x6ec0358187851a 0x40c00c816f04ae 0x5be0bb80f50a66) (w 0x1bec00c82e310b9 0x5bc0a481bb8cae 0x3454032422582ee 0x6ec1128863110a)))) (q (q (q (w 0x1aa437d828d02de 0x405c08181770cae 0x64171406586b6 0x61a081c6570df6) (w 0x34c3f7853304ae 0x7440fe81ee82df 0x3e45a08dfd1586 0x1fbc12b810302de)) (q (w 0x1c4437186fb0d52 0x34c11a86530cae 0x405c07a80190a66 0x1c143f740d386b6) (w 0x194069813d14da 0x4f427b835b01ea 0x3d41ad806501a6 0x34e0b9829880cb))) (q (q (w 0x1961ad8065202d 0x21d4439847b0ad1 0x47403240f590fe 0xf6443840f98032) (w 0x40e43f887510f6 0x1bec3548e470ed1 0x103c178416f8e32 0x2174056886282ef)) (q (w 0x2b600c82dd0032 0x196032863301f1 0x2c4207cc0bb069d 0x195c35f80bb028e) (w 0xce4228414780ca 0x3e603280f8830f 0x51e026814704ae 0x244e780590931))))) (q (q (q (q (w 0x3e402f80dd02d2 0x2ec3028b110f5a 0x1afc0a380ad04ae 0x2972004c6570df6) (w 0x329c12f83850372 0x17c07880110d2a 0x2ec62b8b110f5a 0x294c32b86fb0d7e)) (q (w 0x27422240598cd6 0xa943db8ca70a52 0x2cac78180f104be 0x1afc05d8c571622) (w 0x19ac52986570df6 0x3e633089cd04ae 0xb0432987110456 0x91404680c2828f))) (q (q (w 0x236032801910f2 0x225a0dccb810fa5 0x1eb4634801101f2 0x2340dc822b18ae) (w 0x1bec35f86530e22 0xd6c31f80650cae 0xb2207cc7ef0012 0x19433089cd0032)) (q (w 0x340a341b984ae 0xb04143822b00b2 0x194c388828d0372 0x241ad863f00ca) (w 0x23202cc0f90fde 0x772046c01900d6 0x164056808d00d6 0x1f4a004c0190012)))) (q (q (q (w 0x195c37d8b1501e2 0x19ac529809d04ae 0x14a42fc84290bea 0x16612b8661139a) (w 0x16419a80870589 0x14a412b90131aea 0x246b586f90fde 0x19433089cd0032)) (q (w 0x1ae154822c8013 0x9ca046cb33115d 0x32e467782a50452 0x8ac32b86fb0d7e) (w 0xd7c3fe86530e22 0x1943fd409d8fde 0x21cc6cb8878815b 0x21dc440887b10e2))) (q (q (w 0x641cb804081e3 0x2604e80090083 0x1fec3fc80591005 0x19400480598fde) (w 0x3b2c2e28dbc8013 0x21ec43c824515e2 0x6442e828d10ee 0x19843c086570dc6)) (q (w 0x24032866b14a6 0x3e613c86dc813b 0x2ff423489f90bf2 0x28642ac80bd016a) (w 0x219c434816b02e6 0xa344328b5915d2 0x27343c086570dc6 0x27400480650cc2)))))) (q (q (q (q (q (w 0x6d41568382816b 0x1bec3298711116e 0x19844e686570d52 0x199c04e800900ca) (w 0x2405a8343016a 0x5bc0b9824a817b 0x95c1a188bd115a 0x2404e80bd016a)) (q (w 0x195c37186fb0d52 0x25ec5d4400980ca 0x6408e409d86a6 0xd6c80b80090c66) (w 0x5a410e890e8013 0x6dc10f8908816b 0x4766278456817b 0x19468480b51245))) (q (q (w 0x2432b86fb01d6 0x1aa4294811c816b 0x273412b87810cae 0x17043fc811d8cc2) (w 0x241ad863f0cce 0x1fbc1af80ad016a 0xd6c319835b202e 0x195c37d831e815b)) (q (w 0x2d438488ac816b 0x2b43f7806504ae 0xd6c319835b202e 0x2d605e8456815b) (w 0x1be205ecaf90fdd 0x1fbc05e87f1023a 0x199c00485c10032 0x1943fd835b0c7e)))) (q (q (q (w 0x405c0568041015a 0x261ad863306b6 0x6619b8bcb1809 0x26032800900b1) (w 0xfb419f8c2118d5 0xe4a020ca17029a 0x285c63240098012 0xd6c319800880b3)) (q (w 0xcec0c340098fda 0x2431a835a80cb 0x2b671489d08013 0x1fda05ec40f06d1) (w 0x31ac1f6411d829e 0x204439a8814828f 0x1d4c378414d901e 0x387436d416b8cda))) (q (q (w 0x220b7c8b5117a 0xbec438418785be 0x3e342c983a1061a 0x17c1bf41b58012) (w 0x14cc2c983850c0e 0x21fa0dcc0091f1a 0x87417d887b1b52 0x6e400389b30432)) (q (w 0xa0c2ca8f8d061a 0x6d60048533036a 0x1e9c0da82fb10ed 0x24299830d0ca6) (w 0x6e617d8008836b 0xe9c3f141bb8fe2 0x864099830903ce 0xbd40b38c8f1f32))))) (q (q (q (q (w 0x1fc40048f8d05ee 0x6d67d981b50376 0x170c0cd864f0ac5 0x30fc6d184d909aa) (w 0x3e141fe8ae7119a 0xc844b8874d1306 0x1c443b587a70e72 0xe8418d86530cde)) (q (w 0xa0c2ca8593070a 0x14cc18683050f76 0x240da831b1f1a 0x1d343688c3e83a3) (w 0xc844b8898303ae 0x15f424f83050f76 0x194c3b587110636 0x75e004866f0e72))) (q (q (w 0x41410e87bb19dd 0xc6c7c682f3059a 0x188445941dd8012 0xc140eb87bb10a6) (w 0x194c38881b50636 0x15ac18641d78012 0x7440da81dd03ae 0x19fc1c741b58012)) (q (w 0x3e3418583a10326 0x1e9c32841d18012 0xe8410e87fd0ca6 0xd142c985951f32) (w 0x6d47c685330506 0x6d60da836d0012 0x2674299836d03a1 0x2cea0e8c0090742)))) (q (q (q (w 0x21d443b8b63133e 0x24438884b10f6 0x245b1884c83af 0x23c404c851683bb) (w 0x2dfc09a41ef8012 0x1ccc0ee8abd0692 0x8745f7871111a6 0x7bc17982cd01ba)) (q (w 0xe140dc87bb03ae 0xa0c1868593060a 0x240e88f8d0a66 0x75c80b81b483af) (w 0x220dac1b50c6a 0x384c40d41d7860a 0xbe400441dd9142 0x2c448358c56844b))) (q (q (w 0x1cc4361838510b6 0x2b6c1f985ea845b 0x22d45bf882d0b2e 0x195c35f8225045a) (w 0xbec0da87f70ff6 0x18040fd87fd0012 0x32f47da8e2e846b 0x2c4462b80dd00be)) (q (w 0x8d40d987ed0012 0x18040fd86570d7e 0x221c5d2882c846b 0x6cc401823f8d86) (w 0x20c46c78ada8497 0x6e4112824b1186 0x6d43fb81fb0ff6 0x1eda125c2350c02))))))) (q (q (q (q (q (q (w 0x106c3398c3d1e86 0xe1425e84b701ba 0x14a426184471316 0x22d461f8da300c6) (w 0x194c3b5885b1122 0x19bc39c86570d7e 0x8fc12bc661139a 0x7644ac89da847f)) (q (w 0x97e0048cbd05e6 0x2084037c0b100dd 0x1bc426426f801e 0x3e007826f174a) (w 0x31c2008adb1059 0x8fc0228597001e 0x1ff432987a70ed6 0x37409b86731006))) (q (q (w 0x92c11281b904be 0x1fec3fb81fb046a 0x18fc0da86570d7e 0xdc4bc400f8c02) (w 0x316c2398dd31826 0x59c3dd88550176 0x234201bc0091ada 0xa94761406f8d4a)) (q (w 0x2a8473986a10022 0x166c5888c5718b6 0x214c4168b7f0b32 0x1afc3f887310b0e) (w 0x19bc52086570df6 0x8d61c2806e8023 0x1eec32b86bf0022 0x92e1c28cfe8023)))) (q (q (q (w 0x6cc01b80110ff9 0x3c182809d00ca 0x6d417f81670322 0x460048d6d0c02) (w 0x228445182350e61 0xc1404e87bb0022 0x18040da86570d7e 0x4600481b3001e)) (q (w 0x165c02f824b0b0d 0x8b442988b518ae 0x19bc52086570d7e 0x3745bf8672806f) (w 0x195c35f8037045a 0x6d43fd87fd0366 0x774451409d8022 0x1be4361833483bb))) (q (q (w 0x4404e87fd0ff6 0x460d9800f036a 0x2204ec2630011 0xbd4004422d84ca) (w 0x92e17f8008846b 0x22131c2fd0011 0x3e3400441d583aa 0x9be28c800884cb)) (q (w 0x22084c1090011 0x4140044107820e 0x9ce1768008820b 0x22080c1010011) (w 0xbcc00440fd81fa 0x71e0c381c6850f 0x70a12ec18704b9 0x35b400441c3830e))))) (q (q (q (q (w 0x5e60bc8008856f 0x22160c2f70011 0x99c004426b84d6 0xb16175800884cf) (w 0x2216ec3030011 0xbbc00442df8602 0x6860d0800885c7 0x220e7c1cf0011)) (q (w 0x28fc00442eb9966 0x296052800885db 0x22177cb290011 0x76400442f199c6) (w 0x77e0ef800883b3 0x22179c1871aa9 0x61c5e742118422 0xbde28a800885eb))) (q (q (w 0x2217ccdb90011 0x30a40044215842a 0xbf673b800885f7 0x307217fcb190011) (w 0x8640044301830e 0xc0e38d80088433 0x2207dc18701f5 0x2ffc004430598b2)) (q (w 0xd0e4a38008863f 0x221a7c3bb0011 0x3e24004423b8476 0x906120800886a7) (w 0x221adce750011 0x9a4004435fa12a 0x79e0f3800884d3 0x221b4cb770011)))) (q (q (q (w 0x9b400443759c7e 0x9f613e800884db 0x22141c2830011 0xac400442918522) (w 0xaee15d80088563 0x221becf5d0011 0xa7400442bf857e 0xb361668008853b)) (q (w 0x22167c2cf0011 0x26cc00442d385a6 0x7360e68008870f 0x2205fc0bf0011) (w 0x35cc00442e185c2 0xe4e8158008871f 0x22184c3090011 0x61c001430b8616))) (q (q (w 0xc3618680088007 0x22187c30f0011 0xb4004431d863a 0xe666c48008805b) (w 0x221d1ccbd0011 0x61c3cd43a7931a 0x7260e480088753 0x221d6c7b50011)) (q (w 0xd1400441318262 0xec66138008868b 0x221d9cb0b0011 0x61c420403d807a) (w 0xeee5b18008876f 0x3121e2cff10011 0x24e400440c5830e 0x67e0c3819e8013)))))) (q (q (q (q (q (w 0x6f20f6c18703d9 0x6d43fd4187830e 0x57c1528922837b 0x1c8c438884d0b8e) (w 0x11e423a8da30d4e 0x64433e895b0986 0x166c1c2824b02ce 0x14a440d898b0b32)) (q (w 0x1fe40d986530ed6 0x1940de82b7001e 0xf4e0088601036a 0x374238841b13b5) (w 0x221458880bb0692 0x1ff41e988511142 0x19b43a986570d7e 0xf4e0088179036a))) (q (q (w 0x368c1c284c306b5 0x95c2cb89870b0e 0x2904329876b047e 0x3ec31b423f8cde) (w 0x17426182590d4e 0x127c08a810506b6 0xe1432b86bf0572 0x1aa02ec98b0722)) (q (w 0x417462e8ac3141a 0x23440d859f00ba 0x21ec44588af1186 0x1f3c388823f10ae) (w 0x6f41e981dd0ca6 0x3c300863f036a 0xcd2008c0110366 0x1cc436183850766)))) (q (q (q (w 0x1ff43fd87bb0df2 0x3c0da81b30022 0x1760d681668023 0x195c35f824b0d4a) (w 0x2f4c2fc406b85ba 0x236058807d00fe 0x1ae0eb87bb00d5 0x48c53b8df10c09)) (q (w 0xbe4554820d00be 0x244045816700ba 0xa1c1c382df12b2 0x172091c1050746) (w 0x7761d181bd9f42 0x2c4462b80dd00be 0x208426d8c94847f 0x8fc428885b10aa))) (q (q (w 0x1afc32987cf0246 0x3c008806b0cae 0xe140c94123836a 0x4142948d0c8327) (w 0x1fec3dd86f9066a 0x4403581230ffa 0x19bc3e78a41001e 0x257a007c1b50ca6)) (q (w 0x21fc550822b201e 0x195c05d831318b6 0x166c0ca86530e22 0x1bc1c285870b32) (w 0x6e433389690d92 0x19bc52086570d7e 0x37458881948023 0x199c0d987fb0022))))) (q (q (q (q (w 0x257a008c6570d7e 0x1ff2035c8751306 0x195c0dc806b0022 0x18ba008c1b5001e) (w 0x1be1d3826f086a 0x8d40b38c8f05ae 0x2082091c179056e 0x65642c885b140a)) (q (w 0x89409180dd1622 0x324c46441238fee 0x324c42a42579176 0x95c18980bb10b6) (w 0x21ea137c66f1482 0x260c65c41c18382 0x2162137c26f10ea 0xfcc588806b14ce))) (q (q (w 0xe1467f83ed01ba 0x2c7c181c104de 0x1dac35f81230576 0x6d429886530cae) (w 0x440bc81b3001e 0x2ed2008c00f202e 0x1fdc24f80bb0626 0x405c00780110fda)) (q (w 0x8fc0d34011801e 0x195c35f880100d6 0x3c33381b9202e 0x3e0c0ee406b8022) (w 0x1340ca800b020a 0x23142618303047e 0x8fc42841239002 0x195c3b586bf0246)))) (q (q (q (w 0x1ac008800f0ca6 0x1ae11f87ec8023 0x4600790170021 0x25ca091c05f0535) (w 0x20043fb847b0176 0x48c14c41a78fda 0x1bec35f80bb18ae 0x4480b81a68247)) (q (w 0x75c508400f801e 0x40ba0d3c1b90023 0xabc19a423f844a 0x8fc45386f90ffa) (w 0x3c0d3826f8fda 0x7ec6a541a78fee 0x3e00781a703f7 0x1304151801d0541))) (q (q (w 0x262c0b483851972 0x228c46d86ff05b2 0xe9c46383b1020e 0xec1b687f1005a) (w 0x69e0bc81b30ffa 0x1e0c4518e871141 0x22a4442836d0cde 0x1ff40da81a7118e)) (q (w 0x41c14341a7801e 0x13401683b10016 0x221474388a28537 0x1e0c46388a91142) (w 0xa6c1b687fd0cde 0x18d40da800f034e 0x41c00541a7801e 0xcd43d1836c8537)))))))) (q (q (q (q (q (q (w 0x229c3dd87fd03ae 0x3c0d387fb0076 0x3e0078635036a 0x223a0d3d03505ad) (w 0x25f423d88b31ba2 0x397c25e41b5993a 0x13bc0b383ab206a 0xabe0bc82650496)) (q (w 0x2f4c42d8e6b0be5 0x19b43a981b48577 0xbe67e289d685af 0x285c52c8b390679) (w 0x2c16b83039f06 0x106c21a842f0fee 0x18040bc800f0c5e 0xb5e17182650a62))) (q (q (w 0xb5a1d9cd011165 0x3f145c242d7858a 0xf403b838687a7 0x2fbc588884a80ef) (w 0x21d21eac7190d7e 0x21441ebc9830012 0x9541f1823687b3 0x1bcc0b3805d0982)) (q (w 0x97c1d182870132 0x195a04cc1c9070e 0x37410e8fc507aa 0xbba11bc287059a) (w 0x4cc00580530b76 0x1bcc0b38f991c5e 0x180411b822d04d6 0x4ce00781c905ae)))) (q (q (q (w 0x3c116c27d1a95 0x4c46a54237827a 0x4cc09e823704d7 0x99403b4133801e) (w 0x2fbc46a83ba859b 0x30346f8846f0a16 0x1d5433284730fda 0xc641ea828b050a)) (q (w 0x41410c821d1f8a 0xa4419982cd01ba 0x7441cf8d4d046e 0x405c51981c904ca) (w 0xfba11bc133001e 0xc0c50b820f1a5e 0x25a40108ccf0efe 0xe2416c4021864e))) (q (q (w 0x98c144815d01aa 0xbc40b4818f0052 0x154c32f83e31f1e 0x17840b383f31866) (w 0x405c0e48de50bca 0xcec66785bd07a6 0x26401080590672 0x4cc80b82370392)) (q (w 0x4cc0fd8127001e 0x25c1e186748053 0x40d42b78e5f0bc2 0x16680b824b02ce) (w 0x1640038de50781 0x76448e89db0862 0xf4c02cc1c9202e 0x8dc0148133001e))))) (q (q (q (q (w 0xa609981fb024e 0x9a416985330689 0xa8204bc26503ce 0xa1400583991386) (w 0x370c17d831f0632 0x25c08481070432 0xec132823106ea 0x35604787f6812f)) (q (w 0x18d408ec02d0239 0xa747cc41338052 0x18d40fb82af02bb 0x27640bf82a083ef) (w 0x99c1b4823793ae 0x25c15b8179123a 0x22aa145c1f70c6a 0x62412486ff172a))) (q (q (w 0xa2c40082871f32 0x18d433089cd03ee 0xdb401d8b85012e 0x3c01d81331a96) (w 0xb4005400f8052 0x270c5378f8e812f 0x1eec06e80a1074e 0x195c35f803b020a)) (q (w 0x2e14014800f020e 0x3c01d81050f76 0x3a7c198400f8052 0x1b0c42d40299f06) (w 0x544245413390a6 0x11c0588c7482a3 0x407467384ad0ce6 0x21dc65488250026)))) (q (q (q (w 0x195c35f884b10e6 0x4620c4c66d0ebe 0x2084175811981ca 0x75c0c48621109e) (w 0x62632b87190cce 0x75c41a84cb0231 0x7de0dc8d4a8233 0x32a431082eb109d)) (q (w 0x1c640eb81891b46 0x626329876b0cae 0x1c6442b862110f5 0x20040c4c6570312) (w 0x3c0eb81b90f76 0x3eac0ca428b8fee 0x323c0148225015a 0xc2c007823502ce))) (q (q (w 0x213a0cac265056e 0x11ec69e8823123e 0x6540e08801053b 0x194c3b586570d7e) (w 0xa2c137800f0516 0x2c7c181bc84df 0x1fda0dec0a50746 0x180418581bd04de)) (q (w 0x213c341885a85a7 0x1dac01842d79bce 0xc6007828b0ca6 0x8943f442d985a6) (w 0x1be46318cb685d7 0x11ec11f83350ffa 0xb4c145880105b2 0x29bc02e428b8fee)))))) (q (q (q (w 0xa72169c2350582 0x1afc3fe82d30312 0xa2c06e800f0cae 0x352a0c4c26f1002) (w 0x6260c4826f847e 0x214c4278a8b1099 0xa7650e82108517 0x1fdc13781890061)) (q (w 0x626064803c8063 0x19cc3af90331fcd 0x62406e826f8cda 0x14cc1328593070a) (w 0x10941ff88988313 0xa419f821d0c7a 0x11e405689d1001a 0x315c0c6805f0086))) (w 0x195c35f86530176 0x5a7 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1992482575180009390086),(4,8670262479409285283872),(7,126458871373870),(8,16980115489),(9,4464621029224144437255),(12,9335151512112833700045),(14,14161666199),(16,5132066196709703857092997833506862),(17,1058469619772219438),(20,70730204160213833235882030),(21,1139543212648259791),(22,13893034119),(24,9150666050929377591342),(25,6752269527285920596103),(26,65289410679054060817121415),(27,343042845603545052890214466638878412718112),(28,37783175096033157212422223),(29,1581239),(30,129202952192046),(31,7505115550092805134704699698167858),(32,7261726632733512506316498951528486),(38,14698537099),(39,932345738582646830),(40,72846414721437680665108637),(42,12214075406),(43,995415378242396315),(44,41377110008945446297490721744513876014),(45,1053970420540760265),(46,810742502336348206),(49,100955857984391787460165643),(50,9335174029561348972757),(53,1288129560394973216),(55,559615092755095888628296859694),(56,1013430326574719129),(57,8892366527523834789912),(58,78624343506991),(59,71031992780666433354752046),(67,139103053766689),(70,111834272426507672301527059),(71,1035928528602734689),(74,66528171450393),(75,113811735593098),(76,4888640139939753251634003684778030),(78,12282405043),(79,4612208495362153316384),(80,792727003308638254),(81,9298240006267967594703),(82,93468824330354),(84,11438098301974084894742),(86,70730646931628240864886918),(87,767595365514467839881828032559),(90,276899574642682852750170433216745376777773838401724463),(94,1085491219147260046),(95,828762947891437715),(96,58492806847479776270408966350062223387),(97,3691249690),(98,7342497225312352008637223834566662),(99,13577312604388663763017),(100,12214984736),(102,9335115480016474161266),(103,8302021240798597095577),(105,11437445226701466755094),(106,1035951071879544953),(108,3691249678),(109,11437499269896189689875),(111,8855306451275012636719),(112,119860794843279),(113,1121520016971915424),(117,139104395567159),(118,119303924473878),(120,60152678570769512973758263831053623360),(122,5030592244736755352193705091530784),(123,100953607963565375965708302),(124,517967838720729139),(125,3320540048901900681222),(126,10537361555),(127,113252851990550),(128,10537361547),(129,74962256262181968530636832),(130,14698127515),(131,14698111123),(132,14698111115),(133,623997044324487281515031126223),(135,869293696008683566),(136,1116928445407166496),(137,8302007716803763339417),(139,114852565094406978030247963),(140,76473708216171142943612960),(141,1116998272919207993),(142,1117019166459158711),(143,623989789920938291659305222299),(145,130872713992839730502680608),(146,14832279698),(147,12215083040),(149,127004801294382),(152,1085496166010060846),(153,623991299749592318643716669482),(157,7261696920056801808792437280784448),(163,76171219020335036124225678),(165,105563586494497),(166,846820508149536190439750828054),(167,1117019163707097185),(168,7140032177226632286694377113002016),(169,6493501639416145510422),(173,8892398120348642025670),(174,824255500241813550),(175,222104838832168),(176,94017841840175),(178,12987642858157554401312),(181,8486484171882576412694),(182,31131758528153741401669642),(183,76170960747889306391961638),(184,2332742040212813377453618920423446),(187,76473450479738444687343663),(188,11476754478),(189,138554573144156),(191,100616656707630),(192,94019452526638),(193,127004935774254),(194,1042420474522404676951280640022),(195,130870426294833415283015702),(196,71032878386518152450523168),(197,97318256042030),(198,8265123192968470331414),(201,69520872399636293499838510),(202,32156225370889090669274478037129313347898135920672),(203,891425031574052344718489616454),(207,846785747288899107569478582287),(208,113811265773614),(211,1085481320992268334),(214,93469830922286),(215,1121520016166494365),(216,76171477301774764259303488),(218,846825948758527408524669755474),(220,2072769),(221,2072640),(222,7637717743124064649262),(224,9150666030035837517856),(225,1342097980676988938),(226,12618117938603604172855),(227,1342130966025822218),(228,1085493966248714286),(229,71032730596361443035799634),(230,132506923581613),(231,128657021624367),(232,1058472370967797806),(233,1058470171138678830),(234,15771984011),(235,2072733),(236,819739803905843246),(237,1135043460572610649),(238,93468824289326),(239,9335106441476708581423),(240,9150621011631817146488),(243,129204562903086),(245,1085473624411078809),(246,3911173644627768205335),(247,9335119974817458446451),(249,1058466322848104463),(250,1085496717980836020),(251,16980377633),(253,136904230420513),(262,101716235460654),(263,97318255845422),(264,8670987648019867975726),(265,623996742093032377857737351310),(266,12953460782),(267,101716369686574),(268,986385086827159598),(269,932338592696590382),(272,1121502421430042670),(274,1581213),(277,11806425149669825126432),(278,8892389112596476051489),(279,9596829718),(280,1085468126920122414),(281,569518311243576736612646240288),(282,1581237),(283,343045836812815443501566690359688878538798),(284,1058470171943985198),(285,8670793958046955520046),(287,12952805409),(288,1053940179675463727),(289,9335169526510873321587),(290,8634112159971199967296),(293,2072757),(295,37783396267782815871025167),(296,55497419014481076609429379425966899214),(297,307043890308155370335036063782),(298,8597218666330316947502),(299,896344759919890009515996299306),(301,9335174030111171952847),(302,1378131176279400466),(303,579422134675060176569446064174),(304,100065759846432),(305,1482909),(306,15771983918),(307,12282388627),(308,100616723710066),(309,8892384608996848680993),(310,9335106444225487724591),(311,8043600134496430850074),(312,819754100241612915),(313,1466523),(317,869287647553724462),(318,1085496715765874734),(319,7600851285371643805742),(320,1085491219147391136),(321,129758144512046),(323,11946770586),(325,7342801794834034015669378200551466),(327,96723216136065095066640416),(328,1139543212648316974),(330,8892371099300566212654),(333,120406926246022),(334,8670987648019868114990),(341,130872344585080295169196057),(343,42041866001032965319858502171200741422),(344,1139543212648120366),(345,544998783743385679),(347,11611234350),(348,1288072927828508679),(349,7505115550092952816780514607906870),(350,36269877760486248263516184),(351,1053962723153567791),(352,1581229),(353,132506185113633),(354,1466539),(355,1085494515199189038),(356,916146359718113023418067058738),(357,1040445324785672238),(358,8670897556232621416494),(359,129204428587054),(360,9187577554574280925337),(361,21925134060248772229186038685040355163422046027803),(363,623994323392716794022311936032),(365,1116998273120780456),(366,2072749),(367,1417373),(368,8670987648019868229678),(369,1400987),(370,8892371099300633321518),(371,1085496718316118062),(372,5030607102133806601611902011580442),(373,1581084),(374,120960977617043),(376,1581224),(377,1697298636805591089158),(378,168229104672791),(379,129203757498414),(380,5111781311226121239392989847289902),(381,100617327837352),(382,129207314825355),(383,61057469068393686743040046),(384,1918668573440794230794),(386,14698111110),(388,8670663344861400154158),(389,1035941725963640878),(390,1135039063265132590),(391,129205569437742),(392,981851246938611791),(393,986354845357441046),(394,579422739617679909790434885779),(395,43433863675930),(398,76170997470221978421116974),(399,2072744),(400,175926222979104),(401,117279825469335655615569952),(402,7637388944061812178966),(403,139104932995265),(406,1139534415481421978),(409,72846525437937515333238830),(410,1135030264285593633),(416,130872344585080844925009942),(417,10537361542),(419,41875428508211318492215479920038330423),(423,1376413),(424,1040437628204556334),(425,9298023803246062305434),(426,1121528812326428718),(428,1085473624478236718),(429,120960977551517),(430,614091105900306089425457766568),(431,129207784521867),(432,91268994965550),(433,1139534415279947809),(436,1053962723153600659),(437,41875712459458703910683880769037008922),(438,1499250),(439,132506251927705),(440,4612194984015260409898),(441,5111781311226158132898731801182364),(442,986388935117963421),(443,517972787999858726),(446,129203958825006),(447,56630151036942),(449,1441214007528063023),(451,819748601005752435),(455,123709756276893),(457,106114684551321),(458,58830448975883),(459,1139547610023460897),(460,129202750808110),(462,131954280620064),(465,12148097178),(467,94018043166766),(468,1342132619454013450),(470,123709756686493),(472,100617327558790),(473,9150639029324633497699),(475,130870426078651286313680902),(476,1630361895557537869),(477,1288158689735589920),(480,69520835506151446360932398),(482,16979951784),(483,626468390340871112955428175987),(484,1085491219147604110),(485,563016481593114715),(486,1085491218207809689),(489,132503029792800),(491,5030619481231008661719571589611552),(492,614089292142457112026314817568),(496,8892393620597305336007),(515,767597786022758013658624090162),(524,3357685767769604374542),(527,111225787635561995961163824),(529,1013416031379914909),(535,120410819158130),(537,563013732679770189),(539,13872514559911175585817),(540,9335065931621728469106),(542,119860928594035),(543,1558295504352829451),(556,9335106467319594090611),(563,856725237611053849034976133146),(578,626472622171607635956560248947),(580,12766687287315840753683),(582,1121525514932789455),(588,93469629595694),(607,1008926173768138785),(611,284755528844435374403641147418),(629,1288079526508888075),(630,436892599731879950),(636,579423948543513042915743916065),(643,96723216082077982483136544),(645,1035941176878358592),(647,1504258905692782599),(648,12987070831176561827872),(653,1139543211977146528),(665,15436898419),(666,15705333875),(668,9335174032310597853400),(672,124808731189362),(677,15235440754),(679,369333656042602522),(685,113652235457531251960594505),(686,13208413748962376736809),(688,11806479223652350337056),(690,297139463225581012236298698758),(693,15235178610),(697,4362534960),(700,9187577554574281023641),(720,1693419988130267224),(727,292764764252356630),(728,104581381537576552160452686),(729,4243161005204909064221),(731,8892344070006086434985),(733,14161436786),(743,1657386792527921200),(744,37783211994024354503131168),(745,208915598770268),(747,8634112174264918368306),(757,62871780058454819286024214),(765,208915598835820),(766,16443400306),(768,136354878374003),(769,29319845686869884164816910),(770,2147663886),(776,20771520163811004558456401839370944518),(778,50029926727699),(783,9187577559522083152025),(784,1441218405574565920),(786,1049465718582886446),(787,1139547611097399374),(790,16443482227),(792,30790016974870),(796,12282200097),(798,5503500310),(803,96767157788718),(805,1116978477548658715),(806,9335169523761758765171),(809,413),(811,432),(816,420),(817,76170370280914673854210112),(821,416),(822,428),(823,424),(824,481935743771099215),(825,2147696662),(826,70730278001253119375802483),(827,1135039063265132714),(833,563003285842821152),(836,1058469622188712051),(839,9150666024530427109408),(841,213856219643910),(842,1035941727305842822),(846,222652312666118),(847,224851335921670),(849,3449143),(853,9335169523761758806131),(858,157788308078684),(861,2398292928205697581070),(862,3514655),(863,3547423),(865,4612203994514123972650),(866,12765709912188456771610),(870,3186983),(873,3186987),(877,517972787932479526),(878,63779392733266),(879,463901001343385614),(880,138546586230899),(881,3547439),(883,76171477306278366437310632),(884,3186995),(889,132503232192558),(890,75264192573692291899990131),(892,1035951072483262497),(893,3547447),(895,8634112177563386011744),(899,76473708689116178658041971),(901,1013430326574817395),(907,68727060914268),(908,3547457),(910,123708951232545),(914,224306009833544),(916,36574249253896678656917526),(922,12618090917005437296662),(923,13651725658005238079538),(925,3514703),(929,26391433527334),(931,623976790389254157303955333152),(933,15033663521),(934,9150512907648506642489),(935,3449175),(937,3514711),(939,9298023790046486437952),(943,3514715),(950,4612231013362437947424),(953,463901001410535438),(955,563003285842886688),(960,3449191),(961,3481959),(965,981884784526180375),(968,1711436585998639212),(969,43433863675926),(972,188024609194009),(974,517972787932028935),(977,563016481593237611),(980,1135030266030686301),(981,436892599463444502),(984,9187577554574280851624),(989,123158188490785),(993,114855996346436178429239404),(994,1360118426701742121),(995,63779392602162),(998,623996742093032377856596476104),(1004,12415672352),(1005,9298244509318241452204),(1008,69521277921717155755458582),(1023,136352328237113),(1037,517973337956999210),(1052,1116992773347287094),(1053,563013182521303119),(1054,7505115550093174195750185911320626),(1058,70730203930502213552463978),(1077,579425459663894030720105799722),(1086,1042420474522751468967538647062),(1094,916146359718113031114648567858),(1101,9298212975317508284491),(1107,1117015865776078881),(1112,6752310066280643477654),(1116,1288072927291588630),(1122,1585333595798208544),(1127,12886147105),(1129,3383583),(1131,37783396492990289057349664),(1147,9298276019114752237646),(1148,12986944727088460570656),(1151,9150666052578712027296),(1152,238048629882912),(1153,486447589735653418),(1157,128650578813027),(1158,63228093358106),(1160,19646963250823611354791942),(1161,436899197539844125),(1165,1013430876330262681),(1166,70730241049186286936604787),(1167,76170591596771825752129568),(1168,9150449851754151673880),(1169,35737886392352),(1171,10470228001),(1172,8154325639884241059904),(1173,1139543212648169641),(1174,1013430877135569050),(1176,1139543212648317130),(1177,12987070831177367224352),(1181,792726452680319022),(1182,3514721),(1184,14943150779229098213398),(1188,3383643),(1196,950359589014364275),(1197,4868347825001918953369756634906656),(1201,1013431426891784399),(1202,76171477274744371341623411),(1203,139103322218696),(1206,3481903),(1208,9150666030035837517881),(1210,9335137998015014060238),(1211,50029926785038),(1214,1117015865104736310),(1216,3416445),(1217,9150593972441799458873),(1218,626472621396740794924316057715),(1219,70730646877534465519370282),(1220,213310893555784),(1221,58830449360938),(1223,9187577545776040059014),(1228,3416411),(1232,1745010702),(1233,5906153494),(1235,1013423729370464327),(1240,70730204155719028157448218),(1243,1008926173768187931),(1252,284742833684348255816680292358),(1254,3449203),(1255,986399379404505203),(1256,8634058125027579117706),(1257,8634112174262502154254),(1258,4612194984015663063088),(1259,623996742093032377854448730280),(1261,8634062630277010899082),(1266,12214075418),(1268,940910600448647946072283291755),(1272,287),(1275,1918659564040838266886),(1276,32340684347767820887670790),(1277,3416435),(1279,4543735175809846271917118574461062),(1280,9150639008432972570679),(1281,74961887327300487964000278),(1282,12987070844371908952093),(1283,13651153631026661179442),(1286,114859759342597481028821024),(1288,12886179873),(1292,13208332681418425950255),(1295,1058466322848465038),(1297,129207784038539),(1298,792356587177400500631468638240),(1299,1139543212648317098),(1301,1504313881341321230),(1305,2040035),(1306,3925396716716939097658544245706516263925776416),(1312,3481963),(1313,7018421895296153359916521843064858),(1317,5503500343),(1319,4464630033127280484384),(1321,3416427),(1323,50032745381907),(1329,1013430327178813600),(1330,1085491220020134095),(1332,1121520015226773657),(1334,1121528813467689120),(1335,157239759601690),(1336,70730646945145091490701512),(1337,62126769430560),(1338,563016480385097760),(1343,136904298930380),(1346,123709890977992),(1350,131957302051020),(1352,123709286916303),(1353,7342801794834034060705374474338346),(1355,132506252378321),(1359,38883610500587131393532508961075625990),(1360,224306882355276),(1361,35737819152409),(1362,1053969871657287846),(1364,120410617782426),(1366,123709622419609),(1369,1117015867520663641),(1370,14020088509201847705651),(1372,864735114222420015),(1373,9298276025712023183453),(1376,70729761325728686972256298),(1379,1135037413930541228),(1381,1085497268139204777),(1382,13356005721448725102666),(1386,9298244509318241820880),(1387,12765709902292852490266),(1392,1013416029835419671),(1397,396355253806825498),(1398,12987052816778052313120),(1407,9298240006267967471818),(1411,132506252214305),(1412,343),(1414,63228026224662),(1416,157233854021658),(1427,70730204047595803461148726),(1429,170428060852274),(1439,1751956884660830218),(1440,68723839205408),(1441,1288079524898275357),(1444,1013423728498024481),(1445,9298244509318241714380),(1448,1842129479904903178),(1449,1612345298024603689),(1450,3099408830539973672970),(1451,544971292730982414),(1455,12618090917005437296695),(1456,123708950945945),(1460,3408064),(1463,16174809121),(1465,9298212941231439978587),(1468,68727262158939),(1470,12618554831199376441414),(1477,136351656189984),(1479,1824001281002430474),(1480,15906717917),(1481,9150638971599937421404),(1485,534850550051423518200377278598),(1487,32947139645564275264667654),(1489,563012083009781840),(1491,66524816007200),(1492,76473745650166570851860680),(1493,120960977616923),(1494,11878801440),(1495,9335174027361318961352),(1502,114852565094406983399596124),(1504,132506990485703),(1506,12619077197076688879623),(1508,8634058125027579355278),(1510,130305953980587),(1512,222108463186019),(1513,8634112154473641828406),(1514,1085473625417875616),(1517,8486322025807008301102),(1520,792358098593123117675305246752),(1521,74961887183172657987985472),(1523,1013423728498237473),(1527,175926222913568),(1528,136354274476065),(1531,9298244509318174744777),(1534,11142342363015744405542),(1536,75263786704774878870053000),(1542,136903761952921),(1544,50184320121860138040179832348880232454),(1547,1040445326731919498),(1553,6789226075724600008847),(1579,157233854021646),(1582,11806997176645314805792),(1583,10201079865),(1589,9298244509318241714379),(1595,2877899253727140896778),(1601,936862535436583047),(1602,1540294300586934294),(1607,106114751733806),(1608,168780672630856),(1614,12618608887593540714578),(1617,103375628089504462335557650),(1618,69520835551190734189486122),(1626,1747432393037717551),(1627,1008919579114192929),(1628,4362534944),(1629,1819489987075645487),(1632,1053957225595887754),(1646,1049453076279804103),(1647,1049465169229701254),(1648,2878011856362208878602),(1655,4362469408),(1658,1135012671227568284),(1663,986402131404865678),(1665,164380478373928),(1669,10469515297),(1676,9298244509316563935374),(1684,128108541304966),(1685,1035933474257379361),(1687,126458401448070),(1690,129207784546474),(1691,13824811023),(1694,76170370280882236046180384),(1695,188022394601527),(1699,138554371817676),(1701,15033958433),(1702,136905037275306),(1703,12322934001327489499150),(1704,8855365002462174257199),(1705,927847080649941007),(1716,1135026963334570077),(1722,1008926176184057889),(1736,1135028616763613340),(1745,12987016787981905813536),(1748,13577348635934797389872),(1751,981890280205058075),(1752,1085491220020134100),(1755,12765628834750780792858),(1761,132503030833198),(1764,136354475475033),(1765,13651108587333000847410),(1772,1121528811319795872),(1775,1085491219280551951),(1777,8634058125027780444298),(1778,9298280541963685331113),(1781,1013430323420307610),(1783,927841582420713487),(1784,12215058455),(1788,1711436585461702748),(1791,1080994218401956011),(1793,1135030261869674529),(1795,819740904289173527),(1798,1058466322848104590),(1800,1892466),(1805,614091105900292572028834799814),(1808,2454461274771610029127131088437254),(1815,96768432914478),(1816,1747449987975569480),(1817,9298276032309361516649),(1831,131954280636463),(1832,103371422700243763445039126),(1837,981870491076845706),(1845,9150404784419448447030),(1846,8486515703133456908449),(1849,224852074258438),(1852,28110587807869520008265734),(1858,68727597850716),(1866,1013416031379914905),(1867,1013416030842986649),(1876,126456051392551),(1882,8265123242997524987979),(1884,1139543212648112304),(1887,1504245711217672239),(1889,170428060852262),(1891,1013430876934242385),(1892,11807033205445018714167),(1895,1008919572671488015),(1897,1581110),(1899,1013430876397707463),(1903,544971292731113504),(1908,1837537373954220104),(1920,114362497228815),(1923,1085496716705767594),(1925,8043645190834743615543),(1927,1035951624051876045),(1936,9298244509318174343337),(1940,1013430876934668495),(1943,1121528813467697312),(1944,10200997911),(1947,891425031574052344718489354278),(1950,2029376059480614297610),(1959,128104447197230),(1961,222654258888719),(1964,1918673077040220094479),(1965,1085495068646301872),(1973,1117015860943790113),(1976,1010267275345448851108805279782),(1985,113809051148334),(1986,9150404801458388541468),(1991,96768164479022),(1996,96768433111086),(2004,10469728283),(2005,157239759790112),(2006,1288149350664822816),(2009,1499200),(2010,106114953125934),(2018,132504104607790),(2020,136351656190009),(2021,96766553079847),(2022,1080983767806246939),(2024,25390246441301327309316143),(2035,119858981978135),(2036,27506161791550352840015878),(2047,198465539989514),(2048,19647073944799953952104458),(2053,9298240005716868702286),(2059,2039922),(2060,1135039612953886896),(2065,108203104088588605979025455),(2066,31132939250394243316989962),(2073,1558308699096301594),(2074,132503030800430),(2079,307042983687456023622700843014),(2125,9298244509318174482601),(2126,14905478146905801613352)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573931 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x213c07281d71041 0xa16cc30b05a6 0x2f4c2128dcb01f2 0x3f9c05980b910aa) (w 0x4d45888137008e 0x195c35f82d904de 0xf3c1198661139a 0x2cc63b40038312)) (q (w 0x9bc09a8137008e 0x405a023c6570d7e 0x76410840038006 0x405c51980f9853a) (w 0x6260eb8826826b 0x220c44c8a351129 0x22bc5af885684df 0x9bc07281890182))) (q (q (w 0x256c521847908ea 0x1dac39d87530ebe 0x195c329866d0d7e 0xc480b8003026a) (w 0xe2c6484003801e 0x11e423a827904ba 0x247c6e58acd0be6 0x215c42a8bd310b6)) (q (w 0x8cc21282d301de 0xc2c1e787f5008e 0x19844e6866f1482 0xc0078533061a) (w 0x396c1cc8342808f 0xc402390168183 0x4d652b80c4808f 0x226c29480630572)))) (q (q (q (w 0x227c45a88bd1122 0x1afc299830d1186 0x2904336873b0cae 0x1b4c0e142338cde) (w 0x134c06381e31312 0x18c361859713aa 0x225444b85111b46 0x195c35f88831132)) (q (w 0x1cec32987a70ed6 0x402c4c340c78cda 0x11c41e88ce08387 0x315c07780f30952) (w 0x132452184250176 0x1d7c11980c70d06 0x19b416b86bf0ea6 0x405c299830d0cae))) (q (q (w 0xc40078003008e 0x11e3f088828007 0xe01881fb0005 0x2c44018c1d7136d) (w 0xc3fb40c790a2 0x6e4299830c8007 0x38449541fba02e 0xac4125816700ba)) (q (w 0x3842f3423384ca 0x27a070cfc5061e 0x227c439860b055a 0xab4004426f909e) (w 0x1742169c88104f3 0x216a16bc60b08f6 0x38413782d705a6 0x163c2c985950666))))) (q (q (q (q (w 0x20040e482330a66 0xfcc301426f84ca 0x179c02f8d691fce 0x3f141878255044a) (w 0x9e443942d784ca 0x724119884f05ae 0x99418581bd01ba 0xfcc05d860284f3)) (q (w 0x8942f3805f1ad2 0x9947e2830f04aa 0x24cc1b5888085af 0x11ec1dd88d30ed6) (w 0x3740e4823305ae 0x9bc13c830b037a 0x3c00182651002 0x2b5c02f819285af))) (q (q (w 0x1dac35f8949026e 0x216c26488c50eea 0x6f406e827905ae 0x724119830b04de) (w 0x994400800f0006 0x199430485fa8327 0x241518f0b181a 0x35342ca889f10e6)) (q (w 0xeec35b898104ca 0x38c459f88b48013 0x3bc07984790992 0x40cc64284710952) (w 0x26643a78009084a 0x2ec1dd86b70d72 0x9945198593070a 0x164c19980e10fda)))) (q (q (q (w 0x64c80b8a331a9a 0x72411982651e0e 0x21d2004c00f0006 0xccc0708983013e) (w 0x163c30585930b2a 0x72411988ab0a66 0x4da04fc2651002 0x17c3d485950d6a)) (q (w 0xc3c12a82250bc2 0x3741eb82651f8a 0x994185809f037a 0x72411988ab10a2) (w 0x13341b29024813f 0x11c407780f3099e 0x1d3c81984a91ca2 0x109435b86b91332))) (q (q (w 0x164c1c280bb0776 0x22ac04f90171466 0x2442888a11126 0xc0e4823304ca) (w 0x4f41164009801e 0x79a004c0030012 0x14cc2b580cd00ae 0x99451385ad0562)) (q (w 0x27e29980f880af 0x35a42ca876d1005 0x95411288010bc2 0x33602b82651f8a) (w 0x38642d82d31191 0xc8207cc9f10775 0x1ddc5bc87190c92 0x2164427884b0cae)))))) (q (q (q (q (q (w 0x15c06680e101f2 0x15ac13f81e680af 0xc3c5ed802505c2 0x27c1328fc506b2) (w 0xc0048056819b 0x405c06683d9001e 0xc0078009013e 0x3c00480cd1a96)) (q (w 0x2e9c43940098006 0x69c1e24057913a 0x2ec302805f015a 0x213c4be8912819b) (w 0x75c06680e19042 0x240e4830b001e 0x2ec0c640cd8006 0x189c80b84730fda))) (q (q (w 0x3343fb40f9879e 0x336001800f01f2 0x195c38c86210fe1 0x6362cf830081f3) (w 0x1f6a07cc0f91001 0x3f140ca81c904aa 0x1dac32b86bf0006 0x64e00480cd0ca6)) (q (w 0x1c64310847b1a79 0x3340c988010cae 0xbc20c9c7ed001e 0xfa20cacfc51bca) (w 0x17942de83c319ba 0xfcc5d681c90fb6 0x1fc43fa88030d06 0x3340c98195001e)))) (q (q (q (w 0x3363fb80030012 0x3340c9c13d04d5 0x213a066c0090006 0x71443b405780ae) (w 0x69e43f884b10e2 0xe3447c8bc5153d 0x2164426897d15da 0x1cec329876b10aa)) (q (w 0x280a0e2c66d0ea6 0x15c20e81c50176 0x6e43368753036a 0x15e00480cd001e) (w 0x3820dac42b0189 0x5443ed8f4f1f56 0x7247e2813105f2 0x194c3b586570d7e))) (q (q (w 0x19b43a981a681c3 0x195c38c828e82a3 0x11041fc8fe8834f 0x13ac47c8db70ce2) (w 0x22ec3bb86830572 0x2e9c4648abb111e 0x1dac32b86bf034e 0x69e336875f0ca6)) (q (w 0x21644278a7510b5 0x15c0708151034e 0x240668003001e 0x39cc3c740578fee) (w 0x14a43d5819f032e 0x3f9c62b82b90692 0x213c4418895112e 0x290c33787830ea6))))) (q (q (q (q (w 0x19b43af86570d7e 0x1a7c0348b5081c3 0x62447c8c9d1542 0x109407780f301ca) (w 0x1d4c329876b01c2 0x1d7c32b86bf1486 0x18fc2e080c70cda 0x1a680b86570d7e)) (q (w 0x405c31f85c101c1 0xae40da8038818f 0x21c4122887909d6 0x290432b86bf1102) (w 0x1e7434f40398cde 0x315c550839501de 0x1ddc34183b91486 0x221c44888890a52))) (q (q (w 0x19b43af86570d7e 0x405c063866f1482 0x226c294813481c3 0x19bc52088b5117a) (w 0x54632b86bf09d6 0x131c07786930645 0xae40a884c90d06 0x1c6401c80e109d6)) (q (w 0x194c3e786570d7e 0xe60638195202e 0x2d4c2c18a0d0319 0x32e41c684eb0992) (w 0x213442d884b0516 0xe4429885517a6 0x195c35f8719018e 0x29043c186530f9e)))) (q (q (q (w 0x1a40ca90170cde 0xae475a81348073 0x221445186ff09d6 0x290401c88511126) (w 0x405c32b866f0d7e 0x334001800f00ae 0xc00481930012 0x26016814e8007)) (q (w 0x241088005029d 0x25dc02f837c8013 0xe6299830d063e 0x22ac3d484250395) (w 0x1eec41580390522 0xb40e9823b0686 0x14cc13280030076 0xf201cc00f1126))) (q (q (w 0xe4108829d1446 0xc00785330012 0xa004c00306da 0x293c4384039823a) (w 0x38c4210867080af 0x295c34f86930e4a 0xe3447c84eb15da 0x1afc3fd87f500ae)) (q (w 0x34329876b0cae 0x2a02bc03b011e 0x352c02b406981fa 0xc01d800f1002) (w 0x2212004c0390012 0x228444988a90566 0xdb400780390012 0xb740b340098006))))))) (q (q (q (q (q (q (w 0x14a428780c4801f 0x18d40044039871a 0x263c06b40038006 0x15e11081668013) (w 0x31627389850979 0x31e0b38fb51275 0x3365488c830679 0x35e271842f0975)) (q (w 0x1bc7878f830199 0x1340e881bd0a62 0x8e2066c00301ae 0xeb2070c2fd0a96) (w 0x1bcc18e830d0a82 0x947cc8fb503e2 0xe8c21c80e10612 0xc132803d03ce))) (q (q (w 0x1be0bc806e804b 0x1d4c09188391939 0x59c74b866d0cae 0x16ec14340e19f6a) (w 0x1804012853100de 0x14e02981dc81df 0x29400580ef0982 0x1804012853100de)) (q (w 0x11cc3a98c9c814b 0xeac1df851d0cda 0x276c20d84e7097a 0x47611a80c681df) (w 0x4d625e8cc10a39 0x20e449087991d91 0x194c3888647006a 0x19b43a98c9d08e6)))) (q (q (q (w 0x317438b8928806b 0xd410e8a2519de 0xd626186530e22 0x33bc053850b08e1) (w 0x8740c58381005e 0x275c54b8b4b1782 0x58c14280351722 0x1394542812506a6)) (q (w 0x3274239813509d2 0x127c282866d0ea6 0x276c20d800701ae 0x334012800501de) (w 0x29415b811d0006 0x144ed85bb0c02 0x18040668025014a 0xd60ab8392805f))) (q (q (w 0x142a017c0c9005d 0x4bc595863d055a 0x195c37d80550fda 0x38206bc80113ca) (w 0xa1c12483a30582 0xbc143824901ae 0x29400289db0836 0xc30080cd004a)) (q (w 0xbe12a8f5a804b 0x1e2a052ca9310f1 0x19b435e813912ee 0x227c3618896819b) (w 0x17c4bb40d7912a 0x275c0d28f8e81c3 0x35c44c40ef8fb6 0x4e40668e0681af))))) (q (q (q (q (w 0x59a066c66d0d7a 0x63c24c411d8746 0x332092ce2f191e 0x2f6c01a820d0846) (w 0x336092805f042a 0x3360668007070d 0x2b2092cedf1101 0x5e4132802904c2)) (q (w 0x11c7d48672829f 0x3a5c0a782251be2 0xadc11a8167191e 0x11e00180250c02) (w 0x2b20a7c2ff1581 0x2d0c41241518192 0x75c5c588731096 0x11c0c4c66d0d7a))) (q (q (w 0x5e40a8418d804a 0x4920a8c02504ca 0x129c2c382570b2e 0x20c34f87491946) (w 0x2c4462b863d0086 0x19b43a986bd0176 0x28940e0866f1482 0xcfc3f686530e22)) (q (w 0x3e0c0148bc9043a 0x6cc3008151001a 0x940c6804702f2 0xae43a6402984ca) (w 0x2ec37d8ec3076e 0x49402f8fca824b 0x53c42d412598ae 0x6cc3fe8125109e)))) (q (q (q (w 0xa40bc8265075e 0x63432b866d0d7a 0xa60128601008e 0x21fc43b841f1101) (w 0x194c3d387fd19de 0x1c44014821d144a 0x994023818d0ca6 0x1af409287ec8053)) (q (w 0x11e0dc866d0cae 0x6341e980c901dd 0xa613282b70052 0x15ac1708a230379) (w 0xa1c1d182dd02ce 0x15ac1864125807a 0xa41438025024a 0xc2c0de41258c02))) (q (q (w 0x6e45c587f0829f 0x295c0f182f282a3 0x165c1c689031b52 0x21e443884eb0026) (w 0x188443988771102 0x1af432987a70e22 0x48c32b40138cda 0x63614382490fda)) (q (w 0x6347da801310f5 0x53c1d187ed0c42 0x4940a886530e22 0x18040148801004a) (w 0xb8402390188027 0x1bcc5ed856b04aa 0xe8c143814f0026 0x4e01286010052)))))) (q (q (q (q (q (w 0x9642a813310ad 0x1ff43fd86c30ff1 0x27da023c8030053 0xa2c42a41258722) (w 0x53e11a81668267 0x215442d87a310ad 0x91c167418d90b2 0x68c7cc418f835a)) (q (w 0x8d408741938352 0x4e0938012821f 0x6e00d801f05ed 0x85c00fc0d1119d) (w 0x34609e812105be 0x65e238833f13a1 0x8940b3827b124d 0xadc09e819f846a))) (q (q (w 0x249a0d2c71d0347 0xb04112810f006a 0x4c001871d0006 0x43e09e84f8806b) (w 0x4ea0d3c83b1169 0x414508413b8a16 0x4f4160819e8353 0x1fe4076851e833f)) (q (w 0x4f405d87f317e2 0x4c001819f0fda 0xbc03b4013806a 0xc13281fb1f8a) (w 0x8d402b40358026 0x6540234057856e 0xd400981b30372 0x3e6466f86f480ef)))) (q (q (q (w 0x256419583290976 0xe8c14380e3000e 0xc03b825f070e 0x20ba03bc0350026) (w 0x39441b882d0d86 0x9457086731f9a 0x6e40aa819501ae 0x4c00181b300ae)) (q (w 0x3b6160816680af 0xd403b80570199 0xd600990170006 0x4c02bc22105e1) (w 0x55c6f8867280ef 0xd406e800300ee 0x1de1938194806b 0x79c14181ef0619))) (q (q (w 0x1942738f28819b 0x1ff401b87fa80cb 0x3c3c53f80650366 0x1ac0018533019a) (w 0xde009866d0d7a 0x11a032c4731939 0x4d412f81b309ce 0x1d4c4ed841b00ca)) (q (w 0x14cc06681d90cda 0x26201bc003006e 0x4c0e8810b0042 0x1ae16680218006) (w 0x36c437a856d1509 0x59c3a98065050a 0x40d4336841b0862 0x1ac02c89db123a))))) (q (q (q (q (w 0xdc0e48a6d0042 0x49c001801303b2 0xf8c33c851c8043 0xc3453f85b5031e) (w 0x164c69a8283013e 0x14cc001801304ca 0x11cc19d8f28806f 0xcfc4b38b7d1752)) (q (w 0x4c06489d11bc6 0xdc33687530006 0x1661858021006a 0x15405d805f032d) (w 0x1d4c06b8025084a 0x772012c30b0cda 0x940d980658192 0x8401a803700b2))) (q (q (w 0x4cc0eb8fac804b 0x1af45b48a530366 0x8401a80370cda 0x48c3f64059804a) (w 0x9241648cef043a 0x27ec32b8059050e 0x8401a803716d2 0x1cd40d388ac80b3)) (q (w 0x48a035c0d70386 0x195c1438249175a 0x1fb405d806b0366 0x294c078866d0ea6) (w 0xdc5b4802500b2 0x960938021006a 0x29fc32e865b0031 0x59c30f81588033)))) (q (q (q (w 0x146c29c824b03ae 0xd400180130032 0x1bca00cc0250392 0xbe132802f0746) (w 0xde538805b15a9 0x2994736865d18d5 0x8420780371e5e 0x9400180130032)) (q (w 0x299422e87b0806f 0x1234017811f0666 0xdc1328d350506 0xc009840f06aa) (w 0x940e480210a66 0xa24230402f8032 0x59c32c8007087a 0x72480c8de50782))) (q (q (w 0x64017809f152e 0xc0098021004a 0x18a4168814c806f 0x17740c581670556) (w 0xc8c0b74059a06a 0x9640b484c30d26 0x54c7c78037001a 0x29402c8de50782)) (q (w 0x4bc02f81dd0366 0x279402a87ed0086 0x1d4c4c08a530392 0x6432b87190cda) (w 0xbc04f8b690026 0x9454b8021006a 0x2d0440140378006 0x29456385e5043a)))))))) (q (q (q (q (q (q (q (w 0x77401b81b30a3a 0xd45b48a530392 0x4bc0b5847300be 0x6404f805513ca) (w 0xbc0018021004a 0x4c80b89e501ba 0x43c60089268033 0x21c542830d06f6)) (q (w 0x29b4291851f12c6 0x249a010c13d071e 0x4f41c78021092e 0x11742bb85788043) (w 0x2a442058221124e 0x148c38e81af081e 0x4c00c813d0a3e 0xe5c0bd40258006))) (q (q (w 0x4f428f84c300ae 0xbc03b8b06805f 0x14cc0108025013e 0x9600180130032) (w 0x37c40b589a71345 0x84239849714fe 0xc0098533004a 0x4c80b8019027a)) (q (w 0x40cc1c68b728027 0x8341504019921a 0x92c72d816702fe 0x2e6a010c26503ae) (w 0x147404482851b22 0x2ab472d810d02ce 0xdca012c40f16c2 0x8c4012834f02b2)))) (q (q (q (w 0x8ec0fc8021061a 0xa0c69a81d30762 0x7441b685330c6a 0x4c00180230076) (w 0x14cc511402184ca 0xf40f382690762 0x99400980030046 0xc0118304804b)) (q (w 0xdb2011c0250026 0x4c011829d0a66 0xa82010c0250042 0x18d400e81b10fb2) (w 0x75c1a783ad02fe 0x1341d8803b0006 0x76009836d005a 0x139c19684310c99))) (q (q (w 0xfbc18a8ed68047 0x604548833d19fe 0x3c3c04d82a10862 0x1341d88287074e) (w 0xb414482850006 0x17c7c740258026 0xa7c01ac139005f 0x8740098025014e)) (q (w 0x8c1a981b119de 0xc7878dff0076 0xa1c1d3866d0d7a 0xdb4016804d0762) (w 0x76010801d0026 0x7409e8deb0c71 0x7600980030c6a 0x5fc00580bf18bd))))) (q (q (q (q (w 0xa8c10e81670342 0xb7c0d88cb919de 0xdb4016803b04c6 0x96009802103ae) (w 0xa841518cb91b5d 0x17c09b8139014e 0xec0bc82c5015a 0xde33686bd005a)) (q (w 0xdc143821b0761 0xb74125816702fe 0xb400e80210cce 0x38405640378026) (w 0xec414381b301ae 0x6c4677821d0342 0xb401d80370fd2 0x4c1b6801d0042))) (q (q (w 0x2f9c0098635004a 0x76009803b0006 0x3c21890350b6d 0x1792007c32d0496) (w 0x3c1098d47041e 0xec41438f0f074e 0x103c009802d009a 0x83c2f3400f8006)) (q (w 0xb40bc80ad1a52 0xc2078e1b0026 0xde17d8286804b 0x8c41ae85e71b86) (w 0x103c009800f004a 0x18d4009400f8006 0x8400e800f004b 0x19ec35585fc801f)))) (q (q (q (w 0x139c25e8135179a 0x760bc89db0006 0x200c01ec7a30ff5 0x4d2021c0cb057a) (w 0x2e4a02bca85093a 0x19d4261816f1bf2 0x9d40218057066e 0xa840b4817f02ce)) (q (w 0x33bc15181990452 0x1ff414680031972 0xec415b86530f9e 0x276c1d3843106d2) (w 0x4c01d81b102f2 0x10e298806f003a 0x4f402bc38f1421 0x4c01d80030086))) (q (q (w 0xdb2021c021001e 0x5e40218007123a 0x10e010800f0026 0x99c4e780531239) (w 0x3c0218269050e 0xd2021c0130042 0xa8c10e82a1014e 0x19b435e8cb919de)) (q (w 0x29040528d0b006b 0x59c0bf836d0cde 0xec162824b03ae 0x10c010800f0026) (w 0x25da029c2b70366 0x9d43f4815f171e 0x6641148167069e 0xd465c8cef02fe)))))) (q (q (q (q (q (w 0x1af415b87fd09d6 0x290401d80a50cda 0x6cc06b81c30cde 0x226c159861080b3) (w 0x274c25782e907f6 0x109409681290172 0x19b43af875300d6 0x1ff402c80d70386)) (q (w 0xc244836d0366 0x1d4c35e81c301ae 0xdb40d9866d0ebe 0x3c02180530026) (w 0x92439b40598042 0x19844e6805900b7 0x10c009805306da 0x1660eb8d0a80a7))) (q (q (w 0x164677821d1f31 0x92417d817f0592 0x10c01d82dd050e 0x14c1348661139a) (w 0xa1a02cc0210026 0x19844e6805900b6 0x4c021805304d2 0xde16e80368087)) (q (w 0x10e00986350085 0x92c0b3817f0069 0x7405282c5056e 0x19bc520803b160e) (w 0x4c001804306da 0x760d98021001e 0x8dc0c590351161 0x276c48e809304ce)))) (q (q (q (w 0x5e415b801306da 0x5fc0c589d680a7 0xacc44b4059856e 0x17942ca886b115a) (w 0x200444689d307e6 0x27437980ef00be 0x29402c80350492 0x6cc15b801d00a6)) (q (w 0x19bc520803b160e 0x10c1b68661139a 0x8400780130006 0xa1c67a815c803b) (w 0xe201ac03b06ea 0x21cc1c684eb14ae 0x1af443b887910e2 0x19bc520866d0e76))) (q (q (w 0x33bc10e86e68073 0xdc01a803900a7 0x84007801d0462 0x10c1b6803b160e) (w 0x4c31a80130006 0x21fa00ec2e3001f 0x87410c40358276 0x7401d803519de)) (q (w 0x84009866f0f06 0x8346114035801e 0x92c0b3817f00ba 0xb7400e800f04e6) (w 0x6a401a40378026 0xec0838109012e 0x38ba01ac013001e 0x6c4677821d14de))))) (q (q (q (q (w 0x37401d866d0d7a 0x4c0108037001e 0x1a431c4039803a 0x3c0168039009e) (w 0xcc46740438026 0x98c16f81670016 0x4f4009803b0242 0x1fa4007810101fa)) (q (w 0x10c07880390282 0x290401b803b006a 0xdb401080130cde 0x14c3f8400f8026) (w 0x8c418f82310076 0x7401d800f160e 0x9400180130042 0x60c647802e8007))) (q (q (w 0x8d40c6816718ae 0x1fc2007c2b70372 0x60c7c7821d17de 0x6c431082568027) (w 0x4c0b3824b031a 0x3c0648cff070a 0x19bc35e87191482 0xadc0d9866d0cae)) (q (w 0x1fda00ec1e70006 0x1e8c19a4021847e 0x843dd88a703ae 0x79c3fe801d0ff6) (w 0x79c35e800e803b 0x2d0c4be400f8cda 0xd3c5be8f851566 0x32e45e4833f0026)))) (q (q (q (w 0x19b43a986bd0192 0xf3c07a86570e32 0x109452540138a6e 0x1d4c5be8ab312fa) (w 0x3c00940258cda 0x846a5400f83ce 0x3e001801d001e 0x60c64780c91f1d)) (q (w 0xc15b823502ce 0xab41c282568027 0x32465c8a4119fe 0x79c0d8818d0cde) (w 0x79c3858a8d0046 0x2e2c0d8401d8ffa 0x2d0c43940238312 0x79c011402f9096))) (q (q (w 0x6cc0078013003a 0x15ea007c00f034a 0xfbc2a883791e9e 0xe9c09583571f06) (w 0x79c0018535001e 0xd82007c0031c22 0x40c62b8cef00be 0x8ba00ec66d0d7a)) (q (w 0x63406380bb0346 0xe9c15b81b9046a 0x2474011403383ce 0xcc0f38179001e) (w 0x200c41d87fa8047 0x8c00887f30fea 0x3c0bc891d0066 0x68c009402383ce))))))) (q (q (q (q (q (q (w 0x60c00e87ec8027 0xadc001824b02ce 0x27da00ec00f0026 0xa9411480630572) (w 0x260c3a689710332 0x6c40c68cb919de 0x19b439d86bd003a 0x8c03c81e7001e)) (q (w 0x10c4062401d8026 0x2e2c412802f13b6 0x19b435e817903ae 0xae4092402f83ce) (w 0x2804152822904ae 0x32e467786210e9a 0xbc0d8818d0456 0x1c6433686bd0366))) (q (q (w 0x3c3378a410cae 0x1ff4009807903ce 0x1fd200ec023003a 0x200c3fd87f306e2) (w 0xcd43d187fc8047 0x1fec3dd88a703ae 0x37ac508402f83ce 0x79c0d98023027a)) (q (w 0x7401787fd0022 0xc708800f0026 0x46162800f850e 0x3b2009c40710a1) (w 0x4400183510746 0x8e0088064803b 0x2842017c2dd0239 0x741d1816705be)))) (q (q (q (w 0x7a019c0110046 0x64c138808b0122 0x4f40198163041a 0x44007801d0046) (w 0x461a882f0801f 0x3e001800f1c21 0xc0dc909b05e1 0x281200ec265001e)) (q (w 0x220441288750ed6 0x200462b8b5711a6 0x40642a48f8f00be 0x1d5c23d88d6803f) (w 0x7a011c88110ea 0x14d4172816704c6 0x235a019c2b704ca 0x20844be885109b6))) (q (q (w 0x154201ac85910b6 0x151c1f7403787c2 0xe6c6a380370bba 0xc107818b19fe) (w 0xcc01a403784ca 0x14d4172816704c6 0x1792019c2b704ca 0xcc207870b1a8e)) (q (w 0x99429a801d006e 0x16ba01bc003001e 0x8c3a382ad136e 0x153a01cc0bb0f52) (w 0x227441a842501ca 0x83c5e4833f0072 0x59c13180350066 0x99429a82b705ca))))) (q (q (q (q (w 0x151c0ad8d468067 0xe62078f5b0bca 0x83c5e48547028d 0xdc019840f0072) (w 0xb940b3824b003a 0x3c13285350006 0x40d47904033856e 0x9940bc891c806f)) (q (w 0x1d541a080228073 0x46c6e48d3f1002 0x2ec00f818b13fe 0xa2413182db006a) (w 0xadc132803702ce 0x1fb45848d3e803f 0x2fdc5428db108e6 0x1c1b48431003e))) (q (q (w 0x276c157841b0072 0x5e415b800f0006 0x7e132801d0066 0xadc125829502cd) (w 0xd65d386628047 0xe642d8b271099 0x98c01c803512c9 0xdc0b3801d003e)) (q (w 0x99429a80330046 0x7615b8003001e 0x7e44f8a4f1155 0x7409e813116dd) (w 0x59a00ec00f04ca 0x3c16383a305ce 0x4062011c01d0006 0xbc1d186f30c4a)))) (q (q (q (w 0x74001800f058e 0x3e0018e110046 0x11643dd401d824e 0x119a011c13d020a) (w 0x5240c2847306c6 0x6e401189b10176 0xb8c007402381ba 0xd0c0088a10805f)) (q (w 0x7401780030596 0xd0c5084033801e 0x460088002806b 0xd0c060801b01a1) (w 0x284400881050202 0x74017800f0022 0x2841838fb48023 0x643fa401b81fa))) (q (q (w 0x19b43af80dd0b62 0x6410a82188033 0x1d7c011802f0036 0x1fb401986610cda) (w 0x660078011003a 0x2a946a581ab11fd 0x4ac0508499004e 0x4400c8035000e)) (q (w 0x4f4017800f0006 0x9f4098400f803a 0x7409e800f16de 0xc31d80031c22) (w 0x82a001c0030c66 0x19bc4b68d371d52 0x3a40738b9e801f 0x134436284a90ba6)))))) (q (q (q (q (q (w 0x200c3f487f5084a 0x15f40058225001a 0x19b43af83cf03aa 0x6e405186530f9e) (w 0x1344254400b8a66 0x200c3f487f5084a 0x58434a8385044a 0x19b43af800b000e)) (q (w 0x6e400185330146 0x2e0d98003001e 0x2c0dc81b3008d 0x6e429986768017) (w 0x1fea007c00b001b 0x1e8c422401193d2 0x22f471990228033 0x130c176401b916a))) (q (q (w 0x200400d80191d0a 0x73c124818d107a 0x6e41128387050e 0x273433787830016) (w 0x3e001800f0cc2 0x216c45a8df101a5 0x2200cc7fd1bf2 0x643fd4009981a)) (q (w 0x2aa4261862d0012 0x1a8c32987cf05da 0x1e00380030cc2 0x15414c82030051) (w 0x29a44938df10fda 0x1ff2004c6610d46 0x1c40180090022 0x924045809105aa)))) (q (q (q (w 0xe1c1438167039e 0x1f3c0dc82250582 0x2c007800d0ca6 0x80c14c40078006) (w 0x32940f986de8013 0x2e00188771096 0x3630281ed026d 0x3e0f28d030751)) (q (w 0x4612682a50525 0x427200cc3971a95 0x1b7c3a187c51ea6 0x6e0b9866f12da) (w 0x6c00ec1b3050d 0xa641248259049a 0x1a8c43b81731d86 0xa00dc0bb0cc2))) (q (q (w 0x92400e40239d52 0x6c011829917fa 0x19bc4b687ed0176 0x1ff400186610d46) (w 0x1eea003c0070037 0x94c36d401d83ae 0x2dc11189f88047 0x18143b9800d011a)) (q (w 0x444e6866d0d7a 0x3ae2013c6610d46 0x2ebc0058cef043a 0x7d42d689750366) (w 0x3cda005c25b144e 0x6440b881bf1ffe 0x3ac50c816704a6 0x212c43c824502e6))))) (q (q (q (q (w 0x1e0c33385c110ee 0x8c3fd40298cde 0x14a405a402f82e6 0x9c0ff87fb1246) (w 0x18fc2e08173005e 0x2734337878312da 0x9e33387f90cc2 0x262c0ba83b5207d)) (q (w 0x19bc4b6820b1036 0xa401387ec805f 0x6e40a8863f0016 0x2e00385330006) (w 0x2f41e68ae10151 0x59c3fa8b790fee 0x1b8433086a31c1a 0x17c4018d371002))) (q (q (w 0x9e00181730dbe 0x165440187c31001 0x163c1128d370742 0x9c0d9800d0b26) (w 0x1af40e6857d0006 0x1fe432987cf0cda 0x1c00587ed0a66 0xa5c0309000804f)) (q (w 0xab476f800d0022 0x19b435e88c91102 0xa60b986610d46 0x3633686bd0019) (w 0xa5c058824f0fe1 0x5cc2be800d0ffe 0xa400186610d46 0xc2be800b004e)))) (q (q (q (w 0x188443b40339002 0x194c38880331166 0xa4a013c7ed004e 0x5c2019c24d054e) (w 0x94c0df81b71e7a 0x22f429486db0aba 0x5cc019866f0f06 0x57a01ac6610d46)) (q (w 0x6dc294869d0aba 0x3404680b7037e 0x19bc3c186050dbe 0x1a8c0b98033139a) (w 0x92412040378cc2 0x14a40b285f5009a 0xcec3e687fb07e6 0x24f40208d190426))) (q (q (w 0x273433787830cda 0x3d6201cc0030cc2 0x27e440d874303d2 0xfc29482590aba) (w 0x19c03680391112 0xd4305803700be 0x1a8c33787830066 0xc0b98661139a)) (q (w 0x6fc34f8f708067 0x1b7c04680b70336 0x19844e686050ee6 0x19bc3c181730a7e) (w 0x1fe40198800806b 0x17ec1de8e788067 0x5c36d40379d0a 0x4dc1ca803702ea))))))))) (q (q (q (q (q (q (q (w 0x1f3c33686bd0c0a 0x1f0433787830ab6 0x3ba474240378ca6 0x37bc109869f10a2) (w 0xdc02f806700c2 0x21542fa855b010a 0x216c5e988591cd6 0x273401988530576)) (q (w 0x19bc33087c10f06 0x1c00180270ca6 0x165455a40278016 0x1f142b78acb1e6e) (w 0xa1c3c681b302ce 0xa6404082491ea6 0x170405d8b111d86 0x19b435e81730c7e))) (q (q (w 0x1e0c4b686530f9e 0xe633086a30cde 0x1a8c0b980bb0531 0x3b0a01fc0030cc2) (w 0x5cc29f8f37033a 0xfcc6ef81648083 0xc706804387de 0x32d4677404780be)) (q (w 0x18f419f80471aa6 0x1a4c3c680410be2 0x18fc2e080391ea6 0x19b449e806100ce) (w 0x9642be800d1006 0x1e0c05d803f049a 0xc33086a30cde 0x9c0e6800b0ff2)))) (q (q (q (w 0xd2005c533000e 0x10201ac00d0a52 0x3d4c3c680399216 0x18fc2e0803f04b2) (w 0x1984351866f0f06 0x18fc2e080350006 0x9c00587f90006 0x66c2b2400b800e)) (q (w 0xddc104801706ce 0x2c3f640278db6 0x5040a280728017 0x2dba023c8771a56) (w 0x5cc14b82a317aa 0x1a8c3f680bb027a 0x10da027c0030cc2 0xcbc40a88b30546))) (q (q (w 0x59c11e81eb1bb2 0x11c0dc82c1116a 0x1c32987c1009e 0x8d4003c00b027a) (w 0x2c1ce80028017 0x13e0b98742808f 0x14e337896d040d 0x2fbc0208ab51101)) (q (w 0xfc12c869f0f1e 0x13c0d9858f0b2a 0x194c3e787110a66 0x1984351866f0f06) (w 0x15f4006806100ce 0xfa020c63f0006 0x19c00382751392 0x1fc410f822300c2))))) (q (q (q (q (w 0x1fe4020857d001a 0xc02385c10016 0x1f3c3c8887e807f 0xc2be80290ca6) (w 0x6cc2c7859519de 0x1fc2014c003009e 0x2c406d40418016 0x88c10f89f700ab)) (q (w 0x18401f80290082 0x9d4299800d00ce 0x5cc005857d000e 0xc3fc86610d46) (w 0x2e3f680070496 0x19c34f878f0071 0x18fc0b985c100aa 0x1e0c0278773008a))) (q (q (w 0x1fe433086a30cde 0x11c00580330006 0x18448887f0801b 0x9d402a803500ce) (w 0x5cc33086a30b82 0xcc31f800d046a 0x1fe40058047000e 0x1fb4003824b0006)) (q (w 0x2c11a8b6e8017 0x8d400d400b800e 0x30a003c00b000e 0x2e3f6800701ba) (w 0x289a006c24f1001 0x32ec102401b85c6 0xa5c00882a913f2 0x4410081108023)))) (q (q (q (w 0x1bec37180671ea6 0x4bc00186330cae 0x3f2431840118fe2 0x4bc3f880110102) (w 0xa5a008c0c30c66 0x4bc5128a010402 0x1bec31980c30022 0xc32986570e22)) (q (w 0x1fb406c81b90016 0x234c38885068023 0x6e405d81390f26 0x18cc0018d370006) (w 0x18cc00540298016 0xcc34780028067 0x2f8432540358376 0x19cc38c8621113a))) (q (q (w 0x6ec01a802b0cae 0x4401480330176 0x362008c7ed0016 0x82a014c0031a6e) (w 0x41c60b402b93f2 0x2f42019ce0d143e 0x20043fa83cb1282 0x1af406e812f1c1a)) (q (w 0x200c29b866d0186 0x4401480d900be 0x2c319857d0006 0xfcc0ff85ea806b) (w 0x1e9c2cb8ba30b9e 0x242c340398ca6 0x33fc12083850492 0x1bec02f8003009a)))))) (q (q (q (q (q (w 0x263358a530cae 0x10cc34984cd1311 0x1fd412c8bbd0abe 0x2439b88010dc2) (w 0x19c03080390b2e 0x19844e686530f9e 0x4bc3fd863301ba 0x200c06c80350186)) (q (w 0xc00580110052 0x13401940098ffa 0x76c19288aa8067 0x96412740398176) (w 0x200418988750026 0x2ec30286570df6 0x4e31980390006 0x11cc2278bab15d5))) (q (q (w 0x2a1419e833f14ca 0x103c5fb870b07de 0x2ec302805f0026 0x1fd430a800c8027) (w 0x181400988030fe2 0x2ec00880090c66 0xc0058029006a 0x200418987f6801b)) (q (w 0x151c78086048027 0x4c207870b1696 0xd405d80110c66 0x24001800b0052) (w 0x17c19f80428027 0x194c30280250ed6 0x1fd201cc0bb0c66 0xf243f483850b66)))) (q (q (q (w 0xe402880d900be 0x2401a800d0026 0x2c01480110006 0x2e1f98a2a8013) (w 0x3ecc004c0090fd9 0x1ff45398002801b 0xc82008c0091f66 0xdc36e4013856a)) (q (w 0xd631a80088053 0xe5401781fd004d 0x195c371807b0a52 0x1b340be802a806f) (w 0x3042015c223196a 0x32ec65a869d0d9a 0x16042fa40398446 0x5412e8ebf0416))) (q (q (w 0x32d401586e9002e 0xfe0e3820a8057 0xe43698001002a 0x610f807b196a) (w 0x2734336873b0055 0x1b432b86e30cc2 0xae31d8008802b 0x93c0418081140d)) (q (w 0x19844e686730c0a 0x1f403f87c68083 0x6cc10e86ba8087 0xc513801b090a) (w 0x18347e8404592ea 0x11440140478c1e 0x116001853300da 0x6cc10e8d370d75))))) (q (q (q (q (w 0x289c00d8975090a 0xd400880451122 0x34001802b0a66 0x240410f80368037) (w 0xc5c3c988bb1166 0x247201bc65700da 0x374136808f000a 0xd3436d4045862e)) (q (w 0x88c017816d13f2 0x24041ca8013043e 0x11445188a10dfe 0x1ec32b806d0e32) (w 0x4e01b8793062e 0x92448080470bad 0x13b4576800503be 0x1b4336893d011e))) (q (q (w 0xc418b80dd0cae 0x1601b83170026 0x273c227838501ed 0x90c19684e7078e) (w 0x4c18887f88027 0x19b439d826d000a 0xdc18b80dd00da 0x5ba002c0030b82)) (q (w 0x87c1ca802f03fa 0x22d445e89010a52 0x1e4c18b807b000a 0xc32b85c100da) (w 0x5c71085f4800b 0x7f414386db0492 0x87c111802f0366 0x240406e807b072a)))) (q (q (q (w 0x1af432b8605026e 0x14a433089cd0cda 0x7fc10080228027 0x223c444801319de) (w 0x2400d8005110e 0xac00180110b82 0x2002c00d006a 0x1c6445989010ac2)) (q (w 0xd2412840018dc6 0x1b4336873b00f6 0xfa009c793062e 0x87c65a816d0da6) (w 0x13ac00bc6e31202 0x440085610026 0x1b43c9831700f6 0x1c6433686bd051a))) (q (q (w 0x62be80030cae 0x17d4232853b0b41 0x1ba4105825d140e 0x240400b8cb50092) (w 0x1b8c33686bd026e 0x19844e686530f82 0x10c32b87190ac2 0x10c12780138082)) (q (w 0x221c44788f70082 0xc146857d0002 0xbd465c40018cce 0x1a7430986ed0bea) (w 0x87c013817502da 0x22cc1d98901072a 0x1b433089cd1176 0xc5c03d86570dc6))))))) (q (q (q (q (q (q (w 0x5448040178f26 0xc5c03d8657115a 0x14a401440158f26 0x54009c60b0026) (w 0x1b400b860b0ac2 0x93a00ac6570e32 0x23dc00980410086 0x400a8887111e)) (q (w 0xac00680050cce 0x241468003006a 0x902000c0110b82 0xa6c001804d0762) (w 0xe941af4005809a 0x5600f88c8801b 0x93c09b803919dd 0x1af402080b30172))) (q (q (w 0x1c642b086e30cda 0x1d434a40178cae 0x3401680030742 0x20d40729032801b) (w 0x26dc819401b913a 0x6c04781771126 0xc498838503ae 0x6e299802d0076)) (q (w 0x2002009c24f0025 0x4c00b401f806a 0x200c30580410086 0x347d9801b003e) (w 0x14cc008828d0006 0xd4015866d0ebe 0x21d2006c0090002 0x2272009c03b17c6)))) (q (q (q (w 0x4c06a88a90232 0xf2c4494017805a 0x540f0808f0dfe 0x4e0168013002e) (w 0x34bc2ef8b9114c9 0x4c2078e1b1a52 0xac006802d000a 0xd400080090022)) (q (w 0x273c03c80fa8003 0x2ae41c2804b0696 0x21d408a83fd1a9e 0x1606e849f0f76) (w 0x6e4383838f0295 0x22e2004c001027a 0x21c46a9887b000a 0x16336873b0d7a))) (q (q (w 0x22a444281171171 0x89470187e90286 0x1fb405d81f7000a 0x1f3c33686bd0c66) (w 0x1600180010ca6 0x13a4292800b06b5 0x45c4068825155a 0x21fc44088b9012a)) (q (w 0x4f400188711aa6 0x19b439d86bd0176 0x2400086530f9e 0x200408b80fe8017) (w 0x3611287e91006 0x1434480090016 0x1fb405d86530f9e 0x1631980030002))))) (q (q (q (q (w 0x2d52005c43316a9 0x3cc20c863d07ee 0x22e423b84250912 0x21fc43d887d10e6) (w 0x1af405d88711aa6 0x1984336875f0ea6 0x2d541fb84188023 0x1b431e843f08ee)) (q (w 0x22442128b0d0912 0x1af444f88c31192 0x4e336875f0ea6 0xbac07281171139) (w 0x220c394888e802b 0x6e400980151172 0x194c35e87cf0022 0x1fb405d80050cda))) (q (q (w 0x18cc00185370002 0x4004801c800b 0x260c11385728013 0x37ac0a4831b0ffa) (w 0xc09e87e9020a 0x400281410c66 0x260c1c188a48023 0x1c640a4831b06c6)) (q (w 0x3cc00540158cae 0x182c23b88b90912 0x9465b87fd1aea 0x1d4c35e831b1ed6) (w 0x54009866d0ebe 0x2ec330818508e6 0x130c763400b8fda 0xd2c30884a907b6)))) (q (q (q (w 0x1094244863d06ca 0x1af409e806d0fea 0x19b43af87530e76 0x19840c284730006) (w 0x35442b940178176 0x2c00b874d0037 0x61423980150026 0x1418d80110cc2)) (q (w 0x43f680bb0c66 0x32002c0030a6e 0x2ec31987f10372 0x432987cf0fda) (w 0x64004400d8006 0xafc1c340098002 0x3b3c08280530366 0x1ff411380570f76))) (q (q (w 0x340a4831b027a 0x460018001000a 0x4c15680170035 0x2c239836312ca) (w 0xc6c0088633030a 0xc0028661001a 0x14dc00087ed0176 0x2e0008b6f000b)) (q (w 0xb0449383cd029d 0x400582c3044a 0x2ec07f4005800a 0x1c06e80030fda) (w 0x2e31d8005800a 0x273c2788aff057d 0x1b41bf8385097a 0x1be43dd8cb7020a)))))) (q (q (q (q (q (w 0x12006c5330076 0x341c780010c72 0xec000813d0012 0x26001800b000a) (w 0x2002006ca110001 0x2431a87f90622 0x2dbc3f980050016 0x16002803b0002)) (q (w 0x32004cd4b0001 0x2e00280011692 0xcc01e400d8012 0x1f3c08b89a100be) (w 0x380c0a186531152 0x2ec0dc87fd0fd2 0x18cc000803b0fda 0x34112800d000a))) (q (q (w 0x89406789268023 0x1409e801114c6 0x408a008c001001a 0x4fc40a881d015e) (w 0x298c1a387e9019e 0x1bec3c0874b01c6 0x28c08286570cc2 0x1fb40088533000e)) (q (w 0xc006803b0372 0x1e0028001027a 0x12bc02f838507e1 0x46336875f1342) (w 0x1ea43f480e51219 0x1c0dc8225097e 0x2600580090002 0x39431e833f0021)))) (q (q (q (w 0x1fb405d87f5084a 0x1400382eb0076 0x8f40a740078012 0x3416082c30502) (w 0x409e8005000e 0xdb2002d0170003 0x470840078002 0x2e0c386568013)) (q (w 0x203442588770156 0x24000836d0006 0x2a8c0058814801b 0x2e79880010006) (w 0x400181870ff1 0x2c3f640118cae 0x24006800106da 0x3cc40084001919e))) (q (q (w 0x401d87ed0012 0x2c11289268017 0x2ec00840018002 0x1fb400280f88017) (w 0x466a58007001b 0x15ca005c00b0fd9 0x143f88e4f0ffe 0x440008a1106de)) (q (w 0x16003800d0006 0x24002803b0015 0x12003c0050042 0x1c4003400b9da6) (w 0x44a006c0050002 0x24b427282c1155a 0x2c05d89a101ba 0x55c001800d1a6e))))) (q (q (q (w 0x40028007046a 0x8d41e680ec8017 0x360008005000e 0x1fd44d080e505d5) (w 0x2ec001800b1a6e 0x2e002803b0fda 0x1ff40308597001d 0x644104804f0ba6)) (q (w 0x9dc74a80df043a 0x5cc76182990546 0x2c48d84c30ff2 0x1fb405d80091006) (w 0x19ac37186fb1302 0xc0dc800d0cae 0x400381570076 0xa))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  intro h8 h31 h43 h55 h59 h61 h72 h79 h94 h95 h123 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u107 := (R u43 Z2170 43)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3897 u8 8) u72 72) u79 79)
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u47 := (R u63 (R u43 (R u15 Z2401 15) 43) 63)
  have good : Claims4 f s2573931 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z3916 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1135,Z2028,(R u123 Z2953 123)⟩,⟨⟨(R u1 Z423 1),Z4078,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u94 (R u82 Z1319 82) 94),(R u43 Z2233 43),(R u63 Z3266 63)⟩,⟨Z652,(R u94 Z1534 94),Z2375,Z3586⟩,⟨Z949,(R u98 Z1841 98),Z2719,Z3787⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3944,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1186,Z2070,Z2992⟩,⟨⟨(R Z506 u66 66),Z4135,(R Z506 u66 66),(R Z506 u66 66)⟩,(R Z1388 u95 95),Z2281,Z3328⟩,⟨(R u94 Z703 94),(R (R Z1629 u30 30) u31 31),(R (R Z2485 u111 111) u128 128),Z3635⟩,⟨(R u82 Z998 82),Z1892,Z2767,Z3816⟩⟩,⟨⟨⟨Z194,Z4030,Z194,Z194⟩,(R Z1231 u72 72),(R u34 Z2119 34),Z3082⟩,⟨⟨Z546,Z4163,Z546,Z546⟩,Z1421,(R (R Z2328 u111 111) u125 125),Z3488⟩,⟨(R u15 Z780 15),(R u43 Z1751 43),(R (R Z2619 u55 55) u59 59),Z3691⟩,⟨Z1043,(R u98 Z1936 98),Z2859,Z3858⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4055,(R u15 Z314 15),(R u15 Z314 15)⟩,(R Z1260 u17 17),Z2166,(R u123 Z3107 123)⟩,⟨(R u15 Z620 15),Z1464,Z2354,Z3542⟩,⟨(R u82 Z906 82),Z1799,Z2665,Z3741⟩,⟨Z1076,Z1985,(R (R Z2907 u119 119) u128 128),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3923,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1154 u31 31) u55 55),Z2040,Z2965⟩,⟨⟨(R u65 Z437 65),Z4109,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u94 (R u82 Z1331 82) 94),Z2241,(R u63 Z3270 63)⟩,⟨Z664,(R u94 Z1539 94),Z2450,Z3594⟩,⟨Z961,Z1855,(R (R Z2726 u55 55) u61 61),Z3793⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3951,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1197,(R u43 Z2080 43),Z3007⟩,⟨⟨(R u43 Z516 43),Z4139,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1399,(R (R Z2297 u47 47) u61 61),Z3339⟩,⟨(R u15 Z725 15),(R u94 Z1644 94),Z2499,Z3644⟩,⟨(R u82 Z1008 82),(R Z1900 u97 97),(R Z2778 u50 50),Z3829⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4034,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1235,(R u34 Z2131 34),Z3087⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z4167,(R (R Z564 u79 79) u107 107),(R (R Z564 u79 79) u107 107)⟩,Z1427,Z2332,Z3495⟩,⟨(R u15 Z787 15),(R u43 Z1763 43),(R u123 Z2629 123),Z3706⟩,⟨Z1051,(R u98 Z1944 98),Z2877,Z3864⟩⟩,⟨⟨⟨(R u15 Z318 15),Z4061,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1274,(R u43 Z2185 43),Z3194⟩,⟨Z627,(R (R Z1473 u31 31) u61 61),Z2359,Z3553⟩,⟨Z917,(R u34 Z1810 34),Z2679,Z3756⟩,⟨(R u18 Z1089 18),(R (R Z2005 u111 111) u119 119),(R Z2911 u128 128),(R (R Z3896 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3930,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1167,Z2051,Z2971⟩,⟨⟨(R u65 Z446 65),Z4113,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1344,Z2265,(R u63 Z3274 63)⟩,⟨(R Z668 u79 79),(R u94 Z1545 94),(R Z2459 u47 47),Z3614⟩,⟨Z970,Z1868,(R (R Z2750 u119 119) u125 125),Z3801⟩⟩,⟨⟨⟨Z141,Z3957,Z141,Z141⟩,Z1210,Z2097,(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨(R u15 Z524 15),Z4155,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1404,Z2307,Z3445⟩,⟨(R (R u15 Z745 15) u31 31),(R u34 Z1719 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3670⟩,⟨Z1021,(R u34 Z1906 34),Z2783,Z3837⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4041,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1242,(R u98 Z2148 98),(R Z3092 u59 59)⟩,⟨Z612,Z1436,Z2339,Z3505⟩,⟨Z815,(R Z1769 u33 33),(R Z2643 u119 119),Z3721⟩,⟨Z1064,Z1962,(R Z2882 u55 55),Z3874⟩⟩,⟨⟨⟨Z342,Z4067,Z342,Z342⟩,(R Z1285 u81 81),(R (R (R u43 Z2196 43) u47 47) u59 59),(R (R Z3201 u30 30) u61 61)⟩,⟨(R u15 Z632 15),Z1490,Z2364,Z3564⟩,⟨Z934,(R u98 Z1827 98),Z2692,Z3762⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R Z2010 u111 111) u119 119),Z2932,(R (R Z3903 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3936,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1180 u95 95) u119 119),(R Z2063 u72 72),Z2981⟩,⟨⟨(R u65 Z452 65),Z4129,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1367 u31 31) u59 59),Z2269,Z3321⟩,⟨(R Z694 u30 30),(R u94 Z1552 94),Z2476,Z3619⟩,⟨(R u18 Z981 18),(R Z1877 u33 33),Z2756,Z3808⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4017,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,Z1217,(R (R Z2112 u97 97) u107 107),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u43 (R u15 Z530 15) 43),Z4159,(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,Z1412,(R Z2324 u111 111),Z3463⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R u98 Z1736 98),Z2597,Z3684⟩,⟨Z1032,(R u34 Z1917 34),Z2794,Z3847⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4048,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1251,(R u98 Z2157 98),(R u123 Z3099 123)⟩,⟨Z616,Z1440,Z2344,Z3536⟩,⟨(R (R Z824 u72 72) u79 79),(R (R Z1793 u97 97) u107 107),Z2654,Z3735⟩,⟨(R Z1071 u81 81),(R Z1980 u47 47),Z2898,Z3880⟩⟩,⟨⟨⟨Z406,Z4074,Z406,Z406⟩,(R u18 Z1297 18),(R u43 Z2228 43),(R u94 Z3223 94)⟩,⟨Z638,(R u94 Z1529 94),Z2369,Z3578⟩,⟨(R Z938 u17 17),(R u98 Z1837 98),(R Z2697 u114 114),Z3771⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2016,(R (R Z2938 u59 59) u61 61),(R (R Z3912 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z3917 u8 8) u72 72),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1141,(R Z2033 u8 8),(R u123 Z2954 123)⟩,⟨⟨(R u1 Z424 1),Z4104,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1322 82),Z2235,(R u63 Z3267 63)⟩,⟨Z653,(R u94 Z1535 94),Z2380,Z3589⟩,⟨Z950,Z1850,(R (R Z2721 u55 55) u61 61),Z3789⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3945,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1187,Z2074,Z2997⟩,⟨⟨(R Z510 u66 66),Z4136,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1394,Z2283,Z3333⟩,⟨(R u94 Z713 94),(R (R Z1630 u30 30) u31 31),(R (R Z2486 u111 111) u128 128),Z3639⟩,⟨(R u82 Z999 82),Z1893,Z2768,Z3817⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4031,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1232 u72 72),(R u34 Z2122 34),Z3083⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z4164,(R (R Z560 u79 79) u107 107),(R (R Z560 u79 79) u107 107)⟩,Z1423,Z2329,Z3489⟩,⟨(R u15 Z781 15),Z1752,(R (R Z2620 u55 55) u59 59),Z3692⟩,⟨(R Z1044 u17 17),(R u98 Z1937 98),Z2870,Z3859⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4056,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1262,(R u43 Z2172 43),Z3111⟩,⟨(R u15 Z621 15),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2356,Z3543⟩,⟨(R u82 Z907 82),(R u34 Z1800 34),(R Z2671 u50 50),Z3742⟩,⟨(R u18 Z1077 18),Z1988,(R Z2908 u119 119),Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3924,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1155 u31 31) u55 55),Z2042,Z2966⟩,⟨⟨(R u65 Z440 65),Z4110,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u94 (R u82 Z1332 82) 94),Z2242,(R u63 Z3271 63)⟩,⟨(R Z665 u79 79),(R u94 Z1540 94),(R Z2456 u47 47),Z3595⟩,⟨Z962,Z1860,Z2736,Z3794⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3952,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1200,Z2083,(R Z3015 u114 114)⟩,⟨⟨(R u15 Z518 15),Z4140,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1400,(R (R Z2299 u47 47) u61 61),Z3341⟩,⟨(R u15 Z726 15),(R u94 Z1646 94),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3651⟩,⟨(R u82 Z1009 82),(R Z1901 u97 97),(R Z2779 u50 50),Z3830⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4035,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1236,(R u34 Z2132 34),Z3088⟩,⟨Z565,Z1428,Z2333,Z3496⟩,⟨Z789,(R u43 Z1764 43),Z2630,Z3716⟩,⟨Z1053,(R u98 Z1948 98),Z2878,Z3866⟩⟩,⟨⟨⟨Z319,Z4062,Z319,Z319⟩,Z1280,(R (R (R u43 Z2191 43) u47 47) u59 59),(R Z3198 u61 61)⟩,⟨Z628,(R u94 Z1478 94),Z2361,Z3559⟩,⟨Z922,(R u34 Z1811 34),Z2680,Z3758⟩,⟨(R u82 Z1103 82),(R Z2006 u111 111),Z2912,(R (R Z3900 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3931,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1176 u95 95),Z2054,Z2972⟩,⟨⟨(R u65 Z447 65),Z4124,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1363 u31 31) u59 59),Z2266,Z3317⟩,⟨(R Z670 u79 79),(R u94 Z1546 94),(R Z2460 u47 47),Z3615⟩,⟨(R u18 Z971 18),Z1872,(R (R Z2752 u119 119) u125 125),Z3803⟩⟩,⟨⟨⟨Z175,Z3958,Z175,Z175⟩,Z1212,Z2100,(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z4156,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,Z1406,Z2311,Z3456⟩,⟨(R (R u15 Z746 15) u47 47),(R u34 Z1720 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3680⟩,⟨Z1023,(R u34 Z1910 34),Z2787,Z3839⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4044,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1245,(R u98 Z2151 98),(R Z3093 u59 59)⟩,⟨Z613,Z1437,Z2341,Z3517⟩,⟨Z816,Z1778,Z2647,Z3722⟩,⟨Z1065,Z1965,(R Z2883 u55 55),Z3875⟩⟩,⟨⟨⟨Z345,Z4069,Z345,Z345⟩,(R Z1286 u81 81),Z2223,Z3220⟩,⟨(R u15 Z633 15),(R (R Z1499 u95 95) u125 125),Z2365,Z3574⟩,⟨Z935,(R u98 Z1828 98),(R Z2694 u114 114),Z3763⟩,⟨(R u82 Z1114 82),Z2011,(R (R Z2933 u59 59) u61 61),(R (R Z3906 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3937,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1181 u95 95) u119 119),Z2064,(R Z2989 u50 50)⟩,⟨⟨Z455,Z4130,Z455,Z455⟩,(R u123 Z1376 123),(R Z2270 u107 107),Z3323⟩,⟨(R Z695 u30 30),Z1606,Z2479,Z3620⟩,⟨(R u18 Z983 18),Z1880,Z2757,Z3809⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z4024,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,Z1223,(R (R Z2114 u97 97) u107 107),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z4160,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,Z1413,(R (R Z2325 u111 111) u125 125),Z3464⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1739 98),Z2598,Z3686⟩,⟨Z1037,(R u34 Z1918 34),(R Z2802 u114 114),Z3848⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4049,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,Z1254,(R u98 Z2158 98),(R u123 Z3100 123)⟩,⟨Z617,Z1442,Z2345,Z3538⟩,⟨(R (R Z825 u72 72) u79 79),(R (R Z1794 u97 97) u107 107),Z2655,Z3737⟩,⟨(R Z1072 u81 81),(R (R Z1982 u47 47) u55 55),Z2901,Z3881⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4075,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1302 18),(R u43 Z2229 43),(R (R Z3224 u125 125) u128 128)⟩,⟨Z643,(R u94 Z1530 94),Z2370,Z3579⟩,⟨(R Z940 u17 17),(R u98 Z1838 98),(R Z2699 u114 114),Z3773⟩,⟨Z1129,Z2017,(R u123 Z2940 123),(R (R Z3913 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3918,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2034 u8 8),Z2958⟩,⟨⟨(R u1 Z426 1),Z4105,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u94 (R u82 Z1325 82) 94),Z2236,(R u63 Z3268 63)⟩,⟨Z654,(R u94 Z1536 94),Z2435,Z3591⟩,⟨Z951,Z1852,(R (R Z2722 u55 55) u61 61),Z3791⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3946,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,(R u43 Z2076 43),Z3003⟩,⟨⟨(R Z511 u66 66),Z4137,(R Z511 u66 66),(R Z511 u66 66)⟩,Z1395,Z2285,Z3335⟩,⟨(R u94 Z716 94),(R Z1631 u31 31),(R Z2487 u128 128),Z3641⟩,⟨(R u82 Z1000 82),Z1894,Z2769,Z3823⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4032,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1233 u72 72),(R u34 Z2125 34),Z3085⟩,⟨⟨(R (R Z561 u79 79) u107 107),Z4165,(R (R Z561 u79 79) u107 107),(R (R Z561 u79 79) u107 107)⟩,Z1425,Z2330,Z3491⟩,⟨(R u15 Z783 15),Z1753,(R u123 Z2622 123),Z3696⟩,⟨(R Z1046 u17 17),(R u98 Z1942 98),Z2872,Z3860⟩⟩,⟨⟨⟨Z316,Z4059,Z316,Z316⟩,Z1268,(R u43 Z2174 43),(R Z3123 u128 128)⟩,⟨(R u15 Z622 15),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2357,Z3545⟩,⟨(R u82 Z910 82),(R u34 Z1801 34),(R Z2673 u50 50),Z3745⟩,⟨(R u18 Z1083 18),Z1991,(R (R Z2909 u119 119) u128 128),Z3886⟩⟩⟩,⟨⟨⟨⟨Z88,Z3925,Z88,Z88⟩,Z1156,Z2043,Z2968⟩,⟨⟨(R u65 Z441 65),Z4111,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1341,Z2261,(R u63 Z3272 63)⟩,⟨(R Z666 u79 79),(R u94 Z1541 94),(R Z2457 u47 47),Z3596⟩,⟨(R Z966 u81 81),Z1866,(R (R Z2747 u119 119) u125 125),Z3799⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3955,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1205 u8 8),(R Z2089 u33 33),(R Z3016 u114 114)⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z4153,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,Z1401,(R (R Z2300 u47 47) u61 61),Z3385⟩,⟨(R u15 Z729 15),Z1649,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3661⟩,⟨(R u82 Z1011 82),(R Z1903 u97 97),Z2781,Z3833⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4038,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1239,(R u34 Z2134 34),Z3090⟩,⟨Z590,Z1432,Z2335,Z3498⟩,⟨Z793,Z1765,(R u123 Z2635 123),Z3718⟩,⟨Z1058,Z1955,(R Z2880 u55 55),Z3868⟩⟩,⟨⟨⟨(R u15 Z320 15),Z4063,(R u15 Z320 15),(R u15 Z320 15)⟩,(R Z1282 u81 81),(R (R (R u43 Z2193 43) u47 47) u59 59),(R (R Z3199 u30 30) u61 61)⟩,⟨(R u15 Z630 15),(R u94 Z1479 94),Z2362,Z3560⟩,⟨Z924,(R u34 Z1813 34),Z2690,Z3759⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R Z2008 u111 111) u119 119),Z2921,(R (R Z3901 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3934,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1177 u95 95) u119 119),(R Z2059 u72 72),Z2977⟩,⟨⟨(R u65 Z449 65),Z4127,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1364 u31 31) u59 59),Z2267,Z3318⟩,⟨Z671,(R u94 Z1547 94),Z2472,Z3616⟩,⟨(R u18 Z972 18),(R Z1874 u33 33),Z2753,Z3805⟩⟩,⟨⟨⟨Z176,Z3959,Z176,Z176⟩,Z1213,Z2109,(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u43 Z528 43),Z4157,(R u43 Z528 43),(R u43 Z528 43)⟩,Z1407,Z2320,Z3460⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3682⟩,⟨Z1025,(R u34 Z1911 34),Z2788,Z3840⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4045,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1247,(R u98 Z2152 98),(R Z3094 u59 59)⟩,⟨Z614,Z1438,Z2342,Z3521⟩,⟨Z819,Z1779,Z2652,Z3724⟩,⟨Z1069,Z1971,(R Z2884 u55 55),Z3876⟩⟩,⟨⟨⟨(R (R Z347 u72 72) u79 79),Z4070,(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,Z1288,(R u43 Z2224 43),(R u94 Z3221 94)⟩,⟨(R u15 Z634 15),(R u94 Z1527 94),Z2367,Z3575⟩,⟨Z936,(R u98 Z1829 98),(R Z2695 u114 114),Z3764⟩,⟨(R u82 Z1115 82),Z2013,(R (R Z2934 u59 59) u61 61),(R (R Z3908 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3938,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,(R u43 Z2065 43),(R Z2990 u50 50)⟩,⟨⟨Z469,Z4131,Z469,Z469⟩,(R u123 Z1382 123),(R Z2273 u107 107),Z3325⟩,⟨(R u94 Z700 94),Z1623,(R (R Z2482 u111 111) u128 128),Z3632⟩,⟨(R u18 Z985 18),Z1881,Z2761,Z3810⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z4028,(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,Z1226,(R (R Z2116 u97 97) u107 107),(R u123 (R Z3068 u107 107) 123)⟩,⟨⟨(R u43 Z532 43),Z4161,(R u43 Z532 43),(R u43 Z532 43)⟩,Z1418,(R (R Z2326 u111 111) u125 125),Z3465⟩,⟨Z777,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2615 u55 55) u59 59),Z3688⟩,⟨Z1038,(R u34 Z1922 34),(R Z2804 u114 114),Z3849⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4050,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R Z1256 u17 17),(R u98 Z2160 98),(R u123 Z3105 123)⟩,⟨Z618,Z1444,Z2348,Z3539⟩,⟨(R (R Z827 u72 72) u79 79),(R Z1795 u97 97),Z2656,Z3738⟩,⟨(R Z1074 u81 81),(R (R Z1983 u47 47) u55 55),Z2904,Z3882⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4076,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1303 18),(R u43 Z2230 43),(R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63)⟩,⟨Z650,(R u94 Z1532 94),Z2371,Z3581⟩,⟨(R Z941 u17 17),(R u98 Z1839 98),Z2700,Z3774⟩,⟨Z1130,Z2019,(R u123 Z2941 123),(R (R Z3914 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3922,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1153 u31 31) u55 55),Z2039,(R Z2963 u125 125)⟩,⟨⟨(R u65 Z434 65),Z4108,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1328 82),Z2240,(R u63 Z3269 63)⟩,⟨Z663,(R u94 Z1538 94),Z2446,Z3593⟩,⟨Z960,Z1854,(R (R Z2724 u55 55) u61 61),Z3792⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3949,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1191,(R u43 Z2077 43),Z3004⟩,⟨⟨Z512,Z4138,Z512,Z512⟩,Z1398,Z2294,Z3337⟩,⟨Z719,(R u94 Z1643 94),Z2488,Z3642⟩,⟨(R u82 Z1007 82),Z1898,(R Z2776 u50 50),Z3826⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4033,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1234 u72 72),(R u34 Z2128 34),Z3086⟩,⟨⟨(R (R Z563 u79 79) u107 107),Z4166,(R (R Z563 u79 79) u107 107),(R (R Z563 u79 79) u107 107)⟩,Z1426,Z2331,Z3493⟩,⟨(R u15 Z784 15),(R u43 Z1754 43),(R u123 Z2628 123),Z3704⟩,⟨(R Z1048 u17 17),(R u98 Z1943 98),Z2875,Z3861⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4060,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1273,(R u43 Z2179 43),Z3177⟩,⟨Z625,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2358,Z3546⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1802 34),Z2678,Z3749⟩,⟨(R u18 Z1088 18),Z1997,(R (R Z2910 u119 119) u128 128),(R (R Z3895 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3928,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1158,Z2045,Z2969⟩,⟨⟨(R u65 Z443 65),Z4112,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1343,Z2262,(R u63 Z3273 63)⟩,⟨(R Z667 u79 79),(R u94 Z1542 94),(R Z2458 u47 47),Z3613⟩,⟨(R Z967 u81 81),Z1867,(R (R Z2748 u119 119) u125 125),Z3800⟩⟩,⟨⟨⟨Z139,Z3956,Z139,Z139⟩,(R Z1208 u8 8),Z2096,(R Z3017 u114 114)⟩,⟨⟨(R u43 Z522 43),Z4154,(R u43 Z522 43),(R u43 Z522 43)⟩,Z1403,(R (R Z2302 u47 47) u61 61),Z3434⟩,⟨(R u15 Z735 15),(R (R Z1657 u95 95) u128 128),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3665⟩,⟨(R u82 Z1012 82),(R Z1904 u97 97),Z2782,Z3835⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4040,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1241,(R u98 Z2145 98),Z3091⟩,⟨Z597,Z1433,Z2337,Z3500⟩,⟨Z796,(R u43 Z1766 43),(R u123 Z2640 123),Z3719⟩,⟨Z1063,Z1958,(R Z2881 u55 55),Z3873⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4064,(R Z323 u8 8),(R Z323 u8 8)⟩,(R Z1283 u81 81),(R (R (R u43 Z2195 43) u47 47) u59 59),(R (R Z3200 u30 30) u61 61)⟩,⟨(R u15 Z631 15),(R u94 Z1481 94),Z2363,Z3561⟩,⟨Z926,(R u98 Z1826 98),Z2691,Z3760⟩,⟨(R u82 Z1109 82),(R (R Z2009 u111 111) u119 119),Z2922,(R (R Z3902 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3935,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1179 u95 95) u119 119),(R Z2060 u72 72),Z2978⟩,⟨⟨(R u65 Z450 65),Z4128,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1366 u31 31) u59 59),Z2268,Z3319⟩,⟨Z675,(R u94 Z1551 94),Z2474,Z3618⟩,⟨(R u18 Z974 18),(R Z1875 u33 33),Z2755,Z3806⟩⟩,⟨⟨⟨Z187,Z3960,Z187,Z187⟩,Z1215,(R (R Z2111 u97 97) u107 107),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u15 Z529 15),Z4158,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1410,(R (R Z2323 u111 111) u125 125),Z3462⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R u98 Z1735 98),Z2594,Z3683⟩,⟨Z1027,(R u34 Z1916 34),Z2793,Z3842⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4046,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1248,(R u98 Z2154 98),(R Z3096 u59 59)⟩,⟨Z615,Z1439,Z2343,Z3524⟩,⟨Z822,Z1791,Z2653,Z3733⟩,⟨(R Z1070 u81 81),(R (R Z1979 u47 47) u55 55),Z2897,Z3877⟩⟩,⟨⟨⟨(R (R Z348 u72 72) u79 79),Z4073,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,(R u18 Z1290 18),(R u43 Z2226 43),(R u94 Z3222 94)⟩,⟨Z637,(R u94 Z1528 94),Z2368,Z3577⟩,⟨Z937,(R u98 Z1836 98),(R Z2696 u114 114),Z3765⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2014,(R (R Z2935 u59 59) u61 61),(R (R Z3909 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3939,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1184,(R u43 Z2067 43),(R Z2991 u50 50)⟩,⟨⟨Z488,Z4132,Z488,Z488⟩,(R u123 Z1387 123),Z2276,Z3327⟩,⟨Z701,(R (R Z1628 u30 30) u31 31),(R (R Z2484 u111 111) u128 128),Z3633⟩,⟨(R u82 Z997 82),Z1886,Z2762,Z3813⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z4029,(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,(R Z1229 u72 72),Z2117,Z3071⟩,⟨⟨Z541,Z4162,Z541,Z541⟩,Z1420,(R Z2327 u125 125),Z3467⟩,⟨(R u15 Z778 15),Z1746,(R (R Z2616 u55 55) u59 59),Z3689⟩,⟨Z1039,(R u98 Z1932 98),(R Z2805 u114 114),Z3854⟩⟩,⟨⟨⟨Z300,Z4053,Z300,Z300⟩,(R Z1259 u17 17),(R u98 Z2161 98),(R u123 Z3106 123)⟩,⟨(R u15 Z619 15),Z1447,Z2351,Z3540⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z1796 u97 97) u107 107),Z2664,Z3739⟩,⟨(R Z1075 u81 81),(R (R Z1984 u47 47) u55 55),(R (R Z2906 u119 119) u128 128),Z3883⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4077,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1311 u30 30),(R u43 Z2231 43),(R u63 Z3265 63)⟩,⟨Z651,(R u94 Z1533 94),Z2374,Z3582⟩,⟨Z948,(R u98 Z1840 98),Z2710,Z3786⟩,⟨Z1132,Z2025,(R u123 Z2952 123),(R (R Z3915 u8 8) u72 72)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
