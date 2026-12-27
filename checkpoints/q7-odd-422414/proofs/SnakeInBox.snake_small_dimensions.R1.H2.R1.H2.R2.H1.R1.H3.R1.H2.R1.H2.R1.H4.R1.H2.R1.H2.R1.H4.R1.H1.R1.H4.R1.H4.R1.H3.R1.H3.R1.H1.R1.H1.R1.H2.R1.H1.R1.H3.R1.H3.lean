import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2576098 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685107381) (lf 16443613405) (lf 9518817198302440800262)) (node (lf 10403094675) (lf 50033081294923) (lf 102264782405656) (lf 10403094675)) (node (lf 35736342732817) (lf 66526963769417) (lf 14362001462) (lf 35736342732817)) (node (lf 105564995944616) (lf 1941733) (lf 16643981402) (lf 105564995944616))) (node (node (lf 10134560903) (lf 4228309039) (lf 974943) (lf 10134560903)) (node (lf 47832446984199) (lf 423381800648753166) (lf 105563585773596) (lf 47832446984199)) (node (lf 1482915) (lf 136904298930329) (lf 12483084346) (lf 1482915)) (node (lf 12148170901) (lf 1941677) (lf 16643981424) (lf 12148170901))) (node (node (lf 11476787339) (lf 1663171) (lf 3162411) (lf 11476787339)) (node (lf 972878684850651272) (lf 118211795902611) (lf 12886237248) (lf 972878684850651272)) (node (lf 12416524425) (lf 15101305045) (lf 1597530) (lf 12416524425)) (node (lf 66524816023577) (lf 13724904574675183108148) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 79174434898054) (lf 56630687948871) (lf 102264245534736) (lf 79174434898054)) (node (lf 121508719730829) (lf 4353854988144777773126) (lf 1597486) (lf 121508719730829)) (node (lf 12684992653) (lf 4722803383716721393744) (lf 917582) (lf 12684992653)) (node (lf 103916399648939) (lf 7986798679) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 1597575) (lf 12953559221) (lf 16376496348) (lf 1597575)) (node (lf 12013756563) (lf 14027432139) (lf 117657945423896) (lf 12013756563)) (node (lf 53328528744465) (lf 119311441764505) (lf 1876022) (lf 53328528744465)) (node (lf 32439284424723) (lf 531481937547149350) (lf 133055940280416) (lf 32439284424723))) (node (node (lf 13355901063) (lf 4722659250934311682080) (lf 8658034801) (lf 13355901063)) (node (lf 14429659287) (lf 53331750412305) (lf 10469720092) (lf 14429659287)) (node (lf 1482925) (lf 9150562459341049888920) (lf 13087801408) (lf 1482925)) (node (lf 16443187381) (lf 63228563054643) (lf 16443187381) (lf 16443187381))) (node (node (lf 112711552966797) (lf 1646787) (lf 3293509) (lf 112711552966797)) (node (lf 10537361547) (lf 1744981) (lf 14362001443) (lf 10537361547)) (node (lf 32438747504683) (lf 15101304989) (lf 835651) (lf 32438747504683)) (node (lf 106115288604825) (lf 16443662549) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 2951695242168969052168) (lf 1646665) (lf 117657408552976) (lf 2951695242168969052168)) (node (lf 990895282651873420) (lf 119311441748119) (lf 15033172014) (lf 990895282651873420)) (node (lf 279249568330498062) (lf 123709890961617) (lf 123159664394326) (lf 279249568330498062)) (node (lf 103366643826858) (lf 4722911483303528562776) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 1335443) (lf 12685058205) (lf 134156258083004) (lf 1335443)) (node (lf 99516339626131) (lf 14027432077) (lf 10201382936) (lf 99516339626131)) (node (lf 417827) (lf 136903762043081) (lf 16643981366) (lf 417827)) (node (lf 133603213598867) (lf 136904835670185) (lf 16241279077) (lf 133603213598867))) (node (node (lf 110511187435657) (lf 12953551032) (lf 8657969217) (lf 110511187435657)) (node (lf 963853893275631750) (lf 123709085524113) (lf 10469900316) (lf 963853893275631750)) (node (lf 30239724216359) (lf 4501428942933745877066) (lf 123158187999296) (lf 30239724216359)) (node (lf 4353710855362368127014) (lf 134706483585203) (lf 4353710855362368127014) (lf 4353710855362368127014))) (node (node (lf 43431850270731) (lf 1745097) (lf 3342691) (lf 43431850270731)) (node (lf 12550627475) (lf 14295916693) (lf 1335398) (lf 12550627475)) (node (lf 12550758539) (lf 6510338139) (lf 16241942642) (lf 12550758539)) (node (lf 864792845361676440) (lf 9150688575524852891828) (lf 864792845361676440) (lf 864792845361676440))) (node (node (lf 114910844559497) (lf 13490512009) (lf 9664512016) (lf 114910844559497)) (node (lf 10335993998) (lf 118761685827734) (lf 917550) (lf 10335993998)) (node (lf 35737416622125) (lf 15101264080) (lf 14362214486) (lf 35737416622125)) (node (lf 102816283967642) (lf 136905641107641) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 2617434119) (lf 4362592311) (lf 1056831) (lf 2617434119)) (node (lf 1237015) (lf 44535523139655) (lf 10940022812) (lf 1237015)) (node (lf 1859747) (lf 123709622493337) (lf 117660227125306) (lf 1859747)) (node (lf 4094107701) (lf 15906660523) (lf 917606) (lf 4094107701))) (node (node (lf 1812062219) (lf 614467) (lf 3285391) (lf 1812062219)) (node (lf 828746454143238280) (lf 50033618231379) (lf 1335342) (lf 828746454143238280)) (node (lf 3825541129) (lf 1810525) (lf 133053792796736) (lf 3825541129)) (node (lf 1515577) (lf 134156727763122) (lf 1515577) (lf 1515577))) (node (node (lf 43433863536651) (lf 1876181) (lf 85771570872336) (lf 43433863536651)) (node (lf 103914386186381) (lf 16443482325) (lf 442414) (lf 103914386186381)) (node (lf 12684992683) (lf 6376087631) (lf 737358) (lf 12684992683)) (node (lf 33539064487979) (lf 8121147447) (lf 33539064487979) (lf 33539064487979))) (node (node (lf 936845489248256140) (lf 15638143177) (lf 85772107743256) (lf 936845489248256140)) (node (lf 10335993998) (lf 66526963769431) (lf 12885426230) (lf 10335993998)) (node (lf 62125695688721) (lf 827491) (lf 1876058) (lf 62125695688721)) (node (lf 106115557187757) (lf 136904768684216) (lf 106115557187757) (lf 106115557187757))))) (node (node (node (node (lf 1138823) (lf 12685107373) (lf 16443613373) (lf 1138823)) (node (lf 10403111059) (lf 50033081278475) (lf 105563317338136) (lf 10403111059)) (node (lf 53328528777233) (lf 66526963769369) (lf 737334) (lf 53328528777233)) (node (lf 97318323159184) (lf 2007269) (lf 15369764960) (lf 97318323159184))) (node (node (lf 13355786375) (lf 1581121) (lf 974911) (lf 13355786375)) (node (lf 10268893331) (lf 1712209) (lf 13087506460) (lf 10268893331)) (node (lf 1417385) (lf 136903761928345) (lf 12483166266) (lf 1417385)) (node (lf 16443154611) (lf 62129454063665) (lf 136355683172466) (lf 16443154611))) (node (node (lf 11476885643) (lf 1728707) (lf 3277107) (lf 11476885643)) (node (lf 1269787) (lf 133605092909203) (lf 1597475) (lf 1269787)) (node (lf 15637881001) (lf 123709890928797) (lf 15033983072) (lf 15637881001)) (node (lf 106115288703129) (lf 16712114419) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1187857) (lf 56630151012359) (lf 105562780467216) (lf 1187857)) (node (lf 846763051944411276) (lf 4353854988144777773078) (lf 639022) (lf 846763051944411276)) (node (lf 15906349229) (lf 4722803383716721393696) (lf 16241279054) (lf 15906349229)) (node (lf 103916399648923) (lf 7986798647) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 1204363) (lf 106115557073053) (lf 16376496316) (lf 1204363)) (node (lf 14161240211) (lf 14832738507) (lf 10201284632) (lf 14161240211)) (node (lf 53330676293657) (lf 123709622509769) (lf 835638) (lf 53330676293657)) (node (lf 63225878470707) (lf 531481387455791142) (lf 136354475212896) (lf 63225878470707))) (node (node (lf 1122313) (lf 4722659250934043246624) (lf 8658034785) (lf 1122313)) (node (lf 118207768879239) (lf 62127843434513) (lf 123155772080156) (lf 118207768879239)) (node (lf 1876141) (lf 9150593986187708924056) (lf 12885540928) (lf 1876141)) (node (lf 12685058197) (lf 4501537042520552914994) (lf 12685058197) (lf 12685058197))) (node (node (lf 918828891648401546) (lf 1679555) (lf 3318163) (lf 918828891648401546)) (node (lf 12550643867) (lf 14564368595) (lf 14362632278) (lf 12550643867)) (node (lf 32438747488267) (lf 14832803997) (lf 1597542) (lf 32438747488267)) (node (lf 136902151184553) (lf 16443662517) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 97316511015053) (lf 14027399367) (lf 9664413712) (lf 97316511015053)) (node (lf 990895282651824268) (lf 118761685926086) (lf 827438) (lf 990895282651824268)) (node (lf 279249568330465294) (lf 123709823844560) (lf 14362124374) (lf 279249568330465294)) (node (lf 103366643826842) (lf 4722911483303528562744) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 1597587) (lf 12684992669) (lf 1056891) (lf 1597587)) (node (lf 99516339658901) (lf 15906611405) (lf 10201464856) (lf 99516339658901)) (node (lf 811043) (lf 119311441666201) (lf 105565599039546) (lf 811043)) (node (lf 837768498751226002) (lf 128108407095464) (lf 16242221170) (lf 837768498751226002))) (node (node (lf 110512261243017) (lf 12953551024) (lf 8657838145) (lf 110512261243017)) (node (lf 119307280507029) (lf 123159329734856) (lf 133051376877596) (lf 119307280507029)) (node (lf 30239724199943) (lf 4501428942933745877018) (lf 15369502784) (lf 30239724199943)) (node (lf 4353710855362368126998) (lf 133605898215603) (lf 4353710855362368126998) (lf 4353710855362368126998))) (node (node (lf 25839664226311) (lf 1876169) (lf 3309941) (lf 25839664226311)) (node (lf 12550627467) (lf 14832836821) (lf 1335408) (lf 12550627467)) (node (lf 837764100167843978) (lf 6510338135) (lf 16643981379) (lf 837764100167843978)) (node (lf 1116998273120764072) (lf 8121147507) (lf 1116998273120764072) (lf 1116998273120764072))) (node (node (lf 792713258540826760) (lf 14564335817) (lf 9664593936) (lf 792713258540826760)) (node (lf 1261718) (lf 118211594469526) (lf 16241279022) (lf 1261718)) (node (lf 35737416622121) (lf 1859683) (lf 133055269191766) (lf 35737416622121)) (node (lf 1548349) (lf 136905574121688) (lf 1548349) (lf 1548349)))) (node (node (node (lf 4764917767) (lf 4362592303) (lf 1007735) (lf 4764917767)) (node (lf 47830433718291) (lf 423382350740144198) (lf 10469359644) (lf 47830433718291)) (node (lf 10773348927599370633250) (lf 136903762026649) (lf 12482986042) (lf 10773348927599370633250)) (node (lf 7852204085) (lf 1859755) (lf 16241279078) (lf 7852204085))) (node (node (lf 9597722763) (lf 680003) (lf 3326211) (lf 9597722763)) (node (lf 972861642219094152) (lf 63228026216531) (lf 442403) (lf 972861642219094152)) (node (lf 12416589993) (lf 53332555817045) (lf 136352327729216) (lf 12416589993)) (node (lf 35737953558553) (lf 1099011914909499570) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 43433863536647) (lf 1026937276964864194) (lf 10939924496) (lf 43433863536647)) (node (lf 121506572230797) (lf 14832803989) (lf 12482723886) (lf 121506572230797)) (node (lf 12685025453) (lf 6376054863) (lf 15033172046) (lf 12685025453)) (node (lf 67624059232299) (lf 7986896999) (lf 67624059232299) (lf 67624059232299))) (node (node (lf 936845489248239752) (lf 14564270217) (lf 10939990040) (lf 936845489248239752)) (node (lf 18143888220177) (lf 53332287348761) (lf 548918) (lf 18143888220177)) (node (lf 62126769446929) (lf 958565) (lf 835674) (lf 62126769446929)) (node (lf 106115557187741) (lf 8255332443) (lf 106115557187741) (lf 106115557187741))))) (node (node (node (node (lf 1204359) (lf 12685107357) (lf 16443482301) (lf 1204359)) (node (lf 12013723795) (lf 112163810721930) (lf 13087473688) (lf 12013723795)) (node (lf 53330676293661) (lf 123709622509781) (lf 15033172022) (lf 53330676293661)) (node (lf 1466419) (lf 531481937547378758) (lf 15033221216) (lf 1466419))) (node (node (lf 10134610055) (lf 4722659250934311747632) (lf 778303) (lf 10134610055)) (node (lf 118207768879251) (lf 53331750412365) (lf 10469621788) (lf 118207768879251)) (node (lf 1482921) (lf 9150593986187843240136) (lf 133053390143546) (lf 1482921)) (node (lf 12685090997) (lf 1990771) (lf 12685090997) (lf 12685090997))) (node (node (lf 13624369291) (lf 1859779) (lf 3350935) (lf 13624369291)) (node (lf 50031738724379) (lf 963886882651390098) (lf 1597603) (lf 50031738724379)) (node (lf 15637749897) (lf 15101305037) (lf 1597541) (lf 15637749897)) (node (lf 136902151184565) (lf 136905641320661) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 44533509398537) (lf 56630687883271) (lf 13087408144) (lf 44533509398537)) (node (lf 990878240020267148) (lf 4353854988144777674774) (lf 14362001454) (lf 990878240020267148)) (node (lf 15906218125) (lf 4722803383716721328160) (lf 16643981390) (lf 15906218125)) (node (lf 102816351084699) (lf 7986667575) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 1335435) (lf 12953559213) (lf 16376365244) (lf 1335435)) (node (lf 14161436819) (lf 14832771277) (lf 123155503644696) (lf 14161436819)) (node (lf 53330676293649) (lf 136904298930391) (lf 917558) (lf 53330676293649)) (node (lf 92487031319405306755432466) (lf 1908841) (lf 1876070) (lf 92487031319405306755432466))) (node (node (lf 92919001325703) (lf 106115557171377) (lf 8658034753) (lf 92919001325703)) (node (lf 14429642899) (lf 62128917192721) (lf 15369207836) (lf 14429642899)) (node (lf 1876149) (lf 51133398278219) (lf 117660629778496) (lf 1876149)) (node (lf 16443220149) (lf 134706483716307) (lf 16443220149) (lf 16443220149))) (node (node (lf 918828892453707914) (lf 1745091) (lf 3162467) (lf 918828892453707914)) (node (lf 102814874558611) (lf 14832804051) (lf 1335386) (lf 102814874558611)) (node (lf 10994520700901422022666) (lf 14832738461) (lf 1597552) (lf 10994520700901422022666)) (node (lf 136902151184537) (lf 16712114389) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 114908697059469) (lf 14564270279) (lf 123154966773776) (lf 114908697059469)) (node (lf 10403111055) (lf 972895731106496662) (lf 1876014) (lf 10403111055)) (node (lf 279249018239107086) (lf 15101296856) (lf 15369683030) (lf 279249018239107086)) (node (lf 103366643761306) (lf 4722911483303528431672) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 873787397950750854) (lf 7084401006900703232156) (lf 1056887) (lf 873787397950750854)) (node (lf 954862087250813074) (lf 14832738445) (lf 133051108442136) (lf 954862087250813074)) (node (lf 1400995) (lf 136903762043033) (lf 13087752250) (lf 1400995)) (node (lf 1089970077883973778) (lf 1941731) (lf 16643981413) (lf 1089970077883973778))) (node (node (lf 900812294115631238) (lf 12953518256) (lf 3162371) (lf 900812294115631238)) (node (lf 119309428007063) (lf 114912656949392) (lf 136349911810076) (lf 119309428007063)) (node (lf 56628540203047) (lf 4501428942933745811482) (lf 12885737536) (lf 56628540203047)) (node (lf 4353710855362368028694) (lf 134156727894226) (lf 4353710855362368028694) (lf 4353710855362368028694))) (node (node (lf 43431850270727) (lf 1745101) (lf 3187075) (lf 43431850270727)) (node (lf 837755303000948874) (lf 16443449557) (lf 16241680498) (lf 837755303000948874)) (node (lf 4094009357) (lf 6510338127) (lf 16644595832) (lf 4094009357)) (node (lf 1116994424494424216) (lf 8121147495) (lf 1116994424494424216) (lf 1116994424494424216))) (node (node (lf 936828446616682632) (lf 15638077641) (lf 133050571571216) (lf 936828446616682632)) (node (lf 1261710) (lf 1777753) (lf 16643981358) (lf 1261710)) (node (lf 35737416622097) (lf 13060808269526108487714) (lf 136353804124246) (lf 35737416622097)) (node (lf 35738222026781) (lf 136905574121656) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 2582715319200744800263) (lf 4228341815) (lf 1007711) (lf 2582715319200744800263)) (node (lf 47832447000599) (lf 423382350740144142) (lf 10469425180) (lf 47832447000599)) (node (lf 1384611) (lf 136904298930377) (lf 123157785346106) (lf 1384611)) (node (lf 12416622771) (lf 129757540335786) (lf 16643981414) (lf 12416622771))) (node (node (lf 10403029131) (lf 811075) (lf 3178789) (lf 10403029131)) (node (lf 972878684850667668) (lf 50033618214931) (lf 1335350) (lf 972878684850667668)) (node (lf 11879653513) (lf 53332555817037) (lf 1597518) (lf 11879653513)) (node (lf 66524816023607) (lf 133605831098546) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 9731956875) (lf 1630279) (lf 9664053264) (lf 9731956875)) (node (lf 121506572181645) (lf 16443416725) (lf 12885426222) (lf 121506572181645)) (node (lf 11879686285) (lf 1843297) (lf 1876046) (lf 11879686285)) (node (lf 4501284810151336230938) (lf 7986896983) (lf 4501284810151336230938) (lf 4501284810151336230938))) (node (node (lf 3422740499) (lf 15638012041) (lf 10200924184) (lf 3422740499)) (node (lf 35736342732825) (lf 66526426882073) (lf 1597494) (lf 35736342732825)) (node (lf 106114751766673) (lf 1876195) (lf 917594) (lf 106114751766673)) (node (lf 12953559227) (lf 8255332411) (lf 12953559227) (lf 12953559227))))) (node (node (node (node (lf 1335431) (lf 106115557138589) (lf 15906611389) (lf 1335431)) (node (lf 14161207443) (lf 1679437) (lf 10201186328) (lf 14161207443)) (node (lf 35736342700049) (lf 136903762043093) (lf 827446) (lf 35736342700049)) (node (lf 32439284441139) (lf 531481937547378726) (lf 15033303136) (lf 32439284441139))) (node (node (lf 13355835527) (lf 4722659250934311747616) (lf 576527830432333886) (lf 13355835527)) (node (lf 10268893319) (lf 62128917192783) (lf 117658213859356) (lf 10268893319)) (node (lf 1876137) (lf 8265118743802991411352) (lf 136351925076026) (lf 1876137)) (node (lf 12416622741) (lf 67627817787443) (lf 12416622741) (lf 12416622741))) (node (node (lf 86321394720907) (lf 11953940565911115726914) (lf 3178821) (lf 86321394720907)) (node (lf 10537361555) (lf 1089987672217763986) (lf 1335374) (lf 10537361555)) (node (lf 1400875) (lf 123709890863261) (lf 1876163) (lf 1400875)) (node (lf 136901614280857) (lf 136905641320629) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 2951695242168969052172) (lf 109964519030918) (lf 9664315408) (lf 2951695242168969052172)) (node (lf 990895282651873428) (lf 4353854987594686316566) (lf 737326) (lf 990895282651873428)) (node (lf 279249568330498086) (lf 4722803383716452892704) (lf 14362034262) (lf 279249568330498086)) (node (lf 846779546229620890) (lf 2039929) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 1597579) (lf 12953559197) (lf 15839494332) (lf 1597579)) (node (lf 86321931657363) (lf 15906513101) (lf 15369175064) (lf 86321931657363)) (node (lf 352291) (lf 123709622509721) (lf 16241279030) (lf 352291)) (node (lf 133603213615283) (lf 66528037642343) (lf 1876080) (lf 133603213615283))) (node (node (lf 92919001391241) (lf 106115490054320) (lf 8657969249) (lf 92919001391241)) (node (lf 14429642887) (lf 123709085556881) (lf 10469818396) (lf 14429642887)) (node (lf 1026919682631073954) (lf 67626206978131) (lf 12885639232) (lf 1026919682631073954)) (node (lf 16443154581) (lf 134706483716275) (lf 16443154581) (lf 16443154581))) (node (node (lf 1171471) (lf 1679561) (lf 3309923) (lf 1171471)) (node (lf 102814874558603) (lf 16443416787) (lf 15033720928) (lf 102814874558603)) (node (lf 12550774955) (lf 1008927826794610844) (lf 16241279043) (lf 12550774955)) (node (lf 136901614182553) (lf 16712114357) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 114908697059465) (lf 15638012103) (lf 15369109520) (lf 114908697059465)) (node (lf 10335993998) (lf 118761685926038) (lf 835630) (lf 10335993998)) (node (lf 1450033) (lf 15101296848) (lf 14362132566) (lf 1450033)) (node (lf 846779546229620890) (lf 4722911483302723125304) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 1105927) (lf 4362592315) (lf 1056863) (lf 1105927)) (node (lf 954862087519248530) (lf 15906480269) (lf 136349643374616) (lf 954862087519248530)) (node (lf 1466531) (lf 136904298930389) (lf 12482887738) (lf 1466531)) (node (lf 7852171315) (lf 1941675) (lf 16644874360) (lf 7852171315))) (node (node (lf 900812294652502150) (lf 581699) (lf 3187075) (lf 900812294652502150)) (node (lf 119309428007061) (lf 1728595) (lf 376867) (lf 119309428007061)) (node (lf 1384489) (lf 4501428942383386017818) (lf 12885819456) (lf 1384489)) (node (lf 4353710854812276670486) (lf 134156727894194) (lf 4353710854812276670486) (lf 4353710854812276670486))) (node (node (lf 43433863553039) (lf 1876173) (lf 83572547584016) (lf 43433863553039)) (node (lf 121506572230805) (lf 14564368533) (lf 16644333688) (lf 121506572230805)) (node (lf 11879686315) (lf 6376087639) (lf 14362001486) (lf 11879686315)) (node (lf 1531963) (lf 8121147479) (lf 1531963) (lf 1531963))) (node (node (lf 7674638247921714299016) (lf 14027399305) (lf 136349106503696) (lf 7674638247921714299016)) (node (lf 1228942) (lf 53332287348809) (lf 12482723894) (lf 1228942)) (node (lf 62126769446959) (lf 1089996469384528034) (lf 15033172058) (lf 62126769446959)) (node (lf 106115557187765) (lf 136905573990584) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 9597689991) (lf 4228341807) (lf 1007679) (lf 9597689991)) (node (lf 47832446984211) (lf 423382350740111374) (lf 102265050841116) (lf 47832446984211)) (node (lf 1417379) (lf 123709622395033) (lf 15369453626) (lf 1417379)) (node (lf 12685058227) (lf 1941709) (lf 16241279088) (lf 12685058227))) (node (node (lf 10403045515) (lf 1630403) (lf 3260709) (lf 10403045515)) (node (lf 972878684850667656) (lf 133605092925651) (lf 12483584058) (lf 972878684850667656)) (node (lf 15637815465) (lf 53332555816989) (lf 14362894422) (lf 15637815465)) (node (lf 66524279136281) (lf 2007157) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 9731956871) (lf 47834058006599) (lf 9664118800) (lf 9731956871)) (node (lf 121508719730837) (lf 1761367) (lf 548910) (lf 121508719730837)) (node (lf 15906250925) (lf 53332287299617) (lf 835662) (lf 15906250925)) (node (lf 4501284810151336165402) (lf 7986896951) (lf 4501284810151336165402) (lf 4501284810151336165402))) (node (node (lf 10134659219) (lf 1663051) (lf 10200989720) (lf 10134659219)) (node (lf 53328528777241) (lf 66526963769429) (lf 639030) (lf 53328528777241)) (node (lf 106114751733905) (lf 1908965) (lf 16241279066) (lf 106114751733905)) (node (lf 103916399665309) (lf 8255135803) (lf 103916399665309) (lf 103916399665309))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1696236817909d1 0x169e0bc817b09b9 0x169c22e817708c5 0xa9c1aa829a8b4f) (w 0x16ae139825a8b53 0xe122d6c25d05d5 0x5d411545af87aa 0x16ce09a838a8b63)) (q (w 0x16d62c2838f0b15 0xfa22dbc31304b5 0x13622dcc38f07aa 0x109a2ddc21b0432) (w 0x6f40d845bd87aa 0xa242d545bf8432 0x170e09a81668b83 0x8aa2e2c14702cd))) (q (q (w 0x29c07b45c782ee 0xf5c1f285108b93 0x15d41ec85008b97 0xf6428545cb8b96) (w 0xf8c2ce45cd87aa 0x522e6c5cd0a22 0xbc22e7c1170322 0xe222e8c26b04e6)) (q (w 0xe3c1f745d3871e 0x175e0ce81928bab 0xdc22ecc1c3025d 0x2a407b45db863e) (w 0x177e05480f28bbb 0x178607980a90a01 0x178e29f84cb0029 0x179618780a90175)))) (q (q (q (w 0x3aa10bc2170451 0x17a61a485e7841e 0x17ae28984330a39 0x13362a084cd0029) (w 0x130629484c10029 0x133e26785430029 0x12fe28a84bf0029 0x96a2f6c0c70192)) (q (w 0x17c61a285ef8682 0x834207815f0465 0x17660e485d88be7 0x159a2dbc3090b6d) (w 0x102a2fac35906b6 0x4b41c08383042a 0x6e40da45f78256 0xe041c184088bf3))) (q (q (w 0x14b41f284f88bf7 0x13f425e80148bfb 0x14040de85748bff 0x6f42c546018a5a) (w 0x1762301c5050a62 0x13dc28484bd03f2 0x18160698014897b 0x181e27b822109b5)) (q (w 0x10fc0c684390885 0x15b4265812e831b 0x10fe22382468873 0x110e08a811703d1) (w 0x18261c083830815 0x172a221c4430bb2 0x3ca2ecc30f0642 0x1836068860b8146))))) (q (q (q (q (w 0xc84307c3c307ed 0x132c29f86048c23 0xdf41c183b68997 0x3d402081f08c0b) (w 0x34c06884cc8c27 0x8fc12182f28c2b 0x186611084dc8c2f 0xcca30dc3c3076d)) (q (w 0xf0c1f9461d8576 0x10a4218853a8c3f 0x10a4217858a8c43 0x14c4215853a8c47) (w 0x10cc216858a8c4b 0x37c04b46258c4a 0x1fc06fc1ab05b6 0x166c15d857a8c4f))) (q (q (w 0x12e427080148c53 0xb6c06b80968973 0x131c00a462b8102 0xe0c1da44c78a7a) (w 0x10ac2d0462d86fa 0xfd2311c6230b0e 0x13d2317c37f0706 0x752318c4e505f2)) (q (w 0x772319c1230252 0x4a40e946358316 0x1406a46378246 0x8fc12182ec8c73) (w 0x140c09a857a8c77 0x18fe0b781688c7b 0x7aa320c4170ba9 0x15da321c19d034a)))) (q (q (q (w 0x10d2322c55b06b2 0x421e864788aa 0x17c23546498236 0xb5c04b464b8c2a) (w 0x193e0ba81688c9b 0x10d621b84350001 0x125a21bc1bf0369 0x1372328c1bb037a)) (q (w 0x1562329c4d9037a 0x1916322835106aa 0x3e232ac13502d9 0xdf41bb46578132) (w 0x4d40b543778232 0x196e0de822a8cb3 0x6c232ec1f5044d 0x10407a41b18316))) (q (q (w 0xb541e840438086 0x6ce0c581b28cbf 0x1032330c2d9081d 0x5d4239466383fa) (w 0x199e0bb866589e2 0x1902332c5a70cc9 0xefc1f546418842 0x19ae0df853a8cd3)) (q (w 0x96a336c3590a5d 0xb5412d466f85a6 0xc14185825a8ce3 0x19d618e825a8ce7) (w 0x3ca33bc08b01e5 0x19b429546798112 0x19ee09a83868cdb 0x62c1d5467d871a)))))) (q (q (q (q (q (w 0xfdc0a183928757 0x4fc1fc467f87e6 0x121423d80148d03 0x13341ac84c688f7) (w 0x15e2342c0ad0d07 0x15ea2aec55d06b2 0x16040df83590c82 0xd642be85030916)) (q (w 0x8d40d282328d0f 0x49409481830d13 0x6fc320855e8d17 0x13fc24385650ac2) (w 0xbd405486418d0e 0xdc03a4687861a 0x1a3602e807902fe 0x91c0008647088d))) (q (q (w 0xbac13582668c8f 0x1a14007868706e2 0x64c0cf82308d0f 0x624324468f8bae) (w 0xe3c33d4187830e 0xdcc273857b0c93 0x140c210868f076e 0x4ec097467b86b2)) (q (w 0x8cc11886330352 0xf9c33d8691880a 0x15941ac85808cf7 0x18ce31981828d27) (w 0x1a5611982310276 0x138c2af84210c91 0x15f2210c4ff0ac2 0xdcc21083590cf6)))) (q (q (q (w 0x1a540fe868f076e 0x9d430f86930d22 0xa34163825b0562 0xba41b8836d059a) (w 0x34007855d0d0e 0x108605480ad0d0a 0xbbc324c2cd06d9 0x185c339825b0cf7)) (q (w 0x47608e80148d0b 0x157434282af00c1 0x17c2342c03f0ba2 0xc2c1b786170aba) (w 0x3dc079868506e2 0x4ec0ea44218842 0x3d2342c2330462 0x82c075468780ba))) (q (q (w 0x140c1ac84fe8d23 0x121c1ac848a8d27 0x1a661b983b68d2f 0xbd4186830f0c81) (w 0x2bc07b802705e2 0xa341b644218842 0x954194864186e2 0xd5c2ab469b849e)) (q (w 0x10842fac5f50ab2 0x1a760bc816a8843 0x20c07b469f88d2 0x17041b646a181ea) (w 0x56c11845c186de 0x9cc1b646a3846a 0xb5420446a586de 0x138c1ad84e48d4f))))) (q (q (q (q (w 0x159c06284a68d53 0x109420b822a8d57 0x1abe15683668d5b 0x1ac620f8413044d) (w 0x107420982fb06c5 0xe4418883f2883b 0xfcc0a183f68d67 0xe9c0c6811a8287)) (q (w 0xffc2be418d832e 0xa3414a8076832f 0xe9e157836e80ef 0x191a30ec3ff0c39) (w 0x109a35ac2810506 0xefc1f446b78862 0xaf415c86468d73 0xc7c18c825a8c8f))) (q (q (w 0x19d618b86748d77 0x1af61c7830307dd 0x3ba35fc1850771 0xefc35f46c180ba) (w 0x1b0e21484f08d7f 0x126a362c20f0461 0x8c2363c33f040a 0x16e427846c983f6)) (q (w 0x1b2e1c785ae8b73 0xed2366c4ef09e2 0x13ba367c3c9072a 0xa417745b98b72) (w 0x7c05d46d185d6 0xdb2369c0a701ee 0x99c17546d585ea 0xbd41b046d78da2)))) (q (q (q (w 0x1b3c1cf825a8db3 0x19fa367c4ed09c2 0xc341b546db861a 0x1b7e15383608dbb) (w 0x96c16582cf0cfd 0x1b3c27084ed073e 0x1b8e13082e08dc3 0xafc272863109c6)) (q (w 0x13d41ea839f04b6 0xadc27084ed0dc2 0x13a41a884ef0d9e 0xa4c1b746e189ce) (w 0x115422346e5851e 0x1b82223c247089a 0x9fc198444d8dca 0x192616586488dcb))) (q (q (w 0x1384276844d04b6 0x138a226c6e10d9e 0xce41b046cf8dbe 0x11341e184090dc3) (w 0x138436b82f506a2 0xd4627884e3054e 0xd8a373c3c30811 0xce41a6849b01fe)) (q (w 0xd4427346e98dce 0x13a418686d686a3 0x1b9a1a8c4e106a2 0x13b421784e90be2) (w 0x1b3c27446eb89c2 0xce41a282f50d52 0x96c1e186e70cfe 0x1bac1a884ed09c2))))))) (q (q (q (q (q (q (w 0x91a1a8c44d09e2 0x9842d742478892 0xdcc35c83b48893 0x13bc1c783d50852) (w 0x2a417945af89e2 0xcac2d786cd04ba 0x13d427086d705ea 0x3f411346b986a2)) (q (w 0x1b5c17a83e88d9f 0x1ae42f88409077e 0x10a427684e1089a 0xd4427a838f07aa) (w 0x1b3235cc4ef09e2 0x18c427182610b5e 0x16be27284f509de 0xe3c1ea842907d1))) (q (q (w 0xefc36a84f50d9b 0x16bc27485f10812 0x1384277844d0d72 0xd46278835109da) (w 0xd822d7c6e1081d 0xd8a2d7c5af0d8e 0xb4c37346b985ea 0xf1422684ed0cfe)) (q (w 0x9841c246d586a2 0xffc06283348dc3 0x1bbe1e483508ddb 0x1bbc1a882d30811) (w 0x87426d4351889a 0x13941c784488de3 0x138427186d709e2 0xdcc36a84f509de)))) (q (q (q (w 0xd461a886ef076a 0x11261b782d306e1 0x3da36ac5f10811 0x1b52377c0f3007e) (w 0x13b4270844d075a 0x19241a843ad86a2 0x1bce14683708c93 0x192416280870ced)) (q (w 0x1702324c35109c2 0xeb4226839d0516 0xd4432482bf04b6 0x35233bc4ed09c2) (w 0xba437780f303ca 0x96c1a382c30c82 0x1bd627684e1057e 0x192415f86f304b5))) (q (q (w 0x1bce27684e106a2 0xbd418685b909e9 0xedc1df86f30b73 0xd4432483ad0dea) (w 0xec436a46778cee 0x8aa1d8c4ed09c2 0x16e41b646f38376 0x19dc1d883b7077e)) (q (w 0xeb41a8844d0c92 0x1bac21484f4875b 0xeb622684f1075a 0xb121bbc24506ed) (w 0xe0c1e842c58486 0x65608b81948763 0x54a163c243058d 0x9041424153822a))))) (q (q (q (q (w 0x99e11f8266850b 0xe4a0c9c1170325 0x45c2eb439386fe 0x16e6111866487a3) (w 0xf022ebc3830cbd 0x43c0a643c186f6 0x5360898374821f 0x1a3a1bac1fd0885)) (q (w 0x10bc3574443822e 0x170612085c08c93 0x6da0c6c37b0319 0xd4c172437b843a) (w 0x8e611c86b486a7 0x191a32fc43306c5 0x10ac35e423b8476 0x19961f284268c8f))) (q (q (w 0x46a000c43b0001 0x1154220411b887a 0x91e22582468877 0x52000c4450001) (w 0x46400a41218242 0x45608a80148233 0x5208bc1170029 0x134400a411f823e)) (q (w 0x110626a8014887b 0x52222c4d30029 0x135c00a444b8932 0x5622d801488ab) (w 0x4ba003c007025d 0x44097400d801a 0x4be262812e8023 0x5361bc823d0299)))) (q (q (q (w 0x4ba08cc2450231 0x152c21e412f8a8e 0x10f62a8844086f3 0x112a220c54d0889) (w 0x155422a44458946 0x5623280148897 0x63222ac3d90b7d 0xd5c30e418d8222)) (q (w 0x12661ea864688b7 0x99a262c21d09b1 0x1c08b44d1804e 0xf8c21344d3801a) (w 0x32c07344d589b2 0xb3c1de44d783f6 0xd642734547876e 0xa407b45bf89c6))) (q (q (w 0xec0724029804e 0x8ca30ec0c901ea 0x23416246478416 0x1fc0d580948cef) (w 0x6ae07980e501d2 0x12e2347c347074d 0x1abe0068011000e 0x1ad60c282b70771)) (q (w 0x1a6235ec25f0475 0x7f42074699830a 0x138427685ee8dd7 0x154131829e8bdf) (w 0x7140e586ae80ab 0x131426d426389da 0x1bd60628332898b 0xdb237bc3fb084d)))))) (q (q (q (q (q (w 0xdd411846f98bde 0x13bc1e986e28df7 0x13cc15d82f509c6 0x96c18284e5075a) (w 0x1be427a84e109da 0x13bc0e085d48dfb 0x97e12f82388bab 0x3da371c2bb0dc5)) (q (w 0xff421346ff80be 0x1bf637e84e68e03 0x1bf41b683050d51 0x17bc27084ed04b6) (w 0x1aa604c80f68bdf 0x8d4118815b0305 0x17bc18b86f88dfb 0x17be27084ed04b6))) (q (q (w 0x39237cc1ad0761 0x252059c0f30166 0x1c0e07580e90102 0x103a382c02705e5) (w 0x1aba37cc4090df2 0x41432f46af89da 0xce4363840e8e0f 0xcc414c83608d8f)) (q (w 0x2a4177470985c2 0xd2c1a6825a8e17 0x194e329822a8e1b 0x1362268c4d101ed) (w 0xb4c353470f87b2 0x11f2388c6f90d4f 0x21c16347138216 0xcca043c2f105d6)))) (q (q (q (w 0xbc238ac0c3056e 0x1c3c21347178152 0xe4150471989ea 0x6411c8435066a) (w 0x113c0a682e50716 0xd841528247087e 0x98438482b9057a 0x66c1e0401989de)) (q (w 0xafc1da403987de 0xe41f4419b8792 0xb8419685a88073 0xa861e583b68473) (w 0x7b2152c2a706cd 0xcbc1b042b983fa 0xa9c277826105c2 0xaf6273841b09e2))) (q (q (w 0x1c62196c41b05c1 0xaf631884e5057a 0x7b4197c19f0329 0xf060df84988717) (w 0xcec12384530071 0xe61c78361067a 0xa6c0a68281088d 0x91e12e82a70d96)) (q (w 0xa9c1ff85af09b5 0x2a412382f08677 0xc0417f830308fa 0x1134277833b05ea) (w 0xaf427884df09d6 0x139c1fd84f309ea 0xbd438b43018e32 0xbfc123830308fa))))) (q (q (q (q (w 0xc0413484ef0072 0x137c27584f1054e 0xfec15e841b09ea 0x7b201cc71909ce) (w 0x302123c151019e 0xaf611880bf0c4e 0xbfe128826b010d 0x13cc1e986f709cd)) (q (w 0x404329430189ea 0xcee22e84dd0b4e 0x60c1d086690815 0x8cc11881b90276) (w 0x13bc1c7833b03fa 0x1a941a4849b0562 0x13c219dc4f1075a 0x6e41f7433d8baa))) (q (q (w 0xcf426e81fd0462 0xc7c23e84ef071e 0x136c19d837105ea 0x139c27a842707fe) (w 0xe42748301075a 0xe627a870f09e2 0x2fc060807f012d 0xc0610186ae8183)) (q (w 0xd9219dc5b90455 0xf6c213433d854e 0x13c07a43e989de 0xc44183825a886b) (w 0xc8c18d825a887f 0x11360e68234888f 0x113e169828d0b55 0xfe2229c1a50d5d)))) (q (q (q (w 0x80c20745a9839a 0x2240ca45ab8742 0x103a044c1e903da 0x13722d7c3a10426) (w 0xfec1f445d58e26 0x17ba1f4c4f309ce 0x1362313c25104aa 0x1aba318c47d013a)) (q (w 0xe7c1d085ef0722 0x194e1ed86e28bdf 0x19a627783e309b1 0x62365c10b0cbd) (w 0x137c275835104d2 0xadc1f483a5096e 0x19a417a84e90e12 0xf1c0c783b88033))) (q (q (w 0xe7c374847c84d3 0x13b4270843f062a 0xfa401c82f509d2 0x13a411c801888fb) (w 0x19a4277826105ea 0x18c200cc47d09ca 0xd4c15b83510646 0x13c211cc2f5065a)) (q (w 0x13bc13082390032 0xfa401c866909d2 0x66273847d09ca 0x1abc13181c70ba9) (w 0x102c102834e8473 0xd92196c3c30dce 0x94419683a10472 0xffc26d867f049e)))))))) (q (q (q (q (q (q (q (w 0x50c27484ed09ce 0xa9c21383c307ee 0xfa400c866909d2 0x69418042398072) (w 0x8e611c84f08603 0x1b9c206816308a5 0x50c1fb82390672 0xe41f480190786)) (q (w 0xed433b83b68033 0xd4613583708473 0xeda229c4d509dd 0x17bc23ec19d072a) (w 0xffc26d83010816 0x139c0a183f708a6 0xeb418e83c307e6 0x6600c803907d2))) (q (q (w 0x19fa01cc13f0725 0x102a180c251079a 0x9d41f943e98742 0xab4081836488a7) (w 0x96c1cf86f8896f 0x136e128834e89ab 0x19ba275c1cd0461 0x5f41ba45d58516)) (q (w 0x17be0fe82310466 0xb1a318c2c305dd 0xaec17146698596 0x19de2db87168cdf) (w 0x1352371c0c701e1 0x6427144d58be2 0x1ba61e783f68033 0x13c216cc2d904b5)))) (q (q (q (w 0x116a37bc4e9085e 0xc742f8445b818a 0x138437cc37106de 0x194c277470989da) (w 0x1c3e2f8836c89df 0x13d2389c3cb0819 0x1bdc38486c38d86 0x13bc27947098032)) (q (w 0x10a427a830d09ca 0xbd413983ad09e2 0xf0c22944ef8032 0x13bc1b64453875a) (w 0x1bdc38484e709c6 0x1b941ce44f58032 0x13cc15d841306ee 0x98c119815709ce))) (q (q (w 0xfe42728401080a 0x17c413a82ff07e6 0x137422984f50672 0x13b427084f10862) (w 0x6437b870909de 0x6436184e709c6 0x10060af840a8033 0x17fa0d6c1ad07e9)) (q (w 0x51c0b44453818e 0x13b618782f089c7 0x114a277c1c10a21 0x5dc11444538192) (w 0xd1c1a1825a89eb 0x1b961ed87008d87 0x1424008800d0bfd 0xb2c1da46f7800e))))) (q (q (q (q (w 0x32c07a470185aa 0x1c5e0c781e88e13 0x17fa38cc3390819 0x1bda38dc0d301a2) (w 0x72411a46f78a12 0x8c238fc17f0e3b 0x5f432347218386 0x1c8e0c881ea8c8f)) (q (w 0x3aa392c2070461 0x19ba393c0e90102 0x72437b466f87ba 0xc5424647298386) (w 0xe1a395c1bb0c06 0x7042e3472d871a 0x21401281168e5f 0x105c0dd82268e63))) (q (q (w 0xbc2399c1f5084a 0x2bc26746698cd2 0x1cde04281168e6b 0xef41da81a30325) (w 0x9b613682668347 0x133239cc2f305de 0x122a39dc0af015a 0x2bc07b473d8216)) (q (w 0x1cce07e87328e7f 0x1ab2395c72b0a09 0x8c2356c175020e 0x3ca3a0c1830276) (w 0x2b423d4743815a 0xa4c1a747458912 0x11823a3c40d0816 0x18bc2cb474982f2)))) (q (q (q (w 0x1d360bb86f28e97 0x5aa3a7c1350711 0x9c136475180ae 0x5a2136c2f305de) (w 0x2c058475382ee 0x4d42c247558006 0x28c05384cc8eaf 0x5aa3adc0f70eb3)) (q (w 0x27421b475d809e 0x1d7e06480f4886f 0x67c1ce81e10325 0xe7c204840b0516) (w 0x90c21f8238833f 0xedc1da808d033e 0x7420f0c7010786 0x7f411c832d061e))) (q (q (w 0xe043a581930816 0x1c040f0812d024e 0xed4046819f07ce 0x102a0cfc3c3076e) (w 0xdfc26983a10406 0x50c1f983d1033a 0x90c046819f07ee 0x67e1e183b7076a)) (q (w 0x16ec0f0c61909f1 0xa9621782a48b77 0x6da30cc7570a09 0x32c079474b813a) (w 0x34003843c8eaf 0x1c25f47618b26 0x1aba3b1c51f001a 0x7243b2c6f70442)))))) (q (q (q (q (q (w 0x1c26647678386 0x8843784769801a 0x1dae10f84d88de3 0xcd225ec6f1097a) (w 0x12f23b6c425083e 0x12f63b3823303f2 0x1d8a3b3c33f0a05 0x8743b547638022)) (q (w 0x7c18f80ba843b 0x189c07b83ad012e 0x1b1c25b4627814e 0x7a40ca862709d2) (w 0x32c27384b90936 0x109420c81ed01a6 0x5f422e860d09e2 0x1176357815702be))) (q (q (w 0xbcc1c786e10a01 0xe741b983b30a16 0x103a211c42304fe 0x9c21144b78672) (w 0x13fc110876d01ee 0x29c0f48195096e 0x7b4061871b0a06 0x55c0af850d0c1a)) (q (w 0x117411087290a22 0x12f4116821d0c0e 0x108e0e481cd0386 0x1c00680110981) (w 0x34407c445d8a66 0x34c26044b78146 0x181e07984bd81a2 0x14b2211c4230b75)))) (q (q (q (w 0x7a2313c53504c2 0x80c04446c7834a 0x1dae16682c48dc3 0x1b1a1d8c6610761) (w 0xab42b04661833a 0x34426746c78552 0x14da3b6c51d01a6 0x107c19944998932)) (q (w 0xc0c245476f884a 0xaac14f43038b02 0x131410f84f68ee3 0x31c3a1421f8de2) (w 0xdbc14880ea8ee7 0xb0c39c4775868e 0x1d0e06887428eef 0x1de60e281cb000d))) (q (q (w 0x1dee22e821b0d5d 0x98a3bec1e301e5 0x72c0e286f70442 0xece1d9819e8eff) (w 0xbc416582c703d2 0x2bc07b802705e6 0x88425c42f38e86 0x7b406982f30e36)) (q (w 0x7e43a1823302ae 0xbce2dd821f0efe 0x139e27382210a05 0x1dfe25c82210bfd) (w 0x1e0627482210a09 0x2bc07b805f0c65 0x1040f646338276 0x1dfa3c1c0d301ea))))) (q (q (q (q (w 0x7f411987830c66 0x1d0c17985bb0846 0x6740f3421f843e 0x13cc110850e83cf) (w 0xadc15d83bb05e7 0x143411084f08c67 0x140411084e48eff 0x1dbc1cd86328f0b)) (q (w 0x139c06187850e32 0x1c6615d876e8c67 0x6a4321863303d1 0x7aa319c21f033a) (w 0x1002398c0f50e62 0x4ec0ea86af0786 0x7562dd84230466 0x8cc09d81570d5d))) (q (q (w 0x20c0ea819503d2 0x87c3aa85bb0e62 0x100627084230c66 0xa7a211c3c30815) (w 0x109413082ab00ae 0x1dfc110850b09fe 0x4ec37b817d08be 0x18cc20082210466)) (q (w 0x100610f87850b76 0x98421287710a19 0x117c10f87850a16 0x3dc027805f09fe) (w 0x16ec0fe871b0802 0x3cc0fe84008c67 0x18ce2dd86330d5f 0x7543aac1290305)))) (q (q (q (w 0x8cc07b813b00be 0x34c25c81fd0802 0x18cc11085bb01a2 0x75438c84f283ab) (w 0x884061821f0f0a 0x175a10fc63309ce 0xdb40ea82630352 0x1e040fe85f3081a)) (q (w 0x126c10f8339067e 0x8842dd80cb09ce 0x1abc2dd41d58c66 0x1e0c39841d583aa) (w 0x8c40fe85ba843f 0x117a0eac1d50b76 0x193405c426380ae 0x1006053802d017e))) (q (q (w 0x8ea24dc1f70461 0x2e211dc2830502 0xa540254281827a 0xd4a25cc0e301ce) (w 0x72c11a42fb85f6 0x1c8c04583b886a7 0xabc158825a89cf 0x18ce1d783768baf)) (q (w 0x8ba326c0310175 0xffc37a46af83fa 0x1c660e586ae8deb 0xb620d9c09d0365) (w 0xdc4320836d04ea 0xbac13786d685b3 0x140410c852c8e47 0x5f40bf86f68e63))))))) (q (q (q (q (q (q (w 0x1dc633983708edf 0x17fa3bfc5d70305 0xc9a3c0c0a3014e 0x19123c3c24f04aa) (w 0x9042ea44218842 0x134e00884d28bab 0x1bfa337c3570cdd 0x9cc17f4789814e)) (q (w 0x194e1ac865285ff 0xa92395c2230e55 0x10bc19e42a586aa 0xc0612c8300867b) (w 0xb623a6c2190e99 0x49420042d986fe 0x1a36001868c8803 0xcda3c5c42f084d))) (q (q (w 0x86c0b4433786ae 0x86610c86f286af 0x171a1b3c42b06cd 0x4bc26946f38436) (w 0xcf61aa833c89a7 0x1d32273c19109cd 0x14200474d8862 0xd561aa878a8803)) (q (w 0x1d8a379c4310de5 0x9438247638a3e 0x24406384b88e0b 0x18e2048c00b040e) (w 0x18e607c84b98006 0x156a3c6c0ff0941 0xcda3c7c46d0556 0x4422543378576)))) (q (q (q (w 0x112e2cb8007001a 0x7aa3c8c2970099 0xd1c33947938106 0x3400881188f2b) (w 0x158a3cbc37d000e 0xe723ccc4750556 0x1e7613f879b86ee 0xaf23cfc3b10815)) (q (w 0x4f611a836d027a 0x12023d0c20103d5 0xdc23d1c21d03aa 0x2bc3a247a5861a) (w 0x4423d47a785be 0x123c003848f001a 0x4400381148f53 0x157c09a84fe8f57))) (q (q (w 0x77e10e81de8f5b 0xfd2262c4c50031 0x88427b47af8786 0xff431a47b1843a) (w 0x1ece0fe81e88c6b 0x158a3dac1fd0815 0xf8c2cd47b780ae 0x4d41f183888f73)) (q (w 0x133c19f84cc8713 0x1c26747bb888a 0x115a3dec00d0022 0x6c23dfc10301fe) (w 0x6c23e0c21d07be 0x3400a41b1843a 0x1ef62c187bc8f87 0x34008800706f1))))) (q (q (q (q (w 0x443b0458d8b1a 0x144409a859c8ec3 0x77610e81dc8f8b 0x11541c383bf0d31) (w 0x63c15043eb87d6 0x1f1e09d87bc8d33 0x6da3e4c02501e5 0xaec1d541898312)) (q (w 0x1f2e10e84268757 0x1f361ef83e50ae5 0xc841fb82d907f1 0x9dc037803485b3) (w 0xe0c1bf83f280df 0x199c2d3853686ff 0x60609d81808b4f 0x199e218842d0b41))) (q (q (w 0x8ca3e7c2d50651 0x98414f47d182fa 0x3d406485e28fa7 0x87e10f80f28fab) (w 0x3342f147d78196 0x1f66063860a819b 0x1f5a3edc0c90d0d 0xd0c2eb47dd83f6)) (q (w 0x1f7e1b8834386da 0xb123f0c68f0d76 0x1b8a2a3c3bd0a8e 0x7141fb46e38146) (w 0x1aac0ee47e3878e 0x1c960e287248fcb 0x38a3f3c0850cf1 0xffc2b347e982ba)))) (q (q (q (w 0x1fb6218822a8fd7 0x18460dc86110c01 0x175a31ac21d0c69 0x1fbe1b6836f0632) (w 0x8c23f8c3c30819 0x83421c47f3838a 0x1fde1d084228feb 0x61a3fcc1770ae1)) (q (w 0x5240a581330262 0x4ce09a87508263 0xdbc1b883470ce9 0x1fee09a8454868f) (w 0x10e23fac2090fe9 0x7140e587f50fee 0x1cb639687ae8feb 0x8741f1878b0ae1))) (q (q (w 0x15a432285010a32 0xf24206478b8ade 0x14643f5878a8fef 0x8743fc82248f17) (w 0x1fe40b347fd885a 0x1ff409a821d03b2 0x8920ecc13508aa 0x7642b747fd843a)) (q (w 0x14b427285750c02 0x15ba0ecc5190a02 0x10a42b84601826a 0x1ffc21087ca8fff) (w 0x76428c85cb0aea 0x1fc41a484a683b3 0x12223ffc1f303ea 0x14b428081bb0c22)))))) (q (q (q (q (q (w 0x1be413a85f08c23 0x200e21885709003 0x1ffc30887fd8ffa 0x7643c587f90a32) (w 0x252308c4e50a5a 0xa3c3938411079e 0xc8418b87750522 0xd241a3836d0cea)) (q (w 0x15b40f981f5094e 0x1fe43fe47278a7e 0x1f923fcc72709ca 0x1224190836d0692) (w 0x62c39387f90376 0x146429686110ae6 0x18460ec878b0a02 0xc7436ac39f0da9))) (q (q (w 0xf0c3fa860f0cea 0x7643c5853f0ada 0xfc41b641d98c22 0x1f3430081b08e4f) (w 0x18d20d8c5730a02 0x8c4355860183e6 0x15cc0d881b90d8a 0x140428c861103b2)) (q (w 0x6c628c87eb09ca 0x102a0ecc21d0dc9 0xe228cc1a9034a 0xe630787af04f2) (w 0x1ebc3f882790e19 0xce419e46118c1e 0xd1c33a83428d57 0x19d41b643438d1e)))) (q (q (q (w 0x17c2372c36f055e 0x1b9637c86e50562 0x129a3c5c2b10bb5 0x5d432d47cd8202) (w 0x1fae19e850c8fcb 0x11ca3fac2610b65 0x1b1e3638467054e 0x1fe61f283e10a15)) (q (w 0x11fa3fec1bb0d61 0x120a277c65109de 0x1eaa328c6510cd6 0x193a097c12f001a) (w 0x91c21e464f828e 0x6f42e3424787f6 0x5b6027816c8b8f 0x1ae2335c5930ec1))) (q (q (w 0x6f422f46b98672 0x89c0ba876188ee 0x15c23147ab8452 0xb7404b47ff8a56) (w 0x9843a742dd8102 0x156406284a48e9f 0x201e06281dc900b 0x12ca1abc14706ad)) (q (w 0x33c0664809867e 0x1c00887c2819b 0xe841098422819f 0x171e21685c68f87) (w 0x1612405c3ff0aed 0x43422c480d8b7a 0xf1c1fb480f820a 0xbe41f74811838e))))) (q (q (q (q (w 0x2ea409c433037a 0x1fd240ac2d305b6 0x4c1bc47f587ca 0x17c0774817801e) (w 0x6f42b240ef814e 0x6f4225481989fe 0xf8c280481b8dee 0xcf23fcc7f90ade)) (q (w 0x44222481d867e 0x1b0240fc00d000e 0x4422046c18192 0x1292410c00d000e) (w 0xf1c1fa4823820a 0xfd61fd852e878f 0x142a412c157025d 0x143a413c3df07b6))) (q (q (w 0x1e5a3dcc8270f72 0x1c82414c20d0412 0x4943aa482b8412 0x1d263a485228eab) (w 0x20b62b0817908cd 0x1ec60ea87b10989 0x1492417c1f90fa1 0x15fa418c3fb07fe)) (q (w 0x20ce418851b07fa 0x20d624583ff0901 0x20de23f83e30921 0x20e624583fb0929) (w 0x20ee28183ff09ed 0x20823b4c0110ed1 0x9842cc48218b1e 0x1da62bc8768907b)))) (q (q (q (w 0x11a241fc12f0f65 0x33a420c4890212 0x42422c40cf88de 0x207a237c7bf08f2) (w 0x1f423dfc7a901fe 0x5fc1a947d1841a 0x210e19e857c903f 0x1a742ac805708d5)) (q (w 0x129234ec57d08d6 0x12c2422c48701fe 0x7b2423c49301fe 0x3fc25648498196) (w 0x14da3dfc7bf0f52 0xb6c04a484b867a 0x186a426c0e301d2 0xe44193484f89a6))) (q (q (w 0xc9e3d7860f0e02 0x166a380c20b0fd1 0x168a1e9c3d307aa 0xaa423a47e987b6) (w 0x1fa42ce42a98ac6 0x83c1a743d387a6 0xfa610683e88fd3 0x214628b83ff0ab1)) (q (w 0xfa20cbc1970a45 0xec610683a10762 0x54a429c15f0305 0xd5442240438086) (w 0x3520a9c363108e 0x3cc07b8845807e 0x1e413b8036908f 0x15c2b2403780e6))))))))) (q (q (q (q (q (q (q (q (w 0x1edc23a407988ee 0x5960b287908f6f 0xb72037c01f00dd 0x2a43d341af835e) (w 0xd6e1ad87d285bb 0x1e4a1d8c1290761 0x4a40484791810a 0x4f60e4813c8123)) (q (w 0x204a2d8c21b0b61 0xf6421b479387b2 0xeae1fd83aa886f 0x20c2098c1110261) (w 0x86c3f24247848e 0x1f4e11086588f4f 0x8922e3c2210b8d 0x4440c347e58436))) (q (q (w 0x61e1ea83ee8223 0xeaa1f7c4250f61 0x10b43d343ab87ca 0x1d3e1f0874e884b) (w 0x19a23d3c06b0465 0x1162334c705004e 0x20fa382c46b067e 0x18e439c47b189a6)) (q (w 0x15c1ad463984da 0x20fe1fe84609027 0xff4240485588ea 0x11841ff846a90af) (w 0x216e12183b490b3 0xca242ec7db099d 0x1a6c15a83710892 0x1a6e06a80f48893)))) (q (q (q (w 0xd6a42fc2850f35 0x218e02b88618556 0x219623085210a2e 0x219e25780c50af5) (w 0x1ad60ee86b50de9 0x185c2eb86730cf5 0xffc2bd467b855e 0x134c1db48698a42)) (q (w 0xfa420587970702 0x1d8c1fe866a90d7 0x21be1fe852090db 0x149a438c3fd0a45) (w 0xa9c1ad487387fa 0x21de0e086f290eb 0x120243cc10908c5 0x1f5a43dc5130216))) (q (q (w 0xd5c0f8487d840a 0x158c1fd855886af 0x344065844490ff 0x34c06884409103) (w 0x21e643c84829107 0x221625f83ff0999 0xee2443c3ff0a5d 0x221c2894889857e)) (q (w 0x149c1ff8580910f 0x189e313852a9117 0x2236086810b08ad 0x12f406981051101) (w 0x128408184629103 0x14334480f901e 0x1b5612786d48cd3 0x223e2be83590ac1))))) (q (q (q (q (w 0x2222448c35908d5 0xf1436d48898792 0x224e186837e8db7 0x2256121823f05d5) (w 0x146a44bc36f0c89 0x119a44cc51706b2 0xd6425448919122 0xa3c3884359894a)) (q (w 0x96a388c30d0ce6 0xc3418585970aaa 0x3c00986829137 0x40422b489d8012) (w 0x1bfe05786fe913f 0x228622c810708f1 0x19142ae889d0be1 0x41c22c4897912e))) (q (q (w 0x1fec2cc445981fa 0x2b4318489d8a1a 0x227e44f84788c63 0x191444b830b06e1) (w 0x227427848978bea 0x228e277822a89e3 0x4b409381d10c5d 0x2b40578682914b)) (q (w 0x7cc40346838bea 0x163c2a6825a914f 0x90c00981a29153 0x34c34348ab848a) (w 0x22be16686d6915b 0x225c27685d109a1 0x13462fa80a90c8a 0xd6408387db1121)))) (q (q (q (w 0x105c34187330432 0x1084336888f02ee 0x22421acc6930b7e 0x157444b867b0d5a) (w 0x1a5c210866d0376 0x191434985f50b7e 0x34c343889089db 0xd6410c8899020e)) (q (w 0x16fc0bb84ed0d06 0x105c210866d111e 0xd6626886970d26 0x109a20bc459113d) (w 0x194427c442186b2 0x9c01282f0884f 0x15941ea855e804f 0x13e41f1853489a3))) (q (q (w 0x14ac086846689db 0x434297455d8ab6 0xd6437645bf88d6 0x20dc08584ec8beb) (w 0x191639e852e89db 0x1cda336c35906c5 0x41c2364683815e 0xdc2349c88d091a)) (q (w 0xd643e546978562 0x1bb616181928d5b 0x1a7415888af0bad 0x8741b884c5026a) (w 0xd642bd857903ae 0x157c1f184fe8e67 0x1cf604283d08e6f 0x19fa0acc1590085)))))) (q (q (q (q (q (w 0x714376467f86fe 0x22361fb83b5076e 0x223e2cc83e30a19 0x1a060e5868106a5) (w 0xd92448c3e308bd 0xf542cc436586b2 0x226636f857c912f 0x2a4136871501e5)) (q (w 0x1f4a136c3590bba 0x191c2c6471580ae 0x227e2388725103e 0x19da457c19d0461) (w 0x14ba458c5db04d6 0x14da459c581085a 0xd8a310c6210cce 0x19141ac85770606))) (q (q (w 0x68c04283bc8607 0x225c2d0408585de 0xadc2d685d28347 0x14dc27c86f5026a) (w 0xd6429a853b0942 0xd641ff87ca8b5b 0x1f2e2e686210ccf 0x15f4262872f0915)) (q (w 0x17c40eb821d1162 0x22cc1ac83450af2 0x1f2c2c0852f0aee 0x136e12784da8e5f) (w 0xdf41c18193076d 0x1ea44bc70d025a 0x2fc06e86370302 0xd74312842081bb)))) (q (q (q (w 0xffc42188508303 0x87419c85cd0302 0x12aa0c0c72f03ae 0x17c231bc3590dea) (w 0x1b5c15b86370bee 0x16b2397c1d70672 0x13142e686f51142 0x175c12781d71162)) (q (w 0xbac15b825304a2 0x136c1ac837104d6 0x16b60c083390e5e 0x16b41a4880d0b15) (w 0x16b61ac83ff043a 0x12a42eb810108d5 0x15dc1a0834906e2 0x18842d685790a5e))) (q (q (w 0x41425445ad8302 0x18842e686670a5e 0x225a397c5ad0302 0x37405d48978c62) (w 0x16fc05480310ba2 0x1cbc44b87cb0c8a 0x3760c081d70b5a 0x20020c0c2750df1)) (q (w 0x16b61e183f306fe 0x67c0e883950a31 0x16b426d867e8b7f 0x1fb42c345ad8786) (w 0x10cc29b45d18a62 0x21e42984645885e 0x19dc2df472f8d26 0x16b41a6870d04de))))) (q (q (q (q (w 0xfcc0a1837f0c1e 0xeda06ec0dd0786 0x4b41be862d0dda 0x10a42b045ad8be2) (w 0x10a42be45bf8aca 0x35c05d462d8b02 0x2a433b80f304e2 0x9c6386834d0d0a)) (q (w 0xd142d6838304b5 0x16f425a45ad8682 0xffc19986f510ce 0x140a199c359043a) (w 0x1bd425846778e66 0x1bd425a46ed86b2 0x19dc19986ed0852 0xdc413582eb056e))) (q (q (w 0xd640eb85ad0672 0x167421485988667 0x199e31186668cef 0x211c054868d0e75) (w 0x140c2bd81350d3a 0xd3c14682950cce 0x173436b82c3059a 0x131410e833309b6)) (q (w 0xcce1ac81d701ba 0x4b4093838310d5 0x4643ed868a8ccf 0x214107863104e2) (w 0x83c33381d70da2 0xa82042c0dd0666 0x9c42218519072a 0xb0c10786670d8a)))) (q (q (q (w 0x75c06e8333010a 0x10a41558476810b 0x7141f487968543 0xf0c3078143111a) (w 0x2160eb80dd010a 0x14aa06ec30b0be1 0x16dc18143339046 0x372181c5790aee)) (q (w 0x41425845f78bee 0xd8c19983550a6e 0x1afc0ee433386b2 0x3140fa82b70d9a) (w 0x12ac2c386370b0a 0xd8e1ff858b0a62 0xccc0d186df09a1 0x87419c83ff06c6))) (q (q (w 0x75c2fb862105ea 0x12a20d1c359010a 0x68c29785770e0e 0xbd40eb83390bee) (w 0xc0a0d1c359010a 0x68c1a4834d0f96 0x68e04283390c42 0x2032181c30b0b59)) (q (w 0x188c2c583ff043a 0xd640eb80850606 0xcac1ff826c8607 0x214169833909b6) (w 0x1462136c30306ba 0x1b1434283cb08fa 0x199c2db8303841e 0x214136834d041e))))))) (q (q (q (q (q (q (w 0x10ac44c41a38346 0x15642c080dd0aee 0xbd419c81a30af2 0x1ad20d1c359010a) (w 0x1ad4252426d818a 0xd8e1ac83ff100a 0x9b61ac83ff04d9 0x127223ec3c30956)) (q (w 0x12bc258835507c6 0xffc10e836304da 0x7cc1e1830d08fa 0x12a407f884284db) (w 0x9b42ac85770916 0xc3416983390e8e 0x2140d183150786 0x83c365853284db))) (q (q (w 0x1c342c1848f0c12 0xc3418a831104da 0xce404282f50346 0x2160eb88ab06b2) (w 0x40423d88ad08ad 0x1a1c22c41a381fa 0x68c23c844501a6 0x3dc02f84168347)) (q (w 0x68e3a181a3015e 0x18e407982c31089 0x86c27a426d81ee 0x11c409a845e86c7) (w 0xcc61ac8330888b 0x1f9222cc0cb0bbd 0x1cac2e8447d89de 0x42c3a644d18a62)))) (q (q (q (w 0x14ac2b084ff090e 0xb4c36b44f58ab6 0x6f41f545ad859a 0x17463a4871487d7) (w 0x17de2cc81350a19 0x148a2e2c5c50739 0xe3c1f54631867a 0x6041f946378a46)) (q (w 0x15c3a4816a8303 0x1314042851708c2 0x1bc4290813506b2 0x17c406e8697098a) (w 0xd6404284f70a3e 0x127c08286b88c73 0x18da333c3590a3a 0x10ac1ec84c5026a))) (q (q (w 0x21429085130a4e 0x18e428e84f706b2 0x50403d4637810a 0x1f441048763046a) (w 0x1a360b787490466 0x3fc240875d0bb9 0x4d4291868d067a 0x1314378828d052a)) (q (w 0x145c19c85ad069e 0x148424f84db0a3a 0x18e427b8359010a 0x9c2240c637010a) (w 0x1b1418181c30626 0x21428f820f0e1a 0x19fa138c6370902 0x144c1e184db0cce))))) (q (q (q (q (w 0x21ec31843038bd6 0x1acc3cb860f038e 0xd3438687c3087e 0x147428f83390606) (w 0x19fa0e3c19f0786 0xf0c19c84db0db2 0x147429182a7085e 0x714435430386b2)) (q (w 0x83c35986110903 0xf0c0e383030e1a 0x147c28b863904e2 0x1eb41f541c7810a) (w 0x13fc2b0855f071e 0x18842e6852b0aca 0x5dc40d822a84e3 0x22a409681270256))) (q (q (w 0xc0e1a083450be2 0x4ce2cc813308e5 0x22c434b86510675 0xc0c18582530c42) (w 0xd6400c8621068a 0x118c2d387508607 0x37409a86970677 0xc0c29985350be2)) (q (w 0xc0e1ac801904e2 0x5dc28488b11145 0x142427c850d0be2 0x6431083450606) (w 0x177c247430386b2 0x18241db80fd03c6 0xfae1be8383095a 0xfac2f888b10345)))) (q (q (q (w 0x4d419d43eb868a 0x3741b885d709f2 0xc0c1f585330a6a 0x71c1a0801904e2) (w 0x1582138c5bb06b2 0x1da181c8190de6 0xbc41338023004e 0xccc0c683ec8047)) (q (w 0x26403e802305ea 0x5cc0b8889d036a 0x4d432d816f0b4e 0x16842cc8587037a) (w 0x8e31285cd0672 0x8c2e3833d0b15 0xc0c26d80850672 0x8c3f585048047))) (q (q (w 0x16b41a780190606 0xd6413884db0672 0x12c408285868047 0x1e243b680f280ef) (w 0x404246846d0152 0x127203ec4ab01fa 0x1774027816b026a 0x41408584af08f2)) (q (w 0x6403b817700fa 0xd6413880850046 0x14ac19c884a8047 0x1e24303407d8a62) (w 0x40c24184630152 0x1284298807d01fe 0x16ec13881c70046 0x1a52011c1c710fa)))))) (q (q (q (q (q (w 0x1ed203ec24f1162 0xe6c1ca87b3075e 0x37434b807c82e3 0x8c0fe86090be2) (w 0x7f4342407d838e 0xe740a781fd0df6 0x66c1a782930516 0x71c0b8869900fa)) (q (w 0x71c01187dd0046 0x1f609d80388047 0x17c20b8c797109d 0xdf41e1830d0302) (w 0x13420b9c023033e 0x212a0c0c5310d26 0x169c0c0846f0cbe 0x6061ac82f509ea))) (q (q (w 0xa3419c814500f6 0x60400c418d852a 0x50403d83590b76 0xce403e818d0f5e) (w 0xa5414685bb0032 0x1e5c0a18315069e 0x16b43a382010406 0x67c0e3817309b6)) (q (w 0x5ce1ac80230786 0x10fc30781430901 0x7f43da86090526 0x8c1e181c702e6) (w 0xe64330879682e7 0x1844359819f0742 0x814304870d0786 0xd341a58349065a)))) (q (q (q (w 0x8e0e3802302e6 0x14a440b87fb09c1 0x2400780130bfe 0x91412183bd030a) (w 0xc3c34241738aaa 0xcac05a86c88303 0x225430b8181069e 0x5cc125824d0492)) (q (w 0x1a641da84050786 0x8c12282430a2a 0xd641704023810a 0x2d61ac8334810b) (w 0xb920b9c35906c1 0xd64173418186b2 0x66e1ac82e2831b 0xa7a0e3c3590539))) (q (q (w 0xd6414d424d86b2 0x9c61ac865e84cf 0x1992149c3590c91 0xd6402a429b86b2) (w 0x7661ac81d880ab 0xd9a00cc3590031 0xd64383429d86b2 0xb861ac84c4853f)) (q (w 0x16f2171c3590d6d 0xd640a942e586b2 0xb9e217859e82a7 0x216a181c13b0cd5) (w 0x10540cd432b848a 0xcd604e81808667 0x6021acc4150301 0xc34175436184c2))))) (q (q (q (q (w 0x96012866885d7 0xd8a1b3c25d0499 0x2b421e43eb83e6 0xfb63af80f7015e) (w 0x10f2167c2cf058d 0x55c18144058cd2 0x12060dc85b08607 0x1e2407980c70879)) (q (w 0x17421e44a18d82 0x128423a44c580be 0x125408284b3021a 0x1f6c21e44a18216) (w 0x11d425080a3014e 0x41408684950966 0xbe40b944a18216 0x73436241738856))) (q (q (w 0x3a20b9c1730b46 0x15cc0b98339041e 0x42415484950152 0x1d7c06484750076) (w 0x3a625085390fb6 0x5ce05380a30879 0x158a154c1a90819 0x20cc2cf87b906aa)) (q (w 0x3d40658525043a 0x12540848475098a 0x38a21ec0e902e6 0x20c07a820f0f4e) (w 0x42423a843d00fe 0x14e40748173092a 0x10bc210407f8942 0x20c4292821d0b3e)))) (q (q (q (w 0x17407a857f01a6 0x40c24a847502e6 0x1ee403f84b301fe 0x7240e1866a80ff) (w 0x3a603f80f28107 0x7342d1842b0841 0x1494419821d0d8a 0x167a215c7b90196)) (q (w 0x1494419821d06aa 0x11d4262856301a2 0x3dc21584b30206 0x128429c87b901d2) (w 0x131407b40e980fe 0x11d425980f3018e 0x3a424a810901fe 0x8b4071407f80fe))) (q (q (w 0x36c03a406b80d6 0x38e1a4836e81b7 0x1012074c07f0b12 0x6ac06380c901da) (w 0xfb433983050522 0x3a4227807f0b12 0xa6a116c5930aa2 0xb5c26b850f1066)) (q (w 0x113c2d183290852 0x3a413985930aa2 0x17a21f6c22d0ae6 0xa440d580c7012a) (w 0x16243928675062e 0x1544074844f00fe 0x135c29240c78b26 0xca41f682d7043a)))))))) (q (q (q (q (q (q (q (w 0x113c139822d018e 0x167c2a8859301d2 0x1fc1a48588818f 0x1fc2c480c706da) (w 0x143c179829a818f 0xdbc06e80e98ae6 0x16242a8859306e2 0xc14074422d80fe)) (q (w 0x8b42eb834106da 0x1fc2c485510b26 0x31c25980fb08ea 0x7f441940e9892a) (w 0xd041b682d5081a 0x16242a885930bae 0x12cc07d847500fe 0x1d2116c0c7092a))) (q (q (w 0x136068804d098a 0x20cc0fe821f0f06 0xdbc2f8834504f6 0x1f44074822d06e2) (w 0x1fc2c485510b26 0x31c25980fb08ea 0x1b942d140e9892a 0x16242a885930852)) (q (w 0x3ec23a80e900fe 0x167c24a80c70966 0x77c098816a818f 0x153c2c887b703ba) (w 0xdb431580ba81d3 0x31c0e683b08263 0x34c309422d8d46 0x5fc07484f28653)))) (q (q (q (w 0x1494419866b018a 0x7f410484b30afe 0x7cc11a816f0d8a 0x143c11680830462) (w 0x1e6a041c0c705e6 0x1a5c23a40c7851e 0x17c4259831f0202 0x16242a885930692)) (q (w 0x3a6041853900fe 0x16242a885930fdd 0x2ca116c0e900fe 0x11d408084b30522) (w 0x15442c986bb045a 0x1fc2c480e906da 0x16241b780830a72 0x1082059c0e900fe))) (q (q (w 0xdb419085a3085a 0x3a403f85890f72 0x32c292821d1066 0x11d408084b30166) (w 0x2ce0418539045a 0x167a074c21b09e5 0xb8c2cf422d82ee 0x20c29c80e90f72)) (q (w 0x3f41a484b281d3 0x20c29c80b3092a 0x20ca171c07f0b12 0xb54074840d040a) (w 0x1f7c171836f0bae 0x41c07e84750966 0x20c29c80b3092a 0x15442c9807f0b12))))) (q (q (q (q (w 0x8142a887d68107 0xd9c17640b39066 0x1494331853881d3 0x2022171c21d0436) (w 0x1ee421082710166 0xb4c171843105ea 0x1fe03f857f05aa 0x12540f981c10449)) (q (w 0xc5c18c840d0b46 0x10c40bb807f0b12 0x167c16a82d305c6 0x2ce15581c680ff) (w 0x1032171c3fb0841 0x58403d42ed834a 0xa2c142431982b6 0x161c2188530850b))) (q (q (w 0x10c429c43678c8a 0x198404443ed8b3e 0x188418e8366880b 0x14cc294825a8857) (w 0x15f2216c8a90862 0x14b221ec52f0862 0x62c40344a19006 0x120c04e84f8898b)) (q (w 0x109e277842689a3 0x135e29a84310b31 0x1582270c5d706dd 0x135a277c52b0862) (w 0x1b9c1f6843d0ca6 0xc3425082f5073e 0x188418b842d068a 0xfb627783670856)))) (q (q (q (w 0x62215c34906d9 0x93620c824d0ffe 0x21c231825d0556 0x17c41a080230d2e) (w 0x14a4299836707da 0xd9c1f6836d0a6e 0x974313824c84bb 0x93629b84630556)) (q (w 0x93412ec6970e1d 0xfb41b385330a52 0x10b604b80ba849b 0x642dc81330a19) (w 0x163c2a6825d0832 0xfb41b3824d0862 0x93644a853e8267 0x12aa099c13309dd))) (q (q (w 0x4cc298851d0cba 0x11bc349853086cf 0x8741fe842087db 0xf3c33083f6887b) (w 0x43c0b480188943 0x55409c811b0876 0x8ac03380690332 0x4cc264856b0452)) (q (w 0x6c415581d70a5a 0x1f4c2b740678506 0x122406584e50bc2 0x19c0808107094e) (w 0x14b2033c1b10a5a 0x43e0fb81ff0f9a 0x3ec29687210911 0x18342f1411b8202)))))) (q (q (q (q (q (w 0x178a09cc7890fb6 0x6c43068789115a 0x4e424441558912 0x55209cc5690216) (w 0x17c03a415581fa 0x3440b2827b0bc6 0x1e843c1844f0be2 0x15b4205825d081a)) (q (w 0x7dc11881a9033a 0x1aa0ccc53f0362 0x1a240cc87090196 0x6c40fb8231034e) (w 0x129c065864280d7 0x1224035856901fe 0x6c40fb82310386 0x5fc0fe823280d7))) (q (q (w 0x6c4417806b0872 0x1ac0aa852c80d7 0x13940f9847c82ab 0x19d40bb85e30f22) (w 0x1a3c3ef84e500be 0x1f8438486870eae 0x4cc2b8856d0a7e 0x129c035852d0362)) (q (w 0x129c0d880cb02aa 0x554253813902aa 0x1ae03581b10a5a 0x40c25386e30fa9) (w 0x1ac2b4884108d2 0x5560fd81ec8273 0x178c01f80410362 0x40c25387d90272)))) (q (q (q (w 0x2104234810d0a5a 0x6c209cc06b0ad2 0x66605380f30196 0x40c42084a70272) (w 0x4e603584690ad2 0x1aec0af83450dd5 0x1c840e481310872 0x15b429f82330462)) (q (w 0x100209cc1b10272 0x43c0fc84390392 0x3cc00f81b10272 0x40429680a701ee) (w 0x1ac2348199094e 0x32c3e48708821f 0x3ec25381b10273 0x1ac234810f0912))) (q (q (w 0x3ec42484a6821f 0x7340e28489104a 0x6c403584690ada 0x66611982310276) (w 0x18342f180d303d9 0x1a1441281b1021e 0x8cc118813b0ada 0x24405841998332)) (q (w 0x46c25380cd01e6 0x11a411881990386 0x7f40d8810f00d6 0x19c05940918362) (w 0x155c0ba85710ace 0x1c2402784e50e62 0x6c42968101094e 0x19e03584690122))))) (q (q (q (q (w 0x1ae1f881a903a5 0x24612882730859 0xd92058c1a50359 0x7141e340b3855a) (w 0x7dc0fc8438819b 0x2ce21780b2821f 0x8c208dc08b0589 0x132c07a410f821e)) (q (w 0x43a0ccc4b70f12 0x1bca087c23502fe 0x15c2ab41ad80ce 0x139408781f988d2) (w 0x66410c848883ff 0x14b40bb81f900ce 0x6c402781ff0266 0x1f4a0ccc4e50a02))) (q (q (w 0x1394280852d02ee 0x1a7c0cc81b1021e 0x1e1428081350332 0xb8c2b3410f89ca) (w 0x43e087856e8333 0x7e63f7878b0be1 0x43c0dc81ad09c9 0x18cc142839c835b)) (q (w 0x55c0af87b30f6a 0xdd411985f30f06 0x6b429681fd021e 0xe641db41ff8362) (w 0x67428c86610352 0x8660d881fd0d0a 0x10a410c81990ae5 0x43c3c287f90aea)))) (q (q (q (w 0x6660d6852d03fe 0x55c0af84230809 0x71421c823303ff 0x14b40fe81990396) (w 0x43e08781b1035a 0x15c20ccc5190f3d 0x30c05a410f821e 0xee4273876a835b)) (q (w 0xb3408d42198cc6 0x8740ea84f68237 0xa0e1fa853883ab 0x2092155c427044d) (w 0xab611982310276 0x3ca162c45301e5 0xa6405a42cd8f02 0xc742b8862d06b2))) (q (q (w 0xbd419c84130616 0x163c2a680dc8533 0xa6404e850c86b3 0x124c1ac85710ac2) (w 0x15341b785f1063e 0xa6615183710b1e 0x31429181fd043d 0x4cc2a682990186)) (q (w 0xa8c2be80e30962 0x5441c542998b0e 0xf7c35643598652 0xbf617e83348717) (w 0x170a19ac3eb081d 0x71a0edc22903b6 0x6a433541c78f6e 0xede11982310276))))))) (q (q (q (q (q (q (w 0x7b436286430559 0x15021e3c0cb040a 0x87c0048013048e 0x87e41982050196) (w 0x91e33583fb0ed1 0x103a1f5c74d1071 0x8a412d81f3073e 0x107c209822d00fe)) (q (w 0x19c21fac5510b26 0x10b63758663073e 0xdac21683f50505 0x15442c988330be2) (w 0x20c43b43f58106 0xc7c41c831d0b46 0x71a18fc4f30b3e 0x1e6c13f84f30f32))) (q (q (w 0xcc06041c790fe 0xac0b980be8067 0x643db80690f06 0x71c203822b0372) (w 0x20cc20f84130506 0x93c2c986bb0106 0x167c3cc84750aa2 0xc7c1fa402b8f16)) (q (w 0x60c026864280d3 0x101409d830302a2 0x9ec11982310762 0x15442f883450cea) (w 0xdc441981fd0b26 0xa0c18f8370809b 0x164c2a885f1009a 0x1a41b5804d8692)))) (q (q (q (w 0xfe42d140698506 0x20c37981b90382 0x1254271802a8183 0x175c13a87b70182) (w 0x107c1a085f1089e 0xa0c11685510b26 0xdb2015c0690b3e 0x104c19a839f0d76)) (q (w 0x167c04185510b26 0x9cc13a80c082e7 0xad41cf83348183 0x9720e0c59f0826) (w 0x3040e085d700fe 0x15442c981731072 0x1a4015859f0106 0x1341b7402b8506))) (q (q (w 0xedc0ff8198809b 0x7f43da82330462 0x8ca034c8330056 0x1fe1a085d70e82) (w 0xe8403f83b70cc5 0xac0fe804d00d2 0x13cc2a885931066 0xcfc19e887e8057)) (q (w 0x15fc041821f0966 0xae2cf802b0b12 0x12a4026c2051091 0x80c12340698202) (w 0x1012041c8330402 0x8c2060c83303fa 0x3020b9c83303fa 0x15e40b9819d055a))))) (q (q (q (q (w 0x20cc0fe802b07f6 0x18c09d818282e7 0xac1fd864b0466 0x1ecc0a781fd03d6) (w 0x18fc35741999066 0x643d981470332 0x5cc419804f083e 0x6743f3819482e7)) (q (w 0x706379857c8333 0x15f20e3c3630af9 0x7c03480b907d6 0x68430a864b01da) (w 0x1f9c197819503da 0xa0c20f80191066 0xfec281819902e6 0x1d4c00c40698056))) (q (q (w 0x51c141804f083e 0xfec2be817300d2 0xc6c3a340698056 0x2fc2c08083035e) (w 0x6e40de84010172 0x1d6430684cd003e 0xac1fd81730506 0x20cc06580690652)) (q (w 0x5d41ab822b0a06 0x1834266805f08d6 0x13c20f80190652 0x5cc14180690826) (w 0x65601583fb1066 0x6bc35d83450819 0x100405c80bf0106 0xac1fd85410af2)))) (q (q (q (w 0x65424088330196 0x5d400f841306ae 0x1834266805f08d6 0x1a4194804f0eb2) (w 0x6401583fb1066 0x20e0b98283083e 0x3cc08080cb0951 0x133402f846b0106)) (q (w 0xac1fd87590c1a 0x1a419481730506 0x21f425440839066 0x192a0bac54101fa) (w 0x107c0f581e90c9e 0x7cc0e34195809e 0x20c41c8175032a 0x104c0b9828300d2))) (q (q (w 0x6401583fb1066 0x5dc2be4069883e 0x20e40ba82288107 0xa0c04181f30826) (w 0x107c00c883303fa 0x1d6c041c02b07f6 0x5ce01583fb00d2 0x5ca07cc75901f1)) (q (w 0xd620b9c8330652 0x78c04180f9096e 0x1a401583fb02e6 0xfec3ad40839066) (w 0x20c3c180690056 0x8c414140f99066 0x107c00c857d0e9a 0x20c28180f91072)))))) (q (q (q (q (q (w 0xa0a0b9c02b07f6 0xac1fd883302ea 0x8c407cc0f91072 0x7020b9c1730106) (w 0xac1fd828301f2 0x5cc0dc841f0032 0x1fc26d82b281f3 0xe7c0b2840d00ea)) (q (w 0x14640d487550042 0x3d411982ad0c2a 0x1a42a0814f01ee 0xf1c0b980830f06) (w 0xac1fd857901f2 0x3040b9402b9066 0xe22015c02b01f2 0xac2104069871e))) (q (q (w 0x30614480c68107 0x4cc210821b03c1 0x1b1c3c78586818f 0x53e33a83f881f3) (w 0x59641084290895 0x1b3a0b9c1290dc1 0x5d620f84130376 0x65620f841d06cd)) (q (w 0xed20ccc3051135 0x10c41b141a18786 0x70612b86d4835f 0x1c8a0e3c8950dad) (w 0x94436d4205912a 0x8a61ee82e2843f 0x242116c3e106c1 0x56c0ff409184ee)))) (q (q (q (w 0x91e21482e483ff 0xd62127c21b0f55 0x78419d42518016 0x76e10d81da8507) (w 0x70210dc3d50ba5 0x96410f41c18496 0xa261108654843f 0x76a159c3690e21)) (q (w 0x70c00341db8826 0x7f410c41c38392 0x80c10087968433 0xa66150829885c7) (w 0xa8623b842908e5 0x1ec2181c2090e25 0x213218fc1fd0c12 0x10a4258432f8076))) (q (q (w 0x10a42934335896a 0x15c239433b8a46 0xd6643d851c86af 0x11c21b0c3d90841) (w 0x6441de43639122 0x126424142c38586 0xd9e29885350a76 0x58e3f881630dcd)) (q (w 0x8c4119813b09a5 0x20f42b0436b8be6 0x13dc1fe850e8713 0x14541fe8550876b) (w 0xf5622385a8876f 0xfae2bc83ff0a3d 0xdcc09a81cb0e59 0x20ec00c879710d2))))) (q (q (q (q (w 0x106c20f8209033e 0xe4c05843f58056 0xfd410a43fb824a 0xf0c19583eb0e1a) (w 0xa7a1fac02b07f6 0xfa4443867f05ea 0x15dc25483f5053f 0x17c4386833907fe)) (q (w 0xac1e1832b07d6 0xac1e1829e87eb 0x10161b9867c853f 0x20ec00c87af10d2) (w 0x8543b181cb033e 0xfd424f851d053e 0xce420d841f07f6 0xcac1f585f10e1a))) (q (q (w 0xc0214fc02b0786 0x17c414f874705a6 0xf0c19583eb0e1a 0xe540cf429f8056) (w 0xb4e01584230056 0x221c03d86930d61 0x72c09d821501c2 0x6e40f9802b02e2)) (q (w 0x652070c4070a32 0xc440d8831d0372 0x85618c83ec832b 0x8540ca82270905) (w 0x9ec0708213041a 0x104c1918273063a 0xa7c1298339083e 0x38616981b903e6)))) (q (q (w 0x12ac298810108d9 0x1be426d4195901e 0x50c13a81710426 0xcac28c80e10c3e) (w 0xa7c129802b0786 0x183a070c2d3080e 0x3843d7821384f2 0xd62070c02b053e)) (q (w 0x221c41a810b1016 0x20ec44387fd042b 0x1fc40f981cb106a 0xe7c0a18675088e) (w 0xac1e1832b0dce 0x139c0e10bf6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,507950),(17,16309264599),(18,133055336538247),(19,118761685377159),(20,1630343),(21,1982587),(25,534854177456143733032746188953),(27,53198934853679317580349574),(28,136905506619569),(33,12483657899),(38,12550750365),(42,463914747386011655),(51,14362001441),(52,4464621029225151258671),(53,1103501218603802792),(55,114910240563337),(59,1008892085954682913),(60,1116971880478531599),(62,136905506562217),(63,564568668145888967812401561772),(65,133049497862206),(66,531473140380483654),(67,1089989871509602502),(68,1089974476467503274),(72,63173790476715710720688274),(88,136904768463029),(89,508960090381090833),(90,549489738181591066),(96,133054934393002),(99,105561304514607),(102,1121529913448865973),(103,810742502202146832),(109,66800826086393288456257672),(110,8412728729038313152706),(111,121508719665298),(112,136904030240891),(113,15101198493),(116,65289927304980061030572046),(119,84672664182919),(124,15033565265),(135,1753174),(136,2028404386284037923462673126735878),(138,873792345753075846),(139,873796743799586950),(140,124804368777350),(141,121510397894811),(142,873791246241448070),(143,873793445264703622),(144,873797843311214726),(151,1026919682631098536),(152,68010047157495888950247560),(153,1572993),(156,12550643847),(158,1013428676367556761),(161,136905573990569),(166,23757471843),(167,75264192587205291147804856),(169,3164432270631731106439547773976638),(170,869297543829495962),(172,12685099179),(177,136905506914477),(178,1116991675178483841),(182,644048834728902694),(184,9187573048773214306472),(185,133053457735850),(186,4538191809097368838169),(192,531473140380385302),(195,4722911475606074622008),(196,35665599340639317773172755),(198,531472590289027094),(201,102266662445202),(202,1008911880117420065),(203,12483256432),(204,1013429227600052344),(205,531473140380483606),(207,16712098018),(208,136905506963666),(209,7932942210597533524001),(213,8117522241875204046988),(214,698125018626482250),(215,508942496047685664),(216,14362820694),(217,292188609098676389906676637721),(224,16376406221),(225,8412584594056007590023),(227,118761685926088),(234,516150),(236,70376462540859),(237,304564381902401096526481186848),(238,549472143847866394),(239,549472143847800858),(240,12885426239),(243,6936818046562083356826),(252,1026944423118971025),(255,1121499123969040557),(258,128107601912018),(265,1121529913516040376),(266,8265006138415117197345),(267,4722659249834732945440),(268,9003105600340409934002),(269,544997684231585830),(270,516155),(271,1121529912979284181),(276,576523980329639998),(278,463919145969901590),(284,1099011914909532372),(285,2028466291749516073564784185065478),(291,549505682576826430),(294,14497112150),(295,74958714054896727640891424),(296,133053457580171),(302,1026944424595701905),(303,16617195862012337906097615151594356742),(305,648561780674912271),(307,43985767317574),(308,1121529911972421813),(310,1094492919434543254),(312,436899747295928352),(313,1121498574213161083),(320,6789199049178161004692),(321,7084198286085813821478),(322,14832722058),(324,463901001343385614),(329,508960090112655377),(332,9150233649831222059087),(333,576527828351696951),(334,544988887132012576),(336,136349106577424),(338,508960090113040416),(340,120958897037493),(341,614076293533276813448647770144),(342,1026926830530494635),(345,73148424815411904225353922),(348,106115422830746),(350,8154433764214355206280),(353,1094498968694907027),(354,86321730207798),(355,133055135768722),(358,84672664125494),(359,134706416476306),(364,1121520015294005401),(366,118207634554904),(368,1523758),(369,124807254859944),(370,576527830633734206),(371,133049564938337),(373,1121520016703504582),(374,134155184054453),(377,16241279039),(381,4353868498392762753046),(382,4464643538427195088921),(383,133055337078985),(385,133605428306101),(399,869297544500707496),(403,616567590146598210915469172888),(404,12550815883),(405,16376553667),(406,75264598451603160558043323),(407,465519862226156918735029526667),(408,549489738181656650),(409,581012736281559062),(410,136349911883804),(411,4501523517975896342554),(413,136351925149754),(414,508960090381475872),(417,9187505493130475708561),(419,9187505493131415535773),(424,123709555286215),(425,136902151110825),(426,4501537040870077489214),(427,648579924294492175),(429,463918595744325646),(432,576527830633398327),(433,9664651280),(434,576514084792041504),(435,9150593972439785930808),(437,8412706195645067067571),(442,869297544836251801),(443,1982691),(444,80273610948710),(445,4353697344013394558998),(447,16711983320),(452,7516905543),(453,576527830230720567),(457,15638003880),(467,123709823754385),(469,4280162589091381600311),(470,133605763907630),(472,136355683770541),(473,136905506840755),(474,133053390217270),(475,133053994713211),(480,4464621029226963197977),(483,125357279109277),(488,102266997989522),(489,16644980855),(490,75264192587193745604616345),(500,16376144045),(501,15369453691),(503,63),(509,136902620979381),(512,828755250638954631),(514,8597205120342162858031),(523,702645114417717281),(528,70376932425790),(529,136905507045564),(530,4464404830053214715921),(531,136352327991353),(533,15101264029),(538,1261583),(539,4464503913093844484121),(542,70376663965755),(543,9187505488733838868674),(544,80273610948720),(545,106115355795602),(546,79167991635984),(547,9187505488733100589209),(548,9150598488137263153296),(550,136902151110809),(551,1026942225639678146),(553,86322065752118),(554,544971292731129894),(556,118210050629785),(557,4243165518152532975645),(558,864790096045736000),(567,702645114417979425),(573,684627416971264024),(589,106115422945461),(592,1121515067021893802),(604,102265051635847),(606,864793943195304000),(607,837749804301860922),(608,864771402066083904),(610,36876480659243698424832029),(611,80273610948686),(615,1008886590141939808),(616,864774697177841687),(617,1026919683100868776),(618,74962330067183108582080706),(621,123160135016604),(624,8412728728488221622417),(629,136902151209113),(630,864774699325595681),(632,66527970205746),(652,15839207605),(675,1094498968627724434),(686,1008911879311573025),(710,98967590600806),(722,1008885488952279089),(723,105562780344367),(725,14765482157),(727,14765367453),(728,4722659247634904252433),(729,4353895526037841174575),(730,1117015860474355808),(731,8412692696941886718105),(735,16644055118),(736,1026944424864284875),(738,71334962195345650835906598),(739,4464621008333423632416),(740,10268819591),(741,16644751479),(742,2031735),(743,8965991420966902775942),(744,460557219744052684357022113809),(746,1026942225639629000),(747,8412728724089973784721),(748,123709622001783),(749,123709018415257),(750,14429659278),(751,14429667481),(754,1013428123927216264),(755,990898031430893708),(758,837755852756664378),(759,106115422691473),(760,1026944424931295426),(761,14765531309),(762,414381198463688733),(763,7516577831),(764,6825826766117115576342),(765,1876188),(766,117660630048832),(767,80273610948662),(768,851243555451494426),(769,1117015865775882297),(770,16309330098),(772,1876156),(773,10336018579),(774,12550611091),(775,136905506881720),(779,14430003350),(780,123151745146919),(781,136905506963634),(782,120956816359563),(785,16644833409),(787,117660629655616),(788,133047752777811),(789,121508115734677),(790,16644055130),(791,16711983288),(794,517946946456313882),(797,118761685803158),(798,6040182823),(800,15101264077),(803,106114483200145),(806,7969898747490334834833),(811,10335928343),(812,3800308532600855977998),(816,102816753819818),(821,1089970077414260850),(822,576514084792107040),(823,517963990832963606),(824,9039931536143424225474),(825,8412728726839155589314),(826,9187505493132019597506),(827,16644055142),(828,12013715603),(829,8412728725739240865937),(831,136905573990600),(832,136903694753961),(833,968380584526274698),(834,1116998823077904536),(835,10335953035),(836,12953493680),(837,12953493648),(839,123708816728209),(840,8117436682278578323596),(841,1008889889078911009),(842,1116998823077675152),(843,123709555286161),(845,837755302396936330),(846,648567828525735974),(848,1204366),(849,12953518253),(850,15101296841),(851,15839469781),(852,1163287),(853,995357646566055968),(855,106115422945456),(861,8412728726838417309849),(862,16617195862012035674647215093927985158),(864,86321730297995),(865,8412728729037172129949),(866,12953518237),(873,118757524668551),(878,1121520017039089872),(882,1121521666641903761),(883,136905507045596),(884,136903694680245),(887,1228939),(888,12482764855),(889,508942495779250208),(891,98967590600758),(892,1121521666642018498),(893,869298094726283417),(894,106115221487760),(895,14429593735),(896,7121240444704224657556),(897,66498742345067553988214924),(898,702640713217318928),(900,12550643854),(901,118761685926041),(902,1026942224498704541),(907,1094478076094881962),(908,1121502422638133417),(909,102814740168758),(910,106114684625049),(911,106114214731921),(914,136902151151773),(915,1121531012490952889),(916,869296444452053046),(919,1008911879848984609),(922,8265109701964690702432),(923,974926),(924,118211594076294),(926,102266997989527),(927,14429569159),(929,14429937811),(930,5608490317826732245016),(931,1099001468609331356),(933,35666521691353802938302489),(935,3837386685927263756335),(936,2914864813214439620625),(938,12148154512),(939,12550643862),(943,10537255051),(944,1116971876787626000),(945,837768498281513018),(946,98967590600767),(947,53332555513885),(949,121510397894802),(950,1008891537675518010),(951,869293696008462390),(952,8412728725739174199490),(953,14429692051),(954,1013422628717961364),(955,1094492917018550406),(956,9187505475537685807239),(957,864790096045735999),(958,103916399648918),(959,564568667813847574484555759784),(960,84122774093878),(961,12617998475),(963,1008925627905581208),(964,10268844167),(966,7084252339176946802713),(969,4464580493531110973495),(970,68917073748281861346967709),(971,124806650757288),(973,133056746307754),(974,133056746045515),(977,10201063448),(978,136904298914000),(980,810742502202212376),(982,5234876455),(983,136905507012792),(985,106115422896298),(988,1982583),(989,8264843986837359870045),(990,1008905284121591904),(991,54408008319310178454085665),(992,517946396499173414),(993,136905506529437),(994,136347495292967),(995,8264974609920868843616),(999,9150688561780017922200),(1000,12953428113),(1001,463901001410535438),(1005,10537279627),(1007,8412728726287990104209),(1008,8412728714190879137937),(1009,1121529912375124149),(1012,8265136757101452337341),(1016,136905506914492),(1017,136902151209141),(1018,3800470679781707800623),(1019,133605428469948),(1020,1753207),(1021,4464575972337149952047),(1023,864770297587687439),(1027,4501415414540529975325),(1029,123153557487675),(1032,1121529912375025817),(1033,3800421136337515962385),(1034,995412625906122888),(1038,4169401059855294529565),(1039,136902151053457),(1040,98967590600816),(1042,1026919682966642856),(1043,974963),(1044,124807523311784),(1045,12953493657),(1046,79170072092719),(1047,106115422855313),(1050,102264782938136),(1051,10201522200),(1053,12483256374),(1055,837748703783444496),(1062,56826155056903920744022156),(1064,12483256398),(1065,130304007536784),(1066,1089973374069727248),(1067,837753101829955608),(1068,102264246067216),(1070,8264848490437457002592),(1071,1090000865887338634),(1072,4169428079254035374094),(1073,4169428079254035619857),(1074,6862837375894540468271),(1075,85768752554011),(1076,12483256422),(1078,8929061900173704495227),(1079,102262836715622),(1080,102262836715632),(1081,1116994970424639603),(1082,4169428084752130891790),(1083,4464621008332886638617),(1086,13020651677),(1088,7084391982655930638369),(1089,102814740168816),(1090,837749804301860987),(1091,105565599522880),(1092,133605092925618),(1093,136351925100664),(1095,974960),(1097,136904567431383),(1103,1121502420624261136),(1106,136904567160984),(1107,6973418749048488607773),(1109,16309051578),(1111,106115490029747)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576098,get4 s2576098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19d41398395064d 0x17ec0a18447087e 0x1b9c1cf83c30656 0xfea139c0e10056) (w 0x5c40d280b10426 0x58c3f885fb04e6 0x1662058c02b01c2 0x222a070c56106b6)) (q (w 0x4444242138162 0x14aa139c00d000e 0x17c213ac535045a 0x49c0e486bb0066) (w 0xd141a08349024a 0x8c17f87708067 0x9e609585f1068a 0x9ee238835b08cd))) (q (q (w 0x163214fc38f0e9d 0xd4c1198689041a 0xc06393841085a7 0x219c05ac79d0169) (w 0xc041a4857b0672 0x108c0b980b10a42 0x8340af81570dfa 0x18e03182d30246)) (q (w 0x156428b83ab09fd 0x140c2fa84f685a7 0x18a41984319893a 0xb4c18c874f0af6) (w 0x1d3c28743198056 0xb8418c859b0ac6 0x217c04387830362 0x9041df85f104de)))) (q (q (q (w 0xe343cd840b04fe 0xd2419c81570256 0x57c21183450682 0x2d2137c36d02b6) (w 0xac19c8157018a 0xdb41a484b30afe 0x2d60ad815f0846 0x14943ce81ad03d9)) (q (w 0xac19c8157016a 0x56c0af84230afe 0x6cc24540b586da 0x6b622d821d0a06) (w 0x6ce25483ab0939 0x6ca13fc45b0a81 0x7341f983bf035a 0xdb41a483390372))) (q (q (w 0x57c21187b904de 0x2d413783f902b6 0x6ce3dc8082835b 0xc660ad815f0846) (w 0x6b60d68133043a 0x57c211815702e5 0x204c031432382b6 0xefc1b882d30546)) (q (w 0x5f423082e10266 0xc8c1f983190266 0xc8c27b86f104de 0x18e08780b5035a) (w 0x93404383510be1 0x4ac211806305be 0xdb41a0815b02be 0x2fc0d380ba80c7))))) (q (q (q (q (w 0x12b425185f0810f 0x14542f840b58692 0x18c34240bf8a3e 0x69e094820d0466) (w 0x1a120a1c3c30285 0x50c0b841ad841e 0xb4e0d482ec84df 0x125c23b81f90b15)) (q (w 0x155407e8101020a 0x143bb42e18b2e 0x7b40c782ac85db 0x71424d41eb83d6) (w 0x52c02c828883db 0x27e04f81888633 0x50c1bf81a502e1 0xbba0c4c7f10c1e))) (q (q (w 0x1fda0d2c2bf0612 0x41424143098696 0x12aa191c479091a 0x169c32c432781fa) (w 0x6429a804f09f2 0x6220f0c05f03c2 0x7dc38b416382c6 0x134c03e87188313)) (q (w 0x6261e182190312 0x2ea0fbc2f90539 0x147205dc2d10596 0x19ec1b842199016) (w 0x98410d429d86fe 0xcc61ff84a88657 0xcca1a5c38f0f25 0xf0c0e043338576)))) (q (q (q (w 0xccc25443518cea 0x1be414786e70966 0xc8423c809d05ea 0xd1418684a7093a) (w 0x128c25683350cea 0xcce011836c851f 0x2bc16e81090029 0xc5438542dd815a)) (q (w 0xf9408780ff106e 0x227c25743598b9a 0x58a1c6c10909da 0x43c3dc85cd0046) (w 0x3fc1c643ed87ca 0x20dc1f1830d0b0a 0xf9408785cd062a 0xbd41868585054a))) (q (q (w 0xf94087855f07da 0xa961f185cd111e 0x162a024c0490d21 0xe36282848d086e) (w 0x6ca059c33f0165 0x1fcc15641b385e6 0xfce27581a687db 0x19ac0e58391029d)) (q (w 0xd142f8867507e6 0x164c205840f079e 0x714335414f8aa2 0x53c1d082310396) (w 0x11d44098572829f 0x1a040bf82a30566 0x164c2b183530df2 0x19ac279859b0aa2)))))) (q (q (q (q (q (w 0x168c0a7820d0412 0xb9c2c4859f0852 0x4cc041414f8366 0x20e17987b9029e) (w 0x61a0a7c32f01e9 0x1d420d9c38f0852 0x115c09a822102f2 0x8c1d3847f075a)) (q (w 0x123c24286730616 0x1352173c491090e 0xc2c1738485091e 0xb9e249830d060a) (w 0xdb2179c7a30841 0xccc041430b85ce 0xaae09982aa865f 0x1a040d384a1063d))) (q (q (w 0xcca0d3c1fd07da 0xbfc15a433385ce 0x1a5c2f842b5851a 0x123c199830b056a) (w 0xb9c1b882e7090a 0xf0c1f4826e85cf 0x8ec133430b8fc6 0x8b40c682f706be)) (q (w 0x10cc14d422d84c2 0x1bfc3b9847a8477 0x21f410a42678fb6 0xbde1118323090a) (w 0x11fc133823b0911 0x88c19182f70f46 0x20a11dc693091a 0x10bc24942f7833e)))) (q (q (q (w 0xc8c41b82f28647 0x3d40698835091a 0xbce37f847b00ba 0x3a2199c6350105) (w 0xa9c1ac815305ea 0x13c04584870926 0x2b441a80f701e6 0x11e419f82f30e86)) (q (w 0x123419187a308fe 0x10bc28240e98916 0xab40b941538a1a 0x5ce09481fd0c12) (w 0x8c411981ff0d09 0x2420ffc12903fa 0x2462e785f1014e 0x34404882410739))) (q (q (w 0x176c2ea839c8123 0x102c1d7809106e2 0xab40ff815f03d2 0x17cc119878303d6) (w 0x4a40fe8609078e 0x1b4c2e7409182e6 0xf24192834f0496 0x18ac0f4840b09b6)) (q (w 0x7ac15681cd02be 0x17cc11882330f06 0x4a40fe8609078e 0x2460ff809102e6) (w 0x108c0cf83990311 0x34604881fd0c12 0x7f430483ed03d1 0x1824156808882e7))))) (q (q (q (q (w 0x7f40b988af03fa 0x10bc2bb40d181a2 0x204c2ad41738afa 0x3e4274858508da) (w 0x14641cb86608313 0x3440fe82310d0a 0x7ae30c838c81a3 0x90614987050cd9)) (q (w 0x7f404886fb01a1 0x11cc02b80e08123 0x1434214851081c3 0x1cf433c83d08527) (w 0xc8e119813285e7 0x20a192c35b021d 0x10bc28e433f877a 0x10bc25543598a46))) (q (q (w 0xea419f435f8962 0x1ef215bc2b706e6 0x18b21c6c821085e 0x8341c64391818a) (w 0xe5e09983530466 0xea62c2842f0b31 0x19d4087827f017d 0xd24186831d051e)) (q (w 0x4ac0318339068a 0x4ec42981830602 0x43c186824c80c7 0x15342178542817f) (w 0x49c095816484ff 0x8240b2428f825a 0x1a6a0b2c133041a 0x10543a543018d42)))) (q (q (q (w 0x62c09a80bf0832 0x110c1de80830a96 0x4c12182450a2a 0x71a05fc13309fa) (w 0x71e1218249061a 0x4cc05f82eb0121 0x2fe242823f0486 0x3343f1831d0725)) (q (w 0x9ba066c133024a 0xfa420486f906d2 0xf0c066837d072a 0x302066c133033e) (w 0xc3433a80910086 0x2fc37c8133019a 0x34097885e8183 0x33406086810c82))) (q (q (w 0x4cc05f86e50d16 0xdb4203807e801b 0x4cc006839f0cea 0x8ca006c0bf0df2) (w 0x83435181ff00c6 0x1b940668083001a 0x1312006c133017e 0x2d418f876303e6)) (q (w 0x14242fd86090af2 0x4b412981270256 0x104c0668083001a 0x124a006c0bf0266) (w 0x82419140638852 0x18c24b407f8266 0x8c205ac00d00c7 0x106420a80bf8bf2))))))) (q (q (q (q (q (q (w 0x1dc4087809d0266 0x4a41a283410efe 0xa4c05a8209025a 0x2d6099807f001a) (w 0x1a9420686730f9d 0x3405a836d074e 0x1fc3aa8209025a 0x10a42a6407f8266)) (q (w 0x3403f80b58aaa 0xa4c09a867680ff 0x1a1203fc00d00fe 0x4cc006807f02ca) (w 0x3060d6813280ff 0x444150805302d5 0x154c2ca816f02fe 0x6d40dc81bf046a))) (q (q (w 0x4dc0998419082a 0x5240a58293026a 0x1054209837b03be 0x7cc1498677026a) (w 0x1a140fe833b0722 0x49406083350266 0xcca029c00d00fe 0x26404e810f04da)) (q (w 0x7f419d839100a6 0xa4c099868503e6 0x1fc09280c1066a 0x360068063001a) (w 0xcc1b6830f0649 0x16fc14c82a100ae 0x3414781f90266 0x14e33b835d016a)))) (q (q (q (w 0xd6c2078279021d 0x594119818310a6 0xa8402b867700a6 0x7e409985bf0532) (w 0xd7405a800d051e 0x8406f80bc80a7 0x1c413b8035000a 0x4f41b68371057a)) (q (w 0x73419084eb089a 0x36099800d00a6 0xe5a010c1c50719 0x8201ac00d0252) (w 0xd7a010c1330396 0x7cc107818b100e 0x84357822f06b2 0x54c0b98413006a))) (q (q (w 0x1b9a01ac133001a 0xd404140538046 0x100c1fb403580a6 0xe7c010843f045e) (w 0x4cc01a83810742 0xe3201ac00d04fe 0x18e37483f9027e 0xe841cf8021087e)) (q (w 0x1c6006827f0702 0xd62031c02100c5 0x83c0fe835f098a 0x340a9841303e6) (w 0x17542e2407f8266 0x18c188807f081e 0x4d420c80210c5e 0x1c40b7800d02a6))))) (q (q (q (q (w 0xf5404a870080c7 0x10fc1a782cf040a 0xa14145800b008a 0x55c20783cd0f36) (w 0x4a4095820d07d2 0x14c041837700c6 0x4cc1d4803500e2 0xd6006817304fe)) (q (w 0x5ca022c0e10ac1 0xefc1e180830756 0xd64087815307d2 0x3409980350122) (w 0xd7c453823080a7 0x20c0c584130d8a 0xd6402980210072 0x340a980350122))) (q (q (w 0x18d40a940398266 0x83c1af80c503e6 0x14c0108039045e 0x4cc01a809106b2) (w 0xea201ac00d02e6 0x20c0cf87af080a 0x840a98415006a 0x34311800d00a6)) (q (w 0x43a006c4190032 0x218428540218cde 0x13fc3b78262806b 0x14e00684208073) (w 0x120a031c2ed0105 0x42423d40718476 0x5740ad870280ff 0x2d6006838a813b)))) (q (q (q (w 0xc7c04480230b55 0x1eb2060c091104a 0x1582066c44500ae 0x216412340df86ae) (w 0x48c060842300f2 0x88406f815b0256 0x57c23881290072 0x10f203cc17d00ae)) (q (w 0x215421040c1801a 0x15c1b180790112 0xe4110815b02ae 0x1e6006817d0252) (w 0x1aa411080cd017d 0x4a401c815b009e 0x1e603c873702fa 0x20a044c00d06c1))) (q (q (w 0xf2c04140bf831e 0x48e1dc808281c3 0x20a099c3bb0105 0x34115413d8b9e) (w 0x54e0068224827f 0x19b20abc3a5058d 0xf0c041415b801a 0x59615f808282bf)) (q (w 0x20a0b9c00d06c9 0x6440414183878a 0x6460068226831f 0x20a0cfc00d042d) (w 0x3414d41b58dce 0x7161968082837f 0x20a0e5c3a505fd 0x340ec41ff8472)))))) (q (q (q (q (q (w 0x81630d808283b3 0x20a10bc4230105 0x9a404142218f5e 0x89e3f88082844b) (w 0x20a115c60f0105 0x342d8422f8a8e 0x61e00681868473 0xf4a11dc00d05c9)) (q (w 0xe941d8423f874a 0x87e10f80828493 0x21b2129c8890105 0xe940124263874a) (w 0x9a61d282b2804b 0x20a011c0230105 0x22ac041426d8f86 0x9e61d9808284ef))) (q (q (w 0x8a203ec07d0105 0x6840414229801a 0x93e006824e8343 0xaa128c3a504a1) (w 0x1814041402b874a 0x5c60b8808284ff 0x20a137c26f0105 0xe941da42858606)) (q (w 0x50e0a180828517 0xeda147c2c30105 0xc240414293874a 0x58e0b180828533) (w 0x20a0d2c1a50105 0xe9415a429b86a2 0xace18580828543 0x20a006c00d0481)))) (q (q (q (w 0x1d8423140839022 0xad61ed80528483 0x6460dd80fd0321 0x21720ddc3df00a5) (w 0x1e0416242bd8dfe 0x140a15fc7db0f12 0x1d9c0ad42c38452 0x56e28280ff05ea)) (q (w 0x1c6c3a182510bfd 0x2bc01280f684a3 0x8fc060425184a2 0x94427b830d058b) (w 0xb120adc49d02b6 0x13dc0ad847f062a 0x754161415b84a2 0x117a0adc15b021e))) (q (q (w 0x754029425183f2 0xa440d542c38bb2 0x1b402542c584b6 0x39c07881610076) (w 0x97c27f404b81ca 0x26c02580c3066e 0x2140cd801b0132 0xb5c11f810f0576)) (q (w 0x9541648317060a 0x11fc17a84bb0a0e 0x56c1b782c30a06 0x26405780208037) (w 0x43c1ee80528043 0x114c01080f7004a 0xbd40ad81d50a06 0x1a941b7801b058a))))) (q (q (q (q (w 0xb0c0ad84fd0a12 0x6e015815b0692 0x13f4227826b05e1 0x1772010c0a90a12) (w 0x205405e814100de 0x2a4010825b05b6 0xa3428484fd089e 0x127407f85048043)) (q (w 0x13f4284870d0be2 0x1b6123850a8097 0x1dbc28687250a22 0x83c1e382331076) (w 0x3fc27c845f093a 0x754284810b0212 0x21641d805280df 0x1a5c06e85cb0122))) (q (q (w 0x3ec27c845f0dca 0x14141a4849d01fa 0x142423f804b00de 0x1dba025c1d509fa) (w 0x1ca411a82310412 0x1e401a406f8fa2 0x1bdc106823309b2 0x13fc019882b0a1a)) (q (w 0x1bc22f81030a0a 0xce087804b09fa 0x41408082510a09 0x1dc203cc4fd0a12) (w 0x840818505068a 0x13e4019806f08be 0x12c27e850900f2 0x1444036850c8043)))) (q (q (q (w 0xf1c0e680339076 0x75408684f90d8a 0xd2428285090096 0x17fa036c021093a) (w 0x23e360864d011e 0x1c3404787db0f01 0x1932047c4fd0a12 0x23c07780a701ae)) (q (w 0x23e28484fd0e1a 0x26e077805f01b5 0x3c403a80470f01 0x11c02e82cc808f) (w 0x23c227809b08a6 0x142427e870d0062 0x8424e806d08be 0x1bc27c40218096))) (q (q (w 0xc615f849d00f2 0xe1417983730265 0x1dbc130838f046a 0x2442e582850a16) (w 0x19cc16a82cb021e 0x13fc286851102b6 0x1b9412e83a709c2 0x3f407f84f90a0a)) (q (w 0x8427e8509093a 0x1dba023c03108fe 0x83c36282330552 0xd0c43e80328097) (w 0x12c27c810b0a0a 0x840ea84fd0a12 0xc6023803108fe 0xfc40d480b70359)))))))) (q (q (q (q (q (q (q (w 0x83c1b6840d0eea 0x11fc2f987288067 0x4240198504808f 0xc422f8021008e) (w 0x19c420640338d8a 0x11e10786a506da 0x42423f85af0e51 0x1b1401980470a0a)) (q (w 0x117c01084fd0a12 0x176404240338062 0x141423f842b10fa 0xcc27c810d020e) (w 0xc422f81d509fa 0xe41ad850a8067 0x17cc394823509b2 0xa8c187882b021e))) (q (q (w 0x13e427f836f06da 0x40c080847f0a0a 0x117c019849d01f6 0x1432010c0210062) (w 0xc627f850b10c2 0x7cc10782ab09f1 0x75401085d70532 0x1f7c00d83430fc2)) (q (w 0xce071850909fa 0x8427c84270471 0x83c34a403989b2 0xcc22f8039008f) (w 0xd402b84d88073 0x143408784ff0097 0x117c2158039061e 0x1af40c040398066)))) (q (q (q (w 0x14407b80990336 0x12ec2838035009e 0x43c22980170ff2 0xa4427f850d0356) (w 0x19d418b844f050e 0x117c17a8321061a 0x140c01c83470066 0x43a00bc50909fa)) (q (w 0x13fc011850d0096 0xcc22f801706da 0x5c00d842a802f 0x103c1cf86ba802f) (w 0xd24107836d0d0a 0x14ec17084b48037 0x86408688588067 0x41428e4035910e))) (q (q (w 0x160201cc513093e 0x14a025c4b5018a 0x1b6015805187de 0x1dcc3ed86ff0981) (w 0x3dc16e84ce80df 0x2b439a40758e7e 0x216085832680f3 0x1c4042878d0a61)) (q (w 0x23e1f78228810b 0xac04dc3df00a1 0x122a062c021016f 0x35e23584a901f6) (w 0x1ce03981410469 0x133c079808b0e71 0x6ec010407980f2 0x40425a408b843a))))) (q (q (q (q (w 0x1f4c29a40db88ee 0x130402e85a709f2 0x38e02784dd03c2 0x1d92072c02d0171) (w 0x39e0958127025a 0x4ac09681270ef5 0xdfa078c05301df 0x17ea081c8a50642)) (q (w 0x3c2099c02b0046 0x1424081859707b2 0xac09981fe81e3 0x40e12c838306fa) (w 0x3c2099c30f0e15 0x11542cb40f18206 0x642c681c5026a 0xfac13f8509030a))) (q (q (w 0xe0412c82570056 0x4ac096812708ba 0x2292078c0f101de 0x15b42cb837f062a) (w 0x14c28483e507b2 0x17ea077c0f101de 0x96412b86090fd2 0x14a077c0ef06ba)) (q (w 0x165a029c0e70206 0xf941ec856d1126 0x14c07785830a12 0x39e0ab802280a7) (w 0x3360b380cd02d1 0x19ca077c0530b6d 0x14c33a40f180a6 0x49e02985c08207)))) (q (q (q (w 0x1a008c0530021 0x14c21f400780a6 0x4b602984468257 0x134a0a0c0530e19) (w 0x14c2eb415780a6 0x586029877882b7 0x9a2097c053025d 0x14c06e416780a6)) (q (w 0x5a6029879481bb 0x9720c0c0530d85 0x14c1e3419b80a6 0x6ee02982ac8353) (w 0x70a0e2c05303f1 0x14c0b841c380a6 0x736029826e82e3 0xdaa0eac05304e5))) (q (q (w 0x14c14d41e180a6 0x7fe02982b283f3 0x69a106c0530dc9 0x14c16241a780a6) (w 0x6e029801a843b 0x152411e82370b65 0xf8c2a4405389be 0x7d40cf405380a6)) (q (w 0x14e02984fa833f 0xa3a0fac15b0db9 0x452114c02b0736 0x15340a88229015e) (w 0x3dc20f816c82a3 0x107c00c81470bee 0xe9c078415182a2 0x31a114c36d02db)))))) (q (q (q (q (q (w 0xe1a063c2230b9a 0x2b4031422387c2 0x8d601583290882 0x124a11bc15103e1) (w 0x6461f784b10322 0x1e2418a8077049d 0x25c0c8802d0bca 0x7cc1008203000e)) (q (w 0x2bc17881e90032 0x8d4002850d0196 0x1ecc29b8253046e 0x54411a802907de) (w 0x2a40ba84928053 0x11542d0402d8a1a 0x14dc016873904f2 0x1e0c15c84b103e6))) (q (q (w 0x642fb8883009a 0x544286854d022e 0xac014818f030a 0x13c42d0402d87de) (w 0x1dc0f0853680ef 0x1534341877d044e 0xa405f81850046 0xe01680030056)) (q (w 0x6fa014c3ef037d 0x18a016c3ef032e 0x28c0168571016a 0x1444181970a46) (w 0x342016c50d0c16 0x65a03bc1970006 0xd342f340038006 0x3461f7816a8147)))) (q (q (q (w 0x54a08bc3ef027d 0xfbc0db413f87de 0x54e1f7835482a3 0x62000c0530001) (w 0xfbc21b401987de 0x14e029811082d7 0x8ea088c3ef0d39 0xfbc123417587de)) (q (w 0x2261f78088831f 0x7aa04fc3ef013d 0xfbc066419187de 0x6de1f782b4819b) (w 0xe447800300a1 0x27a0dfc0af01e5 0x39c3b5409f87ca 0x7861eb82fc81cf))) (q (q (w 0x53a04ec1290139 0xac0db414f8016 0x7a604c8150836f 0x1c9410b83a102e1) (w 0x4ee362813b041e 0x33a03fc07f0029 0x185a0b8c20b040e 0x195c0a841e983d2)) (q (w 0xf8c1448135009e 0x17fc0c281e50032 0x90c08c8147067e 0xde40db8379022a) (w 0x12fc0ec8276828f 0x51e1bc8115028e 0x12720f2c3e309f9 0x7f424f41eb903a))))) (q (q (q (q (w 0x12a414283ff0d0a 0x3fc25a80890046 0x39c09142018042 0x110c14c80e105a6) (w 0x1b140d4820f035a 0x6b2073c2010ee6 0x39a091c6c505a6 0x1efa036c5cd00da)) (q (w 0x207c24f882f03da 0x1d8c065815481cf 0x39c3928647025e 0x39e036881f01fe) (w 0x2c407fc2a500a1 0x39c01081d7025f 0x1d7c16e40e780da 0x3b4177415581ee))) (q (q (w 0x2744268165060e 0x5c4067823302ba 0xd4a04ec7730e4a 0x276011809d0276) (w 0x1fc01f820f029d 0x1dcc392809d004a 0x1b4073846f02aa 0x3a423740258212)) (q (w 0xfc0a7406d86ba 0x9c3d4807f0416 0x99c0aa87730d02 0x276012806d0e4a) (w 0x3cc11880d90145 0x12403f82dd02c2 0xc1c09580950c3a 0x8c2428725013a)))) (q (q (q (w 0x1b41338773018a 0x3140118123004a 0x1232012c02500da 0x1dcc15e404985ce) (w 0x1f4c2d2858680db 0x13c00c807f8b0a 0x1dcc01080c900ea 0x8203ac02500da)) (q (w 0x13c036801900fe 0x1d6012807501ea 0x1d0c3b68687099d 0x1d1a03fc6ff03ae) (w 0x864045825301c2 0x22e22180250a3a 0x1f4411987c70461 0x11b4005807f0116))) (q (q (w 0x12403a84ab01f6 0x8243de400b804a 0xda045c17f02fa 0xf4005808b00e6) (w 0x11b437f805d01ea 0x12403a84ab01f6 0x11b437f8079004a 0x12403a84ab01f6)) (q (w 0x3740b6400b804a 0x35400980378336 0xdb40448198807b 0x17b444280b50046) (w 0x8401e87730d1e 0xcfa01ec6ff0016 0x26c011836d05d2 0x110c37f8119110a))))))) (q (q (q (q (q (q (w 0x8401e80f3015a 0x51c15c403d8016 0x1eca039c6ff0e86 0x1d637f8743028e) (w 0x8c40bf819d02ad 0x1cc03a81e30466 0xda01ec03d105e 0xf6005803d001e)) (q (w 0x1ce23080fb093d 0xdb4028830d0b99 0x1e62e6805080eb 0xffc04d802300e9) (w 0x8406480d700e6 0x2c01e80250092 0x8c42c80748117 0x12401e80fb0016))) (q (q (w 0x20fc04d4075804a 0x12401080fb00ea 0x14203ac03d004a 0x173403984a907fe) (w 0xdbc182830d043a 0x124011836d0d4a 0x22c03a800f004a 0x1ca03ac00b007a)) (q (w 0x1ce01083df0182 0x25618281690355 0xdb41b881cb0301 0x12403a8073012a) (w 0x2c007803d004a 0xee04580f50076 0xc0403084b9037d 0x14a01dc03b007a)))) (q (q (q (w 0x7740ef81490296 0x11e186804680a7 0xdb41b882a10045 0xf4005803b008e) (w 0xf9c0fe86948077 0x11da023c03d0076 0x69a039c4b501f6 0x940248073061a)) (q (w 0x11c005803b007a 0x1040f3814e8017 0x7ec09c823100c2 0xf400587090196) (w 0x664126400b8076 0xa12012c24b05be 0x6e186801b02ce 0x1a01dc30f065d))) (q (q (w 0xf605581c301ca 0xf40e186c5012d 0xa14030803d800a 0x2a40d280230be6) (w 0x2c2ef85dd007e 0x1c740e482808083 0x1002008c0810022 0x1840e180070d8a)) (q (w 0x1e2ef85dd007e 0xde2020c0c50081 0x7cc119816f0fa6 0x221403c40478c6a) (w 0x12fc0c98047040a 0x1f4400c80110232 0x20ac02086ff0bde 0xfc02780a90042))))) (q (q (q (q (w 0x2c2ef80c30bba 0x4631e81108017 0x6ea01fc30f0261 0xd403c404182b2) (w 0xc5401340478016 0x65422c8046804f 0x7c02f800b007e 0x9e05780f3004e)) (q (w 0x1ac07582970821 0x24c10881410172 0xc4c077830f032a 0x2c0138125010e) (w 0x7c02f80af0012 0x11c40868584803f 0x7c07b40278a6a 0x68c071401f815e))) (q (q (w 0x2c07b80f30196 0x1600f80af000a 0xfe42c8107110d 0x1cbc173800500a2) (w 0x1637f800b003e 0x1600282a50041 0x1d1200fc0ff0041 0x119430b8133020e)) (q (w 0xb7c121800f0a52 0x74a023c0050016 0xb0405e802f0242 0x56c38582d10176) (w 0x18ec14e80050016 0xc3c1b880a9061e 0x1260528062805f 0x3c202fc0c30c01)))) (q (q (q (w 0xdbc1b682af04ee 0xb9c015803f0046 0x2c10a801f0016 0xcc401c403f803e) (w 0xd402488850d82 0x2c4438219020a 0xfc054801f000a 0xcba01ac01f0056)) (q (w 0x7c01a830f0056 0x7cc09f401f807e 0x6422280d0806b 0x38c08380f5009e) (w 0x3cc2d380a905ce 0x2c069868701ea 0xe600f80190e86 0x47c08385dd0f51))) (q (q (w 0x540308121023a 0x7c3a184c1008e 0x68a00ac0050016 0x51c00a802f009a) (w 0x1400580390982 0x3ca00ac01f0e86 0x654054807f1102 0x7c002800b010a)) (q (w 0x42c0374005802a 0x1164038872f00da 0x2c00f8015000a 0x2e1cf81b4800b) (w 0x1fd40a88185056d 0x221c0284015826a 0xbe1098050803f 0x149a01cc1530abd)))))) (q (q (q (q (q (w 0x3201fc52102ea 0x4228400d85f2 0xa40334001829a 0x18e0fb81b0808f) (w 0x120a035c17b022d 0x30428e406d83c2 0x1ce434805080df 0x1d6005812b02c5)) (q (w 0x11a040c82700a1 0x44c0004047800a 0x8c402f80f28003 0x1f040a881b90132) (w 0x234221405f8316 0x142042c2050342 0x1c0d840879076 0x98c38f801910ca))) (q (q (w 0x9241e088571056 0xff4437887110e6 0xf7c037809b0162 0x1040948042800f) (w 0x146c31e805e8083 0x472021c08f07be 0x1bbc0d281d5007a 0x8c02480a90be6)) (q (w 0xf0441a80631056 0x21440cb8869054e 0x3fc109800701fe 0xd4a003c0ff0432) (w 0xe5410b882900fa 0x540c6403d810a 0x1c1458050802b 0xf42e64049904e)))) (q (q (q (w 0x1c024883b00a2 0xcfc149809a800f 0x4c12182450886 0x782024c007007b) (w 0x2242ce406384c2 0x14a037c02b036e 0x1594025847700aa 0xfe044803f0b2a)) (q (w 0x21640bc805701a1 0x4d401f807710a2 0x16744348088807f 0xe743cb8137007e) (w 0x1a54093839f03e6 0xc3c18280f10546 0x17cc14280190082 0xdb41b782290036))) (q (q (w 0x6e037802304ee 0xfe41a816b0425 0x214442c88630031 0x6c40e280ff032e) (w 0xa9403980418036 0x12e024806f04ee 0x214441a80630425 0xa2029c1b101fe)) (q (w 0x6c4025805310d2 0x7fa00dc0490036 0xa840ff404b83f2 0x1e94186803706da) (w 0x10c00c4037838e 0xf402580370362 0x6e024801b007b 0x20b4000814b0199))))) (q (q (q (q (w 0x86c3a7822304ca 0x10e09a809f071e 0x403280a10039 0xc643fa835b0fa6) (w 0x15841c480df08e6 0x11da00ec135013e 0x74021856510c6 0x145c2e88460803b)) (q (w 0x12e00280668087 0xf94021805f0039 0x754028401d826a 0x12c1f2882b0e3e) (w 0xa2021c7d10092 0x72014c135007e 0x12402580290086 0x16644348038803b))) (q (q (w 0xf9400c801d0b0a 0x11a00ec0490096 0x7600e80490162 0x7427e8021000d) (w 0x21a40208052800f 0x6c002800700f2 0x1bc13b401b825e 0xf4003401b8036)) (q (w 0x1734043401b8036 0x218c087401d8036 0x6427f803708be 0x142c00384fd041a) (w 0x1e00d850d003a 0x6e28581d909ed 0xba00ec5c7032d 0x1c00f4029854a)))) (q (q (q (w 0x1ac236401f854a 0x65c3798018805f 0x6400f80c7037a 0x14dc3138068803f) (w 0x65a01bc0070a6a 0xdc07f88690696 0x6400f80050096 0x156c2da874e806f)) (q (w 0x12c01b85850b0e 0x31a00fc019003e 0x5dc2ce852703b6 0xde003853b0b42) (w 0x16404f80010fe9 0xdc025835b00b6 0x16842ce87c5054e 0x7c293858b0aca))) (q (q (w 0x1b2000c0b70032 0x1c443401f8c4e 0x3fc00c801d006f 0x216417a819a803b) (w 0x21441c78863030e 0x21a40cb8037037a 0x7407f80190096 0x3fc01582770002)) (q (w 0x20c0e640018052 0x8c03a401d84da 0x4b41a6800a8053 0x4bc000401d803a) (w 0x7cc35582268003 0xd243524037835e 0xe600284170892 0xf624980fd0961))))))))) (q (q (q (q (q (q (w 0x67a00dc0010035 0x143400b849d02ee 0x400384f909ee 0xfe0008504802f) (w 0x13fc41d8037018d 0x6c000800709f2 0x428640078032 0x7d2003c03f000e)) (q (w 0x1a00dc21f0046 0x14da003c019002e 0x840034017807a 0x1e0eb80018002) (w 0x201bc0bf0001 0x34c000403d827a 0x1060658000807f 0x2021c1ef0001))) (q (q (w 0x7f4000404783e2 0x14630680008093 0x1db2029c3750001 0x12f40004007800e) (w 0x15e3a1800080ab 0x202cc2250001 0x1164000405f9106 0x136026800080c7)) (q (w 0x2032c7830001 0x244000406785c6 0x1ae43e800080d3 0x2036c8810001) (w 0x1fc000406f8eae 0x1ce01580808003 0xe4a003c06d000d 0x60c33f406d828a)))) (q (q (q (w 0x14ea03ac15b0562 0x134417d401f803e 0xb7c29886270906 0x11e08a804680ef) (w 0x14d423188630a6d 0x46c02140798a56 0x102c01b80590732 0x50c0b1806703a2)) (q (w 0xde17b815f0456 0xa021c1c10205 0x1fe00c80598de6 0xd9a040c0730051) (w 0x1da042c081084e 0x1de042810f0bfa 0x2162d387ff0fa5 0x14d403980190036))) (q (q (w 0xbd403a83708037 0x43c268807904ea 0x13e403980190036 0x15407a401b80ee) (w 0x15c37f805581c6 0x6429a81350506 0x15c00f810e80af 0x6e00d84f90a56)) (q (w 0x1a9c0da804d069d 0xdc1ca839b0f0e 0x42c038401f85ee 0x1cc040801e80af) (w 0x6c0028058803f 0x16600f84270032 0x1c61c481e10b41 0x64379850d0926))))) (q (q (q (q (w 0x6c00c819100ae 0x164087801f084e 0x57c0218036803f 0xde00f808100e6) (w 0xdc213807f0035 0x6437980708087 0x15c379849280af 0x6c021810f0032)) (q (w 0x1292021c037084e 0x12c07e84af053e 0x15c0d9849080af 0x66c00b803305ea) (w 0x6400d803900d6 0xdc0218427003e 0x8443b8018802f 0x5c286851108fe))) (q (q (w 0x1a200bc01b006e 0x1a1200dc0170102 0x5c0248023050a 0x5c034801b00e6) (w 0x19c1d08216802f 0x1cc0418143039a 0x9f4036401b802e 0x1cc00d82f6803f)) (q (w 0xce00b83210037 0x7600b80730039 0x1e2402f86870881 0x9c40c4402d805a) (w 0x88400f807b00f2 0xce403381cf00fa 0x2c14682950e8e 0xbd4096831b021e)))) (q (q (q (w 0x7400d82f70052 0x1cc0af80170032 0x131c3dd833c8017 0xc00085dd00ba) (w 0x600b80510f12 0xde4263804f10e9 0x1443c4868701ea 0x8ba00dc10f002e)) (q (w 0x1cc01f803d0232 0x1a1c00d84ce803b 0x4016801d0037 0x5c3c4806b00a2) (w 0x13e404285348003 0xa6301802e803f 0x12d42c080b308ed 0x171c0f584fe805f))) (q (q (w 0xc014802f0022 0x6400f801700c6 0x624006802e8007 0x40058003021e) (w 0x3e4001810f008a 0x1ac00580190002 0xe12086f28003 0x6a005c02d002d)) (q (w 0x2c00380170f12 0x402880050f12 0x10421a4007802e 0x6542ae80f906b6) (w 0x40258007004e 0x1e01e80468003 0x5c0e2801f0031 0x1cc01d400b8002)))))) (q (q (q (q (w 0xc239400d802e 0x168443185648007 0x29c00e40118b3a 0x5c02880f701ea) (w 0x6421280108037 0x640e280030062 0x13c087800b0066 0x400b800d0036)) (q (w 0x15407185c88007 0xd4032400b80a2 0xcac238400d80c2 0x7e239844508ce) (w 0x12c425788630949 0x7c013c04b0202 0x743438006803f 0x5c02880730f12))) (q (q (w 0x1bc0134007800a 0xa8c006827b014e 0xc8416c83710372 0x13c02580170032) (w 0x36a00ec0050036 0x4200fc04b003e 0x29c0068241037a 0x6c00e801f00de)) (q (w 0x2c010804b000a 0xc00385a7002e 0x14a000c0190002 0x12400b82310be6) (w 0x1a403980230002 0xe12280018002 0x2002c0090001 0x3c00040078486)))) (q (q (q (w 0x2e00980008013 0x2006c4c30001 0x2c0a3400f8a8a 0x1eea008c009000a) (w 0x150c1538173009a 0x24008853d0882 0x46000800b000a 0x8b2009c1e50001)) (q (w 0x13c02d80f70132 0x150c008804b10ea 0x152c00984410a7a 0x4007800d0a82) (w 0x3600580050012 0x1fec0f480690a51 0x68409a81850aaa 0x4c01584fd067e))) (q (q (w 0x1c00180010a96 0x14fc0c780248007 0x152c001800d0882 0x2c00480050002) (w 0xd6c1d187d28007 0x3dc04c8014800f 0x1d3c1308007009e 0x4c220853d0006)) (w 0x14004800b0a96 0x6400084fd0002 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h79 h80 h91 h95 h109 h111 h117 h123 h126 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u125 := (R u127 (R u126 (R u117 Z3152 117) 126) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3343 u209 209)
  have u136 := (R Z3397 u213 213)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2576098 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u126 Z1533 126),(R u126 Z3220 126),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z437 65),Z1854,Z3924,(R u65 Z437 65)⟩,⟨Z791,Z2240,(R Z4039 u91 91),Z791⟩,⟨(R (R Z1230 u87 87) u120 120),(R u98 (R u82 Z2586 82) 98),(R Z4131 u109 109),(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z116 65),(R u63 Z1571 63),(R u63 Z3242 63),(R u65 Z116 65)⟩,⟨Z532,(R (R Z1984 u55 55) u167 167),Z3946,Z532⟩,⟨(R u82 Z903 82),Z2268,(R Z4059 u115 115),(R u82 Z903 82)⟩,⟨(R u82 Z1322 82),(R u126 (R u117 Z2788 117) 126),(R Z4163 u120 120),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u98 (R u65 Z1692 65) 98),Z3517,(R u65 Z232 65)⟩,⟨(R Z617 u80 80),Z2094,Z3988,(R Z617 u80 80)⟩,⟨(R u82 Z1010 82),(R u126 Z2367 126),(R Z4084 u109 109),(R u82 Z1010 82)⟩,⟨Z1413,(R Z2990 u62 62),Z1413,Z1413⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z1763,Z3902,(R (R Z349 u87 87) u103 103)⟩,⟨Z717,(R Z2191 u171 171),(R Z4021 u87 87),Z717⟩,⟨(R u82 Z1119 82),(R Z2456 u176 176),(R (R Z4110 u103 103) u120 120),(R u82 Z1119 82)⟩,⟨Z1478,(R u63 Z3035 63),Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u126 Z1539 126),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u65 Z27 65)⟩,⟨(R u65 Z449 65),(R u98 Z1932 98),Z3929,(R u65 Z449 65)⟩,⟨Z795,Z2253,(R Z4043 u91 91),Z795⟩,⟨Z1247,(R (R Z2619 u55 55) u179 179),Z4138,Z1247⟩⟩,⟨⟨(R u65 Z129 65),(R Z1630 u160 160),(R u63 Z3269 63),(R u65 Z129 65)⟩,⟨(R u79 Z545 79),Z2020,(R Z3951 u109 109),(R u79 Z545 79)⟩,⟨(R u82 Z910 82),Z2273,Z4066,(R u82 Z910 82)⟩,⟨(R u82 Z1329 82),Z2932,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z293,(R u98 Z1730 98),Z3639,Z293⟩,⟨(R u79 Z646 79),Z2117,Z3995,(R u79 Z646 79)⟩,⟨Z1025,(R u126 Z2371 126),(R Z4091 u115 115),Z1025⟩,⟨Z1437,(R u126 Z2997 126),Z1437,Z1437⟩⟩,⟨⟨(R Z378 u136 136),Z1799,Z3907,(R Z378 u136 136)⟩,⟨(R Z721 u80 80),Z2200,(R Z4025 u87 87),(R Z721 u80 80)⟩,⟨(R (R Z1153 u55 55) u151 151),Z2472,Z4115,(R (R Z1153 u55 55) u151 151)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z3092 u188 188),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z1545 126),(R (R u126 Z3229 126) u128 128),(R u65 Z31 65)⟩,⟨Z491,(R u98 Z1944 98),(R Z3934 u115 115),Z491⟩,⟨(R u18 (R u1 Z838 1) 18),Z2257,(R Z4048 u91 91),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1280,Z2693,Z4147,Z1280⟩⟩,⟨⟨Z185,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z3273 63),Z185⟩,⟨(R Z562 u91 91),Z2055,(R Z3957 u120 120),(R Z562 u91 91)⟩,⟨Z922,(R Z2297 u173 173),Z4070,Z922⟩,⟨(R Z1363 u155 155),Z2948,(R Z1363 u155 155),(R Z1363 u155 155)⟩⟩,⟨⟨Z304,(R u98 Z1736 98),Z3774,Z304⟩,⟨(R u79 Z656 79),(R u98 Z2152 98),(R Z4006 u115 115),(R u79 Z656 79)⟩,⟨(R u117 Z1069 117),(R u63 Z2385 63),Z4098,(R u117 Z1069 117)⟩,⟨(R Z1441 u91 91),Z3015,(R Z1441 u91 91),(R Z1441 u91 91)⟩⟩,⟨⟨Z398,(R u98 Z1829 98),(R Z3912 u115 115),Z398⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R (R Z2221 u111 111) u123 123),(R (R Z4030 u87 87) u120 120),(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨Z1184,(R (R (R Z2486 u80 80) u111 111) u128 128),(R Z4120 u120 120),Z1184⟩,⟨(R (R Z1499 u95 95) u125 125),Z3113,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z1560 63),(R u63 Z3236 63),(R u1 Z102 1)⟩,⟨Z512,Z1959,Z3942,Z512⟩,⟨(R u82 (R u65 Z866 65) 82),Z2262,Z4054,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u18 Z1299 18),(R u117 Z2733 117),(R (R Z4154 u115 115) u120 120),(R u18 Z1299 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u34 (R u1 Z1666 1) 34),Z3324,(R u1 Z205 1)⟩,⟨(R Z612 u80 80),Z2065,(R Z3982 u87 87),(R Z612 u80 80)⟩,⟨(R u18 Z984 18),Z2329,Z4076,(R u18 Z984 18)⟩,⟨Z1394,(R (R Z2961 u123 123) u125 125),Z1394,Z1394⟩⟩,⟨⟨Z316,(R u98 Z1742 98),Z3896,Z316⟩,⟨Z705,(R u98 Z2160 98),(R (R Z4017 u87 87) u91 91),Z705⟩,⟨(R u82 Z1107 82),(R u63 Z2396 63),(R (R Z4104 u103 103) u109 109),(R u82 Z1107 82)⟩,⟨Z1452,(R u63 Z3025 63),Z1452,Z1452⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1839 98),Z3918,(R Z403 u80 80)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2229,(R Z4035 u91 91),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1192,(R u34 (R u18 Z2551 18) 34),(R Z4126 u109 109),Z1192⟩,⟨Z1528,(R (R Z3122 u123 123) u128 128),Z1528,Z1528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u126 Z1535 126),(R u126 Z3221 126),(R u65 Z24 65)⟩,⟨(R u65 Z443 65),Z1867,Z3925,(R u65 Z443 65)⟩,⟨Z792,Z2242,(R (R Z4040 u91 91) u109 109),Z792⟩,⟨(R (R Z1231 u87 87) u120 120),(R u98 (R u82 Z2587 82) 98),Z4134,(R (R Z1231 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z118 65),Z1606,(R u63 Z3243 63),(R u65 Z118 65)⟩,⟨(R u79 Z539 79),Z2011,Z3948,(R u79 Z539 79)⟩,⟨(R u82 Z906 82),Z2269,(R Z4061 u120 120),(R u82 Z906 82)⟩,⟨(R u82 Z1323 82),Z2878,Z4165,(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R u65 Z1694 65) 98),Z3559,(R u65 Z237 65)⟩,⟨Z618,Z2106,Z3990,Z618⟩,⟨(R u82 Z1011 82),Z2368,Z4086,(R u82 Z1011 82)⟩,⟨Z1432,(R u126 Z2992 126),Z1432,Z1432⟩⟩,⟨⟨Z353,Z1765,Z3903,Z353⟩,⟨(R Z718 u80 80),(R Z2193 u171 171),(R (R Z4022 u87 87) u103 103),(R Z718 u80 80)⟩,⟨(R u82 Z1120 82),(R Z2458 u176 176),(R Z4111 u103 103),(R u82 Z1120 82)⟩,⟨Z1479,(R u63 Z3036 63),Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1540,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u65 Z28 65)⟩,⟨(R u65 Z450 65),(R u98 Z1936 98),(R Z3930 u109 109),(R u65 Z450 65)⟩,⟨Z796,Z2254,(R (R Z4044 u91 91) u115 115),Z796⟩,⟨Z1248,(R (R Z2620 u55 55) u179 179),Z4139,Z1248⟩⟩,⟨⟨Z141,(R Z1631 u160 160),(R u63 Z3270 63),Z141⟩,⟨Z547,Z2021,Z3952,Z547⟩,⟨(R u82 Z912 82),Z2275,(R Z4067 u103 103),(R u82 Z912 82)⟩,⟨(R u82 Z1331 82),(R Z2935 u185 185),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1731 98),Z3756,(R Z296 u66 66)⟩,⟨(R u79 Z647 79),(R u98 Z2145 98),Z3996,(R u79 Z647 79)⟩,⟨Z1037,(R u126 Z2374 126),(R Z4092 u115 115),Z1037⟩,⟨Z1438,(R u126 Z2998 126),Z1438,Z1438⟩⟩,⟨⟨Z382,(R u98 Z1826 98),(R Z3908 u109 109),Z382⟩,⟨(R Z723 u80 80),(R (R Z2217 u111 111) u123 123),(R Z4026 u87 87),(R Z723 u80 80)⟩,⟨(R (R Z1154 u55 55) u151 151),(R (R Z2482 u111 111) u128 128),Z4116,(R (R Z1154 u55 55) u151 151)⟩,⟨(R (R Z1496 u95 95) u125 125),(R Z3093 u188 188),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z1546 126),(R u63 Z3232 63),(R u65 Z32 65)⟩,⟨Z497,(R u98 Z1948 98),(R Z3936 u120 120),Z497⟩,⟨(R u18 (R u1 Z840 1) 18),Z2258,Z4050,(R u18 (R u1 Z840 1) 18)⟩,⟨(R Z1282 u91 91),(R (R Z2696 u115 115) u120 120),Z4148,(R Z1282 u91 91)⟩⟩,⟨⟨Z187,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z3274 63),Z187⟩,⟨Z595,(R (R Z2058 u103 103) u120 120),Z3958,Z595⟩,⟨Z934,(R Z2299 u173 173),Z4072,Z934⟩,⟨(R Z1364 u155 155),Z2958,(R Z1364 u155 155),(R Z1364 u155 155)⟩⟩,⟨⟨Z306,(R u98 Z1737 98),Z3848,Z306⟩,⟨(R u79 Z658 79),(R u98 Z2154 98),(R Z4010 u120 120),(R u79 Z658 79)⟩,⟨(R Z1070 u87 87),(R u63 Z2388 63),Z4099,(R Z1070 u87 87)⟩,⟨(R Z1442 u91 91),(R u63 Z3019 63),(R Z1442 u91 91),(R Z1442 u91 91)⟩⟩,⟨⟨(R Z400 u80 80),(R u98 Z1836 98),(R Z3914 u120 120),(R Z400 u80 80)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R (R Z2222 u111 111) u123 123),(R Z4031 u87 87),(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨Z1187,Z2488,Z4121,Z1187⟩,⟨Z1500,(R (R Z3118 u123 123) u128 128),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z1562 63),(R u63 Z3237 63),(R u1 Z103 1)⟩,⟨Z516,(R (R Z1979 u55 55) u167 167),(R Z3943 u87 87),Z516⟩,⟨(R u18 (R Z900 u2 2) 18),Z2265,(R Z4055 u109 109),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u18 Z1303 18),(R u119 (R u117 Z2739 117) 119),(R Z4155 u115 115),(R u18 Z1303 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u34 (R u1 Z1668 1) 34),Z3327,(R u65 Z221 65)⟩,⟨(R Z613 u80 80),Z2076,(R Z3983 u91 91),(R Z613 u80 80)⟩,⟨(R u82 Z1007 82),Z2330,Z4077,(R u82 Z1007 82)⟩,⟨Z1400,(R Z2963 u125 125),Z1400,Z1400⟩⟩,⟨⟨Z319,(R u98 (R Z1745 u66 66) 98),Z3899,Z319⟩,⟨Z706,(R u98 Z2161 98),(R Z4018 u87 87),Z706⟩,⟨(R u82 Z1113 82),(R u63 Z2399 63),(R Z4105 u103 103),(R u82 Z1113 82)⟩,⟨Z1456,(R u63 Z3029 63),Z1456,Z1456⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1840 98),Z3921,(R Z405 u80 80)⟩,⟨Z788,Z2230,(R Z4036 u91 91),Z788⟩,⟨Z1202,(R u34 (R u18 Z2561 18) 34),(R (R Z4127 u109 109) u115 115),Z1202⟩,⟨Z1529,(R u63 Z3136 63),Z1529,Z1529⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u126 Z1536 126),(R u126 Z3222 126),(R u65 Z25 65)⟩,⟨(R u65 Z446 65),(R (R Z1900 u103 103) u109 109),Z3927,(R u65 Z446 65)⟩,⟨Z793,Z2250,(R Z4041 u91 91),Z793⟩,⟨Z1235,(R (R Z2615 u55 55) u179 179),(R Z4135 u115 115),Z1235⟩⟩,⟨⟨(R u65 Z125 65),(R Z1628 u160 160),(R u63 Z3246 63),(R u65 Z125 65)⟩,⟨Z542,Z2013,(R Z3949 u103 103),Z542⟩,⟨(R u82 Z907 82),Z2270,Z4062,(R u82 Z907 82)⟩,⟨(R u82 Z1325 82),Z2912,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u98 (R u65 Z1695 65) 98),Z3613,(R u65 Z238 65)⟩,⟨Z628,(R Z2112 u109 109),Z3992,Z628⟩,⟨(R u82 Z1012 82),(R u126 Z2369 126),Z4089,(R u82 Z1012 82)⟩,⟨Z1433,Z2994,Z1433,Z1433⟩⟩,⟨⟨Z372,Z1766,Z3905,Z372⟩,⟨(R Z719 u80 80),(R Z2195 u171 171),(R Z4023 u87 87),(R Z719 u80 80)⟩,⟨(R u82 Z1121 82),(R Z2459 u176 176),(R Z4112 u103 103),(R u82 Z1121 82)⟩,⟨Z1490,(R u63 Z3037 63),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z1541 126),(R (R u126 (R Z3226 u125 125) 126) u128 128),(R u65 Z29 65)⟩,⟨(R u65 Z452 65),(R u98 Z1942 98),Z3931,(R u65 Z452 65)⟩,⟨Z797,Z2255,(R (R Z4046 u91 91) u120 120),Z797⟩,⟨Z1260,Z2647,(R Z4142 u115 115),Z1260⟩⟩,⟨⟨Z175,Z1643,(R u63 Z3271 63),Z175⟩,⟨(R u79 Z551 79),Z2031,Z3954,(R u79 Z551 79)⟩,⟨(R u82 Z914 82),Z2281,Z4068,(R u82 Z914 82)⟩,⟨(R u82 Z1332 82),Z2946,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1732 98),Z3765,(R Z298 u66 66)⟩,⟨Z650,(R u98 Z2148 98),(R Z3998 u109 109),Z650⟩,⟨(R Z1048 u53 53),(R u126 Z2375 126),(R Z4096 u120 120),(R Z1048 u53 53)⟩,⟨Z1439,(R u126 Z3003 126),Z1439,Z1439⟩⟩,⟨⟨Z383,(R u98 Z1827 98),Z3909,Z383⟩,⟨(R u79 Z761 79),(R Z2218 u111 111),(R Z4027 u87 87),(R u79 Z761 79)⟩,⟨(R (R Z1155 u55 55) u151 151),(R (R (R Z2484 u80 80) u111 111) u128 128),Z4117,(R (R Z1155 u55 55) u151 151)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z3094 u188 188),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1547,(R u63 Z3233 63),(R (R u65 Z34 65) u66 66)⟩,⟨(R Z509 u66 66),(R u98 Z1949 98),Z3937,(R Z509 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2259,Z4052,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1285 u91 91),(R u119 (R u117 Z2727 117) 119),Z4149,(R Z1285 u91 91)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R Z1657 u80 80) u95 95) u128 128),Z3317,(R Z190 u66 66)⟩,⟨Z601,(R (R Z2060 u103 103) u120 120),Z3959,Z601⟩,⟨Z935,(R Z2300 u173 173),(R Z4073 u115 115),Z935⟩,⟨(R Z1366 u155 155),(R (R Z2959 u123 123) u125 125),(R Z1366 u155 155),(R Z1366 u155 155)⟩⟩,⟨⟨Z307,(R u98 Z1739 98),Z3866,Z307⟩,⟨(R Z669 u109 109),(R u98 Z2157 98),Z4012,(R Z669 u109 109)⟩,⟨(R u18 Z1093 18),(R u63 Z2390 63),Z4100,(R u18 Z1093 18)⟩,⟨(R Z1444 u91 91),(R u63 Z3023 63),(R Z1444 u91 91),(R Z1444 u91 91)⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1837 98),Z3915,(R Z401 u80 80)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2223,(R Z4032 u87 87),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1190,(R Z2513 u53 53),Z4122,Z1190⟩,⟨Z1503,(R (R Z3119 u123 123) u128 128),Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R Z113 u131 131),(R u63 Z1566 63),(R u63 Z3239 63),(R Z113 u131 131)⟩,⟨Z522,(R (R Z1982 u55 55) u167 167),(R Z3944 u91 91),Z522⟩,⟨(R u82 Z901 82),Z2266,Z4056,(R u82 Z901 82)⟩,⟨(R u82 Z1316 82),(R (R u117 Z2751 117) u125 125),(R Z4156 u115 115),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u34 (R u1 Z1669 1) 34),Z3488,(R u65 Z225 65)⟩,⟨(R Z614 u80 80),Z2077,(R Z3984 u91 91),(R Z614 u80 80)⟩,⟨(R u82 Z1008 82),Z2331,(R Z4080 u103 103),(R u82 Z1008 82)⟩,⟨Z1401,(R (R Z2964 u123 123) u125 125),Z1401,Z1401⟩⟩,⟨⟨(R u79 Z328 79),Z1746,(R Z3900 u87 87),(R u79 Z328 79)⟩,⟨Z715,(R u98 Z2163 98),(R Z4019 u87 87),Z715⟩,⟨(R u82 Z1114 82),Z2435,(R Z4107 u103 103),(R u82 Z1114 82)⟩,⟨(R Z1470 u157 157),(R u63 Z3030 63),(R Z1470 u157 157),(R Z1470 u157 157)⟩⟩,⟨⟨(R u1 Z420 1),(R u98 Z1841 98),(R Z3922 u87 87),(R u1 Z420 1)⟩,⟨Z789,Z2233,(R Z4037 u91 91),Z789⟩,⟨Z1222,(R u98 (R u82 Z2577 82) 98),(R (R Z4129 u109 109) u120 120),Z1222⟩,⟨(R u126 Z1530 126),(R u63 Z3137 63),(R u126 Z1530 126),(R u126 Z1530 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1538,(R u126 Z3223 126),(R u65 Z26 65)⟩,⟨(R u65 Z447 65),Z1905,(R Z3928 u103 103),(R u65 Z447 65)⟩,⟨Z794,Z2252,(R Z4042 u91 91),Z794⟩,⟨Z1236,(R (R Z2616 u55 55) u179 179),(R Z4137 u120 120),Z1236⟩⟩,⟨⟨(R u65 Z127 65),(R Z1629 u160 160),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u65 Z127 65)⟩,⟨(R u79 Z543 79),Z2019,Z3950,(R u79 Z543 79)⟩,⟨(R u82 Z909 82),Z2271,Z4063,(R u82 Z909 82)⟩,⟨(R u82 Z1328 82),Z2919,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z275,(R u34 (R Z1729 u2 2) 34),Z3632,Z275⟩,⟨(R u79 Z645 79),(R Z2115 u109 109),(R Z3994 u103 103),(R u79 Z645 79)⟩,⟨Z1023,Z2370,Z4090,Z1023⟩,⟨Z1436,Z2995,Z1436,Z1436⟩⟩,⟨⟨(R Z377 u136 136),(R (R Z1795 u103 103) u115 115),(R Z3906 u103 103),(R Z377 u136 136)⟩,⟨(R Z720 u80 80),(R Z2196 u171 171),(R (R Z4024 u87 87) u109 109),(R Z720 u80 80)⟩,⟨(R (R Z1151 u55 55) u151 151),(R Z2460 u176 176),(R Z4114 u109 109),(R (R Z1151 u55 55) u151 151)⟩,⟨(R Z1494 u95 95),Z3071,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z1542 126),(R (R u126 (R Z3227 u125 125) 126) u128 128),(R u65 Z30 65)⟩,⟨Z486,(R u98 Z1943 98),Z3933,Z486⟩,⟨(R u18 (R u1 Z836 1) 18),Z2256,(R Z4047 u91 91),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1268,Z2652,(R Z4146 u120 120),Z1268⟩⟩,⟨⟨Z184,(R (R Z1654 u95 95) u128 128),(R u63 Z3272 63),Z184⟩,⟨(R u79 Z556 79),Z2052,(R Z3955 u115 115),(R u79 Z556 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2282,(R Z4069 u109 109),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1334 82),Z2947,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z300,(R u98 Z1735 98),Z3773,Z300⟩,⟨Z652,(R u98 Z2151 98),Z4000,Z652⟩,⟨(R u117 Z1058 117),(R Z2377 u109 109),Z4097,(R u117 Z1058 117)⟩,⟨Z1440,(R u126 Z3004 126),Z1440,Z1440⟩⟩,⟨⟨Z386,(R u98 Z1828 98),Z3911,Z386⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R Z2219 u111 111) u123 123),(R (R Z4028 u87 87) u115 115),(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨Z1182,(R (R (R Z2485 u80 80) u111 111) u128 128),(R Z4118 u115 115),Z1182⟩,⟨(R Z1498 u125 125),(R Z3096 u188 188),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z1557 63),(R u63 Z3235 63),Z88⟩,⟨(R Z510 u66 66),(R u98 Z1950 98),Z3938,(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2261,(R Z4053 u103 103),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u18 Z1297 18),(R u119 (R u117 Z2730 117) 119),Z4150,(R u18 Z1297 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u34 (R u1 Z1663 1) 34),Z3318,(R Z191 u66 66)⟩,⟨Z607,Z2064,(R Z3981 u87 87),Z607⟩,⟨Z970,(R Z2302 u173 173),(R Z4075 u120 120),Z970⟩,⟨(R Z1367 u155 155),(R (R Z2960 u123 123) u125 125),(R Z1367 u155 155),(R Z1367 u155 155)⟩⟩,⟨⟨Z310,(R u98 Z1740 98),Z3895,Z310⟩,⟨Z704,(R u98 Z2158 98),Z4014,Z704⟩,⟨(R u82 Z1103 82),(R u63 Z2394 63),(R Z4103 u103 103),(R u82 Z1103 82)⟩,⟨Z1447,(R u63 Z3024 63),Z1447,Z1447⟩⟩,⟨⟨Z402,(R u98 Z1838 98),Z3916,Z402⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z2228,(R Z4034 u91 91),(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨Z1191,(R Z2538 u115 115),(R Z4124 u109 109),Z1191⟩,⟨Z1527,(R (R Z3120 u123 123) u128 128),Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u63 Z1568 63),(R u63 Z3240 63),(R u65 Z115 65)⟩,⟨Z528,(R (R Z1983 u55 55) u167 167),Z3945,Z528⟩,⟨(R u82 Z902 82),Z2267,Z4058,(R u82 Z902 82)⟩,⟨(R u82 Z1319 82),(R u126 (R u117 Z2787 117) 126),(R Z4162 u120 120),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u98 (R u65 Z1689 65) 98),Z3493,(R u65 Z231 65)⟩,⟨(R Z616 u80 80),Z2093,Z3986,(R Z616 u80 80)⟩,⟨(R u82 Z1009 82),Z2333,Z4082,(R u82 Z1009 82)⟩,⟨Z1404,Z2965,Z1404,Z1404⟩⟩,⟨⟨(R u79 Z331 79),Z1751,(R Z3901 u91 91),(R u79 Z331 79)⟩,⟨Z716,Z2170,(R Z4020 u87 87),Z716⟩,⟨(R u82 Z1115 82),Z2453,(R (R Z4108 u103 103) u115 115),(R u82 Z1115 82)⟩,⟨(R Z1471 u157 157),(R u63 Z3031 63),(R Z1471 u157 157),(R Z1471 u157 157)⟩⟩,⟨⟨(R u65 Z434 65),Z1852,(R Z3923 u91 91),(R u65 Z434 65)⟩,⟨Z790,Z2235,(R (R Z4038 u91 91) u103 103),Z790⟩,⟨Z1225,(R u98 (R u82 Z2583 82) 98),(R Z4130 u109 109),Z1225⟩,⟨Z1532,(R u63 Z3140 63),Z1532,Z1532⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
