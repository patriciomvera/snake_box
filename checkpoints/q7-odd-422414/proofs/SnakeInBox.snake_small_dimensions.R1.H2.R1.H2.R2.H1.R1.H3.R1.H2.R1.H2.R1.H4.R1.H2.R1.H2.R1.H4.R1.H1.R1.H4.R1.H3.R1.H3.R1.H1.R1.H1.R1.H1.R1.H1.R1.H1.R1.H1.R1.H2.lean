import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 3178861) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 58827831877675) (lf 136355683172466) (lf 58827831877675) (lf 58827831877675)) (lf 99740291233316286277107722) (lf 132507057627309)) (node (node (lf 25840603750407) (lf 138548129792016) (lf 25840603750407) (lf 25840603750407)) (lf 132504104607913) (lf 63228026183699) (lf 1135043461982863540)) (node (node (lf 84122774184073) (lf 1753123) (lf 84122774184073) (lf 84122774184073)) (lf 1515577) (lf 121510733373595) (lf 8658067553)) (node (node (lf 6509797401) (lf 126456722931776) (lf 6509797401) (lf 6509797401)) (lf 1135009372759752860) (lf 13208400238163494748198) (lf 3522875))) (node (node (node (lf 10134560903) (lf 3539315) (lf 10134560903) (lf 10134560903)) (lf 8633859947400709554314) (lf 7315628109) (lf 1080992568866095278)) (node (node (lf 114910844559501) (lf 136349643374616) (lf 114910844559501) (lf 114910844559501)) (lf 133602945179827) (lf 1744981) (lf 66528305946681)) (node (node (lf 32437673631771) (lf 16912769148) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297269) (lf 68725987057693) (lf 3416479)) (node (node (lf 1859747) (lf 14362984526) (lf 1859747) (lf 1859747)) (lf 12953518256) (lf 66528037642281) (lf 3244363))) (node (node (node (lf 900812294115631238) (lf 3416479) (lf 900812294115631238) (lf 900812294115631238)) (lf 11142112670088899674150) (lf 12322848423588720623630) (lf 64329148555347)) (node (node (lf 10403111059) (lf 128653330300956) (lf 10403111059) (lf 10403111059)) (lf 11363716797751741530132) (lf 119311441748119) (lf 8389615723)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (lf 9150449853405299277976) (lf 6510338079) (lf 3293473)) (node (node (lf 88858040197222780681601030) (lf 16644751480) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12027628456416746422278) (lf 59930565173323) (lf 3440987))) (node (node (node (lf 13624369291) (lf 10939924496) (lf 13624369291) (lf 13624369291)) (lf 62126769446953) (lf 62127843434513) (lf 68727597867123)) (node (node (lf 30238247673875) (lf 827422) (lf 30238247673875) (lf 30238247673875)) (lf 65424633258023) (lf 136903762043093) (lf 16980549853)) (node (node (lf 4228112411) (lf 14362820666) (lf 4228112411) (lf 4228112411)) (lf 12953542829) (lf 128658297348258) (lf 3522863)) (node (node (lf 7046832169) (lf 16912449632) (lf 7046832169) (lf 7046832169)) (lf 15638012103) (lf 62129722712141) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 120410282221707) (lf 1080994218401956012)) (node (node (lf 113809185431691) (lf 95667712540696) (lf 113809185431691) (lf 113809185431691)) (lf 8855234388183685070992) (lf 120410953392339) (lf 8121147507)) (node (node (lf 119307280507017) (lf 786467) (lf 119307280507017) (lf 119307280507017)) (lf 35737953558569) (lf 120960977617050) (lf 8658034753)) (node (node (lf 6509764625) (lf 136352327729216) (lf 6509764625) (lf 6509764625)) (lf 4362592303) (lf 128108608413863) (lf 3522881))) (node (node (node (lf 13355835527) (lf 3252619) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 13758980237) (lf 62129722695729)) (node (node (lf 936845489248256140) (lf 10940022812) (lf 936845489248256140) (lf 936845489248256140)) (lf 133603213631667) (lf 7852466261) (lf 113643749955258445145505848)) (node (node (lf 50031738724379) (lf 11677491246) (lf 50031738724379) (lf 50031738724379)) (lf 101717107875993) (lf 139103053766861) (lf 3547567)) (node (node (lf 1417385) (lf 128656685744206) (lf 1417385) (lf 1417385)) (lf 811075) (lf 136904835915977) (lf 3440975))) (node (node (node (lf 5033287691) (lf 3539325) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 14027448519) (lf 111830139851395719213367346)) (node (node (lf 14161240211) (lf 138548935098396) (lf 14161240211) (lf 14161240211)) (lf 16443154611) (lf 118761685926038) (lf 8255332443)) (node (node (lf 981886983818403978) (lf 14362787894) (lf 981886983818403978) (lf 981886983818403978)) (lf 67623924949019) (lf 53332690018385) (lf 3260709)) (node (node (lf 127005875314855) (lf 126458467762266) (lf 127005875314855) (lf 127005875314855)) (lf 118210990497927) (lf 13355992207901063921738) (lf 3244381))) (node (node (node (lf 112710479093899) (lf 105562780467216) (lf 112710479093899) (lf 112710479093899)) (lf 97318524526737) (lf 114912858316945) (lf 68727329415221)) (node (node (lf 30238650327047) (lf 16241279006) (lf 30238650327047) (lf 30238650327047)) (lf 93696104730989123407757334) (lf 136903762043033) (lf 1056887)) (node (node (lf 2080612377) (lf 126456320278586) (lf 2080612377) (lf 2080612377)) (lf 16980074677) (lf 860261) (lf 3359031)) (node (node (lf 11342766217) (lf 128658296356966) (lf 11342766217) (lf 11342766217)) (lf 15638143177) (lf 59930564993069) (lf 3457383)))) (node (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (lf 102816082665643) (lf 129207314768011) (lf 1974479)) (node (node (lf 113811198697611) (lf 113259898847256) (lf 113811198697611) (lf 113811198697611)) (lf 63225878454323) (lf 133605361377491) (lf 7986896951)) (node (node (lf 119309428007049) (lf 15704342563) (lf 119309428007049) (lf 119309428007049)) (lf 66524279136281) (lf 53332555817045) (lf 3162371)) (node (node (lf 1335331) (lf 14630469699) (lf 1335331) (lf 1335331)) (lf 4228341791) (lf 1044962122311188646) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450157) (lf 15906611405) (lf 13577380161131920359472)) (node (node (lf 1812127763) (lf 105563585773596) (lf 1812127763) (lf 1812127763)) (lf 8929061901273753084066) (lf 16443416787) (lf 136904835801273)) (node (node (lf 50029859659787) (lf 11677728814) (lf 50029859659787) (lf 50029859659787)) (lf 136902151184565) (lf 139103053652125) (lf 3162391)) (node (node (lf 1368103) (lf 138552290541646) (lf 1368103) (lf 1368103)) (lf 11953940565911115726914) (lf 136905372803241) (lf 3162451))) (node (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (lf 1450033) (lf 936862535504150670) (lf 134706483585203)) (node (node (lf 46731190542357) (lf 12214255646) (lf 46731190542357) (lf 46731190542357)) (lf 1482901) (lf 1777753) (lf 8255135803)) (node (node (lf 14832345243) (lf 128655075131446) (lf 14832345243) (lf 14832345243)) (lf 11585104751532957909018) (lf 6510288977) (lf 3244331)) (node (node (lf 127005875298439) (lf 136354072559706) (lf 127005875298439) (lf 127005875298439)) (lf 1035941177416278150) (lf 15906726115) (lf 3440993))) (node (node (node (lf 918828891648401546) (lf 119856431841296) (lf 918828891648401546) (lf 918828891648401546)) (lf 132503030849705) (lf 132505178579089) (lf 112434676557187076642734132)) (node (node (lf 100615582834823) (lf 11678277678) (lf 100615582834823) (lf 100615582834823)) (lf 101717107859607) (lf 1794139) (lf 1007711)) (node (node (lf 2080579601) (lf 136351925076026) (lf 2080579601) (lf 2080579601)) (lf 12953493661) (lf 65427989127267) (lf 3522871)) (node (node (lf 15637815465) (lf 138553901154406) (lf 15637815465) (lf 15637815465)) (lf 1663051) (lf 110016824881924623227781164) (lf 3211625)))) (node (node (node (node (lf 2617434119) (lf 3391859) (lf 2617434119) (lf 2617434119)) (lf 102816082649227) (lf 1053962173398212746) (lf 1925295)) (node (node (lf 927837190414786694) (lf 126454038577176) (lf 927837190414786694) (lf 927837190414786694)) (lf 63225610002451) (lf 1089990970954121427) (lf 66528440393817)) (node (node (lf 7969822186296669536392) (lf 16241279011) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94298575369917379513745432) (lf 68725718605853) (lf 3260675)) (node (node (lf 811043) (lf 16107044931) (lf 811043) (lf 811043)) (lf 1581121) (lf 62129454243881) (lf 3211591))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (lf 15906218125) (lf 44535523139655) (lf 132507057856689)) (node (node (lf 82814444134824463330082835) (lf 119857237147676) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3825639475) (lf 16443482325) (lf 1121530463204868280)) (node (node (lf 102814874558611) (lf 131953073193006) (lf 102814874558611) (lf 102814874558611)) (lf 136902151184537) (lf 1135028616763637916) (lf 3359007)) (node (node (lf 30239724199943) (lf 15436791910) (lf 30239724199943) (lf 30239724199943)) (lf 14228750536) (lf 1117020816129196200) (lf 3211609))) (node (node (node (lf 10403045515) (lf 83572547584016) (lf 10403045515) (lf 10403045515)) (lf 62125695688745) (lf 53331750412361) (lf 134156727763122)) (node (node (lf 117108525703317) (lf 13825064990) (lf 117108525703317) (lf 117108525703317)) (lf 31339772796951) (lf 66526963769369) (lf 14020102025499227619436)) (node (node (lf 14832345229) (lf 138550679928886) (lf 14832345229) (lf 14832345229)) (lf 12550824091) (lf 106993846205060452603936802) (lf 3408175)) (node (node (lf 1384489) (lf 15704342624) (lf 1384489) (lf 1384489)) (lf 7047028807) (lf 129207851638955) (lf 3539297))) (node (node (node (lf 25840603766799) (lf 128652524994576) (lf 25840603766799) (lf 25840603766799)) (lf 106114751766673) (lf 1080978823360086160) (lf 139104664576213)) (node (node (lf 118209782145159) (lf 12885426211) (lf 118209782145159) (lf 118209782145159)) (lf 101167352135830) (lf 104576584825608357357895706) (lf 778303)) (node (node (lf 6509813777) (lf 14362869824) (lf 6509813777) (lf 6509813777)) (lf 16980123805) (lf 65427854876743) (lf 3391803)) (node (node (lf 8560118009301034123400) (lf 138554169589866) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 50033081278475) (lf 139104127639725) (lf 3441003))))) (node (node (node (node (node (lf 1138823) (lf 3244397) (lf 1138823) (lf 1138823)) (node (lf 32438747488267) (lf 138554706460786) (lf 32438747488267) (lf 32438747488267)) (lf 120410416455883) (lf 139104127393965)) (node (node (lf 43432789794823) (lf 85772107743256) (lf 43432789794823) (lf 43432789794823)) (lf 132503030800529) (lf 12470512453668838203458) (lf 1117027414004367540)) (node (node (lf 101715094462613) (lf 1753251) (lf 101715094462613) (lf 101715094462613)) (lf 35737953558581) (lf 120410684874907) (lf 8658067521)) (node (node (lf 4362313745) (lf 128655746220096) (lf 4362313745) (lf 4362313745)) (lf 1135012671294636188) (lf 15638257891) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3277173) (lf 13355786375) (lf 13355786375)) (lf 8633913990596238000266) (lf 14027432139) (lf 1974385)) (node (node (lf 114910844559497) (lf 138548666662936) (lf 114910844559497) (lf 114910844559497)) (lf 102816485367955) (lf 5973385299) (lf 113643749955258445950943320)) (node (node (lf 50029859676187) (lf 100067235512366) (lf 50029859676187) (lf 50029859676187)) (lf 106115288719529) (lf 105181121517887267174711324) (lf 3449251)) (node (node (lf 10773348927599370633250) (lf 119860592590926) (lf 10773348927599370633250) (lf 10773348927599370633250)) (lf 581699) (lf 108807456308923179341512744) (lf 3293515))) (node (node (node (lf 900812294652502150) (lf 3441021) (lf 900812294652502150) (lf 900812294652502150)) (lf 11142112670088899674126) (lf 12322848423588720590862) (lf 64329148424243)) (node (node (lf 12013723795) (lf 131951865233436) (lf 12013723795) (lf 12013723795)) (lf 12416622771) (lf 119311441649815) (lf 8389615707)) (node (node (lf 120409073868947) (lf 105565330604086) (lf 120409073868947) (lf 120409073868947)) (lf 1531963) (lf 6376087631) (lf 3178789)) (node (node (lf 100617059377319) (lf 16913186940) (lf 100617059377319) (lf 100617059377319)) (lf 12027736542807803314182) (lf 59930565173291) (lf 3473755))) (node (node (node (lf 7453250302387237781643) (lf 95667175669776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446929) (lf 62128917192781) (lf 66528306159701)) (node (node (lf 30238650343447) (lf 15435874334) (lf 30238650343447) (lf 30238650343447)) (lf 65424633159703) (lf 119311441764505) (lf 16980484317)) (node (node (lf 2080563215) (lf 119859250413626) (lf 2080563215) (lf 2080563215)) (lf 12953542813) (lf 133056343859362) (lf 3211569)) (node (node (lf 7046897705) (lf 15704342629) (lf 7046897705) (lf 7046897705)) (lf 13490512009) (lf 62129722712109) (lf 3359079)))) (node (node (node (node (lf 1335435) (lf 3408241) (lf 1335435) (lf 1335435)) (lf 90067113590792198824411146) (lf 129206375243915) (lf 1135039063399170220)) (node (node (lf 96216999387271) (lf 100065759117336) (lf 96216999387271) (lf 96216999387271)) (lf 1466419) (lf 133605092925651) (lf 8121147495)) (node (node (lf 119309428007063) (lf 1335392) (lf 119309428007063) (lf 119309428007063)) (lf 35737953558553) (lf 120960977551514) (lf 8657969249)) (node (node (lf 6510092313) (lf 138551351017536) (lf 6510092313) (lf 6510092313)) (lf 4362592287) (lf 15504007367) (lf 3547567))) (node (node (node (lf 11208417415) (lf 3375481) (lf 11208417415) (lf 11208417415)) (lf 7315267629) (lf 14832771277) (lf 13577380161132188991568)) (node (node (lf 936845489248256136) (lf 95667980976156) (lf 936845489248256136) (lf 936845489248256136)) (lf 133602945163411) (lf 7852499029) (lf 136905641238745)) (node (node (lf 32437673615379) (lf 113261375242286) (lf 32437673615379) (lf 32437673615379)) (lf 136901614297257) (lf 121510733389981) (lf 3383707)) (node (node (lf 1482921) (lf 131955220676686) (lf 1482921) (lf 1482921)) (lf 630857) (lf 136904835915945) (lf 3457359))) (node (node (node (lf 2885902347) (lf 3359103) (lf 2885902347) (lf 2885902347)) (lf 11879702695) (lf 13893198023) (lf 111830139851395719213236274)) (node (node (lf 14161436819) (lf 286750) (lf 14161436819) (lf 14161436819)) (lf 1515701) (lf 972895731106496662) (lf 8255332411)) (node (node (lf 981886983751221386) (lf 119858981978166) (lf 981886983751221386) (lf 981886983751221386)) (lf 67623924883483) (lf 53332555800657) (lf 3309861)) (node (node (lf 127004935774343) (lf 128657491050586) (lf 127004935774343) (lf 127004935774343)) (lf 127008023109831) (lf 13355992207901063921706) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 9664225296) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 132505178595529) (lf 68727597867093)) (node (node (lf 10256524826167014998022) (lf 16643981342) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 93696104730988573316399126) (lf 136903762026649) (lf 1056863)) (node (node (lf 2080612369) (lf 128655343566906) (lf 2080612369) (lf 2080612369)) (lf 12550774941) (lf 893029) (lf 3408183)) (node (node (lf 15637749927) (lf 131956831289446) (lf 15637749927) (lf 15637749927)) (lf 14564270217) (lf 68727060930637) (lf 3506535)))) (node (node (node (node (lf 1543626759) (lf 3506545) (lf 1543626759) (lf 1543626759)) (lf 102815948431499) (lf 1053962173398221003) (lf 1974447)) (node (node (lf 113811198697607) (lf 14362542104) (lf 113811198697607) (lf 113811198697607)) (lf 63225475784723) (lf 120410953375891) (lf 7986798647)) (node (node (lf 828746454143238280) (lf 15704809578) (lf 828746454143238280) (lf 828746454143238280)) (lf 66524816023605) (lf 53332555817037) (lf 3187075)) (node (node (lf 319523) (lf 786499) (lf 319523) (lf 319523)) (lf 4228309039) (lf 1908841) (lf 3260741))) (node (node (node (lf 84122371432583) (lf 3473785) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 14832738445) (lf 16175177961)) (node (node (lf 3422740499) (lf 10469531676) (lf 3422740499) (lf 3422740499)) (lf 8929043885775664726162) (lf 14295916693) (lf 136905574121688)) (node (node (lf 50031738740763) (lf 11677769774) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280857) (lf 1135028616763703500) (lf 3277079)) (node (node (lf 30239724216359) (lf 14631485530) (lf 30239724216359) (lf 30239724216359)) (lf 1679561) (lf 132506789159081) (lf 3277139))) (node (node (node (lf 10403029131) (lf 3473791) (lf 10403029131) (lf 10403029131)) (lf 35737416622125) (lf 1712209) (lf 133605898215603)) (node (node (lf 86321931657363) (lf 12482723870) (lf 86321931657363) (lf 86321931657363)) (lf 2007221) (lf 66526963769429) (lf 2072701)) (node (node (lf 10537312397) (lf 131953610063926) (lf 10537312397) (lf 10537312397)) (lf 11585104751532957843482) (lf 106390194929471084095537232) (lf 3309867)) (node (node (lf 8486285992611741450374) (lf 138553095848026) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1035945575462789254) (lf 15906726091) (lf 3473761))) (node (node (node (lf 918828892453707914) (lf 9664462864) (lf 918828892453707914) (lf 918828892453707914)) (lf 106114751783057) (lf 132505178546321) (lf 139104933028083)) (node (node (lf 118207768879239) (lf 12215148598) (lf 118207768879239) (lf 118207768879239)) (lf 100617327796375) (lf 51133398278171) (lf 1007679)) (node (node (lf 4362330137) (lf 138550948364346) (lf 4362330137) (lf 4362330137)) (lf 16980123829) (lf 57731273482311) (lf 3211577)) (node (node (lf 12416524425) (lf 131957099724906) (lf 12416524425) (lf 12416524425)) (lf 50033081294923) (lf 139104396091627) (lf 3309929)))) (node (node (node (node (lf 4764917767) (lf 3424627) (lf 4764917767) (lf 4764917767)) (lf 129205167022219) (lf 1679437) (lf 1892559)) (node (node (lf 927837190347636870) (lf 128653061865496) (lf 927837190347636870) (lf 927837190347636870)) (lf 92487031301390908245950482) (lf 981902380739747986) (lf 66528440295513)) (node (node (lf 972878684850667656) (lf 16241680498) (lf 972878684850667656) (lf 972878684850667656)) (lf 94300641436780481642561560) (lf 68725987057749) (lf 3293443)) (node (node (lf 1368227) (lf 16241279043) (lf 1368227) (lf 1368227)) (lf 4362543153) (lf 66527500755017) (lf 3293511))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (lf 1433647) (lf 44535523139599) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 10469769244) (lf 10134659219) (lf 10134659219)) (lf 7852171315) (lf 14832803989) (lf 136904768684216)) (node (node (lf 120407060603027) (lf 133052584837166) (lf 120407060603027) (lf 120407060603027)) (lf 136901614182553) (lf 1135028616360984732) (lf 3408159)) (node (node (lf 56628540203047) (lf 15705227370) (lf 56628540203047) (lf 56628540203047)) (lf 1630279) (lf 1117024664621220008) (lf 3342681))) (node (node (node (lf 11476787339) (lf 85771570872336) (lf 11476787339) (lf 11476787339)) (lf 62126769446959) (lf 62127843434569) (lf 1099011914909499570)) (node (node (lf 954862087519248530) (lf 1753118) (lf 954862087519248530) (lf 954862087519248530)) (lf 65424767508531) (lf 66526426767385) (lf 14020102025499227619420)) (node (node (lf 990878240020267148) (lf 105565599039546) (lf 990878240020267148) (lf 990878240020267148)) (lf 12550758555) (lf 106994141352965631956762658) (lf 3440943)) (node (node (lf 3288670247) (lf 16107044960) (lf 3288670247) (lf 3288670247)) (lf 7047159881) (lf 1062978719843958954) (lf 3162467))) (node (node (node (lf 43432789811215) (lf 131951059927056) (lf 43432789811215) (lf 43432789811215)) (lf 132504104607917) (lf 1080978823225868432) (lf 139104664576181)) (node (node (lf 819738705199775878) (lf 12886237248) (lf 819738705199775878) (lf 819738705199775878)) (lf 828762948696850582) (lf 104576584825607806998102042) (lf 14093889000144529768510)) (node (node (lf 6510092319) (lf 119859653066816) (lf 6510092319) (lf 6510092319)) (lf 16980025501) (lf 13208400238713586335814) (lf 3440955)) (node (node (lf 1400875) (lf 133057014022256) (lf 1400875) (lf 1400875)) (lf 58829174300683) (lf 130307900154029) (lf 3457387))))) (node (node (node (node (node (lf 1204359) (lf 3342701) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 138555109113976) (lf 58827831894059) (lf 58827831894059)) (lf 113813212455051) (lf 1135039063399416012)) (node (node (lf 43433863667727) (lf 10200793112) (lf 43433863667727) (lf 43433863667727)) (lf 132504104607889) (lf 12470404363979179180050) (lf 1135041812513849524)) (node (node (lf 119307280507029) (lf 14630469667) (lf 119307280507029) (lf 119307280507029)) (lf 31339772813337) (lf 120960977617098) (lf 8658034801)) (node (node (lf 6509797393) (lf 131954281152576) (lf 6509797393) (lf 6509797393)) (lf 4362592315) (lf 128108608643271) (lf 3375425))) (node (node (node (lf 10134610055) (lf 3309941) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 14832738507) (lf 70926084186217)) (node (node (lf 792713258540826760) (lf 10469228572) (lf 792713258540826760) (lf 792713258540826760)) (lf 133603213615283) (lf 6241820755) (lf 113643749955258445950943288)) (node (node (lf 32437539397651) (lf 102266258800686) (lf 32437539397651) (lf 32437539397651)) (lf 106115288719513) (lf 139103053766869) (lf 3482023)) (node (node (lf 1384611) (lf 13825212494) (lf 1384611) (lf 1384611)) (lf 614467) (lf 108807751488355205353373736) (lf 3359055))) (node (node (node (lf 1138699) (lf 3473789) (lf 1138699) (lf 1138699)) (lf 11142112670088899641358) (lf 12322848423038629232654) (lf 65428660183123)) (node (node (lf 14161207443) (lf 133051376877596) (lf 14161207443) (lf 14161207443)) (lf 1482931) (lf 118211661586583) (lf 8389615675)) (node (node (lf 120409073868939) (lf 12214362166) (lf 120409073868939) (lf 120409073868939)) (lf 32439015923739) (lf 6376087583) (lf 3195173)) (node (node (lf 96218610196615) (lf 14630518874) (lf 96218610196615) (lf 96218610196615)) (lf 118211393167559) (lf 67627280851019) (lf 3490139))) (node (node (node (lf 86321394720907) (lf 100065222246416) (lf 86321394720907) (lf 86321394720907)) (lf 91882494649641645356941328) (lf 62128917192777) (lf 66528306159669)) (node (node (lf 30238247673863) (lf 15704342558) (lf 30238247673863) (lf 30238247673863)) (lf 93696104730989123407855654) (lf 136903762043081) (lf 139104597410012)) (node (node (lf 17044242358287) (lf 12483035194) (lf 17044242358287) (lf 17044242358287)) (lf 16980123835) (lf 133056612294818) (lf 3162419)) (node (node (lf 11879653543) (lf 16107044965) (lf 11879653543) (lf 11879653543)) (lf 14564335817) (lf 68726792478797) (lf 3408231)))) (node (node (node (node (lf 1335443) (lf 3441009) (lf 1335443) (lf 1335443)) (lf 90068884478223274941366282) (lf 129207314800843) (lf 1974507)) (node (node (lf 113809185431687) (lf 102264782405656) (lf 113809185431687) (lf 113809185431687)) (lf 32439284441139) (lf 118211795902611) (lf 8121147447)) (node (node (lf 119307280490633) (lf 1335397) (lf 119307280490633) (lf 119307280490633)) (lf 66524816023607) (lf 120410617757850) (lf 8657969217)) (node (node (lf 6510092305) (lf 13825065027) (lf 6510092305) (lf 6510092305)) (lf 4228341815) (lf 15504007335) (lf 3178821))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (lf 11879686315) (lf 15906513101) (lf 13577380161132188991536)) (node (node (lf 936845489248239752) (lf 100066027552796) (lf 936845489248239752) (lf 936845489248239752)) (lf 133603213598867) (lf 14564368595) (lf 136905641238713)) (node (node (lf 50029859659795) (lf 14362722350) (lf 50029859659795) (lf 50029859659795)) (lf 136901614297241) (lf 139103053766813) (lf 3391763)) (node (node (lf 1482925) (lf 133054732320846) (lf 1482925) (lf 1482925)) (lf 696393) (lf 128108608430249) (lf 3490127))) (node (node (node (lf 5033385995) (lf 3383707) (lf 5033385995) (lf 5033385995)) (lf 11745419407) (lf 13893197967) (lf 111830139851395168316571698)) (node (node (lf 7748434236364146507923) (lf 1335326) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622741) (lf 118761685827734) (lf 8255266907)) (node (node (lf 1286173) (lf 12214599734) (lf 1286173) (lf 1286173)) (lf 11584834533905444192282) (lf 6510321753) (lf 3326245)) (node (node (lf 100617059360903) (lf 131956025983066) (lf 100617059360903) (lf 100617059360903)) (lf 118211393151111) (lf 13355992207901063725098) (lf 3375457))) (node (node (node (lf 112710479126669) (lf 113259361976336) (lf 112710479126669) (lf 112710479126669)) (lf 106114751783081) (lf 114912858284177) (lf 68727597867061)) (node (node (lf 100615582834835) (lf 16912449566) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957927) (lf 136903761928345) (lf 1056831)) (node (node (lf 4362330141) (lf 131953878499386) (lf 4362330141) (lf 4362330141)) (lf 16980074669) (lf 958565) (lf 3424567)) (node (node (lf 12416589993) (lf 133056342933606) (lf 12416589993) (lf 12416589993)) (lf 15638012041) (lf 68727060930605) (lf 3539303)))) (node (node (node (node (lf 2617368583) (lf 3539313) (lf 2617368583) (lf 2617368583)) (lf 129205167038635) (lf 1053955576194228362) (lf 1925351)) (node (node (lf 783705509597364358) (lf 119856968712216) (lf 783705509597364358) (lf 783705509597364358)) (lf 32439284424723) (lf 133605092909203) (lf 2039929)) (node (node (lf 972861642219094152) (lf 16107044899) (lf 972861642219094152) (lf 972861642219094152)) (lf 66524816023593) (lf 68725987057755) (lf 3195139)) (node (node (lf 352291) (lf 15435874371) (lf 352291) (lf 352291)) (lf 4228309023) (lf 66528037642343) (lf 3293509))) (node (node (node (lf 110510650499207) (lf 3506553) (lf 110510650499207) (lf 110510650499207)) (lf 1417357) (lf 8707854109071898132620) (lf 16175145169)) (node (node (lf 5570256915) (lf 113260167282716) (lf 5570256915) (lf 5570256915)) (lf 8929061900174174208146) (lf 14832836821) (lf 136905574121656)) (node (node (lf 50031738707987) (lf 126455514972206) (lf 50031738707987) (lf 50031738707987)) (lf 106115288604825) (lf 995415378645057692) (lf 3293463)) (node (node (lf 56628003282983) (lf 1753184) (lf 56628003282983) (lf 56628003282983)) (lf 1745097) (lf 136904835670185) (lf 3293523))) (node (node (node (lf 11476770955) (lf 3506559) (lf 11476770955) (lf 11476770955)) (lf 62125695688749) (lf 53331750412365) (lf 134156727894226)) (node (node (lf 117108257235091) (lf 12885426206) (lf 117108257235091) (lf 117108257235091)) (lf 1499191) (lf 66526426865689) (lf 68727329366109)) (node (node (lf 121506572181645) (lf 133053121708086) (lf 121506572181645) (lf 121506572181645)) (lf 94905178124557991190806554) (lf 1859683) (lf 3326251)) (node (node (lf 8486322021408760414342) (lf 827488) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1646665) (lf 15772442827) (lf 3490145))) (node (node (node (lf 918828892453732493) (lf 9664503824) (lf 918828892453732493) (lf 918828892453732493)) (lf 132504104607919) (lf 1080978823360118984) (lf 136905641320661)) (node (node (lf 118209782161559) (lf 12482723875) (lf 118209782161559) (lf 118209782161559)) (lf 828762948696850582) (lf 104576584825608357357961290) (lf 974943)) (node (node (lf 6509813785) (lf 12885450816) (lf 6509813785) (lf 6509813785)) (lf 12953428125) (lf 65427989127239) (lf 3277113)) (node (node (lf 15637881001) (lf 133056611369066) (lf 15637881001) (lf 15637881001)) (lf 58829174317131) (lf 132507057873101) (lf 3359083)))) (node (node (node (node (lf 4765048839) (lf 3473779) (lf 4765048839) (lf 4765048839)) (lf 6862972516324592599178) (lf 6241755211) (lf 1892527)) (node (node (lf 1187857) (lf 131951596797976) (lf 1187857) (lf 1187857)) (lf 102816619602099) (lf 1089988771796639890) (lf 66528306077785)) (node (node (lf 972878684850651272) (lf 16643981347) (lf 972878684850651272) (lf 972878684850651272)) (lf 106115288719541) (lf 53332555767837) (lf 3326211)) (node (node (lf 1400995) (lf 16643981379) (lf 1400995) (lf 1400995)) (lf 11806492703664705568816) (lf 66527500754985) (lf 3342663))) (node (node (node (lf 110512261177481) (lf 3375485) (lf 110512261177481) (lf 110512261177481)) (lf 26941189349415) (lf 43435743043599) (lf 1990771)) (node (node (lf 10403094675) (lf 10469810204) (lf 10403094675) (lf 10403094675)) (lf 7852204085) (lf 9003002018649834406036) (lf 1121530463204868280)) (node (node (lf 102814874558603) (lf 136351119769646) (lf 102814874558603) (lf 102814874558603)) (lf 7084382990303170461848) (lf 6510338139) (lf 3490079)) (node (node (lf 56628003266567) (lf 16107880560) (lf 56628003266567) (lf 56628003266567)) (lf 56630151028807) (lf 1925227) (lf 3359067))) (node (node (node (lf 13624270987) (lf 9663922192) (lf 13624270987) (lf 13624270987)) (lf 62125695688721) (lf 62128917192783) (lf 133605831098546)) (node (node (lf 1237015) (lf 14630469662) (lf 1237015) (lf 1237015)) (lf 65424767508519) (lf 12691792317210304249880) (lf 14020102025499227553884)) (node (node (lf 2080595991) (lf 12482797626) (lf 2080595991) (lf 2080595991)) (lf 102816283967642) (lf 106994141370980030466244642) (lf 3457327)) (node (node (lf 3825541159) (lf 16241279072) (lf 3825541159) (lf 3825541159)) (lf 14027399367) (lf 1941613) (lf 3260771))) (node (node (node (lf 43433863553039) (lf 133050571571216) (lf 43433863553039) (lf 43433863553039)) (lf 132503030833297) (lf 1728595) (lf 139104933028053)) (node (node (lf 963870385950048390) (lf 1335363) (lf 963870385950048390) (lf 963870385950048390)) (lf 101167352037526) (lf 121510733439179) (lf 8658067577)) (node (node (lf 1946361873) (lf 12885688384) (lf 1946361873) (lf 1946361873)) (lf 16979959965) (lf 13208400238713586335782) (lf 3473723)) (node (node (lf 32438747504683) (lf 136355548954736) (lf 32438747504683) (lf 32438747504683)) (lf 99739700883462732043010058) (lf 139104396091597) (lf 3506539))))) (node (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (lf 58827026554891) (lf 129207314784459) (lf 1135039063399415980)) (node (node (lf 96216999387275) (lf 10939990040) (lf 96216999387275) (lf 96216999387275)) (lf 8855301943827497320616) (lf 12470512450370236071954) (lf 1135043461982617780)) (node (node (lf 101715094462601) (lf 14631067738) (lf 101715094462601) (lf 101715094462601)) (lf 66524279136309) (lf 990912328639266970) (lf 8658034785)) (node (node (lf 6510092317) (lf 133053792796736) (lf 6510092317) (lf 6510092317)) (lf 4362592311) (lf 15638257863) (lf 3473729))) (node (node (node (lf 11208351879) (lf 3342709) (lf 11208351879) (lf 11208351879)) (lf 3288703019) (lf 15906480331) (lf 62129722695761)) (node (node (lf 936828446616682632) (lf 10469269532) (lf 936828446616682632) (lf 936828446616682632)) (lf 102816619585683) (lf 7852433491) (lf 113643749955258445950812216)) (node (node (lf 32437539397643) (lf 105564793733166) (lf 32437539397643) (lf 32437539397643)) (lf 136902151184567) (lf 121510733455517) (lf 3514795)) (node (node (lf 1417379) (lf 126457662455886) (lf 1417379) (lf 1417379)) (lf 680003) (lf 136905372803303) (lf 3408207))) (node (node (node (lf 1812062219) (lf 3506557) (lf 1812062219) (lf 1812062219)) (lf 11142112669538808283150) (lf 114912858300615) (lf 111830139851395719213367378)) (node (node (lf 12013756563) (lf 136349911810076) (lf 12013756563) (lf 12013756563)) (lf 12148170901) (lf 118761685926086) (lf 8255332459)) (node (node (lf 981886983818403986) (lf 113261912113206) (lf 981886983818403986) (lf 981886983818403986)) (lf 67623924949035) (lf 6375989279) (lf 3227941)) (node (node (lf 100616656707719) (lf 14630559834) (lf 100616656707719) (lf 100616656707719)) (lf 127008023060679) (lf 59930564976683) (lf 3539291))) (node (node (node (lf 112709673787531) (lf 102264245534736) (lf 112709673787531) (lf 112709673787531)) (lf 106114751783085) (lf 62128917192721) (lf 68727329415253)) (node (node (lf 30238650327059) (lf 16107044894) (lf 30238650327059) (lf 30238650327059)) (lf 93696104730989123407855638) (lf 119311441666201) (lf 1056891)) (node (node (lf 86441664369572064459407374) (lf 12483076154) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 12550840477) (lf 827491) (lf 3424565)) (node (node (lf 12416524455) (lf 16643981413) (lf 12416524455) (lf 12416524455)) (lf 15638077641) (lf 68726792478765) (lf 3424615)))) (node (node (node (node (lf 89070240874630) (lf 3457393) (lf 89070240874630) (lf 89070240874630)) (lf 90068884532266470469812234) (lf 120410416439435) (lf 1974503)) (node (node (lf 113811198713999) (lf 105563317338136) (lf 113811198713999) (lf 113811198713999)) (lf 63225610018867) (lf 133605361361107) (lf 7986896999)) (node (node (lf 119309428007061) (lf 15436374118) (lf 119309428007061) (lf 119309428007061)) (lf 66524279136297) (lf 1810525) (lf 8657838145)) (node (node (lf 10625612833327407104016) (lf 1753155) (lf 10625612833327407104016) (lf 10625612833327407104016)) (lf 4228341807) (lf 127008828350631) (lf 3195205))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (lf 1417387) (lf 14027432077) (lf 13577380161132188794928)) (node (node (lf 1204243) (lf 102265050841116) (lf 1204243) (lf 1204243)) (lf 6863008549520194945170) (lf 14832804051) (lf 136905641107641)) (node (node (lf 32437673615371) (lf 119858445107246) (lf 32437673615371) (lf 32437673615371)) (lf 106115288703129) (lf 139103053717661) (lf 3490067)) (node (node (lf 98967590600866) (lf 136353267253326) (lf 98967590600866) (lf 98967590600866)) (lf 696397) (lf 136905372803273) (lf 3539279))) (node (node (node (lf 5033517067) (lf 3408255) (lf 5033517067) (lf 5033517067)) (lf 792729753094504590) (lf 13893165199) (lf 134706483716307)) (node (node (lf 1220629) (lf 11677319198) (lf 1220629) (lf 1220629)) (lf 16443187381) (lf 118211594469526) (lf 8255266875)) (node (node (lf 10537361557) (lf 126456051843126) (lf 10537361557) (lf 10537361557)) (lf 11585104751532957909034) (lf 6510321745) (lf 3211559)) (node (node (lf 127005875364007) (lf 133055537627226) (lf 127005875364007) (lf 127005875364007)) (lf 127008023044231) (lf 13355992207350703931434) (lf 3408225))) (node (node (node (lf 112711552966797) (lf 14362476560) (lf 112711552966797) (lf 112711552966797)) (lf 97318524493969) (lf 132505178595473) (lf 112434676543674628493180980)) (node (node (lf 118207768879251) (lf 11677319203) (lf 118207768879251) (lf 118207768879251)) (lf 101717107957911) (lf 1117012018828214424) (lf 1007735)) (node (node (lf 6509813789) (lf 133053390143546) (lf 6509813789) (lf 6509813789)) (lf 16980074653) (lf 1892455) (lf 3473719)) (node (node (lf 11879653513) (lf 136354877866086) (lf 11879653513) (lf 11879653513)) (lf 8560262142083443769480) (lf 110016824868412175078228012) (lf 3178857)))) (node (node (node (node (lf 4764852231) (lf 3359091) (lf 4764852231) (lf 4764852231)) (lf 129204227498123) (lf 1053962173263995018) (lf 1925327)) (node (node (lf 927837190414786698) (lf 10201333784) (lf 927837190414786698) (lf 927837190414786698)) (lf 63225878470707) (lf 133605361344659) (lf 66528440393833)) (node (node (lf 972878684850667668) (lf 16107462768) (lf 972878684850667668) (lf 972878684850667668)) (lf 66524816023577) (lf 53332555816989) (lf 3227907)) (node (node (lf 417827) (lf 15704342595) (lf 417827) (lf 417827)) (lf 4228243487) (lf 62129454243913) (lf 3342661))) (node (node (node (lf 92919001325703) (lf 3539321) (lf 92919001325703) (lf 92919001325703)) (lf 1941677) (lf 1695823) (lf 16175145137)) (node (node (lf 5570453523) (lf 14362574876) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 16443449557) (lf 136905573990584)) (node (node (lf 85231410240267290920763402) (lf 128654538260526) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 136902151184553) (lf 1135028616763703452) (lf 3244315)) (node (node (lf 56628540153895) (lf 1753189) (lf 56628540153895) (lf 56628540153895)) (lf 1745101) (lf 1080992019110232232) (lf 3342675))) (node (node (node (lf 13624254603) (lf 3539327) (lf 13624254603) (lf 13624254603)) (lf 35737416622121) (lf 62127843434573) (lf 134156727894194)) (node (node (lf 99516339658901) (lf 548894) (lf 99516339658901) (lf 99516339658901)) (lf 31339772796967) (lf 66526963769417) (lf 114852675792889672658419804)) (node (node (lf 14832345237) (lf 136351656640566) (lf 14832345237) (lf 14832345237)) (lf 12550824107) (lf 63229100089443) (lf 3359023)) (node (node (lf 8486322024707295297670) (lf 15435874400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5973286983) (lf 15772442795) (lf 3514795))) (node (node (node (lf 1171471) (lf 126453501706256) (lf 1171471) (lf 1171471)) (lf 132503030849681) (lf 1080978823360118928) (lf 136905641320629)) (node (node (lf 118209782145171) (lf 12483584058) (lf 118209782145171) (lf 118209782145171)) (lf 101167352135846) (lf 104576584825608357357961242) (lf 974911)) (node (node (lf 4362330129) (lf 113262583201856) (lf 4362330129) (lf 4362330129)) (lf 16980123821) (lf 65427989127207) (lf 3359035)) (node (node (lf 15637749897) (lf 136355146301546) (lf 15637749897) (lf 15637749897)) (lf 58829979639883) (lf 139104127639757) (lf 3391851)))) (node (node (node (node (lf 9597689991) (lf 3506547) (lf 9597689991) (lf 9597689991)) (lf 8633913991695816810658) (lf 7315497035) (lf 1695919)) (node (node (lf 114908697043081) (lf 133051108442136) (lf 114908697043081) (lf 114908697043081)) (lf 100617462112403) (lf 1089990970819895442) (lf 66528306077753)) (node (node (lf 1269787) (lf 16644333688) (lf 1269787) (lf 1269787)) (lf 101717107974297) (lf 68725987057741) (lf 3350935)) (node (node (lf 1466531) (lf 16912449603) (lf 1466531) (lf 1466531)) (lf 12953526449) (lf 66528037642313) (lf 3162443))) (node (node (node (lf 900803498022609030) (lf 3391869) (lf 900803498022609030) (lf 900803498022609030)) (lf 25841409253391) (lf 12322848423588720623686) (lf 65428794531939)) (node (node (lf 12013707411) (lf 126454307012636) (lf 12013707411) (lf 12013707411)) (lf 7852171285) (lf 119311441748167) (lf 8389615731)) (node (node (lf 120407060603019) (lf 138550143057966) (lf 120407060603019) (lf 120407060603019)) (lf 9150449853405433594024) (lf 6510338127) (lf 3522847)) (node (node (lf 56628540137479) (lf 16242098290) (lf 56628540137479) (lf 56628540137479)) (lf 56630151012359) (lf 67627280851043) (lf 3391835))) (node (node (node (lf 11476885643) (lf 9663963152) (lf 11476885643) (lf 11476885643)) (lf 62126769446957) (lf 53331750412305) (lf 2007157)) (node (node (lf 17044108140563) (lf 786462) (lf 17044108140563) (lf 17044108140563)) (lf 30239992635415) (lf 12691900403601361141784) (lf 16980549869)) (node (node (lf 2080595983) (lf 113262180548666) (lf 2080595983) (lf 2080595983)) (lf 12953542837) (lf 133606435250403) (lf 3506479)) (node (node (lf 3825606697) (lf 16643981408) (lf 3825606697) (lf 3825606697)) (lf 14564270279) (lf 68727060930667) (lf 3309923))) (node (node (node (lf 25840603750411) (lf 136349106503696) (lf 25840603750411) (lf 25840603750411)) (lf 106114751733905) (lf 63228026200147) (lf 139104933028021)) (node (node (lf 1253401) (lf 13825761358) (lf 1253401) (lf 1253401)) (lf 100617260679318) (lf 121510733439131) (lf 8658067569)) (node (node (lf 4362313753) (lf 12885729344) (lf 4362313753) (lf 4362313753)) (lf 1135012671697354924) (lf 13208400238713586106406) (lf 3506491)) (node (node (lf 58827026571307) (lf 138554572243056) (lf 58827026571307) (lf 58827026571307)) (lf 99740291179273090748661770) (lf 139104396091565) (lf 3539307))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c2503c491098d 0x17ba504c87304ba 0x14fc21f4a0b8ad6 0xea42bd4a0d88ba) (w 0x6642be4a0f8746 0xf941dc4a118326 0x2856345857a9427 0x1f8a50bc0790485)) (q (w 0x5ec4734a19909a 0x1ce250ec9db1437 0x5ec4714739909a 0x2886418875a943f) (w 0x16544ef4a238fce 0x136444c4a2593ae 0x28a60bd88ea944f 0x27f44ed84d91139))) (q (q (w 0x1e2639487889457 0x289e4f78a2713ad 0x2032516c831105d 0x13ba517c82f1062) (w 0x139c1dc4a3187ca 0x1d5e42687569467 0x28d61c483871245 0x28de2ca868b0d45)) (q (w 0x28e6395884b0df5 0x1f3251dc84d1055 0x21344254a3d909a 0x15ec50c882a947f) (w 0x29063458595146e 0x21723bbc84d0eed 0x1fa2521c8e708ce 0x291e2c08a458e4a)))) (q (q (q (w 0x1bec51fca3f1055 0x1a2c525ca371493 0x28ee51d8768949b 0x1412527c17b11b5) (w 0x5ec4724a51881a 0x295618082f894a7 0x202252bc4231425 0x296e4258a59909a)) (q (w 0x2976234846d0771 0x1cfa52fc4350771 0x20a4401473f8e52 0x200e1d885ef0f22) (w 0xbf2530c1bb0481 0x2022531c0f1039a 0x215437d4a658eae 0x29a61c7892694cf))) (q (q (w 0x29ae4a1839511a9 0x258a536c0f30999 0x26e2537c6cd0d9e 0x14f44d94a718d16) (w 0x29c653889c094e7 0x2522539ca731369 0x253a53ac9c10d1a 0x27ba53bc68b0d1a)) (q (w 0x29de53b89570d26 0x29e629e854111b9 0x29e44e2854511bd 0x29ee102824294f3) (w 0x21ca53ec8cf11a6 0x24920bbc17b02ee 0x3a53fc389070a 0x1d92540c19f055a))))) (q (q (q (q (w 0x68c14d87431072 0x1d9618682e48537 0x18b2541c2cf0d0d 0x1332542c2590b42) (w 0x1f8a543c3dd07ca 0xb0c1574a8994b2 0x2a3627486ba9517 0x2a3e4c5836312e5)) (q (w 0x256a548c32f035d 0x2a3e547837906de 0x3a549c3350239 0x1cac41e4a959206) (w 0x23541bc88ec952f 0x2a6e3eb87d49533 0x214c3d5c8110f55 0x2a7e14083a0953b))) (q (q (w 0x2a8646f870f11a9 0x2a8e447870f112d 0x1d7c3d6c7d70f59 0x2a9e391876c954b) (w 0x1ef2554c38d11a5 0x2ab63e68aab909a 0x2abe4b186c312e5 0x1de23bfc7270efd)) (q (w 0x2ace39d8ab19082 0x25923bfc77f0f89 0x278255ac95b0e1e 0x1c3c4bd4ab78e06) (w 0x241c0074ab9938a 0x2aee555883c920f 0x3a55ec921001d 0x242c00748fb91f6)))) (q (q (q (w 0x23de47b800e957f 0x2b061d082310701 0x1d341d8871f0f2d 0x214642886fa9587) (w 0x142a548c3351521 0x28ca562c5290806 0x1c943ae4a3389c6 0x2b2618082e8958f)) (q (w 0x51e0a48009028d 0x5264bb861f124d 0xba2565c84d0ed1 0xa2c1a84a3b9476) (w 0x26bc3468946959b 0xe141c888d4959f 0x2b4e479800e95a3 0x1d7456ac81110a5))) (q (q (w 0x2b5e122875d8df6 0x27023b0c7290ec1 0x2b664bc8949061a 0xee256dc1cf05fd) (w 0x210441f4add8a52 0x2b86393873c95bf 0x6ba571c4e90d6d 0xc344ef4ae583d6)) (q (w 0x1d12573c94d12fa 0x2ba60d187731076 0x2bae1af826d035d 0x8c44a088f31246) (w 0x240c575892c95db 0x2a42575c23112c2 0x2bbe1b083651242 0x24fc578c267035d)))))) (q (q (q (q (q (w 0xd845484af39242 0x1d7a479c94111e6 0x1c9e39e82450e4e 0x24fa39ec6bf0db5) (w 0x6ba548caf304da 0x1e341d849039206 0x248649081ae95e7 0x2bd64918395119d)) (q (w 0x2bd41cb839311a1 0x2be634688ea95ef 0x1c7c3a64afb91a2 0xe1c468471f8346) (w 0x2bf633986b68e9b 0x2b92578c26d15e1 0x66c35b86bb0cee 0x2bfe24984c895cb))) (q (q (w 0x2c060cd819f05fd 0x261a581c393124d 0x2622582c9890d12 0x277a583c9430d1a) (w 0x1daa584c94d0d1a 0xbac1a88b0b9562 0x2c3e3398656961b 0x1e92588ca970f49)) (q (w 0x2c563e68b13909a 0x26223dfc8410f7d 0x27fa58bc7030dfa 0x1aca58cc9f10b4e) (w 0x1c344c44b1b8ce6 0x1bf44ef4b1d8e0a 0x1c1c4754b1f8e02 0x1c2c4ef4b2191be)))) (q (q (q (w 0x1c1c4c44b238e0a 0x1c244ef4b2592fa 0x255a592cb250e1e 0x6ba593c94d0e0e) (w 0x2ca648589e106ee 0x6ba510ca210ed9 0x1adc35d82d303e2 0x67c17b4b2b8462)) (q (w 0x55c06d4b2d8336 0xbda597c2d10976 0x2cb4578824b058a 0x25ac36889ca95e3) (w 0x2ec5974a6f94de 0x233c1c88924965b 0xe5c1c788d29663 0x20c43d44b339662))) (q (q (w 0x24ac2a388ce966b 0x2ce62078504966f 0x2cee46a8389119d 0x2cec1c58397124d) (w 0x2cf62ca857e9677 0x3a59fca890c61 0x2c040074b4191e2 0x23fe47f800e9603)) (q (w 0x2d0e4da854111b5 0x2d164eb854111c5 0x2d1e474855711c9 0x27745a4c55713b1) (w 0x36a5a5cb470a82 0x15044664b4d858e 0x14ac0ad490b9216 0x275c38389ee969f))))) (q (q (q (q (w 0x138c24684c896a3 0x2d560cd81d296a7 0x27f25abc68f137d 0x2c8e59189db0e0e) (w 0x2d6607682a705f1 0x27125adc725101d 0x2d7645d89e10a32 0x11ee1da83b708f5)) (q (w 0x20ac3fac84d0fe9 0x2d86102835296bf 0x206a5b1ca650c59 0x16c0524b659062) (w 0x213440b405580aa 0x2da61e6803096cf 0x20225b5c7f51079 0x21043b54b6d96ce))) (q (q (w 0x2a5c40b4b6f9032 0x2a5e0fa83ee902f 0x20b25b8c82b0d51 0x2884123482d95be) (w 0x2dce41c87109443 0x2dd60d180010e86 0x1a9a5bbc16b10e5 0x13643534b798cc6)) (q (w 0x2df633088ea96f7 0x20aa5bfc8411031 0x2e0e3248b8196ce 0x2e1640c88410fc9) (w 0x25becb7d11d9 0x202a388c7130e22 0x21043ac471395be 0x22825c4c779170f)))) (q (q (q (w 0x24f25c5c30b061a 0x22d25c6c971040a 0x225a5c7c977030e 0x6044524b9182d2) (w 0x1bc414b83549727 0x1ca43c04b958df2 0x1e061888b7a8e53 0x158a5bdc1bb0b01)) (q (w 0x1ddc41e45638342 0x2e66392876e972f 0x18c25cdc35d12c9 0x1bac5cec46704ba) (w 0x2e862ca86a8973f 0x1e1a3d2ca590f49 0x150446c47878e4a 0x151c46f4a598a7e))) (q (q (w 0x10342a3ca59134a 0x197c3724a5994f2 0x1e1e3c3880e9747 0x225a5d2cb0b05c9) (w 0x23525d3c8850a82 0x15044684ba9861a 0xa5c3264bab929a 0x2b762928adc975b)) (q (w 0x2d8c1214baf8a0a 0x1be437589311412 0x242e485800e96c7 0xfba5d8c1691175) (w 0x61442e4bb38b26 0x9d44734bb5914a 0x2ee60b88872976f 0x2e8a40ccb871031))))))) (q (q (q (q (q (q (w 0x237a5ddc6470bba 0x15044674bbd9772 0xf1456e4bbf9262 0x27642a088e49783) (w 0x2f1640887fa9787 0x2e643f44bc78efa 0x1b9416986829733 0x2f2e14b83509793)) (q (w 0xd4a5e6c2050b99 0x1fda5e7c5cd178e 0x2f4e3b58bd19082 0x2f1e1a98bc70b95) (w 0x1c86390877906a5 0x1de640d88310ff1 0x90a40dc729069d 0x2e1c3fb4a6594ca))) (q (q (w 0x2e1e0dd82e48fef 0x1e343d8c8390f61 0x1e7e41c879e97ab 0x2f5e1d883fd0f1a) (w 0x2f661f183e103f1 0x2e8637a86eb1741 0x195a5edc5df0db9 0xc444c44bdd8d0e)) (q (w 0x2f86248850c97bf 0x1f9a5f1c5df0c5d 0x79c17c4be59062 0x11242634be796aa) (w 0xac01784ce97d3 0x2fb625a83b897d7 0x2fbe2158a870992 0x2fc6013802f08a1)))) (q (q (q (w 0x13225f9c02f0999 0x18b25fac3d107be 0x170e120857d0b86 0x2fde25b83eb0771) (w 0xbfa5fcc3cd099d 0x18542b14bfb8516 0x1a125ffc5db17fb 0x300635986bb059e)) (q (w 0x2f1e37c86f1178d 0xb9a601c28b06b9 0x1adc4c44b0b9616 0x2eee5dd85c8980b) (w 0x301e2c9865f0d65 0x20243ad87e90b85 0x1dbc39587230e4a 0x165417487690eda))) (q (q (w 0x1be437a86eb0622 0xb0c19e45c38376 0x1adc0fa85b6867b 0x7c435d47238d66) (w 0x170e12e85c28e4b 0xbfa3b4c1e716a9 0x221c007476d97ce 0x302612883a0910f)) (q (w 0x1bd45ca82971615 0xb2c1d04b0b8df2 0x6ac0d682891817 0x20364068630981b) (w 0x1cae395883d0db9 0xec40008b730f19 0x2dce16282ae8f1b 0x303e30e86190ac1))))) (q (q (q (q (w 0x3046146829516e9 0x16540dd8b3f0af9 0x304e1698686967f 0x1bac59f4c158dc2) (w 0x6940074b3f8dea 0x2f1e1028bc6834b 0xbfa60bc5550cad 0xaa41ae4c198552)) (q (w 0x2b0e56181a29837 0xe82595cb2b0741 0x18544dc4c1d8462 0x1b92610c9bb183f) (w 0x7c41444c23896e 0x30961d086b5183a 0x3002613c6730dc9 0x4a445b4c298b52))) (q (q (w 0xf41dc4c2b9366 0x1c04387898a807b 0x14dc1db8538985b 0x14e63eb88128a6f) (w 0x142a617c4910991 0x29b2618c529080e 0x12e432a4a6d9466 0x30d624785091867)) (q (w 0x30de35981f50d6d 0x30e607b80f9001d 0x30ee28684250a11 0x19723c0c68d0f01) (w 0xa7c17c4c3d8552 0x1bec51f86a6987f 0x28fe34486610d4f 0x13d4620c7bf109d)))) (q (q (q (w 0x1c0428a8c438df6 0xfe43c64c458a7a 0x8dc37243f987e6 0x14140308414988f) (w 0x1c3437d44158a12 0xd143264c49946a 0x1cac3de4c4b8b9e 0x130c25e472b89ea)) (q (w 0x2c542a947bd898a 0x172258ac45d0882 0x13e2626c6c10bbe 0x313e36683f70246) (w 0x1fee3fd88110f85 0x314642c816b1105 0x2b4054801f0085 0x10e1e584ce803f))) (q (q (w 0x314e361851509f1 0x195a29cc5390fa9 0x11943154c558552 0x12444974c578b2e) (w 0x316e0bd892698b3 0x31764938337035d 0x18a62fc45d0c55 0x86c60d4c6180ca)) (q (w 0x319613f83a098c7 0x2d52633c45d1271 0x5bc4554c6983ca 0x31b60ba888898d7) (w 0x22aa637c84f0df5 0x145428b893f06de 0x31ce19482fc98e3 0x31d641f8841109d)))))) (q (q (q (q (q (w 0x31e636b8c778df6 0x44a3cbc7970761 0x20f436c4c7b8066 0x31fe0ba88ce98fb) (w 0x320e07a8c819112 0x285437d8ad50fd1 0x249a3f4c9390b2a 0x15443154ad58316)) (q (w 0x174432a4c859012 0x32262638c87896e 0x28f64258a3d0aa5 0x322e3158a890af5) (w 0x31d637d8c750db9 0x215a646c21b1501 0x1bec1aa8c8f8e52 0xf44644892c9923))) (q (q (w 0x28bc3154c898c2e 0x24d449c8595146e 0x1dc63c58770945f 0x1e2e37d82e710ae) (w 0x324e263802d0991 0x321e644892d190e 0x28be49c845d145d 0x14e631585390aa5)) (q (w 0xe82644c3010741 0x20fc36e41f583ea 0x18546434c959082 0x325e3b882ea990f) (w 0x154c2c984d10d75 0x185c495845d0c56 0x1a4c6248927066e 0xf442634c999246)))) (q (q (q (w 0x154c2688c9b9926 0x24b430b892b08ba 0x1b5c41f88410f9e 0x24fc37f86550cbe) (w 0x327e2748c80993b 0xb417e4ca1898e 0xcac35d402d805e 0x17742e88c9c9947)) (q (w 0x14f436185f51272 0xee42fb893f0a2a 0x11743174c9d990e 0xb0c6248c5c994b) (w 0x164c3eb86b510aa 0x13442a985390faa 0x1a4c49c88f10e46 0x14e2624c9351246))) (q (q (w 0xcac35a84d10b26 0x32744984c5d8e46 0x329e0158b54993b 0x3242654c2f705f2) (w 0x6ac6534cab8266 0x15ea653c2f705f2 0x14144974cad97ca 0xee42188427193a)) (q (w 0x3122643c615190e 0x312649c870b0ca2 0x213c3e7880b1931 0x1b5c0d7883f1082) (w 0x1c2c478865f0cee 0x174462486569017 0x185c495845d1016 0x24e449a8c870bba))))) (q (q (q (q (w 0xa8462e81ae9017 0x154a427c70b0ca2 0x2b943e78c4989a2 0x20fc195884105ee) (w 0x197c33b86d7035e 0x24ac22e884f0cae 0x177447885d10c2e 0x174649c870b190e)) (q (w 0x202a41fc17b119d 0x24fc36185150ba2 0x174629e85f70bf6 0x17ee1dc848b1259) (w 0x233a2e8cc870ba2 0x1f0c37d84f702c2 0x18ac407881110a6 0x14f430b892b08ba))) (q (q (w 0x24fc28a86c30e16 0x321c23e85dd0bee 0x174449e85950d16 0x17ec49a89391262) (w 0x17d42fd4161990e 0x24b20b0cc8702c2 0x321c0b0892f0922 0x174652d86fa82c3)) (q (w 0x17ee59d83651665 0xbf2405c5951429 0xc8c17b480f83da 0x213e06282f89023) (w 0x195a0b0c61502c1 0xec252dc6770542 0x1c4c36b47918f22 0x1a6c34c8c5d8c56)))) (q (q (q (w 0x32662d386b2990f 0x2b5264ec3d11941 0x3e417e8ca1864e 0x248c64e8beb195f) (w 0x13a444489350d26 0x7c41d04cb19936 0x327630b8c9c9967 0x215437d8caf15e9)) (q (w 0x1b0c2a987d50fae 0x2fac22e853d0a2a 0x14c40c088aa90ab 0x215449f86730dca) (w 0xee40b08cb1193a 0x222426889391256 0x215630b8c9b09d2 0x23c400780ef1901))) (q (q (w 0x2fae0c0888895eb 0x22ac30b8c9b09d2 0x24bc20385050a56 0x215649883b910aa) (w 0xd5264ec6af05f1 0x2b9417b4caf8266 0x2caa572c1af0656 0x5ec44489270672)) (q (w 0x1f342a984d102ea 0x1b0c37d884b109a 0x24c2595c8f10a2a 0xcc0534cb18e16) (w 0x32de0f585b6996b 0x15542bd4cb985fa 0x32f609984f89977 0x24e465888551259)))))))) (q (q (q (q (q (q (q (w 0x133c07a84ee90ab 0x1e541d84cb1898e 0x28543e583bd0f2b 0x19540d185550e96) (w 0x197c335866d03be 0x204c51b86a90c62 0x1f543eb88350fd6 0x1c1429c85530bda)) (q (w 0x1f5622e85950d16 0x145449784070a09 0x326c26887d50a1e 0x24c430b892b166e) (w 0x24d449988ef1252 0x24f449c83b90836 0x155432a483590aa 0x19741648686997f))) (q (q (w 0x20d44964cc18caa 0x20c4115880c906b 0x28bc400882f0bde 0x1f6c32f88390d46) (w 0x24a42aa855d0caa 0x16f431e893311de 0x24d42ca868b0e0a 0x1b922f7c93908ba)) (q (w 0x21343e685530a1e 0x285452087e30cbe 0x14f449a85950e0a 0x2e8a3f1c93908ba) (w 0x20ac2a98a370a1e 0x316a400c7050f9a 0x20be492880d86ca 0x213442586fb0da2)))) (q (q (q (w 0x248c46783951002 0x17bc3f183bb1962 0x24ac64d845d09a2 0x584498853d0c2e) (w 0x1a2c38283b90836 0x24d449c8855127a 0x2eba2f7c835127e 0x17bc49647e3880e)) (q (w 0x20d449f87e3125e 0x8ac40145ef8772 0x17be30685ee8fc7 0x136426480ef1111) (w 0x28f437d480189a2 0x212e41f8926906b 0x249a426cbd50761 0x185c64d4855830e))) (q (q (w 0x1f5c3e24a2f89c2 0x17bc517892c8f8b 0x28f60a2850c945f 0x22aa5eacc8f0df5) (w 0x15ea42ac37710aa 0x292c49c4c8f8b26 0x24d434587e89497 0x24d43458a4a8fd3)) (q (w 0x185c64d892c9497 0x33162f784b71987 0x14543ea85eb0a71 0x141422e8595125e) (w 0x24a430685d51272 0x185c495893311de 0x24d4517893d1262 0x1b9449f84d10caa))))) (q (q (q (q (w 0x58466285ef096a 0x17be1c689248bab 0x12f22eac5d51985 0x149437244bd81b2) (w 0x175430b8b368fab 0x2f565ea83508bab 0x330e49a880b1271 0x1f9a662c18b1111)) (q (w 0x24e46618a0d166a 0x2cd638389308fcf 0x1752661c6e5127d 0x1756517893d166a) (w 0x28be37d8c4109ed 0x175259ac3cb098d 0x2a7437d45d58c2a 0xbfc0f381d2953b))) (q (q (w 0x133417f802f05f2 0x30e410b8ae483a7 0x24f4491867703a6 0x24d4478868b0d26) (w 0x85e19386b683a7 0x1582478c0bf1699 0x67c15a45618342 0x75e0cd81d6856b)) (q (w 0xaca2b2c1a10ac9 0x67410e42b3833e 0x87e0ce821e843b 0x882111c19d0445) (w 0x66c0ea4221833a 0xac60cf82b083ab 0x2a2a157c19f055d 0x6846074a8b833e)))) (q (q (q (w 0x2d3625c8c1495cb 0x28da106c1950419 0x15a42d14a378e0a 0x19be2b6866e8b47) (w 0x10021e1c3a30785 0xe941ff4401874a 0xff61d283fc87ff 0x1692107c195041d)) (q (w 0x15b433845a58ad2 0x7060c981c08ce3 0x120a2f8c56b0be1 0xe9c2424483874e) (w 0x121e1d38486890b 0xf02105c1950415 0x6642ad43c18746 0x15660cc85588ab7))) (q (q (w 0x23ca2aec1990ab9 0x3bc5a948f3864a 0x1e06383878096a7 0x2a12607c53d18a5) (w 0xe141ce4a858e0a 0x29063828a40982b 0x2de23b2c3870ec9 0x67c5b94b798d12)) (q (w 0xa6e0cb829a96e7 0x2c5261cc6c516c1 0x1b0c6224b158e16 0x29f65998a7c9883) (w 0xfe2586c38d1619 0x1b0c39543f9874a 0x14e638585388e57 0x238dc71b0001)))))) (q (q (q (q (q (w 0x1c54000471d8e3a 0x1c5e38b80008e2b 0x2e2000c7190001 0x1cb405c47198e5e) (w 0x1cb63a181a28173 0x68a397c7450345 0x1d240d147438e8e 0x68e3a581a28e8b)) (q (w 0xec2160c7670581 0x1e4c1d847478f1e 0x1d2642b86fa8763 0x2e237dc8530df5) (w 0x20c416040b99082 0x1c663eb87188583 0x1cc23a5c8390fb5 0x20ec38a47319072))) (q (q (w 0x1cbe41d872e8e2b 0x1c5a3a3c83b0e8d 0x20a43a147179052 0x1d9e41487908e87) (w 0x23c7c8070fb9 0x201c3a24001900e 0xec640383b08e8b 0x1d0239ac7cb0e69)) (q (w 0x1f2c3cd47418f96 0x1e4e3e587a28f23 0x1c6a3cdc7cb0f69 0x1f2c3ca471b8f96) (w 0x1d563c187548f2b 0x3a38ec7830e39 0x684007419b8336 0x6460c8800e8343)))) (q (q (q (w 0x3a0cec19d001d 0x69c007419f833e 0x1e0e47e800e834f 0x3a3d1c90d001d) (w 0x243c00747b5919a 0x1f5e48d800e8f97 0x3a3edc917001d 0x247c00747dd9152)) (q (w 0x20a6489800e900f 0x6ba007c861001d 0x2c0d74007800e 0x3600681ae8017) (w 0x15620d7c3a90ab5 0xea42ae45598752 0x6be2b381ae8ab7 0x156a2acc5670ab1))) (q (q (w 0x1c0c60a455b8ace 0x1d9634687648abb 0x30e21cfc39f15e1 0x14fc58a4831871e) (w 0x20ee3828c869073 0xd42420c7bf0f4d 0xbbc54548538252 0x21865cb86d890af)) (q (w 0x67a454c0cb0cad 0x126a466c00b000e 0x2b0a454c6551152 0xbfa47ec59b0b3a) (w 0x3143b6490d8ed2 0x8bc110490f800a 0x1744317491386ba 0x246e3b882e6922f))))) (q (q (q (q (w 0x197248fc4af1865 0x1bea578c6570962 0x24dc49c8c4d178a 0x305611b8608962b) (w 0x31ba619cabb09f1 0x14646274c398f7e 0x313e23e8cbe988b 0x1972629c0c50935)) (q (w 0x1c743f04c878aaa 0x331e38986d8997f 0x186c4954cc98c5e 0x333638e87b69997) (w 0x2c00680071681 0x334623e8658999f 0x11f46434cd38516 0xa2c60b4c878516))) (q (q (w 0x33562ef8c74982f 0x245a66bc9371272 0x16404a49178bbe 0x3dc07c8b40812b) (w 0x336e07a84c899b3 0x194466ec1e505ed 0xe8460e8c250512 0x12542674c25864e)) (q (w 0x33861e784ce99bf 0xfe2671c60f1271 0xeec21f4ce58902 0x1b5c588843e99cf) (w 0x24da588c5df07ee 0xfdc3954ce98c2a 0xcdc667472b8bbe 0x9446444ceb8662)))) (q (q (q (w 0x18ac3d2843e99db 0x190e32186da99df 0x1fca678cce7098d 0x2d7c62647f38f2a) (w 0x2d7e3308557146e 0x132464980c11681 0x3040308b4099e7 0x132464985050a12)) (q (w 0x2b0a67bc48919eb 0x18c267cc5ed0bd6 0xc0434f83a104a2 0xe8411882888d3f) (w 0x20ac34f86a88513 0x1a7e41586a31012 0x18aa67dc5d10c55 0x30543724cfd8bbe))) (q (q (w 0x141267fc67d182b 0x197c62e4d0187e2 0x341628c84f69a07 0x19846614d078246) (w 0x32c4874cc38cbe 0x1f065b287c0921f 0x249a684c029099d 0x233c0bd8d0b86f2)) (q (w 0xf0c1d684869a1b 0x2d438e879d0f6e 0x13d427c8017008e 0x11f426347b7941a) (w 0x283427a83bb1a1f 0x344e5898aab1a23 0x121a662ccc5124d 0x183c49a484d909a))))))) (q (q (q (q (q (q (w 0x24da68bc68b1a2b 0xfdc27a4d198c1a 0x24dc68ec47d1a37 0x31bc30687bf1936) (w 0x310e1fb8c429a3f 0x28341e1c0170785 0x154a690c45d0882 0x117441a4d239536)) (q (w 0x1a8c0f185a2906b 0x1c743ce45a38d4e 0x34842408047002e 0x13d427c8a0d0882) (w 0xee2690c45d0d92 0x22aa692c52f0a62 0x5bc0bd8d279a16 0xcd46674d29919e))) (q (q (w 0xddc695c3730742 0x18c441f8251124e 0x233a696c45d0b2a 0x13e42208d2f82be) (w 0x31bc53387bf0f5a 0x34a449f4d3187ee 0x19e424584bc9a67 0x34de0fb811a9a6b)) (q (w 0x299a69ccd331261 0x201269dc6890d92 0x343449f4d3d8e3e 0x34fe1fb8ce89a1b) (w 0x22aa639c1c918e5 0x308a686c5171a1a 0x9f46674c23896a 0x350e69489309a83)))) (q (q (q (w 0x13ea6a2cc231791 0xde456a4d479896 0x18c40ef86a495ab 0x2b7c39e4d498b42) (w 0x1a246a5c66118de 0x353e30a89349a9b 0x35326a8c5df0dad 0x354e49e8d390a2a)) (q (w 0x133426380c5093d 0x24e26abc3c71aab 0x198439e4d598c1a 0x62c0c08d269ab7) (w 0x19226aec8891a4f 0x14546864d5f8ab2 0x18ac2ca8d4e9a1b 0x1bec6988b5b126e))) (q (q (w 0x3d42664d6188ba 0x34b669689349ac7 0xc1c3524d658c2a 0x76c0e081a30cda) (w 0x16541df857d0c62 0x23bc49989350fd2 0x2d6c4288a2d17ca 0x156c30a89390df6)) (q (w 0x1d1c3ca874f0fbe 0x24dc6b085ed0bd6 0x135c49489331a62 0x117449e8d5309a6) (w 0x33a20e0cd391272 0x1a2c41d89350bbe 0x117449e8d390382 0x1ecc24341c19272))))) (q (q (q (q (w 0x13e41d888cf025a 0x31bc69887bf08aa 0x24a449983f71886 0xcd41978cce8e9f) (w 0x134c3a78d189a63 0x24f46a981c109ae 0x121c3cd87de8e9f 0x172405a8d19835e)) (q (w 0x2aac3fa8c0f09ea 0x10fa69cc6d7107a 0x1d3a1e1c4410786 0x7060e0893d1a2e) (w 0x24dc1fb87b71071 0x24d45898aab0c2a 0x20d42a9868b0f9a 0x24f4477892908ba))) (q (q (w 0x11123a7c1c11aa6 0x183c49a85731a5e 0x115442684a70d46 0x17242a980b508b2) (w 0x2f443d68a9b09f2 0x31bc5338a2d0f7e 0x24dc1fb8c4310a2 0x24a449985dd0c1a)) (q (w 0x35863a78d588f6f 0x164c31d82851095 0x213443184a70d46 0x114c22c845508be) (w 0x2a6c27c8553016a 0x31bc5338a2d0f7e 0x24dc1fb8c4310a2 0x24a449987b71ac2)))) (q (q (q (w 0x24e40e08d53127a 0x157c66041c18e9e 0x121c1d683c288ab 0x438a87b30f32) (w 0x13d40238017016a 0x2aac21f844109f2 0xeb62a987cd1626 0x1d3c49c8d170381)) (q (w 0xaf433741c1927a 0x34340e044878d52 0x19e424586548383 0x121e24386a28e9f) (w 0x19ee150867b0cad 0xedc3d9c60d0829 0xa1469547b79792 0x61c0c2892710c6))) (q (q (w 0x168a686cd271112 0x2f222d1c851145a 0x1ede3db86e50962 0x168e3a387f10b45) (w 0xae40d185ed0db1 0x1e543ef85590c92 0x28fc6a486a30b3e 0x21445168b650cc2)) (q (w 0x1bec5ad8c6f15be 0x34ae33086d88fe3 0xe841b9827f199d 0x249c6a4c86306ee) (w 0x148a6a9c187030a 0x1212291c7670f92 0x12163248647016e 0x142c249813f1681)))))) (q (q (q (q (q (w 0xdc400547c98a0a 0x359e07984ce9ac3 0x110c21f80490801 0x12142b985570093) (w 0x2bcc3d087b10a9e 0x1984351859b0ece 0x28b45b289291266 0x147c53387ad10a2)) (q (w 0x10a405344018a36 0xeec6b388888b37 0x2d042a7843f02ea 0xfc4030813b119e) (w 0x143c24885050a12 0x168a3d8c5211156 0x24cc22c845d0802 0x198428d851f1252))) (q (q (w 0x183c20089348b47 0x1eb43d8893b127a 0x704497892d14ce 0x34ae2ef8d2a8803) (w 0x100449c8a370fe2 0x1ec449d86610b46 0x24a4499851f0a36 0x704497893d11de)) (q (w 0x2b7c4288a2d125a 0x100653387ad18de 0x198c1fa8d0d0a45 0x24d42ab86470b92) (w 0x12241dc83d50c1e 0x17f449b841508fa 0x1edc2ee85f30bfe 0x24f421b89291266)))) (q (q (q (w 0x21445b2892d0a1e 0x100449f8c6f17a2 0x168e31e81c1125e 0x17ce317839b1a15) (w 0x354c45585230842 0x1a9c35183010b3e 0x214451689291266 0x1ec649f86fb16b6)) (q (w 0x354c4938d311111 0xf0a3dbc1870302 0x97c0d185950f22 0x148c1bc841d124e) (w 0x16842cf87b71156 0x177411b862b0c5e 0x24cc3d886651986 0x1eb428788ef1252))) (q (q (w 0x117449f86fb16b6 0x17742f943c394ce 0x14745bc8bc91156 0x24e422e83c30942) (w 0x143c49e863d0b46 0x1bec5ad8851145a 0xf0e0e08401127e 0x100657a80f31901)) (q (w 0x148e1dd851d899e 0xfc4030854f087e 0x24ec24885050a12 0x143c53387ad0786) (w 0xf0e0e0892f125a 0x29a2d1c0f919c1 0x13bc17d84290222 0x163c4318a57082a))))) (q (q (q (q (w 0x5e425b855f07be 0x26c32c865d099e 0x2d0406380f7119e 0x14240308cf30b46) (w 0x248c49d84910a0a 0x1a2c3468689126a 0x143c49e84370786 0x4460e0892f125a)) (q (w 0x18ac31884210fc5 0xeec26643c38b2a 0x108420e85c88b1f 0x4462a68110883b) (w 0x1b6a210c49119e9 0x17ce63785a395be 0x1e465f0813f0a75 0x1ec6307860d0ac1))) (q (q (w 0x198449d84910caa 0x233a3f8c5f30cbe 0x14b457ac8ab02de 0x330e1e384c696f3) (w 0x20d449c87f11a65 0x24bc4968111127a 0xed42ea47f18382 0x1a5c36b445588aa)) (q (w 0x115449b85df0c56 0x1f4c3e78b5b15be 0x345c49c845d0aa6 0x1a2c49a81110da6) (w 0x1fc4344893b0922 0x704497892d127a 0xfc46738cb088ab 0x105428283b3076e)))) (q (q (q (w 0x28cc6404ce7886e 0x2b7429483c7098e 0x1f34589861519ce 0x183c49c845d0aa6) (w 0x24ec2488455127e 0x1a3434489351246 0x24f449687f10d16 0x115608881c1125e)) (q (w 0x1e423f8cd4b1275 0x175420883b3076a 0x247c66047918922 0x1e4430785611903) (w 0x10844008c931682 0x44436987f10922 0x704497892d09a2 0x8723f8c93d08aa))) (q (q (w 0x2dc6664ce7845e 0x6fc3238649090a 0x28542c080450d3a 0x3d41dd8b411246) (w 0x200426484c71926 0x134c26888ef1252 0x172205bc4d91112 0x1e5c39683f50bd2)) (q (w 0x6dc022871d0e22 0x3cc4918b410532 0xeec1df84cd01ea 0x1a74332857b0afa) (w 0x11f424986470c9a 0x23bc4948933016e 0x24bc26984d709a2 0x24d42ab84d91112))))))))) (q (q (q (q (q (q (q (q (w 0x2f945b28bd10c1e 0x183449b885118de 0x24f422a892d1276 0x2de421040b78382) (w 0x13443f8893f016e 0x11540e0892f125a 0x35346b2893e816f 0x24f422a84d91112)) (q (w 0x24e408886fb16b6 0x3542242c93b016e 0x2b7468045e98cc2 0x131c1dd83c7141a) (w 0x233c14b882e8fe3 0x22aa417c0f51246 0x1f2430187b78f6e 0x2b741dc83f11792))) (q (q (w 0xeec1e783c7141a 0x1e2c350864a8c07 0x37407a882f1246 0x11f42448603099a) (w 0x24bc49684d10fe2 0x115426c88890382 0x299c3d6885116ca 0x121449b85e9127e)) (q (w 0x24e46378adf1276 0x34b449e8111016e 0x121449b85e9127e 0x115426c88891276) (w 0x2d6c6378adf127a 0x2dc49c81110df6 0x121609f8be08223 0x28340b783f11156)))) (q (q (q (w 0x131c20083bb119e 0x1eb408884910992 0x134405b893914ce 0x11540e0892f125a) (w 0x24ec07a8c2e816f 0x2dc34686891246 0x134449684d91112 0x24f40e0892f08aa)) (q (w 0x4464788118816f 0x329a08cc65f0cad 0x2bd20e0c6871506 0x180e28484558282) (w 0x2f242fc836f0f6d 0x1b2c49286030912 0x1afc49f86c7126e 0x180e05b892d1276))) (q (q (w 0x1a1e1ae82c50565 0x24dc2ea83df0a39 0x115449247b78d9e 0x142428280610f6e) (w 0x2dc30184910842 0xebc2434455925a 0x1c7c40288271416 0x1aa411581df057a)) (q (w 0x2d6c5168631146e 0x154c29c87d30fa2 0x2de449f43af8b2a 0x180a3dbc6c50c07) (w 0x2dc22a893b0d7e 0xf24540835c8c07 0x5045f085d90a3a 0xecc1da8cc10a76))))) (q (q (q (q (w 0x1b0449b85d50f22 0x357228ec491127e 0x19522ecc4c709ce 0xf1c2b087d18dc2) (w 0x2b742ec84910c1a 0x1f9a28ec4910a3a 0x5045f083f10a46 0xed4660853b0aaa)) (q (w 0x175430a87910766 0x24f449f86c1126e 0x139c5f545238922 0x16fc3f345d9898e) (w 0x24cc1d785390b8a 0x165422e86ef11de 0x24da1d7c939126a 0x10443f38cef0b7e))) (q (q (w 0x2d040a28be107e2 0x24d42ca83af1002 0x17641dd83c9078e 0x1b4c56e852d1156) (w 0x147449c845d0a46 0x2494301863d0922 0x24f422a850f0f6e 0x233a1d7c92d016e)) (q (w 0x1b0c49f8455901a 0xebc49786d1124a 0x115449240b7816e 0x115606980cc875f) (w 0x142432c811f1599 0x98418a855c8a3b 0xc54130839c8a47 0x1b6c336866b19f2)))) (q (q (q (w 0x2cb408e45bf8dba 0x17ac31545c58236 0x355a22bc4570bb3 0x11f43254603876a) (w 0x1eda3f3c5090f6f 0x1b2c51c47b78516 0x200615482f68fe3 0x46205bc0b71261)) (q (w 0x2ec06d41198aaa 0xee205dc11b023a 0xe82402c52b0a4e 0x1d44106480d850a) (w 0xce42e2420d8e86 0x17f437245c58076 0x11f41f88bba905f 0xad2478c5090a16))) (q (q (w 0x282e17f82fd0586 0x222250ac45d19c5 0x2cb635d89270672 0x2de61e384e50999) (w 0x5d444484e91259 0x139427083b89777 0x31b62748c6c97d7 0xee210ec05f0439)) (q (w 0xe82275c4ed09d6 0x22244938ca78672 0x18c4128817502f6 0x1bec5ad8c010b26) (w 0x24e422e893b0d1e 0x31b405b8cf70c1a 0x233c49880b7125a 0x31b630a8935125e)))))) (q (q (q (q (q (w 0x3264666c4b91801 0x10ac5094c998b4e 0x16bc6004a13896a 0x30a44024cef876a) (w 0x30a60b788ab0a4e 0x33c61f884fd19e1 0x2eec614cc29016d 0x2012679c931016e)) (q (w 0x218c44489270b8a 0x5e40ba817b1156 0x1a3c41a84d102de 0x183449c8cf3126a) (w 0x143c498893b016e 0x171649788cf18da 0x1712636c3390d75 0x14b463545c59a86))) (q (q (w 0x249c2c98c6c99e7 0x5d40bd862b1112 0xbf267aca391012 0x1aec680c4cd0b12) (w 0x2224685c32d01ea 0x345e4918d0d82ea 0x117467a892d0d22 0x24ec05b860f1272)) (q (w 0x34b609d850899eb 0x1f242048b410926 0x24e42ef8cf48f93 0x2da67ac93f0c1e) (w 0x33d649b8cf51776 0x1acc1db84b10f65 0x1f2445547b39802 0xee4200816f0006)))) (q (q (q (w 0xeec4968cf7099a 0x33bc3d985930af6 0x2f942ab80b7086e 0x33d449a868f10a2) (w 0x1ece49b893b1262 0x82c33482910c91 0x23bc49987550e3e 0x146c33386d68eab)) (q (w 0x89c2cc87550f2e 0x315c2e5862b0c5e 0x11742ef83fb07ea 0x24a44998939162a) (w 0x28e441e88090aae 0x31bc5e8885116ca 0x1eca1fac9370d1e 0x33d449a83f51776))) (q (q (w 0x24bc49d80b7127e 0x350c2e288cf1262 0x33bc4028c6a87f7 0x2dc614893507ea) (w 0x2dc5dd893f1276 0x24bc2e283fb19e6 0x176a1fdc8cf1262 0x101c61885f706b6)) (q (w 0x1aec6758c5a86b7 0x33dc1ad83b90b6a 0xdb41b48ccf125a 0x24dc30a8563016e) (w 0x24fc36589250d8e 0x33cc498893b0d7e 0x24fc4678931125e 0x171649d83fb0d7e))))) (q (q (q (q (w 0x24b45f58bfd06b5 0x13944964755816e 0x24dc3aa85c48f67 0x1b2c363893f124a) (w 0x24bc49d83fb0d7e 0xed41f38c0087f7 0x21445b286468b8b 0x2caa3e4c5570eab)) (q (w 0x233c306893908ba 0x2dc1fd8931127e 0x1a4468b89349777 0x2dc4678bbb0d1e) (w 0x2eee49689311276 0x18aa5fec2a705fd 0x1f4c5ad86d7180e 0x1ada3e9c7cf15be))) (q (q (w 0xb4c3424c078642 0x316e2d58ca29853 0x2eea677c0390235 0x1a125ddc9311a52) (w 0x3172679c5b70356 0x2c5422e85df0c82 0x145462183f71272 0x24dc49d83fb0d92)) (q (w 0x12c2f2878c8c83 0x173c2e483bf077a 0x169c49a85570af6 0x2f945e88c0f0c82) (w 0x31bc23f84810f8a 0x24cc6218a6710a2 0x1b2405b88ef1252 0x145449b83f71276)))) (q (q (q (w 0x3132025c59307f6 0x202431f86418fea 0x11742ef862b18ba 0x1a3c49a85a71272) (w 0x1b2405b85930096 0x145449b83f71276 0x183c64d404b87f6 0x197c36b85df1272)) (q (w 0x24b460086b3076a 0x310c51c847d107a 0x24ec36480b7086e 0x12c1fd8515126e) (w 0x18fe5dd8931127e 0xcb43c6c3271989 0x1aec67ac923198b 0x24ec05b863f0d22))) (q (q (w 0x2eec498893f0096 0xdec1be8cce8c7f 0x345e28b88ab19ef 0x345c41a83d71a41) (w 0x169c2d58939141a 0x2dc47789290ade 0x1eb431f893107ee 0x2eec49b8a670f8a)) (q (w 0x34c649d83fb0d92 0x351c10484810e39 0x14446388797124a 0x23bc49489330a26) (w 0x82a104c6c90b9e 0x310a105c8cf0266 0xef449682091a1e 0x155c2bd83bb077e))))))) (q (q (q (q (q (q (w 0x2d945e88d31126a 0x214463787c517ca 0xfdc49d86c914ce 0x24c41fd8bbb126e) (w 0x343446742098b26 0x1a4449689351246 0x24c449d82090d1e 0x79c2c84209816e)) (q (w 0x24e450683bb1a2e 0x33d2289c6bb0c1e 0x1aec32f8649052e 0x155c63889250d66) (w 0x1eb45b28513126a 0x24ec3648a6710a2 0x2eec49b83f70aca 0x2dc31f893107f6))) (q (q (w 0x316c67b45138412 0x1a3c34889351246 0x24ec28b88ab0a26 0x2dc31f893107f6) (w 0x24b46888ce28a27 0x1b2453387ad0f8a 0x2eec49b83f71276 0x18fe289893107f6)) (q (w 0x1aec31f869119e9 0x82405b89311276 0xd141ae89248c7f 0x1acc32f86490516) (w 0x13e42e7811f03f6 0x31bc3e28b6517a2 0x1a3c2ab8a6710a2 0x824289863f126a)))) (q (q (q (w 0xfdc49d86c9016e 0x8261fd8bbb126e 0x338a289c47f19c9 0x34bc607463f906a) (w 0x1f345898aab0882 0x34fc26885150aa6 0x2eee1fd8209142a 0x1c6c2e787530415)) (q (w 0x5c02384810c8a 0x1fd421f84f909ea 0x178c3e68b131556 0x24a441c85390aa6) (w 0x5e22e86c911de 0x2aac21f83d91a41 0x154c00b87cd1626 0x22aa00bc8ef1252))) (q (q (w 0x2224023c51715aa 0x5c671420b89d2 0x24b42b784d10416 0xfec30a8937142a) (w 0x24ec4988bbb127e 0xfec69f80b70412 0x24e40238834802f 0x24b427488890c1e)) (q (w 0x134449d83fb0d92 0x2dc5dd893f0412 0x356200bc931002e 0x8242688515106a) (w 0x1a3c1fd86c91262 0x11e49d8017126a 0x24c4105c4e91ab9 0x11e023893f0c8b))))) (q (q (q (q (w 0x24fa56ac0b70412 0x24c456a804b1a4e 0x2dc49684e91112 0x11c496404b8412) (w 0x18ea023c209016e 0x114c4938863050a 0xfd42a9818b0312 0x28e43e689310a2a)) (q (w 0x134449684e91112 0x17740258209016e 0x31bc5e885570b92 0x24d449d868f0d92) (w 0x11c49b83f7002e 0x1914496401787f6 0x2dc00b893f0412 0x13043068cb8802f))) (q (q (w 0x24d4349892d1246 0xfa42ea86b10c2a 0x12e64e8656808f 0xa2c154834f1249) (w 0x5842ed81fb0096 0x82627285d50982 0x24941fac133119d 0x8242eb8c1b07f7)) (q (w 0x13d427b83f1023e 0x1f643e687291556 0x183449c845d0aa6 0x1a4c49184d10dde) (w 0x24b427285d508fa 0x5c05b8615126a 0x13942ea8c590a2a 0x82605b8017125a)))) (q (q (q (w 0x1754322c3e1098d 0x1ac633b8c068bab 0x249c56ac3270741 0x2d6c3188251107e) (w 0x30dc6674bbb8f86 0xaa460d821503a6 0x24d434989230d62 0x2eec27b811f07f6)) (q (w 0x24e422e85d508fa 0x145410486ef0c1a 0x1a4c4918593127e 0x2dc00b8615126a) (w 0x1a4c6a741d3925a 0x74c35d8cc51246 0x74e49f8209016e 0x24b41fdc4910ba9))) (q (q (w 0x336434989229777 0x1e4430a84c9126a 0x24bc49684210922 0x24c449f820903a6) (w 0x13a43c641d3802e 0x24d4349892d1246 0x19cc02386150d6a 0x122c1d98534808f)) (q (w 0x18341be85d50e46 0x333c2fc8c270c2a 0x30dc35984f10d62 0x248c3398931008e) (w 0x185449a8693125a 0x82656e8c26808f 0x2eec359416182c2 0x11c49781610f66)))))) (q (q (q (q (q (w 0x2dc00b81d30ce6 0xeb42d38c66808f 0x1bbc4778929126a 0x11742ef853882c3) (w 0x14e626082f883a7 0x117c037801f10c5 0x1f3c42985531156 0x333c3e387bf0e52)) (q (w 0xaa415084f5124a 0x195432b847d0516 0x158449186370c6a 0x13a40b0856f0d26) (w 0x1bbc00b863d17d6 0x16c435583e907ee 0x14542c981d31272 0x24b405b893709a2))) (q (q (w 0x24d450a83ac80df 0x5c31e88ef1252 0x19043e641618dde 0x11740e985530ae2) (w 0x154c2d187ce83a7 0x1ad21d6c5150dde 0x18ea2eac0b71942 0x13e2300c60104fa)) (q (w 0x1b5c41e8aab07ea 0x333c141863b0bba 0x114c22f88630c02 0x74c49c86ef075a) (w 0x14e20e9c3f70a2a 0x74c4928c3d0552 0x175432f86770d5e 0x1a4c4918beb002e)))) (q (q (q (w 0x2dc274888902c2 0x15841fb84d10a2a 0x24dc1fb81610ade 0x24b4037851509a2) (w 0x1be0238931127e 0x1bc496820b016d 0x331435b406f9262 0x344c4044161816e)) (q (w 0xfdc22e85df0c56 0x3e45aa41d38a2a 0x326c32882f905ee 0x1a4c49181610d5a) (w 0x169c2d885af126a 0x5c21b81d31272 0x164c49b86ef016e 0x2aac25184f482c3))) (q (q (w 0x15d42a9883d1a72 0x74c58887d30dae 0xfdc377845d0bbe 0x345449c41d38a2a) (w 0x584359865f03a6 0x5c31e8937127e 0x1a4c67a41d3816e 0x58405b86bb03a6)) (q (w 0x333a0b0c92d127e 0x74e1658cf710aa 0x5c3398c370d6e 0x24c40378161016e) (w 0x109c282406f808e 0x14a461341618862 0xeb664f892c8417 0x2faa1fac931016e))))) (q (q (q (q (w 0x340a0b0c49102c2 0x161449c86550bbe 0xf8464d8a150b4e 0x24fc49b84370b26) (w 0x2bd2213c4c70a1e 0x2c4c6788be1027e 0x197c36b8401107a 0x1324210850f0d66)) (q (w 0x24fc2ef845d0922 0x175621583b88a73 0x1a4c32e82ef1245 0x1aec30789350ac2) (w 0x132421385391272 0x24dc37784210922 0x14e605b8017125a 0x1084248864515b9))) (q (q (w 0x14e433986b3125a 0x11c037892f07ea 0x11e49880b7002e 0x82a037c45d19f9) (w 0x18fa0b0cbeb02c2 0x24c428a86c3008e 0x20240378ce88417 0x164c2d38a391272)) (q (w 0x24c43618047016e 0x11641eb843e8a73 0x303c25180b5109a 0x24dc1fb8c430bca) (w 0x1acc32f86d70c2a 0x299c41e87ad0f8a 0x18f449489331472 0xfd402380b7002e)))) (q (q (q (w 0x82c49885150d86 0x1e2c491420b8a72 0x2cac467453985de 0x24c449c845d0c03) (w 0x18d605b893f008e 0x10dc31a85af1a3d 0x24c428a83f5016e 0x24fc361820b125a)) (q (w 0x180405b420b808e 0x24fc498804708ba 0x128c1eb884c8c03 0x3502251c553087e) (w 0x117c31d886303da 0x303c05a84a308a6 0x24dc1fb8c430bca 0x177430089390c1a))) (q (q (w 0x1aec32f86770dae 0x1eb43e2820b0d66 0x28e453387cd107a 0x5c31e89291266) (w 0x1b0c1fa8047016e 0x82e498893f0a2a 0x124421083fb084d 0x10843c8840087f7)) (q (w 0x24bc213c4910992 0x5c49883f50416 0x197414585388947 0x177c49c860f0ac2) (w 0xc0436b84a3126e 0xfec35986bb0cbe 0x2dc24884c901ba 0x24bc49f83f51262)))))))) (q (q (q (q (q (q (q (w 0x28e441e80170416 0x24b2023c92d008e 0x24bc023850f0842 0x11e00b83f50416) (w 0x24bc49684271261 0x11c49f86c1126e 0x11e00b83f50416 0x1adc61b81d31261)) (q (w 0x5c1fa81d38ce6 0x176a00bc0b7008e 0xaa465440478aaa 0x82e0f885b6816f) (w 0x172c333804f17ad 0xeb4498404f8dae 0xfd62568a50875b 0x24ec347861b1269))) (q (q (w 0x1adc32f873c87f7 0x20f444489270672 0x1b2451c8c7f107e 0x1c8a210c93f1276) (w 0x2cb2213c3b50cfa 0x15ec2c98c7f107e 0x155c2138d550776 0x186c3088937126a)) (q (w 0x24ac4288be50c2e 0x24ec36484f1002e 0x31b442544218842 0xeb41fd84208947) (w 0xfee00b892b1262 0x2d02210c5930945 0xffa251c08d0112 0x24b21ffcaf30f3e)))) (q (q (q (w 0x320c26643fb87f6 0x24b449a89230796 0x5c495868f0d22 0x180600b8cca8a73) (w 0x1c7231accff0771 0x193449180450532 0x11f407a84010f3a 0x7426384cd0782)) (q (w 0x15ec2be83bb07ae 0x18fe49688ef1252 0x154c63f88890842 0x2c542ef804e8843) (w 0x20f400b89291266 0x1b1c6378bd11472 0x1002027c939126e 0x124c2518451081e))) (q (q (w 0x15ec1dd84c7099a 0x2f9449680171256 0x1412200c53910a2 0x191c23e84c71782) (w 0x1acc2e4865f07e2 0x24fc20085930c4e 0x11942338863009e 0x114c308893908c6)) (q (w 0x2f945b28bd10842 0x28e44288c6f0f9a 0x185c49b86c70aae 0x14e400b892b125a) (w 0x180449a893b125e 0x13e1d6893107f6 0x24aa1d6c8050a15 0x35521fdc0170c2e))))) (q (q (q (q (w 0xfd2200c3b5078a 0x35406643f5896a 0x128e22385048843 0x1d1c00e87990781) (w 0x119423186630afa 0x24e43f48a4b0b2a 0x24d400b89291266 0x1844344885117ca)) (q (w 0x155c00b892b0aa6 0x1a2449a8a390f9a 0x18fa29cc6c7127a 0x155c00b89390b2a) (w 0x24d44288b6517ca 0x134449d86c70d12 0x14e430884d91112 0x24ec49e80171256))) (q (q (w 0x24c41fd8601126e 0xdcc667404f809e 0x119c1808d488a73 0x18fe2a986a9124e) (w 0x14d229cc3770a71 0x98438f4641876a 0x6dc2be425f84be 0x94431641b78b3a)) (q (w 0x7c433b8cce8b3b 0xe8463686b70462 0x222449384e90672 0x24f44968c7f107e) (w 0xf3401c8b548c8b 0x3d426682fd0236 0x31fc44484e9065a 0x13c32289308f1b)))) (q (q (q (w 0x1e462128bec8c8b 0x24ac361861719ad 0x1e6649a868b002e 0x1b0432a865f1495) (w 0x124430b89370ac2 0x5c4958799125e 0x18040278645127e 0x20ac31f4799925a)) (q (w 0x1b3451c883f0f9a 0x5c4958617126e 0x24e449a85950d16 0x292c36783ae8c7f) (w 0x24dc2b086550cbe 0x18fc49784910c2e 0x13e21d7c0171256 0x18fe0998a670f8a))) (q (q (w 0x1e6430083af1259 0xebe02789310c8a 0x191624a80f70991 0x1e6624586750ca9) (w 0x249c07a8c250991 0x31fc41f878d1112 0x13443498923125a 0x335a3cfc935127a)) (q (w 0x1e7c1fd89370d82 0x5c495893f0c02 0x74c1d7804f1262 0x24f41d784d1009e) (w 0x248c1e58d62809f 0x74e345868d126a 0x1b042ef8a391909 0x74c49f83fb126e)))))) (q (q (q (q (q (w 0x134449684d91112 0x24d42ca80171256 0x24e449883af0c02 0x13e4988d29009e) (w 0x13a0e9c2ad06b9 0x13e00b892b0c22 0x195a156c7951049 0x125c69643af8516)) (q (w 0x1806256849e87f7 0x10e06480c10085 0x1e7e2d5833b0d75 0x24f23d9c179119d) (w 0x1a2c49689230f1a 0x24f23c6c9350d26 0x18bc2ca8251194e 0x1e3451c88090c56))) (q (q (w 0x233c2ef817b124e 0x186c30889351272 0x218c30b89370d82 0x24fc63f88890f66) (w 0x13c2a780171256 0x5e4988d291262 0xd4a027c495098d 0xa2c17b478d8efe)) (q (w 0x1f4e33f86b68f67 0x1ad23f4c5b10a71 0xa046758ccf0cfe 0x1b7c35a482584f6) (w 0x1aca2ffc5ff19d6 0xe8241fc6e51426 0x24f438789270d5e 0xcdc29c484b8e0e)))) (q (q (q (w 0x18ec41f884b0d76 0x24fc3f488250bfe 0x1c04493893d1272 0x24c438787070e16) (w 0x17fe3d687fc8a73 0x5a3f4c72906a5 0xcdc35d40178a72 0x209625b86848a73)) (q (w 0x1bb4664484b8d6a 0x15542be48538de6 0xfa40f885ba90ab 0x19b43358cf890c7) (w 0x2ccc1b18c6a9113 0x13da455c017119e 0x22ac49848cf8252 0x23be57386a49157))) (q (q (w 0x248e01580c50335 0x33e2495c31712ad 0xd722d0c59f0b42 0x1b045ed49318436) (w 0x4ac097871c9267 0x94c12b872c926f 0x28563688cbc9277 0x4b609681310e35)) (q (w 0x2b4a3f8c68f0fe1 0x292e003800d0016 0x12b432a4a51866a 0x5ec4684af5896e) (w 0x2c560c5888a9623 0x126a595c55f15e9 0x12b46294b2d895a 0xab615684869683))))) (q (q (q (q (w 0x9fc243c3350741 0xdd41b88a4a9777 0x7dc1f6801e9783 0x19dc32b401f815a) (w 0x1a7436b4bd7854a 0x301e6278c4c97b7 0x1c60ad823500e1 0x2942612c1291061)) (q (w 0x1644854a51865e 0x22ec0b688de989f 0x2b9c274889698a7 0x187c5df4c598616) (w 0x2fe406e8b0b040a 0x604452813b1216 0xc44281840f023e 0x28cc5d38beb11d6))) (q (q (w 0x2d0c53c85470806 0x2c2e52c8bc30a82 0x2c2c46981411725 0x151c2018a33174e) (w 0x2c2e2a08b4314f2 0x2fe441b80dd1235 0x31c32f890b0f02 0x23a432e86550516)) (q (w 0x1be42b785611616 0x140c2078a590dea 0x2e9c5f588eb0622 0x29e42a384031466) (w 0x238a3c0c5411686 0x151c3c088378c36 0x186c2a347818a82 0x2c2e0c288a49237)))) (q (q (q (w 0x29f653e8c678282 0xd545fdcbfb1755 0x1bc437c8205172a 0x185c5e1861f177e) (w 0x319c46943558a8e 0x23a446f8355172b 0x2d0c53c8bf90922 0x1ca42a3885d023e)) (q (w 0x9041028b9486ab 0x1be43b083550362 0x29e430b8bc311be 0x187c5df885d04ba) (w 0xd562a3861111ce 0x2f8c3238ba311d9 0xd545cac8151042 0x10b4285885d04ba))) (q (q (w 0x1bac2298a1308d2 0xf3426686f10dea 0x184447388e908fa 0x2d2c5e1861f177e) (w 0x29e45fc84910c2e 0x151c30d8b451686 0x1bd43758b9486ab 0x1d8453e4b958de2)) (q (w 0x2eaa53ec467172a 0x6ec5fd4c6785fe 0x1d845b382450c9a 0x1bd437c88151012) (w 0x29f45624bfb8de2 0x18bc47685dd15ba 0x119c12e8bfb17c6 0x2fc403b808d10ba))))))) (q (q (q (q (q (w 0x1bac1d9835508a2 0x23a423e83cd11be 0x187c5df861111ce 0x124430b8b4b1786) (w 0x2d145a18a7917f2 0x2e7a1aac5470c36 0x23442e825d17f6 0x16542288bf100ee)) (q (w 0x2fac51988eb1462 0x2d145df8b4b06aa 0x186c30f861711ce 0xf3426688df0c22) (w 0x1244474848908fa 0x2d0c53c854717f2 0x1be43f48b9486ab 0x2fbc2514a318de2))) (q (q (w 0x12d45f444a3899e 0x29e41dc84890a0a 0x2eaa53ecb430a8e 0x3043c0890b01f2) (w 0x111c2638a130a12 0x151c2518a7d081e 0x2d0c1dc848911be 0x151c234846d14f2)) (q (w 0x128e060890a888f 0x2df452085491915 0x165437a86eb0aae 0x185c5e1454991d6) (w 0x29f62828a789483 0xf345fc802508a1 0x19745a58bc6972b 0x29e40a180c711a6)))) (q (q (q (w 0x24ca5f4c5bd023e 0x234c5f7c831172e 0x15845f4890b028a 0x29e437585bd0bbe) (w 0x1434520811f168a 0x187c5df8a7d0a1e 0x186c53c8baf11da 0x151c2238b9511ce)) (q (w 0x128c2864a419686 0xf1426784510112 0x151c5a18b951482 0x2f1a520c44714f2) (w 0x10d44698a7d8bba 0x2f1e08f84ff028a 0x30043fc85931959 0x23b42ef85490b96))) (q (q (w 0x2f1c0318ac503f6 0x2efc5e18b4b00ce 0x12fc30f86170772 0x22422883bb078a) (w 0x2d1446f86f10dea 0x239c22385470c36 0x290424888e90912 0x1142033cb4314f2)) (q (w 0x29022a4c3cd011a 0x151c53c84930c22 0x18440334a419686 0x2d0c2a48a411216) (w 0x151a033c4470a8e 0x6c41224a418c22 0x6ec51d8ba0958b 0x186c30f8b45177e))))) (q (q (q (q (w 0x28ee2a386f50df2 0x1e04284852d1725 0x19c5a184c711be 0x3e44854bc794f2) (w 0x2eaa5f4cb4301ee 0x139c5d38be9178e 0x19c20784c7099e 0x2d0c2a383c514f2)) (q (w 0x2f445bf88f0978f 0x23aa635c6f10dea 0x164c2ca83ef17d6 0x31fe5f48baa98e3) (w 0x15f40d881bb16d2 0x2d2c63587e518e2 0x186c30f8b45177e 0x242c474808d006a))) (q (q (w 0x124c281849109fa 0x2d0c37a83c5178e 0x29e42078403088e 0x19c52c8bc30a8e) (w 0x31fa01aca4111ce 0x2d0c26384cf0f02 0x2da62a38a79081e 0x28644158a551741)) (q (w 0x1d3c5a585950af6 0x134437a856f0ac2 0x29e45a184890992 0x1d3c1e588e28e9f) (w 0x13843c088eb1756 0x242c06080c70992 0x14245b483bb079a 0xd41dc8add0912)))) (q (q (q (w 0x100c52c88df1686 0x151c53c8067081e 0x151a01aca4111ce 0x23a252ac0670896) (w 0x30c4758b5f0cba 0x131c26784d117d6 0x30d46604ba18926 0x13645af88e90922)) (q (w 0x15f25e3c8ed11d6 0x6ec3fcc7f917ca 0xee45d58c71189a 0x12245f480211696) (w 0x2fac26384cd140e 0x2e9c30f8bbf178e 0x15845d0890b14da 0x237c5a186f50ade))) (q (q (w 0x103c20183f1088e 0x29645e1854714f2 0x23b452088e700ce 0x2da201aca55006a) (w 0x246c5a280350a06 0x237c53c806714aa 0x19e0c48ba6806b 0x21745a184c71466)) (w 0x223c8df006a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(11,95663820357678),(15,8597119583838369095820),(22,109413756493959),(26,9731563550),(30,954875282531164297),(33,1040449725315375251),(35,1062978718233084003),(36,6775141880085588885621298107613254),(37,75264598406563314047271062),(39,1094493471136858259),(42,792727552393306248),(51,83569394049041),(55,911162559152462534475478999119),(56,66498447057536491931697290),(74,783711556978466950),(91,73450729886136926427529384),(92,126033542186047456325828627),(93,65289816507438526236926088),(136,534854176828931903333271257224),(140,133602609111139),(150,122407096840658888262115334),(163,119859250954395),(164,105558351282222),(176,9335174031209609765079),(187,9664208927),(200,80273610948643),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(215,194621209362531),(219,108203325499056536303362089),(224,623996742240588306150480822446),(233,1094477525197996179),(234,1035927981128999046),(235,1035927981531652230),(250,128106058088617),(260,9335174031210750632136),(261,1080992019110232241),(262,2150183021712667094620374800023562),(263,10994736881380184383498),(267,1121530462130938039),(270,837765199746654363),(271,1053944579064430763),(272,1053937981860438154),(273,1053944578930204810),(303,123616834470152191827386402),(324,8855306451275415355536),(333,282280554095039643588122443794),(342,34346715893769085497495991580828807711499473190978),(343,837769598330101906),(344,1089973376620331187),(345,1089971177462849682),(346,1089973376486105234),(352,15532680958410100195348),(414,7084382990303103352984),(426,909809597161398302),(429,9335110971468977643707),(463,106115154452655),(470,986399382491603098),(471,134156727894067),(472,14794739153262386675778),(480,1468216364308684806),(481,33615965075103633936962293803352315611877976113218),(506,1058466323519676623),(508,2028466290842674116885172300431366),(509,1094495670428213395),(510,12175256455500821782538),(511,2150183031385254387290908018622474),(512,8929206035155875651785),(522,8634067138824709456076),(526,13355992207350704087117),(528,64383048328715367900954771),(531,9335174029561080512725),(547,945868085222170654),(554,63475173277808086433841299),(555,111225898334040836526432333),(573,131955691233424),(577,1522279352254496851),(578,8966104026352293486731),(579,106114684625049),(593,698140964632445023),(606,73752592536779443454320793),(629,136903761952921),(649,2332724719933924086383570313297926),(654,6369280803736156874078517545386043),(657,96718677800186443045756969),(667,138553297944732),(668,1121523865061171369),(675,1687647),(676,7933036814230610911367),(684,194620672491619),(685,194621209395299),(686,11806479192865622130736),(688,15705358563),(689,16242229475),(690,16242262243),(711,118761685434439),(717,7674768884196946591880),(718,13577600845760602931304),(720,20771641885508748347590385332159676450),(721,15385161086953734439004),(722,13282196226605859799080),(735,284378990019264943986674732126636339133730541925810210),(737,20106865613482366968483541180318138385),(738,9298280542512233455817),(744,13614273654228081426494),(746,121510263660744),(748,111225898334040836526440525),(756,7707632599821125231960260919255132),(759,837765192430837806),(760,13429788193594314162220),(761,316950433490457350055029080126),(765,16979968063),(767,2974031),(768,1089990971155439762),(769,8929264583050610270409),(794,76473745650166570851860680),(799,21270122678712561892974101005680992287),(800,995415378108162204),(801,940873120095352197866945404979),(802,1094493471136735379),(823,13724936101522781667380),(824,13724936103172250435636),(829,1139544311555612853),(835,8929066404872709161106),(847,8356830640249743242673235310608464),(851,2596450523211359444465491267534904),(856,1121529912375042229),(893,15643415502336132104254),(904,14351864145614343323654),(905,3121521),(906,14499438098204019736582),(907,14647012050793696149510),(908,129660319644891343849947155),(909,14942159955973048975366),(910,15089733908562725388294),(911,15089887040847405711394),(912,15385134030717125476378),(913,9187577558973267247304),(914,1121515066820534441),(915,10588710347877613092878),(916,3547451),(917,2596457948433337590067969590444111),(918,14315123789751604543522),(919,14499591230488700059682),(920,3186967),(922,3318039),(924,3383583),(926,14020102025498824958044),(927,3547423),(928,3318049),(929,14647165183078376472610),(930,14794739135668052885538),(931,14499591248083033849922),(932,15938563407515484930110),(933,3187043),(934,100059920719902),(935,344404639563472819249135329629635605160006),(938,2596450522304591288276824347000894),(939,3383599),(942,11179303436498420613182),(944,3547439),(946,11437526296992653131814),(947,14647165200672710262850),(948,1035929630799093894),(950,8486326530506415587462),(952,3547447),(955,3383611),(956,3039595),(959,2842939),(960,8006801243932963102775),(961,80273610948675),(963,3023169),(964,3547457),(965,2596450522303779392823708514402326),(966,12802589860397788250138),(967,3285347),(968,121510599155912),(969,3318091),(970,14942313105852063088706),(971,15052993570294320398402),(972,1121529913046393045),(973,3318099),(975,1121523315305160857),(977,80273610948709),(978,3023183),(981,3481935),(982,3514703),(984,1974499),(985,101167352037427),(986,80273610948638),(987,111833423646563715519512691),(990,73752592532275843088703636),(991,3416411),(992,3039579),(994,3514715),(996,21270122678719211833604282395885453374),(997,1035908187906162790),(1000,1139544311555924178),(1001,1139547609419415733),(1002,1139544861982810325),(1003,1089951383434608754),(1005,1080944184179867760),(1006,702641815480746012),(1009,2515288693821595292415957181939761),(1011,7505036313162774394761121958354994),(1012,15975429841075831128090),(1016,124826313759663920238805051),(1017,13318999627365622546498),(1018,3383659),(1019,2973999),(1020,13392867679450681851942),(1021,2974043),(1024,1094477526137757862),(1025,2515288693821595292415957181939756),(1026,121510733349021),(1027,1116972981198831736),(1029,13208413754460270772294),(1030,132504104665233),(1031,824256049930616982),(1032,869295345343209638),(1035,3121523),(1036,3039535),(1037,15975429841075831193642),(1042,1135041812513890484),(1044,1053922586415644778),(1046,3121529),(1047,1139544862318362829),(1048,11585118287070851620890),(1050,21270122678718304475098231927588118590),(1051,13892370462),(1052,34155733486843123370377230),(1053,2535603294400441313178694900719696),(1055,9335174031760506552529),(1056,2842959),(1061,76171514204269013099806900),(1062,282280555201983913344918634514),(1063,950360688727310483),(1064,15495841549746455691326),(1065,37783212016548399215534128),(1066,13208891138769618264102),(1067,837771247530205330),(1072,11622025295916985909356),(1073,1117024664621359281),(1091,684627416971264024),(1092,20771641895413477735266988153133924386),(1108,9003105606939157643476),(1109,106114549792814),(1126,810746350761476242),(1127,856691382891383663476418764829),(1143,62478746314896737574034045243736522848),(1144,503678055741792582904572271427788129263714),(1145,869296443176206390),(1147,837749804301860922),(1149,864771402066083904),(1150,20106703344301110340738612848971055138),(1151,927821796849270862),(1153,117659825176744),(1155,981864992377716826),(1157,80273610948703),(1158,69520060747405050101547142),(1159,1035943925054292115),(1161,8633918497494601515146),(1163,21270183535852147492021422507839438896),(1165,1892447),(1167,133605831188693),(1168,1135006073687965820),(1169,116009685147786),(1173,9150404751430072582169),(1176,1058448728715903115),(1177,14020102025498623565916),(1179,123615100291544634567647238),(1181,117269494144196338226946082),(1283,1094495120471548102),(1284,783705507583754289),(1285,8929061901822569136274),(1286,12322934001327489499206),(1287,1612353544764842051),(1288,1612353544764842019),(1289,14832836817),(1290,104575551798932479471476767),(1291,91276186993368266130579473),(1292,3383655),(1293,131948912320577),(1294,16107044929),(1295,126450683093057),(1296,11474154062865580212238),(1297,2941231),(1298,1117019159009239136),(1299,1117019161626460249),(1300,136347495702593),(1301,1117024659184681049),(1302,3449209),(1303,2596450522303779527950940601040922),(1304,176616262771927635653284396194814063781534809362513946),(1305,119311441690777),(1306,100067235602495),(1307,13872496542763753201752),(1308,15237587132714521968702),(1309,36574175435393537763893270),(1310,986403780672577675),(1311,2596457951153937287611640585895992),(1312,1974367),(1313,1080943081916342302),(1314,3481959),(1315,15680263944040574664742),(1316,13909421559407434252350),(1317,819754099772031030),(1318,2596450523211285643983345752408126),(1319,14362091585),(1320,7121276478450052571190),(1321,128649974784065),(1323,119311240405195),(1324,15772246111),(1325,1121529913046130869),(1326,116562259992721),(1327,71334740879533037279838348),(1328,91277699689437103546294314),(1329,828762948495417479),(1330,13613976375965979590670),(1331,15790989454925808517182),(1332,864786790262235195),(1333,105565330604095),(1334,968386083359498375),(1335,128657491705979),(1336,136354878636151),(1337,14631485535),(1338,136353804632183),(1339,136354878374007),(1340,1785951),(1341,91277847263391892245962766),(1342,71632802856803546689822746),(1343,102266258858047),(1344,1094477525801844870),(1345,1135043461982617785),(1346,13577348635934796931113),(1347,118211527385238),(1348,3023207),(1349,837771247731761298),(1350,1121523864993988761),(1351,86319984803898),(1352,9298028306845622304814),(1353,7969862727489610219656),(1354,117657543196806),(1355,65289669010057027776749704),(1356,86319984803870),(1357,3514721),(1358,12359895057215831916606),(1359,132504104665257),(1360,12885958686),(1361,105563317870616),(1362,2744623),(1363,3449143),(1364,102258809692190),(1365,3383643),(1366,2892123),(1367,1135026965348048954),(1368,3416379),(1369,2580767),(1370,105565599572026),(1371,138547122929729),(1372,119859653386330),(1373,3121499),(1374,1134987379708313724),(1375,80273610948704),(1376,9298028310144627409052),(1377,2028448957264014187371642338213922),(1378,11142585555746422120462),(1379,3481903),(1380,93698576846899878155304982),(1381,3383607),(1382,11585361489697268260890),(1383,1117005969500332110),(1384,12885418043),(1385,819735405792378934),(1386,136902151168176),(1387,2596450522303779392819309930921998),(1388,1117010368218447929),(1389,1040432131183337622),(1390,139103053766856),(1391,3416445),(1392,3514655),(1393,1121530462063755417),(1394,1859759),(1395,1116998272918749241),(1396,11548112178695171801122),(1397,963876435008110638),(1398,7121262964894740168750),(1399,869297544836096124),(1400,133605831123122),(1401,14315123807345938333762),(1402,133605831155925),(1403,12215238719),(1404,136347428249630),(1405,136351656632350),(1406,1139547611231617208),(1407,986407080079573139),(1408,824241204979908742),(1409,864786790262235191),(1410,1117025761380720704),(1411,1116998272918937664),(1412,136351656632416),(1413,85768416772113),(1414,302093035074274944803613655062),(1415,1139547611231699122),(1416,100062068219958),(1417,3383631),(1418,819738701575233590),(1419,136352327803005),(1420,9298280537558256320614),(1421,1139547611231748312),(1422,136352327802993),(1423,16644055165),(1424,16644055070),(1425,16644964481),(1426,16644571265),(1427,136351656714294),(1428,869293695404310624),(1429,1094503917571219669),(1430,981904030141407378),(1431,14832279698),(1432,102266258841646),(1433,12483674175),(1434,1040450275608510671),(1435,113261375381550),(1436,990912328639307915),(1437,12886327359),(1438,108203325499062034197168166),(1439,2454451367624186462040841685172271),(1440,981904030141407383),(1441,1753183),(1442,15435874399),(1443,1089999759597133854),(1444,1053905541636317280),(1445,1089999759597133919),(1446,16645005533),(1447,8080597228530393317516),(1448,136354877939814),(1449,118211795427475),(1450,1035923583082487942),(1451,133055269232743),(1452,842274297670213779),(1453,3481969),(1454,1135026963334561885),(1455,309521584070648513799190675530),(1456,94905178327221624293941274),(1457,3529495831922844212546332300492814),(1458,3449203),(1459,3383667),(1460,7748546850544421707871),(1461,3121515),(1462,3039601),(1463,3039543),(1464,124524082331790107717861432),(1465,102266796662930),(1466,2028404384168011861222355525255174),(1467,79171279904797),(1468,1121523315238314134),(1469,108203214751035348977377327),(1470,1135043453391888414),(1471,3416435),(1472,3088755),(1473,113945760035721320269103154),(1474,3039591),(1475,767558491468922935149192429615),(1476,2580783),(1477,1116976274834137143),(1478,9150422825756194070571),(1479,927847086824366158),(1480,83569326415901),(1481,85768416772121),(1482,7933045821979957477511),(1483,3121467),(1484,2941239),(1485,801734202495860794),(1486,111225898279992692725637137),(1487,111225344837134236367839249),(1489,139104060407925),(1490,95207262005507409876238374),(1491,10201325592),(1492,864757652734271518),(1493,12214591542),(1494,916112505662629218849355423799),(1495,1139531116342493384),(1496,85768349671449),(1497,7969930299079226622057),(1498,85771571437598),(1499,869292046606532638),(1500,79171279904793),(1501,106114214731921),(1502,9664462873),(1503,11677720622),(1504,869294794916208694),(1505,15704342623),(1506,3481963),(1508,9335169527061367455956),(1509,94905178363250421312970778),(1510,109412288167125514036142127),(1511,302090014530698914298193068058),(1512,3416427),(1513,2974007),(1514,316949526648410570413251641370),(1515,1121529913046163637),(1516,7416487435123968778406),(1517,7707632599821125231956412091564121),(1518,76171477315281166437613746),(1519,9150449786876590481433),(1520,1094495120404332698),(1521,111225898334040836727767088),(1522,3449191),(1523,69519986937908557633470598),(1524,100615448510559),(1525,136903762043084),(1526,121510599164104),(1527,316950433158366403935867363354),(1528,936862535503896711),(1529,972895728220422279),(1530,69521167673662057454157958),(1531,134704738697353),(1532,968389382498336903),(1533,502284358098863906966545720423301308080142),(1534,842273746773524627),(1535,1090000867967975594),(1536,9298280542513307254996),(1537,102815746965555),(1538,9002983991055238496320),(1539,896342341883292443312474710090),(1540,12953518129),(1541,12953493680),(1542,1080970025589129360),(1543,12765709902292852490266),(1544,16616688732438838669006218255830958086),(1545,138555110105300),(1546,9335151511563212128460),(1547,134156726853683),(1548,1094477526070509718),(1549,1094477526070542490),(1550,12953518253),(1551,15772336230),(1552,14362165350),(1553,139104060383445),(1554,94905289007702009469853725),(1555,1139547611231781084),(1556,138554908754132),(1557,981902376980406299),(1558,138551351058529),(1559,1094495120471548054),(1560,1139539913039519898),(1561,115154685747236362636574746),(1563,136905573990569),(1564,12802616914984861155390),(1565,120410617782426),(1566,1094498968359362743),(1567,828762948898046099),(1568,37783285731457754301284414),(1569,21270122678716490975679337792155541566),(1570,856692290065372727563801321501),(1571,139104597278893),(1572,106393478589529442245902416),(1573,503678053084544353624383816285146531192859),(1574,13356005721448725102666),(1575,698138216188919903),(1576,702645114417438744),(1577,10469769281),(1578,1099011914909311159),(1579,111225898279994892151955529),(1580,537330963897028757841930297399),(1581,1121523315305275561),(1582,2596457951153752811171401891020880),(1583,111225898279994892219064399),(1584,61057026490673648194666635),(1585,8966176068551893532811),(1586,106115221495953),(1587,801732003204161590),(1588,1035925232752582790),(1589,8458391268881625415531563850678367),(1590,1121523865061171353),(1591,15348267597156779278398),(1593,1040432130579177622),(1594,316950433490457345656982569022),(1595,14056995511997110665278),(1596,2596457951153826611658494940250174),(1597,6789090952341408063623),(1598,15200693646216638922860),(1600,9298276039463033086162),(1603,133597307232307),(1604,12953452601),(1605,2596440617272824533274312479211590),(1606,8966176068551625236614),(1607,13208918160367315337286),(1608,2596450522303779392825357446234138),(1609,118761685926023),(1610,15385161086953734373468),(1611,130870573684138420438614038),(1612,76171514204273961841959128),(1613,8486475169637500305608),(1617,1121523865061089449),(1618,111225898279994891749154864),(1619,136902151110809),(1620,8486331036855090659496),(1621,21270122678712561855950000221925490719),(1623,777463220266303735857462722591),(1624,74961333870937287085834423),(1625,128106058154153),(1626,7674534665130284777607),(1627,1080992019110232231),(1629,13208891138769618264134),(1631,13097485548602093813766),(1632,9298276039463033012434),(1633,1040450275608510665),(1635,13614273655877617483884),(1638,76171514217785310546993368),(1639,810743601982406702),(1640,134156727500883),(1641,134156726722611),(1642,2596457951153826598147146302324798),(1645,972895731106373785),(1646,828762948696940713),(1647,1094492920239800467),(1648,1040449725516660871),(1651,102266259726474),(1654,12952477745),(1655,7969822195092963901585),(1657,623995835435588178280642674888),(1660,20771479616325677961960456857401491490),(1661,2596450522304480576290483232964670),(1664,70428452361209932601024662),(1666,856692290618775049775289180186),(1667,856692290618775049775289196573),(1668,968389378673074311),(1669,9187518998982964994201),(1673,562182363670296690680491524056165521154122),(1676,4206317070399232958482),(1677,856691383371008017142481829967),(1678,856718282523955312747640217679),(1681,129662016957052695708631120),(1682,139103053611165),(1685,940873120095352201167024037995),(1690,626471110239484295984830455961),(1691,8597155617034575487126),(1693,129359785610246974478180414),(1694,13466573562360965169186),(1698,9335169527061367455961),(1701,2596457951153937301133984742998078),(1706,8929206035155875692742),(1709,14020102025499160502364),(1711,7505368051775523558423482646446130),(1712,869289297358069899),(1713,972895730301067417),(1715,968389381894381703)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x284c2288b950129 0x131c30f85050a1a 0x2d0c2238403012b 0x111e01a8a790a8e) (w 0x29e4283813b1769 0xf34485803511be 0x29565a184470a8e 0x29545d0c8051615)) (q (w 0xd442e88df14f2 0x151c5a18447078a 0x2f1e66686b294ab 0x151c22383c51741) (w 0x217446f8a791686 0x4fc5854ba1806a 0x29e452a8ba10a0e 0x295601a885d11be))) (q (q (w 0x100c1dc8b5300cd 0x2954207890b078a 0x2d0c22383cd14f2 0x237c01a885d0a8e) (w 0x30046798722888f 0x191c5b6862a94ab 0x1bac4758b7d0b2a 0x191a5d0c6f10dea)) (q (w 0x197c35c4b85970a 0xee45f585c4986b 0x295427480668b8b 0x217446f85c50766) (w 0x29e42488489006a 0x1d8456245c59686 0x9745f1881517f6 0x1dc52a8bbf0982)))) (q (q (q (w 0xecc20184510c3e 0x15bc2a386f90dd6 0x2d0c244849108fa 0x7fc38f4ac594f2) (w 0x1e7430f8bbf036a 0x191c00e86690782 0x1fd45b3857d0b96 0x322c31588091432)) (q (w 0x10dc37886f50dd6 0x119c47088cb0a8e 0x177c46f803510ba 0x742c98c00803b) (w 0x2b141dc8beb07aa 0x2e84244856f0b8a 0x237c01a885d08ce 0x239c5e188ed0bbe))) (q (q (w 0x12444748b4b1482 0x111c23e8b4314f2 0xf1425f8a54803b 0x119c2ef8ba1003a) (w 0x23a45a58a4111ce 0x111c23e84910912 0x29e42a38b431786 0x15bc01a885d11be)) (q (w 0x185c2a3401d91da 0x151c30b801c888f 0x17162968b0a803b 0xff415d87430f41) (w 0x19340da85e10bc6 0x9042e585cf0c8e 0x20243b087f516ce 0x1bc437a86f9102a))))) (q (q (q (q (w 0x2c2e601864c958b 0x28c42ee8ac50c5d 0x47c0a288d3040a 0x1bac02285c50a16) (w 0x238446584f1086e 0x119c24888e908fa 0x2dbc1744a3184ba 0x1aec32f83010c8e)) (q (w 0x2a242be4ac58d66 0x23ac5628593173e 0x2e9c5d581bb0b86 0x3cc07c80dd0982) (w 0x2efc518890b06aa 0x1be4308861f11ce 0x237c2a386f10dea 0x11f45e1803510ba))) (q (q (w 0x12445a588e90926 0x742238b4314f2 0xf14536806686ab 0x100c20783b91216) (w 0x2d0c249848906aa 0xd442e88df0a8e 0x128c264406794f2 0x14245b48781079a)) (q (w 0x151c5a18b390a0a 0x1d3c475435594f2 0x242c31a83b9018e 0xeec1e683c517d2) (w 0xd542018b691756 0x2d0c59c85050a12 0x111c53c88df0a8e 0x17144738067003a)))) (q (q (q (w 0x217446f8a791482 0x133200ec01d006a 0x20da01ac4c71246 0x242a00ec547003a) (w 0x2fbc4b281450286 0x14144f0811f0a1e 0xf142258baf0a1a 0x2d0c37584cf17f2)) (q (w 0x150430889db14f2 0x2f0c30f8bbf003a 0x324a033c5470c2e 0x5144858b951426) (w 0x151c5a185010182 0x28ea0a1c06714f2 0xd564ef8ba70622 0x2eac2688beb1466))) (q (q (w 0x103c2258be9098e 0x29e45a18c3b0a1a 0x15042a3861113b6 0x128e03380dd003a) (w 0x2e542e1c0891215 0x130c509809508a2 0x19c06085471686 0x2562518a790a02)) (q (w 0xf1456e8bef13c1 0x50c4b28095098e 0x29e45a186eb0a1e 0x742a0861113b6) (w 0x185c5e1861f177e 0x256251811f0a8e 0x3cc2688beb06a9 0x242c2018bab1926)))))) (q (q (q (q (q (w 0x25459c850517d2 0x19c06e84a30182 0x151c5a1861113b6 0x19e00e854114f2) (w 0x17742ef8d4513c1 0x28dc5c08646812b 0x18b20a1c6f10dea 0x152403b8a0917f6)) (q (w 0x1824216845117e2 0x19844f08bc9046e 0x277c51280950286 0x2774244847d0dd6) (w 0x12fc268801d0a82 0x2efc28186230982 0x185c5a58bc30c3e 0x2d0c53c80670922))) (q (q (w 0x50e2a3861b168a 0x1b9421685491771 0x151c53c80670a06 0x2e9c00e854117d6) (w 0xd565a1814309d2 0x34406f82930e31 0x22ec3b387430e2e 0x25941fe81410f42)) (q (w 0x172c102820703fe 0x13c421b86f10b92 0x11f448489d51326 0x47c00e854113ba) (w 0x2d2c5e1861f177e 0x29e403384910c2e 0x151c30d8b451686 0x34640e8bc5103e)))) (q (q (q (w 0x150453c81411761 0x2d844b240df803a 0x150437886f901be 0x187c5df811f003a) (w 0x1ca42a386171786 0xd5432f86471042 0x277423e86f10dea 0x19c24886171696)) (q (w 0x151c30d8b4514f2 0x13a45d3801d0a82 0x172a06fcb430286 0x2f14316857d047a) (w 0x1bd43758b5b148a 0x6ec63342078de2 0x2efc30d8b450362 0x1522149c5470c3e))) (q (q (w 0x18b43158a0908a6 0xa4c2be8a191012 0x81c40e864d0516 0x11f437886f50dd6) (w 0x2efc00e854113ba 0x185c5a58bc30c3e 0x2d0c53c80670922 0xd562a3861b168a)) (q (w 0x7fc2e587f70481 0xa4c3cb871f04aa 0x191c14582bb0cce 0x16642cb80d10c9a) (w 0x37c4f085df06aa 0x2fac274841b174e 0x1bd437c80110286 0x24244ea89930de2))))) (q (q (q (q (w 0x742a089dd08fa 0x187c5df85030982 0x124430b8b4b1786 0x2d145a18a7900ce) (w 0x1d62068c5470c36 0x1e406fc2430e42 0xee423488731412 0x11444b283e5040a)) (q (w 0x3444858059028a 0x187c30b8bbf1786 0x15042a386f10df2 0x12fc2448493003a) (w 0x19c281811f1686 0x296428540d194f2 0x5c45d3414394f2 0x151c226850a8527))) (q (q (w 0x1fe21aac0d114f2 0x25401885c90362 0x2fac48583eb144a 0xfc4201840f0772) (w 0x2d145a583550a16 0x3440a18bc31236 0x15042a386f10dea 0x12242488493003a)) (q (w 0x2d0c26084bf14f2 0x18444ed409580ce 0x15042a3809501a3 0x8145324095803a) (w 0x5ac45d414397c6 0x1be410280de86ab 0x2b144ef40df8de2 0x2fa45d581bb167e)))) (q (q (q (w 0x1e406f8965028a 0xf9c23688731412 0x1bc437a86f908a6 0x19c24889dd08fa) (w 0x2efc00e854114f2 0xf1426680dd023e 0x313a1fecb430a8e 0xff4226c451004a)) (q (w 0x124c2a383c5099a 0xff65a18a7900ce 0x124c2a384c50899 0x11365a18a7900ce) (w 0x51421a8a7d12c9 0x13341e6890b00a6 0x47c5df8493089a 0x12445a583fd0772))) (q (q (w 0x186c5a286171786 0x187c285861113b6 0x19c24480950a8e 0x742a08a791686) (w 0x25940a08354889b 0x21cc504807901be 0xff41dc844d08d2 0x2efc5e1811f1696)) (q (w 0x185c28589db168a 0x151c308861b0c3e 0x1224248801d0a82 0x25453c8b4300ce) (w 0x2e9c2368bb881bf 0xf14249890b14da 0x19c24484030772 0x103c5a1801d0a82))))))) (q (q (q (q (q (q (w 0xff62a38a7901be 0x2f446358c4d13c1 0x2d2c0dd857d0fca 0x164c4ed8b45177e) (w 0xfbc308861b0c3e 0x2fa40108bab07fa 0xee448583c5099a 0x100c20785031786)) (q (w 0x25406f83f114b2 0x122424985470dea 0x29e4033849113ba 0x25600e85411686) (w 0x7ec102828b1735 0x2342e140df8c9a 0x29e403384930a8e 0x11445bb83fd9686))) (q (q (w 0x2b7429683c51176 0x13f42a3801d0a82 0x2d0c53c8067012a 0x20745858964889b) (w 0x2d8c10381fb040a 0x277423e86f10dea 0x2d2c5e1809509fe 0x124400e8541088e)) (q (w 0x2d145a18a7900ce 0x128e1fe8077177e 0x28945e384e90525 0x21cc24884a30b26) (w 0x11344f085df07fa 0x151c30d84471786 0x19c5a18a79012a 0x151c068801d0a82)))) (q (q (q (w 0x2112068c01d0a82 0x28942ef85e9040e 0x184452a89db13be 0x34422883c5097e) (w 0x122437886eb177e 0x2d2c5e1850f13ba 0x186c5a28491088e 0x19c04a84fd0a8e)) (q (w 0x11344f08b4314f2 0x151c30f801d0a82 0x2784296835481a3 0x282422986eb17c6) (w 0x11b4439846b13b6 0x10ac1dc86171786 0x19c244809501a2 0x2d0c00e854114f2))) (q (q (w 0x37c12142078a8e 0x2054404876116ce 0x2d145e18b4b040e 0x282403c861b0c2e) (w 0x1bc437a86f9177e 0x13fc24889dd08fa 0x11b4439846b13b6 0x122404a842b0772)) (q (w 0x34453c8b4300ce 0x187c00e85410a8e 0xb141c1401d8a8e 0x180426640678462) (w 0x346061819e812b 0x143428584af0ba9 0x195416482ae81bf 0x2fd426742078cba))))) (q (q (q (q (w 0xff6248865c8527 0x124432a82c90cb9 0x111c157865c888f 0x73c17e444d8922) (w 0x128e0c5889488d7 0x2762278c20513b1 0x31644a645418c2e 0x13c627889648a8f)) (q (w 0xd422e1c5550b9d 0xd7c15945c5974a 0x18544eb45d586ba 0x18d65c4834e8c13) (w 0x2242333c7f70b99 0xa5c47b46eb8316 0x1bd61e383b88de3 0x6ac0f382b505f1))) (q (q (w 0x2dd238cca0b16aa 0x219a390c1bd036a 0x331c316474384ba 0x1aec35b85930cbe) (w 0x1d9e3b082408e9f 0x2dd23c0c29705c9 0x13322b3c3a90ace 0xb923d0c3e907c2)) (q (w 0x30a23f2c7851596 0x10c42ed46e18dc2 0x182a3fbc4070a16 0x18d4123460b846e) (w 0x163e268858e8c6b 0x142a3fcc52d0a15 0x207e51e849d095e 0x1eca41bc50f0a15)))) (q (q (q (w 0x1ca4120834f0362 0x20b436c47b38ec2 0x242e257849c905b 0xd3a48dc1bb13ad) (w 0xf4a1c6c38d051a 0xd5c15743d387be 0x1b9421282c50bb6 0xd5c2ed49238bee)) (q (w 0x142a518c6e509fa 0x28c42e986e306b2 0xfa445486b51516 0x32c49183b917d6) (w 0x2bd433986570caa 0xb0c1b688cc8ba7 0x174c35b8c371516 0x19cc32b86550196))) (q (q (w 0x1f4042885c8ba7 0x236403c886c9153 0x2cdc00b48a99152 0x28c60c088b09247) (w 0x269446c817b12ed 0x290623086309477 0x28d651a8b031285 0x21a248dc91b1299)) (q (w 0x25f446a8a5982f2 0x29e65c3801694cb 0x225453ec17511b9 0x228c0ba88ec95eb) (w 0x154c57a85151607 0x1ad257ac70b08ba 0x5dc5324b0b83da 0x1c344ff4b37815a)))))) (q (q (q (q (q (w 0x2cfe37f862a9673 0x317a5a1c45d0881 0x206c3a44b458e16 0x23525a5c6c51037) (w 0x1f5a5b0c977010a 0x1a5b1c00b000e 0x23325b4c26d04ce 0x88a5b7c26d04ce)) (q (w 0xe444794223845e 0x1c47b48f3872a 0x1c3da4b818016 0xe545c4c00d0016) (w 0xcbc1928b959496 0x2aa44684b9b866a 0x17ba479c8f31553 0xd8447945ef8726))) (q (q (w 0x2502479cb9b064a 0x2e025cdc3950722 0x2e6c5544b81801a 0x29ac1c5874c9737) (w 0x13fc257849e8e9b 0x29ae3d2844089ff 0x24ca0c6c18d11bd 0x1bcc37683f71866)) (q (w 0x2e0c3524b9f8df2 0xaa44748b4716fa 0x1bdc37986ed0516 0x20b43524b8391d6) (w 0x20b637b86f30dda 0x197c5be865711d1 0x23b42ef8b83105a 0x2e0e475859511ca)))) (q (q (q (w 0x2b9447188e706da 0x2e2430c861d0c26 0x2cec568830111a6 0x1d34194832d063e) (w 0x3447d4ba191e6 0x84410c8007174b 0x2eae30e8980974f 0x2e96003800b1749)) (q (w 0x256a5dcc6131309 0xe2c5d28ad106da 0x1d3418f83291742 0x16544164bbf91e6) (w 0x2bc4541482d8bbe 0x18644c14bc38cae 0x198462a898697d3 0x26044c2882d0cbe))) (q (q (w 0x18743098ae51306 0x26245df898b0c32 0xcb45d0838b12b6 0xc045688b3b0e9a) (w 0x29a44ad48f391e6 0x2e86257849a94d3 0x79e0f681e7049d 0x2efe22f84671355)) (q (w 0x2fc628a85171191 0x2fd64468181115d 0x29a25fccae50cad 0x145c4574a6994fe) (w 0xfdc21f4a7f92ca 0x300e24a829297f7 0x1a614c1cd05fd 0x252a619c331066e))))) (q (q (q (q (w 0x274a627c92f0726 0x2fc65f888b90a42 0x273a62cc66113e9 0x10bc0394c5f8cc2) (w 0x2162633c0a50156 0x2bb41d04c6b830a 0x31c60b7894c95db 0x2bb644588f315d9)) (q (w 0x31fe47983a10e99 0x9b4133835f1711 0x1d3457b888518fe 0x31fc1ca8aec98ff) (w 0x2bdc11d83430e9a 0x222c1ca888495db 0x320e32f8cd098ff 0xe1e4a5838712f5))) (q (q (w 0x239a5aecbf116b9 0x2bb25f8c953072a 0xd8c1ca88ad02d2 0xcdc1d04c858e9a) (w 0x145408bc29917 0x20b44724c9d8012 0x187430c8bf111c6 0x23b44748b7d0c26)) (q (w 0x2fc646888eb0622 0x2bdc5f88ae51939 0x2e54645836515da 0x32143a6836106be) (w 0x2e5264ec74d0742 0x2e56133826d06be 0x327657b874d193a 0x2e5657b8b950e99)))) (q (q (q (w 0x327e2648c9301f5 0x328604580870f69 0x2b945e1835703ce 0x322c5f8817d10ba) (w 0xd941af8b89114a 0x2e541d0836106c6 0x2bb43a68c9d190a 0x1941c14aed95ee)) (q (w 0x21c12781e9014a 0x2e5613781a90356 0x9bc0e2808b049d 0x1ed41d08b94838b) (w 0xe725cac1c504de 0x9ac5c447e58fca 0xfa465b426b84e2 0x2fc635a86b704e3))) (q (q (w 0x12dc1da8cb70d75 0x1b62642cbf10d0a 0x4fc2854c9d8dfe 0x11e265cc411195b) (w 0x1ed223bc4770766 0x18b223cc089011a 0xa0c5c44cbd8b2a 0xec08a4cc584fa)) (q (w 0x60e0c1885c9993 0x16e2467c6d1119d 0x19322dcc63b0c1e 0x62c46a4ccb96ca) (w 0x62c4424ccd910a 0x335e0c4888499a3 0x13e266ccb931109 0x11cc1dc4ce387ee)))))))) (q (q (q (q (q (q (q (w 0x33a60a0850899cb 0x2e163478b850af5 0x127c6aa800507a1 0x1bfc2ef8cfa99d7) (w 0x33ce10285ca99e3 0x1bea67ac51511b9 0x1b144764cf78d8a 0x1c1c5024cfb91a6)) (q (w 0x25f267ecb1f13c2 0x16da55bcc2d156e 0x1bea616c6110c36 0x291e3638557148e) (w 0x2e6a67fc8f3022d 0xe7c1d04d038686 0x343e19386ba9a1b 0xe8416982311711))) (q (q (w 0x224a688c3270d6e 0x221268ac9b509b2 0x23ac46f8d1789b2 0x340c1c884d11a22) (w 0x347e19183a09a23 0x340c6888d2184da 0x32c15a4d1195a2 0x2702693c2c90ca2)) (q (w 0xfdc4fc4d299a2a 0x34be16482f69a5b 0x1322698c8090c55 0x205c36c4d338192) (w 0x131c1f08c9a902f 0x23945cf88e69a73 0x187c30c861311b2 0xbdc06182b49a7f)))) (q (q (q (w 0x34445994d4185fa 0x3d446d4d118686 0x99c5c482d119fe 0x134447983a104da) (w 0xe4446a8aa91a22 0xb461a18b33070a 0x2aa61ba83711711 0x344601b80f30235)) (q (w 0x350e140827b1711 0x20a26a2c61511c5 0xcc4619800b001a 0x63442e4c33866e) (w 0x35c08e417782ee 0x2d062608b40831b 0x13fa370c4b90dc1 0xc9452844ff8192))) (q (q (w 0x5de0bb8a6494a3 0x285233cc6790fa9 0x1bfc5f147d58a8a 0x233600688cc942b) (w 0x356a1c6c6c50719 0x1bfc4994a658dfa 0x2f8e07c8c289267 0x341a614c4e31a69)) (q (w 0x150c6224d078a8a 0x6de34681b6988b 0x151a455c01d1155 0x6642b345478732) (w 0x33ce3678cf28acf 0x17a2426c3a71099 0x1c2c03745e98d8e 0xffe1d283fe80df))))) (q (q (q (q (w 0x29325f7c6ff17dd 0x1bf451f4a4d8e0a 0x317637f8c5c947f 0x310a41ac70b1069) (w 0x15ac67c4c438d9a 0x16862b485a099f3 0x2d2a444c56b1111 0x64c3904385870a)) (q (w 0x23f62b488fc8e43 0x1a7a625c6cb1895 0x14fc57a469f8e0a 0x1d3e37f874e95eb) (w 0x23c21c7c38f0f65 0x1a4456247b38d8e 0x25c001809891e3 0x2663858c56812f))) (q (q (w 0x341a562c52f1851 0x1bfc22b4c298d86 0x315e272840088af 0x17a25a1c53f1685) (w 0x1afc51f45e98e0a 0x20d629f8834947f 0xe12621c5431885 0x1b0467843858e06)) (q (w 0x291e3478a4699e3 0xf0a0a1c6ff0285 0x140420b43c38e0a 0x5bc464450180c2) (w 0x2bc45ee4d0793c2 0x34260128d0897bb 0x15f2111c223049d 0x117c4404d358aae)))) (q (q (q (w 0x1f842ad4d479362 0xc8c18e8cce9a93 0xad40028b549a9b 0x354616282f89a9f) (w 0x2cca6a9c3d10999 0xbf26abc3430c26 0x2b546814d59804a 0x35760e78bf09ab7)) (q (w 0xbf26b2c00b0335 0x356c5684d699aba 0x35ae07b88da9ab7 0x1cbe39787730631) (w 0x2d6c476806f11bd 0x1aa45c4883306ee 0xe8460583010646 0x238c47288d90b2a))) (q (q (w 0x186430f88e711d6 0xe4437b86ed0c3a 0x356c6ab8d0305a2 0x187c46c477395a2) (w 0x27c42ca8a049067 0x31ae0c08c6a9aaf 0x2e226adc45d13ad 0xd0c5994d6d86e6)) (q (w 0x35023b9c7731adf 0x11844d24d7183ca 0x2443da4d7390e6 0x118441940938126) (w 0xe44568827310ba 0xbe2419cd6f0ee6 0x22926bac6b50592 0x1bb42a985171552)))))) (q (q (q (q (q (w 0x35bc13682d10df2 0xb4656883910ee6 0x9cc42e80f519ad 0x2b441c887731ade) (w 0x1ad44754d779a06 0x1fda6bcc5930b2a 0x229467f8a33027e 0x2d1c0c2888511ba)) (q (w 0x2a6c2be818905a2 0x18c440488131432 0x9242b187b51af2 0xa7c16381b1039a) (w 0xbf447182a10592 0x1bdc376846b05f2 0x9cc42e883304a2 0x9b41338b89063a))) (q (q (w 0x2b441c887731ade 0xe4446d8d771a06 0x2802124c39111be 0x240a14fc9ed0b2a) (w 0x1f2a163c26704da 0x99c5b4800b001a 0x3440342d184da 0x13ea409c0070016)) (q (w 0x19844e1483387ee 0xfdc2e74cff937e 0x9245db8ad09a07 0x9261c887731ade) (w 0xe466a18397199d 0x140608b5505e9 0x184c1af8b3285eb 0x2b4607a82f88ee7)))) (q (q (q (w 0x184c13d82810721 0xe5c5c443918ee6 0xe841b083231a9a 0x1dcc3098af71666) (w 0xaa45e143918722 0x1fee3fd85ce8ee7 0x2bde5ee81c90ac1 0x200227ec4fd098d)) (q (w 0x2d8a05bc0b703ca 0x344038abd0cc2 0x682403c0070016 0x2af6003800b001a) (w 0x66a5dbc29d1199 0x1a126a6c00b001a 0x11844d64d6f8962 0x19844fd49ad90fa))) (q (q (w 0x14644e84d7793fe 0x9b41d04d79918e 0x19245b6862c9af7 0x1bcc37685570b2a) (w 0xe544a54b6d8dee 0x18742b04d7d91ba 0x295625c8a549aff 0x19526c0c5950d49)) (q (w 0x12446494d838922 0x361e0a0850a9b0b 0x2e226c4caed1735 0xd841af8d8b84fe) (w 0x61c46a8d8d8742 0x336e23e8cda9b1f 0x6160c28d8f10b9 0x2214479824911a6))))) (q (q (q (q (w 0x298c3da4d8f91be 0x1c4c50a4a6396b2 0xd8c4694d919266 0xdac5db4d938492) (w 0x245ca8d9586ba 0x2cec0bb8219027a 0x234c6c486d31b26 0x229444288f30492)) (q (w 0x298c6c44b959b1e 0x2214479824911a6 0xd8c59d4a63972a 0x234c6c788a514c6) (w 0x364c59d4a638492 0x298e53188df1726 0xaa4400802b05f1 0x2e560e687b49727))) (q (q (w 0xfdc3da8a3d11b9 0x172407c84c107e2 0x234c37987f511b6 0x97c3cb4d8f8492) (w 0x365e1b08b889b27 0x366612488d306be 0x2cea0f5c6b503d6 0x2cea135c39104d6)) (q (w 0x366e12488d306c2 0x367617787a111b5 0x9406080590f69 0x368617f835d1b3f) (w 0x8c412786b71b3a 0x84430e85b707d2 0x6a412488d31b36 0x9246d088d29b37)))) (q (q (q (w 0x92457688d29b3b 0x133c1ef8bec9b43 0xf7c2774da38992 0x132426784b507bf) (w 0x234c18e8d969b4b 0x5fc4524d978492 0x36766ce824e9b4f 0x1ed40a28d0511b9)) (q (w 0x20f45558d9d039a 0x11f406486d9114a 0x30f41b58231023e 0x1bcc37682a91836) (w 0x2b9412488d30df2 0x239c30c88e50bbe 0x5fc4424d058c26 0x2e7a6cec8d511e6))) (q (q (w 0x36744524b9f8a32 0x234c1658b8906d6 0x2e226cbcd970492 0xdbc6d34d9d86da) (w 0xc0412488d31706 0x186446a88f3110a 0xcac30e88e315ca 0xc8c59d861311ce)) (q (w 0x9244698aed1b2e 0x365e07c88da9707 0x9c6ac4da985fa 0x36ae04381829ab3) (w 0x60e127826f0305 0xd9446a87b51b56 0xbf4061836f114a 0x2e242fd81c305ee))))))) (q (q (q (q (q (q (w 0x924469836906da 0x36826d6cda11706 0x70c6d68b831b52 0xda41b685fb1712) (w 0x36b66d0824911a6 0x200417b829d1095 0x36845c1824911a6 0x298c4764daf9b5a)) (q (w 0x1a126d9cdad1b63 0x2e226dac2a9053a 0x197c47688251a0a 0x1ad41698da11b5a) (w 0x36846d78db30386 0xe4459d4daf9706 0x36de0e681d117e2 0x366c5c481f11915))) (q (q (w 0xbdc14e8b3b0722 0x36845c186ab1b6e 0x82a6dcc24911a6 0x36e430e824f04d6) (w 0x35646db82f7053a 0x36845c1824911a6 0x9ae6d783e90d56 0x11843158d8f1011)) (q (w 0x23945a3885d0bbe 0x7c41278619010e 0x164c37688e30b6e 0x36845c1880107d2) (w 0x363e473824911a6 0x366c6c785ab1711 0x23b430f88d90c26 0x1ed46d786ab1b5a)))) (q (q (q (w 0xbdc14e82fd04d6 0x9244698da11706 0x9ae6d688ed14c6 0x1aac5c181eb1675) (w 0x35720f5cdaf04d6 0x7ac3558b830c26 0x7ae1358da11b5e 0xed45c48d050d09)) (q (w 0x1adc2db865f05a6 0x36845c1861d0d76 0x7ac3098dad11da 0x12c469c88da84d7) (w 0x187c35d86b70d0a 0x6ac0e188010c3a 0x2e0c12488d304d6 0x36cc0f58dad1b42))) (q (q (w 0x9ae6cb87b483d7 0xa9c531cd6b05f1 0x2e0c12488d303d6 0x2e0c53141eb9b42) (w 0x9244698da1054e 0x23b41b48d9c94c7 0x4f45ca8b3a9a0b 0x368412488d306c6)) (q (w 0x35ae0f283a0972b 0x2cec1b0835f1712 0x234c5c18da105ee 0x146469f4d8f8492) (w 0x23745ca88a5023e 0xbe401587b5028a 0x924469835d14c6 0x2e0c6d082f71b1e))))) (q (q (q (q (w 0xbdc6c781c31a0a 0x36845c1824911a6 0x93c043885c972b 0x29aa131c25104c6) (w 0x21c42e8a4108c2 0x60c37c86ed00ee 0x70c131861f11b2 0x14a428541839b42)) (q (w 0x93c031826f00ea 0xfc41fb88dd1b56 0x236430c88e50306 0xd9446a88a50c3e) (w 0x36840e1824911a6 0x7ac47588e30b2a 0x2e0c17e8a6304d6 0x239c30e8da10386))) (q (q (w 0xdbc1b68bb70c26 0x234c5ca83591b42 0x2dbc1d040758492 0xa745318b830706) (w 0x60e12488d31b42 0x17742ef8bff11c9 0x21c42e846110a6 0x24c46c826300ba)) (q (w 0x35643da409394c6 0xd8c049c8d50126 0x23b45c181a90306 0xaa4474807516fa) (w 0x2e5430988e703d6 0x298c12488d31b42 0x2edc1b080928307 0x23b45318b830306)))) (q (q (q (w 0xaa4474807516fa 0x2e5430988e703d6 0x24e12488d31b42 0x94447285df16d9) (w 0x1874127861911c6 0x23ac30988e70126 0x1d45be88ed0516 0x36845ca82a911d2)) (q (w 0x24e0f5824911a6 0x15f42ca861311cd 0x2d1c324881d148a 0x6c40e788e30c32) (w 0x1bcc03a8b7d0126 0xa2c0f588eb0dee 0x36845ca82a911d2 0x36c203ac24911a6))) (q (q (w 0x217203ac0750bf6 0x7346d4409384ba 0x36845c18a630f6a 0x9244698b3b0432) (w 0x3dc17c418380ea 0x2e0c1d0818283d7 0xd5c17b8d9903ca 0x2e0c6d080750306)) (q (w 0x352a03ac24911a6 0x1b6a0c1c6fd0d7e 0x20f4131c4f71906 0x1b0c5338a390f8a) (w 0xe0e4258d0e84d7 0x1a240c145fb8b62 0x61419a88848307 0x2e241b188a50302)))))) (q (q (q (q (q (w 0x61646f836106be 0x23922f9c6c30be5 0x209435d46f98c2a 0xcdc35a484b8d6a) (w 0xb9e14b82e690a7 0x205e35f88170c91 0x1ad442983311579 0x29061698c5490a7)) (q (w 0x298e69d87ad0889 0x1c005800d110d 0x2c003882894d7 0x1c0ce4b6d801a) (w 0x2af45ee4b83801a 0x23fa5cac3270646 0x23fe006800b000e 0x320e4d381bb128d))) (q (q (w 0x22e2598cb31002d 0x199c53d4d058242 0x199e12486cf040a 0x155c67987790c91) (w 0x34fe14b87798d96 0x206632488190481 0x91c2c0843d0b9d 0x1df45638a45178a)) (q (w 0x155c0dd8205069e 0x333c3e58b6d11fe 0x184c307860d0c22 0xa5c34886cb0492) (w 0x2c3c5b183651702 0x2c0038abd119a 0x352e1b98377001a 0x66c6a582f71495)))) (q (q (q (w 0x2c466800d000e 0x1ad26a5c37306ee 0x8145e74d8f8ce6 0x27125e7c2490d9e) (w 0xd4a6cbc9a507ee 0xe4c4a04d998d9e 0x4cc6824d9b8492 0x36761408c8a9a0b)) (q (w 0x2f4c1724d4b9a96 0x1a442ab81bb19e6 0x1fca5e9c2970726 0x7842d2841f094e) (w 0x173c326864907b2 0x2f4c120857d0b02 0x2b1c3638557040a 0x2dfc3b78bc5148a))) (q (q (w 0x6ec14b82e50ed6 0x30ca0f0c3930d26 0xd945c081e10c1a 0x1e0c3e58b0f16c6) (w 0x1a54311819f0f46 0x2af41938a4b0602 0x1c6a58331066e 0x2c6a583370662)) (q (w 0x346a58331066e 0x183c6a583370662 0x1e0c3098cce8f07 0x1e0e6a583370662) (w 0x1e0a3d1c7c10c99 0x1b1c4b5478386ee 0x1a4c4f647f38d96 0x2504102895097a7))))) (q (q (q (q (w 0x352e06e84c89867 0x2c0068007157d 0x1e0612487809b43 0x36a609481331149) (w 0x36ae0dd80e31131 0x36b60b8817510e5 0x154a6d7c00b001d 0x1f2a6d8c4d90e0e)) (q (w 0x36ce005800d000e 0x11025b1c00d16c5 0x1d22552c243154a 0x6ec4f747678ece) (w 0x368c2844db792ae 0x281a6dcc4911876 0x33da6ddc3dd07ca 0x2f5267bc2490dfe))) (q (q (w 0x197c60b4bd58492 0x2f9435287650afa 0x225a60bca2d154e 0xbaa6dec8df02e6) (w 0x36fe12480b1052a 0x15b40ee82bd0345 0x370e19382f69b83 0x3ea29cc5ab0a71)) (q (w 0x2400183330642 0x371e04289a49b8b 0x1d26e4c38b00e9 0x1a444df4397872e) (w 0x25440dd89e89b97 0xa1a6e6c24514f6 0x1c244fe4dcf83da 0x177c6794dd18e1a)))) (q (q (q (w 0x29c0f782869ba7 0x186410e4dd58152 0x257a10ec5db06b6 0x19621adc24915da) (w 0x30c2644dd78552 0x1b443c684f89bb3 0x8e411980a88f1b 0x1afc52486a48473)) (q (w 0x376e28d87949493 0x21326eec54d0db5 0x118c2ec484d8cd6 0x377e2a789328bb3) (w 0x378628f851b0f2d 0x376a1d7c65f075d 0x1f7c0d7451f8a3e 0x2f6e5ed85529bb7))) (q (q (w 0x378e18783070e3d 0x1a4c6e5855f1371 0x379e5e285ca9bcb 0x1e5a6f4c6c1122d) (w 0x4bc3884deb9bc6 0x37be2d386b49bdb 0x1b142ef8de719ed 0x1fa63f487489bcf)) (q (w 0x26d26f8c15d0f15 0x37ce4bc88db02f6 0x26cc539813317a9 0x2bc424d4a7391b6) (w 0x171c27c4df58cba 0x1efc13145c78dba 0xdd4481426395be 0xdd419a89029bef))))))))) (q (q (q (q (q (q (q (q (w 0xb1a6fcc3710742 0x37da163cdf906e2 0xb1c4494df786e2 0x37ee0b78175116e) (w 0x9241a98ab302cd 0x37f65ad8cf69567 0x37fe33b83310d6d 0x37ca700c0e90e21)) (q (w 0x37ee4da88db1bf6 0x233a701c0d301f9 0x129c3384e058a2e 0x2dfc08f87e68ce3) (w 0x9245398c6f17aa 0x1b2c5e547e78d96 0x1c146c04a738492 0x240a703c65f1797))) (q (q (w 0x16d435e4e0986ee 0x904170834e8d7b 0x383630789bc9c17 0x9247054e0f9372) (w 0x38461fb8bce9c17 0x91c2c082050ab5 0x1cc407580130036 0xa3414a893b0e96)) (q (w 0x6ec17282e90f02 0xf642d247318492 0x2f521ecc57d0b02 0x1d243b882951b7e) (w 0x96c70645a58492 0x1d5c3bb8e0a9c1b 0x1f7c2ad81b69c17 0x384e388871b0e5a)))) (q (q (q (w 0x96c70ac60d1379 0x156433486489c2f 0x1c7438d87e10346 0xb9c0dc81b30162) (w 0xa5c36282490f02 0x386e00f863a9c33 0x2dd270ec17910dd 0xb4c5ee4e1f861e)) (q (w 0x26e42af86571c43 0xd3c123828b0376 0x388e4e186c50492 0xd140b380e91c25) (w 0x387a709c249051a 0xbac17280e9060e 0x2b840dd85a51c26 0x2f943a4877114ce))) (q (q (w 0x7f4101824910a2 0x26840428e23183e 0x24044db898f0c2e 0x1d844e0892d1292) (w 0x1b1453a87490e52 0x270c4da8701003a 0x384e2de863d0492 0xb926fcc2511bf1)) (q (w 0x384a70fc30f0366 0xba2709c9611bf6 0x9440b28e239912 0x26e40dd8241048e) (w 0x6bc1158cf29c4b 0x24dc38887e10e5a 0x29ec12381b90366 0x15bc30d89a1010a))))) (q (q (q (q (w 0x3664095812f1c4a 0x92448089b7131e 0x26ec102838d0c7a 0xa546484e259386) (w 0x3892713c2490256 0x37ec49689491c26 0x1ca43b887611be6 0x29d46378bd10e92)) (q (w 0x270c4da87010d8a 0x384e4b08249003a 0x1f9a5a5c2491695 0xa5c12481830a1e) (w 0x29d470989bf19fe 0x236c4b089491382 0x270c4da8701003a 0x384e30b89a08fcf))) (q (q (w 0x9547074e25810a 0x6e40d987110e5a 0x90c12381bb1c53 0x26dc4c7812f1c4a) (w 0x59a715c2491202 0x2684042824705be 0x24b47158c910c2e 0x299c5708e271bf6)) (q (w 0x1d24394838d0ec2 0x252412487010d8a 0x99216fc9611386 0x1d8c0ef85df0bce) (w 0x197c38a82e90db2 0x195c040807902ca 0x6ec2b08241048e 0x38a412342658ade)))) (q (q (q (w 0x186c4d0808514f6 0x4bc14582651372 0x26dc4c78d99069e 0xe6436282491202) (w 0x26ec4e1838d0e02 0x1dc4394883d05be 0x1d2451c8e270ec2 0x37ec49689490492)) (q (w 0x1c046f989610d8a 0x1a4c60f42659386 0xe364a4826505bf 0x1b1467981190db1) (w 0x4642ef8e0e8233 0x2f4456f834f0516 0x1b1412487591562 0x46634989c30e02))) (q (q (w 0x2f140d78dd31c1d 0xd3c49b877d0fc2 0x6e417182e11566 0x24044c78119048e) (w 0x18f44e186c50492 0x186c4d041198d26 0xe344dd8119010a 0x26e44b08dfb125a)) (q (w 0x4664a482650d26 0x37da132c12b1bd9 0x5bc60888b703b2 0x263c1a2816701d2) (w 0x741248901136e 0x18a41ec42e1936a 0xaf42ad86d90afa 0x1c6c3f7872d0fbe)))))) (q (q (q (q (q (w 0xb9407481df0e22 0x263c12282e105d6 0x81434a8901136e 0x299c57081fd0406) (w 0x20f43a487710ec2 0x9244288be51472 0x1c0400e81bb0b4a 0x26e471286c5136a)) (q (w 0x26ec31e89490c2a 0x4644e18df3040a 0x24b44b0801d136a 0x8144dd82df1bf6) (w 0x24b44a489610232 0x4664da801d1bf6 0x22dc3b08df90489 0x1d243948a730242))) (q (q (w 0xb7e46d82490d8a 0x1c6c3f08dc11abd 0x6ec0dc8e19126e 0x38940ba889305be) (w 0x1ca43b88a730256 0x1b144288b650e92 0x26ec0fe82030492 0x1c0414b8b4b040a)) (q (w 0x263c4db890111b6 0x1f9c08c89bf1b96 0x24b44a4801d136a 0x37cc4b089c31bf6) (w 0x39c700411991b6 0xb862ad857c85bf 0x80c0dc81b31821 0x135c2a942e383fa)))) (q (q (q (w 0xe3630a89ba868b 0x81440d43d9840a 0x96444447158492 0x171612485c48ec7) (w 0x304438e8d49036d 0x1cc41ce47e7852a 0x1dc45f287ef8316 0x1d2442887890ec2)) (q (w 0x206e349870f0492 0x2864120818b0e61 0x9243c287571596 0x26d40bd81bb0d26) (w 0xe72398c9b71202 0x1d9249bc70f1c2e 0x1e143988acb068e 0x206c36789bb126e))) (q (q (w 0x26dc4e08ad902f6 0x26d400e82491202 0x1cc64a481bb12f2 0x1a4c38782490fdd) (w 0x26ec14587148fdf 0x155440dc5d3161e 0x19cc35a85930afa 0x1a4c4288be50376)) (q (w 0x912559c2491292 0x68c38d80131c2e 0xbac4dd820303fa 0x26fc14b8715069e) (w 0xc0418483031566 0x1d843b88be50fde 0x21442d28ab10f12 0x263c637817b0e92))))) (q (q (q (q (w 0x741248901136e 0x6ec34989b50e1e 0xc046c747ef9292 0x1e142be89370b26) (w 0x9043ad875717ca 0x26d412483471c2e 0x15544a481bb0d26 0x26fc36789bb0ba6)) (q (w 0x25e439887ef0d96 0x25846fd892d0232 0x13ac2fb82088eaf 0xc2c57e889309da) (w 0x1d5c70b87e50602 0x1b2c4dd89b3137e 0x1cc43f786cf0da2 0x258412486930376))) (q (q (w 0x4646fd892d1292 0xc2e4da89790e1e 0x3ac00983d9048d 0x94c14681a30e6a) (w 0xe743b282e904ae 0x1e243b087710316 0x26dc3a4817b0b4a 0x25244b082491202)) (q (w 0x1c3c00e8dfb125a 0x173c4dd43d9936a 0x1343a581af126e 0xd4c1468c111276) (w 0xe74129823d069e 0x1d245588bd10f12 0x26dc4c7863d18de 0x744b082491202)))) (q (q (q (w 0x6cc0dc89b50e1e 0x94e6fd892d1292 0xd3c398c23d0739 0x31bc3a48ab10f12) (w 0xf6412989bf052e 0x24b44a489610492 0x26d4387801d1bf6 0x1b3c1c643d99372)) (q (w 0x270453a8ad907b2 0xc2c4dc897912c2 0x1d5e706824087b3 0x9242af89bb040a) (w 0x9243a487611036 0x382c3c2839c8fcb 0x26ec1028e0d0492 0xb6c5878de50fdf))) (q (q (w 0x37942e9481b8516 0x2b1c3ab49379292 0x26ec102834f0efa 0x9243f2881b126e) (w 0xe323abc9b91292 0x94c16b87e58e2a 0x1c3c4dc87571292 0x24b408c801d136a)) (q (w 0x1fba129c9611bf6 0x1d5c129893705ba 0x37ec496894912c2 0x26d4387801d0232) (w 0x19c432642539372 0x1d2c41385590c92 0xc24181872d0e3e 0xb5c39882e485af))))))) (q (q (q (q (q (q (w 0x1e243b8834f03fa 0x31bc3a48ab116fe 0x26fc6e582970e2a 0x92448089b704a6) (w 0x37ec496894912c2 0x1c3c00e81190da6 0x174a129c695136a 0x26ec4df82d78abe)) (q (w 0xf6412986cf0d96 0x4644b0830b1372 0x59446d425392f2 0xddc243890282cb) (w 0xc4444982dd86e6 0x91c128816505d2 0x9241a983038482 0x165470a43098376))) (q (q (w 0xf6600d857f0617 0x1f842ad830b0af9 0x1f9c1ec82e91bc6 0x26ec184820303fa) (w 0x92448089b7131e 0xc0c6cc43098376 0x2dd2181c249040a 0x80c0fe830707b2)) (q (w 0xd3c70f82e505d6 0x92448089b7131e 0xa5c18443d98376 0x2f9418189bb07b2) (w 0x169455887610ee2 0x6ec637874910a2 0xdcc70443098492 0x1d84181838c87b3)))) (q (q (q (w 0x1d243b88c6f1562 0x1c1c18489b90492 0xb7612882dc8607 0xc440b28893048a) (w 0x178c679438d85d6 0x1f7c30781af137a 0x22dc093871b1822 0x26e448089b7131e)) (q (w 0x26ec1bc82950c7a 0x263c171861506a6 0x26e41248901136e 0xc0c3f281b30372) (w 0x2f4455883091372 0x49e383824918de 0x92414b838d0f01 0x156433286488607))) (q (q (w 0x22da1c6c7df0346 0xe3438d812506f2 0x80c0fe83030372 0x29cc38a834f1c3e) (w 0x1dc409389bf052e 0x1d245588b7f0ec2 0x26dc4c7830918de 0x25244b082491202)) (q (w 0x7408c8dfb125a 0x27043838a7504a6 0x95470a4125936a 0xc0e03f88da824f) (w 0xc0c60882591c29 0x91c1208013024e 0x92448089b7131e 0x6c65f40138376))))) (q (q (q (q (w 0xc262be857f0ab6 0x134c3c788230cdd 0x15f435286a90ab6 0x28b45f285a58e0e) (w 0x92400982e88cdf 0x20ac2d240138376 0x4c3b78acb148a 0x2704369866f0eb6)) (q (w 0x4e14681bb1376 0x49c608808111b5 0x263c12382410606 0xc3c1248901136e) (w 0xefc709466f9382 0x19c64b086cf1376 0x1c6c181816711b5 0x15fc2ad87df0ce2))) (q (q (w 0x1d7c5f28ae10afa 0x24044c7866f0eb6 0xa540dd801d0492 0xd1c00982d90692) (w 0x1b3c36589bb0616 0x24b408c89b514ea 0x25244e089611bf6 0x92416e82408027)) (q (w 0x2bc157865685bb 0x26fc480898f0612 0x25240dd857d0aaa 0x1c6a181cdfb125a) (w 0xd2c18186710172 0x1e6c24182dd0406 0x134c15b82bf0fbe 0x16942ad865f1a52)))) (q (q (q (w 0x15f42bf86a50d52 0x2b2c5638a451056 0x263c172876f0ed6 0x29d436982491202) (w 0x6ec36889b50e0e 0xc2c6fd892d1292 0x258436789bb0d96 0x4c08c82531382)) (q (w 0x5941a640b9824a 0x1fb43b8872905d6 0x378c3f0855b0afa 0x26dc1238241024e) (w 0x6ec4dd82491202 0x4bc39a80ea824f 0x6c2ad83090fbe 0xbac2be857f1b7e))) (q (q (w 0x2ac45538be5069a 0x263c09387590eb6 0xc440dd82491202 0xbac16f88da8037) (w 0x156c2be87ed0ee2 0x7f46f1872d0fc2 0xc1c187801b0406 0x6ec18580130172)) (q (w 0x92448089b7131e 0x27046fd892d1292 0x1b2c36789bb14ea 0x3082009c961024a) (w 0x49400989610d9e 0x6e19b83d88027 0xde461540b99566 0x10345a189a0824b)))))) (q (q (q (q (q (w 0x1b8c285412787e2 0x7ec092812717fe 0xbac08f81651376 0xa5c5398715069e) (w 0x2ac43b880b9137e 0x299c63787490f5a 0x252412486930376 0x2e63c189bd0e16)) (q (w 0xf64092c5ab10a5 0x26e4587812786ee 0x19cc09341658ce6 0x32c1b982ae824f) (w 0x46433981270caa 0x94c05c89b902ca 0x24b408c801d136a 0x49e00989611bf6))) (q (q (w 0x26fc6e582970fc9 0x258405c89b9024e 0x37ec496801d1292 0x4c3c189bd0e16) (w 0x2e64da82530232 0x1fe040807f0e35 0x2d141dc83f51341 0x28642ee85f71012)) (q (w 0x164c1f4857d0412 0x6ec00d8afd1b1e 0x174c16b85551372 0x1b2c4dd89b3137e) (w 0x2e437786cf0da2 0x25840098783137a 0x4646fd892d1292 0x1642009c253136a)))) (q (q (q (w 0x98a00dc6150aca 0x2b3436285150266 0x2e636282490266 0x137a08cc3f70fa9) (w 0x902093c7470f72 0x59614d872104ae 0xd3a129c47119c9 0xa846544257840a)) (q (w 0xafe03580a88537 0x321216bc5571bcd 0x82a16ecbf10592 0x82e57e8d8f07d2) (w 0xbda181cd3d0be1 0x15ea184c2c50596 0xfdc5e6430b877a 0x70c6a0430f8da2))) (q (q (w 0xd262b8862c868f 0x37cc1a5c3231bed 0x9fc6fb434d8026 0xd366f9834d0742) (w 0xc9c2d382751951 0x37cc19183d887eb 0x9fc1ec440d8026 0xf666f9840d0742)) (q (w 0x103646286611191 0x120e36086c31395 0x274226fc6bf139d 0x2eda2b8ca050a2a) (w 0x1b0c13142118422 0x145436186da84c7 0x137e36184de8b4b 0x17c636086bf13e9))))) (q (q (q (q (w 0x19be1dc85b50d75 0x21ea020c3ed0081 0xfb65df886d08ba 0x137c4e986c91405) (w 0x19c636089d889bf 0x17ca390c6ff13b5 0x24ac44545f38a2a 0x2f7c44747319716)) (q (w 0x2c5c147359716 0x19fc19986b68e8f 0x1b2436689f48eaf 0x17462e886308ed7) (w 0x1dbe34981bb15ad 0x1e3e13e82831199 0x1e6e34486c90e91 0xbda3dcc25b1949))) (q (q (w 0x1f443447e18336 0x96c5b047e592ee 0x1fb667a88ec8fcf 0x1fbe46181231399) (w 0x265a265c3d10995 0x206e1d389911886 0x208e4da870f12f1 0x22d2413c28b17a9)) (q (w 0x274a429c9a30252 0x7246a049018d8a 0x15b42b486a29257 0x22b434688c68ad3) (w 0x24de1458ad0925b 0xafa2d3c5a70d75 0x1b1c4e742bf84fa 0x32a23b5c76b1396)))) (q (q (q (w 0xda4005493b976e 0x1c0068dae9367 0xafe23782be936f 0x2b24ddc06d02b5) (w 0x3640ad49bf8076 0x44a559c5271433 0x67c3f04acb81ae 0x240636889008fc3)) (q (w 0x33ba566cb8d13ed 0xa845684ad78652 0x28841754ad9863e 0x2dd603280a69443) (w 0x2f525c1cdb50d6d 0x44a5c5c691052e 0x1cdc09b4b8d8072 0x1a4c6a241378e2e))) (q (q (w 0xd1622c83448e6f 0x116627c851309ed 0x144e19986770d6d 0x120c4e986cd13f1) (w 0x12d425d81148907 0x26a42ef89aa977f 0x251c18689ae979b 0x26e4349894897bf)) (q (w 0x1c00687dc9293 0x2d5c4dc4c1f8016 0x23ac34588e296af 0x1c00687da9843) (w 0x26645614c2b8016 0x56a48ac91513ca 0x2a2a4f2c37f046a 0x329632a86570196)))))))) (q (q (q (q (q (q (q (w 0x19ba65fca8f1161 0xdb45d2466f884e 0xc6e574831a99cb 0x32aa574c6770d69) (w 0xa2c154895b040a 0x5bc4584cab8d9a 0x32be1028cae99df 0x1f52679c14506b9)) (q (w 0x256a3fdc2050ff6 0x2aec36b4cf58d96 0x352609e88fa9a7b 0x2c00686910fad) (w 0x23423ebca4b000e 0x36be4748d5f8d22 0x253e348868f129d 0x2f4e4a78bd312a9))) (q (q (w 0x2db26dac1bb1a69 0x27d26dfcb810d9e 0x27d63f9896f0d9e 0x27e26f2c0851351) (w 0x5bc4694de78d8e 0x27da6fbc8af1bdb 0x37e64fc89f30f06 0x37ee472816f1181)) (q (w 0x380646e816f1171 0x25a44b68d8112e1 0xddc1b98abc9c13 0x294434688129c17) (w 0x252a528c32f066a 0x24b2706c9d10d1a 0x1b3c4694e0f82de 0x5e442d4e1391ca)))) (q (q (q (w 0x5e44384e1582de 0x24e04988e69c2f 0x20c2707ce0f15f5 0x281446388eb0242) (w 0x1b144b5483192e2 0x387e0bc88669c33 0x389636786c112e5 0x389e385870113fd)) (q (w 0x27ca714cd0711d9 0x2812715c96d040a 0x23b2716c9590d1a 0x50a717c8e50d82) (w 0x26944398d7300fa 0x3d40888ad09c63 0x38ce19283a08223 0x23b25dace151769))) (q (q (w 0x50c4734e35942a 0x18d271bc8d311da 0x1d0c4b64635840a 0x38e61b18bb48e87) (w 0x38ee4d5825d10d9 0x23a25c5c6cb1715 0x24045574e3d8d96 0x1cde39b88d09203)) (q (w 0x2abe46986d111b9 0x38fe5c086c51241 0x390636586c51405 0x25cc721c6bf12dd) (w 0xec23a4e459c82 0x391e05480a50846 0x2ed446f8b771175 0x23640bc886c96ef))))) (q (q (q (q (w 0xd7c1b0890290db 0x22740c589849c93 0x1b24368896e9c97 0x5ec0ba888e9c9b) (w 0x258c36589ce9c9f 0x5ec66849cf9c9a 0x254c34689fc99a3 0x222c34988989c9b)) (q (w 0x394e1bd8ba49ca3 0x340058007120d 0x5d40b78882920f 0x338a66cccd91cab) (w 0x62442d4ce38d9a 0x307a635cc6b1106 0x281272bca6b0302 0x30aa72cc8a309b2))) (q (q (w 0x322a72dc279050a 0x20041c14e5d84fe 0xc8c0d581e503e2 0x335e0bc8cd69cbf) (w 0x335c42e817510b1 0x2a7e1918a9e9cc3 0x398e4d1807d10e1 0x21c4731825d0489)) (q (w 0x60445a4e63939a 0x6044614e659122 0xc246a04e67913a 0x39ae12489609cd3) (w 0x39b64d88bcd0db9 0x3862737c37116c5 0x39047214e199c4a 0xdd41b889069c83)))) (q (q (q (w 0x39c64668b0e9c87 0x280a739c0251831 0x27e22f8c5f11bce 0xa4a501ce251c32) (w 0x379e17e84cf005e 0x162c54184b7140d 0x2f0e2488bc30cb2 0x2a0c1db84b90829)) (q (w 0x38663458c429507 0x38964b9813313a5 0x35961ba83711ac9 0x39d64b4868b12e1) (w 0x20460d58af71021 0x68257bc31d1729 0x27b25cac0f701f2 0x358273bc6890d16))) (q (q (w 0x20c44fb4e7986ea 0x39f63478a009cf7 0x141a16bc68f05ad 0x35d41c14e7f827e) (w 0x33fc5264383864e 0x34a44de89b91c82 0x27ea4dcc9c31382 0x27e267fc9ff147e)) (q (w 0x27f26bac973040a 0x27bc4fb8acd05ae 0xb5e4b88a051402 0x243c505802f0e31) (w 0x24ae0d5892a9c83 0x24ee19383611275 0x39de73b8e7d13dd 0x17ea67fccff13f9)))))) (q (q (q (q (q (w 0x13322fdc3230356 0x1c3b643cb8796 0x4846cc4e7d919a 0x25c456689f7118e) (w 0x2dc651c8b709b33 0x19cc57e8b410ca9 0x13241ef84ce9d03 0x3a0e2ca8b7087bf)) (q (w 0x2aa253fca7f12c5 0x1b546984e8598ca 0x165452688351472 0x3a12698c45d0d16) (w 0xdd45c44e8582ea 0x5d4742831d0646 0x3fc66c8cd710ba 0xa845c44cd782ea))) (q (q (w 0xdd46154e859952 0x2db2744c3711d0f 0x3a361b88e8b86ea 0x1c006819b1b85) (w 0xdd4747c00b119a 0xdc466c4e9186e2 0x8c442c8c6514d6 0xdc44db4e938742)) (q (w 0x28524dbc1791c2a 0xe3c40a88491bbe 0x38fc5c08921040a 0x9441b88e8d1d12) (w 0x22da6efc3a10462 0x377a71fc38115b2 0xe8411889b7050a 0xbf407a886e9bbf)))) (q (q (q (w 0x38fc6ef81c904fe 0x5e41d082311d26 0x377e30a8cd702de 0x38fe66b81791d25) (w 0x307c1628ad1116d 0x5bc1d08e910462 0x38fe6ef892b1c7e 0x1d9e10286890ecd)) (q (w 0x204c1288e898362 0x35045c08b6d16c6 0x3a361b883750742 0x3a4e1ba837114d5) (w 0x60c344854f122d 0x231c46088c504a2 0x5bc71483a11186 0x18543078e3f1d1a))) (q (q (w 0x377c4958e45072e 0x30fe0768c3e922f 0x216666b817910b1 0x377e74881f1194d) (w 0x32a271fcc851a81 0x16545ce4e8d858a 0xdd414089b6973b 0x387274acbb50742)) (q (w 0xe840f282fd01ea 0x3a5442c823b0512 0xbf41e68b5490b3 0xf3607a8de7099e) (w 0x442017c02f16a9 0x132417e848b03d2 0x17b404c411181ea 0xc643ba87450762))))) (q (q (q (q (w 0x28dc5b8866b0cda 0x20242ca85d91056 0x174204cc68b1472 0x32a218cc68b0b2a) (w 0xdc41d0827f119a 0xe021d8c23b06ea 0xe8460e827f0536 0x6ac0d483808537)) (q (w 0x8ec1d8829a8ba3 0x3502335c859122e 0x31943a2cca91a9e 0xb143a2477586e2) (w 0x19ac3ba85d11952 0x19ae42c89170476 0x21e443d85df1979 0x216615088cc8eeb))) (q (q (w 0x13a41e68d270d6d 0x177c62c43cd9952 0x31660698112922f 0x217440a84671429) (w 0x350c13f838f11ce 0xdc41d08aa904a2 0x23326a1c2050d8a 0x2b4456c82fd0392)) (q (w 0x350c4764d4f81ea 0x19ac469861511ca 0x95c49b88da9c3b 0x239c49988490e52) (w 0x387445285210c1e 0x22141cb861511ca 0x234c47686c519ae 0x20345da49378cd6)))) (q (q (q (w 0x377c54688da9c3b 0x18346a188e49bbf 0x2e741d8885c9a87 0x28e44048d4311ce) (w 0xe5c6ef88eb0d16 0x23b43628cd7110a 0x19ac49b88e311a6 0x13a408883cc8763)) (q (w 0xa6c42e411191b6 0x1a2c51c8809173a 0x3874473811111d6 0x22141cb823b0762) (w 0x234c47686c519ae 0x446335893711c6 0x2ed440685d10b6d 0x197c10b86b509da))) (q (q (w 0x14840c1873d11d6 0x1fc441e83b1114a 0x24dc471811111d2 0x19ac44288d311da) (w 0x29aa088ccd7072e 0xc8c18e83b186ea 0x395466b8111064a 0x335c0888325110a)) (q (w 0x22121e6c3790223 0x13b61e68cd71caa 0xdcc2e8c27f183d 0x1cf62ab87b28cd7) (w 0x38541d083770cd5 0xc941e6811102de 0xddc6a7466b89da 0xdcc6c547b3864a))))))) (q (q (q (w 0x2ed449bc3a106ee 0xf3427683250cd6 0x177c63c41118222 0x39541b18110879b) (w 0xd7c2c68bdc89db 0x2482335c2a91002 0x4425dacb630d7e 0xd842e84d439c72)) (q (w 0x5bc1b183a106be 0x44427683251a86 0x350c1928d8c89db 0x335c08884ed110a) (w 0x13b649989cc8223 0x8e22e8c24917e9 0x8e63038605085a 0x1402302c6611499))) (q (w 0x64c6e04501884a 0x294619c8a5097eb 0xd4266bc27f1cb5 0x9241a943518492) (w 0xd3e124834e86a7 0x1e026a1c24914f5 0x150c5fd47818d22 0x362e29e8e0497f7))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,14362820790),(11,95663820357678),(13,1089998668676251814),(14,95),(15,8597119583838369095820),(22,109413756493959),(23,1035937327380496551),(26,972895730300936330),(30,954875282531164297),(32,1049431081818857606),(33,1040449725315375251),(35,1062978718233084003),(36,6775141880085588885621298107613254),(37,75264598406563314047271062),(39,1094493471136858259),(42,792727552393306248),(51,1135012671227568284),(55,111225787599529900205940815),(56,66498447057536491931697290),(58,516126),(63,122406174417886809864421391),(73,1080943078694838302),(74,73148055835491134084399250),(75,113261375783055),(76,52662423683962357244716474764012079251961821494622200977401593880),(91,73450729886136926427553966),(92,69292378558581835830669463462978478111),(93,65289816507438526236926088),(104,98416425255046),(111,986403230916870298),(136,7121267441558950232111),(140,104576031414278396255363103),(146,75264635322574957832405161),(147,297135835857880420980431011864),(150,122407096840658888262115334),(155,1338782645162543749576811622776838),(161,2535581007247054731934273276076046),(163,119859250954395),(164,105558351282222),(176,9335174031209609765079),(178,1851339927703093388461373090803802838705494222021301780490),(187,1573008),(193,4612231017210527318078),(194,12953542686),(198,7969822201690302128264),(200,80273610948643),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(215,194621209362531),(219,13208413748962376736809),(224,623996742240588306150480822446),(226,788223404620783751),(233,1094477525197996179),(234,1035927981128999046),(235,1035927981531652230),(240,163354646046384696539016463816118745096239),(243,833262149740863630),(245,968375087236792467),(250,128106058088617),(259,8966135548799832473746),(260,9335174031210750632136),(261,76473745663680668939780273),(262,2150183021712667094620374800023562),(263,10994736881380184383498),(264,6899906540717217243304),(267,1121530462130938039),(270,5132034008455146133830219586699419),(271,1053944579064430763),(272,1053937981860438154),(273,70729023428980979499384970),(284,9298240007368015487118),(292,516155),(297,132505379938449),(299,94905178327221624293965871),(303,123616834470152191827386402),(305,8458366497383761163935109322858522),(306,117570471193471488694116358),(309,40378910957826702979563899946699046938),(312,1080992019110371495),(324,8855306451275415355536),(329,8486470663288824971398),(333,41875611062269292957471832260551606417),(335,9150675058121249792105),(342,34346715893769085497495991580828807711499473190978),(343,837769598330101906),(344,1089973376620331187),(345,1089971177462849682),(346,1089973376486105234),(351,8892262983769162653838),(352,15532680958410100195348),(355,963876434874704025),(360,8486371567602402451558),(363,41875712504042078808148148795432960094),(366,623997044361407791257462661287),(367,117570471175457090184601610),(368,886472062417313241543805296678),(369,2028404386284037923464322595741730),(371,767558491911644794567556259862),(378,569508035411287266775788642451),(385,2515296122368525333366585419956258),(388,12282405030),(389,108203214755541699263062089),(391,109411771653779054783848495),(396,2596450523211174918477958479331376),(397,2434136759790973803798492227059736),(414,7084382990303103352984),(418,871548477747684348347361648713),(419,73146875104243433854066857),(420,911162558931101606140653101104),(421,963876435546005661),(422,117660227707025),(423,1414197357163462698),(424,1414197357163462682),(425,1414197357163397146),(426,85768349671441),(429,113261912113215),(449,76171514204269011489185942),(450,37783285717932660224311338),(451,981890284097585215),(454,36907042146544928874387534636901618156846339915810),(455,1072111691360899393575727783978),(456,16174817343),(459,516143),(463,106115154452655),(470,986399382491603098),(471,133605830336563),(472,7121253952754327683096),(480,1468216364308684806),(481,4103505916690493054526937070523963172245274690),(485,1040450275608486038),(486,21270183535852147602728915695626321982),(489,1035947225669755014),(492,139102583734417),(495,9150553451042148909206),(502,1080977169931051089),(506,616566985941803192001534238888),(508,2028466290842674116885172300431366),(509,1094495670428213395),(510,1094498968963571890),(511,262473514573395310948597170186),(512,8929206035155875651785),(518,9298248970029465772060),(522,8634067138824709456076),(526,13355992207350704087117),(528,64383048328715367900954771),(531,9335174029561080512725),(547,1094498968963571893),(550,73450582456316567458594962),(554,63475173277808086433841299),(555,13577366650333038239821),(556,3858194996250536134584916265177087982535131142),(565,1040432681274695830),(571,131955422773392),(572,932325396946477086),(573,131955691233424),(577,138554170359931),(578,8966104026352293486731),(579,106114684625049),(593,981868288160776257),(606,73752592536779443454320793),(613,569517707998579937309006938246),(623,138554707230843),(629,136903761952921),(630,114856808282398597606768730),(632,1053944573828915243),(638,8154447287659701821638),(639,133055739748507),(640,128657693171867),(649,1121529912375025817),(654,6369280803736156874078517545386043),(655,122408351372412926619615298),(657,96718677800186443045756969),(667,138553297944732),(668,1121523315305357481),(672,13892403296),(675,8006855301971831169081),(676,7933036814230610911367),(684,194620672491619),(685,194621209395299),(686,11806479192865622130736),(688,15705358563),(689,16242229475),(690,16242262243),(691,29922832695026112912244742),(692,13872528070710259392600),(696,9298276025712023183453),(711,118207567044679),(717,7674768884196946591880),(718,13577600845760602931304),(720,2535600816102142132265419658395682),(721,15385161086953734439004),(722,14020102025498824810587),(723,1121528813870317752),(732,74962293209714411527602344),(735,284378990019264943986674732126636339133730541925810210),(737,13356465093558519021610),(738,302093035074279451152825499674),(739,517286689427102113229253177152530039529498),(744,837755302799220799),(745,9335174031210683580598),(746,73147133372170714242826386),(748,111225898334040836526579789),(756,114852565094406983399596124),(759,102266258841655),(760,138554707361915),(761,316950433342874379820737454142),(765,76171514204273959291510953),(767,2974031),(768,1089990971155439762),(769,8929264583050610270409),(770,2535603294400293739223356579446846),(772,15771418720),(773,138554573168844),(794,302089710638969483414754082830),(799,21270122678712561892974101005680992287),(800,995415378108162204),(801,940873120095352197866945404979),(802,1094493471136735379),(819,32644945066125572801159182),(821,623996742166805823010178007223),(823,626472924366146531820909822121),(824,128651250065504),(828,1139544312226996437),(829,1139544311555612853),(835,8929066404872709161106),(847,1020120927506593305097686155344),(851,2596450523211359444465491267534904),(856,1121529912375042229),(862,9187577545777181294761),(880,16443654365),(885,927825092632232001),(888,56220437682920203387068467),(890,1040449725651321031),(892,15503015966),(893,15643415502336132104254),(904,14351864145614343323654),(905,3121521),(906,316949526648469134800593502255),(907,14647012050793696149510),(908,599232499111764944048062873734),(909,14942159955973048975366),(910,15089733908562725388294),(911,15089887040847405711394),(912,131950053400672),(913,9187577558973267247304),(914,1121515066820534441),(915,10588710347877613092878),(916,3547451),(917,2596457948433337590067969590444111),(918,14315123789751604543522),(919,2028399433919380983149711151349784),(920,1116992773347090489),(922,1116998270905163831),(923,129204831051806),(924,3383583),(926,61484137663793039905343292652800270439),(927,3547423),(928,3318049),(929,8855274904080005603375),(930,599232499111769452597506064552),(931,98967590625448),(932,15938563407515484930110),(933,3187043),(934,12886392895),(935,616559428347343403031527784496),(938,2596450522304591288276824347000894),(939,1139547609419391129),(942,11179303436498420613182),(944,3547439),(945,20771641895413477735140884063891873826),(946,11437526296992653131814),(947,174244845044912533853431282656382334394406),(948,1035929630799093894),(949,133056612221051),(950,8486326530506415587462),(951,2596450517770307569268298883653646),(952,3547447),(953,76171477315281164759933111),(954,61149356163810470992470466766716665872),(955,3383611),(956,2393611570080613610831851221827631),(959,2842939),(960,11437499272096421175334),(961,139104932995265),(963,3023169),(964,3547457),(965,2596450522303779392823708514402326),(966,232760536037143350028437635098),(967,1085466478256726161),(968,121510599155912),(969,3318091),(970,14942313105852063088706),(971,15052993570294320398402),(972,1121529913046393045),(973,130568711429861603652886590),(975,1121523315305160857),(976,128107534688406),(977,104878816388611050562011186),(978,3023183),(981,3481935),(982,3514703),(984,1974499),(985,76473524248694842518331545),(986,80273610948638),(987,111833423646563715519512691),(988,911162558709718153209076785199),(990,73752592532275843088703636),(991,3416411),(992,3039579),(994,3514715),(996,21270122678719211833604282395885453374),(997,1035908187906162790),(1000,1139544311555924178),(1001,1139547609419415733),(1002,12765561280205473407007),(1003,8929043885775195013239),(1005,1080944184179867760),(1006,702641815480746012),(1008,828762946549137542),(1009,2515288693821595292415957181939761),(1010,7600923328665922953231),(1011,7600923311622486089743),(1012,316949526648410570413251575834),(1014,1135026959375114270),(1015,8855419025868774957083),(1016,124826313759663920238805051),(1017,128655343706227),(1018,3383659),(1019,8670987648569556943002),(1020,1139531115805253786),(1021,2474718920435988054436622388027423),(1024,1094477526137757862),(1025,2515288693821595292415957181939756),(1026,121510733349021),(1027,76171477310752275358351477),(1029,13208413754460270772294),(1030,132504104665233),(1031,824256049930616982),(1032,623996742166819333808791634089),(1033,1116991675178483832),(1035,316950433342874389717281685554),(1036,166077403523400067532851748251877536776230),(1037,579421829565624924151323582526),(1039,599229175598864247485581377675),(1041,14362869889),(1042,1135041812513890484),(1043,54104153343741557247270938),(1044,1053922586415644778),(1046,309521584107542001946609573944),(1047,1139544862318362829),(1048,777502516148277350135245922351),(1049,856691383371008016592122011674),(1050,302093037066712479041694851134),(1051,120410080493661),(1052,34155733486843123370377230),(1053,2535603294400441313178694900719696),(1055,9335174031760506552529),(1056,2842959),(1061,9298280542513306992820),(1062,2535600817311252396802238707204114),(1063,950360688727310483),(1064,15495841549746455691326),(1065,8043708243427744768027),(1066,13208891138769618264102),(1067,837771247530205330),(1068,1094475326778867880),(1072,11622025295916985909356),(1073,1117024664621359281),(1078,113259362132046),(1091,684627416971264024),(1092,2535600817311215543840439949131810),(1108,113259361722383),(1109,12953436206),(1126,98968060395688),(1127,104575551798932480008347677),(1143,62478746314896737574034045243736522848),(1144,338959789446435038688415008854764773752854),(1145,12416393279),(1147,837749804301860922),(1149,864771402066083904),(1150,2454431560583041301546289728946210),(1151,927840490828922958),(1152,138553096355963),(1153,117659825176744),(1155,981883686357368922),(1157,1089992620221554834),(1158,69520060747405050101547142),(1159,1035943925054292115),(1161,8633918497494601515146),(1162,594245071879327059109264850984),(1163,73148645725928042867335277),(1165,1035927976296177703),(1167,133605831188693),(1168,1135006073687965820),(1169,113261375111214),(1173,8929264565456276480169),(1174,1116992773615968284),(1176,1058448728715903115),(1177,1711436585461702748),(1179,1139516820946034718),(1181,75264118642582117221253288),(1188,126458199982199),(1191,126456051982451),(1238,8929151952371149840465),(1241,1139513521606033547),(1243,7121217923956435853343),(1244,41875712504042078660502138610242011198),(1245,8117490716677812420753),(1247,7674750854955567030412),(1255,133055538217083),(1266,623988277804297955955510034580),(1274,133056611958907),(1281,138554170097787),(1283,1094495120471548102),(1284,783705507583754289),(1285,8929061901822569136274),(1286,12322934001327489499206),(1287,1612353544764842051),(1288,1612353544764842019),(1289,14832836817),(1290,13577366650333239574576),(1291,91276186993368266130579473),(1292,8117526745474831425676),(1293,131948912320577),(1294,16107044929),(1295,126450683093057),(1296,2393477854420343402980660031438862),(1297,2941231),(1298,1117019159009239136),(1299,1117019161626460249),(1300,136347495702593),(1301,1117024659184681049),(1302,3449209),(1303,2596450522303779527950940601040922),(1304,864776896872185881),(1305,119311441690777),(1306,105565331505215),(1307,13872496542763753201752),(1308,15237587132714521968702),(1309,13825998926),(1310,986403780672577675),(1311,37783396492988639521259576),(1312,1094498966815826101),(1313,1080943081916342302),(1314,3481959),(1315,316947410622438425180156444710),(1316,21270183533376267524167160695815127096),(1317,819754099772031030),(1318,302093943871829718097587798078),(1319,14362091585),(1320,869296444452053111),(1321,128649974784065),(1322,5111783788315420822729688700616904),(1323,119311240405195),(1324,864770299802419231),(1325,1121529913046130869),(1326,116562259992721),(1327,71334740879533037279838348),(1328,91277699689437103546294314),(1329,21270102388875317968643864066624307214),(1330,1711436585998639196),(1331,15790989454925808517182),(1332,105565599940671),(1333,810742502202212376),(1334,968386083359498375),(1335,128657491705979),(1336,136354878636151),(1337,1414193508872806426),(1338,136353804632183),(1339,136354878374007),(1340,6287977815932801275042511207194674),(1341,91277847263391892245962766),(1342,119853277724697),(1343,981886983817895994),(1344,1094477525801844870),(1345,623996742240606324399093170361),(1346,13577348635934796931113),(1347,118211527385238),(1348,3023207),(1349,837771247731761298),(1350,1121523864993988761),(1351,86319984803898),(1352,9298028306845622304814),(1353,7969862727489610219656),(1354,117657543196806),(1355,65289669010057027776749704),(1356,86319984803870),(1357,3514721),(1358,12359895057215831916606),(1359,132504104657065),(1360,12885958686),(1361,105563317870616),(1362,1906744597028558015456429025345550),(1363,3449143),(1364,106114147655710),(1365,3383643),(1366,2892123),(1367,119859250683934),(1368,3416379),(1369,8080633257327412322444),(1370,105565599572026),(1371,16913006721),(1372,119859653386330),(1373,3121499),(1374,124806650757288),(1375,80273610948704),(1376,9298028310144627409052),(1377,2028448957264014187371642338213922),(1378,9335146994218279608473),(1379,3481903),(1380,93698576846899878155304982),(1381,6789217056979600720008),(1382,9150639005139001606187),(1383,1117005969500332110),(1384,968375087236792473),(1385,819735405792378934),(1386,136902151168176),(1387,7969817691493336531089),(1388,1094492919233421465),(1389,1040432131183337622),(1390,139103053766856),(1391,3416445),(1392,3514655),(1393,1121530462063755417),(1394,1859759),(1395,1116998272918749241),(1396,1121529913448792245),(1397,963876435008110638),(1398,12550848575),(1399,869297544836096124),(1400,133605831123122),(1401,14315123807345938333762),(1402,871585958027008460576632012879),(1403,76171292622637906039029932),(1404,136347428249630),(1405,136351656632350),(1406,1139547611231617208),(1407,986407080079573139),(1408,824241204979908742),(1409,138548666663009),(1410,1117025761380720704),(1411,1116998272918937664),(1412,136351656632416),(1413,1121530463204548777),(1414,302093035074274944803613655062),(1415,1139547611231699122),(1416,100062068219958),(1417,3383631),(1418,819738701575233590),(1419,136352327803005),(1420,9298280537558256320614),(1421,1139547611231748312),(1422,136352327802993),(1423,16644055165),(1424,16644055070),(1425,16644964481),(1426,16644571265),(1427,136351656714294),(1428,869293695404310624),(1429,1094503917571219669),(1430,981904030141407378),(1431,14832279698),(1432,102266259095598),(1433,12483674175),(1434,1040450275608510671),(1435,7674710322558048206879),(1436,1135039056150757441),(1437,12886327359),(1438,108203325499062034197168166),(1439,13577366650333306880080),(1440,119861331779735),(1441,12322934001327489499150),(1442,13577312604388730871887),(1443,1089999759597133854),(1444,1053905541636317280),(1445,38690238445162998014558250),(1446,16645005533),(1447,8080597228530393317516),(1448,136354877939814),(1449,118211795427475),(1450,1035923583082487942),(1451,133056343752823),(1452,842274297670213779),(1453,3481969),(1454,138553096110173),(1455,309521584070648513799190675530),(1456,927847080649941007),(1457,1089970077414260850),(1458,3449203),(1459,3383667),(1460,869293696008708231),(1461,3121515),(1462,1053941280395296874),(1463,7121253958802984001682),(1464,2596450523211359390422295739088952),(1465,102266796662930),(1466,7674552679528794251400),(1467,1278096),(1468,1121523315238314134),(1469,108203214751035348977377327),(1470,1135043453391888414),(1471,3416435),(1472,837768498281513018),(1473,623997043402050974995499638963),(1474,302092432677621179267322363974),(1475,767558491468922935149192429615),(1476,98967590600734),(1477,4722884448507799199770),(1478,6789163011584847675537),(1479,927847086824366158),(1480,83569326415901),(1481,1094477526137757831),(1482,1022435325195247754),(1483,3121467),(1484,2941239),(1485,12483739711),(1486,911162559004888579686309158929),(1487,309519165923762284773838659610),(1488,995415378779332754),(1489,139104060407925),(1490,864790096045736000),(1491,58035339234529919429312576),(1492,864757652734271518),(1493,105564861153344),(1494,916112505662629218849355423799),(1495,1139531116342493384),(1496,85768349671449),(1497,7969930299079226622057),(1498,9298248983227028275323),(1499,842273747646120104),(1500,105564861235264),(1501,106114214731921),(1502,9664462873),(1503,995412625906122888),(1504,869294794916208694),(1505,623996742166805837305708224690),(1506,3481963),(1507,9298280542513307295960),(1508,9335169527061367455956),(1509,113643491687329515422146616),(1510,8855491110951476633678),(1511,3984978645767281827866),(1512,3416427),(1513,133056343490679),(1514,38690127764698555757248538),(1515,1121529913046163637),(1516,7416487435123968778406),(1517,4237620726563626614101396905160139809355432016),(1518,9298276039463032750258),(1519,9150512902143969075257),(1520,1094495120404332698),(1521,968374537145409671),(1522,3449191),(1523,69519986937908557633470598),(1524,105564861186112),(1525,136903762043084),(1526,121510599164104),(1527,37783101309053561691562010),(1528,9187577558973266985127),(1529,972895728220422279),(1530,1819518574713471015),(1531,134704738697353),(1532,134156727500975),(1533,12322906976431257542726),(1534,842273746773524627),(1535,1090000867967975594),(1536,9298280542513307254996),(1537,73450730012249808406995078),(1538,9002983991055238496320),(1539,896342341883292443312474710090),(1540,12953518129),(1541,12953493680),(1542,1080970025589129360),(1543,12765709902292852490266),(1544,16616688732438838669006218255830958086),(1545,138555110105300),(1546,9335151511563212128460),(1547,573075883791680385716032233651719182409766),(1548,1094477526070509718),(1549,1094477526070542490),(1550,12953518253),(1551,810742502202245148),(1552,136354877857822),(1553,139104060383445),(1554,94905289007702009469853725),(1555,1139547611231781084),(1556,12765709898993713274909),(1557,1080962878159519856),(1558,128106997809320),(1559,1094495120471548054),(1560,1139539913039519898),(1561,8633913996085943459883),(1562,1121523865061097589),(1563,136905573990569),(1564,12802616914984861155390),(1565,120410617782426),(1566,1094498968359362743),(1567,828762948898070675),(1568,37783285731457754301284414),(1569,316948317316753594907674402878),(1570,104576695564619044209549341),(1571,139104597278893),(1572,106393478589529442245902416),(1573,61484137329517490863202840530167226395),(1574,13356005721448725102666),(1575,981884786002575423),(1576,702645114417438744),(1577,10469769281),(1578,1099011914909311159),(1579,9187568539678377894089),(1580,6789108968389319221384),(1581,1121523315305275561),(1582,309521886338996906153726410832),(1583,8929205985121787617370),(1584,61057026490673648194666635),(1585,8966176068551893532811),(1586,106115221495953),(1587,53199082445646305766228104),(1588,1035925232752582790),(1589,85772108693601),(1590,1121523865061171353),(1591,15348267597156779278398),(1592,100059182260253),(1593,1040432130579177622),(1594,316950433490457345656982569022),(1595,14056995511997110665278),(1596,2596457951153826611658494940250174),(1597,6789090952341408063623),(1598,15200693646216638922860),(1599,100065759191064),(1600,9298276039463033086162),(1601,8486430115490425069607),(1602,623997044361407791257462669479),(1603,133597307232307),(1604,12953452601),(1605,136902151110825),(1606,8966176068551625236614),(1607,13208918160367315337286),(1608,2596450522303779392825357446234138),(1609,118761685926023),(1610,15385161086953734373468),(1611,130870573684138420438614038),(1612,76171514204273961841959128),(1613,8486475169637500305608),(1614,14020088513050675388524),(1615,7969961829223346929810),(1616,788210208870621214),(1617,1121523865061089449),(1618,9003105606937009922230),(1619,136902151110809),(1620,8486331036855090659496),(1621,22198697237618583669013309032598394376823954071583),(1622,990912328102027403),(1623,6368978705258333407274873697722399),(1624,74961333870937287085834423),(1625,128106058154153),(1626,7674534665130284777607),(1627,1080992019110232231),(1628,1058466873409249419),(1629,13208891138769618264134),(1630,111225898316026438285582384),(1631,864759302471499804),(1632,9298276039463033012434),(1633,1040450275608510665),(1634,1085466478122246174),(1635,13614273655877617483884),(1636,7969898747490334834833),(1637,127243944051481690294075442),(1638,105563317608478),(1639,810743601982406702),(1640,10201342017),(1641,134156726722611),(1642,2596457951153826598147146302324798),(1643,869293696008462448),(1644,10470228065),(1645,972895729294188627),(1646,828762948696940713),(1647,1094492920239800467),(1648,1040449725516660871),(1649,104576031423286146071388186),(1650,9334917295241906421824),(1651,102266259726474),(1652,990912328639144093),(1653,4908912642396202648349303235002568),(1654,12952477745),(1655,864776896872185887),(1656,309520677302469803284835729470),(1657,986391134678106251),(1658,864793391291850816),(1659,15643401989337891192891),(1660,2535581007851665260734022372622370),(1661,138550948356126),(1662,16913465473),(1663,5111781311528573523746344162279480),(1664,70428452361209932601024662),(1665,109412288162616967747461162),(1666,981870484633411611),(1667,138548935098399),(1668,118211594018951),(1669,9187518998982964994201),(1670,106115221610671),(1671,1121523865061171383),(1672,7969961814928823361671),(1673,562182363670296690680491524056165521154122),(1674,117657945710681),(1675,684613670324084766),(1676,4206317070399232958482),(1677,856691383371008017142481829967),(1678,856718282523955312747640217679),(1679,106115154444457),(1680,106115154436265),(1681,129662016957052695708631120),(1682,139103053611165),(1683,134704335896755),(1684,136353804386393),(1685,940873120095352201167024037995),(1686,9298212923638247186507),(1687,1103483076057931942),(1688,174245343525708219894727645031777610358846),(1689,972895727415115923),(1690,108203214805083494590242854),(1691,8597155617034575487126),(1692,8597218685024632193230),(1693,129359785610246974478180414),(1694,104879037781068981967093852),(1695,2393611570080613610831851221868591),(1696,8929061902373466046630),(1697,11142315338119512449038),(1698,15771418654),(1699,9298086833846011830353),(1700,58035339130936131205513280),(1701,118761685925911),(1702,810742502202335366),(1703,73450766905725863412990105),(1704,101167352160406),(1705,69521204589668203077222534),(1706,8929206035155875692742),(1707,9298276032309361516649),(1708,101167351849095),(1709,1035890043547951183),(1710,75264635363083714307678375),(1711,100063545024542),(1712,869289297358069899),(1713,972895730301067417),(1714,7121199909009043374214),(1715,968389381894381703),(1716,75264635363083714307678358),(1717,106115221495975),(1718,1139516820140916766),(1719,1135041812513841332),(1720,73146875104243433854083241),(1721,927820695659610193),(1722,9298212957725321977899),(1723,9298249016208954138736),(1724,9150566931049000927325),(1725,106115221545129),(1726,119858981978175),(1727,15705333935),(1728,930969599633477189230731780152),(1729,1099011914909573335),(1730,1094495120471548039),(1731,990912328102273181),(1732,1491007),(1733,12765583798204147130397),(1735,1139547611231748280),(1736,4612194984015327526960),(1737,18777373889419200718953653516160606242),(1738,6899906535768945041562),(1739,981897975645864011),(1740,6369290704535133481699118665941023),(1741,102266795712559),(1742,136905372475561),(1743,85222285762590),(1744,98967590600800),(1745,995413729243398294),(1746,9150580474289180573846),(1747,85766269288473),(1748,85768014356507),(1749,69518842685763405895426071),(1750,9663930393),(1751,133053121749022),(1752,106389936675054052161749017),(1753,1035926881885814886),(1754,886400735683243987683269599279),(1755,9150620988537844391975),(1756,1094495120403939478),(1757,1094495120404390089),(1758,10201333825),(1759,8633913994994351669371),(1761,1121502422369714342),(1762,1121498024188764299),(1763,927794302950825999),(1764,532543),(1765,133055269232695),(1766,6125867125761139547940346212507662),(1767,8855301948225745174700),(1768,136355549028417),(1769,109412398870107956040917039),(1770,594274090083935937876026572940),(1771,1099011913835569335),(1772,972895731106341011),(1773,222109000056931),(1774,114852675792889672658329689),(1776,123315045737123898500644930),(1777,123617129618052973334986786),(1778,8634004026296579121167),(1779,69521167673662056447795350),(1780,2596457949944716284063034502529072),(1781,20106601885204116591857456178595725346),(1782,102261091418141),(1783,1121530463808970936),(1784,21270122678712560786011820149983928347),(1785,1753280),(1786,8966135553199758000274),(1787,102265051160634),(1788,8633945489401927565418),(1789,128653330301025),(1790,13614260141229840515131),(1791,1121529912375124149),(1792,119857237205082),(1793,64684246671374755394920582),(1795,113648066493371693784686648),(1796,62478746433753490595119764931848126520),(1797,139103456207016),(1798,1117012566570098778),(1799,1116992773615968353),(1800,32644945142697762320932890),(1801,128655343706142),(1803,981863890114265119),(1804,2596448043099486994643487344418878),(1805,72846488431829688402452620),(1807,837748702038147103),(1808,9298276040563685605554),(1809,767581161521517549085480239126),(1810,9298140900131283918875),(1811,138554572284001),(1812,16912711804),(1813,8855491099955487432747),(1814,1135043457754038391),(1815,138554169581598),(1816,34230541867963675491598873632262455343),(1817,106115154444441),(1818,111230473072524620821037086),(1819,41875550106075762728966124693895757838),(1821,8855364976073895190575),(1822,133049161834526),(1823,5111783787408652625982233968566452),(1824,599232500034174211926862971030),(1825,981890832914423898),(1826,138554706968699),(1827,594273486026863496936943632524),(1828,117660697714856),(1829,1080969473886650465),(1830,1117024661198004336),(1831,105563317608479),(1832,1035927980054863896),(1833,9334917286994763817024),(1835,6641602578040793268321),(1836,9298275989428407902297),(1838,136902151053457),(1839,76171513983567890065268905),(1840,10201727073),(1841,6125881977415719326687508350492710),(1842,927827295346630734),(1843,1080949682677350497),(1844,1089973376754573478),(1845,14362820671),(1846,7707939643711617773674651370356814),(1847,8929093420972781052018),(1848,76473745663672969002844328),(1849,8965959893569615552647),(1850,1117019163908300858),(1851,136355684073591),(1852,106114147655819),(1853,777502516148493539412450148399),(1854,69519986946915757223903382),(1855,8117553796212875042955),(1856,76473745663672971553079447),(1857,21270122686147456458421375718314721336),(1858,601708379116548728304499490846),(1859,8855306449075989356656),(1860,227329891225873040143076892950292305674287),(1861,8633945520191474737258),(1862,8486331036855291986088),(1863,9187347844052834156712),(1864,1121502422369632413),(1865,869287097596575768)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9a3f8c2490fe1 0x1bfc2ec42e78d22 0xfd62d883f48bb3 0xd1265ec7051979) (w 0x1b3c12b43458e0e 0x17ee3c185fa84af 0x1b725cec7051739 0xb2c6a84d8d8d8a)) (q (w 0x50e12481429aa3 0x34fa17ac0c705e9 0x1a3c3bc4d3f8d1e 0x1e36124878c8ef3) (w 0xb8a38ac6cf0e29 0xe4c3b742e3832e 0x32be3668cae8edf 0xc0a3fdc6d10ff5))) (q (q (w 0x92464843038ad6 0x37061248dcc9923 0x17ca0cbc1971821 0x9243f445f38e02) (w 0x28861c98a208fd3 0x298a53cc69314f1 0x9247184a638a86 0x373603a8e369823)) (q (w 0x171a28ec2490a39 0x1c1c5ed45c78d82 0x1166364845897b7 0xe32156c5690559) (w 0x14f405c438d8d12 0x16fe38685be8173 0xd12173c24905cd 0x1c042d243458a7e)))) (q (q (q (w 0x16962a18ce28a7f 0x1ee212bc24904ad 0x92465747b98e1a 0x338e37f8de8995f) (w 0x18d229ec53d0be5 0x17dc10e45f38d9e 0x11662a18458843b 0x32aa05cc7010171)) (q (w 0x117c22045438a8a 0x151602e881e88bf 0x18b423385df10f1 0xa404a46358c62) (w 0x1f422f40959a12 0x347a22fc86712be 0x177c4ec4cab84fe 0x15ce2b986a29a3f))) (q (q (w 0x814715825d10f1 0xd841af8da09bbf 0x4444da4de9953e 0x38565ad8cbc9c0b) (w 0x38764b18519115d 0x38c65b88a3f1aad 0x240a42dc17110b5 0x31444424e378646)) (q (w 0x23b40b488c898a3 0xd841af88129c73 0x5ac1b188ba9cab 0x396e08888df10e6) (w 0x204a74ac3711b41 0x3a661ba8e9786e2 0x216e628816910b5 0x21cc6d0837106a9))))) (q (q (q (q (w 0x8c44068a9f11be 0x3a3a1aac3250742 0x3146118835f1cbe 0xb1416983f50d69) (w 0x35c46d043f5864e 0x32f26b8c3a10222 0x11840a14e5f8bbe 0x2de33580b69d37)) (q (w 0x19ae154836115ed 0x29c468a8a2516e1 0x22fc09489c895ef 0x3a76153819e9a2b) (w 0xa7a74fce5f05a1 0x333a718cb711c62 0x333e598835f06c2 0x174612485d112c9))) (q (q (w 0x1b7436c85190819 0x3682206c6d918be 0x9b47244c5f9cae 0x3a861918c5e9c93) (w 0x392460583a106c2 0xc9457583a09c93 0xd8c1a188ab1c92 0x9cc5bb4aeb9c0a)) (q (w 0x18742e889b89c93 0x174672483a1064a 0x201c16882491499 0xdc45c08c2b1026) (w 0x9b42e88e451a52 0x1744163861d04ce 0xe841ba8e36858f 0x2bac2e882c71816)))) (q (q (q (w 0x32f2163ce051156 0x18645b685df198e 0x30ac5da825105a2 0x1746118835f04da) (w 0x333a4dcce3119fd 0x2cc2575ca9f0c26 0x2bac1634bb58c26 0x2dc1d042c79c0a)) (q (w 0xd7c5ee40b78cd6 0xaa405b8ae50cd7 0x331e0b888e6816f 0x39aa667c6191405) (w 0x18d267fc2c7016e 0xdc46d082d10b2a 0x944136827304ce 0xc0457b46358742))) (q (q (w 0x18b412883a113be 0x20244ec8a250bbe 0x18d257bca711472 0x29c451c88090696) (w 0x21fc6558e988697 0x33641a588a10312 0xd2e7028b3115ee 0x18641a58b0313c1)) (q (w 0x381405b8b31199e 0x30aa1a5ccff058e 0x9cc65583751816 0x276c0c48e6710f6) (w 0x2dc598834b113a 0x2db21a5ce05058e 0x9b413383711d3e 0x3a5a31ac3a104a2)))))) (q (q (q (q (q (w 0x2bde1d0826d04ce 0x9b413383711855 0xc946864cff8742 0x2dc598861d0696) (w 0x32a205bc2c71c0a 0xaa43b986131022 0x38145da860d0ac2 0x2dc30782c7016e)) (q (w 0x278469589d8816f 0xb1e2f889dd13b6 0x44444b8bb10309 0x2894524434b86c6) (w 0x276c4ef89e10cc2 0x22aa524ce7713ba 0x20dc206434b8696 0x205a206c5df1266))) (q (q (w 0x18ac4d686610aae 0x28f240bc5df0b2a 0x311432589c908fa 0x27b44d388bf0cc2) (w 0x2aac5b38b5b102e 0x1036206883d108a 0x2a4472a88070ba1 0xd841d0835f04da)) (q (w 0x317a2e8c34b0476 0xc8c18e836106c6 0x205e0ba88a0900f 0x30aa2e8c8070ba1) (w 0x9441688b6d1cbe 0x19aa403c26704da 0x18642b085d10552 0xd845db434b8696)))) (q (q (q (w 0x3d417e83a103ca 0x2dc1a5832515a2 0x35040f287448697 0x17440d58e8c8ba3) (w 0x37f4403466b8742 0x8ec5c08a911856 0xf023a2c26704da 0xe7c33543c18f3a)) (q (w 0x187c4d7439f8696 0xe7e1cf83a08cd7 0x25ac4b486611059 0x9244b9896f12da) (w 0x227c26c8a488f3b 0x20ac35289b90cc2 0x201e5018e771472 0x16544038e591491))) (q (q (w 0x280c3ce89b9064a 0x39dc1cf83010696 0x1e744dc8a271456 0xc0473b834b1406) (w 0x2b0a3cec39f064a 0x1b6420e84ab0cd2 0x24742cc85971b1a 0x155c2ef89e7133a)) (q (w 0x2f143f8883d044a 0x10e4335441d99ee 0x172420e8cf10af6 0x177c2ab8a45178a) (w 0xb5c409824919ee 0x27f44f7897113ee 0xc8c3ce8a01140a 0x280c73b839f063a))))) (q (q (q (q (w 0x360c70e42d78696 0xe7e36c86dd0cbe 0xd2c59987450741 0x11f45558c28883b) (w 0x22bc1cf865b107a 0x258c03a837105a6 0x158420e82a1088e 0x25ac2ef82d71406)) (q (w 0x2dc1a5824912e6 0x177c6048cbc883b 0x35d4604838e8873 0x2762223ca0312e6) (w 0x1d2422384390222 0x111e5018a391012 0x2204451817111d9 0xe843a2827315b2))) (q (q (w 0x226c0b888e48957 0x1d141398ad90eea 0x12ac21c83a104a2 0x28e44048447002e) (w 0xd2c50180b7083a 0x8141c7441d85ae 0x22640b888e2871f 0xb441398ad910ee)) (q (w 0x924128838f002e 0x27a412487490742 0x280c05b841d12d2 0x1b6220ec2d70696) (w 0x197c6c144398d2e 0x146436c89c9088f 0xe3c59844ab9b1a 0x22fc1b882d10b33)))) (q (q (q (w 0x10e431688150956 0x9442ef868b12d2 0x21dc0be88988873 0x5c168827315b2) (w 0x1662168c251071e 0x2d6c16888bf0c6a 0x94421c8849108a 0x27a44b486f70ac2)) (q (w 0x1a2c4f883a10d16 0xd2c50180b7083a 0x331c44e42d185ae 0x1d141398ad910f6) (w 0x9442cc89eb0d16 0x25b4124874913e6 0xe8450189eb0d16 0xb5c1a580b705a2))) (q (q (w 0x272414583fc85a3 0x21243948c2504ae 0xdd41cf441d8956 0xb5c5018561016e) (w 0xc8c18e8b810bbe 0x25921cfc34b05a2 0x210c51686a909b2 0xc041a5888d073e)) (q (w 0xe7e2ca82d1064a 0x152c21cc3751b41 0x197c6c1893316ba 0x33c4415883d0d4a) (w 0xe7c1248a391d06 0xd2c5018561016e 0xc8c18e830105ae 0x27621cfc59505a2))))))) (q (q (q (q (q (q (w 0x226c1248e8309b2 0xd2c501839f12d6 0xe7e16883250602 0x9247418e5913c1) (w 0xd2c501839f12e6 0xe7e16883250602 0x22fc2a5c3751b65 0x177c51c883d0956)) (q (w 0x27c44b489e90492 0x280c2b080b7073e 0xc8c18e82d70696 0x187c541439f85a2) (w 0x269a31acd830922 0x345428c85a50c3e 0x24d455586351392 0x22fc255841d107a))) (q (q (w 0x27a42ef8db306ea 0xe7c34589f112d2 0xd2c5018561016e 0xb44191831d05ae) (w 0xa2c1fe89cc873f 0x1fa220ec715184a 0x273428c81290b8e 0x27fc20e89390c6a)) (q (w 0x20f43a4872913e6 0x92463787bf1472 0x10741ba88c2883b 0x27ac4b68c2b0d16) (w 0xb4418e8323073e 0xd2c5018561016e 0x111c6bc42d185ae 0x16621cfcd8d0db2)))) (q (q (q (w 0x1d241d08af704a2 0x204a20ec9710492 0x111e18e832306ea 0x28e441e839f083a) (w 0x25c41248a03016e 0x28144fe89f70bbe 0x21fc0be88a0883b 0x36641c0827315b2)) (q (w 0x9241d088eb0462 0xe7c4248729118e 0x25c44fe89f70bbe 0x12ae05b8a03140a) (w 0x274409485a50cd5 0x20c449e86351af2 0x20f43948aab0956 0x2dc463839f1092))) (q (q (w 0x27dc2ef89711406 0x374a1cfca0513fa 0xe3c3ff88150692 0xe8457b82511662) (w 0x28144fe85df12e2 0x27dc20e839f088e 0x280c16b82d113de 0x2232168c34b0ac2)) (q (w 0x186465442d782d2 0x8c40f28381058a 0xd2c16883a11cd2 0x307460683808693) (w 0xd2c1a486190536 0x1864599429b85a2 0x1984704882b1472 0xd2673b830112de))))) (q (q (q (q (w 0x1a9431887630c55 0xe7e2ca8a0f1422 0x92418081111491 0xb4414d8e450692) (w 0x186459843498696 0xd2c1688349083b 0x111e28781828693 0xd24255ce391145)) (q (w 0xb821a4c29b064a 0x1e5438f87df036a 0x115c352866d0f2e 0x13545ad8a451056) (w 0x89467b8a3909b6 0x264c484868b1d06 0x368444b8a25134a 0x89636289d713aa))) (q (q (w 0x2aac1a88cd3119d 0x122c64d42e18eee 0x896112896489ab 0xc9418e83010b7a) (w 0x2ccc30b863d0646 0x186459881110536 0x276c1a582d10692 0xb4430c8b310222)) (q (w 0x2cc408889e10696 0xa6e168834b0c32 0x32721a3c1ab068d 0x18642e8434999f2) (w 0xb4414d83a106e2 0xdd45c044db8696 0x38c426c83b08b33 0x391473b85990492)))) (q (q (q (w 0x25941248a488763 0xc041a5829b0762 0x136c1918325063a 0x33fc1b885d08763) (w 0x3a1a26dc34b0742 0xec426d831d0646 0x5c443343b18536 0x22345c088d304fe)) (q (w 0x368413f8d7289b7 0x165467b8b5b0c62 0x9441b881110d16 0xfc403145998742) (w 0x9fc0b888768b8f 0x166444c8db311c6 0xe841b88b3109b6 0xbf40f28da089b7))) (q (q (w 0x5c443d459981ea 0x239c66b8635913a 0x30741b8859909b6 0x136e59881110742) (w 0xc8c599822513b5 0x136c180831d064a 0x185c31e829b0b7a 0x18645988111016e)) (q (w 0x8961a582d10762 0xa6e45181711101 0x2cc4088822513c1 0x896168834b0c32) (w 0x2cc41d8c11113bd 0xd2c16882250c32 0x1a2463b82c6844b 0x3a6a163ce4513ba)))))) (q (q (q (q (q (w 0xc8c49542d184ba 0x2f741b08abc8697 0x1854154881106be 0x196e248850489b7) (w 0x2f3c2878b5d07e2 0x276409085df17de 0x19ae45d896511be 0x217446c84611b99)) (q (w 0x118645488e50126 0x133a354c12106a1 0x2a0c17786550b16 0x9fc72d47459786) (w 0xd7c45581111b42 0x23a23b1c3a10462 0x1d9e46988e50ece 0x91216bc2d7115d))) (q (q (w 0xe3e3b0838f1bca 0x1a2444f81691189 0x1d9c16b838f0e92 0x2b4430a8b310c36) (w 0x39a41c081b1058a 0x8c43b18e451666 0x89405b83a104a2 0x4441b08da085af)) (q (w 0xb5c191831d1156 0x44459982c685af 0x89430a82d71662 0x278433589da858f) (w 0x1854248874485af 0x2cc408882d6871f 0x2dc163861509b6 0xb1e112861d044a)))) (q (q (q (w 0x1d846a142d786c6 0x2e047448b6c89b7 0xdc4734825116c6 0xc746d0466b8742) (w 0xd2c72281110cd6 0xb5c5988225072e 0x89430a82c706ea 0x118623088e6863b)) (q (w 0x19ae4b28c1113b1 0x186c230829b0c6a 0xe841ba82511a9e 0xee23a2cb310c2a) (w 0x186c33547639986 0x2cc411286150222 0x177c0998e108ecf 0x38ec12e887910e2))) (q (q (w 0x11841c787670e86 0x2dc08887450c36 0xa6c59882250c2a 0x1d1430d8461064a) (w 0x89430a80b70222 0x186c23086351662 0x2cc40888745064a 0x2de05b82250c2a)) (q (w 0x32ac14dc3751d29 0x2cc4088831d016e 0x89205bc2c705ae 0x24f205bc0b70c3a) (w 0x89430e80b70762 0x24fc08889e0816f 0x2bac0888de8844b 0xa6c45d42c7816e))))) (q (q (q (q (w 0x237c1aa889702d2 0x2cc405b8a9f0222 0x5f442e42c7858e 0x5f642d88a5110a) (w 0xb1a16bc323068d 0x293205bc0b70c26 0x239c47588e300ea 0xc761b280b6858f)) (q (w 0x3a821aac169183d 0xe3e1bc8377064a 0x4446d083231ae1 0x2cc405b837706e6) (w 0x337465443b1863a 0x18d61458cae88c3 0x9fc742835514d5 0x30741bc859902fa))) (q (q (w 0x2dc1b981110742 0xec418e8b311c0a 0x5f605b8373071e 0x27721aace3d11a5) (w 0x240a1c7c9650d96 0x2dc1b983771a42 0x1b3c4ec43b182fa 0x1a2c4ef459992ca)) (q (w 0x187c47f474593ae 0x165451c869f08ba 0x204c61582490d16 0x2e045948dbf1b66) (w 0x1b4c1b983771a42 0x2dc0be8619063a 0xeec0d88b3c8d3f 0x3d419284cd05fa)))) (q (q (q (w 0x30ac33d89fa8ecf 0xeec0d881c3148e 0xc94266837705fa 0x25b4515824901ea) (w 0x13442b089eb13e6 0x21445f28766864b 0x1364124868b14d6 0x36fc5c08db31026)) (q (w 0xdcc1bb8d211652 0x1b4c34f84d1064a 0x5f41d88619063a 0x4a42d2431d816e) (w 0xec61bb8da0864b 0x5f233dc61111fd 0xec20bec31d0c26 0xc7608883730696))) (q (q (w 0x5a465584391175 0xc743d988971b5a 0x2cc40888e0511be 0x2dc0be837306ca) (w 0x7aa0bec17d0c3a 0x3dc57f41eb854e 0xec67278ccc863b 0x261a0f4c1e916a9)) (q (w 0xec234fc98b0c0a 0x1f9c123476782fa 0x1a7c4c247758482 0x62c446469f9302) (w 0x38845fc479592b6 0x2f723cec2a915ca 0xaa463185611482 0xaa45f38c188f67)))))))) (q (q (q (q (q (q (q (w 0x104420786208fcf 0x2ffc3fb860a8fe3 0x158c0a287f10436 0xa9c07b876c8fe3) (w 0x201e330853c8fff 0x171a408cdc91309 0x4f40438b5f00ca 0x23ec4c188b10432)) (q (w 0x5bc4c0898b130e 0x186403a81770716 0x2cec40888f316b2 0x2e122e3c76702fa) (w 0x19842ab83bb08fa 0x3d426684c90b2a 0x26044c589871306 0x186403a838b12f2))) (q (q (w 0x134459d88110de6 0xe2e3b3817d0b8e 0x262c4c386bf0d3d 0x181635f86048b8f) (w 0x3b45ac876917f9 0x23a430288ec8d3f 0x171c302c17b11c6 0x286c0be838b0ed3)) (q (w 0x20460be838b0b8e 0x3d426487b70ed9 0x261c4bc86610f6f 0x3d458048159316) (w 0x137c34f87f1152a 0x60c6ab47f18be2 0xa7e12d8631053e 0xa7a40ac4d11029)))) (q (q (q (w 0x202400b854d0aa2 0x31bc5bf88151472 0x26f214fc17d1cee 0xa7c6bb89fb0f6e) (w 0x1d9c3f88c6f16fe 0x2044268838b1cee 0x19842ef8c9c853f 0x1ede4c589871306)) (q (w 0x266c4f68d931979 0x198448b85d91232 0x135c269856d0d3a 0x1fc630c85f08adb) (w 0x202436d866d0ad9 0x23b473b8a39107a 0x20f42a687b702f6 0x1fc430c8e771472))) (q (q (w 0x11f43e4456d82fa 0x186407a84c913e6 0x27ac6bb89fb137a 0x134414f87f10ada) (w 0x1d9c73b838b1022 0x1ecc09e88b0853f 0xe2e46a88fb02de 0x1ed4452813d0f65)) (q (w 0xe2e1c5818702f6 0x15b60d087730fc1 0xa7c3ce869f0715 0x286a14fc76702fa) (w 0x5f453485c70c0a 0x286c4c24605853e 0x133472084c88f3b 0x18142688df301ea))))) (q (q (q (q (w 0x181614f876702fa 0x9243dbcdc912b5 0x5f414f87690f93 0x5f450d85c68ed3) (w 0x5f414f87c90ed2 0xbfc0658a0a8b8f 0x27b43308ddc8ed3 0x20f45f28b3d13e2)) (q (w 0x391473b8a3910a2 0x1da40d884cd0776 0x37cc07a84d10992 0x171c3b387c902fa) (w 0x27ca3f8c29f02fa 0x27ac4fd8a470c32 0xeec3b481b10fe2 0x37cc07a84c9099a))) (q (q (w 0x18143e485c709a2 0x171e14f876702fa 0x2a142ef86171305 0x33dc04c897716b6) (w 0x256c34586c51a62 0x25fc47c89811316 0x1194444460592ea 0x28445268cbd0c62)) (q (w 0x28e44048595141e 0xc54476885117ca 0x238c3f8c68b1d06 0x3fc302825b02f6) (w 0x204659882d502fa 0x1814408817b19f5 0x1f2407f82d51662 0x18160be8767053e)))) (q (q (q (w 0x33dc2ef81df1c29 0x260c04c868b1d06 0x23e44c0898b12b6 0x1fc204cc97512fe) (w 0x1a2c0bd8e830736 0x333c04c817b11c6 0x3fc16a86050c32 0x5f43b3829f0f92)) (q (w 0x181609f83ac8133 0x2660be80990f39 0x2bcc0de81350e21 0x1f142ec8b3d09ee) (w 0x14545338b5b148a 0x1a2c2ca8cf7008a 0x262c4ad88fb12f6 0x25d44bf88f91302))) (q (q (w 0xc6447141bd9202 0x96c2a8817b0fe3 0x134c59881bd1023 0xeec23e864509ae) (w 0x13242488901099a 0x13446f987c901ea 0x1d9c14f85c70132 0x310c0a441bd82fa)) (q (w 0x25ec4c1868b0a2a 0x205611d89811316 0x27a4416c5151265 0x33c447248319392) (w 0x20c42ca855102f6 0x3172418ca39107a 0x27a428a85df0aa2 0x1a2c34c869b1392)))))) (q (q (q (q (q (w 0x11745fd46999062 0x299c3d6861f1362 0x27c44fc89d30d16 0x6f430c88150d32) (w 0x240426683bb08fa 0x1f2407a84c90922 0x171c04c84d11be6 0x6f60be8767053e)) (q (w 0x8ac20f81b51229 0x19b436e857f0aba 0x20f45f2869d0d42 0x28e4428853d0f0a) (w 0x135c2698b311882 0x14544b689eb0d16 0x1b742e0857a836b 0x14f441e8be50d3a))) (q (q (w 0x27cc6208a3910a2 0x1a2c28a81b50c32 0x26144ff89eb139a 0xeec48087c9037a) (w 0x1324266847d0922 0x2642688df301ea 0x5f43b3829f0b8e 0x6d61b689b28133)) (q (w 0xdbc458816f00e9 0x1edc04c8dc902fa 0x25ea0dec24902fa 0xdbc458429f8d9a) (w 0x352220fc8d502de 0x23540b788b10272 0x2640be841e8b83 0x2641b788a4883f)))) (q (q (q (w 0x107e20f817b030e 0xee22e3c37d1ba9 0x11b42348d251432 0x171e03280890b8e) (w 0x13321e1c5110785 0xfdc1e180dd1892 0x2d0c1dd8979077a 0x25dc0b3845d0886)) (q (w 0x4cc45885c716c2 0x21a41d888d502de 0x202457087ad173a 0x1b4451c8a670f9a) (w 0x26044ad897b0d16 0x5c369897512fe 0x236422e87f08787 0x5dc4528aaf0b8e))) (q (q (w 0x96c0c3817b0762 0xc621e1c0170786 0x11744c182510d9e 0x25dc02e84111c8e) (w 0x14b403285c70a16 0x5dc46a816f1162 0xf0c4c0895b0762 0x117470983188d33)) (q (w 0x171c28588d90822 0x5dc47188a50a5a 0x96c0c3817b0762 0x2640be83c30d32) (w 0xf0e20f81bd002e 0x37cc44780f515fd 0x394a26cc4d109b2 0x322e3c03906fa))))) (q (q (q (q (w 0xc7c194869986fa 0xca606985c70226 0x2354076816f1162 0x5f447d83b102ee) (w 0x322e3c3c30132 0xe4350c37d06f6 0x22940768c590ecf 0xc043da83b102ee)) (q (w 0x15442ca868b16e2 0x14b41fd47b78632 0x238a3e4caaf06aa 0x1ed445287c90f6e) (w 0x171c12d818702f6 0x5c04c817d0786 0x37ca1e1c41f037a 0x37522e3c4d10992))) (q (q (w 0x114c05487b78462 0x95439747c98632 0x293415e87c904b2 0x23e44bf82d516e2) (w 0x2e7443480ff0b2a 0x5c3458a391012 0x336c27b472f9302 0x1cbc268854d1be6)) (q (w 0x26043458a670f8a 0x22c409f897b0da2 0x1641d888d502de 0x1cbe4ad811f00a6) (w 0x51c62c803905e9 0x23520a3c0c10762 0x1fc609d82f599de 0xc045ce814710d1)))) (q (q (q (w 0x1b4451c8b711012 0x3242e387f112f6 0x165439788fb0182 0x5c4c0895b0d16) (w 0x5dc3e488e2828f 0x51c0bd801704b6 0x14c0be81bd083e 0x5a029c3c300b2)) (q (w 0x4fc452472f9022 0x13dc25383fe8f93 0x4ec46e47f189f2 0x8143f887b5114a) (w 0x11943e287e90406 0x299c2a7845d08c6 0x234c47082c70632 0x1cbc02988e31842))) (q (q (w 0x61c00b825b023e 0x107c1e1814702f6 0x2aba029c17d037a 0x4ec45242c78f92) (w 0x14c1638aaf0f6a 0xf0c0a3818702f6 0x1e7420f81bd02fa 0xe4005405382fa)) (q (w 0x256c3678be8828f 0xf0e30c8e12858f 0x261a20fc0f717f9 0x25ea231c9830d8e) (w 0x2292232c95b0da2 0xbd617a818702f6 0xbd2397c17b0f69 0xb1415a47c986de))))))) (q (q (q (q (q (q (w 0x1fc62968508856b 0xc042bf858f1d05 0xad450582f90362 0x1a2c4288be50b2a) (w 0x20561be8ba49023 0x20540bd837d1711 0xf4240ac2f50386 0x944054861f150e)) (q (w 0x13442a884cd0c62 0x205417e83011d06 0x37cc07a881115b2 0x1a2c2ca8a391012) (w 0x19404383b10f92 0x26022a8c17705ea 0x15462a88811943e 0x1544418c72f11f5))) (q (q (w 0x30fc40a82fc8aa3 0x1da241bc3b101da 0x205426885c70c8a 0x20dc180831f1d06) (w 0xec4076868b1be6 0xbd41b7881102fa 0x6f404c817d0aa2 0x20cc4bb41bd80a6)) (q (w 0x1cba2a8c98312f6 0x170617a85c10272 0x1f24163817b0785 0xf0e0bd8464858f) (w 0x2640be82c70379 0xec053405380a6 0x5f4029879c8133 0x6f64208bfa80a7)))) (q (q (q (w 0x14c163ca291311 0x12b46a9405382fa 0x12b6149849f076a 0x150e4c1854311a9) (w 0x213a2e3c73d1305 0x171c4c3472f8196 0x1ecc2b645c79302 0x16cc01e83ee8ed3)) (q (w 0x31c064865c8f67 0x205652789788f93 0x20ce47285a511b1 0x14f240ac17d1029) (w 0x237447488ed16fa 0x21060bd8ba4906f 0xec407a86110959 0x25ec403898a9087))) (q (q (w 0x201e41b817b130e 0x173c1fb861111b1 0x2d1c47288d3040a 0xca23b5c76b11ba) (w 0x2f443b5432981ea 0x273c306817b18de 0x210c3ff88070652 0x5dc17a8811102a)) (q (w 0x5f459d80170762 0x1702194ce7700a6 0xe2a2e0c2f5027a 0xbd41d8869f06de) (w 0xf0e1e18aae8717 0xa4a3b5c17d1be5 0x145427b847d0c22 0x260c10287e88fff))))) (q (q (q (q (w 0x25ec30688d50266 0x179c0b2480792b6 0x23920b2c2050e2a 0x4d433681650c1a) (w 0x23b43ff853d0dba 0x28e441e863d0fda 0x31bc3df87490ec2 0x238446e80450d16)) (q (w 0x197c2b9416591ae 0x15342a786e5087e 0x310c2e785dd0a1e 0x236423e83f7061e) (w 0x239410286110526 0x31bc5e88a391056 0x237434586fb0f56 0x5ec46981650c1a))) (q (q (w 0x1dac07a880702cb 0xec402982d51062 0x5f41e188110d16 0x33424a8df28ae7) (w 0x15cc15580ed01a6 0x5c1d882f50716 0xe2e194817d1676 0x184432e847d0aa1)) (q (w 0x18344bd85610a86 0x3d40b2805302fa 0x14c16a88310ed6 0x31bc3df83b1023e) (w 0x17041e188110d16 0x7a4089416582fa 0x30405e890d05f6 0x2cec00b8165018e)))) (q (q (q (w 0x5f4194838b0762 0x33a42238a8e817b 0xeb20b2c343093a 0x139c51983298812) (w 0x39f41098d948717 0x1db414e838b15ae 0x261c0b2838b81ea 0x23b20b2c0651566)) (q (w 0x33a41b7850f0306 0x5ec1c588e9093a 0x1945598b3b02ca 0xbd41d881771062) (w 0x37cc07a876c82cb 0x2f40b282b50762 0x1a7c1d8416582fa 0x14b430685c6856b))) (q (q (w 0x31640f482fc8717 0xe2c4c58a3f0602 0x21446378b6517a2 0x256c4c384d90d96) (w 0x3b459d88110d16 0x59415a82f50762 0x7a60be8053017a 0x14b4306873d11c9)) (q (w 0x100c283438b91d2 0xc74519850f0526 0x23b46f981830926 0x31bc5b28bd10716) (w 0x5ec474835510a2 0x59407682b503d2 0x1a2c17a83b100a6 0x5f405e8b3b1022)))))) (q (q (q (q (q (w 0x10442b08cc082cb 0x7a6284850d0a5a 0x2acc0f484911be5 0xbd40bb83b100ca) (w 0xaac076845483d3 0x5940f48831092e 0x5f405e82f50762 0x4fc09d883082cb)) (q (w 0x5f405e82f502ca 0x25dc2ab8d02817b 0x5964c3897b1306 0x2f602986130179) (w 0x2520f4cab10171 0x125432e4095800a 0x185c2b042b58556 0x240a2881e863b))) (q (q (w 0x111e0b988868717 0xd4a22ac3e107a1 0x2e5466f44978e52 0x2e1224ec5650342) (w 0x103c1c544d98aae 0x150e52a87228717 0x1052168c07d05a1 0x281a20ac3b7091e)) (q (w 0xcf432b448f8dea 0xe7219ec6b7186e 0x86c0ce45658f0e 0x170630e8b308ae7) (w 0x16922e3c68d12a1 0x1cd44a141bd837a 0x1c1437e89fe8d3f 0x26c42d289d28deb)))) (q (q (q (w 0x1094209473593f2 0x13b627689ca8e7b 0x1dae01480250999 0x1e1e37e86ff13f9) (w 0x237446c8c4311c9 0x7409984f68fff 0x110403d8880900f 0x207e61087fe902b)) (q (w 0x20de4d7868b134d 0x210e4a186931301 0x2692427c6931885 0x2ef444b485b90da) (w 0x26dc6d0486d9cc2 0x27640bd8982910f 0x24560bd897a921b 0x25ea0dec1330379))) (q (q (w 0x5ec4c544a38946 0x24ca48bc9e111da 0x365c46f87d51576 0x24664ed89c513b2) (w 0x239248ac91511b9 0x183c4b4491d921a 0x5ec469492b8d26 0x31bc4998e4c926b)) (q (w 0x7455587bf107a 0x223c0b488d49273 0x5cc441493d9162 0x1efc7168c6e927f) (w 0x92466a496f82fa 0x210a4cdc01d0dfe 0x211a421ce510316 0x13b422e88479a46))))) (q (q (q (q (w 0x26ce00e89ad939a 0x239c22e88471265 0x154a423c01d02f6 0x235422e87d5155a) (w 0x741fb8847130a 0x27da423c9b3123a 0x9fc05645c78b8e 0x273408c88e69373)) (q (w 0x924413826a93cf 0xed4299426b803a 0x321c27a48278766 0xfdc10282570b9e) (w 0x743fa8aab0eee 0x27b623e884e8eef 0x27c24f7c3f70f19 0x27b64d88c9b13da))) (q (q (w 0x238c46886930ffd 0x1a4c3ae8246941f 0xf423aec01d0376 0xcb4266811b0046) (w 0x207c50783b101ea 0x8143c64a1991be 0x2864486813307ee 0x184c64d892308fa)) (q (w 0x209c124850f0c1e 0x286600e8a3b156e 0x286450fc9151389 0x1dfc1a94a198c1a) (w 0x30e23bfc133100e 0x15546404a2b8d16 0x247c23e8cc09483 0x143c3078561103e)))) (q (q (q (w 0x4445074a498492 0x184c64d892308fa 0x92428788df0c1e 0x293e00e8a19104e) (w 0x31ba52ac11115d5 0x201c3df817d14ee 0x158448f8cc108fa 0x2404124850f0c1e)) (q (w 0x216a541c01d0686 0x329c4484a85850a 0x2a164d28a8502ea 0x253454f86b10871) (w 0x16943df8c6f0d26 0x10e600e89d913ae 0x31bc33b86931b65 0x2f045b987bf0cae))) (q (q (w 0x11f424a8111100e 0x326c6ce83751246 0x158454284390c26 0x293c0998a830c1e) (w 0xd0c48082490a1e 0x7450c88270a6e 0x248c03d8a7a8873 0x944142827510e6)) (q (w 0x1ee46f89a50492 0x1ac61ba8c0b1b41 0x10c403d863b0b62 0x247c3b085330856) (w 0x183c3ea85610f8e 0x2c7c4ec8d9711be 0x14dc28784390e02 0x295203dc60d1432))))))))) (q (q (q (q (q (q (q (q (w 0xa146054439803a 0x2f0434988771b66 0x293e6ce83750872 0x132a52acd9d0535) (w 0x1d72265c0050186 0x248c4a58085040a 0x183c4e4861302fa 0x23741a189010492)) (q (w 0x248e00e89cb1346 0xa1431d8ca7003d 0x7e21984310856 0x385a53dc6931295) (w 0x158448f8533003e 0x23744e289230c1e 0x1ec4e287010c1a 0x16c4651407b9432))) (q (q (w 0x286603d89169247 0x924287896f0e69 0x7467e83431202 0x132e2658a8a92df) (w 0x23b4099860d12dd 0x25be50c807b13a6 0x14cc0bc801f1101 0x7c6a38814950b)) (q (w 0x15843d5891f0a66 0x1cd430783f70f86 0x26c44f0850f13f2 0x1ada40ac01d13a6) (w 0x12e432c82170996 0x185454284cb895e 0x4cc50c896f102a 0x1ec4f089d311da)))) (q (q (q (w 0x260a03dc343104e 0x1caa40ac9851336 0x2142e0472b803a 0xd441d786da92df) (w 0x26243458980875f 0x1ca441e83ae9433 0x4cc40387c71556 0x27dc1a285be950b)) (q (w 0x15ac4ec891113e6 0x239a548c7870dba 0x205436e8a910bbe 0x2a6c0998e6d1036) (w 0x299c135878915be 0x2404124874918de 0x205600e87870686 0x131c58983bb17f5))) (q (q (w 0x1cac499847d107a 0x39342e3881b88ba 0x462548c7871612 0x92457d85c71272) (w 0x117441d41198f0e 0x239447388eb0bbe 0x28ec48c884702f6 0x20543c383431202)) (q (w 0x20ec42345c78a1e 0x26244c1845d0bbe 0x171c4bb897d130a 0xd0c480850f102a) (w 0x1a6c03745c78f0e 0x20f44228a3916b6 0x13b44e889cb1366 0x171c4e289a3139a))))) (q (q (q (q (w 0xd0c48082490a1e 0x13b600e807b0f0e 0x1ffa2e3c12904d5 0x2b7c736469b900e) (w 0x9243c387ff98de 0x266c4f34815803a 0x276405c88e49077 0x1ca43df88151076)) (q (w 0x2404124874918de 0x205600e87870686 0x20dc56781110b81 0x24e600e8787134a) (w 0x743c3817d1521 0xd0c28788151272 0x33c240ac4ed00f6 0x117441a83cd0d3a))) (q (q (w 0x17044e4469d803a 0x1a74706868b0222 0x27344e889cb138a 0x143c27688151346) (w 0x1e1c1a189010492 0x2222276c01d00f6 0x6fc59e45c1868a 0x235c46585c0837f)) (q (w 0x170609988d911be 0x239c2e0852311a9 0x9ac36e86db0266 0x31bc56f87490f12) (w 0x741248a671536 0x205640889d68b83 0xd0c48085c10d16 0xb1c4ef45c18f0e)))) (q (q (q (w 0x143c30a85c1058f 0xaba2e0c4ed00f6 0xefc0df4939892a 0x34c41a284d307f2) (w 0x238c46c88cb11a2 0x4d446f88e711c2 0x11f440384f709ea 0x1704287817d1936)) (q (w 0x2a6c63787bf104e 0x18544288be514ce 0x240403d878709da 0x6fe00e82490686) (w 0x224646c81751121 0x326c23e880711d5 0x143c63787bf037e 0x1e1c1a189010492))) (q (q (w 0x1ec2768615104e 0x5f453b41bf803a 0x1e1c2e08615037e 0x6fe00e84ed00f6) (w 0x27243c983bd0091 0x17b433686150346 0x1b7436d83ab08b6 0x2b7c3d685230b7e)) (q (w 0x1d246378a670f12 0x26442de82490a1e 0x744d18905138e 0x1a2c30a89c88093) (w 0x1e1c1a189010092 0x1b6a024c9d1139a 0x156c2be81db1112 0x18c42698af30e96)))))) (q (q (q (q (q (w 0x11746988b45068a 0x20245f28457138a 0x28e44288adf1536 0x18f42878c6f14ce) (w 0x16f41a189010492 0x268c48289c71322 0x13b430a89c90b2a 0x274403d89cd0f0e)) (q (w 0x2724345801d037e 0x13b40df89d10c2a 0x39b441d88e4837f 0x31bc09987bf15be) (w 0x2404124850f04d6 0x185400e807b0686 0x9ae099826a83b7 0x197c39143ab91b2))) (q (q (w 0x201c46f853d08af 0x2404124850f08fa 0x209c64d88270686 0x9240ed8c6f0f7e) (w 0x6fc03d83431202 0x38ac4f741db803a 0x116e00e834313e6 0x260a276c81b0f39)) (q (w 0x28ec276852394a6 0x1ec28786151232 0x269c349894689db 0x27a434989508ab7) (w 0x1e4e06188568b83 0x22262ef8d3d0b49 0x2fec2e485791021 0x117441e8b130fea)))) (q (q (q (w 0xfdc50d89330bbe 0xd0c48089190a46 0x96c2bb86308a47 0x7ec22e8b310eea) (w 0x238c47388df0c32 0x11f432788070bb6 0x741a182490a1e 0x15e61968ad08aef)) (q (w 0x15dc64d47758762 0x10943b08aab16b6 0x212441e88450862 0x197c25c86db0a66) (w 0x240451d8523104e 0x1ec0ed84ed0686 0x13b40df87230a1e 0x1dd2291c07b104e))) (q (q (w 0x212439483510516 0x2404287865f0db6 0x1a4c4a187230686 0x23544c0897d0266) (w 0x13b40ed81bf0a46 0x26120edc07b104e 0x76c276c6ff0e06 0x160c32b41db80f6)) (q (w 0x148e10b86b316e6 0x1b6c41e87771d15 0x81424b88488aef 0x23644d48e6d0266) (w 0x148c2c3804e892f 0x19dc2bb404f8d66 0x143c24b804f0cbe 0x2cc429b85391202))))) (q (q (q (q (w 0x13e00e83430c3a 0x155439486350cad 0xfdc2d287fb0f8e 0x185402744978266) (w 0x13e0df81db00f6 0x195432b83311271 0x201a291c2170d6e 0x15de46c8bcd1a7a)) (q (w 0x239c46f881b11c9 0x27ac34989528b0f 0x15dc54285868cef 0x201c2ad8c388aef) (w 0x9244d288d90222 0x18a41204587803a 0x1d845f2843d0afe 0x31e462081bb0eba))) (q (q (w 0x1cdc468874910a2 0x238c47388df0222 0x2cc42c3877f003a 0x15dc2ed81fb0c32) (w 0x92464d847d0c9e 0x74391865f0686 0xcdc3928c8a887b 0x10c4212843c8aef)) (q (w 0x13c41384cb0772 0x1ec1a189010a1e 0x1c82027c1bf03b6 0x13e03d804f0e02) (w 0x1dac65a41db943e 0x14dc2bb8e42887b 0x13e0df81db009e 0x245a0dfc01d1a25)))) (q (q (q (w 0x25bc5a141db809e 0x23b43ea87c30f56 0x278430a89f907ee 0x27fc4e983430a1e) (w 0x7402789b100f6 0x15fe37a8a048997 0x25641128d211d21 0x31bc3458693140a)) (q (w 0x11f447688070f7e 0x209c4f08c9b1c4e 0x143c26589f10a6e 0x274c1a189010492) (w 0x740ed804f00f6 0x2eec1b88920809f 0x5b449f407b86ea 0x76e41e853e82db))) (q (q (w 0x28ec30788471231 0x185455b84d10a1e 0x28a44ef4225809e 0x161e37589768997) (w 0x347c4ed4629934a 0x924542881e8dd7 0x1a2c4f546f58ac2 0xd0c48086f48e4b)) (q (w 0x330423e8a1f156e 0x1a2c13546f58ac2 0x239a3bac9d711be 0x1a2c6988c6f03d2) (w 0x92430687751022 0x28ec00e8ab7058e 0x1223bfc4d10a1e 0x1bd43bf897b0c1a))))))) (q (q (q (q (q (q (w 0x12d41a189010a1e 0x25f2024c225009e 0x346c47242259b7a 0x1dfe1d882248deb) (w 0x13a41d884e90449 0x1260278049044b 0x1fee00e817d1611 0x183c59886eb061d)) (q (w 0x744ec83430c3a 0x206c2b083ae9037 0x2aac3948bc5107a 0x4cc3ea87c70f86) (w 0x27641fb850f11be 0x29544ed43af934a 0x27141d786ff163e 0xebe29b83431202))) (q (q (w 0x5f446c8acf04d5 0x240402483af0e02 0x9ae00e850f0686 0xebc3808a831491) (w 0x20ec4f9481b8092 0x92463788350f7e 0x46441dc01d0e02 0x1c040be826b1036)) (q (w 0x13c2688049075e 0x7428783431202 0x16e401c80ac8233 0x27340bc8871050a) (w 0x268c46e8e0d106a 0x143c277817d0232 0x209c26889010492 0x14cc21984310856)))) (q (q (q (w 0x13c1d78701096a 0x46600e83430092 0x292c3ae807d001d 0x36cc5b68007040a) (w 0x340058b310872 0x7c6ce861306ea 0x741a182490c1e 0x10e62ef830e84d7)) (q (w 0x1f3a277c01f10d9 0x11742ef8553192a 0x7438085c10cee 0x22740ba88e69037) (w 0x226c0ba88e4908f 0x154c3e687f50872 0x1874598884708ba 0x7438083431036))) (q (q (w 0x2cc41938d0c8873 0x13bc41d84390222 0x1344480850f1122 0xebc38084b50a66) (w 0x10e600e84e90686 0x143c1b8826b1359 0x7438083431202 0xebc08c84391346)) (q (w 0x12d4299853709a2 0x277a08cc049009e 0xd0c48089c50eea 0x29dc1d5426b99fa) (w 0x20d405c88e68757 0x29dc6378ab10756 0x273205cc01d0492 0x183405c89a3106a))))) (q (q (q (q (w 0x33f40be8a7704d6 0x13441a189010492 0x9cc59840b9803a 0x59c03b80850152) (w 0x38c5338ae11b5a 0xd0c124894d0d26 0x9ae00e813313ae 0x30746d08e5d10d9)) (q (w 0x10ac135832706e2 0x9ae46f88970866 0x9ac37f84ef13b5 0xd0c48089c5134a) (w 0x46430a80b909d2 0x13c25a85370a66 0x152a135c0490a1e 0xeae43b83711cba))) (q (q (w 0x741d7c1110839 0x10e641a8846883b 0x10e439b81751ca1 0x1344274889109de) (w 0x240420e850f0492 0x185405c826b0e02 0x143c02784b50a66 0x1261a180490232)) (q (w 0x313205cc3351af5 0x29ec4e4411987ee 0x20d430689fe84d7 0x13be0248916883b) (w 0x5f4716863f11d9 0xfdc1a189010492 0x744d889d313f2 0x18fc716841c8c7f)))) (q (q (q (w 0x9242878cfd02fa 0x26c426883431202 0x13bc027804913c2 0x13a4581441d803a) (w 0x13c02489e1083a 0x2c746e889848093 0x10761e48a6c809f 0x1e32192c3251175)) (q (w 0x365c10284ef8252 0x18fe00e89d91176 0x26944d18d8b1169 0xbd4629897c8e6f) (w 0x365c3ea88de8eeb 0x30c32e481b93b2 0x2c1a41dc4c9040e 0x20ea423cafb02f6))) (q (q (w 0x21c623e84c901ea 0x2246345860f13ad 0xd0c53782490d35 0x7440386f48d37) (w 0xf1c6b188968deb 0x25f446f8d2502e6 0x3d442349059612 0xec469283c7099a)) (q (w 0x1bd43df8c6f120a 0x924287876308fa 0x742978531164a 0x1a6c43883b08deb) (w 0x92463787bf1036 0x1d8e00e834314de 0x308450c817b0e89 0x28ec37a85610ec6)))))) (q (q (q (q (q (w 0xd0c53780490a1e 0x1bd650f8775164a 0x29bc1248c391035 0x27f23a2c01d0686) (w 0x3bc08a47258e4a 0xecc320476381a6 0x236422e88e68c83 0x201e36888069037)) (q (w 0x22ec4eb8a2b119d 0x74368824913be 0xeec65d883a908f 0x225c26484c701ea) (w 0x237c403817308fa 0x2f9430689db144a 0x1a2c53388510f8a 0x277c4be861513ae))) (q (q (w 0x1bd41a182490a1e 0x13a438c01d0da2 0x21c44e249058c1a 0x18c2438c6f5120a) (w 0x16542698b450fc6 0x22fc1a2845d106a 0x231c45e88b31186 0x20243e288cf0e6e)) (q (w 0x1b4451c8a670f9a 0x21c239bc01d0492 0x96c1ce47e385ea 0x24660438830919f) (w 0x2cc40ac80a50ed6 0x2024318825104b6 0x239c40d8a390b2a 0x9240bd88eb1842)))) (q (q (q (w 0x1d8c40881770686 0x200a0acc01d0762 0x18c43ea822b07e6 0x20243e284d3168a) (w 0x299c22e88350b2a 0x262450c89851472 0x9244bf897511aa 0xec0ac801d0da2)) (q (w 0x28ec0bb83b11022 0x16f4369850f0da2 0x349430a83d5120a 0x1bd443887e30c1a) (w 0x56643889150092 0x34e432b849510ad 0x34942d487a10ac2 0x1acc57e83430eea))) (q (q (w 0x8ae02481590ce6 0x19cc320860d0e45 0x1c3c4c243d58c2a 0x1a4c4a643f38e16) (w 0x1efc1968c6f0b53 0x1c340b98807112e 0x275c4ed88df0da2 0x7412489c512fa)) (q (w 0x174c1be8abc8deb 0x1bd41d88333065a 0x11f41ea8d250b5e 0x143c11586151a72) (w 0x19cc3598c3715fa 0x237a0acc04902b2 0x27644e289a5092e 0x26bc24b8df88457))))) (q (q (q (q (w 0x1c1c4e887071642 0xdcc157817d0456 0x125432b86230da6 0x2cc430785610caa) (w 0x1240ac83430c26 0xaba199c01d0a1e 0xf56264865901de 0x195c70580391525)) (q (w 0x125425782af01b6 0x8ac5bb8cd907aa 0x740be83430a1e 0x326c49c8bf881b7) (w 0x5f406d8b310c3a 0xccc1b983431646 0x36e00e804902b2 0x15845fc89390ca9))) (q (q (w 0x190406d422b8c3a 0x1241bc815881b7 0x1c1c4d740db81b6 0x1c1c4094333934a) (w 0x5bc6d043d59b42 0x16be70089c4892f 0x814566870713b1 0x174e00e83431662)) (q (w 0x1bd64e887071389 0x211a06dcb4d01b5 0x106c2d78b230e6e 0x326c23e84af0a6a) (w 0x1834320861514ee 0x36c2de86d30a1e 0x1240ac83790092 0x5f43068b228c83)))) (q (q (q (w 0x740ac80db0c82 0x19067078b0881b7 0x336445d8b9111bd 0xddc5dd8c1e8e6f) (w 0x36a41a847a186e6 0x382c29147d58da2 0x56406d8673186e 0x170a06dc0490686)) (q (w 0x197c5988655040a 0x1a9c5e8861308fa 0xd0c1248c6f1886 0x27646cb89a50da2) (w 0x225c18b8891003a 0x143c4ef897d1466 0x2c9429880db09a2 0xec20acc0490eea))) (q (q (w 0x1240ac85311466 0x128a0acc77501b6 0x56418bc9c51466 0x1243ba85310c1a) (w 0xc944d2415981b6 0x143c63787bf13b2 0xc9600e86d10492 0x1d12251c61d13ad)) (q (w 0x28cc6de45238a1e 0x1dd429880db12fa 0x20d42c345c38092 0x1d162688a331c96) (w 0x187450c817b1841 0xfdc5b088388fc7 0x2cc46688983130a 0xd0c28785870fc6)))))))) (q (q (q (q (q (q (w 0x1d14519801d09a2 0x56406d82490a1e 0x1b4402487750a62 0x201c61045878b86) (w 0x368c3e6847d1556 0x14c22e80f90aa6 0x185453b8725106e 0x7402784d10a1e)) (q (w 0x1b442e185870e8a 0x56406d82490a1e 0xc5c02487750a62 0x36c02487750a62) (w 0x5663fd8324809f 0x22ec2e98d9709dd 0x143c309815913b2 0x148a0acc01d009e))) (q (q (w 0xde40ac43178ff6 0xc5a0acc049009e 0x56602781591646 0x195415685550615) (w 0x197c253882b17ca 0x1a2c5268a3910a2 0x275c512841b08fa 0x143c30a8535108e)) (q (w 0x134436982490c7a 0x264c4ef86d1096a 0x269430689db1646 0x7402480db02b2) (w 0x566024804f06f2 0x1efc34d847d0fa1 0x143c0be8a7718de 0x183c2b086d10492)))) (q (q (q (w 0xab600e8049009e 0x231c4fb812913dd 0xab438385d30666 0x740ac850f0c26) (w 0x22d441a88c2855b 0x36a4419830b82de 0x1b441248c6f0f7e 0x2c8c0be8641003a)) (q (w 0x134428782ad003a 0xde40ac804f01b6 0x206a156c04f0092 0x299c54d85530616) (w 0x74591817d14ee 0x92428786150c1a 0x1b4402780db09a2 0x1241bc82ad02b2))) (q (q (w 0x5662d7804f809e 0x28cc44a8a7d1389 0x12406d81590a62 0x35fc587404f809e) (w 0x1ca459883510516 0x16943c687c7040a 0x276445d8d970252 0x741a18a6f134a)) (q (w 0x1ddc429835282b3 0x8143ec87cd0e52 0x2e3c22e8e4a855b 0xc2e00e83f30aa6) (w 0x17042ad8d1d0ca9 0xb8218bc01d0ac2 0xab446082e18252 0x741a18a6f0f9a))))) (q (q (q (q (w 0x154c22e8e66855b 0x116a192c01d1cca 0x1c2c4d588c30252 0x35a2156c2ad064a) (w 0x187419385611d02 0x19cc3c183730456 0x1dd43c182ad1662 0x13441a1850f02b2)) (q (w 0x13c024867309d2 0x22e20acc01d01b6 0x13a4115c8950302 0x36c0278159138a) (w 0x13c27280491a4a 0x5fc4be415981b6 0x5fe27488971176 0xab600e86d105c1))) (q (q (w 0xab4441818b1161 0x5fc306830b0f9a 0x5fe274867309a2 0x368419b820b0741) (w 0x395a156c3770f06 0xdcc1568c6b1cba 0x5fe274817f06ee 0x18540bf822b1389)) (q (w 0x13c27480490a1e 0x1394692815901b6 0x12602480db009e 0x2c5c50287091315) (w 0x36e5348c42809f 0x56662a82a90381 0x2c1c4c28cd51305 0x5fe00e804f1316)))) (q (q (q (w 0x24f40b68da71109 0x7456787fe82db 0x2f4432f8c068383 0xfdc63783cd1886) (w 0x30645f987e68457 0x8ae00e822a855b 0x7d62dc81f50c75 0x2562170c7870afd)) (q (w 0x250a185c9f913da 0xe5c5b089810eba 0x116e6ec8c9e864b 0x3062253ca811225) (w 0x2592277c1d101f2 0x4da291c95b126a 0xba40228445002a 0x37407788310776))) (q (q (w 0xec42648c93098e 0x5600e88cb11ae 0x28cc353841b1099 0xd1405a801509a2) (w 0x2a9c3d5847d0b4a 0x1bec62187bf0f9a 0xc346378a3910a2 0x23844688afb07ee)) (q (w 0x5ec47688e511d6 0x15200ac01d0762 0x386205ac17703e6 0x25f44ef89d71b92) (w 0x310c48641f393b2 0x25ac73a80da8a6b 0x14d440f40db92be 0x56453b8a351476)))))) (q (q (q (w 0x330423e861301b6 0x247c024850f009e 0x148a06dc60f0ac2 0x213c4a641598092) (w 0x29e229ac9d913ae 0x197455385470516 0x1a4c23e88511936 0x25f44eb894d0a6a)) (q (w 0x250a2adc01d0ac2 0x283c0bd890d109e 0xec42748c9b08fa 0x28ec59d855b1022) (w 0x209c30984830a1e 0x156e30780db156e 0x244a025cb410095 0x248c0a8836b0016))) (q (q (w 0x156c1548c3d0096 0x36c309815917ae 0x287c30785610a6e 0x11f41c88c4281b7) (w 0x158473a891f1982 0x25cc4b886fd0c1e 0x124287895f12d6 0x14dc06d836301b6)) (q (w 0x117c4958a9c8723 0x44400f89411b36 0xfdc4b285330e02 0x257c4b589731662) (w 0xfc01d0906 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,14362820790),(10,103679242315655713721157055952723612904350706741156672268537380892),(11,95663820357678),(13,1089998668676251814),(14,95),(15,23021427558810024137902873224998917124233676677178),(22,109413756493959),(23,1035937327380496551),(26,972895730300936330),(30,954875282531164297),(32,1049431081818857606),(33,1040449725315375251),(35,1062978718233084003),(36,8966113035201688485947),(37,616567590146571190968784445618),(39,138555109671041),(41,614090803521052000414520320094),(42,792727552393306248),(51,1135012671227568284),(55,111225787599529900205940815),(56,66498447057536491931697290),(58,516126),(61,9298028294199628144764),(63,122406174417886809864421391),(73,1080943078694838302),(74,8929206034601757237383),(75,113261375783055),(76,7674750842310646415500),(90,7084382987004031606923),(91,9298276011972355948638),(92,106114617516185),(93,65289816507438526236926088),(94,614087779472288341232139903070),(104,98416425255046),(109,5111768931825728345071590991052992),(111,986403230916870298),(136,7121267441558950232111),(140,109412398870107956041179215),(146,75264635322574957832405161),(147,297135835857880420980431011864),(150,122407096840658888262115334),(155,1338782645162543749576811622776838),(161,309519165923712734181814820878),(163,6641602569793717756041),(164,105558351282222),(172,73450397984372232077967546),(176,9335174031209609765079),(178,60152475731813359396790147229220864042),(182,12886179992),(187,1573008),(190,1116998822741934174),(191,41875712499088503712534495588482809918),(193,4612231017210527318078),(194,12953542686),(198,7969822201690302128264),(200,80273610948643),(203,2028404386284037923462673126735878),(205,91819019944070),(206,94018043199622),(207,98416089710726),(208,124804368777350),(209,14905419600110310195234),(210,92918531571846),(211,95117554827398),(215,194621209362531),(218,139100771647627),(219,13208413748962376736809),(222,264946977058590268120166260767),(223,68625776815221763999083436895558557770),(224,343045836792533026644322983550145608138814),(226,788223404620783751),(233,1094477525197996179),(234,1035927981128999046),(235,1035927981531652230),(237,1855551773738803291),(240,163354646046384696539016463816118745096239),(243,833262149740863630),(244,126039482375448200147853343),(245,968376736571383955),(249,41210814522690097784312530196989886543),(250,74962293209714411527741616),(259,8966135548799832473746),(260,9335174031210750632136),(261,76473745663680668939780273),(262,2150183021712667094620374800023562),(263,10994736881380184383498),(264,6899906540717217243304),(267,1121530462130938039),(270,626468692609219500911581560987),(271,1053944579064430763),(272,1053937981860438154),(273,70729023428980979499384970),(274,136903762043072),(277,330775730830688038633892139845087767683134),(284,9298240007368015487118),(292,516155),(297,132505379938449),(299,1414189110826254383),(303,123616834470152191827386402),(305,8458366497383761163935109322858522),(306,117570471193471488694116358),(309,1035947773277429850),(312,1080992019110371495),(324,8855306451275415355536),(329,8486470663288824971398),(333,106114147655776),(335,981890280138301504),(342,601708380297284471357550477462),(343,837769598330101906),(344,1089973376620331187),(345,1089971177462849682),(346,1094498968694874259),(351,8892262983769162653838),(352,15532680958410100195348),(355,16644571256),(360,37783101309046414865981457),(363,8929093428670369226921),(366,623997044361407791257462661287),(367,117570471175457090184601610),(368,138555110064257),(369,247607957310063223079140941863),(371,11437499272096421175318),(378,12886179937),(385,307042983687456028022492430370),(388,12282405030),(389,23021260288245620128993331443493288970866137980990),(391,109411771653779054783848495),(395,470991342201655232514010999910496866107483),(396,2596450523211174918477958479331376),(397,2434136759790973803798492227059736),(398,15436898511),(402,4665464298171224307053983705718826),(404,8080597252170094690443),(409,136353267327054),(414,616567893005251421378190950552),(418,12987052816778924777545),(419,8929061902373466005673),(420,517249969382001811664715306640063750012962),(421,8929264569304701395113),(422,117660227707025),(423,1414197357163462698),(424,1414197357163462682),(425,1414197357163397146),(426,133053390217246),(429,113261912113215),(449,76171514204269011489185942),(450,37783285717932660224311338),(451,981890284097585215),(453,8929210537655454359691),(454,4505254168279410255556399132841752717999538210),(455,133053390217312),(456,41875712506518261118133298200816762971),(459,516143),(463,34349392301698367826761892087960688742586007355439),(469,9187514482735060926480),(470,986399382491603098),(471,71031513183342060496494686),(472,12886147169),(480,1837511533753065478),(481,981890284366291041),(485,1040450275608486038),(486,21270183535852147602728915695626321982),(489,1035947225669755014),(490,1116991675178483841),(492,139102583734417),(495,9150553451042148909206),(502,1080977169931051089),(505,131954281291873),(506,9187564022332707479729),(508,2028466290842674116885172300431366),(509,1094495670428213395),(510,1094498968963571890),(511,262473514573395310948597170186),(512,8929206035155875651785),(518,6957775950578427552613628543952278282792176989495380044531871741234266143),(522,8966171583096624423118),(526,968386083560824967),(527,968376736504135827),(528,64383048328715367900954771),(531,9335174029561080512725),(540,4868154675524935024098242221170750),(542,65289927295974515405848711),(547,5608467799828595220511),(550,73450582456316567458594962),(554,1049465170840576134),(555,9187559539076259971189),(556,57491443542417847953778846112267059206),(557,7969961829223347151000),(560,8486331036855090684078),(561,1089999765570019392),(562,981890284366291008),(565,1040432681274695830),(571,131955422773392),(572,932325396946477086),(573,131955691233424),(577,138554170359931),(578,8966104026352293486731),(579,106114684625049),(583,73450766923757856256327884),(587,810742502201221149),(590,70730536237648054674604166),(593,11744886880),(595,73450877460084016599351430),(597,138548935327868),(598,599232500292500697545736077446),(606,73752592536779443454320793),(613,16643981377),(618,73450730016758360065032392),(620,302092432677634690616295833670),(621,15975362285431414972430),(623,138554707230843),(629,136903761952921),(630,131954281291901),(631,8966158069546815512711),(632,1053944573828915243),(638,8154447287659701821638),(639,133055739748507),(640,128657693171867),(649,1121529912375025817),(654,777500098112323837167787786299),(655,122408351372412926619615298),(657,12886425658),(666,38884584281566492634929195929102311486),(667,138553297944732),(668,1121523315305357481),(670,4612217506961602338878),(671,1711436585662947419),(672,13892403296),(673,623997044361407791259945992392),(674,599229175598796675348692066443),(675,8006855301971831169081),(676,7933036814230610911367),(677,8486371567601798324326),(680,57493857441348989886204027413998338074),(684,194620672491619),(686,11806479192865622130736),(688,15705358563),(689,16242229475),(690,13614273622888241627184),(691,29922832695026112912244742),(692,13872528070710259392600),(694,623996742166607659126263726214),(696,9298276025712023183453),(697,1058448728246075526),(699,136903694753961),(700,1121514516997619865),(711,118207567044679),(716,128655343706208),(717,7674768884196946591880),(718,13577600845760602931304),(720,2535600816102142132265419658395682),(721,15385161086953734439004),(722,12765628834750780792858),(723,1121528813870317752),(724,100063544926304),(732,74962293209714411527602344),(735,34714232176002165848896478907955065038720685555746),(736,1053968768856678506),(738,302093035074279451152825499674),(739,4928942484120846370356042750451741),(744,599232499111769452597506089134),(745,9150638998538911440939),(746,73147133372170714242826386),(748,13577366650333038387277),(756,114852565094406983399596124),(759,102266258841655),(760,138554707361915),(761,32341053336696339367772174),(765,9187568552321285021865),(767,2974031),(768,1089990971155439762),(769,8929264583050610270409),(770,986399382491603083),(772,15771418720),(773,138554573168844),(788,113262583808078),(794,94907281256061970101428255),(799,4746623651377054831704060566396975),(801,940873120095352197866945404979),(802,1094493471136735379),(813,1094495670428688586),(819,32644945066125572801159182),(821,4746593934771040293262482485936175),(823,626472924366146531820909822121),(824,128651250065504),(827,1080990366620901488),(828,1139544312226996437),(829,1085466477786890318),(835,8929066404872709161106),(844,1139509673046810771),(846,174245343525708221406253899469184079355966),(847,9150449851754151936057),(848,139099496489107),(851,2596450523211359444465491267534904),(852,11585104749883086331933),(856,869291496381325408),(862,9187577545777181294761),(880,16443654365),(885,1080992561818869856),(888,56220437682920203387068467),(890,136354072633434),(892,15503015966),(893,15643415502336132104254),(904,14351864145614343323654),(905,3121521),(906,38689980141206370179760175),(907,14647012050793696149510),(908,599232499111764944048062873734),(909,14942159955973048975366),(910,15089733908562725388294),(911,15089887040847405711394),(912,131950053400672),(913,9187577558973267247304),(915,10588710347877613092878),(916,3547451),(917,316950433158366403938015133775),(918,14315123789751604543522),(919,116010826260627),(920,1116992773347090489),(922,856730678146176996341057290266),(923,1278104),(924,3383583),(926,1053963823470985419),(927,3547423),(928,3318049),(929,8855274904080005603375),(931,98967590625448),(932,15938563407515484930110),(933,3187043),(934,12886392895),(935,616559428347343403031527784496),(938,2596450522304591288276824347000894),(939,1139547609419391129),(942,316949526094864129164793167886),(944,3547439),(945,7969961800084342595720),(946,11437526296992653131814),(947,9334759650561036001417),(948,5111781311830436381587432015020166),(949,118761685377159),(950,8486326530506415587462),(951,316949526095008244352936173582),(952,3547447),(953,76171477315281164759933111),(954,1573020),(956,287236849716500806075570077743),(959,1573016),(960,11437499272096421175334),(961,139104932995265),(964,3547457),(965,2596450522303779392823708514402326),(967,1085466478256726161),(968,121510599155912),(969,102266997989527),(970,864793393237860410),(971,15052993570294320398402),(972,1121529913046393045),(973,130568711429861603652886590),(974,131954281152609),(975,1121523315305160857),(976,9334921781797291434012),(977,104878816388611050562011186),(978,3023183),(981,3481935),(982,3514703),(984,1974499),(985,4888595568657767060404891605606545),(986,80273610948638),(987,594274090083949449774420312204),(988,111225344855148633803726895),(990,73752592532275843088703636),(991,3416411),(992,3039579),(994,3514715),(996,133605830647955),(997,1035908187906162790),(1001,1139547609419415733),(1002,1414216051008692274),(1003,8929043885775195013239),(1005,1080944184179867760),(1006,702641815480746012),(1008,828762946549137542),(1010,7600923328665922953231),(1012,38690127764698555757183002),(1014,1135026959375114270),(1015,8855419025868774957083),(1016,1139531116342124698),(1017,128655343706227),(1018,3383659),(1019,8670987648569556943002),(1020,1139531115805253786),(1021,1116998819050872928),(1024,1094477526137757862),(1026,121510733349021),(1027,12765561280206010277919),(1029,13208413754460270772294),(1030,132504104665233),(1031,824256049930616982),(1032,126456722931809),(1033,1116991675178483832),(1034,15436611686),(1035,1116976278525452319),(1036,166077403523400067532851748251877536776230),(1037,1080977166776803358),(1039,41210814522697958679976215972787240990),(1041,14362869889),(1042,1135041812513890484),(1043,138553297944777),(1044,1053922586415644778),(1046,14020088508102268952667),(1047,1139544862318362829),(1048,864771402066083937),(1050,302093037066712479041694851134),(1053,73450582442805770187129014),(1055,9335174031760506552529),(1056,7084360466806669582367),(1057,8486367065100608528481),(1061,9298280542513306992820),(1064,15495841549746455691326),(1066,13208891138769618264102),(1068,1094475326778867880),(1069,13825605710),(1072,11622025295916985909356),(1073,1117024664621359281),(1078,1245328),(1091,7121253954954089070623),(1092,21270183535851543029111614094478794778),(1108,113259361722383),(1109,12953436206),(1126,98968060395688),(1127,96718788444595699803684911),(1143,62478746314896737574034045243736522848),(1144,338959789446435038688415008854764773752854),(1145,12416393279),(1147,837749804301860922),(1149,864771402066083904),(1150,2454431560583041301546289728946210),(1151,927840490828922958),(1152,138553096355963),(1153,117659825176744),(1155,981883686357368922),(1157,1089992620221554834),(1158,128655746220063),(1159,1035943925054292115),(1161,8633918497494601515146),(1162,119859653124186),(1163,16913006716),(1164,58034896359533268515733601),(1165,1035927976296177703),(1166,15705047146),(1167,133605831188693),(1168,1135006073687965820),(1169,1121528812863414441),(1174,1116992773615968284),(1176,1058448728715903115),(1177,1711436585461702748),(1179,1139516820946034718),(1181,75264118642582117221253288),(1188,126458199982199),(1191,126456051982451),(1229,37783433399998032458252347),(1243,7121217923956435853343),(1244,7674714822309720457352),(1245,8117490716677812420753),(1247,7674750854955567030412),(1255,133055538217083),(1266,623988277804297955955510034580),(1274,133056611958907),(1281,138554170097787),(1283,1094495120471548102),(1284,783705507583754289),(1285,8929061901822569136274),(1286,12322934001327489499206),(1287,38884584370721752689961171805129916446),(1288,1612353544764842019),(1289,14832836817),(1290,13577366650333239574576),(1291,91276186993368266130579473),(1292,1117019164310954048),(1294,16107044929),(1295,14631305306),(1296,292170473846255545673081602062),(1297,2941231),(1298,1117019159009239136),(1299,1117019161626460249),(1302,3449209),(1303,2596450522303779527950940601040922),(1304,864776896872185881),(1305,119311441690777),(1306,105565331505215),(1307,13872496542763753201752),(1308,15237587132714521968702),(1309,13825998926),(1310,986403780672577675),(1311,37783396492988639521259576),(1312,9298276039462697451619),(1313,1080943081916342302),(1314,3481959),(1315,316947410622438425180156444710),(1318,302093943871829718097587798078),(1319,5050916747928557267044514608717840),(1320,869296444452053111),(1322,1121528811319697504),(1323,119311240405195),(1324,864770299802419231),(1325,1121529913046130869),(1326,116562259992721),(1327,71334740879533037279838348),(1328,91277699689437103546294314),(1329,2596448045516895853458834854494222),(1330,1711436585998639196),(1331,15790989454925808517182),(1333,810742502202212376),(1336,136354878636151),(1337,1414193508872806426),(1338,136353804632183),(1339,136354878374007),(1340,767575416430541658444316205106),(1343,981886983817895994),(1344,1094477525801844870),(1347,118211527385238),(1348,3023207),(1349,837771247731761298),(1350,1121523864993988761),(1351,86319984803898),(1355,65289669010057027776749704),(1356,86319984803870),(1357,3514721),(1359,132504104657065),(1360,12885958686),(1361,105563317870616),(1362,1906744597028558015456429025345550),(1363,3449143),(1364,106114147655710),(1365,3383643),(1368,3416379),(1369,8080633257327412322444),(1370,105565599572026),(1371,16913006721),(1372,119859653386330),(1374,124806650757288),(1375,80273610948704),(1376,9298028310144627409052),(1378,9335146994218279608473),(1379,3481903),(1380,93698576846899878155304982),(1381,6789217056979600720008),(1382,9150639005139001606187),(1384,968375087236792473),(1385,819735405792378934),(1386,136902151168176),(1387,7969817691493336531089),(1389,1040432131183337622),(1390,139103053766856),(1391,3416445),(1392,3514655),(1393,1121530462063755417),(1394,1859759),(1395,1116998272918749241),(1396,1121529913448792245),(1398,12550848575),(1399,869297544836096124),(1400,133605831123122),(1402,871585958027008460576632012879),(1404,136347428249630),(1405,136351656632350),(1406,1139547611231617208),(1410,1117025761380720704),(1411,1116998272918937664),(1412,136351656632416),(1413,1121530463204548777),(1414,302093035074274944803613655062),(1415,1139547611231699122),(1416,100062068219958),(1417,3383631),(1418,819738701575233590),(1420,9298280537558256320614),(1421,1139547611231748312),(1424,16644055070),(1425,16644964481),(1426,16644571265),(1427,136351656714294),(1429,1094503917571219669),(1430,981904030141407378),(1431,14832279698),(1432,102266259095598),(1433,12483674175),(1434,1040450275608510671),(1435,7674710322558048206879),(1436,1135039056150757441),(1437,12886327359),(1438,108203325499062034197168166),(1439,13577366650333306880080),(1441,12322934001327489499150),(1442,13577312604388730871887),(1444,1053905541636317280),(1445,38690238445162998014558250),(1446,16645005533),(1447,8080597228530393317516),(1448,136354877939814),(1449,118211795427475),(1451,133056343752823),(1453,3481969),(1454,138553096110173),(1456,927847080649941007),(1457,1089970077414260850),(1458,3449203),(1460,869293696008708231),(1461,3121515),(1462,1053941280395296874),(1463,7121253958802984001682),(1464,2596450523211359390422295739088952),(1465,102266796662930),(1466,7674552679528794251400),(1467,1278096),(1468,1121523315238314134),(1469,108203214751035348977377327),(1470,1135043453391888414),(1471,3416435),(1472,837768498281513018),(1473,623997043402050974995499638963),(1475,767558491468922935149192429615),(1476,98967590600734),(1477,4722884448507799199770),(1478,6789163011584847675537),(1481,1094477526137757831),(1482,1022435325195247754),(1483,3121467),(1484,2941239),(1485,12483739711),(1486,111225640025575111036100625),(1487,309519165923762284773838659610),(1488,995415378779332754),(1489,139104060407925),(1490,864790096045736000),(1491,58035339234529919429312576),(1492,864757652734271518),(1493,105564861153344),(1494,916112505662629218849355423799),(1495,1139531116342493384),(1496,85768349671449),(1497,7969930299079226622057),(1499,842273747646120104),(1500,105564861235264),(1501,106114214731921),(1503,995412625906122888),(1504,869294794916208694),(1506,3481963),(1507,9298280542513307295960),(1508,9335169527061367455956),(1509,113643491687329515422146616),(1510,8855491110951476633678),(1511,3984978645767281827866),(1512,3416427),(1513,133056343490679),(1514,38690127764698555757248538),(1515,1121529913046163637),(1516,7416487435123968778406),(1517,517287686287244295162772619581169108484176),(1518,9298276039463032750258),(1519,9150512902143969075257),(1520,1094495120404332698),(1521,968374537145409671),(1522,3449191),(1524,105564861186112),(1525,136903762043084),(1526,121510599164104),(1528,9187577558973266985127),(1530,1819518574713471015),(1531,134704738697353),(1532,134156727500975),(1533,12322906976431257542726),(1535,1090000867967975594),(1536,9298280542513307254996),(1537,73450730012249808406995078),(1538,9002983991055238496320),(1540,12953518129),(1541,12953493680),(1543,12765709902292852490266),(1545,138555110105300),(1546,9335151511563212128460),(1547,573075883791680385716032233651719182409766),(1548,1094477526070509718),(1549,1094477526070542490),(1550,12953518253),(1551,810742502202245148),(1552,136354877857822),(1553,139104060383445),(1555,1139547611231781084),(1556,12765709898993713274909),(1557,1080962878159519856),(1558,128106997809320),(1559,1094495120471548054),(1560,1139539913039519898),(1561,8633913996085943459883),(1562,1121523865061097589),(1563,136905573990569),(1565,120410617782426),(1566,1094498968359362743),(1568,37783285731457754301284414),(1569,316948317316753594907674402878),(1570,104576695564619044209549341),(1571,139104597278893),(1573,61484137329517490863202840530167226395),(1574,13356005721448725102666),(1575,981884786002575423),(1576,9298280515572252205233),(1578,1099011914909311159),(1579,9187568539678377894089),(1580,6789108968389319221384),(1581,1121523315305275561),(1582,309521886338996906153726410832),(1584,61057026490673648194666635),(1585,8966176068551893532811),(1586,106115221495953),(1587,53199082445646305766228104),(1588,1035925232752582790),(1590,1121523865061171353),(1591,15348267597156779278398),(1592,100059182260253),(1593,1040432130579177622),(1594,316950433490457345656982569022),(1596,2596457951153826611658494940250174),(1597,6789090952341408063623),(1598,15200693646216638922860),(1599,100065759191064),(1601,8486430115490425069607),(1602,623997044361407791257462669479),(1604,12953452601),(1605,136902151110825),(1606,8966176068551625236614),(1607,13208918160367315337286),(1608,316949526648410568763380154394),(1609,118761685926023),(1611,130870573684138420438614038),(1612,76171514204273961841959128),(1613,8486475169637500305608),(1615,7969961829223346929810),(1616,788210208870621214),(1618,9003105606937009922230),(1619,136902151110809),(1620,8486331036855090659496),(1621,106115154387089),(1622,990912328102027403),(1624,74961333870937287085834423),(1625,128106058154153),(1626,7674534665130284777607),(1627,1080992019110232231),(1628,1058466873409249419),(1630,13577348635934797389872),(1631,864759302471499804),(1632,9298276039463033012434),(1634,1085466478122246174),(1636,7969898747490334834833),(1637,127243944051481690294075442),(1640,10201342017),(1644,10470228065),(1645,972895729294188627),(1648,1040449725516660871),(1649,309520677302469797786337919024),(1650,9334917295241906421824),(1651,102266259726474),(1653,4908912642396202648349303235002568),(1654,12952477745),(1656,309520677302469803284835729470),(1657,986391134678106251),(1658,864793391291850816),(1659,15643401989337891192891),(1661,138550948356126),(1662,16913465473),(1664,70428452361209932601024662),(1665,109412288162616967747461162),(1666,981870484633411611),(1667,138548935098399),(1668,118211594018951),(1669,9187518998982964994201),(1671,1121523865061171383),(1672,7969961814928823361671),(1675,684613670324084766),(1676,4206317070399232958482),(1680,106115154436265),(1682,139103053611165),(1683,134704335896755),(1686,9298212923638247186507),(1687,1103483076057931942),(1688,174245343525708219894727645031777610358846),(1689,972895727415115923),(1690,108203214805083494590242854),(1691,8597155617034575487126),(1692,8597218685024632193230),(1693,129359785610246974478180414),(1695,287236849716500806075570118703),(1696,8929061902373466046630),(1697,11142315338119512449038),(1698,15771418654),(1701,118761685925911),(1702,810742502202335366),(1704,12282405014),(1706,8929206035155875692742),(1708,101167351849095),(1709,1035890043547951183),(1710,75264635363083714307678375),(1711,100063545024542),(1712,869289297358069899),(1713,972895730301067417),(1714,7121199909009043374214),(1715,968389381894381703),(1716,75264635363083714307678358),(1717,106115221495975),(1718,1139516820140916766),(1719,1135041812513841332),(1721,927820695659610193),(1722,9298212957725321977899),(1726,119858981978175),(1728,930969599633477189230731780152),(1730,1094495120471548039),(1731,990912328102273181),(1732,1491007),(1734,14020102025498287898683),(1735,1139547611231748280),(1736,4612194984015327526960),(1738,6899906535768945041562),(1739,981897975645864011),(1741,102266795712559),(1742,136905372475561),(1743,85222285762590),(1744,98967590600800),(1745,995413729243398294),(1746,9150580474289180573846),(1748,85768014356507),(1749,69518842685763405895426071),(1751,133053121749022),(1752,106389936675054052161749017),(1754,886400735683243987683269599279),(1755,9150620988537844391975),(1756,1094495120403939478),(1757,1094495120404390089),(1760,747786514375139103323181146126),(1761,1121502422369714342),(1762,1121498024188764299),(1763,927794302950825999),(1764,532543),(1765,133055269232695),(1767,8855301948225745174700),(1769,109412398870107956040917039),(1770,594274090083935937876026572940),(1771,1099011913835569335),(1773,222109000056931),(1775,594281947880267333963476230187),(1776,123315045737123898500644930),(1777,123617129618052973334986786),(1779,69521167673662056447795350),(1781,20106601885204116591857456178595725346),(1782,102261091418141),(1783,1121530463808970936),(1784,21270122678712560786011820149983928347),(1785,1753280),(1786,8966135553199758000274),(1787,102265051160634),(1788,8633945489401927565418),(1789,128653330301025),(1791,1121529912375124149),(1793,64684246671374755394920582),(1795,113648066493371693784686648),(1798,1117012566570098778),(1801,128655343706142),(1805,72846488431829688402452620),(1807,837748702038147103),(1809,767581161521517549085480239126),(1810,9298140900131283918875),(1811,138554572284001),(1812,16912711804),(1813,8855491099955487432747),(1815,138554169581598),(1817,106115154444441),(1818,111230473072524620821037086),(1821,8855364976073895190575),(1823,5111783787408652625982233968566452),(1825,981890832914423898),(1826,138554706968699),(1829,1080969473886650465),(1831,105563317608479),(1832,1035927980054863896),(1833,9334917286994763817024),(1834,1116998823010697336),(1838,136902151053457),(1841,6125881977415719326687508350492710),(1844,1089973376754573478),(1847,8929093420972781052018),(1848,76473745663672969002844328),(1849,8965959893569615552647),(1850,1117019163908300858),(1851,136355684073591),(1852,106114147655819),(1853,777502516148493539412450148399),(1855,8117553796212875042955),(1857,21270122686147456458421375718314721336),(1863,9187347844052834156712),(1865,869287097596575768),(1866,869289297358069856),(1870,842273747645841542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2242575 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c222fc5a913ad 0x7a2adc9a50e02 0x183c2b0891f06c6 0x14dc1c880490c26) (w 0xd8c4b1401f81b6 0x14dc06d8049003e 0x20f45ed806e803f 0x1ff43fa8a9b1012)) (q (w 0x36e00e845d0bbe 0x259406d8a410231 0x25b44b8872b08fa 0x143c4af896b12e6) (w 0x2d3462a40db809e 0x15fe09c81a08723 0x8aa2c3cdd502ed 0x27844ec89db1612))) (q (q (w 0x2614583822a8b53 0x54027898b1306 0x28d400aca3b0b52 0x13c0a6863d0a1e) (w 0x14dc241801f0c3a 0x373c05a45a98092 0x12744008c1b157a 0x16340a8836706d6)) (q (w 0x18742d484ef0b16 0x14dc241801f01b6 0x18f400a40b58092 0xe440a68a35009e) (w 0x143c06d861d016a 0x7c24185370092 0x4645b58932802b 0x13e4f089d913b6)))) (q (q (q (w 0x2d619d80390239 0x3642027c3b1009d 0x2594598825b08ba 0x25ac4b9895b12da) (w 0x15fa06dc01d12be 0x1bac4f04391827a 0x143c2aa804e893b 0x47401c81768aff)) (q (w 0x15fe51d857f0676 0x15fc274804f0c51 0xdac1b38abd02ae 0x7c29b855501b6) (w 0x187400a850f0092 0x1e5427481be809f 0x96c22e8a151012 0x25b44b28b3107ee))) (q (q (w 0x257c4b5897312b6 0x194419e40db803a 0x2d404b41bf993e 0x241ae8063037e) (w 0x2d402d8586816b 0xdac5eb84a70016 0x129c62d800a816b 0x2d61b58bd7016a)) (q (w 0x1c01a85ab0b21 0xdac05a8003079e 0x10cc215815102ae 0xd628780db17ae) (w 0x12e154804b1879 0x247c29982250069 0x12400a861d009e 0x7c39e84830a6e))))) (q (q (q (q (w 0xd6706869c802b 0x8aa00ac015143d 0x2cc44a08d9b0d1a 0x25ac4b9896d12e2) (w 0x44400e82e112be 0x7417089651662 0x120c00f861d06c6 0x14dc00a850f0092)) (q (w 0x4446278034809f 0x27444e2861d125e 0x268c4e989cb139a 0x120c28782e1009e) (w 0xd600e8015003e 0x36445c08e5d0e85 0x1874455837106ea 0x25cc4b6896508ba))) (q (q (w 0x143c1b1895f12d6 0x14dc0248015006a 0x1bc4b24015803e 0x165427a87c316b6) (w 0x25b44b8896907ee 0x143c4af896b12e6 0x22c65a4035803a 0xec40f9404f82ee)) (q (w 0x7ca027c04f0c52 0x207c0bf81c102f6 0x13c0a8876915da 0xd424a82e10a1e) (w 0x120c00f8cc108fa 0x10cc21580490a6e 0x542b0891f0a66 0xd8c00f80150c42)))) (q (q (q (w 0x120c29b8049006a 0x247c660847d003e 0x35f201ac0150ac2 0x117462e865f18aa) (w 0x165434589c50d3a 0x27344e889c90bbe 0x268c4e989631396 0x12428782e1006a)) (q (w 0x542b0801f0906 0x1a4c5cd822a806b 0x2e02027c6ff1282 0x44459883751a42) (w 0x2594291804f14b6 0x25cc4b689690dfe 0x1584287895f12d6 0x2ce44c5404f803a))) (q (q (w 0x8640ce40b589da 0x8ac72589da81b7 0x14d43e68af482ff 0x195418b847d1556) (w 0x6fe26885610906 0x5da0e0c0fb0525 0x74c46681c1038a 0x173423e81fb0cba)) (q (w 0x20f41b587f50e56 0x197c44486d7023e 0x5fc33b85df037e 0x2d42b0848307ee) (w 0x170421c417f8e9a 0x1a4c41a41bf93b2 0x27c44ff89e112b2 0x134427481bf02fe)))))) (q (q (q (q (q (w 0x1d342b08bd70906 0x18ac2ba881082ff 0x11745ad87ab17f6 0x13d433b87c30bbe) (w 0x743a683f71886 0x11f429a8a0f121a 0x1d340bf8c9b0616 0x13c51d80b5104e)) (q (w 0x7c00a80350092 0x188428785370906 0xd7205ac01f002a 0xaa45f1815101b6) (w 0x158415a862101b7 0x7c01a804f016a 0x5402485370906 0x14dc024804f06c6))) (q (q (w 0xd400a801f0906 0x252c3498c74806b 0x742ef86ff070e 0x13c15a80da809f) (w 0x120c29b850f06c6 0x7c4e689cb13a6 0x12401a89631392 0x5431080150ac2)) (q (w 0x7e30c8015803e 0xd625784b51935 0xe7c26982551bd5 0x25b422e88350632) (w 0xd4299841b0c1a 0x20244158be5068a 0x299c51c88511536 0x39d408889411b36)))) (q (q (q (w 0x209c30a896512d2 0x1bf400f8b3102b2 0x25744b9890112e2 0x143c47a895f12ce) (w 0x13e00e80150092 0x245a05aca1d1309 0xc3460b40db8d86 0x6fe306801482ff)) (q (w 0xb940dd8dab11c5 0x744288aa70f16 0x70458a894c8383 0x2e1a0e0ca770e62) (w 0x7044c089430d3e 0x7453b8851154e 0xd9c2eb8bdc8383 0x64c09b41c586ba))) (q (q (w 0x1e2c17280190162 0x2c600e8851154e 0x2c209bc1510389 0x29dc0a6878b02ba) (w 0xc0468840b1803a 0x85464687470162 0x13dc2ed83a5009a 0x326c23e865309ea)) (q (w 0x29dc63787bf0a1e 0x13600e82a50516 0x7451a8a791029 0xc3441a89fc8163) (w 0x1344058854717be 0x29dc4288aa7009a 0x28d400b828b0382 0x2532026c01d0a1e))))) (q (q (q (q (w 0x13409b40b19622 0x37c2026ccfd0162 0x11c2be41c1803a 0xc942ca81bb03f6) (w 0x26144c089891286 0x33f44288be5009a 0x7451a801714ee 0x14cc218842501b6)) (q (w 0x13c29b8049006a 0x6fc00a8615104e 0x14dc0278363003e 0x5409b8536803f) (w 0x12e46eb40478552 0x11c00f404d895e 0x1a4c40a401f809e 0x245c2d18c6f0162))) (q (q (w 0x193c2ed81fb064a 0x2adc64d87230cbe 0x6ec4a94047803a 0x894023404f93d6) (w 0x7451a80170a1e 0x326c3278722808f 0x183406d8046826f 0x18642128431003e)) (q (w 0x209c30a80350a66 0x197c36d4047802a 0x31bc2688adf0e46 0x18344b685ef106a) (w 0x25044b286930e02 0x257c4b9890112d2 0x209c30a80490a1e 0x7400a801f0c32)))) (q (q (q (w 0x389c39089e081b7 0x11c1b180da837f 0x15cc2ed40478a6e 0xab409b864501f2) (w 0x175c0a88c1a81b7 0x209c29b80db0096 0x183430c84250862 0x1854023804d0a66)) (q (w 0x56400fc015003e 0x259438083ae8097 0x12c00f801d12e6 0x5600a8049008e) (w 0x258c29b8363143e 0x22ba00ac049002a 0x259200fc965030e 0xde402488af1bda))) (q (q (w 0x2762023c01502b2 0xdbc023404b830e 0x28ba026c0150eea 0xd9402640db803a) (w 0x82a00ac015008e 0x2af4738404783da 0x4de1b28774809b 0x5da0acc36f0ee9)) (q (w 0x1c1c4b241c5814a 0x326c01a8cea83a7 0x1a4450041f3802a 0x1a244ab420b8d1a) (w 0x299210ac20b12aa 0x59a112c351172e 0x7427c4167803a 0xa9600e84f68457))))))) (q (q (q (q (q (q (w 0x154a156c01d09e9 0x7427d42b5803a 0xc5e00e84408617 0x10fa192c01d0885) (w 0x74222433d803a 0xe7e00e8a3e870f 0x28e21d7c01d0f15 0x743534433803a)) (q (w 0x10fe00e87488873 0x31ba220c01d10a1 0x745334443803a 0x129e00e86fa888b) (w 0x34ea25cc01d1921 0x7400b44d3803a 0x13b600e8a78802f 0x33c21c2c01d0709))) (q (q (w 0x7452344f5803a 0x13e600e875489ef 0x2a9227dc01d1499 0x7463c4535803a) (w 0x154e00e8b308a6f 0x2f520c1c01d0305 0x746d84573803a 0x15fe00e8cf68aeb)) (q (w 0x338a2c3c01d0e29 0x74131458b803a 0x163600e8b4a84c7 0x1dba2d1c01d0f35) (w 0x743f445a9803a 0x170e00e8b8a8b5f 0x3a0a088c01d0221 0x741e645cd803a)))) (q (q (q (w 0x175e00e8d30879b 0x5f22f7c01d16e1 0x7405b417d803a 0x2f600e80bc816f) (w 0x14a2a8c01d0aa1 0x7418c4053803a 0xc660dd8a20803b 0x21a2314c3f70ccd)) (q (w 0x9404a417182e2 0x190616987d6812b 0x2f4c29c8ca704f2 0x13a419c86b705aa) (w 0x8ec144820b1b96 0x13a419c85a70a72 0xb545e9820b1b96 0x329c13386408c8b))) (q (q (w 0x1adc16a8bd30a72 0x82c6e584e90672 0x190637b8645002e 0x2772322c06502b5) (w 0x19044c38daf02f6 0x5d44ee464185aa 0xfdc10285348ca7 0x62e0c589dc8ccf)) (q (w 0xdc472e83750fad 0x6240c0887d118a 0x82c0c5898713ba 0x62e320889f05aa) (w 0x82e1908d2f0d6d 0x282c127832b0421 0x3e40e68be305fa 0x2141924211800a))))) (q (q (q (q (w 0xb241bb8b628c83 0x15e417e846b05ba 0x1ba4088801701ea 0x255419386f713ba) (w 0x5d444f469b8316 0x85c31189dd0d36 0x1a6e0c58955130e 0x1a6c34ec61d16ad)) (q (w 0x27743748111002e 0x62c4aa89870dee 0x44430e80168d37 0x261c37b89dd0dd2) (w 0x227a34fc18b12aa 0x1a7c5ab84e90ca6 0xd1c5b1465391d2 0x44400b837706ca))) (q (q (w 0x27740c589550dd2 0x187c69c43478dee 0x44400b83471ade 0xc9c37b89dd0dd2) (w 0x62c4aa8d0f042e 0x1ba408880170c3a 0x62c4aa86f713ba 0x85c0d5869a842f)) (q (w 0x5c34e898711d2 0x1bdc4ee86e90222 0x194c0c58955130e 0x1ba40be8986842f) (w 0x85c1a3c18b12aa 0x9d456a8346842f 0x44400b821713f6 0x255437b86e9130e)))) (q (q (q (w 0x36520c5c9dd0316 0x5ec47442178282 0x62e0c589dd068f 0x194e002890f0525) (w 0x2d8a34dc27f1cdd 0x1a761d08335065e 0x1a7e0ad8a130239 0x23141ba869b0d39)) (q (w 0x5e40b7889f10fa 0xd1c4c388e902ea 0x45450980ac868f 0x1a7608f81668d37) (w 0x1a9e0b3873f087d 0x16fa37dc42d17fd 0x10fc2198789107a 0x2dd22dfc7030492))) (q (q (w 0x2b7c22147158112 0x56c08680ac8e43 0xd1c4ee472580da 0x1cc610284b8868f) (w 0x1cf61cb825d142d 0x2e944be836b1461 0x23cc44781c30596 0x2cec0e6819b03d6)) (q (w 0x66e124895b0e9a 0xd723a2c08b14b1 0x85a3a3c2a70182 0x9bc0b84749974e) (w 0x5c23aacb3b11aa 0x8643aa824f010e 0x3e407a88fb111e 0x70c4bc81eb05fa)))))) (q (q (q (q (q (w 0x2cec46a824912b6 0x2e7c4c241718e9a 0x262c45881230c26 0x1d3446a81b51b2a) (w 0x2cec124895b0432 0x1da61b48ce48eab 0x256c3aa813d02d9 0x1304602416d8492)) (q (w 0x142c51e840d0dc2 0x93c4c2805d010e 0x262c033861d0c26 0x85c1ae81b505e6) (w 0x3d40b6897b028a 0x235437b86f30dda 0x86421b81710e9a 0x25e459d824912b6))) (q (q (w 0xd9c1b58ba4842f 0x2ee2206c24912b6 0x31143e18bc50232 0x9243b4895a8233) (w 0x464679897a8eab 0x103445887551316 0x5c446a82170516 0x2cec124895b0432)) (q (w 0x4642ab8baa8233 0x2cec5f489871676 0x11f46f389788233 0x19343e0830a842f) (w 0x260c2ab83f7042e 0x47c0a2897b0c32 0x260421b86f70de6 0x46417c828b08d6)))) (q (q (q (w 0x2cec124895b130e 0x1e8c622440d8e9a 0x235437b86f3042e 0x11ac4c08557086e) (w 0xbf210bc74d1676 0x2edc11a8063049a 0x5c43a6821905f2 0x93659d824912b6)) (q (w 0x9341f88c4d1771 0x155c4c5881d178a 0x5c40da86191306 0x11ac4c0824912b6) (w 0x9364c3874d1676 0x15143098d5d049d 0x197c3308de71312 0x934326864908fa))) (q (q (w 0x260c2ab821712f6 0x262c45880670c32 0x1bcc20681b51b2a 0x260400484370dee) (w 0x46417c828b08d6 0x1d3459d8219130e 0x466124895b02e2 0x37d210bc4ad12f1)) (q (w 0x16f40b6856101ea 0xd740a2897b0012 0x2cec10c874d0552 0x73c5f4824912b6) (w 0x464154880105f2 0x1d3459d824912b6 0x7ac4bc411982e2 0x9244ad81cd11f6))))) (q (q (q (q (w 0x5c608c874d1676 0x256c0f580f911f5 0x4643a689790492 0x4640b882fc8233) (w 0x4661cb81490e9a 0x1d3417f819b12f1 0xd041ab81e682e3 0x2cec08c88f3053a)) (q (w 0x9244ad874d02e2 0x7ae11880068337 0x67c0cd832b0422 0x5c4154829d054e) (w 0x256c59d874d0232 0x25f20cdc9790492 0x464479888f0312 0x66c045821190d2))) (q (q (w 0x256c0b882a7033e 0x5c63a68b3b0492 0x5c459d80870421 0xbb4033824e8337) (w 0x5143a481b506ba 0xb2c0cd81e70e9a 0x46459d81710432 0x85a033c24912b6)) (q (w 0x187400480031836 0x256c0b882190e9a 0x19c59d861f0492 0x1d545cf898a8423) (w 0x84408f813d1162 0x5244c2806712f6 0x66c0f383970c26 0x256c0b882190232)))) (q (q (q (w 0x2cec5f48b3b0492 0xd7402c88fa80cf 0xbbc124895b0e8e 0x5c608c874d00ce) (w 0x5140f3816d12f5 0x23ec10c835d02e2 0x9244ad841f01f2 0x19c17782f111e6)) (q (w 0xe5c0a481190e9a 0x25e459d86191306 0x4663d2831680cf 0x52622886170a01) (w 0x5b60998123197d 0x5c611882350159 0x66e5d2870f1b41 0xfcc4ed870d12f9))) (q (q (w 0x261c0f0894283cf 0x25fc4ba89811306 0x27740f0894c8423 0x27544c989d713b2) (w 0x784387821083c3 0x84630881e683c3 0x2adc1b4836d0335 0x2602126c5b1042f)) (q (w 0x260a153c9d70e1e 0x250a176c9d90e1e 0x261a178c94d0e1e 0x66a17fc9dd0e1e) (w 0x7860f0832b0642 0x1692190cbeb1045 0x59409487fd0f8a 0x18fc38788b112ee)))))))) (q (q (q (q (q (q (q (w 0x1b9c5f580490a62 0x2ae45928211156e 0x12617682050a1e 0x8444bb870f1349) (w 0x2c94272882282cb 0x66c1958a8a8683 0x2c3c32a82c30196 0xc040f08b25156e)) (q (w 0x188c59286950d6a 0x5c3d8860d0c1e 0x2ad437681e70c26 0x2c94585821683c3) (w 0xd7611881e0842f 0x1b94623863303c1 0x7860f38ab715ba 0x208c5f58049105d))) (q (q (w 0xa9c5928ab703c2 0x184c00b860d0c1e 0x78655a86ed03ce 0x18ec145846105e1) (w 0xbfc2fe8d3f0ef2 0x19cc35586af0772 0x2ad40f0865f0cfa 0x183c1538b25156e)) (q (w 0x184c00b860d05da 0x7861a086ed03ce 0x7860f08159156d 0x85e0f38637042d) (w 0x79c592824d0c75 0x2ad40248822849b 0x1b9412683b90a52 0x2c9431d86ab07d2)))) (q (q (q (w 0x5c306860f054e 0x308c37681e70c26 0x12655b81e10bba 0x79c31b821706b9) (w 0x6ec14b8818842f 0x93637686e90dce 0x81412685d105e1 0x9443768017156a)) (q (w 0xd0615382ff0aae 0x1f43f2870f10e5 0x20843b0824306bb 0x1b9c145878f0c92) (w 0x79c10886ed0dd2 0x2eba1b4c25102ca 0x2ae423e882309ca 0x173c681864707e2))) (q (q (w 0x9043ac8bd116fe 0xda423082f10376 0x5c0b286e90dce 0x197c12886ed0c26) (w 0xbfc2ab86af0cfe 0x2adc02482170ce6 0xbb430782a7164a 0xc821b4c1e70c1a)) (q (w 0x192414783030836 0x188c36986e90dce 0x65415382ff0aae 0xbc4376801703fe) (w 0xda41b6819b03b2 0x197c33986af0682 0x183c309860d05da 0x12410b867f03ce))))) (q (q (q (q (w 0x78655b8b2503c2 0x20843b0835d0489 0x6ec0cd828303c2 0x59410882f106da) (w 0x9443768017054e 0x19fc33986af0682 0x85c32f8ab7164a 0x184c30682ed0092)) (q (w 0x5da0b2c1e70c1e 0x1abc0b284610f1e 0x184c02482170cfe 0x79c5928ab70c1e) (w 0x94c27088228093 0x5dc02481e7164a 0x59611483528093 0xbaa0f0c5830ac1))) (q (q (w 0x33ac24c41ff852e 0xec40b9897c8423 0x380a0b9caa11546 0x7e408e811b0056) (w 0xa0c19d8039151a 0x1dd40b985b11246 0x2c940f3804902ee 0xdf43ab819a83cf)) (q (w 0x12455b877502e6 0x2502024c1e7164a 0x5ce6e089690b52 0x129a0cdcdc900cd) (w 0x14642e341e796b6 0x98e28c8262842f 0xa3e04580330155 0xa9e6f98e330025)))) (q (q (q (w 0xc9c4e086fd016d 0xf6414289c30742 0x26d205bcdf30026 0x22dc19a88930302) (w 0xe841b1890305db 0x2dc14283611816 0x9cc15340b79be6 0x4440c080171126)) (q (w 0x22dc4b082490026 0xf644e186ff069a 0x4e4da80b7137a 0xd8c17640b786be) (w 0x2dc481827f0742 0x4e6f9801306c2 0x21bc4da817911b5 0x9408a40138026))) (q (q (w 0x1b423880ac816f 0xbb6069815a854f 0xbc60d581ad050d 0x129a17fc33115d1) (w 0x10cc63e4303978a 0xc8636085df0dfe 0x169a1a0c7ad0889 0xc2a1a6cdef104a)) (q (w 0x1c8436e435d87ee 0x924576894086d3 0x91c6ef874286db 0x1b2c2194397848a) (w 0x1b141b443d98492 0x1afc330853686d3 0x103660e804887e7 0x106e024819b0885)))))) (q (q (q (q (q (w 0xa1a181c3030b9d 0x25f2143c1a7034a 0x3bc009441f9c9e 0x14062488bd28933) (w 0xe1228ccc97087d 0xa5c25c453783f6 0x31441d044b98d22 0x17244cb4545864e)) (q (w 0x16da2c1c3a50752 0xe5403a45a587d2 0x171e0288072872b 0x18ba2e8c0ab015a) (w 0x108c2cd41198232 0x2a3c0bd838e8b37 0xd541a386cb0da6 0x16b62d683ee871f))) (q (q (w 0x44c08b83eb17d9 0x137c1b289ce8c67 0xe1e042838689bf 0xd1c36484df143d) (w 0x27845a189b089bf 0x1ed40bd8abe8c6f 0xd942a2463f91f6 0x191c04381768c8f)) (q (w 0xed41f48b828cfb 0xa74154884b0b6e 0x19fe5b2864887d3 0x24ea355c45d0b15) (w 0x3e400945fb8bf6 0x5d444c40f99d3a 0x275a357c8e313ae 0x1bc47646c99692)))) (q (q (q (w 0x1be47288d911ce 0x6d2379c4230df5 0x1e0c0bb41b58352 0x11c431d46fb8506) (w 0x4245fb803f0bfa 0x1ad437d81f907d6 0x6d446685b11246 0x3e400182f3053a)) (q (w 0x4f46ca403f85de 0x6d42fd8774836b 0x212c2d888cd0426 0xaa414e803f069a) (w 0xfe07c82ef0c26 0x124222838900cd 0xd36258849e836b 0x187412781f107d1))) (q (q (w 0xa74154884b0cfa 0x86401f82f305de 0x66c00b815901f2 0xd3435b43898c8e) (w 0x102c5ff43e98c02 0x4dc2a2877487d7 0x1884379847488e3 0x7c40bb8065015a)) (q (w 0x212c2da85ab03ee 0x11c41b1836f1b2a 0x8ec1ab8359053a 0xbbc07c803f0712) (w 0x1fb446f403f8552 0x5dc09e864486b3 0x7c405243898eea 0x4f46ca806503ee))))) (q (q (q (q (w 0x276a238c77502ee 0x11c21f6c3ed1ae6 0xaa442581770112 0xfc07c82ef053a) (w 0xfe323815906ae 0x2b5207cc2730741 0x11c6a0415984ce 0x9e41d0404783ca)) (q (w 0xbbe5d88896853b 0x74a238c6d11389 0x156a0e9cacd0ba6 0x23b2199c3330f06) (w 0xe5435345458e02 0xb5430f835a8ba7 0xd6c576892486b7 0xdb412482d50726))) (q (q (w 0x30c1848b6e86b7 0x17ee30f895e86db 0x66c1ad86ed02f9 0xd6e0cd835b0c8e) (w 0x9241ad85fb1665 0x187c14989a086b7 0x35a423581cd1a4e 0x5f419382fd05f2)) (q (w 0x5660ac817c839b 0x70c6ae82d311fd 0x5660ac817d064e 0xe840be836d1b85) (w 0x7340be832702b2 0x31a41d041598c3e 0xac0be83270c36 0xe841188d4c839b)))) (q (q (q (w 0x2164734436d9956 0xc9c1d0827f04f2 0x95c2a0446b9b86 0x11ac0be425792ca) (w 0x278424e88608a83 0x370c145811104ae 0x197c0be86171406 0x39a40f886b51b1e)) (q (w 0x7342a083a10512 0x73600b817d064e 0x79412bc2311199 0xbe417e82c50742) (w 0x7360e6817d064e 0x15061d081e50511 0xe8465582c504ad 0x47c0ad4257864e))) (q (q (w 0x4440e689a48bf7 0x5661ad8159002e 0x1bfc4d8837306d9 0x11820e6c3271356) (w 0xc9c07c83a10c36 0x370c17c802b039a 0x204a015c159064e 0xdcc1bb8c2b0e0a)) (q (w 0xaa07cc2e11956 0xae0ac80f904ae 0xc8c01581c30a81 0x35046598d8e81f3) (w 0x6fc19181ab01f2 0x3e60ac8b2302b2 0xa220e6cb2302b1 0x73419380f90056))))))) (q (q (q (q (q (q (w 0xddc1b988fe8057 0x3e4015861f039b 0xbfc1388dc28057 0x6fa07cc2a11bfe) (w 0x2482015c1590056 0x184401541598dfa 0x9c667e817c84af 0xa26439870710fd)) (q (w 0xa861bb837307a9 0xc8e0be8783153e 0x95c0158a9f0399 0x5f437e89ae839b) (w 0xfd413d88fe88c3 0x11841938a9f0742 0x95c01581cd1362 0x5f41b282e08057))) (q (q (w 0x162465b41cd8056 0xfe01f82fc84af 0x732170c3271b86 0xaa0e6c02b0c8e) (w 0x56472a44618c8e 0xdcc33d415986be 0x5f454f836102b2 0xae23081cd0056)) (q (w 0xbda0acc0271ce5 0x12c231403f807e 0x17c41b788c106ca 0x12e1a386c713ea) (w 0xfe0e3832b007d 0x7364ad86cf1305 0x259217bc7f10ee9 0x734486817b0d9e)))) (q (q (q (w 0x22bc36788c0839b 0x11860b78e128657 0x384a231c3791405 0x11841958463039a) (w 0xdbc09b41cd8b32 0x5a47174137839a 0x23045b683351136 0xd8c57784aa8657)) (q (w 0x1184360832a88c3 0xd8c1b0835f026e 0x5ac717432b839a 0x23045b6827f10f2) (w 0x5ac4764461826e 0x2324490827f1102 0xcac1d084610d82 0x4dc1af836106c6))) (q (q (w 0x5ec4f041cd839a 0x73409b898b1c5e 0x4dc4868e2e8657 0x4de0e6832b0d82) (w 0x1220e6c6730ca9 0x1b14354432b8666 0x118637487fa8667 0x17ca231c39314c1)) (q (w 0x1c1c05e44ab8492 0x15063668d02817b 0x11aa20ec3b30839 0x101c10e446b8c8e) (w 0x162634585cc843b 0x1caa112c6cb0449 0xed401a45cd8dfe 0x17c61248666806b))))) (q (q (q (q (w 0x1322106c1950419 0x1a4c18c45f38196 0xfce34483f28633 0xf321b4c24906d1) (w 0x1c1400e43cd8dfe 0x199e1da87b2803b 0x85a2ebc70b0bad 0x1ba452742178d86)) (q (w 0x5fe384817e8cf7 0x2cf22dfc6c50b7d 0x1a5405e467d8d16 0x16263828588817b) (w 0x17ca353c3930eb9 0x1a4c6da45f38186 0xfce37e83f28d53 0x199a1b4c70306d1))) (q (q (w 0x1b0c4cd447388e6 0x3de07b86528ccf 0x1a0bfc69302fd 0x2782329c335065e) (w 0xa7c4c146718ce2 0x265c367895c853f 0x1b365d488d08d8f 0x5f4591832304e1)) (q (w 0x8d411b8e1a82fb 0x9c63938166846b 0x6ac0be8327008d 0x16ac6c7834a808f) (w 0x5f2191c17d064e 0xc8c023434b9d1e 0xe841b9834b008f 0x95e1f082568647)))) (q (q (q (w 0x6fc0be83270645 0x5f41938647081a 0xf8656a817c8647 0xd2a206c64702f9) (w 0xf84023837306ee 0x133c4da404786ca 0xbc32882f30b57 0x6b40d48c851952)) (q (w 0xc8c02388ab0222 0xbe0be832717e2 0xc9c654885905b9 0xbc6b5804702fa) (w 0x21b2017c17d064e 0xbf406880f108d6 0x5f4193802f1b86 0xb442358872805f))) (q (q (w 0xb844b2861513b2 0x27844ed817d0056 0x11c19188ab0222 0x95c2d542d1805e) (w 0x44417982ab0706 0x1cbc02383231156 0xdb212bc17d064e 0xc9c0b488bb06e2)) (q (w 0x225c46f886d02fa 0x2afc12b82f901da 0x44401782d103a2 0xc8c0be83271156) (w 0x1ad2076c619005f 0xb5c164820b0b4a 0x187402383271c7e 0x5f41708dc3005e)))))) (q (q (q (q (q (w 0x3b45b4822282d3 0x3e417083271ab2 0x5f4017861d02d2 0x370c17e80c30fc2) (w 0x2b02076c17d064e 0x3e41a5837506c2 0x70c023817d064e 0x3e6017861d01da)) (q (w 0x11c07c82d31909 0x5f430e832717e2 0x2592017c02f01da 0x31a2076c9e10d8a) (w 0x26d207cc0030496 0x15dc088886d09d2 0xc245b7834b1156 0x8c407c8dc308d6))) (q (q (w 0xc8c0be83270742 0x5f207cc02f0012 0x1854335416988d6 0x276c4f081691412) (w 0xac21b88ab0222 0xb8407c80470646 0x5a607c861d02fa 0x924042812104e1)) (q (w 0x22ec6a880dd11be 0x2400181c91aca 0xc8c0888965005e 0x6c407c81cf1156) (w 0x3594560802b02d2 0xbc00480030392 0x3e40b4817d064e 0x5f41938c09008e)))) (q (q (q (w 0xfd41a5402b881a 0x5f41f0827b0502 0x108c209402b8056 0x11e0158176805f) (w 0x237a07cccd905dd 0xac6c4411199b2 0x38c1d741698336 0x237c44b89df0622)) (q (w 0x23b4712873482fb 0x1a3418884388387 0x73e099835c8393 0x5f64a68b0902f9) (w 0x2b20e8c1e5101d 0xfbc52f420b80d6 0x92e02c814a8447 0x274a12bc05d0831))) (q (q (w 0x151446f42719a5a 0x27fc13886368593 0x289447742719362 0x29dc59189db13be) (w 0xb5e36688ea85a3 0xb764718d8111d5 0x66e0cd802b1735 0xb864a0869312d1)) (q (w 0xc5a177c237184d 0x3162179c5c90bfe 0x28cc3b142f981de 0xc8e6e388de8613) (w 0x332193c81711d5 0x242c28640cd81de 0xdc45bb434b8a16 0xdb6207860486bb))))) (q (q (q (q (w 0x2ffa1c1c38f1c89 0x186420385f719ce 0x17dc5ff8c3100be 0x12c26f84071c8a) (w 0xf862758c6c871f 0xfd645186c51119 0x10364c2845d12ed 0x33ea209c4110909)) (q (w 0xdd4490446b82de 0x219c3628880890b 0x3040d0865c8a8b 0x1044264850901a2) (w 0x68632d84911926 0x15de45786c51191 0x169665e8a891015 0x12dc1ef8b9514ed))) (q (q (w 0x6842038a3317d6 0xd4414583fd0ac2 0x142428e8061023e 0x36122d5c4910cb6) (w 0x2e540cf8a7717d6 0x36e461d84110186 0xa2c1a8811f17c2 0x197c32a86590ac2)) (q (w 0x12442d5850f0db6 0x2b7c55886e90d8a 0x16ae2ca88e2833f 0x17fe134826f1711) (w 0x3402302cadf0835 0xc5a31bc0f5065a 0x177c59f464787ee 0x46c16681148cd7)))) (q (q (q (w 0x48c6d488ae859b 0x2aa091cd0512c6 0xf42e845c78b8e 0x19cc61b403d84fe) (w 0x1bce10285ae8ba3 0x18ba37dc05d0869 0x2f8400a45658aca 0x1bfe0028c028dfb)) (q (w 0x2bf42e882cb0099 0xaac0608ada809b 0xaae2af87c88183 0x174624584e30991) (w 0x118a381cca50d6d 0x3cc47d4709840a 0x1d4c107470d81de 0x89c098812d0266))) (q (q (w 0x4b635385a90ba6 0x250c0998c1912b5 0x23e44ba812d02ce 0x19c024843f0e7e) (w 0x25f43a288d4825b 0x1b0c0ae812c8263 0x16f403b897b02da 0x5c01288d50022)) (q (w 0x250c349813100ce 0x9c30a898102b2 0x1b0c28a80da82db 0x5b43ba836f1316) (w 0x1240ac89430d26 0x342423e897b1302 0x25e4033861512fa 0xc941de83f882b3))))))))) (q (q (q (q (q (q (q (q (w 0x1eb42a785110616 0x4b406d80b30f7e 0x28642b98443088a 0x19c024877f09d2) (w 0x25f44c088f912fe 0x256c23288d50266 0x16f403b897702b2 0x94266897b0022)) (q (w 0x18544bc8d0908fa 0x4c400b80270052 0x2340bb401180ce 0x124468440118022) (w 0x136177804c80cf 0x2ce2b982e30b5d 0x25e2020c1f70081 0xac3bf412d8056))) (q (q (w 0x5660f386308263 0x56400e88111449 0x2874265804904b6 0x5b618f8aca803b) (w 0x25920f3c61f002d 0x185c09b41f788e2 0x7de1e181f685df 0x12438387011bf1)) (q (w 0xf0e0158774863f 0xc4e18983150691 0x17b42d082b90719 0x167c28f86d90bbe) (w 0x22f427d86a303c6 0x146c33088b3114e 0x2d94219883d1056 0x1afc34487050882)))) (q (q (q (w 0xac6f188ac83c7 0xc4c36c88b10bda 0x20f40f184d71bc2 0x22cc45388bd0866) (w 0x198435f86890e0a 0xe7c46341e38a36 0x22ec46381e30a9a 0x78c0c188c683c7)) (q (w 0x118c03f8dda83c7 0x6ba15cc2051a86 0x68c3a5807f0d4e 0xae412a82590e5a) (w 0x239a03fc2051ba6 0x19620d1c8ed09ea 0x238a0d7cb73169a 0x20ea15cc69302de))) (q (q (w 0x124440284e50f62 0x1a4c15c89d68627 0x67e0cf87ce862b 0xd0c1898315117d) (w 0x4c3078a770d26 0xc4e348818b05aa 0x4c18986110029 0x76a189c6910316)) (q (w 0xfdc15681db9556 0x124432f826b0a2a 0x170441d870308fa 0x1344f8860d0f62) (w 0xd0c348818b0dde 0x4c4eb8611134e 0x183c16a8a770626 0x30c37f43138d26))))) (q (q (q (q (w 0x22fa18ac2070cba 0xd260c488430756 0x210c0c0867b117d 0xc4c2748e510312) (w 0xb5453b801313ae 0x13520c4c6930c1e 0x275a189c3b509c2 0x67c15a438d82f2)) (q (w 0x101c4f8865b0a1e 0x1ba42688beb02c2 0x19dc34989a708ba 0x124418a85610312) (w 0x1a440c5834314ee 0x1aba0cfc2d50026 0x14ec20987cb01de 0x326c69c83b31636))) (q (q (w 0x67c6178d850342 0x29dc1a183150ac2 0x62c16a80130922 0x67e34989d70d22) (w 0x686248831d1075 0x196c40282b9117d 0x6842728beb0806 0x4c53b8343033e)) (q (w 0x275c348818b05aa 0xc743cc419f8d26 0x4c53b819f0626 0x67e348818b05aa) (w 0x145447181db100d 0x1344f8826b13ae 0x1a4c009819f002a 0x29dc348818b0cbe)))) (q (q (q (w 0xf8440841a185aa 0x326c69c83b30d5e 0x29dc00981a108fa 0x68634982d513ae) (w 0x39444c0833915c5 0x1a4c45f8181030e 0x61e16a8a770026 0x20446ff8c370a95)) (q (w 0x62c4eb81a1030e 0x1a4c16a8a770d22 0x275c0c08348830f 0x29dc2748e510d26) (w 0x61c0c0c2d50026 0x68618e8702830f 0x19cc0c383430302 0xb5453b86910316))) (q (q (w 0xae6349881083b7 0xd0c34881a10315 0x6040c382d514ee 0xae419c86ae8317) (w 0xb544eb8a770d76 0x185c2e041a18d26 0x62433b82b98bbe 0x1a4c0ed89f1030e)) (q (w 0x16741d0431385aa 0xc4c36b884516b6 0x62433b86ef0dd2 0x68435685930cbe) (w 0x9ac28a818b14ee 0x76c4f882d5033e 0x96c0f3419f8d26 0x19dc37786f70e9e)))))) (q (q (q (q (q (w 0x260415c82d514ee 0x61c0c48677033e 0x1ab434981db13e2 0x62c16a8a770342) (w 0x6060c0869313ae 0x61e1b883750019 0x6540cc85411221 0x6662968d868317)) (q (w 0x67e015861d124d 0x14720d0c13302cd 0xd1c32f81db8922 0x1a24330832084d7) (w 0xc4e1a08bfa8573 0xc56352839b0c61 0xc7619e854f0455 0x16321a0ccd1112d))) (q (q (w 0xa5403f4349840a 0x1d845e28297051a 0x1fe21f84a70692 0x22721d5c3fd068d) (w 0x1c1c38588a10f06 0x12dc1fd8c9e87c3 0x397460986810916 0xac1ba837114d6)) (q (w 0xfee1a0888f06f2 0x2d341b88e5d14d5 0xd0444783fb06ea 0xa5c0e085c287f7) (w 0x14ac3c98da28383 0xd1c24881db0cb2 0xc0421f81c10e52 0xd8c446888518fe)))) (q (q (q (w 0x29ac72e88a10d1a 0xac445837106ea 0xfd4535827f0742 0xfec1b1837506e2) (w 0x223c1bc88a30e02 0x336443688970682 0xf8445141c1912e 0x336444b41db8e02)) (q (w 0xfd672e8e9287c3 0x228c0f4c1e9068d 0x221409983790b86 0x70444a86d10886) (w 0xf841fa88a10d1a 0x31fc44b81db1116 0x7061a0888f0056 0xd064a9870b1299))) (q (q (w 0x277a0edc1db112d 0xf86475887f02f2 0xfd64e6870b1389 0x1e0c715870b09e1) (w 0xc7a0e9c55303a6 0x35d218fc9d90e16 0x1240e989650e02 0x74e18f82050476)) (q (w 0xfee6d087011241 0xd843c18d9d06be 0xd9467e43fd8092 0x6fa1fec04907fa) (w 0x1240e983fd06ca 0x275c38089f083a7 0x2204380887287fb 0x2f5c26c834688cb))))) (q (q (q (q (w 0x11c61fd847d0776 0x1324266865f0ac2 0x183c2c985b11632 0x2a342748ae306c2) (w 0x12437388a30672 0xff225bccfd0c46 0x133432f856108e2 0x183c2c985b10992)) (q (w 0x2a342748ae306c2 0x12dc38088970672 0x11c602486e719fa 0x1aa20edc1db0091) (w 0x256225bc4631446 0x124015894d0e02 0xcae308832a8997 0x1243c18b21010a))) (q (q (w 0x214308855a89ab 0x25c226ac4d50592 0x2e3226cc9650e0e 0x2fc07c8b77066a) (w 0x2dcc1ea8b210186 0xd941bc83770f06 0x2fe16280490056 0x12ac0dd860f07f9)) (q (w 0x1c044b943d58996 0x11c400944ab92ca 0xff418c80dd01c6 0xc7c14581d30c1e) (w 0xf5425543198996 0x135405f82c90632 0x2af205fc31f0516 0x19cc0e68561024a)))) (q (q (q (w 0xddc5b982b10196 0xac59181bf06ca 0x2fe05f82c50092 0x2a9c2318ced0f01) (w 0xd3c3be877b158e 0x6ec02486e7052e 0x232438088ba824b 0x3e40ba8a54839b)) (q (w 0xb240ed8cfd0092 0xdc40b581cc8563 0xa0414283fb08ca 0xce41d080490462) (w 0x12467e82c90562 0x73632e834682d7 0x1bd2150c2a10091 0x47c00983f117c2))) (q (q (w 0x1eb41a983170c8e 0x91c3ac875f1562 0x114c129828900fa 0x2c9c0dd86ed0dce) (w 0x7d2123c0490056 0x2bc4123863b0b66 0x2d442b08281017e 0xc7c1b284d90c1e)) (q (w 0x5ac3c181d30656 0x49459342478092 0xd1a144c0490056 0x183c5a88289048e) (w 0x1e0c0e9836509b2 0x195a123c04902d6 0x5ac12380bf0dbe 0x2d42144c56f0ac2))))))) (q (q (q (q (q (q (w 0x1e0c14482b18c1e 0xac2144c16b0092 0x1df45e285cb0aae 0xd9426c8297069e) (w 0xac3c18b270dce 0x177414483470092 0x5ac18f81d3048e 0x5ac02487830542)) (q (w 0x25b4385896482d7 0x230c38588ba848f 0xa860b581be8513 0x1df45638c090485) (w 0x2c3c0f08d8e8563 0x30ac3858da083c3 0xa5c158834e8593 0xb2419b81e1068e))) (q (q (w 0x1bb43738341048e 0x5ac05f81d30056 0xa841b9837706ca 0x7860b58b230092) (w 0xb22150c16b1645 0x6fc02483771cba 0x322c1bb82c88563 0x172a18cc1bf0092)) (q (w 0x1b2425b8bd10c4a 0x2c3c23183470eb2 0x269430d856113ae 0x1c2c504887300fa) (w 0x2fc0e9823b0dce 0xac1a0831f03c2 0x1240df83730562 0xc6211dc16b0542)))) (q (q (q (w 0xa8402481bf06e6 0xd944b6432b82d6 0x114441f865f049a 0x16041f885dd0776) (w 0x2f445f285cf0b96 0x12dc3ac875b0b26 0x155c19582510482 0x13c4f58b0f068e)) (q (w 0x1f44d5861b0ac2 0xdcc158823b10f6 0xa8418f8341037e 0x1ba437381e100ee) (w 0x74c024802b0dda 0x27aa03ec16b017e 0xd4205fc9d70e16 0x183403e416b8522))) (q (q (w 0x786140848683a7 0xb2211dcb2f022d 0xdcc024424d8662 0xac604281a08543) (w 0xc7e0e981ad0631 0x93602483370499 0x1240e9831f0742 0xcae00a8c26863f)) (q (w 0x1f4c35d81f10591 0x17dc1268beb07ab 0x74c0df807d0bf2 0x9341ea81be87f7) (w 0x1dec2b3867e87ab 0x80c07280e1060a 0x2c342e2835103fa 0x91c0948297024a))))) (q (q (q (q (w 0x1b9c1bc83650512 0xd040dd81bf0dd2 0x197c024802b03a6 0x76c0ec81f10d6a) (w 0xf5415084e90592 0xddc0e981bf049a 0xc7c1fd832b068e 0x12430b8615017e)) (q (w 0x74c1fa807d037e 0x38610e8c30817f 0x158a072cbeb0cdd 0xecc2fb80e10412) (w 0xdcc12682c901ca 0x74c0df804906ee 0x4c05f807d0c2a 0x1f40e98b2280fb))) (q (q (w 0x9d413682c880fb 0xddc376807d002e 0x2c8a05fc04906e6 0x1bb403e80170c26) (w 0x1e0c05f831881c3 0x6fc024837301c2 0x1bb403e80170c26 0x310c36a84f88093)) (q (w 0x5a42538bc50b92 0xd1a03ec04907ee 0x20f432140bf8dfe 0x1b14219857301b6) (w 0xdd407c40e18092 0x26dc5c440e5883e 0x9bc42085fe824b 0x124467412984d2)))) (q (q (q (w 0x5660248158837f 0x31820e9c13306a1 0x201473f41d9810e 0x8fc28c41db881e) (w 0xe4c25c8691052e 0x345c47542098092 0x8fe2488346843b 0xd1a123c657068d)) (q (w 0x19641a3424d8caa 0xa262af834684eb 0x1a12150c63d0d05 0x2a041a342c98c7a) (w 0xc663278346860b 0xaca18fc0490739 0x18f424f42b38c7a 0xe7633983468683))) (q (q (w 0x1a921eac0490d45 0x122c1a343f58092 0xff624a834687f7 0x18ba20fc651068d) (w 0x12431544638092 0x11c602486dc88cb 0x1b62245c0490c59 0x12415a44918092)) (q (w 0x125602486da856b 0xd1a154c2a9068d 0x124318449f8cea 0x12de31e8b048957) (w 0x158a265cbe1068d 0x18f460044d58c7a 0x1386660834689b3 0xeba272cc63068d)))))) (q (q (q (q (q (w 0x30641a343af8092 0x144631e8bc889e3 0x10ca28cc63d1aa9 0x12421c44338092) (w 0x146e56283468873 0x110221fc049087d 0x12422144418092 0x111602484448887)) (q (w 0x310a253c049094d 0x19e41a3451d8092 0x134e02484d28a3f 0x180a29dc63d1931) (w 0x281c1a3454b8c7a 0x5860b083468a9f 0x315a200c63d0801 0x2cac1a3455b8c7a))) (q (q (w 0x113622683468abf 0x17522b1c63d0e31 0x18f45e345678c7a 0x167e31e86e08b3b) (w 0x13da27fc63d09fd 0x12427c44f78092 0x1686587834689f3 0xd1a2d8cbf9068d)) (q (w 0x2f741a345b38ee6 0x17166c283468b83 0xd1a2e5cb93068d 0x1242b94207840e) (w 0x173e6dd83468ae7 0x298a2eacdb9068d 0x18f45ff45ed8092 0x161e02485868bf3)))) (q (q (q (w 0xd1a2ffcafd068d 0x1242c646039bea 0x168e02485a28b1b 0x16a22b4c0490ad1) (w 0x1242d745a98092 0x170e02485c28b5f 0x3912311c63d1ced 0x1242f746258c7a)) (q (w 0x18ae0248d8c8bdf 0x252029c04900a5 0x18f425640958c7a 0xd5631e8354895b) (w 0xe2a2b6c56d068d 0x1f241a3438b8c7a 0x85631e82148c5b 0xd1a00ac015068d))) (q (q (w 0x12435344ef89de 0x18c641d83468c5f 0xd1a20ac415068d 0x123c1a346438cb6) (w 0x5fe0bf8346891f 0x85a06dc04901b5 0x150a10bc3470092 0x18f400d45438c7a)) (q (w 0x193e60d83468037 0x8420b9c04902e5 0x12425c42118c7a 0x46602481188973) (w 0xc0a17fc2ff068d 0x1241ec43038092 0x174e02485d287b3 0x98a1f4c63d07d1))))) (q (q (q (q (w 0xfaa131c3470092 0x18f434343eb8c7a 0x180631e86008ca3 0x12a26fc63d09bd) (w 0x18f41a6404b8c7a 0xd2e31e834a869b 0xd1a1c7c63d071d 0x12439846558dfa)) (q (w 0xb7602482dc8caf 0x5f20e4c0490391 0x18f41c1417d8092 0x104e20983468707) (w 0x1bca2b2c0490ac9 0x124059463d8092 0xaae15583468167 0xd1a0d7c1af068d))) (q (q (w 0x1341a340118022 0x19666178346809b 0xd1a2e8c5d1068d 0x19c1a340c18182) (w 0xc4e024831280cf 0xd2218ac0490629 0x12403f43498092 0x1fe19583468093)) (q (w 0xe5a195c513068d 0x12742b243479152 0x155c2a0451393b6 0x132424684d88a83) (w 0x9bc134800a89b3 0x25ac27b896884d3 0x19765e284a68cb7 0x19be34485951a69)))) (q (q (q (w 0x25ac4b486a91281 0x19d614b83ae8ce7 0x234232bc2970cad 0x20c0b3467782ea) (w 0x2a6c1a284588cf3 0x23421a2c4d30f8a 0x60a22cc8ad18e2 0x139c009467b8a42)) (q (w 0x250c1bc88ac8cff 0x23444a680b102de 0x25340bc88d08d03 0x250c5dd8bc08d07) (w 0x9d2058c4590162 0x8c41bf4459818e 0x1a1e165833e8d0b 0x2c6058868310c9))) (q (q (w 0x4662ef83f70231 0x18ea341c28b04e9 0x19dc445463b8bba 0x5233bc94d0162) (w 0x361a10aca75042a 0xec2dc4407880e 0x8c40d4823502e2 0xddc1be877482e3)) (q (w 0x16e603c85a8846b 0x349401d83090025 0x1a8e298877f02ee 0x32105c27d0415) (w 0x9f6319832f066a 0xee2319c3790d45 0x1a8e1428253137e 0xecc2fe842b03e9)))))))) (q (q (q (q (q (q (q (w 0x9f20fac2850f06 0x35635180d50932 0x2ddc0fa807301f2 0x18cc3ba82350012) (w 0x237c06a8cd884fb 0x8d40fa807304fa 0x24319877516ee 0x194c019811c81ab)) (q (w 0xcbc19a800a84fb 0x4741b981468933 0x12ec13e87b50932 0xec2e34147896a) (w 0x51c12983b90d46 0xa1406a88df19b2 0x1dd411a8b7703ea 0x9f624c83a0828f))) (q (q (w 0x12d655f816f0fb9 0x1a8c5df802518cd 0x9f403984b50066 0x7d411a814701f2) (w 0x3543ba8b77050a 0x2afc0bc800e80e7 0x7d61bc8072828f 0x9466484e712f1)) (q (w 0x2ac0aa80651062 0xec03980d5166e 0x8d60bd81770efe 0x394a13ec67f0efd) (w 0x82c0bd82350506 0x1cc0bb877f0076 0x3684165818c846b 0x1cc01d820b0506)))) (q (q (q (w 0x4540128abe8977 0x2cdc055815500ca 0x8d43bf803b0976 0x3541dc817704a6) (w 0x7d4039852f0a62 0x7d43bf83b90cfe 0x7d603985310a5e 0x14bc298827d0771)) (q (w 0x2dc04d423580e6 0x55403284791942 0x331205bc0ad0156 0xec11a80b706f6) (w 0x3540bb877f04a6 0x14bc29881f50772 0x1ce039837900e6 0x174a05bc6170029))) (q (q (w 0xde43bf40d58412 0x4420fac0f902ab 0x2712088c1f502aa 0x3520aac8b902de) (w 0xdcc6d040d58d22 0x6cc12c824483eb 0x8d60b182df0e5a 0x9664b281210b85)) (q (w 0xd94015868102de 0x15645fa864884fb 0x1f7c1a7858703fa 0x4ac0dd81b90e36) (w 0x3541d782eb025e 0x10fc3948771052e 0x1b2c348844116ca 0x4ac0ae85c28257))))) (q (q (q (q (w 0x4be13e87a08257 0x9f61bb80b91ad9 0x17e405d8a570079 0xcd401c85250a52) (w 0x2e2446e81fb11ca 0xdcc3ea834f0b0e 0x234c1aa83770dc6 0x5c21f872906ca)) (q (w 0xd54469829704fa 0x1a441ca8365025e 0x4443ba802b0d02 0x4414f403d96ee) (w 0x30c2ea401189be 0x2ee22683ab0c5a 0x253a061c65f0d05 0x2d9422041118c36))) (q (q (w 0xbac3b8843e825f 0xde01b811284fb 0xa7e21f8789063d 0xd564998adf0885) (w 0x16e21d5c7ab094d 0x1a746cf444d84ba 0x18fa25dc07701ba 0x4c2292c1770112)) (q (w 0x14be46d813181ea 0x14c60448a5d08a1 0x5ec3bf80f1157d 0x14bc01580c5025a) (w 0x11b406f40f18262 0x4fc292817708a2 0xc015840f0786 0x14c00e897c825b)))) (q (q (q (w 0x186c391845314e2 0x18400b861108a2 0x5dc032815b0c3e 0xbbc21b835b0a4a) (w 0x14be01587750006 0x156602b806102b5 0xed425984b10a5d 0x4b45968ba10936)) (q (w 0x3c6062813101e2 0x3c607884c50025 0x219443b86a910f1 0x8840d682b2825b) (w 0x2dda098c6511226 0x119c46f407180e2 0x239442e88e70346 0x24c0d087428347))) (q (q (w 0x6b60a387b48343 0x20c432685670de1 0x2b4c55f87cb0aae 0x9425d8829033a) (w 0x253c02580c508fa 0x1f2c226800e833b 0x3e3da8ad30fb6 0x3c110c0f310d9)) (q (w 0x187c52e800f802e 0x2b845b2819d08a2 0x186c4a784450882 0x3c4062843706b6) (w 0x184430b823f0096 0x67600984c50912 0x6ec475859311e1 0x238c5ce81590aae)))))) (q (q (q (q (q (w 0x237c4738a430126 0x12c46888e510ba 0x13e461a887e8567 0x4b42ab866f0b26) (w 0x11045f2844d10f2 0x276a233c1bb0096 0x119a24dc87b02f2 0x10fc3b881bb1592)) (q (w 0xe3443b44678096 0xe342338676871b 0x10cc40482b30936 0x187c00b861b0222) (w 0xd6c308819d0a62 0x3c423e80dd086e 0x12c24484c50982 0x44630b8013047e))) (q (q (w 0x187c02580c5001d 0x103c30d843706b6 0x8fc07886170222 0x195a007c6110026) (w 0x1f2c47b85571896 0x36da0cec04b1052 0x197c44c86b70622 0xbac32583010376)) (q (w 0x164c339829705ce 0x67401080f307de 0x2f4430f8131002e 0x19dc3b88be516ca) (w 0x297421f84410886 0x37421b835b001e 0x131426080c508fa 0xee428183f10096)))) (q (q (q (w 0x186c4a784890806 0x3c430b8111081e 0x23b2007c013047e 0x197c088c7ed079a) (w 0x23ac1f486b70bfe 0x6ec17483010622 0x3cc30f8885002e 0x130406280dd0f6a)) (q (w 0x10fc3b888df11ca 0x3c446888e30d26 0x185c009800f026e 0x12aa098c43706b6) (w 0x14c422980170126 0x10dc1ad84510c3e 0xde4452419d91ce 0x6741f882ad0a2e))) (q (q (w 0x23ac16e86cd0b2a 0x158446e847d0b42 0x1f14219882b1012 0x1a4c4738111088a) (w 0xd6c47288d111c6 0x6ec0f34111886e 0x4440cec28b05d6 0x1dc446f84c501ba)) (q (w 0x23444718693087e 0xd6c30b800f026e 0x3c44738131086e 0x91a088c01307f6) (w 0x37421b835b033a 0x44432f88d10d26 0x1a4c21f87710ac2 0x4dc07888d111c6))))) (q (q (q (q (w 0x44621b835b0c2e 0x11e400b80930b51 0x10dc1ad80770122 0xc0435c88ea8123) (w 0x1aa4174866f0b26 0xd3430f80170376 0x239c09880910222 0x239426080c501ba)) (q (w 0x11045f2843f0ee2 0x3c446888e30d26 0x185c009800f026e 0x186c308843706b6) (w 0x4462ac87748123 0x144228861108f5 0x1460ad86450ab2 0x59c152820914fd))) (q (q (w 0x19dc028812302aa 0x15c2091c43706b6 0x305439180db0b2a 0x25a44b2867312da) (w 0x184433b820912c6 0x2f94091811f02ce 0x11142208ae10f8a 0x10dc1ad861f002e)) (q (w 0x24409b847d01ba 0xedc062834d0802 0x131428c84af0966 0x186c4a7800f0982) (w 0x48e07886170026 0x155c22082971995 0x4c641487cb11ee 0x10fc05087711c45)))) (q (q (q (w 0x1dfc00b81bb02b6 0x152430f86af01f2 0x19dc038813101e6 0x11f406e843706b6) (w 0x12bc2598091026e 0x105c078861b129e 0x13042628519076e 0x48c0a586170026)) (q (w 0x1dfa038c00f018a 0x28607980f906c6 0x2afc25a83631061 0x4c06280910142) (w 0x4f402840a180e2 0x184449987ee80a3 0x36c61488c1107a 0x1440aa8b5d1a0e))) (q (q (w 0x1f14219838906ca 0x28421b835b088a 0x12bc30d894f00e2 0x3c423e85190966) (w 0x3c09b84c50982 0x14604886170026 0x1c64ff8d750e79 0x217c43c80491101)) (q (w 0x286433886b10ea 0x9744ec814312c9 0x2840bc807900e2 0x5c21f87610936) (w 0x5dc5bb83790c3e 0x10dc1ad845314ba 0x18440488617026e 0x19dc009805107f6))))))) (q (q (w 0xde4050407181e2 0x5c1c6849b089a 0xd6c0bb8b770c3e 0x2641dc4123886e) (w 0x224298840500ae 0x1c430d812300af 0x18440488617026e 0x4c262805107f6)) (q (w 0x19dc062800301f6 0xd8c5bb407181e2 0x297402b409982ee 0x48e0c082e080af) (w 0x26403881318c36 0xc07d867700ae 0xfec26280f1018a 0x38c01300a2))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,120410684907671),(8,8043645185889961730112),(9,214),(10,995415378846400626),(11,11677450286),(13,1044962120431878259),(14,41210936217147719473073217588970373167),(15,102265050898490),(21,1581239),(22,109413756493959),(23,1053962173599563979),(26,1035949424760234190),(27,6789163011584847675527),(30,139103053250675),(31,1121499123834757255),(32,128102769434758),(33,1040449725315375251),(35,1499280),(36,11419342047736844119066773673977670690109711990815),(37,15704481907),(38,1139547609688113266),(39,8855473083357954695207),(40,116012369502323),(41,9150666050926625734753),(42,792727552393306248),(43,7822351841237635571851),(51,986406525491798130),(55,911200040096166714913829167134),(56,116012369502347),(57,16980517085),(58,516126),(61,9298028294199628144764),(62,2535603293493599347488037953749071),(63,76473745632143375913828466),(72,116012369502238),(73,1080943078694838302),(74,981902925864427635),(75,113261375783055),(80,2810212430217768385310559173095644951522566160),(88,12215066678),(89,2474746155720355867792517617737754),(90,16107700336),(91,1058467423098429554),(92,106114617516185),(93,8338914727845095194738),(94,1035928528602734689),(95,8486470661086043594866),(96,8523220017003292156018),(97,115456573587507),(102,64987511238522682488291475),(104,98416425255046),(106,302092128379910232181995421718),(109,36876591344228784283303962),(111,986403230916870298),(112,309520677376189218436290142234),(114,95117956874271),(118,138550948356192),(120,116012369764503),(123,8486470661088258408595),(124,10470227999),(136,990903531337842827),(140,309519165923762285324668370958),(145,1035930181091385399),(146,7121253954954089070689),(147,297135835857880420980431011864),(148,7084360469555918807137),(149,284746158599323112365904642079),(150,7261682063565633461007351812579344),(151,203967595200574),(152,932347389661863991),(155,1917051),(163,657604719695413279),(164,8154397743114857177230),(170,119857237147679),(172,36876591438811523149447216),(176,9335174018015335997554),(178,11585104777371481120794),(179,10551816850382935736334),(180,63),(181,11585104780670016069658),(182,6752323568832181616776),(184,9150670557826466029713),(185,6125867125761287662359525789655054),(187,1573008),(190,74960116115564059121139762),(191,1042382087290659613793833115686),(192,126451823632439),(193,563016481593065534),(194,12953542686),(195,106114147655827),(196,132499137585207),(197,1630431714076123171),(198,7969822201690302128264),(200,80273610948643),(203,2028404386284037923462673126735878),(204,1139531115805499549),(205,1523775),(207,127005874454574),(208,47524769088172838158467110191319138318),(209,623994323982733346020218355742),(210,92918531571846),(211,95117554827398),(214,80274013634694),(215,74961555222845776997793906),(218,1927646201819086895),(219,13208413748962376736809),(222,264946977058590268120166260767),(223,11806425149670295011375),(224,968357492499636248),(225,856730678146176996345218302044),(226,864787895008985224),(228,36876702132777966987829273),(230,124258908258418),(231,856691383370994500845236084767),(232,100617193595030),(233,11585104767475876511775),(234,1035927981128999046),(235,1035927981531652230),(236,61057211016662830317445259),(237,8080619774019407945867),(240,132504104542361),(241,74959156763271189135605788),(244,126035128894307208792596511),(245,98967926145159),(249,69521389070625237620080840),(250,1139516820140916832),(251,119859653853307),(255,767558491911644794567489011734),(259,8338874179505261527154),(261,8892267487368790024328),(262,262473513392659557448776220682),(263,10994736881380184383498),(264,569518312498392242719450267763),(266,9150580475938179825783),(267,4612217505861687795741),(270,1116976276981882910),(271,1053944579064430763),(272,118207634604167),(273,39216931939441972540383522010923368584),(274,37783396492987538063376410),(277,12765696388745191309338),(282,27587103532848423718288243475398351234539247034378),(284,9298240007368015487118),(285,8154433759264472481938),(287,120410953375858),(291,134155586650226),(292,516155),(293,981886983751221391),(294,134155586912370),(297,132505379938449),(299,1053962173398212751),(300,6862706762157350182941),(303,123616834470152191827386402),(305,126037084298727963754733594),(306,117570471193471488694116358),(308,810745251450986635),(309,777492843671939862523989082171),(312,827020117424760862824603811854),(314,134154512908402),(318,36876591209101002105208854),(323,72542633523834856305410182),(324,129208120270962),(327,7674638264415126954119),(329,8486470663288824971398),(333,106114147655776),(334,106115221528721),(335,4501537014479449423920),(336,1117027411990839411),(339,8892253978219175354504),(340,102816619585650),(341,1058472916428152946),(342,12765696388745191374922),(343,837769598330101906),(344,708129208448498569317777137686),(346,1585320401323098192),(348,4612231017211802509374),(351,8892262983769162653838),(352,15532680958410100195348),(355,16644571256),(356,1135041810500321395),(358,972877035583225992),(360,931005871798895162593184219232),(363,1116998272918429726),(367,117570471175457090184601610),(369,247607957310063223079140941863),(371,11437499272096421175318),(374,8117274542246364078220),(375,1695867),(376,1080969475833340078),(377,302090014530807010586197049358),(378,12886179937),(379,1139531116342411418),(380,7932928700348475007112),(383,1121523863517569138),(385,36876591411786626447687722),(386,842271545871089778),(388,7933018772341022417032),(389,12765696388194831515674),(391,109411771653779054783848495),(393,302093036845324521961742188606),(394,7627097171416302116710106389938241),(395,1504246261309063182),(396,134705409843314),(397,2434136759790973803798492227059736),(398,7018540703685537177176872808136730),(399,1441187619047669808),(400,4612217506962676211774),(401,113256140496911),(402,1504246261309030414),(403,136349643374689),(404,8080597252170094690443),(405,1121515066619011186),(409,11585118260681968443421),(414,1504246261309063238),(416,981901281160478835),(418,164715775270654773023386222767866764279814),(419,6125881982251422794326896212828198),(420,4612217502011249541167),(421,8080637785666051260531),(422,1103501769634365555),(423,1414197357163462698),(424,1414197357163462682),(425,1414197357163397146),(426,37783433399998032458252350),(428,138553095594014),(429,639039),(430,12953493648),(436,4612217502563220070459),(438,986402131270672523),(449,102265118482547),(450,4612217478921505357866),(451,12322780866295170981919),(452,990897483688345739),(453,8080637788417044865139),(454,126453501706271),(455,112712425103475),(456,1022419930287661190),(458,516151),(459,6125881982250684735367682497757198),(462,139104933027954),(463,4612231017210124419128),(469,184176385900606),(470,986399382491603098),(471,36876591209101552196665366),(472,12886147169),(480,1837511533753065478),(481,1499292),(485,1040450275608486038),(486,309521886412797395996427124798),(489,1035947225669755014),(490,13872496543863466164312),(492,227057070923835),(495,9150553451042148909206),(496,16644178040),(500,9187460449436949430387),(501,8707921661414691922035),(502,131955220938833),(505,4612231017211466842174),(506,13872496543863466164280),(508,2028466290842674116885172300431366),(509,118211795902578),(510,118211661160562),(511,262473514573395310948597170186),(515,8670960626971792859293),(518,8855365002463449587776),(521,8670956121169920614514),(522,8634067138824910782578),(525,228711304478838),(526,118210990121095),(527,134704335839346),(528,64383048328715367900954771),(531,9335174029561080512725),(537,227057339383870),(540,36876702141800561150246968),(542,65289927295974515405848711),(543,237502699847742),(544,230905630081086),(545,228706606825534),(546,235303676592190),(547,5608467799828595220511),(550,36876406926307849530499089),(554,1049465170840576134),(555,9187559539076259971189),(556,1098993768202395762),(557,7969961829223347151000),(559,126456051982432),(560,136352394829920),(561,1657386792527724592),(562,1657386792527921232),(565,1135009368933933085),(568,1711436586065690716),(569,72845750544066088493457553),(571,131955422773392),(577,138554170359931),(578,9298028306845018595452),(579,106114684625049),(581,1657386792527921200),(583,69823546729544850863652978),(584,1711436586065756268),(586,1711436586065756252),(587,810742502201221149),(588,869296444452053131),(589,131951059927071),(590,1135039063197065312),(591,136905641074802),(593,11744886880),(595,233104653336638),(597,1657386792259289136),(598,569518312461471699435135221875),(602,702641815480746015),(603,1116998268691046464),(604,4501523500381562552346),(606,73752592536779443454320793),(613,986406529451376754),(617,1927607168686317630),(618,15436898419),(620,623997043992364815143595565171),(621,15975362285431414972430),(623,14630740083),(624,9298276030116244635762),(626,8670811988389457387634),(629,136903761952921),(630,93698170950976262201860146),(631,8523364138790316728434),(632,842273746773524594),(634,37783285803524145908678718),(635,4243233078742872473638),(636,36876591452328370553634878),(637,36876702132791713634910270),(638,8154447287659701821638),(639,121510196109427),(640,8486488680436449329271),(648,9335169523761758765171),(649,5111761502064780512008326336675888),(652,8043753311868605218931),(653,9335020892325443477618),(654,35667259696244533498601534),(655,1139540462795399282),(657,12886425658),(658,932350685781024902),(664,7822351843439678726283),(666,198094285300995605387404460046),(667,6309349488037636562994),(668,1121523315305357481),(669,76171514199764863985320051),(670,4612217506961602338878),(671,1711436585662947419),(672,109412029908202684592807978),(673,623997044287575774020696080499),(674,1135009370343432208),(675,8006855301971831169081),(677,8523377665534265466995),(679,986407080079966322),(680,7018293144695921616968264259731482),(681,12483674158),(684,990903528989032587),(685,9187460451637516640371),(686,11806479192865622130736),(687,1058472920589443186),(688,15705358563),(689,569508639874179046496250413171),(690,34156139261156903927349296),(691,58337570698438026057629811),(692,1693419988264460376),(694,623996740100554288130782445682),(697,549504029685071898),(698,12987052816778924785689),(699,1135009371148738588),(700,1121514516997619865),(703,1909594969401598011),(705,1630431716156735555),(708,36876702119275416187813944),(709,37783285803524144297918512),(710,563014828567183402),(711,118207567044679),(716,128655343706208),(717,923349533773119624),(718,9298280537015010918515),(719,16443482227),(721,1945621567195799614),(722,36574175493948582075613232),(723,1121528813870317752),(724,4501469454986541129742),(725,1035894442332856350),(726,69823436013043914066174088),(727,549504029685006362),(728,134152365400178),(729,76171477238698530483658866),(735,170161290427509616490580595336327041867810),(736,9298276030114096889970),(737,63225878470682),(738,986407080079450226),(741,842274297670066290),(742,37783101309053563839332431),(743,986406529921523826),(744,968391028141899890),(745,36876591177562608963338254),(746,986406526230118514),(747,2535603294400219907207766529925182),(748,13577366650333038387277),(756,114852565094406983399596124),(758,299616249482039193586689884174),(759,36876702141793964080480312),(760,264946674421302480245042307086),(761,118761685672083),(764,1062978718233084019),(765,990878239617548315),(768,981904029939548275),(769,8338910223695174844530),(770,209469850992758),(772,15771418720),(773,138554573168844),(785,136354877857907),(786,138550948356211),(788,267427390608980068933149515790),(789,1711436585126035515),(791,4501469454986473979918),(792,68312278770055771986509938),(794,94907281256061970101428255),(795,75264229494199290384801945),(797,1085495067505197165),(798,4501537037568992206874),(799,105562915291270),(800,12322785372643577421855),(801,990912328974811250),(802,8117274542246028517515),(803,12322906976431257542670),(807,842273747041992818),(808,6899902032168378056819),(809,869296444452053127),(810,8154429267762761384050),(811,302093037140544473188650049562),(812,986407080079573106),(813,579425458482892557694504747046),(814,199569548689470),(819,37783285803524145103462459),(821,13577366650333239771216),(823,108203325485551235583762470),(824,138554169581664),(825,7261682063565781206096727329161263),(826,302093037140341811205485551638),(827,1490998),(828,86441110967249853172858887),(829,4612231017210728398877),(830,13208413754460270542886),(834,1135012671697354929),(835,1116998273120780456),(844,1139509673046810771),(845,547222695745580433061920735368),(847,517514552801962505459857457288),(848,139099496489107),(852,108203104088588605979025455),(853,309520677302469799435538251824),(855,15436284006),(856,869291496381325408),(862,9187577545777181294761),(867,128655343706179),(868,1053968764360220768),(885,1080992561818869856),(892,15503015966),(893,71334740861516985543000203),(900,91277847448039477437923375),(902,7932964726946336424000),(904,14351864145614343323654),(905,3121521),(906,7674777866107433869448),(907,14647012050793696149510),(910,15089733908562725388294),(911,15089887040847405711394),(913,9187577558973267247304),(914,4462667441652123926058495919726737),(916,3547451),(918,14315123789751604543522),(923,1278104),(924,3383583),(926,11142342353119804121105),(927,3547423),(928,3318049),(929,8855274904080005603375),(944,3547439),(945,7969961800084342595720),(946,11437526296992653131814),(947,9334759650561036001417),(949,118761685377159),(950,8486326530506415587462),(952,3547447),(954,1573020),(959,1573016),(960,11437499272096421175334),(968,121510599155912),(969,102266997989527),(971,15052993570294320398402),(974,131954281152609),(975,1121523315305160857),(981,3481935),(982,3514703),(984,1974499),(986,80273610948638),(987,594274090083949449774420312204),(988,111225344855148633803726895),(990,73752592532275843088703636),(991,3416411),(994,3514715),(997,1035908187906162790),(1014,1135026959375114270),(1017,128655343706227),(1019,8670987648569556943002),(1020,1139531115805253786),(1026,121510733349021),(1027,12765561280206010277919),(1029,13208413754460270772294),(1030,132504104665233),(1033,1116991675178483832),(1034,15436611686),(1037,1080977166776803358),(1044,1053922586415644778),(1046,14020088508102268952667),(1048,864771402066083937),(1050,302093037066712479041694851134),(1066,13208891138769618264102),(1069,13825605710),(1073,1117024664621359281),(1078,1245328),(1091,7121253954954089070623),(1108,113259361722383),(1147,837749804301860922),(1149,864771402066083904),(1150,2454431560583041301546289728946210),(1152,138553096355963),(1155,981883686357368922),(1162,119859653124186),(1163,16913006716),(1164,58034896359533268515733601),(1165,1035927976296177703),(1166,15705047146),(1174,1116992773615968284),(1176,1058448728715903115),(1177,1711436585461702748),(1179,1139516820946034718),(1188,126458199982199),(1191,126456051982451),(1244,7674714822309720457352),(1245,8117490716677812420753),(1266,623988277804297955955510034580),(1281,138554170097787),(1286,12322934001327489499206),(1288,1612353544764842019),(1289,14832836817),(1295,14631305306),(1298,1117019159009239136),(1299,1117019161626460249),(1302,3449209),(1305,119311441690777),(1307,13872496542763753201752),(1309,13825998926),(1310,986403780672577675),(1313,1080943081916342302),(1314,3481959),(1320,869296444452053111),(1323,119311240405195),(1326,116562259992721),(1330,1711436585998639196),(1337,1414193508872806426),(1339,136354878374007),(1347,118211527385238),(1350,1121523864993988761),(1355,65289669010057027776749704),(1356,86319984803870),(1357,3514721),(1363,3449143),(1364,106114147655710),(1365,3383643),(1368,3416379),(1369,8080633257327412322444),(1374,124806650757288),(1384,968375087236792473),(1385,819735405792378934),(1387,7969817691493336531089),(1389,1040432131183337622),(1390,139103053766856),(1391,3416445),(1392,3514655),(1393,1121530462063755417),(1394,1859759),(1395,1116998272918749241),(1404,136347428249630),(1405,136351656632350),(1411,1116998272918937664),(1412,136351656632416),(1417,3383631),(1431,14832279698),(1434,1040450275608510671),(1441,12322934001327489499150),(1442,13577312604388730871887),(1447,8080597228530393317516),(1449,118211795427475),(1454,138553096110173),(1456,927847080649941007),(1465,102266796662930),(1466,7674552679528794251400),(1467,1278096),(1468,1121523315238314134),(1469,108203214751035348977377327),(1470,1135043453391888414),(1471,3416435),(1472,837768498281513018),(1476,98967590600734),(1482,1022435325195247754),(1484,2941239),(1488,995415378779332754),(1489,139104060407925),(1494,916112505662629218849355423799),(1497,7969930299079226622057),(1501,106114214731921),(1506,3481963),(1509,113643491687329515422146616),(1510,8855491110951476633678),(1511,3984978645767281827866),(1512,3416427),(1516,7416487435123968778406),(1522,3449191),(1533,12322906976431257542726),(1543,12765709902292852490266),(1545,138555110105300),(1551,810742502202245148),(1552,136354877857822),(1558,128106997809320),(1560,1139539913039519898),(1561,8633913996085943459883),(1563,136905573990569),(1565,120410617782426),(1568,37783285731457754301284414),(1574,13356005721448725102666),(1586,106115221495953),(1590,1121523865061171353),(1593,1040432130579177622),(1597,6789090952341408063623),(1601,8486430115490425069607),(1604,12953452601),(1607,13208918160367315337286),(1609,118761685926023),(1613,8486475169637500305608),(1615,7969961829223346929810),(1619,136902151110809),(1622,990912328102027403),(1624,74961333870937287085834423),(1628,1058466873409249419),(1630,13577348635934797389872),(1636,7969898747490334834833),(1644,10470228065),(1645,972895729294188627),(1648,1040449725516660871),(1658,864793391291850816),(1661,138550948356126),(1667,138548935098399),(1668,118211594018951),(1669,9187518998982964994201),(1672,7969961814928823361671),(1676,4206317070399232958482),(1682,139103053611165),(1689,972895727415115923),(1691,8597155617034575487126),(1692,8597218685024632193230),(1697,11142315338119512449038),(1698,15771418654),(1701,118761685925911),(1708,101167351849095),(1709,1035890043547951183),(1711,100063545024542),(1712,869289297358069899),(1713,972895730301067417),(1715,968389381894381703),(1731,990912328102273181),(1736,4612194984015327526960),(1739,981897975645864011),(1744,98967590600800),(1745,995413729243398294),(1746,9150580474289180573846),(1762,1121498024188764299),(1770,594274090083935937876026572940),(1787,102265051160634),(1789,128653330301025),(1795,113648066493371693784686648),(1801,128655343706142),(1807,837748702038147103),(1812,16912711804),(1815,138554169581598),(1818,111230473072524620821037086),(1821,8855364976073895190575),(1825,981890832914423898),(1838,136902151053457),(1841,6125881977415719326687508350492710),(1852,106114147655819),(1853,777502516148493539412450148399),(1866,869289297358069856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2242575 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2440628221028d 0x304a04cc01300e2 0x30b41238c6d06f2 0xa1c07d80d1096a) (w 0x166c054802103de 0x184420b83b30852 0x130407880c508a2 0x1584048800f098a)) (q (w 0x297430b80710c36 0x4c02883fb0132 0x8141b188f6801f 0x20a43e584b50c5e) (w 0x3c03b80250a4a 0x31421b835b002e 0x186c0488617026e 0x187c078867700e2))) (q (q (w 0x862808948801f 0x19403182131ba9 0xc1409e836302ee 0x158430f8631039a) (w 0x113c2258b350c2e 0x3c64984c70892 0x20a40dd84f6804b 0x30ca028cad30f96)) (q (w 0x253c32d824103fe 0xe473c87b680e3 0x19464f87150152 0x940288449089e) (w 0x187c00b84c70776 0x3c59a86171926 0x5dc028c43706b6 0x23440dd80708123)))) (q (q (q (w 0x21e2038c09311c6 0x19dc0dd844d09ee 0x2a9c038838d0936 0x253c21f87610882) (w 0x94028809106c6 0x131c00b81370776 0x10dc1ad861f0c2e 0x960078b3501ba)) (q (w 0x76c1e284e7098d 0x1c61c688e280a3 0xbac14b8e1f12c9 0x2a9c1c686770376) (w 0x24626f894f0882 0x234446981bb03fd 0x1104553809111c6 0x92048c94f09be))) (q (q (w 0xc07e86110056 0x2440d740258056 0xac0ad83630c36 0x14421b835b002e) (w 0x1584103409980d2 0x4f430d86170122 0x138c20285310132 0x130c08284e91466)) (q (w 0x187c00b8051004a 0x37421b800f06b6 0xac00180fb01fa 0x2dcc6098274804b) (w 0x3582028c02b06f2 0x1a41ba80a504fe 0xdd4303409980b2 0x277a062c43506f2))))) (q (q (q (q (w 0x70c15a86eb07e6 0x1864062850f1a4a 0x1f1454d8091002e 0x66c0158a77088a) (w 0x24626f83ed08ee 0x2440a886150189 0x18403484d100a2 0x26423b813d027e)) (q (w 0x28cc27384e309d2 0xad40d089c480a3 0x2b8454d87610486 0x18c222843f03f6) (w 0x66c00b80971152 0x143c26880b907da 0x1e4401584e9042a 0xde4480815b09ce))) (q (q (w 0xdd40058363169e 0x26e4519806906e2 0x1a7c1b883750016 0x424519806900a2) (w 0x37426081050216 0xac00180fb01fa 0x7bc1d04051804a 0x182034c11d00c3)) (q (w 0xac00180fb020e 0x2661a080148123 0x1262048c0911cf1 0x3ec048811d06ea) (w 0x246028802b0006 0x912062c761087d 0x1eb43b083251906 0x2402068c445087e)))) (q (q (q (w 0xeec26280d10a12 0x7c454683ef14ee 0x2402068c02b04a2 0x1cf2078c1371972) (w 0x68c096804f047a 0x32e42a7834702e6 0x1d842208be51152 0x398a027c19b087e)) (q (w 0x1c42d481bb0342 0x2b843b0804f0cee 0x16d453b8445087e 0x3445ec81f90b26) (w 0xc06e802b03ae 0x5c4548e7906f2 0xfb423b83630336 0x13c1e385ac809f))) (q (q (w 0x18a027c4771cf2 0x34665c8409043e 0x1a34584817910fd 0xc5c42d410b95f6) (w 0xfc408584450f5a 0x22a404b821f00c6 0x18541f6819b002e 0x42e01586770a72)) (q (w 0x2b843b082b11cc5 0x10fc04987431c76 0x48c2d481bb088a 0x34433b810b00e2) (w 0x22a4078804f0772 0x3740158017012e 0x66c73c837506f2 0x9407e80b906c6)))))) (q (q (q (q (q (w 0x364080810300a2 0x39e4015800301f6 0x3194048815302ae 0x3ec04881031cf2) (w 0x1a2012c02b0006 0xdd473c814f0932 0xc07d8051004a 0x78473c40258056)) (q (w 0xac00180fb004a 0x13e1c18674804b 0x262028c0f3034d 0x117a034c3b70a56) (w 0x9b40fa40718c3a 0x3a52048c3770742 0x25e1ba83a104da 0xe5440480710865))) (q (q (w 0x1c6338802b129a 0xce419b80e51b41 0xbfa068c3990662 0x36842c9835f04b2) (w 0x9b413388bb0916 0x3441d0809704a2 0xac4a6849d00e2 0x3682038c9db11be)) (q (w 0x2441bb8331066e 0x1874513407180e2 0x16c4330839f1796 0x1104516837313c2) (w 0xcbc16782c3026e 0x2c244ed894d072a 0xc0403889df0056 0xa2c1998964812f)))) (q (q (q (w 0xdd42e083611176 0x1ca44f088df15ca 0x36841bb8671087e 0xe540388b09012e) (w 0x278415c802b129a 0xe5404b8da106ee 0xac4ec89db129a 0x3e204bc07113be)) (q (w 0xa5c4b280d186c6 0x1c41ca804b02fa 0x253446f8097066a 0x34446f40e58056) (w 0x91a068c097066a 0x28b414589d71c0e 0x11040be861d15ca 0xcd407280d10b32))) (q (q (w 0x25341ca8301012e 0x277c0158b0913b6 0x32f4251409780e2 0xe844ef89db04a2) (w 0x19c42198809093a 0x1c458480970122 0x184c015894d072a 0x1bc30e85aa80e3)) (q (w 0x10cc404861311ce 0x237c03a86191c5e 0x1d625f83d280df 0xe942a982050605) (w 0x9242de86c70752 0x3c1e5409192ba 0x1b2c5d64097966a 0xe1a068c3a70752))))) (q (q (q (q (w 0x3961d283a30756 0x1eb41d2838711ad 0x24a40dd85810fd6 0x265434983a30752) (w 0x18444c640f18c1e 0x2dea078c61301e2 0x264a07cc3a90746 0x264a07dc8d702f6)) (q (w 0x3ec4ba40fd941a 0xe941d180fc81f7 0x14a40b0848e8207 0x1774372807f0a3e) (w 0x40c3d38bd10b92 0x26341d483a5073a 0x42e3d680fc8207 0x18544ca869301f1))) (q (q (w 0x2f445f28c4d132e 0xea41d287a70f52 0x1972096c0f11332 0x265c3498c4d0d82) (w 0xe9430d8617132a 0x3c44cc83930752 0x50c07e898c8287 0x26641d283a3025a)) (q (w 0xd944cf414381e2 0x39446b41438286 0x24a40a180fa81cb 0x267c09680fc8287) (w 0xe8c30a89970206 0x1a344ce8437074a 0x50c37781230d22 0xb5449480f11332)))) (q (q (q (w 0x264436880e481fb 0x3e408587ea81cb 0x39405d8289132a 0xe4c16a83a50746) (w 0x257407889991252 0x50c07e8091132e 0x344365812e81cb 0x24a41c980fd01ca)) (q (w 0x3464c7814312ba 0x265c06886171319 0xb5409881430122 0x246068898d0286) (w 0x18642c140d18c3e 0x2f142bd833d0c4e 0x11042538be50f56 0x2441d483a50746))) (q (q (w 0x3e630c809081cb 0x3c44cc80e51329 0x4da068c0d1131a 0x18741ca80d101f2) (w 0x18744ca40d18122 0x24604880d10d26 0x2444a2802b01f5 0x25e403f8b068123)) (q (w 0x346349867680ff 0x4a01fc03f000d 0x16cc0e384f1172a 0xfe2e5803f000e) (w 0x15b43018579088d 0x4e41c887b511f6 0xaa4015813d0282 0xdbc1b3836b007e))))))) (q (q (q (q (q (q (w 0x182c2ed403f827a 0x86c208860d0fee 0x341c1b1898a81cb 0x278435f862502f6) (w 0x3c635f88ed0d7e 0xf60cc803d0a15 0xff426783c5017d 0x3ee246842081f3)) (q (w 0x3f629984af1b45 0x1584081c0bb0025 0x230c0b789da8217 0x1eb40da412d91ce) (w 0x3146a1412f8c82 0x3160b4801713e6 0x368a098c05313b5 0x944056414381de))) (q (q (w 0xff4066414788a6 0x54e0b48244829f 0xc7a0abc1690485 0x5a40b3416182d2) (w 0x5f60b482e882cf 0xbaa0ccc16905c9 0x5a4620419b82d2 0x6860b4839e833b)) (q (w 0x10ca0d1c169075d 0x5a421c41a782d2 0x6d60b48834835f 0x11020e1c169087d) (w 0x5a422141c782d2 0x76e0b4844483af 0x1c5a0f3c1690a39 0x24400041f58122)))) (q (q (q (w 0x7e6048871c8003 0x1c420ffc0910f2d 0x5a426942078122 0x5e0b480168413) (w 0x23f210ac16909d9 0x5a427a421f8122 0x9060b484f68443 0x13ea121c16909f1)) (q (w 0x5a429a424582d2 0x60e0b481828493 0x162a12ec1690bd9 0x24416f426782d2) (w 0x65e048819684db 0xb8a132c09104c9 0x5a429e42878122 0xa960b485a28513))) (q (q (w 0xf32154c1690b11 0x5a42eb42b382d2 0xb3e0b485ee8587 0x16fa06dc16901b5) (w 0x5a41cb42dd8122 0xb860b483f285bf 0xc82093c091024d 0x5a40e442e382d2)) (q (w 0xb960b485648393 0x2ca00ec1690039 0x5a40f140b38122 0x3860b480e083c7) (w 0x122158c1690561 0x1aaa024c09102d2 0x5a40ac42e982d2 0xbae0b4831282b3))))) (q (q (q (q (w 0x6fa15cc1690571 0x5a428941bf82d2 0xc0e0b4867a85ff 0x19e2027c169009d) (w 0x5a41a2431382d2 0xc7e0b48354862f 0x8d213ec16904f9 0xa7a11ac09102d2)) (q (w 0x5a4095429f82d2 0x5a405040918122 0xfe01f864e8143 0x68a095c61d002d) (w 0x48a061c1af0186 0x24012412385aa 0x5a63458bca804b 0x159a04cc0991741))) (q (q (w 0x1a4432b42d58056 0x4c627481308643 0x4a198c13f0ee9 0xcc420783338996) (w 0xcb42d343318056 0xd160078562867b 0x103c00480030a1a 0xd5609f83478662)) (q (w 0xb7e03b808905bd 0xf0c30f861b06a9 0x275c12d85a486ab 0x276c24e89df0d92) (w 0x1d42a1805312fa 0x11c29883bb078a 0x186c00180170056 0x135407284890c22)))) (q (q (q (w 0x103c2858a3d0c36 0xcc41aa838b028a 0x51401e40478c3e 0xf60238331081e) (w 0x39601e861b068d 0xf140a483e5098d 0x14120a4c4ff15ba 0xc30d8149068a)) (q (w 0x11c198840f0012 0x4c0728059007a 0x170c4a1403d8c3e 0x28442e404792b6) (w 0x290c71a405990f6 0x5e447388e50126 0x237c22689d68127 0x164404809313b6))) (q (q (w 0x14b41b18a03034e 0x187c00b867716ee 0x184428581770c2e 0x143401e861b0042) (w 0x18ac4b24021881e 0x1432050c49d13c2 0x17a473d40e5881e 0x4b46fd80750a86)) (q (w 0x28430d85311c52 0x143c257880515ba 0x39400b840f0006 0x69c41e81c30e52) (w 0x184401e86770d22 0x185c025861f0042 0x8ea025c40f0a16 0x1dd439b80090932)))))) (q (q (q (q (q (w 0x186c109845100ea 0x1944285836d01be 0xc072800f0096 0x12e01e840f0012) (w 0xed429883c50695 0x8420780090096 0x3b2010c40f0666 0x12e2a28cfb02f2)) (q (w 0x16416f80931235 0x69c3b088090c22 0xe0c30d86170386 0x14945bb837905aa) (w 0x187c00b80090006 0x1a44010805b0112 0x19dc20780130996 0x2ec4a44021807a))) (q (q (w 0xf0412040a1929e 0x19cc0dd81f90b2e 0xc844b6896911ea 0xc8408140e58fe6) (w 0x234447288d31c26 0x185c08541038ac2 0x42e01e8021028a 0x6ec07282990335)) (q (w 0x174c4b4896b0102 0x2f940e1877101aa 0x8d2040c7f3038e 0x278c4b5825502d6) (w 0x58c07281731222 0x2f9404080e701d2 0x70c0e387610e52 0x19dc096810b0fe6)))) (q (q (q (w 0x158430880a10206 0xf402284370c2e 0x4fc08f861f002e 0x8630d8021028a) (w 0x166a01ec23f0a11 0x1eb40ed40818066 0x262a050c48304e2 0x5d4451817b00f6)) (q (w 0x278471481791102 0x1a3c0d3407b91da 0x163c33e40d589be 0x2e640be40e58552) (w 0x19641dd80dd0cfa 0x11c2074c68b0a9e 0x18ec238410382ca 0x784092410b88a6))) (q (q (w 0x496436837506e2 0x4a2096c08b1231 0x472094c2f506f6 0x45a08ec33b09d6) (w 0x1944184145865a 0xbd41d880a9051e 0x5dc1298177025a 0x52606e819a825b)) (q (w 0x256a093c3db024d 0xb820b1c97b0266 0xcc16641658a2a 0x9dc096416b81e6) (w 0x7e614b8224825b 0x5d41cc81a11531 0xac33b831119b2 0x1abc2af8414846b))))) (q (q (q (q (w 0x37410a83df1b4a 0x9d4061828b08b6 0x70c3b88677047e 0x197c3f6806f0187) (w 0x236457c81c9036a 0x19dc1938311043a 0x30a037c17511ce 0x15d2061c02b0c26)) (q (w 0x164c06183590216 0x1bc3e6883d0cbe 0x9fc0d381c9059e 0xde454c8aa919f6) (w 0x874188823506c6 0xe644368cd9064e 0xac33b817515f2 0x30e3d885c080df))) (q (q (w 0x238c47382ef0551 0x5d410e861b0c22 0x19dc03783270622 0x3974554406f8056) (w 0x13a085c86d19b2 0x1ba0e4c3430d22 0x19da037c1750216 0x36a085c02b0122)) (q (w 0x704446417588fa 0x21b466c806f06c6 0x1c630c807080df 0x1bc35841c180de) (w 0xa2c06189da842b 0x27840e483490092 0xd8c1bc89650b32 0x5c180833708c2)))) (q (q (q (w 0x237c07189d51212 0xe844ec81ab112e 0x704037802b0cee 0x246c13e41ab842a) (w 0xde4076421d88be 0x246c0be87710386 0x8d601583430c2a 0x118411a836312c9)) (q (w 0x6ac1d08301066e 0x19dc46f80e3042a 0x5c03788970056 0x9e474a40e38382) (w 0x1cdc03780e304fe 0x78c461406f90da 0x940d240e39192 0x19045e641ab81e6))) (q (q (w 0xd6441e87ad0922 0x60c0d381db0cc2 0x15400b83eb0142 0x133c0d283bb010e) (w 0x108c06f8601012a 0x1dc2298469085a 0x1b415380a5015a 0x28601c84e71466)) (q (w 0x237c4b288071389 0x9b42e940df856a 0x7065dd806e834b 0x1ea0f1c3710909) (w 0x145414d421586f2 0x8560e082151c86 0xc0419c81a11025 0x368405d854d0742)))))))) (q (q (q (q (q (q (q (w 0xdc41ba81e3157a 0x1bc015821506f2 0x322417342158382 0x894424815d0ee2) (w 0xa5c653881314ca 0x78c55e8b810176 0xde41b883751552 0x704015867700de)) (q (w 0x139c6644225842a 0x8ee12580a8846b 0x204c0ba81f90399 0xe8455e833914a2) (w 0x91a0bacb810266 0x20f4539853f0cbe 0x201c3e38aab0e52 0x7e65c08133157a))) (q (q (w 0x2dcc0f1890102e9 0xdd455481871c86 0x854112837906e2 0x704037802b0cee) (w 0x3cc63d417586c6 0x19dc04880ba842b 0x64455e8b810056 0x896003800d0016)) (q (w 0x42c0fc847d0399 0x8940c889070a2a 0x2e0455e80071b42 0x39e40c38b7303c6) (w 0xd8c1bc83711552 0x5d41398279002e 0x42e01586770382 0x5d660f84971711)))) (q (q (q (w 0xaa446e84d101d1 0x238c0dd86c5042e 0xc0c362831f0df2 0x3740be40e98a42) (w 0x239a072c1bb01ca 0x2b943d8801701d2 0x19dc10b88dd0176 0x38a418188a51bee)) (q (w 0x2be4475837706c2 0xc0419a833902ea 0x237c037802b0cee 0x1382074c10b114a) (w 0x17045b98b5307fa 0x31c07785d48323 0x8fc32f827516e6 0x85c41e88dd092a))) (q (q (w 0x3a414e41cd834e 0x61449b838083c7 0x3a607481e30216 0x61608581c102e9) (w 0x5a0e0cdfb13b1 0xa5c1a481e38c26 0xac33b86911bee 0x85e12c88ba83f3)) (q (w 0xac33b81c103f2 0x38a41b080e90c1a 0x7e60c283770216 0x1bc0b78ca701c5) (w 0xddc13c80e90216 0xd8410b81f9030a 0x42c0158677030a 0x21544eb418581d2))))) (q (q (q (q (w 0x2f9430a8191144a 0x12405981c713b2 0x329c71480ed08c2 0xac33b827906ee) (w 0x259409089d51212 0x1c400b80e91176 0x126037810b030a 0x124038cbbb02e9)) (q (w 0x1264ed810b00de 0xeec46384e9098d 0x15542be85810b2a 0x7a40aa80bb047e) (w 0x15fc0eb81bb148a 0x186409188bf002e 0x1bc01586770c2a 0x2d12059c16f1186))) (q (q (w 0x22d42c984910e26 0x2b8c04b8c6d0cbe 0x24b409184e90672 0x9ac5ae40bb8056) (w 0xc7c17187290a1e 0x7042ef80bb0386 0xddc71485770166 0x37dc037802b0cee)) (q (w 0x124038816f1186 0x614074810b00de 0x1241b080708093 0x5d2024c10b00de) (w 0x30a059c36103c2 0x5c412985d10f26 0xa140c2880d194e 0x8dc03780490166)))) (q (q (q (w 0x1bc038810b06ee 0xcbc40640498216 0x552038c06f0092 0x9d40eb823f03d2) (w 0x5bc6fb80e3125a 0xc0c0e640b39c52 0x234c57c88eb0a42 0x271205dc8df114a)) (q (w 0x170c1318275047e 0x2594230812103ae 0x19dc05d80b31176 0x2b8c714806f0056) (w 0xcbc1b982d3058a 0x42c038806f0092 0x15dc23580ec80e3 0x124085807106e6))) (q (q (w 0x692024c04906be 0x6cc0dc872d04ca 0x55c0a9820303fa 0xd72038c1c30ec2) (w 0xdc00340b38092 0x6b201bc0f30ca6 0x2ddc03780ef004a 0x221c55440bb8092)) (q (w 0x30e5bb8375066a 0x2ddc0c3833500c1 0x182071c06f0092 0x38c0d68e790932) (w 0x1245bb8375006e 0x44a030c06f0166 0xdc05d80610186 0x1245bb806f06ea)))))) (q (q (q (q (q (w 0x4946d040378166 0x1861408b7704f6 0x30e003800b0359 0xdc0698061090e) (w 0x2cc0248b7700de 0x1860248b7706ea 0x2784440817911d9 0xce40d58d3681c7)) (q (w 0x102074c4e918da 0x8e08d84cd0046 0x30c011802500a1 0x13a419c8c6d01d2) (w 0x1bc01b80d30166 0x2ea011c04916ee 0x39e2012c06f01e6 0x34c0d683a103de))) (q (q (w 0x46c0248b77006e 0x30a012c06f004a 0x94688804186ea 0x1bc01b80d30166) (w 0xb02012c04916ee 0xc1c14680518cda 0x237c4b28071038e 0x2ee346890913aa)) (q (w 0x2cc01b80d30081 0x30e037804916ee 0x16203cc0790175 0x1e443940598126) (w 0x185c454407991be 0xa1c18380508127 0x71c42e886700e2 0x1d840ab819502a6)))) (q (q (q (w 0x3512028c68d0386 0x24c2d4805102f2 0x20ac2b4807900b2 0x1a3412881a71012) (w 0x1b4c02584d107c2 0x9401586770742 0xd8c01b80cf0046 0x2e400b804916ee)) (q (w 0x8e030806f0186 0x34c01183350081 0x2ddc059806f006e 0x136c0e140238092) (w 0x964ec859912ca 0x8c071837916ed 0xff422c40238092 0x16a430480248057))) (q (q (w 0x3aa01bc6771612 0x292000c0010e66 0x4da020c0ab085e 0x20451940498c2a) (w 0x8c321877f02ee 0x1dfa025c0670b8a 0x1714025880509ce 0x2012025c0230eea)) (q (w 0x8c3bf8775083a 0x118c65e8d5a80a3 0x6c28184350bba 0x16601480271a12) (w 0xa0c0b9816d000d 0x6c02c80b50c1a 0x2024014802701e6 0x140c21a8233034e))))) (q (q (q (q (w 0x28ec0e187611a12 0x13a41638689011a 0x5c0a0804b0706 0x29c03b82510116) (w 0x28cc03680ad00a2 0x5dc3bf80330eea 0x18e443140598046 0x3424281843500b2)) (q (w 0x29c05684e900a2 0xcc3ba8a3300da 0x16601181770efe 0x2d448e82b900f5) (w 0x8c3ba840706de 0xfc45a1879c80c3 0x30c43d683ad004a 0x1841c1868503b6))) (q (q (w 0x35c11880070506 0x5c51d8059169e 0x1dc045808d04a2 0x1b434480a7015a) (w 0x13a42738a33058e 0xcc3ba80510096 0x12e011877f02ee 0x2b4028c1ed03d5)) (q (w 0x1c1e48a9680b3 0x186036806b0772 0x364030876b014d 0x12c0b581150236) (w 0x1dd40bb80f30066 0x5da025c0230efe 0x8c3bf8023087a 0x1ae011877e80cf)))) (q (q (q (w 0x46c08a80d900c1 0x3cc0bb803302d6 0x1dd4011806700d6 0x1a1c10a40618046) (w 0xa0c00380d702da 0x2b427480f30416 0x1dd4519806d0066 0x19e011806102ee)) (q (w 0x2b417880591ab1 0x1dd403680a70116 0x5fc3ad405982ee 0x16a40dd801102a6) (w 0x148a008c0770b2a 0x8cc3038d4306de 0x10640e184350ec2 0x205430a8049123a))) (q (q (w 0x16433b868d0022 0x2540348067016a 0x12c00280031a12 0x94403b84e9058e) (w 0x2340458017015a 0x28cc0368033014e 0x18401181770eea 0x5da008c0230efe)) (q (w 0xcc3bf404b8046 0x46a019c0230096 0xee4020816b00a2 0x45406c876b083a) (w 0x1dd43bf803301e6 0x2d82028c02302ee 0xe0c00b85a9003a 0x2dcc003827504de))))))) (q (q (q (q (q (q (w 0xb4089867701ae 0x5dc3ba877f000a 0xb1c40a868b04a2 0xb2c0f68006805b) (w 0x12fc0208231005a 0xcc2298029079e 0x297451984e901e6 0x1dfc02884e304a6)) (q (w 0xa6011801102ee 0xb60118d670efd 0x56402cc39b12f9 0x165434582c30552) (w 0xe3c11f890080c3 0x1344229807b00c2 0x28ec27482c71466 0x138c12980b514ba))) (q (q (w 0x440bb877f00a2 0xfdc48a40678046 0x16442aa82f31b2e 0x6a403b80270b76) (w 0x177c342837f0082 0x18540ad891d01ae 0x1dd401984530296 0x28ec21784e907ca)) (q (w 0x138c12980b514ba 0x124001807b02ee 0x10b43728067102a 0xb400280111426) (w 0x1dfc0288a330052 0x185448e40278046 0x9c32182b90083 0x1b9403d8067102a)))) (q (q (q (w 0xb1c5098029005a 0x28cc2168a5709d2 0x1442718253016a 0x8c00881770efe) (w 0x69c41583d4804f 0xbec2c986770d1a 0x3cc02481cb0b22 0x14427482c709a2)) (q (w 0x107c18c80230efe 0x91440a83cf099e 0x52c0ad810f03ee 0xa841be8643000e) (w 0x9c32f82d31826 0x3cc3ba80050006 0x13a41638a1309a2 0x2d4519842f14ae))) (q (q (w 0x1dfc02884e304a6 0xe011801102ee 0x1eb412d864712f5 0x1dc34681db04ce) (w 0x247401880170cee 0x18540e5861d09de 0x114c0308815079e 0x13a416384d10066)) (q (w 0x297451d8253016a 0x295c5098d8702ee 0x1ec008805109c6 0x1c3bf80f306de) (w 0x1dd4001836706d6 0x180467040078046 0x1b0c0308007102a 0x361c1b7807b143e))))) (q (q (q (q (w 0x1dd422980050006 0xb1c50984d101e6 0x297451d8a5709d2 0x1442718253016a) (w 0x8c00881770efe 0x32e415c891c8007 0x4ec28340058eea 0x32b431f40078926)) (q (w 0x8c3ba8003000e 0xe6c0388016800f 0x125402781d9057a 0x20f40af815d03f6) (w 0xa5c1ec8573070a 0x24244ea88df12fa 0x8c0bb85230eea 0x9e02088148023))) (q (q (w 0x1dc12885a91a86 0x4b405380ad002e 0xc31f806504a6 0x5dc3bf803b0eea) (w 0xeec5d940298046 0x1dc12883250956 0x9a016c0a7015a 0x9e01185a905d2)) (q (w 0x1634266823d0291 0x2d8429b80628063 0x194018802700ee 0x8c51d81770eea) (w 0xd3a013c1c30ee2 0x9c00b81d903f6 0x1e7422e802d07ba 0x1eb43b087290052)))) (q (q (q (w 0xf640ed81c31012 0x19429182970022 0xec3ba80030c7e 0x8c51d81770efe) (w 0x14c01280168023 0x1dc04382510bf2 0x2b411682330416 0x2c1e3832d014e)) (q (w 0x2b5c266811b150e 0x4433b80f502da 0x14ac51985270a1e 0x1dfc402803b00ca) (w 0x1c010865502ee 0x1dd4001863f027e 0x3d45bc40118046 0x1a4416388150cee))) (q (q (w 0x195400886890d1e 0x18fc4028021027e 0x8c3ba877f0006 0x28cc6644011800e) (w 0x9e07780d3100a 0x1dfc003852b0022 0x1e01181770eea 0x124c09d82f700f5)) (q (w 0x245a008c0230eea 0x4431f813f0ff2 0x8c3ba8003000e 0x79400d8620800f) (w 0x94c1f383dd04d2 0x2c01d80a7014a 0x35c06c837d0772 0x104402e8409007a)))))) (q (q (q (q (q (w 0x1940888021027e 0x4448b863f0a5a 0x5dc3ba877f0006 0x1a1200dc0070046) (w 0x13f4010c64501ae 0xec05380a507ba 0x10245598a330772 0x1dd43bf806500ba)) (q (w 0xa6369802302ee 0x2792013c52b004d 0x124c0668027058a 0xc014863f01a6) (w 0x8c0bb87750efe 0x4ec31f40278da6 0x1c00d8027027e 0x1e00180230eea))) (q (q (w 0x1d84192814702a5 0x6e0ed81c30f5a 0x45c08a80390d0d 0x73c1ac82ac804f) (w 0x2fec1fb87a70f7e 0x10bc17683408053 0x102016c3b70856 0x148c22986d30052)) (q (w 0xeec51d8007143e 0x8c1ee800307a2 0x1d9c3b1403188fa 0xdf41bd800a8067) (w 0x245c019863f0093 0x1dd425f8ad70062 0x1dfc07a800302ee 0x31cc02440318046)))) (q (q (q (w 0x1dfc07a87750067 0x13e01180030c7e 0x177c33586970921 0x1461638917016a) (w 0x14463986a1009d 0x1e9c5898adf1012 0x1dd42298bfb05d6 0xeec51d8007143e)) (q (w 0x13a40bb84e304a6 0xc1e880310992 0x8c3bf80f507ba 0xc1e880230082) (w 0xbac020403187ba 0x13a4163868d009f 0xeec51d877f08a6 0x8c1ee800307a2))) (q (q (w 0xc30a83d080a3 0x3241a0406787ba 0x9840cb402d805a 0xb6c100831305ca) (w 0x275446f849d13b6 0xfdc607835106a6 0x24cc47340698312 0x114034813309e6)) (q (w 0x132406e80ef0c7e 0x1cfc39487bf15be 0x1ebc3d3818908fa 0x24745fd82eb0052) (w 0x114c48b805100ce 0x1c50f85230efe 0xc1dd80231476 0x132014c0310cee))))) (q (q (q (q (w 0x1a3434882c709d2 0x13c028c0230efe 0x114c1dd86771a4a 0xc1e88a1f1476) (w 0x1c011877507ba 0x4aa014c0290062 0x17341ac8133179e 0x185448e83f70bbe)) (q (w 0x8c48b847d143e 0x245c05a8061102a 0x1dfc27482c709a2 0x2e8c0d740318046) (w 0x562027c30d0d1a 0x1a2c1548a250736 0xc40a80530262 0x1dfc27482c709a2))) (q (q (w 0x13c33b80330046 0xb41fe863f0062 0x1dd42298003099e 0x284c27482c709a2) (w 0x10b4271817704a6 0xb6011877f1466 0x92c14f82510389 0x19dc0ad830d0d1a)) (q (w 0x42407a80ef020a 0x148c3ba8007005a 0x13a416380291476 0x1dfc519842f1426) (w 0xfec263402d8046 0x12bc2fd85c28063 0xce06c8031098e 0x1dfc6b1867704a6)))) (q (q (q (w 0x8c0bb877500ca 0x9441278016809f 0x92c02f829f037e 0x1860d3878502b6) (w 0x72033c25102c1 0x191c00b891d0c2a 0x19c0528077010e 0x1dfc05a80610202)) (q (w 0x5dc3ba8065143e 0x76c3d681a70f0a 0xb1c186817d0362 0x70c3b8867701ba) (w 0x632030ca3b08a6 0x19e13480a31b8a 0x93c1fb804103a9 0x56c08f805f0616))) (q (q (w 0x19c05280390202 0x19451d877f010e 0x49a020c1770eea 0x56406f85eb0952) (w 0xd643dc828904b6 0xac447088df11ce 0x13448b8041002e 0x2b843e280610d2a)) (q (w 0x69c0ed87cd1012 0x3fc51d8a1f08a6 0x18fc027877f1ac6 0x133406e85230006) (w 0x131c04c851908fa 0x1c0148023005a 0xd642e686f880bf 0xb6c0e9406191ce))))))))) (q (q (q (q (q (q (q (q (w 0x96c55887850aba 0x19e158873b0e72 0x81c10082610e59 0xa3414a891d05fe) (w 0x74c1a9861505b6 0x1f1c39f87290626 0x276c03380170082 0x5ec099890913aa)) (q (w 0x144163891700c2 0x26402f868d0246 0x28ec0038a1f08a6 0x1143bf8d630cee) (w 0x148c001863f009e 0x131c23e84cd01ba 0xcc0148023005a 0x1dd4001863f00ca))) (q (q (w 0x358c33b852302ee 0x8c3bf8029005a 0xcc07784cc8067 0x8c3bf8029005a) (w 0x10ac699815a8053 0x1d8c664809f0772 0x67a016c0d301de 0xce25b8047025e)) (q (w 0x245c63982d30d31 0x6f458385150056 0xcc155891d05d6 0x114c00183bb07a2) (w 0x25f451d8a1f0a46 0xa446a800702c6 0x56c27484e701de 0x34c519842f1426)))) (q (q (q (w 0x133c01187750efe 0x284c217815b0192 0x3bc069802d1466 0x8c0bb87750efe) (w 0x2c1c102819e8057 0x1efc394841b06a6 0x185448e85510f8e 0x89c1898196805b)) (q (w 0x5640ef82d915c2 0x19dc0ed85730b5e 0x14c53b85950552 0x712019c2c7102a) (w 0x5c03b89170252 0x6d431e85d30a2a 0x19dc58380dd0212 0x247423e8cb1099e))) (q (q (w 0x114c0198615005a 0x25fc4be8a1f0a46 0x261446a800702c6 0x11451d802904a6) (w 0xc015863f00ca 0x139c26881770eea 0xb6011877f09d2 0x67c394820506a5)) (q (w 0xbac5fd8b070f5e 0x287c2918615123a 0xf4446a81631476 0x139c274802d0776) (w 0xa4003877f08a6 0x11a016c0230006 0xd04019c4c901ea 0x8c46a800702c6))))) (q (q (q (q (w 0x154466d807e8083 0x1e9c28a87bf122e 0x24741758bfb037a 0xee421680410c2a) (w 0x114c1dd83dd07a2 0x28ec50f85230efe 0x2354003816312fa 0x8c001802b0052)) (q (w 0x173448e402b805a 0x14448b85150c2a 0x26144be8a3b143e 0x19dc0bb802904a6) (w 0x54011877f1ac6 0xb4263847d000e 0x186400b40418056 0x174c3e28b610aa2))) (q (q (w 0x58c020804f83b6 0x19dc01488d5000e 0x374011877f1ac6 0xb4263847d099a) (w 0x60402740418056 0x131c06e847d0082 0x1c0b18523099a 0x358c33b802911aa)) (q (w 0x8c3bf802d0056 0x1c016802b0a32 0xf446b180468057 0x235400381630006) (w 0x8c3bf84e3076a 0x135c18983f8805b 0xad416380dd0902 0x14ec07e88070456)))) (q (q (q (w 0x8c50f850f00e6 0xca020ca9b15c2 0x148c3bf880708fa 0x712019c02311aa) (w 0x245c02480390506 0x56c12580330a2a 0x58c4be8a1f0efe 0x18fc03288d5000e)) (q (w 0x8c0bb87750006 0x10410482c68067 0x148c01980730a76 0x25fc47c897d143e) (w 0x8c46a800702c6 0x12dc19e86768067 0xcc3df81d70d22 0xedc51d802d16a6))) (q (q (w 0x1dfc06c84e30942 0xa22016c0230eea 0x3d432f849f160e 0xfec2e88917097a) (w 0x11d401680150a36 0xac1da83b709c6 0x1dd450f802912fa 0x114c00380230efe)) (q (w 0x8842ec83fe8053 0xc6a015c59509ae 0x68c0cd82b703ba 0x127c13a828b055e) (w 0xad4081802b058e 0x2b7c4048771181e 0x70c3e28a9b1562 0x6040ed841b034e)))))) (q (q (q (q (q (w 0x3d428a80450cee 0x2d4c48b80dd0e1a 0x114c28d83fb0ba2 0x287c2918775086e) (w 0x205452e84a101fe 0x58c4bf88f912fa 0x25c4c288d5000e 0x11bc3bf84691466)) (q (w 0xae011802902ee 0x109c48b851501c1 0x58c4be8a1f0a46 0x205434788d5000e) (w 0x14c023402d8046 0x25f40b1802b005a 0x11bc003800311aa 0x11a4519809714ba))) (q (q (w 0x8c014877f02ee 0x12f400780268057 0xb7432f89171a4a 0x20ac2a684d702d2) (w 0xb5c2ca81a7059e 0x5dc16380531842 0x23843ba877f01b2 0x20543ce817b1196)) (q (w 0x9e22b8288801f 0x1a3c05880f50ba1 0x9c48b402d8d26 0x287c001800f084e) (w 0x1dfc04b8815005a 0x127c13a400f8046 0x3d40a2402787f6 0xa2c01385c30162)))) (q (q (q (w 0x4cc3ba80d903a6 0x2054016841b1562 0x9e011877f012e 0x6c426e83d70cf9) (w 0x7ec12f824f0f76 0x15cc2d782cf0576 0xc5404782510736 0x7451280170956)) (q (w 0x20ac5f28027058e 0x4cc0d381c71012 0x24244ea88df13b6 0x2054015802d001e) (w 0x297451984a1012e 0x3fc234846f08da 0x1dfc0bb8523143e 0xa422980070046))) (q (q (w 0xc045688ae6801f 0xa62f9876c804f 0x2d401480e50ced 0x34c08b83010c22) (w 0x1dd4001852501de 0x71c5f281c30ee2 0x8c40a82c70d16 0xff4264402b802e)) (q (w 0xc040dd8781005b 0x34c01481170cee 0xa600b800301de 0x2f43b6863511bd) (w 0x94438480b101ea 0x19430b80a9123a 0x5c01580290c7e 0x2ac43b087710c3e))))) (q (q (q (q (w 0x12c001841b0386 0x287c2918775001e 0x2054163868b000e 0x3d417e40298046) (w 0x1aa433780b10362 0x28dc180865f049a 0x20ac5f285950552 0x24742b08017016a)) (q (w 0x187c30881a7038e 0x8c40a868b0c2e 0x8c01482c709a2 0x1f144038b7c8057) (w 0x76c121850f1a4a 0xff4064855702b6 0x185c31f891d01a6 0xac23e807500ae))) (q (q (w 0xb1c1dc868b00da 0x1dd42918a1f102a 0x8c01484e309ce 0x1dfc02580070006) (w 0x14fc4be40298046 0xce07b85628057 0xac186867701ea 0x198401180030c32)) (q (w 0x20ac50f806b02d2 0x205400380d5107a 0x8c16386610052 0x10633084908057) (w 0x245c015860d0169 0x9c1fa402b8046 0xa2c148821f0512 0x179c03e864908fe)))) (q (q (q (w 0x24740c585570bca 0x198420d8b7f17a2 0x1040158023058e 0x20ac48b82c7107a) (w 0xa451d881501aa 0x8c2918007143e 0x7fa013c06b0c46 0x192433286630e3e)) (q (w 0x358c33b8297036e 0x178c40583bb077a 0x165450885570bc2 0x17242b581c717ca) (w 0xda015c55707ee 0xac412d80dd0066 0xc46f897d0646 0x2b840038a1f0a46))) (q (q (w 0xa40118a3b03b6 0x2352019c0170c46 0x117433b801d0122 0x186400b8033017a) (w 0x165450885230006 0x188c0e38be5058e 0x8c40a80291476 0xb1c50f802b123a)) (q (w 0x205420d8b7f17a2 0x8c29186231476 0x2d4003802900d6 0x8140f1401d8046) (w 0x287c306891d0a82 0x28ec40a841b17a2 0x9a4054402b8c46 0x10d41bd82570832))))))) (q (q (q (q (q (q (w 0x172410285dd002e 0x24742ab83f70a82 0x1b451d8a1f0a46 0x1442019c77502ee) (w 0x28cc69280330bee 0xac00e84e309ce 0x205420d8bd1004e 0x8c31187750a46)) (q (w 0x1ac014800f000e 0x9e07780be803b 0xb0c15480591979 0x17dc2fa8917016a) (w 0x202420584350bba 0xae163868b034e 0x1c9416b8251053d 0x235446f811f017a))) (q (q (w 0x24741fb81cf0616 0xc2688a330056 0x205434581db0f8a 0x8c0bb8065058e) (w 0x2c1be80208057 0x29c16681ed0496 0xf441f1811b015a 0xa4c23e802b099a)) (q (w 0x287c2918015001e 0x18fc0328a3b000e 0xc014806b004e 0x8c0bb801d0eea) (w 0x1dc2d480168057 0x2b4053825104d2 0xce03280d70202 0x276c512843b08c9)))) (q (q (q (w 0x14542e985dd0bea 0x24741dc8359086a 0xfec18580db07ee 0x76c3e28a1f08fa) (w 0x205434581a71012 0xde0118917058e 0x12401b81091935 0x92c05380390076)) (q (w 0xcc0ad8559023e 0xac06e80f50cee 0x28ec40a863f00ca 0x1dd4007800302ee) (w 0x9c00380150046 0x76014806b003a 0x1aec159832d01a1 0x1c8c05a85b70cbe))) (q (q (w 0x2c69282bf122e 0x1c5448e80390076 0x1dd43bf80890c2e 0x9e287881502ee) (w 0x9c31f80ef0059 0x13a400180150656 0x150a013c0230efe 0x1dd42ad8d250c22)) (q (w 0x9c011877f09d2 0xc040e486768053 0x12b435d80dd01ea 0xec28c830908aa) (w 0xa40f980350766 0x5dc3ba8003004e 0x9e011877f09d2 0xc041f48d391519))))) (q (q (q (q (w 0x37407a86770392 0xa62748003095a 0x2d4c1498cc90421 0xc01480ef01a6) (w 0x1dfc27481770eea 0x3244dd40298046 0x34c5a984c90772 0x323c359402b81de)) (q (w 0x1324266834d0776 0x124342402d8d1e 0xb40838ae305a6 0xe42ab81c717ca) (w 0x185c38a80a9123a 0xac31f852500ca 0xc34780290ab6 0x13a440a81770eea))) (q (q (w 0x8c29180270efe 0xa6003800f003a 0x149403286850151 0xb60bb87750c7e) (w 0xd607780f90055 0x19432286850475 0x3d40198676806f 0x29c12580208097)) (q (w 0xf441f1804f815a 0x19401b804b099a 0xcac01a863f005a 0xc0138029009a) (w 0x148c0bb8775000e 0x3c3bf84e9102a 0x13a00ec01d0046 0x161426c402780ca)))) (q (q (q (w 0x1a440f3891d0bb6 0x26c56d8677067e 0x34342822f0152 0xe423e80cb0596) (w 0x1d8c26484cd022e 0x2400e800f0006 0x1c50f80d301de 0xb1a014c0231476)) (q (w 0xa4274802d8306 0x10c4212861b002a 0x34941dc891700da 0x745a980070046) (w 0x129468c40298a1e 0x2f44115830b0b92 0x1a340ed841b0f8a 0x2f3c00b80c10cee))) (q (q (w 0x10641fb84350bba 0x242b782ab123a 0x28ec50f811f015e 0x245c2fe8dd4806b) (w 0x2b7c56d80410136 0x8dc2e1841b0cee 0x1a2401180030bba 0x1f1418e83228097)) (q (w 0x136104825d0f5a 0x2b6c027c5c30ced 0x10d41f8804d002e 0x28ec1dd80350096) (w 0x148c50f82c7099e 0x47c06480c70086 0x1b4015815b09d2 0x8c11a83b90052)))))) (q (q (q (q (q (w 0x3bc004800f000e 0x5dc069801d16a6 0xa601187750046 0xb42ce8637009d) (w 0x148c2878a1f0266 0x542a58d25122e 0x1dd400e8007012e 0x984106402b8046)) (q (w 0xe14114866904b6 0xda4144831f02b2 0x18dc33b8d5f052e 0x2384287859d0b26) (w 0xb1c307879d1036 0x148c01588df0306 0xa431f8045143e 0x349448b850f0006))) (q (q (w 0x1c04b80150a96 0xae0118775003a 0x2b8423e8d4b02cd 0xc5c10480db0106) (w 0x25f446a82c7096e 0xd6011897f11f2 0xfc42ee85850bb5 0x24741158465098e)) (q (w 0x7ec3e2880908fa 0x76c0d380db0cce 0x18dc33b86910972 0x1e74206859d0b26) (w 0x25f40b180350c1e 0x349448b802b11aa 0x1dd428780150a96 0x28ec0038a1f0a46)))) (q (q (q (w 0xae00e80970046 0x1c46a8163008d 0x40426440358046 0x3640248341004e) (w 0x19dc2e1811f0c8a 0x3c003879f1a16 0xc014863f0a46 0x8c01581770eea)) (q (w 0x640004043803a 0xb9c09981350326 0xa5c18685c30eca 0x148c07f8677006a) (w 0xc014863f008a 0x1c50f82a50ee2 0x12401b40018046 0xd0406c81170596))) (q (q (w 0x1c07a8ad70992 0x18fc0bb8775001e 0xac01180030052 0x10c00082c68033) (w 0xc2000c0190046 0x9dc00b40198f7a 0x177411c8031979e 0x45c00c83b9086a)) (q (w 0x2c1fb82d30596 0xec118891d0092 0x29c05486150072 0x56c088811f0496) (w 0x1c50f8523001e 0x19400e80971476 0x1dd400180290c7e 0x4015802302ee))))) (q (q (q (q (w 0x9422e85f08003 0x1854141891d018a 0x1dc0288049002e 0x29c013825104d2) (w 0x3d40808677015a 0x1c50f8523001e 0x19400e80971476 0x5dc00180290c7e)) (q (w 0x1dd400080d70056 0x7b408d40198046 0x2a2012c039015a 0x2c34282370df6) (w 0xf1c1dc80250092 0x740078019099a 0xc014863f00ca 0x36406b802b02ee))) (q (q (w 0x601187750002 0x143c6928a65122d 0xc3c48e40198eea 0x1c9401085dd0bee) (w 0x2f4456f8019086a 0x19429186890836 0x18a200cc1770eea 0x1c9448e85dd04a2)) (q (w 0x6400a8615086a 0x21c1258a3b002e 0x3c03b852500ba 0x1c50f8523003a) (w 0xb1c27184e70772 0xa431f806509d2 0x40bb87750006 0xc430340218046)))) (q (q (q (w 0x47c21a83f70bba 0x18543228111123a 0x1dd40328a1f002a 0x9e0118a3b02ee) (w 0x8c2ee86050081 0x44421a402b8d12 0xc60bb877500ca 0x54430e8019002d)) (q (w 0x9c01580310f22 0x4341188049122e 0x29c0548a3b0072 0xb1c03280210c36) (w 0x148c50f863f0772 0x139c274877502ee 0x8c014800109c6 0x7400780070006))) (q (q (w 0x33d2000c0230efe 0x1e1c186cb003e 0x4448e84130c7d 0x148c0fb86c50d9e) (w 0x8c00080070eea 0x1745ba40018006 0x201431f803b0b9e 0xf42658c3b0286)) (q (w 0x1dfc0018141047e 0x401181770eea 0x4e4069814e800f 0x4001863f060a) (w 0x3e01187750efe 0x1dd4007813d1261 0x63a008c0230002 0x7d43a0839b01ce)))))))) (q (q (q (w 0x1d443a981990336 0x65410783bf0ee2 0x18bc00d81c3044e 0x20540dd86930b52) (w 0x18c30a801700ee 0x5343bf80ff03b2 0x1dd40328045013a 0x67200cc5bd02ee)) (q (w 0x87440a847d0d26 0xf7406e8615098e 0x18640538017150e 0x102c02e8a330772) (w 0x44145801907e2 0x245c00586c30072 0xdbc1b583671476 0x287c3bf83430c2e))) (w 0x86c0bb8065000e 0x3c09e84e50cee 0x4600080230eea 0x0))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1761466),(1,1761415),(2,544759813058367015283199991921),(3,14698602610),(5,98967590600843),(6,98967590600851),(7,14429536370),(8,129207046406258),(9,214),(10,995415378846400626),(11,1425454),(17,1761473),(18,65289668865917098340262028),(22,1116998269093699676),(23,1053962173599563979),(25,34563112607570880476555191991879393335),(31,842273747042017394),(42,792727552393306248),(80,1544917903511620929131485825607250079560232416900128096371),(90,16107700336),(91,1058467423098429554),(120,16912441459),(125,64987621918987124745617555),(140,309519165923762285324668370958),(142,9187397375950341701768),(155,1917051),(178,4612231017211466883163),(187,1573008),(193,68727597850716),(208,563016481593032760),(211,27716960374),(232,100617193595030),(235,27918286966),(236,61057211016662830317445259),(273,39216931939441972540383522010923368584),(292,24181431311148993462222862),(297,132505379938449),(307,4612217505313005895728),(339,8892253978219175354504),(348,563016481593237611),(355,16644571256),(356,1135041810500321395),(360,931005871798895162593184219232),(380,7932928700348475007112),(388,7933018772341022417032),(404,8080597252170094690443),(428,138553095594014),(452,990897483688345739),(501,8707921661414691922035),(569,72845750544066088493457553),(584,1711436586065756268),(658,932350685781024902),(675,8006855301971831169081),(677,8523377665534265466995),(719,16443482227),(724,4501469454986541129742),(799,105562915291270),(803,12322906976431257542670),(827,1490998),(845,547222695745580433061920735368),(847,517514552801962505459857457288),(862,9187577545777181294761),(954,1573020),(959,1573016),(1034,15436611686),(1046,14020088508102268952667),(1163,16913006716),(1166,15705047146),(1295,14631305306),(1305,119311441690777),(1309,13825998926),(1326,116562259992721),(1384,968375087236792473),(1387,7969817691493336531089),(1391,3416445),(1431,14832279698),(1563,136905573990569),(1636,7969898747490334834833),(1736,4612194984015327526960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2242575 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x4406c80b70711 0x3c00080070efe 0x2052008c0230eea 0xee42d48223078e) (w 0x10d412881f11466 0x19dc0088137015a 0x1dc0ec8017007e 0x2c01c838901b2)) (q (w 0x149400a836b06ce 0x1c004800300c6 0x1dd40078065027a 0x8c0bb877f0002) (w 0x2b7c416897c8033 0x191c08c87a704b6 0x2d4303801908a6 0x5c008891d143e))) (q (q (w 0xdac51d807703b2 0x18c292836f122e 0x4f400380090006 0x40bb800f00ca) (w 0x2b200cc0230eea 0xe400c82530506 0xdac1b380d90016 0x18c29280150712)) (q (w 0x24003877f0006 0x3c0328001027a 0x5601181770eea 0xdbc1ac8d91122d) (w 0x28ec1fb8249010a 0x2d434f80d914ba 0x94414181ed08a6 0x2c01c8055014e)))) (q (q (q (w 0x84c10c805b002e 0x24740038a1f03f6 0x5dc03283670022 0x1dfc3ba800f027a) (w 0x1a7a00bc0010046 0xbc0f68a5d01b2 0x6601c80a7014a 0x17400c836b0015)) (q (w 0x441b38017002a 0x1c007813d00ca 0x5dc3ba877f0002 0xdac00040078046) (w 0x282007c0230eea 0x3c40bb80f503a2 0x1a243ba800106de 0x8c3bf84e9058e))) (q (q (w 0xa0c1534011800e 0x6842a3897c802b 0x287c2ee84d102ca 0xae448e832907d6) (w 0xb1c0088015016a 0x1c27384e91466 0x2c01c813d0012 0x245c0bb877f001e)) (q (w 0x8c3ba800106de 0x124456f81d68023 0xae448e83eb0bba 0x30dc16340178cc2) (w 0x1c33b8691002e 0x1dfc01c8015016a 0x1dd40bb800f0016 0x3d456b40158046))))) (q (q (q (q (w 0xedc1648014802f 0x5c00380f1122e 0x1dfc0bb800f0016 0x3641c440158046) (w 0xdbc3bf859f0592 0x143c01640198eea 0x1dfc01c8389023a 0xcc40a401b82ee)) (q (w 0x3c41ee83c7004a 0x6c06c83b90cee 0x4400a8917002e 0x1c007800b06de) (w 0x1dfc3ba836702ee 0xb4200ec0230002 0x60c50f854b0a2a 0x1c34a8661000a))) (q (q (w 0x1af2002c023016a 0x20ac00282c70676 0xee400e8473034e 0x6400d80d9165e) (w 0x5c33b8691002a 0xdbc48b80f10022 0x2c004800702ee 0x8c3bf877506ce)) (q (w 0x19da002c00f0002 0x245c56882670d22 0x114c05a836f06ae 0x29c128828303da) (w 0x86c02d8055123a 0xd9c0058039000a 0x5dc3ba877f0002 0x1600780070046)))) (q (q (w 0xe417c81ed0d35 0x34c1b3815b001a 0x1431f813901de 0x1dd43bf80010006) (w 0x16007802302ee 0xee400682a301f5 0x3bc0698cc90072 0x18fc51983090272)) (w 0x3c002806500da 0x8c3bf877502ee 0x980010006 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h16 h43 h79 h94 h95 h97 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3810,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1032,Z4165,Z1032,Z1032⟩,Z1877,Z2795⟩,⟨⟨Z317,Z3917,Z317,Z317⟩,Z1226,Z2083,(R Z3013 u114 114)⟩,⟨⟨Z593,(R Z3995 u43 43),Z593,Z593⟩,Z1394,Z2311,(R u63 Z3267 63)⟩,⟨⟨(R u16 Z790 16),Z4073,(R u16 Z790 16),(R u16 Z790 16)⟩,(R u94 Z1551 94),(R Z2620 u55 55),Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3841,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1072,(R u34 Z1922 34),(R u119 Z2855 119)⟩,⟨⟨Z395,Z3938,Z395,Z395⟩,Z1265,Z2117,Z3087⟩,⟨⟨Z621,Z4016,Z621,Z621⟩,Z1424,Z2345,Z3331⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z4103 u43 43),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2665,Z3665⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3875,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1151 u55 55),(R Z1982 u55 55),Z2920⟩,⟨⟨(R u65 Z443 65),Z3956,(R u65 Z443 65),(R u65 Z443 65)⟩,(R Z1311 u30 30),Z2200,(R u63 Z3126 63)⟩,⟨⟨Z654,Z4034,Z654,Z654⟩,Z1446,(R u63 Z2392 63),Z3473⟩,⟨⟨Z938,(R Z4122 u43 43),Z938,Z938⟩,(R Z1768 u43 43),Z2706,Z3737⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3899,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1200,Z2021,Z2966⟩,⟨⟨Z515,(R Z3973 u79 79),Z515,Z515⟩,Z1356,Z2252,(R u94 Z3222 94)⟩,⟨⟨(R u16 Z727 16),(R Z4054 u43 43),(R u16 Z727 16),(R u16 Z727 16)⟩,(R u94 Z1528 94),(R (R Z2537 u97 97) u114 114),Z3543⟩,⟨⟨(R u18 Z983 18),(R Z4140 u112 112),(R u18 Z983 18),(R u18 Z983 18)⟩,(R u98 Z1828 98),Z2756,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,Z1887,(R Z2802 u114 114)⟩,⟨⟨Z330,Z3922,Z330,Z330⟩,Z1231,Z2091,(R u63 Z3019 63)⟩,⟨⟨Z600,(R Z3999 u112 112),Z600,Z600⟩,Z1399,(R (R Z2325 u111 111) u125 125),(R u63 Z3271 63)⟩,⟨⟨(R u16 Z795 16),Z4077,(R u16 Z795 16),(R u16 Z795 16)⟩,(R u63 Z1562 63),Z2630,Z3619⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3854,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),(R u98 Z1938 98),Z2872⟩,⟨⟨(R Z403 u80 80),Z3942,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1274,(R u34 Z2131 34),Z3096⟩,⟨⟨Z628,Z4020,Z628,Z628⟩,Z1428,Z2363,Z3339⟩,⟨⟨(R u82 Z906 82),Z4109,(R u82 Z906 82),(R u82 Z906 82)⟩,(R u34 (R u1 Z1669 1) 34),Z2681,Z3683⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3879,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,(R u119 Z1990 119),Z2934⟩,⟨⟨(R u65 Z450 65),Z3960,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1323 82),(R (R Z2219 u111 111) u123 123),(R u63 Z3136 63)⟩,⟨⟨(R Z668 u79 79),(R Z4039 u43 43),(R Z668 u79 79),(R Z668 u79 79)⟩,Z1466,Z2440,Z3493⟩,⟨⟨Z952,Z4127,Z952,Z952⟩,Z1781,(R Z2721 u55 55),Z3745⟩⟩,⟨⟨⟨Z282,Z3903,Z282,Z282⟩,Z1211,Z2041,Z2972⟩,⟨⟨Z529,(R Z3978 u79 79),Z529,Z529⟩,Z1366,Z2259,(R u63 Z3233 63)⟩,⟨⟨(R u16 Z778 16),Z4059,(R u16 Z778 16),(R u16 Z778 16)⟩,(R u94 Z1533 94),(R u34 (R u18 Z2557 18) 34),Z3572⟩,⟨⟨(R u82 Z999 82),Z4153,(R u82 Z999 82),(R u82 Z999 82)⟩,(R u98 Z1839 98),Z2763,Z3789⟩⟩⟩,⟨⟨⟨⟨Z88,Z3830,Z88,Z88⟩,Z1051,Z1898,(R u127 (R u119 Z2840 119) 127)⟩,⟨⟨Z342,Z3928,Z342,Z342⟩,Z1242,Z2102,(R u63 Z3031 63)⟩,⟨⟨Z611,Z4007,Z611,Z611⟩,Z1404,Z2330,Z3317⟩,⟨⟨Z830,Z4083,Z830,Z830⟩,(R u63 Z1569 63),(R Z2644 u123 123),Z3635⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,(R u94 (R u82 Z1113 82) 94),(R u98 Z1948 98),(R Z2884 u55 55)⟩,⟨⟨(R u1 Z417 1),Z3946,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1283,(R u98 Z2151 98),Z3117⟩,⟨⟨Z633,(R Z4025 u112 112),Z633,Z633⟩,Z1433,Z2375,Z3422⟩,⟨⟨Z917,Z4113,Z917,Z917⟩,(R u34 (R Z1729 u2 2) 34),Z2691,Z3697⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1182,(R Z2006 u111 111),Z2948⟩,⟨⟨Z472,(R Z3964 u79 79),Z472,Z472⟩,(R u94 (R u82 Z1331 82) 94),Z2223,(R u63 Z3140 63)⟩,⟨⟨(R u94 Z707 94),Z4045,(R u94 Z707 94),(R u94 Z707 94)⟩,(R Z1470 u30 30),(R u16 Z2453 16),Z3521⟩,⟨⟨Z963,Z4131,Z963,Z963⟩,(R Z1795 u97 97),(R u119 Z2727 119),Z3760⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3908,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1215,Z2053,Z2991⟩,⟨⟨Z546,Z3982,Z546,Z546⟩,Z1375,Z2276,(R u63 Z3239 63)⟩,⟨⟨(R u16 Z782 16),Z4063,(R u16 Z782 16),(R u16 Z782 16)⟩,(R u94 Z1538 94),Z2596,Z3579⟩,⟨⟨(R u82 Z1009 82),Z4157,(R u82 Z1009 82),(R u82 Z1009 82)⟩,Z1852,Z2779,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3835,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1063,(R Z1904 u97 97),(R u127 (R u119 Z2847 119) 127)⟩,⟨⟨(R Z351 u79 79),Z3934,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1251,(R Z2111 u97 97),Z3074⟩,⟨⟨Z615,Z4011,Z615,Z615⟩,Z1415,Z2339,Z3323⟩,⟨⟨(R u18 (R u1 Z840 1) 18),Z4095,(R u18 (R u1 Z840 1) 18),(R u18 (R u1 Z840 1) 18)⟩,Z1606,Z2654,Z3644⟩⟩,⟨⟨⟨Z184,Z3866,Z184,Z184⟩,(R u82 Z1121 82),Z1959,Z2898⟩,⟨⟨Z429,Z3951,Z429,Z429⟩,(R u18 Z1290 18),(R u98 Z2160 98),(R Z3121 u123 123)⟩,⟨⟨Z650,Z4030,Z650,Z650⟩,Z1439,(R Z2379 u112 112),Z3460⟩,⟨⟨Z934,(R Z4118 u43 43),Z934,Z934⟩,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2697 u114 114),Z3726⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3895,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1189,Z2016,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z498,(R Z3969 u79 79),Z498,Z498⟩,Z1344,Z2242,(R Z3199 u30 30)⟩,⟨⟨(R u94 Z717 94),Z4049,(R u94 Z717 94),(R u94 Z717 94)⟩,(R u94 Z1479 94),Z2511,Z3538⟩,⟨⟨Z970,(R Z4136 u112 112),Z970,Z970⟩,(R u34 Z1802 34),Z2745,Z3764⟩⟩,⟨⟨⟨Z308,Z3913,Z308,Z308⟩,Z1222,(R Z2062 u112 112),Z2997⟩,⟨⟨Z558,Z3987,Z558,Z558⟩,(R (R Z1390 u95 95) u123 123),Z2300,(R u63 Z3246 63)⟩,⟨⟨(R u16 Z786 16),(R Z4068 u43 43),(R u16 Z786 16),(R u16 Z786 16)⟩,(R u94 Z1542 94),Z2608,Z3591⟩,⟨⟨Z1021,Z4161,Z1021,Z1021⟩,Z1867,Z2788,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1037,Z4166,Z1037,Z1037⟩,Z1880,Z2799⟩,⟨⟨Z318,Z3918,Z318,Z318⟩,Z1227,(R Z2085 u43 43),(R Z3015 u114 114)⟩,⟨⟨Z594,(R Z3996 u43 43),Z594,Z594⟩,Z1395,Z2320,(R u63 Z3268 63)⟩,⟨⟨(R u16 Z791 16),Z4074,(R u16 Z791 16),(R u16 Z791 16)⟩,(R u94 Z1552 94),(R u119 Z2621 119),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3847,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1074,(R u98 Z1932 98),Z2859⟩,⟨⟨Z398,Z3939,Z398,Z398⟩,Z1267,(R u34 Z2119 34),Z3092⟩,⟨⟨Z622,Z4017,Z622,Z622⟩,Z1425,Z2354,Z3333⟩,⟨⟨(R u18 (R Z900 u2 2) 18),Z4104,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,(R u34 (R u1 Z1663 1) 34),Z2670,Z3668⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3876,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1153 u55 55),(R Z1983 u55 55),Z2922⟩,⟨⟨(R u65 Z446 65),Z3957,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1316 82),Z2205,(R u63 Z3127 63)⟩,⟨⟨Z663,Z4035,Z663,Z663⟩,Z1447,(R u63 Z2396 63),Z3488⟩,⟨⟨Z948,(R Z4123 u43 43),Z948,Z948⟩,(R Z1770 u43 43),Z2707,Z3738⟩⟩,⟨⟨⟨Z244,Z3900,Z244,Z244⟩,Z1202,Z2025,Z2968⟩,⟨⟨Z518,(R Z3975 u79 79),Z518,Z518⟩,Z1361,Z2253,(R u94 Z3223 94)⟩,⟨⟨(R u16 Z729 16),Z4055,(R u16 Z729 16),(R u16 Z729 16)⟩,(R u94 Z1529 94),(R (R Z2538 u97 97) u114 114),Z3546⟩,⟨⟨(R u18 Z985 18),Z4143,(R u18 Z985 18),(R u18 Z985 18)⟩,(R u98 Z1829 98),Z2757,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3827,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1044,Z1888,(R Z2805 u114 114)⟩,⟨⟨Z332,Z3923,Z332,Z332⟩,Z1235,Z2093,(R u63 Z3023 63)⟩,⟨⟨Z601,(R Z4000 u112 112),Z601,Z601⟩,Z1400,(R (R Z2326 u111 111) u125 125),(R u63 Z3272 63)⟩,⟨⟨(R u16 Z796 16),Z4078,(R u16 Z796 16),(R u16 Z796 16)⟩,(R u63 Z1563 63),(R u119 Z2632 119),Z3620⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3858,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1089 18),(R u98 Z1942 98),(R Z2880 u55 55)⟩,⟨⟨(R Z404 u80 80),Z3943,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1277,(R u34 Z2134 34),Z3111⟩,⟨⟨Z630,Z4022,Z630,Z630⟩,Z1429,Z2364,Z3341⟩,⟨⟨(R u82 Z907 82),Z4110,(R u82 Z907 82),(R u82 Z907 82)⟩,(R u34 Z1719 34),Z2682,Z3684⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3880,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u119 Z1162 119),(R u119 Z1996 119),Z2935⟩,⟨⟨(R u65 Z452 65),(R Z3961 u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u94 (R u82 Z1325 82) 94),(R Z2220 u123 123),(R u63 Z3137 63)⟩,⟨⟨(R Z670 u79 79),Z4040,(R Z670 u79 79),(R Z670 u79 79)⟩,Z1467,Z2446,Z3495⟩,⟨⟨Z953,Z4128,Z953,Z953⟩,Z1789,(R Z2722 u55 55),Z3756⟩⟩,⟨⟨⟨Z287,Z3904,Z287,Z287⟩,Z1212,Z2043,Z2977⟩,⟨⟨(R Z534 u43 43),(R Z3979 u79 79),(R Z534 u43 43),(R Z534 u43 43)⟩,Z1367,Z2265,(R u63 Z3235 63)⟩,⟨⟨(R u16 Z779 16),Z4060,(R u16 Z779 16),(R u16 Z779 16)⟩,(R u94 Z1534 94),(R u34 (R u18 Z2560 18) 34),Z3574⟩,⟨⟨(R u82 Z1000 82),Z4154,(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u98 Z1840 98),Z2767,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3831,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1057,(R Z1899 u97 97),(R u127 (R u119 Z2841 119) 127)⟩,⟨⟨Z345,(R Z3929 u43 43),Z345,Z345⟩,Z1245,Z2103,(R u63 Z3036 63)⟩,⟨⟨(R Z612 u80 80),Z4008,(R Z612 u80 80),(R Z612 u80 80)⟩,Z1407,Z2331,Z3318⟩,⟨⟨(R u18 (R u1 Z833 1) 18),(R Z4085 u112 112),(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u63 Z1571 63),Z2647,Z3637⟩⟩,⟨⟨⟨Z172,Z3862,Z172,Z172⟩,(R u82 Z1115 82),(R u98 Z1949 98),(R u119 Z2886 119)⟩,⟨⟨(R u1 Z420 1),Z3947,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1285,(R u98 Z2152 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z634,Z4026,Z634,Z634⟩,Z1436,(R Z2376 u112 112),Z3427⟩,⟨⟨Z922,(R Z4114 u43 43),Z922,Z922⟩,(R u98 Z1735 98),Z2692,Z3703⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3884,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1184,Z2011,Z2958⟩,⟨⟨Z486,(R Z3965 u79 79),Z486,Z486⟩,(R u94 (R u82 Z1332 82) 94),Z2235,Z3177⟩,⟨⟨(R u94 Z714 94),Z4046,(R u94 Z714 94),(R u94 Z714 94)⟩,(R Z1471 u30 30),Z2456,Z3524⟩,⟨⟨Z966,Z4132,Z966,Z966⟩,(R Z1796 u97 97),(R u119 Z2729 119),Z3761⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3909 u112 112),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1216,Z2056,Z2992⟩,⟨⟨Z547,Z3984,Z547,Z547⟩,Z1381,Z2283,(R u63 Z3240 63)⟩,⟨⟨(R u16 Z783 16),Z4064,(R u16 Z783 16),(R u16 Z783 16)⟩,(R u94 Z1539 94),Z2597,Z3582⟩,⟨⟨(R u82 Z1010 82),Z4158,(R u82 Z1010 82),(R u82 Z1010 82)⟩,Z1854,Z2781,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3837,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1069,Z1905,(R u127 (R u119 Z2849 119) 127)⟩,⟨⟨(R Z352 u79 79),Z3935,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1259,(R Z2112 u97 97),Z3079⟩,⟨⟨(R Z616 u80 80),Z4012,(R Z616 u80 80),(R Z616 u80 80)⟩,Z1420,Z2341,Z3325⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4097,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u16 Z1623 16),Z2655,Z3649⟩⟩,⟨⟨⟨Z185,Z3868,Z185,Z185⟩,Z1129,Z1962,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z3952 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1297 18),(R u98 Z2161 98),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z651,Z4031,Z651,Z651⟩,Z1440,(R Z2381 u112 112),Z3462⟩,⟨⟨Z935,(R Z4119 u43 43),Z935,Z935⟩,Z1746,(R Z2699 u114 114),Z3732⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3896,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1191,Z2017,(R Z2962 u123 123)⟩,⟨⟨(R Z510 u66 66),(R (R Z3970 u43 43) u79 79),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1345,Z2243,(R Z3200 u30 30)⟩,⟨⟨(R Z719 u80 80),Z4050,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u94 Z1481 94),Z2512,Z3539⟩,⟨⟨(R u18 Z971 18),(R Z4137 u112 112),(R u18 Z971 18),(R u18 Z971 18)⟩,(R u34 Z1813 34),(R Z2751 u125 125),Z3765⟩⟩,⟨⟨⟨Z309,Z3914,Z309,Z309⟩,Z1223,(R Z2063 u112 112),Z2998⟩,⟨⟨(R Z559 u79 79),Z3988,(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1391 u123 123),Z2302,(R u63 (R Z3247 u55 55) 63)⟩,⟨⟨(R u16 Z787 16),Z4069,(R u16 Z787 16),(R u16 Z787 16)⟩,(R u94 Z1545 94),(R Z2615 u55 55),Z3593⟩,⟨⟨Z1023,Z4162,Z1023,Z1023⟩,Z1868,Z2789,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,Z4167,Z1038,Z1038⟩,Z1882,(R Z2800 u114 114)⟩,⟨⟨Z320,(R Z3919 u79 79),Z320,Z320⟩,Z1228,(R Z2086 u43 43),(R Z3016 u114 114)⟩,⟨⟨Z595,Z3997,Z595,Z595⟩,Z1397,(R (R Z2323 u111 111) u125 125),(R u63 Z3269 63)⟩,⟨⟨(R u16 Z792 16),Z4075,(R u16 Z792 16),(R u16 Z792 16)⟩,(R u63 Z1557 63),Z2623,Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3848,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,(R u98 Z1936 98),Z2870⟩,⟨⟨(R Z400 u80 80),(R Z3940 u79 79),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1268,(R u34 Z2122 34),Z3093⟩,⟨⟨Z624,Z4018,Z624,Z624⟩,Z1426,Z2361,Z3335⟩,⟨⟨(R u82 Z901 82),(R Z4105 u112 112),(R u82 Z901 82),(R u82 Z901 82)⟩,(R u34 (R u1 Z1666 1) 34),Z2673,Z3680⟩⟩,⟨⟨⟨Z194,Z3877,Z194,Z194⟩,(R Z1154 u55 55),(R Z1984 u55 55),Z2926⟩,⟨⟨(R u65 Z447 65),Z3958,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u94 (R u82 Z1319 82) 94),Z2211,(R u63 Z3128 63)⟩,⟨⟨Z664,Z4036,Z664,Z664⟩,Z1464,(R u63 Z2398 63),Z3489⟩,⟨⟨Z949,(R Z4124 u112 112),Z949,Z949⟩,Z1777,Z2708,Z3739⟩⟩,⟨⟨⟨Z275,Z3901,Z275,Z275⟩,Z1208,Z2028,Z2969⟩,⟨⟨Z520,(R Z3976 u79 79),Z520,Z520⟩,Z1363,Z2257,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z735,(R Z4056 u112 112),Z735,Z735⟩,(R u94 Z1530 94),(R (R Z2539 u97 97) u114 114),Z3553⟩,⟨⟨(R u82 Z997 82),Z4145,(R u82 Z997 82),(R u82 Z997 82)⟩,(R u98 Z1836 98),Z2761,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3828,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1046,Z1892,(R u127 (R u119 Z2834 119) 127)⟩,⟨⟨Z333,Z3924,Z333,Z333⟩,Z1236,Z2094,(R u63 Z3025 63)⟩,⟨⟨Z606,Z4003,Z606,Z606⟩,Z1401,(R (R Z2328 u111 111) u125 125),(R u63 Z3273 63)⟩,⟨⟨(R u16 Z797 16),Z4079,(R u16 Z797 16),(R u16 Z797 16)⟩,(R u63 Z1566 63),(R u119 Z2633 119),Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1103 82),(R u98 Z1943 98),(R Z2881 u55 55)⟩,⟨⟨(R Z405 u80 80),Z3944,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1280,(R u98 Z2145 98),Z3112⟩,⟨⟨Z631,(R Z4023 u43 43),Z631,Z631⟩,Z1430,Z2365,Z3403⟩,⟨⟨(R u82 Z910 82),Z4111,(R u82 Z910 82),(R u82 Z910 82)⟩,(R u34 Z1720 34),Z2683,Z3686⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3881,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u119 Z1174 119),(R u119 Z2000 119),Z2938⟩,⟨⟨Z455,(R Z3962 u79 79),Z455,Z455⟩,(R u82 Z1328 82),(R (R Z2221 u111 111) u123 123),(R u63 Z3138 63)⟩,⟨⟨Z671,(R Z4041 u112 112),Z671,Z671⟩,(R Z1468 u30 30),(R u16 Z2448 16),Z3496⟩,⟨⟨Z960,Z4129,Z960,Z960⟩,Z1790,(R Z2724 u55 55),Z3758⟩⟩,⟨⟨⟨Z288,Z3906,Z288,Z288⟩,Z1213,Z2044,Z2978⟩,⟨⟨Z541,(R Z3980 u79 79),Z541,Z541⟩,Z1369,Z2269,(R u63 Z3236 63)⟩,⟨⟨(R u16 Z780 16),Z4061,(R u16 Z780 16),(R u16 Z780 16)⟩,(R u94 Z1535 94),(R u34 (R u18 Z2561 18) 34),Z3575⟩,⟨⟨(R u82 Z1007 82),Z4155,(R u82 Z1007 82),(R u82 Z1007 82)⟩,(R u98 Z1841 98),Z2768,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3832,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1058,(R Z1901 u97 97),(R u127 (R u119 Z2843 119) 127)⟩,⟨⟨(R Z347 u79 79),Z3930,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1247,Z2106,Z3071⟩,⟨⟨(R Z613 u80 80),Z4009,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1412,Z2332,Z3319⟩,⟨⟨(R u18 (R u1 Z836 1) 18),Z4091,(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,(R u63 Z1572 63),Z2652,Z3639⟩⟩,⟨⟨⟨Z174,Z3863,Z174,Z174⟩,(R u94 (R u82 Z1119 82) 94),Z1955,(R u119 Z2891 119)⟩,⟨⟨(R u1 Z424 1),Z3949,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1286,(R u98 Z2154 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z637,Z4028,Z637,Z637⟩,Z1437,(R Z2377 u112 112),Z3428⟩,⟨⟨Z924,(R (R Z4115 u43 43) u112 112),Z924,Z924⟩,(R u98 Z1736 98),Z2693,Z3704⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3885,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1186,Z2013,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z489,(R Z3966 u79 79),Z489,Z489⟩,Z1341,Z2239,Z3194⟩,⟨⟨Z715,Z4047,Z715,Z715⟩,Z1473,Z2488,Z3525⟩,⟨⟨Z967,(R Z4133 u112 112),Z967,Z967⟩,Z1799,(R u119 Z2738 119),Z3762⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3910,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1217,(R Z2058 u112 112),Z2994⟩,⟨⟨Z548,Z3985,Z548,Z548⟩,(R Z1388 u95 95),Z2297,(R u63 Z3242 63)⟩,⟨⟨(R u16 Z784 16),Z4065,(R u16 Z784 16),(R u16 Z784 16)⟩,(R u94 Z1540 94),Z2602,Z3585⟩,⟨⟨(R u82 Z1011 82),Z4159,(R u82 Z1011 82),(R u82 Z1011 82)⟩,Z1855,Z2782,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3839,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1070,(R u34 Z1910 34),(R u127 (R u119 Z2850 119) 127)⟩,⟨⟨Z353,Z3936,Z353,Z353⟩,Z1262,(R Z2114 u97 97),Z3085⟩,⟨⟨(R Z617 u80 80),Z4013,(R Z617 u80 80),(R Z617 u80 80)⟩,Z1421,Z2342,Z3327⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z4099,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,(R Z1628 u30 30),Z2656,Z3651⟩⟩,⟨⟨⟨Z186,Z3873,Z186,Z186⟩,Z1130,Z1971,Z2912⟩,⟨⟨(R u65 Z437 65),Z3953,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1303 18),Z2166,(R Z3123 u128 128)⟩,⟨⟨Z652,Z4032,Z652,Z652⟩,Z1441,(R u63 Z2385 63),Z3465⟩,⟨⟨Z936,(R Z4120 u43 43),Z936,Z936⟩,Z1752,Z2700,Z3733⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3897 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1192,Z2019,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z512,(R Z3971 u79 79),Z512,Z512⟩,Z1350,(R Z2245 u43 43),(R Z3201 u30 30)⟩,⟨⟨(R u16 Z725 16),Z4051,(R u16 Z725 16),(R u16 Z725 16)⟩,(R (R Z1499 u95 95) u125 125),Z2513,Z3540⟩,⟨⟨(R u18 Z972 18),(R Z4138 u112 112),(R u18 Z972 18),(R u18 Z972 18)⟩,(R u98 Z1826 98),Z2753,Z3771⟩⟩,⟨⟨⟨Z310,Z3915,Z310,Z310⟩,Z1224,Z2064,Z3003⟩,⟨⟨(R Z564 u79 79),Z3991,(R Z564 u79 79),(R Z564 u79 79)⟩,(R (R Z1392 u95 95) u123 123),Z2307,(R u63 Z3265 63)⟩,⟨⟨(R u16 Z788 16),(R Z4070 u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,(R u94 Z1546 94),(R Z2616 u55 55),Z3594⟩,⟨⟨Z1025,Z4163,Z1025,Z1025⟩,Z1874,Z2793,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1039,Z1886,(R Z2801 u114 114)⟩,⟨⟨Z329,Z3921,Z329,Z329⟩,Z1230,(R Z2088 u43 43),(R Z3017 u114 114)⟩,⟨⟨Z599,Z3998,Z599,Z599⟩,Z1398,(R Z2324 u111 111),(R u63 Z3270 63)⟩,⟨⟨(R u16 Z793 16),Z4076,(R u16 Z793 16),(R u16 Z793 16)⟩,(R u63 Z1560 63),(R u119 Z2626 119),Z3617⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3849,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1077 18),(R u98 Z1937 98),Z2871⟩,⟨⟨(R Z401 u80 80),Z3941,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1273,(R u34 Z2125 34),Z3094⟩,⟨⟨Z626,Z4019,Z626,Z626⟩,Z1427,Z2362,Z3337⟩,⟨⟨(R u82 Z902 82),Z4108,(R u82 Z902 82),(R u82 Z902 82)⟩,(R u34 (R u1 Z1668 1) 34),Z2678,Z3682⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3878,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1155 u55 55),Z1985,Z2933⟩,⟨⟨(R u65 Z449 65),Z3959,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1322 82),(R (R Z2217 u111 111) u123 123),(R u63 Z3135 63)⟩,⟨⟨(R Z667 u79 79),Z4038,(R Z667 u79 79),(R Z667 u79 79)⟩,Z1465,(R u63 Z2402 63),Z3491⟩,⟨⟨Z951,Z4125,Z951,Z951⟩,Z1780,Z2710,Z3741⟩⟩,⟨⟨⟨Z277,Z3902,Z277,Z277⟩,Z1210,Z2031,Z2971⟩,⟨⟨Z524,(R Z3977 u79 79),Z524,Z524⟩,Z1364,Z2258,(R u63 Z3232 63)⟩,⟨⟨Z750,Z4057,Z750,Z750⟩,(R u94 Z1532 94),(R u34 (R u18 Z2551 18) 34),Z3566⟩,⟨⟨(R u82 Z998 82),Z4149,(R u82 Z998 82),(R u82 Z998 82)⟩,(R u98 Z1837 98),Z2762,Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3829,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1048,Z1893,(R u127 (R u119 Z2837 119) 127)⟩,⟨⟨Z336,Z3925,Z336,Z336⟩,Z1239,Z2096,(R u63 Z3029 63)⟩,⟨⟨Z607,Z4006,Z607,Z607⟩,Z1403,Z2329,(R u63 Z3274 63)⟩,⟨⟨(R u16 Z798 16),(R Z4081 u43 43),(R u16 Z798 16),(R u16 Z798 16)⟩,(R u63 Z1568 63),Z2636,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u94 (R u82 Z1107 82) 94),(R u98 Z1944 98),(R Z2883 u55 55)⟩,⟨⟨Z406,Z3945,Z406,Z406⟩,Z1282,(R u98 Z2148 98),Z3113⟩,⟨⟨Z632,Z4024,Z632,Z632⟩,Z1432,Z2374,Z3408⟩,⟨⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z4112,(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,(R u34 Z1723 34),Z2690,Z3688⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3882,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1176 u95 95),(R u119 Z2003 119),Z2946⟩,⟨⟨Z459,(R Z3963 u79 79),Z459,Z459⟩,(R u82 Z1329 82),(R (R Z2222 u111 111) u123 123),(R u63 Z3139 63)⟩,⟨⟨(R u94 Z703 94),Z4044,(R u94 Z703 94),(R u94 Z703 94)⟩,(R Z1469 u30 30),(R u16 Z2450 16),Z3500⟩,⟨⟨Z961,Z4130,Z961,Z961⟩,Z1792,(R Z2726 u55 55),Z3759⟩⟩,⟨⟨⟨Z293,(R Z3907 u43 43),Z293,Z293⟩,Z1214,Z2047,Z2990⟩,⟨⟨Z542,Z3981,Z542,Z542⟩,Z1370,(R Z2275 u112 112),(R u63 Z3237 63)⟩,⟨⟨(R u16 Z781 16),Z4062,(R u16 Z781 16),(R u16 Z781 16)⟩,(R u94 Z1536 94),Z2594,Z3577⟩,⟨⟨(R u82 Z1008 82),Z4156,(R u82 Z1008 82),(R u82 Z1008 82)⟩,Z1850,Z2778,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3833,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1059,(R Z1903 u97 97),(R u127 (R u119 Z2846 119) 127)⟩,⟨⟨(R Z350 u79 79),(R Z3931 u112 112),(R Z350 u79 79),(R Z350 u79 79)⟩,Z1248,Z2109,Z3073⟩,⟨⟨(R Z614 u80 80),Z4010,(R Z614 u80 80),(R Z614 u80 80)⟩,Z1413,Z2333,Z3321⟩,⟨⟨(R u18 (R u1 Z838 1) 18),Z4093,(R u18 (R u1 Z838 1) 18),(R u18 (R u1 Z838 1) 18)⟩,(R u63 Z1573 63),Z2653,Z3641⟩⟩,⟨⟨⟨Z175,Z3864,Z175,Z175⟩,(R u94 (R u82 Z1120 82) 94),Z1958,(R u119 Z2892 119)⟩,⟨⟨(R u1 Z426 1),(R Z3950 u43 43),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,(R u98 Z2157 98),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z639,Z4029,Z639,Z639⟩,Z1438,(R Z2378 u112 112),Z3445⟩,⟨⟨Z926,(R Z4116 u43 43),Z926,Z926⟩,(R u98 Z1739 98),(R Z2696 u114 114),Z3706⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3886,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1187,Z2014,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z497,(R Z3967 u79 79),Z497,Z497⟩,Z1343,Z2240,Z3198⟩,⟨⟨(R u94 Z716 94),Z4048,(R u94 Z716 94),(R u94 Z716 94)⟩,(R u94 Z1478 94),Z2499,Z3536⟩,⟨⟨Z969,(R Z4135 u112 112),Z969,Z969⟩,(R u34 Z1801 34),(R u119 Z2739 119),Z3763⟩⟩,⟨⟨⟨Z300,Z3912,Z300,Z300⟩,Z1218,(R Z2061 u112 112),Z2995⟩,⟨⟨Z554,Z3986,Z554,Z554⟩,(R (R Z1389 u95 95) u123 123),Z2299,(R u63 Z3243 63)⟩,⟨⟨(R u16 Z785 16),Z4067,(R u16 Z785 16),(R u16 Z785 16)⟩,(R u94 Z1541 94),Z2603,Z3589⟩,⟨⟨(R u82 Z1012 82),Z4160,(R u82 Z1012 82),(R u82 Z1012 82)⟩,Z1866,Z2787,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3840,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1071,(R u34 Z1911 34),(R u127 (R u119 Z2852 119) 127)⟩,⟨⟨Z392,Z3937,Z392,Z392⟩,Z1264,(R Z2115 u97 97),Z3086⟩,⟨⟨Z618,Z4014,Z618,Z618⟩,Z1423,Z2343,Z3328⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z4101,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,(R u94 Z1643 94),Z2664,Z3661⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3874,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1141,(R Z1979 u55 55),Z2914⟩,⟨⟨(R u65 Z440 65),Z3955,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u18 Z1308 18),Z2198,(R u63 Z3125 63)⟩,⟨⟨Z653,Z4033,Z653,Z653⟩,Z1442,(R u63 Z2390 63),Z3467⟩,⟨⟨Z937,(R Z4121 u43 43),Z937,Z937⟩,Z1765,Z2705,Z3735⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3898,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1197,Z2020,Z2965⟩,⟨⟨Z513,(R (R Z3972 u79 79) u112 112),Z513,Z513⟩,Z1355,(R Z2247 u43 43),(R u94 Z3221 94)⟩,⟨⟨(R u16 Z726 16),Z4053,(R u16 Z726 16),(R u16 Z726 16)⟩,(R u94 Z1527 94),Z2525,Z3542⟩,⟨⟨(R u18 Z981 18),(R Z4139 u112 112),(R u18 Z981 18),(R u18 Z981 18)⟩,(R u98 Z1827 98),Z2755,Z3773⟩⟩,⟨⟨⟨Z314,Z3916,Z314,Z314⟩,Z1225,Z2070,Z3004⟩,⟨⟨Z565,Z3994,Z565,Z565⟩,(R (R Z1393 u95 95) u123 123),Z2309,(R u63 Z3266 63)⟩,⟨⟨(R u16 Z789 16),Z4071,(R u16 Z789 16),(R u16 Z789 16)⟩,(R u94 Z1548 94),(R Z2619 u55 55),Z3595⟩,⟨⟨Z1027,Z4164,Z1027,Z1027⟩,Z1875,Z2794,Z3809⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
