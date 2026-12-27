import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2242575 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443187381) (lf 1044962122311188646) (lf 105563317338136)) (node (lf 114908697059469) (lf 4362592311) (lf 134156727894226) (lf 11677491246)) (node (lf 10537361557) (lf 14832738445) (lf 3285391) (lf 16107044965)) (node (lf 1400875) (lf 14430052505) (lf 3359083) (lf 1400875))) (node (node (lf 11208417415) (lf 101167352037526) (lf 13355992207901063921738) (lf 100066027552796)) (node (lf 14161207443) (lf 696387) (lf 1135043461982617780) (lf 12214640694)) (node (lf 4362313753) (lf 62127843434573) (lf 3309867) (lf 4362313753)) (node (lf 26941189349415) (lf 120960977617098) (lf 3473779) (lf 26941189349415))) (node (node (lf 13624270987) (lf 106115288719513) (lf 1080994218401956012) (lf 10603749406)) (node (lf 118209782145171) (lf 127008023044231) (lf 8389615731) (lf 138551351017536)) (node (lf 1482921) (lf 63228026200147) (lf 3375425) (lf 1482921)) (node (lf 106114751783085) (lf 121510733389981) (lf 3473789) (lf 106114751783085))) (node (node (lf 113809185431691) (lf 11946770586) (lf 13577380161132188991568) (lf 548899)) (node (lf 87421711769747) (lf 129207314784459) (lf 1056863) (lf 133054732320846)) (node (lf 8486322024707362447522) (lf 16443416787) (lf 3391835) (lf 8486322024707362447522)) (node (lf 63225610018867) (lf 133606435250403) (lf 9664225296) (lf 63225610018867)))) (node (node (node (lf 1204363) (lf 34638441930791) (lf 66528037642313) (lf 119856968712216)) (node (lf 936828446616682632) (lf 4228309023) (lf 2007157) (lf 11677769774)) (node (lf 87421510402190) (lf 12322848423588720623630) (lf 3482023) (lf 136354877866086)) (node (lf 11611234443) (lf 1646745) (lf 3506539) (lf 11611234443))) (node (node (lf 84122371432583) (lf 35737953558569) (lf 15906726115) (lf 14362574876)) (node (lf 954862087250813074) (lf 1745097) (lf 7986896999) (lf 133053121708086)) (node (lf 352291) (lf 114912858316945) (lf 3506479) (lf 352291)) (node (lf 11142112669538808283150) (lf 990912328639266970) (lf 3408249) (lf 11142112669538808283150))) (node (node (lf 7453250302387237781643) (lf 136901614297241) (lf 1974503) (lf 126454441230366)) (node (lf 118209782145159) (lf 7047028807) (lf 8255332443) (lf 827459)) (node (lf 30239724199943) (lf 118211795902611) (lf 3195205) (lf 30239724199943)) (node (lf 106114751783057) (lf 14832738461) (lf 3441023) (lf 106114751783057))) (node (node (lf 96217938927759) (lf 2072769) (lf 16175177937) (lf 14631067738)) (node (lf 10537361555) (lf 129207314768011) (lf 1007679) (lf 15436791910)) (node (lf 1384489) (lf 16443482325) (lf 3318163) (lf 1384489)) (node (lf 16308936883) (lf 827491) (lf 126453501706256) (lf 16308936883)))) (node (node (node (lf 1105927) (lf 93696104730988573316399126) (lf 1117024664621465800) (lf 131951596797976)) (node (lf 936845489248239752) (lf 4362543153) (lf 68727597867061) (lf 133052584837166)) (node (lf 87421510402190) (lf 114912858267791) (lf 3490079) (lf 136355146301546)) (node (lf 15771984011) (lf 1794139) (lf 3408241) (lf 15771984011))) (node (node (lf 900803498022609030) (lf 66524279136281) (lf 1941613) (lf 131951865233436)) (node (lf 87421443301523) (lf 56630151028807) (lf 66528306077753) (lf 113262583201856)) (node (lf 1400995) (lf 14027448465) (lf 3359031) (lf 1400995)) (node (lf 792729753094504590) (lf 68725718605853) (lf 3506553) (lf 792729753094504590))) (node (node (lf 918828892453732493) (lf 136902151184553) (lf 1925327) (lf 136350046027806)) (node (lf 10268893333) (lf 1712329) (lf 14020102025499227619436) (lf 16241279043)) (node (lf 96218610196615) (lf 133605092909203) (lf 3359055) (lf 96218610196615)) (node (lf 132503030833297) (lf 6376087583) (lf 83572547584016) (lf 132503030833297))) (node (node (lf 113811198697611) (lf 2072749) (lf 1990771) (lf 15704809578)) (node (lf 10671579283) (lf 14027432139) (lf 14093889000144529768510) (lf 16644751480)) (node (lf 15637749927) (lf 118211594469526) (lf 3342691) (lf 15637749927)) (node (lf 16308920467) (lf 1892455) (lf 136349106503696) (lf 16308920467)))) (node (node (node (lf 13355786375) (lf 100617327796375) (lf 1925227) (lf 86871887822876)) (node (lf 10134659219) (lf 581699) (lf 139104664576213) (lf 12214362166)) (node (lf 2080579601) (lf 13893197967) (lf 3309861) (lf 138554572243056)) (node (lf 1450157) (lf 104576584825608357357895706) (lf 3539313) (lf 1450157))) (node (node (lf 9597722763) (lf 66524279021593) (lf 139104127639757) (lf 10940039198)) (node (lf 100615582834823) (lf 118211393167559) (lf 13872528070710259417144) (lf 128655746220096)) (node (lf 1384611) (lf 14027399313) (lf 3522871) (lf 1384611)) (node (lf 62126769446959) (lf 14832853149) (lf 3375485) (lf 62126769446959))) (node (node (lf 43433863553039) (lf 1466539) (lf 1695919) (lf 12214255651)) (node (lf 1269787) (lf 1663051) (lf 16980484317) (lf 119860592590926)) (node (lf 100617059360903) (lf 1089990970819895442) (lf 3490127) (lf 100617059360903)) (node (lf 132504104607889) (lf 1859683) (lf 10939924496) (lf 132504104607889))) (node (node (lf 113811198828687) (lf 12953428125) (lf 111830139851395168316571698) (lf 16644333688)) (node (lf 14698143899) (lf 14832771277) (lf 8658034801) (lf 131956025983066)) (node (lf 12416524425) (lf 1761481) (lf 3457383) (lf 12416524425)) (node (lf 12416622771) (lf 13208400238163494748198) (lf 10200834072) (lf 12416622771))))) (node (node (node (node (lf 1138823) (lf 1482901) (lf 1908841) (lf 10201096216)) (node (lf 97316511015049) (lf 4362592303) (lf 134156727894194) (lf 113261375242286)) (node (lf 990878240020267148) (lf 8707854109071898132620) (lf 3293443) (lf 128658296356966)) (node (lf 58827026571307) (lf 2040021) (lf 3391851) (lf 58827026571307))) (node (node (lf 13355901063) (lf 100617260679318) (lf 13355992207901063921706) (lf 105563585773596)) (node (lf 12013756563) (lf 696393) (lf 8121147507) (lf 126456051843126)) (node (lf 4362313745) (lf 62127843434569) (lf 3359023) (lf 4362313745)) (node (lf 11142112670088899674150) (lf 990912328639266970) (lf 3506547) (lf 11142112670088899674150))) (node (node (lf 11476885643) (lf 136902151184567) (lf 1135037413930401964) (lf 113260301500446)) (node (lf 100615985488007) (lf 1035941177416278150) (lf 8389615723) (lf 13825065027)) (node (lf 1482925) (lf 12470512450370236071954) (lf 3473729) (lf 1482925)) (node (lf 97318524526737) (lf 16980353237) (lf 3359103) (lf 97318524526737))) (node (node (lf 87420906365063) (lf 1581237) (lf 13577380161132188991536) (lf 1335363)) (node (lf 87421711769739) (lf 120410282221707) (lf 1056831) (lf 136353267253326)) (node (lf 8486285992611741450374) (lf 1810645) (lf 3440987) (lf 8486285992611741450374)) (node (lf 11289920812058490978322) (lf 128658297348258) (lf 113259361976336) (lf 11289920812058490978322)))) (node (node (node (lf 1335435) (lf 93696104730989123407855654) (lf 66528037642281) (lf 10201374744)) (node (lf 7674638247921714299016) (lf 4228243487) (lf 68727597867123) (lf 126455514972206)) (node (lf 10671571094) (lf 12322848423588720590862) (lf 3514795) (lf 138553901154406)) (node (lf 15772000427) (lf 2039961) (lf 3539307) (lf 15772000427))) (node (node (lf 92918464454791) (lf 35737953558553) (lf 15772442795) (lf 119857237147676)) (node (lf 954862087519248530) (lf 1745101) (lf 7986896951) (lf 136351656640566)) (node (lf 417827) (lf 14027448521) (lf 3522863) (lf 417827)) (node (lf 11879702699) (lf 120410617757850) (lf 3424633) (lf 11879702699))) (node (node (lf 95118293082253) (lf 106115288703129) (lf 1974479) (lf 128653464518686)) (node (lf 7895918115861830975622) (lf 14027399367) (lf 8255266907) (lf 15435874371)) (node (lf 56628540203047) (lf 133605361361107) (lf 3293509) (lf 56628540203047)) (node (lf 132504104607919) (lf 16980353181) (lf 3473791) (lf 132504104607919))) (node (node (lf 113810124972175) (lf 1482909) (lf 16175145137) (lf 15435874339)) (node (lf 120407060603027) (lf 1053955576194228362) (lf 974943) (lf 15705227370)) (node (lf 11879653543) (lf 14430134471) (lf 3514795) (lf 11879653543)) (node (lf 12282388627) (lf 860261) (lf 128652524994576) (lf 12282388627)))) (node (node (node (lf 4765048839) (lf 101717107957927) (lf 1080992019110232232) (lf 133051108442136)) (node (lf 1204243) (lf 11806492703664705568816) (lf 112434676557187076642734132) (lf 136351119769646)) (node (lf 2080612377) (lf 14027448463) (lf 3522847) (lf 138554169589866)) (node (lf 8633859947400709554314) (lf 51133398278219) (lf 3441009) (lf 8633859947400709554314))) (node (node (lf 900812294115631238) (lf 66524816023605) (lf 68727060930667) (lf 133051376877596)) (node (lf 87421443301511) (lf 56630151012359) (lf 13872528070710259515496) (lf 14362869824)) (node (lf 1466531) (lf 16174948557) (lf 3424567) (lf 1466531)) (node (lf 1450033) (lf 14832853205) (lf 3539321) (lf 1450033))) (node (node (lf 1171471) (lf 136901614182553) (lf 1925295) (lf 138549069316126)) (node (lf 10268893321) (lf 1908937) (lf 14020102025499227619420) (lf 16643981379)) (node (lf 127005338443943) (lf 133605361344659) (lf 3408207) (lf 127005338443943)) (node (lf 106114751733905) (lf 6375989279) (lf 85771570872336) (lf 106114751733905))) (node (node (lf 96217938911367) (lf 2072733) (lf 111830139851395719213367378) (lf 16107462768)) (node (lf 120407194820755) (lf 14832738507) (lf 8658067577) (lf 16913186940)) (node (lf 12416589993) (lf 1761493) (lf 3359079) (lf 12416589993)) (node (lf 8929043885775664726162) (lf 13208400238713586335814) (lf 138548129792016) (lf 8929043885775664726162)))) (node (node (node (lf 10134610055) (lf 101167352135846) (lf 59930565173291) (lf 10469269532)) (node (lf 10403094675) (lf 614467) (lf 139104664576181) (lf 113261912113206)) (node (lf 4362330137) (lf 13893165199) (lf 3326245) (lf 136355683172466)) (node (lf 1417357) (lf 104576584825607806998102042) (lf 3359091) (lf 1417357))) (node (node (lf 10403029131) (lf 106115288719541) (lf 130307900154029) (lf 95668115193886)) (node (lf 118209782161559) (lf 113812943986823) (lf 16712114361) (lf 131954281152576)) (node (lf 1417379) (lf 16174948497) (lf 3211583) (lf 1417379)) (node (lf 62125695688721) (lf 139103053766869) (lf 3391869) (lf 62125695688721))) (node (node (lf 43433863667727) (lf 1466523) (lf 1080992568866095278) (lf 12215148598)) (node (lf 50029859676187) (lf 58829979639883) (lf 139104597410012) (lf 126457662455886)) (node (lf 127005875364007) (lf 1744981) (lf 3539279) (lf 127005875364007)) (node (lf 7084346957107568115856) (lf 63229100089443) (lf 95667175669776) (lf 7084346957107568115856))) (node (node (lf 7600842263877932630150) (lf 16980123821) (lf 134706483716307) (lf 16912769148)) (node (lf 14698111123) (lf 15906513101) (lf 8658034753) (lf 133055537627226)) (node (lf 15637881001) (lf 2040023) (lf 3506535) (lf 15637881001)) (node (lf 1482931) (lf 15504007367) (lf 10939990040) (lf 1482931))))) (node (node (node (node (lf 1204359) (lf 2007221) (lf 66528037642343) (lf 113259898847256)) (node (lf 114910844559503) (lf 4362592287) (lf 134156727763122) (lf 14362722350)) (node (lf 1302559) (lf 1695823) (lf 3350935) (lf 131956831289446)) (node (lf 10994736873683535806474) (lf 1745049) (lf 3441003) (lf 10994736873683535806474))) (node (node (lf 13356032135) (lf 1515577) (lf 13355992207901063725098) (lf 10469531676)) (node (lf 14161240211) (lf 11953940565911115726914) (lf 8121147495) (lf 128655075131446)) (node (lf 4362280977) (lf 62127843434513) (lf 3440943) (lf 4362280977)) (node (lf 11142112670088899674126) (lf 120960977617050) (lf 3277173) (lf 11142112670088899674126))) (node (node (lf 13624369291) (lf 101717107875993) (lf 1135039063399170220) (lf 14362591262)) (node (lf 118208171532423) (lf 1035945575462789254) (lf 8389615707) (lf 1753155)) (node (lf 98967590600866) (lf 120410953392339) (lf 3522881) (lf 98967590600866)) (node (lf 106114751783081) (lf 14832803997) (lf 3383707) (lf 106114751783081))) (node (node (lf 96216999387271) (lf 1581229) (lf 13577380161132188794928) (lf 13825761358)) (node (lf 10671595675) (lf 129207314800843) (lf 1007735) (lf 138552290541646)) (node (lf 8486322021408760414342) (lf 2007253) (lf 3473755) (lf 8486322021408760414342)) (node (lf 12282405043) (lf 133056343859362) (lf 14362476560) (lf 12282405043)))) (node (node (node (lf 1335443) (lf 93696104730989123407855638) (lf 108807751456828358694338600) (lf 126454038577176)) (node (lf 936845489248256140) (lf 11732417495893667069982) (lf 66528306159701) (lf 128654538260526)) (node (lf 10671571086) (lf 12322848423038629232654) (lf 3547567) (lf 131957099724906)) (node (lf 11745452171) (lf 16711753881) (lf 3285391) (lf 11745452171))) (node (node (lf 92919001325703) (lf 66524816023607) (lf 15772246187) (lf 126454307012636)) (node (lf 1237015) (lf 14228750536) (lf 7986798647) (lf 138550679928886)) (node (lf 811043) (lf 114912858284177) (lf 3277107) (lf 811043)) (node (lf 11745452175) (lf 1810525) (lf 3449251) (lf 11745452175))) (node (node (lf 918828891648401546) (lf 136902151184565) (lf 1974447) (lf 131951999451166)) (node (lf 7896026202252887867526) (lf 1646791) (lf 2072701) (lf 15704342595)) (node (lf 88858040197222780681601030) (lf 133605361377491) (lf 3342661) (lf 88858040197222780681601030)) (node (lf 106114751766673) (lf 9298154428528259072156) (lf 3506559) (lf 106114751766673))) (node (node (lf 96217938911371) (lf 2072757) (lf 16174948529) (lf 15436374118)) (node (lf 10537361547) (lf 1053962173263995018) (lf 974911) (lf 16107880560)) (node (lf 12416524455) (lf 14430134423) (lf 3162467) (lf 12416524455)) (node (lf 16308953267) (lf 893029) (lf 131951059927056) (lf 16308953267)))) (node (node (node (lf 9597689991) (lf 101717107957911) (lf 1117020816129196200) (lf 136349643374616)) (node (lf 3422740499) (lf 12953526449) (lf 139104933028083) (lf 138550143057966)) (node (lf 2080612369) (lf 13893198023) (lf 3326241) (lf 133057014022256)) (node (lf 3288703019) (lf 104576584825608357357961290) (lf 3457393) (lf 3288703019))) (node (node (lf 900812294652502150) (lf 66524816023593) (lf 68727060930637) (lf 136349911810076)) (node (lf 100615985504407) (lf 12027628456416746422278) (lf 113643749955258445950943288) (lf 119859653066816)) (node (lf 1859747) (lf 14027432081) (lf 3473719) (lf 1859747)) (node (lf 62125695688745) (lf 14832853197) (lf 3187075) (lf 62125695688745))) (node (node (lf 25840603766799) (lf 9150418326558640242840) (lf 1892559) (lf 11677319203)) (node (lf 12416393353) (lf 1646729) (lf 14020102025499227553884) (lf 16912449603)) (node (lf 100616656707719) (lf 981902380739747986) (lf 3440975) (lf 100616656707719)) (node (lf 132504104607913) (lf 1810641) (lf 86871082516496) (lf 132504104607913))) (node (node (lf 113810124955783) (lf 12953493661) (lf 111830139851395719213367346) (lf 16241279011)) (node (lf 10671579275) (lf 15906480331) (lf 8658067569) (lf 126458467762266)) (node (lf 11879653513) (lf 16711868629) (lf 3408231) (lf 11879653513)) (node (lf 1482805) (lf 13208400238713586335782) (lf 85772107743256) (lf 1482805)))) (node (node (node (lf 11208351879) (lf 101167352135830) (lf 67627280850987) (lf 10940022812)) (node (lf 10403111059) (lf 680003) (lf 1117027414004367540) (lf 14362787894)) (node (lf 4362330129) (lf 936862535504150670) (lf 3309863) (lf 138554706460786)) (node (lf 1941677) (lf 121510733373595) (lf 3391859) (lf 1941677))) (node (node (lf 10403045515) (lf 101717107974297) (lf 139104396091597) (lf 100066161770526)) (node (lf 100615985488019) (lf 127008023109831) (lf 16712016057) (lf 133053792796736)) (node (lf 1482915) (lf 8855378520966094717072) (lf 3309887) (lf 1482915)) (node (lf 62125695639569) (lf 121510733455517) (lf 3416479) (lf 62125695639569))) (node (node (lf 87420906365067) (lf 1400987) (lf 1974385) (lf 12885426211)) (node (lf 50029859659795) (lf 120410416455883) (lf 1056891) (lf 128656685744206)) (node (lf 127005338427527) (lf 1745107) (lf 3293523) (lf 127005338427527)) (node (lf 8855234388183685070992) (lf 106994141352965631956762658) (lf 100065222246416) (lf 8855234388183685070992))) (node (node (lf 7600842271574514024582) (lf 16980123805) (lf 134706483585203) (lf 100067235512366)) (node (lf 14698111115) (lf 14027432077) (lf 8657969217) (lf 136354072559706)) (node (lf 15637749897) (lf 1761433) (lf 3539303) (lf 15637749897)) (node (lf 16443154611) (lf 15504007335) (lf 95667712540696) (lf 16443154611))))) (node (node (node (node (lf 1335431) (lf 1499191) (lf 66527500755017) (lf 14362542104)) (node (lf 792713258540826760) (lf 4228309039) (lf 133605831098546) (lf 119858445107246)) (node (lf 86441664369572064459407374) (lf 12322848423588720623686) (lf 3449251) (lf 133056342933606)) (node (lf 11745468587) (lf 2040009) (lf 3457387) (lf 11745468587))) (node (node (lf 7305658333200028598407) (lf 66524279136309) (lf 13355992207350703931434) (lf 113260167282716)) (node (lf 14161436819) (lf 1679561) (lf 8121147447) (lf 131953610063926)) (node (lf 1297071879068254224) (lf 14027448525) (lf 3457327) (lf 1297071879068254224)) (node (lf 11142112670088899641358) (lf 120960977551514) (lf 3375481) (lf 11142112670088899641358))) (node (node (lf 13624500363) (lf 136901614297257) (lf 1974507) (lf 119857371365406)) (node (lf 118209782210711) (lf 5436416071) (lf 8255332459) (lf 14630469699)) (node (lf 1368103) (lf 133605092925651) (lf 3547567) (lf 1368103)) (node (lf 97318524493969) (lf 16980353229) (lf 3408255) (lf 97318524493969))) (node (node (lf 113809185431687) (lf 1581213) (lf 13577380161131920359472) (lf 1753251)) (node (lf 120407194837147) (lf 120410416439435) (lf 1007711) (lf 14631485530)) (node (lf 8486322024707295297670) (lf 1745045) (lf 3490139) (lf 8486322024707295297670)) (node (lf 133602945179827) (lf 133056612294818) (lf 119856431841296) (lf 133602945179827)))) (node (node (node (lf 89070240874630) (lf 93696104730989123407757334) (lf 136905372803241) (lf 128653061865496)) (node (lf 936845489248256136) (lf 1581121) (lf 68727597867093) (lf 131953073193006)) (node (lf 10671538318) (lf 14027448523) (lf 3383707) (lf 133056611369066)) (node (lf 15772016811) (lf 1117010369560772760) (lf 3375473) (lf 15772016811))) (node (node (lf 110512261177481) (lf 66524279136297) (lf 1062978719843958954) (lf 128653330300956)) (node (lf 30238650343447) (lf 1630279) (lf 2039929) (lf 12885450816)) (node (lf 1368227) (lf 16174948559) (lf 3309875) (lf 1368227)) (node (lf 11745419407) (lf 68725718605909) (lf 3473785) (lf 11745419407))) (node (node (lf 918828892453707914) (lf 106115288604825) (lf 1925351) (lf 133051511095326)) (node (lf 1253401) (lf 13490512009) (lf 114852675792889672658419804) (lf 16107044931)) (node (lf 100617059377319) (lf 120410953375891) (lf 3211591) (lf 100617059377319)) (node (lf 132504104607917) (lf 6376087631) (lf 3539327) (lf 132504104607917))) (node (node (lf 113810124955787) (lf 1417373) (lf 1085497268139327664) (lf 15704342563)) (node (lf 14698127515) (lf 1679437) (lf 778303) (lf 16242098290)) (node (lf 11342766217) (lf 14430036119) (lf 3309923) (lf 11342766217)) (node (lf 133602945163411) (lf 958565) (lf 133050571571216) (lf 133602945163411)))) (node (node (node (lf 11208302727) (lf 101717107859607) (lf 1117024664621220008) (lf 138548666662936)) (node (lf 3422773267) (lf 12953518256) (lf 136905641320629) (lf 105565330604086)) (node (lf 4362330141) (lf 113813078204559) (lf 3260709) (lf 136355548954736)) (node (lf 1417387) (lf 104576584825608357357961242) (lf 3482023) (lf 1417387))) (node (node (lf 5033385995) (lf 66524816023577) (lf 68727060930605) (lf 138548935098396)) (node (lf 118208171548823) (lf 12027736542807803314182) (lf 13872528070710259515448) (lf 126456722931776)) (node (lf 10773348927599370633250) (lf 16174948553) (lf 3506487) (lf 10773348927599370633250)) (node (lf 35737416622097) (lf 16980353243) (lf 3219847) (lf 35737416622097))) (node (node (lf 43432789811215) (lf 9150449853405299277976) (lf 1892527) (lf 11678277678)) (node (lf 828746454143238280) (lf 15638012041) (lf 16980549853) (lf 14362984526)) (node (lf 127005875314855) (lf 1089988771796639890) (lf 3457359) (lf 127005875314855)) (node (lf 132503030800529) (lf 1802448) (lf 9663963152) (lf 132503030800529))) (node (node (lf 113811198697607) (lf 16980123829) (lf 111830139851395719213236274) (lf 16241680498)) (node (lf 120407194820747) (lf 13758980237) (lf 8658067521) (lf 128657491050586)) (node (lf 15637815465) (lf 14430150809) (lf 3424615) (lf 15637815465)) (node (lf 7852171315) (lf 13208400238713586106406) (lf 86871619387416) (lf 7852171315)))) (node (node (node (lf 13355835527) (lf 828762948696850582) (lf 59930564976683) (lf 95667980976156)) (node (lf 12013723795) (lf 811075) (lf 1135041812513849524) (lf 119858981978166)) (node (lf 1946361873) (lf 1712209) (lf 3326247) (lf 138555109113976)) (node (lf 1433647) (lf 120410684874907) (lf 3424627) (lf 1433647))) (node (node (lf 11476787339) (lf 106115288719529) (lf 139104127393965) (lf 105563719991326)) (node (lf 118208171532435) (lf 118211393151111) (lf 136905574121656) (lf 136352327729216)) (node (lf 1417385) (lf 1728595) (lf 3350935) (lf 1417385)) (node (lf 62126769446929) (lf 139103053766861) (lf 3441021) (lf 62126769446929))) (node (node (lf 96216999387275) (lf 12013887643) (lf 62129722695761) (lf 12886237248)) (node (lf 50029859659787) (lf 113813212455051) (lf 1056887) (lf 131955220676686)) (node (lf 127005875298439) (lf 14832804051) (lf 3359067) (lf 127005875298439)) (node (lf 1466419) (lf 106994141370980030466244642) (lf 105562780467216) (lf 1466419))) (node (node (lf 1187857) (lf 1135012671294636188) (lf 133605898215603) (lf 105564793733166)) (node (lf 8043492070650799079562) (lf 15906611405) (lf 3195139) (lf 138553095848026)) (node (lf 8560118009301034123400) (lf 16711868617) (lf 3178857) (lf 8560118009301034123400)) (node (lf 1515701) (lf 15503777959) (lf 100065759117336) (lf 1515701))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c860dd81bf0cfd 0x1c842ed81b90bbd 0x1c8e16882ac8e43 0x119a392c4a507e5) (w 0x17142b947278e42 0x151628685448e53 0x164a395c5ad0b55 0xab2396c5ab0b5a)) (q (w 0xa0433e43818702 0x1294259472f8506 0x170c2784731880a 0x16ac25b47338a1e) (w 0x17142e147358a0e 0x1ce639485a68e6f 0x15e239dc0b7021d 0x1cdc2d3473d8a12))) (q (q (w 0x1cfe39884f10e6f 0xb941d04741894a 0x1d1617887228e87 0x170c3a3c5c50b1d) (w 0xca419682ac8e93 0xcb628685128653 0x13c2289c14b0345 0x51c11145cd8b9a)) (q (w 0x1a5c144863e8e97 0x1bc4253869c8e9b 0x129425386a28e9f 0x1aac25687088ea3) (w 0x101439347518ea2 0x4cc0f8800e8e4f 0x1d5606381108ea7 0x12823abc22d0415)))) (q (q (q (w 0x102c23147598402 0x1cb423141b5836a 0x10cc202875b8972 0x1d123aec4a509e6) (w 0xe941eb875f86ba 0x99c3604761874e 0x1d9612581448ec7 0x1a723b1c2730ec5)) (q (w 0x1d9e08580b5016e 0x3a3b4c667001d 0x19f432d876b80da 0x19ec3b586948edb) (w 0x1dc628785b88edf 0xa5a2abc5970aad 0x15ac2ac477383aa 0x14ca294c5290ab3))) (q (q (w 0x17142af47758a0e 0x19a6334800e8eef 0x1de607780e901da 0x3a3bdc7770b71) (w 0x197c007477d8cf6 0x1e06282854c8eff 0x13c23c1c51b054a 0xc9c1eb47858b92)) (q (w 0xe1415683c70f0f 0xf0c15647898712 0x93c3b2478b878e 0xdde1bb83808ecb) (w 0x1b9a1c0c7890db1 0xedc3b0478d879e 0x1e4628485268f1f 0x19fa2a1c543034e))))) (q (q (q (q (w 0xab23c9c6b108b2 0x1e5e3588795864e 0x1e6636b83d30c89 0x3cc3cdc0f7001d) (w 0x1e7e2e285308f3b 0xe823d0c0b70ed1 0x1e8e1db83d70e8a 0x1666233850d0b31)) (q (w 0x1e9637184a70d35 0x172a3d3c65b001d 0x13c429387a98b2e 0x35a3d5c1a70a4f) (w 0x14aa3d6c241016a 0x1ebe0d3850d8a1a 0x1acc34e822d0de1 0x1ece1df82ac8f63))) (q (q (w 0x14423dac5bd0b75 0x7140a2450b8a16 0x196c33e851184c6 0x144434247b78332) (w 0x432288c1990cce 0x1eee07a87b980de 0x1ef634d87890d59 0x994134867b0ec9)) (q (w 0x1a540e081448f7f 0x9943b247c18cf6 0x1304269465b8cb6 0x78c280852c8ecb) (w 0x71434a45018a2e 0x199c0a2452d8f82 0x19ee33d81448f83 0x1f0e35682870a59)))) (q (q (q (w 0x1f161be838b0e9d 0x1f1e31e84a70ca1 0x141609b85050a35 0x43228dc2810c79) (w 0x3d433f87c980da 0x1f2e34b877f050e 0x3c43e6c0b10215 0x1dfa3e5c7cb0f9f)) (q (w 0xfc13047d18f9e 0x1f56037877e8fa7 0x1f5e037806d0d05 0x1f6609781330445) (w 0x3e407a80f10cd1 0x1f7603681108fb7 0x1f5435847df81ea 0x1f86143867e8fab))) (q (q (w 0x3c43bf82810f4d 0x3c400747e381ea 0x129c35f47e581ea 0x28c00747e78d2e) (w 0x43c085821d007a 0x1dc42a847e9818e 0x43405f876a8fd7 0x17142a8476b8216)) (q (w 0x15862de85608fdb 0x1afa3f7c4f30ca5 0x1bc23f8c4f709e6 0x13f435f47f389f6) (w 0xccc1eb47f589f2 0x1fe617983d68fef 0x40604d81010155 0x1eb408583670406)))))) (q (q (q (q (q (w 0xf4c31d47ad816a 0xf4437347fb8d06 0xb9c1d047fd8c8a 0x13040f6864e8fff) (w 0xa0c31d48018ca6 0xa2c33f48038c7e 0x1bf2401c803050a 0x1b8a402c65107a2)) (q (w 0x3a403c65107a6 0x1f6400748098cae 0x1996332800e9017 0x203632783db0c95) (w 0x1652407c12f02c5 0x17142c045958a12 0x952409c5a71023 0x167a40ac13f0286))) (q (q (w 0x1d1c2c0459f8b5a 0x205e2e2859a8b03 0x43240cc0f90215 0x5cc0ed481b807e) (w 0x9e15f802683b7 0x163a40ec0bf0215 0x1dc42cd481f902e 0x1dc6078810a8b37)) (q (w 0x16fa410c5a70971 0x208e2d584d30a0e 0x209606280bf001d 0x43404e80c50f35) (w 0x1ed42d4479b821e 0x1f6c03185e6904f 0x27c085482981f2 0x20b624586509057)))) (q (q (q (w 0x169a2cec5bd0b39 0x20c623a882f902e 0x3cc419c0bd0215 0x20de1b380aa906b) (w 0x16fa416c82d0ca5 0x39c08647358e6a 0x143c298820c9073 0x164241dc5a703be)) (q (w 0x119426a85918f6a 0x8ac1168614907b 0x6c04e800e907f 0x210e062810e9083) (w 0x42a422c2310c11 0x52c1fc48478142 0xf9609a83e49093 0x1342425c075021d))) (q (q (w 0x101425c484d8862 0x15463a38550909f 0xe921ddc3bb0f65 0x165c2c3474781f6) (w 0x136c102849c8b0f 0x160e2de8582893b 0x42a2cbc14b0415 0x122425b47b381b2)) (q (w 0x214e24586e490a3 0x215603a80791011 0x17b242bc2d50121 0x67c0dc868f036e) (w 0x13ac270884e836f 0x216621984d4909f 0xe9c05280f70efd 0x1284241485b8742))))) (q (q (q (q (w 0x217e11886be90bb 0x218622c845502cd 0xae4431c3730559 0x3c1a7886586e2) (w 0xf4435a82e705ba 0xb9c35a48678c7e 0x30431f877f07a2 0x1e740854869818e)) (q (w 0x18fc35a80c710d7 0x1ac4436c3d3079e 0x3a437c6b30cbe 0xab2438c045014a) (w 0x21ce1bc886506ba 0x42c18b887106e1 0x21bc4348867021e 0xf5a18bc6b30cbe))) (q (q (w 0x21a617988678e8a 0xdc41ae8379055a 0xc5c01086b3004a 0x21be087863e862f) (w 0xc74438c2d10f2d 0xd7400e8317060a 0x84359802506e2 0x1ac41e9886e90eb)) (q (w 0x74010887510ef 0x21e61a683aa90eb 0x21b243dc43308c9 0x21b643a86b30cbe) (w 0x42a43ec5ad0aed 0x2206359887f818e 0x220e407816d0439 0x1ac43ea80790146)))) (q (q (q (w 0xaf4440810f018e 0x21b4358887506e2 0x43a440c6b3018e 0x21d444080a50faa) (w 0x221635980c710da 0x8740b6845502c5 0x4443ea8079014e 0x197c0638881110a)) (q (w 0x21b435888750d66 0x22161bc82ac9103 0xd141d38887876a 0xf41b5831c9113) (w 0xd143bf88711112 0xab2444c6b1069e 0xf41da831d0572 0xab2445c3ab0ffe))) (q (q (w 0xed41eb488d876a 0x3c0608865111f 0x21c2445c3731116 0x2224445889186e6) (w 0x220431f83d10d6a 0xc5c43a886d0d62 0xdc218bc6b30cbe 0xab2436c021004a)) (q (w 0xbe4168887586c6 0x59e22c81669103 0x222600e80250639 0x1f52445c01d0f35) (w 0x1aca3eac6b100ea 0x22240b3489386e6 0x197c358887108aa 0x216a0b3c893062e))))))) (q (q (q (q (q (q (w 0xf4c31f8893110e 0x1acc0b383cf0d6a 0xf3c31f86b51116 0x1acc32f816707a6) (w 0xb0e16682c282cf 0x940b383ff062a 0xdcc16e82ac804b 0x2fc31f83d30d62)) (q (w 0x59c359834f06e2 0x21843584025804a 0x9435a83cf062b 0x442012c00f062e) (w 0x197c012485b81e6 0x1aca012c6b306f2 0xb8c431486186f2 0x218435983cf0d6a))) (q (q (w 0x197c18a8167004a 0x1d7c4364025862e 0xc5601281670d66 0x68c1fa841b08c5) (w 0x148c2b985930347 0x169c2d5850f0a0e 0x8c42028721109e 0xbdc30086bf0116)) (q (w 0x5ac439837d06f6 0x1adc0b086bb0d72 0x1e4c22c844b08a2 0x1384182831508aa) (w 0x51c32f84ef09d6 0x59c18b86970d66 0x9400b8021003a 0x18fc3cd86b4802f)))) (q (q (q (w 0x5c35883d3079e 0x197c3598025003a 0x1ad41e8886e802f 0x22e1b886b2804b) (w 0x1a5a0b0c3731109 0x59e11282310442 0x1aca17bc2bf06e1 0x941cf82dd10ca)) (q (w 0x42431f402590ee 0xc5601283d30213 0xab43bf82d5004d 0xb741738345069e) (w 0x1ac416e801710ca 0xe1c1564027862a 0x9e01386b2862b 0x9c35a83d10211))) (q (q (w 0x20bc25b4025804a 0x42618c8024804f 0xc5e26a859108c5 0x42a291c13f04ad) (w 0xf4c31f8371073e 0x1ac435983cf0d6a 0xbc41eb45738212 0x15cc00f886a8ebf)) (q (w 0xf4c31f80250cbe 0x42435883cf0d6a 0x10bc22783e4804b 0x15ce07c83a68213) (w 0x21c41e9863f004a 0x1acc1b8834507ae 0x218619381608f37 0x1ce41fa486b863a))))) (q (q (q (q (w 0x8c40a58405109e 0x1a5c1ed86010d7e 0x1aec35c837d06f6 0x1adc22584510446) (w 0x29c1a886bd08aa 0x19fc3ea801709d6 0x94359886b00f2 0xf4431f83cf0d62)) (q (w 0x1acc1b8879b0d6a 0xb441af82ac8f37 0x21be3cd82f906e2 0x1d7431f806b0e41) (w 0x1ad4360816707a2 0xed41e386010d7e 0x1ae40b0837d06f6 0x116422584510d76))) (q (q (w 0x21bc18e84550d6e 0x1e6c01280170d62 0x59e1da8160802f 0x1e6c00b83cf0d6a) (w 0xb3415640178d66 0x1ad400b83b3076a 0xecc446479b87ae 0x1ebe3d785b290df)) (q (w 0xf3c00b831b0d61 0xf4431f810f0f36 0xc44087479b8f36 0xf44358863f0623) (w 0x5a439c6b5079e 0xc46358879b0622 0x197c3ce801f021d 0xc441e786b5002e)))) (q (q (q (w 0x1e741b583a28f3b 0xc441e786b50d66 0x2192012c017004a 0x1ac44388327068a) (w 0x1acc1e883d30d6a 0x963cd80250c7e 0xbe415683b310e5 0x5c3cd82cb004a)) (q (w 0x9607b810c802f 0x432165c1df04c1 0x1e6e43c83118082 0x5843cb82dd0639) (w 0x1dfc011837906e6 0x1ac432f8841013a 0x1e7616e81608f2f 0xf4c35887970746))) (q (q (w 0x5c32f88250c7e 0xb8c0b0479782ce 0xe8e3cb81670746 0x1e5c1d180450741) (w 0xdb400b43a382ce 0x15e40d143a38746 0x141c284858f0a4a 0x14c429985350a1e)) (q (w 0x13841188405041e 0x68e0a584ef09d6 0xdbc0b082df0639 0x1f5432f88250d62) (w 0xf4431f80bf079e 0x224400b83a30d6a 0x5e1d186b5079e 0x10921d1c1bb0345)))))) (q (q (q (q (q (w 0x5c35944258b0e 0x14261958794802f 0x14d6198806b0639 0x13bc0a587af109d) (w 0x14ae2cc852a8cbf 0x28c2ccc8830445 0x3a3cac0bd0216 0x6cc14b45fb8bf6)) (q (w 0x19cc33882550346 0x12bc09c813d0cda 0x1e5c1bd86788f2f 0x20242fd87a7001e) (w 0x115422c844b08a2 0x2b433483cf0cca 0x1e5e05f80b7018e 0x21aa3d7c5090639))) (q (q (w 0x1bc086804506de 0x18ac08f85e69083 0xf3c439c60910e3 0x22160ff829690ef) (w 0x221e0a0814303ba 0x1352445c00b0fc9 0xec4287c50f0b72 0x83437285310866)) (q (w 0x1b7413081df04d2 0x8c432f86db089e 0x1b8c31386df0376 0x1f5c34d86050bc6) (w 0x13ac27384e10db2 0x21dc01f805309de 0x1dac44380a90206 0xccc44582fd021a)))) (q (q (q (w 0x31c05683d5066a 0xdec00580bf016e 0x1e5c1b98841055a 0xd4044453186f2) (w 0x1dae02e808d03a6 0x18142f1811f0c4d 0xc043b587d790ee 0xab429883d70792)) (q (w 0x210405b837306f2 0x114c1f145318f2e 0x814250479788ae 0x1bf243bc4d71083) (w 0x3a445c6e3079e 0xf3c33241398272 0xf4078888d8cd2 0x2246298810f0216))) (q (q (w 0x19cc11881bb0cbd 0x202433c85d90cda 0x29400785fb0f4e 0x112c035831b06e2) (w 0xdf4448845508b2 0x43c085803d00a6 0x6bc40748918a62 0x8fc1b8822307fe)) (q (w 0x1f643f480a50146 0x43c085803d1016 0xffc1bd889087ff 0x66414b43ff8a62) (w 0x1f6619b82ac8a63 0xffc07c836d0215 0x224e02e810c9123 0x218a44ac16707fd))))) (q (q (q (q (w 0xf5c431c2f105a2 0xffc44888950742 0x22460f6822287ff 0x225634f83cf0d35) (w 0x225e30283cf0c11 0x20f244cc3d90905 0x1b6c22786dd0866 0x1b940dd83b10cbe)) (q (w 0x178c36f86830c4e 0x3941348871079e 0xccc44888950462 0x139c27083d7063e) (w 0xdec44580530216 0x225c0b0835d06b2 0x7403183711032 0x7c1be800500e6))) (q (q (w 0xffc062810f00ea 0x197c1e487d68cbf 0x18c1be881902c2 0xffc062810f00ea) (w 0xa9c155838e87ff 0x1e363c686d68cbf 0x1e3403780750ed1 0x1f5c3f2810c8faf)) (q (w 0x1bc2333c3ff0cce 0x179428483a30706 0x20f63c68535063a 0x1144176830f0ff1) (w 0x1a74303883d05db 0xc01180c30166 0x1a1437486ed0cce 0x112c22c84550dd6)))) (q (q (q (w 0x43c056878d08a2 0x12fa333c3ff0fae 0xfd43ebc2250806 0x14cc2bb849f041e) (w 0x14941c385070f16 0xe8c1ed81a70de2 0x221c2f286ef0376 0x14c0358607090e)) (q (w 0x2b405080b1013e 0x13bc275810b021a 0xf5c1b1800d07c6 0x112c37684510dd6) (w 0x1a7434286e90296 0x199c22a80050f2a 0x3c41ff878d08b2 0x27408743a38cce))) (q (q (w 0xe8c1898507821a 0xc4e1ff878d0cce 0x9821d1c3390559 0xbcc18c82eb085a) (w 0x28404f83ab074a 0x24079810b021a 0xaa443343198626 0x42c00d8768885b)) (q (w 0xc4c020842d073a 0x9821cec3ff0632 0x1e0c09b442d83da 0xe2421680cc8a67) (w 0x6c1ab8769007e 0xc64189810b0756 0x3e41ce82a907fe 0xb441eb43198626)))))))) (q (q (q (q (q (q (q (w 0xffe1b284da873b 0x11a61998469055a 0x12fc298817703b9 0x3e43b04667852e) (w 0xc4c18c886f0626 0x1e0e24a84da8633 0xc4c18c80f90219 0x135c102827e8627)) (q (w 0xbe01782ac8633 0x5123fcc06f021d 0x88c0ff818b02da 0x20f60f68261043a) (w 0xe92280c501026d 0x121a438c3ab05e6 0xcd41eb489b83da 0x13c439b84b6913b))) (q (q (w 0x2286251848b113f 0xe54451c5610b8d 0x11417548a589e2 0x110a453c3a50742) (w 0x13f427848a985fe 0x143c2af48ab8e5e 0x10822afc3950a1f 0xd2456c4c30866)) (q (w 0xab200cc019059e 0xc52167c389070a 0xccc3ec43158706 0xb6c06d83988fb3) (w 0x4542fa48af8996 0x5401a48b18ba2 0xdc201ac091011a 0x7b424142bd857a)))) (q (q (q (w 0x22d6072810c9167 0x13c245bc1910859 0x16f42e348b98b8e 0x16f627885bb8b76) (w 0x153415245c7899e 0x22ee2dc84d08a9b 0x43a45ec2890cf9 0x1ea42bc48bf818e)) (q (w 0x1a3c202872509e2 0x1c9439c84b88af3 0x1ea6345868f080a 0x10a61b284290901) (w 0x230627885bb09a9 0x14e2461c2690cfd 0x8342e785398a8e 0x2316118854789e2))) (q (q (w 0x16ee27885bb09a1 0xa5a463c225052d 0xc7c1eb48c982f6 0x233617d83d69197) (w 0x10a415688cf85fe 0x2346010880e8853 0x19f2469c21b043a 0x234246ac28903da)) (q (w 0x234610d821d0282 0xab446bc3470d09 0x236e1a6868491b3 0x13c246ec2ff07ad) (w 0x233c46c47498e92 0x20f433e44298852 0x20f631d86570512 0x1c92467c2691005))))) (q (q (q (q (w 0x8fc10d48d9880a 0x11842c884ce91bf 0x238e08f85da91c3 0x13d434a878b0f05) (w 0xb841da83a091cb 0x104a474c68711cf 0xdec342417182e2 0x23ae2a582a48827)) (q (w 0x23b626283d109e1 0x8c447687370971 0xf6424047378512 0x1cc4392848911df) (w 0x17142d685a70aee 0x101427c85c30b92 0x7b4250848491e3 0x1cdc33e880304c6))) (q (q (w 0x23ce26686930c76 0x120424381fd0941 0x31c436822091eb 0x8c4479867d0fd2) (w 0x23c43d484f1044a 0x101425284f90cae 0xf64345868f0d26 0x1ea626284cd11ea)) (q (w 0x53415287810a3d 0x12e41fa848f0472 0x16b42d385770e62 0x23b42e185c90b8a) (w 0x1a0431d88f30e6e 0x129427c86890caa 0x23d41ec8693080a 0x47c30f451f899a)))) (q (q (q (w 0x224c2ed82670e6f 0x1724455867f0fca 0x8c425c85ab0b5a 0x31441280c70cfa) (w 0xac415983710a3e 0x13141e787a9055e 0x101425284f90cae 0x23a4345868f0d26)) (q (w 0x1144341837d0bfa 0x1a1420982ad05de 0x187c090867e8567 0x17f428fc27304d2) (w 0x1a14159869506fa 0x15ac2b342b3888e 0x1ea607e83aa8f03 0x15e239fc73f0d1d))) (q (q (w 0x1cfa2bcc68b094a 0xaca39fc68b094a 0x18ea159c68506e6 0x31c39747e591aa) (w 0x22f431d47e99006 0x22ae1e184da904b 0x228e27888a3072d 0x230a45ec36307ad)) (q (w 0x8241fa48c38e5e 0x8262bd85b10972 0xaca2d8c78b09b5 0x235646b82b3889e) (w 0x15ac11182090cf9 0xe5c0878567003a 0x1a1c25280d901fe 0x20f2104c657001e)))))) (q (q (q (q (q (w 0x1a3c20282090216 0x1a0c34383cf088e 0x8fc10e420988a2 0x994131867d028a) (w 0x195c31d88030512 0x42c01e810e8acf 0x82241ec5670ad7 0x19fc133861f0762)) (q (w 0x43c00e82230e5e 0x1314223868f09ea 0x159c32b800f0d0e 0x1a5423f83d9067e) (w 0xd44214847b0b62 0x532104c2b306da 0x15a411c82310a3a 0x15dc2a584b907ea))) (q (q (w 0x17142d682a50b4e 0xac42e185c9091e 0x8242bc84f10e7e 0x3c008837d0bfa) (w 0x1a2432b86550d02 0xbbc3458405094a 0x114434183cf055a 0x1a1c262868506a2)) (q (w 0x16c434a84f511aa 0x111c347842908f6 0x19f20a6c2b307b2 0x12e41128231043a) (w 0x13c42e185c50b4e 0xdb41be85fd107a 0xf3c2628685029a 0x11fc22886830d0e)))) (q (q (q (w 0x11ec2d8869509ea 0x101425284290566 0x236c34584470d1e 0x104c349414d8566) (w 0x58a0a6c14d0413 0x58e10e822302da 0x10ba11cc0d904c1 0xab40a6842910d2)) (q (w 0x11ee1598685068e 0x228a28ec25f0215 0x147431d87e501b6 0xdec34984a506da) (w 0x187c1d6868b067e 0xf1c34a84c50792 0x14763438347055a 0x1474241837b10ed))) (q (q (w 0x1a0c34383cf029a 0xacc342834708a2 0x554111451d88f6 0x65c461814502c6) (w 0xcd439388870942 0x1a4c32b83d7063e 0x16b42c9868b0d1e 0xdec34987310b56)) (q (w 0x1a2c24484470d1e 0x131428f869482c7 0x1a4c2fe81630e7e 0x12241b6837b06fa) (w 0x11ec28e82590906 0xf3c3428347055a 0x1a0c22382b30d0e 0xacc46d814d08a2))))) (q (q (q (q (w 0x239427c8692829b 0x111c347814d02c7 0x15c2ed414d8852 0xf8e09a83e28567) (w 0x7ca1f3c13507cd 0x4c40c941f38266 0x59609781648327 0x1e5a214c06f10a9)) (q (w 0xda443b447b826a 0x147e14787e88a3b 0xada2a5c4f90e61 0x4a40c242b78532) (w 0x6161f5840c8253 0x78a206c3ef0925 0xa741a1412b8256 0xad614c82b483c7))) (q (q (w 0xf7a1a1c12d07b9 0x90432d43dd825a 0x6d627c81b487bf 0x1d32249c2810ead) (w 0xf5423445678f96 0x157e262855e88d3 0x2281c5030001 0x145c09b400189fe)) (q (w 0x4de28c813689ff 0xa3228bc53b0519 0x1524152428d8a7a 0x14662e784f0854b) (w 0x15b2278c5cb09e1 0x16dc000453b8b6a 0xa962db82a48003 0x157227fc58d09fd)))) (q (q (q (w 0x15a4281453d8ad2 0x15262b488ea8a07 0x3a28ac53f0a29 0x4f4007412f825e) (w 0x4d609a800e827b 0x3a098c131001d 0x4ec00741338266 0x14fe331800e8277)) (q (w 0x3a2aec639001d 0x19dc00745698cda 0x15de339800e8adb 0x3a2bcc61d001d) (w 0x19c4007458d8cf2 0x3e2ec800e8b57 0x512003c0070289 0x340a2400b8016))) (q (q (w 0x51614f8342801b 0x5121a1c29f07b9 0xfa41a1414587d2 0xf7625384928687) (w 0x11a21f4c4f90e4d 0x740874337866e 0xfa2249c80f08d3 0x5321f4c31f066a)) (q (w 0x15842a9414d889e 0x5341f184808b5b 0x235c15683650b6b 0x29c24145b7855a) (w 0x171612d810a8b87 0xd541b684830fca 0x16d415583e30b86 0x4ca2e4c14d0b6e))))))) (q (q (q (q (q (q (w 0xd522e5c00b000e 0xdec2e1c4810b86 0xe5c1d683d68b9f 0x42c34780d90666) (w 0x2bc25c863b080a 0x1ccc2a387810b4e 0x176611884a50b9a 0x1fe421482ed10d5)) (q (w 0xf3c1e886830c76 0x176433e461d8d0e 0x17f430e81df03da 0x132c1b5837d06da) (w 0xcfc0a6868d0d0e 0x120c15580a706aa 0x17242db814d07c6 0x104c34985b50d16))) (q (q (w 0x1a3c21e85b086d7 0x82427984f90d2a 0x116a1b5c5b706d6 0xf5c2dac333064e) (w 0xaac1f188f5078e 0x1726209814d0b6e 0x176600280a10b31 0x64a30ec51d07ad)) (q (w 0x19561308639832e 0xd5432bc009014a 0x5342da861d06f6 0x172423e85b70556) (w 0x1d24232436b86d6 0xed43af83a08b6b 0xdae2db836b11b6 0xbec19981630d1d)))) (q (q (q (w 0x120c1b084868b6f 0x17261b9868486c3 0x161c278461d855a 0x196e346868f115a) (w 0x22ac331c19d0881 0x19c63bd83988cdb 0x38c08680390205 0xace15983088ce7)) (q (w 0x23ba33bc3b1115d 0x2841aa4679867e 0x202444988e28e4f 0x434085801b017e) (w 0x143c265839901b2 0x143e342837d0bfa 0x143a398c2670c3d 0x143e21984cb0762))) (q (q (w 0x40c04c82030151 0xf2444e40998216 0x2a408c85da8153 0xdf42fe81130c3e) (w 0xfc0c947578d0a 0x43413082650f2f 0xb6c287868e8f97 0x18743ab863b0d1a)) (q (w 0x1644268450f829a 0x19fa3f4c4650fcb 0x16b41cd480f824a 0xdc4029833f0612) (w 0x202416080c5021e 0x26406c80e301c2 0xf5c17e868506fa 0x143c30f83c91196))))) (q (q (q (q (w 0xaac1b587570c76 0x1a3416d84cb0c3a 0x1154341414d829a 0x5361b5814d0a1f) (w 0x5360a6844906d5 0x2c00680071011 0x176c13e87368b5b 0x176c1be85fd101e)) (q (w 0x53434a8685066a 0x1a541e383d70c3a 0xaca0a6c61d029a 0x2262159c31f066a) (w 0x10cc460475783be 0x20f608f85fc901f 0xbc41da88db0741 0x16d621985b490ab))) (q (q (w 0x18740a688550d0d 0x534447868690ab 0x86a0a6c8550c3a 0x18e4216485582d6) (w 0x21ae17883a090d3 0x143e34383cf0a1d 0x31443bc2c106e1 0xb743fd80f31012)) (q (w 0xd3443883a105c6 0x53428783b50d0a 0x1a3a0a6c36b0c3a 0xdac17f81630892) (w 0xf5a0b1c14d0c3a 0x58c0a6861d0b6e 0x58e3da8574829b 0xb6c267877b0729)))) (q (q (q (w 0x115434686830866 0x1fac183436b889e 0xe5621982db099e 0x143e2d18781072d) (w 0x168e21982db0abd 0x16de12682510b59 0x2022146c5490519 0xdaa3f5c0c3017a)) (q (w 0xdae264848b0762 0x43a411c823096d 0x204c456489980c6 0x204e24583db0a96) (w 0x1304245844f0e7d 0x10dc21a85329157 0xa5c0d98466886b 0x772258c2250962))) (q (q (w 0x12e2299c2970332 0x12cc2c785a70962 0x1d2423044b18b4e 0xcfc16c83a09183) (w 0x36c1d883969187 0x176605385d891ab 0x16a446bc7b50ec9 0x113c34588db8a96)) (q (w 0x1a4c1d6868f0916 0x8c414648e38d22 0x12cc25b8409046e 0x16fc3bb872b115e) (w 0xdac26783410b72 0x238c346845b0866 0x1a3c342837d0bfa 0x1a0c17786810d12)))))) (q (q (q (q (q (w 0x1a4424584a30992 0xf2430f83ad0d26 0x238e2cf8562851b 0x23963bb85b90ec9) (w 0x1f2c474c26303e5 0x147c06380bf0cfe 0xe6431d80d90216 0xb6c34288e5115e)) (q (w 0x187c14684470d1a 0x132434183ad0792 0xa3634986910916 0x239608580d10205) (w 0x145a46dc48b11b5 0x147c15984b70462 0xdc43f6872b054a 0xabc2dc85bf0812))) (q (q (w 0x10cc1ca84cf11c2 0x1a3419f834105b6 0x236c345844f06d6 0xbbc34086890762) (w 0xc7c24584a30992 0x200a159c3330d1e 0x39404c434184ce 0x17f4159861f0682)) (q (w 0xf5c17e868506fa 0x1a443438683051a 0x53430e82ab0d26 0xf5c17d849c851b) (w 0xa3434a83c70567 0xa3630e82ab029a 0xa5c0cc817503b9 0xdc20eec7ad0482)))) (q (q (q (w 0x235c45c4341803e 0xeb424584a30992 0xe5621984d086d7 0x1ed428bc8ab0d1a) (w 0xf5c199868f1172 0xdac24584a30992 0x1a4c0a686910c3a 0x18741e388cc86d7)) (q (w 0xf1c0a682ab093a 0xa341b586950c3a 0xb6c452428d8d0e 0xe4e1c9847286d7) (w 0xffe24e836307fd 0xe5a28fc433099d 0x229606c8689867e 0x22ae24c83470901))) (q (q (w 0x79c24dc49b0905 0x235e0648876919b 0x236e224844707c5 0xe9a470c48b0a3d) (w 0x2342475c0fd05d2 0x7ca468c4a10eb2 0x23be13088ed83f6 0x23c61d380a506ad)) (q (w 0xaac1da82e111ce 0x23de051821c91e7 0x195a47cc7d907ad 0xdcc47c4657814e) (w 0xa3247ec68511f7 0xde40a6428d86f2 0x23f41da828c91ff 0xde434283050c3a))))) (q (q (q (q (w 0x122c28b428d8d0a 0x128c45c87b50d1e 0x1a5434886930982 0xa3634288ff051a) (w 0x145e17d82ab0939 0x18761ce83d70c3a 0x1e2c47ec3790d09 0xa36146861d1203)) (q (w 0xa3430ec8fd0299 0x240e0f6821a851b 0xef61e083bd0559 0x4321e0c1d9052d) (w 0x10f426d490580a6 0xdfc1ba82ac89b7 0xdfe47883a086eb 0x23c63c2859f08e5))) (q (q (w 0x127a483c1eb0445 0x104c1464909840a 0xbfc17a83a0851b 0x24360f688d29217) (w 0xdfa487c06b0219 0x1d0a488c74306ba 0xb741bf474386ba 0x11e40fb840c9227)) (q (w 0x10e424e440d88e6 0xd8c3a14915855a 0x245e24587648e87 0x21d2152c2a50a9d) (w 0x12242e1491985e6 0x24760f882609237 0xd6248fc0830065 0x27415e492186ba)))) (q (q (q (w 0x10f424e4923814a 0x122c39f443d8556 0x23841c9865a924b 0x112c34783db0916) (w 0x1ed43c2859f0d0e 0x104c34984a51172 0x1a3426184550d16 0x1a54146868308a2)) (q (w 0xde448d873e8727 0x11541f1844b0b92 0x1a0c228868d0986 0x104c3498695051a) (w 0xe4e1c98691029a 0xc541bd83b506fd 0x104c49286928827 0x196c16c83930b92))) (q (q (w 0x1a2c34884a907b6 0x114434684c308aa 0xa34341844b0d2a 0x1e2c48a43938c3a) (w 0x18763c583d68827 0x1a0c2e485090726 0x77c10d428d851a 0xa3647e828c8727)) (q (w 0x82232dc3b707ad 0x1e2a39fc28d09e6 0x162247ec3d7070e 0x24041eb45898ab2) (w 0x1f6239fc73f0d2a 0x1a3c34989018706 0x245614684f509e6 0xcdc34784f90411))))))))) (q (q (q (q (q (q (q (q (w 0x1cfc48a8695051a 0xa3644783148413 0x127a39fc3270629 0x1fa2447c4bf06ca) (w 0x43a3f4c4e909c6 0xd0c3924915816a 0xd0e28282b10ae2 0x138c24587350ec9)) (q (w 0x123c21a472589da 0x28409747358922 0x3843d347658042 0x249611b86aa9237) (w 0x10d2493c01b0215 0x246a494c4090816 0x644130491b81c6 0x216626188589257))) (q (q (w 0x37606e80df0a05 0xf161e483c50559 0x140e006800b0f4d 0x140a15ec3510579) (w 0xd742404503800e 0x1ecc1cb492d86ca 0x24c61ae8354925f 0xe82172c2e51221)) (q (w 0x1c9a488c3a7014a 0x3c43d3472786ba 0xcc41eb493381ea 0x24de1278296926b) (w 0x22404681750031 0x12e439c83f68033 0x5f416b8034811b 0x2144241417d8122)))) (q (q (q (w 0x1c942b186a90e56 0x1a7c16d83b10732 0x13a43e580d901f2 0x1a94225869b09da) (w 0x1ab4223844907c6 0x894133862104d2 0x98c28181d5052e 0x13a441142d784ca)) (q (w 0x47c2ee43f789da 0x6c0f9875300ba 0x96c086810b013e 0xa5c12785ff05ae) (w 0x98c310850303aa 0x22b216bc26504ce 0xb6c2af85638cf2 0x101435184550d36))) (q (q (w 0x16fc408872b0972 0x13b421988590b72 0xd0c39a455f89de 0x1ca43da84d5086e) (w 0x101425c85a70b52 0x113c22886a30d36 0x1a9c0b4855f0d4a 0x1a5c1ef82d704aa)) (q (w 0x67c14582830c7a 0x13a435086590d32 0x1aa424884ef09da 0xb5e0ff86ab0916) (w 0x1134352855f0d4d 0x1aa416b867d08a6 0x140a16bc6ab0916 0x1321a1c26504c6))))) (q (q (q (q (w 0x692026c1030336 0x19c18e43df8376 0xeec1d24067857e 0xeee40f8460857f) (w 0x118c1fa81a10845 0x13842ca873d0b0e 0x69a0d0c4e709d6 0x6842e044238a56)) (q (w 0x14ae05f885a8343 0x157e0cc81fb04fd 0xdc233cc09f0265 0xd3424347398586) (w 0x12040fe84868f97 0x56c11041fd869a 0x21461ae82f69047 0x17ea42dc8e904c1))) (q (q (w 0x11ca474c607017e 0x1644233447387b6 0xa6415282b49273 0xad626b8908854b) (w 0x24261b8801f0585 0x11e231cc03f0c71 0x127c25f459d8b3a 0x30c05e8768893f)) (q (w 0xd5c1af83a69277 0x3321afc7a906af 0x44249ec0030012 0x30c33c493f9276) (w 0x13424a0c2210436 0x2cc3344827904e 0x26c08549438162 0x251649d87fc8137)))) (q (q (q (w 0x251e37d848b0dfd 0x11ca39fc73f07ad 0xb12239c4e709d6 0xf6c23a42c5859a) (w 0x252e27384eb1293 0x17524a6c25b074d 0x178a4a7c05900b6 0x1564a7864300aa)) (q (w 0x119a4a7c37b0f31 0xed41d34951864a 0x1cbc3f0869692a7 0xa2c143863c8fc3) (w 0x254e170895292ab 0x8224abc86f07ad 0x39408545978b2e 0x24b414685ce92b3))) (q (q (w 0xe9c12f842e92b7 0xf5418a874505f6 0x173c4ad892d0906 0x13d423045cf925a) (w 0x2c003856c92b7 0x7140e0800692bb 0x7140e085ca92bf 0xec411c839892c3)) (q (w 0x172c00381310af2 0x99c27784e90016 0x8e6127824b0f7e 0x13542d584330aed) (w 0x15e41d88453089a 0x13a4271800b000e 0x16b411c87770b72 0x3413387bf050e)))))) (q (q (q (q (q (w 0x92c12782410a06 0x258e07c82608473 0x1c2ae81310cd2 0x3411c800b0b96) (w 0x92c12085030512 0x1cc0874239849e 0x3cc3e649658166 0x6c422b81648f9b)) (q (w 0x259400585aa82cb 0xb6c3ed49678c96 0x4c4099866504c2 0x259c003800b0aba) (w 0x16b4006845308b2 0x140c11c82870512 0x93c125824104ca 0x99414385ac8473))) (q (q (w 0x255441243438686 0x1d34142851a904b 0x1c005855c8a37 0x25562a883088e9b) (w 0x259e19282db10f6 0x21623a6c00d0e99 0x13a427182db0ce2 0x20c425a467189de)) (q (w 0x7b4327880d105a 0x13b427484e303be 0x209c25a48318ca2 0x209e27684e909c6) (w 0x122441684830c9d 0x194c2198831104e 0x20c632884050c96 0x11ec324864d04e2)))) (q (q (q (w 0x1d342298457089a 0x92411e8803044a 0x25a611c851b048a 0x1c4b5c00d0efd) (w 0x25aa4b6c187031a 0x1aea4b5c0070016 0x9c44b5496f889a 0x9144b4828512e3)) (q (w 0x25ce11c851b047a 0x259e27784e312cd 0x209e2198405104d 0x25d624183610eb1) (w 0x1af24bbc4530d71 0x209c244848b1166 0x11ec35c86b70d76 0x1b042298457089a))) (q (q (w 0x25a414286bf12e6 0x894401851b0492 0x1cc3bf49698472 0x17162e2822292e7) (w 0x11342494979816a 0x1af424588270d76 0x2d44bc821312ea 0x13344b48225048a)) (q (w 0x1afc20c83e30d6e 0x25942b344938472 0x8e44b484930fc2 0x1f4603687d08927) (w 0x65c0cc896502ca 0x92412987e112d6 0x25a411c81ff0926 0x2c4078811084a7))))) (q (q (q (q (w 0x25e605a810a8927 0x143a4b9c06d12e5 0x1ad431184770762 0x224407c80e50d7a) (w 0x36427784ed09d2 0x143e48a896888ef 0xb0e1b8886d0585 0x21b607880f50efd)) (q (w 0x25ee3f0815d0acd 0x21b24bec15f10d9 0x5764be87e102ba 0x25e411c897b04a5) (w 0x94c4b4823902ba 0x105e169841682bb 0x42a4bdc4010892 0xf9c4bd801f10da))) (q (q (w 0x106412482451122 0x8e44b4825302ba 0x1f84039856682bb 0x57611c896902ba) (w 0x2d405889730fc1 0x5764b4823902ba 0x159e05a84570fc1 0x43a287c50f0fc1)) (q (w 0x8e4129815d0ace 0x8e4287415d92d2 0x74436826084a7 0xcfc045450f8426) (w 0x77c4368477003e 0x1af4245810b0446 0x143c12486bf1122 0x1ae40c5896904a6)))) (q (q (q (w 0x91411e896b02ba 0x25a2045c2390fc2 0x43c4b442498216 0x94c03987d084a7) (w 0x22e11c89690116 0x22c05a84530fc1 0x25a411c815d0d72 0x8f412289708117)) (q (w 0x22c36084530fc2 0x1e4175415d8472 0x6c2129c3ab10e2 0x11de436825d00e6) (w 0x11dc13087cf03e5 0x5cc0b682450fc2 0x22c360827112d6 0x143e11c896903fe))) (q (q (w 0x124c08880b30efd 0x143c2b3c1ad031a 0x9140b687e108ee 0x7fc138896b02e6) (w 0x8e404586c112d2 0x21a401f81108117 0x11de2b387e1016a 0x10b43f089730219)) (q (w 0x25a411c8477123a 0x22420aec08b02ba 0x2cc4b287e108d2 0x25a4045815d10da) (w 0x1db4086408b8472 0x92405a80b30162 0x22c140828312d2 0x5cc0b681b082bb))))))) (q (q (q (q (q (q (w 0x1cbc4b289328473 0x574045828112d2 0x11de4b489150493 0x4ec4b480f102b9) (w 0x25a423b807300da 0x143e46b890888ef 0x202403181230bb5 0x39430f80f101ea)) (q (w 0x22c141815d12d2 0x92405a810f08ee 0x1cc405447792d2 0x3407a80b5122a) (w 0x11dc2d6823d048a 0x8f40ae808b0506 0x22e4b48249048a 0x97c09884690445))) (q (q (w 0x11de23d8482847b 0x5122b3c11f0c41 0x5922b8c5050ae2 0x7240b2c25d0472) (w 0x24cc007828110da 0x43405f80c501ea 0x3c440e472f821e 0x1a4036800e8fa3)) (q (w 0x31c397481d80e6 0x1cbe3e8881d021e 0xbae1d5887105d5 0x245606280730221) (w 0x4c41a782530a55 0x63c0c680f9122a 0x14ae063880a84a7 0x1db248ac1590445)))) (q (q (q (w 0x67c03989730502 0x43406287e28edb 0x1f8e3e8876d021e 0x39448ec11f0af1) (w 0x43406288e912f7 0x6343e881ad021e 0x17ea4bec72f0116 0x31407a80e5123a)) (q (w 0x1cbc045810f021a 0x25ec397497f8fa2 0x1b4039808b0bf6 0x982397c7d112fe) (w 0x1b4397810b0cf2 0x1cbe4be897f00e6 0x202a1a4c3490559 0x98407a80f108d2))) (q (q (w 0x1cbc3f080c70426 0xbd617a816088d3 0x31c02e80631015 0x1d4490850e92f7) (w 0x42c07a80f91016 0x31c23489071122 0x31c087872f0fc2 0x1f82234c72f0fc2)) (q (w 0x8f24bec72f10fe 0x11a43e8897d01ea 0x8f639787e1018e 0x90c28182870b6d) (w 0x1cbc1328251049a 0xa1c34f4469847a 0xa1c3d345b78d0e 0x214c37048099012))))) (q (q (q (q (w 0x25f6245870e90a7 0x8f24bfc52b1011 0x159c2ff498184d2 0xfda2b3c2870bba) (w 0x1aac35683b105ae 0xd6447f82870c42 0x88c1ae85b70eb2 0xb5e11284e306e2)) (q (w 0x1a4c34883b10e49 0xb5a1aec61f0d2a 0x7407c80e504b6 0x314087810b003e) (w 0x26043e884690e5e 0x17f439b85da85af 0x434133805d0ace 0x25fc07a810b018e))) (q (q (w 0xb5c11e808b0fa2 0xa1c347423d8e5e 0xa1c34242d78d4e 0x209411e83f78d3a) (w 0x159e020887888d3 0xd0e3f082630685 0x209440487d107ed 0x1cde08588248e5f)) (q (w 0x1cdc3acc0c507ed 0x47c2ff4737904a 0x177441286210ece 0xa5c1a181d304ce) (w 0x3323b3c7e108d2 0x7cc0a688ff0712 0xfc3b3828704c2 0x1cbc0048825021a)))) (q (q (q (w 0x42c3f082630e6e 0x113c48440cd904a 0x1aaa1fbc33f07ee 0x122439a86678cce) (w 0x16542dc846509a6 0xfdc1cb85650eee 0x1a6427784e909c6 0x259c35286a10cb2)) (q (w 0xc943f082970366 0x14c34d82d70bba 0x1a8a1fbc825021e 0x199a158c2b1089e) (w 0x134c23384890812 0x154c3f687b50b1e 0x1a941fb82b10616 0x1a6c1d88967064a))) (q (q (w 0x13a427186210bba 0x1f8414b81b309de 0x2094087805305ae 0x2ac06b883c8563) (w 0xa1c30f85db0b92 0x16dc412884b0562 0x1d643f082970f86 0xa5c0ba81d503a6)) (q (w 0x202407280d908d2 0x209407c80f501e2 0x3343f0826304d2 0x35a055c34302d2) (w 0xb6059802d106e 0x259408780c50c0d 0xac612e81b0819b 0x33605580730199)))))) (q (q (q (q (q (w 0x25a416bc7b7052d 0x2ac0cf83438bfe 0x257a1fbc0cd0a36 0x25a414b846984c6) (w 0x146c1fb82890bee 0x146a066c0ab019a 0x1d321fbc969052e 0xfdc0e281c104c6)) (q (w 0xfde28d80ab0bee 0x146c1fb82890685 0x17721a1c0ab033e 0xb5c34b80690246) (w 0x2ac0cf893302ba 0x574499810c82bb 0xd0c06686210bfe 0xb5e07a810c82bb))) (q (q (w 0x11642d586710cc9 0x98c29683b108a6 0x72c2bb819f04d2 0xa5c08687db01b2) (w 0xfde05582d70efe 0x92424982d70af2 0x199e09982608c3f 0x1cbe03687a10215)) (q (w 0x16ac4b382690edd 0x6cc0e5857708a6 0x199439787db052e 0x9240cf876d103a) (w 0x2ac03c806d00a6 0x181a124c61f0f9e 0x2ac03685fb0fa2 0xd0c0ae82810492)))) (q (q (q (w 0xb5c2fd461f819a 0xd0c0ae82810492 0x187c283861f019a 0x99c30040cd8686) (w 0x1f3c06685ff0502 0x574133876c82bb 0x140a0aec0cd0156 0x146a124c74d0512)) (q (w 0x576066815d04ce 0x3340ae88b50685 0x2ac3b688b4819b 0x247440e415d84ce) (w 0x334055807300da 0x140a16bc10d02ba 0x1a721a1c96b0502 0x1aca30fc0ab0fc6))) (q (q (w 0x2ac3f1861f0502 0x1cc23481b08c3f 0x11a40d582b088d3 0x2ac039810f0042) (w 0x3a0d5c61f05ae 0x33405581c9023e 0x6ac0ae85790c3e 0x2072158c2d701ea)) (q (w 0x5941fb4469823e 0x6ac2bc82b108d2 0xb5c07a861f051e 0x57606680ab02ba) (w 0x211c17541658a0e 0xaa41e641ab8012 0xb5e1ce82b1854e 0x59605581ad02c9))))) (q (q (q (q (w 0x3c40b2882b04c1 0xa24326415d82ba 0x44c06641658d4e 0x146c13382890c42) (w 0x94414b41ad82ba 0x143a9897487ef 0x209c32544698012 0x115c22981650c92)) (q (w 0x194c327882d089a 0x59631e86510462 0x2ac0b2847b08d1 0x9241fb8269019a) (w 0x57428d826504c6 0x57428d8297035a 0x187e219864a88d3 0x7040e282630491))) (q (q (w 0x2ac28d84690493 0x4642ee446982ba 0x2ac124851a8e5f 0x1d84323424982ba) (w 0x157239bc3ad0762 0x96411c806500be 0x47c2ea847b12ea 0x1d3430c83f702ca)) (q (w 0x994133826904c6 0x11a40d68249052e 0x2ac066815d0a36 0x54403281b08157) (w 0xcd41d140cd838e 0x12fc169817082a3 0x1314437864682bb 0x118a0b2c78b0ca6)))) (q (q (q (w 0x13243234171880a 0x48c2ea41ad8c9e 0x10521d1c6190493 0xe6220ac46f0892) (w 0x10cc460439985b6 0xdd4498446989ea 0x12f40bd841686eb 0x12f64ba821c882f)) (q (w 0xcf23acc23f052d 0x4ba3b3c2a90556 0x13423b6c0f301ee 0x58c1fa459b8b36) (w 0x192c338864c82c7 0x1164229844d0c86 0x9e413a874c8edf 0x1ede15382ce8f43))) (q (q (w 0x1f0e0ea81cf0e99 0x1d5407a80f11015 0x3c43b447e3818e 0x7340e985029013) (w 0x20761dc87608a07 0x1e9a415c86107ad 0x1c9a41bc0b10166 0xda415a472786da)) (q (w 0xda6063893a856b 0x21ea41bc0b5106d 0x342e5483d89ea 0x211e27989168b97) (w 0x226242cc4f510b1 0x32448a487b8166 0x22be1e788ae9183 0x19da46ac3d111a9)))))))) (q (q (q (q (q (q (q (w 0x1d5449f4677879e 0x238626388e08eab 0xb2287c01b0a1d 0x3cc0d5402d8282) (w 0x1d0627c87408357 0x22823b5c0030ed5 0x132c1b548a189e6 0x10d61f6843486d7)) (q (w 0x1cd21f5c3eb1251 0x13e4258473587da 0x235626288d48963 0xb2470c4f911c1) (w 0x1304450402d800a 0xdae1e7836a9143 0x1282234c4c308d1 0x217247fc26904c6))) (q (q (w 0x6c1a0485d86c2 0x8fc11d85ac8683 0x245e00d8220922b 0x57248ec0e11065) (w 0x304322415d82b6 0x232e1d688ca9253 0xf5a498c85908c2 0x101438f493b9232)) (q (w 0x23dc419493f8e16 0x38c08648f7817a 0x197c43a83d692cb 0x25a61fe848292cf) (w 0x25ae4a08159025d 0x1de03b80710ab9 0x1c424bfc37b0c89 0x15a24c0c703080a)))) (q (q (q (w 0x7044af800b001a 0x342c641c1838a 0x924afc0070016 0x1cd426a498380da) (w 0x1bbc24586f28e6b 0x261e11e821c930b 0x1f0e3e1828b0b59 0x1f0a4c4c0bb0439)) (q (w 0x98c22681cf03aa 0x2454145874c8f87 0x209414b8265047e 0x1f0e3e18263089a) (w 0xf8a4bac1ed12e9 0x240c4c5c85d02ae 0xa2c345498d83da 0xa2c34a498f8c92))) (q (q (w 0xf240b049918ca6 0x265620289509327 0xeb4343875f06fd 0xdf4167872506ba) (w 0x16b40b589030d22 0xa5c0cc826304ce 0xd7625785c90116 0x17f4392c1130e61)) (q (w 0x18ec4c8882506ba 0x5dc481849e86bb 0x16b224fc14102d6 0x99424f873184c6) (w 0x90c14b82430b92 0xf6c0b184d08ebf 0x13b427484e30866 0x254c222842e82c7))))) (q (q (q (q (w 0x100c20042e985d2 0x16541858461055e 0x13442dc85c10fda 0x1a0c219832500ae) (w 0x113c22a868d07ce 0x111627784e909c6 0x1d7c34988c706b9 0x11142ed45c1904a)) (q (w 0x16b40b581d31206 0x1f0c347819904c6 0x119a222c8250c76 0x1ed42ca84d31196) (w 0x138c2a585a90b5e 0x263c20281b309d2 0xd7411285c1088a 0x20944c8875f0d26))) (q (q (w 0x240a1aec7c30d1e 0x1cc2222c90d02d6 0x24522e0c1d3039a 0x17042edc29704ca) (w 0x1a4c24586908b83 0x14cc0b5849f1206 0xd742e085db052a 0x1f0c41289910b92)) (q (w 0x90c23d897486bb 0x1df4245895c893f 0x1c005800d0b1a 0x90c11d82650b83) (w 0x127e1ae849f047e 0x15a42bb88270b55 0x2c006877d0b1a 0x4d22e4c453000e)))) (q (q (q (w 0x176e003800b001a 0x127c13284570b91 0x89411d8243047e 0x172a1aec35d0f86) (w 0x34097449f83ca 0x1c6424587148b93 0x18d41d886fc8e63 0x20960e282968ebf)) (q (w 0x101423a881f08c5 0x13b427484e307b6 0x209e16e8314903f 0x1d32463c34d0901) (w 0xa5c132826303a6 0x21642c8883c9197 0x984137849e8b23 0x240c010821c922b))) (q (q (w 0x127c10e498f83da 0x15724c8c02102aa 0x9943a6499782b2 0x12ca4cdc2631333) (w 0xb3443a499d8e56 0x8ec4cc487586e2 0x267e09086189333 0x18fc04581210bed)) (q (w 0x19c61d886709343 0x1d3413789a10c31 0x1d324ccc99903fe 0x9cc4cf49a184e2) (w 0x22c2fb82251062 0x192423d84530c7e 0x1134326824708ae 0x2ac4cc823f1006)))))) (q (q (q (q (q (w 0x266606486449063 0x7448b49a38442 0x269602f8248922f 0x9260d881c70491) (w 0x8724ccc9990ab9 0x2ac0f588311252 0x194c13689a09253 0x3b44cb88029343)) (q (w 0xa5a4cbc0ab04ce 0x994131874d02d6 0x20c4055821b1006 0x3641d8876e934f) (w 0x3f432389970c32 0x24a410e80210aba 0x2ac10d89a704c2 0x269c0a789a11062))) (q (q (w 0x8605588310436 0x6fc0d8805f0ba9 0xc944aa476f8366 0x14c02f85d512a2) (w 0x190c12484ef09c6 0x2ac0a7876f08b2 0x1441df83a68493 0x26940d88049038e)) (q (w 0x92416c82db0c8e 0x116432184530c96 0x53c134863f0c32 0x194432484050156) (w 0x884494899912fe 0x115c055814f1062 0x9c424f844d0c9a 0x8412d80ab04e6)))) (q (q (q (w 0x9264b0829680a3 0x794494883104fe 0x42432543bf8156 0xc943f484310866) (w 0x1dbc020805f0baa 0x1de49480770c86 0x18fc03b89170ab9 0x4fc1df826700ef)) (q (w 0x14441686531062 0x19344bf81ed0c9e 0x24a40558021089a 0x127c1328076877f) (w 0x194c4948831077e 0x7b43278051105a 0x84226864d12fe 0x10cc40f40778156))) (q (q (w 0x114c32481b30c96 0x193403b84570362 0x194c0ef8651089a 0x7b43278051105a) (w 0x1de4bf80ab0042 0xfd4202844d0c99 0x203423a85a10e7a 0x51c0ad864908a6)) (q (w 0x13a4028882d00ee 0x77c4bf865109da 0x2ac01081ed0c9e 0x1de4ce85be80a3) (w 0x193420284ed09c6 0x1cdc42343bf8f86 0x193c4bf8651077e 0x20b432986491006))))) (q (q (q (q (w 0x113c30c897f0c9e 0x17541928590877f 0xa5c46587370366 0x200c3e1864d1062) (w 0x203432484550c86 0x13442dc881708ea 0x18641df864b0866 0x99c329882d0c9a)) (q (w 0x14440188cf0f86 0x77c0f6825b0c9e 0x13b427484e30042 0x58a010c97f0156) (w 0x1752028c48b080a 0x5644d141638376 0x2ac41889290aba 0xefe0108803031a))) (q (q (w 0xefa2dfc0c10439 0x127a39bc831052e 0x1dbe10e822102ae 0x86c4cd816b0e6d) (w 0x2ac01083bf04b2 0x16f442340219062 0xefe25184f30982 0x134239bc44f0c95)) (q (w 0x13d424584050342 0x166c23a41a18866 0x814459459b8982 0x10c02388788fd3) (w 0x10cc0dc83168087 0x18443078601080a 0x17f422584510626 0x17dc22a84590c1a)))) (q (q (q (w 0xeb4304889707a2 0x181a18bc4e709e6 0xdec303481f82ce 0x211e09185f49063) (w 0x207c41883170c29 0x207e1bc878a862f 0xc5e30383170c2e 0xa4a418c0c511d1)) (q (w 0x342fd45438a86 0x16aa467c0070016 0x23a6006800b000e 0x24a600680070261) (w 0x90c11f85db10b9 0x25560ea83f692a3 0x181a4b0c8e308f1 0xf443214997815e))) (q (q (w 0x265c34e4999879e 0x26762b088ae932f 0x15a24d0c00b001d 0x268e005800d000e) (w 0xc224aec00d12b9 0x1c22294c1a50a52 0xe924d2c6ab0296 0x21d61a6887110ea)) (q (w 0xf741fa84890ead 0x1cac3ba887d096a 0x126e0f4849a87bb 0x823abc2430435) (w 0xa2c0104285850a 0x269e25586ee8517 0x6de0db87210d75 0x1c8627e84fb0e2d))))))) (q (q (q (q (q (q (w 0x18a44d4c3c9059d 0x7b424249ab86fa 0x50e0a18522935b 0x1d415d82ed0639) (w 0xc942da42bb8a12 0x1e408742ed89ea 0x122c24885708a47 0x26be204854c8ae3)) (q (w 0x14124d8c0691169 0x243a117c22f044e 0x3a43b4450581ca 0x10140a583f481d3) (w 0x26ce034810c921f 0x224a2dac4c30b69 0x1cfc3cc49b581c6 0x26e605482ce936f))) (q (q (w 0x47408b85e50c52 0x26ee322811b0c0e 0xd56243836106a9 0x244a4dec2790f81) (w 0x26f2489c2ab076a 0xc9c16749bd84ea 0x1a262b08688937f 0x23e24e0c2fb059d)) (q (w 0xe140a849c38706 0x9ec3e049c587ae 0x271e091862884f7 0x1bb24e4c4510f31) (w 0xed418a49cb8896 0x273e1da82ce939b 0xc524e8c053034d 0x6ec41e49d38792)))) (q (q (q (w 0x27564e983d6907b 0xf5a13bc27704f5 0x265c322427b8676 0xf5c4e083fe932f) (w 0x47c2f249c1876e 0x113c1f3840093af 0x75c0e887c093b3 0x75e25186ee83a3)) (q (w 0x86a4edc053021d 0xc520fdc1fb03fe 0x1e2a4eec3d7066a 0x277e47e89dd0672) (w 0x1bda4f0c1210c51 0x1bea4f1c4c3098a 0x61c24f49e58982 0x1524297812a93cf))) (q (q (w 0x14be26289e48257 0x279626184c10e1d 0x11f623e847f0b9d 0x14bc37f84c90e39) (w 0x20fc49285fe8a5f 0x20fc42f86008b9f 0x180414185fc907f 0x2496005892890bf)) (q (w 0x3fe006800b01fd 0x1c3e26484cb0e1d 0x1eaa3a4c74908cd 0x86a3d5c4ad0296) (w 0xdac3664929825e 0x18d24f4c29d0d8e 0x1bea4f5c621094e 0x1c3e38786f7098e))))) (q (q (q (q (w 0x2a074c0ed01d1 0x344d049ed84da 0x4cc49449a1800e 0x27be1f584669253) (w 0x4d20ebc1d70de1 0x1c324f8c3e302be 0x1c4a4f9c7190986 0x278e4f186ff0996)) (q (w 0x27d638c84c50df1 0x27de137826b0e99 0x27e636e84330dbd 0x15e2081c8810205) (w 0x27ee0058007001a 0x27f632884a50c91 0x2c003800d0aed 0x1d8e3b1862293ff))) (q (q (w 0x133a500c1df0421 0x131c389477b8ef6 0x172c00683549407 0x1bf4253869e940b) (w 0x1c4426586fc940f 0x58e0b1864c9413 0x1c7a505c2050905 0x194a506c6ad094e)) (q (w 0x1f02507c64b0986 0x1c5a508c26304ca 0x184a509c6a7094e 0x19a250ac6090992) (w 0x285e006800b000e 0x27fa1ccc4cb0731 0x223a0e6c1cd03b2 0x5040b581771206)))) (q (q (q (w 0x8fc3b94a19847e 0x1b6402c85e68ee7 0x286c0dd81a69437 0x257250dc6f90bce) (w 0x257c4ba8a1d9142 0x287e112867b0bb6 0x27e637289f909a9 0x1bcc378898509a5)) (q (w 0x288e00d88909443 0x27964f28a030e39 0x237a161c2c30441 0x254246fc1411316) (w 0x28744af49518476 0x1294383498b8cf6 0x12a438d4a038946 0x1002501ca030e12))) (q (q (w 0x1c2cc4a1d882e 0x1c2e44a258b96 0x1ccc41045c98016 0x125439384809043) (w 0x28a62028820944f 0x1c006812f0ead 0x1192006c00b0b96 0x128c2dd475793de)) (q (w 0x10143a445bb8866 0x1cc44a44749894a 0x25f2386c7150e1a 0x122c1ca49498866) (w 0x1c1438587070e06 0x1c0e0e989fa872b 0x2172383c4330b8d 0x7b4481826307fa)))))) (q (q (q (q (q (w 0x2574260867a92fb 0x98c132870293df 0x216437c4703852e 0x20f62ca883c93f7) (w 0x2502515c05d0049 0x22624a0c92902be 0x25ec45f4a2d8186 0x11fe23f8400917f)) (q (w 0xf403d89231015 0x28be03781109247 0x6da4c3c0c7130d 0x2dc41841b7833e) (w 0x7360e981cc9063 0xd720b8c4f902e1 0x4b42b8435d8516 0x15c614387aa825b))) (q (q (w 0x2322a1c2830a85 0x12b42cb408d894a 0x1eae0a0898c8b2f 0xaea0d0c3db0341) (w 0x129438642bb8552 0xe564f283948e1b 0xe623abc4f30ead 0x12643364399879e)) (q (w 0x4b61f7812c8933 0x6821f7c4f50b69 0xc15d41a18986 0xbb626182ec8577) (w 0xd7a2dac9f30e19 0x2f4098466d8082 0x16d4382470d8186 0x1c3433345b58e2e)))) (q (q (q (w 0x42c419801b0cda 0xd02333c0f9021a 0x74c3ac498d9242 0x23dc48b880a8eb3) (w 0x31c085810f007a 0x288418f893891ef 0x18a415683b1117a 0x1bcc297826705ae)) (q (w 0x6ec20286e70dda 0x1bc42f286e90dda 0xcf249cc6670cbe 0x99c16b896708aa) (w 0x77432f86671272 0xcf44b341dd833e 0x1d6450849398cbe 0xa5a0eec1dd13e7))) (q (q (w 0x9043d6810f0106 0x43c00a8033016a 0x1dcc05a87b70f5a 0x20e3b98a108067) (w 0x259a3dbc03d00f5 0x7724b3c46f05a6 0x46432840838106 0x18220eec5f10c2a)) (q (w 0x288632385e70232 0x1f02518c1190ba5 0x45431b4a338eb2 0x28de32985f3146b) (w 0xefc37383b10c51 0x18ca51bc28b146e 0x28e632785ef022a 0x99c51c8a370de1))))) (q (q (w 0x98c1328a330106 0x28de11f87c09467 0x18da458c8b10bed 0x18c251cc6530226) (w 0x101451dc64d0226 0x12cc22a8743072a 0x16e41ce838f1272 0xefc39983ad0b4e)) (w 0x22c451c848b0982 0xa2c0eb81dd04ce 0x257a0eeca330106 0x49cc26504c6)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(5,98967590600843),(6,9187347844052834156712),(7,657604719695413264),(11,12885680192),(12,7674741834561635860620),(16,10603716638),(18,120407194714251),(19,13688060629973163999288),(22,6789163014883785252999),(23,954875282531164297),(25,1085473625350594713),(26,62871522110316104501043340),(33,1094495120404078731),(38,66498447057536491931697290),(40,309521584070648513799190470694),(42,927828394320977935),(51,7933036814230610911367),(59,14056995511447355031656),(65,5111781311527614657895014115311663),(69,12416393279),(70,38690090808164962095530022),(76,66498742214450520209424524),(77,87421241958547),(84,13758603409),(85,1491007),(102,788223404620783751),(110,122407096840658888262115334),(116,117658281533574),(127,65893098771575330949005467),(128,116560313409685),(129,941338644119191692),(132,1090000867967975594),(148,1342130966025822218),(149,2312442308214393945686843536597010),(150,37783396502000237560561704),(151,91819019944070),(152,94018043199622),(153,98416089710726),(154,124804368777350),(155,14905419600110310195234),(156,92918531571846),(157,95117554827398),(158,99515601338502),(161,1116998273120706712),(162,194621209362531),(166,133604085973038),(168,14228791441),(174,75264635363083714307678375),(176,1761484),(177,8855148803289835233310),(178,995405479415865374),(179,14832853207),(184,13577348635934797389872),(190,8597119583838369095820),(194,13282196222757367775272),(201,1053937981860438154),(208,309521584070648513799190732847),(209,20106865613482366968483541731550371862),(213,1053962723153666195),(214,1089990967195295774),(218,13577348635934796931113),(219,1080969473349263407),(224,8486371567602402451558),(230,869293696008462448),(232,1085485170021507217),(235,136355683942519),(237,7084382987553988771984),(238,23021416409799551119233122003667333829405805625391),(241,1522279351851835410),(249,1089971177462849682),(253,12282405030),(254,1094498968963571893),(260,95663820357678),(279,123617129618052973334986786),(284,833262149740863630),(286,118209916428351),(292,7121271973751383515282),(297,986406527639576735),(315,139102583791784),(317,16175038609),(322,10603733055),(325,10603716655),(326,16711901392),(338,30226244894692669781499910),(344,1135028616763613340),(345,9335169527060293648589),(346,16443654365),(347,1468229558448218118),(349,981898531710427271),(350,8966158069548157419667),(351,1139531116342476954),(353,69521167673662056447795350),(354,126458200121478),(357,11409768499),(359,1671321),(363,138553096478876),(370,8929282598548832698575),(372,5111761502371808746430327438917771),(373,8634062630277010899082),(374,2535593388461832583465130476830737),(378,15906562251),(379,968389382498336903),(392,111611101790347),(393,12953313375),(394,2040012),(395,121506236194840),(396,1103503417626951836),(404,116562259992721),(406,3547423),(411,16980517073),(416,118211594018951),(417,7084369478404239851583),(420,968389932053233811),(426,8966135553199758000274),(427,73148092724475682144600210),(430,9298028309594804305983),(431,73148092724470731120984203),(432,133605831123122),(436,100615985488010),(437,316948317316753594907674402878),(442,1121516168144322706),(443,14430077081),(447,8929215044004330766538),(448,1139530562760556622),(457,101167352037427),(458,7707939644316302170567715534610534),(460,12765628834750780792858),(462,1802441),(465,711654512695713822),(477,13688060625574446301264),(478,121510733349021),(479,4612231017210527318078),(480,132504104665233),(482,14832697501),(494,573075883791680385716032233651719182409766),(495,91278068624314179287916558),(497,15705358563),(498,16242229475),(499,16242262243),(500,911187042852144603715137839207),(501,2535600816102142132265419658395682),(503,309520677302469797786337919024),(507,136902151110825),(511,1139547061408858332),(518,61816606602597945616106508825641254994),(521,9335169527061300281544),(522,74962293209714411527602344),(523,16108036281),(529,2596428235151315378489095767769102),(530,15680281961188467228714),(532,932332543839166510),(534,133602945089690),(538,2535581007851665260734022372622370),(542,9335169527061703000269),(546,8966153548904489427118),(564,309520677302469803284835729470),(569,111829918476951087208980562),(571,134156727500975),(573,1859759),(574,1121529913650340019),(575,73450803871286449283686566),(585,87421443268750),(588,9335147007963584700620),(589,139104530219189),(590,9335169527061367455956),(591,100617327837352),(600,124526480408519690563682384),(606,76171477315281164491440278),(621,1139544862318362829),(632,15643415502336132104254),(639,14794739135668052885538),(640,282280554021248159845097685010),(641,7121262966551994310710),(642,113810125070481),(643,10671513742),(644,14228791503),(645,3514655),(646,3547439),(647,7933045820878834753671),(648,117660697632814),(649,91277699689437103546294314),(650,3350817),(651,9335169527060293624013),(652,15938563407515484930110),(653,105565331374143),(654,16645005533),(655,940873120095352198418110701660),(657,113811198828694),(659,11179303436498420613182),(660,1906744597028558015456429025345550),(661,7932924197847889428614),(662,9298028306845622304814),(663,138554707230843),(664,12953518253),(665,8855306451275415355536),(666,932356186828955793),(668,3547447),(669,3187043),(670,3318099),(671,80273610948675),(673,38688024556625686398550030),(674,3547457),(675,2596450522303779392823708514402326),(676,14942313105852063088706),(677,1693419988130340967),(678,15052993570294320398402),(680,3023183),(683,3481935),(684,3514703),(686,711649014735487006),(687,1135012671227568284),(688,3416411),(689,896342341883292443312474710090),(691,8966104026349072146571),(692,1035908187906162790),(693,10671538315),(694,1089951383434608754),(696,316949526095008244352936173582),(697,120960977551519),(699,1080944184179867760),(700,702641815480746012),(704,3023211),(705,3416427),(707,3481963),(708,2974031),(710,1116972981198831736),(712,4612194984015327526960),(714,3481969),(715,767575416430541658444316205106),(716,8486326530506415587462),(717,316950433342874389717281685554),(718,126035018231867061119369266),(719,3449203),(721,2596457948433337590067969590444111),(725,1053922586415644778),(726,810743601982406702),(728,139104597409992),(730,7505115550093248009750285254524978),(731,981884786002575423),(733,21270183535853054297102637166169407550),(734,14056995511997110665278),(735,968375087236792467),(736,76171477310752275358351477),(737,9003105606939157643476),(738,100616455315606),(739,2596457951153826611658494940250174),(740,98967590600871),(741,98968060395688),(742,15790989454925808517182),(743,1116992773347090489),(748,1035943925054292115),(749,124806650757288),(765,684627416971264024),(782,16980246728),(783,8633787863964255625246),(796,128654538793103),(810,1053940181017772170),(811,128657021845651),(813,16980336848),(815,136353804820632),(817,131957302051020),(818,927821796849270862),(819,1089991520709697695),(820,981864992377716826),(822,73148092724444342305022091),(824,309519165923762284773838659610),(825,990879339733221515),(827,104576695564619044209549341),(828,98416425255046),(829,1135006073687965820),(836,126038301770315034654367770),(897,869295893622431772),(899,21270183535852147602728915695626321982),(902,824252750724522122),(903,133056612221051),(912,136355549028417),(913,14228791500),(914,869290388681383961),(915,14631461015),(916,3383655),(917,3449209),(918,3088753),(919,819734300642762777),(920,9298249016208954138736),(921,15237587132714521968702),(922,4237315833064344105112890494180186472870903842),(923,127004197077022),(924,8486470663288824971398),(925,118208171548814),(926,3481959),(927,16711909583),(928,36876702132791713634959422),(929,129207314849999),(930,14228791499),(931,120960977617043),(932,2596450523211174918477958479331376),(933,100617260548135),(934,810742502202261534),(935,136353804632183),(936,136354878374007),(937,133602676392070),(938,824246153319137418),(939,61147023406922231373257586619848196130),(940,106115154387089),(941,316949224417041260440665391152),(942,37783396483988588098682928),(943,9150566931049000927325),(944,14765744282),(945,105561438289948),(946,116009685147786),(947,1080981022584717456),(948,117657543196806),(949,515043509754858294182025461899),(950,986380138286637190),(951,1040432681274671254),(952,10671538323),(953,132504104657065),(954,3449143),(955,3383643),(956,86322065752154),(957,104879037781068981967093852),(958,1134987379708313724),(959,864771402066083904),(960,3514715),(961,1139547611231781084),(962,15495841549746455691326),(963,14765646029),(964,16980238489),(965,16980353224),(966,119861130412127),(967,16980336794),(968,3481903),(969,105558351282222),(970,8486326528306385674374),(971,1053937981860438159),(972,117661569892447),(973,8966104026349407781003),(974,120410953343179),(975,3383607),(976,869287097663725598),(977,139102919491794),(978,1117005969500332110),(979,819735405792378934),(980,120410617757835),(981,76171477315285562605101225),(982,869295344068010120),(983,954876934013632654),(984,1117010368218447929),(985,10671538203),(986,3416445),(987,7600842269925313732742),(988,113810125045899),(989,13892837515),(990,819739253143093302),(991,106115288473724),(992,117659825176744),(993,132504104452159),(994,12215066743),(995,1116992773750186014),(996,96217939001483),(997,1094498968963571890),(998,120407194804371),(999,10671562899),(1000,14429708435),(1001,97866870808715),(1002,7084265876919165763648),(1003,136905573081145),(1004,16174973137),(1005,87421577379930),(1006,788217356300238987),(1007,96217938968715),(1008,105565331505215),(1009,968374535870070918),(1010,13614273655877617483884),(1011,1116998272918937664),(1012,133605830877365),(1013,6752292044734167334958),(1014,3383631),(1015,1134993976173994014),(1016,136352327803005),(1017,136353804197953),(1018,136352327802993),(1019,16175038669),(1020,113810125013131),(1021,927837191353917486),(1022,119861130018911),(1023,990912328639307915),(1024,9297983270298317709342),(1025,105564794503231),(1026,1117012564959494239),(1027,1117005967889727583),(1028,963857741834698886),(1029,824241204979908742),(1030,8929278060856559296542),(1031,2596457951153826598147146302324798),(1032,3383659),(1033,37783396492999086157127754),(1034,1116994424628682904),(1035,3383667),(1036,14698143894),(1037,94018915745931),(1038,14698127514),(1039,16980353239),(1040,316949526759199144338658934840),(1041,1040432681274695830),(1042,106115221545129),(1043,136903896195275),(1044,716157562500366352),(1045,14765711567),(1046,9298275992726473170974),(1047,3088755),(1048,968361341193633816),(1049,100615985512595),(1050,120408805466259),(1051,716156463526002742),(1052,120407194837134),(1053,113947862964516032384262166),(1054,128452980529038364334481425),(1055,1116998270905163831),(1056,138555110105300),(1057,118208171458695),(1058,8043465029807218565175),(1059,702645109115781137),(1060,108203214751035348977377327),(1061,113810125013127),(1062,14020592919508079820916),(1063,13872496541113814605880),(1064,968391031765778567),(1065,9298248997517256466510),(1066,828762948696940713),(1067,936859235224002700),(1068,1711436585461702748),(1069,8929093426470473384082),(1070,9298276039463032750258),(1071,864786796167815192),(1072,14430118095),(1073,14430118091),(1074,968389382498779286),(1075,14765686987),(1076,8966171562752638926986),(1077,990912328639324365),(1078,864778550032515136),(1079,14832853192),(1080,120410617782426),(1081,981870490875461722),(1082,1094495120403939478),(1083,1040449725516660871),(1084,1094495120404332698),(1085,87421443252359),(1086,3449191),(1087,118209782210714),(1088,1810641),(1089,69519986937908557633470598),(1090,12953493680),(1091,1080970025589129360),(1092,936862535503896711),(1093,1117012568180719711),(1094,8043708237934213775455),(1095,9298280542513306992820),(1096,133602945056918),(1097,87421510361227),(1098,981897980679020598),(1099,981897978665754648),(1100,87421241925767),(1101,133605831098551),(1102,14765629585),(1103,316949526759199150935728701496),(1104,4612231017210527072312),(1105,2596450522303779527950940601040922),(1106,104579868620789547803574363),(1107,8634067138824709456076),(1108,1135037413930541228),(1109,1139544311555875029),(1110,13356005721448725102666),(1111,104576031414278396255133725),(1112,711654513233231896),(1113,134156727894199),(1114,10671595662),(1115,1094503914349478027),(1116,15348267597156779278398),(1117,15200693646216638922860),(1118,1745104),(1119,968374535870103697),(1120,968374537145409671),(1121,120960976576587),(1122,21270122686147455757260431889602387990),(1123,1099011914909573335),(1124,128106058088617),(1125,869295893756649502),(1126,1139544311555612853),(1127,810742502202212376),(1128,623996742240588306150480822446),(1129,8486331036855090659496),(1130,12765709898993713274909),(1131,1040449725516931207),(1132,13208413754460270772294),(1133,1974499),(1134,15906504909),(1135,623996742166819333808791634089),(1136,114852565094406983399596124),(1137,3039579),(1138,8117283551094953418892),(1139,129207314825421),(1140,1053941280395296874),(1141,129207382007947),(1142,133053122240658),(1143,1089971176791556242),(1144,2596450522304591288276824347000894),(1145,1090000317138518221),(1146,9298276039463033012434),(1147,118209849516191),(1148,16175038676),(1149,16175038679),(1150,16980582608),(1151,136355885252801),(1152,16712081617),(1153,133603012305062),(1154,10671570959),(1155,100616455241875),(1156,8486470663288824971407),(1157,130306826453197),(1158,8966153548904489402536),(1159,886401642488316184145080803375),(1160,120960977551507),(1161,1089991520709894349),(1162,824252201572737178),(1163,101167351849095),(1164,14832722120),(1165,6715331001493094449206),(1166,100615985537171),(1167,7379494858986439647366),(1168,133055538421906),(1169,4685768987975204993897372616614022),(1170,98967590625448),(1171,87421510344839),(1172,828762946549137542),(1173,129204562903179),(1174,16309305557),(1175,856702567521385544690514485330),(1176,940945655755223049760129507432),(1177,819742553758810166),(1178,14765645969),(1179,106114684625049),(1180,136352395231352),(1181,13960306888),(1182,963870386017198219),(1183,9298276032309361516649),(1184,8523224525001234464906),(1185,8043496572600890507354),(1186,8043744287073070301279),(1187,9298249004114326233178),(1188,73148645725928042867335277),(1189,111829918476951087208980530),(1190,120960977551539),(1191,136903023378527),(1192,76171292622637906039029932),(1193,129207314784410),(1194,136905372475561),(1195,14698545352),(1196,10671595670),(1197,13577366650333306880080),(1198,1089970077414260850),(1200,104878816388611050562011186),(1201,120408470012063),(1202,87421711663243),(1203,74962293209717710599356568),(1204,1099011915244781735),(1205,6789226074074862731402),(1206,7084360468456138932288),(1207,105564861235264),(1208,1139516270921973824),(1209,7084337941660231131200),(1210,9298276039463032791223),(1211,105564861186112),(1212,100615985512601),(1213,7932924197847889485967),(1214,76171477315283913941647543),(1215,16711401502),(1216,9150639029324163661929),(1217,120408268595339),(1218,1135040161366614133),(1219,968374537145278527),(1220,968375087236792473),(1221,5111781311526360184714158991196216),(1222,8929206034601488801927),(1223,133603012305031),(1224,828762948294205575),(1225,14832820381),(1226,911162559004888579685101207569),(1227,963870386419859479),(1228,113260301639771),(1229,106114147663902),(1230,126034464712438064106168349),(1231,711654507393826841),(1232,810742502202146832),(1233,1035926881885814886),(1234,9150620988537844391975),(1235,133055269232695),(1236,14832345241),(1237,14832312348),(1238,134156727763127),(1239,1010195646232350740450671951938),(1240,96217939026065),(1241,96217939001489),(1242,87421711687819),(1243,1121517267856900191),(1244,10537345169),(1245,14362591297),(1246,117660697559197),(1247,14027448473),(1248,1139547061408719001),(1249,16712081628),(1250,14765203601),(1251,117658213687313),(1252,129206978855007),(1253,14362992752),(1254,16711917787),(1255,14832853145),(1256,11142477469355365228582),(1257,16711917725),(1258,16711811229),(1259,117657408086041),(1260,1089998668676251814),(1261,10671538191),(1262,16711909521),(1263,16980582545),(1264,117658213687321),(1265,138554170359931),(1266,138554707361915),(1267,824257149844938920),(1268,579421829565624924151323582526),(1269,1116992773615968284),(1270,139099765014667),(1271,9298248983227028275323),(1272,8634098644228005576842),(1273,117660697682065),(1274,1135039062123438192),(1275,92369581219870),(1276,7707939643711617773674651370356814),(1277,114856808282398597606768730),(1278,1117019162029252638),(1279,1080962878159519856),(1280,93698355485970993640685590),(1281,136355684073591),(1282,73450582451812417672675496),(1283,1117012566570098778),(1284,1117021365079072888),(1285,133605830860978),(1286,1135043457754038391),(1287,1135035759562022942),(1288,14362878120),(1289,1117024661198004336),(1290,1089990966792642584),(1291,981883686357368922),(1292,9298280515571983720617),(1293,6125881977415719326687508350492710),(1294,8855477611152610369702),(1295,5111781294299277971701136517480510),(1296,981871590387089498),(1297,1094475325906215047),(1298,69519986946915757223903382),(1299,9335174031210079535255),(1300,2596450523211359430959640590401592),(1301,120407194738827),(1302,100615985438855),(1303,932332544376094859),(1304,702640708787601433),(1305,41875712504035428978103870548022640687),(1306,1134992876326084625),(1307,7896075759992878563500),(1308,1134993977985957913),(1309,1080950782457413657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2242575,get4 s2242575 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2242575 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25720eec9f303b9 0x1bba4afc26504c6 0x1d141bf41dd83ba 0xe241c2886f07ae) (w 0x185a0eeca3303ba 0x273c4e2437f9472 0x28ce08988ce939f 0x17543d0811f0c31)) (q (w 0x7743b980830bee 0x22c40898a308f43 0x26f451ec0831463 0x7740ec87730f42) (w 0xcec51e87a0947f 0x28dc13c819d12ce 0x77451f8885052e 0x179408a86288f43))) (q (q (w 0x1e8412083c10c8a 0x1dcc4de808303ba 0x2864006408383ba 0xa5c006c19904c6) (w 0x20e04181dd8486 0x1e8608787b70215 0x5c2041c2690105 0x265430247b78866)) (q (w 0x11124b3c5d10c1a 0x25a40fd444592fa 0x67c14a844483f7 0x9944a8497d8106) (w 0xa5c4cac1ed12a3 0xd2041c08312fa 0x9a4041403590ae 0x215e4b386108107)))) (q (q (q (w 0xf6c0a383930b35 0x1a2c028848b0866 0x824349868d0d2a 0x152a028c6910d1e) (w 0x16b21c9c1710e5a 0x1a122cdc26304ca 0x71450840838106 0x1f940b840838106)) (q (w 0x70422988e90866 0x7144ff89ef0366 0x28422d6c19904c6 0x20e0418297047e) (w 0x1cb63b9844d0b35 0x11164ca8445052d 0x24c24b3c26310b9 0x16a42d787b50b2a))) (q (q (w 0x24c620284330972 0x25d422688df11a5 0x25f622383e303da 0x5c60b889490e81) (w 0xdfa4a4ca3b0c21 0xa2c4f2894902e2 0x16e42c781b3072a 0x5c64f2828b0e66)) (q (w 0x185431a81130ca1 0x280c47b8171072b 0x47c2f841718106 0x5c614a8170932b) (w 0x10cc24587e508c5 0x1a2c348868d080a 0x279434786930d2a 0x1a2c13381708d17))))) (q (q (q (q (w 0x4c15241718366 0x8f4145401387ea 0x13442dc8733054b 0x19ec47485c10866) (w 0xa5c132823f13fe 0x27945018083110a 0x280c028417182e2 0x1a2e11e835c80a3)) (q (w 0x20c0b8820900a2 0xf5c431842e80a3 0xefc26883ad0862 0x44c32741718916) (w 0x28e40c081710c66 0xf9402a8857034a 0x1ccc2dc858f0366 0x23dc14584f10f22))) (q (q (w 0x232a0b8ca030106 0x98c3ac87031466 0x5c41ca468d84ce 0x23dc13385310d1a) (w 0x5c6041805108a2 0x22c41748119001d 0x96c0f588010192 0x5ac10d822104b2)) (q (w 0x5c429789ef0eb2 0x23dc298826304ce 0xa5c041805107ca 0x242407c892082e3) (w 0xf9608c85f085d3 0xba2346c2e102c1 0x31c087810b0fa2 0x99450f42e98106)))) (q (q (q (w 0x8ec11f82e90516 0x5c6028845102e2 0x18ee47b87250c75 0x17f431d82e906b9) (w 0x14422881710412 0xf8c4b340518106 0x1114028417183da 0x56403687e280a3)) (q (w 0x8f40f5822112d6 0xba2222c0c7130e 0x20c063810f00f2 0x17042d642e980a2) (w 0x98c0e2852d1272 0x1440cf8265052e 0x27fa174c2e906ba 0x6cc0e088e90f6e))) (q (q (w 0x1ccc2c78263038a 0x2794501829704ca 0x7ac0f282488383 0xf6c1fa81470436) (w 0x1c64389870b127e 0x27943c2887d0e3a 0x253410d42499406 0x21640a783ad0ebe)) (q (w 0x22b416c82671272 0x1c5c384871107b6 0x14412481c10e36 0x22e42c187330b72) (w 0x70650189e505d2 0x170425a84051345 0x169c1328a0313fe 0x280c4f282e90e66)))))) (q (q (q (q (q (w 0x70411f823b044a 0x7060e0823f1272 0xf8c0e081ed12cd 0x127a028c05108a6) (w 0x88414b816b04ca 0x14412089890176 0xd341d240518106 0x92608986168383)) (q (w 0xd34174c8e702c1 0xcd619a816086bb 0x176a25ac68b0411 0x237c131885d04ca) (w 0xe822d6c44f03da 0xdbc200463b869a 0x14cc0ab81770ede 0x16ea0bbc2970332))) (q (q (w 0x1d644ae88e90b82 0x66447b828b02ee 0xf9c4f28263052e 0x14ce0418051089e) (w 0x166c2ddc1d302ed 0x7340bb459b852e 0x19ea0e6c263052e 0x166c0e685330b76)) (q (w 0x144227826307ce 0x73614b81990106 0x14ce30981130c65 0x3e449189210a1d) (w 0x1f44085810f117e 0x9944c5450f818e 0x89404184b5054a 0x16b40e6823f0476)))) (q (q (q (w 0x736028845700a2 0x12d6112823b1315 0x11fe20b847f0445 0x5dc12081190c29) (w 0x1d6449c41778be2 0x1154287865102ee 0xf5a0bbc44f07ce 0x5dc0414241866a)) (q (w 0x1442d681cd00a2 0x262a028c05108ae 0x23dc112823b054a 0x234c13185ca82ef) (w 0x1cb40bb87c3096a 0x144041877304ca 0x1444be80510892 0x17dc08f85d48107))) (q (q (w 0x20a0bbca310c32 0x14422680510892 0x234a041c26900a3 0xde430e41cd90aa) (w 0x12d60f585be854b 0x217211ec23d11ed 0x7b423d8477040a 0x7b4441889088ef)) (q (w 0x166e2b5880a8a1f 0x10d633786cd0869 0x27b22ddc883120d 0x8e448145bf84e2) (w 0x3f401e80ff029e 0x634130826d04e2 0x132c35a40ff83da 0x172e0f683548b83))))) (q (q (q (q (w 0x1a2e07a80ed0c31 0x1a3e07880e50af1 0x1c3a295c0f30a55 0x304483469188a6) (w 0x4cc09882608d27 0x1ae426386bc8d2b 0x7bc1a984868e07 0x3c407a858c8e4b)) (q (w 0x16ee0f585ba8e5b 0x121a3acc9210e71 0x1ae20f7c1ef0bb2 0x3dc295475f888e) (w 0x28c05284868a57 0xdec22a878c8edf 0x1ede22a87988f23 0x1e461bd879101f2))) (q (q (w 0xd841cf85091111 0x11441f184870446 0x8c3d747c38f22 0x1f0c1b0839f0036) (w 0x11441f181ed1136 0xe7e3c880f90f32 0x1e641cf89130629 0x212a1cfc37b01f2)) (q (w 0x1e343fe8003128a 0xe7e1bd839f0f23 0x1ebe1cf80c30215 0x1e644e68827074d) (w 0x1ebe1bd87af073e 0x1ff43c680750ea9 0xe7e3d7839f0006 0x266432383d30db1)))) (q (q (q (w 0xe7e1bd839e8db3 0x14223aac0c31031 0x5c23d7c3d7125a 0x1e6422a839f04d2) (w 0x68437641718eaa 0x9a437986e90dde 0x116422a868502e2 0x112c375839f0de2)) (q (w 0x5a0b8c7550f32 0x5c63aa81711376 0x5c20d0c975131d 0x5c63aa879908a2) (w 0x231c1b987a30941 0x5c41cf834d03fa 0x58415582b283fb 0x7f40b8839f076e))) (q (q (w 0xf4c36d44a187c6 0x9c2da47558c92 0x9e27584e10e62 0xe9c03380ef02ed) (w 0x5841da832705ba 0x252a033c17106fa 0x16d6327864b105a 0x1b7437088531295)) (q (w 0x169c40b85b507a6 0x77c1128027109e 0x116c0ac88c10442 0x1d541cf88070192) (w 0x19341e986de804f 0x128403380268b6b 0x9e1f181fd02e2 0x442033c0c91095))))))) (q (q (q (q (q (q (w 0x32401380f9124e 0xf4c302402782e2 0xed43fb41fd8bee 0x9e013817102c2) (w 0x100422484170441 0x235c160834d07ce 0x5c4064802702be 0x100621d8108804f)) (q (w 0x8ec11f825f144a 0x100220bc2210446 0x32410e899104be 0x62e0c584008877) (w 0x55421d823b1449 0xb840c58953082e 0x9c0b880c906ba 0x424218875a8477))) (q (q (w 0x88c110825f044a 0x289212fc4eb09c2 0x97c0aa843b03fe 0x62c11d80170372) (w 0x16d440387fb080a 0x254c17084510eaa 0x9c1ae839f02c2 0x9c22981710192)) (q (w 0x58407c895282ab 0x111c0b8802702aa 0x9e013844f004e 0xf4432441558f22) (w 0xf4432941718dea 0x18740d0418b8dfe 0xd641bc83e3073e 0x2144284800505ee)))) (q (q (q (w 0x55406480270db2 0x19e03381548343 0x19c22d81591121 0x19e0d081550192) (w 0x14428835905ed 0x554064810e8477 0x26320d0c1a104bf 0x19c0d082e1800a)) (q (w 0x1b7a033c155004e 0x1b620d0c6f9079e 0x224217bc02704be 0x32422882f7003a) (w 0x1b62033c06702aa 0x8ee11d82e1021e 0x554064802700ce 0xbde1e785e680cf))) (q (q (w 0x76c0bd88dd08dd 0x50c0f38a2d144a 0x88c48b831306fa 0x112c36c825f003a) (w 0xe7c06481610666 0x1cc0338155004e 0x9c22586d904be 0xf3c4a3406780ce)) (q (w 0x19c11d41db90a6 0x19e0aa80c9004e 0x115436c847f1281 0xb040af80c90006) (w 0x14013837306b2 0x11240aa806711ae 0x21bc3d7402780ce 0x7bc01380cb0712))))) (q (q (q (q (w 0xc72033c3e308b2 0x4e416682e700de 0x80425d8257071e 0x1df428f85aa82ab) (w 0x79e27384e10aee 0x2d405e802702a9 0x120c1b085090626 0x1ee20aac06707c6)) (q (w 0x55410d89290eda 0x7b403380bd004e 0x1164013850e80cf 0x28ba033c06702ab) (w 0x260c1b441ef81ee 0x806033879908b6 0x1f7211dc06708b5 0x80411d876901ee))) (q (q (w 0xf8c39280670f32 0x8062288067804e 0x1e641b480f7116d 0x1da407b810a8477) (w 0x8043cc823b106a 0x1992033c02700ce 0x226a100c55d07a6 0xf4c372423b869a)) (q (w 0xba41f1425f8ca6 0x19e033834d0476 0x11441f180bd0b95 0x143a11dc78d0ffa) (w 0x8ec0aa42cd88b2 0xf4433441558f1a 0x1c9c243423b8aba 0x19321acc3e300ce)))) (q (q (q (w 0x5fa1c7c6f907a2 0x10fc1c9800b0366 0x18418180310862 0x120418e84890072) (w 0x584393841105be 0x22ac284837906de 0x289c402881f144e 0xd644668219042a)) (q (w 0x5c405d845107c6 0x9c060823b0db2 0x19c0aa80c7071e 0xdcc39388f48063) (w 0x19c0aa817f86f6 0x114436c40318062 0x31c01883e305bf 0xb34018c06702aa))) (q (q (w 0xd1c43242cd804e 0x166a181c3270a12 0xc40aa873906a2 0x19c16686d9004e) (w 0x1bb440986ee8063 0xb641db86f30dd2 0x27405083ab074a 0xb3c18a80cb0de2)) (q (w 0x1bac3fe87991226 0x16ea033c0270062 0x19c3cc8459004e 0x1e6422880270ed2) (w 0x2407e835e80cf 0x1ff4033879905ce 0xd5c1d540678062 0x2ec08d85fa82ab)))))) (q (q (q (q (q (w 0x95a166c017004e 0x9a4166821f0f12 0x4f4097855d00ce 0x9c10081390266) (w 0x219210fc06706f6 0xd3c488873905ba 0x9c1db821f0182 0xd24432421f80ce)) (q (w 0xd1e3c382cd86f2 0x1b6406083790f16 0x9c10f823b00ce 0xd261b683a0843f) (w 0x101427584e100ed 0xd2416c881280ef 0x1dc0f383ad1016 0x16ac2bb877d0916))) (q (q (w 0xdec2c641e7804e 0x15b42b481e70693 0x87c0338031004e 0x87e16e82cc83cf) (w 0x1ce410f81671221 0x9c0f380c1069e 0x11642cc41e780ce 0xd1a053c0c1014e)) (q (w 0x87e03386d90182 0xb7637b83d10c95 0xf2418d801902ed 0x29c1b8837d0602) (w 0x1b641668327043e 0x29e03380c1004e 0x8ea10fc1b90eb9 0x29e0f38027014e)))) (q (q (q (w 0x1ce20f3c4510401 0x79c060834f08a2 0xb7c0538067004e 0x3f41d340a7814e) (w 0xedc0f3c2e70183 0x58448583fe8477 0x1272166c3b706da 0xedc45383450cc6)) (q (w 0x8ec4a782cc85bf 0xb360188067014e 0xd141db82b305bd 0x8ec01382cd0e72) (w 0x253c0338031014e 0x29a11dc0a70476 0x58403341e783ce 0x1de03b88e08567))) (q (q (w 0x79e0f383b50565 0x584159c2e30741 0xf4c37042cd86da 0x192c1e986dc85bf) (w 0xb7e16f864e8637 0xb3605382cd00cd 0x122c239882f0a95 0xcfc1a3c37b100e)) (q (w 0x19c01382cd0e72 0xb7c11d825f0b6a 0x79c3aa831b0062 0x1de245807683cf) (w 0x23ac033816703cd 0x29e0338167014e 0x29c033882b0db1 0x19c1bc878b03cf))))) (q (q (q (q (w 0x1bec1e8864e8477 0x62c1d68076859b 0x5c4402823b03ce 0xb7401882cd071e) (w 0x1144033837b014e 0x1182033c0a70db2 0x139c27084210b02 0x10cc1dd847280ef)) (q (w 0x6741ff40a789c2 0xb94220419d876e 0x244c1db83ff033a 0x79e41a8066833b) (w 0x31c11dc52b0215 0x1da40128066859b 0x3dc336802703ce 0xc401381e70ed2))) (q (q (w 0x19c01382cd00ce 0x79e3dd8066804b 0x9c08780790f29 0x79c1b480270ed2) (w 0x20cc03341e780ce 0x28c2918598859b 0x31c013880b059a 0x31c3fc806703ce)) (q (w 0x20ca0f3c06703ce 0x31c39c8759014a 0x19c01281e70f1a 0x8ea012c0270062) (w 0x92018c0c7004e 0x10b40aa40678896 0x3dc0868041007e 0x1e3401388350ed2)))) (q (q (q (w 0x302052c0670f32 0x59c05240c185c6 0x19c36c81e787ae 0x17642b5888c8477) (w 0x31c39c8025089a 0x19c05280270476 0x584052406783ce 0x9601280670666)) (q (w 0x115401240678f6e 0x9fc18c81fa814b 0x7b4434842d0312 0x62607c844f08ae) (w 0xedc01283130cce 0x19c052878d0772 0xc441d3406787ae 0x9c41a876901ee))) (q (q (w 0xd3c3a341e78f1a 0x229a0fdc0c10402 0x59c1eb423b8566 0x4da166c0670567) (w 0x1a1a09bc5490306 0x178a171c683079e 0x3d43e942e585ee 0x202a17bc7e303da)) (q (w 0x42c087803d0fa2 0xc4636c80c7004e 0x19e03380a5059a 0xb3631383cf0c55) (w 0xd3e2f183d30ba9 0x1b643cc81fb02c1 0x145c0b041fb804e 0xd6612f835786f6)))))))) (q (q (q (q (q (q (q (w 0xd7e1da83b30e45 0x29403386d903f6 0x21841888031014b 0x19b4086403180ce) (w 0x1e3441a876901ee 0x115401880a5004e 0x14ac0e04031804a 0xc4052802703ce)) (q (w 0xedc1dc8188804f 0x940188313004e 0x9e0128455014a 0x115401383110f19) (w 0xf4c34d4025804a 0x229a013c0250c7a 0x20f42d7403190d6 0x8c422b84b70ff6))) (q (q (w 0x201c0fe87550916 0x13841bd837d068e 0xcfc013879909d6 0xc6c18f82df0b6a) (w 0xd140a8834f0fb2 0xd641eb87990062 0xf7a033c3d70f32 0x16cc3fd850d00aa)) (q (w 0x42425b8181031e 0x122c11885b5069e 0x7f43ec815105f6 0xdcc0b08745100e) (w 0x13bc270837b06fa 0x9c16f879909d6 0xf5c1ac806707ae 0x9434e40678f32)))) (q (q (q (w 0x10cc1ed8076814b 0x626415806680ef 0x19a0e0c30f0741 0x230c05341e788aa) (w 0xc7c20286ef00ee 0x19c1eb832f0dda 0x1bac37889850de6 0x79c37440778312)) (q (w 0x142203bc18900ee 0x19c1eb80a78e86 0x1de033873f00ee 0xf5c0c4832f0339) (w 0x19c39f807700ce 0x18f41e8869e80cf 0x5843fe4077804a 0x62636c83d7064e))) (q (q (w 0x2b443b406780ce 0x77c051820d0402 0x1cac25b8489090a 0x13842c585850a72) (w 0x7f411884eb09de 0x16d2013c02706fa 0xb6401388ad11f6 0xd341d283a1008a)) (q (w 0x23d41ec83e300ce 0x201c12f88a70556 0x1e74033834d0636 0x9e033834d0742) (w 0xf5c284834b0381 0x9e013879900ce 0x19c1a6803107ad 0x19c1a683a10f3a))))) (q (q (q (q (w 0xc9c24c85088063 0xc43cc83d7065e 0x26da013c067004e 0x19a013c02706f6) (w 0x9c4e4802706ba 0xacc1ea80278312 0x133c21989ca8063 0x1bac25b85a90f6a)) (q (w 0xb3c18b84510462 0xeb427384eb09c2 0x1e641db86f3014a 0x1160188027076a) (w 0xc401383b7130a 0x19c18a86f080cf 0x19e0188027076a 0xed411882cf062d))) (q (q (w 0x62601880a5004e 0xf8c427883b0905 0x112c37684550dd2 0x1144cb84510912) (w 0x9427584ef059e 0x9c1da8799014a 0xc4378818900ce 0x11609080168063)) (q (w 0x9c1da83150061 0xc422586d88063 0xc5c118893080cf 0x9c27584e106fa) (w 0x20141c780770ffa 0x207c0c540778062 0x19c22a817100ee 0xb743fe86d9004e)))) (q (q (q (w 0xc436c84510062 0x9e01887fd06f6 0xc609081230ba1 0xc42e981250be9) (w 0x19e06288988063 0x104a03bc12505c9 0x42a052c37306ba 0xc4c0134171818a)) (q (w 0xfac42c866e8313 0xc5c0c480448317 0x5841e482cd06fa 0x982022c3d702ce) (w 0x484418418984a6 0xaac1a588a6833b 0x1144ab878c8383 0x48409285d2808b))) (q (q (w 0x14d4035801883cf 0xc040f38019804e 0x5a0fdc317079a 0xf140fd81fd8626) (w 0x22f41eb837d1232 0x7ee30e8045004e 0xc5a100c1250be1 0xf140f3425383ce)) (q (w 0x7ee4ab81fa84bf 0x1bac00b87b1043d 0x114418986ed0dd2 0x1164342844b08aa) (w 0x1bc40128045004e 0x1874379404583f6 0x1e32022c1fb008a 0x1120fdc04506f2)))))) (q (q (q (q (q (w 0x15ac404421f86f2 0x68c05682bb0216 0x1ba437586850372 0x1a7437886070dda) (w 0xc4c1c48017043e 0x112c22a845108b2 0x114013802503f6 0x6fe0df85908347)) (q (w 0xde41dc89e1062d 0xc4c1c48017073a 0x1160d18045004e 0x275a0d1c125001d) (w 0xc5431483010032 0xdec3c689d31232 0xe2c1eb8317070e 0xa340224019808a))) (q (q (w 0x1161ea80198032 0x1da0fdc37d112d 0x5c03bc37302a2 0x1e3400c80270626) (w 0x223200bc78d03f6 0x1e3401380bf018a 0xcac198825e83f7 0x5c01381fd0032)) (q (w 0x87c1be8316843f 0x181a10fc0171056 0x17941938125059e 0x7f400c80170662) (w 0x15da10fc027043e 0x94a12fc0f101ea 0xecc1dc815106ee 0x94e10f801905f2)))) (q (q (q (w 0xa3607c8761043d 0x7f410f802704a6 0x6fc0fe4253804e 0x1f6437681510bca) (w 0x1bac1db86f30766 0xc7c1d6821f04a6 0x9a0dfc0270032 0x6fc10f8253851a)) (q (w 0x1e3403b8018837f 0x1de01381fd112e 0x1d120fec0f51125 0x1141d283a70696) (w 0x64013807701f2 0x6940fd89da808b 0x6040c8850d0376 0x16cc0d082e505c6))) (q (q (w 0x54417d84530212 0x5843a284b70fb2 0x13ac27784e106e6 0x1e340df80270032) (w 0x2254445823103b6 0x6860228025112e 0x23b413081910261 0x1ea012c1bf004a)) (q (w 0x27c1308151031e 0x43400d80250012 0x3e400c83b30216 0x3e43b081bf004e) (w 0x9601380450342 0x1dc07c89530629 0x960df8027004a 0x94022c451037d))))) (q (q (q (q (w 0x941be878c804b 0x3e44a982ce80ef 0x9c01281bf00ee 0xedc1294025808a) (w 0x87a00bc025002e 0x640df8017014e 0x6625386a4802f 0x1c62012c83f0d2d)) (q (w 0x1bda013c4f909e6 0x13d438b404593f6 0x45c2e9407789e6 0xdac32540a7823a) (w 0x27f40d0c6470c86 0x76e090862e837f 0x16e445c88591425 0x7ee00b87770ac2))) (q (q (w 0x191c10fc1170c55 0x1804089863e84a7 0x46c2fa428d8c46 0xaee2dc88588567) (w 0x5c04180190e21 0xb360e980908033 0x1ad216ec0c50cf1 0x6a210fc647043e)) (q (w 0x5c0a584ad0a4e 0xb7e00b85a28353 0xb8e35f84a50d6d 0xb96219877b0731) (w 0x5f617c830102f9 0x1c7a17dc61f0c99 0x45c1594027804e 0x22e434483408567)))) (q (q (q (w 0xc3e00b87a50cca 0xe5c2d5833f0681 0x1d42188c0170732 0x229408543138892) (w 0xc6e1278824862f 0xdaa193c2db1159 0xf8c25288f5067e 0xcae389871f0e16)) (q (w 0xcbe3fa87210d75 0x1b021a2c1b90525 0xd1e3f8871f09f6 0xd2e45981ed11a1) (w 0x188c31f899d1171 0x5c35887e70d72 0xd3c15981be869f 0x15841cb80d90216))) (q (q (w 0xd2c3f087511172 0x23d40bf844d067e 0xd8c1be844907c6 0x5c4f18347075a) (w 0x1aec40786b8837f 0x17421a5c6c10fce 0x48409185fb03fa 0x1a2c44981e6869f)) (q (w 0x4141a785f50af2 0x5c1a3834a869f 0xd664cf85f68697 0x31408780630061) (w 0xd621a7c7d1069e 0x18ba146c28d0566 0xc3a159c62706d6 0x43c2b080d90622))))))) (q (q (q (q (q (q (w 0x5fc45c87df0216 0x23d41a889e30156 0x2ac1a5430f802e 0x188c08f85df117e) (w 0xa341a787d10c02 0x6fe1d681bf13c6 0x5c3d285bd13f1 0x160c24485628623)) (q (w 0xb6c45c870706d6 0x6fe1be81be8697 0x22fc05580251451 0x1adc262811f0bbe) (w 0x1aec300862305c6 0xdf41a786c10d7e 0xd6600b83470fa2 0xa321b1c1170d81))) (q (q (w 0x111c1ac836b86fa 0x42a0dfc1bf089e 0x182439d80b71052 0x45c09081230c8e) (w 0x6fe0df86b50c56 0xaca1a5c0170695 0x68445c856111aa 0x232423741a1802e)) (q (w 0x98c00342b3882a 0x7540ec81770f42 0x9941be87270566 0xf3447a82f905fe) (w 0xac422688db06e6 0x23143534359837e 0x12c21bbc0170c22 0x10cc0c584350646)))) (q (q (q (w 0x134c248848f06ee 0x5c39985b909aa 0x1c441a587168317 0x5a44f481df0316) (w 0x14742ed8311090a 0x4d43b5888704ca 0xfec1b880ad018a 0x278c15883ad11ea)) (q (w 0xbe43e880ab08ae 0x16b41be83cd0602 0x17cc3b5877c8317 0x185c1b8811f018a) (w 0x23d40c583fb0c6e 0xf3418082f90562 0x62e1b987d106fa 0x62c19f8727125d))) (q (q (w 0x278c1d688b90ac2 0x62e00b85ad0156 0xf6445688110575 0xcfc16f42bb91ea) (w 0x284c3d282db0576 0xeb40c58a0d0032 0x9a0c5c5ad06e6 0xd2c321402780ee)) (q (w 0x181203bc64b0c9a 0x18ba15dc6270226 0xaec193860f0226 0x22e42c180771292) (w 0x22bc3294077802e 0xaee37286370e26 0xcfc47a83d900ed 0x22e42b082bb0342))))) (q (q (q (q (w 0x1de00b802713c6 0x1e943e381fb115d 0x1dc506801913d6 0x2ac1b9837d0316) (w 0x9c4f183ad0b5a 0x5c028830e8033 0x62e05581a080ef 0x194c35682890655)) (q (w 0xcfc03b818b0dca 0xdcc3a8845b11ea 0x9c00c805107c6 0x6fc4f183ad06b2) (w 0x16e40224019802e 0x112422b85b70e66 0x14450389e3075a 0x5c37f86fd09e6))) (q (q (w 0xdf44228930808b 0x1bd41ac86f909e6 0x144503869f008a 0x1bfc37e86f709e6) (w 0x6600b81bf0032 0x7dc04a848f0255 0x165c44f820f080e 0x1a9c118814b1042)) (q (w 0x1c0436786110e0a 0x1d4428c85390e2e 0x8c45144045802e 0x1b8c30286db0d36) (w 0x1cd203bc0170ea2 0x19ac095c4090816 0x28a4410889f0d96 0x62e00b87330b72)))) (q (q (q (w 0x686118890f0c19 0x1a8c2ee83250e91 0xf642ed81a103a6 0x5c0d9878510fa) (w 0x10bc12c848283f7 0x14c428e826303f6 0xeb40c58225052e 0xb2a0c5c0ab0ea2)) (q (w 0x2b406282110e5a 0x7ec18b837083f7 0xf6421583f9055e 0x5fc18b41fb802e) (w 0x1c220bfc01711ea 0x1d4435589a503f6 0x62c03b41fb8156 0x2ac2298471008a))) (q (q (w 0x1ab40d08a28808b 0x7ec022870b0e32 0x14e443e817f07b2 0x22e428c87850ac2) (w 0x5343a882ef075a 0xf3417982ff08a6 0x9c02880ab0562 0x120a03bc01706fa)) (q (w 0xfd40ef83d911fe 0x169c29c87290b2e 0x52c11884b90b66 0x1c2c49f86170d5a) (w 0x1dc26289f50e3e 0x1443a880ab06fa 0x111c229814d004e 0x642278373037e)))))) (q (q (q (q (q (w 0xdfa03bc0170562 0xbbc1be8395008a 0xbfc22982b1029a 0x9c02883cd05e6) (w 0xdf41244045802e 0x11426281650c6e 0xac4223837300ee 0x11600c844f037e)) (q (w 0x1dac05688990cd1 0x143429c8a1b041e 0x182411884b90b66 0x1be420287d106fa) (w 0x182203bc6f50296 0x1dc323837d0226 0x1a7c229814d0b6e 0x1d4402286fd0c56))) (q (q (w 0xf3402882f90602 0x113c2238373004e 0x5c15881bf0032 0x31c17b880a8033) (w 0x661bd8018808b 0x1de2f4814b0bb9 0x620bfc7530ca9 0x161c19340199326)) (q (w 0x173c2a1418b8aca 0x6fe11683dc8343 0x183a00cc81f0031 0x16421141fb8242) (w 0x177c0db8211864a 0x132c30442498d76 0x5c45142b18c1e 0xb2e05d828c8577)))) (q (q (q (w 0x1c6a053c0a70745 0x41a16fc4a70956 0x5c1cd4107802e 0xbde00b830885e7) (w 0xc1a184c0170615 0x5c1864307802e 0xc3600b88a08617 0x1cca187c0170a8d)) (q (w 0x5c44f4311802e 0xcae00b8518862f 0x22e21a5c0170f09 0x5c2e64359802e) (w 0xdfe00b84f086ef 0x11a2104c0170411 0x5c4784387802e 0xe4e00b8740871f))) (q (q (w 0x171a1cac0170a51 0x5c1df4397802e 0xbb600b82ec8737 0x15c21cfc01707dd) (w 0x5c51443a1802e 0xe9600b87068747 0x20a1ddc0171041 0x5c0284083802e)) (q (w 0x2554132895c802f 0x9444474051910a 0xefe1348141081e 0x257412682b5097d) (w 0x11b423581cf07ae 0x23f2028c3bf00a2 0x1af427b871d066e 0x13dc379405180a2))))) (q (q (q (q (w 0x177a0e7c37b0d66 0x22a4237424d8232 0x170a0b9c13f02e6 0x12541e183b711b6) (w 0x14c450242b586f6 0x25542e184970976 0x14415a81cf11b6 0x27344e1837b0706)) (q (w 0x26e431940519386 0x31405f856c856b 0x269a19bc965021e 0x1bba16fc2df06f6) (w 0x9a4006438386f6 0x18cc070897a801b 0x484087810b0bde 0x1af41be8613024a))) (q (q (w 0x1aa406384df0106 0xefe1c181d705be 0x75e1c1837d03ad 0x184c1df811b0c9d) (w 0x137c04186bd03ae 0x75e1c182df0d52 0x8840d8824713cd 0xb7e06481591182)) (q (w 0x1bba1dfc0ef1229 0x2c42b643c3816e 0x92c4ae43cf8166 0x2204048424b849e) (w 0x41c196832a87a3 0x2a40b086ee865b 0xf5c4c986ee87a7 0x39c170856c87bb)))) (q (q (q (w 0xbf404c80e101c6 0x193c19b816106e6 0xf7444086130232 0x38637783d30bde) (w 0x75414b844702e5 0x5441b986ee81c7 0x18cc08f85ef02e7 0x257a19bc61301c2)) (q (w 0xed416a804f059a 0x14bc132886f1456 0x184c319811f0bde 0xf5c07085330c9e) (w 0xc5c2dc812a859b 0x2ac11883110776 0x1b4438d80830d52 0xb341c181d70cea))) (q (q (w 0x133419b83d7075a 0x207c377412b8c26 0x47c2f7817307ae 0x1c7430980e10c66) (w 0x277c38e412b8256 0x4ac27c84f50e36 0x384319811f0bde 0x1364237412b8c26)) (q (w 0x38e14b817b01c6 0x38c4ae819b0069 0x76419d827b110a 0x47c2f7812b0e2a) (w 0xd630980e10c66 0x257a070c3d11389 0x3d4495412b827e 0x5ce1e18034827f))))))))) (q (q (q (q (q (q (q (q (w 0x80c06b8015123d 0x40406b401592ba 0xe1400a814102ea 0x5cc087810b0712) (w 0xd4095824b052e 0x4541338632802b 0x5432781d30bde 0x17ba080c95f052e)) (q (w 0x9e4319811501c2 0x193c06a82950336 0xd4080824b002a 0xd61c4878a802b) (w 0x1af409189a90c65 0x1bba070c5ef002a 0x406070805d0e76 0x4041e787710ad9))) (q (q (w 0xad2080c0e110f6 0x1af4080864f022e 0x14ba070c0e1002a 0x2712080c9e511e6) (w 0xbf4472412b81c2 0x48c319811d0c9e 0x384167812b0bde 0x3841eb80150d7a)) (q (w 0x193c091863301ca 0x1af409585ef023a 0x12c22140e1802a 0xb4c048846f088e) (w 0x9ec1e583c505aa 0x18ca025c0a90676 0x49409085ef07a6 0x5435e80e10c26)))) (q (q (q (w 0x5e1c58016802b 0x53c0ff837b04ad 0x56409784b50116 0x11e2070c51b1006) (w 0x274130412b902e 0x25b41df409d83d6 0x18fc0e3824c8283 0x17c12641739006)) (q (w 0x18040c681730362 0x88406480bb0efe 0x18fc0a786b3096a 0x1aea0b9c51b1006) (w 0x188c06d844d0ce2 0x18fc2df89150d82 0x5ee401818d0a36 0xa32101c26d12e1))) (q (q (w 0x1ea20bdc17b01da 0x157c0d8804106da 0xefc13085bf0432 0x2ec0bd86b501fa) (w 0x200c0c681730a36 0x4542ef42198d66 0x200c10c89768497 0x62e0c586768433)) (q (w 0x9e619f82c30d65 0x9e423c88e305e5 0x114c35c83db05b6 0x13a406c80fd0d6a) (w 0x208c35b830509da 0x1af410c821d03be 0x19da14ac51b1006 0x13b4274827912c2))))) (q (q (q (q (w 0x1adc1ed83050c7e 0x9e628d88031046 0x66c02481af0441 0x146c0c6821d093e) (w 0x25ba024c80302e6 0x161c02482d9115a 0x1ae41ed86c10b42 0x1adc0b985bf08a6)) (q (w 0x1af428d88031046 0x11340ae81b08093 0x122c16186bf0cda 0x11e423a833f0912) (w 0xf6c13c86b50092 0x188c2af84530d72 0xa542df89150d82 0x2418284ed09d2))) (q (q (w 0x8740ef88230d6e 0x200c0c686bd0432 0x1aca024c1730a36 0x2ec1aa415d8eb2) (w 0x2420c817b07c6 0x7b413080fd0d6a 0x25dc401818d0a36 0x7b4481821d02b6)) (q (w 0x5cc28d88030092 0x1dfc25a86b28093 0x12428d880302b2 0x12d4064877e82e7) (w 0x126024851b0d66 0x146c02481730441 0x1aca024c28b0f26 0x38628d822301c2)))) (q (q (q (w 0x138c25c840512dd 0x124112880309da 0xf6c09585a682e7 0x114c35f86b902e6) (w 0x95c12c82388257 0x200c024808b03ca 0x1a0b9c51b01c2 0x5cc12382df0332)) (q (w 0x3840f281eb0266 0x1acc401851b0092 0xcfc1bd812a82e7 0x1adc35981730682) (w 0x7ac09986bd08ae 0x13a407081df03da 0x38628d880309da 0x7fc1db83b904fd))) (q (q (w 0xc22b815d074e 0x1c4020803d0012 0x22c0a180e11006 0xdec336412b8092) (w 0x1adc1ed818b0d6a 0x114c22b86bb0d72 0x18fc48a8623089a 0x1af403886b10012)) (q (w 0x4ac12385bf0d82 0x124401818d085a 0x1c6070803d0a36 0x984109855f0361) (w 0x146c07e81410b7e 0x6340ff80710472 0x4ae024880301c2 0x24001842d02b9)))))) (q (q (q (q (q (w 0x3840c6851b08ae 0x506095880308b2 0x188c10186710d81 0x1ad40a080d901da) (w 0x11343c986bb0256 0x12403882390516 0x25dc40180e1031a 0xf43bf40719006)) (q (w 0x1c410a809d04c2 0x1ad2070c0490a36 0x38407e823902f6 0x3243bf818d04c2) (w 0x85410b808b0d26 0x1e4c024851b00e2 0x200c22986b90516 0x154417b40498d66))) (q (q (w 0x22e11e80aa80e3 0x38606280bf0efd 0x126024808b0d65 0xd1a045c0db0ec5) (w 0x13f437640db839e 0x23f406d412b8d66 0x50e3f986b28283 0x50a0aec7810731)) (q (w 0xccc480817382c2 0x962e7802482f7 0x36c0b983c70879 0x5cc0bd814082e7) (w 0x5ce0bd83d68283 0x1440b9881f0285 0x14606d814108e2 0x4aa06dc15107ad)))) (q (q (q (w 0x146028832f06f6 0x822095c2850091 0x16541bf41418fc2 0x5ce06a80908287) (w 0x98c13589c70d65 0xcec071827a82f7 0x76413288850f82 0x484025862881c7)) (q (w 0x1da2025c0e30d66 0x26ec43d89b50f9e 0x21ec0fe87688317 0x45c0cdc6450f9e) (w 0x18a20e7c0e30d66 0x12c30381cf0316 0x742025c0e30d66 0x181a025c04b04d6))) (q (q (w 0x12c3148121039e 0x1bba025c0e30d66 0x5441b2830d090a 0x13c3b480910142) (w 0x42c44980630cf2 0x8944f980ab021a 0x9a437986f102f2 0xfdc08986450cbe)) (q (w 0x93c30382670c52 0x98c3e081d3052e 0x18c04340a184ca 0x3d4078804f0ed2) (w 0x44c322865f0142 0x93c0bc86290c0e 0x74c1fb829704ce 0x28613282630f82))))) (q (q (q (q (w 0x48408b819b0c0d 0x5fa071c0a10d66 0xc3437486ef089e 0x9cc0d086f30296) (w 0x173c34e86850506 0xda418a81b90de2 0x2a4342805300c6 0x26e445a889312b2)) (q (w 0x14402586ed1362 0x38c31480a10d66 0x5e6212837e8097 0x284359804b1375) (w 0x12c07289ba8097 0x38c31480a10d66 0x28605989588097 0x191408e82670d65))) (q (q (w 0x28602585e50142 0x119417b841f0dd5 0x16542ab844f034a 0xcac1bf86e90a1a) (w 0xb2059c6d70742 0x5ec13287c1049e 0x48c08a86b30c8a 0x12c2f280a10c52)) (q (w 0x39449388b4805b 0x47c08c86290c8a 0x12c2f2802d0c0e 0xf543b38098805b) (w 0xe4037808313aa 0x1da427a8965007a 0x18a413e891d0de6 0x17943d68607023e)))) (q (q (q (w 0x1dcc376802d0096 0x28611f829702ea 0x191408a82670c51 0x28602585e50142) (w 0xcc1c58027002d 0x45408f86450c0e 0x2844de82770c52 0x2ca00bc04b0bca)) (q (w 0x1bac4a986e7098a 0x1bc36b832505da 0x1bb4013810d00a6 0xe2c16787c501ea) (w 0x1da40d9851103aa 0x191430387cf126e 0x1f043798115023e 0x5ec13282690c52))) (q (q (w 0x5c34e80ab04ce 0x5e016804b0bca 0x1da44d580d10ce5 0x191407487cf0216) (w 0x48c08e86070c52 0xb400b86b3024a 0x40a00bc04b0bca 0x161c1bf402d8102)) (q (w 0x13d418888ba8067 0x1e3a025c4c30866 0xd44e2408181f2 0x7041ce82ac806b) (w 0xdda050c935113a 0x5e2059c2f70ab2 0xc42068c4cb05b6 0x236c50540e38986))))))) (q (q (q (q (q (q (w 0x1fbc32840e983d2 0x1af426486b48207 0x5e640f83fe82eb 0x5ee19183210a99) (w 0x210a0bfc0c5002d 0x122c1cb418b80e6 0xde4052419b8982 0x6861218082814b)) (q (w 0x56c3b283e31135 0x63e0c6818f1206 0x5a019c033084d 0x23b409f41c186fa) (w 0x174408d85d4839f 0xa7c21086cc83a3 0x12a40eb41d58536 0x7a6144802083cb))) (q (q (w 0x23c0488039009d 0x13e03884648073 0x2407d865705d5 0x25742648a1680e3) (w 0x7f61e583d68123 0x48c101c2730c55 0x21ec3ed89b28427 0x2461388090842f)) (q (w 0x179a10cc52f04da 0x9a42974257824a 0xc141c08a1484b3 0x14bc0d6807d0236) (w 0x132412c81750d22 0x28c04f810b002a 0x7cc03ec0050012 0x18c12b409f83f2)))) (q (q (q (w 0x9640ba80150992 0x7cc3ed810a83e7 0x91450a80150992 0x7ce04f82150432) (w 0x9640ba811b1429 0x2420d6c1f3035a 0x7e404f81ad048a 0x9cc12940918a5e)) (q (w 0x54264809f8a5e 0x179a0d6c25902ea 0x14bc334805d0426 0x9640ba80150992) (w 0x2440f581ad122e 0x24403e88ec8123 0x24601a85e680fb 0x7ce1c283890825))) (q (q (w 0x42c09180e50c55 0x1dc433480630bce 0x5d400a84c91286 0x6b403e813f04b2) (w 0x484101407d8e1e 0x5d403e81ad942a 0x54264852f04b2 0x9a40d6817480fb)) (q (w 0x6b629780150992 0x1f40d68943021d 0x4420fcc0150992 0x4fc0fc42039286) (w 0x2d40e7413f8e1e 0x6b410184930222 0x1324387813f04b6 0xc2a03ec07d002a))))) (q (q (q (q (w 0xa440d340b580b6 0x5d403e809e8223 0x1f600a84c904b2 0x27e30b84c10c25) (w 0x12209fc2730519 0x72414b41758506 0x91c0ab8902835b 0x5b40ff89248393)) (q (w 0xb1c1648460839f 0x4140f4832c83f3 0x84e10380aa8407 0x3c43f58429021d) (w 0x856010867d01ea 0x42c33e80c70d09 0x84c0108683042a 0x90c00682968427))) (q (q (w 0x5d42718083001b 0x1164109c2130156 0x85422286d6842b 0x84e01082130156) (w 0x20a10ac36f0589 0x41409580ab09c6 0x4ac055800d0426 0x18d2006c213020a)) (q (w 0x47c3184213823e 0x90e08f86368433 0x9a129c4f30cf5 0x24e212bc08304d2) (w 0x288a129c26304a6 0x65c04e4259803a 0x10b40cb81ce84ef 0x73e0f6821d0446)))) (q (q (q (w 0x9e6098881b0859 0x25e4307427b885a 0xa0e08b81210c96 0x8820c4c0f90311) (w 0x116c0af82c1143a 0x48438142218192 0x2794139862f04d2 0x1c3a142c015098e)) (q (w 0xa1430789e51382 0x183c1c58015098e 0xa1600a84c7050a 0xd4c09a80fd0505) (w 0x22cc4d6898f0c5e 0x7fc13586b913c6 0xa14131826d040a 0xd3441c80ca840b))) (q (q (w 0x32e14289e304fe 0x32c0edc27303b5 0x55c48182450c1e 0x9740e7819711d2) (w 0x1ae40048003050a 0xa1439381ce8507 0xef41c680ca8513 0xe9c18c84d70a3a)) (q (w 0xa0c1f184830512 0x1e5c1028285039e 0x11c0048003032e 0x183a141c25d0caa) (w 0xea412289e303b6 0x7240ab851d1206 0xa0c4d6889b07c6 0x195402382850d72)))))) (q (q (q (q (q (w 0x8140cb88e904ba 0x9a40ee88de8393 0xa140cb88e90392 0x9a44a841c9840a) (w 0x192c4c781170d72 0x3ec07c862f0b56 0x72421680ef01fa 0x9140fd41db850a)) (q (w 0xd5407a82ca83bb 0x55c04e83e30b56 0x7744c78903043a 0x9cc35c88e90c5e) (w 0x76c4f1826904e2 0x81414281c9085a 0x9c407e89e28393 0x53c04e88e90b56))) (q (q (w 0xa144c78903043a 0x76e12e81c9040a 0x3d407680ff13c5 0x1dba076c28501fa) (w 0x23a207fc28508f6 0x56411c81b10332 0x3b407f85ab04b2 0x814142825d03b6)) (q (w 0x46c30740ed8392 0x8fc122864b0d72 0x6340c788e90e1a 0x3b40e7842d030e) (w 0x3b610282850392 0x64a07fc0ef13c5 0x4d40ad809d04ee 0xa143b2889b07c6)))) (q (q (q (w 0x278c02186f282b3 0x55c0ac82850b7e 0x87448180ed0986 0xef2021c285131e) (w 0x234406583a7071a 0x65c00489e304fe 0xa5c3f4889b007e 0x7341f1848306c2)) (q (w 0x5640c680470086 0x8744c7825d1206 0xe9c10f4157850a 0xa5c0ab827309ae) (w 0xf8c0e6848304f6 0x9740c680470086 0x56400480ed0996 0xa144c78903043a))) (q (q (w 0x47404385e68087 0x2c35a816b02de 0x191c136826904e2 0x3f401e803b13c6) (w 0x564021842d0fb6 0xa144c78903043a 0x87a005c0ed0996 0x1dfa021c9e304d2)) (q (w 0x15742bc8269022e 0x1de402180fd0efa 0x9a414640438fb6 0x21e07684c30de6) (w 0x30c043827301fd 0x27402180c90172 0x130c2658285085a 0x91c23b404381da))))) (q (q (q (q (w 0xe00181930cf6 0xc043c269027d 0x2e406181ff032e 0x2c07684c3050a) (w 0x2f413c40038086 0x2494122825d010e 0x10c00181ff032e 0x1ea204ec00b050a)) (q (w 0x1c3401f80470196 0x11e4f18197017a 0x1b04023811b141d 0x91404e823f0c2e) (w 0xc0ff8197124a 0x2c07684c30086 0x18dc1b18a0e8007 0x278c07780f90342))) (q (q (w 0x2c07684c309ba 0x10e1428003039e 0x126c0978271000d 0x73c07e80fb13e2) (w 0xa14001889102da 0x285a023c0430016 0x132c02381ff04e2 0x2c448816d01da)) (q (w 0xe02182850006 0x29c311824b0c7d 0xedc040828d138a 0x17aa005c27304d2) (w 0x484091860f006a 0x10e35c82730c5e 0x48409180910561 0x132c13986b50c56)))) (q (q (q (w 0x2e134800b0086 0x14b40e284c311d1 0x3e44d94043833e 0x47c50785eb008f) (w 0x23a4127860f0226 0x99413189e30c5e 0x11c2f9409184ce 0x1efc30b811f1472)) (q (w 0xa5c04884c30c6e 0x99413189e30086 0x28ac32a404384ce 0x17cc048c0f9008f) (w 0x1efc30b811f1472 0x17aa04ec2670c6e 0x44c08f8a0f0122 0x18bc474824f0c1e))) (q (q (w 0x2c4f1809d0986 0x246133826504c6 0x3e413086390219 0x17ac08a8a0f013b) (w 0x278c31788e903a6 0x27432940a78016 0x19ec0e985f3022a 0xa5c05384c30c6e)) (q (w 0x99413380430122 0x10e00589e304c6 0x17cc07c8217008d 0x48409186530c2e) (w 0x4e2023c391022e 0x1e401f801b0356 0x24641c810b0f2e 0x47430b89b90be5)))))))) (q (q (q (q (q (q (w 0x19ec0488a0f0236 0x3bc135826f04c2 0x278c36080470c6e 0x2072023c0430016) (w 0x2c4f1809181de 0x21ec51585aa813b 0x283c30785eb0f9a 0x18bc08b81210246)) (q (w 0x11c26186b9013a 0x2e021800b13c6 0x10e2d584c30ef9 0x1262023c0f50d1d) (w 0xa1c289409d8556 0x2e63ff823a814f 0x66a05ec4a50745 0xe2c0f940c38946))) (q (q (w 0x32e12980508193 0xb92076c4f50749 0x12412440fb8996 0x4be27d81be81ff) (w 0x43c22a80230429 0x8e198806b063a 0x6a2035c4f90179 0x13cc06140bd850e)) (q (w 0x2961bd80a48187 0xd5a07dc4f501f5 0x12b4097413f87aa 0x55e2e086b8825f) (w 0x3c43ed84cb0b55 0x5e417a83a682b3 0x13cc2f8415b876e 0x7b4001416b8be6)))) (q (q (q (w 0x9943b980ca8007 0x20e12b82690106 0x20c065c37b002d 0x4ac0bcc0ab0107) (w 0x129c1188316830f 0xd440f88486831b 0x2ce16d80b2831f 0x64e210858905ed)) (q (w 0x79a0cbc4db02c1 0x544134815704e6 0xdcc4f1881f07ae 0x8a0ccc37d0562) (w 0x8e16b83311276 0x3ce07b80f30efd 0x31c2fb82370ca1 0x66e112821d1312))) (q (q (w 0x1d320d0c98f0a1d 0x283a0d4c1c3038e 0x28432341bf88a6 0x193c42c83ad0762) (w 0x12c1ac882d0f6a 0x40c32980210c96 0x114c32680830f8e 0x18643a68251089a)) (q (w 0x99c13281ad037e 0xcd404740a184c6 0x1dd41078997035e 0x192411584ad0696) (w 0x53c0a9816f0c7a 0x6a40df8021028e 0x14431f89f704d6 0x120a047c5f70142))))) (q (q (q (q (w 0x6c4406805f0ea6 0x12240c08327019a 0xd6402580d10b06 0x27f202fc64b0042) (w 0x1924323805f12fe 0x24432682fb0c86 0x11ec226845908ae 0x6a40df8453011e)) (q (w 0x144146826b13ee 0x17e04386530142 0x1912047c31b1335 0xc440f280a18032) (w 0xeb443788590b72 0xe24326864b0c92 0x114c22c8457138a 0x194c5078021089a))) (q (q (w 0x23c0288453006a 0x2a40b0405f80be 0xdec22a89fc811f 0x2a40b380188153) (w 0x841cd40a98c8a 0x1e2c32983ad0ca2 0x282066c97f0c9e 0x40e22580cd10de)) (q (w 0x192a050c4510141 0xc442dc83ad10b2 0x193427a802102ca 0x40c054878b0ca6) (w 0x33443780a1019a 0x2860b080168043 0xb6c17b40a9878e 0x40e219895a819b)))) (q (q (q (w 0xbe0e9802f0071 0x188a009c01307e5 0x8c411b86210106 0xf9c11080168073) (w 0x113c22b844908aa 0x185401a85f0829f 0x620a9c1210246 0xe42fa416590f2)) (q (w 0x55c43c86b28073 0x21d201ec03d0082 0xd04079856701c2 0x1e0a070c6b3069a) (w 0x101435f83750872 0x6dc0a583250846 0x1b043af86970d76 0x106402984c504b2))) (q (q (w 0x1f5422786b700a2 0x1cc10486b5000a 0x6403185df0092 0x3861a0807501c2) (w 0x14c1d08447036d 0x82422786b700a2 0x38403180730092 0x3ce448869681c3)) (q (w 0x1acc00e801b01c2 0x374290812881c3 0xe84101819501be 0x19412640bd817a) (w 0xdf430080e10c7e 0x22c08340658d66 0x2f429b84c50a16 0x52c41f80af041e)))))) (q (q (q (q (q (w 0x1974357804900a2 0x82407986010d6a 0x12420c805300ca 0x38431f86b70022) (w 0x6c1bd82e306fa 0x4600e844f0d66 0x1acc032c34d0681 0x50c233408b8022)) (q (w 0x11440018284817b 0xbe417f846e8007 0x37e041836a81bb 0x3864e28301059d) (w 0xfaa079c39b0c69 0x23cc119862b075e 0xb3c1be830d0966 0x186c02584d10c5e))) (q (q (w 0x16e42d384710c4a 0x122c07984f90622 0x12e31a84a30982 0x18bc1d788f30c55) (w 0x189430d843307d6 0xc34259822709a2 0x169c23882cf06fa 0x122c27c83110b72)) (q (w 0x20c31084a30982 0x18d4079804b0c46 0x12c01c830c8097 0x26fc1eb40398c6a) (w 0x31405f858c8097 0x41e07c887481e7 0x41c07980f70f35 0x5c25581d7094e)))) (q (q (q (w 0x81c227875081ef 0x314396810c820f 0x4a62538017021e 0x27aa0b7c2070625) (w 0x9a413986bf02a6 0x16320a9c4a7040e 0x1d403780f3057a 0x13c20d839480df)) (q (w 0x17c410483250376 0x13b426f805d00da 0xf640c7407580a6 0xc2c2a98583115a) (w 0x16341a88371055e 0x14c031805d01e6 0x4a403786e305b6 0x5c25581d70ea2))) (q (q (w 0x3dc50381070e22 0x1c5c1038153141a 0xbca0c0c4a702de 0xa8c04981e30f66) (w 0x40c03981850b1a 0x163c104853d0afe 0x15bc29d80f30ac2 0x154c3f681bd0376)) (q (w 0x334027814500ea 0x6042f883250326 0x28340b787170866 0x1bc37182db02a6) (w 0x41c388812900a6 0x19443a880f7140e 0x129c27284ed09be 0x75c1038017095a))))) (q (q (w 0x1be065804f8956 0x2ac0c38445002d 0x61c11e868480eb 0x5e403a81750282) (w 0x494058861480eb 0x1cc036858d0216 0x2c60a187568127 0xb3c1be80c90201)) (w 0x21b443f40f3850a 0x93431f40f78106 0x203 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(1,13893034107),(3,98967590600839),(5,15704932475),(6,639039),(7,657604719695413264),(8,73450914493193647333367872),(9,59485346393230877910559779293579804744),(10,1982578),(11,214),(12,1094496220117393614),(16,121509457936414),(17,9298140911678505844881),(18,1116998272919207993),(19,138555110064257),(22,7711446172624418381967),(23,524949448326762068645235622033),(24,85772108693569),(25,316949526648469137000623489066),(26,16979796113),(28,74959156763271189135605788),(30,73450877482584971299217472),(33,9298212935736029659259),(34,8966085994358712189062),(35,87421577379868),(36,12885426239),(37,14765645977),(38,66498447057536491931697290),(39,136347428249630),(40,1572993),(42,927828394320977935),(47,96217871818782),(50,1094495120403849351),(51,118208171483271),(53,4501550551669362114616),(55,7986405406),(56,1053962723153789075),(58,63),(59,8486322008206566809616),(62,16242131067),(64,16980336799),(65,1581239),(67,16979837080),(69,8966176071297988091968),(70,38690090808164962095530022),(71,14429692049),(72,1794205),(73,614071155856915004781746462737),(76,66498742214450520209424524),(77,87421241958547),(78,1139544312495554773),(79,1135040157205880856),(80,204),(82,139103993290967),(83,11142297321521979711530),(84,2072797),(85,1491007),(88,11693407061300033534034174736996377386904019402786),(89,2596450522304259138787209906733070),(90,12322780866295170981919),(92,1053963273782313099),(94,316949526648496161897325248560),(96,120960977576075),(97,4612231017211466842174),(100,139104463184025),(101,249),(102,12322906976431257542670),(104,316948317353714637049302597674),(109,14765686929),(110,1085495068377850032),(111,118209782202524),(112,10268844173),(113,15237587134363789516862),(116,16309428405),(118,309521886412797395996427124798),(121,16241598587),(123,968374535870005312),(125,309520072839559989372977274906),(127,4868253717377538828800217758162982),(128,864777999537930265),(132,1090000867967975594),(136,91276297736888601064816654),(149,12886196287),(150,37783396502000237560561704),(151,1042418959786412277015595376678),(152,94018043199622),(153,98416089710726),(154,124804368777350),(155,145657470096019569166547280476480911769634),(156,92918531571846),(157,95117554827398),(158,99515601338502),(159,139104463020241),(166,133604085973038),(167,133056410607751),(168,14228791441),(170,8929210537655118545042),(171,1053962172458033216),(172,8633792384058235338875),(173,9335169527060226564250),(174,15827788350986566361114),(176,1761484),(177,8855148803289835233310),(178,8966113033551817031834),(179,14832853207),(181,1135043455203942416),(184,118208171556999),(185,7674678797361529102476),(186,12885418031),(187,86871888822416),(188,1581119),(189,123314603015258981840576578),(190,8597178146578054185105),(191,10671546503),(196,986406527840936095),(197,118209245339783),(198,38690127778221449468633113),(203,1139544862318362839),(204,128657491943547),(205,74961333740315296645193758),(206,7932816107058248556573),(208,8966153548904489402518),(209,5387097863744825860121),(213,1053962723153666195),(218,13577348635934796931113),(219,1080969473349263407),(224,153),(231,133602944958614),(232,711652313672458256),(234,1630431716156735555),(244,10603716663),(247,986402128519151755),(252,13577380161132188737607),(254,16980246685),(256,1116971880478679065),(257,316949526648234912983139139598),(260,11677450286),(264,2596428235151278485000948348665873),(265,1116978477548118033),(268,1080949679992283153),(279,123617129618052973334986786),(288,14765711505),(289,1134992876326035473),(303,1080951332146298992),(322,16242262139),(326,105563720745112),(338,16980304080),(345,74962293209714411527741616),(347,1468229558448218118),(349,316949526648401579158459105306),(351,1139531116342476954),(359,1671321),(363,138553096478876),(366,968372336846889098),(368,1089990971020664967),(372,129207314866386),(374,309520677302469789538792636433),(377,12765696388194831515674),(379,1504246261309063182),(385,1094492920978464918),(387,1504246261309063238),(388,1504246261309030414),(389,1504245711217672206),(390,563016481592819768),(391,316949526648266451926372466710),(392,1860057023036440638),(394,2040012),(395,38690127778222552604196920),(403,109412398870107956041179215),(404,116562259992721),(405,1945625415956480062),(410,14430118033),(417,7084369478404239851583),(418,96718788444595699803684911),(420,968354193495605368),(421,1891582220428034110),(423,968361341529292865),(428,1873567821918552126),(430,133606435152087),(431,14832853201),(443,1927611017446998078),(447,1909596618937516094),(451,37783285803524145908678718),(455,316949526648509678744729436222),(457,4501550553319300980798),(461,563016481593065534),(462,1802441),(463,37783285803524144297918512),(464,38690127697123120131727374),(477,38690127778222551798890552),(480,132504104665233),(482,14832697501),(488,995392284404056200),(497,15705358563),(498,1116971880478400537),(500,911187042852144603715137839207),(518,61816606602597945616106508825641254994),(521,9335169527061300281544),(542,9335169527061703000269),(546,968374536943951935),(574,1121529913650340019),(590,9335169527061367455956),(600,124526480408519690563682384),(606,76171477315281164491440278),(639,14794739135668052885538),(640,282280554021248159845097685010),(641,7121262966551994310710),(642,113810125070481),(643,10671513742),(646,3547439),(650,3350817),(661,8080642278820653785222),(668,3547447),(671,80273610948675),(674,3547457),(683,3481935),(684,3514703),(688,3416411),(697,120960977551519),(699,1080944184179867760),(705,3416427),(707,3481963),(710,1116972981198831736),(714,3481969),(718,126035018231867061119369266),(719,3449203),(725,1053922586415644778),(728,139104597409992),(738,100616455315606),(740,98967590600871),(743,1116992773347090489),(765,684627416971264024),(797,1094495670428688586),(813,16980336848),(818,927821796849270862),(820,981864992377716826),(838,129207314866379),(842,84672194363526),(916,3383655),(918,1116980129165262968),(919,819734300642762777),(923,127004197077022),(924,8486470663288824971398),(925,118208171548814),(926,3481959),(933,100617260548135),(935,136353804632183),(939,61147023406922231373257586619848196130),(940,599232500292500697545736077446),(944,14765744282),(949,515043509754858294182025461899),(954,3449143),(958,1134987379708313724),(959,864771402066083904),(965,16980353224),(974,120410953343179),(975,3383607),(979,819735405792378934),(981,76171477315285562605101225),(986,3416445),(989,13892837515),(990,819739253143093302),(994,12215066743),(995,1116992773750186014),(996,96217939001483),(997,1094498968963571890),(1000,14429708435),(1002,7084265876919165763648),(1003,136905573081145),(1004,16174973137),(1005,87421577379930),(1014,3383631),(1034,1116994424628682904),(1036,14698143894),(1039,16980353239),(1045,14765711567),(1048,968361341193633816),(1051,716156463526002742),(1056,138555110105300),(1059,702645109115781137),(1060,108203214751035348977377327),(1061,113810125013127),(1062,14020592919508079820916),(1068,1711436585461702748),(1069,8929093426470473384082),(1070,9298276039463032750258),(1071,864786796167815192),(1075,14765686987),(1078,864778550032515136),(1079,14832853192),(1080,120410617782426),(1081,981870490875461722),(1082,1094495120403939478),(1084,1094495120404332698),(1086,3449191),(1087,118209782210714),(1088,1810641),(1090,12953493680),(1096,133602945056918),(1097,87421510361227),(1101,133605831098551),(1102,14765629585),(1110,13356005721448725102666),(1113,134156727894199),(1114,10671595662),(1118,1745104),(1123,1099011914909573335),(1126,1139544311555612853),(1127,810742502202212376),(1131,1040449725516931207),(1132,13208413754460270772294),(1139,129207314825421),(1143,1089971176791556242),(1146,9298276039463033012434),(1147,118209849516191),(1148,16175038676),(1149,16175038679),(1154,10671570959),(1158,8966153548904489402536),(1165,6715331001493094449206),(1168,133055538421906),(1177,819742553758810166),(1182,963870386017198219),(1188,1080950782457741424),(1196,10671595670),(1201,120408470012063),(1204,1099011915244781735),(1209,7084337941660231131200),(1216,9150639029324163661929),(1219,968374537145278527),(1225,14832820381),(1226,1116971880478384153),(1232,810742502202146832),(1238,134156727763127),(1239,1010195646232350740450671951938),(1241,96217939001489),(1242,87421711687819),(1248,1139547061408719001),(1250,14765203601),(1255,14698094737),(1256,11142477469355365228582),(1258,16711811229),(1260,1089998668676251814),(1262,16711909521),(1268,579421829565624924151323582526),(1269,1116992773615968284),(1280,93698355485970993640685590),(1284,1117021365079072888),(1296,981871590387089498),(1301,120407194738827),(1306,1134992876326084625),(1308,1134993977985957913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2242575 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1802081c4510c09 0x116410481b904d2 0x163c2d8843108c6 0x341c983110912) (w 0x101427c8379094a 0x1854302844b0c22 0x18ea083c60d06f6 0x1e2c08381990f3a)) (q (w 0x1812083c60506f2 0xa5c30041298896 0x6cc22c82090372 0x10cc0358463044a) (w 0x163c0948611080a 0x185c26184f30622 0x183c302800d020e 0xdec30a860d094a))) (q (q (w 0x7e4218849c820f 0x185c00988d90f16 0x122c246858f0e7a 0x10141c9831106fe) (w 0xbbc1bc860b09f2 0x12941b9800d02c2 0x184400a837b0c2a 0x5414283db0896)) (q (w 0x183c302860d020e 0x36081860508aa 0x4bc2c983e907ad 0x185420285ff0296) (w 0x16541f440138c02 0x129425c85af07ae 0x1742081c40509f2 0x23dc0a885f7023a)))) (q (q (q (w 0x4c081822507ae 0xdcc0b084530412 0xc1400c837b0c2a 0x217a009c601001a) (w 0x842009c01308a6 0x17440a582870376 0x114c44e85ff029a 0xd7400c80130106)) (q (w 0x34182816106f2 0xdec30a840509f2 0x1d41c940138c1a 0x104c30b809f0916) (w 0xde40098615002a 0x4e1bd860d06e6 0x113c00984470c21 0xa1c04185fe8027))) (q (q (w 0x40e22b85fd10be 0x12cc1d7822f135d 0x60c09680ed062e 0x6d42d3832701a2) (w 0x161c071858f0866 0x13e425384c306fe 0x17440dd82ec81c7 0x38c304886f113a)) (q (w 0xbbc30586030bf2 0x3b604185ff094e 0x3b4083c2690c2d 0x185430885fd0c1e) (w 0x4a6139884681db 0x180409480db0ba1 0x112407683730f16 0x4c1f8810308ae))))) (q (q (q (q (w 0xdec1bc8161001a 0xdcc433863a8253 0x173a096c37910de 0x4b400a830d029e) (w 0x21bc03880c10bf6 0xdec30a816106f2 0x4c081800d060a 0xebc191813680e3)) (q (w 0xe7c0688233046a 0x13e4251830d0186 0x2242060c4330372 0x21044d6896906da) (w 0x17fc060801503da 0x185c038860901c6 0x184407686010252 0x17e422b84490bfa))) (q (q (w 0xdcc1bc860b0c06 0x584177837b0c2a 0xfc4009860f001a 0xd3415f40718206) (w 0x3061bc837b02b6 0x174446380191139 0xe1c1c983250912 0x183c18281610986)) (q (w 0x129400983e3001a 0x18341bd8615080a 0x184408380c380e2 0x66412d80c081a3) (w 0x22ca060c0130016 0xeec1c980250912 0x30c30b80d10182 0x13e4252801307c6)))) (q (q (q (w 0xdec30a8611080a 0x1802061c0710c1a 0x4aa068c28102f2 0x3442ff8083088a) (w 0xc1406180d188b6 0x30e0388013001a 0x4c006830501a1 0x4fc1eb40d180e2)) (q (w 0xe4c24586170f16 0x1854308837901a2 0x30c00a828506f6 0x30e00980710c1a) (w 0x23ea068c78b0879 0x682071c8c70032 0x173c112889b06da 0x144300885f062e))) (q (q (w 0x65c13480c10912 0xde43c580d1089a 0x129400983e302c2 0xdec30a80710c1a) (w 0x1eac48640c18186 0x16c0a3811081a3 0x11d40ef819b0436 0x894068801507b6)) (q (w 0xd2c18b850d0b3e 0x12942fe885f0656 0x13cc30784c30c1a 0x113430086150c2e) (w 0x94140831680b7 0x1294300805b0bfe 0x13cc30784c30c1a 0xe8202dc6150c2e)))))) (q (q (q (q (q (w 0x6cc0e585fd00b2 0x11ba068c0830bfe 0x100c2e880d1109a 0x16e411284b30782) (w 0x5e418883170b4e 0x1834252800d00b6 0xdcc06187d900e2 0x13cc009860f0986)) (q (w 0xdec30a80c10c2e 0x122c071801480b7 0x30430b805b0912 0x4c03883e30186) (w 0xdec30a800d060a 0x9843ba8a00801b 0x662009c1a70a4a 0x16e4778879089e))) (q (q (w 0x52038c35f0031 0x15c34d40c18f96 0x207c47d40578bba 0x34613480508187) (w 0x5ac12184f30425 0xf2417f82b303b2 0x9c0b087d911f6 0xdf4006837906e6)) (q (w 0x5c068805106f6 0x1461678176804f 0x282068c4870029 0xaac05040e3876a) (w 0x1bf450480b281db 0x1c5a059c0270e22 0x1cc3964103889a 0x4ac04186aa820f)))) (q (q (q (w 0x261c378411183d2 0x1afc14086ab03d6 0x1cc036858d02f2 0x41c04941118222) (w 0x24e35f80690be2 0x2ca081c3250205 0x1aac02781030356 0x16342f880930106)) (q (w 0x1cc03680690dc6 0x114c029810500f2 0x9c1a240698222 0x24e01380bc80e7) (w 0x744092811d0bed 0x43c06289328167 0x1d3c02787c7021a 0xd3400a40bd8106))) (q (q (w 0x41e24180148207 0xa4a088c3e10029 0x125400a4129804e 0x4be01384b8825b) (w 0x135209bc02708c9 0x9c231413f804e 0x50e01384d28283 0x520a2c1ed0029)) (q (w 0x226c00a414d90f2 0x54647a8014829f 0x520a9c027061d 0x27400a415b9122) (w 0x5ae0138310813b 0xd2a0b7c0270655 0x9c1ac4179804e 0x61601383768303))))) (q (q (q (q (w 0x216a0c3c02706fd 0x9c1c7418f88e2 0x65642e80148327 0x4220cbc8750029) (w 0x11c44e0410988e2 0x68646680148337 0x27a20d4c4bd0029 0x9c1d041ab804e)) (q (w 0x236013808c835b 0xb820d7c0270775 0xc0c00a41b188e2 0x6f62388758836b) (w 0x5200cc0190029 0x9c07f41bf8c76 0x116022801481ff 0x520e1c0270575))) (q (q (w 0x11c44ec41c588fa 0xce0138032838f 0x80a074c0e90029 0x73c00a41c9804e) (w 0x73623888ee8397 0x1f20e7c4711241 0x11c4142407d88e2 0x32623880c883a3)) (q (w 0x55204fc471013d 0x59400a415588e2 0x636013818c82cb 0x5201ec03d0029) (w 0x9c05840118022 0x2c623880f2804f 0x52045c08b0029 0x1c400a406580ca)))) (q (q (q (w 0x3340c48668802b 0x54c192855903be 0x16ac3328577030a 0x10c2538231001e) (w 0x1f4405688310f4e 0x1b403c80690156 0x4344d9810b00a6 0x113422980830316)) (q (w 0x612021c37b04d2 0x1a603a83b102ba 0x12ac03482690ef9 0x20c499804701b2) (w 0x114c2d581590fb6 0x62c07a84590cca 0x3ea034c04301e2 0x41c3be84890762))) (q (q (w 0x113412f813304d2 0x16ac22c866500d2 0x3d402387db026a 0x114c02180d901e2) (w 0x13c0c040438316 0x9fc179812d0ac2 0x41c4998343067e 0x10c082804501a2)) (q (w 0xb6c0ac80e501b2 0x114c2d587db0cca 0x4f4099813508b2 0x3d40c5813b0272) (w 0x6740de404581e2 0x3e422c804710da 0x3c407a8043008a 0x1a54021c4570316))))))) (q (q (q (q (q (q (w 0x10c3e487d10316 0x1162c381868087 0x1aac034c39b0d59 0x1aac40f806880db) (w 0x1772034c3ad06f6 0x1e608f8071913a 0x18840b0837d001a 0x1a600b80ab00d2)) (q (w 0x9d414b85030e5d 0x8940e085ff004a 0x18f403484af061a 0x32c35540d18156) (w 0x23c39740cb81a2 0x18f403485ff002e 0x1564066869e81a3 0x66c3528057063e))) (q (q (w 0x12c0fe81850f7a 0x32401a80b10f8a 0xf2c068838b0156 0x1a431e80cb0d5a) (w 0xab417e80988097 0x24f4016804c80af 0x15c155837306ce 0xe741eb810d0216)) (q (w 0x5a016c0e70772 0x246c0bf810f0362 0x12c03481c1005a 0xe741eb80ed00ae) (w 0xb60e080690096 0x22041e589d500d9 0x1a4055802d075a 0x12e44e80a0805b)))) (q (q (q (w 0x7042ff404d8152 0x1884034c11f00af 0x13602685dd04e6 0x101410484570d45) (w 0x2ac1cf83870376 0x1a7a036c04d0d5a 0x26635684c50ae6 0x1a8c227806d0d49)) (q (w 0x2640b584b1080a 0x1a9c3e2838b0d56 0x17742ff831f05e2 0x36c03c83d711f2) (w 0x1b6155804d0156 0x1b431e811500e1 0xb3c2ff406d8c42 0x188402585dd023e))) (q (q (w 0x5cc14b404b80da 0x123c0bd802680db 0x140c35381f50286 0x16e403681b303b2) (w 0x1f141c5816b0d56 0x1a6c16782f90602 0x1a7c0118515098a 0x1a8406789cf024e)) (q (w 0x1ab405586990cb2 0x12c1d6828f009a 0x5a036c07f020a 0xed4011802d0032) (w 0xc54016c04d0096 0xe6c00a869c80e3 0x1ab405583cd117a 0xb402583ad009a))))) (q (q (q (q (w 0xba03cc0710d56 0xbe43783b30672 0x954017802300f1 0xa5c4428071102a) (w 0xb4036804b009a 0x21405e8026805f 0x13141ad88bd063e 0x1a6432c869f079a)) (q (w 0x12c02686ad0156 0x1a9c0d9802d020a 0xbc28181f503b2 0xc5402580e30d56) (w 0x1a42ee402d805a 0x15a016c621005a 0xb431e86210226 0x15040d98128805b))) (q (q (w 0x354070816b07a2 0x8944e280ab0f8a 0x273c356869f098a 0x177402681210bfe) (w 0x188401686970246 0x34c499810a805f 0x17fc09185dd0052 0x1a5c08b863d0242)) (q (w 0x35a014c621005a 0x18c41b87a70136 0x177409085ff00ba 0x1a5c08b863d0246) (w 0xa40178621005a 0x22040708088805f 0x17744e28029005e 0x1a5c09081230bfe)))) (q (q (q (w 0x5a014c621005a 0x1a5a016c029011e 0x17fc2ee812504ce 0xa601680290382) (w 0x1402016c9931055 0x82c107809503ee 0x1f40088156805f 0x21fc07c81b08023)) (q (w 0x6c00e815b0d66 0x6c40c80108097 0x6e03286b28023 0x3342ab806f030d) (w 0x22c35c801b0d6a 0xc940298049020a 0x1a5c3ea80630bbe 0x100c0e3401b8022))) (q (q (w 0x1adc00d84ab0126 0x12434b8011035a 0x6dc00e801f00a6 0xc944b9867f08ba) (w 0x12c3ea80630bbe 0x6e07b86b28023 0xbdc20f844f0d71 0x163c2ac81a5026e)) (q (w 0x5bc0b581850a1a 0x19fc22e81b70092 0xf200fc5df064a 0x12e01f81cd089e) (w 0x414025806f003d 0x17400d869710da 0x1f544b980110efe 0x71401e401f80a6)))))) (q (q (q (q (q (w 0x9840e687390d7e 0x3fc0098405015a 0x12b40a581ad0d66 0x6c34b801f0d6e) (w 0x21b402e803f036e 0x19fc18280110efe 0x12422e89730faa 0x96c438401180a6)) (q (w 0x6e060810302c2 0x7e0b785450251 0xf642c87b50301 0xc72024c557030d) (w 0x5a025c0610652 0x13140e1404d86da 0xa9c1e288f880af 0x12405a405d8556))) (q (q (w 0x1aba024c29b0532 0x1cec36240618782 0x180c115806080cb 0x16432085e100ca) (w 0xa6c18580b500a6 0xfe42bd8559044a 0xa6414f86810296 0x18622486cb095a)) (q (w 0x82c030844b0d85 0x14e40c3800b03be 0x52c1fc857d0e7a 0x111c2268681050e) (w 0xa6422486cb095a 0xa644244061853e 0xd43014069853e 0xd608e811b0bc2)))) (q (q (q (w 0x169427f8229003d 0x198436484af081a 0x11e40f081b90542 0x18436781790b3e) (w 0xa74255829f050e 0x1b4c116801e80db 0xd4320406d80da 0x1304245819280df)) (q (w 0x1ca038c29d053e 0xa6446c857d0a8a 0x1843678287053e 0x4843124073845a) (w 0x190403288b50c06 0x15640d380b500a6 0x1a42be857b0a1a 0x114436586c30296))) (q (q (w 0xa1c14d8299089e 0x1b3c34086af0372 0x1f5c105406580c2 0x1b540ef8141025a) (w 0x29c456800b083a 0x14e42c1858f030e 0x1ca439e86d30a1a 0x1a4039857d0aea)) (q (w 0xa1c14f829b0296 0x1b3403086cf0372 0x4dc18f865a80e7 0x14342c781a5083a) (w 0x2414185855b0fda 0xa1c14d829901f2 0x1b5403086cf0372 0x1bc26586c70986))))) (q (q (q (q (w 0x1be36684c30daa 0x36c04083ad0355 0x16436a85e1013a 0x161c320830b115a) (w 0x1bc0c380490aae 0x1cc36584550d86 0xa1c14f829b0532 0x1be36680610d9e)) (q (w 0x60c2c388ad00d9 0x1bc0e88033030e 0xa7c14d80650d9a 0x1a0435781b9050e) (w 0x1b12019c0610d9e 0x129c369806586f6 0xac00340338066 0x98c180853f0112))) (q (q (w 0xc541eb826501ea 0xc7c2f0810d0a0e 0xc1c320805300b2 0xa6c14c80b50616) (w 0x1b2c2568068800f 0x21f445686cd089e 0xa6c2a985550b06 0xae03086cf053e)) (q (w 0x12b445684c30089 0x115422886cb0d9a 0x1b3c143829f0536 0x15c363404580c2) (w 0xf5c06c80f9075a 0x13c029831f021a 0x2d418583070c82 0xac02286c3000e)))) (q (q (q (w 0xa1c14e829b0532 0x1c13486d4800f 0x1b4a003c6810066 0x1164003402b86f6) (w 0x11622981d08067 0xc1c22f845303a9 0x21f42ab858707e6 0xa6c14c8179030e)) (q (w 0xba202bc007053e 0x1a636280598206 0x662036c453000d 0x6e03683e30036) (w 0x18436780570d95 0x6a019c0330d86 0x7a40198007008a 0x115c36280070086))) (q (q (w 0x115c365401b800e 0x1e003801b095a 0x14ac29f80eb01bd 0x59c47388710172) (w 0x1c34c810302c2 0x1c34c810311ae 0x40c0a7401b8d8a 0x1a41f180070d32)) (q (w 0x1b1200dc6c50036 0xdec0ca40338186 0x51422383e301d2 0x1a6422486c50066) (w 0x4443664057800e 0x161c46c88ad0d96 0x36417985650e7a 0xa6c14c81cb0352)))))))) (q (q (q (q (q (q (w 0x15c367829d053e 0x1b4c0038699028a 0x1b1c36a84c500ca 0x46c320401b8036) (w 0x6c05d80c70c06 0x1a6404186af0d8a 0x31c043401b800e 0x6c00386990176)) (q (w 0xff40ad40618d8a 0x68413885c880d3 0x8740b6801b00d2 0x1a64030815b028a) (w 0x1014046401b800e 0x1b4c14c801b0d96 0x8940ad814700ca 0x1a640a28061043a))) (q (q (w 0x6e02b86cf000e 0xa7414f859d0301 0x51c4e840578036 0x31c0dc8223021e) (w 0xd406186410d9e 0x1a6404181750d5e 0x1c40154035800e 0x77c28680350daa)) (q (w 0x5d400d805702de 0xd600386990106 0x128c01a844f03a1 0x1b1400d837b0da6) (w 0x236401540358d02 0x5e443e844b0d9e 0x5d414f82990006 0x1b2c00d84a90106)))) (q (q (q (w 0x1c34c8681006a 0xfe4063874a8007 0x1240ef887d0c82 0xa7c14c805702f2) (w 0x6c254808302ea 0x1a6434080350d96 0xe00186c3000e 0x74426080a50da9)) (q (w 0x1b1400d800300fa 0x236401986ce8007 0x5e4038887d0daa 0x6c251829f0532) (w 0x4ac22286c48057 0x1a6404186cb0056 0x115c3698003000e 0xc02280650006))) (q (q (w 0xdf430b40038036 0x744346807c800f 0x3bc07c8a388037 0xe9c00384c100fa) (w 0x74408484c105fe 0x1e0b0807d0036 0x17cc03e80911469 0x24451c401b8982)) (q (w 0x6c4e7809f020a 0x194a00dc4c100fa 0x1f4260801b1032 0x31405f877c8057) (w 0x64400d86530056 0x1e26081d1000e 0x6e05981010c01 0x28e408c808f0be5))))) (q (q (q (q (w 0x3f4099402b8ca6 0x65c1b880a30582 0x2e0cc800b0206 0x832019c0750349) (w 0x1d4107403580ea 0x12603a816a808b 0x61202bc07502dd 0xc000406180ea)) (q (w 0x19603a82088003 0x1aa034c0750735 0xc3ab406b80ea 0x1be03a81ae80db) (w 0x9a038c0750319 0xe2001c0750006 0x1d4009402780ea 0xe603a803c8027))) (q (q (w 0x7a017c075005d 0x20c0c7401f80ea 0x1ce0a68016807b 0x7bc1dc83b500a1) (w 0xb9c1d583a7009a 0xb9c43783a6809b 0x12c15c815480a3 0xb9c00480510552)) (q (w 0x3f41738073009a 0x12e1f181508013 0x902026c4a5025d 0xb740854051903e) (w 0x1d607c896300e7 0x1f44098807304c1 0x1a41a4407380ce 0x27740ca40798762)))) (q (q (q (w 0x8c13180790032 0x19a409a82690efa 0x3943e8813100ea 0x96c0338073008e) (w 0xcd43b5402380e6 0x224c028803b05ae 0x8e01189b51456 0x17b201dc37b009d)) (q (w 0xdec013404f8432 0xf5c31b83b50032 0x1ea028c2a502c2 0x90c2f940738362) (w 0x1a41d8802680f3 0x12440014027895e 0x186c2e981bb00e2 0x131425383af0762))) (q (q (w 0x174c0dd806c8007 0x1dc017406d8c36 0x26842f58169089e 0x123c036811f0bae) (w 0x50c1f684370922 0x8c4001813f0072 0x14e402485b90b1e 0xa425384c500ae)) (q (w 0x1ba001c0270106 0x115401c84511302 0xc7c1eb83ad0032 0x21cc26280270006) (w 0x20c0148231094e 0x1e4027826304ca 0x8c257826704d2 0x4c403a4003801a)))))) (q (q (q (q (q (w 0x592013c0f902e2 0x2401f8041007a 0x3e40868761004e 0x1a403c40098fa2) (w 0x23ec00c83ad04ce 0x9e00487bb0186 0xbe0b8807b0219 0x11a01ec19f00e5)) (q (w 0x43c062800f023e 0x1f440cf802f007a 0x112c47d80190012 0x8c0068003004e) (w 0x265431a40038012 0xc011800d06f6 0x10c032400384ce 0xcd402840038006))) (q (q (w 0x44c22684591292 0x23c001800d00be 0x2413381768013 0x169c02640098006) (w 0x52c20280450f3e 0x27ac31a844f0c5a 0x20c0148113015e 0x24032808f001a)) (q (w 0x584010889c8047 0xc011802186f2 0xac0cc80388047 0x20c4f5878b10de) (w 0xc01081130c5e 0xeb40478023001a 0xa41bd86350462 0x8408982410106)))) (q (q (q (w 0xc006808f06f2 0x5840be80dc8043 0x904010894903b2 0x5da010c003011e) (w 0x8e00180211326 0x153a013c3e50ca1 0x52415b80370002 0xc2417b806b0812)) (q (w 0x17b401a8045012e 0x2bc0e485d70bc6 0x1564118806f0232 0x129c02b853900c2) (w 0x192420f87368003 0x1ac019813705ee 0x432681630c86 0x15c2c785590a1a))) (q (q (w 0x129c02a804900c2 0x6fc51040018462 0x9f40158007098a 0xc7c17880270002) (w 0xf5c47d837b02c2 0x840bb802d0046 0x34001800900ca 0x61be80830052)) (q (w 0x2a001c1cf06e1 0x80435f4009889e 0xdec201802500de 0x18c00e81c7001a) (w 0x401484ab021e 0x2e06282c106fa 0x314005815f0b89 0xd3c008804e8017))))) (q (q (q (q (w 0x64072800d11f6 0x19c425810f0216 0xdf406280050002 0xb041b881030033) (w 0x742005c00b018a 0x240018007014a 0x31400282c10016 0x6c406288188007)) (q (w 0x177c08f8622800b 0x1408740078062 0x6fc00c4005818a 0xb4447d833d05e2) (w 0x19c06281b5002a 0x1400c4009800a 0xdec1b9804a8017 0xa94005810300b2))) (q (q (w 0xe00180050012 0xdf4146808f0035 0xe00180058002 0x1e00080070019) (w 0x4c03b805b003d 0x14c02180650fa2 0x31c01480ad021a 0xea004c0050216)) (q (w 0x42c0638029020a 0x22005c00501ea 0x31c01481250456 0x1aea004c0050216) (w 0x3400580090022 0x6dc020803f016e 0x3d4449810d0216 0x10c03287d10002)))) (q (q (q (w 0x1cec4674009800a 0x4f409c813b024a 0x1dfc021800f00f6 0xc00080050fa2) (w 0xdf4047834e8017 0x400287d10efe 0x24005c00b0006 0x1c02e81608013)) (q (w 0x3d4449810b016e 0x1e00280090016 0x256428281a31061 0x1f4400387bb0efe) (w 0x260018001000a 0x1dfc004837d069d 0xc00080070f76 0xb80050fa2))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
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
  intro h16 h43 h93 h94 h95 h97 h108 h111 h112 h114 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2242575 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1329 82),(R Z2644 u123 123),Z3925⟩,⟨Z383,(R u63 Z1560 63),(R (R Z2959 u123 123) u125 125),Z4020⟩,⟨(R u94 Z703 94),(R u98 Z1949 98),Z3324,Z4145⟩,⟨Z1023,(R u108 Z2258 108),Z3801,Z1023⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1392 u95 95) u123 123),(R Z2721 u55 55),Z3944⟩,⟨(R u65 Z447 65),(R u34 Z1716 34),(R Z3017 u114 114),Z4042⟩,⟨(R u16 Z789 16),Z2014,Z3524,(R u16 Z789 16)⟩,⟨Z1130,(R (R Z2323 u111 111) u125 125),Z3839,Z1130⟩⟩,⟨⟨(R u65 Z233 65),Z1426,(R Z2802 u114 114),Z3967⟩,⟨Z554,Z1792,(R u63 Z3125 63),Z4078⟩,⟨(R u82 Z907 82),Z2070,Z3614,(R u82 Z907 82)⟩,⟨Z1210,Z2364,Z3877,Z1210⟩⟩,⟨⟨Z330,(R (R (R u93 Z1499 93) u95 95) u125 125),(R Z2880 u55 55),Z3989⟩,⟨Z645,Z1886,(R u63 Z3235 63),Z4111⟩,⟨Z965,(R u98 Z2151 98),Z3735,Z965⟩,⟨Z1239,Z2525,Z3904,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1346,Z2664,Z3930⟩,⟨(R Z401 u80 80),(R u63 Z1572 63),Z2965,Z4026⟩,⟨(R (R Z772 u80 80) u111 111),(R Z1982 u55 55),Z3335,Z4156⟩,⟨(R u93 Z1057 93),(R u112 (R u108 Z2267 108) 112),Z3808,(R u93 Z1057 93)⟩⟩,⟨⟨Z172,Z1399,(R u119 Z2727 119),(R Z3950 u43 43)⟩,⟨(R Z509 u66 66),(R u98 Z1736 98),(R u63 Z3029 63),Z4047⟩,⟨(R u18 (R u1 Z836 1) 18),Z2041,Z3542,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1155 u55 55),(R Z2327 u125 125),Z3859,(R Z1155 u55 55)⟩⟩,⟨⟨Z244,Z1430,(R u127 (R u119 Z2837 119) 127),Z3975⟩,⟨Z558,(R u34 Z1802 34),(R u63 Z3136 63),Z4087⟩,⟨Z934,Z2094,Z3633,Z934⟩,⟨Z1216,(R u112 Z2370 112),Z3883,Z1216⟩⟩,⟨⟨Z334,(R u94 (R u93 Z1530 93) 94),(R u119 Z2888 119),Z3998⟩,⟨(R u93 Z650 93),Z1898,(R u63 Z3240 63),(R Z4118 u43 43)⟩,⟨Z970,(R u98 Z2160 98),Z3756,Z970⟩,⟨(R u93 Z1268 93),(R u34 (R u18 Z2551 18) 34),Z3912,(R u93 Z1268 93)⟩⟩⟩,⟨⟨⟨Z88,Z1367,(R Z2694 u114 114),Z3936⟩,⟨(R Z405 u80 80),(R u16 Z1623 16),Z2978,Z4031⟩,⟨(R (R Z776 u95 95) u111 111),Z1991,Z3465,Z4160⟩,⟨(R u93 Z1069 93),Z2276,Z3827,(R u93 Z1069 93)⟩⟩,⟨⟨(R Z189 u66 66),Z1404,Z2753,Z3957⟩,⟨Z539,Z1752,Z3086,Z4067⟩,⟨(R u82 (R u65 Z862 65) 82),(R u112 Z2046 112),Z3572,(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1176 u95 95),Z2339,Z3863,(R Z1176 u95 95)⟩⟩,⟨⟨(R Z299 u66 66),Z1438,(R u127 (R u119 Z2846 119) 127),Z3979⟩,⟨(R u108 Z595 108),(R u108 (R u98 Z1836 98) 108),(R Z3199 u30 30),Z4097⟩,⟨Z949,Z2106,Z3680,Z949⟩,⟨Z1224,(R u63 Z2398 63),Z3895,Z1224⟩⟩,⟨⟨Z342,(R u94 (R u93 Z1535 93) 94),Z2912,Z4008⟩,⟨(R u93 Z656 93),(R u98 Z1932 98),(R u63 (R Z3247 u55 55) 63),(R Z4122 u43 43)⟩,⟨(R u82 Z1000 82),(R (R Z2222 u111 111) u123 123),Z3774,(R u82 Z1000 82)⟩,⟨(R u93 Z1280 93),Z2594,Z3916,(R u93 Z1280 93)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1381,Z2700,Z3940⟩,⟨(R u65 Z434 65),(R u34 (R u1 Z1663 1) 34),Z2997,Z4036⟩,⟨(R u16 Z782 16),(R u119 Z2000 119),Z3495,Z4164⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2300,Z3832,(R u94 (R u82 Z1113 82) 94)⟩⟩,⟨⟨(R u65 Z221 65),Z1414,Z2787,Z3962⟩,⟨Z546,Z1777,(R Z3096 u44 44),Z4074⟩,⟨(R u82 Z901 82),(R u112 Z2055 112),Z3579,(R u82 Z901 82)⟩,⟨Z1191,(R u112 Z2359 112),Z3873,Z1191⟩⟩,⟨⟨Z310,(R u94 (R u93 Z1478 93) 94),(R u127 (R u119 Z2852 119) 127),Z3983⟩,⟨Z618,Z1852,(R u94 Z3223 94),Z4104⟩,⟨Z960,(R Z2115 u97 97),Z3686,Z960⟩,⟨Z1228,Z2488,Z3899,Z1228⟩⟩,⟨⟨Z346,(R u94 Z1540 94),Z2938,Z4014⟩,⟨(R u93 Z660 93),(R u98 Z1942 98),(R u63 Z3269 63),Z4129⟩,⟨(R u82 Z1010 82),(R u112 (R u108 Z2254 108) 112),Z3789,(R u82 Z1010 82)⟩,⟨(R u82 Z1316 82),(R Z2620 u55 55),Z3920,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 (R u82 Z1331 82) 94),Z2647,Z3926⟩,⟨Z385,(R u63 Z1562 63),(R (R Z2960 u123 123) u125 125),Z4022⟩,⟨(R Z719 u80 80),Z1955,Z3325,Z4153⟩,⟨Z1027,(R u112 (R u108 Z2261 108) 112),Z3803,Z1027⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1393 u95 95) u123 123),(R Z2722 u55 55),Z3946⟩,⟨(R u65 Z449 65),(R u34 Z1720 34),(R u63 Z3019 63),Z4044⟩,⟨(R u16 Z791 16),Z2017,Z3536,(R u16 Z791 16)⟩,⟨(R Z1151 u55 55),(R Z2324 u111 111),Z3840,(R Z1151 u55 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1427,(R Z2804 u114 114),Z3969⟩,⟨Z555,(R Z1795 u97 97),(R u63 Z3126 63),Z4079⟩,⟨(R u82 Z910 82),(R Z2088 u43 43),Z3617,(R u82 Z910 82)⟩,⟨Z1211,(R u112 Z2367 112),Z3880,Z1211⟩⟩,⟨⟨Z331,(R u94 (R u93 Z1527 93) 94),(R Z2881 u55 55),Z3991⟩,⟨Z646,Z1887,(R u63 Z3236 63),Z4112⟩,⟨Z966,(R u108 (R u98 Z2154 98) 108),Z3737,Z966⟩,⟨(R Z1260 u29 29),(R (R Z2537 u97 97) u114 114),Z3906,(R Z1260 u29 29)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1363,Z2665,Z3932⟩,⟨Z402,(R u63 Z1573 63),Z2966,Z4028⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z1983 u55 55),Z3337,Z4157⟩,⟨(R u93 Z1058 93),(R u112 (R u108 Z2268 108) 112),Z3809,(R u93 Z1058 93)⟩⟩,⟨⟨Z173,Z1400,(R u119 Z2739 119),Z3951⟩,⟨(R Z510 u66 66),(R u98 Z1739 98),(R u63 Z3031 63),Z4048⟩,⟨(R u18 (R u1 Z838 1) 18),(R u112 Z2042 112),Z3543,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u119 Z1159 119),(R (R Z2328 u111 111) u125 125),Z3860,(R u119 Z1159 119)⟩⟩,⟨⟨Z287,Z1432,(R u127 (R u119 Z2840 119) 127),Z3976⟩,⟨Z560,(R u98 Z1826 98),(R u63 Z3138 63),Z4091⟩,⟨Z935,Z2096,Z3639,Z935⟩,⟨Z1217,(R u112 Z2371 112),Z3884,Z1217⟩⟩,⟨⟨Z335,(R u94 (R u93 Z1532 93) 94),(R u119 Z2892 119),Z4005⟩,⟨Z651,(R Z1901 u97 97),(R u63 Z3242 63),(R Z4119 u43 43)⟩,⟨(R u82 Z997 82),(R u108 Z2198 108),Z3763,(R u82 Z997 82)⟩,⟨(R u93 Z1273 93),(R u34 (R u18 Z2557 18) 34),Z3913,(R u93 Z1273 93)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1369,(R Z2696 u114 114),Z3937⟩,⟨Z406,(R Z1628 u30 30),Z2991,Z4032⟩,⟨(R u16 Z778 16),(R u119 Z1994 119),Z3467,Z4161⟩,⟨Z1072,Z2281,Z3828,Z1072⟩⟩,⟨⟨(R Z190 u66 66),Z1407,Z2755,Z3958⟩,⟨Z543,Z1765,(R Z3092 u44 44),(R Z4068 u43 43)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u112 Z2051 112),Z3575,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R u112 Z2356 112),Z3864,Z1182⟩⟩,⟨⟨Z300,Z1440,(R u127 (R u119 Z2847 119) 127),Z3980⟩,⟨(R u108 Z600 108),(R u108 (R u98 Z1839 98) 108),(R Z3200 u30 30),Z4099⟩,⟨Z950,Z2109,Z3682,Z950⟩,⟨Z1225,(R u63 Z2402 63),Z3896,Z1225⟩⟩,⟨⟨Z343,(R u94 (R u93 Z1536 93) 94),Z2933,Z4010⟩,⟨Z657,(R u98 Z1936 98),(R u63 Z3265 63),(R Z4123 u43 43)⟩,⟨(R u82 Z1007 82),(R u112 (R u108 Z2250 108) 112),Z3784,(R u82 Z1007 82)⟩,⟨Z1285,(R Z2615 u55 55),Z3917,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1389 u95 95) u123 123),Z2707,Z3941⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1666 1) 34),Z2998,Z4038⟩,⟨(R u16 Z783 16),(R u119 Z2003 119),Z3496,Z4165⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2302,Z3833,(R u94 (R u82 Z1119 82) 94)⟩⟩,⟨⟨(R u65 Z225 65),Z1421,Z2789,Z3963⟩,⟨Z548,Z1779,(R u108 Z3113 108),Z4075⟩,⟨(R u82 Z902 82),(R u112 Z2057 112),Z3608,(R u82 Z902 82)⟩,⟨Z1192,Z2361,Z3874,Z1192⟩⟩,⟨⟨Z320,(R u94 (R u93 Z1479 93) 94),(R u119 Z2855 119),Z3984⟩,⟨Z622,Z1866,(R (R Z3224 u125 125) u128 128),Z4108⟩,⟨Z961,Z2117,Z3688,Z961⟩,⟨Z1229,Z2499,Z3900,Z1229⟩⟩,⟨⟨Z349,(R u94 Z1541 94),Z2946,Z4016⟩,⟨(R u93 Z663 93),(R u98 Z1943 98),(R u63 Z3271 63),Z4130⟩,⟨(R u82 Z1011 82),(R u112 (R u108 Z2255 108) 112),Z3791,(R u82 Z1011 82)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R u119 Z2632 119),Z3921,(R u94 (R u82 Z1319 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u94 (R u82 Z1332 82) 94),Z2652,Z3928⟩,⟨Z389,(R u63 Z1563 63),(R (R Z2961 u123 123) u125 125),(R Z4023 u43 43)⟩,⟨Z724,Z1958,Z3328,Z4154⟩,⟨(R Z1048 u29 29),(R u112 (R u108 Z2262 108) 112),Z3805,(R Z1048 u29 29)⟩⟩,⟨⟨(R u65 Z130 65),Z1394,(R Z2724 u55 55),Z3947⟩,⟨(R u65 Z450 65),(R u34 (R Z1729 u2 2) 34),(R u63 Z3023 63),Z4045⟩,⟨(R u16 Z794 16),Z2021,Z3539,(R u16 Z794 16)⟩,⟨(R Z1153 u55 55),(R (R Z2325 u111 111) u125 125),Z3847,(R Z1153 u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1428,(R Z2805 u114 114),(R Z3970 u43 43)⟩,⟨Z556,(R Z1796 u97 97),(R u63 Z3127 63),(R Z4081 u43 43)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2091,Z3619,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1213,(R u112 Z2368 112),Z3881,Z1213⟩⟩,⟨⟨Z332,(R u94 (R u93 Z1528 93) 94),(R Z2883 u55 55),Z3994⟩,⟨(R u93 Z647 93),Z1892,(R u63 Z3237 63),Z4113⟩,⟨Z967,(R u108 (R u98 Z2157 98) 108),Z3738,Z967⟩,⟨(R u93 Z1262 93),(R (R Z2538 u97 97) u114 114),(R Z3907 u43 43),(R u93 Z1262 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1364,Z2671,Z3934⟩,⟨(R Z403 u80 80),(R Z1574 u29 29),Z2968,Z4029⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R Z1984 u55 55),Z3339,Z4158⟩,⟨(R u93 Z1063 93),(R u108 Z2269 108),Z3823,(R u93 Z1063 93)⟩⟩,⟨⟨Z175,Z1401,(R u119 Z2742 119),Z3955⟩,⟨Z512,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z3036 63),Z4049⟩,⟨(R u18 (R u1 Z840 1) 18),Z2044,Z3559,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u119 Z1171 119),Z2329,Z3861,(R u119 Z1171 119)⟩⟩,⟨⟨(R Z296 u66 66),Z1433,(R u127 (R u119 Z2841 119) 127),Z3977⟩,⟨Z562,(R u108 (R u98 Z1827 98) 108),Z3177,Z4093⟩,⟨Z938,Z2102,Z3641,Z938⟩,⟨Z1222,Z2380,Z3885,Z1222⟩⟩,⟨⟨Z340,(R u94 (R u93 Z1533 93) 94),(R u119 Z2895 119),Z4006⟩,⟨(R u93 Z652 93),(R Z1903 u97 97),(R u63 Z3243 63),(R Z4120 u43 43)⟩,⟨(R u82 Z998 82),(R u108 Z2200 108),Z3765,(R u82 Z998 82)⟩,⟨(R u93 Z1274 93),(R u34 (R u18 Z2560 18) 34),Z3914,(R u93 Z1274 93)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1370,(R Z2697 u114 114),Z3938⟩,⟨(R u1 Z420 1),(R u94 Z1643 94),Z2992,Z4033⟩,⟨(R u16 Z779 16),(R u119 Z1996 119),Z3475,Z4162⟩,⟨(R u18 Z1077 18),Z2297,Z3829,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1412,Z2767,Z3959⟩,⟨Z544,(R Z1768 u43 43),Z3093,Z4069⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 Z2052 112),Z3577,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1189,(R u112 Z2357 112),Z3866,Z1189⟩⟩,⟨⟨Z308,Z1444,(R u127 (R u119 Z2849 119) 127),Z3981⟩,⟨(R u108 Z611 108),(R u108 (R u98 Z1840 98) 108),(R Z3201 u30 30),Z4101⟩,⟨Z951,(R Z2112 u97 97),Z3683,Z951⟩,⟨Z1226,(R u112 (R u108 Z2472 108) 112),Z3897,Z1226⟩⟩,⟨⟨Z344,(R u94 Z1538 94),Z2934,Z4011⟩,⟨(R u93 Z658 93),(R u98 Z1937 98),(R u63 Z3266 63),Z4127⟩,⟨(R u82 Z1008 82),(R u108 Z2252 108),Z3786,(R u82 Z1008 82)⟩,⟨Z1288,(R Z2616 u55 55),Z3918,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1390 u95 95) u123 123),Z2709,Z3942⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1668 1) 34),(R Z3015 u114 114),(R Z4039 u43 43)⟩,⟨(R u16 Z785 16),(R Z2006 u111 111),Z3505,Z4166⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2311,Z3835,(R u94 (R u82 Z1120 82) 94)⟩⟩,⟨⟨(R u65 Z231 65),Z1423,Z2793,Z3964⟩,⟨Z550,Z1789,(R u108 Z3117 108),Z4076⟩,⟨(R u82 Z903 82),Z2060,Z3611,(R u82 Z903 82)⟩,⟨Z1201,Z2362,Z3875,Z1201⟩⟩,⟨⟨Z328,(R u94 (R u93 Z1481 93) 94),Z2859,Z3987⟩,⟨Z631,Z1880,(R u63 Z3232 63),Z4109⟩,⟨Z962,(R u108 (R u98 Z2145 98) 108),Z3704,Z962⟩,⟨Z1231,Z2512,Z3901,Z1231⟩⟩,⟨⟨Z352,(R u94 Z1542 94),Z2948,Z4017⟩,⟨(R u93 Z664 93),(R u98 Z1944 98),(R u63 Z3273 63),Z4131⟩,⟨(R u82 Z1012 82),(R u112 (R u108 Z2256 108) 112),Z3792,(R u82 Z1012 82)⟩,⟨(R u82 Z1323 82),(R u119 Z2633 119),Z3922,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1341,Z2655,(R Z3929 u43 43)⟩,⟨(R Z400 u80 80),(R u63 Z1571 63),(R (R Z2964 u123 123) u125 125),Z4024⟩,⟨Z750,(R Z1979 u55 55),Z3333,Z4155⟩,⟨(R u93 Z1051 93),(R u112 (R u108 Z2266 108) 112),Z3806,(R u93 Z1051 93)⟩⟩,⟨⟨Z139,Z1398,(R Z2726 u55 55),Z3949⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),(R u63 Z3025 63),Z4046⟩,⟨(R (R u16 Z802 16) u48 48),(R u112 Z2039 112),Z3540,(R (R u16 Z802 16) u48 48)⟩,⟨(R Z1154 u55 55),(R (R Z2326 u111 111) u125 125),Z3858,(R Z1154 u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1429,(R u127 (R u119 Z2834 119) 127),Z3971⟩,⟨Z557,(R u34 Z1800 34),(R u63 Z3135 63),Z4083⟩,⟨Z917,Z2093,Z3620,Z917⟩,⟨Z1214,(R u112 Z2369 112),Z3882,Z1214⟩⟩,⟨⟨Z333,(R u94 (R u93 Z1529 93) 94),(R Z2884 u55 55),(R Z3996 u43 43)⟩,⟨Z648,Z1893,(R u63 Z3239 63),(R Z4114 u43 43)⟩,⟨Z969,(R u108 (R u98 Z2158 98) 108),Z3739,Z969⟩,⟨Z1265,(R (R Z2539 u97 97) u114 114),Z3908,Z1265⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1366,Z2691,Z3935⟩,⟨(R Z404 u80 80),Z1606,Z2977,Z4030⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u119 Z1987 119),Z3341,Z4159⟩,⟨(R u93 Z1064 93),(R u108 Z2273 108),Z3826,(R u93 Z1064 93)⟩⟩,⟨⟨Z186,Z1403,(R Z2751 u125 125),Z3956⟩,⟨Z518,Z1746,Z3071,Z4065⟩,⟨(R u82 (R u65 Z859 65) 82),(R u112 Z2045 112),Z3560,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u119 Z1174 119),Z2335,Z3862,(R u119 Z1174 119)⟩⟩,⟨⟨(R Z298 u66 66),Z1437,(R u127 (R u119 Z2843 119) 127),Z3978⟩,⟨Z565,(R u98 Z1829 98),Z3198,Z4095⟩,⟨Z948,Z2103,Z3644,Z948⟩,⟨Z1223,(R u63 Z2396 63),Z3886,Z1223⟩⟩,⟨⟨Z341,(R u94 (R u93 Z1534 93) 94),(R Z2911 u128 128),Z4007⟩,⟨(R u93 Z654 93),Z1905,(R u63 Z3246 63),(R Z4121 u43 43)⟩,⟨(R u82 Z999 82),(R u108 Z2205 108),Z3773,(R u82 Z999 82)⟩,⟨Z1277,(R u34 (R u18 Z2561 18) 34),Z3915,Z1277⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1375,(R Z2699 u114 114),Z3939⟩,⟨(R u1 Z423 1),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2995,Z4035⟩,⟨(R u16 Z780 16),Z1997,Z3493,Z4163⟩,⟨(R u94 (R u82 Z1107 82) 94),Z2299,Z3830,(R u94 (R u82 Z1107 82) 94)⟩⟩,⟨⟨(R u1 Z212 1),Z1413,Z2768,Z3960⟩,⟨Z545,(R Z1770 u43 43),(R Z3094 u44 44),Z4073⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 Z2054 112),Z3578,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1190,(R u112 Z2358 112),Z3868,Z1190⟩⟩,⟨⟨Z309,Z1446,(R u127 (R u119 Z2850 119) 127),Z3982⟩,⟨(R Z612 u80 80),(R u98 Z1841 98),(R u94 Z3222 94),(R Z4103 u43 43)⟩,⟨Z952,(R Z2114 u97 97),Z3684,Z952⟩,⟨Z1227,(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3898,Z1227⟩⟩,⟨⟨Z345,(R u94 Z1539 94),Z2935,Z4012⟩,⟨Z659,(R u98 Z1938 98),(R u63 Z3268 63),Z4128⟩,⟨(R u82 Z1009 82),(R u108 Z2253 108),Z3787,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),(R Z2619 u55 55),Z3919,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z1391 u123 123),Z2710,Z3943⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1669 1) 34),(R Z3016 u114 114),Z4040⟩,⟨(R u16 Z788 16),Z2011,Z3506,Z4167⟩,⟨Z1129,Z2320,Z3837,Z1129⟩⟩,⟨⟨(R u65 Z232 65),Z1425,Z2799,Z3966⟩,⟨Z551,Z1790,(R (R Z3119 u123 123) u128 128),Z4077⟩,⟨(R u82 Z906 82),Z2064,Z3613,(R u82 Z906 82)⟩,⟨Z1202,Z2363,Z3876,Z1202⟩⟩,⟨⟨Z329,(R u93 Z1490 93),Z2871,Z3988⟩,⟨Z633,Z1882,(R u63 Z3233 63),Z4110⟩,⟨Z963,(R u98 Z2148 98),Z3733,Z963⟩,⟨Z1235,Z2513,Z3903,Z1235⟩⟩,⟨⟨Z353,(R u94 Z1552 94),Z2958,Z4019⟩,⟨Z666,(R u98 Z1948 98),Z3319,Z4132⟩,⟨Z1021,(R u108 Z2257 108),Z3793,Z1021⟩,⟨(R u94 (R u82 Z1325 82) 94),(R u119 Z2639 119),Z3923,(R u94 (R u82 Z1325 82) 94)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
