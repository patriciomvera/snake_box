import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10604027934) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1466531) (lf 1053962173398221003) (lf 203417436438578)) (node (node (lf 2080497671) (lf 119860592590926) (lf 2080497671) (lf 2080497671)) (lf 12684992683) (lf 6107603027) (lf 3547567)) (node (lf 30238650327059) (lf 3825655861) (lf 120410617757850) (lf 3244369)) (node (lf 85837127663781805736280076) (lf 1745097) (lf 127558852821158) (lf 3441023))) (node (node (node (lf 11208302727) (lf 14630469667) (lf 11208302727) (lf 11208302727)) (lf 56628540153895) (lf 15906480269) (lf 2039929)) (node (node (lf 82209907429036952849055752) (lf 136353804124246) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 166029477330958) (lf 5973385299) (lf 3178789)) (node (lf 118209782161559) (lf 136901614297257) (lf 68725718556701) (lf 3318163)) (node (lf 10805829787) (lf 118211393167559) (lf 132506789159081) (lf 9664503824))) (node (node (node (lf 900812294652502150) (lf 12214362166) (lf 900812294652502150) (lf 900812294652502150)) (lf 3825541129) (lf 114363102445710) (lf 68727329366109)) (node (node (lf 3422740499) (lf 15435874405) (lf 3422740499) (lf 3422740499)) (lf 11289650596080848748562) (lf 14430126278) (lf 3326259)) (node (lf 101715631349911) (lf 11658900734476825231388) (lf 53332555800609) (lf 3391851)) (node (lf 2214846481) (lf 7047028807) (lf 129207784521898) (lf 119856968712216))) (node (node (node (lf 7453250302387237781643) (lf 15033909344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 102815948431499) (lf 123709085573265) (lf 1056893)) (node (node (lf 99516339658901) (lf 138554169589866) (lf 99516339658901) (lf 99516339658901)) (lf 16443220149) (lf 66526963769417) (lf 3178821)) (node (lf 87421711769747) (lf 12483739806) (lf 827491) (lf 3277173)) (node (lf 88521357598865) (lf 50033081278475) (lf 8855504637150434525356) (lf 123155772080156)))) (node (node (node (node (lf 1204363) (lf 16107421726) (lf 1204363) (lf 1204363)) (lf 1417379) (lf 1679437) (lf 8121131093)) (node (node (lf 87420906365067) (lf 126457662455886) (lf 87420906365067) (lf 87420906365067)) (lf 11879686285) (lf 5839151123) (lf 3457297)) (node (lf 47830836371463) (lf 8120639543) (lf 53332555817045) (lf 3293523)) (node (lf 846764701413228692) (lf 125358554317000) (lf 1908841) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 1876131) (lf 13355835527) (lf 13355835527)) (lf 88859811120682653817520134) (lf 44535523106831) (lf 13872528070710125199448)) (node (node (lf 97316511015049) (lf 15369715802) (lf 97316511015049) (lf 97316511015049)) (lf 401449) (lf 16443416787) (lf 3309861)) (node (lf 118209782210711) (lf 833265998702641304) (lf 6510338139) (lf 3490145)) (node (lf 10671579287) (lf 118210990497927) (lf 1925227) (lf 16107307024))) (node (node (node (lf 2885804043) (lf 123157516910646) (lf 2885804043) (lf 2885804043)) (lf 12416524455) (lf 53331750412361) (lf 14020102025498824900668)) (node (node (lf 5570453523) (lf 1966181) (lf 5570453523) (lf 5570453523)) (lf 1482805) (lf 53332287348821) (lf 3506487)) (node (lf 828746454143238280) (lf 139100906021037) (lf 1843408) (lf 3178861)) (node (lf 2214830105) (lf 5973286921) (lf 13429720636300764741676) (lf 126454038577176))) (node (node (node (lf 95118293082253) (lf 15704997994) (lf 95118293082253) (lf 95118293082253)) (lf 837764100167843978) (lf 132505178579089) (lf 3162371)) (node (lf 954862087250813074) (lf 31339772796951) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 120407060603027) (lf 1441222253529727008) (lf 1876195) (lf 3375481)) (node (lf 123705863938201) (lf 99740291179273090748661770) (lf 132507057856689) (lf 16107405340)))) (node (node (node (node (lf 1105927) (lf 12215148598) (lf 1105927) (lf 1105927)) (lf 1876137) (lf 6241787981) (lf 112434676557187076642734132)) (node (node (lf 113810124972175) (lf 138552290541646) (lf 113810124972175) (lf 113810124972175)) (lf 15906218125) (lf 118211795902611) (lf 3326235)) (node (lf 87421443301523) (lf 8120639541) (lf 51133398294557) (lf 3539287)) (node (lf 1302559) (lf 56630687899719) (lf 13282196222757233557544) (lf 10939924496))) (node (node (node (lf 7305658333200028598407) (lf 15704809578) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 819747502366670982) (lf 12322848423588720590862) (lf 136905641238713)) (node (node (lf 6493974569610265067656) (lf 138553095848026) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 1761367) (lf 3244331)) (node (lf 7896026205551489900690) (lf 12550758555) (lf 6376087639) (lf 3309923)) (node (lf 1318945) (lf 127008023044231) (lf 1630362445917274154) (lf 86871619387416))) (node (node (node (lf 9597722763) (lf 128655075131446) (lf 9597722763) (lf 9597722763)) (lf 15637815465) (lf 12396576851988690042896) (lf 139104597409980)) (node (node (lf 12013723795) (lf 16912449637) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 66526963769431) (lf 3350935)) (node (lf 17044376608787) (lf 851282596235411612) (lf 15101198496) (lf 3285391)) (node (lf 6509830173) (lf 15638077641) (lf 132507057873069) (lf 138548666662936))) (node (node (node (lf 1171471) (lf 13825065027) (lf 1171471) (lf 1171471)) (lf 3288703019) (lf 132506252353681) (lf 3260675)) (node (lf 30238247673875) (lf 1396146674501828630) (lf 51133398212635) (lf 3162443)) (node (lf 120407194820755) (lf 614467) (lf 1892455) (lf 3219847)) (node (lf 1008894837821472912) (lf 113813212455051) (lf 132506990543024) (lf 10940039198)))) (node (node (node (node (lf 2617368583) (lf 13825064995) (lf 2617368583) (lf 2617368583)) (lf 1026919682631073954) (lf 15906480331) (lf 139104664330421)) (node (node (lf 927820697673220230) (lf 15369683030) (lf 927820697673220230) (lf 927820697673220230)) (lf 3288653839) (lf 117661972979858) (lf 3440927)) (node (lf 100615985504407) (lf 94300641405253634983526424) (lf 53332555767837) (lf 3391835)) (node (lf 10551960966121102983182) (lf 56630687883271) (lf 136904835915977) (lf 113259361976336))) (node (node (node (lf 92919001391241) (lf 16644333688) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 113813078204559) (lf 136905574121656)) (node (node (lf 7674638256168252850312) (lf 128657893703776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1466419) (lf 12617996333166656897046) (lf 3522863)) (node (lf 1253401) (lf 8389107765) (lf 6376054815) (lf 3178857)) (node (lf 53328528793629) (lf 1035945575462789254) (lf 130307900137643) (lf 12483493912))) (node (node (node (lf 13624270987) (lf 1523779) (lf 13624270987) (lf 13624270987)) (lf 1400875) (lf 123709085573321) (lf 1056863)) (node (node (lf 14161436819) (lf 136354877866086) (lf 14161436819) (lf 14161436819)) (lf 12685090997) (lf 66526426882073) (lf 3473729)) (node (lf 50029859659795) (lf 1135011022027194524) (lf 106993846205060452603936802) (lf 3424627)) (node (lf 6509830161) (lf 1663051) (lf 139104396091597) (lf 12483526684))) (node (node (node (lf 5301739535) (lf 15435874371) (lf 5301739535) (lf 5301739535)) (lf 7315267629) (lf 8855446076609772716176) (lf 3416479)) (node (lf 47830836387863) (lf 12416639127) (lf 12765570287955624935450) (lf 3440975)) (node (lf 120409073868939) (lf 827469) (lf 1612345848116297766) (lf 3539325)) (node (lf 417827) (lf 129207314800843) (lf 7852417075) (lf 113260301500446))))) (node (node (node (node (node (lf 1138823) (lf 15369224222) (lf 1138823) (lf 1138823)) (lf 1859747) (lf 981897982156300426) (lf 203416228479026)) (node (node (lf 43432789794823) (lf 123159127523406) (lf 43432789794823) (lf 43432789794823)) (lf 11611234445) (lf 5704933395) (lf 3383707)) (node (lf 47830836371475) (lf 66524279136309) (lf 14698561690) (lf 3260753)) (node (lf 86322065875085) (lf 1876169) (lf 1044962122311188646) (lf 3473791))) (node (node (node (lf 13355786375) (lf 14631067738) (lf 13355786375) (lf 13355786375)) (lf 3691307015) (lf 1062963875027697804) (lf 66528306077753)) (node (node (lf 79724190736521) (lf 138552827412566) (lf 79724190736521) (lf 79724190736521)) (lf 166029074677774) (lf 6241820755) (lf 3195173)) (node (lf 118208171532435) (lf 136901614297241) (lf 68725718491165) (lf 3375457)) (node (lf 88521357582479) (lf 127007486189767) (lf 8855486620552901755048) (lf 15369109520))) (node (node (node (lf 1138699) (lf 113261912113206) (lf 1138699) (lf 1138699)) (lf 7046897705) (lf 113813011087502) (lf 68727329366077)) (node (node (lf 5570224147) (lf 15436914790) (lf 5570224147) (lf 5570224147)) (lf 102816485367955) (lf 14430126230) (lf 3359031)) (node (lf 6789122479188201341064) (lf 103916399665309) (lf 106390194929471084095537184) (lf 3441003)) (node (lf 53328528793617) (lf 5973352521) (lf 1941613) (lf 123155503644696))) (node (node (node (lf 86321394720907) (lf 1523813) (lf 86321394720907) (lf 86321394720907)) (lf 129205167038635) (lf 132505178595473) (lf 8658034785)) (node (node (lf 117108525703317) (lf 16644964472) (lf 117108525703317) (lf 117108525703317)) (lf 16443154581) (lf 53332287234073) (lf 3195205)) (node (lf 87421711769739) (lf 4094107697) (lf 860261) (lf 3309941)) (node (lf 123705863954585) (lf 58829174300683) (lf 9298226494919463764140) (lf 15369207836)))) (node (node (node (node (lf 1335435) (lf 136350046027806) (lf 1335435) (lf 1335435)) (lf 1482915) (lf 5436448843) (lf 8121131061)) (node (node (lf 113809185431691) (lf 128656685744206) (lf 113809185431691) (lf 113809185431691)) (lf 15906250925) (lf 6107586579) (lf 3522833)) (node (lf 47832447049751) (lf 66524279136297) (lf 53332555817037) (lf 3359063)) (node (lf 846764701413228684) (lf 1630279) (lf 66527500755017) (lf 85771570872336))) (node (node (node (lf 11208417415) (lf 15435874339) (lf 11208417415) (lf 11208417415)) (lf 100616656707719) (lf 43435743043599) (lf 13872528070710125199416)) (node (node (lf 114908697059465) (lf 126458467762266) (lf 114908697059465) (lf 114908697059465)) (lf 401425) (lf 14295916693) (lf 3326245)) (node (lf 118209782145159) (lf 1116994424628740264) (lf 6510338135) (lf 3514795)) (node (lf 10671579279) (lf 127008023109831) (lf 59930565173323) (lf 136349106503696))) (node (node (node (lf 5033287691) (lf 12214640694) (lf 5033287691) (lf 5033287691)) (lf 15637749927) (lf 53331750412305) (lf 14020102025498824769596)) (node (node (lf 10403094675) (lf 1966309) (lf 10403094675) (lf 10403094675)) (lf 3825639475) (lf 66526426882133) (lf 3522871)) (node (lf 828750302635278472) (lf 139100906021021) (lf 15101198496) (lf 3244397)) (node (lf 53328528777241) (lf 14027399367) (lf 13429788191944442740780) (lf 128653061865496))) (node (node (node (lf 112710479126669) (lf 1966266) (lf 112710479126669) (lf 112710479126669)) (lf 1053944578930204834) (lf 132506252353737) (lf 3187075)) (node (lf 954862087519248530) (lf 31339772698647) (lf 103972048137830297449857048) (lf 3342661)) (node (lf 102814874558603) (lf 1441222253529661472) (lf 1908965) (lf 3424633)) (node (lf 123705863938193) (lf 99740291233316286277107722) (lf 132506789224625) (lf 136349911810076)))) (node (node (node (node (lf 1543577607) (lf 1523747) (lf 1543577607) (lf 1543577607)) (lf 1482925) (lf 7315529805) (lf 139104933028053)) (node (node (lf 113810124955787) (lf 119861129461846) (lf 113810124955787) (lf 113810124955787)) (lf 8707709976289488486540) (lf 120410819158163) (lf 3391773)) (node (lf 100615582834835) (lf 3825541145) (lf 51133398229021) (lf 3178841)) (node (lf 18144022454287) (lf 56630687948871) (lf 136905372803303) (lf 100065222246416))) (node (node (node (lf 9740205152083657170950) (lf 1966115) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1035927981128999074) (lf 12322848423038629232654) (lf 16712106216)) (node (node (lf 7674566190327676371080) (lf 15033213024) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132503030800529) (lf 48934106587207) (lf 3309867)) (node (lf 7896026202252887867526) (lf 846779546229620890) (lf 6376087631) (lf 3424615)) (node (lf 18144022470681) (lf 1035945575865450695) (lf 1630361895557480490) (lf 10200834072))) (node (node (node (lf 13624254603) (lf 16107618358) (lf 13624254603) (lf 13624254603)) (lf 12416524425) (lf 123709085573325) (lf 16980541628)) (node (node (lf 14161207443) (lf 16913309820) (lf 14161207443) (lf 14161207443)) (lf 7852204085) (lf 53332287348761) (lf 3375425)) (node (lf 17044376608779) (lf 1135011022429913260) (lf 15101198496) (lf 3482023)) (node (lf 2214797329) (lf 14027399305) (lf 139104127639757) (lf 86871887822876))) (node (node (node (lf 43431850270731) (lf 14362001475) (lf 43431850270731) (lf 43431850270731)) (lf 4094009387) (lf 8855446076609906966728) (lf 3293443)) (node (lf 47830433718291) (lf 1396146674501730326) (lf 50033349713947) (lf 3244363)) (node (lf 120407194820747) (lf 680003) (lf 57731273482279) (lf 3375485)) (node (lf 1335331) (lf 129207314784459) (lf 132506722107568) (lf 100066161770526)))) (node (node (node (node (lf 4764852231) (lf 13825761358) (lf 4764852231) (lf 4764852231)) (lf 1368103) (lf 13758980237) (lf 1135043461982748852)) (node (node (lf 1187857) (lf 126458199326806) (lf 1187857) (lf 1187857)) (lf 2886000655) (lf 119860996235410) (lf 3473695)) (node (lf 118208171548823) (lf 101717107974297) (lf 68725987057741) (lf 3473755)) (node (lf 10551960966121102950414) (lf 98530627489893313900199942) (lf 136904835915945) (lf 117657408552976))) (node (node (node (lf 110511187435657) (lf 16912449571) (lf 110511187435657) (lf 110511187435657)) (lf 3825541159) (lf 114363102478534) (lf 16712007864)) (node (node (lf 7674638256168252833928) (lf 16107962464) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 12617996333166656798742) (lf 3162419)) (node (lf 48929945346057) (lf 8389107757) (lf 6375989279) (lf 3211625)) (node (lf 18144022437905) (lf 1646665) (lf 129758144512202) (lf 10201096216))) (node (node (node (lf 11476885643) (lf 13825949774) (lf 11476885643) (lf 11476885643)) (lf 7181017131) (lf 132505178595529) (lf 25636634718)) (node (node (lf 7748434236364146507923) (lf 138553901154406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622741) (lf 66526963769429) (lf 3506497)) (node (lf 50029859659787) (lf 1532087) (lf 126459139874978) (lf 3473779)) (node (lf 88521357631641) (lf 50033081294923) (lf 139104396091565) (lf 113260167282716))) (node (node (node (lf 2080497675) (lf 1966147) (lf 2080497675) (lf 2080497675)) (lf 7315365933) (lf 1728595) (lf 3449251)) (node (lf 30238247673863) (lf 12282290327) (lf 12765570287405265141786) (lf 3457359)) (node (lf 6862900449933387776138) (lf 827477) (lf 1612345848116068390) (lf 3359103)) (node (lf 811043) (lf 120410416439435) (lf 6644457523) (lf 117658348077086))))) (node (node (node (node (node (lf 1204359) (lf 126454441230366) (lf 1204359) (lf 1204359)) (lf 10773348927599370633250) (lf 1053955576194228362) (lf 2007157)) (node (node (lf 5301723143) (lf 13825253454) (lf 5301723143) (lf 5301723143)) (lf 15906218155) (lf 6107619411) (lf 3326217)) (node (lf 47832446984211) (lf 3825655849) (lf 14698496154) (lf 3162451)) (node (lf 6936696433977169445004) (lf 1745101) (lf 127558852591782) (lf 3506559))) (node (node (node (lf 10134610055) (lf 15033720928) (lf 10134610055) (lf 10134610055)) (lf 6912663591) (lf 1695823) (lf 66528305946681)) (node (node (lf 97316511015053) (lf 123159932829786) (lf 97316511015053) (lf 97316511015053)) (lf 1450033) (lf 7852433491) (lf 3227941)) (node (lf 118209782145171) (lf 136901614280857) (lf 105180088500219139439820828) (lf 3408225)) (node (lf 10805829783) (lf 113812943986823) (lf 9150634525732254580904) (lf 126453501706256))) (node (node (node (lf 1812045835) (lf 117659958689846) (lf 1812045835) (lf 1812045835)) (lf 7046766601) (lf 1712209) (lf 68727329235005)) (node (node (lf 3422773267) (lf 15704342629) (lf 3422773267) (lf 3422773267)) (lf 819754100241744018) (lf 14430027926) (lf 3424567)) (node (lf 720660063086346376) (lf 139100906021045) (lf 106390194929471084095471648) (lf 3457387)) (node (lf 6509830175) (lf 7047094345) (lf 68726792478797) (lf 10201374744))) (node (node (node (lf 95117487743115) (lf 1876154) (lf 95117487743115) (lf 95117487743115)) (lf 129204227498123) (lf 132506252353741) (lf 1056889)) (node (node (lf 117110136316053) (lf 16913399932) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 66526963769369) (lf 3227973)) (node (lf 120407194837147) (lf 3825606689) (lf 893029) (lf 3342709)) (node (lf 123705863954577) (lf 58829979607051) (lf 9298240007367613317292) (lf 126454307012636)))) (node (node (node (node (lf 1335443) (lf 138549069316126) (lf 1335443) (lf 1335443)) (lf 1417385) (lf 6241755211) (lf 8389566549)) (node (node (lf 87420906365063) (lf 16107814990) (lf 87420906365063) (lf 87420906365063)) (lf 12684992653) (lf 102157552558725185994768402) (lf 3211543)) (node (lf 47832446984199) (lf 66524279136281) (lf 68725987057755) (lf 3424599)) (node (lf 846763051944411276) (lf 47834058006599) (lf 66527500754985) (lf 86871082516496))) (node (node (node (lf 13355901063) (lf 15436374118) (lf 13355901063) (lf 13355901063)) (lf 127005875314855) (lf 12322848423588720623686) (lf 13872528070710125068344)) (node (node (lf 97317584773263) (lf 16107913306) (lf 97317584773263) (lf 97317584773263)) (lf 3288702993) (lf 16443416725) (lf 3309863)) (node (lf 6715326495144419672198) (lf 12685107371) (lf 6510338127) (lf 3539297)) (node (lf 10671546511) (lf 118211393151111) (lf 1630362445917470794) (lf 138548129792016))) (node (node (node (lf 2885902347) (lf 15369420854) (lf 2885902347) (lf 2885902347)) (lf 12416589993) (lf 53331750395921) (lf 14020102025498287898684)) (node (node (lf 14161191059) (lf 16643981413) (lf 14161191059) (lf 14161191059)) (lf 4094074931) (lf 48934106603545) (lf 3211577)) (node (lf 828750302635262088) (lf 139100905971869) (lf 1843360) (lf 3309933)) (node (lf 2214830097) (lf 15638012103) (lf 139104396091627) (lf 16107372568))) (node (node (node (lf 112711552966797) (lf 16644522104) (lf 112711552966797) (lf 112711552966797)) (lf 1053936882281627786) (lf 123709085524113) (lf 3195139)) (node (lf 1237015) (lf 30239992635415) (lf 1794139) (lf 3211591)) (node (lf 120407060603019) (lf 1441222253261226016) (lf 1941733) (lf 3449251)) (node (lf 123705863905425) (lf 120410416455883) (lf 132506990739664) (lf 138548935098396)))) (node (node (node (node (lf 4764803079) (lf 1523875) (lf 4764803079) (lf 4764803079)) (lf 1876141) (lf 7315628109) (lf 139104933028021)) (node (node (lf 113810124955783) (lf 123159664394326) (lf 113810124955783) (lf 113810124955783)) (lf 3288686631) (lf 120410953375891) (lf 3359007)) (node (lf 118207768879251) (lf 8120639529) (lf 68725718605853) (lf 3211609)) (node (lf 17044242358287) (lf 47834057990151) (lf 132506789404873) (lf 12483428368))) (node (node (node (lf 84122371432583) (lf 1966243) (lf 84122371432583) (lf 84122371432583)) (lf 1035920284480454790) (lf 114912858300615) (lf 136905574121656)) (node (node (lf 7674638247921714299016) (lf 15369764960) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318323159184) (lf 48934106488855) (lf 3440943)) (node (lf 7896026205551489900678) (lf 1548349) (lf 6376087583) (lf 3457383)) (node (lf 18144022470673) (lf 963883583378350214) (lf 130307900334283) (lf 10939990040))) (node (node (node (lf 10403045515) (lf 136351656640566) (lf 10403045515) (lf 10403045515)) (lf 15637881001) (lf 132505178595533) (lf 16980476092)) (node (node (lf 12013756563) (lf 128658296356966) (lf 12013756563) (lf 12013756563)) (lf 12685058227) (lf 66526426882121) (lf 3408193)) (node (lf 50029859676187) (lf 1135011022429913244) (lf 1859683) (lf 3359091)) (node (lf 53328528744465) (lf 15638012041) (lf 139104127639725) (lf 10940022812))) (node (node (node (lf 2080514063) (lf 14630469699) (lf 2080514063) (lf 2080514063)) (lf 7315234859) (lf 8265082710607389065360) (lf 3326211)) (node (lf 17044108140551) (lf 1396146124410372118) (lf 12765570287955625001034) (lf 3342667)) (node (lf 120409073901723) (lf 811075) (lf 56631493189671) (lf 3391869)) (node (lf 319523) (lf 120410282221707) (lf 1085497268139327664) (lf 12483543070)))) (node (node (node (node (lf 2617434119) (lf 14362001443) (lf 2617434119) (lf 2617434119)) (lf 3691323431) (lf 15906513101) (lf 1117027413064843444)) (node (node (lf 82209907429036952849072140) (lf 128657222615126) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 166029477363750) (lf 119861130453138) (lf 3490079)) (node (lf 100615582834823) (lf 136901614297269) (lf 53332555702301) (lf 3490139)) (node (lf 10551960965571011592206) (lf 98531217785703672605851654) (lf 136905372803273) (lf 119856431841296))) (node (node (node (lf 110512261177481) (lf 16912769148) (lf 110512261177481) (lf 110512261177481)) (lf 7046766631) (lf 936862535504150670) (lf 136905574121656)) (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 3557187603) (lf 12617996332616565440534) (lf 3277107)) (node (lf 84122774184073) (lf 8389107741) (lf 1843297) (lf 3309929)) (node (lf 2214846489) (lf 5436416071) (lf 129758144512170) (lf 113259898847256))) (node (node (node (lf 13624369291) (lf 14362820694) (lf 13624369291) (lf 13624369291)) (lf 7181000715) (lf 114912858284177) (lf 8658067577)) (node (node (lf 86321931657363) (lf 16108044394) (lf 86321931657363) (lf 86321931657363)) (lf 16443187381) (lf 53332287332377) (lf 3522881)) (node (lf 10404098780955983101962) (lf 1532063) (lf 128658163130530) (lf 3506547)) (node (lf 88521357631633) (lf 58829979623499) (lf 132507057627309) (lf 117658213859356))) (node (node (node (lf 43432789794827) (lf 16912449603) (lf 43432789794827) (lf 43432789794827)) (lf 7315234829) (lf 50033618231379) (lf 3482023)) (node (lf 47830433718279) (lf 828762948696850582) (lf 120410684874907) (lf 3490127)) (node (lf 8043618172539877081226) (lf 11953940565911115726914) (lf 1612345298024710182) (lf 3383707)) (node (lf 1368227) (lf 129206509461643) (lf 203417436569682) (lf 119857371365406))))) (node (node (node (node (node (lf 1335431) (lf 128653464518686) (lf 1335431) (lf 1335431)) (lf 1384611) (lf 1053962173263995018) (lf 8389599349)) (node (node (lf 5301854223) (lf 15369617486) (lf 5301854223) (lf 5301854223)) (lf 12685025453) (lf 50033618214931) (lf 3375377)) (node (lf 30238650327047) (lf 3825655833) (lf 120410617757850) (lf 3277139)) (node (lf 720662262378037388) (lf 1876181) (lf 127008761233574) (lf 3539327))) (node (node (node (lf 11208351879) (lf 1335397) (lf 11208351879) (lf 11208351879)) (lf 6912532487) (lf 44535523139599) (lf 66527500640313)) (node (node (lf 114908697059469) (lf 14630559834) (lf 114908697059469) (lf 114908697059469)) (lf 401453) (lf 6241853525) (lf 3260709)) (node (lf 118208171532423) (lf 136901614182553) (lf 105181121531399715324264476) (lf 3440993)) (node (lf 87421577519247) (lf 127008023060679) (lf 9150666052578913616040) (lf 128652524994576))) (node (node (node (lf 1812062219) (lf 119858981978166) (lf 1812062219) (lf 1812062219)) (lf 11879653543) (lf 53331750412365) (lf 14020102025498824900700)) (node (node (lf 5570256915) (lf 15705350250) (lf 5570256915) (lf 5570256915)) (lf 837768498751226002) (lf 118211594469526) (lf 3473719)) (node (lf 828750302635278484) (lf 103916399599773) (lf 106390194929471083827036192) (lf 3506539)) (node (lf 18143888220177) (lf 7047159881) (lf 68726792478765) (lf 15369175064))) (node (node (node (lf 95118293049483) (lf 15436562534) (lf 95118293049483) (lf 95118293049483)) (lf 129205167022219) (lf 123709085556881) (lf 1056865)) (node (node (lf 117110136348821) (lf 138555109113976) (lf 117110136348821) (lf 117110136348821)) (lf 31339772796967) (lf 66526426767385) (lf 3260741)) (node (lf 102814874558611) (lf 1441222253529727024) (lf 958565) (lf 3252619)) (node (lf 88521223381137) (lf 99739700883462732043010058) (lf 132507057856721) (lf 128653330300956)))) (node (node (node (node (lf 89070240874630) (lf 12214255651) (lf 89070240874630) (lf 89070240874630)) (lf 1482921) (lf 7315497035) (lf 8389566517)) (node (node (lf 113809185431687) (lf 136353267253326) (lf 113809185431687) (lf 113809185431687)) (lf 15906349229) (lf 120410953392339) (lf 3244315)) (node (lf 84023517546404981246148614) (lf 3825639449) (lf 53332555816989) (lf 3490135)) (node (lf 846764701413179532) (lf 56630151028807) (lf 13282128667113555558440) (lf 9663963152))) (node (node (node (lf 13356032135) (lf 15704342563) (lf 13356032135) (lf 13356032135)) (lf 127005875298439) (lf 12322848423588720623630) (lf 13872528070709319761976)) (node (node (lf 114909770817677) (lf 136354072559706) (lf 114909770817677) (lf 114909770817677)) (lf 3288670225) (lf 134154714497172) (lf 3162411)) (node (lf 7895918115861830975622) (lf 12685107355) (lf 6510338079) (lf 3162467)) (node (lf 720663361889681550) (lf 127007486173319) (lf 1630362445917470762) (lf 85772107743256))) (node (node (node (lf 5033385995) (lf 126456051843126) (lf 5033385995) (lf 5033385995)) (lf 11879653513) (lf 53331750363153) (lf 16980541676)) (node (node (lf 10403111059) (lf 16644874360) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 53332287348809) (lf 3277117)) (node (lf 1269787) (lf 139100905906333) (lf 15101198496) (lf 3342701)) (node (lf 53328528777233) (lf 13490512009) (lf 132507057873101) (lf 136349643374616))) (node (node (node (lf 918828891648401546) (lf 16912957564) (lf 918828891648401546) (lf 918828891648401546)) (lf 1417261) (lf 132505178546321) (lf 3227907)) (node (lf 17044108140563) (lf 1396146674501828646) (lf 51133398278171) (lf 3342663)) (node (lf 120409073885339) (lf 581699) (lf 2007269) (lf 3187075)) (node (lf 725166411895472272) (lf 129206509478091) (lf 132506990739632) (lf 10603487262)))) (node (node (node (node (lf 1543626759) (lf 1335363) (lf 1543626759) (lf 1543626759)) (lf 1876149) (lf 14027432139) (lf 136905641074869)) (node (node (lf 711647915559436422) (lf 14362124374) (lf 711647915559436422) (lf 711647915559436422)) (lf 3288686607) (lf 119861130461395) (lf 3408159)) (node (lf 87421443301511) (lf 8120639513) (lf 68725987057749) (lf 3359067)) (node (lf 10551960966121102983190) (lf 56630151012359) (lf 132506789404841) (lf 9664225296))) (node (node (node (lf 92919001325703) (lf 16643981347) (lf 92919001325703) (lf 92919001325703)) (lf 1035927981061849222) (lf 114912858300559) (lf 16712106168)) (node (node (lf 7674638256168252850316) (lf 126458870415456) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 131953275011240) (lf 12617996333166656897094) (lf 3457327)) (node (lf 7896026205551422750854) (lf 4094074909) (lf 6376054863) (lf 3539303)) (node (lf 2214846493) (lf 1035941177416278150) (lf 130307900334251) (lf 100065759117336))) (node (node (node (lf 11476787339) (lf 138550679928886) (lf 11476787339) (lf 11476787339)) (lf 15637749897) (lf 114912858316945) (lf 139104597409980)) (node (node (lf 14161240211) (lf 16108011622) (lf 14161240211) (lf 14161240211)) (lf 16443154611) (lf 48934106505241) (lf 3440961)) (node (lf 50029725442059) (lf 1135011022429847708) (lf 7181492323) (lf 3391859)) (node (lf 6509830169) (lf 1044949476249747592) (lf 130307900154029) (lf 100066027552796))) (node (node (node (lf 43432789811215) (lf 1876035) (lf 43432789811215) (lf 43432789811215)) (lf 4094042157) (lf 8855378520966094717072) (lf 3350935)) (node (lf 30238650343447) (lf 12416639143) (lf 12765570287955625000986) (lf 3408207)) (node (lf 120409073868947) (lf 630857) (lf 1612345848116297798) (lf 3416479)) (node (lf 352291) (lf 129206375243915) (lf 7852548147) (lf 10603749406)))) (node (node (node (node (lf 4764917767) (lf 14362632278) (lf 4764917767) (lf 4764917767)) (lf 6912548903) (lf 14027432077) (lf 1135041811574325428)) (node (node (lf 82209907429036952849072136) (lf 16107880534) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 166029477363726) (lf 1744981) (lf 3522847)) (node (lf 118207768879239) (lf 101717107875993) (lf 68725987057693) (lf 3244381)) (node (lf 88521357615255) (lf 98531217821732469624815622) (lf 136905372803241) (lf 123154966773776))) (node (node (node (lf 900812294115631238) (lf 12483739702) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046832169) (lf 114363102478478) (lf 2072701)) (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 118211661586583) (lf 3309875)) (node (lf 101715094462613) (lf 68723570745373) (lf 53332555800657) (lf 3342697)) (node (lf 53328528793625) (lf 5973286983) (lf 129758144315562) (lf 117657945423896))) (node (node (node (lf 13624500363) (lf 14631256154) (lf 13624500363) (lf 13624500363)) (lf 10994736873683535806474) (lf 132506252353743) (lf 8658067553)) (node (node (lf 117108257235091) (lf 136355146301546) (lf 117108257235091) (lf 117108257235091)) (lf 12685058197) (lf 66526426865689) (lf 3547567)) (node (lf 10404368996933625331722) (lf 1499295) (lf 1876069) (lf 3539315)) (node (lf 123705863954589) (lf 58829979639883) (lf 139104127393965) (lf 119857237147676))) (node (node (node (lf 5301723147) (lf 117661569302606) (lf 5301723147) (lf 5301723147)) (lf 11879686315) (lf 5839167571) (lf 3514795)) (node (lf 47832447000599) (lf 1515577) (lf 14698561738) (lf 3539279)) (node (lf 1286173) (lf 1679561) (lf 127558852821190) (lf 3408255)) (node (lf 1400995) (lf 129207314768011) (lf 203417436569650) (lf 123155906297886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23a61b783750aed 0x1b4c34ac77d0d29 0x1ad63b686b491d7 0x1f32476c77d0da5) (w 0x23be47188bb09ca 0x1b72478c457087d 0x19fc36d46dd8d02 0x1daa479c69d06da)) (q (w 0x23de36b88f58eda 0x1c9a47cc36d0c56 0x1dae3b588fb8eda 0x151a47ec62d0a8e) (w 0x1c8a47fc1c50a5e 0x1dec32d49018d2a 0x1df43bd49038d06 0x196c483c723120b))) (q (q (w 0x1cd2485c5471213 0x24362be87358cfa 0x18aa482c9050ed1 0xfe427f490f8ed2) (w 0x244e01284409223 0x245622b845d0711 0xa7248bc6810d3d 0x1e1432d4919844a)) (q (w 0x196c34087869237 0x1d4c34d469f8d3e 0xe2c220491d8d6e 0x248608f84c4923f) (w 0x248e294852f0ff9 0x248c45285350ffd 0x7140e0879e9247 0x224c1d588aa924b)))) (q (q (q (w 0x24a62308440924f 0xbba35dc76f0d75 0xf2c262492b8612 0xedc22a8388925b) (w 0x17342f6492f8796 0x1c7c3b386e49263 0x16ea292c52506fa 0x117c2a849338b9a)) (q (w 0x24de40f800e926b 0x1b6c394c72b0e51 0x1bee3a986fa9273 0x1f0a49dc6670ffd) (w 0x1cac37e493d8cce 0x19ee33d86c48dfb 0x1b5249fc9010a89 0x1ff24a0c7750eee))) (q (q (w 0x5b400749438a62 0x1df438b494582d2 0x21824a4c723128f 0x198445f494b8cce) (w 0x253e33388a4929b 0x251640a894510bd 0x5ac411c823001d 0x25164a2816f02ce)) (q (w 0x3a4a8c83d001d 0x20540074953904a 0x25560b08163102b 0x1aac1be86770dd5) (w 0x25661d5843a92af 0x14123c0c7810cb5 0x19f435b495b87da 0x257636c82a10cfb))))) (q (q (q (q (w 0x257e4a980931105 0x207c43f8093001d 0x22524b0c95f0a56 0x25864b0852d0a6e) (w 0x21fa4b1c4530711 0x1fea4b2c7f90a72 0x25964b2853b0a6e 0x20a61c48829001d)) (q (w 0x18b2361c77d0d85 0x1b0c36948f791ee 0x15bc327496785e6 0x1db438649698ada) (w 0x1c2a4b6c69912d7 0x25be3b4870b8efa 0x1e0a408c811001d 0x1ade32d86b70ea6))) (q (q (w 0x1a0435c49718542 0x211418488a08d03 0x211426888548d73 0x1c2c39149739092) (w 0x25de3bb877492eb 0x22f233fc67f0d39 0x1a8a34ec8490612 0x1b3610286cd0ee2)) (q (w 0x207e44c881f0431 0x8624bcc6e106f9 0x1aaa41ec8d3107a 0x180233bc2050cee) (w 0x1412355c6790eae 0x34c281497b87f6 0x14e429587fe92fb 0x2184295885c92ff)))) (q (q (q (w 0x260e24a84c29303 0x202a38cc7770e31 0x11942a449858cca 0x18ec309859d0712) (w 0x199445049878c6e 0x262e37d869a9313 0x164c44d498d8862 0x17642f8498f913e)) (q (w 0x199c33288bc9323 0x1ad635a86c49327 0x10ec362c059012d 0x1db437c49958882) (w 0x250e4a187fa932f 0x250c29c85351125 0x26661fd84fe9287 0x1dea4cdc4851155))) (q (q (w 0x1dee32d836b11da 0x23cc0cd48ed867a 0xc66366831891e7 0x1fea366c81b001d) (w 0x206e4bf88950a5e 0x25fe45b852f1009 0x22d24cec557100d 0x1fc24cfc8030a5e)) (q (w 0x2292412c8250a5e 0x66a4d0c7e102aa 0x17ca48ec2a1123a 0x124426149a3925e) (w 0x8d60fe8234934b 0x269e123824b0be5 0x1e124d4c2d7058d 0x1a7c0cd47858e56)))))) (q (q (q (q (q (w 0x15ac2b786348d3f 0x22fc28a88a49357 0xa3c2df49ad8fc2 0x10742f249af8502) (w 0xe1423c49b18ada 0xebc22044798702 0x26d6155836c9367 0x1964155895d06d9)) (q (w 0x26de3b6875892bb 0x1d524dcc417080d 0x84c19547558efa 0x181c325432b841a) (w 0x19e633c87750efb 0xda24ddc24d0569 0x26fe32589bd9282 0xf5a4aec22512b9))) (q (q (w 0x1da431749c184aa 0x271622284409387 0xa8a2f1c56d0bc5 0x1dbc33446b58d6a) (w 0x81400086a1138f 0x272e12d825d1393 0x1e524e6c5890c55 0x273e42d87f50122)) (q (w 0x1d5a4e8c6071015 0xc2446f47578eee 0x27464e8880c93a7 0x24eac3d90b59) (w 0xee2334c66b0cd2 0xb4220466b8796 0x2766303860093af 0x10fa4edc17112a5)))) (q (q (q (w 0x1f3a335c4430cd6 0x8ca4eec3070612 0x116c1c4423383fa 0x2786112857c93bf) (w 0x156e10185690ab5 0x278e02d805d0b81 0x17024f2c3f90885 0xdb24f3c05700b2)) (q (w 0x17342de49e98612 0x14b429787f893d7 0x220c29d87fe93db 0x248c1fc89ed93da) (w 0x27c6302864e93df 0x27ce30283350ca5 0x1f0a4fac5cd0c9d 0x1fca4fbc7b10a5e))) (q (q (w 0x3a4fcc8490a5e 0x170c4f84825904a 0x5dc28149f18bfa 0x1d163a9874493f7) (w 0x27f632a82e10c9d 0x1d024ffc2d70c39 0x12a424c47418eee 0x280e22d84409403)) (q (w 0x16b43ac876d0e85 0x86c2c147438bfa 0x28162e185ac8eb3 0x1b84382c76f0e09) (w 0x1bc63b786f0940f 0x1522504c6071121 0xfe42834a0b88be 0x283e3098652941b))))) (q (q (q (q (w 0x18ca508c2ab0f51 0xe842624a138b12 0x1db63b68732942b 0x10fa50bc3ab0885) (w 0xe8421d4a1980aa 0x287606784c29437 0x17b42f882510b49 0x28861d684c6943f)) (q (w 0x131420b83cb0711 0xb7430f4a238a92 0x1532512c6330c76 0x10d42604a278342) (w 0x27c64f885ac9453 0x168a515c1a50a99 0x28b6319863704aa 0x16c2517c2510c75))) (q (q (w 0x11644b14a318e8a 0x28ce33e829e92c7 0x19323dac7b5001d 0x1b82341c6830ee6) (w 0x1b861be8001138e 0xe22103c207001d 0x15bc51249c788d6 0x255c1024a358c66)) (q (w 0x2174298885e92af 0x84401e8388946f 0x28e602e8442807b 0x10ea51dc3f30a09) (w 0x95431b4a3d87f2 0x1d43c94a3f8c66 0x14e407c81969483 0x196c482862c9487)))) (q (q (q (w 0x150a522c607120b 0x1c643bf4a479212 0x292e32d84f51493 0x2936294865f0a1a) (w 0x293e1ed83e10dc1 0x29461e883cb0b09 0x1012529c28f0c9d 0x295628184ff00ba)) (q (w 0x295e330833d06d1 0x23de33288f706d1 0x15242a681eb08ed 0x1c5a52cc3850702) (w 0x102341c4f50d06 0x17ca38bc023079e 0x11f43704a5b8b26 0x16242f9447d890e))) (q (q (w 0xdb431782a514bb 0x11944e34a5f862e 0xf7c0aa84f8938f 0xe24247840294c3) (w 0x29961d584c694c7 0x2862533c50d09f1 0x1cac3ae4a1980ba 0xfa3aec71d0bfa)) (q (w 0x1b4437a4a6984a6 0x29ae00083e90cea 0xfbc536c5d30b75 0x1c3447d854294df) (w 0x8b42cb85808e1b 0x29c6224854691f7 0x1e1632d87850e1d 0x1dfc32d4a738976))))))) (q (q (q (q (q (q (w 0x29de28f8a4694eb 0x1dfa53cc50d148d 0x1dd632d87750eee 0x1bac1be477f8c8e) (w 0x25064a0864c8dd7 0x1c3a53dc5e70c65 0x42c539470f8e56 0x29f636e8a5694e7)) (q (w 0x1e1c365c6df0d95 0x130a53fc65b05e2 0x18e2540c4c1005a 0xa421d4a838646) (w 0x942214a85887e 0x2a2651083ad150f 0x1302545c45f1509 0xee2546ca81076e))) (q (q (w 0x65a547c43b150a 0x10742a44a918216 0x1604124863a9527 0x1b941be4a958b36) (w 0x160401783b48dcb 0xebc2c34a978afe 0x2a6e2c986329533 0xdf254ec0270881)) (q (w 0x14d432d46e98dd2 0x15f411e8590953f 0x281c1be4aa18aee 0x1c76395871c940f) (w 0x100a395c10b05e1 0x2a8e2de85bb00be 0x1512399c9970e65 0x241e2868a9f120e)))) (q (q (q (w 0x265e32d8a4909ed 0x17b2524c3ab0981 0x1dc0cc4a9f8b26 0x1dc4c68198954b) (w 0xb1e10082c6931b 0x8da118c1fd0461 0x15bc30e423783fa 0x187e2b7861e8c3b)) (q (w 0xb122aec2030ab9 0x7fc13442c58402 0x9ae0ff826a84d3 0x186a136c1ff04d9) (w 0x15b42f0461b8ade 0x168e2b585a28bc3 0x17922d3c56b0b4d 0x15ac2d245e58ada))) (q (q (w 0x26a610089a88b4b 0x163a4ffc56f13fd 0x199c47f458f8ac6 0xe7e1b7839e91ff) (w 0xfa21f5c37107d5 0xdc41f343e986e2 0x97e0fb825e87cf 0x18422c8c5630b21)) (q (w 0x7e416046118ace 0x172e2b285ca8583 0x12322e4c5650b91 0x7d4114448d86e6) (w 0xe761b7839c8453 0x15621cdc36f0735 0x258440d455983f6 0x2a9e08a89a492c3))))) (q (q (q (q (w 0x29aa533c52914cd 0x7dc4e54a6b86e2 0x293e1b88a4e9397 0x11f253cc52914f1) (w 0x14ec4c6447d86e6 0x261e4d58986931b 0x241a476c66111d9 0x19cc00049078a5e)) (q (w 0x19d633a80008ce7 0x2336c66d0001 0x19c4000466f8cde 0x19c635082048003) (w 0x812350c6a30409 0x1a9c10246a38d4a 0x81635482048d4b 0xdf2353c6e306f9))) (q (q (w 0x1e1c32d437d8dce 0x196e3c1865a8d53 0x1a22349c7770d25 0x1b7c34546898ea6) (w 0x1b7e3b7872e8d17 0x19b2357c76f0d5d 0x1dc4350466d8ee2 0x1a9e3b886a68d43)) (q (w 0x1a8a337c7670cdd 0x1d9c37246a38ece 0x1b963a887028dc7 0x1a92000c7510001) (w 0x1d441be46a58ea2 0x1b9e390870886fb 0x1ba2339c7210ce5 0x1b4434246e98e42)))) (q (q (q (w 0x1a4636886908d0b 0x19d2360c6d10d81 0x7f400746758da2 0x82e105800e83fb) (w 0x3a101c203001d 0x7fc00741f383e6 0x806100800e83ff 0x3a104c209001d)) (q (w 0x209c00746d1902e 0x1c263f8800e8e07 0x3a390c82d001d 0x1f54007472f906a) (w 0x1d4e41c800e8ea3 0x3a3b3c831001d 0x1c10c400f8f22 0x2e0058218800f))) (q (q (w 0x1562006c00d0431 0x157210cc56106ea 0x12a44ff45598ad2 0x1dbe24784fe8abb) (w 0x29e23b8c5391521 0x14e453947778cbe 0x1e1e32f89068f07 0x10ca3c8c38b0875)) (q (w 0x1bec27d84bd032a 0x1e0432d871912d6 0x16942f947d594ea 0x16962f1828b041a) (w 0x1c10047f1943e 0x16344ab48178016 0x240c36948278b16 0x18b44b784b8905b)))))) (q (q (q (q (q (w 0x20d61f68a8e9063 0x66241cc5d9143d 0x101a483c4331316 0x110421d895780b2) (w 0x17cc14585e292df 0xa3c2f049ff8bda 0xcec33b4a738ca6 0xe541c686e094f3)) (q (w 0x298628a8a609523 0x153a4a0c94106d5 0x20b41b64aa983d6 0x290e0aa8a429557) (w 0x17cc2e182a51281 0x140a4a0c5930bda 0x105c27f4aad88f6 0x246c33f8196955f))) (q (q (w 0x2ace2458a4e9563 0x20c255ac7750c95 0x20b41b4483181fe 0x17f42d58646956f) (w 0x10ca2d5c97709ea 0xee42204ab98df6 0x2a3c20380590006 0x2af625486529577)) (q (w 0x179255fc34b0ca5 0x2b062dd85c1050a 0x12e2561c0ed0989 0xc344184ac581fe) (w 0x2b1e1c68a4e9063 0x18142fe4ac9872a 0x1cf2566c5551597 0x17345514acf8dd2)))) (q (q (q (w 0x1724374874c95a3 0x163a56ac27b15a7 0x1412350c6a10e76 0x5d42824ad787f2) (w 0x2b6e038891e95b3 0x2b7633a86ef0739 0x184c539ca730c9d 0x2b860a7850295bf)) (q (w 0xf64571c14f0a09 0x2b9e309864e95cb 0x2ba623d83d909fd 0x2a5a575c3f91581) (w 0x11ec2614aed8b26 0x55428a84f695df 0x2bce170865495e3 0x13d257ac2e10c39))) (q (q (w 0x2bd432a475d8eba 0x9d42e54af58c9e 0xf7c5254af78b5a 0x2be6121858e9497) (w 0x130a57dc5570b59 0x19dc3a74afd8236 0x2bfe0eb83688e9f 0x131426080d30935)) (q (w 0x2c0e3a585c89603 0x2c161d385950afd 0x17ba583c0ed0985 0x1312584c5f107a2) (w 0xec44904b0b8236 0x8b61168584961b 0x2c3e2e685d914a9 0x2c46208840d0859))))) (q (q (q (q (w 0x10b402580170ce9 0xa1c2f74b138862 0x18a457c862c962b 0x2c5e17482c095f3) (w 0x17fc2fe80c90919 0x173c1f985ba9633 0x10b402583ea9637 0x106c05943eb8862)) (q (w 0x2c7e1c584c4963b 0x2c8620a840d0b59 0x1cfa039c0730ce9 0x281c58c4b238cee) (w 0x2c961ff8504940f 0xf342c04b2782f2 0xec42624b298b0e 0x2cb61d483889657))) (q (q (w 0xdb249fc93f032d 0x35c24c4b2f8da6 0x271c2a44b318a0a 0x2cd61c984b69667) (w 0x2cde1bf859513fd 0x1802577c0ed15dd 0xf642824b3988f6 0x2cf65498af49677)) (q (w 0x141259fc5d915e9 0x126400480d7080a 0x27cc1b44b4194aa 0xbfc1b449f3920a) (w 0x2d1630286349687 0x25dc1b4864b05fe 0x151439687250dba 0x2caa4a0c941088a)))) (q (q (q (w 0x49c2624b47824e 0x25062c989409693 0x18ea484c9090a89 0xbc1184b4b849a) (w 0x11ec1ec89f0969b 0x15fa4f8c5030a0a 0x2a545a6c581169a 0x2d4617f8636969f)) (q (w 0x2a5431d82f71699 0x40c25e4b538b02 0x173c2dd4b558912 0x2d662ce838896af) (w 0x17042eb805b04d1 0x16642bf45d78b76 0x2d6e0958b2a8b33 0x2b8623d8ae10ee1))) (q (q (w 0x2d761c0859d1449 0x1952598cb3109fd 0x18ca4d7c5d5135e 0x12a452a4acb9596) (w 0x2d4e2c98b5296bf 0x2d8630a831d0c69 0x1952536c3f314d9 0x194a5b1c5d50692)) (q (w 0x2d9e30a8b65868a 0x2da61c083d11449 0x1f404186750de9 0xe4c5aa843107d6) (w 0x1bd6124832887d7 0x2dae3c089b70bf9 0x18cc5b6c5890af5 0x17541a7865496df)))))))) (q (q (q (q (q (q (q (w 0x2dce309863296e3 0x17ba190c3210c75 0x17345a5c59f1696 0x2dde01c814a96eb) (w 0x187a5bcc4170a91 0x2dee51685a3041e 0x2aca5bec9c71261 0x121459a4ab38902)) (q (w 0x18da3c2c785166b 0x176c3284b7f8646 0x1e461ec87909703 0x2cc25c1c3ab0afd) (w 0xddc1ce4b8587da 0x2fc33a8a6b0dde 0x13d427b801f009e 0x9a2535c4b9096e))) (q (q (w 0x185c31b4b87850a 0xeb448984c49713 0xe043098a2c9227 0x2e3604584429717) (w 0xfa25c7c4a90711 0x18421f4c9790de2 0x1bc62fe8603059e 0x2b125c8c4a91221)) (q (w 0xc8c5a74ac589a6 0x2b7c1c44b4f8c76 0x2e161c28b8495bf 0x17fa5c9cae70711) (w 0x29aa5cac60f0576 0xe845804a6b890a 0x15c21f4b978702 0x2d5a02bc3fd0b82)))) (q (q (q (w 0x37c06d4b5787de 0x37e3b5854281b7 0x8862c682210af1 0x66a3b5c5f905e1) (w 0xf6421f4b998216 0x2e761c585769737 0x23c25cfc3fd087d 0x10642f643ef87de)) (q (w 0x277e22a89de91e3 0x17ca50dc45b1435 0x255c2204ba1849a 0x25ba4abc3ab12b2) (w 0x10642d24ba38742 0x23c647889fe8b4b 0x29aa2d2c5a5143d 0x150c391870b128e))) (q (q (w 0x2e9635e82c094d7 0x27fa5c1c5931705 0xe2c1f685770b12 0x2d4a5d3c441087e) (w 0x8bc54c4ba98ab2 0x8bc1d785849533 0x13140698a489757 0x33c5324bad8756)) (q (w 0xe1459f4baf81ae 0x2ec6193863a967f 0xe8c2cc459b8b36 0x2ece24284b88b33) (w 0x12da5dac161035d 0x258c2a84bb7890a 0x2eee30388f69773 0x1baa5dec9630a91))))) (q (q (q (q (w 0x2efe16782c10d82 0x1d1a5e0c6150c6d 0x29ec5c947478dfa 0x271c232846b0c26) (w 0x150c33c87249787 0x2f1620d806e8cf3 0x2f1e01580d303f9 0x1f5a5e4c3ad0989)) (q (w 0x143428788570696 0x2f360b088109797 0x125426384390a0d 0x131e18b88548873) (w 0x115e2218457080d 0x28841d684fd0885 0x2f360b18bcc9443 0x21525e7c3df108d))) (q (q (w 0xce41b44bd18c0e 0xb4c3254bd38622 0x19c2169c33906d2 0x19ca5eac2a70552) (w 0x172a5ebc15902b6 0x11a44c84bd98826 0xa9c15482049323 0x34005881097b7)) (q (w 0x19525eec007109a 0x10742df4bdf8696 0xb5616a865297c3 0x2f8e28280d709fd) (w 0x2f725f2c34d0ca5 0x11842a74bdd909a 0x2f9e333891a8a9f 0x2cc05b824f0e2d)))) (q (q (q (w 0x62c065818e8e2f 0xa1c145865497d3 0x23c045881097d7 0x2fbe14385f097db) (w 0x61c0c4828d00dd 0x55429a819880df 0xe2422a880897e3 0x2a24012848f125a)) (q (w 0xeac2218055104a 0x206c4cf8baf12b2 0x2a26297892313da 0x11025d7c1cf0fa5) (w 0x20925f9c3ad011e 0x2fd640d81250256 0x141a5fbc4c11035 0x248c41284c3019e))) (q (q (w 0x206c4f68bf7075a 0x141e49189ed1332 0x209450eca1d0a05 0xeb4491850707f6) (w 0x141e4f6881b17ee 0x1412512cb7b1449 0xe241f88b7b9432 0xeb41d08825125e)) (q (w 0x123c24a8571133e 0x27b440d89230a0e 0xfec489882497ef 0x27b4491881b0876) (w 0x27b44cf8bf713be 0x248c283848f092a 0x13125fbc8091036 0x161c5fcc4c1178e)))))) (q (q (q (q (q (w 0x2fdc40283ab0ab2 0x248c1fd89ef1036 0x2a2428249ef93da 0x20144f789230ffe) (w 0x15428249ef97ee 0x110c0128a89904a 0x115445d4bf7898a 0x141c247838913da)) (q (w 0x14bc4cf89231036 0x2a2421f4bfb93de 0x12544f68bfb1226 0x2a2640d89230a0e) (w 0x27b454483a117ed 0x248c40d8507092a 0x1d4183895c9513 0x25fc2628bf513f2))) (q (q (w 0x1e7c0dd8bf914a2 0x209449089f708ba 0xe241d0849507f6 0x14bc4cf8507091e) (w 0x248c4f68a8907da 0x209448989ef1036 0x12544f68a8907f6 0x141e40d89230a0e)) (q (w 0x80240dc41708e9 0x26e422040d181a2 0x24864b38368904b 0x2482491c2731391) (w 0x208a490c65913ba 0x8c24b3c1270246 0x8c62bf85870496 0x217a125c3ab0989)))) (q (q (q (w 0x130a4bfc50706ba 0xd74430499f81ae 0x141c4bf85291373 0x276e0b989da92ff) (w 0x18ea4f6c3350311 0x26e428349ef87a2 0x27e602c850493ef 0x2a262e08b870b75)) (q (w 0x13120d5c1ab0a0d 0x14b4295887f0052 0x27e43664b8793ee 0x14ac43f897f092a) (w 0x2e1c4fb852d0356 0x14ac296887f0986 0x6ae28381ad13ee 0x2e1e3df81230f69))) (q (q (w 0x1c845fac3ab0b0d 0x80c00781fd12ba 0x244049807112c2 0x141a4aec507012a) (w 0xe8401f41ad835a 0x257417f84c50296 0x24400789f703b2 0x24c04a8961040e)) (q (w 0x25404988110a0e 0xd7c0d685070356 0x6ac04a80930f6a 0x10e44c0403f8a0e) (w 0xfc21cc17106ba 0x6b428381ab12fe 0x25861ae8980807f 0x141c0d5843912fd))))) (q (q (q (q (w 0xc1c4ae41ad835a 0x254049835f1022 0x6b400781d50a0e 0x24c0488095007e) (w 0xfe4fb85070356 0x14b440a8a2110b5 0x6bc0b9835d13ee 0x2604283803f12fe)) (q (w 0x141a0d5c50706ba 0x5cc28241ad92c2 0xd7440a443987f6 0x2586093843912bb) (w 0x6b44b0835d10b5 0x14b44bf85070356 0x25f40d741ab93ee 0x141c01f81ab02e2))) (q (q (w 0xeac118403f92fe 0x6ae1fc85c082e3 0x2586113821f1391 0x260601f81a10a0d) (w 0xfa510c5570bf9 0x19c201fc507034a 0x1a0414e4bf78d5e 0x2ff61fe855897f7)) (q (w 0x27261ba85611391 0x130c2478a151051 0x130c24a897b12b6 0x26044bf803f1792) (w 0x256e1e684c4807f 0xd744fb852d10b5 0xca201fc03f0a0e 0x141e31b8a3f05b2)))) (q (q (q (w 0x2e8a4bfc95b0711 0x4ca4c0c37f125a 0x280a4fbc0030012 0xf342204a03874a) (w 0x140a50ac45b13fe 0xfc0d64abd957a 0x6b62c98580807f 0xfa52ec44514b9)) (q (w 0xd7451b4ba38a9a 0x16742f64a379286 0x16f420c85c097ff 0x1e4043878c9803) (w 0x1fe403a87989807 0x21c34f4c059806 0x30262e885bc980f 0x219400580071029))) (q (q (w 0x2c3844c0b801a 0x200c0068803000e 0x17cc20e85e2981b 0x37c31645e38bde) (w 0x2ca659483b481bf 0x1fb230dc6550c35 0x126a3f6c50d0a1e 0x303e26283b70702)) (q (w 0x30463f584e50f5d 0x304e45784e50f81 0x3056430850f0fb1 0x10b260bc5cd0bdd) (w 0xe2c2194c1987be 0xe2c55c871a9837 0x147c458471b89ea 0x236a3f6c7ed0fbe))))))) (q (q (q (q (q (q (w 0x181c305883b104e 0x1c345d94ab98ac6 0x30762ab884e8e1b 0x11f61f083db08f9) (w 0x4b23f6c7ed1359 0xe224d6c4c31502 0x141260fc46708da 0xe1423a4c2182da)) (q (w 0x22c04787089847 0x15fc1e589a6984b 0x3032613c5a10b02 0x512614c2b10566) (w 0x30458b4c2b8076 0x271c59b4b178596 0x540194b378702 0x27c2a384310792))) (q (q (w 0x2bcc4fa40158896 0x164c2f740338b9a 0x2bce2ed86548793 0xf7c48d86fd085d) (w 0x1740bd4c2d8a66 0x1fd2617c4ff0a06 0x30c62ed86550692 0x30ce30a83450ca1)) (q (w 0x2e8261ac6150c65 0xd2c0f74ba18b3e 0x18f43298327186f 0x11ec26087fa9873) (w 0x26741e584d316d6 0x111440283891216 0x17bc2f985810bb2 0xfc3ff866703ae)))) (q (q (q (w 0x9342ac87b11666 0x18143098249064e 0x167c5ba8a3f0c76 0x1fd44018b67181a) (w 0x30f616c86529877 0x185431b8c3f8c2a 0x310e30a864e9883 0xe22622c3df0ff9)) (q (w 0x5bc2814c4788de 0x1cce39985769893 0x126c5808005076d 0x313628687fc9897) (w 0x1312418c4d91061 0xfe421f4c4f85f6 0xd54109835698a3 0xd5e333894c86ab))) (q (q (w 0x75c33383071555 0x155c486865a929b 0x21b426c87b8921b 0x169e1e885a698a7) (w 0x315626884d90f85 0x31543e784d31179 0x225427287be98af 0xe041c2847698b3)) (q (w 0x315c62c88a098b7 0x31761ef88e098af 0xf3626083cd1519 0x1fea62fc4a90935) (w 0x11c46024c618242 0xdfc50a4c6388be 0x31962cf85e2942b 0x319e2b7856b0c65))))) (q (q (q (q (w 0x31a61ad835f0fe9 0x24943c681d90ffd 0x2f8620b8be0924b 0x210a635c0e10299) (w 0x1ec33a4c6d810e 0x18641c44c6f8dd6 0xb640d4818498e3 0x31ae0708c6b028a)) (q (w 0x31ce08881171021 0x2f1251bc4b1146d 0x315462c4bc580a6 0x30960488c2498ab) (w 0x205a62cc11918e5 0x116c5ff4817801a 0x1df632e877c97ff 0x2bc25d9c5311765))) (q (q (w 0x14ec5524af18a6a 0x29862998a60954b 0x2d7259ac5331669 0x14e45aa4b5d8706) (w 0x290e0d98a4296ab 0x2e625e9c65d17a5 0x14bc5f34b998a72 0x27260fd89c897cf)) (q (w 0x2e2a57fc66715fd 0xdc41f44b8b870e 0x1e16299878487d3 0x31aa632c20d18c9) (w 0x197452241db83b6 0x20d61bf8834948b 0xb4a4dfc661137d 0x7d44b042d38cc2)))) (q (q (q (w 0x209e2b1882692c3 0x1f52304c6091571 0x199452f47d58a76 0xfae29d83ea94bf) (w 0x52535c52914d5 0x1409a40158a5a 0x14ac56241318262 0x14ae2988bb6826b)) (q (w 0x2502525c5331495 0x219460549418cce 0x26fe19e89be9573 0x155c2bc4ac590de) (w 0x302e1c9857a976f 0x31ae2b5856d0bdd 0x31ce448839311b5 0x16f42dd805f04d1))) (q (q (w 0x16f460085e480bf 0x2c006875284d3 0x161a63ac8cf000e 0x2ecc44a4b299652) (w 0x181c4514c77914a 0x31ee1ef85b298f3 0x4b263ec4a90985 0xf540204c7f819e)) (q (w 0x318663087b087ab 0x2e02640c4850bf9 0x234a30dc5db0c36 0x80a5c0c8cf0c0e) (w 0x15a4003800b001a 0x321600681fc9907 0x2392643c4a90c3d 0x1a943674c898c0e)))))) (q (q (q (q (q (w 0x54c0a886748d9f 0x3d607a86749917 0x1c22646c16f0a09 0x18743294c8f80aa) (w 0x15762ae86529923 0x1ec2647c025191d 0x1dd43be4c938242 0xe4c3fc47758cba)) (q (w 0x246c37e8432992b 0x32660d88550992f 0x2e1e2588127170d 0x1d9a529ca530ca5) (w 0x231c006800b000e 0x3400381fe9937 0x2c00386cc993b 0x210a64fc887001a))) (q (q (w 0x2d32650c889044a 0x2b3c2c84ca38b26 0x42c07b87be959f 0x329e3318908994b) (w 0x1d444a9850f1045 0x3400389529953 0x198c4854cab8016 0x14cc29a87f8995b)) (q (w 0x32c60aa87d8995f 0x1ee43fa80f910b9 0x1edc07c88449967 0x3dc3e44cb5994a) (w 0x6fc3cf4cb7844a 0x2c00741bb8376 0x32ae45a8caa9973 0x2c00680070e41)))) (q (q (q (w 0xf642d84cbb9186 0x2fee5fd86a8997b 0x32fe42a822511b1 0x241a660c4630be5) (w 0x21c21949078a76 0x42c1794cc38726 0xa740248922998b 0x96414e4cc78542)) (q (w 0x45408f81fe9993 0xd5c30a89929997 0x333e2aa8c80999b 0x31da668c0871105) (w 0x1d44794c778e1e 0x78c2a64cd38556 0xe4c1ef88d499ab 0xada66bc431085e))) (q (q (w 0x19944714cd9849a 0x2aae1848aaa99b7 0x193266ec3930861 0x1d43fd4cdf8cc2) (w 0x17263a685c899c3 0x2bfa671c5170dd1 0xce453c4ce5862e 0x339e024825e94f3)) (q (w 0x33a628d85170dd5 0x339e14e8ce70541 0x338a538c4e114e1 0xc0c33b4ce38a36) (w 0x13fc44943038616 0x33b60b3893699d7 0x207a677c16f15ad 0x1102678c349068a))))) (q (q (q (q (w 0x23c4d94cf380e2 0x2e6e0388b9a9367 0x2f8a67ac7450b5d 0xfe45424cf787f2) (w 0x281e3aa8a06950b 0x33e604583fb087d 0x2c0a31ac5930c69 0x16e421f46a38d46)) (q (w 0x2c0e19286368b73 0x207a67dc40b0dd5 0x14346754cfd80d2 0x173c1f985be99d7) (w 0x34060d8854c99ff 0x6c40e2854d1129 0x20d622988349a07 0x305a682c1070cd1))) (q (q (w 0x12943084d078b2e 0x34260f4854c8c23 0x2ce22a9c4710aa5 0x18144fa4b398c0a) (w 0x34363028a9a9a17 0x1642687c38b16d9 0x34462bc857d0782 0x2732689c1e50aa5)) (q (w 0x65417a49cd91ea 0x4046824d158546 0x345e2ec83889a0b 0x180a68cc61313bd) (w 0x864308c5ff0c22 0x19c433b86df0eca 0x86430585fe8ecb 0x170268dc731040a)))) (q (q (q (w 0x1ec3394d1d89fa 0x17342f84d1f8102 0x19542e6889e9a43 0x34960ef854c9a47) (w 0x17ca693ccb50ff5 0x16c2824d2988be 0x1c54274405b8b82 0xa2c2df44e98d4e)) (q (w 0x17745ac471584fe 0x311a2eec5f10be6 0x17762ee8b5988d2 0x311e15982b1103d) (w 0x34ae16e82d90ca1 0x24da696cb1b1725 0x1d3c2e54d2f8226 0x165423785f28e9f))) (q (q (w 0x34ce07081889a63 0x1a469ac1e70315 0x34e62348b929a6f 0x18ea69dc6150ca5) (w 0x1cfc6884d3d85fe 0x15426a0c6771a7f 0x11845544d4383da 0x351623885489553)) (q (w 0x2cca6a3c4610a91 0x250a6a4c64f0c26 0x2e6c2d8494386be 0x352e1af89649737) (w 0x1f5a6a6c1ed0a99 0x14344574d4f8612 0xaac4f44d5191ce 0x355602783e89aa7))))))))) (q (q (q (q (q (q (q (q (w 0x33026abc38b0b09 0x1a3c0af4d598b2e 0x104c3264d5b8cde 0x35761808bdb0dd2) (w 0x357e5ee859f10a5 0x35861b783730979 0xc146b1c2af06d9 0xd0636783409acb)) (q (w 0x356a367c39313c1 0xf226b3c07d0106 0xa1c1e44d698b6a 0x2045eb4d6b851e) (w 0x35be03b869e9adb 0x17ca55ac50d1569 0x35c6231859f0566 0x1fca6b9c06b0711))) (q (q (w 0x131c3db4c6d98da 0x20846ad44c793ba 0x32d407f87b09aeb 0x21c0cd4d778962) (w 0x32726bdc0f91af3 0x18545814c9d8016 0x25c611289709607 0x1284205808118dd)) (q (w 0x13dc27c8bf10916 0x291c38c83c3122e 0x143c53a89090d52 0x1bb41ce4c6f82aa) (w 0x8941c9890c9afb 0x1eac18487929aff 0xdac1b482ab1b03 0x36161598d069b07)))) (q (q (q (w 0x32e06584ad01d5 0x361e3d6850d0f39 0x2392626cc4d1019 0x22b26c4c7e9067a) (w 0x97a6c5c7e902aa 0x14643754d8d809a 0xcdc33b45198a3a 0x363e33388948a3b)) (q (w 0x18a26c8c31514f1 0x2ada6c9c5670ac6 0x365640587f30612 0x211a6cbc5930c75) (w 0x2fc26ccc8930216 0x9043384d9b8cfe 0x104c56a42418cd2 0x13e256ac6470c96))) (q (q (w 0x29d448487190816 0x5ac6764d9d8a16 0x367e22280b299db 0x33a26d0c0690315) (w 0x3465c4da394f2 0xcd41494cb9800e 0x369e03581869b4b 0x50a6d4c34f1b41)) (q (w 0xd340c44dab81c2 0x102c6aa4dad81c2 0xc7e18f8b769aab 0x43a5bbc3b10b09) (w 0x3840a3410f8d1a 0x35661598d588d1b 0xbd26d7c2c917b5 0x174414946b58d6a))))) (q (q (q (q (w 0x572149c06904c6 0x13da0aec66f0d1e 0x1e2a347c4f91566 0x1c22559c1d103b2) (w 0x89460541138226 0xc24268862e9817 0xd0c40f4db18cce 0x353e6a787ea9b67)) (q (w 0x36d64218309111d 0x36de5ee830918e9 0x1d426dcc0e30299 0x36ee0058007001a) (w 0x36f61a7834d1571 0x1cba6dfc0e3031d 0x37060058007001a 0xa361a9828d030d))) (q (q (w 0x192a6e1c28b0161 0x11fc37047798ef2 0x37161918d9688ff 0x371e128827f1939) (w 0x1e2a6e4c225176d 0x1e326e5c1b90386 0x1fd25d7cdcb175e 0x1e6a6e5c85b010e)) (q (w 0x6d43f04dcd80f2 0x7140eb87b09b9f 0x2c00388229ba3 0x3e43e74dd3801a) (w 0x37064658dc09bab 0x21b26e9c8a91ba5 0x1e8c65c4dd789ca 0x375e6eb87b89973)))) (q (q (q (w 0x7560e181d50f61 0x7543c681bf0f11 0x7561fc8a88837f 0x17a6eccc0710b5) (w 0x19c0c64ddb8b9a 0x66c03a879480cf 0x2e361fe8b8c9bbb 0x377e6038a091209)) (q (w 0xeac52484a91601 0x2c0038c849bc3 0x270e48189c2990b 0x2d7a6f1cdcb0335) (w 0x194c32a861d0bbe 0x2d7e60a885e8bbf 0x25ba30ecc7d0c39 0xeac4ac85f10832))) (q (q (w 0x1f640aa885e8833 0x31f60178234982b 0x17026f2c55713e1 0x1f8c6dd4de783fe) (w 0x1ee4269885c9b77 0x2dc1e980409bd3 0x95c1ea40418162 0x32e17180ca816f)) (q (w 0x2e1a1e9c1a7191d 0xb946bb43d58236 0x323e1a58dbc970f 0x337259bc383166d) (w 0x14cc60c4cdd8a6e 0x330e29b8cc29833 0xa4a296c52d14e1 0xe0c5b442938562)))))) (q (q (q (q (q (w 0x186e109861a8707 0x1a8a538c56515a5 0x79c2a746a38aca 0x2da60f3854c95a7) (w 0x35d26bbc5371af5 0x7046694d7590ea 0x1d3e2b2874e99a7 0x23f24d1cc6b1345)) (q (w 0x14bc49f48fd8cc6 0x14c62988cd68a5f 0x2ad22eec2150bb9 0x14ec603493f8cbe) (w 0x1c36294870c956b 0x325a603c5371afd 0x31445d34c978a66 0x31be2948c6e974f))) (q (q (w 0x14b21e9c0cf07a5 0xd1c149452d8cc6 0x335e3328d528527 0x1772555c6651555) (w 0x14a449f45dd8562 0x24fe1a78af28a53 0x31ba347c5330d1d 0x19846ae4c6f8372)) (q (w 0x3576225842e9aa7 0x21ca611c3811845 0x32726bdc36f0a56 0x2cfc6384285850a) (w 0x16aa6bfc2170ca6 0x20122d5c7190eae 0x13643c44c95992a 0x314c42e4dbd8f56)))) (q (q (q (w 0x217c28a87d89bd7 0x35866b088729bdb 0x37be42e84d110c1 0x1ffa5d2c0011749) (w 0x2ebe5d7879f1b9e 0x21bc4308a770fb1 0x22fc26888a294ef 0x2b0e1c58ac29b9f)) (q (w 0x32aa6f8cded0ef9 0x37ce40f8c7509a2 0x238c44f84d11175 0x37de6f7886c9beb) (w 0x260a134c1ff04d1 0x75c3dc4df9824a 0x34d60318d349bf7 0x338c53c8bdb0ef5))) (q (q (w 0x20226feca4719d2 0xbfc17e4dff86be 0x380e1ad886a9c03 0x20143f28c6f1155) (w 0x381641588791182 0x44a697c1211a5d 0x22c5cf41138232 0x1344261885c8233)) (q (w 0x33c69787b49c0f 0x382e25c885c9c13 0x3182706c1211bad 0x612630c0ed1562) (w 0x7143e94e0f83ce 0x7143fc4e1183a2 0x38560e288049c27 0x2d0a70bc1c50e11))))) (q (q (q (q (w 0x20b44da4b43866a 0x386628586ea905b 0x386e0fc81fb0c05 0x40c1c886eb0cea) (w 0x12145d9852b0212 0xdb413b83688723 0x1b4c285887d0c12 0x291c3bb89c3120a)) (q (w 0x162c6fe46099206 0x29145e98629062a 0x1b4c3c088f50c0e 0xe443fc4dfd9206) (w 0x25bc4338391966a 0xd7c59f852b0716 0x1424285844510de 0x291c6568d7b1b26))) (q (q (w 0x10c42e84d10eee 0x26dc47a891b0e1e 0x2cd6701835b0f02 0x1ee270ec77710dd) (w 0x1e0447a812114be 0x32b422289030da6 0xcd43118ab69c3f 0xe2c5b586530aee)) (q (w 0x131423d849b0952 0x2443485570986 0x387470f87810eda 0x21ba55bc8671c06) (w 0x38862228ca70a1a 0x5640cc47f18fe2 0x15ec2b0829912c2 0xc4431388e90aee)))) (q (q (q (w 0x1fd43bd8369054e 0x1db448d867f0086 0xe2c48186d30f02 0x194c19a8867098a) (w 0xe041c383850fe2 0x381c24d84a906be 0x2459a8ab71c1a 0x376a55bc35b1c06)) (q (w 0xe446398e0516e2 0x364c1af80570a56 0x142428584451af6 0x32b438788f5136e) (w 0x246c3c08777148e 0x2174268855b0086 0x2cd660784c28723 0x32b422280571c3e))) (q (q (w 0x15a607c55b0012 0x126c25489f51c42 0x303c7068e07166a 0xe442ad80091c06) (w 0x15e701835b156e 0x10ca1c8c3151ac5 0xdb255bc3df1b96 0x1ba45ed877b1b22)) (q (w 0x2f4c52683dd0dd6 0xe2259ac9030da6 0xf7c60d48399072 0x260442d8dcb098a) (w 0x2194434886f1072 0x260455b885a981f 0x24bc59a886f1072 0x218c42c881310d2))))))) (q (q (q (q (q (q (w 0xe2c48d86fd10ca 0x2dac1de8bbe9073 0x1c3c242852b0c06 0x26063c089b71236) (w 0x1ee40928aa7181d 0x11144c08a5f10ba 0x151c3bb85090a16 0x1c8c36982e50a86)) (q (w 0x246c37e89030ed2 0x155c05e885910c6 0x20e24c0c86710d2 0x2a9c70384c508f6) (w 0x13846fb8dd71c1a 0x20541af898109b6 0xd6c02b8e030a7a 0x26062688e1c9073))) (q (q (w 0x376c4f582810c35 0xf64526886e954f 0x3834703847b1512 0x156c553898110ba) (w 0x15c2ad8aa71c3a 0x217c701883906b6 0x1b4c4f9405786b6 0xa046ed48399206)) (q (w 0x1b446fe498193d6 0x27ce381872103e6 0x12641c083870b49 0x203255bc90b088a) (w 0x33944828ddf0c8a 0x240c3698a47062e 0x191607681210f72 0x19144ff856b12fd)))) (q (q (q (w 0xfec55b848f06be 0x380c02b800907ea 0x19161ad890b088a 0x25fe4ec81f91bf9) (w 0x12dc1b7886710de 0x26dc48d870f10ba 0x240c3b48d930f02 0x27ce4f98950956f)) (q (w 0x11ec3228ab7092a 0x15c1ad85030a0a 0xdbc4bf88668c8b 0x11ec1fc84b718e6) (w 0x26dc6c985030a0a 0x246c3c087690e1e 0x27ca4bfc85d1206 0x140c282849507fe))) (q (q (w 0x15c1ad864512fe 0x219c51088688c8b 0x25fe3c089b70c0e 0x20524f9c86f155a) (w 0x21746fc89f3164a 0x15c1ad864509a2 0x1f246f287ca8c8b 0x3b40908e0a93e7)) (q (w 0x269e4d38234956f 0xb1c16ac2d705a9 0x2adc4d382fd01b2 0x11ec17f831713e6) (w 0x242c22285031072 0x26dc48d870f00ae 0x2a9c53a87410f02 0xd6c70186450ab6))))) (q (q (q (q (w 0x524171861c85af 0xdb419a82ff0ca6 0x268c1e782a506d6 0xe24090895b098a) (w 0x123c59f896913e6 0x1344272885d0a06 0x1b4c4db874105ae 0x2a9c481878114ea)) (q (w 0x19141ad855b1c06 0xad463542d780ae 0xf5a1e7c211042a 0x10ea01ec5a1007a) (w 0x383442e45a193be 0x22c2322c4d11c0e 0x364c43a88ab1bfa 0x268e48187691c3a))) (q (q (w 0xe041c383850fe1 0x191406b849b10be 0x380c1ad88131346 0x147c3ba464585ae) (w 0x5e43a88951067a 0x29da3f8c16f02ee 0x27ce0b689a38a7a 0x5a640a81691345)) (q (w 0x21ba4d1c7f113e6 0x3184703847b12fe 0x5cc26884e5029e 0x134442e8df9102a) (w 0xb5c32287f11346 0x156c4f182d68c8b 0x269c17e47f18c8a 0x1114304897f85fe)))) (q (q (q (w 0x380c06780d51216 0xb5c1ad87f1102a 0x5f2304c35b10be 0x382470380d706be) (w 0x1fc430484d109ca 0x5a2304c35b05ae 0x34720b4c55b13c6 0x38246fc8e0703fe)) (q (w 0x5a426884e510ba 0x19141ad860913c6 0x1dea0b4c55b05ae 0xcd41a886e91b5e) (w 0x194c1b783bd0bb6 0x280424f84b70c9e 0x5b427f8b3108f6 0x204c42e881500ba))) (q (q (w 0x242c208891b0e1e 0x240c3b48d93148e 0x5a402b8e0305ae 0x25fc41c460986b6) (w 0x242c22280cf01aa 0x5a470182d70c12 0x297c6308e0081ab 0xd7c10081fd1072)) (q (w 0x1b4c258814f1432 0x20e2100c9030ed2 0xbf2304cc61062e 0x157617f83350aba) (w 0x17cc15288390ef6 0x53c304895b134e 0x295424783890962 0x25a459f835f0402)))))) (q (q (q (q (q (w 0x182616c83508403 0x242c2228df90401 0x5a402b80d505ae 0x15741b640d59c06) (w 0x256c2f982a50ef6 0x25a44978389134e 0x1314369848f167e 0xd7c63089030986)) (q (w 0x35426884e510ba 0xd6c70182d7029e 0xd6c553816900ae 0x15e701855b02d2) (w 0x3560ec81d70f11 0xd6c0b4c1c50fe9 0x46202bc05706be 0x7443a8411988c6))) (q (q (w 0xb5e0e288028403 0x11fa2aec4630881 0xd6c436447f8912 0x118c67c448980ae) (w 0x1fc650588088c8b 0x14e442e492f807e 0xd6c6a5835f125e 0x28945498654925f)) (q (w 0x25fe01f8b330712 0x220229cc5391011 0x268e65787fd0a76 0x279454483af0ab5) (w 0x2f224d3c00307f2 0x14ec44349f38256 0x123c5964a259006 0x1ef252fca81098a)))) (q (q (q (w 0x14ec4464a77837a 0xf3c52f4ab79012 0x2a2c22f83ed17e6 0xf3e01f892f0256) (w 0x4ac52f83851665 0xf3c497803f144a 0x175a1e7c35f1c06 0x250a2ebca3b07e6)) (q (w 0x2f244d1492f879e 0xd7c497812b079e 0x24be56287d8879f 0x1b324a1c3f50a09) (w 0x202229dc7090a76 0xfa29ac8ad0a6a 0x14e444f4a5f8a92 0x2a2e0bc85048a73))) (q (q (w 0x14e46fc83cf0e5d 0x28a651484fe958b 0xfc2a48963091e 0x2b165628534965b) (w 0x1784109828f0bbd 0x177e52a848f15ea 0x2c0b6834f00cd 0x2d8419081ef01d2)) (q (w 0x2cf42ef40678012 0x178646589628bbf 0x1414247803f1432 0x2b141fd85391332) (w 0x2bd62478a8c958b 0x512562cac5156d 0x2b1429a4b358956 0x16942b588f0958b))))) (q (q (q (q (w 0x15ac2b685ec8b4b 0x250e0b98942967b 0x217a5dfc3f51515 0x271a299c85b0a66) (w 0xfec5bd4c0f95ea 0x2e7e0498b9e96f7 0x2eb45fc820317e9 0x110402c8bad8756)) (q (w 0x1ba412d82049837 0x1612630c8711116 0x31ae2ca83a7189e 0x31ce52a83ff09fd) (w 0xe242478df90a76 0x11944b28a251346 0xf3c01f845f08d6 0x26a431b43cf94be))) (q (q (w 0x33962478962995f 0xf3e1af83cf1589 0x19644dec9bd0c91 0x2abe5578a54958b) (w 0x14ea2efc5df007d 0x130c2818c73019e 0x11944e3848f1502 0x2adc5128965007e)) (q (w 0x271c2ef453b94be 0x14ec5148a5e8bbf 0x259424785e092cb 0x14ec01f8a5f08be) (w 0x25961fd8a8a8bc3 0x297c2f0845f0a71 0x14d229cc53b007e 0x268c01f8a5f08be)))) (q (q (q (w 0x2e1c69345358a72 0x14ee0d085348a73 0x362447b45e18a0a 0x14d40ef81b11912) (w 0x89449549a3807e 0xcf40e488f6944b 0x23de4698b810fc6 0x140a514c2bb1255)) (q (w 0x2a2e29a84c3033e 0x295a55bc093035d 0xfc0d881e3098e 0x235a67cc535079e) (w 0x9a2512c853144a 0xd7429a42698412 0xe9c0d284c49a3b 0x32243254d278a6a))) (q (q (w 0x9a26a5c8e51b12 0x5cc59242698406 0xeb61d68b48964b 0x216a5a4c38b1601) (w 0xd7429bc85d0a6e 0x16041238c649ac7 0x14ca6bdcca30b26 0x14d26c8c53506ba)) (q (w 0x335401f4d93968e 0xca431d4daf8a6a 0x2a6c54a85930c2e 0x141c53d86569baf) (w 0x297c1e789c70c26 0x117c4354ddb807e 0x347401f8a5f1b22 0x37962ac81709bbf)))))))) (q (q (q (q (q (q (q (w 0x37f64e3848f155d 0x380601f8ddf14be 0x27c07880fb00e5 0x8f415782451242) (w 0x1ba4375873d0b1e 0x139c26f862b0a46 0x1a244d18c891a96 0x1b5c36c897711ea)) (q (w 0x36243e68cf90daa 0x20cc43d88c90fd2 0x3804446885311c6 0x77c0d884450cb2) (w 0xf3c29a81e3098e 0x1ce01f8a5f0ae2 0x7940398dfd0f51 0xfc29a8ddf14be))) (q (q (w 0xfc2358c0e80e7 0x148c50340f194be 0x139c26f89bf0da6 0x268c6448cf90aae) (w 0x23243f487cd11ae 0x1cc07888e310f6 0x6c42588ddf09da 0x14d40f184c703be)) (q (w 0x2372039c3cf007e 0x377c52f80731bfa 0x2d344614073807e 0x1d543838b190aae) (w 0x148c36984e706fa 0x26fc67c88f70a42 0x231c5c087e30f8e 0x157c2b58877119e)))) (q (q (q (w 0x131c2ac80730422 0xfc0d881df03c6 0x377c2768535079e 0x2a2a039cba30962) (w 0x23944e38ba3091e 0x297c01f807311a6 0xf2c26040739bbe 0x2abc24785de81e3)) (q (w 0x297c01f807312d2 0x2cb46ef40739bbe 0x1cc22f88cb00e6 0xe22039ca5f007e) (w 0x14045bc84771bae 0xf3c54684c3033e 0x36bc6338b2d14be 0xfc29a854d03ca))) (q (q (w 0x105c2f0854c81f7 0x3ec2478c670712 0x377c2ac8a5f0706 0x14d207dc03f00e6) (w 0x18ea11ec03f1456 0x8241948d930b46 0x193c1708351041a 0x10744a181750caa)) (q (w 0x24b45118adf0a0a 0x2abc62d8495047a 0x77c0f280fb1bb6 0x319c5968daf0a9a) (w 0x14d41e7803f00e6 0xe22039cddf14be 0x358c29a40fb9196 0xd74435407380e6))))) (q (q (q (q (w 0x1cc22f8535047b 0xe22039c03f14be 0x1cc693853b1476 0x4ec0504245891e) (w 0x29c417982ad04fa 0x1c1458c82190ae6 0x10544bc862b0dbe 0x1b0c3aa88f50d12)) (q (w 0x24bc56284df09ce 0x2eec36986d70db2 0x1f6419e8a570c0e 0x20fc43188590f2a) (w 0x297c222865910da 0x14cc27680730b52 0xf3c26385370962 0x14d40f281df0362))) (q (q (w 0xfc2a6886f007e 0x123c4bf40a18f72 0x77c545824506aa 0x297c29a854d0706) (w 0x2846338537007e 0x28629a835d0a66 0x17042dd82651361 0xeac21a855b1512)) (q (w 0x1cc29a81a5098a 0x28401f8a5f08be 0x4ee5d18a3710ba 0x254122c3af13c9) (w 0x156c21c8be304d2 0x14d409d83f915d6 0x28422f845300e6 0x335468e8a5f007e)))) (q (q (q (w 0x3aa050c03f0a6a 0x3ae0a2814b05b6 0x288a09dc41d0b75 0x6945458505091e) (w 0x25a429a8ba30342 0xd7429b803f0142 0x1412050cd910a6a 0x2846ef83f9144e)) (q (w 0xfe01f853500e6 0x1ce01480250989 0x2860e081b70f15 0x6fc3e181bb0ffd) (w 0x6ee70988828343 0x6fe44181d90f31 0x1f7a132c1c50ff9 0x1eba1aac7fd036e))) (q (q (w 0x74c3cf437d837a 0xa8a06ac0d50f86 0xf3e01f82250d6e 0x3032132c2651149) (w 0x17cc2f8859f0ba2 0x14062cf83208873 0xdf2290cc671459 0x1994447437d836e)) (q (w 0x14d633288ae8a67 0x38443f081b70ffd 0x37408a81448a6f 0x157e2e68b088a77) (w 0x177e330866511cd 0xdf43d881c90fa5 0x178633088b086fb 0x19663d282250f25)))))) (q (q (q (q (q (w 0x1ade15882b31571 0x130c262847b0e35 0xf7c46e471b807e 0x23923c5c03f0866) (w 0x32dc40247998cc2 0xa9466447e3844a 0x235c112885290ef 0x1f4c0e6878c9187)) (q (w 0x22f40e2880a91ef 0x21240e287f2917b 0x24be01f89969243 0x19524a1cc45100d) (w 0x167c2f6497f8b9a 0x28605088f6932f 0x23de0d8855108e2 0x37a4d1ca09111d))) (q (q (w 0xfc0cb40df807e 0x66e01f819a832f 0x151a25bc03f096d 0xfc2a14547807e) (w 0x66601f81988a87 0x13e20cec03f0339 0xfc27b44f9807e 0x13d601f84f489ef)) (q (w 0x12ea2a2c03f0a89 0xfc25e44bb807e 0x12e601f84b8897b 0x10ba27dc03f09f5) (w 0xfc218442f807e 0x10b601f842c8863 0x1a7a219c03f0865 0xfc48e469f807e)))) (q (q (q (w 0x23ce01f88f2923b 0x1a0a476c03f11d9 0xfc5234683807e 0x281e01f8a449363) (w 0x240a504c03f14fd 0xfc4824903807e 0x1aa601f86a8920b 0x29d23c0c03f0f01)) (q (w 0xfc48d4a27807e 0x196e01f865a9237 0x20c23aec03f0eb9 0xfc5894831807e) (w 0x28de01f8ab0945b 0x2502522c03f1621 0xfc4854941807e 0x243601f890c9217))) (q (q (w 0x23f2523c03f16d5 0xfc4a648fd807e 0x242601f8908929b 0x1dd23bfc03f0efd) (w 0xfc5554775807e 0x29c601f8cac94bf 0x1dea53ac03f194d 0xfc5fd477b807e)) (q (w 0x2a2e01f8d9494ff 0x36724b8c03f12e1 0xfc6694aab807e 0x2ac601f8d6e955f) (w 0x3772562c03f1ab9 0xfc4e14b09807e 0x2c4601f8dd89387 0x3582589c03f1bc5))))) (q (q (q (q (w 0xfc2d54b2d807e 0x19e601f86788b57 0x20b202bc03f00ad 0xfc6bc482d807e) (w 0x20e601f883896d7 0x246a01fc03f0911 0x89448e44899b36 0x2de638784ba923b)) (q (w 0x14e665a85390fe5 0x215a5c0c6611145 0x19843e84ba38cc2 0x2fee33088da9777) (w 0x1eb2469c66111a5 0x303e330889100f2 0x1cce1c987330865 0x2032622c6611121))) (q (q (w 0xc8c5dd4c898cc2 0x329e08580f91746 0x12f2656c66111c1 0x19843d64cb792da) (w 0x334e0a7898c9993 0x33e623285e71545 0x347634b871909ed 0x226a658ccb1032d)) (q (w 0x24763fd8845123a 0x66a670cce10f35 0x1d40cd4d2780ee 0x357648b8d269a97) (w 0x321a561cac30861 0x358654d8d9705ba 0x1baa6b1c063030d 0xca226ec4dd09c6)))) (q (q (q (w 0x24e42a344e385ba 0x195454984769273 0x35e604584409adf 0x2e3a4d2c1251349) (w 0x2e3e31d86370b3a 0x15126c4c0870861 0x10c26c8c4470a16 0x256c2d14d939316)) (q (w 0x33a402786749b2b 0x4ba6cdc545085e 0x151a6cec0030012 0x1b826d7c6950e46) (w 0x902063c4a3018e 0x8ec49140138026 0xa7c05f804d003a 0x1a040cd81990542))) (q (q (w 0x299200ec2d1122e 0x176c5f74241892a 0x248e3098a9a8947 0x296a4dfc51f137d) (w 0x26d2532ca9f0516 0x17441e449399272 0xdb400e836a97df 0x245c354401d8dba)) (q (w 0x25dc5134dd7833a 0x18c0b181869bb3 0x1a6433d8cc49bb7 0x377e38584b89bbb) (w 0x34e26f1c485125d 0x1c3c2954d3988de 0x380624284fa9bfb 0x237a702cc3b1015))))))) (q (q (q (q (q (q (w 0x2d9c40f4e098aae 0x26bc46e4e0b90ba 0x383627d83d907be 0x38461ab8a0b0f31) (w 0x42c5dd81e31911 0x21ba5ddc35701fe 0x15241ab46618cc2 0x1bfc48b81989c27)) (q (w 0x10b457484bc9c3b 0x1b1c36486fb0e1e 0x36244c58b6a8d8f 0xd745d18c891776) (w 0x38446228b8106b6 0x15340d88e13088a 0x2e8a330c66106ae 0x86c17b8d271bba))) (q (q (w 0x365c2c282ff194e 0x6c45c085df0b26 0x3324330838b0a9a 0xd5c3cc8e1308e2) (w 0xe4c5fd8e11188a 0x38446228b810cc2 0x161430b86f485ef 0x2fec2c98a9b1b2e)) (q (w 0x2e042ef838b0726 0x384c4e38e11188a 0x19841ab88d30f32 0xbdc64481e306be) (w 0x303a17bc3570a9a 0x1e641ab845f08e2 0x31416789608cc3 0x15e4026856504ea)))) (q (q (q (w 0x16b42fe860311d2 0x1d5c3b684fb18f6 0x1bdc37c87190e82 0x10ba2b2c3df0aae) (w 0x11141ef85650cc2 0x178423d8bfb188a 0x12a43198589091e 0x271c22f8b5d151a)) (q (w 0xbdc1ab88d30f32 0x2a8c65645658bbe 0x123c2548a7b0aca 0xbdc5ae855b151a) (w 0x271c22f84650bbe 0x15961ab88d30f32 0x178603b8d931a4d 0xe2c2f081a51911))) (q (q (w 0x358426184c101da 0x177c17b81b10aca 0x31142388cc9088a 0x15341ab879908be) (w 0xd7c0f742f786ae 0xbdc2a445658646 0x199c65542f786ae 0xd5c5f582f686af)) (q (w 0x18ec31b859f199a 0x264a2efc2f7130e 0x33341ab46619416 0x167437ac5db0c66) (w 0xd5a3ccc2f717fe 0x1e641c485d91a56 0x319c17b8a0b049a 0x1942469c6610bbe))))) (q (q (q (q (w 0x17b431888d30946 0x9343cc83890bb2 0x319c4ef82f71416 0x345a2efc6610bbe) (w 0x177c2f985f10b3a 0xbdc3308c6713be 0x234e33388ba8bbf 0x336c63388e9977a)) (q (w 0x141c32945df8bbe 0x18dc0a082f91703 0x2e2c309854d0496 0x2e8e17b8cdb11a6) (w 0xb641ab85db0c9d 0x184c31b8a3f1416 0xbdc2ef8ba30cc2 0x2eec32982f69777))) (q (q (w 0x177c5d186610c26 0x8541ab45df85ee 0x21b25d1c2170422 0x2bec46c4bbb8cca) (w 0x198466d4afb91be 0x3ec1c38ade8cc3 0x2fee33388b6977b 0x234a5ffc4851159)) (q (w 0x117c5d14c0f8a92 0x199c45c4ba3967a 0xe2457382f6988b 0x19845d1845b08aa) (w 0x11541c4861314f6 0xbdc3308ba308b6 0x17642ce8aba88b7 0x34842f88a5b0be6)))) (q (q (q (w 0x128c16c83569577 0x18c43284ae785ee 0x17b25d1cabb0bd2 0x177c5738ba30dea) (w 0x198422d8ba105ee 0x199c42446f59416 0x32262f4863a9747 0x19544fe84a306ad)) (q (w 0x167c2a48ca785ee 0x2aec37a8c890bda 0x19842ef82f708b6 0x18da37acc0f08b7) (w 0x153433086130aca 0x116422980fb05ee 0x159622d88d30dea 0x198430981e31701))) (q (q (w 0x114c07d82f70a9a 0x116c46986f508b2 0x2e062ea8dc09577 0x29cc3278a3f1606) (w 0x2aec0f782f70c26 0x3ec2a686610aca 0x234c37a845908a6 0x141c507456588b6)) (q (w 0xbdc46981e90c26 0x37045b88ade8a0f 0x28fc31b8507063a 0x153433086130aca) (w 0x114c07d838705ee 0x116c46986f508b2 0x194c16c8dc088b7 0x3702283c2f7135e)))))) (q (q (q (q (q (w 0x294c16c83571416 0x184c3298a3f0c6e 0x2e8431d456585ee 0xe242ce87990deb) (w 0x282c4ef8b3107da 0x1594474856518ce 0x2e8431e456598ce 0x159422d47998b3e)) (q (w 0x237a22dc5df0cc2 0x199463a45658cca 0x264c5d08ae68bbf 0x24940cc893a8cc3) (w 0x2aee33287ce91d3 0x1faa4b6c96d0971 0x198431b4ae78cca 0x176c1ab8ccd0ca6))) (q (q (w 0x264c4698d71194e 0x198617b845b0a92 0x116c231846111a5 0x199c441445b8cc2) (w 0x1d242e5466188b6 0x23a456c894a9107 0x155c2fe875f122e 0x311423d814f0c0a)) (q (w 0x2c6c27f85050c9e 0x116c23a841d1036 0x177a20ec2f711a6 0x177e10b8211042a) (w 0x2362474c66510a9 0x6f46bb4b718cca 0x322622d888c981f 0x10ba0f5c1eb0a99)))) (q (q (q (w 0x25ac37d84b908fa 0x1a6434d8395071a 0x32b603b819b0bc2 0x13da664c4850979) (w 0x1b8c0ac871f0a4e 0x1bec21783db149e 0x323443543db8e32 0x1c7e0f2854c8a4f)) (q (w 0x11f42cd8e0d1b81 0xe4c1ca838d11ae 0x1bec2178b01113e 0x1a5c34d838b0e32) (w 0x362c03b8bf1131a 0x20243d48c5b0fd2 0x78c6a681e91606 0x20cc66d845b05ee))) (q (q (w 0x6c42a484451192 0x11f645688d30a9a 0x1a6c25984cd07b5 0x5fc6938cad0d2e) (w 0x20240f780f900ee 0x20cc33382f70c7e 0x152422288c910f6 0x22b4469854d0362)) (q (w 0xe341ca847d0f9a 0x23721c6c23d0f52 0x13ec1ec83df0a0e 0x18dc51f86970e32) (w 0x362c30984851486 0x7ac60f88090fd2 0x336c17b838d03ca 0x234c2a685491196))))) (q (q (q (q (w 0xe3623e87cd115a 0x121407c8cb71485 0x7940f588090fd2 0x17820f2c8d30a9a) (w 0x1e421843db81f2 0x55c28986e08a0f 0x133452784fb09ea 0x12dc07980fd09ae)) (q (w 0x1c644b58bff097a 0x1fa428386f70df2 0x1ea41ed880903be 0x21ec419838d03ca) (w 0x6c42a484451192 0x1f3445688d30a9a 0xd2c43540f388fa 0x35c11e81ef031a))) (q (q (w 0x11dc20f849b019a 0x153417b892d0986 0x316c079889f08fa 0x3f6469854908b6) (w 0x3b42f08a2b1011 0x152422287a901fa 0x3f6469854d0362 0x194c0abc3491b81)) (q (w 0x79666d82f716ce 0x193c56f82d91701 0x28fc66d82f70ca6 0x119c60f86130c6e) (w 0x232c66d82f708da 0x3f21c6c8d30a92 0x227c1c68c5b1692 0x234c2a4845b01e6)))) (q (q (q (w 0x294c318806681e7 0xc740958dc10e5e 0x307c66d82f70252 0x15340a085491196) (w 0x26346ff406791a6 0x288c1c58505029e 0x11146fc8067098a 0x307c3d4854d0362)) (q (w 0x3cc46985491196 0xe2c669850480cf 0x50440484c51446 0x1114033832903c6) (w 0x307c3d4854d0362 0x3cc61f85491196 0x19e17b8cdb11a6 0x105c5a08b6310d5))) (q (q (w 0x30fc6e080671662 0xbdc0798cdb08b6 0x21aa033c8d30a92 0x370454986550692) (w 0x18dc4f7861508ee 0xbdc66d845b00ce 0x234c2a488cb183e 0x52408f820680cf)) (q (w 0x2cc41a880cb177e 0x105c32a850517c6 0x27bc12b84771526 0x116c0f483270c76) (w 0x83c469854d0a92 0x336c17b8a3f041a 0xd444968d6e8197 0x116c2828ad9033e)))))))))) (q (q (q (q (q (q (w 0xbdc469854d0a92 0x3f45158a2281fb 0x834107854d03de 0x15244658c1f0196) (w 0x357437f40fd91a6 0xf64511842f01da 0x77c404852700ee 0x15340d8844501fa)) (q (w 0x232c60f87a901e6 0x3f603388d30a92 0xe4c363822505e5 0x214c2c280ff11ae) (w 0x27bc19082ff0492 0x105c07d83cb07a2 0x1f3407e889f1662 0x336c60f80670196))) (q (q (w 0x234c2a484451196 0x794304406781e6 0x194c5298637147e 0xbdc0338a590c26) (w 0x19e4698cdb08b6 0x217204cc099035d 0xd745dd40cb86ba 0x3ee53d864e81e7)) (q (w 0x3f659985490c26 0x2fec30285570e85 0xe0424c8b050c66 0x264c2ac8c450b86) (w 0x1764202800907b2 0x4ae22d82f70b9a 0xd5c0cfcb671295 0xbdc58a865483cb)))) (q (q (q (w 0x95e1ae894a8493 0x184c18ecc4b092d 0x329a1c6c64f0643 0x16ec5688417132e) (w 0xf464c9845b05ee 0x19a21edc5e70a91 0x15b45994467808e 0x2dcc12b806708db)) (q (w 0xbdc033825707b6 0x2dcc4e385ec87b7 0x19c12b83db0ade 0x271a23bc63305ee) (w 0x261a23eca9f0ade 0xf6c23b864f0c62 0x3cc17b806704ae 0x2bec1ef853481e7))) (q (q (w 0x179c2c1874114aa 0xe2c34b84a90b86 0x178469386530caa 0x11c40f787ab0696) (w 0x116c2a48b33088a 0x15340d880f3130a 0x19c4c98b3f0bbe 0x86c2ac856505ee)) (q (w 0x3dc2638bbb05e6 0x3cc4c288e91576 0x19542388c3684af 0x2eec12b85cd0a92) (w 0x3cc17b89930a9a 0x1eaa12bc66500ce 0x15340d88d271a8a 0x2aec07b80671326))))) (q (q (q (q (w 0x1994079898511d2 0x95e12b86c90cfe 0x15944fa84a90981 0xe2c37d842f07be) (w 0x5545f8898d0d36 0xbdc2a681b10a6a 0x2ccc079898500ee 0x19c2a484450bbe)) (q (w 0x262c55243db9326 0x140c1ec814f085e 0x11141ed848f09fe 0x1fac0d885491666) (w 0x19943d5807703d2 0x19c2ef854d03da 0xf6e07989851326 0x2eea23bc1550fd5))) (q (q (w 0x95e1ed825706b6 0x10ba1edc6650f55 0x140c1ec814f1c3a 0x2a5c5b8449789fe) (w 0x53c4c68393099b 0xf6c12b898908b6 0x179c4fa855908e2 0x11ac24b84a90c9e)) (q (w 0x3cc4c281b1088a 0x264c2ef854d138e 0x133226bc06705ee 0x1d043ab89f10aae) (w 0x14141ec842f0dee 0x15642b285e709ae 0x125c25489f50c9e 0x6c4079898508b6)))) (q (q (q (w 0x1534235844504ae 0x177c03389c705ee 0x7a457344cd9326 0x66c5f880f91576) (w 0x333a26bc1b11326 0x15944fa8ad10c0a 0x1d5c37d842f07be 0x14d426b86970d36)) (q (w 0x116c2228465099a 0x264c2a680f3130a 0x95c4c482f700ce 0xf6a12bc9930a92) (w 0x261412b80771a8a 0x95e07980671326 0xf6e3108c311c09 0x133607980871275))) (q (q (w 0xf6c03b87a31785 0xbdc266854908e2 0xf6e12b80f300ce 0x17ba266c61314f5) (w 0x135e12b80670b3a 0x2d041ab8beb0abd 0xdfc1c0859d16c2 0x95c28082f708b6)) (q (w 0x176c124450780ce 0x140417b8b6106ae 0x1072124c06704ae 0x179c5fd855b1a72) (w 0x19c28382490b26 0xbdc4b483db04ae 0x13fc5008a9a8a4f 0x33741ec8bfb17c6)))))) (q (q (q (w 0x2e6434d86fb085e 0x19c22285271746 0x3cc49d83db04ae 0x17645a045278962) (w 0x248c2c98a9f1262 0x12f457484328a6b 0x1a6434d896b0df6 0x34b22b2cb990216)) (q (w 0x53c0cc45838b9a 0xf6439b8505122e 0x31142ab87330aee 0x9242c4855b0b06) (w 0xe4c2b28ba30a0e 0x12c4293853517f6 0xf6c12b806708b6 0x3cc49d82f712d2))) (w 0xa0f 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,16616688727486171559200523809223426057),(10,32156760615999101144776266769758340247714883837966),(14,8782600301256811027694468970307598),(25,139104396075189),(30,596751179678757247349001887889),(31,9150620989088540393569),(32,435805674616520401644369838214),(43,74961887142613322904313953),(45,1058470171944501387),(47,1062978719843827884),(51,16107184207),(55,61661120465599488792330378),(57,14429577351),(76,510079659085119510680716787846),(80,86871888756769),(91,128103306305670),(99,16617236416925606785221221818539524102),(101,14362599510),(104,98416425255046),(106,123155504037921),(109,64383048328715367900954771),(111,316949224343182217754622492704),(117,64078972100324597892792456),(120,118211594559689),(121,10671366223),(122,1012654900665982928595003260938),(125,1139547611298930897),(126,1139547611097497825),(135,118477903405421912725274630),(137,6752197464743073595422),(140,1085496716705276043),(149,4888647568184636471786239052226642),(152,963870386419859607),(154,12618009843415447429145),(157,1058470171273437386),(171,9335133469124001693864),(174,163418362162067680691423887366),(180,102265185378337),(184,8523413693780991590534),(203,1288047087694594070),(204,1288047087694594062),(205,1288047087694561294),(206,1288046537603203086),(207,1139547609956262017),(208,1008893188151312417),(213,1058470171944542378),(214,1121528813870399654),(221,1008919576832491553),(223,1008919575892967457),(234,8670987648569691291786),(237,6678437513345541177480),(242,9335174020761094783105),(245,15100780689),(249,80273610948643),(254,91819019944070),(255,94018043199622),(256,5756041752418271895585),(257,124804368777350),(258,14905419600110310195234),(259,92918531571846),(260,95117554827398),(261,99515601338502),(268,194620672491619),(272,13208413748962376736809),(276,10847144912192706764806),(278,1044962120432017577),(280,1040455772025569414),(281,126456052383911),(282,126455112851590),(283,126456052375686),(286,1966239),(288,8523382168583599734931),(290,8671010166567827783815),(292,1044958271134244943),(293,127008023109782),(299,16644055119),(303,1342130966025822218),(306,1008926173902356513),(308,9298240006262598221958),(309,128655344107691),(310,128654404575370),(322,1067478468093370536),(326,623978908407807981102010941588),(329,8892389092256384262289),(352,1378131176279400466),(354,100067639189650),(355,102266662445202),(361,14020966716625668972576),(362,16980025523),(363,125904685375521),(379,2064513),(385,123617129618052973334986786),(396,2434136757675242939008448914014232),(398,8486484175187554713800),(399,6752269527285920612497),(400,626472924550613973657986908360),(405,136351858475181),(416,307039355139001662269479469084),(426,981871590655082529),(427,1008905284121591937),(446,86871888822305),(449,138555176919241),(454,626472924218572580331214979272),(456,11806492734449621663761),(461,12027664488512367419398),(462,12027736546106405347334),(463,12027736550504451858438),(470,118211392823431),(484,1121528814205984944),(486,1049465171444646094),(487,576517380843585550),(488,72846488553454370964586625),(489,85222285762590),(490,968361341193633816),(493,8657690639),(499,12175256455500821782538),(500,262473514573395310948597170186),(501,3813882063805303186184610490907454391804248095),(503,1058459725644046478),(524,596757829619378413292138127536),(526,4584379233759277629898090475216910),(534,1504246261309063238),(535,1504246261309063182),(536,1504246261309030414),(537,1504245711217672206),(540,616566986015657720641381187614),(555,579421832554398342737652990090),(557,1695873),(563,117570471080877648846643206),(566,132507057791188),(571,9150287688078612226075),(572,1080987070167130256),(574,75264672261104051878109396),(575,2028456387020017684960776139390982),(580,4722776328030002585614),(582,12470404365078758055954),(587,66196436616743308373516302),(593,1139543210836074669),(603,1540279456911474758),(604,1540279456911474710),(605,1540279456911376406),(606,1540278906820018198),(611,136351656902713),(614,9335174030111306064081),(619,1062960024790245455),(622,123314123386405014953541657),(625,1103483625746530456),(628,2434136767347830231678982132613144),(634,1558296054712647754),(635,1558296054712647706),(636,1558296054712582170),(637,1558295504352788506),(640,136905372393641),(643,8265127704264612372512),(652,123314123386407213708361757),(654,123616354679154344234074141),(656,1121530463741853896),(658,2028478672963555933725056765018140),(660,563013731606028348),(661,1540281106246066246),(662,12987052816778052313120),(663,316941969902744220258676195350),(664,827014676888993628745944915982),(665,136353267327054),(667,123155906789409),(668,963870386419859479),(669,7932820613957418115208),(673,12987084341976316444704),(674,12987084341976316379168),(675,12987084341976047943712),(679,123708950970513),(681,132506251952273),(684,1917155),(685,1884387),(686,1085481322938507406),(687,1139543212648112304),(705,626472924403062544565012226248),(711,1621353597059530792),(712,1621361843598065704),(716,1121523315976560841),(717,136904701190297),(720,8892357580805170086086),(721,1080992019110232232),(722,623996742093032377856596467912),(723,1117024664621293736),(725,1032480683002443312213669929042),(732,8744815151213861757070),(740,1819514179955556396),(741,1639378441399271468),(747,1058470171944526010),(750,1121528812594897041),(753,9298244509318241452204),(754,1135039063399170220),(772,851282596570955932),(776,112443752373287389384572978),(781,1139547061341356205),(782,1117027412192166038),(783,138554908508340),(794,1121530463808970936),(802,1085487920612253835),(812,1035927979517337616),(813,3473536),(816,15033442382),(820,14351864145614343323654),(821,8486466158039661658246),(822,14499438098204019736582),(823,14647012050793696149510),(824,14315123789751604543522),(825,14942159955973048975366),(826,15089733908562725388294),(827,15089887040847405711394),(828,316950433453469273120892747808),(829,3449143),(830,3481903),(831,3514655),(832,3547439),(833,316950432973831408656149200956),(834,3350793),(836,3481873),(837,3547409),(838,6789217058629136621718),(839,7017961338679986557122570189225990),(840,3350811),(841,3416349),(842,3383583),(846,1117015865104793657),(847,576478346570022926),(848,259998239548003133278107533346),(849,32947139636544433371283490),(850,14794739135668052885538),(851,14499591248083033849922),(852,3539072),(853,229255959691314),(855,3186987),(858,2029367051181713702926),(859,1085469776858718353),(860,1117010367546572857),(861,3186995),(864,3350835),(865,3383607),(866,914317595439652998),(869,3547447),(870,927821796849270862),(871,13208332681419566997559),(872,80273610948675),(878,3547457),(879,3187043),(881,14647165200672710262850),(882,3285329),(883,3318099),(884,14942313105852063088706),(885,15052993570294320398402),(888,112443752373287389384835154),(890,1121528813937361065),(893,3481935),(894,3514703),(897,80273610948709),(898,3187027),(900,711649014735487006),(901,3383639),(902,316941969902793790644660994070),(903,3514711),(906,129206173704365),(907,62871485144761566481203340),(908,3416411),(909,64985297241889629805297678),(910,3514715),(911,15100797073),(912,1035908187906162790),(916,3514721),(917,11437373169657520209951),(919,131951194357894),(921,31435871780660140250316814),(922,3481959),(928,3416427),(930,3481963),(931,2974031),(935,37480722140563735033741346),(936,702641815480746012),(937,1116972981198831736),(938,3383667),(939,3416435),(940,1044962122311188519),(942,4280086028447740739658),(946,503638508511075218679651362702857299361826),(947,1053922586415644778),(949,11437508292489815449622),(950,3449191),(951,120410953392330),(952,10551929453568162258970),(954,68727597662268),(955,563003285842886688),(956,15938563409164618137660),(957,70372771102752),(958,1711436585998450748),(959,576529479565672540),(960,3440768),(961,4722762847470307696671),(962,4722830403664949731407),(963,4612122917624390877215),(965,100954161428869262558674958),(968,114363101438023),(972,1121530463808782505),(986,684627416971264024),(1002,316940156329556390618482655263),(1009,8486213926214093299735),(1014,1135030266030686301),(1016,123708950954014),(1032,819735405792378934),(1034,102264380407942),(1035,1026919683100868776),(1037,8265082710607321956496),(1039,963869287847886934),(1041,981864992377716826),(1042,70730204160228680669446282),(1043,2454431560583041301546289728946210),(1044,7822338331537795268742),(1046,70372502536209),(1048,38690090862199362336251929),(1050,8486515704233438339277),(1052,9334629028575696060448),(1054,1135006073687965820),(1083,166038135463974),(1089,1747464832456163372),(1118,1117015863494377505),(1121,131956831862823),(1141,2629919),(1142,68722698223645),(1143,1117024664016846937),(1144,9298244509318241714379),(1145,38687692479194765440761870),(1146,3449209),(1147,1085491215858892833),(1148,38690090862208706440200224),(1149,1085494518957400233),(1150,36574286124865180886564896),(1151,1585320401054597151),(1152,2892063),(1153,3383424),(1154,576527280542253112),(1155,23879015370781403396653070),(1156,576514084792041504),(1157,576514084523606048),(1158,576519583088295974),(1159,15200693644017212915768),(1160,129207314825423),(1161,118211460325511),(1162,1026937277300465809),(1163,3547423),(1164,1360143716006101034),(1165,3506304),(1166,4665484102188652691194402668986382),(1167,114363101986887),(1168,1008906382692761633),(1169,1139547611097522389),(1170,123155906691105),(1171,8043712770668483002454),(1172,1013423728900579470),(1173,1396182408629731366),(1174,118211527385238),(1175,576511335945879578),(1176,1139543212648366288),(1177,1139543212648317130),(1178,132506252337312),(1179,963850593868234838),(1180,38689205292379184675684369),(1181,123155906568222),(1182,123155503915032),(1183,139104395567261),(1184,616566985867709923647262523424),(1185,8634058098081557733406),(1186,86322065752154),(1187,3383643),(1188,2892123),(1189,15033909377),(1190,53330005327897),(1191,123159933100122),(1192,1134987379708313724),(1193,1008886590141939808),(1194,837756952402681990),(1195,70730683825120790760251596),(1196,1040449725382910154),(1197,128107534688406),(1198,87420973432966),(1199,67705712620638843091812430),(1200,255045873673483131460744527882),(1201,1026944424327389391),(1202,120410416308363),(1203,8043748777478558138458),(1204,2072805),(1205,3449175),(1206,1292581477406097430),(1207,8634058125577939419334),(1208,576517380843634702),(1209,9150593984536427307062),(1210,2892119),(1211,3416445),(1212,14315123807345938333762),(1213,120410416038027),(1214,120406859243667),(1215,139104396075196),(1216,9335137998015013822650),(1217,120410952876179),(1219,1139547611097473208),(1221,2744607),(1223,1121524414682021974),(1224,1139543210634641553),(1226,7674777888648294695046),(1227,1121528814205796521),(1228,120410617798795),(1229,1035947767908458579),(1230,1053929181136314398),(1231,118207903088787),(1232,8265123215508995563547),(1233,1135043459364593742),(1234,118211795673235),(1235,8670956116773820285063),(1236,134702658117778),(1237,16711983288),(1238,7933045807683017572498),(1239,139103993151661),(1240,576514084792107040),(1241,1040445877024596103),(1242,1441222253261094929),(1243,3449203),(1244,15033688160),(1245,101716705247376),(1246,38690238436163495408369696),(1247,4612208489314235187229),(1248,7674750867052342616200),(1249,576527279736946744),(1250,113812742193233),(1251,1085492869623087313),(1252,29922832695026112912244742),(1253,264949393987766173110248816646),(1254,15533207919153485086776),(1255,837748151007035408),(1256,1135043456143368222),(1257,1117021357562339383),(1258,1630414672786972770),(1259,936862532081139847),(1260,1666400589724663858),(1261,8265127720761850642528),(1262,136349642858551),(1263,1085492868750647503),(1264,1612345298024710199),(1265,129207784136843),(1266,1058466322848465038),(1267,129207784038539),(1268,11806492734450561318944),(1269,1139543212648317098),(1270,720662262378037309),(1271,136903225057464),(1273,118211393020039),(1274,139104597450987),(1275,963870386017198219),(1276,120406859178123),(1277,120410617634963),(1278,16980476085),(1279,9298244509318241714380),(1280,134704537428114),(1281,1085481323139809415),(1282,1630433364417462346),(1283,68727597629496),(1284,576491542320398358),(1285,16175079631),(1286,1058466323049865370),(1287,139104932765884),(1288,16107307057),(1289,16712106089),(1290,9298244509316563935374),(1291,1040449725315760270),(1292,114363102093451),(1293,1085485721589465289),(1294,120410953367699),(1295,74962293209726508034818248),(1296,1666395640982986834),(1298,11438062316066542919730),(1299,3408000),(1300,1396182408629755942),(1301,15100797079),(1302,8296332496021207130562548075782162),(1303,136901547139241),(1304,1914089222441615402),(1305,233649442471950),(1306,138555177107668),(1307,576478346570055702),(1308,932353984919879819),(1309,129207314784410),(1310,1058466322915647686),(1311,16712106153),(1312,819734300642762767),(1314,1504253408134668358),(1315,70376529608786),(1316,127008023134415),(1317,4722848418613416312911),(1318,563003285842837578),(1319,2028466290842674116885172300431366),(1320,127007620407462),(1321,16980541613),(1322,1053962723422486732),(1323,1441220603993653277),(1324,1080987619922919581),(1325,1121528813870252208),(1326,132502963167313),(1327,66524144861216),(1328,104576695564619044209549341),(1329,564565645462391544464620978314),(1330,1121528813870252205),(1331,12765709902292852490266),(1332,900821639964467334),(1333,1427391989379158926764499569762725529062228000),(1334,1139539913509396685),(1335,1139539913509298381),(1336,544988887132012576),(1337,1139544862251368652),(1338,544988887400448032),(1339,927825091356794911),(1340,15089999657227509891106),(1341,1121530463809020113),(1342,1950127361886519325),(1343,70371965747238),(1344,14430126215),(1345,1121530463204597913),(1346,1058466322915647623),(1347,932356186828890247),(1348,1058470170803519626),(1349,74960116142588953004081182),(1350,1035946125889749192),(1351,8486466158589753508040),(1352,16617114724944771795730637837180223498),(1354,136904701657257),(1355,8560329705974331457736),(1356,1040455772629557383),(1357,136905574195431),(1358,936862535235461255),(1359,1121528814205984976),(1360,891425031574011810672575840326),(1361,8707921672962785788108),(1362,10551893412126692425745),(1363,9335169526511544582330),(1364,123708950945937),(1365,4722803382066446860314),(1366,14698102867),(1367,576491540709556241),(1368,4722722284834474082321),(1369,85771571437601),(1370,576504185160458262),(1371,7637672709877644050571),(1372,102266662387880),(1374,1139531116543705242),(1375,139104597008541),(1376,9298240006267967471818),(1377,12323393359143632035854),(1378,12322861933837510909966),(1379,16617195862012337906097615151594356742),(1380,2028466291749552967052931537059858),(1381,1666468766894800978),(1382,203426094669906),(1383,297137347420983308888509530152),(1384,76473450479738995181469900),(1385,1013423726149181585),(1386,517250467903347457704092858406200857395266),(1387,129207314800794),(1388,120410080764063),(1389,114363101405199),(1390,2068998919981883390543564107759622),(1392,86446276168209071780134943),(1393,14698496027),(1394,14697455643),(1397,76171182131347190535807180),(1398,75264524642109967228846280),(1399,14429085719),(1400,12765709898993713274909),(1401,139104395690157),(1402,8486488680436583743688),(1403,901329760961706433388141428779),(1404,931039717589282765552942252104),(1406,118211594150041),(1407,1441205211099496473),(1408,119861197570246),(1409,139104932503705),(1410,1085494518957662409),(1411,14430126103),(1412,10552375358859539374102),(1413,118210788843673),(1414,127008022667399),(1415,9335137999114055860430),(1416,7600896298269918093334),(1417,86445796998760748584001558),(1419,168229104672791),(1420,111838108835818465202454612),(1421,1085496717980950733),(1422,62871706699349633019265160),(1423,14429634631),(1424,1630361895557636173),(1425,13318999609771288756258),(1426,129207314407563),(1427,129207314636939),(1428,8523413693231168536710),(1429,127008022642823),(1430,188030850195478),(1431,1855553418979311648),(1433,132506453811412),(1434,7859263322892843270280),(1435,9298244509318174744777),(1436,203426094538802),(1437,14698102859),(1438,16175112400),(1439,139104865886413),(1440,8634062632476437233868),(1441,1441255797023572000),(1442,136904768422005),(1443,127008022716551),(1445,136905372827817),(1446,1044962122311057576),(1447,1121523866068074649),(1448,16712106041),(1449,136905372786914),(1450,1540278906014392339),(1451,1085496717980852429),(1452,1085492868750647441),(1453,127008022913159),(1454,138555177181385),(1455,1008926175781945437),(1456,1139547610493149365),(1457,139103993028781),(1458,139104597008565),(1460,123705595469969),(1461,1288072926284996630),(1462,1612416766616059942),(1463,13208990287230585585702),(1466,1139547611097555113),(1467,1044962121572728967),(1468,1932092624492609558),(1469,120410483581067),(1470,76473450479742294387597524),(1471,136905573720217),(1473,9187564043226314367183),(1474,120410886234317),(1475,711652309847171095),(1476,136903493353653),(1477,1139547611030405333),(1478,1058459725174284427),(1479,9187564041576040202424),(1480,1103511116020621519),(1481,9335174027361922941128),(1482,1666400588180938805),(1483,119861197529289),(1484,10551929453568162258958),(1485,109415461452963107158966287),(1486,1612398074985767010),(1487,1058460275534192779),(1488,1121528812326559913),(1489,123157517180982),(1490,163424407602926079720237907974),(1491,7261726632732959085979889155498082),(1492,136905372811495),(1493,1044962121035997319),(1494,1040449725315235974),(1495,1008893188419747873),(1496,136904768299161),(1497,1540281106246066198),(1498,5903674262249538740366),(1499,1612347497450889254),(1500,1026944424327372960),(1502,9335174029561348849864),(1504,139104932528309),(1506,111611974123661),(1507,116009685147786),(1508,118211392749703),(1509,57128644878783260614418486),(1510,6715331001493094449206),(1511,8043600130098720235574),(1512,1116992771535577142),(1513,1441220608355901472),(1514,1747451634491203618),(1515,122407096840658888262115334),(1516,1639378441399312428),(1517,1819509228529131554),(1518,819754099772031030),(1519,139104060137629),(1520,129206643695786),(1521,14698496147),(1522,139104596959389),(1523,28723388447),(1524,846764701413171340),(1525,16979992749),(1526,7637771781922016583734),(1527,9187564045425672847533),(1528,10551947455322220896270),(1529,968388282986668167),(1530,1040455773166624934),(1531,11031603344631304355874),(1532,118210788909194),(1533,126458870636646),(1534,124808462950539),(1536,129207784546474),(1537,86871082917903),(1538,113260302041103),(1539,4722848424660461805623),(1540,1085496717980573866),(1541,13208337187767973437495),(1542,810742502202261534),(1543,1288077327485624345),(1544,9150287705671201398812),(1545,9150566928848098377817),(1546,981886983817388059),(1547,1139543212648366256),(1548,12322906976431257542726),(1549,69823399119559065517736070),(1550,1035927977034801206),(1551,1026944424327389329),(1552,120410080518283),(1553,1008923428546789520),(1554,932325396946477086),(1555,1085494518957547689),(1556,8892141388778314014750),(1557,7416311777694326096017),(1558,4722848418062922276878),(1559,8080619762471717273746),(1561,1139547610761617589),(1562,139104932921525),(1564,5132066197616471864644185084903568),(1565,9335174030106943537182),(1566,139104596992181),(1568,16980582581),(1569,139104932954293),(1570,128657893892202),(1571,8892294512816187121750),(1572,120410617634973),(1574,9298140884736309698590),(1575,118210789040295),(1576,1058466322915647630),(1577,1116994972370542679),(1578,1008923974476701785),(1579,1117015867252736089),(1580,716156463526002742),(1582,9298212923638247186507),(1583,134704805863570),(1584,318538525087338821254070603741081563889698),(1585,1085491219281461263),(1586,9298280541963685331113),(1587,2040037),(1588,1499166),(1589,1085494518219350199),(1590,927841589400092687),(1591,316942876781625930255452856349),(1592,9335156008563756302517),(1593,986403780941152395),(1594,1116991675178483832),(1595,129665559276916373820473366),(1596,1135024761962668118),(1597,13355924648408021327914),(1598,126457193234599),(1599,6715326496793754263686),(1600,1666395640378908759),(1601,124806650757288),(1602,1026919682631073959),(1603,138554908500148),(1604,16107184206),(1605,123615100178952994481725446),(1607,139100905865373),(1608,1139547059395199156),(1609,7932924197298468274200),(1610,8486430102296889712670),(1611,4722776353871411855374),(1612,15101198369),(1613,1053941280395296874),(1614,1026919682631098536),(1615,927840490828922958),(1616,1035941176207327271),(1617,9187564043226314096808),(1618,963853886832238615),(1619,8892393616199325646977),(1620,67707889381477186628796509),(1621,1008905284121591904),(1623,1121498574146134162),(1624,86445058993852977741291542),(1625,963872585443115031),(1626,963870386016215063),(1627,1292580927314640918),(1628,810742502202146832),(1629,1035926881885814886),(1630,1630414672786972714),(1631,1117019163639873575),(1632,1085495067438088337),(1633,12322888959833657655327),(1634,11437373169657520111647),(1635,411077715929231053555777610326019267510278),(1636,1540281106178818070),(1637,968367938397724810),(1638,134705208270977),(1640,1008919572671356943),(1642,15100797081),(1643,1441218404903288849),(1644,131953811923116),(1646,12322888959833724805134),(1647,1711436585126035516),(1648,963857191340261391),(1649,122408351372412926619615298),(1650,68917073739273562312286415),(1651,11143175551486863441958),(1652,123315045737123898500644930),(1653,64685279891689469574357078),(1654,7896048723000072126550),(1655,1058466322848374941),(1656,9335016375533689962582),(1657,114363102445583),(1658,1914089222441812010),(1659,129207314800787),(1660,596758131924656327539518218446),(1661,123314123327853821684154434),(1662,64684172933940255078326358),(1663,1085496717511073962),(1664,1843233),(1665,117653515804703),(1666,117570471175457090184601610),(1667,9335137998015349260457),(1668,15100780697),(1669,139104396075125),(1670,136905372786805),(1671,1612416773058781222),(1672,108816532174561988472799270),(1673,132506251944081),(1674,767614100285683726121861111835),(1676,76473745672688417816322255),(1677,67133518578305132504567109716080394274),(1678,1292583676697788442),(1679,14942159955973921456143),(1680,1139543212648169648),(1681,1139539912703836246),(1682,15100797085),(1683,10551893412126692392977),(1684,1085495068646301872),(1687,6752197464743073595478),(1688,1085494517279621265),(1689,6936791011218813042841),(1690,6936682921528952758411),(1691,6936754980772325302417),(1693,139104932561077),(1694,16712007737),(1695,123323642009937538569273382),(1696,59485386955573298366970991795922845730),(1697,123709018022033),(1699,15101190289),(1700,9335174030111239078113),(1701,1288047087694561297),(1702,15100747921),(1703,1116992773615460380),(1704,9298276025712023183453),(1705,34712057819312087065533747433496539737798016901154),(1706,262473514573408822846990909467),(1707,127558852329543),(1708,1085494517682217105),(1709,222849155601896803509655912454),(1711,9187527987488173162550),(1712,1135044011470151891),(1713,5903665253400882323595),(1714,11806492698165737947153),(1715,1825612478803387970104063732891663),(1716,75264524660127115389788336),(1717,1121528813870096557),(1718,122407096840658888262115343),(1720,1121528812259319953),(1721,8412670170694258139277),(1722,65889777709046191922167814),(1724,936862535235281035),(1725,76171514199766513923932342),(1726,14462706763836066160646),(1727,9335169526509195460789),(1728,1116992772810154000),(1729,96723215973965199523151904),(1730,9335137998015349203089),(1731,9298140877039728304144),(1732,1504246261309030431),(1733,1080983767805583387),(1734,1342130966025822235),(1735,123159664664662),(1736,106390194929469433955590176),(1738,8855486620552029077654),(1739,136905372786872),(1740,8043744286519219970071),(1741,17678365996683880259305353872605144617234569127132264407351302),(1742,963857191877664907),(1743,5903611203607747166289),(1744,6936754982421794078865),(1745,2535548817784198423396314847182882),(1746,8707655931444491026493),(1747,7563885732483294199953),(1748,9334831712004035788945),(1749,55617266144289887205113992),(1750,9334867740801054752921),(1751,10589007612393806233632),(1752,13872496536165609562167),(1753,64684505060910222651138134),(1754,1117005969499996217),(1755,9150404814659709632569),(1756,7859141725703172726920),(1757,810742502202245148),(1758,9150269686874108518416),(1759,7859159740101682208908),(1760,131953476337832),(1761,71635238106271946609098888),(1762,1121528813870047385),(1763,1049464069583937707),(1764,1612347497450889271),(1765,113262181203983),(1766,963849490866495503),(1767,9298167937122211668057),(1768,86871619936289),(1769,981883686357368922),(1770,9150269673679834308631),(1771,576477796478664718),(1772,3121280),(1773,5903674262249404506251),(1775,1860035030454779926),(1776,1103508916930273487),(1777,576511335945920538),(1778,8634116676221385752710),(1779,8670987639219748421766),(1780,963872585040011353),(1781,1117010367815549017),(1782,981886983818158173),(1783,1008923976758403161),(1784,114855996481561209949069372),(1785,74961665921321318558793817),(1786,1117024664017354841),(1787,1117015867253014617),(1788,120410953146515),(1789,102264782725153),(1790,1932094273827299398),(1792,1558295504688332826),(1793,1966263),(1794,9335137963375833579550),(1795,7748470262960195641433),(1796,1117021358502240355),(1797,9335174015263536644182),(1799,56825306493165181198278796),(1802,1035914782559707169),(1803,5829828728713110102049),(1804,1010189298781447905145468289090),(1805,24830951459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa1c4c8841d194d 0x176432a89fd06ae 0x2fec24783890ab6 0x116c1248593079a) (w 0x19c280896907b6 0x135a124c2f704ae 0xd5c2ed8655050e 0x1404124859d16c2)) (q (w 0x363c17b825700ce 0xf6421942498a0e 0x53c26285050716 0x1bec0cd819901da) (w 0x10763af875b122e 0xbdc5298a3f06ad 0x155c4998c4489af 0x17f42aa8b5317f6))) (q (q (w 0x149e12b806705ee 0x194c31b82d909ad 0x155c62244d785ee 0x2d4c1ab8bfb16ea) (w 0x95c03382f70692 0x2bbc30045358aaa 0x11ec4fd89ac8acb 0x14d41ab85fd064e)) (q (w 0x1074124894b0692 0x18141ed80f31276 0x141c6c784d70c2a 0x3112124c25705ee) (w 0x156c2c1847b1442 0x365c2ce83cd17f6 0x25a4033845b0c76 0xf6c079893b083a)))) (q (q (q (w 0x141c6c784d70c0a 0x149a29ac25705ee 0x2c3c1c4847b0256 0x18c412486550bb2) (w 0x135c30286130a6a 0x116c2838d8f083a 0x25a41ed825700ce 0x4ae079893b05ee)) (q (w 0x92649d81bd1279 0x2f9220ec59f1761 0x92420e8357199a 0x19c0958537127e) (w 0x3f417b825701e6 0x95c03382f712d2 0x27d437d853081fb 0x2e6422286130d36))) (q (q (w 0x226c42785491666 0x3f41ed8bfb1156 0x83461d85010422 0x95c03382f701e6) (w 0x15340f487d68257 0x366429c8ba302aa 0xf6c0cd8b990332 0x83461d850101fa)) (q (w 0x95c03382f701e6 0x253c1ef8c4489af 0x10cc22285491262 0x135c34d86fb19ba) (w 0x3f41ed82f70726 0x135e12b80670b3e 0x153430984711871 0x363c42e8b330a92))))) (q (q (q (q (w 0x167c10880f305ee 0x1562283c25700ce 0x4aa293ca9516ea 0x95c293850709ae) (w 0x10ca095c2f700ce 0x3dc1ef819b1316 0xe2c4a78ba3188a 0xc9c5808b33127a)) (q (w 0x2dd451f863b0c26 0x84407e83db0256 0x3cc1068c3b0a02 0xbdc12b80670b3e) (w 0x19c20e82488257 0x1534095825701e6 0xd5a095c12b0362 0x14dc124893f1606))) (q (q (w 0x3cc03382f71a02 0x792124c12b04ae 0x95c03382f7127e 0x67c17b44d78256) (w 0xe34546419f84ae 0xf7c2ab87331b1e 0x176c2ad83d1188a 0x164c5fd819f06ae)) (q (w 0x116c17b85890b3a 0x4ac1ed825700ce 0x26820cfc0fd129e 0x2c046c743578cce) (w 0x241c1c584fb090a 0x66434b8719129e 0xf6c07e84d706ae 0xd5e079893b0492)))) (q (q (q (w 0xf641ef89af1889 0xbdc319861306ae 0x67c07e894f04ae 0x4ac12b82f703ca) (w 0x7962ed8d48833f 0x95c0cf82f7042a 0x30d464d435780ce 0x35221c6c5cd0bce)) (q (w 0xe362a4838d12d2 0x67c3098a7b0a91 0x11b417b806704ae 0x2b2a1e8c067033e) (w 0x10cc2c486f70eae 0xf7c2ab83930e66 0x30cc433446d890a 0x248c23e44d79976))) (q (q (w 0xd5c26b847d9536 0x95c0cf83d10256 0x10ba26bc2f700ce 0x1a6c37d8549088a) (w 0x2a32280c3df0332 0x11f42a48e0b08d6 0xe341e884d708da 0x67c22d812b06ae)) (q (w 0xbdc12b83db00ce 0x36ec61987d888db 0x195c235832089af 0x135c647854908da) (w 0xf4423e850102aa 0xbdc1ab8c3b071a 0x3f41ed80f308b6 0x95c0cf82490256)))))) (q (q (q (q (q (w 0xb644c340f380ce 0x67c12b86150ca6 0x374a124c2f700ce 0x3cc454824903ca) (w 0x95c07e812b033e 0x3522033c2f700ce 0x14cc33082f7110e 0x29ec0338c8908b6)) (q (w 0x14cc2a48b330c26 0x3224330845b110e 0x1952033c2f700ce 0x149c64f85db1ad6) (w 0x20a2079ca9b0c2a 0x2c00385d90b32 0x299454f8c83001a 0x15bc30a80f313be))) (q (q (w 0x3ce54d89230a4e 0xdb470b835d0d6d 0x19c4dd89030da6 0x2cba07ec2ff054a) (w 0x3f4655412b9206 0x3400580071416 0x18cc2ed8ba10c2a 0x2cf42f985ed0c76)) (q (w 0x15dc3c885ac81fb 0x1e04513876d0e82 0x173464d8cbb0aae 0x162403385c30bb6) (w 0x2ae20cfc0fd0b3e 0x15e41128d5f06b6 0x162403387810eda 0x32ec4f587670aae)))) (q (q (q (w 0x340058007193a 0x3f42cf8b3d1906 0x79603a819881fb 0x67c07e84a30ca9) (w 0x1b4a07ec0f31882 0x9261b4819f9206 0x13344ef425780ce 0x268451b42f78caa)) (q (w 0x32c442f43219212 0x3ec2b78d1886af 0x74c41640fb81fa 0x16ec20b8aa2871b) (w 0x3ec1ad885a87a3 0xd245a58c9e87b7 0x216c587845b8caa 0x1814523847b0c2a))) (q (q (w 0x3182235c0fb00ce 0xe241ee82390776 0x17642d685af193e 0x120422d85c30bb6) (w 0x2064442846b1102 0x16a45138741110e 0x291c309861510b6 0x26dc30285ff0576)) (q (w 0xf6c42180670f02 0x32842bc43bb81f6 0x22241dd86330b12 0x3cc1ed87810eda) (w 0x22242ab806701f6 0x222a1ddc0f301f6 0xf6e07d83bb13ea 0x2d6415281bf0ef5))))) (q (q (q (q (w 0x167c4cb8c1716fa 0x195419a8281193e 0x27ac1ed86150c26 0x222c2e68067110e) (w 0x3cc2ad80fb0776 0x2a5c1e5857e81e7 0x136407c84b88777 0xf7638784bc87b7)) (q (w 0x289a22dc1b70fb5 0x7ec2d9446b8d56 0x10ac25e446d83ee 0x1fea0cec4fb033a) (w 0x118c2f8447d86ba 0x1336155877a8903 0x66226bc0671369 0x2172283c7fb19c2))) (q (q (w 0x14c6681847d88fa 0x150a299ca310cb5 0x19c48d45358a1a 0x65c2c1c67f0adf) (w 0x1fec29880ed0bbf 0x33ea2f0c14f0196 0x136c270854514f2 0x143453383691142)) (q (w 0x225417f83270a6a 0x1b4c391854d0296 0x225c34b86950e32 0x53c2988873103a) (w 0xdc11c816f1126 0x19c2f0885d19da 0xcec68f82048bcf 0x207444b836917a6)))) (q (q (q (w 0x67c080853110e6 0x211417f83271142 0x1fec0cc81970472 0x179c0a58531029e) (w 0x33b401b80cb00ce 0x32422f3c85d0bc2 0xcbc193814501c6 0x17846768037041e)) (q (w 0x52c42e85e71146 0x217467680370bc2 0x60c6e1881e806f 0x3b40a285e181c2) (w 0x14c40cc819700e2 0xaa41b645e7829e 0x102c3758a79060a 0x14d42a284a10786))) (q (q (w 0x143427c84f70c9a 0x60c01281448c03 0x18c601a80bb0172 0x38c32bcb59113d) (w 0xb7467e46619132 0x194c330814d031e 0x199e01a82a50c62 0x52c0a680250bc1)) (q (w 0x228c333836d05fe 0x25dc36987230c02 0x179c34b86950e32 0x21cc40e88970b86) (w 0x224c0a787fb0a62 0x2114065832f02de 0x21746768035006e 0xde0338b69112a))))))) (q (q (q (q (q (q (w 0x3b40128d9f0a5d 0x15140388d9e8bc3 0x1b6c34a87290332 0x52c17f836d0da6) (w 0x1954451850d0bc2 0x224c0a785310306 0x1786676803502de 0x3b41b688eb032d)) (q (w 0x17840a6814505fe 0x33b401a814f0a62 0x2174065832f0ff6 0xdc0338b69112a) (w 0x179e32b80ba8bc3 0xd444c80e30306 0x228a300c2a519da 0x1114297850d0caa))) (q (q (w 0x18040a2863101da 0x19c01b85e1054a 0x224c0a787fb0a62 0xd4065832f02de) (w 0x2da444a885d19da 0xcbe1a38db2806f 0xda2297c1e7006d 0x1a5436985e193da)) (q (w 0x51417f80ed0336 0x1fec0338531029a 0x9342f3460180e2 0x4dc103814b00c6) (w 0x180406e80e31132 0x179e0f380390a5e 0x195c05d83d71ae5 0xa40a5824d04aa)))) (q (q (q (w 0x180407185e7004a 0x14bc01c81e71132 0x179e2cb85f28053 0x180603584690175) (w 0x2daa318c0dd030d 0x1cb448b814501da 0x118c47f80e310fe 0x311c05c844516b2)) (q (w 0x79c2988899113e 0xe41078b69112a 0x386232bc0290ff6 0x11c0628d5b0cea) (w 0xbc417985450032 0x1b0c394819b032e 0x178436986db0d2a 0x2e427084db088a))) (q (q (w 0xc9c12680ed1142 0x225c0a6814505fe 0x21142988873103a 0x2da444a81e702fe) (w 0x1fec29780670072 0x1984193c6570052 0xe2401683d68a5f 0x18c035814b040e)) (q (w 0x2e4059824d04a2 0xc9c07180dd0a5e 0xe40f388990052 0xcbc6d040298196) (w 0x79c01b885d0052 0x2e4699881e8173 0xdc42e8029065e 0x35c105402983ce))))) (q (q (q (q (w 0x2e601487be806f 0x35e1078213056d 0xc9e31984e30c75 0xbd2197c7450cb5) (w 0x11846a143d7857e 0x1f7418380b889c7 0x211429888ed0256 0x14e418388f28173)) (q (w 0x1fec42285310f7e 0x36606c82c48a5f 0x243a2f0c23f0d41 0x195e31086b91206) (w 0x246a330c2e71a21 0xb40a446678dfa 0x10d429784ad076a 0x161420b8ce10712))) (q (q (w 0x24c41528c4714a2 0x341c123824f049a 0x27d444c820f0b2e 0x2d8c2ac424f913e) (w 0x207c1a28654886b 0x10d62ac85cd086a 0x1616152858911f1 0xd74033824f0869)) (q (w 0x173442e855b0b7e 0x17b2127c89f0ab2 0x348a21ac5f10b0a 0x15622c2c85d065a) (w 0xd14691469792fe 0x93a34dc85d103e 0x141a127c5590b0a 0x31e44de4585829e)))) (q (q (q (w 0x1a8645185310612 0x22846ec8d0d0c91 0x228c2ad85c30d42 0x365a350c33500ce) (w 0x35ac62386ab9376 0x922361c8a10792 0x1a8436186c78612 0x19c2ad8531066a)) (q (w 0x13bc0228d5a8d43 0x141c2fe809d0a8a 0x1a2439481070202 0x1b6c55786950eaa) (w 0x1fec67086d30db2 0x1e6c06582ab19ae 0x225447e8c550052 0x15542988873103a))) (q (q (w 0x31e4422830900ce 0x1e6a022c7dd049e 0x2762988471105a 0x27444a89bf0089) (w 0x228c44f8531088a 0x31e4422830900ce 0xa9452f4045849e 0x10d42e8881f0bce)) (q (w 0x14c41848c79008a 0x93c03385590ab6 0x1612277c845113e 0x14c442e833306ba) (w 0x16dc4dd83c88d13 0x17fc15c868904c6 0x135c36986950eaa 0x15642aa85310f36)))))) (q (q (q (q (q (w 0x365c42e88450d42 0x156c12784ef1142 0x11ec67544d7913e 0x274523877f112a) (w 0xf2452d85c30b6a 0x156c2aa84d7188e 0x93c03388a30ab2 0x343427788a1113e)) (q (w 0x13bc4508d9705fe 0x14ba04ec55b113e 0x18ec192835d19c2 0x21742ad889f0b26) (w 0x1e6c155809d00ce 0x17cc4e686d689af 0x1ae463c804519ae 0x1e6c15a84d71142))) (q (q (w 0x93c44f88450a62 0x274109820f00ce 0x19c2c4865689af 0x17cc15280b889df) (w 0x228463c804509de 0x19c12788a3113e 0xb7454d404589ae 0x114127c5930c76)) (q (w 0x11644f855b013a 0xc1c26e8a7915fd 0x147c3ee80290f7e 0x21cc40e88970a36) (w 0x2d0c31b409d908a 0x146226bc6130ca6 0xda401487dd0a3a 0x228435c8c570a5a)))) (q (q (q (w 0xa9c04e88a309ae 0x21cc40e88970552 0x225444c8b590a62 0x2282014c89f08e2) (w 0x2e452f88a309ae 0x1c8c36988450052 0x242444c8b591206 0x227c23888951216)) (q (w 0x1612014c4450a62 0x276298850515b2 0xf3c15187591135 0x22742e08cf904b2) (w 0x1e404e889307be 0x135e1ec887f0f36 0xaac6b2894d0029 0x10341df86eb0d0a))) (q (q (w 0x2254484890b094e 0x10bc218838b09ae 0x1bf4014879b00f2 0x1a1c3918681122e) (w 0x240c354891b0da6 0x21cc44b885d10fe 0x11444f88450a62 0x335c4504015888a)) (q (w 0x228c3ee834b05ee 0x2264298850d0a1e 0x117c44a84630f36 0x53c0ba85068053) (w 0x1ae441641758a62 0x109444f853101f6 0x14c419a84cc85ef 0xa0c1628688894f))))) (q (q (q (q (w 0x129c0c68bc50426 0x124c255851f0fba 0x5d417b85031146 0x245c0148893013a) (w 0x240c35489090da6 0x1114422853110ba 0x118c3cd889913be 0x227c00a845f112a)) (q (w 0x98c128869a802b 0x21744f58d211262 0xa7a014c045113e 0x31e432b409d9b9a) (w 0x1efc01a803082eb 0xbbc17a830701da 0x272405e82bf126e 0x1e415482a70f36))) (q (q (w 0x15e4038807f010a 0xecc11982c9053a 0x167440f8225079e 0x22842cf898f0b26) (w 0x227c422858902ea 0x1cd435486cb0d02 0x272018c87f0cb6 0x17cc152809d8172)) (q (w 0x96413382630062 0xa4451889f10ba 0x5443f86a90d02 0x39430b84ae8467) (w 0x167405b881f0712 0x228424e80b50b3e 0x244f383ff00a6 0x162401881750006)))) (q (q (q (w 0xa9415585f30f36 0xa44518899013a 0x5443f86a90d02 0x30042e0889f1812) (w 0xbba018c0450466 0x1dfc32685f706c6 0x2f6c21786e90822 0x1b2c4818773052e)) (q (w 0x27648d86fd0d52 0x27405c8dcd12e1 0x15ec2bc849f071e 0x207c11283890592) (w 0x22842cf898f0b3a 0x207444b858902ea 0x227c44c884510e6 0x276451865b0e6a))) (q (q (w 0x1e6c03c801d08f9 0x3962f982a50172 0x207444b8031013a 0xa4451853110e6) (w 0x302400a887f0d52 0x17041ec8c01113e 0x11411985bd0b86 0x30cc2f4863c8053)) (q (w 0x263c2c040318c2a 0xa844b8821b1136 0xc4623879b00f2 0x297c09588a105fe) (w 0x1a0444f8531054a 0x186432940318d52 0xe2404ec34500f3 0x226c2f38595103e)))))))) (q (q (q (q (q (q (q (w 0x16242ec85db1b92 0x217401885f30be2 0x11444f8899108a 0x196c39a889d002a) (w 0x2282018c87f0052 0x16240ba8dc9131e 0x39432d8735108a 0x227435480311146)) (q (w 0x207444b887f0052 0x5444f853110e6 0x83c30f87988053 0x297c05c88a1056a) (w 0x17b414588450a62 0x5444f85f3054a 0x227c4ff83851146 0x2282018c5a9002a))) (q (q (w 0x14c40188a5f01fa 0xa940148425108a 0xc600a889f0be6 0x2d3c67082eb1239) (w 0x1efc35780cb19ce 0xce418383050ce2 0x1dec09580b90676 0x2114298881d112e)) (q (w 0x228c02285f3054a 0x1aa4340889f1262 0xc600a8031113a 0x14c40188a5f1141) (w 0x227c2f982a5108a 0x33c43284031802a 0x14c421a860518f2 0x176c04e881e8173)))) (q (q (q (w 0x217435c80b902ea 0x22842cb8589002a 0x27644f80310b26 0x1ae405c85d902e9) (w 0x164c450809d0712 0x226442e85970b2a 0xc42c48015113e 0x37243b68780813b)) (q (w 0x21dc4f540b9913a 0x33cc4b840cb9a42 0x24422040e5908a 0xf3c6c6819881fb) (w 0x2f5c08081968467 0x1fec11980811a3e 0x2f6c5ea86af01fa 0x1e6c2e8881f0592))) (q (q (w 0xa9415582a70be2 0x5d4450859f01ca 0x14c4439881d112e 0x28f444989170b52) (w 0x196c39a857b0716 0x1aa434080cb0052 0x89401885890172 0x5404e889b108a)) (q (w 0x56033889f008a 0x57a014c3df0a65 0xf642174031818a 0x132426786ea808b) (w 0x197c28f8908813b 0x32e033877a8173 0xe4c072cb791235 0x5d6303877e82bf))))) (q (q (q (q (w 0x289a0abc34502ad 0xcbc2d9423380ce 0x12ec6cc87fc8507 0xc24436428b8a56) (w 0xbde033812a853f 0x1dd2197c1b70fd5 0x66c40443b3866a 0xa042de4435922e)) (q (w 0x2e444fa447d8caa 0xfe402d44a793be 0x12be20b8b1c80b7 0x30aa067c0cf12f9) (w 0x296423944cd83ce 0x3484128893088e7 0x13be08e8d2e89af 0x612283c2a51a0d))) (q (q (w 0x21c219451d82ce 0x14be0e08d4a8a57 0x37443e181bd0ffd 0x161626987888a67) (w 0x1e044b58aad0971 0x17a61c98cc88b2b 0x18da2fbcb8b12c5 0xfdc2df461998be)) (q (w 0x18f662687fe87ef 0x14dc492816b1ac5 0xb5c45a464d8362 0x2fd45fe8a1685af) (w 0xc03280408ca3 0x1c4480819a80cb 0x110c20b84408caf 0x8d463e8a9c8d0b)))) (q (q (q (w 0x1d46de8ce0846b 0x1a2653b87f88d0f 0x151a34dc4d10a85 0x123c28146a189a2) (w 0x1b0e2478a548d73 0xa12364c08f1405 0x35e44ca42858ada 0x44e08e81128daf)) (q (w 0x376a36cc2631811 0x197c29a46db83ba 0x15e33180568a6b 0xe42370c99918e5) (w 0x83403243918cca 0x1bde59e8a1e80cb 0x37a37cc1911625 0x158c2f040df8cc6))) (q (q (w 0x1a1e0c886868bc3 0x19e236bc0030dad 0xe0401e46798cba 0x1cce2ec8654807b) (w 0xa2a063c373018d 0xdcc23f428b8962 0x11ce1c0847286e7 0x354a23fc6651071)) (q (w 0x197c6cd436386c6 0x197e033836a8963 0x5d202bc62100ad 0x11bc01e41758cba) (w 0x11be1c28472807b 0x2e62239c66318dd 0x320a332cd5b008e 0x1fca39bc349068a)))))) (q (q (q (q (q (w 0xa9c2f047438612 0xeac0018bf88eab 0x2cca3acc17117ea 0x1444374475b891e) (w 0x105c20045118a26 0x105e02a89f88803 0x17b23afcdfb10c1 0x173c1e885f11b8e)) (q (w 0xa340c443d19802 0x1ee418b886c851b 0x1dfe18689048ecf 0x24223c8cc150331) (w 0x317445847998c7a 0x70c22589088f37 0x1f763a1880a8f7f 0x238a14fc29f107d))) (q (q (w 0x2b4240ec8530612 0x19fc0cc481f87a2 0x16b43a3842e9053 0x20e66d781988e8f) (w 0x1ffa3ccc7990ffd 0x21c446484599a2 0x21ba43fc80910ef 0x12da449c7d9067a)) (q (w 0x1ac0c548958726 0xfa620583e89133 0x22862dd82850b81 0x2492451c3fb1841) (w 0x7343cf48d386be 0x512474cab30fc2 0x1dea47cc03503c2 0x1124674477b9422)))) (q (q (q (w 0x324a2a1c5430a8e 0x105429248fd8252 0x147606e851c8a4b 0x154460f847108dd) (w 0x23fe19e877488df 0x237a2a7c54f0141 0x512480c85113d2 0x65a16dc14b05b6)) (q (w 0xc1c3e049079a3a 0x24760e08792921f 0x72499c0d30939 0x19c50887a90382) (w 0x21ee41988c910f6 0x1fa640481b70fd1 0x136640584d90f61 0x24ee4898c1b12b1))) (q (q (w 0x16b249ec2dd1879 0x15e2205c40b0826 0x11f211dc2430476 0x2c6c1e844138baa) (w 0x1ebc0e887c287a3 0x75c0e487e088fb 0x155c433447d88fa 0x307442847e190d2)) (q (w 0x253e268890a9297 0x16424bec0670d51 0x1bf421949858e7e 0x348426b82b49313) (w 0x135e26382f2856b 0x28424c5c6b304bd 0x28124c6c46108be 0x704404498f87b2))))) (q (q (q (q (w 0x24743f949918f52 0x7046848788923b 0x45c0d74993837a 0xb7c0c54997811a) (w 0x3a6004806301d2 0x724ccc5891739 0x1f924d6c2ab00ea 0x225a4dec8db067a)) (q (w 0x159c2b088a71902 0x1ea403a8808912f 0x246c4858c76937f 0x236435088b6939b) (w 0x6f440546a19136 0x71445d489b8f9e 0xa9453f49e79012 0x26b435449e984b2))) (q (q (w 0xbf40028cae93db 0x27c61ad8323023a 0x27bc31b84ad0711 0x1a1463381498292) (w 0x9c191811d046a 0x84017822b045e 0x28dc3fa49f193e2 0x53c44981651966)) (q (w 0x12ec07c8c6893fb 0x2eaa07cc4410716 0x1c3c25c49ff8b26 0x111438780f8940b) (w 0x1c4033890b17ce 0x37a465987f50336 0xd6c42e87b910c2 0xd7c29940f993e2)))) (q (q (q (w 0x27fe4ff8e02943f 0x8411a86850291 0xbf4013822b005e 0xc8c4d5811d13fe) (w 0x1419186371352 0x30540f58b088043 0x19c2b78a370cfe 0x52621280fa804f)) (q (w 0x8465980270fe9 0x864f9835f1a02 0x1e8c17f81c106d9 0x1522013c9ab1006) (w 0x7a44fe422b931a 0x6c4617850306d6 0x17dc2a685210952 0xd7c03380270712))) (q (q (w 0x844ff88350456 0x351c00289f306b6 0x19c0cf854908b2 0x944eb40219416) (w 0x246c33f80f8804f 0x844f88a1f00ce 0x3692010c9f306be 0x3e61b68369054a)) (q (w 0x5120cfc31b1b55 0x1a4059891501c6 0x8ac18f80068457 0xd7c29b82d7033e) (w 0x6c4469808f006a 0x1b40c5408f823a 0x23e0478a1e80db 0x67e3298a5306a1))))))) (q (q (q (q (q (q (w 0xfe450b805515ad 0x12a41f885a08457 0x8d64d584c1171e 0x14dc2308c990a6d) (w 0x6dc3a8431b8142 0x26c4312852886a3 0x17442df42498492 0x116623d89d887e3)) (q (w 0x14a60b18089035d 0x16fe6428c830359 0x2a322fbc59f0de9 0x77429440f181e2) (w 0x18964a484f48a53 0x2e6a02dc05b03a9 0x75632d869f0e8a 0x1baa37ac34915e5))) (q (q (w 0x26c448585090892 0x246c3948d9109ba 0xaa4189812a8ea3 0xc5c27289388257) (w 0x30c27d431383ae 0x246c38e8159146e 0xad4251861a862f 0x2fc0ad8012856b)) (q (w 0x66404f82d30676 0x25dc4da836b0336 0x1c9436e89170d16 0xaac28685450e5a) (w 0x189c567401380ea 0xbca04fc243078e 0x40c0ce42d3861a 0x12d4218419d890e)))) (q (q (q (w 0x128e53c86c6890f 0x26c2272c3c50bc1 0x81467186e909b6 0xe44156844f089a) (w 0xab648186d317a6 0x11361bf85d90ded 0x180a227cd6b06a5 0x19a437182bd0906)) (q (w 0x172c3a787490e96 0x6c13c823f057b 0xa8c53f83c10096 0x1cd43548681176e) (w 0x103c51387570cb6 0x65a241c5570506 0x7ac3c445cb8cca 0xdac15587888ccb))) (q (q (w 0x15342a481b108e2 0x77c4f687b086d7 0x1f143dd87b30362 0x1ebc15586648d17) (w 0x41c2c6833d198e 0x18ac1b580c1059a 0x1b2c3b4892b05e6 0x1aa448186dd0d02)) (q (w 0x19743e287bb0f66 0xd7426387b1044a 0x1f3c1ad87b70fa2 0x1f243e787d10c0e) (w 0x13c4217436b8f72 0x1ec403b8aa509e3 0x6c428a87af03be 0xf642dd87ca8ccb))))) (q (q (q (q (w 0x1c6433284f51496 0x196c51389170df6 0x11ec3e08a7b0d52 0x123c254855b0f12) (w 0x111423880f100ce 0x1f1c2a4854d1666 0x3c63de836b0fa2 0x3c21b5c1b114f9)) (q (w 0xeac49d40f19416 0x145447f466588be 0x1eba363c7cf0fa2 0x11c43c486c70d16) (w 0x1f3c3e8865d0a92 0x199e3338c188cbb 0x1de232ec65d0a99 0xdae28a836b067a))) (q (q (w 0x1ebc0ef8aaf0f61 0x1524238878906d6 0x19c076854d0fa2 0x358417f86050986) (w 0x3c432e8d971536 0x1b8406787b481e3 0xdae24784c31502 0x1f1c4e380f10f82)) (q (w 0x2cca078c54908ca 0x2f7c3dc465d8f8e 0x1d1c0aa85c30f5e 0x1f2c2ab83df0a02) (w 0x15340d887c115a2 0x1f2422283850ab6 0x11c43c487b100ee 0x197450587bd0a92)))) (q (q (q (w 0x123c24b450181e2 0x6c43d880770a02 0x282c3de84450a9a 0x19742a484710f12) (w 0x282c1c08af4892f 0xe0454645018cba 0xaf2363c65d1416 0x1241c885ad04ea)) (q (w 0x1d141c783970a26 0x292c61686dd136e 0x1aa43c0865b0cce 0x9d61ef85570506) (w 0xe3c28887630de1 0x199c5258275136e 0x155c363847b0f02 0x14043e08ad10f96))) (q (q (w 0x125c69287af00ce 0x1ef422284710f12 0xe1424f8a0b0a92 0x1ecc3e4855b0cba) (w 0x6c431f87c50f76 0x1eda13ac0f10a9a 0x3b4094821b09ae 0xe2c36584c50b0e)) (q (w 0x16a433385590d52 0x69430e412980ce 0x4a43e5803313ea 0x4a434581ee8253) (w 0x3c42a68b331246 0x9d433287bd0f8e 0xdaa04dc09b00ce 0x1f1c2a48b3308ca)))))) (q (q (q (q (q (w 0x111404d87c081e3 0x3c42a484710f12 0x2b0c693409b8f9a 0x142c4bc40f180ee) (w 0xd743af41298a12 0x7be3e181a59ba2 0x3f2074c0e90db5 0x9d648a83890742)) (q (w 0xaf63c980771085 0xdae4058a710ffd 0x26a1c8c6630a8d 0x117c21f409b81ee) (w 0x26e04d8ca4892f 0x15fc22085eb0b4d 0x21c414891a89af 0x9e4351450180ce))) (q (q (w 0x1e340de87888a13 0x74c0e087b08a23 0x7d435a45118a22 0x16b2289c1f703f2) (w 0x5640ce45eb8c86 0x190e564842e833b 0xdb232ecb6d0c75 0x19c1b3436d80ce)) (q (w 0x151e033854686cf 0x18ba316c0670c59 0x19c314462f80ce 0x18ae033862a8c53) (w 0x1922323c0670c8d 0x19c2a2464980ce 0x192e033864a8a8b 0x1a7a1b4c06706d1)))) (q (q (q (w 0x19c479466380ce 0x1a0e03386828ccf 0x2822345c0671361 0x19c3c1469f80ce) (w 0x1ad603387d48d53 0x2412363c0671205 0x19c57c46f180ce 0x1d1e03387808e33)) (q (w 0x20c232dc0670cb5 0x19c3c2474b80ce 0x1de60338a6a8ec7 0x24323c0c0671215) (w 0x19c523478380ce 0x1e8e03389088f0b 0x29fa3d7c067192d 0x19c54547b380ce))) (q (q (w 0x1f1603389708f77 0x2ad23e3c06715a9 0x19c55547d580ce 0x1c36033870c9007) (w 0x2ac2414c067155d 0x19c603483180ce 0x234e03389c2906b 0x16aa479c0671621)) (q (w 0x19c41645ab80ce 0xfe033803e905b 0x24ba1e7c067079d 0x19c6c848ff80ce) (w 0x76033801c9207 0xe32482c0671bc5 0x19c190438d80ce 0x24260338d828643))))) (q (q (q (q (w 0x12220afc06702bd 0x19c141448980ce 0xa603380288507 0x165234dc0670d35) (w 0x19c6eb459580ce 0x39603380e49217 0x20e2235c06708d5 0x19c3bd483980ce)) (q (w 0x1dfe033877e8ef7 0x1e622a1c0670a85 0x19c480479980ce 0x4ae033812a9203) (w 0x27b2009c0670025 0x19c189490d80ce 0x1a8603386a08627 0x9223dfc0670f7d))) (q (q (w 0x19c3a8424980ce 0x246e03389e88ea3 0x3e2497c0671359 0x19c4e640f980ce) (w 0x75603381d49273 0x128a18bc067062d 0x19c15644a380ce 0x24ee033894e855b)) (q (w 0x1b4a033c0670905 0xc1c12b44838d8e 0x253e26382f69293 0x195432985d918e1) (w 0x155c67a4971842e 0x134445749a98cb6 0xa442f49ab914a 0x1e0c433402990b6)))) (q (q (q (w 0x5f40c549ad90d2 0x1c44e2417d97d2 0x219c6e4883e9363 0x1d8430849b590d2) (w 0x1f9c0dc88069387 0x27166a687928fcf 0x181c3be85250c91 0x1df64b587468a4b)) (q (w 0x12c70049c79766 0x4a4334815b0332 0x424538868b077a 0x1c7433f89c70206) (w 0x1c8c2a349cd8ade 0x7344e2884893af 0x18c62c49c583a2 0x24824f4c1af0166))) (q (q (w 0x18c440849ed9a9a 0x29c044808d179a 0x213c6ab84ba814f 0x25cc2b7815f0e1e) (w 0x944123863b002a 0xadc66c80ed0236 0x29c6a68da9035e 0x38c48a884316b2)) (q (w 0x33640a54247909a 0x91c0b18c5917d6 0x91e42680e316b2 0x31645ee824d0285) (w 0x63c36d834d069e 0x63e05380b1048e 0x6bc5e6818311f1 0x29c0c7806318b2))))))))) (q (q (q (q (q (q (q (q (w 0x60c62c88f8814f 0x2cc4f48063179a 0x3740a240a7814e 0x2240468c591022) (w 0x36b45ee40a7814e 0xd401c8bcd1b52 0x29e0d889ed014e 0x29e05389c50fad)) (q (w 0x72c3f9871f1091 0x29c3db87d70366 0x75c0f58848831f 0x29e0c780a70f6e) (w 0x3494424418f923a 0x29c3c9818f03b2 0x1fcc66a8848831f 0x71c0da81cf0f6e))) (q (q (w 0x29c3c9818f0fae 0x63e2418366814f 0x6c42a8847110a5 0x21240e687930367) (w 0x24820dac7d703a2 0x6c40a1c14318b2 0x60c4f48920838f 0x2cc031854b038e)) (q (w 0x24820e3c1b50362 0x60c06e8811132e 0x50c0da80630362 0x50e0da80630362) (w 0x21340a18db9183d 0x5320a1c1b50362 0xd741a941cb8362 0x6c40c541cf850e)))) (q (q (q (w 0x31640a54247836a 0x24840e7824702c6 0x2c45b481cb01c2 0x29c0d881c70286) (w 0x2344084143836a 0x11bc49041c78112 0x2fb40e381b1109a 0x50c0da81cb01ba)) (q (w 0x2cc5ac8cd88287 0x265c40841cb8162 0x31640a280dd0306 0x91e0da80630362) (w 0x6d41238b691241 0x9461438352848f 0x2c41ae81db1c1e 0x248462c808902c6))) (q (q (w 0x6d405381b10366 0x4fe0a1813f048e 0x214a0a1c54d1241 0x91c42680b316b2) (w 0x6c409f814501c6 0x71c0a141b3836a 0x4fc0a280dd0366 0x108a09fc1b50362)) (q (w 0xa3c1c4881107ea 0x62c42380e301ba 0x6c4426850d030e 0x50e0da80a710ae) (w 0x29e05383b310ad 0x614071806d0711 0x29c0da81b1109a 0x1b642a88490286))))) (q (q (q (q (w 0x1b45ee80e1030d 0x2482036c1b50362 0xec0da806d179a 0x28c0558039006a) (w 0x17c4429403b827e 0xb8431b406d851e 0x383c0368bdd064a 0x24840e38bcd01ba)) (q (w 0xe401a81b50076 0x4fc05180a90156 0x6d201dc1b516d2 0x1b6c62c406d96d2) (w 0x24845e681af027a 0x4fc01a81b50362 0x212201dc06d0076 0x1e4c0da81d91a12))) (q (q (w 0x75c424403b8076 0xee01d87b71a02 0x14e2036c0710cc5 0x3c2053c0ed0496) (w 0x19fc37e8549088a 0xaf4331856f0a72 0x1fcc01d8a0b1086 0x7ac69281e90f26)) (q (w 0xbda054c54d10a6 0x14343d140ab85fe 0x50e32087a2827f 0x6ce21684450be9) (w 0xa940dac0ab0c75 0x95c17385fe838f 0x219c43487e1176e 0x23a43a389b70eda)))) (q (q (q (w 0x1624302893f0bba 0xa042ad89eb1666 0x176c32a83351ad6 0x294c10a86130dea) (w 0x176c32a82870bde 0x7442a6886083b7 0x1f6414f82570362 0xd3c1a4833505ca)) (q (w 0x1f120edc1db0c36 0x74443041e980e2 0x198430842478fb2 0x1a9433b87610e7e) (w 0x3502140c301060a 0xcd412b42b78552 0x55428042bd853e 0x70c00742e1836e))) (q (q (w 0x1b2c4be42e792a6 0xd9e38b84c08693 0x6e63ef81b91149 0x13721d9c96d0335) (w 0x1cf438c43f58cea 0x21044258ce317a2 0x53c41c446f90aa 0x1376303874a8977)) (q (w 0x254a308c3251571 0xe4230dc00f03b2 0x16143cf464192ea 0x198618483688b0b) (w 0x18aa37acb5d15d9 0x11c465c47178b1a 0x85c15282ab0bea 0x15b42b582150422)))))) (q (q (q (q (q (w 0x1bec32d474b9196 0x233c3a58a5e8ec3 0xd6c426474b98ce 0x1d2e68088650e96) (w 0x15b42b483f90b75 0xf640d988868b77 0x16f445085bb1236 0x13141c58783118e)) (q (w 0x1bec6f982f301da 0x196c50382250cf6 0x36dc5a68cbb0e8e 0x15b42b58569119e) (w 0x20f41ad884d0e96 0x28d410b82150422 0xb5a0d9c56b070e 0x17b4222813f06ba))) (q (q (w 0x1d2c45a856d0ad6 0x85c10a8211107a 0x25a443281b31152 0xaac51941b39196) (w 0x1c4612878d0cb6 0x85670b89528423 0x25f210bc9250116 0x1c424785a1086a)) (q (w 0x6cc3c681d900b2 0xe3417f861885af 0x12fc47e82d70f1a 0x15c405870901da) (w 0xc6216bc02501a6 0x19f416882a1043e 0x196c41680cb04e6 0xb5c09782110272)))) (q (q (q (w 0xb94038880500ae 0xaac01287ef1002 0x4e63c681d901a6 0x1641e985050939) (w 0x84601280d30e12 0x8ac17c8de10c6d 0x1e3447e83131016 0x1c2402c8959088a)) (q (w 0x34c09c80250422 0x8ae5c18808843f 0x202c115821f0ab1 0x256422288fd0626) (w 0x94108870900b2 0x4e6069878d0272 0x1c24089802109b1 0x87e4b2849c8423))) (q (q (w 0x44e08980d30fea 0x3674108877d0971 0x34c23d80ed0226 0x117c40441138ff6) (w 0x8ae31285448423 0x11140c387d30a1e 0x11041ec805300ba 0x11ec09c81f10886)) (q (w 0x34c4f98709097e 0x4843f885330ffe 0x44c24787fd0956 0x7c42318d7883e3) (w 0x44c4f98709097e 0x126a0f8c80901a6 0x27cc38481f107f6 0x110a16bc11301a6))))) (q (q (q (q (w 0xb5c3f887ff0272 0x10f209cc113097e 0x4e4189c08b122a 0x12fc38481f105ae) (w 0x6cc069811313e6 0x1ed40de86628227 0x3b422180710116 0x4e609089f301a6)) (q (w 0x6cc0d88bb91249 0x44c09c80ed0cc6 0x3b433141f180e2 0x28216bc0710226) (w 0x14416b81b1030e 0x12ac089813900aa 0x4e44f9809703e2 0x1d433141398226))) (q (q (w 0x4e609c844283e3 0x272c14b830f06d9 0xc5c14180810da6 0x155c33186c70256) (w 0xfec1fe879d0f4e 0x1e5c3c4800f0f4a 0x7c60f883d90f42 0x7c45d68c4f0ca1)) (q (w 0x27cc09081390a22 0x1b1407680d30226 0x22ea0f8c13913e6 0xbec30c8651007e) (w 0x34c220846108c6 0x7c404582f913e6 0x198a01fc13907f6 0xd6c40a408b99e6)))) (q (q (q (w 0xfe06989f3007e 0x12e4343846118ad 0x2174331874712d6 0x4bc010835b004e) (w 0x44c069847b01da 0x168c541412f807e 0x118c22e8df30952 0x110425c8461122a)) (q (w 0x2434038896b001e 0x81c23d86630e8e 0x82436881f30e06 0x47427781b30416) (w 0x44c06980ed025e 0x27942ac412f807e 0x127409cc0250b0e 0x34c09785870406))) (q (q (w 0x1442097cbc7007e 0x7c6299837d03d6 0xd444a98ad3001d 0x7140e081f1023a) (w 0x47608980d3025e 0xfec2a682170885 0x61a097c1b10006 0x12720f9c05300ba)) (q (w 0xfc24e412f825e 0x6cc189420781a6 0x3b457185de8413 0x81c1fd8113025e) (w 0xfe01f80d3023a 0x65a08ec3dd0add 0x4be1fd80ed15c6 0x245c09788a30635))))))) (q (q (q (q (q (q (w 0x87c42e84bd0e22 0xe2c089847b01da 0x44e01f84bf01a6 0x1272097c1e71ac5) (w 0xfc25f80d30226 0x81e25f849c8227 0xe2c23d811d126d 0xfc25f802d0226)) (q (w 0xbda01fc0ed01a6 0x11844c680751b02 0x19fc0d8819b0227 0x3b4013854d0ade) (w 0x85e01f80d3026e 0x4dc10b8211004d 0x18da108c03f01a6 0x258c2a684a90282))) (q (q (w 0xfc09882110a92 0x37243d341318366 0x2012108c7930f4a 0x14bc3f988071b92) (w 0x19fc0768a130422 0x85e3a3876d0ade 0x85a10fc89304ad 0xb401289e51402)) (q (w 0x85e01f80d3026e 0xe0410b84630a41 0x4dc01384991402 0x239a10bc03f01a6) (w 0x1b4c48442d79b9e 0x2af419a82f98d8e 0xb5c2f5878485f7 0x1d0435084b90aae)))) (q (q (q (w 0x15bc11987230e1e 0x126417d82f90d8e 0x111400a847b01da 0x110c27e83d9004e) (w 0x34c09b8025005a 0x4c44928217007e 0x134432084b885f3 0x249417c88df1172)) (q (w 0x279400a847b01da 0x11140988025005a 0xfc0698137004e 0x37d425c42f9842e) (w 0xbe4231856f0e1e 0x5423d80ed042e 0x34c09b80270262 0xb40158139007e))) (q (q (w 0x4c601f80d3026e 0x85e3cf8d870a89 0x110c22283d90455 0x8ae012802d004e) (w 0x4c606981310939 0x8aa17cc50d0455 0xbee3ff87fd189a 0x243c03a82ab0ccd)) (q (w 0x199a189c8470f3a 0xc6603a82ab060e 0xc6e3e888570f5a 0x21243cf83190f85) (w 0xbec189831b05f2 0x684489847913ea 0xfc23d80ed025a 0x12fc58080d318be))))) (q (q (q (q (w 0x335c6a841a18262 0xbfc5c7869d0a8a 0x4c42b42f98366 0x212c40788411092) (w 0x1c8c155866705f2 0x66c22286950da6 0x110a009c075132a 0x361c1fe85450cae)) (q (w 0x4c222800f0f3e 0x4e5808385132a 0xff417cc06d0885 0x22a009c0131046) (w 0x4e580801308f2 0xff421d8445027d 0x1ffc3fe880d0e12 0x11e44ca40138026))) (q (q (w 0x47c492801313ea 0x317c01f80ed0342 0x4c425f8b0101a6 0x22e4fa872e8027) (w 0x170c1ec83350d05 0x20542de85c10666 0x25442868907029e 0x3444a988230116)) (q (w 0x47c66587090406 0x34c62f847b01da 0x23441fa408b8262 0x142c3e8887d1076) (w 0xc5c02387810f0e 0x4411586630bbe 0x22b422288bb01da 0x2fcc231847b05f6)))) (q (q (q (w 0x9422183d90026 0x34c01f808b025a 0x193a068c131097e 0x6865c58bf50b6a) (w 0x68445d88ef0f01 0x1114231844301a2 0x22c0968bf3004a 0x2c040698c5f007e)) (q (w 0x2f1c0098131097e 0x22c08f82148117 0x22c29980d30262 0x4c425f8013171a) (w 0x22e20b89e48027 0x22c0ff82030b81 0x4c4f283f9004a 0x4e09884bf01a6))) (q (q (w 0x1c244a98e170335 0x34c0768071004a 0x15bc33f84430117 0x66a068c131097e) (w 0x1ea445d89bf0386 0x15bc33f88090343 0x3b42d080d10412 0x6cc098848f097e)) (q (w 0x19fc07681a081a3 0xb9c03641a18ade 0x6844ef80270882 0x123c25f80d301da) (w 0x6cc09880d107f6 0x19fc045844080db 0x12fc03689150ade 0x4c406883fb091e)))))) (q (q (q (q (q (w 0x280c404406d8366 0xe240368709004a 0x123c06883ed07f6 0x1b60d9813101a6) (w 0x188c17f86391015 0x8946e482f30b12 0x11ec62f899d0f0a 0x1db44be86cb100e)) (q (w 0x34c07688050e8e 0xfc3f9806d0026 0x2fd401581708117 0x4c401f808b0ab2) (w 0x5c411b408b8026 0x4c2ac803f0056 0x4bc1ab40d18262 0x14422141719612))) (q (q (w 0x13da0d0c18703e6 0x68460a81b916be 0x28e20b8c1710362 0x19fc38e817100aa) (w 0x3b4001812d0ade 0x12ac069808b08f6 0x4c403684bf1602 0x2a1c40a4171807e)) (q (w 0xe140698171080e 0x4c403684bf1602 0x3b417c41718026 0x2c041c284070116) (w 0x4c0368131097e 0x6e454382148373 0x2c041c280d3080e 0x4c098806d097e)))) (q (q (q (w 0x295c1b188ec8373 0x211c45887df0786 0x1a2c43a8821114e 0x1b4c3f684f50642) (w 0x15bc38e86c70ee6 0x24220e1c5df1342 0x25bc079833508c6 0xf640e18a730ca6)) (q (w 0x110c21286c70da6 0x36020e1c66300e2 0x50417985890c72 0x68452086590422) (w 0x53c03a81c3025e 0x1db432685df0cc6 0x4b44be87470d96 0x2fd40b881b90006))) (q (q (w 0xe1424f84ab01a2 0x3b45808c5f0ab2 0x12fc01f80d308f6 0x22c009813100da) (w 0x6cc67284408027 0x114c203844280db 0x25a036c06d0882 0x1b4012812d09c6)) (q (w 0x4c425f803f01a6 0x1524009406d8026 0x22c21b85c08117 0x34c01281ff0406) (w 0x34c397402580da 0x4c220845f00db 0x25e09884bf004a 0x34640488290f51))))) (q (q (q (q (w 0x4be22f846105fe 0x117c23084c701a1 0x25c08f812f0c6e 0x9422089630952) (w 0x4c425f803f01da 0x198a012c1b30026 0x6c422f88090226 0x12fc07686d70a9a)) (q (w 0x4c4009803f004a 0x18640a0854c812f 0x25c0458963091e 0xc09680130262) (w 0x6cc069803f004a 0x275a012ca2b0027 0xd7c009403f8e16 0x151c6ef87228117))) (q (q (w 0x111423180d50b0a 0x26e4009409788f6 0x111401f40d1804a 0x4cc62b80270972) (w 0x34c23d80ed002a 0x304201fc08b004a 0xcd4609850f031a 0x1c8c1b485470a8a)) (q (w 0x17402986c70da6 0x1154255848f080e 0x44e0d9844513be 0x3f402c882d001d) (w 0x34c089812d8882 0x4c01f84bf024e 0x6343f687a28227 0xca402e805305b2)))) (q (q (q (w 0x123c5c78a3f080e 0x277c22a84ab0952 0x12fc079812d088a 0x4c0698425024e) (w 0x344089808b004a 0x20b404b40538366 0x14c00a8133004e 0x22c01280d301da)) (q (w 0x1a145c7405381a2 0x34c0998095005a 0x25e0d9808b0026 0x8d440883070f69) (w 0x25c09384bf0c6e 0x34c02982ff098e 0x24ca029c08b0026 0x254204bc05307f2))) (q (q (w 0x7fc10189eb149a 0xff404b812712ce 0x34c23d805307f2 0x14e06883d90026) (w 0x1b6009812700d9 0xbfc26380d30c31 0x214c46180ed05e6 0x379404587470cf6)) (q (w 0xff400981270116 0x1b6029806d07f6 0x25401581391049 0x4cc4fb802d0026) (w 0xae03680d30116 0x126450083810a41 0xac06980d1007e 0x1272015c06d00a6)))))))) (q (q (q (q (q (q (w 0x34c036802b07f2 0xac08d849c8057 0x2572016c0d30026 0xb41fd803f81a6) (w 0xae009802b022e 0xb600981a90a09 0x34c10340538056 0x32a43d1406d80a6)) (q (w 0x68c4af844500de 0x10ec04881a70126 0x49c1c284ab0886 0x14c036849d0936) (w 0x4c06984250056 0xfc009402b804a 0x1c3c09a88ba807f 0x3540f7856f08c6))) (q (q (w 0x49c08b8027002a 0x94009847b007e 0x9e045802b0076 0x11f413a84ab03e5) (w 0x12fc221868501aa 0x6c4045802513ee 0x4c01380930056 0x46c49940258366)) (q (w 0xb2009c013004a 0x4e013801307f6 0xb5a012c34905e5 0x9e315862f0c0e) (w 0xae5ab81b307a1 0x298a016c1b30711 0x6cc006403f8366 0x2e0d9800a801b)))) (q (q (q (w 0x2e4a003c1b3000d 0x6cc40b40538366 0x1be0d98b3280db 0x3272045c1b313bd) (w 0x6cc5ac40938366 0x25e0d98b8e812b 0x129a068c1b31229 0x6cc64241138366)) (q (w 0x4b60d9875a822f 0x16fa097c1b3103d 0x6cc0e541318366 0x4d607f82d28267) (w 0x10c209cc69d0e55 0xbac17b41418c86 0x21cc0858b2c82e3 0x2924009824a8343))) (q (q (w 0x69e19a897e8347 0x1d8429541a98cc2 0x4720d9c37106de 0x1cd432d41b98216) (w 0xdd41b789e08387 0x72c0d188788397 0x25ac3b688710342 0xd743fb87470366)) (q (w 0xe0403741a190b2 0x21041ad88588367 0x56c0cc41a18342 0x3bc07a41cb80fa) (w 0x23ac1b640ef8342 0x182c2f040f58332 0x2a120f9c62f0c5a 0x4ee57583f90276))))) (q (q (q (q (w 0x19da103c4470a89 0xb2104c2a70552 0x1dbc0164211891e 0x36e24880da8457) (w 0x12e211ac46317e5 0x1aa400a4237818e 0x90213ac38b0756 0xaa43a74125824a)) (q (w 0xb3433b424184f2 0x1a7c12b812b054e 0x75c183894d0ea2 0x207412b42798342) (w 0x5c4425801c85a7 0x1f5404382a103ea 0x68432d867d12fa 0x21403f866885b3))) (q (q (w 0x13468242e78342 0x202217cc1a10a02 0x21ac17c82fb86ba 0xb345ea82e70546) (w 0xbcc1778a5f0182 0x214c46188e3103a 0x19ec44688c91066 0xb4c32d867d0e8e)) (q (w 0xa8c026819885f3 0x8f44048d051a3e 0x3041668bd517b6 0x19f433f8a2505e6) (w 0x15bc1698a5f0cf6 0x232446187470cb6 0x207447188531066 0x92c00a43138342)))) (q (q (q (w 0x198c5cc831981da 0xc6e2b7867f10a6 0xbbc68282cd0ce1 0xc6c14c807b05e6) (w 0x297c33d82a70552 0x20cc464874705a6 0xc4c40e88e310a6 0x7745da43138342)) (q (w 0x1d4409586768637 0x6f417d412b8342 0x35b40cb43218f9a 0x2b72194c1a10336) (w 0x133c02381590036 0x271c33185df023a 0x18a21a4c1a1090a 0xd462c58577077e))) (q (q (w 0x10cc27d84670e25 0xd8e0d08a4f09d6 0x28d21b6c4d10721 0x3414094436f9846) (w 0x1a2c33f84490396 0x4a60d0856f0f02 0x2a42097c033025d 0x1d846c443718342)) (q (w 0x9f433985c886eb 0x30c00b840f0096 0x2bc427c818119be 0x251c3498977032e) (w 0x145436986d50d2a 0x5dc43541818342 0xe1e39f858e84fb 0x140a1c4c06b1c1d)))))) (q (q (q (q (q (w 0x31243f4439184fa 0xf4e085866287a3 0x20221eec80910fe 0x21ec4be43f5838a) (w 0xff61ae8809137e 0x42c3318adb0239 0x138c45d441788f6 0x202420b83f50642)) (q (w 0x227c24980d106ba 0xff41ad8853092a 0x22ea068c39110d6 0xf441ee43219552) (w 0xd741ad885301a2 0x6243f44391913e 0x3341ee835d0362 0xd6c429889f0722))) (q (q (w 0x9f6068827d06ba 0x130c1e880ed0fa9 0xd74404827d092a 0x214a13ec0d1111a) (w 0x227c085839186b6 0x20243ea80ed0986 0xfd61ae80d1111a 0xf461fa835d07a1)) (q (w 0xe463f483dd0721 0x2e621eec89f0696 0x5121fac8530fd2 0x834107835903ce) (w 0x33406983dd0072 0x303c3e6897d10f6 0x227c404827d10fe 0x15bc33f83d1092a)))) (q (q (q (w 0xfd2106c0d1111a 0x227c13e835b0686 0x15bc33f83d1092a 0xd66068887f1012) (w 0xd646e083470721 0x227c13e80d1041a 0x3461ae83d1092a 0xbda106c55711b9)) (q (w 0x344435427d860e 0x78404881ae81a3 0x4d611281348123 0x26a0f0c1a11219) (w 0x2bdc63d43599a9a 0x454261439187be 0xf760d089ca87a3 0x21fac1a10cdd))) (q (q (w 0x68433940018342 0x105e0d0867487fb 0x1ba221ac1a10dc5 0x6844bc44378342) (w 0x114e0d086ea887b 0x19a222ac1a10d4d 0x68433644678342 0x11f60d08a2c88f3)) (q (w 0x2f5a1f5c1a107d5 0x6843bc449d8342 0x12fe0d08960894f 0x322a26cc1a1104d) (w 0x68467144eb8342 0x13de0d08cc689df 0x347a285c1a119d1 0x68468245158342))))) (q (q (q (q (w 0x14660d085188a43 0x1f1a297c1a11ab5 0x68423945478342 0x15a60d08d6688e7) (w 0x720aec1a102b9 0x684258401d8342 0x13a60d084e88963 0x150a04ec1a10139)) (q (w 0x6843a845438342 0x27e0d0809e8ad7 0x2e922b6c1a1125d 0x68403345778342) (w 0xab60d082ac80cf 0x368a2c2c1a10b95 0x68429245a18342 0x6860d089cc8a4b))) (q (q (w 0x9642988c30049 0xbee45d81c505f5 0x27a0d2c53d0349 0xb1c17e409f8ac6) (w 0x9562d3820f04aa 0x31a2163c1c118d1 0xb1c409886303c2 0xb1e4b286450f2a)) (q (w 0x24942d1c9930141 0x16ee3b7808a8b4f 0xb1e1ad82c710d5 0x16f60858cb70ee1) (w 0x2ef22dfcd6109fd 0x29a40a345c9970a 0x20322e5c4ab166a 0x17ae3ff87d30172)))) (q (q (w 0xc21f85bb0cd5 0x21ac4bd805507f6 0x2eba2ddc97b02f2 0x5b41fd8645092e) (w 0x1fa44bd817300aa 0x5b64bd817302da 0x25ec0bc81730fe9 0x11ec2de883e8bdb)) (q (w 0x110c1c5814f09fe 0x285c00a85ed02da 0xb1c02a83fb0b76 0x66202ac97b02f2) (w 0x33dc6f3416d8b06 0x2f8c02a820300aa 0x407 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(9,14161666199),(10,14362787926),(14,130869909538289826031460366),(16,136903090692231),(18,1080990366620385302),(19,931007081019835672894481694776),(20,8043708259922432843818),(21,1085496717980836020),(22,14228750536),(24,10404369009578076233738),(25,139104396075189),(27,950359037580492934),(29,12214255649),(30,8892249488366194991249),(31,64987548258139110620332170),(32,435805674616520401644369838214),(34,1504313881341321230),(41,1139547610761756872),(42,14698537099),(43,1035928528602734689),(45,1058470171944542394),(47,1062978719843827884),(50,53199119357152700186869899),(51,2515288694123937499838899978289186),(54,98968060395688),(55,16175079636),(57,14429577351),(60,139102516641973),(69,132505379938511),(71,1008920128266493985),(72,7637668203529170501777),(73,98967590625448),(74,132505379938449),(75,1121528812528042168),(76,510079659085119510680716787846),(77,1013393482733314071),(78,15052993577442018517068),(79,472926894779105337),(80,86871888756769),(83,8523328107242841112599),(84,123707273224246),(85,12415533088),(91,128103306305670),(92,563003285104230429),(99,2028471242300489109506482273075206),(101,4026925088),(103,14698078355),(104,16107921555),(106,123155504037921),(107,16107610289),(108,116010692018355),(109,64987621918987124745617555),(111,36574286124867380446691360),(114,48384350666774),(116,524934939556557586977948573835),(117,64078972100324597892792456),(119,15089589791725851959306),(120,827030392371196752716760342545),(121,139104932995150),(122,2066251526631850197006),(124,96722773211589328304013344),(125,1139547611097325646),(126,936862535235395729),(135,118477903405421912725274630),(137,9335137998014544224463),(139,98967590600871),(140,1085496716705276043),(142,47834259308566),(146,8523382168583600005267),(148,16617317566374689056132723329823137815),(149,2028481148238765622175887553462297),(150,1085491219953017043),(151,9335137998015014060238),(152,9187564043223227007144),(153,524942495822559030177147486344),(154,11437526317885521584153),(156,6288161063098064325695458599387167),(157,76171182131347190535807111),(159,563003285842821152),(160,55497297290311987246705503494408912910),(161,4612212999513684181024),(164,139104932995279),(171,1139542659805175976),(174,10276976397484404739489798),(175,463919145969901590),(180,102265185378337),(182,17594266632206),(184,247724370401951767),(186,68727597793372),(190,539798683504857145659517665418),(192,436943330464079867606855939024829863378959),(199,4026990640),(203,1288047087694594070),(204,1288047087694594062),(205,1288047087694561294),(206,856757880895007686586643243027),(207,1139544858627047580),(208,20106601917395091675491291831430545439),(209,15503909071),(210,10201341985),(211,139104396075069),(212,96723400707168341942788128),(213,1058470171944542378),(214,1121528813870399654),(217,16175079625),(218,136904767307808),(220,391858252256043039),(221,1008919576832491553),(223,1008919575892967457),(225,359),(227,136904768364576),(229,10551947481160811274251),(231,1135011022027235487),(234,515045622238861879591110434838),(237,139104395567159),(240,450378656582459409),(242,1288047087694594065),(244,78621994049584),(245,15100780689),(247,123155503128600),(248,10604445729),(249,7626485623293390492850671692644386),(254,91819019944070),(255,94018043199622),(256,5756041752418271895585),(257,1058466322848497798),(258,14905419600110310195234),(259,12986944727638216384544),(260,1842027226665984034),(261,99515601338502),(262,131957099651171),(264,986406530055766216),(266,8264852994036614610977),(267,871585958248666644077842006032),(268,194620672491619),(271,1135009371148189728),(272,13208413748962376736809),(276,10847144912192706764806),(277,986406529585987784),(278,1044962120432017577),(280,1040455772025569414),(281,416),(282,1085485721588998279),(283,3813563557349565451057300626683036591835922438),(285,1612345298024603689),(286,1966239),(288,4575283464424284102690),(290,8671010166567827783815),(291,123157785837601),(292,37783396411922746918273056),(293,127008023109782),(295,136905372786869),(296,1135011022429913265),(298,5030631863352111817015977063923858),(299,4026990624),(303,1342130966025822218),(306,1008926173902356513),(308,9298240006262598221958),(309,128655344107691),(310,128654404575370),(314,69823103931107737904537631),(316,247617327665864945761863802902),(318,30239791251481),(320,503677388511116228506872133475945861709858),(321,58830449360938),(322,130304208887976),(325,103371201177208931308200006),(326,76169189635252962353954964),(329,8892389092256384262289),(335,136351925583929),(342,2535600812172690388554471153336337),(346,9335169526511544434832),(347,59485386955573298366970994544970350626),(350,1116996623920447520),(352,1378131176279400466),(354,100067639189650),(361,1117024661197520928),(362,16980025523),(363,9298276029016866521177),(364,819698566112215071),(365,815239503753166984),(368,50033080918045),(371,1751943688038268943),(379,3758489632),(380,9150666050928169631776),(381,131956429250593),(385,123617129618052973334986786),(393,9150666038282174070815),(395,409868250168680467),(396,1040445325590577175),(397,5866771763054372855950),(398,8486484175187554713800),(399,6752269527285920612497),(400,1080977720559673440),(403,1121523862779265176),(404,122414291183437625738649622),(405,136351858475181),(407,1116978477548183583),(416,307039355139001662269479469084),(420,2069045967446364228017054028128278),(424,113652235457531251960594505),(426,981871590655082529),(427,86446239720617418101612566),(428,1013389634442616855),(433,17377065107396725235215872413134773559489896203139951542550534),(435,532377693172809480414463901836),(436,175925887434784),(437,74961665669069155716038686),(438,12987052816778589241376),(439,76171514159228618242900112),(440,2028456387322359838346022978994186),(441,247614305056154502556540813318),(442,43985767284767),(446,86871888822305),(449,138555176919241),(451,1837526379173314600),(452,61964384938171274156474513),(454,3758301201),(456,901329760961706433389148102732),(461,12027664488512367419398),(462,12027736546106405347334),(463,12027736550504451858438),(470,118211392823431),(473,26599578134303431016497166),(477,8560329705974331482318),(484,1121528814205984944),(486,1049465171444646094),(487,56628540162062),(488,118211594100883),(489,391843406298734606),(490,968361341193633816),(491,1396146123604934675),(493,12618117929806504124441),(494,32342455257716895141478406),(499,12175256455500821782538),(500,262473514573408822846990909450),(501,465561775366858299094801085315851365924895),(503,1058459725644046478),(504,1085496716369961130),(506,1787947744971800582),(507,1062978718434410635),(510,1823976541990764550),(512,1053962173599563979),(517,1630361895557537869),(521,139103993348269),(523,1841990940500246534),(524,596757829619378413292138127536),(526,136905372278937),(534,1504246261309063238),(535,1504246261309063182),(536,1504246261309030414),(537,1504245711217672206),(538,1787984033285242952),(539,1824012830304206920),(540,616566986015657720641381187614),(542,1747451636638908488),(550,9335169526511208890573),(551,76171514199764861837590708),(553,1837523629186318408),(554,1769969634775760968),(555,579421832554398342737652990090),(556,1666447868993413170),(557,927827290380050463),(563,1751918947952836614),(565,7785300018),(566,199018785882147),(567,62478746290120708636058139310286241846),(569,36573695829056468361142301),(571,9150287688078612226075),(572,1769933346462318598),(574,1012735900393213761052850970642),(575,1139477232084254752),(576,1085497266461343889),(577,321),(579,100948589850123809736286222),(580,409845160357371918),(582,12470404365078758055954),(587,1085491219147604110),(590,14942272545964605792262),(593,1012672735531866478068896120864),(595,17614339990117884059277381986131656736),(599,7564079388915934544008),(600,263428181326936634102202956220395304184451595774312454),(603,1540279456911474758),(604,1540279456911474710),(605,46849454574777929994330126),(606,1540278906820018198),(607,31133529438102815655477258),(611,136351656902713),(614,7416298266895443984529),(619,614088083290492036487918715022),(620,299613227610234533879222730786),(622,4612231001816558919705),(625,123708950913169),(626,31738066265495212992593954),(628,297135835857889432578000748568),(629,15089589791726120427526),(631,14942425704640249831496),(632,100948737442090797922213902),(634,1558296054712647754),(635,50180385232885341968700090921890496518),(636,1558296054712582170),(637,1558295504352788506),(640,43432857034778),(643,9335137998015349202993),(644,32947139636544433706827810),(645,15053106169082507141192),(648,86871620321313),(649,30238918754318),(650,1823976542863245327),(652,15052993577442286829597),(654,56826413324833400894414988),(656,14351814606019314769930),(658,63140865400595676616466453327700787228),(659,1139547611097522345),(660,716158662482206859),(661,1504245711217672223),(662,12987052816778052313120),(663,27202085446041802861789190),(664,14362001441),(665,123155906756641),(666,12987070831177367224352),(667,123155906789409),(668,963870386419859479),(669,7932820613957418115208),(673,1010265462141132823407404638240),(674,1585320401323032608),(675,7707625169460216035147098670899272),(679,8301967166263698620449),(681,132506251952273),(684,1917155),(685,1884387),(686,1085481322938507406),(687,1139543212648112304),(690,1666450067412107287),(692,222853084610824062403715678223),(693,123314123386406114666217497),(694,15975330746489054158865),(695,428),(699,16322417255883433553510406),(706,389297983337212001704737635417069237452806),(711,1621353597059530792),(712,1621361843598065704),(714,986372986695770134),(716,1121523315976560841),(717,136904701190297),(720,309515236545922659105659748386),(721,1013396787240902687),(722,623996742093032377856596467912),(723,86871082541087),(725,126035128903319905672847442),(732,8744815151213861757070),(734,26297162157928485549760538),(735,9298280541963484356810),(740,626472924366164547869358022856),(741,527426234951974958342899630214),(747,1058470171944526010),(750,1121528812594897041),(751,17594266632214),(752,31738066224962816346259490),(753,9298244509318241452204),(754,1135039063399170220),(755,1085494517749383337),(756,12618036867212570648598),(757,76170591488721168286089246),(763,136905372598441),(768,72845344589573134576918664),(772,851282596570955932),(776,9187316319954417287321),(781,8264798949741574537249),(782,1117027412192166038),(783,138554908508340),(788,1693419988130267224),(789,1693419988130267192),(790,1693419988130136120),(792,5903665253401217884300),(794,1121530463808970936),(798,9298167939323516395550),(803,1711436585663037532),(804,1711436585663037500),(805,1711436585662906428),(806,8264983605023549251617),(813,424),(814,13208990254245236752422),(815,175925887369248),(816,1441218405239021600),(817,17594266599438),(818,1085494518890553551),(824,14315123789751604543522),(827,15089887040847405711394),(828,37783396411922746716946464),(829,3449143),(830,3481903),(831,3514655),(832,3547439),(834,113813212414094),(836,927828394858102817),(837,53332488683552),(838,6789217058629136621718),(839,7017961338679986557122570189225990),(840,3350811),(842,3383583),(843,139104396009660),(845,12987052816778924843040),(846,1117015865104793657),(847,30790016974870),(849,32947139636544433371283490),(850,14794739135668052885538),(853,9187564043223025680528),(855,3186987),(858,27506272499040244306853919),(859,1085469776858718353),(860,120410953392282),(861,3186995),(864,3350835),(865,8634062633026260156620),(867,413),(868,1085481323139833991),(869,3547447),(870,927821796849270862),(871,13208332681419566997559),(876,1085496717980688557),(877,716158662347989131),(878,3547457),(879,3187043),(880,120410617774219),(882,3285329),(883,3318099),(888,66528238829624),(890,76171514199764864320848078),(891,9150670557827942711496),(892,10552465453941830967318),(893,3481935),(894,3514703),(898,3187027),(900,711649014735487006),(902,29319845736440270485192726),(903,3514711),(906,129206173704365),(907,13872496542763081728041),(908,113652309244507546731610184),(909,64985297241889629805297678),(910,3514715),(911,15100797073),(912,1035908187906162790),(916,3514721),(919,131951194357894),(921,139104395829436),(922,3481959),(923,1139535512979595432),(928,3416427),(929,819742001720664094),(930,3481963),(931,420),(935,37480722140563735033741346),(937,1116972981198831736),(938,3874275662226906292258),(939,3416435),(940,1040455773166624950),(942,4280086028447740739658),(943,123157785804833),(945,463920795304517711),(946,503638508511075218679651362702857299361826),(947,136351925338169),(949,11437508292489815449622),(950,3449191),(951,120410953392330),(952,10551929453568162258970),(954,68727597662268),(955,563003285842886688),(957,131951059501088),(959,544999332492271641),(960,53332220182560),(961,58830784872486),(962,7785431122),(965,100954161428869262558674958),(968,86446239720617418101612558),(972,76170591758938245439946782),(973,9298212975317508284491),(977,53332488618016),(983,409871001766641678),(985,3221569574),(989,9150404802557564420126),(991,436899746691670033),(994,56628540211214),(1002,43432857034774),(1006,1116992773749678110),(1008,128658297012323),(1009,8486213926214093299735),(1011,8633787881006215995425),(1012,131951999811617),(1025,436899196801646618),(1032,819735405792378934),(1034,102264380407942),(1037,8265082710607321956496),(1038,136355549462585),(1046,3758358545),(1048,355801964828868625),(1050,481941790816591927),(1058,1008919576832638991),(1083,131955220013071),(1087,131955221053455),(1089,1747464832456163372),(1097,138550948626493),(1098,12618036865563303231567),(1099,203424282624101),(1100,7564011834922329391249),(1101,1116979579208007713),(1104,1058470170803470504),(1118,1117015863494377505),(1121,131956831862823),(1129,66527433523256),(1140,123155772473377),(1142,68722698223645),(1144,9298244509318241714379),(1145,927843779967442966),(1146,3449209),(1147,1085491215858892833),(1148,5866753748655930482823),(1149,1085494518957400233),(1151,50583642456090),(1152,96723216208173269390852128),(1153,12986944727088460570656),(1154,50583642497050),(1157,17044175241230),(1160,129207314825423),(1163,3547423),(1164,1360143716006101034),(1167,114363101986887),(1169,1139547611097522389),(1170,123155906691105),(1171,8043712770668483002454),(1172,1013423728900579470),(1173,1396182408629731366),(1174,118211527385238),(1176,1139543212648366288),(1178,132506252337312),(1180,67707889642654075285930006),(1181,544988887064903712),(1182,16980058293),(1183,139104395567261),(1184,616566985867709923647262523424),(1185,8634058098081557733406),(1186,86322065752154),(1188,32989040082969),(1189,1053968768856514614),(1191,1116992773346951200),(1192,1134987379708313724),(1193,1008886590141939808),(1194,837756952402681990),(1195,70730683825120790760251596),(1196,1040449725382910154),(1197,128107534688406),(1198,87420973432966),(1205,3449175),(1208,1139543210299195573),(1209,9150593984536427307062),(1211,3416445),(1214,432),(1215,139104396075196),(1216,9335137998015013822650),(1217,120410952876179),(1218,1837534625711849512),(1219,1139547611097473208),(1220,1932087675817869326),(1221,1819512526527094794),(1223,1630433370859987042),(1224,131951999713313),(1227,5903674260600472608903),(1228,1612416773058781282),(1229,1035947767908458579),(1230,1053929181136314398),(1231,118207903088787),(1233,1135043459364593742),(1234,118211795673235),(1235,8670956116773820285063),(1236,59380809392170),(1237,9150593986729276547159),(1238,1053968769124712486),(1239,139103993151661),(1240,113812741693455),(1241,1040445877024596103),(1242,13208922725545164587112),(1243,3449203),(1245,101716705247376),(1246,1135033560404377661),(1247,131951999713295),(1248,7674750867052342616200),(1249,120906233110589793607516210),(1251,50033685356566),(1252,29922832695026112912244742),(1255,837748151007035408),(1256,1135043456143368222),(1257,1117021357562339383),(1258,1630414672786972770),(1260,1666400589724663858),(1261,8265127720761850642528),(1262,136349642858551),(1264,1612345298024710199),(1265,129207784136843),(1267,131956429013025),(1269,1139543212648317098),(1271,136903225057464),(1274,139104597450987),(1276,120406859178123),(1277,120410617634963),(1282,1932092624492707862),(1283,68727597629496),(1285,16175079631),(1286,1058466323049865370),(1287,139104932765884),(1288,16107307057),(1290,9298244509316563935374),(1292,114363102093451),(1293,1085485721589465289),(1294,120410953367699),(1300,1396182408629755942),(1303,136901547139241),(1305,233649442471950),(1306,138555177107668),(1309,129207314784410),(1311,16712106153),(1312,819734300642762767),(1314,1504253408134668358),(1318,563003285842837578),(1319,2028466290842674116885172300431366),(1322,1053962723422486732),(1323,1441220603993653277),(1325,1121528813870252208),(1326,132502963167313),(1327,66524144861216),(1328,104576695564619044209549341),(1330,1121528813870252205),(1331,12765709902292852490266),(1334,1139539913509396685),(1335,1139539913509298381),(1338,544988887400448032),(1340,15089999657227509891106),(1344,14430126215),(1346,1058466322915647623),(1348,1058470170803519626),(1350,1035946125889749192),(1351,8486466158589753508040),(1355,8560329705974331457736),(1356,1040455772629557383),(1357,136905574195431),(1359,1121528814205984976),(1360,891425031574011810672575840326),(1362,10551893412126692425745),(1363,9335169526511544582330),(1366,14698102867),(1371,7637672709877644050571),(1372,102266662387880),(1374,1139531116543705242),(1375,139104597008541),(1376,9298240006267967471818),(1378,12322861933837510909966),(1379,16617195862012337906097615151594356742),(1382,203426094669906),(1387,129207314800794),(1392,86446276168209071780134943),(1394,14697455643),(1399,14429085719),(1402,8486488680436583743688),(1406,118211594150041),(1409,139104932503705),(1410,1085494518957662409),(1411,14430126103),(1413,118210788843673),(1414,127008022667399),(1419,168229104672791),(1420,111838108835818465202454612),(1421,1085496717980950733),(1423,14429634631),(1424,1630361895557636173),(1425,13318999609771288756258),(1426,129207314407563),(1427,129207314636939),(1428,8523413693231168536710),(1429,127008022642823),(1434,7859263322892843270280),(1435,9298244509318174744777),(1436,203426094538802),(1437,14698102859),(1439,139104865886413),(1440,8634062632476437233868),(1442,136904768422005),(1443,127008022716551),(1446,1044962122311057576),(1448,16712106041),(1449,136905372786914),(1450,1540278906014392339),(1451,1085496717980852429),(1453,127008022913159),(1454,138555177181385),(1455,1008926175781945437),(1456,1139547610493149365),(1457,139103993028781),(1458,139104597008565),(1460,123705595469969),(1463,13208990287230585585702),(1466,1139547611097555113),(1467,1044962121572728967),(1469,120410483581067),(1471,136905573720217),(1475,711652309847171095),(1476,136903493353653),(1477,1139547611030405333),(1482,1666400588180938805),(1483,119861197529289),(1484,10551929453568162258958),(1487,1058460275534192779),(1491,7261726632732959085979889155498082),(1492,136905372811495),(1493,1044962121035997319),(1499,1612347497450889254),(1504,139104932528309),(1508,118211392749703),(1509,57128644878783260614418486),(1511,8043600130098720235574),(1512,1116992771535577142),(1513,1441220608355901472),(1514,1747451634491203618),(1516,1639378441399312428),(1517,1819509228529131554),(1518,819754099772031030),(1520,129206643695786),(1521,14698496147),(1523,28723388447),(1527,9187564045425672847533),(1528,10551947455322220896270),(1530,1040455773166624934),(1531,11031603344631304355874),(1536,129207784546474),(1537,86871082917903),(1538,113260302041103),(1541,13208337187767973437495),(1542,810742502202261534),(1543,1288077327485624345),(1547,1139543212648366256),(1553,1008923428546789520),(1554,932325396946477086),(1555,1085494518957547689),(1556,8892141388778314014750),(1565,9335174030106943537182),(1569,139104932954293),(1572,120410617634973),(1576,1058466322915647630),(1577,1116994972370542679),(1585,1085491219281461263),(1586,9298280541963685331113),(1589,1085494518219350199),(1590,927841589400092687),(1594,1116991675178483832),(1599,6715326496793754263686),(1601,124806650757288),(1603,138554908500148),(1607,139100905865373),(1610,8486430102296889712670),(1613,1053941280395296874),(1615,927840490828922958),(1616,1035941176207327271),(1617,9187564043226314096808),(1625,963872585443115031),(1626,963870386016215063),(1629,1035926881885814886),(1630,1630414672786972714),(1631,1117019163639873575),(1632,1085495067438088337),(1633,12322888959833657655327),(1634,11437373169657520111647),(1642,15100797081),(1643,1441218404903288849),(1644,131953811923116),(1651,11143175551486863441958),(1655,1058466322848374941),(1659,129207314800787),(1663,1085496717511073962),(1664,1843233),(1667,9335137998015349260457),(1668,15100780697),(1669,139104396075125),(1670,136905372786805),(1671,1612416773058781222),(1672,108816532174561988472799270),(1673,132506251944081),(1674,767614100285683726121861111835),(1677,67133518578305132504567109716080394274),(1680,1139543212648169648),(1682,15100797085),(1683,10551893412126692392977),(1684,1085495068646301872),(1688,1085494517279621265),(1690,6936682921528952758411),(1691,6936754980772325302417),(1693,139104932561077),(1694,16712007737),(1695,123323642009937538569273382),(1696,59485386955573298366970991795922845730),(1702,15100747921),(1703,1116992773615460380),(1706,262473514573408822846990909467),(1708,1085494517682217105),(1711,9187527987488173162550),(1712,1135044011470151891),(1716,75264524660127115389788336),(1717,1121528813870096557),(1720,1121528812259319953),(1722,65889777709046191922167814),(1724,936862535235281035),(1725,76171514199766513923932342),(1726,14462706763836066160646),(1727,9335169526509195460789),(1728,1116992772810154000),(1730,9335137998015349203089),(1732,1504246261309030431),(1733,1080983767805583387),(1734,1342130966025822235),(1738,8855486620552029077654),(1739,136905372786872),(1747,7563885732483294199953),(1752,13872496536165609562167),(1754,1117005969499996217),(1755,9150404814659709632569),(1759,7859159740101682208908),(1760,131953476337832),(1762,1121528813870047385),(1764,1612347497450889271),(1765,113262181203983),(1770,9150269673679834308631),(1780,963872585040011353),(1781,1117010367815549017),(1782,981886983818158173),(1783,1008923976758403161),(1784,114855996481561209949069372),(1787,1117015867253014617),(1788,120410953146515),(1790,1932094273827299398),(1792,1558295504688332826),(1794,9335137963375833579550),(1795,7748470262960195641433),(1796,1117021358502240355),(1802,1035914782559707169),(1805,24830951459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2720e1c1c3176d 0x41425a847d148a 0x15bc2fc8a04858f 0xc3407f877f0d3e) (w 0xc243b5862c861b 0xcec18a867087f7 0x1b4c5e980cb05ee 0x303c3dc447d8d8e)) (q (w 0x47227fc85b0fea 0x2da43e64583890a 0x26440e281bd1176 0x19c22ddc8090fd2) (w 0xfe410145ed88ce 0xc6a30cca850bf3 0x71440641118222 0x189664188a08c47))) (q (q (w 0x26a2317c50d0e19 0x1504482406780ce 0x18e62648a4e8a83 0x12140ce86b5099e) (w 0x1c3c33f83930ec6 0x15ba0cec56f0e3a 0x472320c3931312 0x178431544f389e6)) (q (w 0x114c1f284168c87 0x200c27c80170916 0x55424485df11fe 0x25c20aac56f0e3a) (w 0x56420b43e5869a 0x3bc33185df0106 0x72c407884b0ad6 0x1e8a077c56f0cfe)))) (q (q (q (w 0x1bf4223842f081a 0xacc2f3448b8ade 0x664041868e8ad7 0x193e16683688c8b) (w 0x22b2187c2c1061e 0x13c453a46518f16 0x195e15282d889e3 0x43a32cc04f082d)) (q (w 0x136c21e410f88f2 0x19fc0e585210252 0x3dc3ea41298ade 0x47c01a82da8ccf) (w 0x19a62b3867085b7 0x130a335c4790dd9 0x22e2075c0eb166a 0xe9c016466d8fce))) (q (q (w 0x2a0459a849a8cdf 0x59400284c50046 0x49c03981af11d2 0x76445b449b8362) (w 0x177443546738f4a 0x2cd40c181330656 0x2bf447c814b01d6 0x126c01a81af000a)) (q (w 0x1cc1af835d19aa 0x1d7a075c1b1024e 0x6c41ae80eb0a9a 0x1c1d489c081d7) (w 0x4ce0358069005a 0x6c401a80730165 0x1cc2a8892480e7 0x14ca039c0eb0362))))) (q (q (q (q (w 0x6c403981838aa2 0x6c40c1407381d6 0x38c099418381d6 0xd416d814b028a) (w 0x60c08f854b124a 0x1ce07581b100e6 0x6c403985510a6d 0x385445b407381d6)) (q (w 0x5a60b488608267 0x3ac0d8854d1249 0x14cc0f5837c8307 0x60e0758183006a) (w 0x51407180950b75 0x14dc2998183023e 0x34040d8892500e6 0x188c45f407381d6))) (q (q (w 0x47e680816881d7 0x260a050cd4d0141 0x27e40d741838246 0xe2c58542db8236) (w 0x15bc37e8b3b0866 0x2440d786cd00e2 0x75c00781ef07aa 0x60c039895303b2)) (q (w 0x3e08f8d010362 0x3c3af81b105b5 0x276a007c11f1a02 0x3c0b981650402) (w 0x1cc08f81831a02 0x9ac13f8064801f 0x224031811b00c2 0x692030c1630a52)))) (q (q (q (w 0x58c07441738236 0x60e0b0863081d3 0x6960d888150ebe 0x69418d80a30a75) (w 0x1cc0d888150ebe 0x218412381730a52 0x5ce0b18ab68147 0x1cc0d881610131)) (q (w 0x35408d80730c36 0x15bc37e86508133 0x174c2ec84c50716 0x1c40df828f06a6) (w 0x1440c3818b05be 0x3c06a811b035e 0x6c4051809902c6 0x2c7c218400f848e))) (q (q (w 0x35408d856f0dfa 0x108c2228071037e 0x6bc0288059001e 0x35408d81b102c6) (w 0x3e05182470132 0x1f1415285f31421 0x24b44ad83a70ce6 0x38c007802d1616)) (q (w 0xec0388051030e 0x2640b1835f035e 0x28c06a811b0362 0x172c016400f848e) (w 0x6c458584c30742 0x2842028c11b00e6 0x10fa02cc2a50be2 0x2564339805903d2)))))) (q (q (q (q (q (w 0x60c20d8421083e 0xd7c01d80510c36 0x35408d800f02e6 0x1cc0d882470146) (w 0x74c3ca400f9a02 0x3e007811e80a3 0x1661a7834d0015 0x2ec05982a503d1)) (q (w 0x52a04cc063027a 0x28e01c80bb049a 0x2ce07083430309 0xd6c05dc2c50665) (w 0x147410a816b04c2 0x6c41098069068e 0x14dc299800f00e6 0xacc3004069924a))) (q (q (w 0x2c299803905f6 0x6c429b892500d2 0x48418f413d801e 0x28c04c81328297) (w 0xb401d83cb074e 0x4f40a5864d01c6 0x2cc49280690016 0x3c299853702d6)) (q (w 0xbec00740998362 0x38c0168099007a 0x2c492813d0c9a 0x14cc29b816b0166) (w 0x2e03481b1001e 0x2cc00680390289 0x8540b3811501ba 0x3c03981b10016)))) (q (q (q (w 0x1a449285370a66 0x3416180da8017 0x3742668039005a 0x85429d8167022a) (w 0x1a4005806300d6 0x6c42998537124a 0x153a005c00f00e6 0x360d881f11a12)) (q (w 0x3c1ae8d010015 0x2a2425784028017 0x156c1c58023135a 0x2d1c4338225098a) (w 0x2f240d78165107e 0x7744ae808d024e 0xb2007c35d06be 0x2542f9895b1b4e))) (q (q (w 0x8c05281868047 0x77424880cd047a 0x3c091831b02c2 0x3e00781230986) (w 0x2dc31d8253064d 0x1b6c25580e88047 0x3c294811b03ba 0x73c03283528073)) (q (w 0x18201ec08903ba 0x39c01e89f50802 0x1b6c281818b095a 0xe41b3809508c6) (w 0x58c044835d03ba 0x3c294811b00c6 0x62c19a82d28073 0x7740b180630016))))) (q (q (q (q (w 0x35c020403d86be 0x33645174041841e 0x2c4128828700b2 0x1040c5803d0046) (w 0x58c031811b0072 0x3c00180890a52 0x8e0ee835f06ba 0xe602e84fd080d)) (q (w 0xc4d983af08ad 0x177c57788fe807b 0x1e0452e88d28083 0xbfc1c5865c80b3) (w 0x3b400982f30982 0x18e6aa8a4c80c3 0x163a032c3350cc1 0x2382034c4370e7a))) (q (q (w 0x1ce30286070ca6 0x22633b85190681 0x22415d856505e1 0x1cc315823f0b42) (w 0x1b1c3b488c5105e 0x25f436582330eae 0xcd4268889d09c2 0x17cc46e408984ee)) (q (w 0x1114152862b0b12 0xcd404487a300e6 0x1b4c172890104ae 0x1ce31086c70ed2) (w 0x1e0a044c1590bbd 0xa0a00cc0190036 0xbd204cc04d009e 0x28e11286cf0bf6)))) (q (q (q (w 0x19ec4b583fb0971 0x1d5431440a591ea 0x2f9c0d08dfc8163 0x11c20882368167) (w 0x1a2c38783bd0036 0x15bc07285df0cc6 0x20844538939114a 0x18bc4374047938e)) (q (w 0x1d8c3fe40cd90be 0x35e3fd88050ff2 0x190206dc0cd10c1 0xdcc03e8199009e) (w 0x1bec5228449112a 0x1e04084891712d6 0x25f43a3865b0d16 0x217a03ec39302be))) (q (q (w 0xc9434640e3890a 0x39e068872e81cb 0x134429a883b0165 0x456233873881d3) (w 0xa8a08dc4791af9 0x18a2091c1f703ea 0xd2443041278b12 0x1d5c70d883f0216)) (q (w 0x4ce00a84850466 0xd3c32f850718e9 0x4f64bf8335069a 0x1eba0a2c33b0c85) (w 0xf7c16483dd003e 0x176c4348ab90052 0x17c469085e70b86 0x114a014c863084a))))))) (q (q (q (q (q (q (w 0x1ddc1248a7909b6 0x1114014886f0a1a 0x7427882a50552 0x218c43689030a5a) (w 0x140437c886102b2 0x1ca437e867f084a 0x1a0404381230ade 0x217c0c8816912fa)) (q (w 0x57e6a687948297 0x1e5415284710051 0x78400e82a902b2 0x218c04385010faa) (w 0x1782014c97d1026 0x281c315833b09ce 0x1ee43b3825705ee 0x181c36387691026))) (q (q (w 0x224c6f8416190da 0x21bc5e981611a12 0x8cc36e89770052 0x52c2b8886d12fa) (w 0x58e2a985a68053 0x52c0c880290362 0x6f468487c08053 0x217a0a5c19106aa)) (q (w 0x1a5469340298052 0x4da0b9c6d30f2a 0x5340a3803501a6 0x6440a5826481a7) (w 0x1e546ac8c8e826f 0x11cc3ec81e112fe 0x2184431881310da 0x51e014885b1416)))) (q (q (q (w 0x5f20a5c02910b5 0x135c6bc806b015a 0x118c1d589570832 0x21746fb80b280d7) (w 0x1f643ca8c8f00d6 0x21b4430847303c2 0x23ec0c888631026 0x282c0a385590296)) (q (w 0x6a4421406b8296 0x68c09940ad911e 0x1ac42d8a0b0ae2 0x138c3dc40298052) (w 0x21b40f083db0f2a 0x2172035c56f0e1e 0x218407481338346 0x15bc394886310da))) (q (q (w 0x1aa014c0290296 0x8cc3ab88971c36 0xa4332885d090a 0x281c43740298296) (w 0x1872035c86d053e 0x8b2074c65307ca 0x37dc29a41478b2e 0x299c34e414b90c2)) (q (w 0xa6014885e829b 0x1a240dd8d0908b5 0x64408f417d8322 0x19c2014c86b0052) (w 0x68c6fb41838a42 0x61e0f08794830b 0x2b12099c4d10265 0x1e54280807715ca))))) (q (q (q (q (w 0x15bc37e885b10c2 0x111c28d85448317 0x27d425485028343 0x69659f855f005a) (w 0x1f64449851f0ee9 0x13bc0ba41af90de 0x21bc5e98bdb0d46 0xa9415482a7034a)) (q (w 0x53c6e5801d0916 0x21b443085010a5a 0x644431881310b6 0x1c8c4be86dd0b52) (w 0x37da0d2c0290d8e 0x6441b041bb9bf2 0x73e1fe86b2837f 0x233441b81e10f55))) (q (q (w 0x1adc6838ab883a7 0x5120eec1db0066 0x95c3b484e10672 0xa7c40986c700d6) (w 0x516436886f0c0e 0x2720d2c1a510d5 0x111425d41e98342 0x18620f8c9a700e2)) (q (w 0x7c428241138226 0x217426886190406 0x69401483f90346 0x2920d2c86110da) (w 0x1dbc03741f18216 0xfc58387d48403 0x37e45ad8c6b0d9a 0xfe10083f307fe)))) (q (q (q (w 0x806282814f0a01 0xa40d2803f10d5 0x1f546a68dd4807f 0x74e42e888f03a6) (w 0x1f540f0815f1965 0x216c40988630322 0x5ea01fc1a5007e 0x1b840678c7f1a12)) (q (w 0x123c2818a810986 0x2b82067c06f070a 0x1ee40f884dd0d32 0x21bc10f8d0918a6) (w 0x6a40ee817282f7 0x20fc14f810b02f6 0x33c0e9885d10b6 0xa40d28191007e))) (q (q (w 0xafc2b4403f90d6 0x33dc5058254819f 0x2eac48880130c32 0x5ce1fc8203045e) (w 0x1c40b9829f01e9 0x53c22f8a110886 0x80c2828461075e 0x69401f83f90c32)) (q (w 0x6440b4403f8052 0x2cd20b9c03f01eb 0x6440b14035806a 0x6442d141638362) (w 0x1f320bdc173007e 0xfc0b98163037a 0xfe0b9817b1a9a 0x114a0b9cdf700d5)))))) (q (q (q (q (q (w 0x34c4275802d093e 0x7429582a5003e 0x23cc04383d90916 0x53c0c5852d0a0a) (w 0x140459f86fd0e52 0x1f644be81af17ce 0x204c42d886d10c2 0x1e120bdc02910c6)) (q (w 0x10c4e484670cd2 0x8bc0fe82a9054e 0x42417e80cb1c36 0xcd44db80ed0206) (w 0x23cc164893d05aa 0x21740cf86530e8e 0xa424784930952 0x2c14016410388f6))) (q (q (w 0x2cfc52a81031682 0x40e01f85590052 0x45c003848f1651 0x2d02003c3e5005a) (w 0x1c08bc381160a 0x156459f893f14aa 0x2d6c69a8814800f 0x1dd40dd8795066a)) (q (w 0x53c430868b0f7e 0x27620c5c86d0a02 0x205423d80430062 0x1c640dd8e0716b6) (w 0x142c27786910e7a 0x13b42b881210316 0x181c430886302fe 0x26dc36387690a02)))) (q (q (q (w 0x2a5a018c86d0e8e 0x5840188df7024e 0x1ca43b48bd30a5a 0x2f9c30386c70dba) (w 0x21b4430886f12fa 0x23ec003857110b6 0xa401f817b0ab2 0xc41bf81168063)) (q (w 0xc601f85590052 0x2c1459f821114a9 0x51452f41178ab2 0x4864368861107e) (w 0xc40148571022e 0x79c0694127807e 0x36dc15285e708ea 0x95c06582ff098e))) (q (q (w 0x12a41f28653066a 0x29545a083810956 0x49c0b98b3f127e 0xa40c8803102f6) (w 0x6440b4886b007e 0x114c26d85428063 0x198a069c1a10a5a 0x16c428a83dd0212)) (q (w 0x8a2093c24117b6 0x20428a84f70d5a 0xc4409380cb003a 0x2f8c23f83d9062a) (w 0xb9434085710c7e 0xf140344127817a 0x281c28b8629062a 0x2174093886f0c0e))))) (q (q (q (q (w 0x1a2c3c081250822 0x21844348185102a 0x1542b888631026 0x2a64363876912fa) (w 0x8cc3a080290ab2 0x1a601f803110da 0x234c13b860b09c9 0x1e0452f86610de2)) (q (w 0x21840c2883f053e 0x18a2092c5711026 0x492093c46f078a 0x21b44be86dd00d2) (w 0x66a018c0f50062 0x53c2ca4069820e 0x1c08141258bbe 0xfc2ac88fb0052))) (q (q (w 0x1bc23286c2800f 0x121c41841038a92 0x1bf442d879500ee 0x152422284710ade) (w 0x18a4303886e828b 0x16243638769028a 0x2cdc081885d152e 0xc42ac886d000e)) (q (w 0x1e4358029007e 0x1e0038d010061 0x15407380311416 0xfc2ac8a990052) (w 0xa7c12b4007800e 0x12a415e865281cf 0x2cfc08b8a551682 0x40e003803f0052)))) (q (q (q (w 0x40c449800701cd 0x204c067885a81cf 0x5fc34f86630bbe 0x2a468484c70136) (w 0xc401484ed01ce 0xc4505886b000e 0x35343dc400790d6 0x7040de80298f2a)) (q (w 0x1d22003c031000e 0xe4418b801108ce 0x240c1ef81cb00ae 0x2184434883f0fc2) (w 0x217c409885b10da 0x15bc33f86c70e46 0x156c09782330e82 0x2a9a018c63f000e))) (q (q (w 0x80204dc0070ab6 0x20fc02b8003080a 0x26c42d886d10c2 0xc60038031167e) (w 0x21b4067c4830351 0x81a081c03101cf 0x81433b84370a32 0xb342ff4117866e)) (q (w 0x45c0a2c3410c16 0x11fc110827709b6 0x1f8452f86610a5a 0x21b4430829f10ce) (w 0x18fc431881310b6 0x1b1c39186d305ca 0x40c3a389b70eda 0x101a018c0070062)))))))) (q (q (q (q (q (q (q (w 0x8d43648a8f089a 0xc0f0879508c6 0x21b4409886300ae 0x2d7c0aa87d88007) (w 0x217c430881310c6 0x40c0bf81448207 0x9dc02c84db09c2 0x297c1108661054a)) (q (w 0x18fc001883f053e 0x218440988630062 0x1b743f0886710d2 0x26dc3b6886d12fa) (w 0xe003809b0e8e 0x1b24547898f0ded 0x7843ca8463046a 0x21b4409886300ae))) (q (q (w 0x286c115410390d2 0x19542e185ad07b2 0x198423f83351bee 0x2cfc081883f053e) (w 0x8cc36e87410006 0x218443487e112fa 0x26c018800710da 0x156c02d400390d6)) (q (w 0x14b426d85468063 0x181c286813f0eee 0x21b4437885f10b6 0x1b1c3b9872310c6) (w 0x1162081c00310c2 0x53c05f85030582 0x51617287d50a02 0x20fc14f87170945)))) (q (q (q (w 0x34c5e986c1028a 0x21bc433885b0c0e 0x1b4c431881310da 0x26dc36387690e46) (w 0x40c00380030e8e 0x151a081c8610b52 0x4fc3bb84db09c2 0x51636387730a1a)) (q (w 0x181c0a2803110bd 0x21b42d4886310de 0x40c0018861000e 0x171415684508063) (w 0x34c23e81750f46 0x1b0435d86e509de 0x1e8a081c6bd0d7e 0x168426d84d90816))) (q (q (w 0x884035862b0676 0xb0417283090cc2 0xd442ff80c90206 0x1db44db874117a6) (w 0x8cc36e87290ed2 0x15bc3c286c70e8e 0x219c3f0897d0c0e 0x204c436886910de)) (q (w 0xc4001800710c6 0x12c1fe400390c2 0x1f9468487c88063 0x26e04d886e8207) (w 0x1e440a78abd00dd 0x1be6848077154a 0x1e540378a0b10b5 0x1be2b7867f1a9a))))) (q (q (q (q (w 0x217459f812d14a9 0x6446e584ff0f22 0x70c14a89a8825b 0x34a424085890b86) (w 0x7ac0964155854a 0xbdc0f0879502aa 0x19fc19a806f0ece 0x21a440988630ade)) (q (w 0x35340c3406f90ce 0x204c03782570ece 0x1c04d800310c6 0x10ba037c86b10de) (w 0x170c03b8175081a 0x17bc3ca844510b6 0x13640f585f31a52 0xcec15284df0b12))) (q (q (w 0xbdc503862b1126 0x18fc3b387b904ae 0x15bc37e87690006 0x1b1c3698bd30c0e) (w 0x1c433881300de 0xc54291850880ef 0x95c06587750c92 0x1dc68488930fb2)) (q (w 0x181c3b9863f1026 0xc2d4886d17a6 0x1de03786c70da6 0x1af432485c70d49) (w 0xc5468482c11126 0x218c31f87670612 0x2c840ba409b9026 0xcec25084d90b8a)))) (q (q (q (w 0x26c12b8a070c56 0x1d045e985ff0192 0x1b4c3b48773136e 0x1b1c3a382330f0a) (w 0x204c43388690fc2 0x1dc436809b8c0e 0x21ac03780070006 0x136c21b874c8007)) (q (w 0x1a2c20583c317b2 0xf6422140078f46 0x1de556878480df 0x1e92081c103116d) (w 0x4b645b87c91a9a 0x214c45d83590f51 0xdb4222861882ab 0x5ce19d80ca82c3))) (q (q (w 0x117c50a85a5092d 0x106286804082eb 0x14542338bdb08f9 0x1b1c3698bd300f6) (w 0x5fe5ed865e82f7 0xc68080f50005 0x64427185a68007 0xd601a821481eb)) (q (w 0x32a0b1c1630b75 0x61660b82a5034e 0x296a0c3c59306dd 0x6140c3818b838e) (w 0x2520c2c0030b26 0x61e49886330c26 0x29942b5824f0261 0x62e2c9818a833f)))))) (q (q (q (q (q (w 0x53c14680af0319 0x12b42ef8357089e 0x365c54d80ed05ba 0x15bc33f8d610986) (w 0x17f2057c003012a 0x26dc54d860501c6 0x21741dd85550e8e 0x6140c3818b015e)) (q (w 0x328a057c0030b26 0x29942b5813116c2 0x248c04a40e38b26 0x2bc5d440e381c6) (w 0x48c00e40af8006 0x2bc43541858d02 0x217c09f886e815f 0x1a604180688317))) (q (q (w 0x1d2423383970a55 0x1d0448181cb0722 0xc5c391867f0dfa 0x1b1c2b783df0466) (w 0x219c42d87e110d2 0x156c31f812f1026 0x2a3423d8a4c8107 0x17a4331885d084e)) (q (w 0x6362b7870f027e 0xedc24f8011149d 0x2a34262871b063a 0x2174084819c8023) (w 0x63407681950022 0x11243228b5d02b2 0x15bc09f867f0e3a 0x219c437885b0a1a)))) (q (q (q (w 0xc04188631026 0x2184435885f015e 0x26bc0a386248023 0x2b146c483d90716) (w 0x1e54222801d0dfe 0x61c4988b61054a 0x164c4098863182e 0x2be6b085028107)) (q (w 0x25044498b5b1289 0x8bc5bb414790de 0x51c28f87d9128a 0xc2c984ed015e) (w 0x3714659414790de 0x20c0c881470faa 0x216c0c88dcb0006 0x2a6c64384c28107))) (q (q (w 0x20c5d48002828f 0x365a041c01110d6 0xb3c3a7418d85fe 0xf642fe86030b5a) (w 0x1f84281850508f6 0x1ae404a8d2110d2 0x18fc3a389b71026 0x42432c809c812b)) (q (w 0x25442e807d1986 0x1e5415282a9054e 0x74245814f017e 0x372c28087d503c2) (w 0x25f440988630322 0x256433856f0dfa 0x2c6c35c8b5d0059 0xe5c2bb409d8ab6))))) (q (q (q (q (w 0x17f4301852b0c1e 0x140c282847b07b2 0x27443487e10132 0x14043ea814f017e) (w 0x15bc37e881305ca 0x219c4378747136e 0xfac29f8546813b 0x1cec3028aa10aae)) (q (w 0x37a4267845516fe 0x217403e83930992 0x25443781a1013a 0x1bf4387876d0e82) (w 0x1d1c11987230ee6 0x204c43386c70ade 0xc276862110c6 0x2564c0897e80fb))) (q (q (w 0x21ac041807d0021 0x3b40a3401190b6 0x44430407d849e 0x61c2ac80e28023) (w 0x440df40838b26 0x28fc64786088023 0x184c50785d50c6e 0x276536802d00a6)) (q (w 0x38e1c58b3b0a55 0x130c262848f0cdd 0x4962688124828f 0x9d433189b10f01) (w 0x6966b08910833b 0x12320ddc30d0f71 0x6fe30185ff094a 0x706455804111b5)))) (q (q (q (w 0x71e3ea8ca105e9 0x41c080866b0735 0xaec1ee41d38216 0x198c17a8081057e) (w 0x262a0eec7470cf6 0x1f14026827107fa 0x4040838195079e 0x217c2f4885a809b)) (q (w 0x181c0a2420190ce 0x81e2428a4c828b 0x16241c588f10875 0x1f844da886713c2) (w 0x217c0a5886e8423 0x85626887768297 0x293408681050c71 0x21bc10084490eee))) (q (q (w 0x15bc387885b0316 0x1d1c4db84851c36 0x8ae24a83d08453 0x802116c4951439) (w 0x21b2117c7b901fe 0x6ee42e8deb0376 0x5211bc00b0a61 0x926269823d8346)) (q (w 0x21aa126c0030fe9 0x1bc2127c55b154e 0x52a128c4d11a16 0x1c8c4498c51001e) (w 0x1b1c12b84630232 0xc4168795139e 0x21ac127824d084a 0x8c6fb400f8612))))))) (q (q (q (q (q (q (w 0x16343ca88d30297 0x224c06984a3055e 0x297c36382570e46 0x218c433886f10b6) (w 0x93c12683091026 0x281a007c861001e 0x1344127886f0612 0x21b4430800f046e)) (q (w 0x93e6898794801f 0x21ac1848253905a 0x1ee212ac24d001e 0x4d4126800f19aa) (w 0x95411b897d0d96 0xf32007c86d10ce 0x95631d86371672 0xb2130c2e506c1))) (q (q (w 0x73a132cb971716 0x7dc139825f0182 0xbbc1798049002e 0x73e11287c51232) (w 0x95617f82550029 0x15ec23585891689 0x1314261838b08f6 0x25f436582f501da)) (q (w 0x13a2135c7470eda 0x4ec1014271893e 0x9ac00a413b87f2 0x29340ad83e88407) (w 0x5424287710992 0x1c41f7802c84d7 0x130c40a86630922 0x1040308235009a)))) (q (q (q (w 0x25f436585a9172e 0x89440987470eda 0x16c42f811910ce 0x21ac2ad814910de) (w 0x1ddc1e1826b001e 0x16c3ca885f0316 0x21843fa886f0ada 0x16a4172881310c6)) (q (w 0x5244be8917084a 0x106007886b0ab6 0x12442bd85891469 0x131426188150716) (w 0x25f436583ad00c2 0x18a030c7470eda 0x5424289050992 0x11141e18b9f00c2))) (q (q (w 0x217c0c5850d0eee 0x219c437805b044a 0x16a4172886310c2 0x21ac2ad8149084a) (w 0x36a020c041001e 0x543dc8de901fe 0x217a030c86105ca 0x18e430886f040e)) (q (w 0x1e544e78463087d 0x218403181d907b2 0x5a40c88237084a 0x1042ad814900b6) (w 0x21ac505886b001e 0x2d7457a802c8083 0xbdc264809e81b7 0x17cc1b982a5112a))))) (q (q (q (q (w 0x1fc2c484450892 0x302c0d0842d010a 0x216c43783930c82 0x1c8c409886310ce) (w 0x15bc38786fd0d8e 0xf6443087470eda 0x36c00a8b251512 0x10400782e51636)) (q (w 0x984435855b012a 0xc744a48270813f 0x2d740118a8d1126 0x112c22480150f2a) (w 0x62c0d082290eee 0x218c42d885f10de 0x1b1c391862105ca 0x104130809f10c2))) (q (q (w 0x21ac2ad8095001e 0x10cc0388110813f 0x2a244cb83d9102a 0x1e54592839302ca) (w 0x5a4433824710b6 0x1bf411b81b10ab6 0x75c0f781d90ade 0x2412088c09f0082)) (q (w 0xf84086810502ba 0x21bc03182010a1a 0x444409885b10be 0x15bc38781d1038a) (w 0x156c04a809f046e 0x27e430886b0082 0x44643386cf10b5 0x27609781b30139)))) (q (q (q (w 0xda43fa81df1125 0x25c3ca82ff01e2 0x1534222846508e2 0x2745ae8549151a) (w 0x1ee204bc85b0ab6 0x1e5419e8d4d1292 0x1a45aa8d270b0a 0x1c3c4be89170216)) (q (w 0x1a627688130ade 0x77c3dc88931291 0x153403487f503c6 0x1834325406990de) (w 0xf1c4498ded06c6 0x3fc08681051a12 0x80411784850ec6 0x302c1c9806910be))) (q (q (w 0x216c04b886f002a 0xb94409886310ce 0x25404f853d0c42 0x1dcc369855b10d6) (w 0x1bf44be89170d8e 0x1db42b7871d0e1e 0x3e00780410e8e 0x3e0078d01013d)) (q (w 0x13441288a071019 0x6c42a985108083 0x1a468480a080d3 0xb94073812080d3) (w 0x256435800f0ae2 0xb9414f82530fe9 0x254435800f007e 0x25e23180fc812b)))))) (q (q (q (q (q (w 0x21846fb825100d5 0x8dc005886d053e 0x27604a886b05ca 0x1fd40058cd50375) (w 0x27404a800f007e 0x305c0c386aa807f 0xfc435859303b6 0x179402f4095801e)) (q (w 0x278c0fe405f812a 0x1bd401780af045a 0x164c0d681a50afe 0x3c04a803f00be) (w 0x16d42df402f8bae 0x320c30b8a9a80bf 0xe0c23a82b3005a 0x21ac0d28a9f0792))) (q (q (w 0x3c01f8095005e 0x25401f886b00be 0x21aa017c02f001e 0xfc01783f30b7e) (w 0x1842017c095001e 0x2540308d970b36 0xfc43581a3005e 0xc94098405f801e)) (q (w 0x21ba030cd970b36 0x18443dc409d812a 0x111409585f71b2e 0x25043d183390676) (w 0x218442f885b0a1a 0x17c04e881310c6 0x21ac017803f001e 0xbc030875e805f)))) (q (q (q (w 0xbe01f800f10d6 0x1cb417f86dd01f1 0x217c28685451b2e 0x2540d2886110de) (w 0xa2453284450ba2 0xfc4358bef04fe 0x18d202fc02f001e 0xac4611861f0156)) (q (w 0x21ac5328bef054a 0x254007803f00be 0x1c5202fc02f0426 0x2fbc1c182b11036) (w 0x23a204ec86b14ca 0x118c14480d51b7e 0x29945f78d6b0116 0xbc007803f10d6))) (q (q (w 0xbc04e805f0362 0xbe04a800f007e 0x3494449871f0ef5 0x17e130802f012a) (w 0xbfc13081df043d 0x3c02f8d970a9a 0x340401f802f012a 0x83446b400f805e)) (q (w 0x1a9415f89c2805f 0x37424c403f87ba 0x17e28181890956 0x380401e83df10b5) (w 0x25540b2808d10be 0x11fa045c869029e 0x52c02c408d89a2 0x20b412688610f2a))))) (q (q (q (q (w 0xc244358a5f054a 0xf7400389a8812b 0x19dc2c5801f0a32 0x26d44d680c10576) (w 0x218c43487e10fb2 0x894179892b1026 0xc2400782e510ce 0x1d1c3b6897d0d96)) (q (w 0xaa415382330e82 0x45c3ec400794be 0x4cc42d881310c6 0x1c02c84db09c2) (w 0x95c31f809510c2 0x21ac2b787290612 0x297c15482a7054a 0xe2c04b400790da))) (q (q (w 0x7644f081110f2a 0x218404ac8670fc2 0x25e007823710d6 0x1c12687470eda) (w 0xed46138b4c813b 0x3b44cb80910462 0xb942ac80a50116 0x1e542c4886b001e)) (q (w 0x91c6fb81d91b62 0x6c412688610ebe 0x1c743a382370016 0x27436387690ade) (w 0x932003c86d000e 0xc24435800704a6 0x1443dc408b90da 0xa2028cd091a26)))) (q (q (q (w 0x1443ec81c9039a 0x21ac12680070116 0xa615d8340800f 0xa2028cb230b21) (w 0xbdc17782770552 0xa64be86cb04ae 0x22e12d82a71231 0xbdc0148337056d)) (q (w 0x18fc3f0828104ae 0x89443188130c42 0x22c3a389b70eda 0x219c003897d0d02) (w 0x328a048c00f10d2 0x27e2ac809d8a4e 0x21ac00782e50122 0xb9404f4091800e))) (q (q (w 0x1e4358007001e 0x1d1c3b6809702d1 0x2440d8854d0122 0x8c3ca4007800e) (w 0x218466b8df7035e 0x1c172886d00d6 0x1b1c36980030fea 0xbdc19c82b68007)) (q (w 0x1db436386d306d2 0xc146a040238e8e 0x22c01183010123 0x1f84433886f044a) (w 0x1a04409886310d2 0x1c3a3876d12fa 0xc3108097801e 0x218404a8168813f))))))))) (q (q (q (q (q (q (q (q (w 0x1db404f823710d6 0x26a04ac00f0e8e 0x25443780970c42 0x84204bc00f000e) (w 0xb943f0811108be 0x1d1c3b6886b012a 0x25c11b800f000e 0x21b466b824e812b)) (q (w 0x93443586c70da6 0x29e41c340038006 0xb946f7806a812f 0x21b4001800b000e) (w 0x1ac680800280d7 0x21ac2ac8d7a8007 0xc1728095000e 0x2e240164003801e))) (q (q (w 0x2694016400796ba 0x123c260400f96ba 0x23c02b87fe80d7 0xe001883e80af) (w 0x23e001835f0499 0x2562ac80f31af5 0x156c0a48b57001d 0x2a3c1ec8062801f)) (q (w 0x46440a800f10ba 0x784222879516ba 0x218442f886f027e 0xd84010881310c6) (w 0x156c435814900b6 0x3ec435400f811e 0x2a3a02dc425011e 0x37e42ce85c313aa)))) (q (q (q (w 0x6141528cc10902 0x1e542318ba700e2 0x219c3f0881503c2 0x84409886310d2) (w 0x15402d886b06c2 0x1db4119874112fa 0x86007808f0e8e 0x10d4250860d0b55)) (q (w 0xf0c20584510e02 0x78409f87770a1a 0x21843f0886f10be 0x1094409886310d2) (w 0x3c01082330e82 0x1c40c2400f80b6 0x330447882a5087e 0x25f40f0879508c6))) (q (q (w 0x23c2c9881310c6 0x21ac0078149034a 0x37a40664021811e 0x371442e88611966) (w 0x68c1b081490042 0x3e047886b001e 0x1fd2010c8f1087d 0x3e4358a0b001e)) (q (w 0x3a02dc1eb0fa5 0xd7c007800d02d2 0x35343ff400d8006 0x460068010801f) (w 0x224c06582ab02bd 0x34240018323130e 0x18e435824d0022 0x1522047c00d10b5))))) (q (q (q (q (w 0xe2c0478375088a 0x3447980ed098a 0x19fc27f40118022 0x217400680630ade) (w 0x3608f87f50022 0x902008c93f1875 0xd7c00140638622 0x361a28003801a)) (q (w 0xa047c3430005 0x99c001409b84c6 0x2860bc8002813f 0xa052c1770005) (w 0x5ac00140ab82de 0x3560b38002819b 0xa06ec3330005 0xd6c00140e78696))) (q (q (w 0x3f61ae800281e3 0xa07fc3310005 0x2c9c001410d865a 0x45e5e580028223) (w 0xa08cc9fb0005 0x3124001411f96c6 0x4ae14980028243 0xa097ccef0005)) (q (w 0x1cdc00141318c9a 0x52e36c80028267 0xa0aecabf0005 0x2d94001415782ae) (w 0xe05d800282bf 0x304061894b0c05 0x2f442fe40bb8202 0x2362060c94b10ae)))) (q (q (q (w 0x297c3f940c39c12 0x74c39c8aa082cb 0xe2c2c141678a42 0x2ce26880b282d3) (w 0x33606680d50415 0x5ae01089990881 0xcf432f416f8aae 0x5de05487d710ae)) (q (w 0x210a0bcc1651015 0x21443eb885714c2 0x1f4a0c3c8470152 0x202c3a1880d14ae) (w 0x66400b85de8313 0x1c820c5c56f0cfe 0x6e20c8c0a50142 0xa2c4d58973090a))) (q (q (w 0x6862b7870f002a 0x19e209cc1391091 0x1f5c4b988490a3e 0x82a0d6c85510ae) (w 0x1a7a050c0a50142 0x1d1c33d82ef0fc6 0x6ce18982f8835f 0x207466241b99012)) (q (w 0x8dc01d88091186 0x6ee3a3867b0372 0x136331804d0331 0xcd40e4c2b901b9) (w 0x7465fb8ce6839b 0x2f6c0ebc4f70195 0x331419480890602 0x370400a82390216)))))) (q (q (q (q (q (w 0x2b5c20988ad04ca 0x13443f808114de 0x1d1c33f867d0cf6 0x6ec2ad856f0cb6) (w 0x214c40488c91066 0x7662d488c311ae 0x2ec083833707b9 0xbdc01282570552)) (q (w 0x19c04582810052 0x1e0c3ab867d0e6a 0xbc46e82330cb6 0x214c46b88c303b2) (w 0x18fc41988c91012 0x812012c1bb0c42 0xa014c8ab093a 0x76627b8259017a))) (q (q (w 0x77e15d830105dd 0x2f6c065833b19cd 0xc5c1fa85150d62 0xfbc4568ac107b2) (w 0x21fc040807b0276 0x23942d4804d00e2 0x202441981e10f52 0x4ee32d867d1192)) (q (w 0x237404580910045 0x77c09d8023805e 0x19fc33e87350cf6 0x230c2b7865b0e8e) (w 0x232442988d711ca 0x18842ad80251066 0x17a012c5bb0376 0x340429b853301ce)))) (q (q (q (w 0x1952048c00b0362 0x156c4f585cd021a 0x163c31541bb804a 0x272427087390c16) (w 0x4b4027847f0a42 0x2ec07b85af0b62 0x195433181990b86 0xcd41538299052a)) (q (w 0x335c3308a5f11aa 0x894111821d0612 0x15bc33f81f5197e 0x1d1436387690da6) (w 0x78e3a389b70cb6 0x2f6c49582bf0a29 0x7be41788df118a 0xf6403384431031))) (q (q (w 0x70c141838b0ac6 0x21c0f785570f06 0x19f41e7891900e2 0x1d1c33d81df0cb6) (w 0x70c2b183dc83df 0x13405d81070552 0x15bc33f86630f8a 0x1d1c33d81df136e)) (q (w 0x30c14041fd83ee 0x32c52f8273119a 0x7dc0fe829705ee 0x26dc32d873503de) (w 0x145415141ef8e8e 0xafc5ed810707ba 0x24ac52f823905e6 0x236446a8cbb0612))))) (q (q (q (q (w 0x77c0f7882b1182 0x19f431f81db03c6 0x78e3a3867b0cb6 0xcd4065806306d1) (w 0xa0c2e1840f0caa 0x1b1c369863f1352 0xa6c14a818480c7 0x1af418785fe8403)) (q (w 0xf74000810f0c16 0x210c05d801f0726 0xa9414b8cc10cc6 0x1d1c4db86c70da6) (w 0x974407856d0f26 0x16342c4857d10a2 0x25f442582010af2 0x213c32d87351296))) (q (q (w 0x210c038855c821f 0xe2c08782d9003a 0x1e4c03182010afa 0x252c42a88510ada) (w 0x78c407884b109e 0x43e32d873512fa 0xbbc19a82590391 0x1eec4ce822500c6)) (q (w 0x1fcc40588070e86 0x19ec08787ef100a 0x18e01281bb0e8e 0x14c16c82a50abd) (w 0xac2e68c3b01e6 0x35c444540538296 0x1e3a0ddc7a71936 0x19c2e188190902)))) (q (q (q (w 0x37243c189a90ac6 0x21c03a82a50376 0x72611283cf1232 0x372404585630501) (w 0xa5c0dd82f70aae 0x7dc0fe808700ea 0x19f431082250392 0x1d1c4db865b0e6a)) (q (w 0x72620e87c88377 0x1e946b888890cce 0x20ac4608cbb0ada 0x25f431f81db0376) (w 0x103c23388828377 0xa8c4d48283044e 0x4520f1c65b0cfa 0xa543c18d11072e))) (q (q (w 0x26415482a703c6 0x1f5404382d9017e 0x252c42880f30a02 0x18fc0dd880f109e) (w 0x45632d87350c42 0x4543f981db1c09 0x156c031862100a6 0x14845ea4053804a)) (q (w 0x1340ef82f300f6 0x20ec468830914be 0x19ec2b7867f11ce 0x132031c2250e8e) (w 0x19f42b7867f0246 0x19406e404d8cb6 0x5ea032c09300da 0x15ec2be856303f6))))))) (q (q (q (q (q (q (w 0x3b408084c50716 0x204112865b0e6a 0x16a4026830905e6 0x1b63a3867b044a) (w 0x297c5ea852105e5 0x36d4442881903be 0x1ec04387470cf6 0x541848cc48127)) (q (w 0x8943a3867b00da 0x1b62d4805300c6 0x14544e48bdb02e5 0xf641c583170afa) (w 0x118c457843f0882 0x1eac0ef823915ae 0x233441b8c75111e 0x21c03d807500da))) (q (q (w 0x18c02680710102 0x52c2d48053044a 0x196c39a80250ab6 0x25a036c7470cf6) (w 0x456503862b078e 0x181c18486610472 0x230446c88db1976 0x1b4c3b4806d1056)) (q (w 0x940a580530d8e 0x454330406d8ab6 0x45618486d30ed2 0xf3c66082e70ff1) (w 0xafc0b9c0dd04b2 0x18ac49585890572 0xce43b4867b0ce2 0xa94153878d066a)))) (q (q (q (w 0x95c11c86c70e8e 0x30341128165105a 0x2744405880d0e86 0x1b43f78801100a) (w 0x156c012814b00a6 0x14ac5068db480db 0x1274027862b108e 0x89c25f85730aea)) (q (w 0x59642a884b101e 0x5940ddcd8d0545 0xb0423585ff08f6 0x2f6c5ea86af0d76) (w 0x6640c280bf054e 0x212c40785a90cc6 0x15bc37e867f12fa 0x196c33e86c70ed2))) (q (q (w 0xc5a0b2c747136e 0x118c423843f07b2 0x31b40bd81e395ae 0x2f4c0b280710102) (w 0x1b1c0f086d30f26 0x1fcc42b885517a2 0x1b4407884b109e 0x772036c053004a)) (q (w 0x19c12e825b0306 0x23842ab87830442 0x196c39a883b11a2 0x1d1c33d82251452) (w 0x8842b1820483bb 0x96c2ab8dc907fa 0x13405d810704ba 0x19f43318123079e))))) (q (q (q (q (w 0x28a44db865b0e6a 0x7f63a3867b044a 0x8fc12e84171a7d 0x1f141e780bb020e) (w 0x15e43a389b70cc6 0x81632d8735044a 0x1cf4382849d0919 0x12841e3858f0e72)) (q (w 0xbb4503862b08d6 0x1b1c3b4821d05d6 0x18aa103c1070c0e 0xa8c1ee830b047e) (w 0x81e1038a290542 0x5ec105c5630c55 0x1b1c3b480bb0612 0x2043038747136e))) (q (q (w 0x118c48f41fd83fa 0xbbc0fc81fc841b 0x19ec0ee830905e6 0x223a0eec2250e8e) (w 0xe2c03880870aba 0x7844f082050f56 0x233441b80c311be 0x30e32d873503ba)) (q (w 0x181c52f82a90229 0x20ac46088d911b6 0x17b20eec6c70186 0xa0c00c85c70096) (w 0xdaa025c3cf1352 0x34a431385f3088a 0x1f143fc82f3054a 0xf7400d8397003e)))) (q (q (q (w 0x28a42c482bf0096 0x372411089e10bfe 0x201c406899d044a 0x200440289d11016) (w 0x196c39a81dd0fde 0x6e3a389b70cf6 0x1dd43248415018d 0x31e0648577059a)) (q (w 0x31c113801f0f05 0x19fc33181990132 0x26dc2ff87730ade 0x196c39a83510e8e) (w 0x1dd2063c6c70ed2 0x105c42482cd0a16 0x1ec63681750aee 0x32406380710102))) (q (q (w 0x2f4442885ff06a2 0x30442b894b10aa 0x203c425884f0fe6 0x1da439a89b70036) (w 0x1b4363865b0e8e 0x80a036c053004a 0xbbc17a82ff0216 0x3263a3867b044a)) (q (w 0xf041cd82431989 0x8944f085791a22 0x321c1c58b6e82eb 0x42c00a84c3098a) (w 0x85a0eec22501da 0x7f62228c6308c6 0x80e32d87350cb9 0x1c456b81fd0881)))))) (q (q (q (q (q (w 0xc145ea81d683fb 0x1cf437781750ac2 0x188428a841708ce 0x21c33e807b0102) (w 0xaec15f85a9009a 0x1cd40ee82f30192 0x8943a3867b0cb6 0x7220ebc0c903f2)) (q (w 0x1e920e4c66301ee 0x21c03a88891ae2 0x75c65d81c90423 0x94036814b00a6) (w 0x6ac3cc41d78ab6 0xf6421787f91a52 0x96421c85c1088a 0x20143e283cf054a))) (q (q (w 0x85e0a58c0d0b3e 0x197c3d9833503b1 0x1b1c36981df0556 0x1d1c33d865b0cfa) (w 0x20043f78d710f1a 0xb1c00a41d98472 0x1e643d1878101b6 0x10e42228c63108a)) (q (w 0x76460287f91852 0x20043f7802b002e 0x85c112814b181a 0x75c402856f0dfa) (w 0x156c012805300da 0xac69e82f28057 0x8942cf87470cf6 0x52c0eb8805181a)))) (q (q (q (w 0xae012806d0ab6 0x48c02685570409 0x80a0ebc65b0cfa 0x5d42ab87a7041a) (w 0x145420b873d0dde 0xbcc0fc82bf05fe 0x1cd431081dd0192 0x8943a3867b0cb6)) (q (w 0x1ec043808100e2 0xf7402541d980ea 0xbd406282cb0476 0xf040b385df05e6) (w 0x20642ab8dc90f06 0x7644458891110a 0x75c040808700f6 0x196c39a8621044a))) (q (q (w 0x26f2025c7470cf6 0x95c3d283351a6e 0x321c31b82ff03c2 0x3dc00a87c90986) (w 0x198c5cc8cbb01da 0x20ac2b7867f0392 0x101a0b3c04b1182 0x2405b83b90456)) (q (w 0xa4400180b5000a 0x17c41c2828f050a 0x177421f84410042 0x32ec50a84630562) (w 0x1d410888890f4a 0x12c0b38071010e 0x8fc12d80508007 0x1da002c7c5079e))))) (q (q (q (q (w 0x1e643ff85ad0286 0x110c2228c6307b2 0x196c3a2873502de 0x20144ce880d100e) (w 0x36c3cc400980e2 0x170c2fa846918c6 0x10ac21480150b5a 0x30143fc8c951852)) (q (w 0xf045ca80050012 0x37244f085890716 0x2014403880d133a 0x26dc00187ef1002) (w 0x196c3a387350e8a 0x1b431080530056 0x7c2584003804a 0x11c41ba8849071e))) (q (q (w 0x61415285f3088a 0x25f43318199017e 0x15bc39486fd0cfe 0x203c42581e10f26) (w 0x1e4c6b8884318da 0x52c5ee8d5f03c2 0x263f9884b101e 0x183c2ff8b170c9d)) (q (w 0x1b4c425826f097e 0x1af43a389b70d8e 0x8640782270002 0x2f7463282a50039) (w 0x261200ec84b101e 0x7c1e0823f082e 0xae3c181c30542 0x26401580210039)))) (q (q (q (w 0x188433181990176 0x19fc4be8857101e 0x26dc32d867d0ade 0x21444a5884f0e8e) (w 0x2904231816e803b 0x74010c07118da 0x196c39a800910a2 0xc42787f310ae)) (q (w 0x942ad805300da 0x261b287c48007 0x2b5c220838b0341 0x21c0be846301ea) (w 0x169c263800900e2 0x1d1c33d82f30016 0xec11282370216 0x169c2ae817c803b))) (q (q (w 0x1c404382030716 0xbcc17f801d0012 0x42c11287470cf6 0x9400182370076) (w 0x6dc0de8102803b 0xc00e80519c2a 0xc2411d8d10803b 0x762029c9d30aae)) (q (w 0x1cf40be805301e6 0xafc00480870a2a 0x89417982f503f2 0x1cd411b803b0216) (w 0x1443a3867b0cb6 0x260018025003a 0x1043ff8d0911ed 0x202c09a87430f62)))))))) (q (q (q (q (q (w 0x1d1c33d803b046e 0x1074299401d900a 0x52c606801d0a9a 0x19a00ec1b10ab6) (w 0x41425a83dd140e 0x28a4110874305e6 0x196c39a88010fde 0x1e0c1cc87470cf6)) (q (w 0x118c4924053844a 0x1403889350882 0x1fe41c5805303be 0x372441a87830782) (w 0x19ec00e8807133a 0x89432d87470e6a 0x243f78801100a 0xc0d882370076))) (q (q (w 0x3b46ca4003804a 0x2f0417f863305e6 0x3312004c615041e 0x894004801516a2) (w 0x235c30a87470cf6 0x4ea004c0030366 0x235c2b7867f044a 0xc164855b0012)) (q (w 0x74a004c8531012 0x34ec0d9401d8782 0x8c4724025801a 0x6e431088331192) (w 0x19f41648225004a 0x202446b865b0e6a 0x26001800910a6 0x196a011c2250f65)))) (q (q (q (w 0xc9400340259466 0x65c56b802880db 0x8740b8833b1112 0x32c16c867f0446) (w 0xc164856f0f66 0x236c40288c11056 0xbb424e81be8053 0x198c5cc81990202)) (q (w 0x19fc37382230532 0x1de3a389b70ade 0x1ec28a852107ad 0x19f433d80770546) (w 0x1b7c10c865b0e8e 0xb240148bdb17aa 0x230441585a90006 0xa5c3314029900a))) (q (q (w 0x1b43e480f704fa 0x156c01482591802 0xa640280090006 0xc01485cd1885) (w 0x297c46c40298012 0x45205ac02900ef 0x181c05a82a90d8e 0x2364460882b11b6)) (q (w 0x2400180330052 0x37419a865e8053 0x8c12c80c90572 0x7f205ac6c70da6) (w 0x278205bccc11a1e 0x3241c582bf1392 0x20400182c903fa 0x1d415382a900f6))))) (w 0x196c39a85a9009a 0xa405a856f0e52 0xc98012 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(1,1035927981934231706),(2,19940590414599870601750506845298245646),(3,9298280541961672130741),(4,8855473083361042579488),(5,1761313),(6,16980091061),(7,711652863495634974),(8,9335174030106004004894),(9,14161666199),(10,14362787926),(12,58830784421895),(13,5111781311226121239386941592887328),(14,259990984923097718137762799626),(16,487326225001291229959941483439339528773647),(17,56628540211242),(18,3221569550),(19,931007081019835672894481694776),(20,581901338414083066620776210464),(21,50180790994983312051601730360246910986),(22,14228750536),(23,131957100691555),(24,14942200488369695350790),(25,139104396075189),(26,304928395736533251589588747347307732746273),(27,950359037580492934),(28,1053958324973297819),(29,12214255649),(30,70730683825116388485349511),(31,33798608172832755457072685920832505210084893409286),(32,596758129157171768144674881566),(34,1504313881341321230),(35,554663031952622188590629380118),(37,343046002966314916616013918814483222102047),(38,3911173644626761605134),(40,1035914782559182879),(41,3691789773490972307824217764061214),(42,14698537099),(43,569520125554949637804482895902),(44,72844274430684240670031904),(45,1013396787307986972),(47,66196584677129196416483481),(48,1121528813869957273),(49,623996737775917734027000545311),(50,792336033150962685012301242400),(51,307041472308928677687792549922),(52,132506251935777),(53,120410953392326),(54,9298280541961672106137),(55,113812742193227),(57,579392512302747952907630862368),(59,9150620944553017212960),(60,139102516641973),(62,9298280541963484323863),(65,1139547611097522321),(68,409845160357314579),(69,1360145918250639405),(70,9334597490184097824800),(71,12685058205),(72,1139531112852439073),(73,5030547668012388994062514292776975),(74,9187564044875917082702),(75,309516747887696143326615240738),(76,58830448975883),(77,15772000427),(78,9335174030110903517366),(79,15771984011),(80,120408671215750),(81,886458763679773548575596142614),(82,14698111123),(83,8523328107242841112599),(84,123707273224246),(85,14698127515),(86,6490997545790706143291930548224032),(87,9298280541963484356762),(88,7626485627525147442402328003878946),(89,299611716231630617951737217055),(90,616549151370972918231165304863),(91,2194797035212377517474649435739541577552047192280657952783),(92,563003285104230429),(93,111834272426507666664382483),(96,916151800548456154392152391734),(97,41875712501564385193057795292363227167),(99,11419330894640988916261227769081475593975781122062),(100,343046002844610548522466051393328511189023),(101,4026925088),(102,99516339675270),(103,9335137998007966294048),(104,16107921555),(105,1010265462141227400649450840096),(106,10537361555),(107,69521278372140895468978206),(108,116010692018355),(109,623997044324469261068536496332),(110,103366039781530),(111,36574286124867380446691360),(113,12323411438968116994079),(114,9187293788211378331798),(115,16980091037),(116,626472622171517553519457706134),(117,1135030262003892257),(119,450639494108667310295430193177),(120,183),(121,139104932995150),(124,96722773211589328304013344),(125,1139547611097325646),(126,159),(127,1400987),(134,1548459),(135,5132063720829772909810890320379935),(136,15772377227),(137,1139543212648259791),(138,68457777383740176032766089021243015200),(139,6973688968326947758134),(140,14698561683),(141,252563344724350982228952563718),(142,47834259308566),(143,16980467885),(144,14698561693),(145,20267163662),(146,66193153172863779785138198),(147,4192877687674215226488315389636610410433617974),(148,1349331213576606419231832020547063060069867543),(149,1085496714423672977),(150,1035883995830878224),(151,129207314800797),(152,1008893187882836001),(153,139103456174248),(155,119852807495711),(156,767597786022712930382746370079),(158,6490997545790706143305672766193696),(159,563003285842821152),(160,55497297290311987246705503494408912910),(162,37783396452459542014025760),(163,1040451924875903126),(164,139104932995279),(165,132506923581613),(166,7018327808829524591564149137809434),(170,8855256863291404902416),(171,139104328589480),(174,16980541597),(175,16980541621),(176,871580820129416288927610495008),(177,123705661595679),(178,337599157749727006118787115514178027380750),(180,109407514583062),(181,7261726632733512488302100442046562),(182,17594266632206),(183,7261726632733512488302100442079335),(184,247724370401951767),(185,291106374559475934086366775448119497163149239646404626),(186,490066097931795852258948433158642682028038),(187,96723363741593458931269664),(188,9150404802556759113758),(189,2535600812170365878114905330147334),(190,113254932422687),(191,122113314147677672334180384),(192,436943330464079867606855939024829863378959),(193,2028377149487147582856308617043978),(194,15975330754185635553294),(195,7018337715373740262531254800793631),(196,792357796619683900137452863518),(197,17594266632199),(198,136905372786745),(199,4026990640),(200,1035948321221427302),(204,1288047087694594062),(205,1288047087694561294),(206,4685749180629503872528556312748054),(207,1121528813870252177),(208,614085967375191322107532853279),(209,15503909071),(210,76171514199767063679688911),(211,139104396075069),(212,96723400707168341942788128),(213,1058470171944542378),(214,5111781306087448420074736876699680),(215,8486213926214160539698),(218,136904767307808),(221,91284894117778185890521102),(224,5111736738432681950130636503375898),(227,6288116491816483679071803713773590),(229,10551947481160811274251),(230,93468823625779),(231,767614102167490322867054633008),(232,6125550173816197136596717717995554),(234,515045622238861879591110434838),(235,4746653354683114629074428476252174),(237,139104395567159),(238,7261726635149445539989722988011543),(239,170427993727014),(240,450378656582459409),(241,328071251983070305361649577559199632842771),(242,1288047087694594065),(244,8276094665860160089354009089531936),(245,15100780689),(247,41210814522687075322221045887246008351),(248,15532703494002704834591),(249,7626485623293390492850671692644386),(254,479159448195191190274161405450473061875727),(255,94018043199622),(256,15975330751437326254111),(259,1267245035125516594835816905081483835206490323558226376918528323338246),(260,1842027226665984034),(261,1693419988130242616),(264,75264524637575024002457615),(266,4612231007314721300512),(268,194620672491619),(272,13208413748962376736809),(278,14698602643),(280,1040455772025569414),(281,416),(282,1085485721588998279),(283,704545),(286,127007486034006),(288,4575283464424284102690),(290,8671010166567827783815),(292,8523328107238746955801),(293,127008023109782),(298,916150893189882529582439407666),(299,4026990624),(303,1342130966025822218),(306,626472924366146532921159835852),(308,9298240006262598221958),(310,128654404575370),(316,247617327665864945761863802902),(321,58830449360938),(325,103371201177208931308200006),(346,9335169526511544434832),(347,59485386955573298366970994544970350626),(362,16980025523),(363,9298276029016866521177),(364,819698566112215071),(368,50033080918045),(371,1751943688038268943),(379,3758489632),(385,123617129618052973334986786),(393,9150666038282174070815),(395,409868250168680467),(396,1040445325590577175),(400,1080977720559673440),(407,1116978477548183583),(416,307039355139001662269479469084),(420,2069045967446364228017054028128278),(436,175925887434784),(440,2028456387322359838346022978994186),(452,61964384938171274156474513),(454,3758301201),(456,901329760961706433389148102732),(462,12027736546106405347334),(463,12027736550504451858438),(473,26599578134303431016497166),(484,1121528814205984944),(487,56628540162062),(489,391843406298734606),(491,1396146123604934675),(494,32342455257716895141478406),(499,12175256455500821782538),(504,1085496716369961130),(506,1787947744971800582),(507,1062978718434410635),(510,1823976541990764550),(523,1841990940500246534),(526,136905372278937),(535,1504246261309063182),(537,1504245711217672206),(542,1747451636638908488),(550,9335169526511208890573),(557,927827290380050463),(563,1751918947952836614),(566,199018785882147),(571,9150287688078612226075),(576,1085497266461343889),(580,409845160357371918),(581,436892599731879950),(590,14942272545964605792262),(595,17614339990117884059277381986131656736),(603,1540279456911474758),(606,1540278906820018198),(607,31133529438102815655477258),(625,123708950913169),(633,3357699275819103510550),(634,1558296054712647754),(636,1558296054712582170),(637,1558295504352788506),(640,43432857034778),(649,30238918754318),(650,1823976542863245327),(656,14351814606019314769930),(658,63140865400595676616466453327700787228),(661,1504245711217672223),(662,12987052816778052313120),(663,27202085446041802861789190),(665,123155906756641),(667,123155906789409),(668,963870386419859479),(672,3579078226799849906202),(673,1010265462141132823407404638240),(684,1917155),(685,1884387),(695,428),(706,389297983337212001704737635417069237452806),(716,1121523315976560841),(717,136904701190297),(723,86871082541087),(732,8744815151213861757070),(733,16107421729),(734,26297162157928485549760538),(735,9298280541963484356810),(740,626472924366164547869358022856),(751,17594266632214),(753,9298244509318241452204),(757,76170591488721168286089246),(764,129207314800774),(788,1693419988130267224),(789,1693419988130267192),(790,1693419988130136120),(798,9298167939323516395550),(800,463918595677175822),(803,1711436585663037532),(808,100954161428939081547038734),(811,819752444262350879),(813,424),(815,175925887369248),(816,1441218405239021600),(817,17594266599438),(821,1472695771055865862),(822,8634085119684489592865),(828,37783396411922746716946464),(829,3449143),(830,3481903),(831,3514655),(832,3547439),(834,113813212414094),(842,3383583),(843,139104396009660),(845,12987052816778924843040),(846,1117015865104793657),(847,30790016974870),(849,32947139636544433371283490),(855,3186987),(867,413),(869,3547447),(878,3547457),(890,76171514199764864320848078),(894,3514703),(900,711649014735487006),(903,3514711),(908,113652309244507546731610184),(910,3514715),(912,1035908187906162790),(916,3514721),(919,131951194357894),(921,139104395829436),(922,3481959),(928,3416427),(929,819742001720664094),(930,3481963),(931,420),(937,1116972981198831736),(940,1040455773166624950),(942,4280086028447740739658),(946,503638508511075218679651362702857299361826),(950,3449191),(952,10551929453568162258970),(961,58830784872486),(973,9298212975317508284491),(989,9150404802557564420126),(991,436899746691670033),(994,56628540211214),(1002,43432857034774),(1006,1116992773749678110),(1032,819735405792378934),(1046,3758358545),(1050,481941790816591927),(1058,1008919576832638991),(1083,131955220013071),(1087,131955221053455),(1099,203424282624101),(1100,7564011834922329391249),(1101,1116979579208007713),(1118,1117015863494377505),(1142,68722698223645),(1146,3449209),(1152,96723216208173269390852128),(1157,17044175241230),(1163,3547423),(1170,123155906691105),(1171,8043712770668483002454),(1172,1013423728900579470),(1173,1396182408629731366),(1178,132506252337312),(1181,544988887064903712),(1185,8634058098081557733406),(1188,32989040082969),(1189,1053968768856514614),(1191,1116992773346951200),(1192,1134987379708313724),(1208,1139543210299195573),(1209,9150593984536427307062),(1211,3416445),(1214,432),(1215,139104396075196),(1229,1035947767908458579),(1230,1053929181136314398),(1231,118207903088787),(1233,1135043459364593742),(1237,9150593986729276547159),(1241,1040445877024596103),(1243,3449203),(1245,101716705247376),(1246,1135033560404377661),(1247,131951999713295),(1251,50033685356566),(1252,29922832695026112912244742),(1256,1135043456143368222),(1257,1117021357562339383),(1262,136349642858551),(1264,1612345298024710199),(1265,129207784136843),(1267,131956429013025),(1269,1139543212648317098),(1271,136903225057464),(1283,68727597629496),(1285,16175079631),(1292,114363102093451),(1309,129207314784410),(1312,819734300642762767),(1323,1441220603993653277),(1327,66524144861216),(1330,1121528813870252205),(1331,12765709902292852490266),(1335,1139539913509298381),(1357,136905574195431),(1359,1121528814205984976),(1379,16617195862012337906097615151594356742),(1382,203426094669906),(1387,129207314800794),(1409,139104932503705),(1414,127008022667399),(1420,111838108835818465202454612),(1421,1085496717980950733),(1429,127008022642823),(1439,139104865886413),(1449,136905372786914),(1450,1540278906014392339),(1454,138555177181385),(1466,1139547611097555113),(1469,120410483581067),(1475,711652309847171095),(1482,1666400588180938805),(1484,10551929453568162258958),(1508,118211392749703),(1511,8043600130098720235574),(1512,1116992771535577142),(1513,1441220608355901472),(1514,1747451634491203618),(1517,1819509228529131554),(1518,819754099772031030),(1520,129206643695786),(1527,9187564045425672847533),(1528,10551947455322220896270),(1530,1040455773166624934),(1536,129207784546474),(1537,86871082917903),(1538,113260302041103),(1542,810742502202261534),(1554,932325396946477086),(1565,9335174030106943537182),(1576,1058466322915647630),(1585,1085491219281461263),(1590,927841589400092687),(1594,1116991675178483832),(1610,8486430102296889712670),(1615,927840490828922958),(1626,963870386016215063),(1629,1035926881885814886),(1630,1630414672786972714),(1634,11437373169657520111647),(1643,1441218404903288849),(1651,11143175551486863441958),(1663,1085496717511073962),(1664,1843233),(1667,9335137998015349260457),(1668,15100780697),(1670,136905372786805),(1674,767614100285683726121861111835),(1677,67133518578305132504567109716080394274),(1688,1085494517279621265),(1696,59485386955573298366970991795922845730),(1702,15100747921),(1703,1116992773615460380),(1708,1085494517682217105),(1712,1135044011470151891),(1716,75264524660127115389788336),(1722,65889777709046191922167814),(1725,76171514199766513923932342),(1727,9335169526509195460789),(1728,1116992772810154000),(1730,9335137998015349203089),(1733,1080983767805583387),(1739,136905372786872),(1760,131953476337832),(1764,1612347497450889271),(1792,1558295504688332826),(1794,9335137963375833579550),(1805,24830951459)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x145429082bf038d 0x20644428bdb17aa 0xc16480b50192 0x1ec04387470cf6) (w 0x2d62d48029009a 0xc1419d88cd03a1 0x7dc17b80cb14be 0x196c33e82250046)) (q (w 0xf5a064c5a900c6 0x24c44740f58202 0x27242be838b03fa 0x32415482a701ea) (w 0x21c03d8075016a 0xc164804d0102 0x1ca411285a90012 0x19ec32d87350ade))) (q (q (w 0x1ec205ac0290e8e 0x9641838c0100da 0x6ba064c02305ee 0x1ec41838949039a) (w 0x40e2ad8c0100da 0x4d624084630b71 0xbd4177810504a9 0x4d43fc82e7057e)) (q (w 0x40c12c83cf00e2 0xa941558bd50f1a 0xc164855b0192 0x26dc33d82250012) (w 0x20043f780290e8e 0x16240b940c9816a 0x2f5415c82bf0f1a 0x335c047862b054a)))) (q (q (q (w 0x6244e881791256 0x2004064880b0fba 0xc16480b50fde 0x1da436982250012) (w 0xa43a3867b0d8e 0xa600480030066 0x127425f86b319cd 0x14341ec84f9062e)) (q (w 0x2b5c2318847087e 0x20403d8c6d0676 0x32c424879300e2 0xb240bb81e1030a) (w 0x1fcc425880f0b52 0x1b4c2b7871d12fa 0x215c32d867d0d8e 0x36c3208014816b))) (q (q (w 0x1f5c58d812f1086 0x12740a9804f108e 0x203c2ad8227097e 0x2fc0dd884f1096) (w 0x19fc2d486630332 0x32632d867d0ade 0x3246368299016d 0x2f5415387930d5e)) (q (w 0x2d415281e117b6 0x203c00480030592 0x15bc39487f31096 0xa4427865b0e6a) (w 0x51456b8846816b 0x5dc0b2884918da 0x1fcc42585a90592 0x2f4442a86c70da6))))) (q (q (q (q (w 0x78c28a40b790ae 0x2f6c0388c6d1482 0x2d45e880b702ca 0x2400182c910ae) (w 0x213c3f9884b101e 0x2400180330052 0x97410e81828053 0x94150866304b6)) (q (w 0x1a05ac65b0cfa 0xcd43e480e10712 0x32c17f83070fca 0x1d43d282f711da) (w 0x230441582c9016a 0x79c072400791b6 0x14843e481530fca 0x198c0cc80ed01ee))) (q (q (w 0x2de415856f0cfe 0x32614c80f50a29 0x2f6c5ea87a5016e 0xb2400d800703c2) (w 0x1d1c33d80090006 0x235440288c11056 0x3cc03b40078052 0x20ac16480b5010e)) (q (w 0xd0433040779182 0x2dc29088d902a6 0x1e9406486630332 0x2f6c5ea82a9054e) (w 0x1c31f807703c2 0x20ac460880511aa 0x19fc00480030592 0x19ec36386d30ade)))) (q (q (q (w 0x197a003c0290e8e 0x5d42ab825f04e6 0x105c35886ef0e7e 0x3d4040808707ea) (w 0x1240fb8621044a 0x37242c481b48093 0x8c3e28049100e 0x196c39a86c70da6)) (q (w 0x6c00387470cf6 0x178a03bc0090052 0xa9c4e485790b12 0x75c040807b0552) (w 0x1cd4164821301ea 0x8943a3867b0cb6 0xa9c6a040b5854a 0x1fbc400899d0552))) (q (q (w 0x6c3108077016a 0x1cd400480030592 0x1c11280290cb6 0x84c0248c3a8037) (w 0x1dc0f787dc80ef 0x96406e82b905de 0x1b1c36980230f8a 0x1d1c33d865b0e6a)) (q (w 0x1de006863f044a 0x30ec0eb808701e5 0xf7205bc2130c42 0xbcc03382bf003e) (w 0x38143ee87831256 0x7bc3f78801100e 0x18fc03b80b70552 0x84c00382250036)))))) (q (q (q (q (q (w 0x19ec00480030592 0x12fa003c0290e8e 0x198c12e825b0176 0x196c33e80250542) (w 0x8200dc747136e 0x21443f9865b0e6a 0xac15384be8043 0x212c40782c90c42)) (q (w 0x3045e880c6804b 0x2ec04c802510aa 0x8433181990036 0x15bc33f82c910ae) (w 0x1d1c4db865b0cfa 0x1fcc427884b101e 0x1e0a010c8511296 0xf641c585b30402))) (q (q (w 0x2904231843f0882 0xb2400d807118da 0x212c32d874512fa 0x21444a587f3109e) (w 0x12fc00f857c8037 0x66405d809907fa 0x1cd42b7867f0cc6 0x963a389b70cb6)) (q (w 0xa6414b80670af9 0x6c1538bdb004a 0x252c42880210c7e 0x203c425884f0fe6) (w 0xa432d8735000e 0x1e00182c90012 0xf6456b8e01026d 0x21c38e85c102fa)))) (q (q (q (w 0x1f142b782590326 0x8dc2ad80510046 0x153403685328013 0x73c0c7401b8362) (w 0x19ec600801b0fba 0x196c3a382590cfa 0x156c00488050046 0xc00385a90076)) (q (w 0x23c0b7866c8013 0x5f406e84630aa2 0x96403880870572 0x89401187c505ea) (w 0x6c408585a700a2 0x19ec32d8735046e 0x1a1400d40218e8e 0x1c43fc838b1016))) (q (q (w 0x1f1441a878300a6 0x2014403899d044a 0xec00482370042 0x3312004c003000e) (w 0x8943a3867b06ca 0xec00dc23700a2 0x3944054021800e 0x35343ff85370082)) (q (w 0x19ec17980ed0a72 0xaac1b287470f1a 0xc0108805044a 0xec11b800b0362) (w 0xada010c009000e 0x2674112808b00a6 0x1fbc4008805100e 0x196c33e87350036))))) (q (q (q (q (w 0xc16480090042 0x26003803b046e 0xb8c2a6813104d9 0xcc16a815f01ba) (w 0xc1098009001a 0x1a001c0070362 0x5b2003c0030b76 0x6e0038009829e)) (q (w 0x5fa010c99b0b79 0x1f944de85150302 0x8d439080cd017a 0x22ac1c58021002a) (w 0x1e942318c510882 0xb2400d807100ea 0x20ac2ad89e30b52 0x140444488db1182))) (q (q (w 0x45200dc007029e 0x236436380218c0e 0x32ec11c80090422 0x20ac46088db0036) (w 0x26003855b0296 0x6e5e480370985 0x1e3c3d0817b0f55 0x278c00d402580ea)) (q (w 0x6e0a785df01da 0x223c03680ff1801 0x22143de881902f6 0x134280801b1122) (w 0x40407b818b0b52 0x53200dc14f0bbe 0x1f3c45782f709c6 0x1584290817b17aa)))) (q (q (q (w 0xe2c1ec89e103f6 0x118c6288441087e 0x77403181df004a 0x1ec038818b044a) (w 0x15bc38e85a9009a 0x1d1c33d865b0e6a 0xa62ef810101ee 0x327c0bd841d111d)) (q (w 0x224444287bd1032 0x40400a801b0052 0x177c0c5810b01ee 0x53c2808009009a) (w 0x156c0a585a9000e 0x13e4505863c8013 0x17040d583d90ffa 0x6e2ad8007029e))) (q (q (w 0xaac03881350f19 0x96401183cf054a 0x62200dc8050036 0x1904055801501b6) (w 0x30042e083d90806 0x1c4f183cf04b2 0x1fe436386d30ab6 0x20142b7871d0036)) (q (w 0x28c25e40298012 0x1ffc0f485428057 0x2e1c0828d4d082e 0xac019c8010fde) (w 0xae3fc8805192a 0x30042e080db0805 0xde2ad89e301fe 0x2f6c17782bf07f9))))))) (q (q (q (q (q (q (w 0x5401b81790fba 0x300c03f80850056 0x77c00d87f90052 0x1c7439487350cf6) (w 0x15bc32d87470e1e 0x2004402880d044a 0x2600380090fde 0xf645338a0b1091)) (q (w 0x1c4628843f108e 0x19fc38e84630332 0x7842b788430f26 0x212c3f988570a02) (w 0x1c0a78009101e 0x2f244cf82688013 0x542ef80ed13c6 0x53c2b7867f0ee2))) (q (q (w 0x53c2ad819910fe 0x242b7867f000e 0x2442980091012 0x156c07f89ea8013) (w 0x6ac5e481fe8053 0x278c5378265014a 0x5407683130ab6 0x2401485df0216)) (q (w 0x66443f8007029e 0x53c014856f0cfe 0x3812015c009000e 0x1b4c404814b0352) (w 0x242ad802b0d8e 0x2401488528057 0x15e2004c02b000e 0x20cc01789e1003a)))) (q (q (q (w 0x76112865b0e6a 0x138c0c881c1116d 0x235c3d287c9046a 0x19fc0f285011112) (w 0x53c2ef80f70ade 0x2d402480228053 0x1b4c06186210096 0x19ec32d87350d8e)) (q (w 0x1dc400a80290332 0x1d1c0a7856f0cfe 0xa400e80070012 0x6643b8807b002a) (w 0x1c0a785010bbe 0x8e004856f0cfe 0x8842ff82bf07b9 0x2e541e780050c0e))) (q (q (w 0x1e0c1e08747136e 0x196c39a8dc9044a 0x101c09085ea8053 0x111422f805d0072) (w 0x1d0c00f82f28057 0x1fbc33d80050052 0x1d1c4db8b951002 0x372411287830782)) (q (w 0x1102014c65b0e6a 0xae22186850056 0x16cc14b81b502f1 0x1c401587f90856) (w 0x20344ce87450052 0x196c39a8dc90b12 0x89440387830716 0x1c0118809100a))))) (q (q (q (q (w 0x3543f240238012 0x249c39084f90a1e 0x110450c819107b2 0x235c2318235087e) (w 0x53c44487a5025a 0xae03387828053 0x89431f80f303dd 0x1c403d8029003a)) (q (w 0x14040cc801501ee 0x53c3b885df03ca 0x15bc38e897d122e 0xbdc121803e803b) (w 0x26dc00c829714be 0x96c3a3876d1b92 0x1b2c11281df0056 0x7c1fe401992fa))) (q (q (w 0xc2449582f3057e 0x641508bdb000a 0x25f4365868103be 0x37241e0802b04ba) (w 0x8943c187470eda 0x1fbc4008807133a 0x8c31f801d100a 0x282002c009000e)) (q (w 0x342038d7f074a 0x28642268441087e 0x214c07d8463021e 0x140442181e50f26) (w 0x1c0a7819900e2 0x1fcc004897d122e 0x118c0b54019800a 0x210c038801910a6)))) (q (q (q (w 0x79428081990f26 0x144a587f3109e 0x25f43a389170eda 0x160038009029e) (w 0x3b400a824b1119 0x245c04385df0ee2 0xe2c279400992fa 0xf64207844307ce)) (q (w 0x8cc3a082830b5e 0xaec180869e8033 0xfd437980191392 0x21c040807b00e2) (w 0x6610e829b032a 0x766c583490641 0xc4c2cc85c9115a 0x15c40d18015137e))) (q (q (w 0x65441980870ab2 0x8e43b80050012 0x23341ee8bdb0539 0xbcc0ef8309060a) (w 0x118c13d81d48053 0x32c00a87ab0032 0xa6414d8bf514be 0x20428a80290436)) (q (w 0x25f4365868100ea 0x660ca8559013a 0x79c5fa805f115d 0xc244ee8d8101ce) (w 0x3d434f8d4f0436 0x64062815902a2 0x1b2c03a814f032a 0x662ac809d12fa)))))) (q (q (q (q (q (w 0x245c2ef87710631 0x7d468a402b92fa 0xac00c81f703f2 0x664be86cb0d02) (w 0x223c049829914bd 0xa64179402f810e 0x65448089d3006f 0x274017802b0032)) (q (w 0x25f436986cb0046 0x662ac80050d8e 0x13141c580e30ca1 0x3b42b786fd111a) (w 0x25f448b8199029e 0x198c08580150346 0xe60b882a08047 0x2724164806518e9))) (q (q (w 0x170c2d785b1009e 0xda42cb83350caa 0x86c17582950b02 0xaa4153814f03b6) (w 0x1c1c1c88b18807f 0xde41bd88850e92 0x148400089c90ace 0xa8c0ef825d07ba)) (q (w 0xe415382a9007e 0x1564011809d0c7e 0x26dc36586c70da6 0x40411987410e8e) (w 0x6643408123020e 0x198c085897d122e 0x22e403980588003 0x78415287a71a9a)))) (q (q (q (w 0x1f2c48089d311be 0xfe36386d3118a 0x5401f824b0001 0x3b407b810b0246) (w 0x2744be86630d02 0x1400c80230ab2 0x303200cc8090003 0x86c2c085971afe)) (q (w 0x51c4a140238ab2 0xafc1ee801f0866 0xcdc01182a305de 0x1a0440080e90fa6) (w 0x15bc37e897d0d96 0x1ccc15481db100e 0x3a00fc0ed066a 0x7c3fd8539011a))) (q (q (w 0xa9469887bb0fba 0x1e342ac809d02f2 0x1b4c0ed8e0519ae 0x6400280010d8e) (w 0x3c01182f2801f 0xcd43ee897d0d96 0x5e41528d310f76 0x335c3c68559013a)) (q (w 0x1b1c36981db1c0a 0x3e00c80050002 0x1fe46ac89711819 0xa943c68d31001e) (w 0x1eec0bc8cd7066a 0x640ed809d1c0a 0x1b1c3698559000a 0xc42d8400f8002))))) (q (q (q (q (w 0x170c00b8bdb057e 0x195417981df05de 0x5e419a8299052e 0x1404e87dd0f76) (w 0x1b2c40087ef0ab2 0x201c119874112fa 0x4404800f0002 0x38c5e7852a8003)) (q (w 0x1412007c4c50716 0x211c1ee8241197a 0x122c04680b30622 0x32d40848d4d1092) (w 0x3b431f800f002a 0x203c0f087930cc6 0x25f442581850552 0xb40068078801f))) (q (q (w 0x12042ed85d917ba 0x2fc00788431ab2 0xa940cc8d31029e 0x1d0433f86fd0f26) (w 0x25f433181e1030a 0x27442a82330ade 0x203c3f98559000a 0x214c00088511096)) (q (w 0x464408400f8002 0xa2c25b8b7b08f6 0x152422089730716 0x156404e84631366) (w 0x1c3c3f98a4100e2 0x31b40d180150ade 0x214c0008005001e 0x33c70240018002)))) (q (q (q (w 0x17e2007c00103b6 0x3c4044017848a 0x1a5436980ac801f 0x51a00cc19b0faa) (w 0x69c12b401f967e 0x1f6c073897e8047 0x2204369869517e2 0x23343b24031815a)) (q (w 0xc0417489b7106e 0x1d1c15382a90612 0x16a431f82d90046 0x5400f85710062) (w 0x1400c80ed0216 0x327a00cc001001e 0x30144bf800d1b0a 0x3c0028019010e))) (q (q (w 0x2f8200cc00103b6 0x1a5c4f7802d021a 0x20c31989bb0c26 0x2741e48a9f0b26) (w 0x40ed85cd0032 0x28ec0a34019800a 0x122c2968129115a 0x53c46488e302aa)) (q (w 0x140409180150556 0x1a04076810b0072 0x25f4331888d0e46 0x3c00280010d8e) (w 0xf4c00a401f8032 0x3c017801e8047 0x370404d80dc803f 0x166c26180d902ae)))))))) (q (q (q (q (q (q (q (w 0x6640a787cd1606 0x198c48b80ed01ee 0x64007800112fa 0x3c011801f000a) (w 0xaa00cc01910fe 0x42c2128571003a 0x5c4df88ad1066 0x540a4802300e2)) (q (w 0x3c00280010346 0x68c002401d8032 0x353415a401f8032 0xc4c007403188be) (w 0xda01fc01d0032 0x27744be894f0d96 0x22bc09e8476806f 0x25f42ef86dd0352))) (q (q (w 0x54085803f0226 0x3c00c801d003e 0x1952007c0050002 0x173404e8b750266) (w 0x14007800110a6 0x25fc0068bdc8033 0x214c08f86571a0e 0x1400087f31086)) (q (w 0x282c4b9400d801e 0x760d180150766 0x25cc25381170ca9 0x7e00a880f1092) (w 0x121400e80a70062 0x214c2e68113108e 0x1fcc00085a90ae2 0x68c00a84250032)))) (q (q (q (w 0x760078005001a 0x17342318549003d 0x290400b884710a6 0x10940d1801d00e2) (w 0x3c3f98019001a 0x142b880010b52 0x3604f83f68003 0x1f3458681110e5d)) (q (w 0x3e33180f701a2 0x1cc45ed82191729 0x23244568017893a 0x20cc01c819911ca) (w 0x1a0448b89b7020e 0x3c4be87470cc6 0x16a42b883d3002a 0x3e4048001000a))) (q (q (w 0x3e200cc07d0cc5 0x26c2e88bef0512 0x7631d806105fe 0x48417f8a570fb5) (w 0x7e4488d611b2e 0xc62428d0d0bf9 0x180a00cc0190045 0x96423d82a305da)) (q (w 0x2c6c67f85030aaa 0x1d1c4db897d0d02 0x346a01fc0ed028e 0x127433083410576) (w 0x234445888e705c2 0x233400b88ae8083 0x181c1058020802f 0x1da400b80498612))))) (q (q (q (q (w 0x10444840178552 0xa9c154803f002e 0x66401c8123029e 0x19fc36e8681136e) (w 0x25f43638747020e 0x16a42b886630ade 0x8200bc0190046 0x5c00240198552)) (q (w 0xb200bc00f0002 0x1c2467f83b100d6 0x2bc116811101fe 0x16c3ff402196ba) (w 0xe3413c8a570f1a 0x1b7440087ef060e 0x164c00e402392fa 0x1ec403e8022803b))) (q (q (w 0x1b7401087fd003a 0x14000880d12fa 0x2ac2db80dc803b 0xa943e982b90792) (w 0xbdc52b869f066a 0x25f436e83071292 0x8e09580608043 0x20b452b878d0fa6)) (q (w 0xfe0c6897d0dba 0x1ff2010c0210f62 0x1d1c4db80210062 0x2e1a010c5550ff6) (w 0x1fec37a8021007e 0x4406800f003a 0x3e00b87f9000a 0x20043f7801902f1)))) (q (q (q (w 0x3c00cc80b0d8e 0x142b88017101a 0x4fc440400f8002 0x1114631801f108a) (w 0x1b746028005033e 0x21fc000889112fa 0x3c017800f010e 0x1bd40198020802f)) (q (w 0x1fc602801d0ff6 0x1fe42b78729010a 0x21fc0028001101a 0x203400c800f002e) (w 0x40028571002e 0x2f541808a56801f 0xf7c290852f002f 0x13141c5852b07c6))) (q (q (w 0x48c01c88c911ba 0x1bf4083810101da 0x5447281990dba 0x198c2b7867f1732) (w 0x4007897d0d02 0x148200ec87f111a 0x2c3421e89510086 0x15c429681f309b6)) (q (w 0x7e07b87d111a2 0x125400f8d4d117d 0x3b40a384090a06 0xe7a00fc0f70fa2) (w 0x10bc0e583bd0cd6 0x863cd88b10a56 0x335c153801f0f59 0x15bc394830914be)))))) (q (q (q (q (q (w 0x1b1c3b4897d0dba 0x1bf42b888e70042 0x25f434081231732 0x53c33181070202) (w 0x7e2b7867f0332 0xcd43f581e71131 0x25f436e825714ae 0xbac1ee82a28043)) (q (w 0x840a340318602 0xce45ed849d115e 0x1f3c3d5803104ae 0x3b409188df119a) (w 0x53c08380f70202 0xaac2b7867f0332 0x1a0433180390552 0xe4154804912fa))) (q (q (w 0x198c36387690ae2 0x7c4be86810246 0x19fc5cc80151af6 0x223a00fc5590ade) (w 0x222c44889a3040e 0x404083801f110a 0x198c5cc81990246 0x1a042b7867f0ae2)) (q (w 0x1b1c3b4897d0d96 0x35ec01785591af6 0x15640008005003a 0x7e404801d801e) (w 0x7c00ccd7b0031 0x3c2ac80050ae2 0x3e00e8001101a 0x76331810b0479)))) (q (q (q (w 0x7e00281a3001d 0x362c1a481eb1175 0x7c00a89bf115a 0x53c0ca883315ae) (w 0x7421285710012 0x1612010c005001e 0x86c45d80b901ea 0x26cc2c38929088a)) (q (w 0x154068872f075e 0x1b2c2b7867f09da 0x5a4118402f92fa 0x26fc017803d115a) (w 0x2400a81951066 0x20401085590346 0x3c472801d00e2 0x19aa004c0050002))) (q (q (w 0x12cc044839d1c36 0x11c0d089ab077e 0x8600a8747136e 0x12145a98acd1535) (w 0x1400e800e805f 0x119c00b88ec803b 0x121441088b11aea 0x225c00a8b55097a)) (q (w 0x7f456b801f0716 0x1b744db814f032a 0x1d1c015870f0e52 0x3c004856f12fa) (w 0x20403d80050002 0xda00bc01d00ea 0x26ca00ec7ad09c6 0xc63d5875308c6))))) (q (q (q (q (w 0x42c16b819d117d 0x49445c4033802a 0xa64476403991be 0x2f41fe852f0052) (w 0xa602a84ed0062 0x22cc09c82bf02f5 0xe42368029024a 0x1d040a7850507b2)) (q (w 0x8cc01586810d96 0x1d4040807b12fa 0x1d6400a810b0cc6 0x35ec3ac80330ab2) (w 0x82014ca0b0ab2 0x1ec00a810b084a 0x22401240218102 0x7401b81ed0f3a))) (q (q (w 0x1d40148021126a 0x35ec2b886630102 0x5408580010012 0x3c00b85590eb2) (w 0x5e4048009800a 0x1a8c39f83770e31 0xb4419f82430606 0x19e406f86470c52)) (q (w 0x1c9c28f897711ea 0x13440b087d30e4a 0x1ffc4e8880b025e 0x68c50581a50ff6) (w 0x20043f7800f0ae2 0x240028001101a 0xfc200ec0170b52 0x181404d875d07b2)))) (q (q (q (w 0x1ec4010c0610aaa 0x202c1248b531536 0x1ffc31e8215094e 0x1fbc00784250ae2) (w 0x16a40028001101a 0x7c3fd8485002e 0x282c004801d0ffa 0x5a007c00f002e)) (q (w 0x203400785590032 0x400285710012 0x173c00688108013 0x130c5958147092a) (w 0x1bd46b485be801b 0x2f4c29680b0801f 0x3c42a8bd112e6 0x1b743b482a5001a))) (q (q (w 0x1b1c16c80ed0e52 0x15c43ea856f12fa 0x21244218857101e 0x7b40f08792801f) (w 0x3465a800f0a9a 0x212c40787d501da 0x8c3c9400d9086 0x1efc3db87d710aa)) (q (w 0x212c0778489028a 0x215c424850d0b52 0x12243eb400f9086 0x34423800f0152) (w 0x2f4c104400d90a6 0x34c4be86dd05b2 0x1fcc42a884b101e 0x15646bd856f0e52))))))) (q (q (q (q (q (w 0x112007c8571086 0x61c2a48505088a 0x1bf438e800f1092 0x214c280856f029e) (w 0x144218c6d001a 0x3600080090fe6 0x6b2007c00910a5 0x69409787d7067a)) (q (w 0x1eda00bc1a310ae 0x9245a98a9b0042 0x85424284a710aa 0x212400b88470a1a) (w 0x109442b880f0ae2 0x282c2d481a3002a 0x24ec093869a802f 0x215400a884912e6))) (q (q (w 0x1c8c3b48a0b17a2 0x3c00b80950d8e 0x215c00684250346 0x142b880010012) (w 0x2ac29b400181e2 0x2002cd010122 0x1400040098b76 0x1bd40118558800b)) (q (w 0x87404b8524801b 0x9c66284cb09aa 0x3445e869d03e2 0x14dc29980eb1166) (w 0x6dc0e285710016 0xec08585130b4e 0x15340be8087046e 0x1d1c36587690ee6)))) (q (q (q (w 0x13b4002897d0d8e 0x1600480010362 0x2b1c0a0841109e9 0xcba007c39506e2) (w 0x132c45e889b1a12 0x47444b802f001e 0x1c744db815902b6 0x242c24289c70dfa)) (q (w 0x1409b856f0e8e 0x240be80870a26 0x8dc01d810b0016 0x7ac22d40058002) (w 0x242c6028087108a 0x8dc01d810b038a 0x14003814f0002 0x2ac282400581e2))) (q (q (w 0x124c0098034801f 0x1540d8802d0242 0x4e2998537124a 0x26cc07885590461) (w 0xfb400983a308ba 0x2494002800f07f2 0x1a007c0010a6e 0x1c4037400781e2)) (q (w 0x15bc38e890b09f6 0x564f380008027 0x5600a81630001 0x5e08e838b0025) (w 0x662318a6500c1 0x56c0ac82230235 0x386c1848013198a 0x1b2c4db838b077e))))) (q (q (q (q (w 0x25f43a381a1138e 0x121445e84250016 0x15c411b803b0216 0x142d385330032) (w 0x400a800f026e 0x121400b400f81e2 0x42c0a780ab026e 0x1411b803b0006)) (q (w 0x54000800f0a6e 0x40d8893501e2 0x35a002c005002a 0x53c05587fd0a82) (w 0x1ffc00382370016 0x20c00640078a6e 0x2034302815c801b 0x1d0a007ca070c5a))) (q (q (w 0x202c268800f01e2 0x2c3638769001a 0x1da4007400b846e 0x202c26887dd0d8e) (w 0x14dc299800b0032 0x411b8009124a 0x2e07880050ffe 0x1e0008005000e)) (q (w 0x3544038c2502dd 0x4401d80030036 0x15bc38e853701e2 0x2c40287470eda) (w 0x240038463000a 0x3a001c001124a 0x202c26880570fba 0x1b1c3b480070006)))) (w 0x8dc3ff85370016 0x22001c0050002 0x3f4000800300d2 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h29 h32 h55 h56 h57 h59 h61 h95 h96 h97 h108 h110
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3973,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z864 65) 82),(R Z1899 u97 97),(R (R (R u57 Z2935 57) u59 59) u61 61)⟩,⟨⟨(R u23 Z317 23),Z4104,(R u23 Z317 23),(R u23 Z317 23)⟩,(R u82 Z1107 82),(R u57 Z2070 57),Z3339⟩,⟨Z524,(R u32 Z1395 32),(R (R Z2324 u110 110) u111 111),Z3691⟩,⟨Z695,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3997,(R u65 Z117 65),(R u65 Z117 65)⟩,Z926,(R u98 Z1950 98),Z3071⟩,⟨⟨Z379,Z4122,Z379,Z379⟩,(R (R (R u23 Z1154 23) u31 31) u55 55),(R u34 Z2119 34),Z3488⟩,⟨Z548,Z1429,Z2348,Z3756⟩,⟨(R u95 Z753 95),Z1777,Z2692,Z3910⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4036,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z984 18),(R (R Z2009 u111 111) u119 119),Z3194⟩,⟨⟨(R u1 Z420 1),Z4141,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1256 u29 29),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3561⟩,⟨Z597,(R Z1525 u29 29),Z2448,Z3803⟩,⟨(R u32 Z785 32),(R u34 Z1802 34),(R (R Z2752 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨Z244,(R Z4056 u29 29),Z244,Z244⟩,Z1057,Z2046,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,(R u82 Z1332 82),Z2240,Z3632⟩,⟨Z645,(R (R u95 (R Z1600 u87 87) 95) u96 96),(R u34 (R u18 Z2551 18) 34),Z3847⟩,⟨Z808,Z1867,Z2802,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3977 u56 56),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z902 82),Z1905,(R u57 Z2968 57)⟩,⟨⟨Z328,Z4108,Z328,Z328⟩,(R u82 Z1114 82),(R u57 Z2080 57),Z3395⟩,⟨Z530,(R u32 Z1401 32),Z2330,Z3704⟩,⟨(R Z720 u110 110),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2647,Z3895⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,(R u65 Z127 65),(R u65 Z127 65)⟩,Z941,Z1965,(R Z3092 u59 59)⟩,⟨⟨Z385,Z4126,Z385,Z385⟩,(R u32 (R u23 Z1187 23) 32),(R u98 Z2151 98),Z3495⟩,⟨Z557,(R Z1441 u96 96),(R u63 Z2385 63),Z3762⟩,⟨(R u95 Z762 95),Z1781,Z2700,(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4041,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z998 82),Z2016,(R Z3199 u61 61)⟩,⟨⟨(R u1 Z426 1),(R Z4145 u56 56),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1288,Z2224,Z3578⟩,⟨(R Z615 u108 108),Z1535,(R (R (R (R Z2482 u108 108) u110 110) u111 111) u128 128),Z3810⟩,⟨(R u32 Z789 32),(R u34 Z1814 34),(R Z2776 u56 56),Z3934⟩⟩,⟨⟨⟨Z287,(R Z4060 u29 29),Z287,Z287⟩,(R Z1070 u87 87),Z2053,Z3317⟩,⟨(R Z509 u66 66),Z1344,Z2247,Z3639⟩,⟨Z651,(R u32 (R Z1629 u31 31) 32),(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨Z816,Z1875,Z2898,(R Z3957 u56 56)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3984,Z88,Z88⟩,(R u82 Z909 82),(R u34 Z1916 34),Z2991⟩,⟨⟨Z335,Z4113,Z335,Z335⟩,(R u82 Z1121 82),Z2094,Z3449⟩,⟨Z539,(R u32 Z1407 32),Z2336,Z3724⟩,⟨Z724,Z1754,(R Z2673 u56 56),Z3899⟩⟩,⟨⟨⟨Z139,Z4008,Z139,Z139⟩,(R Z964 u87 87),(R Z1983 u55 55),Z3112⟩,⟨⟨Z400,Z4132,Z400,Z400⟩,Z1224,Z2170,Z3521⟩,⟨Z561,(R u95 Z1487 95),(R u63 Z2394 63),Z3773⟩,⟨Z777,Z1792,(R (R Z2724 u55 55) u61 61),Z3919⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4045,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1009 82),(R Z2034 u56 56),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4151,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),Z2229,Z3613⟩,⟨Z619,(R Z1547 u96 96),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3823⟩,⟨(R u32 Z793 32),(R u98 Z1837 98),Z2783,Z3939⟩⟩,⟨⟨⟨Z300,Z4079,Z300,Z300⟩,(R u18 Z1077 18),Z2057,Z3323⟩,⟨Z515,(R (R Z1364 u31 31) u59 59),Z2285,Z3661⟩,⟨Z657,(R u34 (R u1 Z1666 1) 34),Z2594,Z3868⟩,⟨(R Z828 u96 96),Z1882,(R (R Z2909 u119 119) u128 128),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3993,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1937 98),Z3010⟩,⟨⟨(R Z349 u87 87),Z4117,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u23 Z1135 23),(R (R Z2114 u97 97) u121 121),Z3463⟩,⟨Z544,Z1418,Z2342,Z3735⟩,⟨(R Z748 u31 31),Z1766,Z2681,Z3906⟩⟩,⟨⟨⟨Z184,Z4014,Z184,Z184⟩,Z970,Z1997,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨Z404,Z4136,Z404,Z404⟩,Z1235,(R Z2193 u59 59),Z3543⟩,⟨Z565,(R u32 Z1513 32),(R u63 Z2401 63),Z3793⟩,⟨Z781,(R Z1796 u97 97),Z2736,(R Z3924 u29 29)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4051 u29 29),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1023,Z2042,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z452 65),Z4156,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1325 82),Z2233,Z3617⟩,⟨Z631,(R Z1552 u96 96),Z2511,Z3837⟩,⟨(R u32 Z797 32),Z1852,Z2793,(R Z3945 u29 29)⟩⟩,⟨⟨⟨(R u23 Z310 23),Z4091,(R u23 Z310 23),(R u23 Z310 23)⟩,(R u18 Z1089 18),Z2063,Z3331⟩,⟨Z519,(R u95 Z1373 95),(R Z2300 u61 61),Z3683⟩,⟨Z664,(R u34 Z1724 34),(R (R Z2616 u55 55) u59 59),Z3879⟩,⟨(R u18 (R u1 Z838 1) 18),Z1892,(R u57 Z2922 57),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3974,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z866 65) 82),(R Z1900 u97 97),(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z318,Z4105,Z318,Z318⟩,(R u82 Z1108 82),(R u57 Z2074 57),Z3341⟩,⟨Z525,Z1398,(R (R (R Z2325 u110 110) u111 111) u125 125),Z3692⟩,⟨Z702,(R u98 Z1737 98),(R Z2643 u119 119),Z3884⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3998,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u23 Z934 23),(R Z1955 u110 110),Z3086⟩,⟨⟨Z380,Z4123,Z380,Z380⟩,(R (R (R u23 Z1155 23) u31 31) u55 55),(R u34 Z2122 34),Z3489⟩,⟨Z551,Z1430,Z2349,Z3758⟩,⟨Z755,Z1778,Z2696,Z3911⟩⟩,⟨⟨⟨Z194,Z4038,Z194,Z194⟩,(R u18 Z985 18),(R (R Z2010 u111 111) u119 119),Z3195⟩,⟨⟨(R u1 Z421 1),Z4142,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1267,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3572⟩,⟨Z612,Z1532,Z2458,Z3805⟩,⟨Z786,(R u34 Z1810 34),Z2753,Z3931⟩⟩,⟨⟨⟨Z275,(R Z4057 u29 29),Z275,Z275⟩,Z1058,Z2047,(R u63 Z3270 63)⟩,⟨⟨Z498,(R Z4163 u56 56),Z498,Z498⟩,(R u82 Z1334 82),Z2241,Z3633⟩,⟨Z646,(R u32 Z1617 32),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨Z810,Z1868,Z2804,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3979,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z903 82),(R u34 Z1906 34),(R u57 Z2969 57)⟩,⟨⟨Z330,Z4109,Z330,Z330⟩,(R u82 Z1115 82),(R u57 Z2083 57),Z3399⟩,⟨Z531,Z1403,Z2331,Z3716⟩,⟨(R Z721 u110 110),Z1746,Z2655,Z3896⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4005,(R u65 Z128 65),(R u65 Z128 65)⟩,Z951,Z1971,(R Z3093 u59 59)⟩,⟨⟨Z386,Z4127,Z386,Z386⟩,(R u32 (R u23 Z1190 23) 32),(R u98 Z2152 98),Z3496⟩,⟨Z558,(R Z1442 u96 96),(R u63 Z2388 63),Z3763⟩,⟨(R u95 Z764 95),Z1789,Z2706,Z3916⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4042,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1000 82),Z2020,(R Z3200 u61 61)⟩,⟨⟨(R u65 Z437 65),(R Z4146 u56 56),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1290 18),Z2226,Z3579⟩,⟨(R Z616 u108 108),Z1536,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3813⟩,⟨Z790,(R u98 Z1826 98),(R Z2779 u56 56),Z3935⟩⟩,⟨⟨⟨Z288,(R (R Z4061 u29 29) u56 56),Z288,Z288⟩,(R Z1071 u87 87),Z2054,Z3318⟩,⟨(R Z510 u66 66),Z1349,Z2249,Z3641⟩,⟨Z652,(R u32 (R Z1630 u31 31) 32),(R u98 (R u82 Z2583 82) 98),Z3860⟩,⟨Z818,Z1877,Z2904,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3985 u29 29),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z910 82),(R u34 Z1917 34),Z3003⟩,⟨⟨Z341,Z4114,Z341,Z341⟩,Z1126,Z2097,Z3452⟩,⟨Z541,(R u32 Z1411 32),Z2338,Z3725⟩,⟨Z726,Z1763,Z2678,Z3901⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4009 u56 56),(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z965 u87 87),(R Z1984 u55 55),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨⟨Z401,Z4133,Z401,Z401⟩,Z1227,Z2172,Z3524⟩,⟨Z562,(R Z1498 u125 125),(R u63 Z2396 63),Z3787⟩,⟨Z778,(R Z1793 u97 97),(R (R Z2726 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4046 u56 56),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1010 82),Z2039,(R (R (R Z3226 u110 110) u125 125) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4152,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1303 18),Z2230,Z3614⟩,⟨Z620,(R Z1548 u96 96),(R (R (R Z2487 u108 108) u110 110) u128 128),Z3830⟩,⟨(R u32 Z794 32),(R u98 Z1838 98),Z2787,Z3940⟩⟩,⟨⟨⟨Z304,Z4081,Z304,Z304⟩,(R u18 Z1081 18),Z2058,Z3325⟩,⟨Z516,(R (R Z1366 u31 31) u59 59),Z2294,Z3665⟩,⟨Z659,(R u34 (R u1 Z1668 1) 34),Z2598,Z3873⟩,⟨Z830,Z1886,(R (R Z2910 u119 119) u128 128),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3994,(R u1 Z101 1),(R u1 Z101 1)⟩,Z917,(R u98 Z1938 98),(R Z3013 u121 121)⟩,⟨⟨Z353,Z4118,Z353,Z353⟩,(R u23 Z1141 23),(R (R Z2115 u97 97) u121 121),Z3464⟩,⟨Z545,Z1423,Z2343,Z3738⟩,⟨(R Z749 u31 31),Z1768,Z2682,Z3907⟩⟩,⟨⟨⟨Z185,Z4015,Z185,Z185⟩,(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨⟨Z405,(R Z4137 u56 56),Z405,Z405⟩,(R u57 Z1239 57),(R Z2195 u59 59),Z3553⟩,⟨Z574,(R u32 Z1515 32),(R u63 Z2402 63),Z3794⟩,⟨Z782,Z1799,(R (R Z2747 u119 119) u125 125),Z3926⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4053 u29 29),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u23 Z1027 23),Z2043,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z455,Z4157,Z455,Z455⟩,(R u82 Z1328 82),Z2235,Z3618⟩,⟨Z633,(R u127 (R u95 Z1592 95) 127),(R (R Z2538 u97 97) u121 121),Z3839⟩,⟨Z804,Z1854,Z2794,Z3949⟩⟩,⟨⟨⟨(R u23 Z314 23),(R Z4095 u56 56),(R u23 Z314 23),(R u23 Z314 23)⟩,(R u18 Z1094 18),Z2064,Z3333⟩,⟨Z520,(R u95 Z1384 95),(R Z2302 u61 61),Z3684⟩,⟨Z665,(R u34 Z1726 34),(R (R Z2619 u55 55) u59 59),Z3880⟩,⟨(R u18 (R u1 Z840 1) 18),Z1893,(R u57 Z2932 57),Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3975,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 (R Z900 u2 2) 18),(R Z1901 u97 97),Z2965⟩,⟨⟨(R u23 Z319 23),Z4106,(R u23 Z319 23),(R u23 Z319 23)⟩,(R u82 Z1109 82),(R u57 Z2076 57),Z3359⟩,⟨Z528,(R u32 Z1399 32),(R (R (R Z2326 u110 110) u111 111) u125 125),Z3697⟩,⟨Z718,(R u98 Z1739 98),(R (R Z2645 u119 119) u123 123),Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4000,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u23 Z935 23),Z1958,Z3087⟩,⟨⟨Z382,Z4124,Z382,Z382⟩,Z1182,(R u34 Z2125 34),Z3491⟩,⟨Z554,Z1436,Z2351,Z3759⟩,⟨(R u95 Z756 95),Z1779,Z2697,Z3912⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4039,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z986 18),Z2011,Z3196⟩,⟨⟨(R u1 Z423 1),Z4143,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1285 u121 121),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3575⟩,⟨(R Z613 u108 108),Z1533,Z2459,Z3806⟩,⟨(R u32 Z787 32),(R u34 Z1811 34),Z2761,Z3932⟩⟩,⟨⟨⟨Z276,(R Z4058 u29 29),Z276,Z276⟩,Z1059,Z2051,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨Z501,(R Z4164 u56 56),Z501,Z501⟩,Z1341,Z2242,Z3635⟩,⟨Z648,(R u32 Z1623 32),(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨Z812,Z1872,Z2805,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3980,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z906 82),(R u34 Z1910 34),(R u57 Z2971 57)⟩,⟨⟨Z331,(R Z4110 u56 56),Z331,Z331⟩,(R u82 Z1119 82),Z2086,Z3424⟩,⟨Z532,Z1404,Z2332,Z3719⟩,⟨(R Z722 u110 110),Z1751,Z2656,Z3897⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R u65 Z129 65),(R u65 Z129 65)⟩,Z952,(R Z1979 u55 55),(R Z3094 u59 59)⟩,⟨⟨Z387,(R Z4129 u56 56),Z387,Z387⟩,(R u32 Z1196 32),(R u98 Z2163 98),Z3505⟩,⟨Z559,(R u95 Z1475 95),(R u63 Z2390 63),Z3764⟩,⟨(R u95 Z767 95),Z1790,(R (R Z2721 u55 55) u61 61),Z3917⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4043,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1007 82),Z2026,(R Z3201 u61 61)⟩,⟨⟨(R u65 Z441 65),Z4149,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1293 18),Z2227,Z3582⟩,⟨(R Z617 u108 108),Z1545,(R (R (R (R Z2484 u108 108) u110 110) u111 111) u128 128),Z3816⟩,⟨(R u32 Z791 32),(R u98 Z1828 98),Z2781,(R Z3936 u56 56)⟩⟩,⟨⟨⟨Z293,(R Z4063 u29 29),Z293,Z293⟩,(R Z1072 u87 87),Z2055,Z3319⟩,⟨Z512,Z1355,Z2276,Z3644⟩,⟨Z653,(R u32 (R Z1631 u31 31) 32),(R u98 (R u82 Z2586 82) 98),Z3861⟩,⟨Z821,Z1880,(R (R Z2906 u119 119) u128 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z3986 u29 29),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z912 82),(R u34 Z1922 34),Z3004⟩,⟨⟨Z344,Z4115,Z344,Z344⟩,(R u23 Z1130 23),Z2103,Z3460⟩,⟨Z542,(R u32 Z1412 32),Z2339,Z3726⟩,⟨Z735,Z1764,Z2679,(R Z3902 u29 29)⟩⟩,⟨⟨⟨Z172,(R Z4010 u56 56),Z172,Z172⟩,(R Z966 u87 87),Z1985,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z402,Z4134,Z402,Z402⟩,(R (R Z1229 u87 87) u96 96),Z2179,Z3539⟩,⟨Z563,Z1500,(R u63 Z2398 63),Z3789⟩,⟨Z779,(R Z1794 u97 97),Z2732,Z3921⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4048,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1011 82),Z2040,(R (R (R Z3227 u110 110) u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4153,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1319 82),Z2231,Z3615⟩,⟨Z622,(R Z1549 u96 96),Z2488,Z3833⟩,⟨Z795,(R u98 Z1841 98),Z2788,Z3942⟩⟩,⟨⟨⟨(R u23 Z308 23),Z4083,(R u23 Z308 23),(R u23 Z308 23)⟩,(R u18 Z1083 18),Z2059,Z3327⟩,⟨Z517,(R (R Z1367 u31 31) u59 59),(R Z2297 u61 61),Z3670⟩,⟨Z660,(R u34 (R u1 Z1669 1) 34),Z2610,Z3874⟩,⟨(R u18 (R u1 Z833 1) 18),Z1887,(R Z2911 u128 128),(R Z3965 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3995,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u23 Z922 23),(R u98 Z1943 98),(R Z3015 u121 121)⟩,⟨⟨Z377,Z4119,Z377,Z377⟩,(R (R (R u23 Z1151 23) u31 31) u55 55),(R (R Z2116 u97 97) u121 121),Z3465⟩,⟨Z546,Z1424,Z2344,Z3739⟩,⟨(R Z750 u31 31),Z1769,Z2690,Z3908⟩⟩,⟨⟨⟨Z186,Z4016,Z186,Z186⟩,(R u18 Z974 18),(R Z2006 u111 111),(R (R Z3123 u108 108) u128 128)⟩,⟨⟨Z406,Z4139,Z406,Z406⟩,(R u57 Z1245 57),(R Z2196 u59 59),Z3559⟩,⟨Z593,(R u32 Z1516 32),Z2435,Z3799⟩,⟨(R u32 Z783 32),(R u34 Z1800 34),(R (R Z2748 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4054 u29 29),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u23 Z1039 23),Z2044,(R u63 Z3265 63)⟩,⟨⟨Z486,(R Z4158 u56 56),Z486,Z486⟩,(R u82 Z1329 82),Z2236,Z3619⟩,⟨(R Z639 u29 29),(R u127 (R u95 Z1595 95) 127),(R (R Z2539 u97 97) u121 121),Z3840⟩,⟨Z805,Z1860,Z2795,Z3950⟩⟩,⟨⟨⟨Z315,Z4101,Z315,Z315⟩,(R u18 Z1095 18),Z2065,Z3335⟩,⟨Z521,(R Z1391 u123 123),Z2320,Z3686⟩,⟨Z670,(R u34 (R Z1729 u2 2) 34),(R (R Z2620 u55 55) u59 59),Z3881⟩,⟨(R u82 (R u65 Z859 65) 82),Z1894,(R (R (R u57 Z2933 57) u59 59) u61 61),Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3976,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z901 82),(R Z1903 u97 97),(R u57 Z2966 57)⟩,⟨⟨(R u23 Z320 23),Z4107,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u82 Z1113 82),Z2077,Z3392⟩,⟨Z529,(R u32 Z1400 32),(R (R Z2328 u111 111) u125 125),Z3703⟩,⟨(R Z719 u110 110),(R u98 Z1742 98),(R (R Z2646 u119 119) u123 123),Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4003,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u23 Z936 23),Z1962,Z3091⟩,⟨⟨Z383,Z4125,Z383,Z383⟩,(R u32 (R u23 Z1184 23) 32),(R u34 Z2128 34),Z3493⟩,⟨Z556,Z1440,Z2355,Z3760⟩,⟨Z761,Z1780,Z2699,Z3913⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4040,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z997 82),Z2013,(R Z3198 u61 61)⟩,⟨⟨(R u1 Z424 1),Z4144,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1286 u121 121),(R (R Z2222 u111 111) u123 123),Z3577⟩,⟨(R Z614 u108 108),Z1534,Z2460,Z3808⟩,⟨Z788,(R u34 Z1813 34),Z2762,Z3933⟩⟩,⟨⟨⟨Z281,(R Z4059 u29 29),Z281,Z281⟩,Z1069,Z2052,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨Z504,Z4167,Z504,Z504⟩,Z1343,Z2243,Z3637⟩,⟨Z650,(R u32 (R Z1628 u31 31) 32),(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨Z814,Z1874,Z2897,Z3956⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3983,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z907 82),(R u34 Z1911 34),(R u57 Z2972 57)⟩,⟨⟨Z333,Z4112,Z333,Z333⟩,(R u82 Z1120 82),Z2091,Z3445⟩,⟨Z536,(R u32 Z1406 32),Z2333,Z3722⟩,⟨(R Z723 u110 110),Z1752,(R Z2670 u56 56),Z3898⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,(R u65 Z130 65),(R u65 Z130 65)⟩,Z963,(R Z1982 u55 55),(R Z3096 u59 59)⟩,⟨⟨Z394,Z4131,Z394,Z394⟩,(R u32 Z1199 32),(R (R Z2166 u108 108) u110 110),Z3517⟩,⟨Z560,(R u95 Z1476 95),(R u63 Z2392 63),Z3765⟩,⟨(R Z772 u111 111),Z1791,(R (R Z2722 u55 55) u61 61),Z3918⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4044,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1008 82),Z2029,(R (R (R Z3224 u110 110) u125 125) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4150,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),Z2228,Z3602⟩,⟨Z618,Z1546,(R (R (R Z2485 u110 110) u111 111) u128 128),Z3817⟩,⟨Z792,(R u98 Z1829 98),Z2782,Z3938⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4064 u29 29),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1076,Z2056,Z3321⟩,⟨Z513,(R (R Z1363 u31 31) u59 59),Z2283,Z3651⟩,⟨Z654,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨(R Z824 u96 96),Z1881,(R (R Z2907 u119 119) u128 128),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3991,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z914 82),(R u98 Z1932 98),Z3007⟩,⟨⟨(R Z347 u87 87),Z4116,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u23 Z1132 23),(R (R Z2111 u97 97) u121 121),Z3462⟩,⟨Z543,(R u32 Z1413 32),Z2341,Z3733⟩,⟨(R Z747 u31 31),Z1765,Z2680,Z3904⟩⟩,⟨⟨⟨Z175,Z4013,Z175,Z175⟩,(R Z969 u87 87),Z1988,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨⟨Z403,Z4135,Z403,Z403⟩,(R (R Z1230 u87 87) u96 96),(R Z2191 u59 59),Z3540⟩,⟨Z564,(R u32 Z1512 32),(R u63 Z2399 63),Z3792⟩,⟨(R u32 Z780 32),(R Z1795 u97 97),Z2733,Z3923⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4049,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1012 82),Z2041,(R (R Z3229 u110 110) u128 128)⟩,⟨⟨(R u65 Z450 65),(R Z4154 u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1323 82),Z2232,Z3616⟩,⟨Z627,(R Z1550 u96 96),(R u57 Z2499 57),Z3835⟩,⟨(R u32 Z796 32),(R Z1850 u108 108),Z2789,Z3944⟩⟩,⟨⟨⟨Z309,Z4088,Z309,Z309⟩,(R u18 Z1087 18),Z2060,Z3328⟩,⟨Z518,(R u95 Z1372 95),(R Z2299 u61 61),Z3682⟩,⟨Z663,(R u34 Z1719 34),(R (R Z2615 u55 55) u59 59),Z3875⟩,⟨(R u18 (R u1 Z836 1) 18),Z1888,(R u57 Z2921 57),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3996,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u23 Z924 23),(R u98 Z1944 98),(R Z3016 u121 121)⟩,⟨⟨Z378,(R Z4120 u56 56),Z378,Z378⟩,(R (R (R u23 Z1153 23) u31 31) u55 55),Z2117,Z3467⟩,⟨Z547,Z1428,Z2345,Z3745⟩,⟨Z751,Z1770,Z2691,Z3909⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4034 u29 29),(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z983 18),(R (R Z2008 u111 111) u119 119),Z3177⟩,⟨⟨(R u1 Z417 1),Z4140,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1251 57),Z2211,Z3560⟩,⟨Z594,Z1520,Z2446,Z3800⟩,⟨Z784,(R u34 Z1801 34),(R (R Z2750 u119 119) u125 125),Z3929⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4055 u29 29),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1048 u29 29),Z2045,(R u63 Z3267 63)⟩,⟨⟨Z489,Z4160,Z489,Z489⟩,(R u82 Z1331 82),Z2239,Z3620⟩,⟨(R Z643 u29 29),(R u127 (R u95 Z1598 95) 127),Z2541,Z3841⟩,⟨Z807,Z1866,Z2799,Z3951⟩⟩,⟨⟨⟨(R u23 Z316 23),Z4103,(R u23 Z316 23),(R u23 Z316 23)⟩,(R u82 Z1103 82),(R u57 Z2067 57),Z3337⟩,⟨Z522,Z1394,(R (R (R Z2323 u110 110) u111 111) u125 125),Z3688⟩,⟨Z671,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3882⟩,⟨(R u82 (R u65 Z862 65) 82),Z1898,(R (R (R u57 Z2934 57) u59 59) u61 61),Z3972⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
