import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2481618 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15033172047) (lf 286725) (lf 286725)) (lf 35737416605713) (lf 139103053717661) (lf 3285391)) (node (lf 3288473609) (lf 139101174472877) (lf 13208400242012188368966) (lf 3260747)) (node (lf 8117414157133615939724) (lf 1044949476249731208) (lf 132507057823949) (lf 10469212167)) (node (lf 125905692565637) (lf 6241820693) (lf 1007667) (lf 98967589650476))) (node (node (node (lf 11074117765) (lf 131955623329876) (lf 11074117765) (lf 11074117765)) (lf 864788446912544912) (lf 105784551419033653416149022) (lf 3293455)) (node (lf 46732801122323) (lf 1441187618913386528) (lf 62129454227497) (lf 3277151)) (node (lf 53330676293663) (lf 128657491869900) (lf 69826572574823) (lf 85772107743256)) (node (lf 1333122667527872520) (lf 712729) (lf 2072701) (lf 109963242962996))) (node (node (node (lf 110511187370117) (lf 138553766936676) (lf 110511187370117) (lf 110511187370117)) (lf 103366241058964) (lf 141302345474209) (lf 3391789)) (node (lf 117110136283269) (lf 97926090784102505085681668) (lf 7315742819) (lf 3285391)) (node (lf 123705863938201) (lf 13758931085) (lf 9372026984762097385646) (lf 139648178307096)) (node (lf 90673421238059478307602444) (lf 14832853147) (lf 2089087) (lf 12885606464))) (node (node (lf 918820095555379332) (lf 68723570745373) (lf 59930162274341) (lf 3309887)) (node (lf 119857371906203) (lf 98530627489893313900199942) (lf 68727060930637) (lf 3506553)) (node (lf 55528894275619) (lf 62128917192721) (lf 132507192074449) (lf 139648446742556)) (node (lf 4228243499) (lf 105181121517887267174711324) (lf 141304358904001) (lf 16912449603)))) (node (node (node (node (lf 1327236) (lf 15435874383) (lf 1327236) (lf 1327236)) (lf 62126769446953) (lf 9298167940976811344028) (lf 3482023)) (node (lf 5436219409) (lf 139100905971869) (lf 1908841) (lf 3211601)) (node (lf 6375612447) (lf 745551) (lf 132507057627309) (lf 12885426183)) (node (lf 1026915284114751620) (lf 14832804037) (lf 974951) (lf 11543371820))) (node (node (node (lf 7231862348606289805445) (lf 15301640278) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3557187603) (lf 140202833862815) (lf 3326229)) (node (lf 46732801187861) (lf 140750441906336) (lf 7584161833) (lf 3514795)) (node (lf 35736342700049) (lf 7315529805) (lf 110620845065368920025317422) (lf 105563317338136)) (node (lf 96218878664867) (lf 696345) (lf 1711436586065690716) (lf 12080300084))) (node (node (node (lf 1155085) (lf 139653412798566) (lf 1155085) (lf 1155085)) (lf 12617859226) (lf 9445746397716005126304) (lf 3178801)) (node (lf 1302681) (lf 125908377215173) (lf 16040943787) (lf 3408241)) (node (lf 106113677861009) (lf 1695823) (lf 62129856946225) (lf 105563585773596)) (node (lf 103915460059301) (lf 1810525) (lf 14093884496544902398014) (lf 131954281152576))) (node (node (lf 647215) (lf 12953559197) (lf 13134568224772871192612) (lf 3440961)) (node (lf 51129505521685) (lf 4899528773) (lf 68726792429613) (lf 3375485)) (node (lf 55528894308389) (lf 132506252353741) (lf 141303419314385) (lf 548904)) (node (lf 16040468655) (lf 123709890977949) (lf 141304224555201) (lf 116561655005256)))) (node (node (node (node (lf 2483101701) (lf 16912449615) (lf 2483101701) (lf 2483101701)) (lf 91882494582086001678942224) (lf 1826911) (lf 3227913)) (node (lf 11879456905) (lf 69823350956063) (lf 57731273498665) (lf 3424597)) (node (lf 1319071) (lf 876635) (lf 139104127393965) (lf 14227767303)) (node (lf 1892515) (lf 1540295950055694406) (lf 7986798679) (lf 123156845821996))) (node (node (node (lf 22541129293829) (lf 17046683734) (lf 22541129293829) (lf 22541129293829)) (lf 1387141674136125476) (lf 6510321745) (lf 3244321)) (node (lf 99516339658901) (lf 581699) (lf 128108608659657) (lf 3457381)) (node (lf 88521357631641) (lf 5167947789) (lf 140203907735787) (lf 13892780056)) (node (lf 15772000427) (lf 1794139) (lf 1711436585126035516) (lf 131953475846196))) (node (node (lf 9887797112474236461060) (lf 35738221977629) (lf 7181475939) (lf 3391797)) (node (lf 2214797333) (lf 117111747289221) (lf 68727060930667) (lf 3359091)) (node (lf 8265006124671624773776) (lf 909391) (lf 13577312605488510992432) (lf 13892812828)) (node (lf 103915728511117) (lf 68725718605853) (lf 17181958382) (lf 647235))) (node (node (lf 1695889) (lf 16980091061) (lf 129757943210148) (lf 3547567)) (node (lf 88521223397517) (lf 4899512329) (lf 110016824881924623630434348) (lf 3473789)) (node (lf 55528357404677) (lf 123709085524113) (lf 8892402629997261095088) (lf 14227767336)) (node (lf 35737416622125) (lf 123709890928845) (lf 1157564759124213952) (lf 126457259802696)))) (node (node (node (node (lf 4630814725) (lf 14227783764) (lf 4630814725) (lf 4630814725)) (lf 106114751766673) (lf 53332690001951) (lf 3162383)) (node (lf 7674638256168252833928) (lf 35738356260913) (lf 7047274569) (lf 3244381)) (node (lf 1826975) (lf 1925325) (lf 9298226494919463764140) (lf 15435874311)) (node (lf 1333091880732491784) (lf 6510272585) (lf 8389615723) (lf 138550008840236))) (node (node (node (lf 40134926016521) (lf 138553498501216) (lf 40134926016521) (lf 40134926016521)) (lf 103366241058964) (lf 12986944728738600452128) (lf 3424553)) (node (lf 117110136316053) (lf 55531042054213) (lf 128108541542600) (lf 3244397)) (node (lf 123705863954585) (lf 14832771277) (lf 140203773485287) (lf 125354526933016)) (node (lf 1053937981860438178) (lf 6376087579) (lf 140754468831420) (lf 109964048269376))) (node (node (lf 95118293049477) (lf 68723839311901) (lf 1876069) (lf 3522869)) (node (lf 87971199090824) (lf 1026932878649892996) (lf 68726792478765) (lf 3408249)) (node (lf 1351717) (lf 1958095) (lf 13577312604388730732592) (lf 125354795368476)) (node (lf 8707709974640019669132) (lf 68725718556749) (lf 141304359002353) (lf 15033172035))) (node (node (lf 113261375897744) (lf 106115557138605) (lf 1892455) (lf 3227975)) (node (lf 121508719730837) (lf 936859236700815496) (lf 139104127639781) (lf 3408255)) (node (lf 125905692565667) (lf 1794261) (lf 1007735) (lf 15435874344)) (node (lf 62126769446959) (lf 123709890863261) (lf 3187075) (lf 14227767375))))) (node (node (node (node (node (lf 286739) (lf 15034081376) (lf 286739) (lf 286739)) (lf 62126769446957) (lf 139103053652125) (lf 3326211)) (node (lf 5435957257) (lf 139101174472861) (lf 131407277777095) (lf 3293515)) (node (lf 8117414155484147122316) (lf 647245) (lf 132507057823917) (lf 327687)) (node (lf 125906229436549) (lf 5704818709) (lf 811059) (lf 105564659515436))) (node (node (node (lf 13221601413) (lf 138552693194836) (lf 13221601413) (lf 13221601413)) (lf 1080961229026328720) (lf 105785658223678075989245982) (lf 3326223)) (node (lf 29139004497941) (lf 106115557105825) (lf 7047258185) (lf 3318163)) (node (lf 35736342732825) (lf 1679437) (lf 62129856897071) (lf 10200875032)) (node (lf 10920940892388331913224) (lf 794709) (lf 68727732019293) (lf 12080242740))) (node (node (node (lf 110511187435657) (lf 139653278580836) (lf 110511187435657) (lf 110511187435657)) (lf 1540266) (lf 1153045214564942032) (lf 3440941)) (node (lf 810733705035423876) (lf 117111747322053) (lf 7315742763) (lf 3309935)) (node (lf 106113677893777) (lf 15906611405) (lf 9372022478413690945710) (lf 10469310492)) (node (lf 97318390292645) (lf 1827035) (lf 69827243663423) (lf 123158187999296))) (node (node (lf 385041) (lf 11658900734476825231388) (lf 13134568226422340206660) (lf 3350935)) (node (lf 1286173) (lf 13826064583) (lf 68727060930605) (lf 3539321)) (node (lf 29140078370853) (lf 101553310987325458780586000) (lf 141303419347177) (lf 11543085096)) (node (lf 7449600047) (lf 105181121531399715324264476) (lf 141304358772929) (lf 17046683715)))) (node (node (node (node (lf 1089541) (lf 15436734566) (lf 1089541) (lf 1089541)) (lf 62125695639569) (lf 9298167940976811278492) (lf 3514795)) (node (lf 9731940489) (lf 139100905906333) (lf 62129454243941) (lf 3244369)) (node (lf 4228112411) (lf 876623) (lf 139104127590605) (lf 13422362631)) (node (lf 1026919682161262724) (lf 14832803989) (lf 974935) (lf 13892943916))) (node (node (node (lf 73735) (lf 15435874390) (lf 73735) (lf 73735)) (lf 1482805) (lf 1008928926708908190) (lf 3391773)) (node (lf 46732801122309) (lf 1153027620096835744) (lf 62129453998121) (lf 3309923)) (node (lf 53330676293657) (lf 5436448781) (lf 110621361578709332567638062) (lf 10201096216)) (node (lf 11745468587) (lf 794697) (lf 1711436586065690684) (lf 123157382692916))) (node (node (node (lf 24740957921293) (lf 138554572243056) (lf 24740957921293) (lf 24740957921293)) (lf 1392794) (lf 1153045214564843680) (lf 3260721)) (node (lf 1294488) (lf 117111478853765) (lf 130857723322538) (lf 3441009)) (node (lf 123705863905425) (lf 663631) (lf 62129722695729) (lf 10469531676)) (node (lf 130303739125925) (lf 68725987057755) (lf 14093884496544365527102) (lf 138551351017536))) (node (node (lf 9961593105864873607174) (lf 16980123837) (lf 13134568226422339960868) (lf 3473729)) (node (lf 85837127663781805736280084) (lf 44535120453641) (lf 59930162339885) (lf 3391869)) (node (lf 55528088969221) (lf 123709085556881) (lf 141303419314353) (lf 13422362664)) (node (lf 1433771) (lf 139103053766869) (lf 141303419248833) (lf 13422477384)))) (node (node (node (node (lf 4630585349) (lf 16913129596) (lf 4630585349) (lf 4630585349)) (lf 106114751783085) (lf 53332690034775) (lf 3326217)) (node (lf 14026940553) (lf 1432179870104141854) (lf 7584161895) (lf 3490133)) (node (lf 14966595743) (lf 12175328519692063703106) (lf 9298240007368016167116) (lf 704519)) (node (lf 1892527) (lf 6510272597) (lf 974953) (lf 125355869110316))) (node (node (node (lf 22541666164741) (lf 125359358771296) (lf 22541666164741) (lf 22541666164741)) (lf 1387141674136125460) (lf 6510321697) (lf 3277089)) (node (lf 117108525703317) (lf 811075) (lf 132506789404873) (lf 3539301)) (node (lf 106113677910173) (lf 7315628109) (lf 140203907735783) (lf 116558433779736)) (node (lf 11745452195) (lf 6376104027) (lf 141304224653501) (lf 138550545711156))) (node (node (lf 9887797121270329483268) (lf 68723839311925) (lf 6778806307) (lf 3424565)) (node (lf 2214797321) (lf 125907840311429) (lf 62129722712109) (lf 3391859)) (node (lf 1351843) (lf 1712335) (lf 111225344864161882050265136) (lf 116558702215196)) (node (lf 6936768500368374268044) (lf 68725987057749) (lf 17181958366) (lf 1695811))) (node (node (lf 1433759) (lf 12684992669) (lf 127558718357668) (lf 3178821)) (node (lf 121506840682651) (lf 5436416009) (lf 132507057873125) (lf 3539325)) (node (lf 55528894275589) (lf 132505178546321) (lf 9445818464107209818288) (lf 704552)) (node (lf 62125695688749) (lf 139103322218709) (lf 1157564758318907584) (lf 131954818023496)))) (node (node (node (node (lf 10000343173) (lf 123159530176596) (lf 10000343173) (lf 10000343173)) (lf 132504104607917) (lf 69825498701855) (lf 3211535)) (node (lf 1220629) (lf 1441187619047702576) (lf 7047274537) (lf 3277149)) (node (lf 1318945) (lf 1794255) (lf 1957999) (lf 16107044871)) (node (lf 1333122667527872548) (lf 794711) (lf 8389615707) (lf 139649520484396))) (node (node (node (lf 40134926082057) (lf 139653010145376) (lf 40134926082057) (lf 40134926082057)) (lf 12617949348) (lf 123710025212113) (lf 3457321)) (node (lf 99516339626117) (lf 55530236715013) (lf 131957033582792) (lf 3309933)) (node (lf 123708011454623) (lf 15906513101) (lf 140203773485231) (lf 126454038577176)) (node (lf 1417261) (lf 12765696389844770185242) (lf 140754468700348) (lf 12885549120))) (node (node (lf 112710479093893) (lf 33538661785629) (lf 59930162520101) (lf 3277117)) (node (lf 10671595675) (lf 1026937276964839556) (lf 68727060930661) (lf 3424633)) (node (lf 29139809902627) (lf 1712209) (lf 141303419363565) (lf 126454307012636)) (node (lf 8707709976289488437388) (lf 68725718556701) (lf 141304359002337) (lf 15301640259))) (node (node (lf 1187857) (lf 106115557138589) (lf 108203214782563847118798918) (lf 3162443)) (node (lf 6936696433977169445004) (lf 8560226109437932765320) (lf 130307900350637) (lf 3441023)) (node (lf 125906229436579) (lf 1786068) (lf 974947) (lf 16107044904)) (node (lf 35737416605737) (lf 139103322218653) (lf 3195139) (lf 14228774996))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640271) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695672337) (lf 9298167940976811344076) (lf 3350935)) (node (lf 3288604689) (lf 103915996946589) (lf 16040927463) (lf 3342667)) (node (lf 8117414157133615890572) (lf 630851) (lf 139104396091597) (lf 11543085063)) (node (lf 810742502000967812) (lf 51132995510293) (lf 1666398940256026674) (lf 11543273516))) (node (node (node (lf 11074183301) (lf 139652204838996) (lf 11074183301) (lf 11074183301)) (lf 1080969475564880016) (lf 140202833862875) (lf 3178773)) (node (lf 29138736029701) (lf 106115489988768) (lf 7047258153) (lf 3342687)) (node (lf 35736342732817) (lf 5436448837) (lf 69826572574767) (lf 94568200896536)) (node (lf 1400875) (lf 6510256153) (lf 68727731888189) (lf 13893009460))) (node (node (node (lf 83572548509828) (lf 131956831289446) (lf 83572548509828) (lf 83572548509828)) (lf 1540250) (lf 1013431976714698912) (lf 3457325)) (node (lf 954862087250813060) (lf 125907840344261) (lf 16040960235) (lf 3342703)) (node (lf 123705863938193) (lf 14832738445) (lf 1974385) (lf 94568469331996)) (node (lf 97318390292621) (lf 14967070875) (lf 14093884496544902529118) (lf 125357211287616))) (node (node (lf 647185) (lf 12953559221) (lf 13134568226422340206628) (lf 3375425)) (node (lf 15944730714125) (lf 15436726471) (lf 62129722466349) (lf 3187075)) (node (lf 55528357437477) (lf 123709085556937) (lf 141303419347153) (lf 12080021544)) (node (lf 11879702699) (lf 123709890978005) (lf 141304224686305) (lf 13422420040)))) (node (node (node (node (lf 872488965) (lf 16107044943) (lf 872488965) (lf 872488965)) (lf 62126769446929) (lf 9298154428528259072156) (lf 3547567)) (node (lf 11879456909) (lf 9298023808193998979228) (lf 7047274597) (lf 3342673)) (node (lf 6375858207) (lf 745539) (lf 139104127590573) (lf 647175)) (node (lf 1026919682631049348) (lf 14295802005) (lf 8523800679) (lf 116559775957036))) (node (node (node (lf 581639) (lf 16107044950) (lf 581639) (lf 581639)) (lf 29140480991253) (lf 1144036915530023070) (lf 3522845)) (node (lf 83418980732527781374738436) (lf 140750441808032) (lf 7047028777) (lf 3391845)) (node (lf 53330676293649) (lf 6241755205) (lf 110621361574202983892762670) (lf 109961363914776)) (node (lf 11611234467) (lf 794649) (lf 1711436586065559612) (lf 125356405981236))) (node (node (node (lf 24740957888517) (lf 139654083887216) (lf 24740957888517) (lf 24740957888517)) (lf 1548349) (lf 1153045214430625952) (lf 3326257)) (node (lf 1253401) (lf 125907571875973) (lf 1941613) (lf 3457393)) (node (lf 123708011454617) (lf 647239) (lf 62129722499121) (lf 109961632350236)) (node (lf 130303739125901) (lf 53332555816989) (lf 14093884494345342271550) (lf 139650862661696))) (node (node (lf 1302673) (lf 12685058221) (lf 130307766132901) (lf 3506497)) (node (lf 85837127663781805736280076) (lf 5436416069) (lf 68726792233005) (lf 3416479)) (node (lf 29140078338053) (lf 132505178579089) (lf 9445818464107210014928) (lf 647208)) (node (lf 16040452267) (lf 121510733455517) (lf 1157564759124345056) (lf 123158724870216)))) (node (node (node (node (lf 1409392645) (lf 17046683727) (lf 1409392645) (lf 1409392645)) (lf 132503030849709) (lf 69825498701915) (lf 3195149)) (node (lf 11879587985) (lf 1432213954964602910) (lf 62129454243913) (lf 3359063)) (node (lf 1302683) (lf 1695949) (lf 8855504637150434525356) (lf 15033171975)) (node (lf 15436464290) (lf 712789) (lf 25233899624) (lf 126455380754476))) (node (node (node (lf 40134925950981) (lf 126458870415456) (lf 40134925950981) (lf 40134925950981)) (lf 1387137825643986964) (lf 53332555735073) (lf 3178789)) (node (lf 99516071190661) (lf 1613893) (lf 132506789388489) (lf 3359079)) (node (lf 123705863954589) (lf 7315496973) (lf 132507192058031) (lf 10201251864)) (node (lf 15772016811) (lf 8255152219) (lf 141304224522429) (lf 139650057355316))) (node (node (lf 95117487743109) (lf 35738221912093) (lf 7181492323) (lf 3473717)) (node (lf 10805780629) (lf 125908377182341) (lf 68726792478821) (lf 3252619)) (node (lf 11476967587) (lf 1695943) (lf 13577312605488510795824) (lf 10469687324)) (node (lf 8707709976289488486564) (lf 68725987057741) (lf 140754603065566) (lf 14227767363))) (node (node (lf 1695903) (lf 16980091053) (lf 129757741613220) (lf 3195205)) (node (lf 121506572230805) (lf 114912455614661) (lf 139104396091627) (lf 3359103)) (node (lf 88255274378863047984037892) (lf 132506252353681) (lf 9445818464106941382832) (lf 15033172008)) (node (lf 35737416622121) (lf 123709890928797) (lf 1157563658807279808) (lf 138551887888456)))) (node (node (node (node (lf 11074084997) (lf 125358553464916) (lf 11074084997) (lf 11074084997)) (lf 132503030833297) (lf 69825364451415) (lf 3244303)) (node (lf 29138736029715) (lf 1441187619047702560) (lf 7584161893) (lf 3211615)) (node (lf 35736342749213) (lf 1925327) (lf 62129856929895) (lf 16912449543)) (node (lf 10920940892388331913224) (lf 6510272537) (lf 8523833451) (lf 105565196386356))) (node (node (node (lf 79791760533807327459983364) (lf 126459138850916) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12617949332) (lf 123710025212065) (lf 3522857)) (node (lf 117108525670533) (lf 55531042086981) (lf 1925227) (lf 3211631)) (node (lf 88521223381137) (lf 14832738501) (lf 140203773452463) (lf 131951596797976)) (node (lf 90671650296583557193433100) (lf 14967087323) (lf 1153060608667254972) (lf 13893107776))) (node (node (lf 112711552835717) (lf 68723570810925) (lf 59930430971941) (lf 3326269)) (node (lf 14698127515) (lf 1630279) (lf 62129722662989) (lf 3449251)) (node (lf 55528088969251) (lf 62128917192781) (lf 132507192107217) (lf 131951865233436)) (node (lf 4228259887) (lf 68725718491165) (lf 141304359002305) (lf 15435874371))) (node (node (lf 5435957261) (lf 139101174472885) (lf 13208400242012188368994) (lf 3195211)) (node (lf 8117288054694580748428) (lf 1044945627757707400) (lf 139104127639725) (lf 3539327)) (node (lf 99517413499013) (lf 1744981) (lf 974899) (lf 16912449576)) (node (lf 26941055115281) (lf 139103053717709) (lf 3227907) (lf 704591))))) (node (node (node (node (node (lf 1335429) (lf 15302516836) (lf 1335429) (lf 1335429)) (lf 35737416572945) (lf 8265136760400524181660) (lf 3449251)) (node (lf 5436088337) (lf 139100905971885) (lf 130857454854342) (lf 3178833)) (node (lf 4228128799) (lf 745549) (lf 139104396091565) (lf 12080021511)) (node (lf 1026919682631049378) (lf 1531274456545656852) (lf 1040503) (lf 109962706092076))) (node (node (node (lf 13221798021) (lf 15033172054) (lf 13221798021) (lf 13221798021)) (lf 3557187619) (lf 123710025195679) (lf 3227925)) (node (lf 29139004465157) (lf 140750441906352) (lf 7584161865) (lf 3490145)) (node (lf 53330676293661) (lf 6241787981) (lf 69826438291503) (lf 98966247473176)) (node (lf 1342130966160039970) (lf 696393) (lf 68726792364093) (lf 116560312827956))) (node (node (node (lf 109960827576452) (lf 138553901154406) (lf 109960827576452) (lf 109960827576452)) (lf 12617859226) (lf 1153045214564941984) (lf 3522861)) (node (lf 954862087519248516) (lf 112713432342661) (lf 15906726059) (lf 3375473)) (node (lf 123708011454621) (lf 8707854109071898083468) (lf 62129856946281) (lf 98966515908636)) (node (lf 130304007577771) (lf 1794203) (lf 14093884496544902529086) (lf 126456722931776))) (node (node (lf 647199) (lf 12953559213) (lf 13134550210374361710628) (lf 3408193)) (node (lf 18143888187405) (lf 1646665) (lf 68726792429645) (lf 3219847)) (node (lf 29139809902597) (lf 132505178579145) (lf 141303419347121) (lf 12885426216)) (node (lf 1450159) (lf 139103322218715) (lf 141304224686273) (lf 13893173320)))) (node (node (node (node (lf 1409359877) (lf 16107823216) (lf 1409359877) (lf 1409359877)) (lf 91880723694654925561987088) (lf 9298167940976408625308) (lf 3211529)) (node (lf 10805715081) (lf 69823350956079) (lf 57731273498697) (lf 3391829)) (node (lf 10805829787) (lf 876611) (lf 130307497500845) (lf 1695751)) (node (lf 1433763) (lf 120960574849172) (lf 8523800663) (lf 11543429164))) (node (node (node (lf 1122313) (lf 16912449622) (lf 1122313) (lf 1122313)) (lf 33538661720085) (lf 1843297) (lf 3178785)) (node (lf 86321931657349) (lf 565315) (lf 132506789404901) (lf 3424613)) (node (lf 87046200935750735069642768) (lf 7315497029) (lf 132507192090855) (lf 10201194520)) (node (lf 129204227498147) (lf 598041) (lf 14020088513050138345532) (lf 126455917625396))) (node (node (node (lf 42334217805837) (lf 139654889193596) (lf 42334217805837) (lf 42334217805837)) (lf 35738221977645) (lf 6913040483) (lf 3375413)) (node (lf 18143619751945) (lf 125908377247941) (lf 62129722712165) (lf 3482023)) (node (lf 123708011454609) (lf 778319) (lf 13577312605488510992464) (lf 10469629980)) (node (lf 103915728511141) (lf 68725718605909) (lf 140754603065566) (lf 13422362691))) (node (node (lf 1433745) (lf 12685058205) (lf 129757943210180) (lf 3522881)) (node (lf 88521223397525) (lf 44535120437257) (lf 110016382146554406048989228) (lf 3441021)) (node (lf 55528894341157) (lf 132506252353737) (lf 9445818464107210014896) (lf 1695784)) (node (lf 1450033) (lf 139103053766813) (lf 1157564759124345024) (lf 125357748158536)))) (node (node (node (node (lf 4630683653) (lf 17047347326) (lf 4630683653) (lf 4630683653)) (lf 132504104607919) (lf 69825498701911) (lf 3326221)) (node (lf 14027202705) (lf 1581121) (lf 62129454243881) (lf 3359067)) (node (lf 14966579355) (lf 1794253) (lf 9298240007368015970476) (lf 15301640199)) (node (lf 26940786647049) (lf 5839167513) (lf 8523849851) (lf 131952938975276))) (node (node (node (lf 22541666230281) (lf 131956428636256) (lf 22541666230281) (lf 22541666230281)) (lf 1387141674136010772) (lf 6510223393) (lf 3408169)) (node (lf 117108257235077) (lf 55530505183301) (lf 131957033582820) (lf 3424615)) (node (lf 106113677910169) (lf 14027432133) (lf 140203907735727) (lf 123155503644696)) (node (lf 15771984035) (lf 6241869851) (lf 140754468831452) (lf 12885450816))) (node (node (lf 95118293082253) (lf 68723839311917) (lf 106993846205060452603936802) (lf 3506485)) (node (lf 88520954912905) (lf 954875284611965060) (lf 59930565189677) (lf 3375481)) (node (lf 1400995) (lf 1827023) (lf 13577312605488242360368) (lf 123155772080156)) (node (lf 8707709976289488486540) (lf 68725987057693) (lf 17114710238) (lf 704579))) (node (node (lf 1695919) (lf 16980091037) (lf 1062977070777794724) (lf 3227973)) (node (lf 121506572230797) (lf 1044949476249747652) (lf 132507057873069) (lf 3383707)) (node (lf 99517413499043) (lf 8265082710607389065360) (lf 9445818463007429755056) (lf 15301640232)) (node (lf 62125695688745) (lf 139103322218701) (lf 3162371) (lf 139651399532616)))) (node (node (node (node (lf 13221568645) (lf 126458065109076) (lf 13221568645) (lf 13221568645)) (lf 132504104607889) (lf 69825364418591) (lf 3260687)) (node (lf 29139004465171) (lf 1441187619047604256) (lf 62129454227529) (lf 3244383)) (node (lf 35736342749209) (lf 1925339) (lf 69826572574827) (lf 17046683655)) (node (lf 1333122667058069512) (lf 712777) (lf 8523833435) (lf 12080144436))) (node (node (node (lf 84122371432581) (lf 131956697071716) (lf 84122371432581) (lf 84122371432581)) (lf 12148048020) (lf 123710025113761) (lf 3195179)) (node (lf 117110136348821) (lf 55531042021381) (lf 7449976939) (lf 3244399)) (node (lf 106113677893785) (lf 15906480325) (lf 8855513644349823500462) (lf 138548666662936)) (node (lf 90673421238059478307651620) (lf 1810651) (lf 139104060407996) (lf 116561118134336))) (node (node (lf 112711552966797) (lf 68723570810909) (lf 57731139018789) (lf 3277119)) (node (lf 14698143899) (lf 56630687899719) (lf 62129722662957) (lf 3473785)) (node (lf 29140078338083) (lf 62128917192777) (lf 141303419363561) (lf 138548935098396)) (node (lf 7449485359) (lf 105180088500219139439820828) (lf 141304358904033) (lf 16107044931))) (node (node (lf 2214731785) (lf 106115557073053) (lf 13208400238713586335814) (lf 3244363)) (node (lf 8117414157133615939732) (lf 1044949476249747592) (lf 139104396091621) (lf 10200743943)) (node (lf 125906229502117) (lf 6241820741) (lf 1007715) (lf 17046683688)) (node (lf 62125695672361) (lf 121510330736797) (lf 3252619) (lf 1695830))))))
set_option maxRecDepth 65536 in
private def p2481618 : Prog := (q (q (q (q (q (q (q (q (q (q (q (q (w 0x2112428c2030535 0x20fa429c49d091a 0x214e429883d0926 0x215640c839b1035) (w 0x215e1cd83ad0e69 0x209c42cc39f0fd9 0xe6c1d587ea90b7 0x2242fc85b10bb)) (q (w 0x1b94324486182aa 0x1bb432846498c32 0x1b62431c6d90ca3 0x219e37588658dda) (w 0x21ae2d588698b2a 0x194a436c24d0b55 0xc7c206486f8c0e 0x21ce13e85b890e3))) (q (q (w 0x19fa43ac3f30b6d 0x1418985fd0daa 0x1a3e376868e90ef 0x21e63f8849b0ed5) (w 0x1ac243dc60d0cdd 0x21fe32a887d8d9e 0x17fc2fe488188ca 0x1b9c30d45fd800a)) (q (w 0x17fe002806b0bf6 0x1b6c441c6dd0cd1 0x1ad2443c29d110b 0x1bb437546b58dee) (w 0xa74445c6671113 0x223e43786ee911b 0x11c2448c1690461 0x1b8a449c50302fe)))) (q (q (q (w 0x53c03c48958c1a 0x5bc11848978276 0x26244dc25d1133 0x58c118489d80ae) (w 0x1ac3028622913f 0x188e05f82408c0b 0x1e2368c6d10b09 0xf6c2d648a18296)) (q (w 0x229626685aa9147 0x1e1a453c60d0cb1 0xe843f548a982c6 0xfe41f483209157) (w 0x22be20085be915b 0x60c00448b18a1a 0x48c15048b382f6 0x22de35a86d6916b))) (q (q (w 0x2245cc6dd0db5 0x1bdc37a48bb804a 0x22f6138823c8deb 0x22cc11d48bf8172) (w 0x230e459823e9183 0x9f411e48c58172 0x8ea464c0b9118f 0x233645988cb84e2)) (q (w 0x8ea35bc6dd0d6d 0x1bd436348cf82fe 0x234e44486c891a3 0x1a9a46ac38d08e9) (w 0x222c15046a78d52 0x235e20085ba8d53 0xc4c30d86e70cf9 0x54c45d48d980d6))))) (q (q (q (q (w 0x8ec46dc23d1177 0x237e08b80e091bb 0x20ca470c8b30481 0x1aba471c7c5029a) (w 0xdbc22646af8dba 0x239e3fd807891cb 0x1652474c4930b29 0x1b9c31f48eb891a)) (q (w 0x23b632886668c7f 0x1902477c50d0b71 0x22542ca46418dda 0x221414f466f8cde) (w 0x16e244ac49d0b2a 0x9f411d48f18a0e 0x23d637686ac91e7 0xb2423948f78d92))) (q (q (w 0x1ab643286ac91f3 0x1bc4322c6cf0c89 0x1836306862c90cb 0xbfe1a9835505fd) (w 0x119a316c6090ca9 0x1bc247dc44f091a 0x21942d548fd8d9e 0x19bc15048658382)) (q (w 0x165c27485aa91ff 0x221644282a09203 0x1ac42ca86090dbd 0x241629985d09207) (w 0x16da483c2870475 0x8da484c33f067a 0x18aa485c2a111da 0x5dc483462b8dda)))) (q (q (q (w 0x243e2c58772921b 0xa1c488c1770481 0x245643185949227 0x245e12782530f31) (w 0x1ba248cc1ad03a9 0x240c47d491b8dea 0xfec0a088e4923b 0xee41db8438923f)) (q (w 0xee61b2844c876f 0x6f40e084c3034d 0x130e13b85ba834f 0xc4a490c26d0489) (w 0x14842a749238cfa 0x249e164846e924b 0x912494c1ab0485 0x24a403c892b81b6))) (q (q (w 0x24be2c085ac925b 0xe1a498c5e511e1 0x182e32b860b0d26 0x1f0a32bc6dd0d21) (w 0x206a348c13f0282 0x8c2349c8210bca 0x172a499c46710fe 0x1bba2e5c5cd0af2)) (q (w 0x223c2d545cd8dba 0x24de2cb85aa926b 0x24e612283c50bad 0x1d5249dc44f08c9) (w 0x19ec189493d8b16 0x7a403c45f98bf2 0x161c2ca467b812a 0x25062828320927f)))))) (q (q (q (q (q (w 0x250e10f821700f1 0x1d524a2c26b0b75 0x24f42ca4947872a 0x252e1cd87549293) (w 0x25363a684ad0e85 0x11ba4a7c4a90e85 0xde4190495189e6 0xb24237850109e6)) (q (w 0x2556064807892a7 0x254c3ac84a50e85 0xe543a984890ea2 0x254c4a7875c92a7) (w 0x254e2978486929f 0x15b24a7c94f0ea9 0x13fc2db495789ea 0x256e29885d092b3))) (q (q (w 0x25244a6894f1291 0x253625888f89293 0x25763a684a70eb9 0x224afc27d0b75) (w 0x18924b0c18102f2 0x1405685f70dca 0x258e43385aa8c4b 0x197e30f86c10cbd)) (q (w 0x8ea14ac06b052a 0xf04070496584ca 0xd0c263832092cf 0x25ae12e823092d3) (w 0x61e0c380070319 0x8c20c6c6f70d29 0x454070469590c6 0x11942bf85aa92db)))) (q (q (q (w 0x25c6445829a92df 0x762450c1391141 0x11924b9c2750362 0x1ac44bac5af0afe) (w 0x195430386090dde 0xb3423946078ca6 0x25e602f81da92ef 0x180618986010d01)) (q (w 0xb3c23a46818d36 0x25ee02f81048d37 0xa724bec5891091 0x19fc189497f8246) (w 0x220e44186388cff 0x18e24c0c4af08e1 0x220c0d146398dba 0x1826304863a9107))) (q (q (w 0x8f24c1c05f03b1 0x2e411e4985817e 0x186e30d806a930f 0x8ea4c4c4db0b55) (w 0x23f4358498b84f2 0x83c324806a8d63 0x8641098078841f 0x23f646985588c93)) (q (w 0x18b431d498d8b56 0x18ee35884648c5b 0x16be2c085830b5e 0x16fa4c7c3f5071d) (w 0x12840d14991899a 0x9b4120499382d2 0x1a163428312932b 0x16b24cbc2530f99))))) (q (q (q (q (w 0x2a4412499987ae 0x6c06b80449337 0x14142db499d811e 0x26862998486933f) (w 0x1b2a308c6d50c21 0x19da4d1c6db0dba 0x17dc00246778daa 0x4f408245f78dca)) (q (w 0x165c2e449a580ae 0x194c2e685ac934f 0x209a329c2330b9b 0xe5441349a98b16) (w 0x103c18b84089357 0x103e25a846e8813 0x16524d6c2690551 0xd7c2ac49af8952))) (q (q (w 0x26ce43385b09363 0x26d627484e3107d 0x26aa4dbc2690489 0x17844d649b98746) (w 0xd641a98574935b 0x21c618c88709377 0x112c1ab842900f1 0x26fe1b8844a937b)) (q (w 0x27061d483950e69 0x31c12580070371 0x36407c887112ce 0x10a40f489bd0122) (w 0xab42e985d10876 0x8ac2f1814d0552 0x1e0dd837d0b42 0x1c063c3950f81)))) (q (q (q (w 0x1de2003c9b91382 0x3e643c84ad0932 0x10ee0b781630eed 0x21c62d786070461) (w 0x36243cc3951051 0x26bc3b949bd815e 0x1b6441889c38b0e 0x138c2d886eb0dda)) (q (w 0x1c1ca83c904ba 0xcf419c82f68dd7 0x25f62c3897c938b 0x1faa4e3c4a70ed5) (w 0x272e1ca89c9874e 0x1bac4e6c3951059 0x4fc0a684088dd7 0xd0c2628320939f))) (q (q (w 0x17324e8c5750aee 0x2a441882370b2e 0xe541e483f9129e 0x15b427988288b9b) (w 0x20ac2e683210a5e 0xdbc2f583950912 0x129424d83bd06ae 0xdbc225877302c6)) (q (w 0x17361ca825d0bd6 0x16541d18395104e 0x253e1be85a1139e 0x253c4e7c3a30e6d) (w 0x2a40a3872093a7 0x58c2ca82370b9a 0x19c432c89d30e46 0x1d042cb85ad0de6))))))) (q (q (q (q (q (q (w 0x173612e83c9129e 0x16b42cb889f0efd 0x19c43778659125e 0xf2436d86e30dba) (w 0x162c418465984ba 0x19642e646db8b0e 0x1bac06389cb0db6 0x66a003c0070752)) (q (w 0x38c20645cd8c5a 0x12cc29985748cb3 0x1bae13382aa8dbb 0x2641a280570819) (w 0x22761b9889c929f 0x274e18a831b0809 0x1e4a4eac3c10489 0x6ac12349d782d2))) (q (q (w 0x187e360861e93b3 0x103232fc65f00d5 0x16b24edc3150636 0xd4c22549dd8b2e) (w 0x2a432949df86ae 0x14e42e8465384be 0x1864372862e93c3 0x107446c49e380d6)) (q (w 0x384122441f883e 0x279e26285d093cb 0x11da4a7c01d129d 0x253c0ed49e98a06) (w 0x70c0488028929f 0x2419e8339129e 0x3cc07a80f7080a 0x24b44ea81ad12d2)))) (q (q (q (w 0x9cc4e98243048a 0x2207ac5a106fa 0x5a439c494f835a 0x219c2d449698e46) (w 0x90a4e9c597127e 0x27b613989eb8362 0x27be07a87bd115a 0x22b24f8c3a70f71)) (q (w 0x12a449f48ad93d6 0x22b613f88ac93e7 0x22b44fac3950ffd 0xa9207ac0f513de) (w 0x110415348ad84ce 0xea43a04441854a 0x1024133844093df 0x75a204c5a106fa))) (q (q (w 0x2552220c343068a 0x84c2d0837d13b6 0x31c4e084090432 0xe543c740f581ea) (w 0x1e00380f50813 0x3d632586c10c65 0x1112325c6f50dad 0x1b9c35e46c186de)) (q (w 0x19f618985290cfa 0x276e28784fb0641 0x253a44ec0431139 0x27de0ed81d500b2) (w 0x240d6c1ad0485 0x27ee13980af13f3 0x27f610e821500f1 0x22368c6f70da1))))) (q (q (q (q (w 0x10942e949ff80b2 0x280e2c184649403 0x2392496c2731259 0x21f42354a058bbe) (w 0x82c46c4a078dbe 0x147e2a785590a3e 0x282625284a9107d 0xa4a2fdc5fb0009)) (q (w 0x434105865f8cbe 0x15440fb85c50aa2 0x59c2fe4a0b8b8e 0x1baa506c229044e) (w 0xf6c3294a0f8bc2 0x187e30f806a8ca7 0x11f2456c8ad018d 0x284e2908a11889e))) (q (q (w 0x1e250ac5e10559 0xd642a1437186e2 0x10ae1ab842a8a87 0x1502216c3570859) (w 0x26e442a454186b2 0x14fe1ac853e90ab 0x19ea1bbc35306ed 0xd2c1b1467b86b2)) (q (w 0xb8601682e086c7 0xb0201ec02b0079 0xd3c21042c1855e 0x108e1a784228843) (w 0x14a2296c3510a59 0xd44295452986a2 0x115e15984568a57 0x25ca49dc48d1275)))) (q (q (q (w 0x86c507497389fa 0x23ae2c488ea941f 0x19f250bc58911d1 0x26ec4e8467d86a2) (w 0x16301800493a3 0x1aa301c61d00d5 0x188403546198c32 0xc4e341831280d7)) (q (w 0x115a1ddc6970775 0x1b4c2c244578d56 0xeee37b83ba8b0b 0x161230ec6cf0d99) (w 0x19c432345858dda 0x18f6338863c8c43 0x185230cc6e50c31 0x1b9c33a46158dce))) (q (q (w 0x17ee37385fa8c8f 0x19e2338c6e71245 0x1b5431346758daa 0x1ae351806a8c4f) (w 0x184a189c6a30625 0x198c30b46138cc6 0x18a633186288c2f 0x1972326c6630c99)) (q (w 0x198c002465d8cc6 0xd3415882e0800b 0xb8e1aa82e285c3 0xc82172c35505c9) (w 0xc82331c7bd0362 0x5d233cc1d709ee 0x17f431a867f09ce 0x5a43ac41758bee)))))) (q (q (q (q (q (w 0x166433f46358e86 0x16c42d583d107ba 0x1e406d82468d07 0x1ddc26d877a8d2f) (w 0x84c10c86968d47 0x8a42fe469784ce 0x3744db46ab844e 0x10c1b980988d9b)) (q (w 0xe7c1d787348d9f 0x1b4c455872c8da7 0x1b561cd87fe8da7 0x20ec372c39b1061) (w 0x209c1d087368dcf 0xeac40146ed90ae 0x1b5440146f78fce 0xa9406486489157))) (q (q (w 0x14e4265492384ce 0x21430286a49433 0x16b408483b30842 0x22244d3829d0536) (w 0x1b8c36c86f510f6 0x236250dc5970dae 0x17fa50ec1f909a2 0x1dd250fc76d0ed2)) (q (w 0x3aa510c833094a 0x88a075c3d7024e 0x80c2ac4a2380da 0x289e0ff8558944b) (w 0x8ea514c35d11b1 0x2ec0044a2b82ee 0x1e2c4a08796945b 0x7f402581c0945f)))) (q (q (q (w 0x105420d88d883fb 0x28c626685bc8837 0x11fa519c5070b79 0x14842e34a35889e) (w 0x9342df4a378b1a 0x23de47b85509473 0xc8251dc16508c9 0x142c27c8a3d8f4a)) (q (w 0x290631e81a0947f 0x290e227849108c9 0x291614782910c05 0x275a523c1631215) (w 0x1ef419049d782c6 0x292e14485ba9493 0x8c2526c51b0ba1 0x13e42df4a4f91da))) (q (q (w 0xb14258846e94a3 0x2956162840e94a7 0x295e290858d0b89 0x19fa52cc2810551) (w 0x1dbc1904a5b89ba 0xd441a785c494bb 0x41c08485c894bf 0x298e34e842094c3)) (q (w 0x210c532c50d0b7d 0x179c41b4a678f36 0x17743dd4a698bd2 0x11842a84a6b902a) (w 0x29b60fb81e30336 0x29be1a583510aad 0x29c62ed85d9106d 0x29c442685e51075))))) (q (q (q (q (w 0x29ce126824094e3 0x68253ac03b033d 0xa72008c19b0022 0x5640cd4a77824e) (w 0x5760ae846494f3 0x1e0a53dc6ab0cfd 0x28f253ec1ff0412 0x29fe3c0851109fa)) (q (w 0x2502540c1ef0555 0xc824a0c83f100e 0x13fc2858a83901e 0x141c2888a82950b) (w 0x292428287c8950f 0x250654289409513 0xc82545c57b0b29 0x204c1904a8d8ff6))) (q (q (w 0x2a4602f8346951f 0x68a549c0590051 0x180a54ac03302d6 0x80c3b14a978252) (w 0x1f6c38b88d89533 0x1e1446c4a9b900a 0x11c254ec7890e0a 0x114c0ae4a9f8962)) (q (w 0xd2c1a8854e82bb 0x2a860bd800888a7 0xf64551c4e10b51 0x2a9e5168756954b) (w 0x2aa613d82790e89 0x1fa21efc68107bd 0x177c4214681875e 0xa82555c83f1066)))) (q (q (q (w 0x1aea094c2070252 0x262a35dc4ef0626 0xa3c14d4aad82fe 0xa4414e4aaf83ea) (w 0x2ac655788d9023e 0x2362559c21b1159 0x173a55ac7010e96 0x77c33e4ab78a62)) (q (w 0x2aee0ef819a9573 0x41255ec3d70ea5 0x114451d4abf80ae 0x2ac60948ab09583) (w 0x15b2561c51b0b89 0x5dc0044ac585ea 0x8ec564c17d158f 0x2b360128ac69597))) (q (q (w 0x2b2a45ac2091169 0x9fc3c04acf850a 0x9fc3ab4ad18e8e 0x7fc4c64ad38f22) (w 0x5dc5534ad589c6 0x8f2553c23b047a 0x13a451d4ad784f6 0x5fc142823a95b3)) (q (w 0x16ac447823095b7 0x2b7626d8169111f 0x2b7e2d588d30a9d 0x163e2c784170b89) (w 0x13a443e86f10b55 0x9fc1554ae195b2 0x5dc5164ae38436 0x1542572c23d0476)))))))) (q (q (q (q (q (q (q (w 0x2b9e49b88d391a6 0x153a29dc53b0ba1 0x16c2574c5c511a2 0x177c4ad4aeb8d52) (w 0x2bbe05c899495db 0xf416086470c1d 0xbc400983ad0746 0x135e26b8ac08c8f)) (q (w 0x111a4aac19312a9 0xdc2560c3e5084a 0xdc6223844d0852 0x2bc61f883690899) (w 0xc02579c9150465 0x19d433f4af586de 0x4640654af785c2 0x2bee0ab81b895f3))) (q (q (w 0x2bea57ec1730469 0xd9c1a34afb83d6 0x2c06090829c95ff 0x92c121826901c1) (w 0x220e44182a09607 0x10b2582c4ff0b71 0x5a42334b078226 0x2c2e1f585ba9613)) (q (w 0x8ca586c4df0aa1 0x12ac2ab48ed91da 0xb7c23d4b0f86be 0x10e609384389623) (w 0x290a589c02705ad 0x7a42a14a4382d2 0x28a22a1c5770ada 0x2c411e4a2986c2)))) (q (q (q (w 0x2c5e2cf88d8962b 0x2c5a267c4cf14b5 0x2c4c2374a5b8b3a 0x2c5e16f84809627) (w 0xa9a58cc1630345 0x90258dc1330c92 0x95c14d4b1d82b2 0x2c8605c823e963f)) (q (w 0x16c2591c0170c49 0x5fc11f4b258d62 0x284e2458a12964f 0x1712045c08b008d) (w 0x12544924b298dea 0x2834119492586be 0x16642d54a0d846e 0x7e450e88d91657))) (q (q (w 0x2cae2688b2a943b 0x2cb624b85230aad 0x2cbe147829111b1 0xe3c0ac809b046d) (w 0x66a598c2c9129a 0x2cd62508b3382d2 0x135433f4b378412 0x2cee2bf85a89673)) (q (w 0x8c247ec8fd0b61 0x2943554b3d9406 0x118a59fc2370462 0x104c46c4b418afe) (w 0x4b415044138832 0x4b446c4419840e 0xccc1e5867e9687 0x16b25a2c5ad0b56))))) (q (q (q (q (w 0x2d261e58b478b36 0xe3a5a5c4bf10ed 0xa143114b4d8166 0x2d3e126823a8c47) (w 0xa825a8c1610461 0x13642d54b538256 0x22dc2404b558b32 0x162424d8594916f)) (q (w 0x2d6625789a096af 0xaa415381110cf5 0x204041855896b7 0x2d762f085d08103) (w 0x2d7e0a1813300f1 0x11aa5b0c4af1125 0x12bc2374b6382d2 0x2d9e0b7821096cb))) (q (q (w 0x2d9a5b4c1610bf9 0x160c2334b6782d2 0x27c1194b6b8462 0x5cc35585fb16db) (w 0x1a542ca4b6f82c2 0x15ec2c184a502d2 0x2dc62ec89048d2b 0x2db25b9c1df08f9)) (q (w 0x27c2fe4b758d56 0x2de629e85d096ef 0x24da5bdc92f0461 0x19cc1604b7d90ce) (w 0x16042d54b7f8bee 0x2e060b784e912d6 0x16ac1e883dd1671 0x1604113892f0bfa)))) (q (q (q (w 0x8dc118809f014e 0xf445a34b3984be 0x2e0e31d8900968f 0x16aa5c2c53316b9) (w 0x8d25c3c59909aa 0x2e260b48229013a 0xa6a5c5c17b0475 0x2e3e1298b8d8412)) (q (w 0xc825c8c0270011 0x165c4cc47518ea2 0x97c12887ca9727 0x2a40518732972b) (w 0x2e6600f82da972f 0xbda5cdc1150195 0xc541a983551732 0x273e4e787329733))) (q (q (w 0x2e761d28397104d 0x2e7440d839d1031 0xd5c2e7439d939e 0x16345094b9d86b2) (w 0x113c24584649427 0x2e8629b85d0973f 0x2e8e3e382030f29 0x2e963df82030f19)) (q (w 0x2e9e3e082030f1d 0x9125d4c2571201 0x9bc11e4bab84e2 0xa3c29385c6975b) (w 0x138c49b45278b1a 0x2ec6266846e975f 0x1e3a5d9cb9b0495 0x17125dac75504fe)))))) (q (q (q (q (q (w 0x94c3944bb78b2e 0x21da5dcc73f0e4e 0x2d125ddc2b70576 0x123c51a4bbd970e) (w 0x5bc26f8b9e891f 0x2efe1cc87a8946b 0x9ac5e0cb9b0489 0x2f1620b87729787)) (q (w 0xaa25e3c4f90b71 0xe643b94bc984d6 0x2f3605e80089797 0x105620b841515ed) (w 0x155604380850aa9 0x2bde12581151605 0x2641a380f301c1 0x7240e181cb048a))) (q (q (w 0x72602a8027003a 0x72e14584fd0b79 0xc825dfcbbf0f41 0x5cc2334bcf902e) (w 0xd42ff42bb8576 0x9c42dd40358072 0x2f4619a80ec8bff 0x16e25e9c4ff124d)) (q (w 0x3c3124bd589fa 0x2f6631e819a97af 0x2c12316c62d0461 0x55c0ca4bdb84fa) (w 0x93c533884e97bb 0x412533c24d04a6 0x1e2c1904bdf93fe 0x2a1627c8a8497c3)))) (q (q (q (w 0x2b42543c4fd150d 0x13fc5b24aa99552 0x28be5438a2e95a3 0x2e8252ac50114a9) (w 0x2e6417f4b658bc2 0x3ae12c80ea9733 0x287a596c1f71659 0x1d3c55a4a1f8e06)) (q (w 0x2f8e13989f8956b 0x10525bfc2af16fd 0xd3c20d4415869e 0xdc64ef83708837) (w 0x104a20fc34f083d 0xd2c5144413869e 0x2c6e13f8b1a9453 0x29b25ddc2af1775))) (q (q (w 0x114c28f4a6d8942 0x147e1068a1c88a7 0x1052505ca5f1415 0x14bc26544158562) (w 0x40a50ec1b109ee 0x13dc5474be581ba 0x9cc1224be78a12 0x2fae0be800897d3)) (q (w 0x225f6c50f08e9 0x278c0974bef82a6 0x14042798a8e93c7 0x59c0ad85fc97e3) (w 0x2eb60588bac97e7 0x2d45fac1910011 0x2fe61ea85b097ef 0x94c59f4bfb89ce))))) (q (q (q (q (w 0x2ff60b48174967f 0x90a5ffc4f50b71 0x3741224c01898e 0x30160d581d29807) (w 0x1712603c4f308e1 0x16f2604c5c903c6 0x5944324c0b89ea 0x1b2c2a8486589d2)) (q (w 0x303e29088f6981b 0x22e4232857b135d 0x106a608c4a90d5e 0x2992609c20b03ee) (w 0x29c3554c158516 0x81c60cca45182f 0xa8414e82370462 0x24bc1194c1b84a2))) (q (q (w 0x16aa60ec6511112 0xd0c2dd4c1f8af2 0x48c4854c218b72 0x136c2354c238146) (w 0x309e1298236984b 0x188a5e5cbcb0ed5 0x142433c4c2982ee 0x13f4190467983ae)) (q (w 0xe643dc4c2b8a22 0x1dd41048836985b 0x5e4287869a985f 0x30c613981ac8d37) (w 0x30ce3d882090ec9 0x24fa61ac3ff068d 0x30de1298b7d96fa 0x11261ccbd90dc5)))) (q (q (q (w 0x129440e4c3b8122 0x1c3df4c3d8ee2 0x21f4377896e987f 0x1eba620c65510de) (w 0x1aaa621c83d02d2 0x2e7a622c2370156 0x24fc4244b9f981e 0x311e4d18550981f)) (q (w 0x12943b24c49927e 0x28243bd4c4b8f5a 0x2c7c4458900989b 0x122c47b488b84ae) (w 0x122e10184df146a 0x17a40a383fb0891 0x100c1f7832091ef 0x258e4b18b56946b))) (q (q (w 0x313e40183d70ea1 0x9643d286230ea1 0xc6c18e831504a6 0x31461d185ab0ff6) (w 0x1fec1d38b990fcd 0xd641aa84869733 0x3156060800898a7 0x12d447c83a30ff5)) (q (w 0x112262bc8030dee 0x9841e48751028e 0xd5c18a89370b52 0x165c18d831d06a6) (w 0x205c62b8b5710ce 0x2e7262bc76f173a 0x175440b4c598bb2 0xd6436c8889126e))))))) (q (q (q (q (q (q (w 0x240c49d4c5b86ae 0x2d644054c5d891a 0xd542c38589102e 0x21b6436823a98bf) (w 0x165c630c5d7102d 0x19fa631c35706b2 0x94c49b4b7796ee 0x319e16f87fe98cb)) (q (w 0x93412e88c10f49 0x31ae0a689de98d3 0x165c24d8c6910d5 0x31b6243880a98d3) (w 0x317c1aa835918d2 0x17845ce4c5f8f16 0x258a62fcc5f102e 0xd545ac880b18c6))) (q (q (w 0x258c6364c6984ae 0x95c63488170b2e 0x1e2c4098c5f0f7a 0xc6c1ac8503150a) (w 0x1dbc266880f06aa 0x31a661c859498bf 0x26ec2ec88170b0e 0x1464110816503f6)) (q (w 0x1c418e83150f16 0x1ef440384a500ee 0x314e629880a9377 0x24ec0ac86231731) (w 0x1e943a888f518a6 0x165412982590db2 0xc542cb858710d6 0x201c25284cd063a)))) (q (q (q (w 0x26ec5438be70f7a 0x203c18d876f18be 0x31b62ef8b9c98a7 0x1b644448c511006) (w 0x31740ac8c6316ae 0x202a628c7bd0b12 0x314c40b8c511342 0xc6c4dd8a8717ce)) (q (w 0x201c266880f06aa 0x110a4d0c76f18be 0xd5c5cc89bb87e6 0x86c28c88ab06a6) (w 0xd4c18a83590aea 0x17ac4554b99863a 0x203c62f89a11732 0x16a41e484429343))) (q (q (w 0xd4c1ab86d91112 0x161c37b859518c6 0x12242598b9d102e 0x1e940ac886c9733) (w 0x23d44448a431276 0x202c5ab86d918c6 0x1dbc26688131732 0x201c40789a10ac6)) (q (w 0x2e6636c8b5690db 0x2e760b2893b11ea 0xe9c3fd89bb0ded 0x2e7440584b30fce) (w 0xd4c1ab886d145e 0x1dbc266831b063a 0x201c40789a10ac6 0x161c62c881690db))))) (q (q (q (q (w 0x2e762c587fe9377 0x2e7412b8c5b0b29 0x1ef462b880a98a3 0x11b43c5881318a2) (w 0x21b42818a85095e 0x13344d084890ac6 0x2b5a236c80f0636 0x17ac63545638162)) (q (w 0x1ffa436c80f1156 0x2fc56b49a18742 0x26864d0873098a3 0x175a436c7bd10da) (w 0x203a629c35706b2 0x46c2244c5798da 0xd5c0f7856b0542 0x46c222456b86a6))) (q (q (w 0x21ec1a983570542 0x107a62cc5950dc6 0x17242e38a1b097e 0x1bd43e9870f0692) (w 0x22242d683330dae 0x2c444054c5b8db2 0x201c25a84af0fce 0x122426084bf09aa)) (q (w 0x188c6148bea9623 0x2c4421085c498bf 0x1d445a388d9097e 0xa4430286a518be) (w 0x7ec103878b18b6 0xc6c18e831518b2 0x200c3e9870f0692 0xf2436b86f50d6a)))) (q (q (q (w 0x1b6444485ad0666 0x21ec5578c6310d6 0x1a9624485950dc6 0x41411c8021158d) (w 0x2ac439881410162 0xd2414287ff1622 0x1b5c35a87d30e1e 0xf2462b88170666)) (q (w 0x318c36c88890b5a 0x203c40186e310f6 0x2ac45d6873098b3 0x1d4462c878b16aa) (w 0x1a943fd83db079e 0x16b41998c57102e 0x1b8c36c887b1112 0xc7418a859510d6))) (q (q (w 0x1f4c38783490636 0x318c4018489101e 0x22352cb9d0ede 0x2b943a84ab19456) (w 0x93412b82590f16 0xc6c18e83150d4a 0x205a352c6d510da 0x1b644448c5713ba)) (q (w 0x16b236acb9d0b2a 0x165436c888918c6 0x1bda572c48904a6 0x162440586f78966) (w 0x122440786d515ca 0x12fc23e46d584a6 0x116435d84c18982 0x12243e983490972)))))) (q (q (q (q (q (w 0x1aaa572c80b173a 0x8c411b88fb002e 0x12d44038bbd02d2 0xd2437b880b15ca) (w 0xf541e587d30e1e 0x1b8c45386d70d6a 0x165436c888911ea 0x200c36a8b9d10d6)) (q (w 0x1e941298489101e 0x318c3b7886d0d4a 0x58443b46f78376 0x2c441ef86bb013e) (w 0x1f4c38783490ffe 0xdf419986b5101e 0x171414884209007 0x19fc25f8b110b8e))) (q (q (w 0x8c4355869f15cb 0x1f4c38783491006 0x1bd435a8253101e 0x11fa401c3330b2e) (w 0x14a423382c118ce 0x1ae435f867309de 0x89c11486ab0bee 0x1f4c38782310b06)) (q (w 0x5644fb45f786fa 0x30242e282730bee 0xc445a383b30ea2 0xc6c18e83151006) (w 0x10bc0dd848908da 0xf242b588f50d6a 0xccc2cb86f5101e 0x94c62b881718ca)))) (q (q (q (w 0x2d442fe456b9112 0x2c4433f86bb0d56 0x1fec05083cf0ffe 0x1f4c38783490ad6) (w 0xccc35a81bb101e 0x94c62b881718ca 0xd24572456b9112 0x17de34f85970fa6)) (q (w 0xc4427781690edd 0x8dc35586b90bee 0x1f4c387856b0466 0x203c35a842f0376) (w 0x205c63283330dea 0xc46444825318ae 0x1d4422281411341 0xd4c1ab8315168e))) (q (q (w 0xf24129831b063a 0x17de0b3876e8ad7 0x29c1ef8b110ffd 0x15ac2fb82370156) (w 0x205c63283330622 0x21ec453888918ae 0x1b5c37186d90d6a 0x1bdc2178b9d0b2a)) (q (w 0x203c3e983490daa 0x1a943d282530912 0xa4401a431190da 0x89c1148b1f0346) (w 0x2abc0b1889f03f6 0x201c25a876f0fce 0x222462b8b81102e 0x1b6443d88a70c7a))))) (q (q (q (q (w 0xd245ce85950dc6 0x122440787d30e1e 0xc443c588ab04a6 0xd643686a50f4a) (w 0x180a188c1fb0335 0x1d422b5c03d0c22 0x94453b45f7975a 0xfec13b85bc8ce7)) (q (w 0xa8408d89de8d4b 0x1b8c43d85b9049a 0x7bc4dd84890b2a 0xd6440785e50ae6) (w 0x204c455835308da 0x1e9201ac86d006a 0x1e2c12782550bee 0x1ef418d831d062a))) (q (q (w 0x1b5656482408bef 0x1b8a37bc163046d 0x201c25285951482 0xbfc17b82c9005e) (w 0xd543ff839f0fce 0x203c5ce857103de 0xbfe1ac835308da 0x1dba236c8b90b29)) (q (w 0x27d43fd42ff85fe 0x2201ac03505fe 0x95c57042ff859a 0x203e1368aca9007) (w 0x2c5231cc6390335 0x2ec5f7486d8512 0x54c0c449bb8476 0x27724fac02513bf)))) (q (q (q (w 0x18f459a4a418792 0x2b9614585be94ef 0x2c4602c80af0209 0xb241c7899d05f1) (w 0x111408d8895100e 0xe543f387fb07e6 0xd4c1ab87ff073e 0x22ac01a820906aa)) (q (w 0xd5c2eb88170b0e 0x30621aac81306b2 0xa8411b889f024a 0x1654371887b114e) (w 0x1e943a8878b02c6 0x934138827704ea 0x12a43e9870f0692 0xc542c380350412))) (q (q (w 0x8da3f3c31d0636 0x38c07047fb982e 0x187c319812f112b 0xa3c387834900ea) (w 0x6824cec31b0522 0xa844ce8b5180fe 0x10bc01a82090952 0x205c3f382451156)) (q (w 0x1b8c31e887b18a6 0x504588894e933b 0x1d42fb80e107f6 0x90c12282970636) (w 0x17dc4ce893e8bef 0x22ac01a84a90e62 0x17de62988170fce 0x1f9c2fb80cd1781))))))))) (q (q (q (q (q (q (q (q (w 0x204c1aa8c53102e 0x38447b88aa86ab 0x91418d807506a6 0x1ef4409835704d6) (w 0x4fc152435586aa 0x7fc0b1819a8bef 0x76c59385128e63 0xc544a780590176)) (q (w 0x1f9e01a8545063a 0x3182409c2591169 0xd5c1ac825d16fa 0x22ae01a83550952) (w 0x26f247bcb151341 0x6440d08009005e 0xd8a4a7c0350952 0x1a1c1498063162e))) (q (q (w 0x134418985f90cc2 0x155c086841d09c2 0x148451b8a571416 0x10bc3ff894f1016) (w 0xaa415285ed03de 0x1c3c1a48297027e 0x168425485450fa6 0x1b5c37a86b51342)) (q (w 0x1b7c30e86e30c7a 0x318c5ce8035135e 0xd5c2eb881706aa 0x25844fb429386b2) (w 0x136c27188070f16 0x1ef41128c65099a 0x22242a2807700e2 0xd5401a89af0db2)))) (q (q (q (w 0x175c40b8293173a 0x23dc3d2835706b2 0xd427188aa8527 0xa4c070434986aa) (w 0x1e2a149c31b00ea 0x9bc13987a50692 0xc6c03a80e10526 0x13841ee85b080eb)) (q (w 0x92456487e68527 0x1d41268244883b 0x2b2445989de8cc3 0x21aa387c23b004a) (w 0x9e43c584e3173a 0x318c01a84a911ba 0x1e2a330c66106aa 0x1e94122834904ce))) (q (q (w 0x313a330c0750cc2 0xf24122844904e6 0x222415085ad0236 0x17bc37186d910f6) (w 0x1e2c5ce85d7135e 0xd5c18a83590692 0x151418d831d06a6 0xd5463180750b42)) (q (w 0xd433087bd0412 0x138c490878a8693 0x318c03a84a910d6 0xd243d2803506aa) (w 0xd4e1428b148693 0x1e921a4cb9d0691 0x94c3a8878b083a 0xd24126825904ae))))) (q (q (q (q (w 0xc5433087bd044a 0xc6c03b8071063a 0xd542d080350a8a 0x13842d8403580ea) (w 0x1d62708bf880e3 0x21aa01ac0350edd 0x138c57340778b12 0x29400243158406)) (q (w 0x8341504005813a 0x20c2ab431b825a 0xd261278850863b 0x16e21aac2750b7d) (w 0xff43a8435784d6 0x2a3a1acc40107d6 0x208c3af83ff07da 0x20a4286878e883b))) (q (q (w 0x1dbe164838e8cc3 0x15e42be825315b9 0x15f452782a08f17 0x94447688b48f4b) (w 0x68a3dec57d0146 0x112316c57d0c5a 0xd4324408f811e 0x137c2508a3a8c93)) (q (w 0x1f9e25084648fa7 0x235a3e9c57b0fa5 0xad41c747ff84ee 0x1d12405c469100f) (w 0x205e20083590362 0x214601a89d50641 0x1d22455c997109d 0x23b65ca875f04a6)))) (q (q (q (w 0x23de0c082d308ed 0x2f4490c2d1071d 0x23de28788f6929f 0x245c3e5825d0f05) (w 0x11040128104932f 0x213a220c05f03a6 0x1f1a4cec79b04ba 0x8c24d0c84704a6)) (q (w 0x140c49348819102 0x1e601a8078937b 0x225a496c0351259 0xd44504897806a) (w 0x250e01a89429143 0x248a4efc03513f9 0xd41904923806a 0x1a5e01a86968643))) (q (q (w 0x2d7a4aac03512a9 0xd458d49fd806a 0x19e601a8678949f 0x30aa4edc03513b5) (w 0xd451a4b11806a 0x26662bc8998806b 0x2251ac38908e9 0x275c3b14b1785aa)) (q (w 0xa2c46b49d78876 0x187452685569637 0xf241c74b5f8caa 0x2f061fe8a48973b) (w 0x18b22c8c5911031 0x2e725fcc16303f6 0x1e1a60bc09b056a 0xfbc54648f191e2)))))) (q (q (q (q (q (w 0x30ae2dd84fd1833 0x313e40d83fb0ea5 0x1742629c3ef0641 0x293c1544b5b96b6) (w 0x315e2bc8988949f 0x315a62cc53700f1 0x12a43f94c5b8dde 0x13d45444c61895a)) (q (w 0x13344474a898f92 0x12c44a6892702b2 0xe3a447c5790afa 0x24631c2cb017a) (w 0x162c1d6882698cf 0x31b6165838e98d7 0x16ea637c58b105d 0x12cc2b64c71849a))) (q (q (w 0xb545fa4c738a66 0x7461d4c7588ea 0xbdc172894d0dba 0xb241b784b50602) (w 0x176c2ef884a9877 0x206461d882c98ef 0x20ac5ac882c9877 0x2dc44164c7985c6)) (q (w 0x162c2c4882b18f7 0x8c263ec58b105e 0x5a42528c7f9882 0x30ec6398829099a) (w 0xdbc2ef857d1056 0x30ee2c4858b105a 0x31cc21285050641 0x14cc1b789570b9e)))) (q (q (q (w 0x20bc415882d0966 0x31de63b858b0b12 0x20ac416836f18e5 0x2fe406987a49903) (w 0x235c3c7824d02c6 0x176c40c87551636 0x31f410487bd105e 0x34e2c983a90b16)) (q (w 0x30ec447878b1051 0x162c2c488191056 0x34c1d480cd04a6 0x162c3f586db18d6) (w 0x1dcc2c587c1075e 0xffc4a740d38b16 0x1ef61bc87508b27 0x253e1648ad11059))) (q (q (w 0x142c2db4b1b9056 0xc8261dc3fd17f3 0x2e144164c7d859e 0x31b40044c838b16) (w 0x321e2c58818990b 0x322625684a50fdd 0x2fe2645cbe30f29 0x14e41904bf987ee)) (q (w 0x162441585d11402 0x2fe4646c5e30b16 0xdac03c4c8f8bc6 0x225c1b5c3f1089a) (w 0x323440c84290a7a 0x178c2e985d11056 0x1b6c1d4858b0b12 0x2f3a069c0d318d6))))) (q (q (q (q (w 0x31ae1fe889787d6 0xc82646c2770489 0xde4648c4f90a16 0xd6420e4c93924e) (w 0x3741904c9586fa 0x32661fe8320992f 0x20aa64dc5d90b75 0x11d264ec5890b16)) (q (w 0x94c4114c9f89f2 0x17745ad4ca18f7e 0x1a061d486809947 0x329628884030b7d) (w 0x32a606e8ca78642 0x24b2655cc8d13d6 0x12fc55c4cad934a 0x94409387a49573))) (q (q (w 0x32c61048b0e995f 0x175a659c8d30b55 0x4f406c4cb58856 0x32e60218078996f) (w 0x1e265dc043196d 0xfc06c4cbd8192 0x91406e837a997f 0x15ec2be89329983)) (q (w 0x32de01f8cb69267 0x1f02661c3c91699 0x2bc0044c2d985a 0x32b24d2c9a5198b) (w 0x33260598cc784e6 0x8242be85cd0461 0x143423a45cd84a6 0xb8c17a8c729997)))) (q (q (q (w 0xbd65ac84ff15a2 0x1fc0838a6d0ad5 0x182406987a5171a 0x21bc33486550c3a) (w 0x18b4499857d0462 0x17422b5c4a10412 0x2c01e44838906 0x31ce04b856e8c5b)) (q (w 0x227610e813d1139 0x16e2666c4011699 0x6c450c4ccf84ea 0x334609e80789433) (w 0x1f943f78b690c05 0x2a4a669c70b0f9e 0x10c06c4a93815e 0x52409b807899ab))) (q (q (w 0x33660c0847499af 0x18ec2d54cdb85aa 0x139402781c08c77 0x21fe43f87d289cb) (w 0x296244ec89d1259 0x13ec23a4cdd8bd2 0x162c069873499bf 0x1d54458878e99c3)) (q (w 0x94c128824f105e 0x32bc3aa48b1849a 0x25341648159199a 0x162c413885f0b16) (w 0x223c42f4ce38412 0x3384671882f19cb 0x20ba671c58b1162 0x338c63c894f111e))))))) (q (q (q (q (q (q (w 0x162c2c488191162 0x26e42c587c10db6 0x2cc2008cc69163 0x94412787550f1e) (w 0x32bc1048c7a929f 0x24cc15a8ccd0eaa 0x129436d858b129e 0x330c3aa494f82d2)) (q (w 0xad437789990b5a 0x94c118893310de 0x15e42be894f105e 0x5a4252858b104e) (w 0x33842c5882910aa 0x22c62c587c11162 0x1a9450085110641 0x1d543c783fb0396))) (q (q (w 0x94412785db0b16 0x46c3d241cb8db6 0x20b45d381631582 0x143427c86610642) (w 0x162c22c8bf905ea 0x1b6c2ed88750396 0x5a4440494f9162 0x13344a78829094a)) (q (w 0x162c2bd857d10ea 0x22c40e586db0bb6 0x10944f08320929f 0x2d7c08d835b0896) (w 0x1b6c2be82310f4a 0x27223d2c4a90412 0x5640b18661153e 0x2fe417a882d0f4a)))) (q (q (q (w 0x1b6c2ed858b08b2 0x1fac2b58c7685eb 0x5a449982b9057e 0x206417a8829094a) (w 0x162c38987fd129e 0x22c40e585a10db6 0xbd627d8c748397 0xde463e8bed0641)) (q (w 0x5640b1878f05ea 0x1fac63c84ad0b9a 0x162c36d8589111e 0xbc40cf42f584a6) (w 0x18242668c810fd6 0x20b432a8c410bbe 0x5a43c582311266 0x15f417a8829094a))) (q (q (w 0x94c36d858b0b12 0x824254819a85e3 0x64c1b885df105a 0x1bbc2d683c91392) (w 0x8c432a886f0c12 0x15f412986db0b16 0xbfc23b42f58af2 0xbfe25884fb0322)) (q (w 0xc841ad84250889 0x15e4266850f131a 0x20b410484a9153e 0xbfc0a0858b140a) (w 0xfa41fc832086e3 0x1e3c4e482ff06e2 0x1b6c17a815902c6 0x194c3aa814104a6))))) (q (q (q (q (w 0x15e42be82f11032 0x32043f542f58b16 0x310415c85df099a 0x1e2c1188933105a) (w 0xbd441484a502d2 0x20bc12982f11032 0x1b6c2c585890afa 0x1f044588ce10396)) (q (w 0x100457241cb8b16 0x1b41e1842a85e3 0x335c14082ad0446 0x1cd45c285d316b6) (w 0x17745bc858b01a6 0x23ba17ac6db0396 0x4fc49142ff8502 0x97c12e87550f1e))) (q (q (w 0xbd42c58371905e 0x20a223bc1cb19c2 0x1b6c6418add19ca 0x15e423b857d0396) (w 0x21542c582f5105e 0x1e6413f875e85eb 0x8c443f878e88ef 0x328c0b48cdd049a)) (q (w 0x20b439a8829029a 0x162c069857d170a 0x72c17a86db191e 0x174c214836a8ad7) (w 0xdae0a685e316f2 0x2ed42718935113d 0x20b41b588190ca6 0x15e42be882f0642)))) (q (q (q (w 0x2e14154837113c2 0x178c5008735029a 0x34c2c582f50ad6 0x327448781cb0db6) (w 0x72e128823681a7 0x291a169c2d30051 0x19f42e242f583f6 0x1ec03c436b9812)) (q (w 0x208c564890686e3 0x2d4004456b8f1a 0x1736126823c8afb 0x13fc16b80271301) (w 0x16c082466195a2 0x1d94129877c8db7 0x1ecc12b87808f17 0x141c2f947a5922e))) (q (q (w 0x21fe20088d70b7e 0x13d428283791479 0x22c634a8464911f 0x30c446bccc517bd) (w 0x24ce19e8660922f 0x1e023fdc7fb0461 0x27b4653493584ea 0x58c622889e929f)) (q (w 0x1f5c3fe878f0c06 0x27261488b00931b 0x2992502c395105d 0x2fcc3fd4a4784ea) (w 0x47409286029583 0x2b961038a4495bb 0x8f201cc0390341 0x2d6e1388b018afa)))))) (q (q (q (q (q (w 0x18125afc1fb0541 0x2d7c342811d024a 0x2de612c8b4716aa 0x8fc5bc8ac90f21) (w 0x7ec14d4ba78666 0xfbc07f4bb5849e 0x2fe6128874497db 0x11c2620c1691835)) (q (w 0x28f2622c4ff096a 0x2ed43c74c758a0a 0x8041504c778f52 0x31ee1d1881898f3) (w 0x1e3c093825116bd 0x1d32640c7a90eaa 0x100c5e74c8385be 0x329e03f89e2991f))) (q (q (w 0x2d7c55782910346 0x93c0fd8bb502c6 0x32ae1458caa995f 0x17ca661c9ed0641) (w 0x33762df85bb09fe 0x2d7a670c13101f5 0x245a5a1cb551686 0x81c4f14ce384e6)) (q (w 0x24b2672c29b053a 0x7ac5ee4ce780f6 0x76a5eec24303d7 0x1e32674c50313be) (w 0x243a9890d04aa 0x93411e80b50172 0x33b658a875299d7 0x3342677c26d0f31)))) (q (q (q (w 0x9443aa4cd18262 0x107c52b4cf18f52 0x33ce1278b5e883f 0x1d4a67ac92d0f1d) (w 0x12d447c4cf786b2 0x59c5ba8ac099f3 0x1f8438e8c1b148a 0xa841038b931022)) (q (w 0x2f5a0b3c127053a 0x8dc11382290056 0x7ec0b1889f0346 0x2f5e664878e96eb) (w 0x49c60dc25516bd 0xcbe1978b7e9993 0x6b267dc4b5124d 0x33ec2f94cfd84ea))) (q (q (w 0x2f8a67fc50d11de 0x31ea65bc92d196e 0x93c37b4c7b8736 0x20a42668b629a03) (w 0x100466e85bf056a 0x20a2666c277199a 0x9d467f81271882 0x23d46668c810eaa)) (q (w 0x1b8c36c887b114e 0x1c4c3eb87a916ae 0x126c1cd885f0ffa 0x1dca620c8bd10aa) (w 0x31066208cff8736 0x32ec1298b7519e9 0x217c41787d70f52 0xdf406680e30736))))) (q (q (q (q (w 0x1b8c31e88a70936 0x33c40b34b7596ae 0x2dd41cd87a90eaa 0x1b6443d88a71112) (w 0x1d520b3cb570dc6 0x2d7a5bac82f1726 0x2dd409386f310f6 0x9b41cd87550f1e)) (q (w 0x32ee11e8bad049a 0x21546208cff02ce 0xb2425a82f682cf 0x113c2488ad89883) (w 0xbd467e878e99eb 0x1d546788009024e 0x2dc1cd87730f52 0x26c42a80b90166))) (q (q (w 0xe6c67842f582ce 0x33f64338b5699e3 0x33c41cd877316ea 0x59c05980b905ea) (w 0xe6c3e0416790aa 0xa820b3c16705eb 0x2abc56e829d15ca 0x2b041148b6c95cb)) (q (w 0x2db61288ae51583 0x94c4ee83c91959 0x32dc3c84cad84e6 0x18f45b68757195e) (w 0x2d5c371887b114e 0x1c543ec8801019a 0x9b411e4cf18936 0x21ac5d389dc9a07)))) (q (q (q (w 0x149c5d687570b9a 0x1b6437a887b1112 0x165c2ca86d70dc6 0x33c43d588bd1072) (w 0x126c38a87d91002 0x30c43c84ba78eea 0x2db43ab8caf198a 0x1b8c43d88a70c7a)) (q (w 0x1f6440080cd16ae 0x206a678c49b0e2a 0x1eac05c89ab9356 0x1f0c5d3877519e2) (w 0x4b44c6416782ce 0x93c6798291051e 0x20a24c6c78f18ee 0x333420084a519ba))) (q (q (w 0x36c6704ba784ee 0xccc5a18bd698ef 0x272455783c90796 0x20641298c6513ba) (w 0x1c4c3eb83a3105e 0x2224371887b0ffa 0x32dc4c649c98db2 0x27243898ba71032)) (q (w 0x23d437188a710f6 0xe6c3aa87a90db2 0x217c6498828931b 0xfb419049c990aa) (w 0x2954279838f1687 0x20a44168cfb0592 0x1294254885510be 0xe6c4c689490b2a)))))))) (q (q (q (q (q (q (q (w 0x1c443ea8b6c931b 0x2e9e453887b0ff2 0x1ff438987d716d9 0x1b8c3d488a710f6) (w 0x12244e44bd78736 0x1bcc5c949c9894a 0x324e1288823174e 0x1bcc4de887b1901)) (q (w 0x2dd442f8829105a 0x129425489c91926 0x9441cd85950912 0x1ea24dec0e30746) (w 0x2f5c4de89c98736 0x22f465d498d931a 0x1d0a4c6ccff131a 0x1b8c2ca49bd84de))) (q (q (w 0x2f5e1cd882a96eb 0x59c42a80b717ea 0xe8c3d3498d931a 0x21ec4538b6c9903) (w 0x32de1e3837a9927 0x9c411d81550492 0xff44284b5b96b6 0x21fa65dc5bf13d6)) (q (w 0x263417a487f8516 0x2f061f58bc0931b 0x2882666c98d1355 0x1e4413b8caf19ba) (w 0x2db43ab840110fe 0x1b8c43d88a70c7a 0x1c543ec8801019a 0x20da43fc7c30eea)))) (q (q (q (w 0x288425487ed17a6 0x21fc2ca8489095a 0x26343d58775199a 0x288459887ec90ff) (w 0x32b43c88caf095a 0x27743ab83c90166 0x229c31e888916da 0x33437186d910f6)) (q (w 0x1dd438a87d91002 0xde41904bd384a6 0x249c52a84f3195b 0x12b451087ed199b) (w 0x26bc2ca88370912 0x20e44dc881b17a6 0x59c41a87ab10fe 0x59e4c687c30eea))) (q (q (w 0x2de40138ac70f21 0x1d5c1e483dd071e 0x22245d68aaf13ba 0x200437186d910f6) (w 0x93411f87150fb2 0x288240dc0b9047a 0x20e440d85951166 0x215405c823f117e)) (q (w 0x26343ba87c302ce 0x1efc1c987c082cf 0x206e4f58a488727 0x1f0243fc3791491) (w 0x22fc5ad498d8732 0x1d142278ae09373 0x22025adc7430eb6 0x340a440c5810afe))))) (q (q (q (q (w 0x2dc0044bd38172 0x122e290848a99bb 0x1bd423e857f14ad 0x6045494ce18d6a) (w 0x5a40cf4a93859a 0x34160b7823699e3 0x2c8e11382291645 0x18920b3c1670dcd)) (q (w 0xaec373c2270452 0x9b43cd4d07846e 0x342e15c88fa9a13 0x333a15fc2bf08cd) (w 0x14446154d0d8a1a 0x13d452e4c2b999e 0x344604389e29a1f 0x11aa5f6c0dd17d9))) (q (q (w 0x7ec58f4d138666 0xb6601182d89a2b 0x223612c888d13b9 0x345e0fd82550535) (w 0x34661038125053d 0x2a4a64cc3eb1931 0x4401e4a938082 0x5ae0b582be9a37)) (q (w 0xc8215fc1771231 0x100c02c818112e6 0x246613b8a6507de 0x2268ec4f5145d) (w 0x2a3268fcc311232 0x16e41f78d2189ea 0x2b1a691c5bb1842 0x349611e823b016a)))) (q (q (q (w 0x3382693c28b1465 0x12942ca4ce18a42 0x34ae1f58c7c9a53 0x34b609382590539) (w 0x34be5f08a510f25 0x6c42df85110ea1 0x9d41bc8243102e 0x164c0d883209a63)) (q (w 0x9cc1bc80090486 0x2fac12045939862 0x34ce127889e97d7 0x2fb269ac4f50641) (w 0xd3c2e54bed84ee 0x2ac57e4d3786a2 0x137c1af8a249a73 0x2dbc3fd449f893e))) (q (q (w 0x75a512c61b0c06 0x141469a4b6f8362 0x34f608e8a249a77 0x8e269fc8b31299) (w 0x2405a8d418306 0xeb44e74d439716 0x344e1968d12939f 0x16fa6a2c6ab0461)) (q (w 0x300457d4d478a22 0x59c1ce4d498b7e 0x25644998ad0873b 0x352e33b82c09267) (w 0x29ea691c2771a45 0x194460e8233079e 0x35361ed888c94f7 0x29ea6a7cc030641)))))) (q (q (q (q (q (w 0x1aea53dc88916aa 0x1dc26a8c16902c6 0x184c3464d538412 0x218601388608c27) (w 0x29226aac50b0b7d 0x1c3c45e4d578a22 0x3566393870f84e2 0x1ea26adc1530475)) (q (w 0x2bec1214417882e 0x1a126afcc011abb 0x16742cf82630cba 0xabc23487da8cbb) (w 0x7ec3a14d618566 0x35966188a2c9ac7 0x68a201c4031aa9 0x16a26aac03b095a))) (q (q (w 0x604674491b9236 0x35966b2872499d3 0x96439082570b9a 0x233e13688ce9acf) (w 0x8f46b4cb8b1459 0x8f456687989ad7 0x37452e4acd8476 0xa5c1be839c9adb)) (q (w 0x5ec238439d8b82 0x35be0ac823a82f7 0x33ba6b8cac90ec5 0xf40ce4cef84e2) (w 0x35d61ca87729ae7 0x35de22784911475 0x240427486b11275 0x59426f8b9e8d63)))) (q (q (q (w 0x15f40aa82429277 0x2e7e2908ae68afb 0xc7c4f24d7989c6 0x2f726bdcafb13cb) (w 0x16b26bec0090322 0x22cc5a74d7f879e 0xac4159847a969f 0x1d8c1a987429b03)) (q (w 0x228e12c88a29b07 0x2c025d7c257175d 0x36161438b01921a 0x32e26c3c2710b71) (w 0x64c45080d90192 0x80c5864bf797ee 0x362e1fb85b69b13 0x1e5a6c6c90905b5))) (q (q (w 0x1bcc4514d8f9592 0x8da6c8c5971926 0xa444f14d93870a 0xc5612b83149b2b) (w 0x200a49dc4971275 0x4246724d97889e 0x8ea672caaf053a 0x23445374d999ae2)) (q (w 0x6ac11248d194be 0x367600c86aa9b37 0x1d626cfcc03151d 0x30c45ef4da1975a) (w 0x7e400c8a1e97bf 0x195c14d8237070e 0x49408e8667114e 0x89c11486f30dde))))) (q (q (q (q (w 0x194c451888d183a 0x94c2cb80a907b6 0x42410689e2911b 0x269c14d829d0a4a) (w 0x1bcc37a887b0b8e 0x2f7a6d1c5970dd2 0x5940cd4da584e6 0x47e08f8a969b4f)) (q (w 0x19e407d80db13bd 0x28f400481b100b2 0x33145ef83e907f2 0x9643a38c310282) (w 0x5f44ca4a97849a 0x36ae449878e9b53 0x130a6d6c3e71479 0xf9c3a84daf87f6))) (q (q (w 0xfec14585bc9b63 0x36d61f383209b67 0x16f26dbc2870f0d 0x14526dcc3f70a22) (w 0x184c1b14dbb9802 0x13345214dbd807a 0x37061f38a5c9b7f 0xa7410681f91a79)) (q (w 0x34f643d88a70536 0x28f26e1c9db08e1 0x10826e2c50f09f6 0x2b1c3a24dc78762) (w 0x8f458a823b016a 0x95c1268d67158f 0x11b437d4b1584b2 0xf6427385a888db)))) (q (q (q (w 0x37261fc8a3c9acf 0x684653c02b194d 0x8246e6c2a11b97 0xa4414785971146) (w 0x300c6e48bde9b9f 0x30c44f58141198a 0x2c5439387810e8e 0x228c2178dcf049a)) (q (w 0x372a6e4cbaf0b2e 0x171c14f852514c2 0x18f444488a31b92 0x1b6446886f510f6) (w 0x26bc25486d70dc6 0x165c1ce842f0412 0x22cc2384dc99aea 0x37261d48dc89b9f))) (q (q (w 0x1bd443d8ce50b91 0x2732672c6d70dc6 0xc9432e4dc99b92 0x15fc51d855908c6) (w 0x137426f865c9477 0x3724502465d9476 0x367c1fc897a9477 0x17c662810492f7)) (q (w 0xa844518dca9b93 0x234443d863d1112 0x26bc25486e30db2 0x94c2cb839d085e) (w 0xea41048291051e 0x22e44d748d19aea 0x94c5c68dd18cd2 0x171c2a385949ba7))))))) (q (q (q (q (q (q (w 0x199433486f51172 0x152c2368a608a8f 0x151c14d829d0a3e 0x31944ee8aa5079e) (w 0x368a236c2530b2e 0x1db4446846d0752 0x23446e987030ed2 0x2734129839d085e)) (q (w 0x33144bd446d9476 0x1e6461889ed04e6 0x10bc39f8caf0282 0xea43af88110e3a) (w 0x1f84649863d10f6 0x28122a3c71d1022 0x25c45d7446d88da 0x286a2a5c2570406))) (q (q (w 0x10bc1ca829b03be 0x171c371887b073a 0x22362cb86d70dea 0x15f611e857d0475) (w 0x23463fd8d9d0465 0xa824b8c3c9148d 0x286e106897b824a 0x26e451dc3950f51)) (q (w 0xd8a552c46d1ab2 0x32be2a885570652 0x12a46accc9316e9 0xe5425487729b3b) (w 0xe1a6e9c5951b47 0xc3c3c28a9b12e2 0x5a41578305061a 0xc160548c9302c6)))) (q (q (q (w 0x1ddc1c389710ec5 0x287c51288d102da 0xa3c52283050ed2 0x8a411382370522) (w 0x94405488a70466 0xc3625481a0860b 0xc3e01587030412 0x297c1878a1b0609)) (q (w 0x18f434782330b02 0x1b6437a887b114e 0x11b46e986d70dc6 0xc1655280a904a2) (w 0x25c668889910ab1 0x2a963d1874704ee 0x2846eac2290465 0x8245378dcc8143))) (q (q (w 0x1db44b882a09b9b 0x29724b8c74304ee 0x1d8c6ebc9ed194a 0x9dc06e89710406) (w 0x37343a183fb191a 0x29446b64971885e 0xfec64682770806 0x12a424e87430eee)) (q (w 0xa4414789709adb 0xc3c36f861d10f6 0x35b42ca86e30c7a 0x25c61ce846d060a) (w 0x1c942858da70e71 0x16fc6008ca90642 0x1c8439183fb1806 0x28fc2df4ca9848a))))) (q (q (q (q (w 0x196c6d382629b9b 0xa64148828f0c3e 0x2436d832084c7 0x1e40d981b5198a) (w 0x37343d6826300f6 0xfec0a08c031256 0x32a44dc87470eca 0x29bc12682430b42)) (q (w 0x29dc37142638532 0xa662ca82990cb7 0x1b6e3ac8a650e89 0x29de69784030f25) (w 0xa6436d8c03129e 0x1d4214cc24f049a 0xf9c3a2894f93d6 0xa64654c3fb07ee))) (q (q (w 0x98c1ce824d049e 0x18f436f861d061e 0xe746b685950dc6 0x1d8c6018dd68533) (w 0x98c12782990e86 0x18741878971049a 0x165437186df0c7a 0xc14236839d1ada)) (q (w 0x80c337829a84c7 0x1e143828d9c8533 0xa643b187810f12 0xc16126827104ea) (w 0xe1a337cd711195 0x23443bb8a650792 0x19bc61980a91a7a 0x7e43b4876315ba)))) (q (q (q (w 0xa6c14e830f0412 0x229c31e868f1a6e 0x1b8c36c86f510f6 0xc1414c85950dae) (w 0x954204430588da 0x19bc6c28a3a8cdf 0xc16236830504a2 0x2702337c2711269)) (q (w 0x1c8a182c263060a 0x368c182468f8952 0x118c15e867e860b 0x34e42a481610bfa) (w 0x167c2e580a10462 0x1ddc2c0857f0b3a 0x299453081090eca 0x278c1fd886d04ee))) (q (q (w 0x7e43b487430ec6 0xa741048203041a 0x229c43d842f0536 0x1bd469b86d911ea) (w 0x1b8c31e830f0dae 0x16761ce89c10b2a 0x362453085251549 0x1e7c10185a10cba)) (q (w 0x33140ab82488a4b 0x1eb46e68bed01ba 0x46c1268d370a4a 0x1d943a38203053e) (w 0x10bc4dc874707f6 0x9264dc878082af 0xfec14fc141122d 0x92458087470a4b)))))) (q (q (q (q (q (w 0x29da0abc24d02ae 0x1d8c1fd8b371806 0x55c1a4824d0e8a 0x187431e830f0b3a) (w 0x1bd436c88f50dbe 0x1654371887b0dae 0x11b413183051382 0xf9c4a74249873a)) (q (w 0x167e29286db07ee 0x167c59b85250e85 0x9340ab83490492 0x23d430e830f0b3a) (w 0x1b7c37a887b0c7a 0x165436b86e30db2 0x11b4131839d1382 0xd0416c4157860a))) (q (q (w 0x98e27f8bf08493 0x273a16cc50717cd 0x34c4d74525885e 0x167e12c89988b3b) (w 0x329215fc26d057d 0x52c4df465d8516 0x23462c48c5c8db7 0x308a49ac7ff1a45)) (q (w 0x1634670494f84a2 0x23c62f288f092e3 0x7224ccc34b1a21 0x5e466541c980da) (w 0x273e2f38bda937f 0x30424f1c25d1701 0x7fc49d4aa589b6 0x72618b81c89277)))) (q (q (q (w 0xc1253dc25d14f5 0x35b40ab43058a8a 0xc142a2846d073a 0x9dc13a874482af) (w 0x96412a8acc860b 0x32e417c4acd849a 0x55e2c381569603 0x2bea59bc4df037d)) (q (w 0xa825c0cc010376 0x2a6609188b51532 0x2cba0abc3a902ad 0x33d45c3872519ce) (w 0x2f6e395872f0dfe 0x9bc5ed8d6b0e71 0x16b467283d9079e 0x1cbc37f839d085e))) (q (q (w 0x2224451872111ea 0x2d5c58a85970db2 0x2f6e39f87230b0e 0x342c0d181250079) (w 0x21ec0b281fb1836 0x113c0b586e30c7a 0x2d5c36c88f50936 0x1e646778aca97cf)) (q (w 0x2104572861117ce 0x297c451871d1597 0x1b8c43d86d70dea 0x161c5ab86d91112) (w 0x1c744088aca95cb 0x1b8c43d8ae50b2e 0x9bc5ad4acb96ae 0xdfc47d4ae584da))))) (q (q (q (q (w 0x1b6447a823b02b2 0xb423f437f96ae 0x9bc572875e805b 0x22241bf89dc91f7) (w 0x1d7a1bfcb570db2 0x23ec1bf8ae5975a 0x2b2c6d0849b08f2 0x23ee2cb8ae486ff)) (q (w 0x28121bfcacb06fe 0x2d5c36c88891146 0x2b2c2cb8a049597 0x2d7c1488dca9597) (w 0x1d143af81fb1a2a 0xe7421788cf175a 0x68a5adc587155e 0x297c5ad4be7994e))) (q (q (w 0x21ec31e86d70dea 0x2b2c47d85870dc6 0xdfe5ab849b06fe 0xdfc5668b1515c9) (w 0x1faa1bfcbdb1aea 0xe541d3882b17ee 0x66247dc587073a 0x5941884acb994e)) (q (w 0x2d40c1823e959b 0x2d6e137898495cb 0x365a5edc8cf0f19 0x3045fa4bed8922) (w 0x222e0fd888a97e3 0x2fde12b8b270e49 0x32a608cb110b7d 0x6446334c238222)))) (q (q (q (w 0x319e05b8cbe98bb 0xc82403c09b100d 0xe3c05b80090d36 0x330a34dc37918fa) (w 0x9cc46b83e907f2 0x36ca46bc1411862 0xb3457a4ca58a0e 0xa8257ac4b50082)) (q (w 0x21ec31e8c9317ce 0x2e425f3c28f0522 0x12bc4c0846f0322 0x330e0a08ce2994f) (w 0x25ea665c0b7071d 0xb546654ce1840e 0x339e2f289589997 0x22677c0b718d9))) (q (q (w 0x203c3c64d119996 0x2e0e2748b82901f 0x2a461b485091521 0xe3a691c4e7165d) (w 0x31546814d2f9722 0x1d0c4de89849a73 0x2fbe0608bee930b 0x7ec4414d3d8476)) (q (w 0x34f669e823c9ad7 0x1e626b6c249071d 0x8a40ba4d719592 0x8cc6328b87168e) (w 0x5bc12986511112 0x4126c2c16102e6 0x95c5ed4d97817a 0x2fcc04e8a0c97b7)))))))))) (q (q (q (q (q (q (q (q (q (w 0x36ac3d44d9d967e 0x30c45e68da49b43 0x125424b876a9b47 0x36ae22a847a892b) (w 0x94c6ce4db3897e 0x372e1bc8c7c9b3b 0x23b26e6c50108dd 0xde41314dd78b26)) (q (w 0x35ae0b28d6a9bb3 0x27e26edc16f1705 0x377613689f98182 0x1a126efc3750889) (w 0xf7a6f0c4ed09b2 0x24dc4ee8b550666 0x37961e58de09bc7 0x277419983b31571))) (q (q (w 0x34c43a24ab9926e 0x379e036842c9a63 0x28f26f4cbef0479 0x16e42dd84f507d6) (w 0x14145464deb9842 0x1fa40ab87f29bdb 0x9bc13687449bdf 0x1d1c13987809be3)) (q (w 0x9cc3ab4df39be2 0x1d2c13987849beb 0x37e6101877a9bef 0x23e26ebcdd7132d) (w 0xbdc0498045003a 0x1e5a022c2c905fa 0x1d5a17bc00902ee 0x6b469c42fd85e2)))) (q (q (q (w 0xb926fdc26d1a73 0x16fa6fecc411a7e 0x160c2344dff84e2 0x380e45d84749c03) (w 0x165c27484a310d5 0x38162c388230fd2 0xdfc1ca88fb0e69 0x203a47dce0506ff)) (q (w 0x208a47dc8fb06fe 0x33b43994e0786fe 0x381c12c824d06fe 0x128c3b548fb91f6) (w 0xe9c3fa4ced894a 0x165436c88891752 0x38167028ced0b0e 0x1df2704c3a70e59))) (q (q (w 0x1d1a705c7b30a8e 0x5d2661c7811986 0xaec0b481610ed2 0xb43f5844f1a16) (w 0x119a0bacced089e 0xdaa685c1690d2a 0x298e52f867114c6 0xacc3b482af1611)) (q (w 0x33b4217817514c6 0xe542c3859714be 0x359c1e78cc30142 0x2e1c49b89dd1146) (w 0x1ad40ab82910b2e 0x1b8c45386d70dea 0x165436c888911ea 0x1b8c705858719da))))) (q (q (q (q (w 0x38242c38ced0b2a 0x8c20bac8fb1c0a 0x2db434a8a639a0e 0x1b8c453887b02d2) (w 0x161c2ca86d911ea 0x1fa43d38ced0ee2 0x5d43fc87110faa 0x964661417591f6)) (q (w 0x2c263d281bb0f66 0x2ee4584829f11d9 0x23ec0ba824d0f4a 0xe9c40e4175852e) (w 0x220bac1750fde 0x11a2163ca91058e 0x226c11b85830706 0x1bcc37788a70d5e))) (q (q (w 0x11a6274890102de 0x8dc1c3845f0b29 0x1bbc45386571172 0x2704399445f8de6) (w 0x21ac274880e9137 0x165c2c3837f187a 0x203e7038b151c0e 0x13a42348c4b10d5)) (q (w 0x2dd247dc5870b2e 0x1df40fd84a517ce 0x1f8438e87b302de 0x161c21788fb1022) (w 0x312c43488a291f7 0x21a62cb85871986 0x228c1ed80a908bd 0x2f9a22fc5970b0e)))) (q (q (q (w 0x1d8c4eb8be7840e 0xa3c1488a9d0e0a 0x2a762c385950dc6 0x1c0431a8be70e85) (w 0x37dc54e8273156a 0x1654371828f0522 0x1e1454e4ab58b0e 0x5a46c98d0a953b)) (q (w 0x300c1638a5c97cf 0x27ac5f387431862 0x27741e78ab5153a 0x229c47a888914be) (w 0x1b6427384d50dea 0x165443586d70dc6 0x117c2cb842f0b0e 0x1d8c44e8742858f))) (q (q (w 0x21a422f82c7094a 0x16542a386e2858f 0x151e3d9877d094a 0x161c23688fb058e) (w 0x8dc5918230858f 0x5a45d38d0b10d3 0x1b6445388f50ee2 0x1e9c61e85950dc6)) (q (w 0x161c16387110faa 0x5d640781751136 0x5046188dc91b3d 0x1e9412988ed13d6) (w 0x203c0ba824d1612 0x20720bac2971136 0x5d60ba82c790f2 0xa5c0b3839d0e65)))))) (q (q (q (q (q (w 0x2a5a1cec5870b82 0x11b44ee87a504a6 0x12946ba480f8b0e 0x1bbc45c889d8b2a) (w 0x151c2c383c9101e 0x226c1ce817506fe 0x27722a3c8790b0e 0x165436c8889162a)) (q (w 0x5d41e48587187a 0x203e2a38823073a 0x1bbc45c8c3d0b29 0x203c3d38ca10b5a) (w 0xf242a388230b2e 0xe742c3829702ea 0x151e649872282eb 0x37ba407c11b0541))) (q (q (w 0x18f456648fb874e 0x161c54ec5950dc6 0x1e043378a32956b 0x36e44f58dac9467) (w 0x19be3c0866f1466 0x17946768765156a 0x8dc0b4876a9613 0x23ec58480a9074e)) (q (w 0x165437188a7073a 0x28ca584c58719da 0x6c42f28db91b5a 0x95412187b10f02) (w 0xe74584824d04a2 0x302c63a4a3382ae 0xfec13b86a51806 0x2c263d887470bca)))) (q (q (q (w 0x37bc15c8d0b0ef5 0x165436c88f502ae 0x1d3258ac58719da 0x119415c84cd0d4a) (w 0x2c8e0b486951a16 0x141c5178c030e89 0x31d61828c0b0b7a 0x330e11b838316d5)) (q (w 0xc14683cca918e9 0x2c542f28cc302de 0x1b8c4538157073a 0x33b42ca86d911ea) (w 0xa7c3cb4b158b0e 0x179463a429f8eba 0x93c1268ca9053e 0xe745198b09162a))) (q (q (w 0x17943374a3382ae 0x1d946258ab50cdf 0x2ad64dc81570f62 0x16543718c930ef5) (w 0x1f7c38d880d189a 0x37042de4b158b0e 0x9d428389eb1b72 0x31d62f2816913ae)) (q (w 0x8dc32886d91139 0x2a41288b1518ea 0x2ad62c38157156a 0x291402482010379) (w 0x26c05585fd020a 0x8c411b80a1044e 0x93c0b788a70c42 0x90c14f86e3034a))))) (q (q (q (q (w 0x5041fd82770b2a 0x1f7c38d880d189a 0x1260ab85870eba 0x1b6445388f51985) (w 0x8062c385950dc6 0x341a14fc5e5123d 0x1294100824d049e 0x179463a829f0e86)) (q (w 0x28cc55a8b090092 0x5d44e089b902ae 0x2892024c879073a 0x1b8c43d88a71436) (w 0x9442c3849d0b2a 0x1dc45d386e28403 0x161c61e891f8b2a 0x5d439989b90f4e))) (q (q (w 0x26944734a338092 0x239e4958929035a 0x1b8c3108ba5166d 0x26963c6849d0b2a) (w 0x1a4c6058ded0d49 0x93c0b789a51042 0x300c0d288e70f1a 0x313c3a982770486)) (q (w 0x20744dc87a71466 0xa5c0ba80490e66 0x1261ce842f0b0e 0x28ea0bac5871119) (w 0x12946ac488d86fe 0x1c743be89a58b0e 0x94422f88110fc2 0x165222fc879111a)))) (q (q (q (w 0x2a5c3d24a339896 0x1e8c3838a3302ea 0x1241ce837f0f66 0x5d64e0858708da) (w 0x12941298be713b9 0x277c5b78a8e9467 0x37406d83f905b2 0x2402c80fb020a)) (q (w 0x5041398c31198a 0x2ed4519875f0f32 0x84407a812e9467 0xa740ef808514c2) (w 0x94c23485c70536 0x1df42c381570b2e 0x229c47a88891466 0x1b8c36c86f510f6))) (q (q (w 0x10bc0ba889d0dae 0x161c2368049073a 0x3d643c845f1382 0x1e5c483817d05ed) (w 0x5d468b877a82eb 0x5d60ab886d0eba 0x1e5c0a083fb19c5 0x21ec6498bb50eba)) (q (w 0x1ec43bd871b0fbe 0x34dc371887b02ea 0x270444e86d70dea 0x161c1ce815701ea) (w 0x36dc47841758092 0x146c68e85728423 0x112c1f384110b96 0xa740f7811b11ca))))))) (q (q (q (q (q (q (w 0xbde1b785e50536 0x21ec68b83a70421 0x13d45f042118dc6 0xfdc1f385b91262) (w 0x84417b824d0b76 0x179436b86f502ae 0x19bc371887b1a2e 0x846371887b1a2e)) (q (w 0x117e14d81fb05ed 0x30842dd84f51b61 0x1d3422f824d0b72 0x17940ab886d074e) (w 0x11ac26686a488d3 0x1e843c082b902ca 0x1d1c1fd829f1a4e 0x1bd4252821108d2))) (q (q (w 0x23d4371887b0dae 0x8466ba85e50db2 0x2c8a0e5c0a90395 0x12942f2815705ee) (w 0x32943c34469976a 0x16f22e5c5e50e9a 0xa7c3a285071952 0xe9c234824d0b96)) (q (w 0x17940b48bb50396 0x171c0ef8cd288d3 0x1604092811d05ee 0x2841d3817302de) (w 0x72c119829b053a 0x55c2c380a904a2 0x89c5308a1e8cdf 0x8dc11880ab0b02)))) (q (q (q (w 0x214050816f03e2 0x7c62c3829b053a 0x55c0f882f70b95 0x172c14f874283e3) (w 0x19bc1d381f1049e 0x23d40ba821108d2 0x1b6437a887b114e 0xe7444e86d70dc6)) (q (w 0x270407a85870092 0x165c45140f590f2 0x7c612887b282eb 0x2d1c273811d11b1) (w 0x21ac5c3829d155e 0x1b64444859704b2 0x1654371887b1a32 0x2082108c587094a))) (q (q (w 0x33ac14d42f79262 0x208c14382f70412 0x21ec68b878d0422 0x26942ca87a70dc6) (w 0x1241ce8587094a 0x1f5438887f90e66 0x84607180f5103a 0xa662c3849d0531)) (q (w 0x84607a82110ee1 0x1e3465083530f4d 0x208c2cb888b19ca 0x1fe4024842f052e) (w 0x1ccc10887530e22 0x161c2528595073a 0x1e3217bc0f5103a 0x7ec4108693194a))))) (q (q (q (q (w 0xe74217829b0412 0x21ec10887530092 0x161c25285950dc6 0xd4e17b80f5103a) (w 0x1245da886d0f4d 0x21ec10887530e66 0x161c25285950dc6 0x12617b80f5103a)) (q (w 0x93402489170f19 0x50417b83fb06a6 0x3d439982110ea6 0x117449b4049873a) (w 0x3d402487708423 0x8dc0b68a7a8093 0x24dc4ee84ed0702 0x57c4b542f79112))) (q (q (w 0x8da0afc5fd0d56 0x57e0af80ab02da 0x1c821a9c3e719cd 0x2fdc12c82571aca) (w 0xe0614b873f1772 0x371a17bc65105ed 0x33ca206c40d0d42 0xbdc33386371596)) (q (w 0xe7421787130fae 0x7ec1ca828f0522 0xbde1ca877302c6 0x5b450f812518f1) (w 0x21ec453823702c6 0x2a437982270452 0xa442cb81750ca6 0xe543fe82f7051e)))) (q (q (q (w 0x5b41bf87a882db 0x504360416d872a 0x27744a484110792 0x1bd444488b9134e) (w 0x345433286670cd2 0x103217bc5870ee6 0x1b042b8861f0686 0x146c0ef81ef0e06)) (q (w 0x171c14d8d150822 0x1bd443d8d37134e 0x1ba4379811b024a 0x38c0ba8d4d023a) (w 0xdbc2cb842f0b0e 0xe740b6839505ee 0x11b402484b51382 0x2f8c3aa416d8b0e))) (q (q (w 0x11b41ca8af50f1e 0x27041ce80490b0e 0x1c146c842f782da 0xabc0ac89e90ec6) (w 0x195c1c381cb056a 0x1bcc37787fd114e 0xf6c0ba80a9072a 0x11b402484b505ee)) (q (w 0x5b6446816d0b0e 0x272a0bac3a70ed5 0x1d0a0b6ca0502da 0x1dec1ce85e51b5e) (w 0x365217bc16d02ae 0x2d7c03d845f155e 0x1d1411086f510f6 0x73c0f486d70dc6)))))) (q (q (q (q (q (w 0x1d3c3808949188a 0x12d4582856d0aee 0x13fc2f2836f053e 0x1241ce842f052e) (w 0xbdc0b689c102ae 0x16fc6018a8480f7 0x1ec3ae83fb04ee 0x1240b68157073a)) (q (w 0x12427f86a480f7 0xa7e0b6839d0bca 0x1ec14f83a70e99 0x72a03dc07b11f6) (w 0xf243b280a90c16 0x5642f282710b6e 0x2c14238846f056a 0x1dec27f85e5096a))) (q (q (w 0x5b40ab8049073a 0x1b6a14fc17500f6 0x7a4110806d085a 0x15dc2b68c45039e) (w 0xd4c1b784b5160a 0x1ec2036c4ff0bca 0xbde3718c931372 0x27040b6806d1399)) (q (w 0xa5c2e0839d0092 0xe9c454406d82ae 0x2c4c23843538396 0xe1e1d387a086ff) (w 0x165437188a706a6 0x24cc2dc80f904e2 0xa7c03d85871a1a 0x5b42f284ff00da)))) (q (q (q (w 0x16521a9c39d0092 0x1c6c4068c6105ee 0xa7c03683530fbe 0x161c0ab816d00f6) (w 0x300c5f0406d9382 0x5b612c81f080f7 0xdaa0f8c21d1259 0x142464b429f8822)) (q (w 0x165c40842f789ee 0x166c6bf435394be 0x1c61ec8070873b 0x23641ec84e70b61) (w 0x16c2206c39d170e 0x132457d445f89da 0x117e1ec845e88d3 0x172e3eb871311b1))) (q (q (w 0x237a2fec0bb1a81 0x1b52305c5d71272 0xf1446f461f945a 0x91432bc5d30ca7) (w 0x19be65b82448ccb 0x174c2e8842918b1 0x2f6435946a18bbe 0x1a962488cf502ca)) (q (w 0x14fa2e5c7fd0b95 0xe7443b46d593d6 0x132465b824a8db7 0x45c1e2842a8e9f) (w 0x2f3a446c24b1117 0x22a6139889d9806 0x237e3af83f91071 0x362a478c4a11b4d))))) (q (q (q (q (w 0x2be42e948fb8a0a 0x13240f6853e920f 0x197632e832083db 0x349a498c6cb1b11) (w 0x14143a849a58bb2 0x2424285846e93d3 0x28b613b85b8943f 0x28ce28084b50ad9)) (q (w 0x1e52530c3c9125d 0x13d441f4a7b925a 0x20da4a0ca851282 0x20b254bc32109ea) (w 0xc142dd4ab58736 0x2bd624d87749597 0x10b257cc4db15d5 0x13d43cb4b098786))) (q (q (w 0x11d2517ca87145e 0x93c3a34b1393b6 0x2fe43c04b1584aa 0x5cc5b44b23962a) (w 0xc9e19383de966f 0x2da633f859b1689 0x145a5a1c3ff1685 0x31f46e645178686)) (q (w 0x2e9e1d4877096df 0x2f925dac4fb08e1 0xa2c6154be587da 0x16ec1f58a8697cf) (w 0xd8a543c275199e 0x9fc07d4bf78d16 0x860c380250042 0x61e5c38b550f25)))) (q (q (q (w 0x1dca5fcc1fb1bf1 0x29446564c0b8742 0x31665cd80fc9857 0x1f143c181650ecd) (w 0x31e6274896e98eb 0x33845a38d2310d5 0x1b8c43d859704b2 0x161c2ca86d91112)) (q (w 0xde45174ca5894a 0x7fc4784ca98b7e 0x330e60f859491e3 0x1abc45c87d30b29) (w 0x218c11b47d38942 0x22044354cd38b2a 0x1652672c0d3093a 0x33ae0698ce7893a))) (q (q (w 0x295449384f310fd 0x339626d8ce499db 0x1ee2683c3a10f81 0x142c6564ced99da) (w 0x34766188bcc9a33 0x229c3578e010461 0x13a448086f30dde 0x2476246891c9a47)) (q (w 0x349e09382550541 0x276613989d913f9 0x34de0d8869703ad 0x27fa6a0c51d1b55) (w 0x36cc35d49ff9862 0x35362d585ad0666 0x1cb26acc4fd1959 0x12b439c873d199a)))))))) (q (q (q (q (q (q (q (w 0x1c8c24484a50d1e 0x359e62f87209acb 0x2c226bfc4f51959 0x36462218d8b8226) (w 0xfcc1b785e511ca 0x24dc2a48ab89b27 0x22244d385c70536 0x1b8c36c86f510f6)) (q (w 0x2ae62cb85870dae 0x96455c8d650b29 0x226c2c3872b08f2 0x1ce45c38ca49b2b) (w 0x1b6436988891a7e 0x1cac37f8d650b2a 0x365439182590e5e 0x1c926cac89b0b0e))) (q (q (w 0x1ce461488891752 0x165469f8c850db2 0x2fc1fa8d650da6 0x1bb42c38d950e42) (w 0x2cc43694c299136 0x1c944f18d958e72 0x1b8c45387270b26 0x30a45dc86d91112)) (q (w 0x36ae44d873f052e 0x5cc0b08b771b09 0x36544448b39170e 0x36ac3908c93168e) (w 0x229c44489dd0666 0x165443586e30db2 0x161c397872b0dfe 0x2ee439385971136)))) (q (q (q (w 0x2dde14b873f1852 0x8c404d85831015 0x35945bb480b846e 0x151c3794b779136) (w 0xf241fa85ad0e42 0x30a43938bb916ee 0x1cac37f873f0b2e 0x226c37682970e5e)) (q (w 0x2dde6b2889a8a8f 0x1b4a5dccc310e49 0x1bb42a383f318ba 0x137c2354c299136) (w 0x1cf4489872502ca 0xb246c98c850e72 0xfcc1c786d3056a 0x1c84649872717e2))) (q (q (w 0x1b6447a87231852 0x151c5bb85950dc6 0x1704397872b0dfe 0x151e44d86ed0b0e) (w 0x2dde12181ed0ba1 0x1a2a5f8c47917b9 0x13542d44c298cee 0x9842d84c5d8b32)) (q (w 0x265463a4d6589c6 0x9bc3a44d8582b2 0x13dc0f881d69b27 0x355a0f8ca490cc6) (w 0xb541c74d5789fa 0x13ec5244d95817a 0x148c2404dab8a1e 0x22042c1863a9b5b))))) (q (q (q (q (w 0x9dc3a4463b98fe 0x220612682370146 0x13ac0e0833108d5 0x21d447d8d7e8663) (w 0x20c247dc5e509d7 0x35fe3a08c7f8742 0x176c2ff4daf8172 0x36be1f98daf1b63)) (q (w 0x1e0a483c5db120d 0x194c1254d579aae 0x176c06a84c7088e 0xc0424182e49b67) (w 0xee41b280d705f2 0x2cc6d983211212 0xfcc2ed8875120e 0xee41b28d9081af))) (q (q (w 0x93c68243b987e6 0x1e6c58883548907 0x165437188a70906 0x334a483c0d3093a) (w 0x249c23a848902b2 0x3244484c2c901a6 0x241c4218a671623 0x213404d83f30f9a)) (q (w 0x23ec1bc80d70f6a 0x17a44a240d79b5e 0x165206bc3f301ae 0x1dfa483c49d140e) (w 0x162c483c90702ca 0x13f43cd88431062 0x32b447d884d099a 0xe3c15a82c90586)))) (q (q (q (w 0x241a503c0d707e6 0xad4489879b09be 0x1dfa483c58b071e 0x165436c88f51a16) (w 0x162c24e89070f6a 0x2450385bf049a 0x23ec42688311086 0xe3c16582c9056a)) (q (w 0x1ea2165c3f301ae 0x21d247dc0d30b16 0x32b416585db13ce 0xfcc06b838f0586) (w 0xb2e070824681af 0xc82483c653048d 0x147c4bd49138586 0x2cac5a3829311b2))) (q (q (w 0x151e2a3873a8a3f 0x35924bdcb6519ad 0xd0416d49e787ae 0xe7433f40238046) (w 0x2afa16dcb5508be 0x9cc3c1445f828a 0x281e126863b09d2 0x299e00383f50f7d)) (q (w 0x1efc1ff83ed1035 0x30c46628bdf000e 0x206c4948cd09037 0x22244f18783140e) (w 0x165437188a70db2 0x5a43e580d3094a 0x7c454887c29037 0x342c35582b5177a)))))) (q (q (q (q (q (w 0x169c2d187c90462 0x1c243dd87b709b6 0x229c4f1878311ea 0x165436c88890dc6) (w 0x5a42528a0701a6 0x11ac53a8b7e83e3 0x1c2468981f102ba 0xea45c488f50c7a)) (q (w 0x16408180dd0016 0x1b8c45389e30f06 0x34c2ca86d91112 0x7c60b484a5140e) (w 0x198c03c836d0391 0x277c33c81db0356 0x16426684db0f92 0x7c42d4436d81ba))) (q (q (w 0x43c1b684650afe 0x1e0c47a80590206 0x222437188a713c6 0x281c06985950db2) (w 0x30c400484a502d2 0x1b8c45389e30f06 0x34c2ca86d91112 0x198c123410f894a)) (q (w 0x43c07983ff07da 0xea43df8bcd140e 0x278c3c18c3102d2 0x1b6444486e3114e) (w 0x43e06984a50b2a 0x2f7c53383ad0f85 0xea43df8bcd021e 0x281c618881b0e52)))) (q (q (q (w 0x229c44489e30f06 0x1f2c2ca86e30db2 0x43e0b484a501a6 0x1f020f8cce3132d) (w 0x23941b6c7b9073e 0x1a443e58a670bbe 0x2b0c2654663885e 0x31f40db89dd0766)) (q (w 0x13346ca838f0012 0x24dc3df83b10136 0x265c0638de3046e 0x229c4448ce30f06) (w 0x1b5c37186d90dea 0x198c3e685970b2a 0x34c07187bb0f6e 0x10bc34887cb14ce))) (q (q (w 0x25ac2c0886a8cc7 0x1e0c4cb881b89c6 0x26bc37188a719c6 0x1f1406986630f92) (w 0x1a443e58a67021e 0x31c3df4663885e 0x1efa548cb31140f 0x13341b58927079e)) (q (w 0x277449b8b550666 0x193c43786f50dde 0x1edc67187831522 0x1b0420887c701a6) (w 0x23942ef87cd0b2e 0x1f24217869114ce 0x126c25487b90f96 0x1f143318489095a))))) (q (q (q (q (w 0x10bc34881f1021e 0x1b6a087c7cb14ce 0x338c3c146638142 0x1ca4348810f02c6) (w 0x43e3e58a67085e 0x206a348c09d1ba9 0x12a4069825d02c6 0x1b6e164898e8d83)) (q (w 0x1f0a087cd07021d 0x1e72087c10f05ea 0x43e1c9810f16b6 0x206e47a888912e9) (w 0x2cfa4bac63d11e1 0xe84415498f966e 0x2a46254877894cf 0xf24139845f14f5))) (q (q (w 0x8dc497875b0136 0x229c44482311672 0x13a437186d90f2a 0x34c4d0863b0b2a) (w 0x1f7438c87af1886 0x12942d082971012 0x29ee6fd845f907a 0x199c47a888918f1)) (q (w 0x96425281651836 0x22e464e8594957f 0x2f4c39d4b318dde 0x229c56083ad0f5e) (w 0x165427386e30cfe 0x20d41eb859f0b62 0x20243ee871914f6 0x9645a38b87094a)))) (q (q (q (w 0x42c0764a7b907a 0x5ac0ee805311b2 0x23d467082a1053a 0x1b6430b887b0c1a) (w 0x139c2ca86850dc6 0x228c2d885790afe 0x1c6453d881f07b6 0x6ec25288090fba)) (q (w 0x96441e8b47170e 0x66c1368d6e82d7 0x229c31e8ac10f5e 0x139c2ca867f0dc6) (w 0x10342d8857903ea 0x1f7438c83db1146 0x2d1c5c384a51012 0x2f4c22f440d84b2))) (q (q (w 0x103440f8127106a 0x1cec41e8125023a 0x2cc20b5c16b0246 0x25ba206c83d094a) (w 0x13a40b28c1f1206 0x964206816b0f2a 0x31e20b5c83d094a 0x103644488f502ca)) (q (w 0x228e2d68de50b55 0x59c2cb83f3108d 0x10d41934a7b9092 0x21ac2d885590b36) (w 0x1b6444484e31656 0xc9e2ca86df0c3a 0x2cc623a8c9f1a31 0x2cfe13989d90201))))))) (q (q (q (q (q (q (w 0x245efc0591b2d 0x51c1fa8c311887 0x97c4d087950eb6 0x3246423824d04ba) (w 0x11c2668c3951055 0x338e665800902f2 0x338a6b7c16b0ef1 0x9441504ce38a06)) (q (w 0x27e44ca4d91824e 0x365647c80f893f3 0x211a6cbc2b508d5 0x165436c840d117a) (w 0x1de43ca883d094a 0x8fc1268ac91166 0x2c4a45ec97d047a 0x36524bec379071a))) (q (q (w 0x299c39d4d958912 0x22f645e80b914cf 0xea407a8b4f00d9 0x21243e388bd103e) (w 0x22f6036881e81eb 0x22cc64e8d950b29 0x306c4be8794969f 0x2e439d88b30246)) (q (w 0x1f1c3bc8b5b0eb6 0x230c5a786e310f6 0x20d41f98db08e77 0x211a07ac0f517ae) (w 0x1cec07a8b4f9ade 0x3d63e38b5b0eb6 0x3d439dccd1103d 0x2d46c682f881eb)))) (q (q (q (w 0x3636274886a9adf 0x3d607a826517b9 0x2df26cac217054d 0x13e41904daf84c2) (w 0x36ce2718a269b63 0x36de2cd83cb0b51 0x2d7a6e0c5d90b6d 0x1646454b5f864e)) (q (w 0x10bc2154c8b8f2a 0x6ac07881d68857 0xd5a078c9fd13b2 0x9a42fb41d78bce) (w 0x371e13582a68bef 0x227a6e4c3eb145d 0x27f22d7c5af0c0e 0x181e13482a91b2a))) (q (q (w 0x2d4a6cac5111959 0x3bc4ec4dcd8412 0x375659b867e81df 0x29926f2c2091b21) (w 0x13f46ca4a658502 0x2f726f6c3551b2b 0x24a44fe4bdd84ce 0x37de32482a69bdf)) (q (w 0x2f52527c27f149d 0x9342dc4bd58502 0x380604c80789bf3 0x22640b784df1405) (w 0x248c4948cd69133 0x16da702c2811407 0x36d42dd4db19b62 0x20d41408bd51b72))))) (q (q (q (q (w 0xa441004db597ae 0x36e660e86d88403 0x117443b859507a2 0x8cc11b822702e6) (w 0x135427380d30d22 0x2b0433f4e078146 0x20d42f48db49c17 0x36c59f4db597ae)) (q (w 0x20aa59fc9ff0c92 0x35c706c7f1073e 0x1cec5eb88350b82 0x2f5c275883481af) (w 0xa64147820089d7 0xee46564201849e 0x2f5c41a887509f2 0xa641cf87f08533))) (q (q (w 0x2114100883d1056 0x1d6c06b884909d6 0x20243ee87190ffe 0x35e39d80f50f5e) (w 0x55448485b30485 0xb243b78b310136 0x93c66580091c1a 0xfcc53380f50f5e)) (q (w 0x35c39d8bd7106a 0x229c47a88988403 0x303c14cc6e30db2 0x2114100883d10a6) (w 0x93c06b85db0bca 0x2f5c41a80f50f5e 0x20d41f98dec81af 0x1cec06b879517ae)))) (q (q (q (w 0x19fc560877881af 0x22245958293168e 0x165437186d9114e 0x20243ee87191522) (w 0x1d6c14b89a101a6 0x211c100c0f50f5e 0x259c12343b981ae 0x110c45081390356)) (q (w 0x24a445044eb8896 0x1fc65338bd7106a 0x16b41908ab714f5 0x1fc422383c907ca) (w 0x3e42ca86d91112 0x268406984eb06de 0x211c07a87af052e 0x20d41dc884501ae))) (q (q (w 0xee639d8a6717ae 0x13ae19081b1120d 0xee61dc873b06f2 0x175a275c3c309d5) (w 0x20d42ef89290daa 0x377c03c46d597ae 0x228419080df07ca 0x17bc49489eb048a)) (q (w 0xee4275873b0daa 0xa5c5338bd7106a 0x344453343b981ae 0x1b5605b892089d7) (w 0x20d41f881ad0012 0xee439d8a6717ae 0x1bcc64987788773 0x1c64576884913ba)))))) (q (q (q (q (q (w 0x2f5c41a88090fba 0x3d43d782971342 0x1de23f8c0d7108e 0x359437988a70d82) (w 0xf9419087f1108a 0x2f5c41a83c907e2 0x3d43d780d7108e 0x20ae06b8b4e8fe3)) (q (w 0x15962b4856508e1 0x15940f6860b0bdd 0x194c4508447088a 0x90c12281550366) (w 0xa5c06b882b09d6 0x1fc45338bd7106a 0x1cec3ad83b90f2a 0xa4c3288e0a82ab))) (q (q (w 0x19fa0d9cb471656 0xee65a38b2b0526 0x35c42382011089 0x52c57883208403) (w 0x13ae3508aed1402 0x277424483c919c5 0x324c37186f30b2a 0x34c40487dd0e32)) (q (w 0x3d43d782971342 0x299c06b884702d6 0x5ac275884882d7 0x299c5eb88350e76) (w 0x80414b8155051a 0x13ae07a80d70eb6 0x177c424816b1179 0x3345eb883509d6)))) (q (q (q (w 0x1d6c3d789a114ce 0x35c07a8155051a 0x5563bc8201052e 0x2f5c41a8a6711ae) (w 0x41c0f1899882d7 0xa84100c5510ab2 0x1b7c43d861d0692 0x138c06985950dc6)) (q (w 0x268406687191522 0x55407180f50f5e 0xa5c5d18bd714ce 0x35c423816b0f2a) (w 0xfd439d416b908a 0x34c63480f911ca 0x177c53381550282 0x7ec0b58bd7106a))) (q (q (w 0x13ae07a87af02c6 0x27ec63b8ce917c5 0x13ac3ca8c8b04e6 0x5ae0b5815514ce) (w 0x211c5eb845f1069 0x16ba22fc0f501ae 0x5ac22f44eb89d2 0x1b6c706416b8ef2)) (q (w 0x5ac42488bd0166 0x1ebc06b89a1019a 0x20d4533829701ea 0x348a22fc15517ae) (w 0x117c41e856582de 0xe3c6d182b50f2a 0x212445e83f50166 0x20d40aa814102d6))))) (q (q (q (q (w 0x268453380cd17ae 0x1ebc06b8847052e 0x53448b40d781ea 0x20d453380d70f8e) (w 0x5345e4415597ae 0x1d6a0b5c5e914ce 0x97412f879502aa 0x35c07a87af000e)) (q (w 0x36d43ca4155849a 0x1ebc1fd875b04b6 0x20d406b87c701ea 0x1f1c2f48c7117ae) (w 0x117e5eb883501ae 0x211c6488155103d 0x20d407a87af08be 0x4644a1415597ae))) (q (q (w 0x167443186c088bf 0x16be3ca87790ad3 0x35c3e3814d1245 0x16bc5eb883514ce) (w 0x16be07a87af108e 0x129441e84f319f5 0x86c37540f981f2 0x24bc44f87950c17)) (q (w 0x1b8c36c88a71112 0x55406980f90b2a 0xf2407a87af108e 0x17ac57883e50642) (w 0x16bc4228cd1103e 0x299c06b87c7029a 0x3d63bc8bd7106a 0x17ac07a88e51c19)))) (q (q (q (w 0x20d406b87c7029a 0x16bc4228a6717ae 0x3e60698af281eb 0x3d45eb816b1069) (w 0x1da06bc0d70f8e 0xea403640f58926 0x2960528afc80db 0x556468801908c5)) (q (w 0x337a0b5c49d0aad 0x13cc2b645af82fe 0x12ee23c84ba8ca7 0x12da257c4af01ad) (w 0x11e417244b788f2 0x150623c854085cb 0x35a299c53301ad 0x11e429f4487890e))) (q (q (w 0x65623c81948a7f 0x35a259c4b301ad 0x11e425c44b18962 0x14be29780d68973) (w 0x35a29cc53901ad 0x121406b453d8a7a 0x14d629a80d6890b 0x35a0c8c19101ad)) (q (w 0x253406b41938326 0x1b6e36e80d68d43 0x35a36eca9f01ad 0x255406b46eb94a6) (w 0x1cee5ac80d68e33 0x35a3adcb7101ad 0x2b4406b4779920a 0x1ebe4c080d68f2b))))))))) (q (q (q (q (q (q (q (q (w 0x35a2a1c4790a85 0x2e1406b47c796c2 0x1fc650e80d68fbb 0x35a0f5c47903d5) (w 0x278406b480997ea 0x20ae50c80d6903f 0x35a41ac4791939 0x24cc06b46618cc2)) (q (w 0x211669f80d6907b 0x35a423cca701ad 0x11e45bb40d792a6 0x7b623c81ec9093) (w 0x2c0a23cc47917b9 0x5845fe485380e6 0x16c411880a50b36 0x1a444f1892f0b5a))) (q (q (w 0xb4461a40a5970e 0x6ac0e4807890eb 0x3cc324844103b6 0xce41a1805901b6) (w 0x96c37b48a184e6 0x22f61d6873c8def 0x235e1a189d51505 0x2bec61181c70549)) (q (w 0xe8441648e5898e 0xe3c05b88e4920b 0xb5419f851291cb 0xcfc46b88e4867f) (w 0x2a0a19fc7c9098e 0x2342289c3fd07d6 0x144457d48d782de 0xde454148e5898e)))) (q (q (q (w 0x90c263833f11ca 0x1d746188796867f 0x35f2263c25f04ba 0x4dc324433f867e) (w 0x1e2472c2a9054e 0xaa40f38111012a 0x319c0044907854e 0x248612f8b929213)) (q (w 0x2f62499c24f1131 0x192c474494d82c6 0x76c1a2885091d3 0x5a4419850d148e) (w 0x1a24657434582b2 0x254e1358ca290a3 0xf402886150c1d 0x185627c85b680a3))) (q (q (w 0x34124aac4cd06ad 0x26bc41b496784b6 0x26660f081bc9303 0x1b6445388f51015) (w 0x94417e480b8dc6 0x123448a84829343 0x9dc457448381a6 0x59c39b894f0eae)) (q (w 0x7ec14b80d30b82 0x256c64c491582c6 0x245441d8a711b82 0x333a4a7c5450f22) (w 0x27864a7854514e2 0x2d5c3718c9305f9 0x1f64400894f13c2 0x1fc464c42fd8e2a))))) (q (q (q (q (w 0x253e3ba82fd06aa 0x1e4448a875b1075 0xbf63ba82fd129e 0xbf42828379152d) (w 0xd143f342fd8a8a 0x291c26681c71066 0x27ac1218c9906aa 0xd520e3c58304ea)) (q (w 0x20ea1a2c50d1932 0x1d5c25d8b6d1056 0x327c5da82f10592 0x5a4419850d068a) (w 0x20040e3823102b2 0x1b6447a87150fb2 0x229c31e87310f22 0x34c4c086e310f6))) (q (q (w 0x1dd417e88370952 0x13f42888d4e838f 0x93412889a10eae 0x18f43988791038e) (w 0x20dc4c084a90dc6 0x34c41c877505fa 0x365465d41c79356 0x1f0c41c89ab0502)) (q (w 0x179c4cf42f1838e 0x1b8c31e873085fb 0x12a40698595068b 0x16ec6008c98922b) (w 0x1e424a7c26b06ae 0x253a4d0c775122a 0x20e44d589a114d2 0x71e17881c70f86)))) (q (q (q (w 0x209a178c5330b9d 0x22fc41c45cf8742 0x71c3d585cf0e6e 0x13fc3d741c790aa) (w 0x20e616484748b9f 0x12a40b28c3913e5 0x4dc4a1494f83fe 0x27d44634137854e)) (q (w 0x35e24d0c27d0476 0x146c60649e183fe 0x97c1ed85b093eb 0x28060f1852a93f7) (w 0x26b250cc1b70011 0x15a43ba4a1d93fa 0x71c2f08a53906e 0x174c234888c94cf))) (q (q (w 0x22363c88a670ba2 0x58c24d81fb18d1 0x1f0c3c880d30eea 0x123431d488d911a) (w 0x299e12e84e902de 0x64c03c83730601 0x2402084b3059a 0x1dd42b488370322)) (q (w 0x21521b9c1c70192 0x288427583c919de 0x64400483731066 0x71c3ba816304ba) (w 0x1bb43c8888d10be 0x1334493885486e7 0x102a446c4b109d7 0x1dbc52a85f7077e)))))) (q (q (q (q (q (w 0x20dc42a809b1286 0x1dd40b18569046e 0x22342d586f3114e 0x71c2cb825d0b42) (w 0x2b8242ac85f0192 0x1dd4510888d8d2a 0x215441981c704ba 0x376a42ac1c70b2e)) (q (w 0x29a612e848d089e 0x97406984eb10d5 0x12d452944eb838e 0x2bd42754a53838e) (w 0x29a4419885f14a6 0x59c0e3859710aa 0x34c37683731076 0x103436c43738f22))) (q (q (w 0xdcc2b187aa89d7 0x21560a487188ac7 0x158c1328d7b0485 0x158e1b987ab0192) (w 0x2bec234831f1969 0x1a940bd883294a7 0x1e440e381fb032a 0x14cc3ba83730f56)) (q (w 0x17d42ad855f0a6e 0x92c44585d30bae 0x71c2d080c914a6 0x59a1b9c5630f86) (w 0x158c1b9883b0b0e 0x158e132823c86e7 0x1bb2352c265054d 0x1bbc661437386e6)))) (q (q (q (w 0x10343e987918db2 0x352a529c49d09c6 0xa4c341801907b6 0x222423184650b62) (w 0x21ac36c857f11ea 0x2d7a538c49d0b2a 0x7fc25482570752 0x29ee4d786e310f6)) (q (w 0xc941608c2906c5 0x2a5e2cb886a9523 0x17845b28a1d0cc9 0x229c703886a943b) (w 0x165407c86e30b02 0x28c0698259091a 0x6c427d81d8953f 0x2941968b7e83b3))) (q (q (w 0x23d444484630d22 0x5cc0b0857f114e 0x339443586e30db2 0xea4069825319d6) (w 0xdca052c49d09b6 0xbdc4ec4ad197c6 0xbde1b9827f01e2 0x2b860dd82791b31)) (q (w 0x335c06a818f17d5 0x1f0c1b98279054a 0x2bb613382a681ab 0xdcc07d8d37192d) (w 0x76c4ff837295e3 0x1a5a579c37304ce 0x3c415241c38386 0x22845784af58386))))) (q (q (q (q (w 0x99c07881050042 0x940e1817d00b2 0x3012010c3730302 0x99c09989fd0c92) (w 0x70e36c859c81e3 0x3512526ca4d0aa1 0x2ae5068bf30156 0x2f7c02c81d91685)) (q (w 0x26ac1b9827315a2 0x94c407810495e3 0x1eac5a18057179a 0x27b44968c3104e6) (w 0x26ac1b981c716b6 0x1b6444483b8901f 0x2bbc3d5859d1582 0x22d439b819b02b2))) (q (q (w 0x1c54407875704b2 0x26ac1b988010fb2 0x12a40e38545185e 0xee631e88a70eea) (w 0x167439b8bd30f55 0xee43ab86e31026 0x1dd41b981c7101e 0xee62a28c2f1356)) (q (w 0x19a445c89a91301 0xee62a287750772 0x2bc20d9c8890365 0x2b4402c818101e2) (w 0x604078480f86e6 0x99c4ff810515a2 0x26ac1b98c31179a 0x1d5c0d981c281e3)))) (q (q (q (w 0x12840b4863a8367 0x203c0d941c389b6 0x1f6438a81c31066 0x1f0c3ba81c71002) (w 0x1a5c0ea41b38772 0x2d0c0d884fb12c2 0x3c64d5837301e2 0x9344d589eb1685)) (q (w 0x71c0d9825f0eae 0x37bc5ef469786e6 0x30c434b8009101f 0x6cc126825f0eae) (w 0x1f0c4d58373038e 0x9e455841b38772 0x1f0c0d987ab06e6 0x3046d443b98772))) (q (q (w 0x204e13c823c8d2f 0x6cc3d586970771 0x2ce20d9c3731356 0x1eac56983b982d2) (w 0x35415388a71112 0xa5c10d86e30db2 0x1c5441d8167127e 0x6ec0e388010fb2)) (q (w 0x6cc41b877506e6 0x25ee4bd8a0e81ab 0xad41c78a610461 0x229c0b48253123a) (w 0x165436c88890dc6 0x1eaa4c0c5890922 0x25ec3e189811a06 0x26ac1b981c701aa))))))) (q (q (q (q (q (q (w 0x1dd424881b3106e 0x37ec1b940d58b12 0x1eaa4bdc7ab1356 0x9341298259154e) (w 0x26063e18373038e 0x342c273822716fd 0x5a45c48a430462 0x2b4400586970f56)) (q (w 0x26ac1be83730e2a 0x23d437188a70e6e 0x12440e385950db2 0x25ea4ffc5890eea) (w 0x26044ff8757153e 0x20043ec87150f86 0x25ee39b82e7038e 0x6cc41b821b15d9))) (q (q (w 0x3544bd898186e6 0x1d5c17b8ae281ab 0x35606a883292f7 0x71c12f8d1d0ead) (w 0xdca4ffc9ab06e6 0x309a507c9ab1bba 0x229c50787ab02d2 0x26043e185950dc6)) (q (w 0x71c2c480d50136 0x216c3ba88330922 0x20dc2818cfa81ab 0x12464d583730366) (w 0x216242dc49b033d 0x35641380d50922 0x18941ee83d11695 0x24bc007896308fa)))) (q (q (q (w 0x16042c182270452 0x16240cb8231046e 0x229c36b86b50936 0x2d5c36c88890dc6) (w 0x18f442d419784a6 0x12463ba8b570dc6 0x20cc2818cfb10bd 0xe840cb849102d2)) (q (w 0x1c543e182530542 0xdf41b988010fb2 0x1b8c43d88371356 0x71c0d9877516ae) (w 0x280c39b4197904e 0x1d5c12f82370146 0x1b8c453826701e2 0xdcc0e3877516ae))) (q (q (w 0x2bcc010818a81e3 0x290c3ab84cd1862 0x1c5407888331672 0x1b8c45388010fb2) (w 0x2d5c36c888911ea 0x86c11581c70eea 0x861b981b3106e 0x1ae419984c109dd)) (q (w 0x97c560868313ba 0x1f6438a8af30eae 0x126c2c481bb1002 0x1b8c45386d70d6a) (w 0x86c5ab86d91112 0x71c06a85e11076 0x5a4419850302b2 0x6cc41b87750042))))) (q (q (q (q (w 0x14c42eb402186e6 0x2f7c07d8b431116 0x9cc5e68ad100b2 0x20dc4d583731862) (w 0x842f881970236 0x3540e385a10366 0xb7c67c87ec81ab 0x5a40f188330902)) (q (w 0x7d40cd829b02b2 0x3543ab8ac115ba 0x843e1819704a6 0x26ac40087d90e2a) (w 0x1ad424d8589106e 0x18f4453887b0dae 0x6cc3ba8b570dc6 0x2652010c827038e))) (q (q (w 0x843d58373141e 0x843d583731592 0x11bc0bc8b908043 0xdcc28184af0f5e) (w 0x35601081b3106e 0x34c0b489ff19a5 0x20cc3ba8a0f0f56 0x3c606a8a210136)) (q (w 0x23920c5c8130f55 0x229c1dc419784ce 0xee636c88890dc6 0x1c541dc826d0f55) (w 0x1dd41b988010fb2 0x37d40e380d51066 0x3c411e449186e6 0x2dfa277c4910983)))) (q (q (q (w 0x8dc00b82270452 0x229c47a8b6b0462 0x18ec37186d909ce 0xdf438a82530b2a) (w 0x34c51081c71356 0x1dd406a883302d2 0x1c541dc897a8e6f 0x20cc0e388010fb2)) (q (w 0x1f0c10d877501aa 0x6cc41b82e70e6e 0x1de441d47ed86e6 0x28843f68813927e) (w 0x6cc41b885f01aa 0x204c41b47ed8042 0x35451080210366 0x1fb427787aa9027))) (q (q (w 0x13043d544ef9026 0x17843e182e70e6e 0x13060d9883709de 0x130424889a90b29) (w 0x124642f80d51442 0xbdc3f88b431885 0xee43ab8ad31862 0x6ec40087d90e2a)) (q (w 0x20cc01089ab0eea 0x13bc2d085f10436 0x24fc1b981b3106e 0x35451084911076) (w 0x12442f8818b038e 0xdcc0e385a109de 0xeb4390402181e2 0x3c66ea86ba81ab)))))) (q (q (q (q (q (w 0x59e06981670dd9 0x62e42788ab0385 0x30842dd84fd112d 0x71e06e8be88367) (w 0x208217bc4fd1055 0xd4423d4373974a 0xd4445b4491869a 0x2d5c24d834d01a6)) (q (w 0x13be1cd87fc8983 0x1ff2260c4c10ed9 0x268c2a746ed873e 0x1bae28586ea8e2b) (w 0x1bb43f284c1195a 0x133451c82308e6f 0x203452f84530b02 0x1c341a585e714d6))) (q (q (w 0xc24181806900ce 0x1bd40b482970fa2 0x187437188a70dae 0x1db425285950dbe) (w 0x1334458445381a6 0x1c362dd85b7049a 0x1b6447a816908a6 0x34c3b684a50b2a)) (q (w 0x1cdc4028c9908a7 0xfcc27780208eaf 0x1eae27c89268eeb 0x114e402877508a5) (w 0x1bb43f287570f56 0x1d5c25884528eaf 0x114e37687e50982 0x59a0b5c20902d5)))) (q (q (q (w 0x1c320b3c5d90bca 0x165436c88f502d2 0x2cca386c0d3094a 0x12942ca86e30c7a) (w 0x1e240fd876d01a6 0x5ac4068167150e 0x12942ca86df0c3a 0x1db41a8834b01a6)) (q (w 0x5ae3fc84530f76 0x201425887ab0e6d 0x1bb43f284c102d6 0x14bc4ab416b8ff2) (w 0x26b45b289fc88a7 0x17a62f480208e6f 0x820a3c1470041 0x176c01045e38bc6))) (q (q (w 0x17962f280208bb7 0x821f9c3f30041 0xfec01045eb8bd6 0x5160a2802087f7) (w 0x820a0c1410041 0x177c01043f587ea 0xd961b280208bbf 0x821fbc3f70041)) (q (w 0xfc401043f987f2 0xda61b4802087e3 0x82212c4250041 0x10a40104427884e) (w 0x10f621e80208853 0x821b7c36f0041 0xdd4010443f887e 0x5360a6802086eb))))) (q (q (q (q (w 0x821f2c3e50041 0xfa401043e787ce 0x4ee09d802087d3 0x8209cc1390041) (w 0x53c0104135826a 0x52e0a58020829f 0x82226c44d0041 0x111c01044438886)) (q (w 0x11262248020888f 0x82222c4450041 0x10bc1bb40218896 0x112e21785f486ef) (w 0x10122f9c42f0be5 0x10bc2034405885e 0x102e217840a880f 0x17c20a8c42f02a1))) (q (q (w 0x10bc2f645f1885e 0x59e2f38166885f 0x11b22f6c3f3189d 0xd9c519446d8b0e) (w 0x17d624b8dac86cf 0x15923abc31716dd 0x165c6c6456584ba 0x1f0e14b8ab28eeb)) (q (w 0x29c23e8ccc10cc9 0x53422647d989b6 0x250c29a85748fdb 0x44c0a7880180f2) (w 0xdbc089c443089a 0x1db2413c4b31027 0xfcc2dd482b8952 0x20de1ca85ca9067)))) (q (q (q (w 0x1db241dc3e70641 0x9c44194859894a 0xeb442fc5db10b7 0x244a445c8150e5e) (w 0x176c1f9838f103e 0x2e41bc87fd0736 0x20da445c8151116 0xc0c034806700ca)) (q (w 0x1fe444bc30b0612 0x6341c8488b9116 0x12942ca86d7031b 0x161c1a7834d0eda) (w 0x1fe44228391900a 0x222e44587fd112e 0x5aa44bc58b0b95 0x19444587a3106e))) (q (q (w 0xc24181806900ce 0x8243b6416b8616 0x172e1cf85ca906f 0x1f92445c9a30b29) (w 0x5ae0b588b18dda 0xaa409d8943054d 0x130413887a2916f 0xe543fc48e582d6)) (q (w 0x2e43b783908ff3 0xe7c1d087e50e5e 0x20540b584c10f46 0x20ca0b5c3f30bb6) (w 0x5ae3fc816b11ca 0x17a41c8c14d0551 0x1ff24abc27d11cb 0x1db20b5c4ef02d6)))))))) (q (q (q (q (q (q (q (w 0xfdc2de497b892e 0x11d416a8ab09303 0x1e2454d827902fe 0x2ba426684e309b6) (w 0xd441a585970b0e 0x1a40338065069e 0x204418583090606 0x16743b649a982d6)) (q (w 0x26b625889269357 0x19426684db1536 0xc24181806900ce 0x13040b588110616) (w 0x26aa260c6ed0fca 0x20ac1a8834b0e2a 0x12ac3b644c18982 0x13043d188450fca))) (q (q (w 0x127440244ab92f6 0x222c2a747158956 0xd441a5858b1057 0x203426d87150ffa) (w 0x222e402816b1022 0x9e40ea81ed0ba9 0x138c0f7878902fe 0xd2c2a78a6f099a)) (q (w 0x20340b5881106a2 0x6360c686c692f7 0x1e8c1a7834d12f6 0x1ff42c587150982) (w 0x1f92363c80d1116 0x1b1c422897b873e 0x222c3fe84c10f46 0x26a440a46c7901a)))) (q (q (q (w 0x1c5426087a30d8e 0x20dc53746c7901a 0x165436f861d106f 0x162c38a86c70f76) (w 0x110a363c80d0ffa 0xd4a445c36907e2 0x133440a85971236 0x1ff42b685d50b16)) (q (w 0xf241f283210a5e 0x22c4259836f0886 0x5ac40886c71116 0xf9455b83209237) (w 0x1b1c445836f0886 0x1adc37d8353102a 0x2014246844f0922 0x1ade0b5891b0b12))) (q (q (w 0x19435b85cb0fc9 0xc24181806900ce 0x21143f245cb8616 0xc8235bc49b095a) (w 0x110c4a886fb87ca 0x222c1b782c9096a 0x172e45885cb0d8e 0x1a40338065112d)) (q (w 0x1b1e18583090606 0x192e1a9864b127d 0x2954190488b82d6 0xb2425a89510786) (w 0x1cba458c5cb1162 0x13043d183af1642 0x1cbe26087a31166 0xd2c271818d0a9d))))) (q (q (q (q (w 0x20441a78351069a 0x5fc589418d82d6 0xf0c3fe818d0f12 0x1b1c39787e50592) (w 0x203426087150f46 0x20aa0bfc5cb1162 0x20141a8834b09b6 0x1b1c0b5881102fe)) (q (w 0xf944a189d0831b 0xdbc0a6844d0232 0x1cbe0a682ac869b 0x1e22248c44f0921) (w 0x7bc4ef876d1b4e 0x18f421484910db6 0x1b5c37188150d6a 0x20141b785951116))) (q (q (w 0x20342e586c702fe 0x21643fe897b031a 0x192a0bfc17f100a 0x2a6a0c6c16b0b0e) (w 0x1943b684a50d6e 0xc24181806900ce 0x2012248c18d0616 0x1f942668cfb10b2)) (q (w 0x12443d186ed18ca 0xd4c37c88891022 0x17bc0c6816b0b0e 0x1eec0b5817f0b82) (w 0x136c24e854e831b 0x5ac40883510696 0x2a6c255883686a7 0x19436f861d06a6)))) (q (q (q (w 0xc24181806900ce 0x177c40687bb0616 0x16540bf818d102a 0x20542ef880d0e2a) (w 0x19444b817f031a 0xc24181806900ce 0x2ab454d418d8616 0x1e8c27184db0f12)) (q (w 0x161c260871515d2 0x17ac40a880d0b2e 0xd2c0bf818d0bc6 0x19c032834f06a2) (w 0xc2c184830300d2 0x1fe4277816b1022 0xb846a040658ffa 0x1a7c34e86750ce2))) (q (q (w 0x1112033c42300ca 0x4dc1544069884e 0x30e07180c2826f 0x26020b5c0731445) (w 0xda4226417f8bd2 0xb860a98194831b 0x1a0a14ac0650529 0x194301430380ca)) (q (w 0xc2e032867e8613 0x1aa1a5c0650c31 0x19430d406b80ca 0xd460328604869f) (w 0x19c21a9c0650d09 0x194300442380ca 0x124603285f8884f 0xf7a189c0650625)))))) (q (q (q (q (q (w 0x19435d43df80ca 0x130603288d88957 0x2d12277c0651489 0x19459c45cb80ca) (w 0x18060328bba8bf3 0x83a301c0651779 0x19456e420f80ca 0x1866032865e8c0b)) (q (w 0x2db230dc0651925 0x19452d464b80ca 0x19c60328b788cbf 0x289233ac0651aa1) (w 0x19408f467f80ca 0x1a0e0328b2e823f 0x21da342c0651bc5 0x1946f0469d80ca))) (q (q (w 0x1aee0328ca48d6f 0x353228fc0650a3d 0x19426746c780ca 0xb6e03282da899f) (w 0xc9a331c0650cc5 0x194451432780ca 0x1be603287d88ddb 0x29238ac06514f5)) (q (w 0x1941dc40a580ca 0x3c603280f08773 0x36c2032c06516d1 0xa23b6cc3b07e6) (w 0x2a2c2334789807e 0x19a445c866711ea 0x1eee10482a08f47 0x154419381e30a3d)))) (q (q (q (w 0x1b7c444861d183e 0xa8408384e30db2 0x81c260432784ae 0xa6c14e83b30212) (w 0x19dc1854109934e 0x14bc32942078582 0x1f665728aa08ca7 0x20a23f2c3bf179d)) (q (w 0x20c449f87f9894a 0x254465647fd8742 0x1b4c164882d14aa 0x20c44f9893f0912) (w 0x20643fe83a1019a 0x20023fec3a90742 0x20062f5814f0276 0x1c62402c19300f1))) (q (q (w 0x162c2ca480d8086 0x210c25288119062 0x20ae1ca8830902b 0xfd45a64831904a) (w 0x333441848378592 0x12a4256884d0fee 0x205640a88110912 0x201609c814b1009)) (q (w 0xc8242ccae51011 0x194c2268021077a 0x95c1298da090ef 0x225e29a85709117) (w 0x254427988610995 0x1112451c52f180e 0x2a341f480691612 0x186c3a981411146))))) (q (q (q (q (w 0x1efc38887d50912 0x22c6379849b187a 0x295445888590f4d 0x22c624d8c3d06de) (w 0x23660948d9d09dd 0x1bb248dc39b1031 0xa3c148841906a2 0x1b6455c887b1112)) (q (w 0x1e32376c5970dc6 0x95c4bdc7a70f8e 0x59c686498184a6 0x26a61f38a8c934f) (w 0x26ae2f2895908a6 0x126c61e84891145 0x92a4fec4a91042 0x11bc1e3886190c2))) (q (q (w 0x22c449b84cd08e2 0x26ac41189810b82 0x1efc244891b06de 0x208452a89fd151a) (w 0x30f425687e90952 0x1adc4bd48b18936 0x24dc27783511b3a 0x222414782910252)) (q (w 0x1b6455c887b114e 0x22c444d87fd0dc6 0x26044fe8a8d0762 0x246c1b789ab1046) (w 0x30f441087e914aa 0x122424d84a9095a 0x1efc38887d50b82 0x22c61d088188d6f)))) (q (q (q (w 0x25ee1f383f70641 0x26ae12c8b870d75 0x1c443ea8ca111b1 0x226a46cc5a10f7e) (w 0x228c41d49fd9162 0x12bc2f28959143e 0x280e0ac87ae93ff 0x239a507c1fb17b2)) (q (w 0x1e9c30d875304e6 0xf24507878d1126 0x21ac44484cd13ba 0x16544c086e30db2) (w 0x161c4ff88230b2e 0x12425787110faa 0x1adc3df89fd019a 0x283e1a289f29127))) (q (q (w 0x23a451b4a218f4e 0x12fc25548e98b2e 0x115c36844ab8666 0x116c11486d088af) (w 0x2a32368c0d3166e 0x2a32511c4f30a02 0x181c3a94a25884a 0x28e606489429467)) (q (w 0x291613481470555 0x350a50cca191519 0x9ac5ff4a5b84ca 0x298627488d094bf) (w 0x16ec61084f51351 0x1a4e41086930b72 0x1ccc4a68bad0f4d 0x5ec00449a983f6))))))) (q (q (q (q (q (q (w 0x9bc2fe8681096a 0x26a446c87a714d7 0x21ec45388211a2a 0x1b8c26684e3103a) (w 0x161c2ca8a970eea 0x2dd246cc2970d6e 0x141469049a98c36 0x91430f865694df)) (q (w 0x13f4546461f84da 0x195e41185b91842 0x187e13681ad0c3d 0x15fc67386ad0fcd) (w 0x2a9437785a90af2 0x9b432b46ad89b6 0x4ec0a780788caf 0x15ce4ef857294e3))) (q (q (w 0x29ee2c386b70b29 0x964443c8870b29 0x26ac12c897e950f 0x195c1df85ba92ff) (w 0x233c61e46579046 0x1d4c4bf87709517 0x1b6443d8889159e 0x124545893f0dc6)) (q (w 0x1c443ea88cf103a 0x9b432b861f104a 0xa9c08886488c3f 0x1efc32bc26d0552) (w 0x4ec6fb461f8c3e 0x2a6e21485d29517 0x20400982ef1521 0x7fc0d1846b0ab2)))) (q (q (q (w 0x18f447a84df02ca 0x1f4c37186d90d96 0x2a7e24e893f05df 0xbbe24e82ef0b29) (w 0x9c44118a530ee1 0x207430f878d049a 0xeb454f4a539042 0x146c2e888250092)) (q (w 0x1dc43e986cb0aa2 0x1e3426f87bf06e6 0x208440e849d0c3e 0x2540f38222954f) (w 0x294c55382a70552 0x45c21540958c3e 0x294e1fb85b68447 0x2e0a553c39f1031))) (q (q (w 0x10a41548825049a 0x123422786a51286 0x534010877102ca 0x25455387e906de) (w 0x1a9630f878d103a 0x1a94411827d0d25 0x362352c0950a8a 0x2a3429d8cb91ade)) (q (w 0x11341de882307ee 0xdbc01082e50852 0x209404a8aa70fd2 0x33435287bf0092) (w 0x1abc67a87708a77 0x95c27485b10dde 0x1e3422683c90a76 0x1fa41b7881d0c3e))))) (q (q (q (q (w 0x1a943df8095154e 0x208c13886928a77 0x5043a98771157e 0x1a943df853b0236) (w 0x151440e861f0f1a 0x14ee4fe891b012a 0x2092352c0cd0a49 0xa5c35288930eb6)) (q (w 0x2ab6411853b012a 0x9f429285450d25 0x2544118aad0f7e 0x2092556c771019a) (w 0x1d6c04a4ab18ef2 0x4da559c8230a76 0x209402487bf04fa 0x1ccc41180951566))) (q (q (w 0x99409b4aad955a 0x2ade2c387749567 0x5241268a15104a 0x1e3438c8137043e) (w 0x14ec04a881d0c3e 0x9845194095955a 0x27f461e80948a77 0x1dd661e8774812b)) (q (w 0x7ec20686390f21 0x2074274877102ca 0x2ab404a87bf04ae 0x25661e861f0f1a) (w 0x7ec20686370335 0x224a31cc25702ca 0x1de441287fd0dda 0x1c443ea82971302)))) (q (q (q (w 0x1e4604a861f0f1a 0x12bc2d584cd1b9d 0x22244128597012a 0x14ec3b887fd0db2) (w 0x1e443df861f0f1a 0x2b14237453b8ee2 0x1cee299873b095e 0x224a29dc7790a75)) (q (w 0x20f439d88250d4a 0x14ec41184ff139e 0xbc229dc0950ee2 0x296c04a42f1884a) (w 0x1bb229dc53b0e66 0x1c443ea8a7b1302 0x208c55888930f7e 0x14ec30f878d0b9e))) (q (q (w 0x25445980950ee2 0x165c4b187708a77 0x133427f882304ae 0x14ec04a861f0f1a) (w 0x23643a946ed8f7e 0x95c38887d50ce2 0x21ec44485270ee2 0x1b5c37186d90dea)) (q (w 0x163454b893f09da 0x187c3c682570a76 0x361c41185970f7e 0x126c3b846ed8dda) (w 0x1bb629d86ed0e77 0xaa415381111285 0x1bb6376879184ca 0xcde23783370ad9)))))) (q (q (q (q (q (w 0x14dc0bd81950a75 0x25437688250ba2 0x12d41cf87e882f7 0x5ee40c809502f6) (w 0x174c1378abd0849 0x1b6444487d10b62 0x164437688250b2a 0x95c51184cd0a76)) (q (w 0x13fc411861f0f1a 0x1e443df809502f6 0x2b5a0bdc53b0e76 0x14ee13d81959ad2) (w 0x164640c858b135d 0x1b0c1b180630a59 0x24dc24883130d0e 0x22245a38b2b0526))) (q (q (w 0x36cc2a885910db2 0x12a40ff82e70faa 0x22e4661449184c2 0x124436486cb1112) (w 0x246c30f878d04c2 0x12460bd88210952 0xf9c54684f91b0d 0x1bac48d86878bfe)) (q (w 0x2543a984911046 0x1a1e34380948923 0x13342718d871045 0x208430f878d0922) (w 0x1a1a248c77102f6 0x17fe48d85ff07ee 0x1244343caa70fd1 0x38c2f68a4a8923)))) (q (q (q (w 0x124413d87d08ddb 0x1dc464387148e77 0x2eb4399873b0f7e 0x187c3c680e30faa) (w 0x1bb4411817b1042 0x1e238ac91b0922 0x12a43b8473b828a 0x2ebc29d87be8fa3)) (q (w 0x1dc42c886d91112 0x246c24886ed1046 0x1e340bd8821012a 0x22e449f44918c3e) (w 0x1c5424888248a77 0x164613282a88923 0x2e7c41282651091 0x16440a3875304c2))) (q (q (w 0x7fc27184910926 0x187c3c6817b1042 0x25452d85248ddb 0x2eaa376c7710dda) (w 0x16e427c8a8d0782 0x208c13e895f1842 0x2c7a04ac0950dda 0x1654371887b064e)) (q (w 0xdcc2ff88230783 0x124c2c480950f7e 0x1e340bd88210922 0x25638887d50c3e) (w 0xc610580310345 0x21f42358a910ab1 0x32840e1417b8c3a 0x17fe1e584c08923))))) (q (q (q (q (w 0x19845e7836f08a5 0x12bc50f83f307ce 0xfcc2db461f92b2 0x129430f88428cc3) (w 0x2840af461f8936 0x6400b823682bf 0x1bb608d88fe8033 0xfca38ac4e90b61)) (q (w 0x23666868a470be6 0x1dfa4c0cc6b14c9 0x273e12f863b094a 0x1dfa50ac16f09d2) (w 0x3e24e7c9cf02d2 0x2d1c0788229013e 0x11742ca86d91112 0x229c44485f89447))) (q (q (w 0x1dfa519c6e30db2 0x1f8c38f8a33102a 0x136c26a84e71446 0x97c06987e30e3e) (w 0x18045bf4a15942a 0x16c44fd809f065a 0x23d444480f908c6 0x16042bf85990b36)) (q (w 0x34c2ca886b0db2 0x28544e7460184be 0x27ee0b385f2939f 0x323a44cc49d1131) (w 0x1132261c4c307de 0x16da50ac36f0282 0x13d45164a2389ea 0x21b43a044c38986)))) (q (q (q (w 0x130c0b387b518fe 0x28b60b7863a8987 0x2f3a0d9c1b30b71 0x22525c3ff07da) (w 0x2bd2450cc311142 0x22845e74a7b84ce 0xe941fc48a181ba 0x3ec66287411152)) (q (w 0x29ec4fb8247038a 0x292c4128c3104ce 0x1f9207dc8a113b2 0x209207dc0fb0686) (w 0x1d04004880f074a 0x99c6d2813f028e 0x38023f2c0fb1862 0x6c0ed81ab0676))) (q (q (w 0x36c00480250882 0x2274618805f0202 0x3ec59f87e501de 0x3be13389eb04ce) (w 0x2dea07dccd701b1 0x3bc3b041db84be 0x11062d0825f133a 0x28b216bc36905ad)) (q (w 0x269c46c47e589d2 0x22164428948901f 0x3262397c5eb0e5d 0x9946c9489d89ea) (w 0x43e08787489143 0x22a63908bb91799 0x26763ae8b3f0f2d 0x1224d3c36f0ad9))))))))))) (q (q (q (q (q (q (q (q (q (q (w 0x27660668987119e 0x23e24fbc36f0899 0x28b62448c4d12c2 0x366a525c4250ba5) (w 0x21d44c189790126 0x2f940ec83210a1e 0x9cc16a80590052 0x21d61bc882083b3)) (q (w 0x260e1fb83e71505 0x229c444815f05b5 0x18120afc6e30db2 0x340456080e71332) (w 0x2fe468b8cf302c6 0x21ec3ef871b0ef6 0x94c073c621114e 0x28b43cb42db8de6))) (q (q (w 0x1bbc45c859505b6 0x1d744e6882101a6 0x31341dc859485b7 0x34c3ef871b107e) (w 0x258435049998ef6 0x76c66e8b9c945b 0x2734410815902f2 0x2b0418184cd08ea)) (q (w 0x28b45ab86e3114e 0x1c6c3bd89990592 0x273441082530fbe 0x28b63cb82db0eba) (w 0x16c41e48cef1011 0x2d5c244846f099a 0x266437182c90b2a 0xb6c516877b01ce)))) (q (q (q (w 0x208412980d30eba 0x240c68542db939a 0x20fc069877b189a 0x2cc5a6876f056a) (w 0x208412982db07ea 0x4e403c42db939a 0xe7c416414b8296 0x1cf216dc2db0fe6)) (q (w 0x2ad416d8903920a 0x26661d587f285b7 0x9d44f585131951 0x208416d884b0f2e) (w 0x351c6ac4513939a 0x21d64e68874945b 0x34c4058c4d0b29 0xb6c4258ab507e6))) (q (q (w 0x5bc12789cd1042 0x21d44a08a850a26 0x9dc4578875899a 0x273441082db1096) (w 0x1134583844294f7 0x212a542c31706ca 0x39a16dc2db10ea 0x249c62640e7849e)) (q (w 0x39c37185950912 0x144c069839f0fe6 0x208416d8a7b0eba 0x362073c82d139a) (w 0x197c20f42db829a 0x1544194808709a6 0xa3c148855711fe 0x14842c483490406))))) (q (q (q (q (w 0x1b8c43d86d70dea 0x21e49f86df0c3a 0x20ba20fc06d1031 0x1b43da44d393ce) (w 0x179458245138f4e 0x21d60ac8d968cbf 0x126c42188450fed 0xc424f3c4a5095a)) (q (w 0x342440a86e30c7a 0xfcc697431182b2 0x8fc4f3831094f7 0x20ac41280b9130e) (w 0xf9c22443118efe 0x29c4156482b884a 0x27cc40a49e78bd6 0x126c42287929523))) (q (q (w 0x163c3c74aa7894a 0x2ab62ef87788b1f 0x422558c4a50f25 0x4264ee89ab155e) (w 0x54c0cf862d0311 0x25bc273830b0c22 0x5643c28793030e 0x21ec67088f50c7a)) (q (w 0x1b644448b470dc6 0x37cc3ec87630b2a 0x162c55388bf0f32 0x8fc3c7824d0ec6) (w 0x1e0406680b9130e 0xb94620462d85ce 0x25be1b78dfc8fb3 0x18b439283a10f1d)))) (q (q (q (w 0x18b63c184090f1a 0x176464d8dc90b71 0x2a9e1fe8be09357 0x2af63c3839f0f1d) (w 0x64197462d8c5a 0x2dac59e82270452 0x13e4457432f8462 0xa6a562c24d132e)) (q (w 0x1b6a0efc1e303be 0x77c29546db8bbe 0x2b4653e8b348a57 0x12942ca86e30c7a) (w 0x2b4e3b1862d01a6 0x2c8c49ac1671269 0xcba56ec22b132e 0x2b4c3cb8add075e))) (q (q (w 0x23d40b487050752 0x165437188a70db2 0x1d8c3c180d3094a 0x12f45534ad38c5a) (w 0x13c43cd8dc106f2 0x1ae41dc864b0f32 0x89c11486ab0c4a 0x8dc00c82b7099a)) (q (w 0x2b746858b3d0462 0x5a43c287050f1a 0x229c36c88f510f6 0x34c25285950dc6) (w 0x1d8c1d387970f06 0xd215bcad30c5a 0x28bc2e885bd0a62 0x9344cb8c0302ce)))))) (q (q (q (q (q (w 0x8da278c7970c5a 0x1e6c2788d0b0706 0xdf40e580490e8a 0x1b6447a816908b2) (w 0x12942ca86e3114e 0x18b43b1878301a6 0x2b7419744f195a6 0x1c143cb82b709e2)) (q (w 0x229c36c88f502d2 0x34c25285950dc6 0x2b4431687630f06 0x12942ca86e30c7a) (w 0xade3b1862d01a6 0x18740f182f30aad 0x41c38282950dbe 0x21ec5c687bb00fe))) (q (q (w 0x26bc3718a7d0952 0x18b43b1878301a6 0x28441c878c85e7 0x1e1c01e860f0bf6) (w 0xadc3c9878505e6 0x56c0ac8011114e 0x1544266863d0336 0x41c382829503c6)) (q (w 0x21ec5c687bb00fe 0x187453e84a90dc6 0x34c3b189af0dbe 0x2142179c62d0f06) (w 0x1a446e6803b0bf6 0x66c008815b05e6 0x1e14382829503c6 0x18f44538a7d0952)))) (q (q (q (w 0x2e3408386df0c3a 0x1b8c43d87bb00fe 0x18b43c180d3135e 0x170c22b40118ec6) (w 0x32c44d884bf0a42 0x1aac056803d0006 0x18bc00780cf025e 0x1ac3088627141a)) (q (w 0x55c55784ef0696 0x1c1403f80110c36 0x29f425482b70f0a 0x1b7c30e88a70dae) (w 0x21ec5c687bb020e 0x34c3b189af0dc6 0x12a40d087830c5a 0x26bc371863d14fa))) (q (q (w 0xe31680d30ec6 0x2c8c2018ac500f5 0x265c126822b0f06 0x93415b87930cde) (w 0x2eca001c62d0006 0x1d5c5f0401183d6 0xb244a8837900f7 0x1e4c55e807f896a)) (q (w 0xe0018797056e 0x1e3203fc07f0f0d 0x26aa001c0030812 0x56e001854504d6) (w 0x1d8a15bc3790f19 0x1c1439b87450772 0x16540ad87990f0a 0x56e00180d3091a))))) (q (q (q (q (w 0x1f72179c5e112b5 0x2af20adc00302b6 0x1e4c280834b99f6 0xc1798be102b6) (w 0x1d8a0adc78d056e 0x2cac18542b78952 0xbce12f8b471582 0x115e2ee826b1841)) (q (w 0xbcc3a282691ab9 0xc643c287050ec6 0x222437188a70646 0x1e5c15b85950db2) (w 0x115c3cc815b01a6 0x46421544578006 0x13242e885d70bc6 0xc7e001831f15ee))) (q (q (w 0x97c179c29305e5 0x229c44486cd0e8a 0xc7c37186d917c2 0x1d8c4a987990b3a) (w 0x1e5c00187850e0a 0x27920adc45702b6 0xff41f58be1022a 0x456001826b048a)) (q (w 0xc13582431a92 0x8d404d838e863f 0x11ac1f5c583056a 0x100445784cd08ca) (w 0x23d44eb831f0506 0x1e4c24e893f0db2 0x1e340ad879b0006 0x10041bc8a76863f)))) (q (q (q (w 0x115e22c80030506 0x90c08a8a5115f5 0x456001845704d6 0x251222bc5e91065) (w 0xc7a25fc3f30bd2 0x1d8a08ac78d022a 0x9346af431f93e6 0x1c92264c4cd126e)) (q (w 0x67c16d87870076 0x564012801d0962 0xe6c264847508de 0x6443b1800905aa) (w 0xb563cd878f0006 0x11d40f5885305c1 0x1e3c16f87870592 0x1484264848106f2))) (q (q (w 0x18f436b86b505aa 0xc7c36c88890dc6 0xadc06980030f36 0x774044820e856f) (w 0x22650585510a9e 0x4543cc82b70f19 0x1e6c18f86e3114e 0x43404441dd82b6)) (q (w 0x226474852114ae 0x275c3f383eb16c5 0x136c4e983c90ec6 0x1e640ee8793093a) (w 0x1b6445388f5022a 0x1e6c3c6831f0dc6 0x4dc392411582b6 0x1b146db80050bd6))))))) (q (q (q (q (q (q (w 0x1144294867d046a 0x344c2328abb0b06 0x1c143c989d702ba 0x1d8c3cb80030f0a) (w 0x12bc451807a800b 0xecc2c783de80f7 0x344c23285c508a2 0x1ec3c989d7000a)) (q (w 0x9343cb878d0f0a 0x229c36b86f504be 0x2a5c47a86e30c7a 0x1b6444485a901a6) (w 0x56c3cd8597127e 0x2a5c1268bf0800b 0x1d14601800501a6 0x34c54b824d04be))) (q (q (w 0x160ad879b022a 0x1fa03dc4a50ec5 0x1e5c03fc763095a 0x1e34002807b0f26) (w 0x1fc5584005822a 0xd2a03dc7630b2a 0x27da03fc797099a 0x56e2f5814707ea)) (q (w 0x4dc0f78d550e49 0xc13485eb148a 0xe6c3c7415d8756 0x1d140ae878702b6) (w 0x1fc3c989d70772 0x1d8c03d86e30c7a 0x34c3c687850e0a 0x1408a87970006)))) (q (q (q (w 0x59c6e38002800b 0x1c941d684be80f7 0xc03d89430192 0x45400287990f2e) (w 0x9ac09b40058f1a 0x1fe459896480f7 0x143c089650005 0x1e045f7878c822b)) (q (w 0x1e0408a8563000a 0x1cba001c003000a 0x44403c40059472 0xe20480028223) (w 0x29d208ac5eb116d 0x994483415d895a 0x16642cd830a83bb 0xade29985d6841f))) (q (q (w 0x12216ac16712b1 0x2e41c742e18752 0xd2e68d830c863f 0x2d021f5c11d0981) (w 0x127436c886b11ea 0x1612204cce709b6 0x1b64453823108b6 0x165c49f8a970dc6)) (q (w 0x88e1e2822288a3 0x10e05c804301f5 0x11aa07dc27d08ad 0x100461543c582de) (w 0x120662887b488b7 0x16ec2018bc71831 0x6542548a208993 0x177441282830ee2))))) (q (q (q (q (w 0x23c43b841958f7e 0x161c67386e30c7a 0x65440e85dd104a 0x25d437141958f7e) (w 0x20744a7800289e3 0x1f4c3658a4c8a9f 0x209425081ff09be 0x132440e87710a9e)) (q (w 0xc0ca80030506 0x3cc2de41958f7e 0x1b344a18a6f0556 0x179c141892b136e) (w 0x3ce3df81951042 0x35720cacdbb115d 0x2d6c07944c98632 0x116c2f381948a9f))) (q (q (w 0xf1624e83c48b1f 0x163e264858f01e5 0x116c07984c90329 0x153c2c7879d02ce) (w 0x3cc3ff84c901e6 0x202c2ca40f384ee 0x127426f816f01a6 0x93400181670f92)) (q (w 0x9c43ce41958b6a 0x380c3b74195832a 0x6543e2836d0592 0xdda0cac5b50b66) (w 0xdbc16b437798e6 0x116e0a5844c85af 0x15b40f483a90e52 0xdbc00384b50aee)))) (q (q (q (w 0x16743e483a70f72 0x4d609a873a8993 0x11f22a7c3fb1829 0x28c4b3458f83c6) (w 0xa0614080028b67 0x840e78de70441 0x29240a58c070a62 0x15b41f383f703d2)) (q (w 0x197c1b785b70aee 0xa0e7c4b50bca 0x133426f81e9999e 0x14c30b83528443) (w 0x170e5e6874680a7 0xa21cc3d70871 0x86c001426784ce 0x17ee1d487268437))) (q (q (w 0xa307c3f91479 0x3364001461794b2 0x18b61d087a88c4f 0x1e82317c3d51545) (w 0x8232fc7ad0946 0x138c2a8467d8296 0x2a3c1fd87508d73 0x1b141fb88de8d8b)) (q (w 0x1c161cc882e8d8b 0x1c9639a83a91031 0x6fc006833500a1 0x19140d34051837a) (w 0x3c00682370caa 0xf2000c2530002 0xd3c31f80010756 0xac184861102c6)))))) (q (q (q (q (q (w 0x7ec5a982a10242 0x142000c2530832 0x1824322819b095a 0x10cc497400d82c6) (w 0x3437886550462 0xa6c693816303c2 0x94c1508b530832 0x58c0cc800103f6)) (q (w 0x60fd887b0c7a 0xa006c3a90e71 0xd0c190403d9bf6 0x6663b7837900a3) (w 0x1fb20bcc1790005 0x34ac41e41a786de 0x21da0dec79512b2 0x1f041d1836f1002))) (q (q (w 0x1bac582824d083e 0xef401041e19032 0xcd61b78801034e 0x30f21a7c3e90d89) (w 0x10542fa443385c2 0xd7423e84550836 0x125c290835f06c2 0xd7624b86b512e2)) (q (w 0x19f21b0c5e50cc1 0x2594394441586de 0x11561f985be8837 0xa304c2610819) (w 0x2d5c2a345038a06 0x32640db8c548c7f 0x9c46ff824311c2 0x21c39a46459136)))) (q (q (q (w 0x1bfc39582710e4e 0x19f62a38493049a 0x19f4362c2750005 0x226c33085e50e7a) (w 0x277233ec857099a 0x21ec4448aaf0bfe 0x1384268812d0242 0x2df447f86e30db2)) (q (w 0x1cac39f8381135e 0x82434785870dfe 0x28b422a41218e46 0x9d442b812d87e6) (w 0x148444d8d890006 0x1b7c30e85970e7e 0x17fe2a38493127e 0x1544266867d08a9))) (q (q (w 0x215c46c80030406 0x1b7c30e85ff0e72 0xa5c2cb873f127e 0x14842a2889b0b82) (w 0x34622ffc5470926 0x1a3e1f9845514a2 0x1484347867d1891 0x80c42b85470926)) (q (w 0x226c2e088d90006 0x2bea33ec545052e 0x11541218c01025a 0x122c001468f9136) (w 0x9d613882750e4e 0x1ce413a88570d1d 0xf7a13ac5470cfa 0x147c52b89dd0766))))) (q (q (q (q (w 0xa4437a887b1112 0x1b5c37186d9051e 0x24fc47484e109a2 0x19f62498587186e) (w 0x21ec444851f1151 0xa3c1488727164e 0x23a433e86e30db2 0xe0439181211522)) (q (w 0x161c2e086ff0e56 0xc2ff889b06fa 0x9d439f8493062a 0x2a42090c5470a42) (w 0x17043918209188e 0x1cfc090873909b6 0x151c290849304ea 0x9d620786d28243))) (q (q (w 0x133413a82c90da5 0x1cf444d838112c6 0x151c39185970242 0x96408442758e7e) (w 0x42626a84e70b0e 0x1c9c08486230e41 0x2474231815912d2 0x1bd444d86ff0e56)) (q (w 0x23d4371887b0dae 0x161c2ca86d91112 0x2fb4001844f0936 0x103e39185970e72) (w 0x94c19782e9091d 0x11843908c5f0e4e 0xdf437f872b0212 0x1b5c37a86b51136)))) (q (q (q (w 0x23d437188a710f6 0x161c2ca86d91112 0x1ce45f680030936 0x9d420787230b2e) (w 0x359a084c5470e7e 0x30dc2d5872704b2 0x1ce45f680030212 0x22242cb889b04ea)) (q (w 0x126c2c385950db2 0x42639f85470e46 0x1b8c49a861b0e41 0xdf437f872b0c7e) (w 0x424090873d1136 0x27e400142758e46 0xba64688d7702b2 0xba4266885708a9))) (q (q (w 0x1b6447a889b0a8e 0x42413887230c7e 0xa174c2750e4e 0x2504322440f8b5e) (w 0x1c9c09082e90e72 0x226c084837904ea 0x48648680028213 0xa13ac9f70da5)) (q (w 0x17944ac412d825a 0x1186523800285d3 0x165c293828f1571 0x1cd2247c6d70dea) (w 0x1f4c49845278b16 0x60c25889768a8f 0xcde28083368307 0xbf619083f705f9)))))))) (q (q (q (q (q (q (q (w 0xcba2d7c3c30641 0x12341d5816f049e 0x1b6447a86e3114e 0x15467445ff91d6) (w 0x37c004853f00f2 0x256a02ac2451272 0xc8206fc97b0bca 0x179406f8425133e)) (q (w 0x37c51185e50ba6 0x17941ab40df8bca 0x37c3a081090e52 0x17942dd897b09ea) (w 0xdbc25988008a7f 0x1ca4135853e8c47 0x14fe06f87410212 0x18fe2dd8bc712f5))) (q (q (w 0x1ca408485d30e81 0x127410186ec8c8b 0xcec39c8003089a 0x1094190850b0a22) (w 0x14fc39e80d30c8a 0x25ec39481090e82 0x25ec2db85bb049a 0xc46b881e8c8b)) (q (w 0x185426684fd0e72 0x1ca408487410b6e 0xfcc44d46158c8a 0x16ea30ac6150c8b) (w 0x1c9c30a826b0c8a 0x191608487288c2b 0x1bb62ed85e90e82 0xc0c4893b0321)))) (q (q (q (w 0x1bc639187390e7a 0x943788a8b0551 0x9f431f88f3047a 0x185429f81090e52) (w 0x9c4347453f8dda 0x215c30ac6ed0c2a 0x1a3e1358bf08c7f 0x289a376ca650005)) (q (w 0x7fc58646f189be 0xa1e14380028e43 0x1a3239ac1ff0005 0xbca1a8c36306a2) (w 0xfc4547468d9112 0x143439a85508e6f 0x2c4c0014735899a 0x1d1604a87a68e77))) (q (q (w 0x1ee23b1cbc71305 0x1e060038749142a 0x1e0e27d850f1505 0x1e161b784b50aed) (w 0xd2a105c20b0639 0x138417583630c26 0x82e10585510aae 0xfcc0e789f10f7d)) (q (w 0x11fa0e7c4ff12b2 0x1c9a158c2b10566 0x131c00442b38c5a 0x164e2c98002863b) (w 0x11062d084411155 0x2b20e9c1d30005 0x6ac00140ad8c52 0x184e47780028357))))) (q (q (q (q (w 0x18a63d880e70f91 0xa0afc25d02bd 0x2ec449b42bf857e 0x262c00147878592) (w 0x1e3e1d488208f1b 0x1e4e47988bb118d 0xa3cbc9cd1041 0x9b40014799964e)) (q (w 0x99446d896484db 0xa360dd828c8f37 0xa13cc2790005 0x9cc0014285850a) (w 0x9fe13f800284e7 0xa10cc2190005 0x5f400141818302 0x5de0bb800282fb))) (q (q (w 0xa286c50d0005 0x142400145078a0e 0x13de27b80028a13 0xa0eac1d50005) (w 0x143c00145118a22 0x17602e80028a1f 0x6e202fc05f0005 0x6ec0c241b98376)) (q (w 0x6260dd8188830b 0xa145c28b0005 0x6ec28a405980b2 0x14660dd85188a2b) (w 0xa27dc4fb0005 0x6bc00144fd89fa 0x6c60d88002835f 0xa109c2130005)))) (q (q (q (w 0x8740014215842a 0x7160e28002843b 0xa0e8c1d10005 0x73400141a98352) (w 0x15e02b8002839b 0xa3f6c92d0005 0x25cc00147ff9252 0x202e4ca80029003)) (q (w 0xa40fc9790005 0x27ac001483993da 0x21464ef8002907b 0xa429c8ad0005) (w 0x192400148779246 0x22b60dd8a7c8c93 0xa457cbe30005 0x72400148b792c2))) (q (q (w 0x6b60d680028393 0xa463cda50005 0x276c00146798cf2 0xb6616c800291b3) (w 0xa46dc8f70005 0x331c00148df9862 0x23ae0dd899691c3 0xa477c9bf0005)) (q (w 0x6ec3d248f39232 0x233e46780028f4b 0xa47bca930005 0x32ac001490d99d2) (w 0xd561aa80029233 0xa491cac90005 0x343400149299b86 0x1a6e34d80029257)))))) (q (q (q (q (q (w 0x11a2496c1bb1531 0x239c00144698376 0x24c65f3800291cf 0xa49cc9a50005) (w 0x347c001465d8cba 0x254e5da8002929f 0xa4b0c1bb18e9 0x304400149119222)) (q (w 0x25966d5800292c7 0x145a0c3c1bb030d 0x2f7c00145178376 0x11e623c800292d3) (w 0xa3e3c7c70005 0x1fc400147c38f86 0x25c670280028fe3 0xa4b9cbd50005))) (q (q (w 0x25f400149759456 0x25e6570800292ef 0xdca4bec1bb1341 0x71c00143738376) (w 0x1a5e34b8002838f 0xa0cbc1970005 0xbdc0014983949e 0x5ae0dd816a85ef)) (q (w 0xa32bc6570005 0x203c001498b93b2 0x7660ec8002901f 0xa0d9c1b30005) (w 0x2604001499599b6 0x265e69280029303 0xa4cfcd390005 0x15cc00149a19a8e)))) (q (q (q (w 0x245e48b80028ae7 0xa4d2cacf0005 0x2b6c00140ef81de 0x153e2a780029357) (w 0x652079c1bb01e5 0x371400141958376 0x182e30580028377 0xa02ac0550005)) (q (w 0xbfc00147838f06 0xbfe13688dc8007 0x2246ec3f11491 0x315463649b782fa) (w 0x82457c49bf8012 0x27660bb800893af 0x9024edc4fd0641 0x22488c911136e))) (q (q (w 0x2fc48849df835a 0x902142c28513cb 0x8f20bec0c102fa 0xe2c4b149eb850e) (w 0xa1c4f5c9eb06f2 0x27e6136823c93db 0x1e32006c00d1039 0x25d613c8975136e)) (q (w 0x132a505c50b14a5 0x14ac23e41af835e 0xabc00c86ab0d7e 0x229c43d891d0462) (w 0x1b5c35a802d0dc6 0x22241298b87089e 0x34c24685950db2 0x11f6500847c8a57))))) (q (q (q (q (w 0x221c5b9808516cd 0x1b8c43d844f0536 0x216069848d0b2a 0x16c4435832d041d) (w 0x1b6447a844f08c6 0x208a500c48d0b2a 0x2250ac73f0752 0x250c3974a218302)) (q (w 0x180c5fd820e9447 0x289e12681148c07 0xcba1ccc3990ea9 0x3ba515c8a711ea) (w 0x2762516c23702c6 0x276611e878d0182 0x17ac3c84a2f84f2 0x29361d48824948f))) (q (q (w 0x206a39dc1790e75 0x206e0b284e904c2 0x8c2077c0ef0f99 0x24bc2d885990cea) (w 0x11e442a46758b5a 0x524484447990ee 0x21da484c7190322 0x305c2d4485590aa)) (q (w 0x23d4444823516c6 0x95c2064a4f8ca2 0x29960bc800894b3 0x185c66b8213054d) (w 0x58c3a146178502 0x29d614b88a094df 0x69a15fc2bf0011 0x7d40d041a78bd6)))) (q (q (q (w 0x29de39889708343 0x2cea53ec14d10ed 0x222447a8ad909d2 0x2cac055830a9507) (w 0x2ae050839d00e2 0x4bc031852d0aa9 0xc4c08386330d86 0x2c7c15083a3084e)) (q (w 0x80c1ce80711656 0x1992031c4e304ae 0xc4e3b080718bc6 0xc9a1cec2190549) (w 0x21ec68a81fb0952 0xe3411f43278dc6 0x1d640ac84af08e6 0x251c3a9840d0336))) (q (q (w 0x2524371863d0db2 0x1d340c18008871b 0xe3425284ad0eb2 0x1d7c0c883270eba) (w 0x1d2c380824d04e2 0x34f40fd8949128e 0x1d0c3a489470ea6 0xe364a38753007a)) (q (w 0xecc36185290b89 0x2774148868300d6 0x1bd42cb8587091e 0x1ae36c88890dae) (w 0x1892213c5030f5d 0x68c0078229019e 0x58c6808d3319e6 0x33e4d88200801f))))))) (q (q (q (q (q (q (w 0x1d741048b8d0f76 0x244ca84cd0a06 0x251c3a98701045e 0x1b7c30e86e310f6) (w 0x4ba100c6351292 0x18c42e581070072 0x8cc50688850b02 0x1d7c4768b8d1656)) (q (w 0x229c43d874b0e02 0x1b6444486e30c7a 0x1d241c687471292 0x118417b8cf68073) (w 0x1d1c4a38753101e 0x80401c822f871a 0x824350874d0322 0x251c3a984270eba))) (q (q (w 0x5641c687470c6a 0xec18640398e92 0x2524371863d0072 0x1d7410486a10e9a) (w 0x18d44a38753084e 0x1d240ac838d0e8e 0x116431a40398e86 0x2572100c38d0e8e)) (q (w 0x8043ac86a1084e 0x251c3a981590072 0x8064ca80088073 0x8c42c085ab099a) (w 0x1d4c117875f11da 0x64436c8889128e 0x252437188a70072 0xda2117c38d0e8e)))) (q (q (q (w 0x17435583470c06 0x243a8800b05a2 0x1d4c3a5870106f2 0x133449783c9128e) (w 0x1d743f885810b56 0x2224129823119ca 0x229c01c81910db2 0x1d1c3a489490dc6)) (q (w 0xe61178759071a 0x1d7a02ec4cd06a9 0x1d4c01c822f9a62 0xe843124039928e) (w 0x1c0400487550016 0x89c11b89470e96 0x229c58a82310452 0x29bc3a389490dc6))) (q (q (w 0xe343a381910072 0x176c41540398e92 0xd6c1d887611452 0x1d4429085230a3a) (w 0x13e428585510ab2 0x124c3a58701099a 0xb462ed86608467 0xe438085230529)) (q (w 0xd241018885020e 0x1b8c43d824f0636 0x221217bc7491292 0x1d241278203086e) (w 0x155c29082f6861b 0x252436f861d061a 0x1d2410180390926 0x1d84043875485ef))))) (q (q (q (q (w 0x1d7c11982f705a2 0x22141e0811b020e 0x1c0424982030692 0x1d4c01c85890e96) (w 0x1b8c43d824f128e 0x1d244a486df0c3a 0x8ce6b18748810f 0x2524371894d0e85)) (q (w 0xdbc3ec42338466 0xe411984990e9a 0x21c3ae89470ea6 0x217c3a940879296) (w 0x9c44c84233928e 0x252436f861d0aa2 0x80c11987610a42 0x17b4174875d0926))) (q (q (w 0x1d1c3a48039128e 0xe7c3a64233810e 0x251c3a9875512de 0xba610183c085a3) (w 0x1d7217bc5890926 0x1d2c38082f705a2 0x21c3a38039128e 0x8ce3a482330ebe)) (q (w 0x2524371863d14f1 0x1d0c0fd80390936 0x21c3a3823f0e92 0xb4405c80d485a3) (w 0x1d1c11989470ea6 0xc6c2604087810e 0x19f452b83cb021a 0x123c4ee88e909c2)))) (q (q (q (w 0x1d7c5958c650b2e 0x1d2c3808761101e 0xe42c489470ea6 0x1b5c37a80870e92) (w 0x1b6444486e310f6 0x26544ef42339292 0x1d4c3af86c50a1a 0xc3604382d1928e)) (q (w 0x6b4122805512d9 0x1d5202ac83d0ffe 0x10de3a6838d873e 0x1d74281849999f6) (w 0x21ec0438753171e 0x1d243a189490dc6 0x12643a9451d928e 0x21c3ae8503128e))) (q (q (w 0x82431e8b508933 0x82c21a85ac8a5b 0x78c2fa81a10afe 0x14b414a8b2d0b1e) (w 0x222431e849b0b12 0x21ec3dd81070412 0x82c06680108417 0x1b7c30e86b50db2)) (q (w 0x1d0c4a486d70dc6 0x170438087490072 0xc3428e84990466 0x118440b82428417) (w 0x1d4c105824d11da 0x1d1a105c087128e 0x82e043820b0f32 0x251c3a988b712ed)))))) (q (q (q (q (q (w 0x8da043c20b010e 0x229c04382530c6a 0x82e3a489490dc6 0x8be4a3822f0ea5) (w 0x1614116838d065d 0x16244a387010b36 0x1d6401c844f091a 0x23d437188a7010e)) (q (w 0x1d2412989490db2 0x19d43a1420b8416 0x1d2c26d84e707be 0x2e1c37188a7128e) (w 0x252436c888904a6 0x82c04387590e92 0xf7a116c747045e 0x8b423185b1065a))) (q (q (w 0x12344a3874b0416 0x2e1c47a8039089e 0x1b64444822f04a6 0x1d643a487471292) (w 0xe34103420b810e 0x251c3a5815508c6 0x23d401c844f091a 0x1b644448253170e)) (q (w 0x21c3ac87491292 0x8ce368832e845b 0x251c11685a30756 0x229c36b8039091a) (w 0x2d2430188f50dc6 0x21c3ac888917f6 0x1c043a589490db2 0x212116c74904a6)))) (q (q (q (w 0x16c411884db08fa 0x1af411689dd125e 0x2fec1a984230c9a 0x94c5c3820b1692) (w 0x1ad44538889045e 0x252436b86e30db2 0x16243a4874b0e8e 0x1d6401c844f091a)) (q (w 0xf43a94085810e 0x2442042c085128e 0x27dc21b420b8172 0x13d44f4422d8bbe) (w 0x2fb43a1430d8b6e 0x1d242ef830d0ebe 0x21401c80870eb2 0x1a646a58462861b))) (q (q (w 0x1b640b883e311ea 0x137c4a488d105ee 0x1d2c380830d0eba 0x113c2468749128e) (w 0x21404387590072 0xed418383b10792 0xc1e3aa839f0736 0x13342748dc10ebd)) (q (w 0x1d7404280870eb2 0x214043875909be 0xf8412b8b54861b 0xb0410386770d32) (w 0x320c23f42c1865a 0x55416082e70eaa 0x1ad447a888908c6 0x1d2c4a486d70db2))))) (q (q (q (q (w 0x12342c48749128e 0x21c3ac8039089e 0xf24183830d010a 0xb0612b871482ab) (w 0xc34183cd770e85 0x2224160875f0bda 0x251c4a486d911ea 0x21c3ac80390e92)) (q (w 0xe2186c155010a 0x252436c88f5060e 0xcb60438759010a 0x1c042ff82710e8d) (w 0x1d742ec85b90072 0x251c19684cd09be 0x1b6444482c10ebe 0x2140aa830d1292))) (q (q (w 0x5563a480870eb2 0x22245d488bf0ebd 0x5543b089490db2 0x251c2ff87470ea6) (w 0xe43a480850e02 0xc3606a80870eb2 0xe46ff84cd060d 0x251c18685ed11ea)) (q (w 0x1b644448ba90ebe 0x5543b080851292 0xc1e3a480870eb2 0x235c3ae84cd06c1) (w 0x1d4c18387470916 0x2ea43af8039128e 0x2144a486d91112 0x21c3ac81550ec2)))) (q (q (q (w 0x10a01cc30d0e92 0x29d43a3404380de 0x21e554899e810b 0x2e2c4a38c550ea5) (w 0x93412e8747047a 0x143c27d875082ab 0xde439d8009132a 0x6b2183c9470ea6)) (q (w 0x21401c430d84ce 0x1d0c2b48266810b 0x21401c87dd0eba 0x1c64a5803900e2) (w 0x1d4c18381ad162d 0x228c63e4085928e 0xec43ae84af08de 0x1a14266830789c6))) (q (q (w 0x1d1c042825d126e 0x252436c88890e96 0x1d844a589470ea6 0x1a12042c8c100e2) (w 0x24dc2668267060e 0x1c43b08085049a 0x1b6444480390e96 0x252c4a387531292)) (q (w 0x21625a878680e3 0x138c3ae839f0e9a 0xe449b875504ce 0x1d4c4a486d91112) (w 0x1d32183c24d128e 0x8b41cf82a30f0a 0x8b601c85e30792 0x24bc151c89f0e85))))))))) (q (q (q (q (q (q (q (q (w 0x1334271875d045a 0x22243a386e3114e 0x1d5412689490db2 0x8b64a583070ec2) (w 0x8b42d585810545 0x1b6444486e3114e 0x99c3a3824d1292 0xe414b88a10072)) (q (w 0xa8e50e8038845b 0xa8c3b08085086d 0x8b43a986d91112 0x2524271875d02aa) (w 0x28743b04085928e 0x8b401c8155126e 0x252436c8889010a 0x1544290831282ab))) (q (q (w 0x1d74249874303fe 0x187401c808502aa 0x1c44a589490dbe 0x8b44244085845a) (w 0x2220aac0710a8a 0x554044c7610b2e 0x1bd401c82970e02 0x252436f861d0dae)) (q (w 0x1c42498085127a 0x5542f1808882ab 0x1bd401c82970e02 0x252436f861d0dae) (w 0x124c042893d1296 0xc34100407180e2 0x2144a387530072 0xe2038c071099a)))) (q (q (q (w 0x1a5c15f4085822a 0x252c11680848113 0xb44038c0710eba 0x5562f48660810b) (w 0x1d7c27c81d70071 0xe640aa41d780e2 0x1c43af84f90072 0x66a0aac9470ea6)) (q (w 0x1d0c249815903fe 0x1d3416489ad193e 0x13e40eb875d02aa 0x1d4c4a486e30c7a) (w 0x214038875f128e 0x16fc28587bc810b 0x1d7c1ac803904d6 0x251c3a9808500e2))) (q (q (w 0x2165ae803880e3 0x146c3aa858b1421 0x12344a486d70d6a 0x1c43ac80850a66) (w 0x16ec27a8c94810b 0x179c4a387530b72 0x1d7a0aac0390ebe 0x93413582671202)) (q (w 0x252436c88890072 0x2143b080710eb2 0x54c0128188810b 0x278c3a3823b047a) (w 0x1b6444486e3114e 0x55403887591292 0x335c06a4155810a 0x21408a82a50326))))) (q (q (q (q (w 0x2fc401c81550436 0x29c43054085810a 0x160c52740d58bd6 0x339435687e70b4a) (w 0x23d44a3875309b6 0x1d7424e89490db2 0x18d43a18759010a 0x1d0c478822f00e2)) (q (w 0x1d744a486e30c7a 0x5560388759010a 0x1b8c31e88f10e85 0x1d64042875d1292) (w 0x1d1c01c808700e2 0xe64a3875302aa 0x1c625284f11021 0x21618888c90f99))) (q (q (w 0x13d41ab8cc90f99 0x1c3443d8c6b07e6 0x34c0b385950dc6 0x130c01c80850f6a) (w 0x21663f8741094a 0x278c01c84810f99 0x229c444860914b2 0x213c40a86e30db2)) (q (w 0xd8a042c4a5010a 0x7bc2ac819d0102 0x4541528689109a 0x93415c81470846) (w 0xf4c1ec83cf0072 0x2a0c304840d08d6 0x1f8c0b284e909ae 0x1b6447a86e30c7a)))) (q (q (q (w 0x1d02043c6df0c3a 0x21c1d183a914fa 0x21e4278815094a 0x21c4218a5b13dd) (w 0x5565d68038810f 0x9ec4dd8ad70071 0xc446bf419b8072 0x75e1428038833b)) (q (w 0x2092116c3f71341 0x9e43bf808713b2 0x51e0a38038845f 0x8bc4658121136d) (w 0x1c442641218f9a 0x314441280870986 0x67409087cd0efe 0x54c0c4422f9086))) (q (q (w 0x1dfc4be808684f7 0x21e0ce81210f9a 0x35fc04389871049 0x21e0ce87cd04fa) (w 0x213c40a826109d5 0x4841178039010e 0x1dfc42184a5033a 0x4864f28038810f)) (q (w 0x1f3203fc07f010d 0x2f4203fc07f033a 0x1a6c3a0408787ba 0xf6c412419d98fe) (w 0xc2c1e484bd033a 0xa7408580870cea 0x210c302830919e6 0xc0c5a3860d139e)))))) (q (q (q (q (q (w 0x1f8c38f88a71582 0x21ec67086d91112 0x1ed412f88150dc6 0x12f40ce422f80fe) (w 0x3a4412830b0dee 0x2b041e483db07ba 0x1c7c40a86e3114e 0x1fc3da825f0fc6)) (q (w 0x109c24d858e833b 0x16b40ac81630afe 0xa6c150819d03b6 0x210c069822f03ea) (w 0x21ec36b86b5139e 0x22245a386e3114e 0x1ed412f88150db2 0x11e20cec84d00fe))) (q (q (w 0x1fc3da81db02c6 0x1b6444486e3114e 0x1f3463f8741102a 0xf5c002422f833a) (w 0x1d040ce87cd045e 0x2224179884d18fe 0x97c37186d9114e 0x1ed43f1871f102a)) (q (w 0x58c272419d80fe 0x8b45e7422f83fe 0x1cc423086c513aa 0x1b8c31e887b1bca) (w 0x1ed406984a90b2a 0xa160ce884f00fe 0x213c00186e50bd1 0x1b8c31e8731033a)))) (q (q (q (w 0x1ed406984a90b2a 0x1b1441e400380fe 0xc3e682850e62 0x1b8c31e819d109e) (w 0x1ed406984a90b2a 0x27ec110400380fe 0x20943a0845512e2 0x1b1426680a90146)) (q (w 0x1c40b48b3d046e 0x67442780031086 0x1b6447a86e3114e 0x1ed406984a90b2a) (w 0xeb40bf400380fe 0x133426783b1179e 0x8d42c186ab08ca 0x12a43f1871f02d2))) (q (q (w 0x1c603f87b50146 0x1c442189811499 0x20f40d680090016 0x96c3e689710e82) (w 0x23d4001824d04a2 0x165437186d9114e 0x1fc3da80d30952 0x2092001c19d109e)) (q (w 0x1fdc1d184ff19f6 0x1294256861f1086 0x1ed40b380d30b2a 0x12bc451407180fe) (w 0x33ec1d587f682ff 0x213427f83a3104a 0x8860ce884f0006 0x8dc3fb81591889))))) (q (q (q (q (w 0xfcc41280a9074e 0x13fc2dc824d0442 0x1fc3da816705aa 0x213403886e3114e) (w 0x8860ce884f0006 0x1b1411b80851335 0x1fc3da8169049a 0x213c03886e3114e)) (q (w 0x2140d94285833a 0x4dc3e681cb104a 0x8844218169050a 0x1d0403886e3114e) (w 0xc4268c7f02ce 0x1fc3da819d109e 0x97c328868c8007 0x10b4049844480e3))) (q (q (w 0x7c41b8379008e 0x342a00fc3f5071e 0x7c4218047894a 0xfd41c780c9056a) (w 0x26c36c88f505b6 0x205437188a7145a 0x4fc03f87b50882 0x2ac3e1884c803f)) (q (w 0x11043f1871f02be 0x1b8c453807f0f6a 0x21640a86d91112 0xe44268a390bed) (w 0x15a421789828127 0x209400f80930a8a 0x31fc3a0813f010a 0x1fc3da80390b42)))) (q (q (q (w 0x18f439880ee803f 0x213425485950dc6 0x1f3400f884f0986 0xe403f87b501a6) (w 0x7ec4a6401f8006 0x21437189ae810b 0xe4261884d01a6 0x2134254807f0f6a)) (q (w 0xc00f80390986 0x3be61c89ae8127 0x1fc3da8569109d 0x12b467d87f6833b) (w 0x210c2d5800f099a 0x34cc4f18581044e 0x229c31e8889104a 0x1b8c36c815f10f6))) (q (q (w 0x213c0ce884d102a 0x1c7c12781fb0126 0x1ed400f80030fc6 0x33ec418409380fe) (w 0x231a0cec84d0a06 0xe4059814107ea 0x16463b890c8367 0x2cc13988df0012)) (q (w 0x6743fb83a7104a 0x18920cec039109a 0x89c11484e70cc6 0x8dc11884650032) (w 0x1a542528b6b170e 0x22240ce884302d2 0x1b8c36c88a711ea 0x130c42788ab102a))))))) (q (q (q (q (q (q (w 0xe43f1871f109a 0x33403f87b5052e 0x8862c78294833b 0xa5c0ce89190315) (w 0xe403f87b5003e 0xe20c5c0930006 0x253c4554285915e 0xa7614b807f0f6a)) (q (w 0x76442780ab1049 0x1ed43f1871f11e6 0x6060c0854500fe 0xa2c30989fb0a9d) (w 0x2cc0c0828483b3 0x76442780ab104a 0x1b8c36c88a71112 0x34c3f1871f135e))) (q (q (w 0x67403f87b5052e 0x2aa03fc039053a 0x1fc42140ab9112 0x7c00180930316) (w 0xfd401c40039afe 0xe001877e803f 0x93c12d80f30071 0x24e13f803880ff)) (q (w 0x21da059c0b30071 0x1fd2079c039027e 0x20ec2dd41818e0a 0x62e1408973045a) (w 0xe20cec8f7115d 0x50401c422d98a6 0xf9c6ab85b88283 0x2a44b3427f8b76)))) (q (q (q (w 0xa7625287668517 0x31a151c3a70f01 0xafe1be82b985c2 0xa168c4590006) (w 0x1de400142d58eb6 0xbc6178800285e7 0xbca183c36f0db5 0x16bc221430d8bca)) (q (w 0xc342e0897b150a 0x123424485e508a6 0x1dec251876b06de 0x104180430d893a) (w 0x8fc0c881891722 0x203418043118172 0xc443b28565056a 0x10cc3b983a10e46))) (q (q (w 0x1dac1b7848908b2 0x123424e877b0946 0xa180c30d0efa 0x1dec180830d955a) (w 0x1d9a180c49d091a 0xde439d431384ca 0xe7c3b9432d8592 0x49426043598ed6)) (q (w 0x15fc103846286c3 0x31e42d583dd02e2 0x2d5447a84e90582 0x1dea0b8c889168e) (w 0x1ddc422896f05ee 0x162c2ca86d902e2 0x93438187690ee6 0x9b44de8d750ee2))))) (q (q (q (q (w 0xe3617382710efa 0xd620b8c1710db1 0x22cc47c438d871a 0xe3424483010eee) (w 0x35d43b8835904da 0x10c38c438d99fe 0xc4e1c683128087 0x8ec01280091ab6)) (q (w 0xe21c6c313047a 0xf43b240bf817e 0xed608787668733 0xb4a1e7c50f1519) (w 0x22b43e4405b80b6 0x2c643be42d383f6 0x38c1a743d38f66 0xf7e1f4860e869f))) (q (q (w 0xf863ce8c3f0f95 0xbf62f28a5f05f9 0xf8e246849b0eed 0x32243b584a30eed) (w 0x46608c844887ef 0x27c2206c3a90a7d 0x179427a866105c2 0x122211c0df0006)) (q (w 0x198421187bf0d02 0x37c00185e509ea 0xda425c85428847 0x179421183210a0a) (w 0xb1a1b4c0df05fa 0x28c241442385a2 0x108c3df87a70092 0x1b14219c2770072)))) (q (q (q (w 0x14142de8661058e 0xbf42f2832112f6 0xb1a21ac0df0006 0x1b1406f80030866) (w 0x179417e86610b72 0x361a219c43509ea 0xb8454484358bca 0xc17e8545012a)) (q (w 0x10ce21985e501be 0xfcc4fb8d8b0885 0x17941b4836f0866 0x13fc21a436981be) (w 0x73c206443386d2 0xc4ac83f30f7e 0x2d5a0e7c5e501be 0x1dc4206c61b0dc6))) (q (q (w 0x1b428987110faa 0xe41268433039e 0x13fc1fd83f30b72 0xbf42f2836912b2) (w 0x27fc0e7c0df0006 0xda406f842286d3 0x224c3b8436985fa 0x37c00181cf06d2)) (q (w 0x64c08841cf85fa 0x34ec33081ce8223 0x79c0a541cf8bca 0x12416887be85fb) (w 0x73c1f38959058e 0xde406f80030bca 0x9dc01c40df839e 0xb461d488b084ef)))))) (q (q (q (q (q (w 0x37e0e7837901be 0x25121b4cc2318b1 0x73c1f380df0bca 0x108e3668038839f) (w 0xa219ca4b0005 0x4ec16544359742 0x182c06a8a45036a 0x8020dac21b04ce)) (q (w 0xb343134201865a 0x97c6dc893e8597 0x33436942cd8146 0x1b0451187f2886f) (w 0x1fac1cd8a7d0192 0x229c21b872d0ed6 0x12220c93f0dc6 0x110463087eb0736))) (q (q (w 0x114e3ab8cac8883 0x126c232c2e301ae 0x11f62448c611912 0x2ad223fcc670e31) (w 0x2a843d044818952 0x1ea2241c0270592 0x31140f089fb1166 0xa5c2448b1b039e)) (q (w 0x12a441684ad0fd6 0xc24d84a51052 0xfb61f6803883c3 0x20bc4458ccd083d) (w 0x1fac416882903c2 0x12a425284ad0912 0x96401c41e18006 0xf241fa89dd083f)))) (q (q (q (w 0x1b412b87c68917 0x126c14b86b70f2e 0x73c3fa44998952 0x133e2568c610987) (w 0xa5c66688450c51 0x11962328c6089cb 0x126c254848909ca 0xe40ce87a089cb)) (q (w 0x5b43d2810904a6 0x1adc24c83a900da 0x12b414b85a109ca 0xd3c01c419d8006) (w 0xa5c1ca86b6869f 0x13966ec89ac8933 0x1e8406b89fb0379 0x139417187f5099e))) (q (q (w 0x126c25682970912 0xc0f0819d0932 0x1e5424185ce89cb 0x211424d84ad0fea) (w 0x126424d84e50456 0x120e00181e1033a 0x212c37587ab1959 0x67424c84830fe6)) (q (w 0x12a424d84ad0912 0x73a0cec1e10006 0x126641f84838736 0x1ce4199812900d5) (w 0xc440c385ab13ba 0x1b6443d88891a2a 0x1f6c38b82c70dc6 0x422272c2570b2e))))) (q (q (q (q (w 0xf427287fd0622 0x20fc1b78003058e 0x126624c88410736 0x171420888050889) (w 0x27745a381090956 0x1bf43fe848b0b56 0xe430d86e30de6 0x1f6c38b85870b26)) (q (w 0xc16382530b2e 0x33ca272c83f06de 0x21bc22286690236 0xc2c1b587fb0822) (w 0x16ac4ee8b470666 0x1bcc37e848b030e 0x94c2cb85870c36 0x318c40441878876))) (q (q (w 0x61c275c03907ea 0x20fc163836f09ca 0x1eb400187db0e2e 0x210224cc39b0932) (w 0x1fbc41f84990906 0x129425481e1033a 0x67624484ad0936 0x20a20f0c3ef0071)) (q (w 0x120e25283ef8736 0x22e43fe834d0e71 0x86c13089dd0dde 0x841e483e513a2) (w 0x17ac0ad89f70072 0x73c420836f0c46 0x30f20adc003107e 0x1f14241815b10f2)))) (q (q (q (w 0x12b40ce84890fde 0x56e25484a50936 0xd362548a470f2d 0x1fa2241c4f30641) (w 0x60c40444998746 0x12b41a684990936 0x300c01c434d82b6 0x2a3428d83668933)) (q (w 0x1bd420883bd0b8a 0xf244ee86e90042 0x208c2cb836f0b0e 0x188c12f844d039e) (w 0x208c2f5836f0ca6 0x17ac3034367839e 0x1e9c1b384e58072 0x28121b3c7e91042))) (q (q (w 0x209a282c1cf000e 0x110439645138bd6 0x29c2220c0030ffa 0x140c3e1856f0a6a) (w 0x1fd4220815f0436 0x1414289870b0f9e 0xd9c0ce85eb039e 0x12a40ad834d18f6)) (q (w 0x122400184ad0936 0xf6c12f8c1c8883 0x1d8c4a245058152 0x2732289c5e904d6) (w 0xd3463d83670882 0x12b424d84a902b6 0xaca220c4890006 0x194c2808a3d066a)))))))) (q (q (q (q (q (q (q (w 0x46219ac5eb06de 0x250c2f5836f0c46 0x1054393411987be 0x22e42e287fd0822) (w 0x277437486ef0dea 0x46401c83db04c2 0x15b410d82170a36 0x1ecc2cb83350f0a)) (q (w 0xdbc2f581cf0ca6 0xd9c22087a10f62 0x12b4244834d18f6 0xc2c384a90936) (w 0x4660ce8a0702b6 0x120219acced0f91 0x12240ad8119199a 0x1ebc12e88a4869b))) (q (q (w 0xd3423e4367884e 0x228c229434d8232 0x56c232811887bf 0x2022220c4890936) (w 0x1cf40a6845388fe 0x1e1c37788b90ffa 0x33343d8878304ba 0x1104493884506f2)) (q (w 0x56c08c8335069a 0x674256849b0952 0x212a1a6c4890006 0xde4131c94104c6) (w 0xddc3294441924e 0x13fc0de82cf0a5e 0x1fd426785e70f2a 0xcd41a6844118c2)))) (q (q (q (w 0x1294254815b0232 0x67424484ad0936 0x11bc2978dca8233 0x67627d899482b7) (w 0x2219acb5b0071 0xb9417d434d99de 0x11060c88b9085f7 0x10aa134c2690071)) (q (w 0x41401c44658192 0xdde1bb856c820b 0x7ac12583c701c1 0x28c37b40e18192) (w 0x67e015819e88fb 0x280223fc1691815 0x222404e802d131e 0x1b6407c86b5114e))) (q (q (w 0x16542c086d70dc6 0x34c246844f00ee 0x77c294407784a6 0x21ac2528c0a813b) (w 0xc320efc25301a6 0x1de03b81df0b2e 0x1dc07387130149 0x1de1d683af0742)) (q (w 0x17140f783070005 0x123404e83b30542 0x1afc107830b01a2 0x8dc118832f125e) (w 0x23d44448691131e 0x1b6437a887b114e 0x139c12986d70dc6 0x18a4389847f09aa))))) (q (q (q (q (w 0xa5c115807709b6 0xeb41d083af086e 0xa03bc3a901a6 0xdbc18385711586) (w 0x16542528772813b 0x1de06983a100ee 0x1de03b83a10fad 0x12d44a887570641)) (q (w 0xa052c3790592 0x2a6c42840d18bbe 0x4220efc5df0f0a 0x177c00182d11316) (w 0x1e9c13687970e8a 0xc1e4668822841f 0x76449a83731299 0x1654371861b0072))) (q (q (w 0x1c4414b83070f4e 0x46441185870faa 0x1740bd41d98b82 0x24c401b89fb0bda) (w 0x24cc1d78993152a 0xa5c49a80e70412 0x229c36f80491046 0x5a436c88f50c7a)) (q (w 0x1b8c30d8039103a 0x170408c85870b2a 0x1e9c0ec87110faa 0xc94194846a80bb) (w 0x7641d68048860f 0x208c465805c864b 0xc943498a9f1246 0x76440e805d04e2)))) (q (q (q (w 0x6c4265405d9046 0x17602e877083b3 0xc9601c8273122d 0x23fc148811b0a3e) (w 0x16b41e48d530536 0x123c271887b1112 0x165443586e30db2 0x17bc3a282530fa2)) (q (w 0x1f5438882970a8a 0x165c2d085870b82 0x192c3b8432980ba 0xc942c3891e86e7) (w 0x1b6444485ad0792 0x165447f811b0b2e 0x1dc2192c05d0b0e 0xc942ca86e3129a))) (q (q (w 0xd82192c5870212 0x2eb426c8039168e 0xa4419287a7119e 0x424388829b11fe) (w 0x1b8c43d87d5091e 0x1b6444485ad0666 0x1742cb886b0b2a 0x7ec3b843258b0e)) (q (w 0xece13988e686c3 0xe41eb8373041d 0xf2419283610766 0x21ec45388890b5a) (w 0x1c442ca86e30db2 0x1742cb85870faa 0x1dc2192c1090652 0xc962e083250232)))))) (q (q (q (q (q (w 0xca61298bdb0f4d 0x17bc2a285f1041d 0x1742d085c10e8a 0x29ac01c4361852e) (w 0x16b419983610ce2 0x21ac43d8889099a 0x46437186d9091e 0x1d142f787710ffa)) (q (w 0x1f5438882970f4e 0x165c2d085870b82 0xd8602e8329064a 0x367408f84ef110d) (w 0x123c43d88a70252 0x17043fe81190dc6 0xc941b087710b0e 0x1c443ea805d0652))) (q (q (w 0x161c12b87748233 0x83c02e8119103a 0x1d142f885ef0a8a 0x46440e804900ee) (w 0xa5c2e0805d0b42 0x199c4448c568093 0xd202ec8b511fe 0x208c1398939107a)) (q (w 0x12400181690a56 0x26943d341198a8a 0x1dc440e8119023f 0x8dc37382308233) (w 0x328401a89388253 0x165437188a70252 0x2406981690016 0x4643f888df023e)))) (q (q (q (w 0x1f54388829701c6 0x207416880490006 0x73a01ac771187a 0x208c19781198756) (w 0x1b6451988a711ea 0x5a412885950dc6 0x47e3ea871101a6 0x2d1c5c38bfb00a5)) (q (w 0x1bcc2cf859480a7 0x246c2ef420f8dc6 0xe408f83258e8a 0x20740248003006a) (w 0x265a01ac771187a 0x12443d3811f84da 0x207416887331046 0xa5c01a87970ee2))) (q (q (w 0xd862d0856a85a3 0x34c1b9c65b135d 0xb4410483610f4e 0x1dc401a8797103a) (w 0xb464368038806b 0x208c2ed85251a4e 0x34c40187a70e8a 0x13c44d785790af6)) (q (w 0x12400187d30cd2 0xd440e8203093a 0x93c14c859486c3 0x1dc214cc49d01a6) (w 0x299c3a2436186c2 0xc0e785df1046 0x1e5c01a881d0092 0x1764411447f86c2))))) (q (q (q (q (w 0x11fc2ff8a610e8a 0x1e5c02480030e22 0xd43b8816506c2 0x12416a447f903a) (w 0x95c3f2832485ab 0x30f423f82d51046 0x12400183610f2e 0x199a01ac035103a)) (q (w 0xa16acde500e2 0x253437143258ba2 0x82425380d30b2a 0x1b74430846e86c3) (w 0x175c28d8551099a 0x1a1c25883c3078e 0x1b7c30e84a90412 0xd40698771135e))) (q (q (w 0xf3a23fc0490006 0x22dc25886dd12a6 0x1b8c31e847f0e62 0xd43b889af0952) (w 0x228a1e7c0d30d0e 0xf3c3cb86870962 0xf0c15b447f806a 0x1a1c52a847f151a)) (q (w 0xc01a83cf0f2e 0x12a41e042b78092 0x9bc01c43c183f6 0x1e9c42c89fc84df) (w 0x207a15bc035056e 0x24287805b0122 0x71c41c87ed151a 0x237c51088df04e6)))) (q (q (q (w 0x208c17b88ce80b7 0x1d142ef85db0f2e 0xc3ea87110f4e 0x24615b80350092) (w 0xe446f8cc500b5 0x1f5438882f700e2 0x165436c8091006a 0x16e15b85890936)) (q (w 0x2441fc80850765 0x162424d85950dc6 0x174c2128a8d056e 0x16c3cb85df12b6) (w 0x1fa20e3c0490006 0xc2c26c839f03be 0xe45a38ac10606 0x2a341918501038e))) (q (q (w 0x20644ad85d3084a 0x222402d87970bbe 0x165437186d9114e 0xd43ea87110652) (w 0xadc24d80910b12 0x289202dc0490006 0x282c2e885d30e9e 0x9cc01c40918bb6)) (q (w 0x208c02d8010838f 0x12400180350122 0x2862008c2b70ee2 0x90c60184030bfa) (w 0x93c41180390f4e 0xd4126832904aa 0x227c113800e80b7 0x49c43d88a70c7a))))))) (q (q (q (q (q (q (w 0x1e9c2ca88ff0dc6 0x442c487d50e22 0x3e0fd82b70936 0x1ccc0078bad01c1) (w 0x1dc4008805b0d4a 0x9b402a400f856e 0x42c14a405b9356 0x19d42d881f5010e)) (q (w 0xf5c0938d910ce6 0x21e5a4841905aa 0x208a048c27317e1 0x229c3068889010e) (w 0x1b6412886c510f6 0x165401c80550dc6 0x3c02d87a70122 0x1f5438887710936))) (q (q (w 0x162401a80490006 0x23fa007c011056e 0x462c4849b03f6 0x3a01ac5d30005) (w 0x20f452e40498746 0x16e18c875680ab 0x1a72043c1b90495 0xda2048c0a7013e)) (q (w 0x28545e6800900b2 0x94401c824f11be 0x1ffc03c409f84a6 0x27c41e841c814f) (w 0x94450a824d06fa 0x20e204fc253049e 0x3861288039049e 0xce40e4833d0051)))) (q (q (q (w 0x2384121803f1b3e 0x331400480590fda 0x384014c03911be 0x94c127824d013e) (w 0xe4646803f84a2 0x37432e409f84a2 0xe401f824f013e 0xe4127883904a2)) (q (w 0x176c001403f84a2 0x3861fe89a0813f 0x3840dcc83d0641 0x20a20efc3790d8a) (w 0xde446c824f8742 0x94e03b882e84a3 0x20a2128c3a104a2 0x94410083a104a6))) (q (q (w 0x23641004251886e 0x77c007420186f2 0x3c12882538752 0x37c41742518752) (w 0xe84128820301ce 0x94603b8297075a 0xe840b78253105d 0x28c01f82511216)) (q (w 0x1aa2128c0770246 0x93a129cbaf0406 0x1ffc09a425184a2 0x9cc46f800912d2) (w 0xea400783ad07ea 0x1dda128c2510072 0xe84417427386c2 0x39c1d680df056f))))) (q (q (q (q (w 0x94412780770532 0x26c5884077852e 0x37e1bc83f30ede 0x37c15b85690ee5) (w 0x10dc05280e70402 0x3c01f83ad0742 0xa03bc0770752 0x22dc21340df884a)) (q (w 0xe405e88ae81cf 0xe41fa838e8403 0x4d609a803884a3 0x28f2055c6510155) (w 0xb5627e82870a22 0x25ea15ec2bd06a1 0xc0e2dd85b909fa 0x132a191c1cf0f2d))) (q (q (w 0x107c2d8432989f2 0x1efa1a8c3c907ea 0x1b40074361801e 0xb86170800e80db) (w 0x98a1b4c28108ed 0xfc0e1426388b2 0xf0e0e785128767 0x24721e7c03f1719)) (q (w 0x9b44c543f58b12 0x100e12e87e484db 0x267220ec5970b8d 0x137c1e2441f8436) (w 0x10960bc8928878b 0x1bc223bc4a10e41 0x1294180447f8942 0x81e15782068603)))) (q (q (q (w 0x23b2117c25b045d 0x125c4f041f183e2 0x62e2f4818a8903 0x2202247c2551259) (w 0x16341ae449180ee 0x11462c3845086bb 0x2721a5c4a90695 0x5a4527409d8966)) (q (w 0x129e2ee8002892f 0xa277c5d90005 0x14cc00145138bc2 0x147e29880028a3b) (w 0xa294c5370005 0x14e4001452b8a7a 0x14c62f180028a5b 0xa214c4290005))) (q (q (w 0x175c00145338baa 0x10b62e0842c8007 0x17ba29bc5c10a81 0x170421745398b82) (w 0x14f62e085f2885f 0xe206dc0db0071 0x37401c40f781ee 0xffe1ff803881bb)) (q (w 0xe202fc05f0071 0xa0c01c40b18162 0xa2614480388507 0xe2200c4010071) (w 0x4f401c413f827e 0x50e0a18038827b 0xe205dc0bb0071 0x2bc01c40bd817a)))))) (q (q (q (q (q (w 0x16602c8038815f 0xe202bc0570071 0x4c401c41338266 0xfa61f480388263) (w 0xe21fcc3f90071 0x51401c43fb87f6 0x3fe07f8038828b 0xe2081c1030071)) (q (w 0x40401c40fd81fa 0x18607180608073 0x101a080c0e30815 0x38c0a8440781c6) (w 0x38e071828c82a3 0x22146c51b0a65 0x2ec004440b815e 0x26602b80988177))) (q (q (w 0x3621cbc3970f81 0x202429fc041015e 0x150e06e80fe8a83 0x355a2a7c51b0649) (w 0x88c122455586f2 0xf2440d801e8447 0x15b60e381ac8ad7 0x277a128c0b304a1)) (q (w 0x14841924585817a 0x2f400445938a36 0x167e29683248b37 0x168e25480d319a5) (w 0x1ee4350839506c1 0x5640b4839f0f8a 0x11822d1c7c10b46 0x31f452885a5832a)))) (q (q (q (w 0xfcc1c783790eda 0xfcc6ab83548b57 0x170626283248b5f 0x16ac3e282ef0b5d) (w 0x168c04d80d306f2 0x12140d745ab86fa 0x259400488b708e2 0x9441bc8ccb18fa)) (q (w 0x1b643e28071003e 0x1f2c2b489af0386 0x34c3db87090b56 0x1f2c038810e8387) (w 0x165436c87b70e12 0x16da2d5c0d30952 0x31f427c8a510b4a 0x30b22d2c379071e))) (q (q (w 0x16945e084f9135a 0x70c2d585a30136 0x5a44c6832e8b4b 0xdf438485a50f8a) (w 0x1b6447a86e3114e 0x70c06984a90b2a 0xcbe39884608387 0x1b621c9c1c30725)) (q (w 0x2ae06989af0156 0x15b402cc0590011 0xcbc3e288990b4b 0x18f447a8277020a) (w 0x165437186d9114e 0x1f2c1fd84a901a6 0x2a41c981410156 0x168c04d81c306c2))))) (q (q (q (q (w 0x73a0e1c7b70e12 0xbca197c7c905ea 0x1f2c3e484a516fa 0x2945034393865e) (w 0xbc45be84ad0f72 0xbd43e4832f0f96 0x1f1428084f31492 0x13340e187c90726)) (q (w 0x12941dc893e8a03 0x147406d842c8773 0xc5c19b844901fa 0xdfc01382d70682) (w 0x12bc0a087af08de 0x1c1be82370136 0x229c3e4878105ce 0x43c28084c90dc6))) (q (q (w 0x280c0e1832f0f96 0x9e0e187c90a02 0xde463e82e301ad 0x9c1b0825119f6) (w 0x43c28087c9095e 0x412013c1c3065e 0x27dc2748249038e 0x2cc128801f0726)) (q (w 0x43c0a087cb0f92 0x9c3e281c3065e 0x9c1518360804f 0xcbc3e587c9021e) (w 0xee417940278386 0x109a07ec7090f6e 0xd845aa899514ca 0x16b41ee83db0616)))) (q (q (q (w 0x229c4448ac1168e 0x1edc38486e30db2 0x3f43e282f30b2e 0x1f2c3e48501004e) (w 0x1ee2087c1c3065e 0x16542568a0719f6 0x9c07e87c5021e 0x1f2c3e480d30a02)) (q (w 0x2922013c1c3065e 0x12bc02d837902fe 0xee43e280fd940e 0x43e3e487b70e12) (w 0xe40e2c1c5048d 0x3f43e442a381b6 0xe1443440fd8386 0x222411b8b6b0b5a))) (q (q (w 0x1b8c36c88a711ea 0x1f1425281690b2a 0x1edc384810f01fa 0x3442cb80cd01a6) (w 0xcbc3e580270f92 0x1ca2013c2f50386 0x43e01380fd9a0e 0x576371863d02b9)) (q (w 0x70e3718a2b0db1 0x269a16bc3a906c1 0x73c3e543178966 0xa0c2de432f8f92) (w 0xeb403d863e866f 0xdda03dc1cf0bce 0x13fc2578a1f0a5e 0x2cf20dec1cf037a)))))))))) (q (q (q (q (q (q (q (q (q (w 0x1ac21a0c5e712aa 0xdde3e587c504c2 0xdfe39f86b10e71 0x279c21e85290a65) (w 0xc821c9c5eb055a 0x1b2178c0d105e2 0x1a0470443b984aa 0x1462798050884f)) (q (w 0xc9221ec1cf0ef9 0x1464262844981a2 0x21c2264c1cf0686 0x13dc19044ff82de) (w 0xe9c41144c98992 0xef401a45018fea 0x9840b885948b47 0x1df43bb87670ed2))) (q (q (w 0x16be4d9859482e3 0x291c3d445cb84ae 0xd0c02884c88b9f 0x3a028c0d10b46) (w 0x168e08484c98752 0x1f022e8c25900d9 0xd841ca848305c2 0xe5400385ce8ba7)) (q (w 0x174c14b8483187a 0x22e449f83bf0686 0xf242cb85a90dde 0xdaa241c051099a) (w 0x39402784110776 0x358411b84bd0042 0x10ec28c8a710382 0x86c10b83e304be)))) (q (q (q (w 0x291c4e88c4b03de 0xd0c0e785450bd6 0x1ba437a83bf0b0e 0x1abc3798621114e) (w 0x1bbc45c893f0912 0x13341e485970b52 0x2941b7801f00a2 0x43c3b3404f8906)) (q (w 0x1da433f877681cb 0x1f6c30d410f8e06 0x13da0e0c4a50e2e 0x85e19087770602) (w 0x70612f80e50382 0x13dc1d083110c89 0x122425283211052 0xeec10b87668777))) (q (q (w 0x2941b781c11896 0x1bbc45c893f0de6 0xf8c26685970b52 0xefc1a180a5009e) (w 0x16a437788b9127e 0x14426683c90b2e 0xfda027c483003e 0x24fc027832109e6)) (q (w 0x165c2d486ef1172 0x1441a184cd0792 0x1abc59e404f877e 0xe7c417421790de) (w 0x13c0e787f50687 0x8422f872e8777 0xeec2f5836f029a 0xfde15b873e8777))))) (q (q (q (q (w 0xeee02781cf0776 0x2a7222fca051045 0x1f2c3be8587094a 0x98c16c88410776) (w 0x151402883bf009e 0xbc16d4051839e 0x98e0e78a04805f 0x1cfc16cc1cf056d)) (q (w 0x120e00283bb839e 0xef44a1842d0725 0x146630d86e28727 0x133e2c384cf1351) (w 0x21042d4c4a50ef9 0x174e12481048b9f 0x9b22eac24d1221 0x9bc11e426d959a))) (q (q (w 0x18f413683f68baf 0x173c3be85950dc6 0xb82136c5871082 0x93c08445cf917e) (w 0x141c29e45d98b9e 0x176e1d681088a0f 0x21d22eec26d0b9e 0x75c120838f0602)) (q (w 0x306c3bd4241817e 0x9044f58123091e 0x1b8c36c887b11ea 0x73c2ec85cf0212) (w 0x9c422a84cd07e6 0x12743bd424185c2 0x73c1208d290b2a 0x9b42c385d90bba)))) (q (q (q (w 0x9b605f823c8483 0xe7c41442718512 0x2c2c4ed448f8fde 0x14f20f4c0e103d2) (w 0x33fa2e7c5bb1a76 0x173c2df45d99a52 0x173e200837904ee 0x161c2ec85190ee5)) (q (w 0x173c1cd87d70e26 0x9041f789c9052e 0x141c0f4451985c2 0x258a283c6c506aa) (w 0x177618285cf86f2 0xdf42efca9f0ec9 0x4b6362812c8bc3 0x18a417087ad0bc2))) (q (q (w 0x6b22f0c297039e 0x28243bb45e38d8a 0x242f182990bcb 0xa5c03b864519de) (w 0x17b617081cf07e6 0x1b8c3bb843b17b1 0x80c14c85ed0b2a 0x191467780090bc6)) (q (w 0xfcc31485e100ee 0xb8414b8519039e 0x4b228cc2410b0e 0x9ce17087ef04e6) (w 0x29ec65682491001 0x2405b86d5071e 0xa5c03b864507e6 0x9cc14c85e305c2)))))) (q (q (q (q (q (w 0x9ce14b81cf0c52 0x16ea0f4c6c503d1 0x217413945e184ee 0x187424f85de84e7) (w 0x127e2c385950dbe 0x127c0f4853d0259 0x1e843d682e106fa 0xa5c31482730cbe)) (q (w 0x127e20085dc825b 0x1e822e9c5d304a1 0x1464139812d0232 0xaec0e141198482) (w 0x5a434a861b0252 0x1b8c4538077007e 0x161c2ca86d911ea 0x21043d985a90efa))) (q (q (w 0x90408c871d0fc2 0x41208cc2e106fa 0x1694082412d9ada 0xda400f81470483) (w 0xaee254877c84e7 0xc921b4c5310559 0xab228cc51d0a26 0x32fa10fc21f0a26)) (q (w 0x5240c88009016a 0x13c467340b58e32 0x13c603b862c8293 0x1cda2d2c51f0649) (w 0x17ac01045a987ca 0x122429d45dd829a 0x278c3f8453b8dde 0x1b6444486e3114e)))) (q (q (q (w 0x59c6fc80e48bbf 0x1f142ef87cb09ea 0x14bc5d481d889eb 0x1b644448c65099a) (w 0xd3600f834c83b3 0xdbc1a681870fe1 0x1ddc64487f90736 0x151438b87db0322)) (q (w 0x34c08c859505c2 0xe6c18087f08bbf 0x1dcc06985df0b2a 0x1dc32285df1a52) (w 0xa742ca45df81a6 0xa762ef87c501a6 0xd3464444f589ea 0x1ddc3258419010a))) (q (q (w 0xb84453887b0322 0x1fc43ed8717007e 0x1c5c3ed8ab900d6 0x19144ee833303b2) (w 0x46403b803f18ca 0x1b8c36c888909ea 0x1ae25e8545053a 0x2cc0a081c70481)) (q (w 0x1b424587770c36 0x2224371803f0892 0x1ce43ed87170db2 0x36c12241d980ee) (w 0x8b2170c1c7053b 0x16e42dd8c2109fa 0xcce058823c845b 0x3202cc0590209))))) (q (q (q (q (w 0x321a6c0b1017e 0x14742ba400d823e 0x122464483e306de 0x2e44fc411f81a2) (w 0x3601e800c8893 0x175a13dc53f04f5 0x9bc4c3434d869a 0x13d65c08242897b)) (q (w 0x1ce207fcb9b01fd 0x2aac2d2424f849e 0xfc41f28321107e 0xf043bb453f87de) (w 0x1c5c414858b0a7e 0x21041be800d0fb6 0xc4229fc3ef07e6 0xf8c5048c8906de))) (q (q (w 0x22e42ca84890eee 0x14fc2c389dd0dde 0xfbc1f98841049e 0x341a682550792) (w 0xc7c0a98b90869b 0xd3429fc0b9047e 0xd341d08738869b 0x21e4007434d9052)) (q (w 0xfec2dd400f869a 0x3c0ee87c4869b 0xaa41098a708baf 0x209c6444213854e) (w 0x268c35c45df8936 0xea4136881c8bc7 0x17b600787c514ea 0x5dc50489b51b5d)))) (q (q (q (w 0x8ec01280090eee 0xeb42f58531047a 0x17b400787c50bae 0x9e44da8b7c8477) (w 0x14c411d824d0bd6 0x3c3e285d7075a 0x175c1d685eb0bca 0x41211dc00f0f8a)) (q (w 0xaa21ffc3ff00be 0x175e2898a75027e 0xcca2f2c5131565 0x158c3e2433394ea) (w 0x2e41634563801e 0x8ee11d87390ac6 0x241a1aec35d0aad 0x1f1213ec27d094e))) (q (q (w 0x8ec420800f12fa 0xfec19b400d801a 0x335c0f382a6801f 0x79e5e1826b0552) (w 0x91a11dcb0b0641 0xe606e8039039a 0x283a0e6c9710e71 0x20fc3d687771412)) (q (w 0xeb40e64337801a 0x129c19b81e70bd2 0x8b20e6c1e70bce 0x7343e28119013e) (w 0x173a0f3c3050b42 0xc140f380490802 0xc820f3c1cd0f8a 0x28c42a8422d81be))))))) (q (q (q (q (q (q (w 0x1b1441e851b12f6 0x82436f861d064a 0x27c06989af1412 0x16840e687c50232) (w 0x343d681cf107e 0x1b1441943378eee 0xcdc0f480488aaf 0x37920f4c1cd0f8a)) (q (w 0x1ddc2b1c0d31ba2 0xcdc0f48167107e 0x1eb40e687c503ce 0x21437141e7801a) (w 0x34c4d78a0903d3 0x79c0e7883f0f5a 0x7360e687c5001a 0x79e1fd809f0bc1))) (q (q (w 0x7361f781cd0eed 0x41219bc0b30481 0x2cc2e945858b0a 0x71c02c45cf803e) (w 0xfa41fc81b88ba7 0x71c0d6840b0ba6 0x178603b87390282 0x214c151c2a30c91)) (q (w 0x210400687ad000e 0x1f140a38093039a 0x17be2cd85d28bdb 0x17c60a38093035a) (w 0x17b440e801f0f8a 0x178600687ad0bc2 0x3cc39c881d074a 0x4cc05343a58f8a)))) (q (q (q (w 0xfb40dc45ed8286 0xe941ff81ad0bde 0x6b42cd87c50126 0x17b41d287c50126) (w 0x9120d6c7c50126 0x7243c443a5838e 0xce43ff824300f2 0x3dc2028009067a)) (q (w 0x174c1d280dd01b6 0x1eb403b8739039a 0x71c2f081ad001a 0x1ce42b6840b0ada) (w 0x343d681ad00ee 0x71c1ff81b881ef 0x1ce407b80b306f2 0x343d681ad00ee))) (q (q (w 0x1e40e387fe81ef 0x3dc098c13d0262 0x1eb40d680770e72 0x9a415440f7801a) (w 0xc8209ec1470a62 0x111c0c680df0b4a 0xf0441f8aab035b 0x50443c881d003e)) (q (w 0x1c5c3e280770e72 0x343d680d30fb6 0x1ddc07b81cd1082 0x4da0dcc3ef027a) (w 0xce628981c984d2 0x7a606981e90b29 0x7a464483e309d5 0x1eb407b87c5058e))))) (q (q (q (q (w 0x72219ec777001a 0x15a441f81c98bd6 0x210400687ad0eee 0x68a1d2c0f7039a) (w 0x1b8c31e82691502 0x177c3f7893f0076 0xea440e801f13ee 0x20fc2f583a50e72)) (q (w 0x210419e81470ad2 0x10ec3bb81b9039a 0xfbc07b800d0f5a 0x167403886d881ef) (w 0x1eb428e81d880e3 0x68e0e68841001a 0x10a406f89131601 0xc9401a85290a3e))) (q (q (w 0x207417281b986de 0x1ce436c81a30a0a 0x1c4555883f00ee 0x1eb40e6884101ee) (w 0x123c38b87db001a 0x76621484148347 0x165408f821510a2 0x1ce4069848f0346)) (q (w 0x1c4555883f00ee 0x1eb40e6884101ee 0x68e38b87db001a 0x222468080e903b5) (w 0x23fc37186d9114e 0x7ec12f80d30b2a 0x13c17e844c81d3 0x47c1b7851d062e)))) (q (q (q (w 0x10ec0748c8907c6 0x1c441f8aab0346 0x1c5c3e280770e72 0x1eb40e688410fb6) (w 0x3a63bb80f7001a 0x12cc18b804f0225 0x14127411f86de 0x1ddc0748071107e)) (q (w 0x73442087db0e2e 0x3a607b800d0f5a 0x27420d1c52b0295 0xf241f289dd0a76) (w 0x34c4d4424f86de 0xbf453e87c485fb 0x3dc07487771912 0x1c5c3ed800d0f5a))) (q (q (w 0xcf421b8738867b 0x1c4002883e867b 0x1ddc64482fd0f8a 0x73442080f701d2) (w 0x1c5c3ed800d0f5a 0x194436c893e874b 0xcf41d2873908fa 0x343d687771912)) (q (w 0x225a19ec0e901ee 0x111409c814b10a2 0x61c25585c50822 0x122c5a3836f099a) (w 0x12245048c6513ba 0x1ce403886f30dfa 0x1dc206861b05fa 0x1f6c38b87c5058e)))))) (q (q (q (q (q (w 0x1eb407b825f01a6 0x21040748597001a 0xe4a0c3c33d039a 0x238c0d380210192) (w 0xdbc0c385eb052e 0x1ddc38b8071107e 0x1eb40e6884101ee 0xb1e19e87db001a)) (q (w 0x1b5c1e884ab1651 0x104449f8b7d059a 0x86c12784430bbe 0x17ac2cb825f01a6) (w 0x1c441f836f030e 0xea440e87db0e2e 0x3a43bb82c70e72 0x1eb40e6884101ee))) (q (q (w 0x177a166c33d001a 0x1b644ee893f0792 0x11f443786510dde 0x17ac1638739059a) (w 0x1ddc0c38071107e 0x3dc12f87db0e2e 0x734420800d0f5a 0x144c0cb400d81d2)) (q (w 0x361f7800c81d3 0x339435683c903e1 0x15ba07bc1690b42 0x12e4428851f09ee) (w 0x39421480df0642 0x7c0f88447031a 0x16843dc83a706c2 0x1d9c07b87c901a2)))) (q (q (q (w 0xd820c3c00d0282 0xdbc3c0844d003e 0x1f24068818705ce 0x1d9c0a0800d01ee) (w 0x1e746f88ac681ef 0x307c20440f781ee 0x37c2d28a48830f 0x1f24068818d088e)) (q (w 0x342e7824d030e 0x94415a801f0282 0x61c2e6879c832f 0x27da0c3c4e90ad2) (w 0x65c0c387c901a2 0xad423586af0dde 0xd8400f80b304a2 0x3dc2748961018e))) (q (q (w 0x5040068767094a 0x1ffc170807881ef 0xfe441e8a3c830f 0x3407b83b307d2) (w 0xa120cbc1410482 0x1e5c0e38197015e 0x10a405340af86fa 0x156402b835b088a)) (q (w 0x2a941e486cb020a 0x136c10484a50d5a 0x37c40c340a79be2 0x37c458e80a6839b) (w 0x5043cb80af0162 0x29e006837d01ee 0x24ba057c169070d 0x8c411b8047070a))))) (q (q (q (q (w 0x1b6445388f51112 0x34c01f85950dc6 0x2bc1c38285894a 0x234418640af801a) (w 0xdd410e8576858f 0x34418681cd0972 0x2bc00682c7099a 0x2bc0588df1163a)) (q (w 0x32e404c8078815f 0x10a442885730a52 0xdbc226802100a2 0x50405380d1015e) (w 0x29e0ba809981ee 0x166445388890cc5 0x21ac37186d907b2 0x5840b98ce70b5e))) (q (q (w 0x1e2c3b280d319ca 0x127438187690b42 0x147c2b940af9b06 0x37c1fc80510642) (w 0xdbc010844d0852 0x1a8c057402181a2 0x26405380210f2e 0x3dc0a0800d06fa)) (q (w 0x102412681968043 0x23ec12882b50166 0x34010836103ae 0x29e0e385ce8133) (w 0x7c0a080d113ee 0x102404c878a815f 0xad447d80af0c52 0x841b0825103ae)))) (q (q (q (w 0x8607b85a1001a 0xc4c058827b0471 0x26600684030eca 0x18e40a083a70ed6) (w 0x3407b80210602 0xd8404c85ce832f 0x18e43b28313032e 0x3dc01083010806)) (q (w 0x2b2a010c141001a 0x1df404cc09f07f6 0x65e14485ba81ef 0x1f2c04f830504fd) (w 0x3be10480ee839b 0x18a40e780af08bd 0x8ac069816901de 0x3401081cd094a))) (q (q (w 0x8404c8a04815f 0x27c18288328133 0xd820e6c1d70f66 0x8405781cd0132) (w 0xbba04cc02101ee 0x212c50280af98de 0x3de00680990042 0x3da0e6c54f0a8d)) (q (w 0x7c0d640f783ce 0x3dc068826306c2 0x1d9207bc0210282 0x1dec0cb821d8532) (w 0x1df404f81cf07f6 0x8404c80f70ece 0x3440d64021801a 0x3de29385948133)))))))) (q (q (q (q (q (q (q (w 0x16120cbc1690509 0xb8403c8057028a 0xd8400f81c70ffe 0x1cfa02bc0211382) (w 0x23d453141ad8c2a 0x1b8c36c81c3114e 0x165434a872b0dfe 0x34c01f816900ee)) (q (w 0x8407e4239894a 0x9fe252863884f7 0xa16144809f1065 0xa14057c0af1095) (w 0x6b41d4836109e2 0x84006805704fe 0x9fc0d682d904f6 0x84006805704f6))) (q (q (w 0x1d944c28ba680af 0x1d9c010872300ee 0x6e43dc402180ae 0x3443e082e5073e) (w 0x1edc38480710f92 0x3f406383610f3a 0x15e3ce825f01ca 0x8bc0fe8bf70aa5)) (q (w 0x164c560839f05a6 0xde445387c11aae 0x1b2c3218a430d66 0x1334126821701ca) (w 0x31c1b086611066 0x5a425287b70e12 0x73c3e4809f0f3a 0x76202bc0570f96)))) (q (q (q (w 0x361435641b980e6 0x16943e441d9801a 0xf241f886fb03b2 0x8402b8a070172) (w 0xbbc2ea41fd801a 0x14fa10bc37d0812 0x8402b8a0703fa 0x162c10b41fd801a)) (q (w 0xf2418f87c1056a 0x7f406887c903b2 0x8402b8a070172 0xd820ecc0fd001a) (w 0x1f2c04f80c710b6 0x34010805703b2 0xc94234824a80af 0x32444a8923018f))) (q (q (w 0x2e41bc81d9847e 0xd840cb8a3a83fb 0x72e0b481ca832f 0x26bc10bc2630f2d) (w 0xd840e586510db2 0x840cb88fb1476 0x65e02b8361001a 0xc3c23181e30579)) (q (w 0x21ec31e86af171a 0x15ec37986ef1966 0x23f4092811d0af2 0x136c4eb85af0b62) (w 0xf6c25283a70412 0x46c4fb41cb84b2 0x133402781ef15d6 0x147425983170aea))))) (q (q (q (q (w 0x8c367411b86de 0x32e403c82dd05f2 0x146c294814b08f6 0x13a435a88510ae6) (w 0x2d5c2d786d7099a 0x6e408d8589089e 0x72c3cb89cb06de 0x8412c83db094a)) (q (w 0x8e006836100ae 0x73450282870605 0x8c10b800d094a 0x8e0cb836100ae) (w 0x3443cb81cb1409 0x15c0108023013e 0xd844e0800d06c2 0x46e1f886fa8047))) (q (q (w 0xa4c3cf8a6d07d5 0x10245c687bb061e 0x1b7c30e863d0766 0x2d1c371887b19c2) (w 0x165436c8889170e 0x2620cbc259094a 0x10d40a5851f0236 0x65c31480d1064a)) (q (w 0x8c010800d11f6 0x2e40ec409980ae 0xf7427385ae832f 0x2a9462d82ee8397) (w 0xdf411f81591246 0x16520e6c0b904b2 0x363c2c58a590db2 0x3440e6823f105a)))) (q (q (q (w 0x129404c80b903fa 0x8c02b8021001a 0x7361f9853e8133 0x18f41048b350f65) (w 0xa320ecc9af0dc6 0x133416a855101be 0xfcc41986610e1a 0x1b7c30e81d9013e)) (q (w 0xdf410489af05de 0x16a44fb41d9894a 0x14a41cf814b0fea 0xc9406881cf0a3e) (w 0x18a40e780d1105e 0x26401188fb03b2 0x248a0ecc00d00ae 0x2e41be823f015e))) (q (q (w 0x65a057c545039a 0x7341bc884b01a2 0x3404c81d9015e 0xaca04cc0230042) (w 0x284428e40af8766 0x1b5c35a83250a36 0x18a406888fb0b2a 0x6b2057c4a5015e)) (q (w 0x2be057819789e2 0x26402b800d05fe 0x964091805c839b 0x3da02ec209094a) (w 0x2afc52c81230db2 0x26400684a5039a 0x19aa07bc02100ae 0xdc01d803302f6)))))) (q (q (q (q (q (w 0x7ec0b28d6b0542 0x212a019c4df0942 0x6b201bc09f01a2 0xcc01b885b056e) (w 0x6b409181cd04aa 0xdf404c80af01ee 0x8400680570046 0xce27e8a5c8047)) (q (w 0x1be201bcb470121 0xee2c58769073e 0x1a74048822901f1 0x5840b98b47170e) (w 0x72c36c8a331112 0x26612c80578b2a 0xdbc0dc88510ae9 0x1234251851d0ed6))) (q (q (w 0xc4c4c340af8912 0x2640bdc76501ef 0x162c01d877b015e 0x96438187690ee6) (w 0x1dec01d87728133 0x35d41b0809901a2 0x8c3b3802104b2 0x1b14181403b801a)) (q (w 0xec3be8099813e 0x1dc1cc403b8046 0xec3918ba7015f 0x172a01dc0230ece) (w 0xd841ed8301121e 0x13a401187670042 0x5c20dcc00d0076 0xc043b9858b073e)))) (q (q (q (w 0x168401187670042 0x6e41be800d0076 0x8c6ba83608043 0x20cc189821c82e3) (w 0x27c0e7877b02e2 0x1d9c01d80210efa 0x1802010c00d0046 0x1274672816102e6)) (q (w 0x15a011c25f09b6 0x61a01dc25f01a6 0x136c2d74057838e 0x27c2ab4161893a) (w 0x5ce09e802082e3 0xda40c3c0c90c91 0xad418f41b9829a 0x59447a856b08d6))) (q (q (w 0x10cc44a41cd89d2 0xab4002816b018e 0x90a063c531029a 0x37c51e41d984ca) (w 0x6361f8818c83fb 0x85e0b4825f19c9 0x14c421486490559 0x8be10d872e843b)) (q (w 0x6e401042638f62 0x136c55289f484f7 0x86c214873d0a66 0x129429881ef0c92) (w 0x51c04982aa84ff 0x8c305873c850b 0x1bfc0b4827f050a 0x8429886570e4e))))) (q (q (q (q (w 0x10d45384287801a 0x8c39e82870513 0x1c9c0b4827f050a 0x3413d86ff0cae) (w 0x1c8a13dc0210a62 0x61c15641b98372 0x6e413d81ad029a 0x5ca0dcc0210a62)) (q (w 0x5ce01081b9018e 0x1c9a13dc0c70279 0x14c42b4827f83ba 0xf241448274850f) (w 0x13a4298825d10e2 0xa1c39e8165094a 0x340b9827f0e46 0x5ce0dc80210a62))) (q (q (w 0x6e40b9827b0359 0x7bc59a41738042 0x85c37182850c7a 0x14c432b862d0b3a) (w 0x6e60b9800d0042 0x14a43118dbf0ae5 0x21f436983a1105a 0x97c05182370caa)) (q (w 0x192414280cd02d2 0x10fc53885310852 0x840b981b9043a 0x10d43d84217801a) (w 0x195c10e8a71042e 0xd401085310372 0x5cc60580210a62 0x1b2c2a784768373)))) (q (q (q (w 0x85e0b28531154a 0x97427f83c904e9 0x1e4421a82b314e2 0x129427480210a62) (w 0x8410b8905001a 0x5cc06681b9001a 0x5ca0dcc1731816 0x19ea0b9c1b9056e)) (q (w 0x4ee15482a70276 0x6e6006849d1899 0x16e461084c50a29 0x3160628104842f) (w 0x84298813b0649 0x860b9802104d6 0xd8209dc5ab0ecd 0x87601081738746))) (q (q (w 0x1edc384803b0f39 0xbd40104275894a 0xd4c1eb80ac84f7 0x8a44978017055e) (w 0x224411b8b6b1692 0x139c45388f51112 0x18ec37186d909aa 0x34c01f81690b2a)) (q (w 0x540294017894a 0x130408580eb01da 0xa8420c8bfb03ea 0x9646968b4718ba) (w 0x272200ac3d7024e 0x84006837d002e 0x2252029c27b043a 0x6fc0d2824b078e))))))) (q (q (q (q (q (q (w 0xf5c16086f30c42 0xbfc27481fb04de 0x8f40648021001a 0x8fc0ac827b0b9a) (w 0x2b6029821d0172 0x222452c801503ad 0x1b8c36c887b0c1a 0x1bfc25285270b2a)) (q (w 0x3402980ad0e56 0x5613d821d0042 0xa60e3883d0051 0x129469483ab0385) (w 0x1ecc069803f02d2 0x1c741be8021001a 0xc64037808680a7 0xde40808151112a))) (q (q (w 0x2e4400e838f01b2 0x8fc25e81530312 0x2e401082ff0192 0x1cfc10e827b00a6) (w 0xe6c4174015802a 0x4c466a8056803b 0x33fa037c0b300a7 0x8200ac021002a)) (q (w 0x5600a8087875a 0x1d9c03b838d0ec9 0x2e60988240815b 0x366070883d10fd) (w 0x23fa080c37d0439 0xd82098c12711f6 0x40600a810103be 0x16e20a8c2170649)))) (q (q (q (w 0x23ec0a4418984ee 0x1c3444785b6834b 0x10040d28ab509de 0x9ec00a80210092) (w 0x4c20d2c00d0202 0x340d28255094a 0x9ec08081fb0042 0x694168863e834b)) (q (w 0x78469a41a5802a 0x77e2328034837f 0x20c1e683b701d9 0x135c32382070096) (w 0x23d435380130662 0x19b43d1862b0c82 0xe8c60d88830cce 0x49c12a84a50756))) (q (q (w 0x4040fd8165034a 0xeb4010800d04f6 0x1444019404b8042 0x20e02487668067) (w 0x3b6391829902f5 0xdf438185ff05e5 0x16e46108d0e834b 0x6943b283131616)) (q (w 0x20c076877b09de 0x54010800d0202 0x12c056804b0ece 0x15b405d880a802b) (w 0x16541d181c28097 0x2b626f88d68107 0xaa205dc3390029 0x212a076c4a70506))))) (q (q (q (q (w 0x2ec3d880ed0806 0x5409f800d091a 0x2b605689c88177 0x2ee010800d0176) (w 0x10d466b821f1979 0x543bd80ed8a26 0x3b438d80828203 0x162424682e704b6)) (q (w 0x3b43d841a582ca 0x5405d8101034a 0x34056800d0042 0x261c3cb40ad8042) (w 0x2ee00a85d714ea 0x2b400a85e50ef5 0xf5c5928cf48203 0x212c0d2c4e904c2))) (q (q (w 0x2ec080827d0bca 0x2b400a8021001a 0x40667f80208177 0x1bbc13e84d30665) (w 0x4046bb86af0736 0x3405680bb09be 0x1faa056c0150042 0x2b442e40bb8736)) (q (w 0xeb431f40ad8042 0x78605680210203 0x1cfa0fac29d1285 0xacc5338207875a) (w 0x2b4010800d03c2 0x540f581d8815b 0x5ac33d40ad815a 0x9ac15383250552)))) (q (q (q (w 0x5ae00a807b094e 0x1ec253828302a1 0x12141924151802a 0x10ac234800283b3) (w 0x85e3c7873c83c3 0x1b6445388f51131 0x2ad40698ce70dc6 0x5403d800d0042)) (q (w 0x520a8c15104b6 0x146210ec0ad0a32 0x87e00a877b015a 0x87c24e84030ef9) (w 0x212a10fc151001a 0x129420185190292 0x340568015043e 0x36ca0a4c15101a6))) (q (q (w 0x1f4c35686cb0862 0x27220a8c4a502ca 0xe340a4c0210292 0x2b40218014843f) (w 0x22f40a4821d0f2e 0x8744cc821d0042 0x2d4103421d8042 0x524056801502d6)) (q (w 0x8410e81510042 0x185c056c21f001a 0x842928015094e 0x5261d18822816b) (w 0x8ea05ac021016a 0x129c140897301c2 0xe72070c0ad002a 0x15e04980570286)))))) (q (q (q (q (q (w 0x215202fc05f068d 0x11e439f415197e2 0x8405a80e1075a 0x8205ac0ad002a) (w 0x1bc5e540e18746 0x8407087230ee2 0x34c0b040e1815a 0x584074877a82c3)) (q (w 0x343b283d704be 0x2d405680150042 0x76a070c0e10e46 0x229c444805707ae) (w 0x5a42ca86e30db2 0x1c9a02bc4a501a6 0x34070805708f2 0x2d405680150042))) (q (q (w 0x5605682ff010e 0x1d9a010c1f50555 0x62202bc0150232 0x1f2c4688167099a) (w 0x21e00a800d0232 0x15c056c07b0ef9 0x59c0c440b58ef6 0x133408c87c90f96)) (q (w 0x34a436c88f51486 0x38600680150b0e 0xa0c074c5e7026d 0x25c17d4161803a) (w 0x79403c87f31972 0x20b415280db073e 0x12dc1418243048a 0x38409f81611096)))) (q (q (q (w 0x340b783f5056a 0x46404387c8812f 0x1fc1a04087802a 0xe8c10384a502de) (w 0x1b6447a86e3114e 0x3400a85871a52 0x5bc04b8087117a 0xe8c03f4087801a)) (q (w 0x5408c87cb004e 0x9e55a8161010e 0x21e00a83ad0c89 0x9c043807b040d) (w 0x2392013c027117a 0xcbc241884b0506 0x5408c80b5004e 0x3c19f8216810f))) (q (q (w 0x139442582830bd2 0x2d4013832f010e 0x2232007c0150232 0x4a2013c25d094a) (w 0x159411b80190706 0x1abc6b086f3114e 0x97400a89010dde 0x6600684e902de)) (q (w 0x165c01380cd0e06 0x62043c00d002a 0x165c0138c0b0dfe 0x3c043800d002a) (w 0x179c6f58c80801f 0x1ecc3ce8283039e 0x3c3d880150232 0x135c20b836a8033))))) (q (q (q (q (w 0xf2c1ea86f511ea 0x23444e986d70db2 0x1d940b284a51a52 0x34274879f0b0e) (w 0x3c00c80150b2e 0x1e742f58136810f 0x312c5be824d04ae 0xacc00684e9002a)) (q (w 0x21c00c800f0f62 0x342528056801f 0x21e1d580828033 0x5bc2c387090032) (w 0x464007825b001a 0x12940564019802a 0x1c4c0414097801a 0x161c04b839b0756))) (q (q (w 0x96c00a800d02de 0x6e438d80868107 0x340b780150b0e 0x62043c00f04b6) (w 0x66043800f0106 0x1bbc45c85870bb1 0x6400680151242 0xe4200cc9c9001e)) (q (w 0x21e2f4808384d6 0x32404bc42d088d 0x21c42540ad86f2 0x5408c832f000a) (w 0x10f43bd40878032 0x26c08d838e816b 0xa2c11b82b506c2 0x1bcc453816f0aca)))) (q (q (q (w 0x29a4035825b1202 0x1dec0028015001a 0x540438597004e 0x21e007800d0032) (w 0x640d683bb1209 0x16cc39140db810e 0x240401386f3114e 0x96c04380db0b2e)) (q (w 0x9e007800d002a 0x1bbc45c8c4b127d 0x73c3d982611202 0x9c3d8800d002a) (w 0x1912007c00f0032 0x46400787cb05a2 0x3c1998019802a 0x30840df8872804f))) (q (q (w 0x9c39f85e712be 0xeb4007801914ea 0x22e469483128033 0x3412689010dde) (w 0xd8413680150b0e 0x661d18019001e 0x8f405880bf0e65 0x3c00c8a750746)) (q (w 0x9940074019875a 0x1f2c45f8644804f 0xe8c00a811906c2 0x3dc3914087801e) (w 0x261c41140b18ee2 0x3c1d1802701d2 0x257c44e8872804f 0x9c399873f0bce))))))))) (q (q (q (q (q (q (q (q (w 0xeb400783a3010e 0xeb469480b0804f 0x2e4c37788b90b0e 0x9c0068261002a) (w 0x6600780190746 0x212c00788c90f2d 0x6400a81190f92 0x2ada013c019117a)) (q (w 0x21e00a800d04ae 0x6941d580430fe5 0x3c3cb877b0666 0x9c04387c9001a) (w 0x6445e80190372 0x17ac3c8800e8033 0x6400a8119065e 0x1e5c07d884a804f))) (q (q (w 0x5408c832f004e 0x552013c019001e 0x1234043896106ee 0x5400685a1001e) (w 0xa7c22240db804e 0x3a615f801481c3 0x3ee25283010ecd 0x12cc074831106c1)) (q (w 0x6406d800f06de 0x191407d808706da 0x340138019002a 0x3c2f58ab281b7) (w 0xdfa074c01901b6 0x36c2d08019144e 0x1c8c0b28027002a 0x2702094c00d01d2)))) (q (q (q (w 0x14bc190413781d2 0x27dc08f818d07ca 0x8ac31181370e8a 0x36c2f58027001e) (w 0x3a436981290032 0x29ca074c3a901b7 0x321407d8ab702a6 0x9c006801f017e)) (q (w 0x3a41b0800f002a 0x3ec55b40bf8032 0x3400c80bf04c2 0x36c21b8027002a) (w 0x51c00f89f6817f 0x291c05f40db8bd6 0x240a00cc00f0032 0x6e404387c90666))) (q (q (w 0x3e00780270032 0x340078261156d 0x6401381b9002a 0x66141834c801f) (w 0x540ff858706e5 0x33fc4e4800d001e 0x226403f877c804f 0x1b8c36c88a711ea)) (q (w 0x35d4006800f19d6 0x2040098dbc817f 0x23d41838993078a 0x1b641d4847f0c7a) (w 0x34a417786cb0dc6 0x5bc05f81ff0fa6 0x6e42c3800d09be 0x9c00780150a8a))))) (q (q (q (q (w 0x1c9a040c7650027 0x2a7c2f483a90106 0x4c3d9879d0102 0x464007800d004e) (w 0xde404b4013802a 0x1df406485e907e6 0xe9c02b8771029a 0x6b2013c3ab002a)) (q (w 0x9e1d58027075e 0xbbc365835f08fd 0x341d380270fa6 0x4c00780150b0e) (w 0x4c3c980568027 0x4643e040278efa 0x20ba02bc39b002a 0x4c1cd805712fa))) (q (q (w 0x4c4dc87ca80af 0xbba040c0150232 0x3404081ad072e 0x5408c800f0b0e) (w 0x208a040c02700ae 0x1fd441783950086 0x24ec02b801312ae 0x340078015004e)) (q (w 0xea417740838102 0x9c04181ad012f 0x542c3800d00ae 0x114c4114057801e) (w 0xeac0d68957029a 0xebc49d83a70102 0x340098057004e 0x1d92009c00f002a)))) (q (q (q (w 0x15140dc800d0806 0x252013c013001e 0x15e2d083a3085e 0x20607b8d750ee1) (w 0xea43914027804e 0x25660587228107 0x15a451d4027804e 0x2fe009800f004e)) (q (w 0xe6c0048a7118cd 0x1ea40c881930e32 0xacc05f87a701d3 0x5449d85690f3a) (w 0x4c0138087001a 0x2fe00785450372 0x6e40098087140d 0x35ca07bc00f0a8a))) (q (q (w 0x1341b1868b0c22 0x2b5431b832b00fa 0x6e4130860910ca 0x59400985970a8a) (w 0x3c00a802703fe 0xccc07b404d801a 0x1abc612407d817e 0x2b5407bc6ef05da)) (q (w 0x1f4130804d1312 0x9c0b28597019a 0x6e400980bf00ae 0x540078545001a) (w 0x1f404b889a80fb 0x542c3800d00ae 0x9c009800f0a8a 0x10c3f54057817e)))))) (q (q (q (q (q (w 0x4c043893b0f82 0x2fc02b85450372 0x3c00a80270756 0x10e42b839b001a) (w 0xccc0a085390899 0x36cc1ad85a1003e 0x15c05f81cd0d92 0x6e400a800d0086)) (q (w 0x9c009800f0a8a 0x13407b898880fb 0x1b246d9807d04c2 0x165c2a281b9039a) (w 0x25c02b80bf02ca 0x161c00980270086 0x136006800f002a 0x191420d82651bd1))) (q (q (w 0x15c0218097009a 0x3400a8587017e 0x6e40098027010e 0x91a007c00f0a8a) (w 0x1d92009c0790356 0x844519402792f2 0x540068b950076 0x29a021c6d91112)) (q (w 0xec142404d8282 0x1da400689790eca 0x3c10d80b50e06 0x34251877b0bd6) (w 0x3c01e40578ed6 0x15c057876680f3 0x1d9a02bc00f0e46 0x1f63bd800f045e)))) (q (q (q (w 0x10c026408780ae 0x1da43bd81cf001e 0x165414b80570e06 0x21c006876b0946) (w 0x10e00a8587016a 0x10c3b283130415 0x44a021c00f00ae 0x97c244848d049e)) (q (w 0xdbc00a800d0076 0x36c2f5800f0436 0x7542848060809b 0x53c0bb81a903a6) (w 0x86c4fb800914e2 0x9e40be80db0bd6 0x17ac00781b480af 0x15c1f283f114ba))) (q (q (w 0x1da4007804d0eca 0x1dec02180b50e06 0x1dc03c8764809b 0x136391804d0ece) (w 0xec402a405780fa 0x8a407882c3038e 0x70c12884d509ce 0x24fc01d8b7d08a2)) (q (w 0x1da4006837d001e 0xb9c05a80150e06 0x1e2c3b2804d0086 0xee3bd81cf00ae) (w 0x193c0a586f501c1 0x11742b885f90a6a 0x2e1c5a383dd099a 0x161c2cb89dd126e))))) (q (q (q (q (w 0x342468489002a 0x43c034837080ab 0x27414885090382 0x111420885c91812) (w 0x161c2cb800f0296 0x123414b836f002a 0x1bd40c988a7001a 0x1da402a86e90de6)) (q (w 0x1dec1b7800d091a 0x150c48940558e06 0x2cc1288141038e 0x13405a800f00aa) (w 0x1ac08d81cf0f16 0x1d94006803b091a 0x10c02b8015052e 0x7440e240558ef6))) (q (q (w 0xc842b3811715fe 0x1a44fb84451226 0x46c02a88510272 0x1d9401d848d00d6) (w 0xdbc0078015001a 0xa5c02680430ef6 0x13406680b100ae 0x29fc2de403b86fa)) (q (w 0xa042f483f31616 0xffc65640438f66 0x2c2c01985bc809b 0xce14085e907e6) (w 0x34011801f0be1 0xcc3be87030076 0x8e0078027001e 0x9e00f8093066d)))) (q (q (q (w 0xce0a6800f10ed 0x9343c582590241 0x168426d849d16fa 0xec01187670232) (w 0x8e0078015001a 0x186201dc4370359 0x171c2e28055821a 0xc454a81f70a92)) (q (w 0x1f9c23384dd16fe 0x1c742c08583044e 0xdf405184bf046a 0x5a42528587052e) (w 0x23d431e86d70dea 0x1b8c4538b890db2 0x34011801513e6 0x804139403185ce))) (q (q (w 0x6b4007803b0062 0xee26187f28063 0x15e006816902b9 0x115a030c5eb0509) (w 0x1ffc06a40698502 0x1a4425806b84ce 0x125a018c031001e 0x5a426d87e70b06)) (q (w 0x24fc36c88f50b2e 0x8c00684a5002a 0x89c37f809080d3 0x2d1c5c382af0146) (w 0x11c0e582370462 0x1f60b484a504be 0xa142f580570fe5 0x3c20f800f0046))))))) (q (q (q (q (q (q (w 0x18439e4057803e 0x3c034841f00ae 0x23d4444807d003e 0x24fc37188a70db2) (w 0x542c38031094a 0xc7202bc00d0046 0x70c2638059017a 0x15c06d82e70e36)) (q (w 0x1f400f8093028e 0x229c47a888900d2 0xc449f86e30db2 0x161c1be800f02d2) (w 0x8c00684a5002a 0x84c2f48d708063 0x75a02bc2790f1a 0x15c0214061801e))) (q (q (w 0xaca021c031001e 0x3c5be824d133e 0x3426d8015094a 0x21e2b685c280af) (w 0x2460068a130029 0x10c01880570045 0x1ec4007806a8087 0x10c018800f145e)) (q (w 0xe7c3d440318066 0x3c2aa83548087 0x5408c87cb07e6 0x1e413a40578062) (w 0x54018864500ba 0x176006802300ae 0x93412c820b04e9 0x2df4035c00f001a)))) (q (q (q (w 0x8c252803100ba 0x15c00684db002a 0x11340a2811080bb 0x824048855906b6) (w 0x1b7c3ce86b50c3a 0x75c4f980690dae 0x136c01184a5001e 0x16842a28539001a)) (q (w 0x7c018801500ae 0x1c1c4bf405d80ba 0x5400682750f3e 0x229c47a807d00f2) (w 0x1b8c43d86d91112 0x19142c3800d1a52 0x8c0188057002a 0x1e6007844880d3))) (q (q (w 0x130435d811d150d 0x3425280150b0e 0xabc023879e80fb 0xac67887068123) (w 0x33845a3809100fa 0x18f447a8889155e 0x1b8c36c84d510f6 0x9d42ca8b7d0396)) (q (w 0x12942c3806b00f2 0x122a015c015001a 0x1ae2c3859510ce 0x8c018802b00d1) (w 0x1a6030802b80ae 0x5a40238807046d 0x229c00f85a11bae 0x1e7436c88f50dc6))))) (q (q (q (q (w 0x161c0118d2900d2 0xc402b800d002a 0x170c64240478056 0x15e0eb801f0ada) (w 0x19e2034c00f010d 0x40c10a81ab01ba 0xe3c0968249026a 0x8e400f805700d2)) (q (w 0x34011804706fa 0xac00781d70c52 0x3c0e3805d0062 0x50412040238056) (w 0xac00f80230166 0x3c01581c7001e 0xd8415c80148047 0x6b2015c0330046))) (q (q (w 0xac4e040318752 0xac01189fc8057 0x15b420580588067 0x15e0498114808f) (w 0xca02cc3a90c89 0xac1b0800f14fa 0x24c15140238046 0xce00780f28057)) (q (w 0x13202ec3a30045 0x3c049883d0bda 0xcc399800f1152 0xeb4011403380ba) (w 0x8c5e28014809b 0x3426d84d506d6 0xf2c00a85970b0e 0xc2a034c02307aa)))) (q (q (q (w 0x13541d585a70466 0x542cb805d001a 0x1e601183d50796 0x1f2a019c04d0065) (w 0xd8203ec0150232 0x21e02e803302f6 0x24601983b50045 0x11243d4839b0045)) (q (w 0xd84007804d0c8a 0x25e019801500ba 0x1bd4444806913b9 0xfc00a86d70db2) (w 0x8c02e8077002e 0x17640064069801a 0x27601180150b0e 0x1c0c03c406980d2))) (q (q (w 0x229c47a888913ba 0x165436b86e30db2 0x5c00a803f0b0e 0x34011805d00ee) (w 0x1e4246806880f3 0x1f400680970122 0x176c04840698066 0x42203cc0150046)) (q (w 0x2cc05c404d809a 0x2df44e9824d0792 0x21c034800d094a 0x1e4007805d06c2) (w 0x1e600a803300fa 0x319437788b90139 0x1f403480790122 0x141a034c033002a)))))) (q (q (q (q (q (w 0x3c00a80690802 0x17401983610046 0x1a402687b680d3 0xd82026c0150066) (w 0x18602e803300c2 0x1843cf80170ed1 0x1edc08c804d019a 0x54006803300d2)) (q (w 0x8a00bc05d0046 0x215c011403385ea 0x1340078478809b 0x1365ca80e4801f) (w 0x1762007c00f0065 0x9645c986ef1172 0x161c00680170232 0x360078023002a))) (q (q (w 0x56c2b7400f88b2 0x17ac25785030436 0x98449b4015801a 0x211421b401789c6) (w 0x35c1784023801a 0xce00684af00b6 0x3332013c14d004d 0x3fa02ec00d095e)) (q (w 0x10ca030c093028e 0x39c00640698a62 0x1f607482b280f3 0xde40dd89951011) (w 0x12bc1ef4087801a 0xdf42c383c10c52 0x343ce87650e0e 0x26b44a881988123)))) (q (q (q (w 0x25e00684af0592 0x6442438cdd05c6 0x27600684af0a3a 0x27431488fb0781) (w 0xacc3b280870122 0x1c1c3d9807d0f3a 0x22cc006407d86fa 0x246164800c810f)) (q (w 0x3204ec2c50019 0x11d400640a78a06 0x2c6238800c815f 0x3205ac46f0019) (w 0x142c00640b9859e 0x2fe287800c817b 0x3206ac4b50019 0x13e400640d788e6))) (q (q (w 0x38627d800c81b7 0x32073c4f30019 0x294400640e9947e 0x3ce3ca800c81e3) (w 0x3207bc8db0019 0x28d400640fb98fa 0x40e477800c81ff 0x32084ccfb0019)) (q (w 0xe04006410f9996 0x116022800c8223 0x1b1a08ac9530019 0x2cc40064117801e) (w 0x46e423800c8233 0x3208fc73b0019 0x1dbc0064121895e 0x4b6350800c8253))))) (q (q (q (q (w 0x3209bc4b10019 0x25dc00641398dba 0x53e462800c828b 0x320adc6eb0019) (w 0x5fc006415d95ca 0x3e00784aa82c3 0x32052c0a50019 0x60c0064165935a)) (q (w 0x5ae376800c82d3 0x320b7c4610019 0x5e40064177881e 0x5ee212800c82f3) (w 0x320bec92b0019 0x1434006417f932a 0x62639a800c8307 0x320c6c8b70019))) (q (q (w 0x230c0064199865a 0x6a6194800c834b 0x320d5c8d50019 0xf0c00641b58596) (w 0x6760ce800c8373 0x3202dc05b0019 0x6f400641bb86ce 0x64462a81a4801b)) (q (w 0x2ba03ec07d037b 0x6fe07d8321017e 0x2bc24484cd16f9 0x31844e341c181ae) (w 0x35c08a80fa8387 0x31840e1877a81af 0x70e15d893e822b 0x71621b83ab0e59)))) (q (q (q (w 0x71e05780e10641 0xc82019c2e30065 0xde40ad81cb81b6 0x63409641cd82ca) (w 0x74e0bf880883a3 0x74c05f80e11959 0x5860b0832083ab 0x796090805b06f2)) (q (w 0x16e090805b02c1 0x2d20b0c1d1086d 0x6ee09081bb0882 0x20b20fac165086d) (w 0x1bbc05288b91386 0x133449b83a1086e 0x58415b825d03ea 0x22a403041f580fa))) (q (q (w 0x5439e8071003e 0x5632287230dfe 0x1b6426688890375 0x1cb4256893f10d6) (w 0x9742b4873d014a 0x1cfc2cb8723002a 0x1f4069885703ea 0xe240c680ae802b)) (q (w 0x2f406d8cac80c3 0x6ee0e6843681b7 0x1e7a00ac0150c7e 0x7d600a872b0046) (w 0x2940e885690fbd 0x1f840fa8769086e 0x72a0e8c0150e56 0x6ec0e841cb817a)))))))) (q (q (q (q (q (q (q (w 0xc8200ac0150e56 0x76405a41bb817e 0x1a4298859f01f6 0x51c22641d1802a) (w 0x4a419d80250186 0x4b405283210a2e 0x14c42cf81d1086e 0xeb4115801500d2)) (q (w 0x7660ea807d03a3 0x7540ec88eb01c9 0x1cf20ecc07d00ee 0x7d639185690a32) (w 0x1cf442b80a50065 0x7d439487230782 0x76439f86ff03aa 0x1f4069801506fa))) (q (q (w 0xcc0b0872a8067 0x1e7c03b87b703a2 0x8e019872b0046 0x36c33040338202) (w 0x8c0198161813e 0x1fc06c4015802a 0x8e1be80e5049a 0x1e7a019c0bd0641)) (q (w 0x36600a807d029e 0x220e8c8550029 0x242400a41d98332 0x1f63cf807c83eb) (w 0x74e61b84cd03a5 0x38452e84a9186d 0xde407284cd017e 0x74c07241f782ca)))) (q (q (q (w 0x1e431481f7022a 0x112403e81f51bae 0x158c01441d3802a 0x1f403c86290efa) (w 0x5422481d30f96 0x186c0d9402983ea 0x18a40e186e30efa 0x1f843e5802900f2)) (q (w 0x112403e81d30e3a 0x2172014c1f5002a 0x15a467f405d80ba 0x364115805d0c52) (w 0x156c027845a80bb 0x121c08d81930aba 0x5409080a505c6 0x5643fd8604809f))) (q (q (w 0x229c048812d04a2 0x30dc379828f022a 0x94c2a587030ed2 0x18a42b484e3175e) (w 0x8ac00a805d009e 0x13e06c88eb01ca 0x18a415d8c390385 0x58c0fd837900b6)) (q (w 0x23ac072804f0efa 0x7d401480d90456 0x13e01281848053 0xde406481e115ed) (w 0xa402dc1d1002a 0x31c0c3801480bb 0x167c15680fb04a2 0x1740348531029a))))) (q (q (q (q (w 0x5fa02ec029002a 0x77a03cc19d0376 0x541bc81e50896 0x25a03ec05d0052) (w 0x121c171812d009e 0x13e28e81210322 0x59412880e309e9 0x25e00a81150122)) (q (w 0x34c2b4876905d1 0x324042877c8193 0x1654371863d061e 0x34c1be8629012e) (w 0x23ac072822b009e 0x1740ea80d900fa 0x59c00640298052 0x1760e68028801b))) (q (q (w 0xce2df80f10065 0x72c2db811b0a79 0x1f4135803280fb 0x2f2a03ec02906f2) (w 0x100402e80230ac6 0xe2407981f50c52 0x1745df802900fa 0xde413b803280fb)) (q (w 0x8c5fc88ff024e 0xdf447d8bbf00fe 0x16c02e81150052 0x8e0ea807d009e) (w 0xc9400185b50445 0xff41bc83210a5a 0xe03e80230052 0xc1f9810f1011)))) (q (q (q (w 0xe0148015037a 0xe40a181330025 0xc0b9401381ba 0x8e1df8406802b) (w 0x4e13483e90025 0x15da014c03f00d9 0x17ac1b7821b014e 0x3840098a8c8067)) (q (w 0xac4294013817e 0xfe451e402b800e 0x13e2b480828073 0x2a3201cc3e90071) (w 0xfa41fc834f000e 0x1dc42b4882080b7 0x1f60f880e480bb 0x1fe07283e103e1))) (q (q (w 0x1c443b880711041 0xf2408940838faa 0x29e12b806c812f 0x2fe27184a916f9) (w 0x3a200cc5e90031 0x9ac1ab85bb07ce 0x2f452940d98bd2 0xd42cf822c817b)) (q (w 0xd42cf81fc81bb 0x111c0d1853281c3 0x37e04f83e701be 0x17a071c0030a49) (w 0x2a3402d809d06ca 0x108c1348013107a 0x1742f580208027 0xc41187a70026)))))) (q (q (q (q (q (w 0x204a009c269028e 0x13c1d4873d0bd6 0x168c15980070056 0xc409b81470006) (w 0x38c00185a30026 0x1fa41d78732800f 0x1c009c003084e 0x8602c8360800f)) (q (w 0x2772003c0070006 0x1bdc43786ef012e 0x1dc42f5803306de 0x97c09b80030106) (w 0xc1598b971382 0xc01888228057 0x4c00380e30056 0x32a003c0030042))) (q (q (w 0x38c29880350852 0x28ec3d3402b800e 0x167439e40318006 0x13e02483b48067) (w 0x1c8a02cc02b0006 0x3dc190405b974e 0x93441e80c50932 0x214c0728225011a)) (q (w 0x16c2b4819307c2 0xd842fd8a150f2e 0x1cac055405f8006 0x17c1d4803f061e) (w 0x16c2ce86e30c7a 0x16418681350f2e 0x285400381370326 0xc01583610bf6)))) (q (q (q (w 0xc0158361084e 0x1bfc038805a80b3 0xc343cb83a90e56 0x28542fd80590a4a) (w 0xc003802b06c2 0xe8c001891a800f 0x16610c87188057 0x17e003813f0a81)) (q (w 0x4fc04980590549 0xc1c387a680b3 0xe8c02e408d80be 0x1c6c3ef815e8127) (w 0x1740ba8569127e 0xc42a81c9022a 0xc046802b0a02 0x2efa046c05f000e))) (q (q (w 0x24c0a4405f80be 0x1464001805f00b2 0x23409e8007011a 0x17e1d1808280b3) (w 0xe54416859d0ee5 0xf6c4ee86ef1172 0x117c02ec25b00ba 0xac0188855000a)) (q (w 0x1602c80070006 0x2154063851900bd 0x31a018c0310006 0xc441188550746) (w 0x1c0018059000a 0x1fc401c8046800b 0x11b40538141049a 0x1ecc3ce801500da))))) (q (q (q (q (w 0x502018c00306c2 0xa41f0807d076a 0x1c00280030062 0x1ecc2e8879c8063) (w 0xe4014804c8073 0xc600280030062 0xe60018a3b06c1 0x1f5a023c00300fd)) (q (w 0x18f418780ab072a 0xfc6ba859d0dc6 0x18c45a8812e809b 0xf3c050810717e6) (w 0x23fc43d88a70c7a 0x165410480ef0dc6 0xaec38e87e10efa 0x1e5c023803f009a))) (q (q (w 0x34c027830d0282 0x141b080cd0072 0x1e01880070006 0x34c28286d91ba5) (w 0x78c1d38cae808f 0xf3c56082950d16 0x229c30e8125023a 0x1b8c36f88ff10f6)) (q (w 0x1df415d89af0412 0x1e5c023871d0fc2 0x2e540728049061a 0xc4003803901a6) (w 0x16001800506c2 0x82003c1691011 0x55400280030336 0x22843374021800a)))) (q (q (q (w 0x18c02540318006 0x1b7c43d88890c3a 0x26bc0ac86e30db2 0xea4293872b01de) (w 0x1e5c25483610062 0x16c0718a15061a 0xc00280210336 0x1e5a010c00502aa)) (q (w 0x1d143b885eb017e 0x1c21340318456 0xc13080e30062 0x3f40018a1512ea) (w 0x772003c0030b46 0x1e00380e30a62 0xc61b083950e49 0x1401080070006))) (q (q (w 0x860ae8808800f 0x1a01cc2650af9 0x2e42002c0050042 0x60c05a813902f2) (w 0x149400c4007826e 0x5aa00cc0050006 0x56c001818b0046 0x11f443189f28043)) (q (w 0xea43d387711042 0x84001863f00f6 0xc8200cc0050032 0x129c2cf80e300d2) (w 0x4c002815b0032 0x1413b866e8027 0x4c16b40198006 0x4e00180050c7e))))))) (q (q (q (q (q (q (w 0x14001826b0cdd 0xc8c0ab80988043 0xc1b0879d0092 0xd840ab89f08047) (w 0x11e00680030f2e 0x1c01180150132 0x28f2003c021000a 0xee404f80df0b3e)) (q (w 0x56c001879d0092 0xa406f837a802b 0x5412d80e50092 0x4c00280030032) (w 0x79a00ac0070042 0x1e74024832302ae 0x33c3b5401986c2 0x21430e8349061e))) (q (q (w 0x1b8c36f887b0c7a 0x3945fc88ff0b2a 0x16ec2db824d099a 0xac1fd8047013e) (w 0x34c0068797022a 0x33400180050032 0x5400380210026 0x27c05e80e0801b)) (q (w 0xc3ce80490772 0x27c05e80dc8027 0x96c01580e500da 0x84003800d0026) (w 0x12001c0050006 0x22001c0030e1e 0x422002c37900f2 0x6340e34007899a)))) (q (q (q (w 0x4fc51c82a4801b 0x9a45f880028027 0x6642cd838e802b 0x277200cc091003e) (w 0x20b2010c00319fa 0x1ea403885af000e 0xc24d87d70e26 0x542003c3d70736)) (q (w 0x1c011c24d04c2 0xe8c0768082800f 0x8c1eb80211392 0x215c00a8cff000e) (w 0x31ea003c003106a 0x1e42b8007029e 0x2404d86f7023d 0x244677812906f2))) (q (q (w 0x1e003801c8047 0xc12f8c1d1731 0xa613081c0803b 0x24462a80870332) (w 0x35940ff88d28057 0x1262c080f4808f 0xd9419080290339 0x30c00d802505f2)) (q (w 0x6e1bc80910252 0x1bbc05188b90065 0xacc12f89dd003a 0x29400a801b0792) (w 0xc1728007012a 0x10a40f68b028037 0x2941bc8035064a 0x1c00d80030a62))))) (q (q (q (q (w 0x120200ec38d0037 0xac094402584c2 0x11a014c01b002a 0x240c290897509c6) (w 0x29400a80290792 0xb9400d80450912 0x113200ec003003a 0xc82014c2f9011e)) (q (w 0x2bc2e0802906ca 0x24409480870182 0x692014c53106f2 0x6c00e80290716) (w 0x6e001800705ca 0x6e00d89c113f9 0x229c4448a410045 0x126c49f86e30db2))) (q (q (w 0x2943d8877b04be 0xef432c401d8006 0xdbc06a89c50bba 0xa60038015034e) (w 0x74015c2e50f2e 0x28da00ec003002a 0x7cc37a8a5700aa 0x2b9c38186e9040a)) (q (w 0x9842718481002e 0x5414b804103b2 0x7424985210b2e 0x138c56f40178006) (w 0x2dc1ad81d904c2 0xb9400b82db05f2 0x165c00380150122 0xc00e84930a42)))) (q (q (q (w 0x1742408764802f 0x151400b887704c2 0x1c0a68015003a 0xb9401440178006) (w 0x5e00b801a803b 0xa60a680c710ed 0xd60038033802a 0x6c00b80070051)) (q (w 0x53c0154017802a 0x944ba40298006 0xc00a80290102 0x1642012c01b002e) (w 0x53400b80250a62 0xfdc00bc0070036 0xde4048800c8037 0xf4c04d802e801b))) (q (q (w 0xfc400686f703fe 0x1b8c453863d0046 0x1df4425849b0386 0x6c0038015014a) (w 0x3600180170f66 0x76001801d0035 0x1b8c45386f714f9 0x74425877d0386)) (q (w 0x1ecc00688230152 0x6c00b8007002a 0x6a003c01b0072 0xc3478007006a) (w 0x360818008800f 0x1e8200bc0070389 0x845e5401b8086 0x2ea00ec3d704be)))))) (q (q (q (q (q (w 0x9a40094021800e 0x20ba009c39f105a 0x841cf8013003a 0x4e00b80070036) (w 0x2c3c60984d11249 0x18bc5e587eb0e26 0x1bd42cb839b176e 0x1b7c30e86d91112)) (q (w 0x285c36b86b51b02 0x16342908007092a 0x4c00381810006 0x1c03d87f28027) (w 0xe7c03d882c803b 0x24544b8401d803a 0x1c4e4801d1796 0x2efa009c013002e))) (q (q (w 0x3b44cc401d800e 0x4e0098007002e 0x1f3c38580710ed5 0x541d580070fea) (w 0x29da00ac013003a 0x1dac50b86e30c7a 0xeac0018493000e 0x1c00a8017177e)) (q (w 0x3643d940138026 0x5e00386d2802b 0x1dcc003839f0ed5 0x1ecc0e787b0803b) (w 0x15c01387968043 0xb7c08684208047 0x45c34f841d0b8a 0x1fcc3ef8ac1001e)))) (q (q (q (w 0x2d1c4ee822f0e36 0x1ad437a88a71112 0x2df436b86e30db2 0x8c131825f127e) (w 0x165c24d8589000e 0x1c00d400f8006 0xdc05687d48047 0x5342f581c90a0a)) (q (w 0x89c5be84ed09b2 0x1b6444489dd0792 0x412012c25d127e 0x9a400582db0116) (w 0x1f7c0af80370c4a 0x8a404d83c9004a 0x8dc0cf89dd044e 0x229c31e888912d6))) (q (q (w 0x1b8c36c84d909da 0x58c12e893f16fa 0x126c003800f0046 0x2e001814d019a) (w 0x2c53e85690035 0x5c00e8013000e 0x3e0e783428017 0xec00781b91095)) (q (w 0x283c00a4007800e 0x5c005800714fa 0xc009801d0936 0x1c0198016800f) (w 0x1f2a003c79b0026 0x2e00387b300ee 0x1c32280a5086d 0x3e003864505ae))))) (q (q (q (q (w 0xc3c619835d0ec9 0x1ad46c083b500ee 0x163431485210926 0x10da009c0070006) (w 0x18f430e80130032 0x24fc36b86e30dbe 0x3c32286290926 0x75c0018007093e)) (q (w 0x4e003864505ae 0xc543ce825d16f9 0x1c249852109c6 0x1dc15940158006) (w 0x16e429e83fa802f 0x187424881890b7e 0x2d5c37186df114e 0x14843ce876702c6))) (q (q (w 0x18a400a800b0926 0x191400b8003000e 0x560038013001e 0x124c29085e3127d) (w 0x9c416b401d8006 0x1d9c169801d0f96 0x132200ec0070f92 0x3c009801d066a)) (q (w 0x4e00380150c8a 0x6a200ac00705e9 0x1ffc4bd85370362 0x5f40b786c50a7a) (w 0x1edc3ce80710016 0x1c00187c90e12 0x5dc46e89be803b 0x10dc04883790332)))) (q (q (q (w 0xb5c003801d002a 0x4c00786450ece 0x191400b8015800e 0x1334044401d800e) (w 0xf400e402383de 0x1c32280150992 0x138c130886a802b 0xc249858d0b2e)) (q (w 0x19840ca8454803b 0xb5c06d8025800e 0x1f2400e87cb075a 0x54009800f0c8a) (w 0x443bd401d800e 0x80c47f40278006 0x48c12a80270926 0x3c0098015003a))) (q (q (w 0x1c001858d0c8a 0x4e05286d2801f 0x3e2002c56d0009 0xc24984e30092) (w 0xde40bb81be802b 0x3f200ec9230122 0x2c39f4027800e 0x5e00b80268017)) (q (w 0x1c009c0130c51 0xa403887228053 0x5c39586ff0e4e 0x5c40054005800a) (w 0x160078857000a 0x1dc09580110ec9 0xc002802704ae 0x165400086e2801f)))))))))))) (q (q (q (q (q (q (w 0x3c39387230936 0xc0028589004e 0x4080800a8003 0x2e00887228003) (w 0x1cac37f82f70025 0xdf401382b300ee 0x160038003000a 0x140008197004d)) (q (w 0xcd4000c0070062 0xc2bf8220800b 0x4e01e8000801f 0x126c2d7802311fd) (w 0x1cfc08883d70e46 0x49c2c4800113da 0xc1d68027000a 0x954093800a802f))) (q (q (w 0xeb40138005002e 0x4404a400b8006 0x1400982550246 0x1cf2002c003004e) (w 0x1b4c052801d05ee 0x1439586ff035a 0x4013837d0016 0x600380310006)) (q (w 0x161bc81cb0355 0x1d9a005c0cd0001 0x29442e4011800e 0x512009c0070c52) (w 0x16ac3ce401782f2 0x14c000401d800e 0xdf43cf82f7177e 0x18f42d0801d061e)))) (q (q (q (w 0x4c67f8b570dc6 0x96409840238006 0x7410484930046 0xc0098cff0b42) (w 0x18441d5834a8047 0x2cac31e820900ca 0xc6c36c888900ea 0x2c5ab86e310f6)) (q (w 0x8c01f82b10006 0x2d5c36b86b5003a 0x124c2c485a119fe 0x1e72005c0030026) (w 0x19a011c0070276 0x42c5c987070826 0x1a9c21c8d81076e 0x3ac35a8889183a))) (q (q (w 0x153427084d10a92 0x1b64370820d03f2 0x23fc2d7860d0dae 0x83c50b88870756) (w 0xf5c011812704b2 0x124c005809b0166 0xc00985a10b12 0x2e000814f0002)) (q (w 0x60c04881b50019 0x8e12a88fe801b 0x9e005849f0301 0x1cc4013806f0001) (w 0x272450b86e30c7a 0xc0098cff0936 0x740068c2c804f 0x76003801319fe))))) (q (q (q (q (w 0x1e82014c5630f65 0xa41d58563001a 0x4c67f800b003a 0xd1450b400b804e) (w 0x1c001849b0f3a 0x340938022801b 0x4c013800b03fe 0xc2c48cff0936)) (q (w 0x1692005c001029e 0x2941b6400d81a2 0x35a009c0070c52 0x15a400c84bb031a) (w 0x1f2c009854500e2 0x443ce87090f6e 0x1c001800b06f2 0x72c012817a8023))) (q (q (w 0x4a408784bb0012 0xde400881cf07e6 0x4e00080030016 0x4c45d80050021) (w 0x18a405283588023 0x5ec0044013800e 0xde4094810f0976 0x18200cc0010006)) (q (w 0x32400c8351099a 0x22243b2877d0e06 0x151424985950db2 0x442c4837d0026) (w 0xd6200ec0030016 0x2c00e83f30252 0x18a4052801a803b 0x1584226401b800e)))) (q (q (q (w 0x5ec0d7814b0abe 0x4073800b031e 0xc24d81e88047 0x3ec00d8023004b) (w 0x44087838f0012 0x4314801d06f2 0x1ac0064023800e 0xde40088021147a)) (q (w 0xfc4314801d0936 0x8600380030016 0x22240ed815901fd 0x165437186d9114e) (w 0xf2400e849b0b12 0x2c00f862900a2 0x9e00380030042 0x1f84267800d151d))) (q (q (w 0xfc401080270e3a 0x18a40528023003e 0x7400583790022 0xc9c3d9400d800e) (w 0x1b8c31e830f0f3e 0x860018589135e 0x126c1be8019010a 0x344d786e30a8a)) (q (w 0xc008801d0b12 0x1ac00785ac8033 0x222436b86b50f66 0xf2431e830f0db2) (w 0x126c47f81071436 0x2c00f816d0536 0x16244d786e310f6 0x3e00180110412)))))) (q (q (q (q (w 0x1b5c35a82b100e1 0x2c00f863d061e 0x16244d786e30936 0x32ba011c0030022) (w 0x2cb42fa81a105d6 0x2b0434583090a46 0x41c00780230fc2 0x5b450d88ff0536)) (q (w 0x18741878019003e 0x1ad443d88a70c7a 0x26bc36b86e30dbe 0x1624005800d0412) (w 0xc00e849b0022 0x72c0a980b0801b 0x4a408784bb0012 0xde400681cf07e6))) (q (q (w 0x3600180010016 0x8dc0ac80150289 0x285c37188a70eca 0x440b6809b0026) (w 0x4001800d0166 0x564002400f8efa 0x285c37188a7046e 0x73c3148765007e)) (q (w 0x26c008800b001e 0x160038003001a 0x229c11b81590289 0x5b400d8b570dc6) (w 0x26c0598005039e 0x2c3148011001a 0x9400080070006 0x1e00280110036)))) (q (q (q (w 0x1c1be8021002d 0x2dc00480050022 0x462007c001001a 0x1cc44a401382a6) (w 0x6dc265824b0a6e 0x2e41bc832101d2 0x2dc004800f0026 0x3405980070a8a)) (q (w 0x3c0b080010006 0x360420640098016 0xf3c2c782950a42 0x49435a887b005a) (w 0x160c36b86e3023a 0xfc07c89af11fe 0x126c00382090012 0x3404d80b3000a))) (w 0x400185890022 0xa000c001029e 0x465b400383d6 0x30496)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2481618 : (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) p2481618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h84 h89 h91 h92 h93 h95 h105 h107 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4118,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1196,Z2374,Z3324⟩,⟨(R u7 Z340 7),Z1541,(R Z2619 u19 19),Z3666⟩,⟨Z702,(R Z1870 u108 108),Z2791,Z3897⟩,⟨Z909,(R u44 Z2130 44),(R u57 Z2925 57),Z3999⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4136,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1229 u84 84),Z2404,Z3388⟩,⟨Z450,(R (R Z1632 u28 28) u64 64),Z2660,Z3754⟩,⟨Z768,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2811,Z3939⟩,⟨(R (R Z995 u19 19) u28 28),(R u60 (R u44 Z2233 44) 60),Z3158,Z4022⟩⟩,⟨⟨⟨Z182,Z4156,Z182,Z182⟩,(R (R Z1339 u89 89) u122 122),Z2477,Z3528⟩,⟨Z486,Z1734,(R u37 Z2706 37),Z3823⟩,⟨Z797,(R u101 Z1938 101),Z2857,Z3959⟩,⟨Z1102,(R u101 Z2311 101),Z3211,(R Z4071 u107 107)⟩⟩,⟨⟨(R Z295 u69 69),Z1520,Z2560,Z3611⟩,⟨(R (R Z647 u69 69) u73 73),Z1787,Z2767,Z3863⟩,⟨Z873,Z2031,Z2891,Z3979⟩,⟨(R u7 Z1143 7),Z2354,Z3299,Z4099⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z4122,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,Z1200,Z2378,Z3335⟩,⟨(R u7 Z344 7),Z1545,Z2647,Z3690⟩,⟨(R u7 Z714 7),(R u37 Z1879 37),Z2795,Z3909⟩,⟨(R Z913 u84 84),(R u105 Z2148 105),(R u60 (R u57 Z3001 57) 60),Z4006⟩⟩,⟨⟨⟨Z87,(R Z4141 u107 107),Z87,Z87⟩,(R u57 Z1245 57),Z2418,Z3420⟩,⟨Z459,(R (R Z1655 u92 92) u95 95),(R u60 Z2665 60),Z3763⟩,⟨Z775,(R u37 Z1908 37),Z2829,Z3945⟩,⟨Z1050,(R u60 (R u44 Z2239 44) 60),(R (R Z3179 u58 58) u64 64),(R Z4026 u107 107)⟩⟩,⟨⟨⟨Z247,Z4161,Z247,Z247⟩,(R (R u93 (R Z1498 u89 89) 93) u125 125),Z2485,Z3545⟩,⟨(R u91 (R u75 Z525 75) 91),Z1752,(R u101 Z2742 101),Z3827⟩,⟨Z801,Z1958,Z2863,Z3965⟩,⟨Z1107,Z2329,(R Z3234 u64 64),Z4075⟩⟩,⟨⟨(R u7 Z316 7),(R u93 Z1529 93),(R Z2566 u58 58),Z3616⟩,⟨Z665,(R u44 Z1820 44),Z2771,Z3873⟩,⟨Z879,Z2051,Z2902,(R Z3985 u84 84)⟩,⟨(R u71 Z1165 71),Z2359,Z3306,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4128,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1205,Z2382,Z3353⟩,⟨(R u71 Z366 71),Z1563,Z2651,Z3710⟩,⟨(R u75 (R u71 Z736 71) 75),(R u37 Z1885 37),Z2799,Z3921⟩,⟨(R u91 (R u83 Z958 83) 91),(R (R Z2196 u11 11) u41 41),(R u57 Z3013 57),Z4010⟩⟩,⟨⟨⟨Z153,(R Z4146 u107 107),Z153,Z153⟩,(R (R Z1310 u28 28) u58 58),(R u44 Z2446 44),Z3471⟩,⟨Z478,(R u37 (R u1 Z1672 1) 37),Z2676,Z3780⟩,⟨Z785,(R u37 Z1912 37),Z2834,Z3950⟩,⟨(R u93 Z1058 93),Z2276,(R (R Z3184 u58 58) u64 64),Z4030⟩⟩,⟨⟨(R Z269 u5 5),Z1512,(R u57 Z2493 57),Z3564⟩,⟨(R u44 Z559 44),Z1756,Z2755,Z3833⟩,⟨Z808,(R u37 (R u7 Z1974 7) 37),(R Z2881 u64 64),Z3970⟩,⟨Z1116,Z2339,(R (R (R Z3259 u95 95) u123 123) u125 125),Z4081⟩⟩,⟨⟨(R u71 Z322 71),(R u93 Z1533 93),(R (R Z2589 u113 113) u122 122),Z3620⟩,⟨Z680,(R u44 Z1833 44),Z2777,Z3877⟩,⟨Z883,Z2055,Z2908,(R Z3990 u84 84)⟩,⟨Z1184,Z2366,(R Z3313 u124 124),Z4109⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4132 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1222,Z2389,Z3382⟩,⟨Z386,Z1608,(R u60 Z2655 60),Z3745⟩,⟨(R u75 (R u71 Z749 71) 75),(R u101 Z1892 101),Z2804,Z3929⟩,⟨(R (R Z991 u19 19) u28 28),(R u44 Z2228 44),(R u57 Z3110 57),Z4015⟩⟩,⟨⟨⟨Z160,Z4151,Z160,Z160⟩,(R (R Z1335 u89 89) u92 92),(R Z2459 u64 64),Z3510⟩,⟨Z482,Z1726,(R (R Z2697 u84 84) u124 124),Z3813⟩,⟨Z791,(R u101 Z1933 101),Z2843,Z3954⟩,⟨(R Z1072 u69 69),(R u37 Z2291 37),(R (R Z3206 u122 122) u125 125),Z4067⟩⟩,⟨⟨Z290,Z1516,Z2541,Z3570⟩,⟨(R (R Z598 u92 92) u108 108),(R Z1761 u97 97),Z2762,Z3859⟩,⟨Z864,(R u101 (R u71 Z2000 71) 101),(R Z2885 u64 64),Z3974⟩,⟨Z1127,Z2346,Z3292,Z4089⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1537,Z2594,Z3645⟩,⟨Z697,(R Z1866 u108 108),Z2784,Z3882⟩,⟨Z897,(R u121 (R u105 Z2096 105) 121),(R u57 Z2919 57),(R Z3994 u84 84)⟩,⟨Z1191,Z2370,Z3318,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4119,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1197,Z2375,Z3327⟩,⟨(R u7 Z341 7),Z1542,Z2626,Z3668⟩,⟨Z703,(R u37 Z1873 37),Z2792,(R Z3899 u84 84)⟩,⟨Z910,(R u44 Z2132 44),(R u57 Z2927 57),Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4138,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1231 u84 84),Z2408,Z3390⟩,⟨Z452,Z1646,(R u60 Z2661 60),Z3756⟩,⟨Z770,Z1905,Z2813,(R Z3940 u84 84)⟩,⟨(R Z996 u28 28),(R u60 (R u44 Z2235 44) 60),Z3166,Z4023⟩⟩,⟨⟨⟨Z185,Z4157,Z185,Z185⟩,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R Z2482 u108 108),Z3530⟩,⟨(R Z487 u73 73),Z1749,(R u37 Z2710 37),Z3824⟩,⟨Z798,(R u101 Z1939 101),Z2858,(R Z3960 u84 84)⟩,⟨Z1103,(R u105 (R u101 Z2313 101) 105),Z3226,Z4072⟩⟩,⟨⟨(R u7 Z305 7),(R Z1525 u29 29),(R Z2562 u58 58),Z3613⟩,⟨Z652,(R (R (R Z1813 u67 67) u97 97) u107 107),Z2768,Z3864⟩,⟨Z875,Z2033,Z2896,(R Z3980 u84 84)⟩,⟨(R u7 Z1149 7),Z2355,Z3300,Z4101⟩⟩⟩,⟨⟨⟨⟨Z35,Z4123,Z35,Z35⟩,Z1201,Z2379,Z3337⟩,⟨(R u71 Z361 71),Z1546,Z2648,Z3691⟩,⟨(R u7 Z719 7),(R u37 Z1880 37),Z2796,Z3915⟩,⟨(R Z914 u84 84),(R u105 Z2150 105),(R u60 (R u57 Z3002 57) 60),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4142 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1288,(R Z2430 u107 107),Z3452⟩,⟨Z460,(R Z1656 u95 95),Z2666,Z3773⟩,⟨Z777,(R u37 Z1909 37),Z2830,Z3946⟩,⟨(R u93 Z1051 93),(R u60 (R u44 Z2240 44) 60),(R (R Z3180 u58 58) u64 64),Z4027⟩⟩,⟨⟨⟨Z261,Z4163,Z261,Z261⟩,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R Z2486 u108 108),Z3548⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),Z1753,(R (R Z2748 u113 113) u125 125),Z3828⟩,⟨Z802,(R u37 (R u7 Z1962 7) 37),Z2872,Z3966⟩,⟨Z1109,Z2332,(R Z3235 u64 64),Z4077⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u93 Z1530 93),(R Z2567 u58 58),Z3617⟩,⟨Z675,Z1825,Z2772,Z3874⟩,⟨Z880,Z2052,Z2903,(R Z3987 u84 84)⟩,⟨(R u83 (R u71 Z1167 71) 83),Z2361,Z3310,(R Z4106 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4129,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1210,Z2383,Z3359⟩,⟨(R u71 Z367 71),(R (R Z1574 u27 27) u29 29),(R u60 Z2652 60),Z3713⟩,⟨(R u71 Z740 71),(R u37 (R Z1888 u5 5) 37),Z2800,(R Z3923 u107 107)⟩,⟨(R u91 (R u83 Z961 83) 91),(R u44 Z2224 44),(R u60 (R u44 Z3060 44) 60),Z4011⟩⟩,⟨⟨⟨Z155,Z4147,Z155,Z155⟩,(R (R Z1311 u28 28) u58 58),(R u44 Z2448 44),Z3472⟩,⟨Z479,(R u37 (R u1 Z1678 1) 37),Z2679,Z3783⟩,⟨Z787,(R u37 Z1913 37),Z2837,Z3951⟩,⟨(R u93 Z1060 93),(R u37 Z2278 37),Z3199,Z4032⟩⟩,⟨⟨(R Z270 u5 5),Z1513,(R u57 Z2497 57),Z3566⟩,⟨(R u44 Z564 44),Z1757,Z2757,Z3835⟩,⟨(R u83 (R u65 Z840 65) 83),(R u101 (R u71 Z1988 71) 101),Z2882,Z3971⟩,⟨Z1123,Z2341,(R (R (R Z3260 u95 95) u123 123) u125 125),Z4082⟩⟩,⟨⟨(R u71 Z330 71),(R u93 Z1534 93),(R (R Z2591 u113 113) u122 122),Z3632⟩,⟨Z682,(R u44 Z1836 44),Z2780,Z3879⟩,⟨Z884,Z2056,Z2909,(R (R Z3991 u84 84) u107 107)⟩,⟨Z1186,Z2367,(R Z3315 u124 124),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4133,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1223,Z2392,Z3384⟩,⟨Z440,(R (R Z1628 u28 28) u64 64),(R u60 Z2656 60),Z3746⟩,⟨Z758,(R u101 Z1895 101),Z2806,Z3931⟩,⟨(R (R Z992 u19 19) u28 28),(R u60 (R u44 Z2229 44) 60),(R u57 Z3111 57),Z4016⟩⟩,⟨⟨⟨Z161,Z4152,Z161,Z161⟩,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2463,Z3512⟩,⟨Z483,Z1728,(R (R Z2698 u84 84) u124 124),Z3816⟩,⟨Z794,(R u101 Z1934 101),Z2847,Z3955⟩,⟨Z1076,(R Z2299 u41 41),(R (R Z3207 u122 122) u125 125),Z4068⟩⟩,⟨⟨Z291,Z1517,Z2548,Z3602⟩,⟨(R u93 Z628 93),(R Z1763 u97 97),Z2764,Z3860⟩,⟨Z866,Z2011,Z2887,Z3975⟩,⟨Z1128,Z2348,Z3293,Z4091⟩⟩,⟨⟨Z334,Z1538,Z2615,Z3661⟩,⟨Z699,Z1867,Z2786,Z3883⟩,⟨Z899,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),(R u57 Z2920 57),(R Z3995 u84 84)⟩,⟨Z1193,Z2371,Z3319,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4120,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1198,Z2376,Z3328⟩,⟨(R u7 Z342 7),Z1543,(R u83 Z2627 83),Z3670⟩,⟨Z704,(R u37 Z1874 37),Z2793,Z3901⟩,⟨(R Z911 u84 84),Z2135,(R (R u57 (R Z2929 u41 41) 57) u58 58),Z4003⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4139,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1233 u84 84),Z2411,Z3412⟩,⟨Z454,(R (R Z1653 u92 92) u95 95),(R u60 Z2662 60),Z3757⟩,⟨Z772,(R u37 Z1906 37),Z2815,Z3941⟩,⟨Z1023,(R u44 Z2236 44),Z3168,Z4024⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z4158,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),(R Z2483 u108 108),Z3531⟩,⟨(R Z490 u73 73),Z1750,(R u101 Z2729 101),Z3825⟩,⟨Z799,(R u101 Z1940 101),Z2859,Z3961⟩,⟨Z1105,(R u101 Z2317 101),(R Z3232 u64 64),Z4073⟩⟩,⟨⟨(R u7 Z306 7),(R u93 Z1527 93),(R Z2563 u58 58),Z3614⟩,⟨Z657,(R (R (R Z1817 u67 67) u97 97) u107 107),Z2769,Z3866⟩,⟨Z877,Z2048,Z2899,(R Z3981 u84 84)⟩,⟨(R u71 Z1158 71),Z2356,Z3304,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4124,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1202,Z2380,Z3339⟩,⟨(R u71 Z363 71),Z1552,(R u60 Z2649 60),Z3696⟩,⟨(R u7 Z725 7),(R u37 Z1882 37),Z2797,Z3917⟩,⟨(R Z916 u84 84),(R u105 Z2152 105),(R u57 Z3010 57),Z4008⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4143 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1296,(R Z2434 u107 107),Z3458⟩,⟨Z462,(R (R Z1657 u92 92) u95 95),(R u60 Z2667 60),Z3776⟩,⟨Z778,(R u37 Z1910 37),Z2832,Z3948⟩,⟨(R u93 Z1054 93),(R u60 (R u44 Z2242 44) 60),(R (R Z3181 u58 58) u64 64),Z4028⟩⟩,⟨⟨⟨Z264,Z4164,Z264,Z264⟩,Z1500,(R Z2487 u108 108),Z3551⟩,⟨Z546,Z1754,Z2753,Z3829⟩,⟨Z803,(R u37 (R u7 Z1971 7) 37),Z2875,Z3968⟩,⟨Z1112,Z2333,(R Z3236 u64 64),Z4078⟩⟩,⟨⟨(R u71 Z320 71),(R u93 Z1531 93),Z2580,Z3618⟩,⟨Z676,(R u44 Z1829 44),Z2773,Z3875⟩,⟨Z881,Z2053,Z2906,(R Z3988 u84 84)⟩,⟨(R u71 Z1171 71),Z2362,(R Z3311 u124 124),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4130,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1212,Z2385,Z3373⟩,⟨(R u71 Z368 71),(R (R Z1579 u27 27) u29 29),Z2653,Z3716⟩,⟨(R u75 (R u71 Z742 71) 75),(R u101 Z1889 101),Z2802,Z3925⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),(R u60 (R u44 Z2226 44) 60),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4012⟩⟩,⟨⟨⟨Z157,Z4148,Z157,Z157⟩,(R (R Z1312 u28 28) u58 58),Z2450,Z3488⟩,⟨Z480,Z1712,Z2685,Z3784⟩,⟨Z788,(R u37 Z1915 37),Z2839,(R Z3952 u107 107)⟩,⟨(R u93 Z1064 93),(R u37 Z2284 37),Z3200,Z4033⟩⟩,⟨⟨Z285,Z1514,(R u57 Z2499 57),Z3568⟩,⟨(R u75 Z573 75),Z1758,Z2758,Z3854⟩,⟨(R u65 Z843 65),(R u101 (R u71 Z1997 71) 101),(R Z2883 u64 64),(R Z3972 u107 107)⟩,⟨Z1124,Z2343,(R (R Z3262 u95 95) u123 123),Z4085⟩⟩,⟨⟨(R u71 Z331 71),(R u93 Z1535 93),(R (R Z2592 u113 113) u122 122),Z3633⟩,⟨Z685,Z1845,Z2781,Z3880⟩,⟨Z887,Z2057,Z2910,(R Z3992 u84 84)⟩,⟨Z1187,Z2368,(R Z3316 u124 124),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4134,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1224,Z2394,Z3385⟩,⟨Z443,(R (R Z1629 u28 28) u64 64),(R u60 Z2658 60),Z3752⟩,⟨Z761,(R u101 Z1896 101),Z2807,Z3935⟩,⟨(R Z993 u19 19),(R u44 Z2230 44),(R u57 Z3116 57),Z4019⟩⟩,⟨⟨⟨Z163,Z4153,Z163,Z163⟩,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2465,Z3515⟩,⟨Z484,Z1729,Z2700,Z3820⟩,⟨Z795,(R u101 Z1936 101),Z2850,Z3956⟩,⟨Z1097,(R u101 Z2304 101),(R Z3208 u125 125),Z4069⟩⟩,⟨⟨Z292,Z1518,Z2554,Z3604⟩,⟨(R u93 Z635 93),Z1765,Z2765,Z3861⟩,⟨Z868,Z2025,Z2888,Z3976⟩,⟨(R u7 Z1137 7),Z2349,Z3294,Z4093⟩⟩,⟨⟨(R u7 Z338 7),Z1539,(R Z2616 u19 19),Z3663⟩,⟨Z700,(R Z1868 u108 108),Z2788,Z3886⟩,⟨Z907,Z2117,(R u57 Z2922 57),(R Z3997 u84 84)⟩,⟨Z1194,Z2372,Z3321,(R Z4116 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4121,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1199,Z2377,Z3333⟩,⟨(R u7 Z343 7),Z1544,(R (R Z2641 u113 113) u123 123),Z3689⟩,⟨(R u7 Z713 7),(R u37 Z1875 37),Z2794,Z3903⟩,⟨(R Z912 u84 84),(R (R Z2142 u41 41) u58 58),(R u60 (R u57 Z3000 57) 60),Z4005⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4140 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1244 57),Z2412,Z3415⟩,⟨Z457,(R (R Z1654 u92 92) u95 95),(R u60 Z2664 60),Z3762⟩,⟨Z774,(R u37 Z1907 37),Z2824,Z3942⟩,⟨(R (R Z1049 u5 5) u29 29),(R u60 (R u44 Z2237 44) 60),Z3178,Z4025⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4160,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R (R (R u93 Z1497 93) u95 95) u125 125),(R Z2484 u108 108),Z3534⟩,⟨(R Z491 u73 73),Z1751,(R u101 Z2736 101),Z3826⟩,⟨Z800,Z1957,Z2860,Z3962⟩,⟨Z1106,(R u105 (R u101 Z2320 101) 105),(R Z3233 u64 64),Z4074⟩⟩,⟨⟨(R u7 Z315 7),(R u93 Z1528 93),(R Z2565 u58 58),Z3615⟩,⟨Z663,Z1818,Z2770,Z3868⟩,⟨Z878,Z2049,Z2900,(R Z3984 u84 84)⟩,⟨(R u83 (R u71 Z1161 71) 83),Z2358,Z3305,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4125,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1203,Z2381,Z3352⟩,⟨(R u71 Z365 71),Z1562,Z2650,Z3708⟩,⟨(R u71 Z733 71),(R u37 Z1883 37),Z2798,Z3918⟩,⟨(R u91 (R u83 Z954 83) 91),(R (R Z2169 u108 108) u122 122),(R u57 Z3011 57),(R Z4009 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4145 u107 107),Z141,Z141⟩,Z1305,Z2435,Z3469⟩,⟨Z477,(R u37 (R u1 Z1666 1) 37),Z2674,Z3778⟩,⟨Z780,(R u37 Z1911 37),Z2833,Z3949⟩,⟨Z1056,(R u60 (R u44 Z2243 44) 60),(R Z3183 u58 58),Z4029⟩⟩,⟨⟨⟨Z267,Z4167,Z267,Z267⟩,Z1511,(R u57 Z2490 57),Z3563⟩,⟨Z557,Z1755,Z2754,Z3830⟩,⟨Z804,(R u37 (R u7 Z1973 7) 37),(R Z2880 u64 64),Z3969⟩,⟨Z1113,Z2335,(R (R Z3258 u123 123) u125 125),Z4079⟩⟩,⟨⟨(R u71 Z321 71),(R u93 Z1532 93),(R (R Z2588 u113 113) u122 122),Z3619⟩,⟨Z679,Z1831,Z2776,Z3876⟩,⟨Z882,Z2054,Z2907,(R Z3989 u84 84)⟩,⟨Z1182,Z2365,(R Z3312 u124 124),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4131,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1217,Z2388,Z3380⟩,⟨(R u71 Z370 71),Z1606,Z2654,Z3733⟩,⟨(R u71 Z746 71),(R u101 Z1891 101),Z2803,Z3927⟩,⟨Z982,(R u44 Z2227 44),(R u57 Z3106 57),Z4013⟩⟩,⟨⟨⟨Z158,Z4149,Z158,Z158⟩,(R (R Z1314 u28 28) u58 58),(R u44 Z2453 44),Z3509⟩,⟨Z481,Z1724,(R (R Z2695 u84 84) u124 124),Z3787⟩,⟨Z790,(R u101 Z1932 101),Z2841,Z3953⟩,⟨(R u93 Z1067 93),(R u37 Z2285 37),(R (R Z3205 u122 122) u125 125),Z4065⟩⟩,⟨⟨Z287,Z1515,Z2511,Z3569⟩,⟨Z583,(R Z1760 u97 97),Z2760,Z3858⟩,⟨(R u83 (R u65 Z849 65) 83),(R u101 (R u71 Z1999 71) 101),(R Z2884 u64 64),Z3973⟩,⟨Z1126,Z2345,(R (R (R Z3263 u95 95) u123 123) u125 125),(R Z4087 u107 107)⟩⟩,⟨⟨(R u71 Z332 71),(R u93 Z1536 93),(R Z2593 u122 122),Z3635⟩,⟨Z687,(R Z1865 u108 108),Z2783,Z3881⟩,⟨Z895,Z2059,Z2911,(R Z3993 u84 84)⟩,⟨Z1189,Z2369,Z3317,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4135,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1228,Z2401,Z3386⟩,⟨Z446,(R (R Z1631 u28 28) u64 64),Z2659,Z3753⟩,⟨Z764,(R u101 Z1901 101),Z2808,Z3937⟩,⟨(R (R Z994 u19 19) u28 28),(R u60 (R u44 Z2231 44) 60),(R u57 Z3117 57),Z4020⟩⟩,⟨⟨⟨Z178,Z4154,Z178,Z178⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2470,Z3519⟩,⟨Z485,Z1732,(R u37 Z2703 37),Z3821⟩,⟨Z796,(R u101 Z1937 101),Z2855,Z3958⟩,⟨Z1098,(R u105 (R u101 Z2307 101) 105),(R (R Z3209 u122 122) u125 125),Z4070⟩⟩,⟨⟨Z293,Z1519,Z2557,Z3610⟩,⟨(R u93 Z641 93),Z1773,Z2766,Z3862⟩,⟨Z869,Z2028,Z2890,Z3978⟩,⟨(R u7 Z1139 7),Z2351,Z3298,Z4095⟩⟩,⟨⟨(R u7 Z339 7),Z1540,(R Z2618 u19 19),Z3665⟩,⟨Z701,(R Z1869 u108 108),Z2790,Z3895⟩,⟨Z908,(R u44 Z2128 44),(R u57 Z2923 57),(R Z3998 u84 84)⟩,⟨Z1195,Z2373,Z3322,(R Z4117 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2481618 ok2481618)
