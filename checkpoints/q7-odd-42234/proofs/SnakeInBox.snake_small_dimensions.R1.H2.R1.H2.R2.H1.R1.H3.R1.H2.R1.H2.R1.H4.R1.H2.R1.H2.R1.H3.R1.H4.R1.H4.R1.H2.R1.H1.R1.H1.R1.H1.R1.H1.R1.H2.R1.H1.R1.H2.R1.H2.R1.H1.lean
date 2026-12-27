import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2312686 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342661) (lf 286739) (lf 286739)) (lf 4094009381) (lf 13758980293) (lf 16040960227)) (node (node (lf 47832447049751) (lf 3375481) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973036711974) (lf 1531270608053633044) (lf 16040911023)) (node (node (lf 12684861595) (lf 117659958689846) (lf 12684861595) (lf 12684861595)) (lf 4228341815) (lf 139103053766861) (lf 8255135803)) (node (lf 125355869642914) (lf 125908377182403) (lf 13134550210374361710628) (lf 3162383))) (node (node (node (lf 147339658756124) (lf 3473749) (lf 147339658756124) (lf 147339658756124)) (lf 3288719399) (lf 7449731147) (lf 68727060930661)) (node (node (lf 963870386017198226) (lf 3473789) (lf 963870386017198226) (lf 963870386017198226)) (lf 101717107875993) (lf 1540282755446358086) (lf 132507192107241)) (node (node (lf 4228112407) (lf 139650460008506) (lf 4228112407) (lf 4228112407)) (lf 105015911309487) (lf 6376054815) (lf 69827243663455)) (node (lf 100617059377319) (lf 118211393151171) (lf 56631493189671) (lf 3375385))) (node (node (node (lf 3422773267) (lf 3440993) (lf 3422773267) (lf 3422773267)) (lf 16040452263) (lf 7583965263) (lf 16980484301)) (node (node (lf 7969822190145161560200) (lf 119856968712216) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 94905178124557991190806554) (lf 16711885015) (lf 9445818463007429755056)) (node (node (lf 2214830105) (lf 125358956118106) (lf 2214830105) (lf 2214830105)) (lf 175926021685280) (lf 140202699579551) (lf 141304359002361)) (node (lf 10920940892388331913224) (lf 15638077637) (lf 1908841) (lf 3424553))) (node (node (node (lf 1243008891927830546) (lf 3285391) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 131953275027624) (lf 6107586579) (lf 69826438291535)) (node (node (lf 102815008776339) (lf 136350717116456) (lf 102815008776339) (lf 102815008776339)) (lf 1548349) (lf 122610379350219) (lf 25233924200)) (node (node (lf 12013854883) (lf 139654083887216) (lf 12013854883) (lf 12013854883)) (lf 13624729795) (lf 6913024067) (lf 3350935)) (node (lf 11745468587) (lf 13893214411) (lf 16175145191) (lf 3391803)))) (node (node (node (node (lf 1335443) (lf 3342663) (lf 1335443) (lf 1335443)) (lf 11879686315) (lf 14832771277) (lf 15906660523)) (node (node (lf 87421443301523) (lf 3473785) (lf 87421443301523) (lf 87421443301523)) (lf 101717107957927) (lf 119311307415701) (lf 140203773452463)) (node (node (lf 14832378013) (lf 131953610063926) (lf 14832378013) (lf 14832378013)) (lf 4228309039) (lf 1135028616763703500) (lf 1711436586065690684)) (node (lf 56627600613411) (lf 1026937276964839618) (lf 128108474179749) (lf 3293455))) (node (node (node (lf 13691617436) (lf 3408215) (lf 13691617436) (lf 13691617436)) (lf 4228243495) (lf 14027448523) (lf 68727060930605)) (node (node (lf 18143619768341) (lf 3383707) (lf 18143619768341) (lf 18143619768341)) (lf 101717040758936) (lf 12617996332616565440534) (lf 141303419363561)) (node (node (lf 10805829787) (lf 126458065109076) (lf 10805829787) (lf 10805829787)) (lf 140200551866527) (lf 52232909938719) (lf 1720444884832075838)) (node (lf 127005338427555) (lf 1035945575865442498) (lf 13208337187768711561254) (lf 3162395))) (node (node (node (lf 12013707411) (lf 3539297) (lf 12013707411) (lf 12013707411)) (lf 3288719401) (lf 16174948559) (lf 132507057823917)) (node (node (lf 50031738724379) (lf 136349643374616) (lf 50031738724379) (lf 50031738724379)) (lf 103916399648939) (lf 14564368537) (lf 811091)) (node (node (lf 10805821592) (lf 139652607492186) (lf 10805821592) (lf 10805821592)) (lf 4765294659) (lf 1144036915530023070) (lf 141304291885304)) (node (lf 101716168319113) (lf 15637979273) (lf 66528037642343) (lf 3309867))) (node (node (node (lf 85772108734610) (lf 3408241) (lf 85772108734610) (lf 85772108734610)) (lf 3691405331) (lf 14295916691) (lf 13503584176538181550126)) (node (node (lf 837756402579759250) (lf 1523770) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860077) (lf 122610245066955) (lf 141303956054201)) (node (lf 8338730055520019054755) (lf 8338874188302428700867) (lf 15369789635) (lf 3514795)) (node (lf 102816082649251) (lf 13893198019) (lf 15638257833) (lf 3277119)))) (node (node (node (node (lf 1122313) (lf 3260747) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 15906611405) (lf 16040681643)) (node (node (lf 118208171548823) (lf 3195259) (lf 118208171548823) (lf 118208171548823)) (lf 105015642841239) (lf 990910679573217428) (lf 62129856946225)) (node (node (lf 8117414157133615939732) (lf 116560715481146) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8523341855) (lf 1135028616360984732) (lf 141304224653501)) (node (lf 56628003266595) (lf 1468220762757849154) (lf 1044961022799544484) (lf 3195157))) (node (node (node (lf 1695919) (lf 3359067) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 13893198023) (lf 13429788193594314162220)) (node (node (lf 101715094462613) (lf 3506559) (lf 101715094462613) (lf 101715094462613)) (lf 1531963) (lf 999917878962176198) (lf 141303419347121)) (node (node (lf 12819095707) (lf 139652204838996) (lf 12819095707) (lf 12819095707)) (lf 1144019321196298414) (lf 69825364418591) (lf 141304358887647)) (node (lf 1035923583082487970) (lf 13356277897) (lf 131407277777063) (lf 3522847))) (node (node (node (lf 14161207443) (lf 3359079) (lf 14161207443) (lf 14161207443)) (lf 7583703085) (lf 5839167571) (lf 139104127590573)) (node (node (lf 10404224882845128286226) (lf 100066832859176) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015911276699) (lf 1794139) (lf 1859795)) (node (node (lf 3422855203) (lf 138553766936676) (lf 3422855203) (lf 3422855203)) (lf 5570617411) (lf 23623090208) (lf 3162371)) (node (lf 8560118009301034123428) (lf 1044949476048404616) (lf 62129454227497) (lf 3309873))) (node (node (node (lf 1237015) (lf 3506545) (lf 1237015) (lf 1237015)) (lf 12282388643) (lf 14698569923) (lf 16175194287)) (node (node (lf 1286173) (lf 1867876) (lf 1286173) (lf 1286173)) (lf 11658900734477227884572) (lf 999920078253867210) (lf 140754200232120)) (node (lf 55528357437477) (lf 55531042086981) (lf 15504007331) (lf 3211529)) (node (lf 837765199746654370) (lf 1679437) (lf 16712016101) (lf 3440961)))) (node (node (node (node (lf 11275534473) (lf 3342673) (lf 11275534473) (lf 11275534473)) (lf 15906349229) (lf 5436465223) (lf 130857723052202)) (node (node (lf 118209782145171) (lf 3375485) (lf 118209782145171) (lf 118209782145171)) (lf 855785096552530070) (lf 1761367) (lf 13577312605488510992432)) (node (node (lf 4228128799) (lf 126456320278586) (lf 4228128799) (lf 4228128799)) (lf 69823216705567) (lf 8523604059) (lf 140754468700348)) (node (lf 10847144907794660253730) (lf 15503777987) (lf 61029942616163) (lf 3162391))) (node (node (node (lf 1812111379) (lf 3318163) (lf 1812111379) (lf 1812111379)) (lf 11745452199) (lf 16040714439) (lf 16175177901)) (node (node (lf 7969714099905612644488) (lf 100065759117336) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 32439015923739) (lf 999917328870719638) (lf 9445818464107210014896)) (node (node (lf 14966841503) (lf 131955757547606) (lf 14966841503) (lf 14966841503)) (lf 4228358193) (lf 122610245099679) (lf 140754603065566)) (node (lf 26940786663461) (lf 15638143175) (lf 8781695141208057757862) (lf 3227943))) (node (node (node (lf 1220629) (lf 3506535) (lf 1220629) (lf 1220629)) (lf 132503030849709) (lf 6107619411) (lf 62129856897103)) (node (node (lf 120407194837147) (lf 119858042454056) (lf 120407194837147) (lf 120407194837147)) (lf 855787295844221082) (lf 12765696389844702937114) (lf 2039929)) (node (node (lf 11208532131) (lf 138553901154406) (lf 11208532131) (lf 11208532131)) (lf 13356277955) (lf 1859683) (lf 3227907)) (node (lf 8560118009301034107016) (lf 1663051) (lf 136904835916005) (lf 3473719))) (node (node (node (lf 47830836387863) (lf 3473779) (lf 47830836387863) (lf 47830836387863)) (lf 837769598262853778) (lf 46734814781461) (lf 140203907735759)) (node (node (lf 4093911069) (lf 2064508) (lf 4093911069) (lf 4093911069)) (lf 138551150198956) (lf 999919527894007962) (lf 8389615707)) (node (lf 125905692565667) (lf 14295802051) (lf 59930162520133) (lf 3244301)) (node (lf 7315234859) (lf 5436448837) (lf 136905372803241) (lf 3391811))))) (node (node (node (node (node (lf 548883) (lf 3162439) (lf 548883) (lf 548883)) (lf 7315234853) (lf 14832738507) (lf 16040960203)) (node (node (lf 10256632915856673923090) (lf 3408249) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 1396149973036711958) (lf 186922681532436) (lf 17114718415)) (node (node (lf 14832345243) (lf 119858981978166) (lf 14832345243) (lf 14832345243)) (lf 4228341807) (lf 139103053766813) (lf 13946306041455445753914)) (node (lf 125355869667493) (lf 14295867589) (lf 13134568226422339960868) (lf 3211535))) (node (node (node (lf 1417373) (lf 3490133) (lf 1417373) (lf 1417373)) (lf 4228259887) (lf 6375989319) (lf 62129722662989)) (node (node (lf 963870386419859607) (lf 3506557) (lf 963870386419859607) (lf 963870386419859607)) (lf 136901614297257) (lf 1540282755446358038) (lf 141303419363565)) (node (node (lf 6375596055) (lf 117661971955796) (lf 6375596055) (lf 6375596055)) (lf 105015911309471) (lf 8523604047) (lf 69827243663423)) (node (lf 127005338443943) (lf 127007486173379) (lf 61029808136231) (lf 3424537))) (node (node (node (lf 82814444134824463330082835) (lf 3473761) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040583343) (lf 7583965261) (lf 16980484269)) (node (node (lf 1269787) (lf 125354526933016) (lf 1269787) (lf 1269787)) (lf 105016045559987) (lf 14564384921) (lf 1007715)) (node (node (lf 270365) (lf 126458467762266) (lf 270365) (lf 270365)) (lf 175926021586976) (lf 1144036915530088654) (lf 141304359002353)) (node (lf 92919941079177) (lf 14027366537) (lf 62129454243941) (lf 3457321))) (node (node (node (lf 117108257235091) (lf 3309935) (lf 117108257235091) (lf 117108257235091)) (lf 1466419) (lf 14430150867) (lf 69826438291503)) (node (node (lf 120407194820755) (lf 138549740404776) (lf 120407194820755) (lf 120407194820755)) (lf 4094124077) (lf 122610379350171) (lf 25233924200)) (node (node (lf 15235080355) (lf 138555109113976) (lf 15235080355) (lf 15235080355)) (lf 14161600707) (lf 6913024035) (lf 3416479)) (node (lf 102815948431523) (lf 13758980291) (lf 132506789404841) (lf 3522875)))) (node (node (node (node (lf 1597587) (lf 3162443) (lf 1597587) (lf 1597587)) (lf 11611234469) (lf 15906513101) (lf 15906463915)) (node (node (lf 100615582834835) (lf 3506553) (lf 100615582834835) (lf 100615582834835)) (lf 101717107957911) (lf 121510330671253) (lf 9372026984762097385646)) (node (node (lf 12684861589) (lf 136351656640566) (lf 12684861589) (lf 12684861589)) (lf 4228309023) (lf 995415378645057692) (lf 208915598884924)) (node (lf 30239724216359) (lf 1630279) (lf 130307497435301) (lf 3326223))) (node (node (node (lf 148439304618014) (lf 3424599) (lf 148439304618014) (lf 148439304618014)) (lf 7449468967) (lf 14027448519) (lf 68726792429645)) (node (node (lf 13745439023113) (lf 3408255) (lf 13745439023113) (lf 13745439023113)) (lf 136351858475176) (lf 122610110881943) (lf 132507192074417)) (node (node (lf 12819112095) (lf 131955623329876) (lf 12819112095) (lf 12819112095)) (lf 140200551833775) (lf 69825364451407) (lf 1720444884831944766)) (node (lf 127005875298467) (lf 14027382981) (lf 13208364209916567142438) (lf 3195163))) (node (node (node (lf 14161191059) (lf 3391845) (lf 14161191059) (lf 14161191059)) (lf 7583703087) (lf 16174948557) (lf 139104396091597)) (node (node (lf 50029859659795) (lf 138548666662936) (lf 50029859659795) (lf 50029859659795)) (lf 103916399648923) (lf 136903762026649) (lf 811059)) (node (node (lf 10805805208) (lf 126459138850916) (lf 10805805208) (lf 10805805208)) (lf 5033730115) (lf 1144036915261587614) (lf 141304291885296)) (node (lf 128105521160357) (lf 14564335753) (lf 62129454243881) (lf 3457325))) (node (node (node (lf 116558434312338) (lf 3441009) (lf 116558434312338) (lf 116558434312338)) (lf 3959840803) (lf 14698602707) (lf 16175194343)) (node (node (lf 981871590655615122) (lf 1736788) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570860061) (lf 122610245066907) (lf 136904835801273)) (node (lf 1351717) (lf 1613893) (lf 15369789603) (lf 3547567)) (node (lf 11745452195) (lf 14698537163) (lf 136905372803301) (lf 3350935)))) (node (node (node (node (lf 17716936713) (lf 3342667) (lf 17716936713) (lf 17716936713)) (lf 12685025453) (lf 8707854109071898132676) (lf 15235375275)) (node (node (lf 118209782161559) (lf 3219847) (lf 118209782161559) (lf 118209782161559)) (lf 100617327796375) (lf 972894631594852500) (lf 62129856716849)) (node (node (lf 1302559) (lf 117660227125306) (lf 1302559) (lf 1302559)) (lf 34638576148527) (lf 1826911) (lf 141304224522429)) (node (lf 56628540137507) (lf 1468229558850871362) (lf 1062975421309026468) (lf 3227925))) (node (node (node (lf 13825851550) (lf 3391835) (lf 13825851550) (lf 13825851550)) (lf 11879702695) (lf 14966972619) (lf 16175177957)) (node (node (lf 101715094462601) (lf 3539327) (lf 101715094462601) (lf 101715094462601)) (lf 34638710399027) (lf 999917878962176150) (lf 141303419314385)) (node (node (lf 14966579355) (lf 119861129461846) (lf 14966579355) (lf 14966579355)) (lf 1144019321196298398) (lf 105785658223678075989245982) (lf 141304358887615)) (node (lf 1035927981531660455) (lf 14564335815) (lf 131407143297191) (lf 3178789))) (node (node (node (lf 12013756563) (lf 3408231) (lf 12013756563) (lf 12013756563)) (lf 7583703081) (lf 6107603027) (lf 9298240007367613317292)) (node (node (lf 10404368998033204142098) (lf 102265856147496) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911211163) (lf 12765696389844703002698) (lf 1859763)) (node (node (lf 2886000675) (lf 139653278580836) (lf 2886000675) (lf 2886000675)) (lf 6644359235) (lf 193520355377184) (lf 3187075)) (node (lf 8560081976655523119240) (lf 1044953874094915720) (lf 66527500738601) (lf 3359031))) (node (node (node (lf 30238247673875) (lf 3359091) (lf 30238247673875) (lf 30238247673875)) (lf 12282388627) (lf 14698569875) (lf 140203907735783)) (node (node (lf 1946378261) (lf 1884262) (lf 1946378261) (lf 1946378261)) (lf 139100906021037) (lf 999920078253867162) (lf 136904768684216)) (node (lf 1315075283132653602) (lf 1459212463857246274) (lf 1859779) (lf 3227913)) (node (lf 1417261) (lf 5436448843) (lf 136904835899561) (lf 3506497)))) (node (node (node (node (lf 368669) (lf 3375445) (lf 368669) (lf 368669)) (lf 8707709976289488486564) (lf 6376005711) (lf 129757540335786)) (node (node (lf 118209782210711) (lf 3391869) (lf 118209782210711) (lf 118209782210711)) (lf 828762948696850582) (lf 52232641470535) (lf 13577312605488510795824)) (node (node (lf 6375612447) (lf 131953878499386) (lf 6375612447) (lf 6375612447)) (lf 69823216672815) (lf 6376087583) (lf 139104060407996)) (node (lf 96218610196643) (lf 14430101703) (lf 57731273252903) (lf 3227927))) (node (node (node (lf 3422724115) (lf 3342687) (lf 3422724115) (lf 3422724115)) (lf 12819226795) (lf 16040845519) (lf 16980484325)) (node (node (lf 7969822190145161576596) (lf 102264782405656) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 94902964506261946789871642) (lf 14564384981) (lf 8892402629997261095088)) (node (node (lf 8191210140627843104918) (lf 136353804124246) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4228358177) (lf 140202699612367) (lf 140754603065534)) (node (lf 57727649128457) (lf 14564253833) (lf 1044962122311188646) (lf 3309863))) (node (node (node (lf 46730922074131) (lf 3539303) (lf 46730922074131) (lf 46730922074131)) (lf 132503030849705) (lf 5839151171) (lf 62129856897071)) (node (node (lf 102814874558611) (lf 125355600674856) (lf 102814874558611) (lf 102814874558611)) (lf 855787295844155546) (lf 12765696388194831515674) (lf 25233924200)) (node (node (lf 11476967587) (lf 139653412798566) (lf 11476967587) (lf 11476967587)) (lf 13624713411) (lf 6913040483) (lf 3260675)) (node (lf 1400875) (lf 1486230763086635074) (lf 15638257893) (lf 3506487))) (node (node (node (lf 47832447000599) (lf 3506547) (lf 47832447000599) (lf 47832447000599)) (lf 1499191) (lf 186922681647172) (lf 140203907735727)) (node (node (lf 4093878293) (lf 2080894) (lf 4093878293) (lf 4093878293)) (lf 138551150198940) (lf 121510733455565) (lf 8389615675)) (node (lf 125905692598437) (lf 15369543875) (lf 59930162274341) (lf 3260685)) (node (lf 3288703013) (lf 7315529805) (lf 16175145129) (lf 3490115))))) (node (node (node (node (node (lf 548899) (lf 3211591) (lf 548899) (lf 548899)) (lf 7315365933) (lf 15906480331) (lf 16040960171)) (node (node (lf 10256777031044749778962) (lf 3424633) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 1396146124410372118) (lf 119311307530389) (lf 17114718383)) (node (node (lf 10805813397) (lf 125356540198966) (lf 10805813397) (lf 10805813397)) (lf 4228341791) (lf 139103053717709) (lf 2072701)) (node (lf 1368103) (lf 15369609413) (lf 128108474425541) (lf 3244303))) (node (node (node (lf 1679517) (lf 3539285) (lf 1679517) (lf 1679517)) (lf 7449485359) (lf 7449731143) (lf 62129722662957)) (node (node (lf 963870386419851410) (lf 3539325) (lf 963870386419851410) (lf 963870386419851410)) (lf 136901614297241) (lf 1540278906820018198) (lf 132507192107217)) (node (node (lf 6375858207) (lf 119860995244116) (lf 6375858207) (lf 6375858207)) (lf 140200551866551) (lf 8523603999) (lf 69826438225983)) (node (lf 127005875314855) (lf 127008023044291) (lf 13208364209916567371846) (lf 3490073))) (node (node (node (lf 10134659219) (lf 3490145) (lf 10134659219) (lf 10134659219)) (lf 8781505959783715651750) (lf 1513271052884099148) (lf 139104396091621)) (node (node (lf 32437673631771) (lf 126454038577176) (lf 32437673631771) (lf 32437673631771)) (lf 105016045559979) (lf 136903762043033) (lf 1007699)) (node (node (lf 270361) (lf 136354072559706) (lf 270361) (lf 270361)) (lf 175925887369248) (lf 1004422578034032798) (lf 141304358969585)) (node (lf 101716168335497) (lf 15638143173) (lf 66527500755045) (lf 3522857))) (node (node (node (lf 117108525670547) (lf 3342703) (lf 117108525670547) (lf 117108525670547)) (lf 3959873587) (lf 14698586323) (lf 13503521126143398363182)) (node (node (lf 120409073901723) (lf 139649252048936) (lf 120409073901723) (lf 120409073901723)) (lf 4094124061) (lf 121510733439179) (lf 141303956185305)) (node (node (lf 12013887651) (lf 139654620758136) (lf 12013887651) (lf 12013887651)) (lf 15235342531) (lf 15504023779) (lf 3449251)) (node (lf 11611234467) (lf 14698520779) (lf 16712016103) (lf 3277117)))) (node (node (node (node (lf 1597603) (lf 3195211) (lf 1597603) (lf 1597603)) (lf 12684992683) (lf 14832738501) (lf 16040878283)) (node (node (lf 118207768879251) (lf 3539321) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091735) (lf 990910679573217476) (lf 1974385)) (node (node (lf 14832345237) (lf 138550679928886) (lf 14832345237) (lf 14832345237)) (lf 8523341879) (lf 1135028616763703452) (lf 208915598770236)) (node (lf 56628003282983) (lf 56630687883331) (lf 1062977070778040516) (lf 3522835))) (node (node (node (lf 1433759) (lf 3473751) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 14966989007) (lf 68726792429613)) (node (node (lf 1261025489527685140) (lf 3441023) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 136351858475160) (lf 122609976631447) (lf 141303419363537)) (node (node (lf 14966595743) (lf 136353669906516) (lf 14966595743) (lf 14966595743)) (lf 140200551833759) (lf 69825364451359) (lf 1720444884026638398)) (node (lf 127005875364007) (lf 14564253893) (lf 128108608643271) (lf 3277083))) (node (node (node (lf 10403111059) (lf 3424613) (lf 10403111059) (lf 10403111059)) (lf 3288703017) (lf 131955422773452) (lf 139104396091565)) (node (node (lf 50031738740763) (lf 139648178307096) (lf 50031738740763) (lf 50031738740763)) (lf 103916399583387) (lf 16711884953) (lf 679987)) (node (node (lf 1335331) (lf 131956697071716) (lf 1335331) (lf 1335331)) (lf 6644342851) (lf 6376005665) (lf 141304291852528)) (node (lf 101716705222793) (lf 1044953874766020804) (lf 66527500754985) (lf 3522863))) (node (node (node (lf 116558702747794) (lf 3457393) (lf 116558702747794) (lf 116558702747794)) (lf 3959840787) (lf 14430134467) (lf 17114734831)) (node (node (lf 981886983818403986) (lf 1753174) (lf 981886983818403986) (lf 981886983818403986)) (lf 8389107757) (lf 122610245001371) (lf 140754200363224)) (node (lf 55528088969251) (lf 46734412128323) (lf 1892579) (lf 3383707)) (node (lf 12550791339) (lf 14698504387) (lf 16175145189) (lf 3375425)))) (node (node (node (node (lf 17717067785) (lf 3178833) (lf 17717067785) (lf 17717067785)) (lf 12684992677) (lf 1695823) (lf 130857723248842)) (node (node (lf 100615985488019) (lf 3277179) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 990909030104334484) (lf 62129722499121)) (node (node (lf 2214846491) (lf 119859250413626) (lf 2214846491) (lf 2214846491)) (lf 69823216705591) (lf 6376087639) (lf 140754468831452)) (node (lf 56628540203047) (lf 13893165251) (lf 1062977070777794724) (lf 3277077))) (node (node (node (lf 1204243) (lf 3440987) (lf 1204243) (lf 1204243)) (lf 12819243183) (lf 16040714443) (lf 16980517101)) (node (node (lf 101715094446217) (lf 92369177608216) (lf 101715094446217) (lf 101715094446217)) (lf 33539064487963) (lf 972895731106496662) (lf 141303419314353)) (node (node (lf 12819095703) (lf 125358687682646) (lf 12819095703) (lf 12819095703)) (lf 1144019321196232862) (lf 122610245099727) (lf 141304358756543)) (node (lf 1035927981531652258) (lf 15638077639) (lf 1071984270166999238) (lf 3227941))) (node (node (node (lf 14161240211) (lf 3424615) (lf 14161240211) (lf 14161240211)) (lf 11216124826914795126824) (lf 5704933443) (lf 1957999)) (node (node (lf 87421711769747) (lf 116559507521576) (lf 87421711769747) (lf 87421711769747)) (lf 102816351084699) (lf 12765570287405265141786) (lf 1728691)) (node (node (lf 3422871587) (lf 131956831289446) (lf 3422871587) (lf 3422871587)) (lf 6644392003) (lf 193520355377184) (lf 3195139)) (node (lf 8560118005452542083208) (lf 1044953874766020744) (lf 66528037642281) (lf 3408183))) (node (node (node (lf 47830433718291) (lf 3391859) (lf 47830433718291) (lf 47830433718291)) (lf 12550824099) (lf 8043744303020015894674) (lf 132507192058063)) (node (node (lf 4093878299) (lf 1966192) (lf 4093878299) (lf 4093878299)) (lf 139100906021021) (lf 999920078253801626) (lf 1153058409375531192)) (node (lf 95119098552483) (lf 1459221259950268482) (lf 1859747) (lf 3178765)) (node (lf 3288703019) (lf 5167996997) (lf 15638241449) (lf 3522881)))) (node (node (node (node (lf 630813) (lf 3391829) (lf 630813) (lf 630813)) (lf 1433647) (lf 7449747535) (lf 130857051963562)) (node (node (lf 819742003801809042) (lf 3416479) (lf 819742003801809042) (lf 819742003801809042)) (lf 855785096552431766) (lf 52232641470487) (lf 13577312605488242360368)) (node (node (lf 2080595991) (lf 136351925076026) (lf 2080595991) (lf 2080595991)) (lf 69823216672799) (lf 6376054863) (lf 1153060608667254972)) (node (lf 100616656707747) (lf 15503843527) (lf 61029808365639) (lf 3277079))) (node (node (node (lf 1812127763) (lf 3375457) (lf 1812127763) (lf 1812127763)) (lf 16040452267) (lf 8781650092566125297862) (lf 15906676941)) (node (node (lf 7969822186296669536392) (lf 116558433779736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 94905178124558541550665770) (lf 136903762043093) (lf 9445818464107209818288)) (node (node (lf 1318945) (lf 138552827412566) (lf 1318945) (lf 1318945)) (lf 4228259873) (lf 140202699612319) (lf 140754602934462)) (node (lf 10920940892388331929636) (lf 15637995657) (lf 1071984270166769830) (lf 3375401))) (node (node (node (lf 46731190509587) (lf 3195245) (lf 46731190509587) (lf 46731190509587)) (lf 97318457409704) (lf 5839151123) (lf 69826572574799)) (node (node (lf 120407060603027) (lf 126455112319016) (lf 120407060603027) (lf 120407060603027)) (lf 846779546229620890) (lf 104576584825607806998102042) (lf 25233924200)) (node (node (lf 12013838499) (lf 136355548954736) (lf 12013838499) (lf 12013838499)) (lf 14161584323) (lf 6778806339) (lf 3285391)) (node (lf 1342097980676988962) (lf 1486237360290627659) (lf 128108608659625) (lf 3522871))) (node (node (node (lf 30238650327059) (lf 3539315) (lf 30238650327059) (lf 30238650327059)) (lf 30239992635415) (lf 186922681647124) (lf 17114718439)) (node (node (lf 10478020867438799962132) (lf 102266795671606) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 138551150084252) (lf 139103053766869) (lf 8523833435)) (node (lf 94569275629730) (lf 117111747289283) (lf 13134568226422340206660) (lf 3293453)) (node (lf 4094042157) (lf 7315497029) (lf 16712016041) (lf 3178821))))) (node (node (node (node (node (lf 141841429446674) (lf 3227975) (lf 141841429446674) (lf 141841429446674)) (lf 90673421238059478307651620) (lf 14027432133) (lf 15906660555)) (node (node (lf 10256777044239291965458) (lf 3449251) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1396149973036613654) (lf 121510599237781) (lf 140203773452495)) (node (node (lf 12684894365) (lf 126456051843126) (lf 12684894365) (lf 12684894365)) (lf 8523341883) (lf 139103053717661) (lf 208915598884972)) (node (lf 30239321546787) (lf 15369674949) (lf 130307766132933) (lf 3260687))) (node (node (node (lf 1679533) (lf 3359063) (lf 1679533) (lf 1679533)) (lf 7449468971) (lf 7449862223) (lf 68727060930637)) (node (node (lf 1253401) (lf 3359103) (lf 1253401) (lf 1253401)) (lf 136901614182553) (lf 1540282755446259734) (lf 132507192107185)) (node (node (lf 86441664369572614550798358) (lf 125358553464916) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866543) (lf 69825364451415) (lf 1720444884832075870)) (node (lf 100617059360931) (lf 127008023109831) (lf 13208364209916567371814) (lf 3522841))) (node (node (node (lf 10403094675) (lf 3514795) (lf 10403094675) (lf 10403094675)) (lf 1450033) (lf 14027448525) (lf 132507057823949)) (node (node (lf 32437539397651) (lf 131951596797976) (lf 32437539397651) (lf 32437539397651)) (lf 105016045559963) (lf 16711885013) (lf 1007667)) (node (node (lf 10805821596) (lf 138553095848026) (lf 10805821596) (lf 10805821596)) (lf 1597507) (lf 1144036915530088606) (lf 141304224751857)) (node (lf 128105521160359) (lf 14564237449) (lf 57731273498665) (lf 3260715))) (node (node (node (lf 117108525703317) (lf 3375473) (lf 117108525703317) (lf 117108525703317)) (lf 3691405347) (lf 14295916739) (lf 13503584177088541343790)) (node (node (lf 120409073868947) (lf 1490998) (lf 120409073868947) (lf 120409073868947)) (lf 8389107771) (lf 121510733373595) (lf 141303956185273)) (node (node (lf 15235113123) (lf 139654889193596) (lf 15235113123) (lf 15235113123)) (lf 14161633475) (lf 1876195) (lf 3482023)) (node (lf 12550774955) (lf 120410416439491) (lf 136904835915945) (lf 3309885)))) (node (node (node (node (lf 13020446866) (lf 3244363) (lf 13020446866) (lf 13020446866)) (lf 15906218155) (lf 15906480325) (lf 16040878251)) (node (node (lf 100615985504407) (lf 3187075) (lf 100615985504407) (lf 100615985504407)) (lf 101717107859607) (lf 8117540287063797563540) (lf 62129856946257)) (node (node (lf 14832607389) (lf 139650191573046) (lf 14832607389) (lf 14832607389)) (lf 8523341871) (lf 1135028616763637916) (lf 141304224653533)) (node (lf 56628540153895) (lf 56630687948871) (lf 1062977070778040484) (lf 3178773))) (node (node (node (lf 1695903) (lf 3490135) (lf 1695903) (lf 1695903)) (lf 91277957943850287122169894) (lf 16040730831) (lf 13429734148748914294828)) (node (node (lf 1261025489527685128) (lf 3473791) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 136351858360472) (lf 122609976533143) (lf 141303419347177)) (node (node (lf 10671579287) (lf 138552693194836) (lf 10671579287) (lf 10671579287)) (lf 860289795624386718) (lf 69825364418639) (lf 14093884496544365527102)) (node (lf 819750800968704162) (lf 15637995717) (lf 131407277777095) (lf 3391773))) (node (node (node (lf 12013723795) (lf 3457381) (lf 12013723795) (lf 12013723795)) (lf 62125695672361) (lf 1728595) (lf 139104127590605)) (node (node (lf 50031738707987) (lf 1376296) (lf 50031738707987) (lf 50031738707987)) (lf 105015911276715) (lf 1117012018962530456) (lf 1666398938913718322)) (node (node (lf 2617548835) (lf 136354743648356) (lf 2617548835) (lf 2617548835)) (lf 5033746499) (lf 23623090256) (lf 141304157634800)) (node (lf 6789194545579406164104) (lf 972891882010476680) (lf 66528037642341) (lf 3178801))) (node (node (node (lf 116558702772373) (lf 3482023) (lf 116558702772373) (lf 116558702772373)) (lf 12550856883) (lf 14430134419) (lf 16175194319)) (node (node (lf 981886983952621714) (lf 1785946) (lf 981886983952621714) (lf 981886983952621714)) (lf 8389107741) (lf 120410684874907) (lf 140754200363192)) (node (lf 55528357404707) (lf 55531042021443) (lf 15504007363) (lf 3178761)) (node (lf 12550758563) (lf 981897982156300482) (lf 132506789388457) (lf 3408193)))) (node (node (node (node (lf 11342651529) (lf 3211601) (lf 11342651529) (lf 11342651529)) (lf 15906218149) (lf 5436465227) (lf 130857723248810)) (node (node (lf 118208171532435) (lf 3309947) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552530086) (lf 990910679573102740) (lf 13577312605488510992464)) (node (node (lf 2214846487) (lf 125356808634426) (lf 2214846487) (lf 2214846487)) (lf 69823216705583) (lf 6376087631) (lf 140754468831420)) (node (lf 10846928735012546469922) (lf 14430036163) (lf 1892455) (lf 3326229))) (node (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (lf 16040468655) (lf 14966972615) (lf 16175177933)) (node (node (lf 119309428007061) (lf 1245208) (lf 119309428007061) (lf 119309428007061)) (lf 34638576115739) (lf 999917878962077846) (lf 9445818464107210014928)) (node (node (lf 14966579351) (lf 126458199326806) (lf 14966579351) (lf 14966579351)) (lf 1144019320927797406) (lf 140202699612375) (lf 140203773386943)) (node (lf 1384489) (lf 14027382921) (lf 1071984270166999206) (lf 3309861))) (node (node (node (lf 7748434236364146507923) (lf 3457383) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318524526761) (lf 5704933395) (lf 69826572574823)) (node (node (lf 102815008792731) (lf 117659019165736) (lf 102815008792731) (lf 102815008792731)) (lf 855787295844221098) (lf 12765696389844703002650) (lf 15168323762)) (node (node (lf 6644129827) (lf 136354877866086) (lf 6644129827) (lf 6644129827)) (lf 97322144410151951708749891) (lf 23622975520) (lf 3219847)) (node (lf 8560118009301034123400) (lf 1044953874766004360) (lf 132506789404901) (lf 3424567))) (node (node (node (lf 30238650343447) (lf 3424627) (lf 30238650343447) (lf 30238650343447)) (lf 12550824083) (lf 1744981) (lf 132507192058031)) (node (node (lf 2214830101) (lf 2031736) (lf 2214830101) (lf 2214830101)) (lf 103916332482716) (lf 990912328639266970) (lf 8523849851)) (node (lf 125905424130211) (lf 13758931139) (lf 1876069) (lf 3195149)) (node (lf 4094009387) (lf 7315497035) (lf 16712081641) (lf 3547567)))) (node (node (node (node (lf 630829) (lf 3424597) (lf 630829) (lf 630829)) (lf 3288719403) (lf 5302214727) (lf 1941613)) (node (node (lf 963857191877664914) (lf 3441021) (lf 963857191877664914) (lf 963857191877664914)) (lf 855784546461073558) (lf 52232641372183) (lf 13577312604388730732592)) (node (node (lf 4228112411) (lf 138550948364346) (lf 4228112411) (lf 4228112411)) (lf 96114251522628260181950494) (lf 8523604055) (lf 2089087)) (node (lf 127004935774371) (lf 15503909063) (lf 61029808365607) (lf 3326231))) (node (node (node (lf 3422740499) (lf 3408225) (lf 3422740499) (lf 3422740499)) (lf 12819226791) (lf 1712209) (lf 15906676909)) (node (node (lf 7969822190145161576584) (lf 117657945423896) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 94905178124558541550665754) (lf 119311441764505) (lf 9445818464106941382832)) (node (node (lf 270367) (lf 139652339056726) (lf 270367) (lf 270367)) (lf 175926021685296) (lf 140202699579599) (lf 140203706269886)) (node (lf 10920940892388331929608) (lf 14564335813) (lf 1071983720075411622) (lf 3408169))) (node (node (node (lf 46731190542357) (lf 3309933) (lf 46731190542357) (lf 46731190542357)) (lf 131953275027628) (lf 6107586627) (lf 69826572574767)) (node (node (lf 120409073885339) (lf 131952670539816) (lf 120409073885339) (lf 120409073885339)) (lf 855786745484361882) (lf 122610379350227) (lf 3080313)) (node (node (lf 11476983971) (lf 138554572243056) (lf 11476983971) (lf 11476983971)) (lf 15235326147) (lf 6778806307) (lf 3326211)) (node (lf 102816082665643) (lf 113813212455107) (lf 136905372803303) (lf 3359035))) (node (node (node (lf 47832446984211) (lf 3252619) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 1531270608053633044) (lf 16040911055)) (node (node (lf 10537361557) (lf 116560447045686) (lf 10537361557) (lf 10537361557)) (lf 1564735) (lf 121510733455517) (lf 8523833403)) (node (lf 125355601207458) (lf 125907840311491) (lf 13134568226422340206628) (lf 3326221)) (node (lf 7315267629) (lf 14027432139) (lf 9150666052579048063144) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p2312686 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0a5a9c6c70501285650a889a8ec71d8c44d870696a325c43108752969f22a44334b4d8d1618525a5ca9f0e152d263838a9f0e4d2d1e3a986dc9413195c5044b45956a1c9a5a1c6f30de217dc3a54b41854a02fa59fc68f0a9d276e2ba89da967b030c26b4b3b85c2187c38b4b398caa1cea515c09314550cee19d8550966f183c16f4b358c3e15f23b2c7650db52cce26086f29663063c2d34b2f861a2a54596c281165722b43ebc8870fad2ca64568b27910e2152592c8b1109e11ea591c81d08f9229e2b686148edb1db44538a94964320bc42387da963f20a444e8874963b159436b4b1b828a1b7c2a887658eca221258cc253037d2c5e03d81450946209c3b6883d0aa12c560a28550962711442518a1f943e209a588c67d0e752c3e2e086e0961b2a3c4404769905e01ec18082650ed21f6c1414b0b80f6128a584c2530d312c1e228847a960b11cc0744b0387160f42580c2a305352bfe228847c95fb27fc2bf49798d9e25e43704afb835616fa57cc1ab0b752bde1838a2695eb1d0c38b4af3860e2bc60a2834095df1d0c38a476b8ed61fd2576c51f0e4d2bae132828295d3171436d4ae780f62b96180828295c7115422b899a8f431f4c45487a08eab224c3aa49a9828a0d123abc75706de26a2570c1430f071e0c0154adf840207ec1a24add827e0c2c1a14adb828a155256cc1850b4d25f62f485b48eeb1dd4010475392fa22123a8c7530ea128f62358a3c95af00ac33287891072218a56ac88f10150bee1ad840107110be617d802305f12b4e23284f295a31c6438b85070c952b3e027809c959b102c203858c8cef19dc565c1a90b6d2b264e683ee95630e9c5584ac7881a0e22562c5650b212b0e25983b30971269628189a495830e742da4a2b897e28aa55fc66b0b692af62f085b695771bf454a4ab991061b720cdc19b03a92ade36a8298956b22b4559ca510db52ac633a85b4955f187c2c64aad830a16fa555c5150aa12aa618a8a6c954f283c441482390461b743b4888a954b08540144aa38a06263a550c707153f281c44c4a9d898a1bca54dc66d13a52a663b688a714d92a5e28f8a95861a1caa549c9ed09412a46443882a951f22a44134a8d899a1bc2545c4cd0de52a262fc874a8fd31e1c43087e8950f18d438a478b8ace1b5a20ec41b08391d8601587610f152a161a186930aa92a0e36986169503039c27c4a7f81ce0b7a3e2c76b0f8929f633087268f83221c3e04a7b827208fc19a4a5d870e1632325c64b14b925ee4bd881e94f3195c53bc55b0b4929d62ad85a894e7156c32b85c30b4d29c60d285b694df09bc19282d894db147c3954a6b90961efa534c53f0d0e1ce2533c39f0b692996503883c94c708fc01947658eca2102530c5df0dd9297e1c585a4883b10743934a0994121c9a425c89d1095297632680288f4b211c3d24a0b92de195c5054a4f949e1b7252dc5f70dd929661cf84b694af0e0c2464a558fa6294e45487ec94a31d944424a09941225ba3d4c88f0f51293e44288870fe1293609c833694971cac21387288f57224c3d54a498c42170c4f24a4787da13da522c4a1084a1c9a521c65d0e4d29063418738947f22244df85a68f870b9c38547678ece1f0a51ec53514770fac27c4a398ca200a251bc6730e7528d63708a338e1628c64418a2f913a226a516c4bd0de528ae23184b4945313043764a278a321caa512c5130965288e29c84b894431f4c50fc76d143b220436f4a1b8cda1ce250cc3ed09f1207650a881c942f1db44538728942b1d8c509c8830dbd284650486de909f1da44114821909e21bc4104a0f913a2072506c6e314171ca4504c881140f22a44534a058b4a280e4f38880940316044ffc9c30dc127f6442888710d527ee29b84b88ebb1d7406947b990fe1ee24fcc66b0b6d1f7e3b687de93ef1db444086e093eb0e7c3e349f38bb21bb24f8c63b0e2d27be1c784a1084e16924f6c82b110e22b24f5c39f0b75201e43f88068f8f118c25d84b48ebb1eb43ae87c703b927a61cf85e5098216ec36884b493cf22a442849e58ab615fa4f1c10f0a1e100c208861a939b100c4e649e188c612f425949df8b22163c20786490051277621c89d493b707bc30e49d9833e179c2dd49d78cd618724eac2430065274e3a2873893a3101427b49cf837a214445487bc939b101438a49cb8daa0b2c27949c98ad61b5a4e3c679138b1d0c39c49c39096227444149c1810201fc4c149bf90de215a4dec04f0dad26ee08782d893730b6409c84f2936f039c27949b586de15f24d9c767109d26c603d8282935f063c14049ad882218524d5c56d0dad26a63aa8006934f164c2c685f302f92696280802893470bd44c749a18c2e187410c84050051267e3a0873c8f071e0c3bbc0210eae1dda3a8c751000d26762b983ed0c35266e00380210ea2223c3ba49998502265e440899591521f4a4c9c5cf0afd26463c0888f1029263e3218641005126361f5853b09e1262e369897293130c543944987873e12c24c2c3e706d1260e0c981951303001c015875511261e0a4bfc783005525f6383897b8eca227a4bcc873115222024bbc35f06b618524bac19f0b7525ce0d285ba92e3173c36e496f8b921b6a4b6c8f30b9223d24b5c9290b9224aa4b4c969129e255c2e1895c92d325a44a585c9129925a62e285cf12a9) (ReplayFast.packedGroup 6 0x1aa4357861498eb1bec37b892098e7119c2b986d698e304dc04f4c6f8d8a1b1c2518c6d96420a12635c56f0b6931a62e885d5129d319e460807b120531962b98c638aea003a630ca790e0d317e62e850f09193176249810d091921ee27d887a98b7026414c4a798df21bec48a48a986b60df4448489d8df6225e38388958c4223c2449c5b7077216fa448c61510ba194a423c15b108d223e2ea86dc910f22dc15288e690ff159c30b858f02ca211a43ec5c311b921ee27084ff10ba00a243cc4c710ef1794379487586020cfa439c3ed06d121be26388618be21bca42ec615041e1872423c20b02f920e61328301031e0a0452a833e906f063c0df8b0b002520ce0b889e48fd7170c53c40218fd60082003c7eb000d1e7e3f5879e8f2f1fac3cb402b907200aa3bdc8610ef51d7e430875e8eb721843ad481190c220423acc87f0eb11ed643f87b48f3721fc3cd479390fe1e4a3b9c87f0ee51f2e44987ca9063224c42e480d912620323c8c8930f211e6644787988f1b221c3c6482f913a21d21abc89d06ad03f644e80fc8ff7227441947e1913a1f823c4c8a90f111fde4548830845f1fdc11741278fee049a021c7f700851f8e3fb87e28f4f1fdc3d3477f908e1dfa3fcc847106d1f36423882e840f21bc1034703912a1c0a3e5c8910e051ec644b87028d9f21f436747af90f61b3a3c6c8770d9d1e2643986ce8f0f21e436743578ff20d5a3bfc7fb06ad08be3e6822e840f1f2c10341278f62049a07ec7af01f9010e3c6804280571e24015477b8f0e00aa010c77f00411de63bc80208ebf1dec01040078ebe001a3adc75b000d1d663ac80069407156c5014c398ace30e262cc64511e12aa637f8aa88deb0a9c37a4bdf8bb62f7a5f4c27117d1303e1538c0e8cef15c433b49d78ada275a4c4c6ff131127662b889d898af1bdc3944c558be22cca60ac20b1829314e2f986f298a31b2c13381730afd313e1378bee989b043c2888c4b804e0bf2624c3eb09e1311e1d385be988b0fac30a4c4387d615b433f8614988315b42df4c3f87d610f261ec46b0961226e44d86de987705ec2c74c398c7a1854200858c9137226c4414c3782060b6261ac13305b130ce31b8639005130c64c78716985f079c16b47818f0200aa616c5a3050130ae116822b050130a618e8c278a4a1caa612c1e704351df601088390ef9308e293845909413086364857c983f28bc4144c1d8dee1c223f4c7e900551d563aa800695072a0c16b4c1b844608841404c1983da0b5a60bc6cd16151ffe44987fe8deb17f426686f4982b056c0c04c1382c2057c16b4c118caa0e2c2da4c0f802e133405f4c0d8df21c1a44dc89d11361c22605c67d0e7d302632a873e980f064c2b185a6932311144c8802a971b14645c64c0583de0b5a601c397096930061bd858c972309dc5c84bff8a6e1cfa5a7c5f30ddd21a6310886890a32d3c4284bfd8bfa2cca5fdc5fd0de52fe622c892490d31a643848a2f10d12fde1c2858c93430b7c16b810113412fd601587810edd2fce31d86169007223c4014bf18cfa24a25f7c1a5052d215644388550b4d2fb62e88b0897d7099418a82be97d306ac14f4be788ca13f438c8ad317cb13c410c810117c727340144be189fa154428a88ee97bf1594529c39d0b750cce09a813913c10cc6199802d0661209e0a28b0b0682294c4134bdd913e21045cf870a97b70c745a9c5310e552be62b88af890af215442b888710de22b43ec8b530e512f661298307067d2f5e19189dc97ab141c282802897a7146458d4bd1839607241eb4ab7804a009c17b4a7b854a024c55b80bf077a29ec3784ab7820a051c096812b156e12ca53dc4b5096e1b5414c829b0e6a29ea5e7c1390669280e2e286dd140616a25e6c26517970c04140487590ea1b3a5e4c1770b1d2f1e3a28a5a97530c945d44bc58cf60c9c39d4a5b8982296a5e1c5eb0b292f0638a86c1021e084c17b4bbf88c612f42484bbd865a150439e4bbb826a12e23c0c88f0f012c7e3678b1f09412ee63a78738976f00ac041878710c21e72410c47b104216025dac7410e712ece3a286ec95db1bdc5764bb18dee1c1a5d7c2530d3d2eb62e1857c9757139436b4ba984de0a7a5d3c97b08f5207e443881e8ec71bdc3b14ba58e822dba426c88710991e8e44387a29747184c27c4ba18d9a11f25b2c4bb16c92e7e07c85508fbb1fdc3ee4b9d8c260b7a5cdc05301d12e6615681d6972f11ac36b4b9584de1b5a5c9c2830d8e1ca25c8c04d05b12e3e3a186730e712e3637e8b44905b12842d289bf105927de4fb885097172ad439547f58fea1fdc4248550971317943764b878b8629e4594872a905720ac44f4885910e221436f4b858bb216da5c1c7c31566227a415c887105612825c0c36b10452dfe34e886d90de21b25bec5db0b192dee2f68a5c96f3118c2584b7786d611ea5bac3070e51208e411847a96e701ec585830d16420a0a23ac009001a11d259dcb3b067d2dc614189c105011e163c2802a940b281436d480b911e202c1ed4b6f8cfa1ce25b6c74314352dae41388a9107a2c525b4cb2b05051f4e4fb87d28ecb05143b2855096cf155c422c84710892d96231898696c728c43864b618daa0fb44ce82d509f12d7e0f782de96bb18842be4b5b8cda1cfa5acc66d0e9d2d5e22c8b0a96ab17c437647c38df6)) (q (ReplayFast.packedGroup 6 0x349e10a89a49a4b18ec2c74b55899a2d52691c451127d33362628ccc9a43130c1cf84b48eb70e9c0194225844a08ac0de42278eb61d643d6878501a6089c1604d1f8f021dd41b8848286db11541b6847a9a3b0a0c6158cc70109346e2f686b89a3311ac68bc0931a2b130c259441d883a153a689c56d0c2d34462608b88954718ec49a846b15460ae2687c5670b2534362668b889a1713041eb4d0988d6131425984b10122023407484f906c2003c4c78d078aea079430b4cef88a2128a674c13f06813326228878c996f050c2a84be78b2216340ac8cee97cb159c31f8592956315942eb858e87e7188c221869685731c6438a8be509e50ade27e87190e2a08642328be7056e042c01489cd09ee011c63f42b788ca13f4127c4c70921081e66483f3156223ec47588cf11f223bc10388f7049e23c436f88ef0a3233a2127c4530a32174c36d888311021fec50384d70e56033418b82b7196d081e47588ef040e28a447842078a32341c640826d04d6114c45688ab115e22c440f87fb108a11ec26b84d30a9e0dbc1b882b901920ad420b8751102a1dd422281710c4a093c1034d078a32320422988ad115622c440f878d0ff6211423d855d0abe135c269854f06e2033c20b8cbc9a0b18ec2c944798d9211e42c04a298be228a2681c45508ae1d42568c51300e22782558cab107e6332447d88cf11e223e44778519060e1cac45688b30fae1dac56888f70ba632c2568c4bd0de22b440a288871a0332a40c78b8911e52b461a1834104a60b8456888f499ff11843ac4cfd8a0e263a67dc4bd0dd933e623184bf19e7024c2594ab1956233cc28c8a99128d33de22f882e99eb06340c4898095632ac4679ca9912cd339621f86bc956333941f98cc91532238c4b18ab112b217346584ab19992159467a8c81115a294436e85d512be2d944fa8ab119e533d62e08cb199621b72679c1370a9133c62c8858d19df085c0be4ced81260a62672cce507e533ae12989a8953318ec54c8ce797aa1c52672c4bd16a92a6632885670e2e085410685930c2e186c1c0843515910fce1f98a9911f223ec6728ce10b8223dc4778ce7171933a64408a070e4e339e32a85670c76185438a8717139a337a672c5f119c1338e1ba80610f2e2002670c5670c761c5438b858d081a337e087850a99b727b43934a9987e62a6466d88f899bb29b4578876b1165336e2f885670c76163c38a8717042a2f5266ccb15116d335e129833e99a70c541414ccb8c7616325f0c5650bb216d254cccc911f623dc54c88ec8f5f15942c643f391e2150c15887af07e623e44768cab199223ec46788f711de174c22c8be10db62e3444188810ff620bc5478a0704d609b425084a30e5610940908317056e1e1426e834f0eb12a6636f8307153222021f9ccab07e623b2407c0a90aa10fce4778cc9199623e417f845911f6233c5368be1115a22ac4588a910f1a1fec42284a104d609b46698759101e134c2a7841f07e60f6a669c38d17e223ca668c4cb199b0a943784ccb88b2332447d88cf11f22f841838a6d115a22c4548878d108a128c131826500e2239c14c8b15110d2f8622c86cb0aba157c1838a6d115a22ac45788b115221f843fd886d108a12846658be117aa134c2a784d7028607cc1f980cf1335332e38c871505c2187c31a82bf057a23d406680cf17da1d6421282270f093316180890e97e3131c5c447af998a0bfc66987af11d12a361528a8c90231eb440883da8f5f32ec3d7870111dd1ebe3d788f111d623b422888cf11ee23bc2e986db110622045078a8f19a128763c48a1c9073094c41c47af8f5e23c25b5c375000e20023d7c7af11d5213e2ad8bf08f5f23b4477845111f22ed432a8cd90f5e283c3fd882f08fa11ec26b84d304d609b41b8836f01921d44665878f09422dac03047af88a220a441f88530942128c2a785510832335c40d884f0fee135c26980cf069e0fcc66687ae99b3156c33e88f299af11f423d8037015203dc1b788b700c213343c786f10dda200c3a888870b82301c1c94cd399a623a266ac6df1275334e4758cab11da332447788f108a223ec39588ad1156207c5488cd18ff611ec57f84a10946134c1b8836f006e332a662c73d198a23a2667c2a50ddd33166648cab11f623ac47888ef11da114c6628a0f0ff611ec26b84d306e20dbc06680cf199612843e688b10e561c9c18b82b7084225fc417855f0ea9332e20f8ccb105e33361358cbc9997156c2af8cc099931bfc3808948998f1e6c3c24cc591563202661c82f1155330620f8393000e202265fc37108f532f61ed8759101d32ee477851511d932e64928515124532de441888b141e1fec417884508fa135c269855d0abe153c01c8417130132d640683da996711642514cb19102281c6404caf8dfe1bf448a4cad8dfe31f2655ccab0a32147c4994cab927e14544a44ca984ca0a02653c1e10c31329629f8ca38a8200ca650c42d086e0f5264fc301193b0b9c19f4c9b83de268264cc44308821e0a64bc3bf078a1aea64ac23d048205a2649c1a90b7d32460f78c330c2d323e6198614991b00c42198c8b8c3a21740f84c898bc216d2643c5d30ec9321645d8c7b1171320e21b83a898fb31f4640c3070e5531fe09980e898fb2a5447e4c7b862a1caa63cc43b0d16151e016854a8a87151c017854298ef) (ReplayFast.packedGroup 6 0x23b42358253098212c41c5839f11e6172c32b8729115a22cc593876b0fd616ac0ab88f1031e22dc4438d84844f17642c741bb860e1bfc39588b30ed6233c1298343027e0cfc17182e502ae22dc457886d115a2a443eb87c10376089c47586650d3a110c64c87770ee2004c0df818b031a221c43b88f28ccb22dc18386ff0b82172c2e888f311e221dc2b2888704ca2cbc141818500e216ec4f4838b06db35e4476422784a6089c34e844319321ddc3b88013037e062c0c6888710f223ca113c2530dfe172c2e888f311e221e468088870c3e0994597869b031632620ddc8cf0cbe19746b0897f193223c43bb85d10c461a7a0abc1450685021e47b88fb0dbe22044ca8a07010e22dc18386ff0e5629b4289851911da23bc2358aea81a7063c654408791ee23e46a288eb0dbe22343b5888b0f4a22045038889137e220c3f08a0f11f61bfc46782070e9a1a341838bd3028a2bcc3958a4b0e5229b41a182e505c61494124836d12fe1d843c28001000a09ac3d5880910ca1e6c069822707220b04043815702a602bc33281bb0b51366631286989b2f158c0c485a69ac3195432b88f30ada18ec2ed8d610c2d351647b88cf1a8a23c42e988fb0dfe0c1c65886dd0a26146428f8d7f110223bc476899509fa13cc25d8d8715d635226a2c8fb119e35141034d9589e6352424a4d4591ee1bfc6ca84fd0e1e23bc6a285191961365647b8a110dfe0e1c6c588ed060e29b2680c5db1a01364e2a7811b0aad364622183fd0d2d363e2f6858e9b1b0e1c24a4d8b88c612ec2464085806e02126c4c55b12b5361e23284fd0921361626688609b07189c34b4d818be2163a6bfc46308ca32aa6bec8a50ed62bc242fc45b094118be42f862e9af70e2c6bcc451094135de2f28a6690ef133443b4b41812613145a0435386a60e4a6bac70f09e1261e26089869ae70f5c2c683d3081635c6215844c9adf0a0c4864d6d98fe13da6b5c4c716d135a65df8d4915a5354e6a984f09acf0e1c2f68d658c6616326b1c593108e186a6b0c8470b1d357e2ac85a69abb110c2a74d5b88e609cc36b4d5983b60af26abc2711391032606484d69aab1fec26e4d53826613da6a8c2711a9f15d436b4d4d835a16fa6a5c1a7052d352607f804700d1320607f8494932f17340c786dd132e32a257bc5db14cd21fe31d871a86ab1bfc64042078562081c63a88fb06aa350c57b4355840e350c1aa41f985d21c240fc82bc86ab081c1588c7511f635241aa88b70f8622943b5887e9a7b18b44194cd384ca334a43fc30715e10d561aa88eb19a2239c18a8c7b13122aa4289887f11da28bc69e4d4991ee34ec1034d4780ca04426a2c5c10ba617344788d0111e535062e6818f1333266436e435585623504477851908a62bdc45688ab116228bc3fd884518c21c2c26b84d3040a0fdc17582b500421e34409835507b6105c2a74af795ee23ba43fc70b0e0e0ba4175887e9a8734a44554d419a7623dc18387c3113222945178a070ed629b439588ed0a2634fe69e88b715e30b9c5784d3d88d6298426288e704ca1f7a43fc51f11da11ac29185250c3e195469e897f0eee18ac31388f111ea17ac2b3887f0dad34f632a86630cbe23cc47a856d0bbe299a69dc6df1a73220c694ca2f0f8534062b28a5c99cb118c249411d823a00f40694c5982ba1b5a3ccc79901052f0601b845d09452da61c3848c9677117401e84a294c311ac2628cf2948b14bc5224a17884a128223cc52f152629f220ec5230839081e158820711f6233c47c86ff08f223ac23284fd056e0ae438a88f70a2632c42e985d518b223d223cc8f9119e11e447b83071a5223c437f8a170e5622b445887d7108a29844768b6919b129862288a610dfe285c39588ad115e21b4459876b1162211454887c1056212841c58b3b0caa2f040b88ce511ea094c32f833f06860b9409f8c990a9d339631a87170e2a26942a7821319c92f0632a8bc111ea094c32b81bd11e606146204b3b85622cec5e088f49677094c59d8bec97832a1c281854f0c9610fc38b85f717812da666684c51a02239a50bc6ff0a26147c476846b0572140c5b488b7028a34ec3f68d39142d34ee1a1834104a60b8447a864b0e2d34e652d84c11712342647a865711e52da623582b9134a140c1588ccd098a342447384b30caa09944c4807116d1298637f85d10b8e23d44798a5b14c223b4266851f14da22dc69bc8b1028a34d642285509a6710fc2a74aa38e321c5c32889a488f31bfc47c88cf060e2a8c2e986db11062224440888d141e1d9c4ca8a070ed61ca43958a6d084e144c29288ed08d611e40b681710eae09241a18aeb1a57051445b47578f0225fc6958b2308f60dc41b7877500ba1d5223cc995141e212c112897f15d622dc0a2834105ca0b8c68f805b08f21d5a68dc5e114cd2bae26184b300e2024c57588e69547233c47886df11022234503876b0e521cac53686550a262a8c38b871505c2269419f821304a6346c47a436d8f0225fc1b68d2b16450db602f805b0eea0db43aa4d31873e12e23abcd2f0f12160413587569a5f157c2ae87549a5b147c6774d258ace3492695c45508ae1d52614c7810f0a1d641b68774944b057c0f847df8faa22ac141872b00e22892113c6ff132a1f7c50382810e561ca461481870a46089a694c9f10c76159c2f887150b1e))) (q (q (ReplayFast.packedGroup 6 0x18d438d47638dbe1d8c4414855831e2152773c1d903ae05640c04abb8a322aea772c46f0dad3b8e0738ad291530e044544ee18e5604842514edf88a2208a76ec2a50de53b6e5088c569ceb092c73a481d903a2c1a2bcc57906e93b6619b815f05bd3b5e23886d69dab0bb4314889a9da701e429884a2942f109c50b4a45951e281c52249b788e626da768c8ad1156207c5178aaf08f5378e37d8de29d9f0bb419f4ecd861a26c2765c3ed09e125ce2ee89729d93094c1a24ec794221ca2762ca07132a1cac36389b09c37051470d855486cb0d941d44ec383fe0cfa760c29f038e0a6275fc0e705b903de07b8af795ee11124d9c62113653af659385a49d772a3c18f4eb986be0e2275bc0e709ed26f602889bc9d6b01645914eb387160ce20c3c267030e3772758c97f05da1dda757c36b0b193ab606080bf008a0292557c36b155e1c1a755c0210eee20644bf811b088a1552754c51f16353a9e01587bb032d0dfe31e837f0c2a10e41b44e878bba3a1a752c5f91d470a8c3774e2b853638ac14c4ea183de186a432c76110c93a7e28f8727094210941c94e9d84ea3a6e13b800e9d331a1439f479b93ce2a3c3cd4e978ff222c274ac463097a1232749c47319ff11c400747ad8822043c014445f88be33fa08fc7fb0dfa134c6a2872b0842047c01c80f3045a1dec3c2897f0f5a1d6469780d104d620ba748c2f30e2d3a3e38c871505ea192a746c1a30b6d06ee05f801703753a2e5b289f5026e0272744c91f17962432743c5e30ca53a162db85b5073206ac0074e839c3a099c3ac4dc388ca370c5694c7180a231c2740c4431cbd39fe36a8297053604d404f4db587ae36d41e94e7d809601aa73dc10b00d139e646788f311ce23d441c88e89cef24dc06989129ceb09443c14e738a262c6a42fc34910bd39c6087810305b539be37e85270e4d39b626480689cd7132405c4e6988020fba6f4c20d1bd1399e109825e9ccb04040744da1841607c220dc41b1b4138ce2b68e329cc314c4188872c9cbf147c2a74e5b8ab6397472d8e5f1cc1398e25284230945396e4f288331cb5398667a897f037a07fc3bb4e5f831a08942d34e5d82e2396e0b6899a9cb301ec0564aa7954e11fa72bc56d0d02377a72ac3d909a5394e0c28e4e9ca31d0c39d47e9825e027a18fc4590a2a1282093c7e9063d03360668305024d393e12681710379393622988229c970bbc3854e4981360a7a723c21d0361390e22c8e429c8b10fc1e84e438a4e128a720ca0f08f538fe18887829c7b1bf4293872a9c77116428a84a2946728cc36f4e3989e238de21d86149c6b1a0c29d873e8237046408d872a9c6719f42df4e31852a12e2717c23504bd38560d882411c2938b639f86a90e7938ae11f81b09c5309040d84e27867e38963848e23945e1fba710c6e3111221b45844e1f8452088419f4d058ace341270ec26908ae20ba70dc6950689386637c870a9c2f114c23e45b98ada16e2672c1fb067d16f60d185bc897f12fc6724e158472185a709c1ed0c39384612183369c1f07b419382de9c1b0dbc3ac4e0b83da0b7a704c5151615381e2fc82a89c0b1bc437685f30551380e310870c863b06bc2df4123863a0a0c091872a9c0318ac3834dff8dbe2c3658684a49bfb13f46fdc465092937e628c86fd0e56135c17f80c305b11f963af87e49bef020425142e98df60ba251fc18f147e223a18cc6ff0632309a6fac34301f20cfa6f9c3f9160d37c66f7834101ee2bfa6f7c0fb15fd37b632e85230e4d37ae22087569bd30b240f84de7827e15426f2c24b18561a626f1c2e70e11378618d8c2b0e51377e0f686169bbb0c341404b758dfe2dd22bcca2f0af21c1a6edc66b1a3515e6507882f0af211ea6ecc13902660b6a6ebc1451bab0d0444287f09ba71ecc0b94dd1854e1bc26e7c18f037921d612988749b9b16d46e5c5bb0d0206ba6b8c3d31ae20f5a6e4c4cd0dd9371e1b8836f133537163c488989b8710cc27b4dc182620cba6dfc6850e7536f609681469b7718b46dcc2ed0e1936de31f863d005136d61b1842b075126061c6838f13012a9638b87150b1e043c5524db38fba1b3a6d8c0df09ed36be1ac83a89b5b0b6410682de9b570b9c41c4da984a6175434e4d4b8ab21b446a5857c9b4f09d4007414185de05041a24ce9864a0b5a55fcce90af90ce62b68abe824b1bdc310855b0b86195c6d48729024a16944298b27145e21ac38483390d31049637b86571b521c9c21187291b4e04942e1855b0c421d8440489b308460d2428f83909b531bdc3108aa0936715f44d988a10e0d369e32b85c30c4208a41118a7310a21a626d2c12f0139368e2118da1824a25fa6cfc5f5002e0f4a645c6d3191536762e986dc9b370e0c6c54d618a5629f26a5c36b0919351622984d69a8701140344d3f8b9e236a317c77d0c5d340644c87f709a51f8e3f188a499d326cc3c34b2f8dfe0c5c32f87289473193c51c4af780422062575c56515ed021e47d86ff010e06ec18389e90a26146428f88ef11da1f0c4528a2f0ed634fa4f4c3070dfe350c395479b8b4a1b2425042eb99d225fa174c2e905d61dd434dc6270e0d0bae175870a8ccb09c46a542e985d218a438442079522207c67780a915fd06ee04387050e92081a043c8fb0dfe233c10388f9010e1d1c47a83070376144c28c851f11de) (ReplayFast.packedGroup 6 0x1a1c3448032a06b329423684b8a0670c9439f50318ce2096c35d502f82c205740e941678c3218540b381f0961b114458686daa05b2f1439d867900650cee28f86f7142a1c2c36f88811116281c422833b14d940ae35a86af043540a65df8e950216103c0145025a04a13ca813c46515a6409627880df07ca00a2811c6d10c3a21745125021854a0a8c00c501f897a2de2617c2f3185d40762fe84c705461bca80dce7f033a003a80cc4c7202f17dc5d9501595ba3262809c1770b21404631e85d917c216dc063815f0c39403e5178fe6a01b100430d500b84a6055a804c7c31225401e3428032a00b00641e7500383d600ca800c6890e753ffe17a8ffd85e600a27fdc7190e2a0bd451c4bf38da22fca7fcc30d12013fde36889db0c2e268c10c84050ca53fd63108c0c9fdf07bc0074ec388c623b2672c1ef02d120e63948a4b15ad0ae61028ec2837708046724129899212341c184910a1a07cc7f78379001e2da4478806706d6029c06188e901da3d440748c7f057200bc01681290aea263c0f2871b0c2e0b8432a81bb11ee1d1c3a0868b11f621e45ba888711561f845f541bb8caa15d40a681bb11f619b433e88f50dae23cc4b682710ab6239c36d8a0110720c0444481731baa21b43db814307e61df20ddc6d909921c7c5ba81bb010e22ac15087e117d6239a7f9c0eb005204c417981e305ad3fc64c7871a9fdf01547f24fed8e761cf411e8feb887600ca7f4c2d31f553f9e2688a790e153f960318f0a9fc73f8c46d85cd12953f8e2e285d311b928762288a1c88ab115422b89829fc30e742dc4fdf928e38f44b34fdd8ab617142be4fdb8c6a18627ecc4ff09f600a2062c779018a1e127ebc21503013f5629d8f789fa71b44207841109293f4618689609f9f11bc04e4fcd9c46378a7e5c5e507a20f3426680189f171cec39c8a6902723e2a7e4c98f0c2d3f1e17a82f3058e00a44d283e509e93cee14d85bb1e7616da7e2c4351f8711ac27c89fb09e23f060818f509f7f011404e4c35827230d2741c6c71d052ca65948ef29dff195c77f8a729f7b0c343964fbb8d8e1b145b9c51f16e525267dd89670df225227ddc6f70dfa251a7dcc95f0dee25827dbc6c31f6b173c57e4fb38c36185411e81f09b3309446cc4fad8c2a3eb430c4fb186022dc27d7c66d191e186439d8fad8aea3eae11d81f09f530e1c5b4858d0b22317420882170051031e218836107dd010e3bb875500ba031c02149eb8bd227aa7d3c099053d3e960bb8c949f47002c04f4fa18d121cfa7a8c12f1ea13e7e27c8f9d85a6186a7cdc2430476185a7c8c1391f213e662eb85b69f2f176c2db4f95873612c27c9c2b509ad3e4609884f29f1f110434b4f8d865a3e2e19580329f13063c0c981729f0f0bb4128833e9bcb220c51782ef0e1931463ba87790f021ed46288de49f0b005c2674f838cf21ce27c0c38b1c653dfe2898071095633bc4764e5f826a015a57bc51f08a21bdc45688ab1162207c5488a2f108a2c1c57f84a117621c2c72f837101f60e3c3168af6839b073400c4f7d80f622da044c089001d2d2637b8b489ef7021c474476d8dee1db45d84f798a7a00ca7bbc2070aa13dd6228845311da14dc4774f73827e32627b8cb75153e378a7b7c1ad0b6d3db641788ab0e5d3dae50387f70e561c9c269822d08422b5a7b4c8e904ca239a7b3c5150a9d3d962ad86211ec711447b0cdc50e0d3d7e47482e71cf13d7609a832e9eb713e4278810301d13d6601185109eaf246c31089169eab1c1c7a9c6fb11d13d4602680e89e9f1cf479d87389e9b239c45b88e91e970c045784f498e0e1be44774bad8ab62eb27a3cf4509f213c408184090a213d1621483ff08993d0e17d84f909e2040c20685109e83068414b4f3f828e0524082801701792c7e08582fc8fbb0a8c16f815f03611b3e2288b1f0d9e0e3c1c687dd16e136fe1958dbe948314fc5204f3d87a60f5420383889e7704d44ee4f39848200ca51fc1b7147d0dfe2b9837e98b709cc62d450d81fe00a2284c509004a1432741c6cb1d0528fe38f808687bf173451f41f98df607e21bfc3df06fd22a61af88a8995b0ac465640c98e020322419c5c7106533061a78cc0991b10ec6464d3d8b8e34f26b0c6fd1ac1324e2b88c9298f71bfc63d4beb8dfe2faa750c5751d4133a61378ce8944b08e45124de982ca37a26d0c15b1b4136960268da49e6f10cc30e4f3587a610ac1eb4ac1958200ca3f4c04d0fd13cce47081a512ad3cc60318056904b05f42c947a7815a1e9c4124f2f84ea1b5a570c13f15c13cb623186d69e57283c5834f2984de0c9414b4f278d963772792c00900d13c8e42386169e431bdc54b4f1f82d6164278ec2e710e93c6e1528d848edb1db444c4f19977e01144f04f1789963c5615386f29e2709dc36b4f1182c206ba5b3c1610dad21c65b388709e1f0a9c5fd4f0d9c4621d23f2c7e505e13c2e26484909e1307bc30b4f078d8615f24fdc46b13f53086507884b18413c160ce82969843308423d414f8abe053c2bf4abd8ce62af2781c66318ae08a47794f01801601a277fcb290e593bf65a587289df70a9443b4c1f8a3e11442508c1f17613be61b888229def0fec2ab4ef583fa0952779c55b0b4d3bc628c87269ddf09bc5cb4eed8c4a1dd242bc30d0ab6171c0c788570b4d3bae2f285b69dd3)) (q (ReplayFast.packedGroup 6 0x1ce4121832f1eba04ac05c88f911d21bec1738dd711ed444e02b800ea2230cb41959109221f30fc019510d8df6442e2ad89b2a2131a0c01950b385f62b1c00584712019034e55383c107920f14881840d075e19b44bb838908ca122c27e8fd9187e341c33689d30bc217ec17f85c11f1a44241978f5d025604c405c800f00ae098c4cb80d3113e23cc88386dd216622044ca88e7136239da884c66d047608d47cd86bd0aea1ad24cbc91f121a25644b1899711c5441e3e1891ca20b1f0c48b40d38fae294436e891d11c2255c069890a94670b9c5195103954e43fc09c84e10a6a440686e8032a1ff11ac85250fd866a1d2482bc24320ad43ee7a884f89baf1b6c4418a2f0e16375c465500da01a13e287cd0350dad43de139800ea1e7253c4b189b312b943a636d892d160e24ea806c103026203a27cec68b21d2185a69cc87f05e60bd4162900d00512a9e7ce85851f3634e455390f30272436c1bd800ea1d30b3c3c54f9d9f3a430c69c90f321d2436c5538379001d43d629d8032a1d343cc7ce90c308ca34e45538031064e0c8487483c5075e3f942488fbf0f8e152a879caa71a72437e4db90de9f3b34e417d8f9d13aa43ba878c5f70bca1a2a877c6150c321b4416984f6a1d3090c4bb800e9f3b13c427a86d11f3934e669c85851f362a9c87490ed8272323401950eb827200ca874cd390b0a3e6c5538ecb21cf43940078c4988e6312401950e58262438e007847309e5437e765800e9a7334e455390df21860cd455390df218634e4232898d0065438623284f321260f142484d39954e437c861846506d600c41218f9b21ba25dc2ac83e5001e0f141d784912126011456987c71a72152a869c94f12ca32764b18c9d12ad34e611a823b0b821cd438a90d302d605fc2fe88f714021b6c48b8d3912a1437e17d90af21ba00cc74984f1191a10ec75c80271f5943761218ca71f59436e01984331d6f11cc75b50d98dba259286bc4b9096213146d250b59242243c13290b4947f24744b28a3f11c143564b3895912c6282c4af4e77920239dc46b50d380ca0be410d8028a1a3429c4898b0b1175433e55a9096a19b02e414680c0a19700c419750c98a6a00ca863c04d013d1ad635a85fb02fe0be410d431d8bce0c72862c53b1d2613c2849c0472125430625a854a993b04944ae4aa7954e327486190c10065430e09c813115a543062ba8f9aa17f0a346b6c74b0de132765538c9d1ada15ac2c490ad217207bc30b85db0bda1a2a85cc275047e42c60f48168a15b0c9c845c329006535b68458c9d801a002464e86d10b0a0e2417d80251ada13c264ecaa7075e0f141b585c1216216242ed85f50be217b48568f9b006604e47cd8033026204d425b84f3089e42e464e50bd810e1b7448e4c9d85fe1d3438a90a12176425c45688b314a21dac371895d11c224744b18253193942ee63a86ff123d425e3958729212e195c84c50b98daa3e6c7c681b302d2184439c874f0e3642de1708e78a16722d46a088b8a15b42b485989d50c2942d6472895b12ca350448750b389ea03640198a63047605a436a84f0a1632a9c17d90af0066090c30a50ada15a42be09c813109e942b6004803314c603a411d84f70daa05a2855d0a32153021c48f50a3810e248448b8919024a246a849c0ff01d138de2198e36954f0fac84940bf954e1b6a036c0bd017e04140365093a12600bc01890a30669429e4898451122142961e283af0961428e29d83af07821a0c21e50a192ca208c498509f92ca28044a9509d92ce147c49e509b8a3e24d284cc51f126d425e4b0851f1271425649f8b071261424e1f58ea0a123147c49d508f8ae21b5a846c74d0e29422e17d8ea0a1130bd40144c8f80520f946475087826a04bc16f49f78b8a27dc7794ecb88e23b2a842c66f0ce200ca841cb0708f6114c499508184da1e2282ec565033e417283fc5650b6a16fc2ee81aea0fb15b433e8a669ee73dcc1a14d138c3e344a834c5650bba16da81cc39f2071419e11f81aea0cb0bec1e85051994a2d9281ac27320f13e2e2b285db1f51328e1d08c478a7e311c39a87311946150429f8f8b035a40d4369827120c940d60d6829f20ce12bc6494f8b84e600cc0d68fa6988f19f47c543a1988e0e8483e4c47a0a2311c195832d0eb5311e82882730e7e16cc7d343a187421cfc7d0906917d241ac81a800e87430cac1968733188e1d6c007856f07420a542df507d94d241ee7c6873c8fc71f8c15f507984e2003a3d4c7a901a1394633d8e509f2b12ec7ca507783420a7a83ac32d006541ce2498c5d00d141c60d0829c931717a41cc898a874300cc1d09034a0df0cb404a829e9fc31a1c7f0506d87da1852835c3a5001d41a604d9036a0cf39247d39037207a419682c800e9c930cb47245063874e4186190905f864600ca4b9c56512e541762ee85baa0b7222c4228554a0b30e942df5057846a1af282ac1372099275621d813913a9414e0dd824d0381414604c846f0971413e237846d001d4136340867f0065412e3da8778a093150404d832d005a2fa42d99035097211bc007504787da3eca623c1ab0ae200cc3438c46a08b0b9464c50438ede0052807c74f0e79293e2ea8a4f20151fbe1738af1201e1fba820c1d703aa084412f503f8d061cfa81ec5710ade003a81dca2f181940e62f485b8a06f) (q (ReplayFast.packedGroup 6 0x30fc783853d01a63fb41c18491227a00a455c85c1109600cc8a188f511e223e43108d4aa27b01940198685225744c40074fed8a7a0bec01986850c321d3c7f64f0782ce44ec2f4913d1e860ebc1e2836b0b822de48698f07123e257c49e895912ce1bfc32b912aa23f13c41f5849121c2447c8a3c02d0d153c1e36d8883109628bc78351458e1a1c2c37d8f569e0f23d444e89170c423c1c5a851438d0a078430b514181c6003a89fc91d129e258c4ab910d12b944f60b380d3201d44ee0b380d30bfe0ebc7bd9139981615b46218b110a7a1cc47198617047200ca826c56d188612c429c8033209a185c2df81e1144944de2b68c43158e0e2417d80270c36354c8018fb2a18f00cc0d08297053e0a8486346b5920a049448441678d6a265c89b85fb02cd44de3688465150e0bec63b41678bc20ebc1e280d30d6a265c57785c1150e1c6c35481670706361c866911f02160bdc1f58d07041a3f2436991350a96003c016813700c606c414f88fb1d8b021c76290c1861a23f20b3c99707120bec012802709e213dc6a9816718fe013401890c08d6b1ad4368846505f617ec30a866d1ef544d625a9133808a003a898c5752006185a897c57503ca186a35ac5fb0d6944b606c80e3223600a235ac6b51ef544ae28f8b44a24f12d436b809918c5433627890cd09ed1ad635a83af078230fc3368ac71fb2449c894c0d31c59449e29e84e1194e00ca572cae511cd447e279850d008e446e683800e8d6b0f14069866d0e761ad43698c770c2e0bec0b284911d5b012400746b581a638b429e85fb0bc21ad41e286ab075e3e741e486d70aea446c6de82ab1d5a23dc36f888d223b1dac7a6511b804a0e2424890d980ca003a35ad03501a638b429e866d0e760f142fd898d0dae15d486c90f107061244014909309ee184c35a50f185f600cc30c84f704723d4414f50d9804a0e24248806700ca0abc14b800f034e00ca866c133212543261c684a09fd714d429c8c5b006619940074ea9923e0c544864c9d860e245a540c307123d265e27e8ac68d57247c4868301132d034e0698c9d0d562a04553c5850b123602540caa7081a1aac2fb80d305fe0ebc1c4846509fa3f641e085e503ce446c88186d30aea2a0427084e7203e0b7417088f911f61bdc5a590969503186412190f108762a0400746ab81a632743554d6f847608d410d4c9d86be0d6c238861b1f3625dc16984f902723faa612c1e70c351aae0698aa7184a3f6488e86ab0bf632742c285dd220532765538c25223a1aac2fd848b078a034c1b585c1075e0f242f484fd1fb2119475491030aea156436990c9193a0cdc09a80e52225327617f8243194e003c273805700e235bc86c86dd193935be44188811096281c4ca8b5d212e1b1c37b8d6e96bb254c4b08b5d12cd43267ec911f0486329c2708b789d5313f427f82ff06460c848648147219a23ec7548c9d993a253a754c6db1102281c84b86f7127a3aa446551258dee2d42355cc25070e034c61286ab08ca17fc2b691239d3a1b5a890c5850dad1aae5538c2501a644842c485851fb211943555121954e0f0488e8c251fb213f4245846501a61d2482b9121066e04d407290bd0dae1aac13a817ea17b1b4c2ba91128d57079c36b86170d5642f2890c32303ce00cc84283eb0c31447e8648337026a04e425b50c98646432461e511d81a60ebc1e0911b86520c9c0198c3f8a761a0c61f511985ba4456073800ea21f19b430b4f9d8a6e30f2612caa701a62b1c2c285db0bda30947ce51039f36079c30b861b07d61a2a7cecac71f3a11cc2728f9f9d42003a7cecf9b22223e741f58f9e9f3b3e6c7ce50ff826a00ca879c9a505e62a8a612caa7158e17b42fa85890b0a034c206832704c243cc61290ff09ca3a847494c25934a3f1c61250ff86520c9c28880df219d43b61f58032a17b0b3c161821a9baf14dc87f40d3954e034c2c285891f3642f46c08dd6a17b0034876900c9baf42f40698aa706d617041e28dd708ca137c8874dd7954e42f406985851f36440c6eb813910f610ec864854aa2072a9c1e290bd01a616147cd836b0b820ebc2ed85f50bda440c888c4e10c2a10ec3454dd7a17a034c2c28aa72222122c1988f9b1bae0cd2888c36b0b820f14887c3af0bea440e61e90b2a17b034c2c28aa721e617c485e50fd94aa402a879c4e10e6e185285ecaa7201a034c1c390bca19f28ec019500d88e2403285ed0ff01a616147cd8aa70b82176c2fa90cf09ca185434190752179433e87c90bd85fe0dac47590bd0dba23da806c00b07da403285fc087124142f64418881141e26545838e76a16b244c03d88baa16728fc043909f9222429c41141cf82d2003a069caa701a6138486e81ce851b1bec4d941cf82720cd409c853b1f1a0cba069d103154e0ebc1b583c507920f048598465091613f47ec837901a642d41988dd7039e0a3468383351f36437400790bf2229073e0e7828d84860cd20e7c2ff0b8230fc683910f14c608d47cd90dd001e31042ac86d309ce17fc02b828d039e05ac84f90bb219e43ca85ac4fd08ca17dc87e83309d8b021c85a90bd122623f445d88810a3e3b1287ed0fd1baf354409a8131001e09cc02b40d3954e42cc24583c107920f141d780d30b8244446eb85fd0bca13f488bcf5f11f1445636984e700ad375e27e82ff0e9e) (ReplayFast.packedGroup 6 0xd6c71c51718602245a7fec71b06fa3ff28b7c30d121545b654a8904a2d706841225167885a10ec35e4e3988e2354c71c916396ba00ca88fc74517890f7e16a861a8397447c09e80d3039645a48b1916707be100463151699d4213b45af5167a2c22e7636984ed1739458e09e80d322c6301613a8c04a2c7072c09e80d322c64582631c3df09da2d7c74d82df03ce07b4014810b001e318c86d51659fd6458e2768e9b05b1458675b800e87bf0f7c27b4b5f84ea2d7a631c13700ad073e29e827701ce383c86d41cba23e04f406989b709e213cc81283eb03ce072c6d382d68397079c07289b71396085463181ce82d3067414b81cb02d1457e01980e505bd4576179871aa2b709d43c55159886e10ec2df50b184ea15c485881a900653f467e88908a2970c3448347a780f61e9a88fc473001e04f40698ea10daa13bc5af50b1a16200ca84fc66d191d3fae30a8b5d0d15265e27a83df859a186a09ec0d3027a0f7c0b3909f132e1c5438d86e50dce1d1c1708ab7071211946c385fd0bca4334085911f086600a473c8feb18f2152c6839035026e38aa886cd2d126d427e09e85e5213d442e5128616a13f04f42fb909e8a8f00c42a350f788ca4334248509f827a17f41ef81672155215e32b885698b331644b34e77a26638aa6ebc8cf1662239a6d5c8f3119e45444734b4d96ba38e45a64c599242256c4b088e51b56243a1efc13d18b217941ef4c59827a1d0415b87150e2e2b1c4d282150b0a36021efc8f9027a17f406983df02ce17dc17c846506d6427c7ec8c5911d20be447988f50b8239dc6a5912f04c206c40bf821b21ee1b5c14b860f0dce1cea62cc4e11bae1cfc0bf860d18b1427e2fe83c50bee119424890cd222e427c0249078a13f1b5c30685750e7644cc3738e2a9cef1bec88588db1b5624126ebc4e10e7e1a14308826104350f7e09e836b0b82059c1d783c50bee3e7447483df124e24bc494910d12550f7e1ef88f89043114441043df8df6453c44f881f160e24d449b910b1271059e2f8813d8b82059c2c2813d2296176c2fa85ed1bae28fc27e836b216642fc23588f511d6021c46989190cae208c36490f907bd375e0b3813d229617d42ed858506d617046eb88f7134a13f484f86db110226548ac90f91ed239dc76f892911aa23fc5cd8d40a2b311cc2729155a25e003a8a5c1670bb6059c2f6914b22aa255c4b2895d0cae258c48e87c3153e2dd28aad14b22aa059a8abc65716e945562fa85c10dba220c51790a922a731d48a7514b82ce0e1c8a55151831e2f328a7c70b229b0b9c474514b86d617046eb914912c624b449d8b07103e227c88351498db6220c50790f0a27f24bc76f893ca2771b0c37d88d31232246c1efc3df11f944e632a8b74992b11cc64a404d809a003a662ccc51241288e2358a22a143348c8505137860e24627f6c1371fd9424684889649fdb04bc27a4d239a4624c2764cb7521821ca271cc3eb1c71162628f8912827b04f40b383c18bea3dea0e7c6171e72073a09ec13d02ce0f0438d82e10e2a2bbc2c280d3131a3b2429e8731075e1b5c8989139001e09cc2c44ec9827a059c1e0871b05c22bbc2c280d318161b5c81a85898bea39e209ec13d0b1132560198fed001d16260b385890b0a034c71a8c950c2a13a439f4c95992a00ca09ec167078211cc57780d30a7a003c39f8c0b005a119436a844f0e360b842c4858501a60dac2e085f5070a434430d816909de06cc47b9137011e04ec09e8ec9104624aa764c6e3111a1dac4118ec911a944de371888d0ed623d44119129917a33ac46a50d18c22079427a80d900510f061e0853d01a6434480750f191da2c1c47550d18a7a44a2826c03301ba412e8a180289cef244c48083011ced0f0606983c11c6a00cc34291311d253fb636a81a7053d325636a8c951d250f060b385ed0e9e263406990070e75059e1e0816708ca265c1c48ab70e353df682581729e0f0c044844b9b860223fa55cc25311b5209e0198c93001d059e1e0899702ce1c543a683c1132e209c6a982fb078a361c29e84f30252352245cc07f1301209e1e0899702ce034c1b585c11e0e17fc1e283c9075e209c38d8d870e2a438417090930216144c3a682f71b8614dc3988213041a44c47e486d322663b047b488f718ca3f9401982450dc606144418881111622344258995108a1dac45c82851efa23b2413c99706d60e2417d802509e213dc8668b9b1ea2144c55c80c30a7614dc01986850c3243c438d81db05c2051c05c8fed123a24ec496890b1192114418088269fdb1b6c445888d0ed621144408a8f11061f8442588b921a2099418082ba9173242448389051172386c7ee4f078782265c0698c43226e43841e283af209a44e42a543c182ce034c1e086d108ca11cc563838905f6009401386150c362d747d98f07005e3fb4345853d201d3fb633e85e91ef53c1e0749003087613d25aec615047a186a1e0c16706d6170489d85e91e0e0f0486985130db6220c440884b140e2d746c4c35511d131fe63f8657121231ec48d4c7f923231ec4834b5d92a636245ae4ab9958e0e2417d8025004e13dc6a98f5118fe002425a8c790a96186401881f0878344ec2f4816706d6170489f816701a63c1c1d783c1187e3fb429e8ab91fb244f627080331a971a146534ab98b82059c1e283af0782))))) (q (q (q (ReplayFast.packedGroup 6 0x1dda002c5130d1a170400288d50a3e1b6c46b888108d6281c8c388d30dfe09545ba86630db622343b588831096156c00e81bb057215fa00ec5250a4625fc3c8888d0ed622045038883141e07fc0c4801d0002088c0308d1e84ab0bfc183830d11a620c446841ff8e52198c4bf87810eee1f3c12a8df4800b170436e85c1000a147c491846b0e0a144c3468ae322fa18c40ff4ae385fe0c1c186891111fe20c61378c2f230918c628f89230ab6144c1118d19117a130c8bd422391162114441884b028a3bdc2ab83f91fb907fe2928889137e465c2ad852312fe20c43ff8883109622343b586310eee3f744f2814306e60d242d285a90e4a06e41a140058b820014441884b106622244df888d0ed61d9c50781ff057100162e0800481f3462c34685c122fe237449489590dee1b6c44188891102222c5078a2f0ece281c4228bb10a461494385862b0c5a03e4571822518ae088c11481bc95c705b42bd8483104603ec57140f98f0203e43c1517fa31617048bf91a191c61b6c8cfc88311122204517918f137e281c5d88f030c5a46628cec62d05da30728bfc5c10db645fc8c54d198a2623fc45e851f1a32248a07cc81501f2466e222855690e715cc4394005911226fc8cb855b1106283c28f85230a4a06240028784a2ff170444489bf232e156c441884b111a1dac4408a070ece283c8cd892f0a4645fc0ff872122fa365c0c4519b9106212c69e918f0b8222244df9197145e466637b85230a4a25fc7258776a32f06343318ef2a2fb22343b58883109645f28cac1e70051464e30f857ea323220c5178e4aa31f28bc8c6c62b1761462e1e088f0a313021c48b51878c6a46140f382f3133a343c007857504ea30144cf8ddf05ba04c40195185934a40928c1c6631d9f0c3c3944b3587ca104a126c24d1d9d0016403800482cf17041b58b3502cd46063bb84450aa7050c2a942eb8eee1f941754e3f9c9638fa8bfc5250a46147c0ff87290cc61e1440380050eae45f615c883283ff14942918725061e365c0c48785106605c40ff82050ee607044d48012a2f722044ca8889137e063c2d48287071601c425b41898a4a1d5a002c00503120e442d4449b86e218ac2be43518846126c1a88390a2df37ec2648d48987b12ec61e4d2781320e5c00743c1a1b60f0431d85670b26349c31d916f042a2694846517996ea24428bbcb7511d145be3a68aa29d73242466b88d09a4f0f0486d86450ace164c75c87151a4e2a8a8b4c0710535459627c81031b6d458e03a8980a20f28bc8838962a293022c00744e98ac216921e0c4e9078144fe25c83b9096543ce06e84f2a1d7021c48c50db8b0e059a274c4e911ee187c2e086dd110628bc47d8bb111f13f4630582dc9f733e7c7dc86f712b2243432b8fbc9f3f1cac3938fd10cae452a791d16f12c93afe7ec8ad29c6f436c4db4c638a763e0a5bfc2d909c638b21f3c2d107ce13e2274c0d309d2159c2c98e371d72318c5bf89a510fe0bd401483e51d6e3e7a5bfc567042a440c5bf887e9d73159c2f786a91e4538de87987149a1f09dc75f4c6388e243a2274c5670bda343c71b84e91f3643aa274ce371fd60fb427684e909c20f945af8c6322c9343e2b385ed1a1e11c42398f9f07d613bc74981ef16be185c7cd868a9a1f034c2f68d0f0ace43a475c8f9f227e0f941f581ef02f2185c81280290d163e6c7384eb984ee039c7a889b709f2440c7cd83e507d600a475c8032a27f034c00790e987da0da430a84391fd52a865508728a1670e5c1b44f59a266124a7a8c0e7136e36b416c84f91fb2043c20185108713211c1c4817c9d7304d408680569bbf19c46ef4c799f3630624cfc3eb0cde18522c2cdad1fb1137e0138f588713085416d413d8ad215ac00740d382ce17940b384df01a6302c09e41cb88e200cc07284f8827b059c0e5913f09fa17a42c2813d06b2140c23884df06b613e47a8800b01d2288c1b585c12165059e26f80d3227e0e244cf8166871331e41e283af06d617040b38f9d229223da0b3cc7902ce0bec0e5840d071211c426f913f09f2140c0058eb90b0a03a40178feb18f2059c17d81cb081a0e2489f89a51d72267410690e88b0b31e40b382fb0396103489f8585134944fe0e5840d18f2059c1c4847109be3d0a2c2ceb91849059e2c2837b02cd44f61838cc48b0b137c0e5840d01a6161401480df021e0b6436a827504ee13e4850c3ed001d16162c281cb01a60dec5bf4fb391aa063c47f4b7f96fe309263cc3790396034c09e8fd903ce31e43698575222a36b263ccfd90c362dfe27390a0954f079c7ec44df89be072c270840d1f662a9c29b853522d217c42f28eb91fd5210e5bf8842954f31e429e853b03961384206913d154e3ae48b14aa7954e137a89ecc79039644867ec853d0a7644f263ccfb309be072c2068c790a8e45a475c85e5222131e67d984df039613842c285d918f21852850d1211d3636b27d9c5f709bf137c1af800d03961384206836b0b8225dc4ce8e3716ba19548ba80330a7a45a48508fb30046083428890e91fd617a41b590b2a1d331dc38b50a18a7a144c0f389a5214244fc37b8727115a207c52890e8a27f44fc4b1516986f2137a890c27503c60b7a26fc1cb01a604f48b48e9b09c6137c16f912103ce3f6456351758a6a14e40195173855e0a620e5c1cb06be) (ReplayFast.packedGroup 6 0x439c3a18c630e721cec29e910109c22bba873c005234e19b4683817f05f2439c63187390e7614f46b78032a1cf001426f91a705f219b4683817f205607847ea8ecb21ce38b28d3c0050cda079c30b861907d642b48d2cb9d1c59468e36386fb050623f2877c5370e713c2e785802890e711c44395009a01224f2846c53d21c93fa6069866d00520f9459a90ef0d661cea578c93d15e2244a7d7c08d001d3c2e1f28fae9b271cd47f484f88783019c7854221937e21b432d8ef304421a62114c65b0d1e364c4bf4005800a23ea00ed0cd1bf5001611483c1000a00744a5894d0cae253c3a6896f1102281c5ba89172342461c8464229845223da8d0c98f0a06467e4d18718845308a4479519b9a921242114c3c1000a17fc00e82290c3e06dc4c780f10ab6170447a8d090db62bf44418889109621b44df869907e629cc0fd814f1ef908a64798005003a423400e83c1000a17fc0db85c10ab61b6c44489bf1102281c441874d230e23d432b8a730fd608a46c44e5f9e8a113421786148453108c47485250dfe2cbc4c48e5f0451462e37f88e8a30f14047ff8716a30311948bfc4c9091945f628087149e171194785517b8a3e3ef28b6c3e51ffd455e2ad8afca03711ac80d51259bfe0e344c18284a1a72174112401d803a23ea80dc47108e6406a114c729105e08a40aa8ea69c7f189c5d8401d878223c41e0800521a638fc2e0801d11f138fe4aa894b224a256200ec6f70db6220c440919f140e29f4517855b0e4e1cac32b866312be38fc00e514b92be455c48f511b91761f0c46550819272049449e445788ae0182681c7751a0642043a850b395c6003a844c7750eee1e0440b813f2335001600288faa0db30cc64d504783da343a813c27505b93d4611d82d8960b13c458284f483bf077c16b4f0589fa2a1a774cc330ce2329a771c9a509c2138c7554ec59ffe1c72755c2f303ce309436982dc9cbf1d8440483509c7f18b457e8201183936761388f0493231c842328991001e18e461983ed1fb236c2559c5c1156534f60d080329a33046c2a842eb85d613e2658c4650919326e2ba899f193600ca64ec00d0ae6411a64dc6712261321e36d8883145e44120bac17503ca086a61ec57307da21725eec7c3123100162fd800495c70f947504ab584ee3d4472f803294bf15cc1f6899f1bbe072a519c0df09f127fe02f80ac800b001447b49918e42003c2b9906c906311ac07382771ea228f416f88158a721e460f680328e4315d413a8c9a8c6f09dc7a843b5861e38fa175cea1222908967ec9026800b0f0400288f081ef15cc1f690b2800b00140ff84650b8203dc27e863501a61c6c2468d8b1bf613246a4810b055e39ec2798dc300520024022854b0a8e0bcc7c881b1053a3b1207bc8f301ee1a342e088cf01f21b8c5a288831102222c3308663140e2114395831112fe1e0440a88f91096463c69e918081f31bdc47c40f7800a07fc232851301f2426425d80f70c723f6475f850d092103de00281ff01f2256437b80f71466246207bc00503fe03e44ac85c10db6220c517919d1102281c37b80f7061e38048cc41ff8c6e0f94225838309f6104a07cc0050a26170407c86391fb23afc28689ff0ab6059c6fd40f9800a17040ff86f70e42238c2ad8d9d111203e44df8a5e83ff17048d085c1156a170436d8f7b0b8222244df91970ab6220c4258a2f000a03dc39285a5071603e469e918f233103e62898c3d213903de00285130e52195407b8ecb1dc6446c81340f78a261d247ec81e70c2e1b4c07b82e104261c2c35e909d076a30f207bcfd903ce20c430c400591e600141e0868d0b8203e431a80d30ee207fc49386db1102281c11286c30d8a1bfc48b80f71ffe3ba207bc6db1116211444489bf1106283c411854f07f21e4407b42258e560bfc8b682eb193907fe467863501a61dc42e0822503fe23aa3c8c6610c6310642d240f7934a11f42a8854f03e603da0ffc6db111226fc8cb86c51106283c65f888b108a1bfc3828cb703fe0bfc1868630844b1dc411287909063139c16e47919b3a32c44408911140e1cac54a82ff05d623fa112cd9d168a220c44488811116198c5078767140e211411247718c6a0f9422585010825089639582ff14fa18d46588a950622089431883e50896104a318c8e911ce0bae1378255831230bc84442258f021dbc4d28551190e07cc19e80130eae05b40e040f9800a0f0434685c101f2254437b86db110622044458a5117ba28bc503884517621c2c3938a7d0a9e081433183fb1d5503e600280f911c6170437b86dd168a220c44086610cc628bc503919d003a1caa07cc0050d1a17046ce8883111222044458a2f137e281c422919701f224bc37b919d231e29f4395831112fe1e0440a918081f3367444489bf232e156c441888b108a283c34680f90d8a1bdc65b8cbf03fe0c4439185a50a9e10644c841ff9102281c1aa888d0ed61cb48be866105d503e66ce8883109603e469e88f883130b6416b80df232903e644489bf232e220c4408a0714fa1cac47c801d945e463c71f40058d1a1704289918b01f2001446e892921321b6c2358889110222343b38a070ed6461c48c86ff0a4a144c0c48b75003a20e40b8822483130bfc89b88312295007629288390e520924112822b1bea055c0b681bf00261dbc3b88d031df2)) (q (ReplayFast.packedGroup 6 0x2c1c65f89ef1be215ec628510185fe087436386c50d8643840dd88f111e623ac47688e7197e27bc6f891010505438636386c50d8623c447988eb11da239c50089ef06de2dc2869d13f17fe01c4852c2ff0506239a3c9c0050086403c247873f05221cfc4748793175726347c647938e7e0bfc39c89a50e1e2eac80681f31f1a220c3f086c70d8a10541f5800f09f2186401a80c303b60aec47a888d0ed6220c50782e511e223ac4768cbf08fa1de43bb879300c2051458d83430a42092c4bf4291a14a03dc89f80990522003c2ba8b96a01f119427e84f316fe3b2c27880d907ca263c8964c458d063112802cde31fd33da414088fc9f8b10e47e248b9899e4012021cfe90caa43844ac80430bea238c2e086db111226fc6cb8881132a001434186850066044c48f90db091e434c49e900f121a09940c78d41050a16ac18988b8a1c3010c2fa8fe9000a1a143418655091e170436d8883145e00cc807913b229d403e196900ea13f3b2c26f909ea1a7159c23580f7227e1b5c019812f012e003c27c815d0c06164a6e7c8d31b9e23f2105c20b1339427e1f68ecb22ca32723c4c5670f114136898904d001d2f9627f8fd91b6e2f9410586169d8b0fac42e4d2982f62f92021cd29091e00142e08ec512be25644a8891f0ab6427c49786db11122204446886d137e2a3c39c865507e63bcc2d2868321a624341328c07032a3ecc49e8451071e0e344e08cef0a42010c4bf4fb39f661cf284fcec5123e34a400285c11fd2195434190d3121a1b6c4ac89510ab617044448881137e26542d2838b213e24f41c7838d1f61434e39e824320e9427e25d8f9c9fd3123c5dc800491230fac4484ec5800a123c694873d0e723ecc121865505fe17043418033065a1b6c643888311123b1451789bf17ba3af4779855b0df6169448988fd071e0e344e04fb3848611ac84f89dd1f8a00ca7d8c2651f613b164418881145e26548d18ebd8e0e1c2c1738f568087010c3128afd03f61a62748c46b09e604bc89f4e2d92aa227448c49ad87ca26b2694c48f0e9d2c160128411160930fe194800f0c6f11cc31b4b5b8ace267a247c5ed091d2cd64888fb3195223fa3c4c6171b42164a326c9a50c9a3a42247c48f000a1e247ea8b350d5e2f1259ac1ed0cf60c9c6ef91a50c3126467ea867b064e26440e782770b091e2600287891c59297e75e889e8f1300142478327065200cc3c48c6294370fac8694789800a123c193832900661abc4cf86d107d6297c175448f800a123c3c48b6d1ca23f523c4c005091e1d0c3c48fd50e6f1cdc40bc23b1fb61384543478996da00122fdcc33133d123e247891d12c60b9c37d8957129e156c34680050b82286c496870b113e2264451884d103e2a445938845093617ec870893b160e114457f836f0f1227bc01d826b04ca1d544858817166a2d6a2fdc5c112c624b42ad891d0df60b9c385889f109a126c4518845164e2a4440f88990d1a1aa42fd8bff12762c1c2288aff06de1e244f7803b04d61d5440b8b5b888a38b4289854e8bf71aa43578963123a1bec173870b113e1f5c39a85fb11c24544485832d065600cc64d83eb1d263eb426f84f0966b0cb41958c63006503163da80c49437123c48e80050cda2cd450d873b091e00147ea89570656242c5ad87d522a217ec4704b5b891e34a259ac005166a3f542fd86af0a7a326c06982f902fe44845d18fe8966b00145ad848f0d5e001488387d501a61acc336891d12ae2cd47ec900d1a0e003c2fd88e1187e45447c6890a966b2e8c59a8ec49a5334a44b14ec59d8a2b4a8d3c26b1a0544060408782a05b0c9481650e18a6e43822c2c4e30b09439e2908cb684fb16a413e8788a1c311ac877913f18c638b433d90fea13f14dc09a913e9e17051472c448f800a123c3578f0b178a19b47ea8738a0570c9c812c721001d3c2e24780050cda1abc31a861f0b821b6c4418a2f18c61ce429e85fb11d2378c71c86aa96ff43845bf4e399b7e00ca5bfc4650ee313cc8498494891f1dc45bf8f051c7200143b88b7f204a448429e853b01a617ec0198c9b02fe0be45d18465001e40ac2478f0aa0570be43368d6f0e7540960028a1b16ff00143a18e3905f21dc406985fb16fe14ec29e8c9b02fe44845d180331fd307fc232800f1fd200a4247c0dd00ca123c08884c902913fa60f0902a96ff1dc40ff8e3908ca034c002866d16fe3b2c2798ec5a25a424c6fd4b7f800a38b43b88fd9000a1d0c71c82f90bf619b4683817f205607842e086e3110628bc359900d001e30fc5bf8032987f11940698c3f07d60ee427c8047092538e63b88465000a469c7ec9025039e2e8c29e8c9b001d1dc62fd8770974715cc1f68e3895df1f0c47e47918da2039c5d18d0e8ee300148738771134a2bba3b8c5c10ee21e425bfc32d16fd1e463718883145e1e4447c4bab8aea185c30a816517552dfe35587919ea6453a3b8d0e701a600143c887430ee226947624791a1ce00143368b7f1fd2037c8d491010a76427c00291a9220214f429d866d0e6a1e4430b86d305bd46a664d832916bd2dfe002866d189a2dfc631909fa15a1cea5bfc0050cda46a401283e515c6427c30c86d10da6364c5bf51a9800a00a406f91a91c5a44041948c9aa3531cd427081890da631da880c0051c5a42b41f58e9309f1439e002866d234e) (q (ReplayFast.packedGroup 6 0x227c3c68d0388a223b2498c2651b6645423efca9b126235f43ef8d029afb23e47b888f49993332445647df88d625644ad913717ba35f463a8a2f14c213147b487df120d24c649888f2a0f7131478a493191d2010c49886f3010e0a9c151907a926313043468930a133368430d49319262059c4898921123e245c28f8af71b11059e47d88ed02ce23e2498c931122135f648c895912b644dc4628d7d17b941ee47c91531b5744744524931925e24c40b389229a0724644ac8d0312b534a657b8f2082cf147c4f44043808617f40b380431b561d0483d873d176a090c19781311a5213d63a08bb50e2a180c27a4d298086059c6d587411a5241ec28190b7186141ee6d5816700861d04332500f91e22fb44674fc1810e234c47e90eb10ae23d26d5c0430bfa3dea0b3c8f3008617c40b346658e7a1ce46df832d2211059e47c88f11a52010c2fe8f5f008634a433285fd215623d447480430c42156c2fe84c708ca17046f1889f1142213443681670926233c58486550e7e0cb47c690931475199669480430cca17f488b46659b56010c6948fc1008611ac89f84c10132026c258839b072e3d3c019800f0dce0cac3324fc191f223c447588f511d218842ad85fd0b82378c37d889f1142228c4268845149215f424d836f11da08847d9cb270ab62a44228878d04da09ac467875513de3974873897e9ee323ec09288f09d2308fc0da4e6592be195c4b34deb805e451a6d5c0430bfa36aa6e7c4110ca536ae69490aa9ab3195c7b8485190a22cc2694c5f70085340e84c89e898a329548a84bab82b2003a587c64f22f92ade2788fc109f121a64d284e50c8644ba3f1cecb228213ca021c04311ed1d7613286fb05ce378c18087e28ca3092c32d88688aff19440bc859289df2554484915111bd0c4e51c871b0b26085417b42919252248c5b888fe82d300bc86540c586561cfa021c043091e03142ff863b0ace001486d8593108e186c1f286170d0a26746228f4502d2119423584ef09ca0ea443f871511720b8410a8733005200cc083813b011e39e2123c87f09e60854080802882d3010c24780c50bfe159c31d90db0b2605ac42385c10dc622243b3899d0dae40d40b48881132a36aa0b4c9191236234c1298dce818b010c06290db0c76159c6948593134a32740bb887f05ee040487140c58b82001402180c5048e11ac189847308e21b5422786d111d205a47b486db1106195414891a282d31a0c0b4898f0c0613d406c8101218e1ccc38c41698d0a1a0c38a871b0e662adc019800f21a205a2189c47308e22694272864322a9091e06286550086170412384f31d9613c4061860d0c061b5c069871b04c6014c1708e651d2240d436e88830fc20c4c4748291220e0afa148c6c50d861b744408a8f132a22244df88f111e6239c4768ef30b4a0c04141838d05210c4e8b78cb0852327bc4e042478086269427e8005018a1a1434186550b82091c7d9907b1ed20a44869421f867e0d0410f81150eb90a4636d888311022a3c44489bf141e07cc36186c50066044c47888f311d623b44738ef313de301c68142478086269427e80c50b82091c1488f690dba220c440888d141e1dac4748313220e3142189c5c10dba22044ca913f00e22b92148d1650521091e02189a509fa001406286850d06123c2e086c30d8a091c474829106260c0447343138db6220c446876b11022a3c44489bf10da283c0f9865511e223cc47a88eb11da00cc4738ef307e627bc6f88113032a1e0a148c0430b821b6c44489bf000a1ccc4d2864301a6140c32a82910dae09c413988f3001e16941c5887285231b4c30690fb1d81091e36380430e26031400289a50c86034c0f984fd0d0a1a0c32a848f0b8203dc89f80710066044c04b809b001e1b740a68175110622244408247141e23a4436899511ce0a0c1898b9b1e0e45c46f5869c818b0014021900f091e1704148873f0f2611ac36d88830fc20bfc36881b7161e3da406291011756187c2bf898e97571c6c30b82e11ab103163c982ff08d6113c36880c50c3e2eac4c740c58db6220c4748f690fc20bfc38d861705c2076c1068fab057605340624d03832a1d5a062c6c30db6220c446876b11022a3c4ca8889137e283c870833f037623c447988f511d623b40b9824b197e27bc0624b0f8f260bfc368832b065a2c3c30f898f224223a42bfc0f10db622343b58883141e212c440844f234a1b2c13588f111d615fc2be8cbf03760dbc68151a5889e468e417916591e244ee2ad88f2a24306dc5d5c6db110603c4446876b141e212c2398471089e23c447a88eb001e3edc65f814d03761de43da9120961f1c6c30b8c45200608340f847938da22694272885c852300140218b0f110226543c9900f05223da45d590d391e223cc47590d311d9448647888f302e62792883d10117360c04483890521a62402880c9171232244448990d38ab628725d5cf6921a50a460028043161e22343b588830f262204807873f05222eac17f8a0f134a23a4628c1f311e223cc47588ed0ab611445838df1143a32fc1b791a68f2706dc3c98881132a1b1c0028043201e123c2e090d3110622343b58881151e265444489bf141e1cfc17f9101065e044c7c889a503e6220c446876b11022a3c4ca8889137e21b4507884b0d8a1b0c87088f111e623d447588ed11ce) (ReplayFast.packedGroup 6 0x1c2c44f88a3103e2a444228aff19de12843de8037130109b613681670c8a4592136c1750a7614f42ac91651ca200ca0e6c8f311d223ac3b488ed04da021c0e6826d02ea23d42a38bcf05463674228851311f60c1c6c488ad11622a444228ff70bfa34b425088b700e20e2c0a2829d053215540c286d304e610fc77f800f11e20dec1e881c30b211da6476817511d609b4228851311f63da437f8cc31b1109b60e6817504da144c29d853d0e8238e4476845111ea00cc473821d1516233c3b486f5116d1da63b48b0a84db23e447681750a26114437d87c3113e228c40f8a910f1a21145838aff10be09b41358cb70aa21d440a2878f00c12a2e2e5825322a21f643ed87d70ece26fc3e687f113de20de41b8add17e907360ba8513039a059c3a388fb11da1bfc6c48451010e22b47528f690f191cde2fb8a8a839b05d429d853d0e8a07340198737201507360ba853d0a7607325f6c32b201507367ba803311f2402c37d8f8d1ed20732428c5c310a22fb2838c2a120e1205e33d8743102d41be2fe86eca05718ec69290299b42185a808c63b0d0a3e6c39d4e519ca2402a806c7411b7d402e3a2867b0e753fde26680170bfa32842a58137025a303a7f9c5f10c76159c5524ea38bfa3a8a7f2c5671ca318cc7cd4817902e3942322c7470bd619143764bb38bee13345d9440b8816113208fc453023d3f0e38f90968fdf0ac43f74d398c7634e2076c00901d93aae3218eaa9e6315cc7984fb384e641ba72fc7ad1cbd3e9e1398fa694d319f4877856d162229a439c854114c616fc019823b0c3a3e6c20280c69cb7171c72d4f6b8dfa3daa1dac6f707692ad60738ab49f4b15c48084a7b899a29ea076cff301d938862e88e2088f30e3c23c42218b8608827cbc1ef1fed3c0e2e28f028323158c0c84be58ace2f927cac5c7232d3dc609c90e49e631b4485e4c9588e23252513c6fd144d338629b8fc295332a6467043c189fe0f02774c0231dd139fe342902a839f073c4db40f788e203da734d00d1d95397e10c90289c8b11a47f24afb8ae22bea70fc4631f2937562b28f969b9315ac7d24dc588d23cc26d9c1ad0eb532462ba8c909b230ac489e457f8ad615fa658c4fd196131c638f90ba895b12b46384d8186b639a23d6c2190f591d5e3bb877512fe06443a843759b220dd2114c625000225bc446876b111621144408a8f111221b44418a0f1782148411487570606092c34e8d278a9a0d0a685c1fb04062b7c2a6869e96cf0c1409f8dd496b711042a747bd8a42379a0c8c65b0322169a3bfc65b1c3e169a332c65912fd0f763e6877f094214741ee4651861e198c39644f58c662d6a0e6cdc5229d05d6021865116ce13d423584c1096612c437986ed156e0e5c7a2866505f6342c81080b3055236940e68bd109e62694389870f02ea086c0078613009e2e5a332c5670c7636045cb804f0516057413c44f59a4e13d43288b67008619942b3863b0b1a163c1c2816b1cbe2dcc6d984cd11ea211c30b861b0caa10d46d783d500223c6c043891311a623f428f82531f7a281c87585cb0f7a07025b9c5670c7616341c28e5f11d2342431d85670b1a0e14552858f06f62dcc6ad8bab20f21b5c73f902105461ba442383d517e610e46d74b7391d62dd445688ed15222f0a332c4f5008619946d98f7a8ccb349c27a8b6711e2199447988f511e23dec15188e90cae156c37f88eb11da45dc28f830716e622b477f8263152206148b48d2c8ccb3da433286ff227a23ac84b88ed115a114489d878c9a4f13d447d4cc9871639125e1c8b711ce01ec6964ba7898212cc69384b096e72dd466488ec96cf13d432880430e8e2d9c7528f7a96cf1d1c6e48747150e18d438b89a504261ae433886c1042a1bbc37682a90796074c0da88690aea2d9a322c7471546191438a89a5042a084c5e183bf0d81199648990a7124222ec5b988fc89eb19443a086650ca2010c3a086ed174e13045da873d04861a0c197813109ea140422684cd11d223b447588e71ee222da5d3cb6d0ca33ecc5d3846b0ca2010c26086ed096612c41cb900b0e962adc2b386d70516013c007815d02c216442c783b10c7e180c39f8e2f03a6445a805cba708d6130425883970ca2010c23584b30ace18cc36b858f009e05740074fb3974e31543284f7188a2051403d8ae70faa1f6c50787a50f9a2c1c05784a506d600445814ba7974e23e27b1cb5d21313c5658a88bc974f2e9c0b388e89b67133478a4ba791d22a6c32880430df636cc4758f1b1ec61b44227847308e22e9c5d58e7f204219943748db5070a162c72f8c4507520f525d3c59106d62e9a7b1c567213e43e26d9ca9b0ca23d8c4308f711b652e9e5d3914e9ec713346d94f4782ba163a6c2c2a71b0936ce37d8dab229d295652a8ae784ca2b9a628c38b087e0f323efcc512015194647c87df1b6623cc021865108d63d0c7a38fb311e63d8c3284fb38fbe36cc5308f71854e445a7b1c4c107ae40847a9c8f511d23d34711889c8ca323c4475855b11ea23a4476889d0c42170c17386fb113e228c7b18651136621344228f6906e20dbc52482a31f6536ce0218b3311e63d4c8b287df008623ac8a788a3108a227c5938a91103e36cc47486cd05ce09ac13688f511e223b437985c3099a2c1c32889ef116e0dbc0a287550aa214844bf4db3a29e)))) (q (q (ReplayFast.packedGroup 6 0x31e610b818298cb11ac41880e7147a31e429c8c65006531e60738a3d08d626dc5b98c4d0cde31e40194b6b8e0a1bdc5a58fb88f471c1423583ed0f46187c3378ecb09ee144c8ba80df03da18741218d5f05ae09bc5b588fa9abf086417e4c6583da3e6c6878c5b84321e9a5b5c705176222645038fb8902b005440a88f894c309bc53082a519da14d4830481588d63c845b58f210da631940738bc3147a0b7440a8790987f13048374bc38e263ffc1f28eb696d7151c36b4b4d84de3bbc1518bf50aea003c62d80e701320c8c51e8a6305352cb615384c517f5151e235827504ee003c1f68547131e1c3c6d8454797463b8c5b042eb85d61d2c00a85671dde2d542608e0485d70bac2b3863b1ffe151c38d4b0b88fe3092580cb2d0e512b8e1f58e9309ed0bae5718e9305d52b8e31e8ae295b339440194aa3903e1e34519c47b04d2099c70649d19c4626a24cfc3251b3921c6134875880eb1c9c37b807490cb039c19b80331c6e0b643d6899e90870b845a5407580ea24323d3c6531b9e27423d1c47107da2d348748b5d22223d0a3b7c53d187d191e3238bf68ca3114458b42eb8ace18f41f28b5d1fd62d34888837f05d5005600a88ec8a8f26940f38c25220611fe27382da802b0054479419d9b3238d472c8032802b151c00a819d08fd13a64328666833b1b640b386550ace36647ea8d990e7e1ce419480331d8a0fac0ce447f8db2059c2a3801511f6195468485670c663bfc30a861712ee2abc74e84730f1506764ed861d1d26364a00ac6d902ce151c23f8651033a005443588cf1466172c584861f0ace36646228ed688ff005445685470db2059c47d851f15da1cb48bd88f905fe239c2b3863b04de356c12a8bf5216506764758015113e21043f885470db2059c0ce86511466361447c88b7028a159c2ab8aa311ce0dd43d386291b710dd6184824b0685067600a88ad0a8e1b640b388fb0a3e1cb418685671c722a8c473413d84de0a5a03ac967213a3ef200aca9111d611442a386d902ce3e54346801511f6147c69684a100e20e2c2f880750b96233c2748bc304de0a8c7518b0120362a8c14c874b034206742b4832306ea003a03ac68d164e1f5c2bb813d119e01d445b8f1b11ce375c0c78f2680eb2c9c6cb82531522114428f84a1071a0e3c69687c1103e051403a8ed3108633d45b581bf015611fa09ec4511522147c2f884a1071634b40388b2709d204f45e144e9854e005c2668c0f1b3e0f5479f8385005e11321bace3701ce140c0378056869b0e34274413d95b22a8a00acf95152223ac2a386d902ce19441a685cb119e361445b801511ce09bc19282a315460a64629813d1efe18da00ac14515221f5c3d1845100f62c2c2528e63015e14842cd8015050e1dbc1848780869b207c583836b15fe2c9c2bb834d1abe233c1298d9706ea22dc4678b270f8217c478d88e71bae063c2ac8f1f03790dd60a2805b0ea21ff45b58375088621c26afcb27103e2c1c1a68aff1b0a06dc59388b7028a016c6af88e7164e1e8c603807b0ea2410c057434d871a0d342d24d5f85463ca455181851abd3e5640f88eb0a8e23d47ca8b069fdf0c244c04f9586d63bfe2f581cc95b3156456c4a33946623d2587c36b0399210e22188430aa12b6656c8b0095472e54151901a8ca31d045518b0f1ffd151e36c81670a8e3bfc47988ed11d623c48b288f511f6170c2288d090a3e20b47ca8841196e19427cac38d071e11442e18a91164e34b45398071030a2704473826f16020a6c46788871f2a365c7699162867b22b443588410aaa1cb419e869c960309bc5804eff9dfe1b640b387411e43468479047a7828a1ef464c805f0f4e2bfa7bac24b0d313c868c387149dff151c36c816711e623c447c88f5024a23ec6cc8cc31daf00cc752c3291cb13a3e8568e591cc300cc6cccd9904ee039c7074e5981ca2d7c728c02d0a7a072c61f4e39899a3c3a0e5c3ed0395366634281ed1cfe15cc694c3ed0c39330e29d8e3507d61a0c4ed8e93218a13e426f8dcf179f0b4c30c46518ab611442e1882d071e210443588ad1d0219447308af78f0236643ba466f89be373a2a3c6d902ce151c326c7470c9a3a3a2a3c68d0db2059c5e7854711e623b447588f111f223ec57b86f71e4229b447382ff04de0fac3378eb701ce313416c466f87d619bc5fa89db001d151e5e7868d0db2059c661854b0a8e04cc09b81390fba239c47988ed11d623c447c8d2911f5359613b8c351b5a2c7c02b47dd84de0a643ee829e99872f3c34686d902ce23cc47688eb11e223e447d8af70dee3c845368aed11ce0bfc32a826f0c6e1c845fa800e98c71cac39382ff0caa1c825fac5731dad1cde1528736979f1b640b38a33a23e1d146318f79153517ee1f58a330bf52dce01680e509e613e42018c4d0a220b740868ab5155f0fb47f74a8ba10224d235ac6b512191e8637d86ff12cd08ce5078a2f155e2c1a0b3c16711ed07664d284f283ab07640ea8233036919160a28ae70f423962136c4e1134a1c3c6a541cd8ace35920b3c8f311d20734136864502ea23ec0b3808722ca17c47fb8b728c8b05d4289853b0a7a19123b4c5630ac2156c36182e70e16227c451881f152221145838aff19de153c01b8df316d519162ac88ed11d64594019821d0c8a23e43a090108c8b158c36486c305ce) (ReplayFast.packedGroup 6 0x29fc00783ed1aa619bc626861505b2195413780150732225a53fc1370272359244bc5390a2621cc1b588f511f229fc44b8b4d8dee23ea53fc89f1132207c50380752129261634081ed0c3a29fc8504639813e00548ac8639006200bc36a8e9309d606ac76c4639802a277400a809f086e10ec2da8031172a0c7231bc1e70c72185a288c275211d027e00a856d013d0f9e0128c4a813f144413a83e70c9a00542ef809f05fe19ac0f78c9113ba16dc30b80df033e187c31982dd130a0b8423585fb91f623e454f851f11d914461f3809f0c9a00542ef85111d2617ea1f3c0150ada18dc00a83e713bb0fac33f89da932f10d42188afa83c7078c16e43e7813e18dc74981a90dae0f9c0074637802a15b400a85e50c6d261613a801516e600cc8588c791cad18de04f898504ea18dc00a8819132e2dca472ccd711c9265e00a881901ca00b4830827503de0b747338997215e1eb430d49978e960054235844f1e8a27747cb82fb0caa2d341c5899711cd2d364ec8fca93bb1bbc3768b55055227640cf81770776074a4c2c9850bca00524c2c637013e144600a881901ca05d400784730a21206640a8a6313ba16da288c4f309f2313420183ed0a22003c08682770ceb12ac55a4637802a15b404f80150c6e09d484782751f8e21a40f7871b05ba037c4c74637835233fc0d486d705a213cc2818819001d06a62398f12813f027c3268637002a177c2b681a90cea16d41d19024835300542ef898504ea19ac0d44b0b829604ea4c2c64d002a18dc5a68c33001e037c7498a1884ab0e8c4c2409f802a027c369856f0ae2003c0738637136e36b44d2409f84aa027c00a8b0b1886272c3374b0b84aa00544db867f1d96409212ac255013e0054585866f169b2d3472b80329617095431b8015169a3b2c00787210d0200ca0d4c5b70352057c8af4255802a15b412a89cb8a023ffc4d28503131e079c585499791f623b428f8b6083af1bcc1dd81d684ab272c36a82550c820f944cb871a93971b5c8c289cb1bbf190c38d4c4f8546313a5b0ca9322f5254e493893512a6426c6bc4819931e2d8240ac5bb1e7216d204fc0150aca027c2358eef22b61b5c13b800f20d60fb440c409f802a17642b2809f005e00c423fc67f1581027e00a85d908fe1d2c3778b55102a0aa45a6809e902b11fc00a8815189a18dc6028c1d801e0e641bd8872902b18dc5a68ecb00663074007447f802a17642b288151e4218ec6928ddf0e26211c23f861a902b159440a8ddf8c7621fc2c683851ffd369e63280329b271fa414c4c6585463192092c125119535f62e58b08992b12ac6878da6983b09d46e4872094ff09dc53f4a9f8dee1cac54f8c1c98e3084c16e4c038dee3bf25eec6330ace377a04fc63717ba027c64a4a8b951624da092c8c5118e04944614bdda2b62e542b4800e842f164410b858c8d6b243c35a8906969b05d4072863716be003a0bac02d005e072a07bc2a718a5005600a846b01ee14dc0ba84c11f3a12cc1cd8f4f0e823a3a579c02f1ca1227644e88f494c335f44794a5b804a008c329484384b606840eb42eb97ba256214ec91f11c6454448640f781ee05d4289829d05d623ec47c8c710f4731f44558a2f22a50bae00a80f702ea14e429a87a305d50a7600a80f702ea0bac7bd85390a6a17e4151829d0de51e8e3a38a87134a1384774803289573d4416e40f7802a130417585f70de6296c3d182a90c9a11ac25587df01ee144c29a853914c2003c47d884311f129862b983ed22ea19c470948438dee210a07bc46b1e8612cc07b8fae94b709bc00a846b0fbe2fd45d3800f14c245d211bc6c10d6e08dc12e4961811a12d23d1c7a311f5256e04d80328f47005417585f9098211ac83d8b4d0fbe296c3a388f90dee1e8c28985350a722194421c83104ee039c01982ff04760b74421872a90cb003c04e8c028f471e8c00789b7189a11ac25987a3001e025c41882770f22219411d8d0e903311ac86b84f88fbf09d46a7444590321112255ceff0f160dec74e42eb85d612ac5798d931c0a2484662895b12c2243c47287df1199381657984ab1c1a0bac7024e0d95e6364c2558e0d0029101e1ea83d3080e1132706c2a918a9364e57982eb217e2bcc25582eb1b263812277c4ef123538167e091889b270bac0ba8af3002a17c45aa874b0a6a159c31d8d25172e3fac0ae817d09c2364a6e7c10b10fd2bce25582eb02ea144c00a846b098223d447d8c7f115a1f5c5938af31b9e23c2579c2eb095600542608b2d11f617f40ba85131c0a2bcc3a54dcf9ed223cc3f5838b096a01c46dcc8e71a7b0c341414af398fe159c40a887f05c22bca63fcc7f1a792bce459876b11d22bcc45b4d3d995a43043964bfb9c5a2562255c01509820cd41758f7a866b0a8c5fd429d895634f414d829d0da609c413983350476090c694800e9b27085443f406f821a01ba5a7c2a3169d0d7e1e9835f1e79319613783211e8130ee38d84131ffd2dae0bd859494c3039c2358a6101320c8402b82d9021601ba40ac503134a28e461d47a388d612c425983611b4a13e2175c015102a1c1417585730aea003c41880e7147a418447d87a30f2231344db47a381ce28f4289853916d600cc170904685d70bac40a8705002a31943d1800f08d63cba6c2c21503051e8e00a82eb0f462052632c27718c9)) (q (ReplayFast.packedGroup 6 0x320a6fec02f07d63d6a6fdd1650b49320e4c28ed690c313f406085718d0a2ee2189cc83056f15c443080c1062615c42708fd918b63f546a5861f11260adc47c486189923f54342887b0aea2182449c74f1b7d15c62b88fd48f4f17d4809457198b611946fd90cd07da016424684c9018214dc2b885670dae01240078d5702ba16442e08dfc8ae31a1429b889318b611946fd90cd0ae23d141f68059091a132406083130a7a14ec4b48e290f4e01240228dcf1bfb398c47b4dcf865641da3d3c465091a13246fd8d491c461e9c007489398b6224a3d3c0230f4e44c2449c67d0ada11942468dfb1356433402483ed001e058444943138a7a14ec29b80c108ca13f46588dfd0992316c86683ed1ca23a342b38dcf06253a362b88f4500b225a471481a11cdb398c322c91d121624ec32288c88343354475686d70c1a181c38d871502160bdc39a80330342095a731c6db111639863d28e59916e239c78588ec9ca326ac33e8049001e00cc41383b9159535962ed8565042d320e232917f1ac92b2e81e8aca8ae30d84641425587f2153a0d1c5e9034609542b885b69c6f0e641b44e2d945e3d52714c5ff00320f42711c465091a39b46fd4e139d9613c427983e501b230cc8964e0d8c6640a42c740e381c613e2702c7b51f1136562b38216930b1a0c1f589db130935962328d949a6b13f4321915c85d31e041744c79853e061453a475d92b224643ae890698d7186410486ba96e72dcc48c4c5b9b323f52185c30b130505e62b581790b1d270e4e18fdc96e734ec4ac4af38cfa1ce406084fd0e9d2b664af8b0911c5231e2c380d289f71a245dc42898e863c120e5c1a320d1030606081cb0a6e2d920e5c4c701821794376874108ca3e2c43c9019039615b433e89ab0b6a16dc1cc839d051205840078049009e124c24883b110f6302c531812b017213ec47c41cb818211944d587df1b3209dc4c2800f1faa072a3edc8c712bd0d9633989d2833b0cac80040c188ca1f6c06085371aa22e9a060c7db033a1d143a0846506ca2b64060836b11ea23e4146c8f311e2170c1464a55828a22ea1e4cdaf080d03063ed80c12042067437382a50e8a0d9480e84651aa205fc263907314aa0f4c0058c82818306743a087450fb60d94232901d1aa22b6426386f315e614f439a8731028e03041e488f511f20dac2e0828c95732ae44d488c28793124c8398273008a0a62060c86106f20f24007806301812186232848d092621ec0318573001d0d9626388610be20e1c8108f3506c92bce0219033172a3ca40b18e28851b23a48b2828d11e1295652a8465033a1d043ed8ad905f21d1424990731a92356c27c860d0c0e184c39f821b0656098256cc3251b321f7c71a8ad88fb71f6c0ce87410edf11943ef876e930b11944c24a1b909a29224c2c53b0d060fac50d84f90ae644523b7caf31b3211943b780330ae614ec3418a1a828f051c082810909211dbe6cc876f001e00cc07389848fb72dcc3ed804309961bcc153819d189b1d143a0911696e71f6c021819d0e8a1d042328b73097a30747a988f89897170c4d94b73833a1d0447c8b73098e1f6c0218465183b159c7d44b73833a1d1427d4a5588ca3afc7ec919a84f3159c06c80e31b6e3d1c13c47db833a1d143a08a550fb5095e0f08257048929562658f0f222d1f6e232819d0e821d1428985370e621f6c2b3887b1ad51f6e27d891f121a232c49e814515ce34d43ed44fb856e231c7ab8621118624d452a890486cb11942638d6b070e3ea427d8365089a0f32463c8c7121224e448d8a5594aa3d2a0cec9dd03392d2e88288f50c423d5215bcdab1ea906760ce8dbf056e1cf471a8f78856f36fc19682b722121ce215bc32d21e9067615b8f21033a0adc5a5873916c31a0c8564b4b8a7642b215bd019056e445a53fc4cb0551291e4618905122e191449a4a3b918a24dc48c8645120d2776263906e930b14ec51d48978d023a32448c67f112120c60d282a31e762fba0d4c47107da3d6a07cc01501f206a429e832918150d7e3448c92835303e40d4853b1cc10956344800f073231aa0d4c0f9002a19dc418835f035200542ec856d1062005407c8677006603e400a86871d26003c12a8bb51e8520c600a80f90cee11cc07390ce8cef0c9c7d0435f86be00cc4ee80148c9b44a4495435f81f200542b6835e87471024226435f801e0d7c40c8fa100650d7e34383a30b6903e600a856d01f102ce2b286d1073e13041af84b50de602cc00c44eb8dee2d2c39341a993ba00ca07cc09f002a06a42ef81e901f219dc44b803281f3005404f81a90bbe07a432685131d2619ac31b8c8f01be13ac53f800f07da354c30a8c4d0c3e30d413788fb01f2144431cc8ab145e16be38388f88a232a5447344eb9032261401941e9886e10ec2da41a9813e005431c81a904ea423c27581e8835306a467f8511035218e404f85af01ca04e400789cb148d16be36b809f1e42151c2a545118c72027c00a85110daa13ac2d781e9906200cc0f482df16ab179440c45af9d26144600a85110b5d225e072883182722d7a2d7c0150c72027c41885d9112e00cc0728a7f001e0fb46a9866f0c2a034c2d78872912f395c34081ed0c3a13b41f68c5b192920c600a88310dae09dc60e48318c72027c00a88970a96205440c883120d5225e04f80e50272) (q (ReplayFast.packedGroup 6 0x144c6bc838b192638cc6a68e93030a1b5c1318881132a23a45e588e684b30124475405791022a3c250845b0d92129c4458845132a220c425857d00ae0954400837283a332dc3de8eb08337220c4408a2f151e35e480440e9923a429c48980c1943e128205dc45d0d9a0c2c5b8405784ca0c0403f8281029e001a029c5e90b7901260748fd9009219b427f8c331a0e30f402b805301820a24232819b04b2003c47b80bb0976025c25940bb8e7e0bfc095832d1eba02ec47c86df110622340e88a2f0ed6446c8a78af100f61bec47e40bb8992018c05d4259818201240ea805701d219b47ec84ff186600cc22483eb18d507fe2b68ac0833701243368985215a1cfa074c465131a015c02980490cda384c019405780a6030402481d503fe19b41448465005a366406280e909fe3f64619819b187a3ba412c8c9b0da6139c35d800f0e7e0bfc02b84bb096212cc1d58f5880af015c6e2807103a21b7c47b41d19ed2220c4408a2f132a0a0c577890c80af23dc05186df00ae222c02c8e6081d303a406088f681d3074406080490512119402984f31d9619b406281d5055636641c3836b005a424c06181ff08ca124436f80e911060374425800f11e2326c30f8fdd0eb90aae0168031181615b440c41d19b3200b423280530ee103a6619802904b2325a029c0491faa014c7ec84e11dd1014e02480c103aa07fc33680e9055a0f04024866d03fe03040ea80e9055a0a2415582f900a60de429e81490b06003c64d861f03a223da156cc330052096435c419b9866412a074c0c111ee14f4024805306f20adc0a4828905560be41568735070e14dc06081d50cda11940cd858310c2003c2ba8d5101d1066e0608537009214f40298379056e0a2415582f9070e0dac0ff866d08ca30cc0148c9b192e07848a1800f0922086c2ac86d30ada0164022816b0336291c51d85c514010ade72283c120da003a156c1ff0d62096464d8029001e0f040a4858280a701240298fd909c23ba47ea40539faa0adc02482ab0a6e03040ea866d08ca46046df82ad047e08d435f86b90c6612542468059076638cc02942ad962207341568494856f3f5439a804905120aac17c853d0a6e07fc33680c108ca0adc8c083af186600a464d81e12286086c2b6856702fe125406982ad80b2014a074c2ad05f21b7c441888b145e1e9472c8059022213b430e8b5d0472187c0748f550d55160e06e8d46875f46041558537018201240ea866d08ca073424a8059219a01941f6800f1aa22b2c029c05311ed0ade23286b104b2326c5d18029001e019424a42ab93220122122cfe30db907ae0d28fe083ab178424741d18dbe23e4716888283370cac0cd41a78656069c138829e817702ec73580170555073e15080171085066e6e7917281d3074460a824481a7096c8b5405391e639b42e28a468093030415b804901a60e1c029876f1905034e2328af3181615b433e898d218603a2029c04901a6002415b838706d6030423284fd09e61f8c0e78e4516fe014c0238c491356361c34283c7018a066a094c5d311bd03a65318819075e16fa024c53b0a7a00cc060812911260122045c62111e9012615b836b070e14ec069853d0066366409480c10a6e022c024896911ee1f6c0f588f10c4223e2024c53b0a7a00cc34284650ada26ac43d804901d21242045c0c1056e0e1c094853b01a614f401986851b320e0c1b583c11c8a00a427184e110f6352c2ac86d30ada187c6e2896911ee01c40458f690e9e1cec36e82ff1106220442589950afa0a0c48241298a76034c29e80330d0a144c15b80c109fa391409488f7070e25a427e836b0dba07ac30f871b05c207521e2cab912990756446876b1116211447a8e1b116d066e4b482ad11ee07ac30f871b05c23f5c0ea8e78825311942b689ab0092361c074c3ad078a16d2069c0d301d211944c28dfc81d3030415b80d3033603a40948ea511ee0e1c4b48b4a8253030415b838701a6066c4b4837906d6003c2ba803320061a1430b861f0b0503a606082b701a6066c1c1837908ca13f427980e901ca036400780430052263c2ba8d510e360b8410982150dae058409482ad03a239e2094c46509fa04a427940e988ca034c27e84f3056e066c1c1838706d6030407481010e36187c4b4858391ee07ae36d8883109623c47ee88f281d300a469a80e883370de42328af3181615b433e898d218620641d7882681a7030415b836b070e0de443080d3033625a429e853b1faa1a1400791310c3e23dc36d8883109628bc5fd8fdd11e1066e29d8e8e81a7030429b82b706f2218429e853b08ca316c52f80d30342401c27e846506d60e1c4b481eb09220de40cd898f225507ae02c8e7b148e28ec38d861f0c89066e1bc838706d612241e3819a83433544007419b92d20ab447b80330db6220c4258149001e07ac2ba91310c3a187c276811105c206840b5819b1cf106862c188f081a7030429b82b714be316c27e838706f221844b4853d0a760dac23280d3078a17fc30f8d8721ee01640d08a471476191632289c30db5297e27e83790a7a14ec1e0898f0e2a1cc489548618a7a14ec33e88271faa003c1d78aca862718842ad8a5f0e0d0ade15b831315e63f6443080431b2a0c4c15b886101822bcc27e8c8392d223dc5a5c6db110628bc5a588f890c30adc189886109fa) (ReplayFast.packedGroup 6 0x235c436876b10ea094c1568bae82a7002c0cd4013809212641d780131b32059a009c3af0092004c05f8d990086054c22d844503ea1b7a15bc5671d5d07d64418a0f161e2c1a08ec11d03e9054e1d780bf1b3212640248013043a1c7c268845d056e1a3433d80c502a62dcc24782bb8576171469d891685771b6c4418a2f220a1b6c4418a0f160e0dbc1b88aff08a22204290851d111621144ca8889137e28bc3e18dbb11fa42243b0878500ba204c74182bb2249123e48f8951121a147429085c509d2074215bc45d075e02fc6cc8013043a25a436d8883141e28bc5fd8685018a0adc8a28def190e114436d8881151e222c4228889137e220c517884b0ab6126c4f78dbb0f7a1e0a15bc45112d21b6c4408a8f110628bc5fd8889137e257c48f8951121a156c1e089ef056e25fa22ecd990092004c22dc92f1a762442222c013017e15c2100c6db1106283c6f78775040a080457e43dd93be05ec01443c18a4237da1d7c013017e13ec7d0823f057b15b455e4013817e07e400942bb8a42156c228849f00fe16a415e89828027004c05f8d9900860aec0ecc02d00621a142b3863b187244c48a18c9d209a3a4c0ec42bb84b2004c24c80491b32059c228821d017e25a436d8881132a2a3c34280c50576255448d890904ca2f2c1b6805709410aee268821d0092126400982591b3202fc0b389690d0a031438f870505750db628e83011f62000c0cc42bf941e114424c891711fa1ec42ad8cbf220238741338e8313020af61b783dc8347068c4bf42bb8db62204547899511e60aec28e85211ed21b6c24c802b12fe0af447882b711cd0af63d891008577114424c84a108ba0eba15bc301051107e633d89c483a31b8c4448881137e26541a68fb081773d148324057871a0e3c05d89c10945004e34480bf1f4208fc016867703f2015c5c781d1002623da144c4510511004e28e85210d1208fc6ea845106560bfc10e8013006a066448488fd120a25fc2e786db0513220c4468a0f0ed632fc0d1cdf10345066628e852108a21b7c4418881111a283c4ca876b1be225fc0cc8ae7051107d6171833f03ea0aea144c77b0f2a018459141a39cea1ddc171833e83331b7c446876b111221b44418a0f1236245c2e78cbf1a5e1ddc685862515f9004e0188689047e3754228832b05fe165c10e802d207a003c2df8819029a0e2c2e081a3161a1b6c441888d141e1dac00988fd120a3ae44bf8cbf1bde0b8c3bb40138db622343b58881132a22243b38883141e114403f807b1be200ac4bf87850f761dcc0098289195206648298c288513245c4698cbf20a61dda0fcc00b0ade066c2df41d180ae02fc7d0823f11ee1b7c4408a8f1f0235e20d6cfc90e1e43ca0cdc47106c23d6a02bc0bf1f420cac11d823f05fe2e3c34486770b2e012410e871f125a244449588ff1baa249c36f85cf1a26015c44188810a42147442589950f0a00ac65487b910c6053c0cc86691c41015e2e789711a263e0402b40bf9faa02fc0cd8049002a15b434281ad1dd5066e12c80bf009200540e7819b16221d04805856d1b32087429e853b0a6e144c0fc81d105124024480893911ae0b9c786428983f2012428985370a7614f410e8d99017e00542b6819b20162c443a0825903a2012400a81cf0f86227c451881f15222114583854f06d610fc6bd8fca83a3246c4898289071635e44148a91141e28bc4208b5b03a10a262f2881483f302fc024801503362c443a088f8839f15b42f388968337012400a856d0a7a14ec5aa40bf809214dc14480bf1b32059c10f80490a2614dc10e8d990512059c05f83c1091e13440a9827b039e2dcc36f8b1b11062204445819b141e2a3c422838f15fe33bc3de845a839f134402485130a6e36640b38153125207e42e285cd124e235431981cf206222f421f86df028a416a0fcc0491b3224445c1892e82a7054c0fc821f942a40220fcc68d043a07e45b982b7071e0e3436f8883110228bc4ca836c83f3246436f88831116066c5078845071e2c1c3de854f0ec209542224153924624bc48888ff05ce1bec5cd86df04ca46444418881111a28bc3f08995151e1dac0fc82bd057e32a40a98b3b043d0f0610e874f1b7e2dcc13683c10b9224e448d89091e0e257c3b482650df61b3a1e0c6db11062204445819b141e28bc4ca884520120e3c1c681d106db3ec4185c7c31219074648d891f196e2c1c3de854f04aa32640e886290e1909b6491892b12d60c2c48840bf902e366429b80490512059c4b682590512129c1e08dbf04da01242898d990a6e059c1b688ed07160cac36d888b108a22343b58881151e22244368cef00e2069c479838f017e23d413d821d09ce2c6c5db44e780e204fc1828b6700f215541a182e1116e1a54349887f20e2403a05fc4510db6220454780351782003c05f836b10e5129e6cc88e887830f0429b88ed09a21c7c02485130a6e08746cc81670e0a1b6c4408a8f075e2654479845d871e0e347d888e688b72f045db43c18092144c29b8d9902ce0db636d8881151e0db21d7d0a71232244c47e84a109460e3c03f8081130225fc2b182670f962872185c8ff173609943718881132a2a3c6548283032601fc04089810f36128432c845b1f610ade0cd86de851323dc36f82590a6e0a2447642ad95ba0b8c64c428991022a3c2b686851b32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c2f085b7030a062a0cbc451123e23f448b86df110622044468b23141e26543b5823f160d062e7b486df1106220451789951d120a0457740bb82be06ba047c08f0176159c31d8c44817702fc0d6808f16da012405d896911d623b447480bf16da23d436d88f311e245942288883141e32fc446876b1116211444489bf0d061cfc17f84151be2062c30f8625188a1b446fe8035160e1ef41b78756831711444418a0f197e22343b58889044207d40d140bb811e1a0c05f81ad07d61cfc0b4856d1d8a18747d5839d15f5023e47680bf16da06b400980bb01c6010c04785670c7634946ad858d06f623cc0c585c90b9a003c0bb88de831701240718567008623ac31d858d06d63b7a047c0bb002641d405f8b6d002602ec07189690db6096444489bf035a062c32a8043032e06641d481d111e240d432a8b6d00923bcc0c28fb3053e003c04784cf043a3d1417d83cc843b2adc4348fec83a3004c01941998db622244df845101c607441c58dfa832f02fc00980e311e5062e05f801320ea1cfa071d075181502ee05f8b6d035a012400980bb0caa19f402180e30ace18ec692858d1b420dac6d786df0c3600cc44188890226283c4df8b0711fe24a44b58c0704d9038e05f8b6d017619f44b48013009206b40c586db11022a3c44489bf0086195438f84d10332241c48488fd006624140a98ef30226156c2d2838b01c60c0c110888d0ed618942288883141e32fc2ad8889137e0d344408a8f02a60a246f8875704522bfa071c0bf08a2074436d8883141e241465f8113121222343b5897f0f0a1e043dc8201052201244688197043a05340078e9301c50a461298e21068a18940a1877683a32e0443941998e0a1b6c0cc845111022a3c1e082be8333114436d8881151e0f044ca8889137e222c4418919122e054c1a68ef30522260c1348b708317012436d8889137e19f432a891111fe24a4493884f0b4a0e3c0e840bb835a004c05f83571cd209640c58043075202ec2b3902a817706b405f804308a2004c1978dc106da044c17f8b6d009225a436d8883111222044468a0f0ece2a3c3b58199120e242447e890502a632fc10e80bb11a200440d18253031a06fa0ccc4d10e3e01240d680bf16da25a4009832f1b821b6c4418a0f111a1dac4408a8f11121d9c021836d02260bfc3828df103320afe15f88f2833325a422889191236245c0a98cbf1cea087405d88d30022063c0df418b835a004c2b6818b0c7640ac4638788831709640d6835705fe239c2b686df110226540c585b7030a32a4474418b8dbe22343b58881151e2654444886d0ada02fc5b685c111d209945e58283030a01fc2df838b1af217a40cc8c1b031630ac1a188df0a9a1a721b6d0af0f2613e21abc0bf0e7d0afe36d8881151e054c441899511160a4465481d1032a168c1b68d7885230c04184897f0f0a00ac40682be84db0f64494891112d623fc18082650dc6220c440899519522cd4141819500fe09b44c0851d093a0a442b0835706d6332c10e41ad817e01240d68e8f0d060fac4ed8e93218a13e426f80df01ce00a400785731359117639f8b590e791116341873907d6276c74990c5230a1c3c1d7c1e70c3106b600980bf035a1a0c856803302ea03945af8f21001e26dc5e18791139506b605f8013035a1cfc39c803307d6276c74990c509f21c3c5e742ad94622ba211fcdf1145e283c2288cbf1b760dbc3af87790f2a3a0c14189b100fe01820fccdf51ee507d644588450f79054e1c7815283b31a6434b8df31ce906b6194873e83530654779419b834a41a20a9c51d1af104a60a9895d025225320a9cc691a7e2382009c0bf0092004c00a85e50555004e00988f6818b24a457489268027066c34280131b32054c10f8bff1fca1b7c4418a2f017e36640a986850336004c10f8bff0e7206b45b981a90f8622044ca888310961a145ff8739035a010c11a823f05fe11ac062890d12a21aac132855b0b8a0a0c03889fb09660eec1d981d3206205ac8c941a9911621144408995110628bc42580bf0d0a03145ff82ff03b21ce40d68b730086247c47e89170ab6171424d8dbb0352187c6f2870715fa1df436387b71f120a020d4c23508d600b464d86bb035210fc5618557011a29520ecc04908b506b62b682ab0d5e3e6a0cdc0bf0d0a054c5dc41678aca3e620a9c0bf03f223d425380bf1b3207e434280c502ce010c0ec896902a62ffc17f823f046a02fc02186db110226540d686db11022654473846b04ca4544141807113f612cc0cd88ce835b11ac4838265050601c44fd84b30336130c46e8a4f1189066e26183bb1731054e05f81f902ce366402181d912d2012434280c50026248c49c8913120224d449b86db04ca0c044418881111a212c4ca876b0502066c74980bf1b3207e400986850092059c02181d912d2248c49c8913018a240449a89370db6220c425888d0ed60c041328881132a0a040cd81a902a6350446b8e99035a1ce40fa90dd043b0bec7a280bb1f0a0f320fac6071ae906b6342873f0e7208ec0d68f9a835300b40d4800e83370c042ad802d006215d480191311f92187c0788bad15fa0dc40dd8e050ef1054e016803102a60ea20b3c0bf03f21a140628d9900263e842b682ab047e08ec2df8fc90c2e03c430f839f0b82087449c891312021b6c2f48889111a) (ReplayFast.packedGroup 6 0x2a5c45687d71522305c766424984920d0a1bbc5271af10db6691801303e90da616e82d702623842185c2ff05ae0d5a0fac30b03ea248a1abccc51b2243021a6cca9216a0a1a198cc6712650cbe1868902861707d45fc41c5962a22fa04ecdad163e0b6204bc6f70f45011625e89dd0e8217f4379907b05460714022408f8fda281c3f887d718fa2b4469e404f82ee3492022c045070e17f44ee8e9517aa1c3c5b54045897a17f437982a320f627743a0830b08c6013c74a8493196241cc2828bd51a9200240058045226a27841c580c70a263aac04b404f8bfa41ec25e86f305462774185804f0f8e0e6c3a089e10716023c2a4813306660e0c1bc809d1ffe3a7416c409d93c2144c3e3838b012d023e28983830e8212f46c385391a92023c04bc8fb18fe22b459380970dfe364447988f1170e23d204bc91b122e1fac48c408f8a8e3ffc0c4806989560cda027c4bd0bfa1bcc151907b009e361c27e8d69026e3efa027c5fd20f612f437982a306f227741858463013a407c1d8804f0046141c5df91331f7e00b412f902f1a9d013e1c1809d203e031c70f8da506f21d0401480691e32025c0278033011e1c4c255833080d312f4231800f00d21244387912e811f407c1c58e1f00e21d042318f19012e013c019870f1b5a1b5c47d8559195e329c32a832f0fae22b40478f9e865f3da447a8d3d120e24142e1832e813b01c43a084bd08c6144c09b8fbf013a152424880310e260cdc5c88f6911f631fc45687d71b71078e13a81e2865f0cbc4568b270b4a23ca197c727011f2dd4047430b8bf21d1c67d41c59d1627d45b28045012e361c2a48ca10876071481c42fb8e2e33f438c42bf8c463bb215dc74b19f50ab60d289ea8523124c1eb86d108c611a43568e851b6907ee1a483908373279434c814f03f606e47be42898bce1bba13cc56d0bce20c2136c137043909661cc837b07a1091e0148a3917ed08fe36986d506d108a649e8aab128d07ce1bb8033072a07ca10fc97b181908762a280130a95082e208850a800b004c002420188fa07d62298451126507ce22383d082c314540b041d1951624fa052c00b014906a6124830302ad065e2b28b7c82c3220c440888b141e2a3c4228b07063e153c1b58cc8823b063c4e78b3081c7058436a86d314a616dc34086031aa600ca05fc4591c11023e27e8519122901261058c9c80870c9439e4013809202fc0098043002a19f408e8be1032e038c047419780920e7400a408f8086047402480150bb219f407c80bf181615b42db8013035206bc0ac8ac506d6057c30b8db70c3e3c444d5902309ca113c197812b1b82061417f8365011e0be4088805911f2065c24089110df6026a0d4c0490086005433e811d01f202fc6058e6900260cbc2b685d90b6e061417f808f033e3dc426f8a250c2e187c0d441979036207c4ca889f20090476024804301f2004c05f8015181619f40478365023a0cbc73482ff0ada17942db8185032e42340af86170c3e03e40d4c8f90352227c7aa41a98fae3fa465488e6832f137c337910a823b15b460580e3065a0fac6218b051121026e497891111fe24ac46a82e71c4a3c72047c0490086005405f8ba4808723dc047846b017e010c04d811d1f8a2ffc0cb8bb88347192435d411d8136010c05f811d0d0613d45dc418b8aca175c2da411d8136010c04780490d060fac51e8e351986276c06f80e705a6003c619899c8137010c04780bf07d611141cd8ce08087004c05f80330086026c196845c813702fc009808f08d600cc0218ea5035a1b7c446876b1e9a23e2021c0bf0026023c2358033023a062c021809b026a3e444fd84b3134a0eb46ca808f017e11ac0098033013604d40c589fb16da3e444d281f307160bfc08984990e3e134436f888b111a1dac422896911ea23cc0d486590cb61d8441d85330a9e1a4c0fc409b817e004c047811d0316010c235803317fe1cf40d1809b0ace34942c68b97035a0dec1c2815d206a091c00782790a06025c585409b811e2ffc32a80bf03162db4009803312d2074404d89fb07161b6c44489bf072e40d414f81850b5623ca0e8c18b017e2db44b4808f0026047401981d1144601c436e8f691102265457288e883a3062c05f8b6d12d2023c5ff8655071606a20d6c0911a2906a647991651409068e3018d74831702fc009808f0066302c09a839f13f5047623591850c86079c1798d0f133a422c602800e811f23dc0d680bf011e04743418e350e721d3c27a818b032e1b44622861f11e61b7c4418a2f11f2378c48b82ad1ea9065e1f58683009237f44c684f909be03746198fac83170fac2b689d71d8a31dc51285b6823b02fc00981970316012404781ad017e134410f845b0346010c5b981a9023a247a0d4c5670dbe220c5078a2f160e0dac2c6861f1ea9068e0d6808f0316159c00980bf0cfa1ce43a785d71c19062e05f80130316065e047907508b9062e024808f035a004c268818b032d066632d81a8832f087c5b9845b032e047622886df110622044468a0f145e1f844ca8a8f0ed60c2c0a983c104ca0c045e58df1050606540c9897f00fe1eac08e8c28832f247c47e8033122e1b7c08985c50ab6220c440888b1dbe28bc547884506e236ec0a98197061225fc3c08777040232dc70182ba8317023c0d680bf181619f42b6873905fe)) (q (ReplayFast.packedGroup 6 0x2d7c3ca82ff05c2043c279846b11f20dfc4b28b630dbd0dfe37b8a9f11364242073cdb701be11c474e863f0c76437c073800f0f5a0434239867481cf437c74983eb09f2040c073802906fe003a4e7c451148911fe23f80329397417483f45638ac61e324e1c803072526de369829b02c638aa4d6c039082d1dc617d82f31346339a1d9c56d0cfa2c445b785dd07660c9c3b8821d0866276a4b0c5e51a420c14046c08d207916b681e85ad12c11a262f2839f14ce16ec32a8688903304e440c40b3873e02cc57c904f06090aee02282ba934b131c5a14901861a23ea247c48f12010c161828a66934312cc6de80b893230a9c144454b8b2e233c47d8d09061a152a40bc5d706d2205a4c6d04f0daa1b4439481ef0caa205c2eb89a0919b452c4ac4125824a23324c2c86d1af9260689c88e892f71bb470386f092d714fc7c1495b94f2453a49fd04f2006205a487c683200d0e9e7c683a715f5013e2f9907b009e2196236800d00162ff42608397054612c425a813710c9013e3ea804f121e011411b80150be641ec5fe84c10ace18ec692858d03923d8c1c280c70ae1013e2b3804e924f30fc3a088fa809f17cc13b804f001d246e0cf89ea921f15941cf8be113b2413c18245dd8ada2c4433e8b6f027208742ee8c8d086e2bea484c51912491d1e4808459120508de2fb82368d8323bc22988ea846f18d411b464791de14de71e88ec87671cec09c8738812b025400742378e8e1c5438b810f0dda08dc01482130d82131c1d98537112108de3a3810f004e141420482370dea0bda182c4c10bca0e7c4c3843b09cd0c0e2f6864685c70c0c18282e32089082e38c820b0e2d23565208dbf177a00ca468c8ed1976147c45fc01311f519063208ff28ae315c420384b1096e00bc7e748939d2e134a448c71519be1c5a43fc56b02f921ee12e86ba90eb0bfc527487388ea456a3f9c8bd028a19343a587f30026211455589248c83190438a89cd081a07da0b2cc950956059474d4869898e3072430cd81086a185a42acc05109f04045af45b1801a00245d585b10b1d210e2f482a30e961bba318c5c30cb218c434b45d7805e175a3b6c8ef11f6239c47685270ed920ee0e983bb078e08fa413c6d10c2e10d430d48178da211b423584058c2e187420283ee9023292453585bc90031284252851518cd1fb6206849286eb0c84705406d899a005c2fe806d181e002c79f802f0752101a020c55b06de0dc459384530dfa29cc32b87eb0f1a1c9c0aa88ab0ff635142698041083e32f20dcc5c30c4a06e210fc21f0f9603e447788f511e223ec22987ed11f23fd444f88a3114a207c422876b1c72130445b833511ce11f465f87db028a017c28b851b0aae0dd473a8c9905da0d123f6c741187d087e3e586f5043e23ec3a08ffa843f17cc83d87cb01f22ff415188ef11f223ec260856704ee087c007846d072e21942a084b0843f114c3d3817706d6163c23d861f043d09de13b8ee48f9703e43e587e38a3223ba3e5c0f911de1bf43ed883d140e2a5447387270e56342417f8c4e8deb03e428486f50e821c4c47588ef11f6114c37e85190fb620fc41e87fb140e2a543e588e68fb738e466c47d585462ff23e5c26f1bf11ef616e82d702620cda3ddc6571cdd1ede6a284d31d02105e3de854f01a2105c40847a39a6e2aea37ac6f51d46239a37ac6f5187e1e8c07c81f50f6e22da3dcc7d5105243245b847b7962e23b23d1c5130f461ce43d8cb610e791e8e07c8c3f19551e6e27f801485d3149417441b388de39fc00781b319c911c62388a188f2b07bc81344f58ace13d43198bdd0c6e185430b8c8f155e11cc4db9185021a2ad218bc663062e1ca23c9cd0118191e462b08cf68f1311a4233800f0da21dce1c387a689cf12d427384b08ee300cc0d791588edf07a440a475d8ada1014063875c8ed304e45dd467788b219da3afc949110622045178a070e0e3f7c49e475d8c0616d23abca1518191b3e06c84f68d9306942f186ae8d7f0e7464446b18dee28bc4bf8e010eed1abe2b689f88d5b1bcc8108ca08d27284463d4689830a2c0233dce3d13da390a33bc527152638f2195c40d021e143a0f5c32b065a07ac019466f944a1872334c7f71131192609c81ac8c8b004c32286170c2a3eac01380c68c8b004c31e863f018e3eac30e401d9fb20072303c727045a1caa2ffc5670c761c542c6840d154917760b4873b08761cf2077c0ef02920442207c40f0919175e01883368ba70fbc30c45bd84a617440de450d891a1244207850c8b07079c5ea4579897a0e7c2f28b650ae3328420344238a320d52160ca7d0cc2108c2d541f78c76159c6b141dd85822fac0fb81dc8a97063c3948b01115a1b2c42a4547850a0a1c13482671fdd1516721852719b514f628a8b168a77114c5928aba8a6f0ce400a45338bda0732290c3db09a9147601181e71f9113b627686f089f71d2c68844ed95121bca274c493081a2efa273c4af026e2052272ccb51009047e37e811f0e4d137e7e68c9e894f15946e58be0893f25cc1d281a50bba1594529819b1f4e003c1388be91b92256a24ecec30921126e1518c52804328bc50786f908a63864383847b040a03ec1fe875f00421e544008061000600ec2bc448f8a3e1454487801312051206011850e88b722645038c7c888b3cac41443b18a3e) (q (ReplayFast.packedGroup 6 0x3a06ac0d5001d0386070800e81330264007406380c6003a02ac055001d012e025800e80d711a40074047808e003a028c051001d00d601a800e8017002c03540eb801603aa004c00901d50be61cd84c3096d0bae33a8826851712dc25a85410a7e24fa13bc51b1bcd09ce22983f9104507c630f863b003a026c0d981f104e323bc37c88f883e323440f84229928e145449e41f183e216ba10fc79f102507c645181cf908a1f6a0d9c09b0c7623e40d984c1093506ce00e8169013617cc83d86330c3e06cc477821f1b5630320d9c8eb02d3036404d415b88b214f2073c53d116d03662f9878910d1026e07380d90c76007404d89491b6e18cc30f856702b6257c4ac894711c6399485485cb172a2b644338a071cde1ca449e82ff10aa413a0adc0e70c66187c47a88f31a12233c5d88985114103be768872681cf026c47d40d981360364071c90111cd036631d809b003a187c47c876d0c6618ec04d88f911ea187c00e80d901c60dec74e858b1292159c13b86d7001e03bc0f782e1039d038e31988f50c6618ec04d8db70c3e007406c85670be233c42c8815d02b6039c47c894901c61b5c07782e1102e3012077c70911322294503876b131a2392073c2ff109e0c2a071c61f0c7600743b688f881b3316406c83571292038a04dc0e7013618cc31d9116815704ac088409b8be2026c0738169003a18ec30f8567015603bc2c8836b06f606cc47c8f49113e207c87841b383661b5a077c01d0c7e36dc319858b02fa21cc07786830736276c7a283cc81df00240068e7f006642b423940ab8ace09d474e837b19e1026e0b484c1099a17c4073863b003a36dc319861f0ace0aa447688f50dde026c4398cf106d60efc1d6837b001e3a7406d80ab05b20b843f98b07141e207c477883f113e303417582288157187c3998735215a10f430582dd05c21fcc583881f113e1c3447c409b9ed2026c05588e681cf18ec00e81690a1236dc2b380ef1e3617c4260828b19e20dec00782730dae39f402a80511c561ba46df81b1053e3ecc192814901cd03be78d8019003a05a4077828b04e207c2145c4751aad07c62f8863f0c66159c67883c900621a0c64681f10e7e18743228f4507a909c62f880ef02d200743198567064a21cc67883c90d5a40fa077c169003a36dc31d863304e2413c78d85f101de0c9442a40ef88de01ac00c844f0a12187c17c80ef005e102c1eb836b05150bae0a288ca851723e48a68c61113e229440f876b08f61932138c5670dae3544139800f04e217c467842718b0e0d64379828b096905a66db856702d20bac7968463097a09c41398c5d0702003a175c2eb02d111ce06b8b5e85d73c6c2f884c7070e00646da886882d300746db863d0c66159c2f8886f098e0e1c43482a919e21644231846700ce056c24b87ad02061e540b483cd018e0ea421c861c814326f4050429d898e124a055c2eb08e602ac48f895911960a7418090fc8157094c63084df113e245448c88bb0f821f5c22985cb031e2c6414280ab08f911ce46988e311b20c043f788b4813724bc53c809a869b24bc49289110fde22f2175c81b103e265444f82eb18c20a720b4c44d085a05a481f42e98a4e3fe20e7cc0521721ef2071c7071542227c45287d70ed613bc32b8919120e3c7446e40d992b20a7459588cc80cb28244ac401d802618ec04f863f0ace0ba406c8465003a0684071806512c611cc85440e381b2119431f8fd91ad50196009809f0c7618cc0c4861f00ca28fc04388f511a61d4c44740658c7e03647ec846505d218f431d8e8700ca038c58e40658c7e027c06c801d1fb211946db800f00ca36320d0cd5b0341036644d88f70026027c7bd86330c76004c174834d013e187c36c88430982036447c8185039d0d363a589f2839f23ec0c48707113e1f5c0e7851f091e244c18a834c839f1c1c45188451132281c44f88eb11da3ddc64240d9802618ec17485670c7e027c2ec866f0c3e073c0198db701b206246ea85bb0caa180c1d687a71d2613e428988fb0c721c9a36cc89b05d218ec319809f0db2004c3d088978e9634323d0c013147d19be1f5867f0cde294a36cc89b05d218ec36c8e3912c51b6631d80130c661b643d089648db3187c31d809f0026062431987071132281c31e863f1d0e06dc2cb856712ce247400b889718f6242c1508f330db1225e0098513212211ac0d6889708fd259e31d80130c661e863a589908db3225c8204473923e259c0c48ea9121a1b7c4408a07132a1ca46548655030a41a2174c63b0c66027c30f84730026062447a82e90db2004c4b3818915024352174c01305d21d8c49042e9802623ec479896f1412220c4408523145e281c59782e888e718cc47a8473002a23da239c63f013e3f6423280130c7635ac30f896312ca24746ac895681bb037400741898f4231d448f401d88ca0fb41c0801c8183114406040e785f2044204fc09f08e603e204fc013013e144c6db863d0c3e19d444d896517621bdc44c8a0713d609bc28980df0e56318c17f80e70312043c57149eb80262594791872a913719d4009861f0dbe220c5178bb111f511ce6db80df0c7e11ca33ac63b11f111ce2328fd909ee11c61f6837f9d3a1e2a073c0df04de0dd40198c350646043c16f860b0d9e3adc67f409f9b6e037c009863f0c76187c75f809f01ce) (ReplayFast.packedGroup 6 0x26c197404981ce18fc2f88567020e005407c801d0092065c7498af9075a1e82083c63f11f6041c47490a911da161c47741078c7e25242b380e70be22e541378475065e33c430f81f11b6e0dac1bd800f00a20dd423f832305be0b6430282e1020e2f8409d838b0a2607d4356844511d91ab6497892310561c22073c6e101cd0cbe2b386ac85d30ba419746f39b4200c46c046e18c7e225c365c5670be2026c00a86ad8d5a163a31fc5f10c7e1ac62b38d250c761ab6423858d10c2186a337cb0706d6153c6288d78852309bc14883d71a92112404e837520bd193e3278ff4835316cc7e5407990822124548876b063e01e471d81a922c5193e50d889e88cf119c248848d00ce263c7fe45cd80c612422d5c38106fd002609880088b53185c30d843507dd16861378b9518e601ac75081ef104e0fbc1f38561a0c20b5a25fc019049902d62f88387145a02d425f41eb83d60a8c06d8bee888b11146bc4547976a2064277453d854a19ba21bc437176902fe47788b711ce02fc59089b08a5709bc5fa8465172a354486f911506ea13dc6e180331ee22e7227ac26f012633b471589b703de418417c89d51e6d10ae2ec87ae87a70f4c25584f309ee10cc01943d381ca26e2160c6d509190a1e6a4809c849b0e1c2f884c707ae0f4c21586ac84571bf432e852b1689075628a880f1c7502a6312899280ef009c327882480e722dc07388f7015223bc115807711f2233c07388f7030e23cc45b81d500e5092639c873b064e32920eac65511ee233c58d8513138a1cfc43a88f480e71734473818f116e1b844448881137e265459885ab180e1b2c2b085a1050201cc18487551b462c6a054c18711e6039c47b88cf002623ec07185cd11ce063c45b86dd1a82222444086c70d9626fc5038995152a16a41438513071601c403d88ed08d612e203bc8cf01ce23dc0c388f30b9a239c0c788b70dba220c4448881111a26fc50389950ed6454447480a911de004c47d80e310361bdc2a582c12306464412682870caa2a5403b85130d6213d447840a991022a3c4ca88f7031e02a4476807b08b237fc03c8546815323dc73988f7111226fc440899503aa01dc03980710df222343b58883141e1c142e6818f0a7a464414086cb04ce16a4598838b084a02a44758463097102a61268e17185202a4124453d85fe117448041d58b9a063c143828505fe24043658e7318122cc20c3c0e711ee239c0c386df1102281c0ea8abb11f5075645b80e711ee061c47381d50dbe1bcc4768e73116e233c33e856d18160bfc29e46f391022a3c03d84591bfe2d5c721838b0a2623ec37982ff18151bce03d8287030a38ca115cbd311f507560738a2111ed061e07388f7119e23bc3798a2111ce22dc03d88f7002623ec40d865501c63b340c382870d8e1b2c3668269030a08ac36f8883110222344258a07151e29143b58bdb094a25fc3c0838b0eaa16e41a485c103aa176c47a88f104a615f46fa82be8de723b407388f7119e23bc00988fb1036195407188b70ada14f668d8a4f11e9039e15488b711ce14f4073463f810e03e4474453d8bca21e437988eb098223b4468865081cf0aa445b88e71022005447786c101ce315429e88ec81cf23cc15488b711ce233c07388ed098218fa073c811002a1b0447780e711cd207637e854a9023233c47388f3055222dc43784c70c7f23c42e3818f0de61bc42fb88f504a6215c47d80130e8223bc47c8ff51022188445088a502e2088431f481b8e3e038c76388e70e3e038c40d88f3116e1b1c37b86fd0dfe23e447788e90ada1b7c4408a07132a2e4c39689b100e2144c476846b097246141d2851d03ce0bcc74e83689037173450686c71a81152e47988cf0e3e23d42e5854a902f3c0479283c88b5b1b442d647f382160b6a107c20f05b5152e479854b11cd199632d86648f53090c87f476f91ea23a438f90a911e218846f188e911ea233c452876b229a2f6235bc5e714e119ce2b6826f172a395c0358ea103de265c8308033210e2fa2294d08b0e7901e622c852900f2128a1b2c311184d0cb62d4822b0b490ad628a88831102222c5178a8f108a1c2c10287fb08b2128c5cf8551105e135c08b803f0eea0ad43d4419d8bbe1d140ce867306ca28dc35b832d085a00ca046c7f3096a12c4048808d0edd1fce3688975209d1f6e2988ee081d703ac097800881d7013409780ea8f83153c2a883fb15c11eee79d82968a5b14b4188872a8f431d2c5c4479f8e82177653485dc809300740d080490b1d06862b681a08ea70b8417d473389963c02386c15902f91b662f2846b060914be2978a428d5b0e1c205844d14ba1654013887e89db0a8c27643b19f760ec2020c51908a61eec456881f008211ea337c4cb0de5168636585a1050919163628ef88c7f21b43b58baf0282405231ec6df110628bc40e83fd176118e68c78f030f0518c61888b528b5f197c76745918a4a3462010ca0f0042385a0fcc5d104a62b746fa81f90f020afc5d7458b89763ea22c3c52713d1035604a80d5222513be3a0873a837301ac36b401f803e06e2047c27b011d01d638f807489bf1c7c7cf44738ab618c2237c55b10a111a681a9126862f1bfc18b41ff8cfa07fa1e4d04f226906662e18198877f413c5d3437584de0dd2185c67d114d036e4c5903480d7119c035400f81b6)))) (q (q (ReplayFast.packedGroup 6 0x3aa2e3c56703e2163a20dc51f0a2a23ec1e9c01311dd078e23284fd1fe2037c6d8880f07a503b62828bd509fa3ffc07681e2845b1b442484157998e02120a0cb150b8e05040ab82ed0eee08b420d45c793a21c222d5c62104a6389a099c4c704de31cc231881908d235441cd83bf0132152401683230265164e32e897e854f207c54882a68b0f2ca439440b58ace17cc03d81690b1e16340bb83811d3a06e2027c04f046e02d402444bf9e3612fa09bc32517da40b409b813382661f720f4cb6f03d22c422c2c23f1d3909f636686c713ce2a3c13e448b8ace07c41bf848a87130e241ed457f8caa195c27788fa849b37642a440b5808a08dc12680b5003115be81a829e8a8f14fc70f44d5806219e443d4481804e1202247c56d1729122e7b1858e83bf35bc0ef447191ce13544764445892e124c5ea857f00d502d605a824c879b15bc71b43b18762174443e43b191be171c4aa4389901a25fa0adc3b102b623ec0098940851f2aec5958ddc842f01ac3c54211a06a0a3c88941a38046068c10889de841f094c46741799b1223ea0bac067022104e609f8e74813f1e246c64005800a11940ba83ed0ae6354c7ec81e7184a08646ec400581ca04e456984fd1d3a3afc6d6801302f21d240f3854704261eb4191813508ca13e404f87df0dae444c2b6860d090e018c00286b9096623ec1e686b482f3039409c8ad309fa3afc0098e9d1b5a079c2a382e106460bfc47d833311f21bdc3858899140e1cac2478a9711d904e674e8465027204dc2c282171aa5027e0728465041e05e404f8e9d1b5a3f6475f8d53026e085e07282d91b5a0f945af84450051027e04f899d154e2e8a107c465041e3f642388d52841f11942d5846522b603942458dad0da6085c2f983890b260864107448b8026039409c8ad31b2a17642f58deb17c905e607281391d7e122c0bc8d95000a04e40728ebf091635940bcc0e502723afc09a8465118e0e0404f8e9d02f2444a245c0e502722b4c75f848b0b0e3652337c65b1ee9129649d90910a2a004c4a243d388ca0f4a13ec27d09490a9e422866e80db23ec65584df115a2a440fa88ed094601c447d84e7054e01b2320c8ed08b223ba2d3ca990be619022cdc94d046e2542273c81d11dd13962cd8f890b010f361e681d089ab0ec445b43cd87620492150c2a1129d0e3e750840306090c5635e905704b90a864ab855b12ae247447089311215077630e84330809048e07584b4807b1f84132898918f60c546698de10246109c68e802b007a1f240ee424790120e4a10fc453164507661cf856515d6176c34385bb20922052046c5e9073e130c04641c78e761ce47cd8ca483332c643b38889111d05662ed8565073e299c2dd83cd158a0564217904f09cd054e1338870825f0d2c65a408386520b5c0f382d901ae00a41f88c0501c215cc1a386b7025e030c61a8c0b0026044c4c786150e2e195433687410332071c5ea8409081a1b5c3a3844f209e0d8c36d88831102222c3fd8a8f108a020c4aa8943126e1ab428a831f0726139426a40838e8e301436b904f0db622045478995111226fc44187fb089e0b640618083124a248c28a831f0eca135c45e86c30542169c02b88fe81071d1c60286d7209e113c16c80c30db6220c507847d11022a3c44489bf0ff6091c05388ef11da054c0ec85151c7613545e08083043e0f6a123c6db1106283c23e8881151e22244df87fb099e22e41e68ec111ce23b447781d98a2a054c6a28bc113061b0c2d341c781ae3fc20ccc32905b20b5c35b8c0501c215cc06b898f0c2a30d438b87410cda19540f3812f0186302c0098113128a1c6c4ab895d131e00a42b9834717aa1024206892d0dae413c1b1893b0e8e066448582a1053e0a6426788b9038e0f320ccc51508a600a41f88247129e156c416838f03b20664779897f1382203425183db10521fec26a41d98a2a114c4298859164e283c3fd884510d6135465b81d907b62b5415f4247848e164c2fa816b11c2094c0c7811d037a1b0c3df87fb1a891d1e2e0858d12d11ade0f781e701c2035c1f180288a8f00b401785610f790a8614f829905423852198c895176101ee03d82a710ed01ee2f3856d0cfa10dc35b8851002622dc03d893d128e056c486407b802623bc45b85e70cfa15b435b85b5071616dc0c28851086e004c03d83310e8e123c0a28551107e28bc3fd84d307b2303430f830a866322dc428815b11d901ee03d88c10df2232a03dc331127a08a4486807b18dd10de2da84370a8d0cc636386c50df224cc198890318da2002428c56d0cfa35da13cc26f04f1213e395872d0d8e30b2424c78916d120ae0078028858340d41bc82c0825b118c2658cf9168204b40a3482586f21232113c565044d206e2b683a50b7e12c482a84b4903315b46ed401d8ace00742c38a5c90231c2c38382ef0c561df215dc5fd0575203e1f68e9c8f5f159c88741e983d220623d0cfd90b0a36b46d289e08dc30de478084928d9f0b9c51a46cb9d3a0b72356c4410a2e153a31fc6db13fa1a7a2c3c5db0009116e8cf8714888b3a4c087810b0d9e0fb488943ad80c6124a182c00d0aea16a210ac215021600a2174ce93222a13dc8b683d28313116c75e41078e4e0ba439440e7929203e40c440498be21b840248c550552159c3658305073e2be4827409b8be2) (ReplayFast.packedGroup 6 0x71421f8b031af100e60248097178e01ec05e8097009203bc01c807b017a025c0248c550552219462a85f10982004c0f885670b8e16340bb81c9070a413c2b880c7091503be26280f70135039e5e2896b194a14a205ec09700f600e4024801311de239c479916511e202f45e388f4817b1be42298ff50c42170c327889f11423d844d98151164e21b4110826906de0dc4003875508e6204c4bf851b07b61e4a04bc07b0072012400988ef0df2114c46880bd012e23b447388f322ca23c47fa86211eca170c44f88a111321e4c5488aa3044209f420f83c10f09025e04b8049176623d205ec09700f6012471c809a812f00e446888b711ce1944476407b8092179401c807a80ab0fd420b403980723bec01c804900aa311c024803907420152045c67d1356302c1d3904e80ab012401c80550116004c47786f90e0e187c70c82e111ea025c4ad8ff5054633a44788847044d022e00988ef0df21c1c30f819c80ab228c42288d1038a153c21f8049113e00e400988ef08a6207c23d836b152235e41c585e503d63f2a01cc27b0092004c47786f908a602f446880e701161d140778055113e228444c88a3103e2a443fb884508fa135c2a881c511ea1ab401c8115040e33bc5db88c511861884110405580aa022c3748049017a039c009809711dd03be02a808b0dd21b9402480bd01ce004c4778453012e03bc44f4097802638644ad82e104de0c946c98a6e8117012407982a301360a8c02480bd01ce2344045809711d206243e140f381ce3a8c37785f10bee022a073c4cd00ab015402480bd01ce234400988ef0df20b84079914d11e229bc0618d450fee23d444c8ff481e70124468801311de114c09b883f01e504de170801311de1be43fd84d7018629bc8a640f391a22c5478d88b680ab039c47a8049002623bc05e88d10df2114c70c88990fee134c4518845113e207c23d86ad04aa0d2c02a880b0f1d039e80b8048817b01242609017098202f407383350117012400988ef0df2114c045889f1142228c452881f10da21143b588f511e622dc46788f1028a172c1298621197e155c0a086988117303404588f0817b012466682a5153a13140498e3909ea29ec05e83bd05161cc425b40ef903e11ec0f882b681cf1f5404d8048812f1d1409b804280ab114c44f88991146207c3fb884508fa135c58a8cb700720182024c8fb01e623bc02480970e0a11dc07380ef02ce14644f488e900aa22ac458884503650156137872b0e4e0bfc32a87210c663bfc2b3878b0c2e25dc02a81ed00a21f720b3c0ef11f603cc47785190092025c382847701ce23c447981891c9646348ce87770bee23ec28c870508ee039c0be81670cc218320c4c8a3108a2c5439b88b681df025c47d80f311de1464024870508ee039c2ef81670e5614b417f80ef0b2e025c47d80f311de14644f488e904de114c024868d11e2062458a8f6b1079062628c845304f622dc4438ced053223b4038811f823e34b20b3c8fb0a32059a0bec8fb0a321c1423b80e70e4e059e45888450af23362077c0490bbe025c47d80f311de14644f488e904de114c382847701ce159441881670caa03ba0b3c5650092177c04b88fb0316059c1c581ab17ce0eac0d18d1b02fa2ac430f823281e7025c23b870501f223a41448086809303cc3828a610e0a11dc04b86bd009103ce2f2847711f6025c0c488d1054e1c14073874b199e012435c876f11de07d447a82b10662227c44c88a3103e1fdc42282012106134c26b81c504aa0d2c07989ac854f1c14421418983120ddc38284fa83131f5404b40d1807203cc0684097812e1b640c483770bee23ec23b801511de146438280e7094e13342d882a711d916c632488fa836715440a28020812f1b640c483770bee11dc00a81b30312025c253c18911f611dc00a874711dd025e47d8477002a23bc28c84530e0a039c47988f1012e156c25386630cc2156c28c80970b621926071872a8b63146422988ad11561e3451787fb04c62ec470c918d09ae081417080c301ea0b642558777066e044c4bf44a78a3213ac39382e1115a22ac3c68a2f0ff6098c5d884d309ae187c1ec80c31d420b64255904f0c920cda1bbc4770e0a01245304233983e23b20c4c5e50db223ec382847701ce06240248565094e2344476809708a208cc07c8ed1105223bc3938c1106ed129e2b285e514520e7c57584a70b761a8c2d841898bca1c140c4839f067213ea0c4c5e511f61c1423b80e711a21d240c480f911e223d4310876c8e9323ec23b88ed11e2025c22880f911de047c75983768db311dc47d8e390e9200542b686d908e11d264778e3911f61d1e28c88b70f46239a35ec74b169d026e009809a80f701ec1ce46b981f20a243b7411f90522a4450788ad160e11f41b7811e854f22b415388b08d6b038416c468791561fec456881f08fa03cc26b460d8a5a181c4bf4289802a0a8c14486c90e9516de137852b000a11945fa879b1fb242146a88c3303ce445430c837521d90cbe2eb8404836706cc1974579899a3b721cec0130ada19f42db85b5073a0e6420280bb847202ea029c39f0e8a407c82885790e62014c00c45f3835601ac4d545eb90b2216c3e687c50ed620da2b4c56906b61632155c5670bb219f460582ab17c22e1461c80c70c2a217430e8fa51f5640cc0d745d18202)) (q (ReplayFast.packedGroup 6 0x9e411b8a8d00de076c0388ac70032097c2ac85c103ea23bc137823d027a183c375873b079e23ec655838b045e1fc442083c50c9a047c0e2422f846e2c9c47988f50afe16920edc45b04de444c081898f1862142c16382cd139a0a7c30c82270361001e11b8279012a170407c825f03ea23bc13786d708ea076c71582a50dce116c11782ff06460c84192803311f632ac37e8fc3115a22ac45788b111662a443fd886d108a23cc26b81c518460e3400388f4845f09bc14f8e150362263c0f68e7083b703e412f8475046e01441b1835d03b604f415286eb20421b9c7d183cf08b600bc1d141db81f2097c23a80510646076c5468fa2827b025407c826f047a04f40f681b083b703e4477874111f61bf412f8cab08ea01441a38071046e09e404a85c103ea09bc17f832306423f0c01988ad115622bc45988f515221fec436822f09ae001e32b841505fe1bf4061827d03b6001c269427d904e268c16e422fa21a24a2003cb2711d6001c46d804111ad001e1298d9716120fdc1ed8813101a001c065897f031a08ba13cc25f012a03e413788730b4e1ac43c585670c761b9c2ec8e15053601441b3835d03ed097e04a80f904be17c4358425f898202cc11b809501f2097c13c8b950fbe15cc1df809908d20e6c13e802d064603843ee427d806640342a44279846e0a1c82781ef016e41841c7822706621a2a12fc6431346060c12f86d1209e11b40f78137180a41846748295073612dc13e81dc84bf268c4c7826f172a1f7c103c5730c12003c16e409585462ff41c287050dea03e422d83350dca09bc1d580950f1621cc33a85671802014204ac3851c720eac3f480710dea09e407c833108b60cd437283a7046e319415188ef04de081c17f8d9d185e0b6412f8ee71ffe268c1e383cb076e30ec01983e30129081e47d86fd1f8619ec45688b1127224dc422820687570e1471c86f504f20cc407c8cab08b60cd437288ef074e114c47d86fd046e3194151826f05320bfc1918fc31b4e052445688ab103e1fec1d583b7131e268c23e84d700b2030c08843b78e360bcc7ff8e671dce111c1f083c718750eae38286750ace34e42c643a784f20e1407c88fb121208dc49589290cae23bc37e87271162211471c8f1487433584306438591f20dde01c88ea840f23ec28c82a31c7217f45998551038a081c02088c2809339bc45688b1103e2a444228b0706d60122059c5e50faa02ca1a6c48d0e661252198c74108b50cae5ea820086130b847ff834507e2050c3ba42e98b9219647c742118a9e128420c87c0816f15d47844097812609bc67984b9074a418c676829f17d202dc10880e11b6500f601d80968003292c132803d000234720e0c5d50381095612a8372856f1dc438782b685731c6c15bc58315050626336874303121cea153c4030c290a262218d82850f413c0f7882681db141c076427d887637ac2a4420180d62094100427580c60aba12dd1950b5109660f681e70d6e00cc1f083e9105509060a78267050108f616b82df05ea03aa113c26f047a09041ba82d70ba20a7a0e1c5210e05067636f88810dee291431e8782826f09d467240db92360e7c82784b8813f0d3447c8039229a23dc36f8883145e3864477401d813e036c2ed856514ba06946db863b026e3ea4263858b0c3e096400e409f8bb6159452e8633026e0e1c71b86030385007600e8949044e436404f819d06fe0d5a12cc5db0aca297431981371f52131c00e81a5044e26ac33e875d0396070c1bf8c8a81b7069409b856501b61b5a0e1c1a50bb60e1c562839904b2070c2dc419d89fe32ac3af819d0e0e2264503872b11f5096609b83870bb6159452e82591c6e10a420541a58bb615941c38ac519e205742b286d7026f0e1c6b285db158a159452e878908ca1c344238dd50caa04dc0d28445092e1044287867d04b506960d28789070e35942ed8ac50e1a37542b285bb14ba18ec263865507160e742318465089e25246bf88fb0e4e22b45488a510942335212dc6d50c3e1eb40818d7f010e0b744908b49123d06963c483871aca176c562870d1baa19ac36a81a50f12096c00c827d098e0aba13ec3870bb615946b9425b8daa04dc3c483871aca176c562870d1baa19545ef88470aca29742648445092e1eb433e8561215235fc47d914d09d504de2428789070e35942ed8ac50e1a37545ef856514ba096c1eb81370031096e56686a5089906962ed85650f760e1c6b285db158a069438642338c36185c6f584351e71089e2b58772840301ac24684910706436401441c98ee213f40e48e9d05d107ae2ad8a75065a3a9a0f4c5671acd078e2b681e883a71d041d941c989fa078c3888ba2836702ec30b41a38bf23c5a0cec6df12c5062e8b389c683130ca419380330cf218d44e384330c320b1438b417d832a0c241404119867e04641a241678d0a32920a0c7410b4d04de0338db6822b222c4228881140e164207bc5c5057206ec8ab40ef850e1244077849281e700cc2a484b31f7e36942488493065612aa06cc8651d3a17f4376874b09da03643ef80f31d22175c1998033210a096c0f680f70bfa3f5c72f81d30d760edc1e183c9092503de88c84ab049a013425940f388c60a1c24884930f4203be206850f020626ea05ec1ef180a0f9c1824097806e0a0a03dcc0503de002416e40498a9e) (q (ReplayFast.packedGroup 6 0xd841f4901f215a1522031c04918e60b3c16182630ae601ac02188ef000e239c03182370ee203b447d85d700d2028c3878f9b0c2e186c3458361051e06142f285ba814703b447d80071fe205d423840698256051c265814880c7012463982cf0ae6010c477800711f21be4031861d0c36195404a861f065223ec083903b1155018e47c804900860bfc1f490ad11f60f6447786f911da190429388931c7901260358043000e3a741bf91230ada028c30982dd01de012403483e706520fbc2198a9b00c50126003877101da1c4c47d804908e103be74e806b2246028c30982dd01de1dc47ff871308023a52077c4bd1d3a01ac89180a30c260b74021806907ce0c9c65280c70961028e03591230ada0dfc74e8043000e03cc1948327006603b407787450e6a018e47380a32266018c4f088ed11a2190458b88b6814723bc47c86f90ab201ac889854711ea028c26583ad06d623cc62588f081df010c47780f301da23e437c8329064e00cc077806b224615641bf8e9d000e092439c842d024a0b740f3860902c6059488980a309960eb46e886ed06d60c54099416580c6121c37889dd0551058e47788f90df201ac02480a322264364014841306d612244bd86ed026723d42e089b311e1049607980ed065203bc74e806b000e0b1430c8d5f0f5a436402480a3222503ce077806b22463a7400385d700d23aac5ea80f3006604d479890d9131e3fc4162861881e708ec25589a30c3101a600385d700d63a740218069024a12f419980f2824b11c447d40699d3a01ac00380630092444c240813502fe01a2077c06b224615b474e82ff000e1954307809505ba0ca46f582e111f608dc60188f881d701ac06c80a309961fb402440d9897a13a204ac90f1c21010e23287df000a004c17f80070bae0cdc708809515a613dc1f69123009215b423287df039200140098007043a12f40214095802623ec23287df039223e437b80071fb230f489181650ada0b843d6870b194e22642708a070e56234425e89e11f5e010e06c82a91349001e13780070086004c232800511f631cc29581a11aa21e2c27e8fd90b6e445447c81e70e9636b41ba86f705ba334417f803305c2049451e8cdd03a1010e47780ef11f2010c192826f01d60a8c14c8071000e267c6398133009a45244688a6f05c21be4385889f012a228a077c04301da001a075c043000e03ac076c7410ee103ae00380ed00d603bc021848102fe0c941378ce914de040c075829f047226ac0d840ed81de010c192800704de03b40b1417f821e0bf20b1cc050aea07bc4f140ef80860c9419880ef017b30145af81011abe02f2077c007008609bc6398331064a01ac02484c701dd012603584cb0b99010e02188f90092058c003826f046e4074263817f06560bcc32181e70436077c130416384de001c10b8049808623e411b800704de058c4e4801d03de0bac0248bf282c7058c003826f008623e447788fb0dfa060c02282a319560a5c631906111561fec6a881ef089e2cf413e418382c6001c137804311f203b40b4c1371b0a377c0c141378aea04da0b1c04311f208dc47788fb0dfa001c13781ab02c6057c36b844f1afe318c11988ab13461fec59e8794827b23e411b83b10b36252c2e588da8267118c1378c730fbe0262021c0430e0a04f4530800702660e0c3828007134a131c2fb82a520420a443764133800e1c1409985a10da209bc2fb89a5203a131c29e902101de0c8c1909085006611241ea86bb018e0ebc12e4133800e23ec47786fd0c3e30cc6068899140e04cc003826f18e623ec4688c630e5606e400782ff0c120b7a09ec0430e0a001c0b485670b41025654888451c760712021c007003a010a03dc89f11462a444228e430389010e003826f0086177c2f986ae8093082c34540438e0a001c13786731356296c0358d5f00f5001e1c280f904be08dc04a88ef000e076c0218579027a13bc47d8cab003223ac68486fd0e4e2994024413d812a006407c823711de0bfc19288fb19561bf439588b1108a23cc09e88eb009301240e2413d8cae23d2021c09501f2097c09e81db041606c4003827904de15e400c81f300861b5c1918bd7006610bc1ea83d106ba01445638e2b0dd2116a105c321044d07ce3008573012a001c2bc801904be195407c813d03b609e411b81b100860bfc191832517ae00cc47d8cab085e1cb41e888ad11660dac563881f0ed61c6c17090830c99010e1378043053d04f623a8d50808703e41138095000e15e400c81db04be08dc13787e9047a2d7c16c860f027a3ffc36b8051095a0d740f98db51bd61ba402141db800e03e412f88ef04de26ac2b6847503b6082c47d85430dfa3bec1178655050e01c42a288ec850f001c13789ab0ada03e412f847503b6082c2a18efb045e19fc04a8019046e0a6414f85b3080e1ba422d811f1ffe10242068fca845f09bc7b785b515820e64070805105b204ec17a814a841715b433e843683b715b40038323064211fa003c5e5000d047e61b820a80df3ffc4d189cd0c29001e07c825f012a23bc003857500de1d0437388fb136e04f403882ff045d01be00385730aea1b4404a80f904de2a3422d806f03b6013414382d905ea047a143c07104be03e447782ff064a23ec117c67b11d9047e22d80f90a16102461882e1012a001c36885750ae6) (ReplayFast.packedGroup 6 0x23ec28c88ef0dfa137c45688eb11de1bf422991650f19010647d88ef00c623c447588ed11e6010447a40638732011a024ccab03ea23bc47d86fd11ce137c45687d7152223cc4768ddd094611e44e04043800a03e4477874111f61bf400388e70e1e263c4d18009046e1014126861d07b20d9c1b086d700860b6c06190d703ea32ac26e87fb11562a52021c0f911de23ec37e800705a2010c016812b0ed20444005806d008f0c742da404391de23ec37e8a630b7e0034036814900160442006c4b1097213145674009800a03e4003800d0aea07bc00489a3131e30143ca810301ae116c3a08095065d002600280f903de23bc1c787150e8223ec28c800501f223bc0f7838f0e2a1d0447d86fd1d420f643ef8827016e11d42278575046e318c45587fb09ba030c5af8f9b13aa1ea434584c114b100160038009008619540248005089e1194477806b180a2d7c08080c3008e03b44c788fb1afe3a8437e810707b2355445540478012001403584650179001602480430caa00243ef8075000a3a74891800f222a0384307890f05ae011c17088fb1956018c28284eb11f1018e7ff850e808f1f7c0028075008e018c891400580ea0024639857305aa01ec30d835b000a39c4640400580ea31cc16a857300f6186c1ad83e307b21f7c00280c3069a23bc02480430caa143c07688fb19561bf426c8e970e4d01ee004807518e60b5403d8e71131e104430f80490086195447c88d10a1e2d2445f407b80ea0de424a848d01fe1cca03ac7df0086002400380a318e601d4302860305b608643d689a300f60df41c080290ca6060408589d70ce21a8c35386a1092206d4377883b14fd01ee24a848d02161cca03ac0090086028c639807b00ea0a741be8089005101d63ef80090086028c00288ef00f631cc1318573068e012432a80071e02132c04e88f911a2028437c80b103ce184401483f106fa16144d3838b00ea19b433e88f511e223cc2e1831280eb0e2c32a88fb11ce116447c86f900ea22b44558b4909d62a443c687fb040a23c425484d70abe01fc07a899a816315cc16d861b13c60d6c2464005800a2672050c04911d902763b884670e262f540f382da80f7131c0048043016a028a024c0430012118c3ef804900f6003c051407b88c612f405a404980f6118c3ef80430012012401480d9013a0284051ce9d166e448a050c049005231cc1be83e3016102760238c730ae60f8c1ef404980f6118c3ef84bd0012079c024848d177e028c044c6d31d3a0d6c61240498012118c25e807b01120bcc0f38027009236b474e899d0a1d01260048463097a01ec04482f303ce009c3ef82cb0092143a044c1e705ae0b6c3698e9d184a26741b0812280f7118c3ef84bd0086002430080a10c0a180c72f81b922460b6c03d8029131e30cc044809d01630e5c2c2409d897a118c1ac84b109c61202044c4bd08c612345df83591a9212d425880b102ce35b203dc0231ce21432021c0090e4201ac02181e700f61b4c74e8089097a02740508029016b0de462e40a18822103a04ec61512ee0f8c62e80288113010c03d8e9d0da6002439081e700d6022430a897707c600a42638c5c8113010c03d82d505923a7436980090e4200140f6806b000e02d4019809d06b2022427782b7131e150c24a80eb020a028409d408980f63a7404e835900861b4c0048721000a01ac263808881d7132c233409d8086182c03d809d1d3902d6021860b00f63a741ca809d86f208fa044c48d18be1044153407b80121c8402181e700f6131c100407b801202d416c82e10e4201ac6398043000a23bc0f681e7021e2f5401488f90df203ac019809d22260364038808904da234439f88fb00f61c2a04ec0430012079c5ea80b5013903ae00487210086079c5ea80b505b2043c0148c73000e00bc04e806b01d6444a05ac04300121c840358c7303ce003c0238029016a103414e40b580121c840dc8c73008e018a002c1ed03ce00141128fd9006610cc6e1916105aa2fd2021c0090e42010c02486d31a523a72024cc73222a0b7a021c0090e42010c02480a398e6011c16f40498092010c004872100d61b4c74e861d06b612342658f011a921fca024c043001239c40348049131e143a024c7211506185c7ff86d30ae6011c04e40438092010c034c41108061862021c009009239c4021404980121c84035824e80870024390806b0052010c8918fc90c6e22a428784948087002401486d3185e143c0314009800e010c16882d3026231cc0049115008e06e4007809500c60124076898f0a0a175c2e9404980860b4c00482d118e6011c0dc800702620254031800f222a012428783e11fa61862031c4c704590126003804305a60b44639800900d64454023800f0262025402481b90ada1e2c8568a60809330cc30c804907de360420184948093175c21989d28013010c16987df08ca0b446398575001200942d48131000e025420281dd0bae2a6c07680688087010c02487df0aea07bc3ca806301460c1475080b71f36209c013840107fe42b41f382371c5e1a2c21580b5035205a205ac9d9033e179c0eb8137098e2f42051c0490f2a268c30f82e10fbe118c0f78575001a010c17f8d5f0bf642b434181dd153601a652d81f1016a0aaa031c1ef0f5a0e3a024c043000e01246398573059e018c19980950c3a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c73c4045801200140178f5e80870054004800b0082001c0028c4c800f118c0038bf080830054005837711f21d046888a290073004c477800911ce0014474870111e6233c8b286c112610056005871f124e23e401c88eb000a002c38f892711f2453400988ef1fce22943b585fd00123c5c7a6400b800a23a4043800b005e0aea005c009000a0d5c4748087165a010400a800b013e013c47840418012001447488e711f61bfc1ab8f690ada1a22005c02f000a23d400488fb11d21bfc1ab8f69002a23bc28c88f311d6195c2ad84531ed9002600288e90012130419a8087008200e400588f8808300240208043016624a2021c04111e6002423184bd0ada26ac87c83a510360a4c25a404191d6407402085970086001447c914d11d21bec0178009097a428c00988ef1fce227c4528b270ed6151c7c68045078a23d42ad84630b8626cc1b58c5d09261b8440b8d43206a0e2c63c4045801214f409683bd1455010e0178009097a126c25f404180120114006800b8016002201ac8f9000a1e7c006400980120014475803911f200d43a085dd001223ac01c88f9006a1d0400988ef1d46233c00288e90e0223b422888d111e62a3445b8b15108201e41358562806b234400288e911f60d5404381cf1161002680e8035001214f4668800d002623bc3a088f311f2234401788f511da001447487c311321fdc38084590192135c26980cf000a233c2f888f1051a193c1fa834b1cb900260028f7b11da22dc0a2802f11ea233c20d87f504a6001447489a905c20b9c00488f8806b00340178efb17e206943a088f911ea0014474802f113a22943b5914d119e33ac45b402f800a23a411b88f90df600bc01a88fb0082068c80e88e71ed211c40478f4c8083003401ad019005f08dc1c2400f828604e2006c0051ef5002e3a088d480131d0417d400792c2014a002c00711f200e400288ea800f001407c800f006a23ec0038009209e002c11b8043001a1c6c37a80412246011c72b802e808f03e411b88ef11f61bf4003854a808323bc37e856d0a950036002800f006a23ec11b87cb05c2003400280f911de003c01a88fb0dfa001c004800b046e010482784df0e4e15b472b8655224606bc82c4043801a001407c88ef001e00d447d86fd000e002c11b845b0e2e1bd4170804109be1c9c2b6865500dd010600388e711661dac47a830d041e0cfa01ac74104922d840b3873c801b144c01a800d11f500d600280f90fc500be0d783a510361b946e6400f800a003c37a845b0e8223ec07c88ef000e38e43a3400f805e003c00280f903ea08dc477800711ce0ac447588ed11e623d40c38d0d0e8223ec48086fd0c8e19dc33d853b115622c4343807f06921fec42287b6805f001407c81f5001608dc00388e70b2e23ac47a84e711f61d0404d845b0e2e22444789165005e195459c82c500d100be46785cb04a6375c237811d10a615ec720400f800a03e42898cab001b2ed43a087b080170014005845b0dea1c1431d82370012268c4c780750212001c081804301f2003408f84ab0dae113c82782dd0c0a003c1d9813d215a10545da851301060bfc47a810d01e2187c47788e7056223cc01a8347014a0104478802f0ab609a43c68787157e20d411084d709a6032c1fa83888083011c02088ed119e01fc0c78c6e808f1b1c0234035800e239c00282370016116c00489a3131e01d400686d7209e18ec37a81090206010c07c811f0956113c16e8605001e0ecc5da851311e61c1409e90ad082a0bfc47a810d01e2187c47782b1006a014401786c70082011e49a88db02b6063c46189af099a1f6405c876700222c62020c6c711d623b4467818f04a611bc4d787b918de196c3ec884b141e308404085eb0ece32fc1b78e5a805f23c42ad802f109a1e345d6826711d6233c4198dc6805f156c3f88835108221ac26b84d311d623b4467866f03f205c4410834b00a9003e07c800711de23ec37e85d70082003c023854a801f3bac1d4400d931e002c22d8103134608dc00386d5001e181416d824316c20124031802f087610e400640638c0a001407c868b049a0222024c00501f223bc007898f0016116c08189a30c0a0b6c5b088fb0dfa0bfc32a86f50c76187c11b88f519561cbc457886d201d003e74e834704c6263c00580050012268c03a823701f2001c007806300921cec5da82cf1e6e42b2031c00f1d3a001c00489a3000a002c22d86f5131e040c02180750c7608dc07c85bf06c218740f682cf09de0102007ce9d000e00244d180050016116c37a898f0206010c03a824920b2003a021c0bb20ce0b6a007c237000a18ec07c800704c6018a005c0091346263c03a863b000a003c74e800b008600c4036400b801e3a741a38263000a03e43a080070c76268c11b860500f60934005806301131b544c3400b800e001407c82370e82003c74e834700f61814131870f0012268c4c7807500921a0401980d705b604ac088800b0732179471c8dcc80f7098c36a802f087610e433f800d0091003e3a089a3000e003c3028368801f00244d1898f00ea1b5c82787410c7608dc00280f9000e010c01885d70082003c16c40758da6081a021c70f131e18ec4d18009000a010c0f6803301ae01b474e912305b2012c055406d8e8208dc07c80070082413c36b826300c60e94023406391de) (ReplayFast.packedGroup 6 0x1dc0c2818f121e057472488e681ab233c02188f500a22ebc6d4861f0caa159c30b81c7108e341400940d387a60144021805911da2344371888111162a3c422831f071634cc1e74025808623d41e985f51ae20f5c21f8409109223ac4b78161111623b44228557004a34aa02cc04306d60e1c72688ea804b17d40218d9f1ae23cd41eb8397004a102c2048595109205dc475904f1f5e087c02c89a0819f001c47a401f8d320fec34e401b8036007a01ac0b7006901be0e5806e819713441f740c989a2150a063c4f711dd031627888ee817f13cc47740bda22a23ba05dc0dd11dd02e628188ee816b037c47740b381ca23ba058c4fd11dd02ae28088ee814b14e447740a387d623ba050c53511dd027e1f688ee813b0f94477409b9d2623ba04cc46b11dd025623288ee811f1c1400a870a81171c1400a8b508113156c27240838dfa0e82006c0c5001901fe2f783dc80f7311c0454079a06a035203ac6fd0a5901be0cd89ca80db15ac3d3406983de0962032c5051b3501464b68042809b13e4477404b867623b2010c01512be01940104005800a09d2024c0050251011e00280e8808b001422e4031800a0aba016c0050e99009e00284ce804300144b14013800a1d3a006c0051259002e0028968800f001400380470092008447b8015002623bc36f88f9110628bc60688f111da45940224009910a20d2003c66d001600240738043000e06dc02380490042005434688f91426239c479801311de28bc606870b145e212c00988ef0e3e0b8447882ef05da459431585c510221de4431800d04c6099c0a9804b1efa1cfc2c090ad06de151c475400d8b8a1b744408995111226fc417817d08be064c6038a03084a199a005c043009223e40368a128013001c3369033001a3292003c005008e01440248021002a19b400988ef000e002439f8513001607b454186170c320b8436983d91c1e030c26c88350ff2294445182450e16258a005c0210092011c002801511ee23e44748fe30d9d0026003803100a219b40169131127e012400982ff064e3e6c11a90dd0ae60fbc1ff90570d761cd489f8faf0015001e00280470092008400a866d0026329439f82ff000e0e6c85680331f1a04d409586ab001217041dc83bd227e113c231800b0172016401380050541009e3678b23122100263368ca50e7e001c1cd8033026a01440098009018e009c1ff887a801319b439f90ad00a2185430c8fad0da2082456186ba800f19b4652873f00a201a400380b7215a413c25c80090ae601340378449087901be00486d300a219b421486130d7631c426a400980a219b430a86370011001e034866d194a0124037866d0e7e011c0248021002623bc7c68075000e12e203ac0510cda1b4482788270c2a0794004c42909a9001e17f80930012001c12240698cda329439f82ff0e72014402480130d6601a405b806f00ea024c005407580261cfc7c682ff05f2002a037cca50e7e0bfc0098f5d0516130c0054069994a1cfc827913f09621da42618033087a0fa404c8072808f01440238e570cda02dc185856d0092004c35f85e1191207fc1cc90ad018e0f9c020404780a20c2c1ec866d0ada185c0248013057a289411c815f004e031c19c85c10bc606bc03480470db6220c47c806d945e004c4ad4047800a258c48e80470cd21f0a034cca5209e38c439f406387360e5c7c6856e80ab1b7c0214009800a0022029c82f0f2226bc23087511ba50146021861f002623bc3ab804911f1013e16e80c309b60f644ed80750c39012e65287351831012631a8af50e862a1c31a81890cda004c08782f7042608340c58fc90ae62b247ed40458c560ad2010c04f0096029c0c48015008a07b43368633016e010c02485670c2a0f6400988ef00a20ca401983e92246113c03586df11061fec2698229004232e2028c5330cda18cc2b3861500263604219903e809718cc2b38b7b0cda159c3198615009e062402280b704b207b4009850900a21cfc19482c5059e00cc0a4878b07d20f84025811104b50146027818900261c7c024836d002a010c2b3866d0c6618541ec88ef0a2610cc2698d81106a2acc0e6404f8ace19b43198615008a004c2f6858f0de60732024c5670cda18cc30a8045009218cc3368567038e1d0c30a80450026013c39f8fe500a20c9419480b705a60b1416780330292413c79683e908620f8425c850904b63efc08840518cda013c39f8fe50c66159c0228da11b1d013e319866d0ace1854009853f1b0214ca024c5ed002601241ff84290ad20fba024c4c30d7608c4104825d002e0f541eb839b1b01011e002801311de24ec22c84a5002a134a022c6330f5d010e00288f68013002448e40419d3a1ad201cc2bf029d00d630b82590c2900be3638998802b09c40098b4d11f100360f6832101a5002e47488ef000e1b7c004c00511921fbc4b14007910628bc4ad88f8800b001c476800911ce0014474830100163da400688fb002638e405f400d8012001c0058e3908e1002e0068015006a007401a802f000e002447a88f1119e002c0e988f8806b23cc2cb8035008a23e201ac0090b2e001401780150e82011a00ac035002a23ca01ac377006900560068597070a00e4009814080170024473800511d20c0437d914d0b55001e0178009002a0104021800b000e001402288f9008f)) (q (ReplayFast.packedGroup 6 0x1b1c02189710b9e220c44487fb10da004434b842109a500461e9804312e2220c3fd85170d9a1b1c007861f1caa0c2a007c031004a1b3413186c7000e23d400888f1008625c4446876b111221b444187fb141e212c00c870511e617148b283d3001e009c7da82210afa1a7c1b5843f07f200e41a1834515be0bfc15982e111d21f9461782d705b203c407d802900d2263c5d084130a0a23aa01cc3f9027e15344bf812f09a5009e0078025000e23d400888f1008625c4446876b111226fc43688830ff6006438288f30b8a45941e986230c4a009c0a187770efa1f9c09f81430d9a1b1c4bf86650efe1a74178854d1f25009e00388f5002223c431286230c3e0094131804312e222343b58883141e00643828343068a0bfc15982e111d21f9461780fb0e362e845ea88ea801f009400388f5002223c40218971111226fc441884b11e617148b283d304a2092c12980270c461a4434a800f13ee29dc0aa80390f0a3a9c3da826913060d240444039800e23d400888f1008625c4445884507a6146c2aa402784a6092c128804312e2222c4228fb502a205cc3d982770f010096012804100e2009c32a8038804f0f4c38088e9000e23d400888f1008625c44408a8f132a22244df88f30b8a27dc53b8185004e145402b8ba911cd00e61e9870111d21b1400388f5002223c402189711102265444489bf003223cc2e286590cb60114289851b11a2145481987850072009c47388eb14ea09fc0c9821f10460dbc01e8758808b0f4c38088e9000e23d400888f1008625c4446876b111621144408a8f1106212c4798045063e0e340298059022e048454240598cca1ffc12a8b3f1fb9014e4b88881151e0c7c1c6865b1116211410f8f6704ee32dc5e0868f193219943aa816f1f6d011600388f511e6196c32c801111e2010c4b8888b108a00641e988ed007223ac10f8277162a055a020c3d3004a1c0447486c5000e23d400888f1008625c4445884511022a3c44489bf11061fec00c870511e617148b2871f1c7623b40138a77065a195432c803911d6087c020882306de0dc413b85130cca1dec3d5880d01a2070a020c3d30086001c47a801111e225c444080250e0223a44ca873f2066429201ccec30081009e1e9870111d200c41c586c50032001c47a801111e223cc02188ed007223ac76184bb0a8e1f7c856832b0c86009a01cc9711116211444489bf0b8a087c411836f04ee0e440298809100601743b082bf044100c600388f5002223c402189711116211435683d2804f019425d8fff16f2059c15c4025800e23d400888f1008625c444489bf10da220c00c88f30b8a45941e9882f0f22114c22c846111d623b40138039071601142a384bb16f232942a0816700a60ba432c84410c3e27dc6d49131030a233c018832b11ce095c17f802480a70e4440288090eaa06443b0404587a61164476801908a623ac227800711ea0044478804312e22234089813f0a36243c06688e90083151c03284bb008900e61e9845911da006422988eb08c2113c00388f5002223c40218971111226fc441884b111a23cc2e2916514ee0cb432a854700ca12ec01c80410a36033447480458fbe42b47ff832b0c860ae2020c00711ea23cc021801111e217144b88889137e29dc32c865514ea00644c18cf503d6239c0a68030807329dc32c8a75027e050c4c18cf50f0200e40f5403187a6151c03284bb1f1a0cac39f8643194a352c0f080cb0ae6185a013c3d300224594021800711ea23c44b88883105e1164476845311d623cc44489bf0b8a01c43e3838b14ea0614013806311cd009e13f802592e2220c417846108a61e44446876b1102265442585c50502064c3a887fd004a27942c0862306e5009614081930376014a00cc01111e2001c47a88f90116010a008c007008623d402888f307a6009400880270062233c129801911da234422c86e311122204445886d0ece2a3c42281bf03820c7c0c685a31612080c1084019804a014402188f5004e00c400c88cf002223cc0cc8185031e239c0498063096a12dc82781a7194900c600883d300b2010c00b85f5116e0514371888111162a3c3d28845015e01c402087650a2600c4259404191da234418f8c510aa9009e012801107a6014402180590776009c3718017111622dc3d28845028a02bc0388041155623b2020c0430eca144c25c803180da413a012c3d300a2010c47a8059004a1b8c445888d108a1dac01385f50062130c25d88b711d6051410f82770eca1ab42ab805f0a2610fc22183d11cea0e5c1a1834505fe0b8c170873f11d2243c60280408063222c4228881151e23b4468831f02c20e2c47583d1099210fc56d88b6804f014402186e311022a3c2bb88f307a600c447688d1063e0e3401384c90eca22da013c8ed08b2234402186e3111621144408a8f11d6009c10f8f67104632dc13980a71782338a018c8f5119e094c02880430dc622343b5888b108a222443683d300b21c7c26180d500e622dc018844104f6293c4d4827705fe0b8c17088e9024e3ca46098e46804b0f4c028804300b223cc01280d30dba014447983d311062224517886d0ece035421f83cf07360e5c022861f181a19d2022c56711ea233c129804300ee005447c8013146a45340e390ad02ce011203bc567119e0f4c68281f702d6211c06581bd0c2e) (q (ReplayFast.packedGroup 6 0x1b6c444888b14a221b442283f3007600fc024c72d067a32dc188830f08822bda01fc5250a46144c2e786db111221b41f9888d0ed6222c3d2888310962e3404c803f061e25fc8bb8097116e34ac6988071015a016c02f87831a5e342c054403f8a4a148c2899177012e22dc6958d31068601c44ff8e74807700ec7de88e68077173c07185130db622044ca8b8d0132239c5c980711a6100be00488f511e2009e47d85cf0db6294401385cf0db6222443683f311162114468872d196e0c441878af6804f148c220833c801301a447a856d005a23ec0028655005e012401388f10db6222c422865f0cba002436d888b108a22243b3865f0cba19542b6803b00ca0c443c08059055a015472988ce80771b6c441888d0ed61494392803b007e0944693863e807f30841b88777055a083c6fa40278ada195402486db11022a3c2cb8063126a426c4a983550716245c57d851d04de00fc04d802701720bd405a80311fa21c72031c6db1116211432f865d11a2018c312806680c71b6c44188d111022a3c425865f0cba019418887230ec2202447684511af2018c74f40658db622343b5888b108a197c32e872b0c8a3edc0dd8064805f23d436f806b11e223ec01788e680cb2b84542402f9576026418685cf0caa15b40368a9500ca00ba036c6550a260e7c4be84b1098601ca035c8f500d223c4445884511f6197c32e806b00131894311868f001101ae47d88e71106212c2e7888d0ed6222c4228881132a197c32e830d0482234454a8cb70d861b1c7db857d050606ec6e3805900fa1e02034c00511d5019e311868f15c21552032c18500a901262e08a710091018e1a989b480b332dc6ae8774804b3fec01280b91471015e6f08838807f114c37e86df0a4e2824441888101821fec50389cf0c6216bc01f4055873e3102029c3431dea0d0200fc30f04961dfc6fa801f0fc900fe3b08057048d00de29880811625009e4c780368047026c013400580060012004cae10aad001647d80230086284400480050a323622002c00923160154029800914220012008c81911e5001600885130162362c1bc84bb09221cac63e82ff08d20b0401f8d51095e41dc002405580a602c425d8491001202fc84981ad1a91014e36f8881140e00244688178807f26ac81a809f00a5002647d8009004735fc02180950dfa01ac0a6844f1d861b7c44188810ff6281c5478a450c0e1c9c3ed8c23196625fc3c280570eaa201c01f83930b3a20ba004c8fb00862844034851900aa01947ff84bb0dfa289c39382ff0caa0adc004802280ab01a406486df1102281c02a877100c600b400480230c6a1c6c7ff82f50706112c0a580590929015e1a784d280ab1b7c4408a0700ad0026264800909223ffc033805480d302c43b8802d0c6a1c6c0308ffe80c702c437e8bd505e628447788a270caa0bfc15b4061813a031c027c04f0166421202ec5270dfa318c03540598e360bd47ff8d490912350c1ba8c3b07c200cc191813a80af038c29b40238dfa008c248849d00d6149c63140239a92008c08582f31e4a0caa011cff10f2a008c19540558e321c6c325802c80a70de41e6404f816a011464880bc808b027c2b9861480830c6c33181950b0d00f63698573017a0b7201dc65f0b2500de01b86148073185431b8037813a00a201ac09d018900c605a80c6804f02f405f4005a06a001473b40259ff61c5c0558ffe803315ac5e44017812a2e52009d1991629004605280a1006500262648a568007003c2cb804307a6002400888f1002617042f085e90dba23d4467888311122204445888d04a6212c517886d0ece2a3c422876b1fea23e400c801711da116471d831f071615b433e8e33030a393c2de816d004a000c1a3855d10be20bc2be87010c3e23a401a81b304f640d419282d905c20c2408c89a90f31009618f8459004a154c5d78da9057e285c4e14025863e38ec2208443072620143aa8777006e2cec0a18b9f01f9005e00780130086170436e8881132a17a4004839f1946239c03984c30b5a005c69084b7209e0d7c6524019801e004c02185c10dba22044ca85e90012144c468839f1946239c03984c30b5a12dc00bc07101220a1481b8aac8027003c1e9856d0cfa41f402a85b511da22041c58eba8023003c021859707a600744758453043e1b7c44188811116283c547884508f600442a7801303b223b418f8bc110be1064012401387a6003c02185db003a23ac36f888b108a004458a88b7073a023400b816111d900461e9800f003a23ac22985650bb6010c36f8883141e11ec1b58881132a002428988d1073e07640ac85bb11ce130c0c28073050a01c406d40098086001c47a800911f2022c4788013001e176c0f1400980121b34021800f0b2e0f4c02a88831102222c50787fb151e211400888f1003223ac10f847b06de00ec012867d0d9a098c36383d3135601ec8278f69016e07bc4d1804f131d0096021821f11da234406081d5196e0e4c0308797101100660078055110619f42b68881151e1fec36682630d8e165c1e986d71e5a3b0c03588d11c760c7c0a6803f0716330457d84dd1ed2030c05b89a30f29004600780551106283c31d86cd003a065c5bb88ea8013033c0218009002223c41e985170d9a1b1c021800f09a6107c00e85db11d641f406088ec802311041e985170d9a) (ReplayFast.packedGroup 5 0x3d8c0bd837b00fe028c05c80bb0e36002c10a8079043900a604c878a804f00942b38635206a011404f86710c363d8c6f48d250d5227c2006c043001218d4000800d11d2021c2f78d250032026c0bd85670b1a0dec181807f0176002c28988fb142232b2011c0991a2d00060008042801b002431a8027001218d40278fff0f2a026c0068023149a07b401e8f9a80473ffc16d81e700461c6a006c635009e3ffc005804d03ce027c365400191f600240008025001a0c1c474400d80120004012806900521b7c440888d140e1dac47486ff06320c5c0068a4b11e203dc3c0878f0dbe220c50785c51a3e1dd477c822308ad00a60048001000a23cc01286350cd600a402290351356026404d8589008e0e2c57d40298d92021a012c635009e0094013c0ab013a0184750809a804b0dd41378fff0f2a0b6416e809b0646079c0198029014602e4018400b801602fc011c0b90051000600088fa801b050c1728340800300243468005005e008c1ab800123163da436f8881132a281c4418ec906ca292c0068027005a20bc47384550501008e07180230d8e1b14017806911e6239c0048635009e1b7c446876b11022a3c4ca8a070d1a00944d7828302fa01c4015872d0caa011405b8e9d01363ad4889402b8a4614943bd802b0f3a1f440298145010a2c8a011c0090dbe220450380e30c6a1ca439586550a26011405b8023017202ac01480391ffe079c01e402f800a1b7c4408a8f132a281c004868d0b2e00bc4758357006a1a3437f88fd004a206448940359ed23b241b288391856239a017c0090c6a19ac2b68615013a01140278e57016e00e474e8fff05b2293405c8022805b156c2cf8599120a1f4c5e6402791fa245c36f85c50ab6220c44080411716283c4ca85230a4a1e14013897908aa3772013c6cd1465003648389190dbe099434988810a4a281c4ca8056800323fc494800d061a220c440888d140e26543b5891122f21bfc63d915115520c5c18c842700021e04013401b8a321bf404180750f56284c2298a0f0035009e0a287cf00a50096228851f14da00dc39680c10d8e285c615884f15ad007e468851080371fec23e80d11a89002e05580348013010c0168009001619542ff85c10dba220450388fb171a2dd401288e8801718ec38a89f1021e159c30b8615041a2f8a004c8f10e0a001447d8009001600bc47a88eb0dba222c4228881140e22244368a5107e6009c24c80490a4a148c36e888910da22045038b751106212c446876b137e23cc8b289f70fd6006c00f8761101207ec1a88822805f23ec6848009805a00242ed85fe80132844478802f001201a447a88fb0b9e)))) (q (q (ReplayFast.packedGroup 4 0x1c36f88831102281c4458845111221b4517805111ea342445b8015051200e4009400191f6008c0108007000223ea011c8fb000e01446848b8d0062144c0114021800e1b7c4408a071a122bb447640178aca005a00fc02f12fe38fc3bb4011845600443c140158c521a640fe8014800300cc0004007800e010c47d801f00322064025401f808623ec00f88eb00321b7c44588451102281c4418a2f141e00342bb868d0ec600fc0478027040a23cc016803b0f0218bc3c783fd1dee11ec241814508ad007e0f4800c8013002400f40018002008201fc009022900f6004852e807700248c14039801216ba01bc0090d3500d600491908067000484e403180122d12017c0091bd900b60048e4a8057002476a40298012046a013c009083900960048a6c803700245054019800223e200ac0090e1100460048627168d003602188f1001a000400488f916a223d2006c0430002002400388f911e223ec3b186df022a18b444188891102222c51789bf140e2114385841d05de0cec31c801111d9002e00486df11022a3c50387db033900260008014800b340c47540018006010c47d80050002002436f8881140e1a3421188eb0a32114c37e8881022a281c00d8f6a80030024000800d004a3dec0138029004a159c31a85ef003234942c6809b0606) (ReplayFast.packedGroup 3 0x28bc00c800f01c600d47c383430052007a007c00711ea000c47d86dd1102281c01c8883145e0064016800f00ea38641768010801f1b744408a07111a1dac00488cf001e004e00188fb000e23d400c817922ee45343928cd68013000c47d86dd1102281c444886d110628bc006801311da002400388f5000623ec01e80190002066c32a8c57002a00dc1da40138002001c001800d11ea23ec36e8881140e00e4446876b110628bc00c801301c6315c01a8f870caa072c037875b0226007a009c00311f600040cd8981033625cc5eb849e801f02642478001801e010c47d8001000e23cc071801b11e9000600088fb0032)) (q (ReplayFast.packedGroup 2 0x2bac07186551db50026001800d11f61b74440888d140e1dac00488cf0026003c47680150022038c0124015801e23b400388f5000623ec36e8881140e00e44418a2f003223ac002802d0056002a008c26f0002000c47d801700ba1e2a007c00711ea00244678253000623ec36e8881140e00e4446876b1106) (q (ReplayFast.packedGroup 1 0x1c47a80190002003400e88eb001223b400286df110622040158a2f140e00b401c800a801300040038003001a23d400485d5119e159447d8019055a) (ReplayFast.packedGroup 0 0x21800311f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312686 : (runProg 6 (evenMask 217) (s2312686,get4 s2312686 0) p2312686).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h32 h44 h46 h48 h58 h59 h64 h90 h100 h117 h122 h123 h125
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3907 u26 26) u90 90)
  have u66 := (R (R Z3908 u26 26) u90 90)
  have u3 := (R (R Z3947 u26 26) u90 90)
  have u67 := (R (R Z3948 u26 26) u90 90)
  have u8 := (R (R Z3983 u26 26) u90 90)
  have u72 := (R (R Z3984 u26 26) u90 90)
  have good : Claims4 f s2312686 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3641,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1074 6),(R u70 Z1938 70),(R u117 Z2727 117)⟩,⟨⟨Z493,Z3858,Z493,Z493⟩,(R (R Z1344 u28 28) u59 59),(R (R Z2142 u46 46) u58 58),(R u117 Z2845 117)⟩,⟨⟨(R u70 Z667 70),Z4067,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1535 32),Z2363,(R u57 Z3124 57)⟩,⟨(R (R Z896 u66 66) u90 90),Z1727,(R Z2565 u58 58),Z3382⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3712,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u7 Z1116 7),(R u7 Z1974 7),Z2764⟩,⟨⟨(R Z524 u67 67),Z3877,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1409,(R (R Z2191 u44 44) u59 59),Z2886⟩,⟨⟨(R u7 Z703 7),Z4089,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1571,(R u48 Z2389 48),Z3225⟩,⟨Z929,Z1783,Z2610,Z3432⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3760,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1155 71),(R u48 Z2019 48),(R u117 Z2787 117)⟩,⟨⟨Z579,Z4023,Z579,Z579⟩,Z1454,(R u100 Z2257 100),Z2911⟩,⟨⟨(R u32 Z751 32),Z4133,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2427,Z3291⟩,⟨(R Z977 u28 28),(R u100 Z1837 100),Z2647,Z3510⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u26 26),Z3823,(R (R Z442 u2 2) u26 26),(R (R Z442 u2 2) u26 26)⟩,(R (R Z1214 u72 72) u96 96),(R u57 Z2083 57),Z2823⟩,⟨⟨Z618,Z4045,Z618,Z618⟩,Z1481,Z2304,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u65 Z832 65),Z4164,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1679 65),(R u57 Z2502 57),Z3328⟩,⟨(R u117 Z1034 117),(R u117 Z1881 117),(R u100 Z2679 100),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3651,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1086 70),(R u70 Z1946 70),(R u117 Z2733 117)⟩,⟨⟨Z501,Z3862,Z501,Z501⟩,Z1350,Z2158,Z2850⟩,⟨⟨(R u70 Z674 70),Z4073,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1539 32),(R Z2376 u112 112),(R (R Z3180 u58 58) u64 64)⟩,⟨Z902,(R Z1744 u66 66),Z2583,Z3388⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3718,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u7 Z1127 7),(R u71 Z1988 71),Z2768⟩,⟨⟨Z528,Z3881,Z528,Z528⟩,(R (R Z1422 u90 90) u96 96),(R Z2196 u59 59),Z2890⟩,⟨⟨(R u71 Z714 71),Z4117,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1576,Z2395,(R (R Z3233 u59 59) u64 64)⟩,⟨Z937,(R Z1798 u67 67),(R Z2618 u59 59),Z3441⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3764,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u32 Z1168 32),(R u100 Z2043 100),Z2792⟩,⟨⟨Z590,Z4029,Z590,Z590⟩,Z1459,(R u100 Z2264 100),(R u57 Z2926 57)⟩,⟨⟨(R (R (R Z790 u72 72) u96 96) u112 112),Z4139,(R (R (R Z790 u72 72) u96 96) u112 112),(R (R (R Z790 u72 72) u96 96) u112 112)⟩,(R u1 Z1644 1),(R Z2432 u112 112),(R (R Z3313 u96 96) u112 112)⟩,⟨Z991,(R u100 Z1841 100),Z2652,Z3524⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u90 90),Z3827,(R (R Z468 u66 66) u90 90),(R (R Z468 u66 66) u90 90)⟩,(R u57 Z1232 57),(R u121 Z2100 121),(R Z2832 u53 53)⟩,⟨⟨(R Z627 u69 69),(R (R Z4049 u26 26) u90 90),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1490,Z2313,Z3097⟩,⟨Z840,Z1687,(R u121 Z2522 121),Z3337⟩,⟨Z1041,(R u117 Z1890 117),(R u100 Z2683 100),Z3610⟩⟩⟩,⟨⟨⟨⟨Z141,Z3666,Z141,Z141⟩,(R u70 Z1095 70),(R u70 Z1951 70),(R u117 Z2742 117)⟩,⟨⟨Z507,Z3867,Z507,Z507⟩,Z1360,(R Z2166 u122 122),Z2863⟩,⟨⟨Z682,Z4079,Z682,Z682⟩,(R u32 Z1544 32),(R Z2381 u112 112),Z3199⟩,⟨Z911,(R (R Z1768 u3 3) u36 36),(R Z2591 u122 122),Z3413⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3733,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),(R u71 Z1997 71),(R Z2777 u53 53)⟩,⟨⟨Z556,Z3885,Z556,Z556⟩,Z1428,(R Z2217 u123 123),Z2900⟩,⟨⟨(R u71 Z726 71),Z4122,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1582 u96 96),Z2401,Z3245⟩,⟨(R Z947 u67 67),(R u100 Z1829 100),Z2627,Z3467⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3784,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u32 Z1178 32),(R u57 Z2067 57),Z2797⟩,⟨⟨(R Z601 u5 5),Z4033,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1466,Z2276,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z800 1),Z4151,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u1 Z1655 1),(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3317⟩,⟨Z999,(R u100 Z1848 100),Z2660,Z3550⟩⟩,⟨⟨⟨Z474,Z3831,Z474,Z474⟩,(R u121 Z1257 121),(R u121 Z2107 121),(R u117 Z2836 117)⟩,⟨⟨Z633,(R (R Z4056 u26 26) u90 90),Z633,Z633⟩,(R Z1506 u26 26),(R Z2323 u125 125),(R (R Z3101 u122 122) u123 123)⟩,⟨Z858,Z1710,(R u121 Z2529 121),Z3352⟩,⟨(R Z1051 u69 69),Z1905,(R u100 Z2687 100),Z3616⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3696,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1103 70),(R u7 Z1965 7),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z516,Z3873,Z516,Z516⟩,(R Z1371 u123 123),Z2170,(R Z2881 u64 64)⟩,⟨⟨(R u7 Z694 7),Z4084,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1550,(R u48 Z2385 48),(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z921 u3 3),(R u100 Z1775 100),Z2595,Z3422⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3756,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1148 71),(R u71 Z2003 71),(R u117 Z2783 117)⟩,⟨⟨Z575,Z4017,Z575,Z575⟩,Z1445,(R Z2222 u123 123),Z2907⟩,⟨⟨(R u71 Z732 71),Z4128,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1589 32),Z2421,(R (R Z3258 u123 123) u125 125)⟩,⟨Z952,(R u100 Z1833 100),Z2643,Z3501⟩⟩,⟨⟨⟨Z421,Z3791,Z421,Z421⟩,Z1193,(R u57 Z2076 57),Z2812⟩,⟨⟨Z610,Z4039,Z610,Z610⟩,(R Z1477 u125 125),(R Z2300 u46 46),Z3052⟩,⟨⟨(R u65 Z821 65),Z4156,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1670 65),Z2488,Z3321⟩,⟨Z1003,Z1852,Z2675,Z3577⟩⟩,⟨⟨⟨Z481,Z3839,Z481,Z481⟩,(R Z1263 u90 90),Z2126,Z2840⟩,⟨⟨(R u6 Z647 6),(R (R Z4061 u26 26) u90 90),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1529 u90 90) u96 96),(R Z2328 u125 125),(R u57 Z3111 57)⟩,⟨Z878,(R u100 Z1721 100),Z2547,Z3375⟩,⟨(R u6 Z1067 6),(R u6 Z1918 6),Z2691,Z3623⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1076 6),(R u70 Z1940 70),(R u117 Z2729 117)⟩,⟨⟨(R Z495 u3 3),Z3859,(R Z495 u3 3),(R Z495 u3 3)⟩,(R (R Z1345 u28 28) u59 59),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u117 Z2846 117)⟩,⟨⟨(R u70 Z668 70),Z4068,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1536 32),Z2365,(R Z3129 u53 53)⟩,⟨(R (R Z897 u66 66) u90 90),(R u100 Z1730 100),(R Z2567 u58 58),Z3384⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3713,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1118 7),(R u7 Z1976 7),Z2765⟩,⟨⟨(R Z525 u67 67),Z3878,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1410,(R (R Z2193 u44 44) u59 59),Z2887⟩,⟨⟨(R u7 Z704 7),Z4113,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1572,(R u48 Z2390 48),Z3226⟩,⟨Z931,Z1784,Z2613,Z3434⟩⟩,⟨⟨⟨Z391,Z3761,Z391,Z391⟩,(R u71 Z1156 71),(R u48 Z2025 48),(R u117 Z2788 117)⟩,⟨⟨Z580,Z4025,Z580,Z580⟩,Z1455,(R u100 Z2258 100),(R u57 Z2923 57)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4134,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2429 u112 112),Z3292⟩,⟨Z980,(R u100 Z1838 100),Z2648,Z3512⟩⟩,⟨⟨⟨Z451,Z3824,Z451,Z451⟩,Z1216,(R u121 Z2093 121),Z2824⟩,⟨⟨Z619,Z4046,Z619,Z619⟩,(R u32 Z1483 32),Z2306,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u65 Z834 65),Z4165,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1681 65),(R u57 Z2503 57),Z3331⟩,⟨Z1035,(R u117 Z1884 117),Z2680,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3661,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1089 70),(R u70 Z1947 70),(R u117 Z2736 117)⟩,⟨⟨Z503,Z3863,Z503,Z503⟩,Z1351,Z2161,Z2857⟩,⟨⟨(R u70 Z676 70),Z4074,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1540 32),(R Z2377 u112 112),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨Z903,Z1746,Z2586,Z3390⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3719,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1129 7),(R u71 Z1991 71),Z2770⟩,⟨⟨Z529,Z3882,Z529,Z529⟩,(R (R Z1423 u90 90) u96 96),Z2203,Z2892⟩,⟨⟨(R u71 Z720 71),Z4119,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1578,Z2396,(R (R Z3234 u59 59) u64 64)⟩,⟨Z939,(R u100 Z1826 100),(R Z2619 u59 59),Z3443⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3776,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u32 Z1172 32),(R u100 Z2049 100),Z2793⟩,⟨⟨Z593,Z4030,Z593,Z593⟩,Z1460,Z2265,(R u57 Z2927 57)⟩,⟨⟨(R (R (R Z791 u72 72) u96 96) u112 112),Z4147,(R (R (R Z791 u72 72) u96 96) u112 112),(R (R (R Z791 u72 72) u96 96) u112 112)⟩,(R u1 Z1647 1),(R Z2433 u112 112),(R (R Z3314 u96 96) u112 112)⟩,⟨Z992,(R u100 Z1843 100),Z2654,Z3531⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u90 90),Z3828,(R (R Z471 u66 66) u90 90),(R (R Z471 u66 66) u90 90)⟩,(R u57 Z1234 57),(R u121 Z2102 121),(R u117 Z2833 117)⟩,⟨⟨(R Z628 u69 69),(R (R Z4052 u26 26) u90 90),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1491,Z2315,Z3098⟩,⟨Z845,Z1693,(R u121 Z2523 121),Z3339⟩,⟨(R u117 Z1043 117),(R u117 Z1892 117),Z2684,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3670,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u70 Z1097 70),Z1952,(R u117 Z2745 117)⟩,⟨⟨Z510,Z3868,Z510,Z510⟩,Z1362,(R Z2167 u122 122),Z2869⟩,⟨⟨Z686,Z4080,Z686,Z686⟩,Z1545,Z2382,Z3200⟩,⟨Z913,(R (R Z1769 u3 3) u36 36),(R Z2592 u122 122),Z3415⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3735,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z1142 71),(R u71 Z1999 71),(R u117 Z2780 117)⟩,⟨⟨Z561,Z3886,Z561,Z561⟩,Z1429,(R Z2219 u123 123),Z2902⟩,⟨⟨(R u71 Z727 71),Z4123,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1583 u96 96),Z2408,Z3246⟩,⟨(R Z949 u67 67),(R u100 Z1830 100),Z2639,Z3488⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3786,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 Z1181 32),(R u57 Z2070 57),Z2805⟩,⟨⟨(R Z602 u5 5),Z4034,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1468,(R Z2297 u46 46),(R u121 Z2943 121)⟩,⟨⟨(R u1 Z804 1),Z4152,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u1 Z1656 1),(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3318⟩,⟨Z1000,(R u100 Z1849 100),Z2662,Z3572⟩⟩,⟨⟨⟨Z477,Z3833,Z477,Z477⟩,(R u121 Z1258 121),(R u121 Z2109 121),Z2837⟩,⟨⟨(R u6 Z638 6),(R (R Z4057 u26 26) u90 90),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1516,(R Z2325 u125 125),(R (R Z3102 u122 122) u123 123)⟩,⟨(R (R Z866 u2 2) u26 26),(R (R Z1715 u2 2) u36 36),(R u121 (R u117 Z2531 117) 121),Z3353⟩,⟨Z1057,(R u6 Z1909 6),Z2688,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3707,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1105,(R u7 Z1967 7),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z519,Z3874,Z519,Z519⟩,(R Z1372 u123 123),Z2181,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z695 7),Z4086,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1552,(R u48 Z2386 48),(R (R Z3209 u122 122) u125 125)⟩,⟨Z925,(R u100 Z1777 100),Z2604,Z3425⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3757,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1150 71),(R u71 Z2004 71),(R u117 Z2784 117)⟩,⟨⟨Z576,Z4018,Z576,Z576⟩,Z1449,(R u100 Z2251 100),Z2908⟩,⟨⟨Z735,Z4129,Z735,Z735⟩,(R u32 Z1590 32),Z2422,(R (R Z3259 u123 123) u125 125)⟩,⟨Z970,(R u100 Z1834 100),(R Z2644 u123 123),Z3505⟩⟩,⟨⟨⟨Z425,Z3792,Z425,Z425⟩,Z1196,(R u57 Z2078 57),Z2813⟩,⟨⟨Z612,Z4041,Z612,Z612⟩,(R Z1478 u125 125),(R Z2301 u46 46),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4157,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1673 65),(R u57 Z2490 57),Z3323⟩,⟨Z1004,(R (R Z1875 u5 5) u53 53),(R u100 Z2676 100),Z3578⟩⟩,⟨⟨⟨Z484,Z3840,Z484,Z484⟩,Z1322,(R (R (R Z2138 u44 44) u46 46) u58 58),Z2841⟩,⟨⟨(R u6 Z650 6),(R (R Z4062 u26 26) u90 90),(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1530 u90 90) u96 96),Z2360,(R u57 Z3112 57)⟩,⟨Z884,(R u100 Z1722 100),Z2560,Z3376⟩,⟨(R u6 Z1069 6),(R u6 Z1921 6),(R u100 Z2692 100),Z3629⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3644,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1077 6),(R u70 Z1941 70),(R u117 Z2730 117)⟩,⟨⟨(R Z496 u3 3),Z3860,(R Z496 u3 3),(R Z496 u3 3)⟩,(R (R Z1346 u28 28) u59 59),Z2147,(R u117 Z2847 117)⟩,⟨⟨(R u70 Z670 70),Z4070,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1537 32),Z2372,Z3158⟩,⟨Z898,(R u100 Z1731 100),Z2570,Z3385⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3715,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1120 7),(R u7 Z1977 7),Z2766⟩,⟨⟨(R Z526 u67 67),Z3879,(R Z526 u67 67),(R Z526 u67 67)⟩,Z1411,(R (R Z2194 u44 44) u59 59),Z2888⟩,⟨⟨(R u7 Z706 7),Z4114,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1573,(R u48 Z2392 48),Z3231⟩,⟨Z933,Z1786,(R Z2615 u59 59),Z3437⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3762,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1158,(R (R Z2034 u8 8) u36 36),Z2790⟩,⟨⟨Z583,Z4026,Z583,Z583⟩,Z1456,Z2259,(R u57 Z2924 57)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4137,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2430 u112 112),Z3295⟩,⟨Z985,(R u100 Z1839 100),Z2649,Z3515⟩⟩,⟨⟨⟨Z454,Z3825,Z454,Z454⟩,(R u57 Z1229 57),(R u121 Z2096 121),(R Z2829 u53 53)⟩,⟨⟨Z622,Z4047,Z622,Z622⟩,(R u32 Z1484 32),Z2307,Z3095⟩,⟨⟨(R u65 Z835 65),Z4166,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1682 65),(R u121 Z2516 121),Z3333⟩,⟨(R u117 Z1037 117),(R u117 Z1886 117),(R u100 Z2681 100),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3663,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1091 70),(R u70 Z1949 70),(R u117 Z2738 117)⟩,⟨⟨Z504,Z3864,Z504,Z504⟩,Z1354,(R Z2164 u122 122),Z2859⟩,⟨⟨(R u70 Z677 70),Z4075,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1541 32),(R Z2378 u112 112),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨Z905,Z1760,(R Z2588 u122 122),Z3410⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3721,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1130 7),(R u71 Z1993 71),Z2771⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3883,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R (R Z1424 u90 90) u96 96),Z2209,Z2893⟩,⟨⟨(R u71 Z721 71),Z4120,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1579,Z2398,(R (R Z3236 u59 59) u64 64)⟩,⟨Z942,(R u100 Z1827 100),Z2623,Z3446⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3778,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u32 Z1174 32),(R (R Z2061 u72 72) u112 112),Z2794⟩,⟨⟨Z596,Z4031,Z596,Z596⟩,Z1462,(R u100 Z2269 100),(R u57 Z2928 57)⟩,⟨⟨Z792,Z4149,Z792,Z792⟩,(R u1 Z1650 1),(R u48 Z2444 48),(R (R Z3315 u96 96) u112 112)⟩,⟨Z994,(R u100 Z1846 100),Z2656,Z3543⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u90 90),Z3829,(R (R Z472 u66 66) u90 90),(R (R Z472 u66 66) u90 90)⟩,(R u57 Z1235 57),(R u121 Z2104 121),(R u117 Z2834 117)⟩,⟨⟨(R Z631 u69 69),(R (R Z4053 u26 26) u90 90),(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1496 32),Z2317,(R (R Z3099 u122 122) u123 123)⟩,⟨Z849,Z1698,(R u121 (R u117 Z2525 117) 121),Z3341⟩,⟨(R u117 Z1045 117),(R u117 Z1895 117),(R u100 Z2685 100),Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3689,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u70 Z1100 70),Z1958,(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z512,Z3870,Z512,Z512⟩,Z1365,(R Z2168 u122 122),Z2875⟩,⟨⟨(R u7 Z688 7),Z4081,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1547,(R u48 Z2383 48),(R (R Z3205 u122 122) u125 125)⟩,⟨Z916,(R u100 Z1773 100),(R Z2593 u122 122),Z3417⟩⟩,⟨⟨⟨Z368,Z3737,Z368,Z368⟩,(R u71 Z1144 71),(R u71 Z2000 71),(R u117 Z2781 117)⟩,⟨⟨Z567,Z4015,Z567,Z567⟩,Z1434,(R Z2220 u123 123),Z2903⟩,⟨⟨(R u71 Z729 71),Z4125,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1584 u96 96),Z2419,Z3247⟩,⟨(R Z950 u67 67),(R u100 Z1831 100),(R Z2641 u123 123),Z3491⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3787,(R u65 Z412 65),(R u65 Z412 65)⟩,(R Z1186 u8 8),(R u57 Z2072 57),Z2806⟩,⟨⟨Z607,Z4037,Z607,Z607⟩,Z1471,(R Z2298 u46 46),(R u121 Z2944 121)⟩,⟨⟨(R u1 Z806 1),Z4154,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u1 Z1659 1),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3319⟩,⟨Z1001,(R u100 Z1850 100),Z2665,Z3574⟩⟩,⟨⟨⟨Z478,Z3835,Z478,Z478⟩,(R u121 Z1260 121),Z2112,Z2838⟩,⟨⟨(R u6 Z641 6),(R (R Z4059 u26 26) u90 90),(R u6 Z641 6),(R u6 Z641 6)⟩,Z1517,(R Z2326 u125 125),(R Z3103 u123 123)⟩,⟨Z872,(R (R Z1716 u2 2) u36 36),(R u121 (R u117 Z2532 117) 121),Z3372⟩,⟨(R u6 Z1060 6),(R u6 Z1912 6),(R u100 Z2689 100),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3708,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1110,(R u7 Z1968 7),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨(R Z521 u67 67),Z3875,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1373 u123 123),Z2183,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z697 7),Z4087,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1553,(R u48 Z2387 48),(R Z3210 u122 122)⟩,⟨Z926,(R u100 Z1778 100),Z2606,Z3427⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3758,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1152 71),Z2005,(R u117 Z2785 117)⟩,⟨⟨Z577,Z4021,Z577,Z577⟩,Z1450,Z2252,Z2909⟩,⟨⟨Z739,Z4130,Z739,Z739⟩,(R u32 Z1595 32),Z2424,(R (R Z3260 u123 123) u125 125)⟩,⟨(R Z973 u28 28),(R u100 Z1835 100),(R Z2645 u123 123),Z3508⟩⟩,⟨⟨⟨Z428,Z3811,Z428,Z428⟩,(R (R Z1210 u72 72) u96 96),(R u57 Z2080 57),Z2814⟩,⟨⟨Z613,Z4042,Z613,Z613⟩,(R Z1479 u125 125),Z2302,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z826 65),Z4162,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1675 65),(R u57 Z2496 57),Z3324⟩,⟨(R (R Z1027 u5 5) u53 53),(R (R Z1876 u5 5) u53 53),Z2677,Z3579⟩⟩,⟨⟨⟨Z486,Z3841,Z486,Z486⟩,Z1336,(R (R (R Z2140 u44 44) u46 46) u58 58),(R u117 Z2843 117)⟩,⟨⟨(R Z656 u46 46),Z4063,(R Z656 u46 46),(R Z656 u46 46)⟩,(R (R Z1533 u90 90) u96 96),Z2361,(R u57 Z3117 57)⟩,⟨(R (R Z892 u66 66) u90 90),Z1724,(R Z2562 u58 58),Z3378⟩,⟨(R u6 Z1071 6),(R u6 Z1924 6),(R u100 Z2693 100),Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3645,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1079,(R u70 Z1944 70),(R u117 Z2732 117)⟩,⟨⟨(R Z500 u3 3),Z3861,(R Z500 u3 3),(R Z500 u3 3)⟩,(R (R Z1347 u28 28) u59 59),Z2156,Z2849⟩,⟨⟨(R u70 Z673 70),Z4071,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1538 32),Z2374,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨Z900,(R u100 Z1733 100),Z2579,Z3386⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3716,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1126 7),(R u7 Z1978 7),Z2767⟩,⟨⟨Z527,Z3880,Z527,Z527⟩,Z1421,(R (R Z2195 u44 44) u59 59),Z2889⟩,⟨⟨Z709,Z4116,Z709,Z709⟩,Z1575,Z2394,(R (R Z3232 u59 59) u64 64)⟩,⟨Z935,Z1789,(R Z2616 u59 59),Z3439⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3763,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1163,(R u100 Z2038 100),Z2791⟩,⟨⟨Z586,Z4028,Z586,Z586⟩,Z1457,(R u100 Z2263 100),(R u57 Z2925 57)⟩,⟨⟨(R (R (R Z789 u72 72) u96 96) u112 112),Z4138,(R (R (R Z789 u72 72) u96 96) u112 112),(R (R (R Z789 u72 72) u96 96) u112 112)⟩,Z1640,(R Z2431 u112 112),Z3301⟩,⟨Z986,(R u100 Z1840 100),Z2651,Z3522⟩⟩,⟨⟨⟨Z460,Z3826,Z460,Z460⟩,(R u57 Z1231 57),(R u121 Z2098 121),(R Z2830 u53 53)⟩,⟨⟨Z625,(R (R Z4048 u26 26) u90 90),Z625,Z625⟩,(R u32 Z1485 32),Z2311,Z3096⟩,⟨⟨(R u65 Z837 65),Z4167,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1684 65),(R u121 (R u117 Z2519 117) 121),Z3335⟩,⟨(R u117 Z1039 117),Z1889,Z2682,Z3603⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3665,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u70 Z1093 70),(R u70 Z1950 70),(R u117 Z2739 117)⟩,⟨⟨Z506,Z3866,Z506,Z506⟩,Z1356,Z2165,Z2862⟩,⟨⟨(R u70 Z679 70),Z4076,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1543 32),(R Z2379 u112 112),Z3198⟩,⟨Z907,Z1763,(R Z2589 u122 122),Z3412⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3722,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1132,(R u71 Z1994 71),(R Z2776 u53 53)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3884,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R (R Z1427 u90 90) u96 96),Z2214,Z2896⟩,⟨⟨(R u71 Z723 71),Z4121,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1581 u96 96),Z2399,(R Z3237 u59 59)⟩,⟨(R Z945 u67 67),(R u100 Z1828 100),Z2626,Z3452⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3780,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1176,Z2064,Z2796⟩,⟨⟨Z599,(R (R Z4032 u26 26) u90 90),Z599,Z599⟩,Z1465,(R Z2272 u112 112),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z795 1),Z4150,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u1 Z1653 1),(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),(R (R Z3316 u96 96) u112 112)⟩,⟨Z998,(R u100 Z1847 100),Z2658,Z3545⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u90 90),Z3830,(R (R Z473 u66 66) u90 90),(R (R Z473 u66 66) u90 90)⟩,(R u121 Z1255 121),(R u121 Z2106 121),(R u117 Z2835 117)⟩,⟨⟨(R Z632 u69 69),(R (R Z4054 u26 26) u90 90),(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1497 32),Z2320,(R (R Z3100 u122 122) u123 123)⟩,⟨Z852,Z1701,(R u121 Z2528 121),Z3351⟩,⟨(R u117 Z1048 117),(R Z1900 u69 69),Z2686,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3690,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1102 70),(R u7 Z1962 7),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z513,Z3871,Z513,Z513⟩,(R Z1370 u123 123),(R Z2169 u122 122),(R Z2880 u64 64)⟩,⟨⟨(R u7 Z691 7),Z4083,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1549,(R u48 Z2384 48),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z919 u3 3),(R u100 Z1774 100),Z2594,Z3420⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3739,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1146 71),(R u71 Z2002 71),(R u117 Z2782 117)⟩,⟨⟨Z569,(R (R Z4016 u26 26) u90 90),Z569,Z569⟩,Z1440,(R Z2221 u123 123),Z2906⟩,⟨⟨(R u71 Z730 71),Z4126,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1585 u96 96),Z2420,Z3257⟩,⟨Z951,(R u100 Z1832 100),(R Z2642 u123 123),Z3495⟩⟩,⟨⟨⟨Z417,Z3789,Z417,Z417⟩,Z1190,(R u57 Z2074 57),Z2811⟩,⟨⟨Z609,Z4038,Z609,Z609⟩,(R Z1476 u125 125),(R Z2299 u46 46),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z811 1),Z4155,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1661,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3320⟩,⟨Z1002,(R u100 Z1851 100),Z2674,Z3575⟩⟩,⟨⟨⟨Z480,Z3837,Z480,Z480⟩,(R u121 Z1261 121),Z2117,Z2839⟩,⟨⟨(R u6 Z644 6),(R (R Z4060 u26 26) u90 90),(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1528 u90 90) u96 96),(R Z2327 u125 125),(R u57 Z3106 57)⟩,⟨Z875,(R u100 Z1720 100),Z2541,Z3373⟩,⟨(R u6 Z1065 6),(R u6 Z1915 6),(R u100 Z2690 100),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3710,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1113 7),(R u7 Z1971 7),Z2753⟩,⟨⟨(R Z522 u67 67),Z3876,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1374 u123 123),Z2188,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z700 7),Z4088,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1560,(R u48 Z2388 48),Z3211⟩,⟨Z928,(R u100 Z1780 100),Z2607,Z3430⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3759,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1153 71),Z2011,(R u117 Z2786 117)⟩,⟨⟨Z578,Z4022,Z578,Z578⟩,Z1451,Z2253,Z2910⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4131,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2425,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z976 u28 28),(R u100 Z1836 100),(R Z2646 u123 123),Z3509⟩⟩,⟨⟨⟨Z434,Z3816,Z434,Z434⟩,(R (R Z1213 u72 72) u96 96),(R u57 Z2081 57),Z2815⟩,⟨⟨Z616,Z4044,Z616,Z616⟩,(R Z1480 u125 125),Z2303,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4163,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1676 65),(R u57 Z2497 57),Z3327⟩,⟨Z1032,Z1879,Z2678,Z3589⟩⟩,⟨⟨⟨Z490,Z3854,Z490,Z490⟩,Z1339,(R (R Z2141 u44 44) u58 58),(R u117 Z2844 117)⟩,⟨⟨(R u70 Z664 70),Z4066,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1534,Z2362,(R u57 Z3118 57)⟩,⟨(R (R Z895 u66 66) u90 90),Z1725,(R Z2563 u58 58),Z3380⟩,⟨(R u6 Z1073 6),(R u70 Z1935 70),Z2695,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312686 ok2312686)
