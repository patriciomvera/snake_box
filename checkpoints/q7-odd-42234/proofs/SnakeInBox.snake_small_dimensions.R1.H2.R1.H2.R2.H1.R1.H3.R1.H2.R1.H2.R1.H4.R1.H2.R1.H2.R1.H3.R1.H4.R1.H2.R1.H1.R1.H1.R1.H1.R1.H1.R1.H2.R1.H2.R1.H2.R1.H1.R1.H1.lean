import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (lf 3020251173) (lf 1663051) (lf 1071984270166999238)) (node (node (lf 954862087519248530) (lf 116560715481146) (lf 954862087519248530) (lf 954862087519248530)) (lf 1482805) (lf 5839151123) (lf 1859795)) (node (lf 10537361557) (lf 103916399648923) (lf 12765570287405265141786) (lf 3195139)) (node (lf 95119098552483) (lf 5033730115) (lf 140202699612319) (lf 3391797))) (node (node (node (lf 1679517) (lf 3219847) (lf 1679517) (lf 1679517)) (lf 15906218149) (lf 7315529805) (lf 15638257833)) (node (node (lf 18143619768341) (lf 139652204838996) (lf 18143619768341) (lf 18143619768341)) (lf 12416606359) (lf 51132995510293) (lf 140754200232120)) (node (lf 6375596059) (lf 68723570860085) (lf 9224362949183415074970) (lf 3260685)) (node (lf 56628003282983) (lf 8338874188302428700867) (lf 827491) (lf 3293509))) (node (node (node (lf 3422740499) (lf 98966247473176) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 5436465227) (lf 7315693613)) (node (node (lf 50029725442067) (lf 136354743648356) (lf 50029725442067) (lf 50029725442067)) (lf 66524279119913) (lf 1761367) (lf 1711436585126035516)) (node (lf 270361) (lf 139100905971869) (lf 68725718556749) (lf 3277079)) (node (lf 26940786663433) (lf 1026937276964839618) (lf 13134568226422340206660) (lf 3490133))) (node (node (node (lf 46731190542357) (lf 125355600674856) (lf 46731190542357) (lf 46731190542357)) (lf 1466419) (lf 14966972615) (lf 69826438291535)) (node (lf 120409073868947) (lf 1116994424494424216) (lf 136903762043093) (lf 1720444884026638398)) (node (lf 11476983971) (lf 17114325179) (lf 8523604059) (lf 3375401)) (node (lf 8560118005452542083208) (lf 1035945575865442498) (lf 1044961022799544484) (lf 3514795)))) (node (node (node (node (lf 1335443) (lf 3424627) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 12175256455500821782594) (lf 1071983720075411622)) (node (node (lf 47830836387863) (lf 126456320278586) (lf 47830836387863) (lf 47830836387863)) (lf 11363464594523139899412) (lf 14430150867) (lf 2039929)) (node (lf 12684894365) (lf 9224227824150620029098) (lf 122610379350171) (lf 3326211)) (node (lf 125905692565667) (lf 5570617411) (lf 1144036915530023070) (lf 3522869))) (node (node (node (lf 647215) (lf 3441021) (lf 647215) (lf 647215)) (lf 3288719403) (lf 14027432139) (lf 16712016041)) (node (node (lf 10330428900450345582600) (lf 1753174) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12819259543) (lf 1531274456545656852) (lf 17114833147)) (node (lf 12819112095) (lf 4094074909) (lf 6241869901) (lf 3211535)) (node (lf 11342766243) (lf 55531042086981) (lf 6913024067) (lf 3342663))) (node (node (node (lf 10403094675) (lf 119856968712216) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 5302214727) (lf 68726792429613)) (node (node (lf 50031738707987) (lf 136354877866086) (lf 50031738707987) (lf 50031738707987)) (lf 8120639513) (lf 1540282755446358038) (lf 141304224522429)) (node (lf 2617548835) (lf 1135011022429847708) (lf 139103053766869) (lf 3162395)) (node (lf 89464347826477860678582308) (lf 1468220762757849154) (lf 13134568226422339960868) (lf 3424599))) (node (node (node (lf 10182981046451145187346) (lf 138549740404776) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 3959840803) (lf 1712209) (lf 140203773452463)) (node (lf 981886983818403986) (lf 33539064487963) (lf 136903762043033) (lf 140203773386943)) (node (lf 8338730055520019054755) (lf 17114325151) (lf 6376054815) (lf 3162411)) (node (lf 3959808043) (lf 15638143175) (lf 61029942616135) (lf 3457381)))) (node (node (node (node (lf 1122313) (lf 3375481) (lf 1122313) (lf 1122313)) (lf 90673421238059478307651620) (lf 113263389532354) (lf 66527500754985)) (node (node (lf 10671562903) (lf 139650460008506) (lf 10671562903) (lf 10671562903)) (lf 103916265447573) (lf 14698602707) (lf 206716307046456)) (node (lf 14832607389) (lf 9224227823600260169882) (lf 122610245066955) (lf 3514795)) (node (lf 125906229469349) (lf 13624713411) (lf 193520355475536) (lf 3350935))) (node (node (node (lf 1695919) (lf 3359103) (lf 1695919) (lf 1695919)) (lf 3154468903) (lf 14027432133) (lf 7449894955)) (node (node (lf 101715094462601) (lf 125358956118106) (lf 101715094462601) (lf 101715094462601)) (lf 101167016493206) (lf 121510599237829) (lf 17114816699)) (node (lf 14966579355) (lf 68723570810925) (lf 68725718605909) (lf 3522835)) (node (lf 15503532199) (lf 14295802051) (lf 15504023779) (lf 3178833))) (node (node (node (lf 14161207443) (lf 136349643374616) (lf 14161207443) (lf 14161207443)) (lf 26941189365801) (lf 7449862223) (lf 138554371768492)) (node (node (lf 87421711769747) (lf 2064508) (lf 87421711769747) (lf 87421711769747)) (lf 16711622837) (lf 122609976631447) (lf 1139548160517701820)) (node (lf 2886000675) (lf 4228341791) (lf 139103053717709) (lf 3522847)) (node (lf 128105521160359) (lf 15503777987) (lf 130307497681061) (lf 3391835))) (node (node (node (lf 117108525670547) (lf 117659824472116) (lf 117108525670547) (lf 117108525670547)) (lf 12550840499) (lf 14027440332) (lf 139654017433774)) (node (lf 6241361947) (lf 11584834534455804051498) (lf 16711884953) (lf 1153061708313116862)) (node (lf 29140078338083) (lf 4228325409) (lf 69825364451407) (lf 3522861)) (node (lf 102816082665643) (lf 15638143173) (lf 13208337187768711561254) (lf 3408231)))) (node (node (node (node (lf 11275534473) (lf 3473785) (lf 11275534473) (lf 11275534473)) (lf 11879686309) (lf 5167996997) (lf 15638257893)) (node (node (lf 14429642899) (lf 126458065109076) (lf 14429642899) (lf 14429642899)) (lf 846777897163571348) (lf 14698569875) (lf 141303956054201)) (node (lf 4228128799) (lf 4094124061) (lf 9224371956933029675210) (lf 3326217)) (node (lf 1026919682362613922) (lf 14161600707) (lf 193520355377184) (lf 3522881))) (node (node (node (lf 1812111379) (lf 3473791) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 15906480325) (lf 1630363544824922154)) (node (node (lf 7969822186296669536392) (lf 138553095848026) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825639465) (lf 990910679573217428) (lf 208915598770268)) (node (lf 2214846489) (lf 139100906021045) (lf 8389369941) (lf 3277077)) (node (lf 15503581351) (lf 14295867589) (lf 15504007331) (lf 3375445))) (node (node (node (lf 1220629) (lf 102265856147496) (lf 1220629) (lf 1220629)) (lf 97318524526761) (lf 16040730831) (lf 8523735143)) (node (node (lf 120409073885339) (lf 139654889193596) (lf 120409073885339) (lf 120409073885339)) (lf 101716973658265) (lf 972895731106496662) (lf 210015244632158)) (node (lf 11208532131) (lf 69823216705583) (lf 1135028616360984732) (lf 3309861)) (node (lf 128104984289417) (lf 118211393151171) (lf 128108474179749) (lf 3375457))) (node (node (node (lf 117110136316053) (lf 1474612) (lf 117110136316053) (lf 117110136316053)) (lf 1466531) (lf 5704933443) (lf 203416228479026)) (node (lf 4093878293) (lf 11584834533905444192282) (lf 12765570287955625001034) (lf 17249059064)) (node (lf 55528894308389) (lf 1441185969377509408) (lf 122610245099727) (lf 3309873)) (node (lf 102266259734699) (lf 1044949476048404616) (lf 131407277777063) (lf 3359083))))) (node (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (lf 7315234859) (lf 6107537483) (lf 1071984270166999206)) (node (node (lf 954862087519273109) (lf 117660227125306) (lf 954862087519273109) (lf 954862087519273109)) (lf 11363464596172608782372) (lf 6107586627) (lf 1859763)) (node (lf 12684861595) (lf 103916399583387) (lf 122610379350227) (lf 3219847)) (node (lf 99517145063587) (lf 5570601027) (lf 140202699579599) (lf 3424565))) (node (node (node (lf 1679533) (lf 3375485) (lf 1679533) (lf 1679533)) (lf 15906349229) (lf 6241755205) (lf 16712016101)) (node (node (lf 84626873552489231146975240) (lf 119861129461846) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12819308711) (lf 1531274456545771588) (lf 136904768684216)) (node (lf 4228112407) (lf 68723570860077) (lf 9224371956382669815962) (lf 3293453)) (node (lf 1324083581899038754) (lf 1613893) (lf 6778806339) (lf 3342661))) (node (node (node (lf 3422773267) (lf 102264782405656) (lf 3422773267) (lf 3422773267)) (lf 12819226795) (lf 5436465223) (lf 8389501005)) (node (node (lf 50031738724379) (lf 138553766936676) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119897) (lf 52232641470535) (lf 1711436585126035516)) (node (lf 10805821596) (lf 851282596235411612) (lf 68725718556701) (lf 3326231)) (node (lf 26940786647049) (lf 1630279) (lf 13134568226422340206628) (lf 3539285))) (node (node (node (lf 46732801155093) (lf 126455112319016) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 16040714439) (lf 69826438291503)) (node (lf 837756402579759250) (lf 1531963) (lf 119311441764505) (lf 141304358887647)) (node (lf 12013854883) (lf 140200551866543) (lf 6376087583) (lf 3408169)) (node (lf 8560118009301034123400) (lf 14564253893) (lf 1062975421309026468) (lf 3375461)))) (node (node (node (node (lf 1597587) (lf 3506547) (lf 1597587) (lf 1597587)) (lf 4094009381) (lf 120410416455883) (lf 1908841)) (node (node (lf 1252017190694215698) (lf 1523770) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 11363464596172608667668) (lf 14698586323) (lf 25233924200)) (node (lf 14832378013) (lf 9224227824150620029082) (lf 121510733439131) (lf 3416479)) (node (lf 125906229436579) (lf 6644359235) (lf 1144036915261587614) (lf 3359035))) (node (node (node (lf 148439304618014) (lf 3473789) (lf 148439304618014) (lf 148439304618014)) (lf 3288719399) (lf 13758980293) (lf 1117020816129425576)) (node (node (lf 84122774184073) (lf 136353804124246) (lf 84122774184073) (lf 84122774184073)) (lf 12819161239) (lf 119311307530389) (lf 16980599003)) (node (lf 14966595743) (lf 8389107765) (lf 8389369947) (lf 3244303)) (node (lf 127004935774371) (lf 1459212463857246274) (lf 6913024035) (lf 3162443))) (node (node (node (lf 12013707411) (lf 125354526933016) (lf 12013707411) (lf 12013707411)) (lf 16040583343) (lf 7449731147) (lf 139104127590605)) (node (node (lf 10404224882845128286226) (lf 138553901154406) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279021593) (lf 1540278906820018198) (lf 1153060609606910172)) (node (lf 2885984291) (lf 1135011022027194524) (lf 121510733455517) (lf 3195163)) (node (lf 89464347826474012186542088) (lf 1468229558850871362) (lf 130307766132963) (lf 3473751))) (node (node (node (lf 99516071190675) (lf 139649252048936) (lf 99516071190675) (lf 99516071190675)) (lf 3959840787) (lf 5436465229) (lf 139654017630414)) (node (lf 1286173) (lf 34638576115755) (lf 16711885013) (lf 1153061709118554334)) (node (lf 1351717) (lf 1144019321196232862) (lf 8523604047) (lf 3195179)) (node (lf 3959775267) (lf 14564253833) (lf 61029808365639) (lf 3506533)))) (node (node (node (node (lf 17716936713) (lf 3408249) (lf 17716936713) (lf 17716936713)) (lf 11611234469) (lf 119860593524939) (lf 66527500738601)) (node (node (lf 118208171548823) (lf 117661971955796) (lf 118208171548823) (lf 118208171548823)) (lf 101716973625493) (lf 14430134467) (lf 206716307046456)) (node (lf 1302559) (lf 1548349) (lf 122610245066907) (lf 3547567)) (node (lf 125906229502117) (lf 14161584323) (lf 1585318752055590944) (lf 3408193))) (node (node (node (lf 13825851550) (lf 3383707) (lf 13825851550) (lf 13825851550)) (lf 7449468971) (lf 14832771277) (lf 1630363545496207434)) (node (node (lf 119309428007063) (lf 126458467762266) (lf 119309428007063) (lf 119309428007063)) (lf 104465954029718) (lf 121510599237781) (lf 16846119099)) (node (lf 12819095703) (lf 68723570810909) (lf 68725718605901) (lf 3178773)) (node (lf 11745419427) (lf 15369543875) (lf 15369789635) (lf 3211601))) (node (node (node (lf 12013756563) (lf 138548666662936) (lf 12013756563) (lf 12013756563)) (lf 3288719401) (lf 14027448523) (lf 130307430383788)) (node (node (lf 120407194837147) (lf 2080894) (lf 120407194837147) (lf 120407194837147)) (lf 12416524441) (lf 122609976533143) (lf 1153060608667254972)) (node (lf 3422871587) (lf 8523341883) (lf 139103053717661) (lf 3391779)) (node (lf 128105521160357) (lf 14430101703) (lf 125909316706469) (lf 3490139))) (node (node (node (lf 117110136283283) (lf 119858847760436) (lf 117110136283283) (lf 117110136283283)) (lf 12148170915) (lf 1728595) (lf 811091)) (node (lf 2214830101) (lf 11584834534455804051482) (lf 1117012018962530456) (lf 1148555359906676926)) (node (lf 55528894275619) (lf 4094107681) (lf 69825364451359) (lf 3178801)) (node (lf 102815948431523) (lf 15637979273) (lf 13208364209366475784230) (lf 3424615)))) (node (node (node (node (lf 630813) (lf 3506553) (lf 630813) (lf 630813)) (lf 12685025453) (lf 7315497035) (lf 128108608659625)) (node (node (lf 14429708439) (lf 1736788) (lf 14429708439) (lf 14429708439)) (lf 828761849185206420) (lf 8043744303020015894674) (lf 136904835801273)) (node (lf 6375612447) (lf 8389107771) (lf 8191345281055680184474) (lf 3178765)) (node (lf 1026919682631073957) (lf 15235342531) (lf 193520221159456) (lf 3547567))) (node (node (node (lf 3422724115) (lf 3506559) (lf 3422724115) (lf 3422724115)) (lf 11879702695) (lf 15906611405) (lf 1941613)) (node (node (lf 7969822190145161576584) (lf 139652607492186) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825639449) (lf 972894631594852500) (lf 208915598770236)) (node (lf 270367) (lf 139100906021037) (lf 6241820701) (lf 3326229)) (node (lf 1035923583082487970) (lf 15369609413) (lf 1035953273856082082) (lf 3391829))) (node (node (node (lf 29138736029715) (lf 116559507521576) (lf 29138736029715) (lf 29138736029715)) (lf 11879694508) (lf 13893198023) (lf 7449927727)) (node (lf 102815008776339) (lf 136901614280873) (lf 999917878962077846) (lf 210015244632126)) (node (lf 11476967587) (lf 69823216705567) (lf 1826911) (lf 3211559)) (node (lf 6789194545579406164104) (lf 127007486173379) (lf 130307497435301) (lf 3408225))) (node (node (node (lf 117110136348821) (lf 136351522422836) (lf 117110136348821) (lf 117110136348821)) (lf 1466515) (lf 5704933395) (lf 2056419)) (node (lf 6241361941) (lf 105016045559979) (lf 12765570287955625000986) (lf 17249042680)) (node (lf 55528894341157) (lf 1441184869865881632) (lf 140202699612375) (lf 3277107)) (node (lf 102266125508770) (lf 1044953874094915720) (lf 131407143526567) (lf 3391851))))) (node (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (lf 3288703013) (lf 6107553867) (lf 1044962122311188646)) (node (node (lf 1237015) (lf 119859250413626) (lf 1237015) (lf 1237015)) (lf 11363464596172608782356) (lf 6107586579) (lf 1728691)) (node (lf 14832345243) (lf 105015911276699) (lf 122610379350219) (lf 3227907)) (node (lf 125905424130211) (lf 6644342851) (lf 140202699579551) (lf 3473717))) (node (node (node (lf 13691617436) (lf 3391869) (lf 13691617436) (lf 13691617436)) (lf 8707709976289488486564) (lf 7315497029) (lf 136904835899561)) (node (node (lf 10330428900450345598996) (lf 125358687682646) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12819308695) (lf 1531274456545771540) (lf 1153058409375531192)) (node (lf 6375858207) (lf 68723570860061) (lf 1810525) (lf 3326221)) (node (lf 1324114368627277863) (lf 46734412128323) (lf 6778806307) (lf 3162439))) (node (node (node (lf 82814444134824463330082835) (lf 116558433779736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16040452267) (lf 6376005711) (lf 8389500973)) (node (node (lf 50029859659795) (lf 139653278580836) (lf 50029859659795) (lf 50029859659795)) (lf 3825541145) (lf 52232641372183) (lf 141304224653533)) (node (lf 10805821592) (lf 1135011022429913260) (lf 105181121517887267174711324) (lf 3424537)) (node (lf 57727649128485) (lf 56630687883331) (lf 13134550210374361710628) (lf 3359063))) (node (node (node (lf 46732801187861) (lf 1376296) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 16040845519) (lf 13503584176538181550126)) (node (lf 981871590655615122) (lf 34638710399027) (lf 16711885015) (lf 141304358887615)) (node (lf 15235080355) (lf 140200551866527) (lf 6376054863) (lf 3424553)) (node (lf 1400875) (lf 15637995717) (lf 1062977070777794724) (lf 3391845)))) (node (node (node (node (lf 1597603) (lf 3539315) (lf 1597603) (lf 1597603)) (lf 7315234853) (lf 120410282221763) (lf 66527500755045)) (node (node (lf 10268893331) (lf 136351925076026) (lf 10268893331) (lf 10268893331)) (lf 101716973740181) (lf 14295916739) (lf 206716307046456)) (node (lf 12684861589) (lf 9224227824150619963546) (lf 121510733373595) (lf 3449251)) (node (lf 99517413531813) (lf 6644392003) (lf 6376103969) (lf 3391803))) (node (node (node (lf 1433759) (lf 3506557) (lf 1433759) (lf 1433759)) (lf 4228259887) (lf 14832738507) (lf 7449976907)) (node (node (lf 101715094462613) (lf 138552827412566) (lf 101715094462613) (lf 101715094462613)) (lf 104465954128038) (lf 121510330785989) (lf 16980598971)) (node (lf 10671579287) (lf 8389107757) (lf 6241869853) (lf 3260687)) (node (lf 11745435815) (lf 1459221259950268482) (lf 811075) (lf 3195211))) (node (node (node (lf 14161191059) (lf 126454038577176) (lf 14161191059) (lf 14161191059)) (lf 8781505959783715651750) (lf 6375989319) (lf 139104127590573)) (node (node (lf 10404368998033204142098) (lf 139653412798566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12416622761) (lf 119311441748119) (lf 1153060609606910140)) (node (lf 3422855203) (lf 1564735) (lf 139103053766861) (lf 3244315)) (node (lf 89464347826477860678565896) (lf 13893165251) (lf 128108474425541) (lf 3490135))) (node (node (node (lf 117108257235091) (lf 102266661453876) (lf 117108257235091) (lf 117108257235091)) (lf 11289668610479358230546) (lf 184723389923404) (lf 139654017630382)) (node (lf 2214830107) (lf 34638576115739) (lf 14564368537) (lf 1153061709118554302)) (node (lf 29139809902627) (lf 4228358201) (lf 8523603999) (lf 3391789)) (node (lf 10994520702001000833058) (lf 15637995657) (lf 13208364209916567371846) (lf 3539301)))) (node (node (node (node (lf 17717067785) (lf 3424633) (lf 17717067785) (lf 17717067785)) (lf 12684992683) (lf 1679437) (lf 1621361843598295080)) (node (node (lf 14429659287) (lf 119860995244116) (lf 14429659287) (lf 14429659287)) (lf 103915996881045) (lf 14430134419) (lf 141303956185305)) (node (lf 2214846491) (lf 4094124085) (lf 122610245001371) (lf 3383707)) (node (lf 810742502202319010) (lf 15235326147) (lf 193520355475488) (lf 3440961))) (node (node (node (lf 1204243) (lf 3408255) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 15906513101) (lf 1630363545496207402)) (node (node (lf 101715094446217) (lf 1785946) (lf 101715094446217) (lf 101715094446217)) (lf 104465551376534) (lf 121510330671253) (lf 1144052860663316666)) (node (lf 14966579351) (lf 103916399665325) (lf 68725718605853) (lf 3195157)) (node (lf 127005338427555) (lf 125907840311491) (lf 15369789603) (lf 3342673))) (node (node (node (lf 14161240211) (lf 139648178307096) (lf 14161240211) (lf 14161240211)) (lf 3288703017) (lf 14027448519) (lf 138554371571884)) (node (node (lf 102814874558611) (lf 138555109113976) (lf 102814874558611) (lf 102814874558611)) (lf 16711622825) (lf 999917878962176198) (lf 2089087)) (node (lf 6644129827) (lf 8523341871) (lf 995415378645057692) (lf 3457315)) (node (lf 101716705222793) (lf 15503843527) (lf 130307766132933) (lf 3178845))) (node (node (node (lf 99516339658901) (lf 125356405981236) (lf 99516339658901) (lf 99516339658901)) (lf 12148170899) (lf 5839167571) (lf 811059)) (node (lf 4093911069) (lf 11584834534455803985946) (lf 1794139) (lf 141304359002361)) (node (lf 29140078370853) (lf 1441185969646010416) (lf 69825364418639) (lf 3244337)) (node (lf 102816082649251) (lf 1044953874766020804) (lf 128108608643239) (lf 3457383)))) (node (node (node (node (lf 147339658756124) (lf 3539321) (lf 147339658756124) (lf 147339658756124)) (lf 15906250925) (lf 5436448837) (lf 16712016103)) (node (node (lf 963857191877664914) (lf 136353669906516) (lf 963857191877664914) (lf 963857191877664914)) (lf 846776247694688404) (lf 1744981) (lf 140754200363224)) (node (lf 2080595991) (lf 33539064504365) (lf 9224371956933029675162) (lf 3195149)) (node (lf 1368103) (lf 14161633475) (lf 1859683) (lf 3178821))) (node (node (node (lf 5570207763) (lf 3539327) (lf 5570207763) (lf 5570207763)) (lf 12819243183) (lf 8707854109071898132676) (lf 8389501029)) (node (node (lf 7969822190145161560200) (lf 126459138850916) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8120639541) (lf 990909030104334484) (lf 208915598639164)) (node (lf 2214830105) (lf 139100906021021) (lf 8389369933) (lf 3162391)) (node (lf 1384489) (lf 15369674949) (lf 1876069) (lf 3424597))) (node (node (node (lf 46732801122323) (lf 117659019165736) (lf 46732801122323) (lf 46732801122323)) (lf 11879694504) (lf 14966972619) (lf 8523735119)) (node (lf 120407194820755) (lf 136901614280857) (lf 999917328870719638) (lf 210015244501054)) (node (lf 12013838499) (lf 12819325103) (lf 6376087639) (lf 3227943)) (node (lf 8560118009301034123428) (lf 127008023044291) (lf 1062977070778040516) (lf 3440993))) (node (node (node (lf 810733705035423890) (lf 138550545711156) (lf 810733705035423890) (lf 810733705035423890)) (lf 12550824099) (lf 6107619411) (lf 2056403)) (node (lf 6241624093) (lf 105016045559963) (lf 12765570287955624935450) (lf 3162371)) (node (lf 10773132750418941878306) (lf 1597507) (lf 122610245099679) (lf 3309875)) (node (lf 102266259726498) (lf 1044953874766020744) (lf 127008828350631) (lf 3457387))))) (node (node (node (node (node (lf 141841429446674) (lf 3391859) (lf 141841429446674) (lf 141841429446674)) (lf 4094042157) (lf 6107521091) (lf 1071984270166769830)) (node (node (lf 47830433718291) (lf 125356808634426) (lf 47830433718291) (lf 47830433718291)) (lf 11363446580124630417428) (lf 102157552558725185994768402) (lf 137454121795762)) (node (lf 10805813397) (lf 105015911211163) (lf 138003676373211) (lf 3260675)) (node (lf 99517413499043) (lf 5033746499) (lf 1004422578034032798) (lf 3506485))) (node (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (lf 1433647) (lf 7315628109) (lf 15638241449)) (node (node (lf 10330428900450345598984) (lf 126458199326806) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12416508055) (lf 1531270608053633044) (lf 1153058409375531192)) (node (lf 86441664369572614550798358) (lf 4094074925) (lf 6241869909) (lf 3162383)) (node (lf 96218610196643) (lf 55531042021443) (lf 843875) (lf 3227975))) (node (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 7449747535) (lf 68726792429645)) (node (node (lf 50031738740763) (lf 1884262) (lf 50031738740763) (lf 50031738740763)) (lf 8120639529) (lf 1540282755446358086) (lf 141304224653501)) (node (lf 1335331) (lf 1135011022429913244) (lf 121510733455565) (lf 3490073)) (node (lf 57727112224777) (lf 56630687948871) (lf 13134568224772871192612) (lf 3408215))) (node (node (node (lf 10182836931263069331474) (lf 136350717116456) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3557187603) (lf 8781650092566125297862) (lf 140203773452495)) (node (lf 981886983952629915) (lf 34638710399019) (lf 14564384921) (lf 141304358756543)) (node (lf 15235113123) (lf 17114325167) (lf 8523604055) (lf 3457321)) (node (lf 3959791659) (lf 13356277897) (lf 1892455) (lf 3424613)))) (node (node (node (node (lf 13020446866) (lf 3252619) (lf 13020446866) (lf 13020446866)) (lf 7315365933) (lf 120410416439491) (lf 57731273498665)) (node (node (lf 118207768879251) (lf 138550948364346) (lf 118207768879251) (lf 118207768879251)) (lf 103916265447589) (lf 14295916691) (lf 25233924152)) (node (lf 14832345237) (lf 9224218816401005428890) (lf 138003542139035) (lf 3482023)) (node (lf 125905692598437) (lf 13356277955) (lf 6376005665) (lf 3440955))) (node (node (node (lf 1695903) (lf 3539325) (lf 1695903) (lf 1695903)) (lf 7449485359) (lf 15906480331) (lf 7315677259)) (node (node (lf 119307280507029) (lf 139652339056726) (lf 119307280507029) (lf 119307280507029)) (lf 104465954128022) (lf 121510330785941) (lf 17114816731)) (node (lf 12819095707) (lf 8389107741) (lf 51133398294605) (lf 3293455)) (node (lf 127005338443943) (lf 13758931139) (lf 811043) (lf 3342667))) (node (node (node (lf 10403111059) (lf 1245208) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 7449731143) (lf 138554371768524)) (node (node (lf 10404369013426501156891) (lf 2031736) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12416622745) (lf 122610110881943) (lf 1153060609606779068)) (node (lf 6644080675) (lf 4228341807) (lf 139103053766813) (lf 3277083)) (node (lf 92919941079177) (lf 14430036163) (lf 128108474425509) (lf 3359067))) (node (node (node (lf 99516339626131) (lf 116560312827956) (lf 99516339626131) (lf 99516339626131)) (lf 1482931) (lf 14027448525) (lf 131407076245678)) (node (lf 1946378261) (lf 32439015923739) (lf 136903762026649) (lf 1153061709118423230)) (node (lf 55528088969251) (lf 4228358177) (lf 69825364451415) (lf 3457325)) (node (lf 96218878664867) (lf 15638077637) (lf 13208364209916567371814) (lf 3359079)))) (node (node (node (node (lf 11342651529) (lf 3449251) (lf 11342651529) (lf 11342651529)) (lf 15906218155) (lf 5436448843) (lf 136904835916005)) (node (node (lf 10671546515) (lf 125358553464916) (lf 10671546515) (lf 10671546515)) (lf 846777897163571364) (lf 14698569923) (lf 141303956185273)) (node (lf 2214846487) (lf 4094124077) (lf 120410684874907) (lf 3211529)) (node (lf 1026915284316102818) (lf 13624729795) (lf 1585318752055590944) (lf 3506497))) (node (node (node (lf 1543675923) (lf 3441023) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 14832738501) (lf 1630362445313294378)) (node (node (lf 7969714099905612644488) (lf 136354072559706) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1515577) (lf 990910679573217476) (lf 2072701)) (node (lf 14966841503) (lf 103916399665309) (lf 6241820749) (lf 3227925)) (node (lf 15503515811) (lf 125908377182403) (lf 15504007363) (lf 3162451))) (node (node (node (lf 7748434236364146507923) (lf 98967321215016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1369121227842879528) (lf 14966989007) (lf 1957999)) (node (node (lf 120407060603027) (lf 139654620758136) (lf 120407060603027) (lf 120407060603027)) (lf 16711622809) (lf 999917878962176150) (lf 69826438225983)) (node (lf 87650737709102135901454371) (lf 8523341855) (lf 1135028616763637916) (lf 3227941)) (node (lf 128105521225897) (lf 15503909063) (lf 130307766132901) (lf 3318163))) (node (node (node (lf 117108525703317) (lf 126455917625396) (lf 117108525703317) (lf 117108525703317)) (lf 1532083) (lf 6107603027) (lf 679987)) (node (lf 6241394717) (lf 11584825526706189451290) (lf 52233044189259) (lf 17249059068)) (node (lf 55528357437477) (lf 1441185969646010400) (lf 69825364418591) (lf 3260721)) (node (lf 95669055742114) (lf 972891882010476680) (lf 131407277777095) (lf 3309929)))) (node (node (node (node (lf 1417373) (lf 3187075) (lf 1417373) (lf 1417373)) (lf 12684992677) (lf 6241787981) (lf 136904835915945)) (node (node (lf 1253401) (lf 138552693194836) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 46734814781461) (lf 140754200363192)) (node (lf 4228112411) (lf 33539064504349) (lf 9224371956933029609626) (lf 3244301)) (node (lf 56627600613411) (lf 15235375299) (lf 6913040483) (lf 3227973))) (node (node (node (lf 1812127763) (lf 92369177608216) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 1695823) (lf 7315693645)) (node (node (lf 1269787) (lf 1867876) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 990910679573102740) (lf 1711436585126035516)) (node (lf 270365) (lf 139100905971885) (lf 8389369885) (lf 3211543)) (node (lf 26940786663461) (lf 125908377247941) (lf 59930162520101) (lf 3473749))) (node (node (node (lf 29139004497941) (lf 119858042454056) (lf 29139004497941) (lf 29139004497941)) (lf 11879678120) (lf 16040714443) (lf 8523735087)) (node (lf 120409073901723) (lf 136901614182553) (lf 14564384981) (lf 1720444884026638398)) (node (lf 15235063971) (lf 12819325087) (lf 6376087631) (lf 3309863)) (node (lf 8560081976655523119240) (lf 127008023109831) (lf 1062977070778040484) (lf 3490145))) (node (node (node (lf 954848893111279762) (lf 139650057355316) (lf 954848893111279762) (lf 954848893111279762)) (lf 12550824083) (lf 5839151171) (lf 2056371)) (node (lf 10805813403) (lf 138001528627387) (lf 12765561280206010400794) (lf 3187075)) (node (lf 10773348923201055662114) (lf 4765294659) (lf 140202699612367) (lf 3375413)) (node (lf 1417261) (lf 1044953874766004360) (lf 131407143297191) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b2e2ca86bd159325f43ed4ac785ae02ea562c27706112aee02c8aba958701cc14e4ac1812a25e255fc36f0b292af61e183fc95770e8c25d4ab9953e1a1a55bc17912552ad60bc85c4956713a44f74ab184ee0c2a557c63b0b812ab61eb861d09ca0ff2555c063050d2aa641b8aa7902e1fca552c61d0d39259e4b384a49547025405d4aa184de0c2a402c31505e51c5638a88050cf12a7e004800b0b75280e3e38827100d1eee50187ba953b0e6c1ca83f8902b0b240a0868f0b2a1c36386881495370d3436e4a9986261af254bc7d90b292a560318a810e171eec3858a938fb62a460a08594920711d44814a8f8f8a204205bc0b7054a02f2546c2d70d412a2e23a84a29513057c3434a878932038a542c2d505612a0e16d869e950311d4252413982721662502ca050b8529fe34989110b8529f633d8a7b836e182253cc1b70c0929de30583f894eb0b243474a738822148a538c35312e129be1a98a6d82820dda535c96905151e662dd86868e271c4c3cc4a698cb217b2533c5670db11b0623a8539094a27143604a658d621bb2475c8eb0fcd293e1688a4e94c718343454a618cb217ba52fc6130d1529760db816894b711fc37e4a598282029252bc63d14ab14e435c4a5384de0a72528c2b70d25293e1378296949b168431f83a90b81292e31e86ba94931bd43654a47800e1d6c380c8210e0129160a0837a91fb23f40154a438786132a520c20b040a0dea20dc6390c6a106c204405f80be0a124c6c063131928fe32b8a3d833a17ba51dc2bd1473098c18a8282946f18843004a3583620ad238dc71b003928ce19582bd14631af4517c97f0d1d23b64768814945b11d4515c06309491bfe161868e8dfb1bfc37e4a298c7a1ae2513c82d0e221292512c32b0d79288e03182849443079c0f584fb09f2030c0648a1f880e100c47d47ab903e1eaa1a3c39108560f021a2c347003e0d1250ec159054e0a6a50dc48b0a3928660d881e2942f10d421885dc942b06d43024a13886e0f02508c5b10bc1283e24885230a321374027854f01c524062a78900941b0f543004a0b8d0212ea4bcc4e312f128261d985e0940f0af43474a0592221a2a501c70b0fb61652500c8130d1527fe0d482b093fb20dc4fdc9a50d1527e6137829a93ef18ec2ee49f58aba16524f9c95d102527c600b80b893df0b7435049ed89e20adc35049eb856e1a7a4f4c94f1045279e16b89e293cb188c351493d927a131a3e4c8170f911f1641987c493c713c435049e185ba111e27886a2888b111422349df86420bca4eec7bb104e1f6a4edc2d10d452766070831093af198436c4765902e1d924eac94f0fc5274e09b89d1848e0daa4e7c2d5139b18a435149cb938e1af24e4c3bd0bb9271e4758782938b23ac3de49c38b3e17b24e0c59f0be126fe2d385ee937b1ca432f802a933b09dc1b0899c9377159c36e49b98b0626de33386ea936b0f5c3004961836225824d9c94f0fb126c61238032935f13944d6470d8e1a1f724d6c2d10d4126ae3c08792888f111c36c4781904e1e023f2c8270fc91d1e3f08746935324ec36d45f38cb217ca4d3c3b9096d269638688148e93207c3a449a3902a205c3ca49a187ae13624cfc5250a392676358830a9337197436d499980560334394874b90421d2a418c8310efd264e2b38992932f159c4cac6590db1264e34789510db92646263844f0db120c638a88310db9263e19c830a931b11d4253498b84de0b44157476786361af2387c70f0ecd262633c877f106620124c3c6230d392616326802492d718a44b5498388b610424c0c6930d7a25fe409897d904e20924bdc4e10d451d860e58761106125e624484d892ef18a44ad49758d5614724b9c62912b125c62b086dc92df0f4447b496d8c521a7a3c4c7130f1125ae27286a492cf259c3dd49698f02259e385896590261a3a4b1c813104e1e04143496184de0b3415847118e221f023f4c7e910061efa4afc7e10f0d257641387ba92b71394351495985b61a8a4abc5c512ab24143c24953832207724a8c811129f20cc418494d8fde20424a5c57b09b9252629586bc928f20c438a88110d1d1d76407875c928b0bc43c5c7150f15250e1eb8936928313ac34e493f878e131c22885ec927b1f2449dc817106d1e9e40787a69273196436d49378912137c26c49358d22243e4878780926709bc16882b092630f5c30e84e50c0a1a0426c492f84c60c8414147ef90661fba496c437004924ae2cf85c2923310b448c49298912138426b492188c62482493c66908c600ca492c1ab0c3e1812491c5a10c7a18ca3fcc82310661fe2490c24b0065247e2d08638923b10bc10b8024923707d4188476190661d8248cc42f0d95245e34283010a3924560f8830c922716d434349118fca243e41388128feb200c3fa48f191e2001a486c0590949242e1b285850de52426088830a920f038428e49058e1e1fa2481c4c9094a1f1438a87b89203153401248ff8dea1bba47ec7290e070074381871c8dfb1bf400348fb800e007437e881f0e3523e6393881f0f6123de34188e691eb0cac35d48f387ae13521e6c3cd081e0e82478c02b0e02208439448ef8e5200aa476c6b911d71c3441448e9812a1362473c1b10c0923961de85e091c7060c14d48e180f212ea46fc1910bc123761de84b691b7233c45f860d118d) (ReplayFast.packedGroup 6 0x1f0e23b852717ca1f1c3ed84c70b220ae4221817908ee2f9c2d185a517d21ee43e1876f0f1213ec27c8b210186032420b8bd297d316942d1859f150201745ef4be788ee098c33cc6790f121f5a5f2c47704c62f8e2d0877c97c311245efc3cb000e1ea25eec26312ba1e043be82871642168c2d2806500ba0c7437e871b17b714dc1d484a297b3169c3be4bd790e615744384bd5912a15744494bd3863a23ea5e8c5a10e2920c61a988310fad2f3e3a588ee979b11f42644bcb858e0af442b4bc990222f1e4a78bc586a61b723ebc3150fad2f0e5e185610ace228a5e1c8af0aba22ea5e0c52b116d2efe2c18bbd8b0a00ca5ddc45708c20ff25dcc00f07361362522ca45107d2ede29588ba976b0efc2f14bb3848a09240b44bb1836a18225d7ca4b11812eb6309870c975705042cb4a618b4e29825d2cba5175318f44624ba78262038a5d2cb9d11892e8e2d0863d0b812e864628b9f8636292a5cec5a10b812e6e31e88be973300b42c54b9784e61a1a5cac13501392ca61d883f695b716dc300498f84e61a1c0af829690670a6414f8273032d203e54888428f9b1f3440786b8904f20842ab84b6904312ec08784b6903f09d42478686902f0264157480f8d760c8429588729007002413a8802901b180c1f486088f9f056c3e7480b85ae2102404c179125d201e16b884a900701cc400c29b0532087c0cb47cd8f9a1ae23f0c4eb15f91f5e13182b902f20a0a3e9c4eb13c91f460a082c506f51f3e10981948f9b14ac44247b782ee24aa3d6c60f16511e6e3598ada8f231ab44c7401d8f220072003c791000d1d0e3c887428e331e4438c473b8f221cea015c7d700551c8640087208e132004384470790021c1a3bbc8010eed1c1640787048eaf203c3ab4737901e1cda3c6c8210f591dae410876a8e6b208439a4487903e121a3b4c81f0ed11cf640f873c8ea3205c3a8477d904e201a396c8270e591c9641387248ef7209c3e84771904e1e323b7c8330f9d08463cd8210824f1e6c09340458f3601123b6c7e10fa51d563f087cc8e5f200c39741579006055a33cc80d0cf11d4e40586788ea3202433c44878f6e121a136c77b04d91cc63be826c84231dc4108472f8ede0842396c76d0421055e3aa81568e4b1d4c0ab41278ea2049a022c731008900ae397802a8e431cb4015401d8e4a007238fc71f00391c26390801c800f1c2400347078e0e001a382c705000d283e3558a0e97271aa43434ab980a62ae2584c49916112b6e24c8ada943b09e450e45f38b4e17ca352c2df0d492d1630c8b44969f09e45a74b6185be2d824c7c271131d2ade3078ab6942b16e450a49258b72249248bc67f122d2e46311895a92171ac44854b2788562c9a5c7c6250d452e360c1818d03ed2e2e13b8b509713050415d8376970f04442ac8b8580460d2a5c1c3df0c112e0623186708ffb200c3fe47fb928e299a3c1c8170f051ca631a88130e3b209c3fd433186661974015872910421c7419886450c8600725bfc3b307412df61dd85e496f71a3c412c82510252de6098830a8e4f1c9c0154b77842e07da5bac4690b310cce29f83330d790cc635d86b906660cc429e801c96e715b436e4b7181f60a12391c01d0fae1c8a5b7c56f08fa131a5b6c52b11291c0638080068f431f5c3d04b6b91321964450479f901e1e7a352c62909e21a925b4c049020202025b3c24103ed2d9610981f696c7058c0b0830896c3005c27880ba96bf14ac35c4825904e209435d4b5d84260c225adc561132923e623688f900552c062b08b0096b30f3c26a4b578af61bca5aac4910d0d2d4e23e88948ca30eec2ee464f8c9e008c3284ab980aa2ae23d2c81f0f492d460d882ac8fe7205c3f985ee969f06dc15a4b4d8042007c3294b4b891615243678a1b169314641118b47820624640124b458b622d0e1ea8604968304cc09b892881eb20a43ee853f0d7a03d42ca4a798b7229e2588c67516221b6a4d4c9a90fe52cfe12281f6967b154c2a88024967715942cc8443098d2ce6010802306852cde09b836a966b0a6c14b8b33821a01fa598c6af0d662242403c8070cf12cbe0c285de965b0da43774b2b8912138425c4b2982f22ca455b439d8a3a147c1ce84108e4f207c3934b2992aa0a0a593c3910821280e33c8a03098d2c9637d86ea964700ac045872d10021d02590c26305052c7e25187e90b892c7637a8af0963709dc15a47bd902e1ef258cc6b315c12c5e47585c28fcf205c3f34b158f9a1f8441d86d88e8b205c3a24b11962220e255ac59f0c1e2ad257cc4df15f12c4e039829896231fd42f64b0f84f6038a586c5b1161709bc3434b098016013c5394b078bda0f0c575495192a21b62582caf30db92c0e2b08659160327f436c493b8cf21b6449d880895ff2aa436c4afd8c3a1a8a57dc97f0d192be624488f295ef16c43004af58b9e1a1a579c9510d192bc635486ea95df1a2c4f984a295db18642ee4aeb891213524afc5b10322186c2f047c18f82257c1424ae986a61b6a24dc009001a126a573c5a10b851cae395802a95cb23b434549b393661652386c1410b2a1c3434947df8fc21f7a571c55d10292b8613b86868ff31fe431a4adf83ee0c3256ec3d107412b6e00580e114e52b6627586a095af149435e4ad586421af2569c9e90d792b4635c8acf93d21b62566c6f70d41)) (q (ReplayFast.packedGroup 6 0x1f143b78715098e132427c85ad0b5e021c5f0472f97861cec449885d114621c423b82630a4e188c49d88a7178a20dc41a88390f7a1d443bd84a5094616b42d78a2109f2019402e83a30dfa100c3178a110e3605ac18e82550e5d1cee2de8bc30c461d54437887308ea149c5e28837106a20ec3de87c90ef61f7c25284a3098e132427c84fb0b2a00dc1bf8403018602841d680670e761e8a3aacbc30eaa098c44a8475127622cc34f82b705ae21240318bc5106e1ef43c184a7050e0e8c0b58a108eab098c5e1847d12761d52407c1110aa91d565e187550b7a301434f82b708fa098c26384c90786264c32b86d9106e20f43c187510e260e2c1a9831506ee2c841428b890276053c01b880e980b11f45e2893d04c622642938bc5106e20ec3de87510fbe1e9220ec2ed17fa1072601c9bb17123006389883c97fb188c4a04bf984a623f25fac837106a20f43c187710e262fc614282f317120ddc0768039022a2f7e06680690e6e1d3249dc5a70cb224ea57bc8350db1264e2d886170c011076176841d10fe21ec4388bcb06a6264a20ecbc3083a235c45788bb08fa098c43582c10d1e204c3be88110f8a131c1c5859d0b4e16bc57b88cd0786180430282490ce210fc22f85e917be00d45f4c1b7001d2bde2d38619119910764548865178610745e28837134a2fa4339859d0b4e16b42d788c9106e1f2426386190786232453c83c31192181430082490ce210fc22f85e9001e00d45ef45e9891a0edc1d0441d84c61074433885f08fa280c3be83c3102620d434586d90c1617a432b8af710c51076131841d0efa2fb623e88b4883b204c5f488ce85db2f0c171841d05da21d44628bed11822f1441e871306a60c545c4884b09de201c3504bed90c2202e5e48be885db0b8c20e880b17860bb445588af10ba21c4160861317d205e4131881310221f943c0894f05061b7436c831f063a0d6c1ac85a10cba22162e188ef0c7e1c0a176cbc3110a21fc42b887b10e6184c23e85a10d162c0440988110ef61df43e2894f04d209ac26384c90dba113c091835905da1cac28083870e0922165e182630b42221445d885f116e05e4160861317d2204c40887e50f02253c2e182830dba1b6432e863f0c820c7c1ad835911f92216131847d0e2a204444288d717d221aa442c26308fa22125f4c2c10d1d202e5e18bf9101622ec42f883110e5202e405834d08fa2fa443f88571376168441b8835107220ec3e487510ef61f7c263826904d62fb43828bf509f2164427d841701862fc25facbed0e0a14b42948bf197d61c7a5f6c3c50cf221da5f5c177062e09540f38bf097d30d3423e82630b421c543be877f106a1b743eb886a97a313bc546480b88fa2f4443f88570b420d4c4dd8837107620f43e487510fbe1c4c2648261010a0abc15b880b011205042cc8b3b06ee0de418b82530e4e165420f80fd0e352f5606488fa97a311f41318bed10d61684442c77d17d1203e380873f011519e62758aa4883b10744408859110e21b444288830a4e11dc2ae8679111a0b04309868f15de204c40883a712ba1f14252806500ba1d4e3bd84fb17ea13e233cc881110a11dc293867912ba129403189e7108519e644288830aba220429387db13ce203a20ec41d17aa1d4c33c8bd717a2228c23a8c0097a311dc2ae88ab17fa21723a9c8a50aba22c233ccbd704c619e4451847717a119e613184750aba19e442f441d883a1d4c44b88c110c221d445288b117bb0b0413184750a4e1a3c4098811103625743be87c50f871f7c26387a58f4a16423a9c7c310b62254449886f113a11f43a947c38f8622ac42e88a310e20b040bc847717b91f0e23a87c310ae21ec43986130d16204c408881b12ba1f143ef84c717d613223e1c4750f86300642f88b717fb05e41608bdd8d1e2f7440947c384c611d43e188670b421c545f1c811140d1d4e16082630d1e2f8c409441d8ea6225c43a88a51162149c1318475083a25743bd877d094a128c27c838d00ba10645fe4bff8b4e22f25fec5af0e7b0eb400387a2883b11d413185270f8e1f6c26384c90b22165408b8bfd0e2a1ee425284a300c601741bf841d075a1e7439e808a97fb149c2c887a50f721dbc27d84f90192169c1c585af17c11e961c58443094a128c02e841d0f491d4e3a9885b112a224c4378bed88fa2ff23a9c753114621c423b826317a3149c54b8bd10f712a5e252806313ce211a3a9c4750ea6217c5fe88728ea711d42938bff10ae16843a9895d0ef61df425284a309f613e4134826b07520e9c06186fd17da1ccc26380670f8a050454b47538a4e11d43e387db098e13242c885950886045c60087b90f7e1c443b784fb09f2030c0648387082e1d4c13482e905de1c0438288ef0e3e09440bb8bf098031294050884109e2202c3504bff8a4e11d413187c30b421d4c3888475094a018c4f3883e97fb098c33cc5a10cf12fae3bd8527094a13e4251859501e600dc1c3841917da2fac42b8bfb84c61df25fcc8af10ba20c44384bf7979e032a5fac4c709922fac08e877d01960994382874c97e7045c01f80ed01952fc6320872e97df0b5c34f4bed8fca2fac3be82690e0a2f8438f860f0c821eda5f5c59f0b4a2f823d2c3ad0f3a1e9437e85ab07951d563aa883b17892fa641a8bc497cf09e40dd4be58efa20d25e9c63b0d95) (ReplayFast.packedGroup 6 0x182c4f584f5005320dc3c18b4b107a1c4c41a877104c60d4c18a822906ea0bcc1428029007203343a7877704ad2c1623a875093c72c1415b82bb13c620fa582c6d9106e1e0c5a58b0514712d2e131831f00ca0a12582c8350ee220dc3c187e704c613d41a98315050a0bcc178805d029603343a6874f0eae1c24526817e845320f438988350ee220dc3c1826306a60c5417982f1050a0dd401c80cd04522f3a55dc1bf160a2aec5a588d897bf0a1407782f29697235443484f516952f761de84bc96970b0444f835317e226ec36d86dd115a11442ad856d17be1a343088af911952aee17186ab1696228424585490d9e1b2c5a4822315760d0a5a5cb4b17ba2272442c5a10cbe22125eec85b05822f742b6856b0d1e2f7e409881d0f021dc4389826306a60c545ef4b4b97ea0ae435585490d96301c5e2855b1695303659384bc926b05e430989351641301e27a8bf097eb219c603854909162d242ad8bc4960b06fc58288d097e320f438988350ee220dc3c1826306a60c545f84b05960a226a4ccc23313312f7e14282f306ea2e241bb803901da094c03487370e552d2635586cf0d962d2428e4bdd84c613d41a9831505722fd436e4bc980722f7a582c2e311612aee081810d0a4212f4522c45d164d22c635585490d9e1b2c111848b1696202c0868025123214840248ba69017122c2a4872589d612e20dfc1bf10f10bb641b8bc4837f234c0abc26302ae0bb439281bf0582202c2b0856d0ad622543478813102225743c0894f116223bc3958a450efa2aec58184a3094a0e1402e8705029e28ea581c53b0a6e1c0a55dc2c1151b098c5ee4a45912a11e423d870502da28ea24fc2870ce6127c2e2480b90161c920dfc1bf144309445e248b186b2217e32f86da871b23bc01f870084a3158445a421189d22a320e2c4e50d4106fe41a877b106e098c0df889d116e11dc29385610ea213ec27c80c30192031c1c688350ef620f451085af0806101431787010dfa1c6c477831d02ea094410841bf837e15840e241bf837e071644a81c5116220c627289868eb711e423d86fc838b098c2d08179106e20d43be84e50f061f9c34e86a10c160adc2e2849f050d06fe418883d0e2620d43bd8771106e2a9c3c1826306a60c5415c8b8905e20dd459081c5037e29843ad84e9108a11dc2938a208eb71a7435088070c2e231a392c85f0ac2216c293847704c62f14243c837106a1d443b8877b181216bc51084fb09f2030c06480c708061014382871f0e560c741ac82f082af055c43c422b890a1c120d2c353058e2c120abc8d302ae0bb4243886110be06943058c0f10ce183443184df179106962b081a510ce1384350822b154a218a115c2b709c2168413184890cb224ec36c8485090620dc41a883d154e2aec3898a6102e61c043ad82b703460b5c1158315148906965818b010d16303432f875d034a204c2d082630efa3024242870502e607ac3924c0d8ac22c04345865f0cba2044395894f06b61b72243c8d302ae0bb41318489090e30342ad8561116222dc2d0817909c2303c26a86a10c160f0c15b8abb0fe229a457c88b2981f138434e4c0d906222fa583c6fd0f3a0eaa243c263093a13041608b070ac222c42d081790c261a3440987e50f021df42e185c505060a1c01e863f0c820e0c18f84870e352c1e26f8b070c16184c30888bd17932be44a18c0d026a16dc2dc8589001e2eec0478018960f0b045e4868c95771f943c085c515760a1a3e1c48909c61d5604a84d682af1d542ad87c305da055c2b0885f10e622dc1608af909be22cc30888bb8cb2169c34688190fea2c1a0abc7550ab61f0c17688d710d622ec43f82c10abe158c57c88cd0c221a344098157103130262d684830ef9055e3fa82630b4e1df4242848312a217bc32d872b0e0a07ac0b6815692a306840cf88f08eab1f0c17684890eaa235c435887f0582098c4a888cd0c221a344098781077a137c25d8059062a0a124a8c5b10c323032472c9510d191d563e188e50ea9301e41b89a5181123964728995106e20f43c18aa7134a1c4c604886706a60c5460382b906ea07145904c0997961a3a603c31506a6219c15c8375164206fc53048e5980e0d4c36e8837107a1e0c4d28713181216c44678a3b02d62392604c3151192218c60482bd147607141ba4c0d95f2250c4da8465026a1622605c5e10bba08840ca4c078c16301c41b89a50c323026464886305821a32603c6190e5d301604a82ae97bb0c7441cc17505051f0e17687a589c2261a397c6d9083b196446342ed85da1074397473b88ea20dc41d87bd0f921f0c3a8472f8b7a2f0c397873b11ae21ac45788a111762f7443f473b8e5e2f0c39d88ab10ba202c438473b8e5e2f0c39d875590ae21ec5e28837134a0b1c347473b97861cbc3d2873b04c6225442f88b708ea0b0449d868f116620442d887c5129e131c36c83c30cae180239dc2630b7a2f1423e883710761ef43e489a50ea21f7c26387550d1e0b0439d885a8f4b21e445a82630c1616f45e2847d106e20ec3de87c9134a1d443ef84c70d161d5644e873b8a4e1e92397cbc30e5e22bc45088bb10fe149c23a82630c461cec2d38a030efa1c541e187c70fb61ee426485910b2a1294251846901420e8c1fa84f110a91cee13188af114211d4293869f05ae21540318a810f72))) (q (q (ReplayFast.packedGroup 6 0x2f1c41149e98a722db23c2c3bd14210a2624484ba840314ac2b08ad513d21b7208ac289022a21ac450820105f30b0415f88d717a22152100c289022a2284245886b04c600a4190820111ae0be44148783050a20244628059114213ac60c42f9914221ac245820111ae0c8456a82f90f0a241445084eb15693096092856511dd2ad629284b70746237455288c5156a233260bc59f0c1e171217cc52504c60a1402c8724840328bc56a852512d20c844508935118a098c60b4115851213d40148353022a216c2458201056e2f2c56c88668403098c190894505f21b7441b88350f0625f43b88b2115aa0bc4100814b0a7a266638f8757149605fa17cc94504c60c842b6856b05f220a441187830f16253c14282f305e21b6c01c899885f3159c42e856b0ada156c4a2832115aa1aec292853d05f21a3c4338bdf89c2303c25b83e515d50be6131881310221e043b8894f16420bc436d820d05f1045615c89450229009e4a28026951b1dc4179494584c60c845ef411589ea098c19081151052208c3c1878b129e0a1417986dd007215b4066874d0e6e309c034411589ea009e131832115aa1aec29e8945184a1b7441b883510761e0c3b887df05e61c0c54687b3004e0454614c46d0b312f7e199882910461e0c3c58bde984f15ac2b682630642309441488230f061e2c4a7828505e60bc436d805b80b62662612c56b0ada098c1908ad50d7614f44a2870311de197c36d8837106a1e0c3b88a8d05e52516131894498472fc436e497989c625e201bc037090213224bcc095055e25e413c827b096e0e3c0074c218cba1c9a60fc4e109de211a60ec845180e224a60dc3bd0bc930661de84ba982f0a1402c8bdc807f120401f84c8951b098c54682850e1200e43a780cc851300a4144886b04230ae429c8ad5105226943c187bd04c60c843478b21050a202446b816b00c6231442a8211115e11d454587510746167431185e0851300a41a982888c63098c41488230ea21e2c31882f0928b2a3410189450efd0a2629c8ad51046253c36e856b0ada1b6c19082630f160bc411982f310521e0c3de84f513221c84477874f019a019414484a5029611e260ac06505112d2e1318b4b050a0174066499188f6017425245758aea2642609c44f098d24f62ba893d13ad08a62b58228805300a443c4b038d561b3c366864d12012aee0a088408b47197436c41bf8b4a168c38041758ace2fd2014c263037e2aec014886911b205d442982bf06a605524f6cb03145611e623c847b0e010e9627284d687171c9c477872b0e0a1c6c58183a482eb21a40ba82c113da23520bac86909ea05d446a8353042222b44dd8837106a20f43b887130eee0e2a608c55b180f1244274875482eb1a3c409878106a605d451d4029957606fc01488d282ab0c540aa4bcf89e2261a51cc475115d023e13c827b001d00a6014808f14722f2c4334a97812a268251cc2b9011d27ae248878f09ba26f62bc80329343139c4d049ab8cb223223c7c3df006508de117823703910be611988fc82eb1a3c408894f0dba15ac2b686db10261e045a5877112ba05b413182f902ea2c0c4de42f98f0e0be423c84a3070b0e143be42f98e0e1c143a7872b019a08cc17c478788f601744b343a588f20e9425142ed934a1e3a047c4f500520bb42b6856b0ace0d4c04786db0ab6098c1a9831502aa26ac3c4881d0d1e1e1c42849ab84c60d4c18a815509ea2d2c142805d0f0e214434788130ee226aa3c3c7870f12207434788ce8f0f0c541a9826309ea2d2c142805d0f0e1e3c4d5c2f313320bc23c3c9a50d1e22ac2488095063b139c26b42ed89ea023c5e24229888a1642047c8370f062d2c131883d0e2620d43b88353062a1ddc17982f116420a140a5831c805300a415c8029045226ac355826305da156c2b386d713d61e3c3ca808f0d9e0c4c59082f30f0e02fc388851d08e612441bb858d152d023e171854d0a9e0c5404742ed805226ac4f582ec93c7139455249ab935605e45e2855b0ace278c45f864d12022d2424888a893c71aac17186cd16721aac36686cb0a9e0c4c36b85670ab60b8c4f187810f26023e5c4808e93c71aac36686cb0a9e0c4c13182e3050a018c047c84f011e22a24d5c9ab06b6278a4d5c4f5135527ae3c18a3884532ba44f5856b0ada20dc3c18b4b09ea08a24f5c6d9107a1c4c4f5835b0eed27ae27a80290db226ae41b88350ee20e2a1c6c4e507fd0e2e3c18b4b04c60d4c18a8b21050a0bcc0b6831d80ba033408ec74d0e0a11e42d68750805304742b3885d00520adc0e24029823a156c2b3885d09222d242a7854d04c60b8c01486d7062a023c41f815580c62e244d58284811f124435584e909ae1354049808f01c6148c22d8397082100a608e855b0ace21742488b49120207fc2b684f506a600a436d411d84c60c741a983150dba20dc41a883d0f921dc438982f305e22e24119883f13d60adc08e86a109d2217423a8751098e13240aa844f07160e324f5c83d0e2620d43b888370f060c541a984f516421ddc4f58028863b0c741ad86d9106a1dc441b87c9179e047615b8263062a0aec179883f023a1a84274885d17eb11d42644bcf863a0d6c36c89e3907a1c4c3bbc31502760dda18ec6d9106a1dc41318777063a079c4f149eb863a098c10089e386a60bc23bbc6d913c6) (ReplayFast.packedGroup 6 0x2b9a631c2dd18c301e414c4c5f873211541f04c5d878a0f1c4784c5b867e0d04012492d8d9a1b2c19f83411259316619d833d167a009421c86ca98af22c42a486cf0d960cec19e84390049315623b85271455314e41486ba98a30c2c10a8310846308c40a881ec989f2a84187824316ed31360c885de98970cac15c817918931f9c3c185c30cea0a0a623c6b106c20c22622c5a504ca1d42621c369013931062d282650ef930fe16882ac987b160c33386f29877184c3464c39877208022b8c57113ad24d6160893492ab255460b4c378ae21b6261ac47709f530ce023807c9863204c3464c2f80c61bfc487c90f050905fe0a7817e98471f242654c1d8192030c0344c15934a1a32511c2bb14453026111834297e3298446349858c96261256ccbd9118d282e00e87b4912b14bc2514211858a08421adc27906b5202641b883b0f7a1f243ef8a8101422fd23c5c2c502820de22d5c5ab033e17ba23cc47910f118c62758623077a282c2f04479804e234a179c14100d108ce1de82018912137c25b41218916152425c405b8f060a12014c4f113c9009e432805b064200a4131802706a6080423c853915aa208c3c5894f05e61b744cd86db024208ca23cc47904020ae45f886dd1376156c44a44798642098c56c82bf04022024611423384c6208c3c582f104660bcc41487830e4223bc3a7863108f611e4066816d18292f2631185de95b314e456c8b4b938e2b5256cc2bf1445225660e8894928b14e444d402780b60c84131849d15b215842b6835310120ae44a280271052208c3c1878b050a2f2417948098ac20afc4048026964312242458bc290130afc417871310112b6624e835304022b6436e4afd88fe131a510c52b15a9016e02d8864822b0aec08a411d8a42147452284b680b700a402d811c890f13a4351432388ea131a0aac61d1369047608e8263113622d4510856108ee149c243411d89ea05541918837106a20f43b8871302392b1e2788afc91e70c4c1794777812a13a4563411d8f06098c44d8353062a0ae43bb828516420bcc01c816d023a2d2a191c84f06a61b744dd855b180e22a20aac2bf02a90bd627288f282ab055444d405b80b6127419182f5106e20d441e87830e261dc413188b506a60c5415c8377050a2c84179813f007205b403487cd8e66302437e42f586460d4c36e855b0ac20bd2191cbdf1441017e22a847080b7127427a83530f9a2b6436e89bb0ab622b461786dd0ada266c36d84f504c60afc18a8bc706461e543c987830ee2017c142805b05e11f361a98029186213d424e82e315b21f3260fcba70a411f362a486ab09161b744dd855b183e146450d84b9096e0d6403b806d07220b5c071800f025e04b43e64c318a921aac27a849d15b20c8c36e80bf0ab6286a617c7c310a530b627588dc930713844948aeb013213842458b2b096e0d6403e838f0a3600844c147a58f4a1462615c53b00ca2a02613c49904f61a1a439c52d10e530462d088c097bf20f43898bc786a62dc618a8b8880531be40144b6d88c2162256cc2b917e129b62d6877c90e7030c27d42cb8b620b2a424c65911951e9609885208c5f2c9c290441f8b32107c2ca45a3837218221adc1b305590d66080804900f90c8e131831517120bcc3b88792863f040402480e305f30e44215802f0821069613181a485eb2f0c3e18848859718644da41a5863e2dc20abc4270e05017e131831f00bd05561a9811584c60552014c029022a21fc0ab88730a562db43d24157822a00a443f82f902ae0694165883c84070c8c35d820305e10b2e389886f17a221041658ad8834b0454014887f05f221bc0ab848b034a2f14292855b0ace2f7c43841a585f221bc0d288410ece20bc38982f517890c9632487b685eb159c43884e10d420b2e15b821186a620220d2c2f917a221ba0abc115005221fc17c886f10ae21ec0ab8837106a26944be87670a4a069442082cb0d1d069643d82110916215c0d28613178d084642b855b0ace21c434586111821055e08a887b005221fc17c886f10ae18bc165868f1026206c4d2897d0fbe055c36e80f506b60d6417a853d0422168c43f42f58dba0d641ad86bd0d7216441148323084223f20abc85705961a3c409877112fa13d42ad856d0ad6159c43881570a7a14fc19286db184e23bc3a5870306461aec10182f105ea09ac066432586b2084653688ee82af159c438856b0ada156c42b82cb0d1e204c4be86bd0d720c8c19282110db6055c613c66318232be443b42118ad615b41084bc790ea2ede27688dc8c5f210417c886f0c5e2f12536c7030646191435d47cd84f20aba317c55b0ace1f0c43842f985c614e417c88730ac211dc3d28837106a25f43bd87cd0d7a13ec27c82e90c5e1d423d2ca7110e50be642b82f9058a1e94420887b0a720d4c5368b6d906a25f43b34a6d93761b7460888708f4b2f2c17cc2f910f60d4c3d28823105e253c38989bb0dba21c42ad8c071082202618d8a6c8f4b14e43b342f98a721a3c4098811103625f44a787df0d7a1ae41148323064a0be436d86dd0ada197c0ab42f986b608461ac815791de190c3814115805204540ab8210814302842ca421190d6084445082f910d608444508bb715aa20b43ef8829134a1e0c40488c50d1e235c3d28bd1152221523d2c7a51785055e08a8156956b)) (q (ReplayFast.packedGroup 6 0x36de55a8d109b6b15742c84db386d200ca6d8cc670d7136be2918519020a038a6d6c01f0ab136ae02780e29b531bbc6c586ea9b4f19bc3794da59b4a22626d1c59f1b45369643b8cad1099368e2f68da18c1e21926cfc42d082136760fa83089b3736642918519020a10cc2ac4d9988a610a42384a2b868e148c28c8105086e15623ddc1410f7628aa52cc1ad055927c603182bb14b105160a18145020e27c26cbc10d0695365616a831102c206ea6c9c24b0cdd36461fd83fd08620f026c7c4e509a936363898b889b1704cc4904d89849200ca6c3cc85108d36160de8d82804f0a040134bad858e2eb2573c64115cd205e13d88168cdb0404012466b8cd600c4336475388fa1d4a6c1c6d508f1009e36a802694ff0b0453f470d85921c323d6c2b90f59321615d8c8490730ae441c4979891225e25f0c38717c129a62d38a6897731a045dc43258c1e0c925d8c5b9176133de3568cf6988f09dc62345e98b6617a26c0c3fb08aa0ffa6bfc4610c3a1802506ca0d006532e60278cb89afb11cc3434d7b874617926bcc5a70be12d563558b549aef00240c58b34895301642544d7584fa1a1a6b9c4890d0d35c613b8361055935be1378095059e0ac26b6c00900f935ae1378b351a1a002467a4d6985a20a5a6b3c6b30d0d23b629c88ec9acb0b5c0144d638ad6275a6b0c07905b20a6a6afc3210d75081e35886868393082c10381c89abb186430149cd85be27326adc905105628a26acc4f113dd355e0428ca49aab056c0cb4d5386721b426a8c4ed0971252e248894a904b20943454d4f80060eaa625c32b1896314a6a6c1a90559352e027851c9a930b4434f425786ee0dec116825692db0b6c4b64d4785aa25b26a2c00902b22cd26a1c313133905262d281490b85291e52381a29a83198c36d82351a6134fe005807c9a7b2b4c36d4d3b8d320aba69cc781051534de104820f06f5108621384210b3534d610382569a670b444ad4d318b3e17ba656c2bb195934be2b086d89a5b09bc61f4d2b8d5a2b82694c49115c1349e31e85a11496170c692c31302d60a5a691c159032d348607b83769a3f1b74091c1230991347623a8aee8a870cbc2a186bc9a370b745634be7855e2f9c1594c13810a262a044c0890aee1322228c451182515d63e2894f0ae9346624c80e10d66147268bc18b053934561aa86630db5344e1d185dc93ef20dc41a87bd12fa128c35c83a313ed344618d86ba91cf186c4734d0f87261a1a686c29b008e2cd21f0c39b07c1342e104837483a30ad40e882ae9a131a2c48885c49a0f03841874d058c7a170a505ca0b08d9340e0b282ac9a0305044d94cff872a0f0267ec0e10a41329e23e8be5194d09b6383826c99f7007438187b511de04646144cf980f212e267bc33904e20c2267ac2b1193a0aba679c00b00fd33b614d8297021a33b2678c271052e0cde19a8337004933be13985b505360a5c2ef85e1021a10e4676c2230049113e2b386d9098e113c1e54ceb80320fe2673c48919cd33a62da85e299cf138425b4ce588760444012422b890608aa0dfc27118c1047e3bd84f9186a1b74225811f007203bc11c87210e5623bc3a78705037e032c134877c9603158434588131022206c5808aef0ef6253c3ef83a9186a1b741148591023e08e447c4ce386761b325fbc50109f2047c0788bf699c31b3c369867d0cfe12f42ed829c933728bc35e858d134508be36d899b023208bc4774cdf8c0618041e88be898cb122c6328a1a93bb019466d89dd150133760288b9499b704fc29d859499b31a1415682b10266027262fc3ff18be0fea66bc10d00f92bf63778b95056927b61bf8afc802b018c0a08cc1196e02a44f687170029335608881050619334e2b786d899a313b403e4ccf98e61a2a666c21b04b5332e16481411345332608180e2998f169c3a84cc58cfe0a62661c10501c931c614c829d05b6065a3dbc5670b2108de2cf8c710f6e08dc66148fb8996113426447b792561edc47d4cc392a223bc0e482090e0508de0d082370bdd046e04484c902360292638c17711f705bc47d44a788ea129c0bc8cc1074e0a1c145867504ce31c42e18705041e1c7a660c17304ca0a1a4f9c9f3094d32fe04d82ae96972d2c4974cbd8c9232ee19686ba997304b404e4cb7864e05ec1454cb588fa15742634cb3810a0ad23d6c31504c61eb2658c09b056932be23e856f099132b629c8c850cee28aa564c59515922892655c36114c932a61ab88fc994f15bc36e4ca588fa15742644ca38a722a2a08cc11902361b72650c45f0821327e11e825a993b091c0dd4c9b849206ea64cc6270bc9325e19c829c992b14c435e4839864e20e2649c363061108161028374808b0174022428989c60a22648c5391449323e22685ec991b0cac1ba4c8b83ee0c3a4d1c68f13460dda644c6ad0da1321e30f86a2990b0cac03185391901320e12283108f83018c3e08a2c99030a143c18829144931fe21186b898fb152463dc48b097931e62b086dd09f60d3405f830a98ef0e042044c758cfa1baa635c02d18d531ce38a8810985f0b0c61740f398e20ddc07b80f3150131c607e80f9150127ee4fd882891db23b43474c6f82f60c9c1414a7f8c2605e453f4c6d85be1a8202fc3fb00be0ffa635c02f0cdd31a61d483a711f5319e38a882298cb11742904ae782f6) (ReplayFast.packedGroup 6 0x219445f88cf10f2168453f4e9f8d661ee463282fd0da2122c1b083a30a3223441a6855b0c162e6c3df4e9d93fa1b7274bc5b90d0d1efe46988bf0b421b744ea85c08f730d8435983a3068e0f943df868109221ee42ad84651d2e3a6637c86ca9d2f234444d834d14f63a723dcc3a306c20d1c00687bf092211cc340827d0d66182c74c851f1d2e0c1c32b866b0bf205a40b588d1069a22a43dc87e31d3e253c53388a08f731ee42b38ba49d3f1fac3888e9e8f7f1acc28c85210af20c1c17e87bf1d4e1be43694ea791a23a961a6855b1d473a7444d4ea1852e0a7416c807e9d3b234c46388bf115203e436e47bf8c161efc0b58e9c8f73226c5cd87b91d3e19cc23a88ab140a229274fc53909453a7645f88cf14bb168468447bf8b7209f452e47b98f721efc4a789050dba2e9274dc8ed119d3a663598e990816386274cc6b30a3e0bf43684e978a32122c1e0843107ca119a6e3c3371b8d3a56099812d0621072e0bc82b9039525363068d31129a1a32483c499120d3a4e0d0865b0bdd325e1388c968c5f122c632862e92d312f402c8969050930362a4848b16061b2c4c28103021a10a66328c0d0a410ebe1d783f908520e82748c26b0e293a3e3438e8d84e609d40074e8b8d060a6a744ce1109c633e2743c4e31cda01e425c8437167a316c0c6829e9d0b1bc437986a90df539b603c828897ab16c430d86028187030c5ea4e699052295a70dc34707f1372e5df8af89b7339543044bbd8b62386a5c1c5b10c32376a1ecc13104ee0c445bc821503ed0dce1b9858307b21b9c3718bbd137316142c189b903722e0c34182791cd12e0e0dc82b51cda134c5d849b984f600cc0dc8dd487b336e41b985830cd22ef21b9c3d906e626e21ecce6307b20d9c1b4878e87b3398c13d86f30bfe37521b9c3d90de637347378b4f1ce20dcc00743d986ce0da43728b830f1e003c2db8dcb07b126e64dc8dc30ddd3a0e13c800e9d03090415a4e7f876212da6e2c4df1b8939f60d682b49cf712ec410807c9cf306b41594e77897a02bc25b496f8c4225ba6face630b0a37d21ecc03307b20dca73ac5270f7538163338e049ce70da404882b29ce30f740074e6f813626ca6facdf51cc539b66588dd513663954734ce69001d32c61b48cb09cd70d741af803291cf16c44734e6987ba1822733c94301323952732caf909be115c5944e638132125426e47578eae1c7a730c58501360da40168b4f0bfe0dcc26e8495001d397e13782cd16a12e0e0db85b90066199c5c14e5d86260a625abc6af16ad396e087807e9cb300cc1b380991b1206cc379800f0cfa2d6212dc1e303c2086412d4e5784de0b3452c4e558b72394e2db800e9ca32cd4727c07f003e065a726c97d16bd392e0dc83671b9a19ec3014c8d83160a6a4bfc97f0ecd30860dc8abf86ce0ab24d9c6670cd200ca3cac19319da178a1b9cbbf092613721b8c3610d621bca1b6c65f184108be0d882b08413159c29c82090d7a08bc34788111036253c3ef8abf137508be2b3836d06e626cc4dd42098a72159c4148823105a26944a787df0d1e26ec1b8859482af0cac3ca8829106e32341bb88f5144a082411780f702ad392624b8e478932003a722c2d705aa0062721c4e115d5390631484eb1c7f0b543514e3d859a09bc6764e3b99b206a40074e398d5a1a1a71bc169052e38d610a81f89c670d9c0dc8dcd0cfe0ab2718c1850bc12bfe32c8aff14c138be4d986dc9c5b060c14b49898fae167c4c44e2b8316178a714c01907ed389e3338db29c4b1a140c3833f0539387e33486ec976b387c19f83411769387e342867d053a387c25789850da1388e187812f01c938861ae80329c3f1a1403d829c9c3b1bcc30c866e9c37186450644ad8cfa1a042f183bf095a38663688e17867a0cec0124e158d9e1b2c19e89849c27100c47e4bb58d0200944c28bb49c23122445447f98b42292c31e87f89a1719f434086670de61184304420f841e342a102c20b0409383e0728025025e0cec706c1f30611382e37686ef048a11940194d5180da3542704ce0910c2184445e4e098c1a184c4314cc3861e0c240978cc298e711d4639868e9c0f18340bd892b041e0a0a702c3d50c0d380e2cf860d0b812a8e1698aa29c03152c2a380249a0b16846824dff8b6616d40074dfd98b61b346fdc221053937e62bf8df78b0200ca6fac583006520e6380870304ca20e26f9c6ed1b120ad26f8cb3d0ca931360c88c4d0bc210e46764def843e37b608883489bd7088c110829e9bd318741fc83f509e200626dcc6ed0dd626e409b8db89b170ac43028d8b0c05379e22f84910a46252c28c8de5820a36aa6f1c6b106c60c2412286f296f304dc5bc4de184f6002449982d1008e2002554c6df155234c26efc8a50aba1c3239fc08b00ce1cd439f4ddd821e0a626edc3bd11ba17742f088210876376611080249baf187c3014dd581320ad26e9c27f1ba309f40074dcf801602726e6c6690de52c06306852708ee2c026d5c12d1b55372e15586089b9304dc09789749b8f03641874dc587a613526e1c3691b711ede0f2822481f314e42b38475106e20d441d87bd0f9225f43ef8a8b1502131c35c86bd0f6e0ea407c83c70c92282a0eac1d50031370606e8b4f001d36fe0f286348dc31df441a86e09b7b087c1844dbb8372180a6dcc3670065)))) (q (q (q (ReplayFast.packedGroup 6 0x19fc774823d0b9a03fc1a6836b0062092c1238b270a3602fc76e8f13009e0ac478a83e50c12188c15b85d90746182c78b829d0626233c74f86930cee3b2454688129e2f3c445f2868d102626943b88879100a055c447480584c6201278ac3e509b93c4e1d9800e97cb227444688ab119221ec13184750b4e2f9449c4f119142224445788cd10fe235c13182bd0b4e31ca774c6af047a173407f8e490d0e147428c80531e1908f611e8ee90d6603fc31780e11e1f0ec40074f0d8722003a784c3f1024127f64fe89d49dd33ba411e8ee101fe0dac78480310b160f941d889371e170264007421184222f12770c02f1dc13c2611e848b006200b4593851b1d8b3b747624f07809e02724d5cb9b111622fc4d58d049e070b6414c4ee9847a1abc317812f1dba122c762423d81fe0d1c11e86b31dd21b4417e8f03092e1482781c3471c8f391c35985211df303840074ee9847a03fc77486b304ee3c0c24b8ef89e0b20d436e4f038c3a16ec77ece4916313ba61b0834d0746182c52b86b3068e241c28c8497001d3afe7748e210dba20dc4d2868d1d7d08f607f823d1dfa0d1c773836b068e00cc780c57f1dff392428c4efd847a3bf4357812f06d53bf6357823d068e2cdc28d4a578ab63af436e8837106a26944be868b113a230452b88d49df73324368423d847a03fc77d4edd80923b7277dce4906ce00b401883470a32162c1f883470a420f9426c804f0552003c77cc3950d0d08f611e86af0d560fc4779c6291de53bde5cd86ba9de71bdc775c9ad1dbd2cc635586af16622ea646c8ba91c4226ae4758d10847b0f941d183f107e619ec123824b0c1218ac5ff86ab0d5e19f411e834d0c1626ac779855b1dd62342779c9d509aa27f675e89fd1dd926ae16681db02d626aa710cba511b114560108023069103fe28a80ff1dc23882775cb9b11a61b7441b88350fce25f42e086bb065621d260fc697131d145607f85151dc200cc1de8c1e9dc304dc0978ef2983f307c1218247005a145407f80090746182c5938ef907e23b8477b816b11a6156c5ff834d1dd53bde24580091dee3b9633d8ee49dc3122c770851a842330041084ef984960f945d84ef789723b743174ef597362342778c6bb110e0c8443a4c1f81fe370a28ac0ff0a2a307c2da85d91de200cc06f81371de72c9c28d4ef184fa091c777c1f502d13aee1b183650065307e28a80ff068e307c09b8e20974323644628ebb1741307e28d80df1c4126ae5ff860b13552e8652f886a8a2b003400485150cf61a042e683c1068e008460f85188a2b03fc5d085d9164e1452776ceab0db9145628a8eed026e00cc4d8824304f205a2776c51b01a600cc4d8824302d21a1433f8518974303fc1f2800d07460f041a38ee70042145400480e30a36370c5d085210922162a775c6dd106e1f9c7754ba1974200ca4d5c9d51a1226aa5d0c24b17620d345d049d593aa235a5d0cbff0ab605ac3058ba11dd7171445f4ba18d561f8c482894f10561b745988ba111b126ae4d588c49dd31f8c482894f10321b7434688d68a2b1454773c137025e146e28d867d0a3d145601989b10a2a090c772c67f02d1145600480331362038c12185210d0a05a207fc51501fe3b8e017803106d53b8676e84b89dbf11e44454edd8202038a76dc479111d03fe07f848b0a2a00bc00486af18ca038c0808ec587e212e24efc26313bd058e30481630d0d03fe28a8031005e3b142da85d901fe102c22f845d17920fc41f98edb06d527ce4f9868a9db71abc004834d1da61b4462d82791c6a05a415582a31db23b5676a889a9db302e405d810701013b5e08a887a96e3222443b8b7110993b564458879022a213a769c6af16493b4644d847511513b3e2d38898931b226c43c898d109d3b3624884d481ff1454017803101fe0daa765ce9f08f23b26441847511013b1e0fc81689b4b0fc41f284d481ff3b142ec85b50a2a00c401780090c161abc2bf8ec10a32038c342801f0202040c07f86d117920a741f883f307ca0fbc30c862708ce195c0fc8169033a0aac15180bb11a2233c75b8813103225743fa89bf1b493b1628a8031005e003400483c1068e00840718ec106d53b0e29c88969d831abc2bf851e9d7f23045d188d493ab230446488d5127227545d14ebd91ae23643458ebb92222e9275aceb90db526ae5ff8eb51d7234244d54eb98cb222f275bcbcb0d2534a646b88d91a52228275ac6db106e1f9c4d285c50d162302554c8cb1192226410488a695130a5c14e82cf00fd1456359827d0a2a2aa42458c6505fa0364183862907722a240124eb385b638b2752c2db052d2a265448ea49d6323642b388ac9d5f159c4524ead8ace229a755c8d31d53159c4544ea5806209741124aa98a2a188c5544ea391a62bfe57f88c6955314541b0827d0d6600341a6860b07820d1c011843107ca187431487bf0ab615e475186811d4a23446a986d103360bec0b4819d11a6231c45f865915512ffe2d08bfe9d4715e4359852105fa156c36888d1069a3a8a6becea9115d145628a83bd0a2a16d41b0827d0d660e8c3058e991afa3a7e74f88d09d53328c4504e9f9136233c694c53915dd1efe33584668f731acc694451586c21ee424586b318ca0bf474f845b0a2a0fc426a86d1069a0e8c30588d11736234c45485670f7d3a9e2b388aa94ff) (ReplayFast.packedGroup 6 0x204c3f288d1173a3b0a10ac0b70c1608547b48a7d137a0fc428749d5831a0a5a4deca7d137a0e8c30583f107ca18844fe8aeb0ab6205c15b8b311d7e27524fec60b13fa3af45f4c353111529f61e083470042188453e8f530a3129f64de8621078200841a3867f0c1629f42ad889b17d20ab40ce8ea297d3234477a82b71d3529f628d8dab1c4126f63058f69137a0fc47b349bd9dea0e8c305862117fe17d64678f2f0d16204c3f288d10b823b0a10ac0b707e23d942fa82151e4e143a4d5c2731d2d143e4de862f1eaa12e210ac2151dbd0a9e22f8b26842b19fc33d85f507ca0fc431582150a0e12e403989ab0bf211941568671001e0a4c5d942158cfe17d41f283f10c560e8c3058da51d7a29f425a8e010a1e233c15386570bf2085440082b71d52239210ac67f0cf6061c0b4821505390a9e33f867b0c1226ac40182a700ad29f633f84b919f201ec03989ab0bf20ad46d5809d05f2146a4d5ca7d001d17d63158a1307820d1c01085f51dbe18ac5f485f90782284c1f283f11eda1194338802d048a162c26c89ab0012011c7b549ab91a2182c0078ee502d626aa7b6c67f00420d1c7ae851a97d33b7c1a38a130c563bd41d1860b1eda2fa4024851b1d7a23442ad8db711152fa633d83e517d218227b6c67b0c560f9430483c1036e3dae33f8023032e145414e4f6587e202dc3058f651ece3da62928f2e9ecf1abc4de862f0972160476e4f658c561abc50983c1068e00842fac5190a421e945d3804f161e17d27b1c047001d3d8628c8f550a413d7e76e829c9ebb36ac15a4f5b8d0a0ad415682cf19b93d66156800f036600ca7abc6ab0c5e04847aac1311db93d4e2908ab9174d17d634385f505693cce3558f329ea302741574f4f8db20ab441b82b718293afe75f868d1d6a204c40887e5129e2e8c42486d89e9b06e415a48178af215f440b803306b6003a5d0cba111ad388633f81d09ab7231446c8d5b1c413cce28c89bd068d3ad61a988869d3f0d4c44449d5911a0d4c4ea4a8d8a92284a4dec51905f22a3207fca291e6502de05b8b191d3e188c07f84371d3e0fc405b85250746182c1f283c10a9218741b08ef5069a3c7441a835d137a3bb475a88d8931b26344544c8b86ba09dc6454f4b913622a468e88ce9e931704482882b1452234274fc0b71d3e2c661ca849716313a7e07f8e9f1e5314942a483bd1e513d1e49c8eac9e4704dc79149bd86be26f47664f3f8af63b32774c2711dd13a7e07f80b70c16284c2e68f3f1d3d3d1613886869d3f284c1d18b1908e63a7c7a1c90106763d0637c8b029e7f0d8405b4d858af63612795ca6711053c564468ad510f536161f883e51d992f9623c889094af3cac44540b7816e03fc52b85d90b9a2f243138f150ab60d343058f3f1b0a3adc5f24f3f8a0e140c5854f3d8ab23cee7468ed69e73227c54588ac816f295c1d980b69e572b5443c4ed7821e044414e40b794ae0ef405b4ecb859a27e205bca570bb2173407f834d0c160fc45e483f307ca186431380b71d961aac7668ed69e2322047648aee9daf1be44968f111dda20dc4d28eb7119d3b2e21b8ecb021e1562765cecd086e0e8c2ac8ecb0222294a05bcbc91e56153c48086af086e14941d1836902863c7c3428499016e020403f8c5b059e0a5a05bc34d016e11cc79b889d111a003c4288e251dad3cde577889a9e572f247954f35859e27e2795c6af086e14941d18559021e042c467834d016e023c343847315de3cac440831b113d3cce3b388869e630fc426a4f2d8dee26b2793c5251e513bce02b800e94af03fc52b84b11e4e15242928ef31e53182c7974f279e2a1abc52b848b01fe3ca400583911e4d3ca652b848b0d5e3c8c07f8e010a9212c425a854b07e60f9476683671e523cb4314861d0286097405b808f0d0e16ec54f816502ce057c04e822512660d12797c8cf1403280478ecef51e393cb63578f1f164a199c22f8a9f1e4d3cae345881312fa1af466588529e533c8c0194f279e36148a791c02f025e2c9c2914f1f811e1a1a52bc0ff086e0d1c1f28a1319fe002c24b83f11e36295c35585231e2a04dc24b836b026e00c42c58b550552136252bc0ff14260d1c292834d0746182c78f8f2314ae18744688b9b1d693c8e1d180ff068e0f9450983f11e3e14943058f270c3a3c8a793c49709aa3c7c292860b1e420d343058ef50d7220a441187e7129e3884792c9bb11513c8e4688ef5069a3ad65ff8eb49e43227c4568d1d11a93ad635c882910461f9c4a78e210b823ad278fc00b1e36125c3578f150a453c764be86b911a13c6e082812f01c53ba619b829c9d8b04bc00784990a392a362458ec50a3908f6368833b067a0eec01240ff81fe08f47748a8c9e331acc4838f0d0a313c5e019845d19f935f66be88d89dd3173477e4cfd8d66126467e4ac384ea2b0a770c9450d793616408894f0dba234a5f2c88d11ae36144334a8d847a0ef411e8623151a156c7708ee906d6091c125823d0b9a0d343058f171e320f943048f1117ca1b7441b89a50d1a189c5e54f1981fe392411e83f107ca0ecc78584d89e2f3ba454680ff1dc20dac7248247047a176478b8ee106d600c42c54f179ade3c5c1378d0d05613c5e15283f107ca1362546cee11dd20dac0188b2701fe392411e85190d560ef45464ee99dd23c562bf8dc2951b)) (q (ReplayFast.packedGroup 6 0x6a431545178a2207ec35985f51d32122c1e080230a1e18840cd8347093207ec05b8517001d17d628883a31d35144630c85108bb33c4444d45178d0a1a043598f2f0a2e2d8c6858eee8a2f1a1434086b31ece0c440b485130bf21bca288c48b03f61acc1dd8e190bb217340fd80b70c160f941f78499001e124434283a30a2234a45548517119e17d4345855b1ee517d6359851f0f7e037c7be45178746124469486850d66100428b831103ca233c20e868b10261c742d386388a231a1435985f50a22144c1858f67062117d63598ebe8a1f07ec35980b704e2143c2fa8437096a380419b8b5d1dd117d61f8850f091612e4039807b03f61acc05b83b904e20cdc01285f50611143e0fd82710d6602dc287843714260cdc2ec830915420a74070866d0beb07cc007450f83f602dc2878cfd0d66354c1d1860b102e0f0401085f50c3a003c7bf831317fe3bd445f85c1120a20ac52588d09eff09c4184815b1b093cbe06f85811e5d17d640b81fb0d66354c1d18f7f0c423bd43058f810b4217d27c0c8c11186225c43082c711d93dfe40b81fb0d66354c1d1860b17fe17d27bec03303663bba7b3c30303ea3cbc7608df69ddf3bbc019481783f602dc2878cfd0bb209c435983bb066e2a8406c8a888a1f09c4359842b068e0cdc2ec830915423ba4070866d03e63c320fdc1fb1e3e3d9c3558a8d0d961b4434a88171672143c1e048179ece1aac78f8a8d03f61b441a08c5b0856255c05b860b0c3a205c4c58c3f1b56067428d855b1d453dee7b6809c973300c45cc4f798cfe205a7b3c1fb0c52255c76f89570dee07ec1f889ac9dc306e41564edb9ec633d218fc48b1ec20c7c3174bc9805e3b724abc1fb179218744ab4bc98d5e07ec37a88b10d961b345098901043e17345e449579e3e07ec76d8f670746182c3148ee1111e230c4ab88ca9dc307ec3148edb1e3e3d9c77085251116295c4148783117e21943eb88789eef22f443187d710ed25560bc89550fad143e245850e9ecf18a424586af1dc212d479ec26f05a227e4343815f10013b861f8848b1ecd3b6e05b81fb0746182c78f8a1307820d1c1f283f10c523cfc7708edb1e6f226c79b88c3119621a4456887d0b3e3cee0bc8b1f88ea2c7a79bca5710521ef454588a89db714543578021102e008c79b80230d5e1a1c24c8edb032e056461f4ee19ede3b8444d8f090a72230c4abc86910fa167c0bc89570fad3b8628a86af0042205c0118ee11e6f1a047b0829d02be31c2770cf6f0d5e1a1c24c8edb02d62ffc7888897113e171418d88eb1dc13c7e31181fa9e2b3c2444c4f118a722342784c53911953b6e01085151b0b0a7414b82dd00fd205e34285210f4a2c3a0fdc1fb102e36142e683a30c16233c2a486ab1e3e14942398f36911b0cfc4464ab5956a1d9a6c2c8cf1b0a205c0fd85d9077a189c292860b1e122f2c346881312fa295c76d4f09886e3cf26c2c81703f60ef421b85250bb20e8c30585591b0a3c2446a889d11562a2c3de88291e763c52784c5251e221a2c7bb881312ba25f456a8f3b1e1130564148bcb18293dde44f8d1d11593aa63b3888a911b1abc1378b0b09322a2240bc88d1d52205a7bac2ad015a0ad27b9c813102225744a786d90cb2232c4538ca3113135f636e86591d3d205e44681fb016e35f4248860b0c32369440b82b70ab6234c20e88e5119d3d9624c8f649b07360c4454f71809e003a6bec88d03f60e8c30583bd0c4e35f27b7c88f0a722202694ca391a513db609a8f6c9d4f3a9c46b4f6d825a146a51cca39114135f66be88ce9e572ba47954f6b8ace220a793c2bd10fd3a0e13782cd052d38760818b0e9afb1a2c409895d1afa1a2c408894f1c3a3bb4163835310b138763498811129e3bb41a9888f11020824441488d83f6173405b86af1d061b444468e1d1e4d3da6357851d0a4215fc5934f278d5e1a1c13c827b1e1a3324290488d8d5e07ec74186cb0da202dc24884991e4e3324797855b0afe1b8c1f28bb108e6182c31383bb18b63dac44688c910f6169c131877d0f8e3da27b5ceb710221f147b4c4731eca021426488a89ecb00cc778800e9e5f1abc37982a70a3d3c9e0fd80b71c393a0e0fd80b71c3a3a0a784c871194621ba70ec581005a00bc3578e1c9d0702dc74184910932182c772855b0afe233c007868b006620443e28473115213240428ef18d0a06cc15a4ee58d5e3afe37d86ee9d7b1a145d98e489d071abc05b8ebd14fa15fc593852100a63a0a75ec1fb0d5e1d5e2e6868682fb1d5c0be421593e603ec57741fb842a1aac54681fb0932122c75e800f1d3200b401786ab068e02dc2c0851f0de604b45a7866e9d7b08543558a8d0d961be410a86ab03f6122c1a38a8d09320f0401080e30a3e1b4436583e5016e15fc3718b39176218ac72b8df8976300cc5d8800e83f7085454686ab03f600bc59387a4921f243c34641fb842a2a3479986ab03f60fc47ab83c1068e008429080e30d562ae20fdc1fb042a2a34754c6ab1d3107ee10a8a8d1e661aac05b857f164e3d8478483e5078200cc01186210cd2097c5d881fb0372093210ac3a31d3608522facef50be93a6e248848b0c1626f677a89bc9c432bac0194b319dea1a2c40987e512fa23442e08ef095d706b415682b505a63c1a53ec6f3054e14624fecef5074626f64678f4b0d16) (ReplayFast.packedGroup 6 0x2f41c883c1092e0c0448286af1455241603e83910746182c48285251dea2ffc469841d1e3a20d436d8f491d69241605e807d086e0e441e0849706021acc51545f599fe2b82287c5f503750e461c883b31e3d0fce62d8a888723188c05b807d07e6240441986b306020e44286850e90671acc342850b18a1143e28783b307e61acc180852301c237442e68b928a1f188c2874757866e09c46c2450f80fa3d0c1f945038a1a0e421f9c07d0766143c31380bd0a4a0e8c30583f31e42233c60a83ee87e717343dc43ef8d7a0cac43c40bd87de140c3ab830100fa0f9472183ef0d5e02dc37786971c0212d42a584b107e60ec44de80e101be050c05e8f071ba20aba1f7c3ef0d6620ca1f7c3ef10670ec40fd43ef860201f41f28e01091602dc335839107de0ec4070850d01be003c233827d03e600cc18481b304360932040cee904e2084c04047579e5201f21c8c52303a6314413f8f0c86030e4403e85090a0e10dc05b83010af615e42be87570c4618a467f8033120a20cc5aa826f1dbd20ce2ac801f021e044476f82d1106524164828915120124162ac811115610afe43288d1117e222c43c884f02f20afc5a54301872201f42838525016e0e8c3058301120a152437a892d1742188c31488a917fe245e432889b117e3cec43c4905816e0e4403e85090a0e10dc29283a30c161d5c2ac8111122e187445f8bff1dea17043f589050e2220ac5588ea91e71140e1d8895686030e4403e85090a0e140c05b8b5d12020c041ca8629137a2c2c76f430180fa142428380b706012d7648b839100fa156c29283a30c1618746ad872f1e3a20d2180c30103f50e465ae857b07222c641ca838f0c16233c681855b0d1620444a788d30db2195c2d14d038ab62ec434588ce976320444a78ba98e5e234a5d2c245048218225d0c57f0b02387c0194b5d80fa1d5c29283a30c163d2a2fac2410be9245619d891494a709bc54449bd84ee314248bc3b307211d5e1d8839180fa02dc0fd84370a0e140c1c883c11ba61d5a1c8c5090a0e3804180c1d318a209fc00741d384fa07cc188407d816e01f4005800d092e0e441ca89170602074c28c851b1e3219fc35783b30c523b7c4de802d16b9292616b8f7a937b038c76e8cc9003e31c2180c6ab0da214843d28687060233220e9c07d0722245c24b800d00160e8c30581d3137a1abc7b485810af63d845d38cc9003e0ecc1d886290c3a065c5298bff1dea22fc2e087ed0f123cdc7b78f111eee216c3d6886e937b074c03e891707460ecc30e855b0c1629244de872e96bb003430e81bb1a5a3b7a58cc5790afa00ca554c4650ce126f677a88370fce2e7445f491780fa0e4424b83a30c16245c28c86ab07660ec46d289bc949733247af491780fa0e4424b800b03a6245c35585210f4a3bea48bc07d0c16292c2bd83b3122d292e03e81d30ab60e8c30583b31dea23441d8889b149618845ae8a5494973bd45d088cf0d16204c40887e5129e1b745ce8eb494932ea444849fd9afa1b6248bc3b113f917d611d822483a72c6403e4081866e0c2203ec08103f61acc28780b7149201f448385191e32245c2fa834707e212e457081d319ad17d62e68ae080fb292403e808103f61acc05b8a4519fa148418085f50d961a5c3438d03001d17d60fd8a490d66020452285210602036467e850f016e17d43ab8d6702ca292c5c283c094970fc425c8f7519ad292603e808103f61acc05b86d114923c64525827d1c1929263598a4519fa1e94524857f001e09f46ce803294931acc522852101b21e942ad83a30c1617d413e8b63061207cc0fa8167004a00cc23084650c12188c77a83b911a22d742ec86b88f7f069c12641d382ca3dd203ec1fb0d66020405b850f03a629243df8aa900fa291429080d90c161e9474c855b04fa1acc1d188d116ba3bdc189830903e607d40128033077215e44de4b5d9052208c3f3894f0e5e2e9203ec27d0d66146428e834701b20fc40048687097205947ba807c955307ec0408f6901be1efc13e8a4903a602dc31583f107ca3cfc554857f1c412aa63598a7c94971acc28c851d085603640124a4983f61acc04085cd1aea1efe0fd80811e3217d65228e468a23037c18841d383f61acc05b81d30c5e0384288800e8a2f118423286088a2316e413e86b30c5e03641dc802503e60c2410f81b70a21074e30c808103f61acc28783a30c160f041a383e50046188467e87a50a32066c0e9800f0bea09f428b45f58d6615e474c89bc8a2f16e477781b50065074e2bf85170d06074a28bc00f0b723bbc2fc8bb08a2307cc0b441d39ba2081a040c5f509160f0428781d307e60fc401083470932124434281fb0d6602dc28886cb0d2e292404081430f7d144624581d30c3a14442fa83c10046143c314819b00420f941a383ef09321a140fd86b3016e003c1a5830b01be145a524cf6d055d205e20e8ace8f7f02f47a8451183a6122c2fa862907e60fc41e08023004218740fd86b30a1e02dc1d18f2f14922ffc0cd848b0932020424886850d02182c77a800f0a221a5c45f81430b8202f43f58711131917d631181d28a2f1a1434086b306162d8c28987bf1ddd144635986ef14ca15fc5d9866e83a707ec35985f51d321a1424c85110a2e07ec35985f5001e18ac368848b068e1a0405b8f67102e05a40e98d70902f))) (q (q (ReplayFast.packedGroup 6 0x2fee1ac84b895ef0d64317433397f62bda0a9c8cf0c1607ec31581bd06662ffc0a94f2989da12da0a9c41d118e21e415e8152923312446544333919e0ccc0fd862b0c16246437c841d0d563a6436783390d1620444a789fd15d23daa48cc3330df207ec31584910d563a645a486cb0d9e2d3419c8c5b12323d4a74cc54d1202316c71dc18d1d05054e0a988e49a63124413787551ade30142bc857d13610cce19988d299f737ac70040bd89163d2403c8e0d017a380265ecf1f1c0132a624b84991c750cce0fd88cf1a620ccc45f475f8a7a1ae2199c8c711a2182c3af8879057a1a3440988191022269474c897d155e1fd44a7815713ae32f41998d4119511d7e305868b0b3e182c4098e990fca33ec3af8e0d109d34c60fd88cf118e22fc305889b11a21a2c40988111d32253c4eb897d0b3e1b6436e866311a23ca46984a739b560f3c5394109820e042414c4b5996b23a327a5c8430ece214a7a4c4ed19f102f66f580bc9d231c6c3adc75b1d221bf24e0c3c313810bde17880cd85ee0d44066424384860c2a7a1c2630e292a1e03e843c8a3f1464543851e9e8307c41844d399a72204a24fc7e50f02127c3be4f3b801201fa79cca9f04fe1a1a79bc48b096d3cc605f88049e5f0c5415e837481ef03dc12b4f298c92281410586ba9a9b09e46a64f21978a21b278fc335031a09c414b4f198ece22226e3c2711b8e0092783c5910e06110c74dc7b31d352e8613f8ba0889b0d542264139803a1c0c3da81389df719841e385ec827323bc23681389d3723bc236813b0b2d23ae19288eb197933ee53182c9102a204c408881b11ca14fc29e897d129e1f7c3308663197a33ea74cc813103220444be8aaf0fea253c65e8d411a51355662d86d09a6325f4557844c9a5315ac2b688ef0e0614fc19786bc9a4306843318d3098ff109c2e04c15903a1c4c409897d065e348435e4aaf92fa1f943238c7f1c051d7e30583a3155e02f2261c2131aa911362a18ca887131acc69441538cb21a344a68813103220443fa894f14d224e42268355024a00ac395875f0f4e068c1c481530ef90f261e486850cfe30521e4c7e512fa349a1c4c44d09860e241e44e3d98f613b41ac4c158e3a25f45148c15124507ee46981fb119d294604c83cf001d1e56011879483f707ec3138a509b5b38f428a8e8294a3182c5284af3858e0b2441f4a518d661074445886515d20b1c579439180e631ea0fdc8d3119e3a6c13781fb0c160e4441b89a51d32192c2eb8a5119d90e4674d826f083a0e440fd860b13fa36b42ad8e9f0b4e3bec31d89850c96175c2a7834119da0a7415b81010a361a4c2008ac510253bee74d8e9983f63d0462d854d1d313a6e3138e9a9def2ba44364e9b9b060e460fd8391130a0cf47a041fb91a607ec4674e0d89da23820fdc1fb0c1638343454e63811a003a723c26f0bc60a6c2d985b51db53836408894f083a2ba20fdc1fb111516a62d485ec91c3122c4704dd189ba0fa426b4dbd89222c2a483c48b00f6241a5d8c32104c60bc2544c5d5017907ee1c885d70b9618ec30581fb0f7236f4010842f0876233c67e82711512122c28c868b0ab62ec2544ca890626234c3458813102225f44a786bb1d621cba6dec655066e3ba4678801f042e0b3c683807f09162c2a6d6c41d0db52b1638e863283f70e44313860b11a610740fd8655085e10ec4678bcb11ca156c28c849117963aac47241fb91a607ec10b8223158936967008a1a9b3b007c628833501c22a226bec41119f9359e2fa8f009ab70cec480439187223d0c74c4d2984fa0c4412680df0065341e13f8d069543354c0c989008723234c5508d290722233c2ad85cf04e2107430588e5056e0a6c31385b30b6a3d8c15b8cf48723233c2e785b50b661a041388d5b056e33c40118391001d356e20e860b0d021a34408894f0db60d345d08dfe9a5334a446749079c0212f21c8c27101c20e444834d298c161a2c408894f0e5e1ee47554aa18c4e2a82681c4970a3a146406c840d0049305629284010a312a8620e860b03f62a8434086830b6a37fc0708ba1062231442ad81f704823d3c4674ba181c2241c628830b0a463804088842d0ab12ac62d9800e9543182c55081fb83f6233a550caa10c162ac40ca827d0f9e0c241888103016d2d762458e01097a334425b4ab18f9e087c46781fb15890f361e6800e954301f42f141fb869a07ea546c685062126f66de819492af398c6ff490598a238022fac40f001d140e20780328783008c6d641fb97963adc40889a5129e07ea1c8c523085a0cdc180caa1061e090c0fb41fb90f224e40ab88ca816f087c1a5407d817a1874180807d0a4a0e8c30580b70a920e44546849707ca0fc44ab40b7817a0c0403e8525016e19f435981fb071e186479883b10746182c2fa40b786020e4405b81fb092e0ec451540b780fa0c0405b83c10916380428183c1091602f4180852301c22b841ca88ff8b72003a1e0c39100fa10dc1f283010a4a0e8c30583c107e2125c26a85f59e42233c77a8ae48723186405ec301016e241435589bd11fe24144de8301017a01f421b83910782125c31483470d56148c2a780b70bea36ac4c58ede8beb02f403e843707220f0424b89050d5617d24dec0bd072201f421b83c1092e0c041f883e50a4a0e8c305895789aa3d2a482c07d086e) (ReplayFast.packedGroup 6 0x234445f8629111621942ec887902f20ae45a547959152226c3e0884e8b9f16d45cb43c98792122c0a982d104de2d645448625120e172c3ca8e01004a339c1c884b709de0d2414b818b19ea003c2068f7a8b97173c2e58e4696b309bc0a982d10792122c6e886af16b21a1c3278a9f00fa241c74c85bb02ca057c4998c3f13f20da403c809c9d3309bc3578687049e0e7c6e181d9131537462758f2c8793054c31183c8983f04145874a6184e635da1e4c8d114c22d641e488be96b3054c31486af0922054c2728dd109aa2d640ec83d3079e36a434b8e371f12307a71bcf6310010f260a9860b0792234a530ca6111a138a613782d11b86262c61f8f5902b202446b54a61917e054c77a8bff0c162e7c41487e70b8605ac168826f13f20a5c02c83130d8322a4360889a87930b441e442118ace08423f8c159001d196632c8f2a8793196413783c90fe220d45308939033a0d3461f4e1d8cb222ba6f2ceb9118931d62458549169107f635786eb03fa1bba4abc64b0a9a1b2a0fecde71b25076628c8de50a45054e4678ee503b22a240fe868102a631ac72485d71202255c7c5818b1d7a19ba2ebc64d0312178a0a9c1fd0922122c34286811dca054c0ec8a890d5e31d44ab8e1d1c6e3a644c285d70c961b1c797829d0a360e7403a8d9908b638a274cc499092e1a042f1818b001d38de24c84971c6d387648086c50326178a4abc1fd09161244305868b1e6620420fecee502a6076435781fd18d6255c5a489750a321b9422f8d891d323d3c70e81031eb93d3e1378f2e9d3307f463581530d5e3b940ec8f8115123a843058eb71022206c3a38e991e67222c78dc8c71da23c6c43c4e999ba20214539c09513e1255e772854d120207f4635815303b21abc4ab8b0b04de064c19f85b3053a328476e852292af054c3578ee503b22a240fe8c6b1d423e042a6854f120219344ab860b17963adc409878114e61a1c2f1826102d6222c51d88770b4e3e52539c60b1f02054c3578ee503b22a240fe8c6b1d4215342a789571f0e3ada4abc6af0c16379c6e88a73010a02541f489571b7a3a6475b4f2f8da226142eb8f328f6f261436885e3043e0d0a0fecf811dca07f44ba815303b23cbc35785191512182c3db8f4f1d42140c04789130d0e172c3688cc9009e00cc67a840b056e316c3498f87902216747cf4f818c4e0762799c10105392bd60c88eca83fb3b940a981d91512189c480864d0a9e1abc3db8f4f15e200cc12e86c9049e07f40478af49e5f054c3578f2f1f0214647998dd09f03054c79786af0a9e37446d585231e672d5c3578f4f01320aa42818913001d3a862a48f5e83b318ac77281530c16076424c849109161a143408ea11e6631ac7d08e4903063e1a799c4730932125c7998e379e9e003c16686850d02060c0d48e369e67222c43c868b10222ffc7a14ea19202153c7d0818d067e3a820ecc1d918d618ac77281530d5e3e044ba851908be364c3378e571e662bac70e8f97161d3cce799860b0402374404a8f9c9f0307643158ee502a6182c2a489011f023e6c7d0c68b10222ffc7cfc88b1da23d0c43c4f818a92182c7c08dd1012a3e447cec0851f331a2c74cc81b0e8e27c644d887913e2213a0eccee502a61abc7cc81d90c563a647724f9b867e38ea0eccee502a61abc0ec8f9992ea1edc55c8cc901c63e5e5a686d083b33b940a986af03b21b1437541d982a63d3c0ec4f9590de31cc4384f4f86ce3a120ecc15303b21edc0194f2f9e9e2d5a3dbc3691d090766772854f02a61abc0ec824f805e002c20780e30a450766305862b1dca1524445815315e21b24017807d0a9e2404357808f0d0e2a7c2dd80e302ce057c29182251b32116c12781d907ee1a2c4098811103a25743c087710e261edc55dc2bd10f11ede742834d1576139c3db4abb9e5e2aec1bc4f93843e040c0124e3d9c7a3cda63fc42318fd3a4643a859f10ed1ede2928af11d0a1b241a681ff0f6e21d443b886f10e2167c23a8a8b01e631cc5ed83a71d211ede1318a3b062a3cbc0b582f1049e1eda7c8c9010d9238ea7c7c31510f13e36167809c9f171264342845f1c92146c0c58a4a9f1314542084f8794963af428d845f0cdd3e16231845f0742003a78dc5a71e85379e35784631bcd3b967c281531e36364c7724b09809e2c24291842d0a393c6e7c28f1b02a61abc305802f1f121a2c40988d112fa117c0178a890d5e3e2c7c38e490bb21ae431d85e30316295a7c3c6af1f0e14627c5c6810d06173c29185191dba149435e8313053a295a7c4ca890c163d7c345881312fa23447c3c5251d5138a62798e2883fb178c0fe82249e373c6c4684f818d5e3e043774f859da6054a78dc60b1e361a2c7c1c81312fa2e7a78dc1530df61abc37786eb1b26122c357845f0a46146455c8f1a9f03092c35784911e9e24846f380329eff04a409980ba94e71abc6e88a731e7d3df6688888a9ee71abc1b2800f174312645d04f1991323c2478c4f6982060d227b3c42d0a45286e50d8c7b025e3b727afca1b1dba31ea0fec5b503f93a461348e90920b14244824f5386ce1bb27a8cd11110d3d3e2bd81331ba12e7e07f8f6f173e3b0a4b4c315057a098c4b44907803e241a0a9c15311a507ee2a4848b0d561b3c365833918b610e42178f6118f5054e0fd8153117d2bde25c8af71e6d)) (q (ReplayFast.packedGroup 6 0x290c31c433388ea213442085670b4e0cca5bec21111a52cd6168826f0fe2196434389750b663e1c00789f9009e064467a4b058d8e2df462d43c99f0e25d214dc6a701f21aac1e4829b092225d428c8f8705a209bc79e89f916aa060c1cf85ba85370f2435380f90d560b4413787f112ea14643438f87073e16ec0af829a87931a9c07c86ab079212444ba8519133e007c6d583a48793084407c8bff0d4e1aac76f88d3083a0b5465489750a322ae44cf801f1b56038c09782af04c22c1444488831d920f22582c8d3160a361a4cfc86d0da2040c1a1486d885e194a353c0f90d4e054c436899f05ba1b244808f9104de1a8c14b8299030e02bc67a499f90da1a9c07c86c50d9224043558153133e064c2ef85e50d021a0c7528297053a006434c8f870a463664593845b07f9267e43686a701f2054c69986c90a9e1aac168826f0fe21a1c14c8a9f00fd21b64368d6510da1a9c07c86c51202149410886ab02a62cd4248899f0312294627284d714a2135259ac8d3083a2fbc61f88d317de361c1318479031e177c2ce8b0490db054c4368ab585ae111a436c2111dbe0844292815305aa1a8c2728b351102220c4488ab510d92cd66c388d3083a2cd45f7c87110823bdc2b38d00966b2ffc1318b0586a62ba4582811494b70d4c76a499f8922177c2d984e509ae13541e9899e8d4f08440a98d490d4e1a7a521c1e918b9084607c81530dea1a7c16880f90dea1aac3778b1d06d224840a9869f1c8a0b545f781fd1b2611641fc82111d8227de292879484232c7422f86ab1bd6153c7974115822a21c207cc211092203e40a984e50d3a135c26a83d3079e1bdc357899f83b22c2459384111bfe22c621785dc915b064474148758902296a32cc18b19dd176621b85dc8793159c49d405b86a6016a108c8d104220f2407c8153166a3594748421181f2054c2ec88ad042222c47b78ec911220b441378d651d161fc443a867b0cb122c60a988ad13c2054c07c85d9115a0844168826f0fe23a2c43a867b116121d643a851c916309bc6bb8c4d19ea0214458465993ee1962458c539116205043b38829104620b466387bd0f92253c3ef8677094619642cd83a3115e11a45218cea84232784450889311020d4c4dd883b0fbe159c422821105a209bc3f881411d1631342ca867b133d22b62ec80f9115a22047b78883112221b42b38a951aca210a456c5d902a611e44568ddd89e20b7c3514cc79052208c4a786591472331a456cd870a72169c45648b1908e215429c88b09b0f224c450886f19b321141a989c5978e30044dd45d9938a1762014c2dd005127160a98b3501f117662ec88811ede03e44368d65138a210a2ecc0f902a62cd444d8d650bb221e413185a71b0d2cd635782d104de00a46bb8e8b0fe2147429183c1085a15646f68655021e0a6434182751e1a17723e0c5b30bb9016e18d826300b503e646887c105a2054c35184f10f8203e40a986af12b609bc3f88b351d1621d629183c1085a37b46ee85588f83336446380f90d5e054c3e084911456366c46387c109ca201e72283fe8f83226c15b85391eb2221c45288750636098c3e088069eb3226c16b859f10f214e419586bd10521ef4656884304c6361a66cc15312b63362748c889113221dc7ac884c99b3054c66c8889113221dc1318c85088e213266cc1531136336433a859f1d223214223884a99b3054c44d8cd91116098c43c4cd98a72295c414875108ea21c42238d8681f303e416886a785aa3b7a07cc1530dee1a9c07c84e507912c16582883681f3336446888d3113622fc454856701f21cba02dc2bb00c6016c0ab43c99e2a0f22745cf8705320a6c28a8f9299b3054c4ad4b3584de14743438f871d160a6479e818d1ed11fc61378499092e33643f88b349f0f0124080807e9f03183c682490d84c219dc48682989ebb317426348ad915a236442a887f1eb3098c64248ad9eb2098c4564f5990e222c443e4ee785aa11e24e2ca57138a32b2456cd87115a3ac454a88529b0f295c414875108ea361a61fc88311022ad64218567152922c62b38ab48793222446588cd1d5a2ad2108c89f1142216c44982111089054e0a983c90d5630fc24588b10a921a5425c831f096d3b0635586f512ae2c0c3778b1d16921b2c24b89851942364c0818ec0987f054c3118c3e822b220c4498115108d1e56432888b10f23e3c15c82630f2930fe61f83c90d56054c37a86ef1dce279c1a68ed49e9f2ae47964f2f9426125c1274f2d8016126465085229dcf30fc1e486ab02a61bd43778b1d1b26117c6f5854d1dca316c74183c902a630fc37a8b1d0d561bbc6c9845f1bd63b946ac82d11ad537ae35586f50dde1b2c5a68dea9dcb1aac2a6890118b608843664e47813233d2646c6ab1606255c62d45cb8c4a2a2435582d10b96126424b800f04de062c6bb8c8d1c8e01d44c24c3f82a618a476f8c3f118d37ae773851e972f08846f58b97052d30fe0a9860b1116234c44d841d15d220dc3e48aa717e229a40ce83c3126630fc2488d8e987f02140ba88a88b97189416885cb16150f261e488c6972f012c03f43c982a6188c0a983c90c522e5c45f8153079230fc27586291116219443c817909160ae43d68ee516953cae327807c9dcb149431d807d096d30fe0a983c916b12e5e44788c310d221f477a87ac96b3) (ReplayFast.packedGroup 6 0x2a40e585378dee1dfa1d2c271066e33c414c819300ea00920e5c33904e21acc16885cb0cb20a5c550898501b22412054c8a9118e1a2414d81cb01520e9432b889b0a6e234443c853906e2156c54a85aa8a6f226c344829b039602a41d285a90c2a21fc29b88290f7a32b46b288548c2b198433188790ace14e45128a95105220b43de87c90fbe26440ba8333164516a6344829b039602a41d2884911b10e961d2841d11a50eb662881f6815321e40e583ad015220a444d8689053632441d288d08a6f324446c43ad815220dc4cb88d2842309dc15641c7878a16a2054c8790e2e08440e5889b0c2a35943e487bd05721e0c3a285bd109e26344f88eab00c60504516808713da14dc1d680a90f3a071c37e8265155518566b287c90f7a16f4344884f131a3aac51689ed0a6e18541d687a10fed16ae6b2884e842321e40e58d6511361f243de871704222a9c3a281cb0b7a213c4c689f11d562194516808713da16ac29b873c8e2f21e40e58d650d120a6c0e5889b074a1c5a2c9ca91108108460e58d650d120a6c553874513e2164c042859d04211d962c083650ddd1c5e46887bd195a213a2c9c6b30b25084651e82108b272b8416a8918874b1bd458189571c2d072e43c81cb117d04f609e85948397072c454421184ee2a120e5c89b04221a2414d859310ca3aac4ee88d3118e072c1d246a58282107c09c41cb8c1e05e415c859f08ea1f9c3de87650f061f242e28bdb094e05d41d3805d00c6021441c884f0e2e0b5c13b8013056206740e545938422226c46388d3074a06f435286291bba213a108c8bf10f20844344829b0dea08dc31d86b30b251e2654f8c268b27164c45446a58f7a1d143c180148b27226c35287dd0b251c4637a8d468b272ffc37a88c70b26149436783131a8e219415c8179156e1fb43c4828b13ce018c427459388ea351c4328ab70fc61fac3f687ef0f8a1c443c4853b1322183c4328475122e0ea41d3893f1aa220e447787b3027615a423685928d4b1bd43de87830e8a1f9c4638ab710ca0054352884e846f1acc3658d5b0d99084643c82370422234211bc8d1117e226c344829b046e231a47dc4f1139908de4548ed11e2239a43f387bd0eca1f245538ca3195a2f6c29d8991074e213c16b84f104ee0d8415786a3010a18a45fa88fb10ca15a415c82368423234c44d88bf118e08444544b598796022c2654a99800e1c1c3d487410116132c47d83ca94b709dc1578d9505690e9641b89968423159c29c8475144a20a4411882d0f7a1f24622894f0fbe26441088591074a165214dc8cf118e169c14d888a937725f4754429b8536226c454808914b62e6459b887911a6262c1a989bb010a20dc3e4817494b72a6452d4b3386ce395a54cc6af0dea21e46a38c8d04de0b446ac8d6b0fe23b943438f3d0d9e2a7c5994a5b91a222a4044855b14b524364ae897d0efa2a644864a5b8a7211d43b38829105a1ef43e487510fbe328c54089ed04d609a466d85950dfa050439980668eff188c6a4444785a639e214dc8cf0536169c463429b918e222c14d8281088e11e43bf87ad89e2005c3148bbb0b1604d40958b608eff0a0452d88d2888f391c3bf844711a21bd45e744478502392c16b8b59088d1dfe72386af1136234437a87ad16060c4c1318281109e288c78d877e8f5b1bd46a38281117e21943ca8bd30f59392e37a89e697a714945e94e479116226c76886a69c7b10d4238453b80ca14ec252411f88ee047a198c65f0661383e04d8e5887e709bc1f940e9801203a23f8c4910fe1371e0048dc69b2715246c949b986ce26e21ecc13707b1340e3598d029bfb1acc5d04df18cd2392a698c2d91a61011613380449bab09ec6ea42378c1e08da00ac2bb0029221632e8884911b007c4464deb805e3e2a074ce0f01d124f63588b24878f0f1c49e4dc784f6391a6dac5491c790c06138830095d700b45754d939eae2df24dcc6691371058e2dc816287b300b41ec4d87804637f2627c60d1a81277629d89dc920b09c462745078a0e24121e6ce49079934863078d208103008c040431f896a0c7a6bbc1371d89359e24b8f649abb09f47774d5387a639926a8c5a71d2534c62448e8688f7149c6da404588f6011262bc6ab18ad27ae0dc89ea9a0f0b3c6984cef8d66371a672c6af1acd2456356891499bb1abc7804cc79e2e3462654c2731d6531de2478d5094f716e453d4c678912371262cc5b11ab930fe3068690981b13047444bef887637c25c8c6ad18b11e3e0dc878e8baf16d42eb4b7d8a923cda4abc6ab12ad2dc63598d06966b1a0475e4ad58d56303255ac6ad1aa5290e20c8c769347134466e47b784463392353c2630a72319c56a458f86a204ec4d143a58276163c7ae43338ad20a8609d859485370224467421186aa198c36f411598ce295a07cca5b1115022604481531569022635380f9053602242488975074a013c6ff8b5505422e42044c29b0d4e03e40a981150112222a08ac6ab166902265be808906a60452044c0f916fa08446c3829b0d4e1aac0a980890b3a309c23c82d5195225d428c868704f23c342ee87b7079a192c0698411013a140c0d682b3069a3bb441e87130b4e2dc2044c41d06660d4c7768835107a1c4c41b8b711dce11d43e480890d561c743e4847508f21d44654826904d614642b38401098e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39ac05b47658c3a2d0a216c3d51bd1066e22f845b14f502de35980570eca02dc248819b0f9637f45158e55085a212613e8e96885b0f040078e71074210b42ac8cd5174a07da3e5c057016e066c24887cb07be363a3e5c54d0f961e6c72a419b8d66124468c8e5515c102de3598057016e1a0c2db85b9001e03845d08d1918a2240205bc0b7006200bc3b286b300ae18741ea8a0d08b2066c4248dfd12ae00344928a131bd1255e7248a2b0799212650e819b816e015c1ea86b31a32142c6e9819b001d142e018802f092e140c28c419b836e29ec5a782ad08be292205bc057033637f472a819b1bfa1acc02b80b70c3a22c41e88dd3001e1a1c288850b190619c205bc19b1bfa1bdc35980570c3a1a7c45883d11ba6003c34385110ce22cd442481f101b20c2414780b69163181430082490ce1066e02b819b0b6e16e4458854d150d22c602b85b90b6e2a120cdc6b312ae29643b286b300ae346430e88b10d0a125c00785110ce207c459a8309067633dc0cd45118d66180c0da81610a2200ca543c79b001d2a1668c800e94b3245c02b4a3d8d460fac0f148b18d661a1c28c89751162374a48bc2d5171522c61cb80df0f7318146c486008ecb015c2d887b900ae185c2d888b11bfa1d945a181b7122d1d9602b88b10dee2f3c6fe86170b621d9466f802d0ce122c602b86170b621acc458802f00622d0c51683d5177a116451e8a1d1bd234641dd89171c2e2d8a51ec5b10fd606ac77f4a2d88be116c3004a1d8d66255e4ab89009163015c30b85b1047a240404488330766374c71c423d8d6610ac06c8985047a1772215c51b073a10ac45849ff9dea2ffc3618b17117d276629180e1060a37fc343498d88be10c429180e11bfe3e124c3c2d505bd2436359890c92d70ce4367495790662b8248ccb2f122f3c4c1e6490d84fe2762481c2b519720c42424c6b303e22a3428e41f19a3207d40f88d03001d1d963598dfd015202746b3438d811217742178024815310c45588ae08113178411085dc80af02a424880570af61abc04484e51e7e135c1e983cf1b521bd46cd884900660d8c5ab8dfd1b12003c13e8431145613943b289cf1ae2006434b838c909331ac4854817902e1ae23f7c43b0ca91d9604a82d70d8230123abcf191195172e34182b4886316d46ba424384860c3a12fc3fd07f610c423841cb85ba121a02bc0570152097c37b81cb09ca3baa0e5c25f0dee072c054425f80ae02a424886ab04be13943ab876504de0b446b585cb16aa371c79e815f1c9d1d9607c8be48eaf1394248809505ae121c3ab83ed09b1172e16885cb0d451d5e683809505ae371c76c425f815208de27289ce80af02a427280568423148c6cf851c80af015c37b866b0152261c44d81cb0422156c4698ef5083a1d5a108c2770d66124476684d714a20f4c04d8e6b006607d40d9830904be09320e5c2d512d5015e35980a90922015c79c84e50396015c33580a9092209dc69589cf0eca2c641ae87ef09a6234c0548b190af2156c00c84911a5608443f68697046e38f41fb843919fd1fbe5dc816505691fb61fd83951b2108461ae86a30422182c0ce8afe8ecb124469582770d663b341cd800f02ca059c1e98e6b07120c2412fc21b04bd0b7e13b835d14b1072e3b280a881070b7c314848680af015c27280a880af1fb42da85b30d06072c35980a9001e03843f785790afa00cc07086b309221d9404c835d00ae0c2c08680828fef0b545c747ef8922135426b8b0908b6148a3f6c7cb01511fae2a78901130a1f8e0c785de8f97124469547a1847e078a3bfc09513fd1d9613b8c0705ae30142bc8e6a8d8326c41584689971a130a2d4c5670e5d132e0c88ea4815302a445440af8d661d92054c7a10b521a2414d80a909961dfc32782710d660b441b08d7113161b04004800d02c205640b28a1d1c521a1c1888cf11ad615fc205850b015e0dc43518459150d1b0605486890536132c1688d710f4216a43bf8ef504e220040dd80590482311c18986c111a11e8626580a90d120a6c16d87a106c235323d0c0a909961a2414d82710d660d8472b87a103ee084c6ce47a18d120a6c1b0898b04e21acc18888fb19711dfe13886b306721bd436686cf169a2404772821716e23612265c5a90996226c4698ef5083a159c3abc6d9106a25f436fca5511a1132e3ab80a90d120a6c19c8ca90cd616a413886b305a2263c14b8473030e056c0ac890119de33dc1878933156a10bc1a68e6b0a26021421a84670786132c3e587c90fea20dc469841d0dbe3abc6d18eac8eaf16a4054868905361acc3ab86f70efe09c41688cf5100235646868cb909860a54187477f8dee25b23abc5a90f421a2414d80a904e21dfc54f83390d661d5c06c8d851136065c1108ab50a4a1a041688cf51e7a021402c8eab12051e862d4877f0b761a2414d80a9067209c435982db1d4a0a640c689010602340c3d68f868eff1a2414d80a90b521dfc3d046df883a1b7a3abc27106020c3c011801f09861d5a3d0c2710d660b445708cf5092e38da3bfc68905360ce413886b305b63a9414c818d060223ec7c347178b023dca30ac021003e19522d4c689053602a42d482710d660b441b08d71131618542d985b51bfe3d8c070808116ce0c4230ac0a90d120a6c16886b315c235943f845ab921a20d22d4c6890536) (ReplayFast.packedGroup 6 0x24347b18e80962f0d8c2bd848b0c9e2d3458b8f4904e233dc3c88cb91d012c5e1b185810afe1abc48a8aff0822385c67e8923001d2bfe24583b9085e36d4290491580160ec45ae8db512292bf6245851d06b231ea569c8750ef92a7e16782ae948f0cac5bd491d8d5e122c2a4851912ea036448e837106c233dc153835918f92796561800e8c7b064c6bd42ed8c7a0bb450341898b6a06242ef49d9930a0094368821f0bbd2476181891d0da1260e53189111c05248e13e803303ea3aec184492185b23132481cb4d1811238655c8cc91f2e2e9a447cb910d9d201e2d88a2d164e177430a838c8bab2f2c487407d8baa01f23cdc66916491b0e77a897d0e3a23444918f508c7b201444745f180e60d6a287c8c10c7a235208ec17910f5026604c87e10c3a1abc08e850f0cce381415186f28a1f047404c848b0c3a1f84357850f076208442f880dd1be200ca2f8c4eb091618740cc83f4823b0264275861d0d3a1bd408e86af0afe13ac245861d0fc22e0c287831f0972149472089db05ae0afa287c4eb091612dc2a38471100d047627580990c3a122c3578849023a143c33383708a1f122c3cd83f59e1e122c25b8547001e11c41e883f4823b1abc2458099109213ac30e869d0afe16043738033150e09fc0708507023907660ec8411042200846d5437d8d2e01f462b864e835f06bc303435b84e23ba419a8213061d0d160a0884a860f0e5c56d428d8b6e1a1a0cdc3671c3d066613c8e9682171abc719810b0de60da46d780330a06066c007410b9c66199c2fc8e730065026624586af051a1bd4085857b180e13844948099013637145288e411b86383c01981ad16ae34b41228ef51242260c73d8c4711a214941d18313117e1b0c41487e7174604566d088c68217042c27589e50c460ef47228d81060d042e72084eb051a1bd424586af022a0b5c168810b0762066418f84b90a4a0afa0ccc36115c209dc2dd816702ca240a0a4ccb90569045614686f50c9e3904275848b0d4601f425b89d90afe1604373850500662a24085811511a1042e357878909d6122c0858e7a822b3bd427586a30c163904245864f00fa12dc29280ff111620a455387830fce0d6c1138e0109762ffc470806d117e06641a28f77001e143c454837d055a1a0c13083a1022a0f0c24085f110f2052455b8a46951309dc28349d98d5e054c1b88ae11ae2059464d497386ce1bca4a0c2b9107d06b613c89128217122c357826f05a21a1c54f810b02ca003c1cf8941035a0e544838df91d3232f428c49418376092464e8cf5172a1bca085c2d104de24cc62182ac820f050c083810b097124864908023091631ac7a78daf054e39ea490c48b1b4a38045fd47a1806636243d048e189de122c67c807905ba33ec27782dd11c201f43514307891613ac61683bd1bb6151c1f0847107e90c162758972851b122c357828d005e00c42bf86ef0dd6248422c845f0a32148c700894113b20c1417e83070d0e2b4c57e8a8909de31b2544c35915112bf616d8f1e95a731d4327825d044a057c0cc85bb1ab200642758b2892830a342bf8940851b1abc146866f1bee1baa146c6af051a3d4a544c4eb15110a365e8828c95131a74245812109762a24795428d89161abc5698aff15fa1a1c2758bfd0d3a1a84327807d1cf60a3425d430d99ae0c3257ec6af005a092c6c48ad30dde15ec3418afc95ff122c2a481fb0d9e315c66b84bc95a71abc5698c269513122c34e8a8909752b7e357857f136d25060a9894095a72ff454f4a4983620b546c58b508ab328b41cb87b887b73944400439d8c76177477a40af8d6602dc1ed802f0b020d9406f80af0dea156413e830b06220e740b08d2c8ab3037c1b28581005a00bc3598717075a125c138851d073a0f0456f43db816e1acc02b827706c22b4c1ed800b01c21564486830b0afe382c01986f518420b445244ad386c216e40db89b31ae2180c34b8a6487b7296405b805707b615fc5438032947b0b6c51e45118b7209f40198ebb0cd21442543c669001e0f4456d41098212050a2acc0570d6602dc50980090932038468c80330a46199c2058b1d0ab1284e1b18dcc87b702dc35980571ca6003c1ed89571b9a00ca1edc66707b6180205bc6b300ae02dc54385b70b72284c06f8137152929263b28b871af91fb62d8868107ae13943f684d90d4602c400c4a1380ae187402b80b7142611845694a1380ae2a1c2d885b90b6e02dc57f803108ae11940078cc71426292257fcaff13621f2c3034aff95fe00cc303800f160709044864aff95520914486800e952b00b454a4ad387ae162a555cad30db12a8623084650c012a1e05b86b300ae2a1c550827d1d2e144c555802d026e19c430e8510956322a476884c6955700cc0fa83110c3a255a550c0570c3a2a1c05b805711622a840168b99151a255c4868e709543015c3598a87016e00cc06f813707a22a566e983ad875a0c4211dc23f0476180a546c241048a180a543c057016e11946bf4a85836e2d0a52cc61d00ad1e6e35980e10f3634621cecb87073a1d960108b848ab30f042ac81f702222dc205bc0b70d661d9434080570b7216dc00780e10a46116c22f8d990b623464509861d1493181c0d88de88ecb3bf402b80b7036e1d9250ec1f3061d1e6e7b3879a92af1ee44d889210c051f2e1258670816f)) (q (ReplayFast.packedGroup 6 0x7540fd848b0d5e15244ba8ea104f6122c2a483911caa09bc5c940dd8132233c06e83bd03aa07ec04c848b0d5e038c17682a7964a1e2463582a71b5d0bb607180dd076207540fd809909161abc3cd8b250cce00cc10881d91e463702071c0dd077a075435781fb091615244ba8519164e267c017801f01c62ae406e86af091607ec2a48519054e075418f812107e20f8c4ba80bf077a02643038a7d069a06c45e5868f1116204c3b88a7f0c7621e4368826311e5037604c88cf03f61abc06e81d70a8e38040ea833502a602242da85b3001e02642a48525164a3cb405f8ebf069a0bb452b8829134a0f3655d868e85db0bb443e43358c3216c404440dd813203744674163964a199c01983691d7d037604c83350a92149406e89148217116c1cb821081bb07ec357848b01ba148c04c83350a92151c0b1810b1e5a2c920b1c00d0822328422d8162821707ec357848b01ba148c6cc81d5066a15242a58525001e093c2db83d10d0e25bc78e8813079a12ec5948e7b07ea02d408543cd89da1a2c00c8a7681bb1abc04c83350a9207ec3cd83cd01ba00cc3338b24879b0cd4286848b0d5e39543438add011d0cd60fd86af03ad09ee635812f0de5075e2458f2915f907560fd827b03aa0ef448381d70bd108960c58ce883af15244c28ab483ab1abc13d81fb03aa0ec41dc81d7044a380425a835b1dd2038412ec187001d08961dc83b10132122c35788e10a31075e13d81fb091615247a4891c83ab09ec13886af1c1a1c5c32785031c02151c28281d5079a03842f841d584e20cd440a81f3030e00cc1128cf11dd209740ea84b303ae36021e6c6af04f609c42818e01066a205428280990e2e07ec3868e0d00660f34007839b127a116471d8b60902b0d8c7a045038e2e02640fd827b04e2122c35785190a3a037c40a8023066a07c428188e1994224f20f8c6af03e2324a40ac48b0d5e147428c8c7b013219b42058ebb1d7d1c5e0fd827b1c1a2472386c2710132122c3578a13040e16e42db870d127a1c5c3cec66700651c362a48391001d17a624586af04ee0d843438ba11bfd14262f1860b02d6258c34645058d5e0d9406f8c5084f709ec2a481fb01320fa6357830d86c23afa13dc48b0d5e07ec28e80d90a32346458b82a706e107ee04c88cf03f60ef42ad848b0d5e0c342928e010a9209ec706819307d22c2c6ff8ac30f6e1794305868b102625f43868f4a87d3142470086af04e20cd41218df884f71e7404c830d0a921414700852503f616042bf855b09161abc47083e900661bec1b3827b0dda362415682b70d1e204c4be88151e950fa61de8e7b077a37fc04483e90bd206b400748e18f3a0c342a4852503f6122c1de84ed097601b46ff8ddb0c16189c75b881312fa295c468479d861a0d84544430d83f60ef424586af061a0e446ff8b0a8dd316c4103430d83f60ef4245879d03f637e437480990df60ef43578363061a091437647ab8c32201a374c48b03f60ef4374879d90f225a444546e98b0215fc37480328dff21e442786ff0586050440d8747014a021458d46e98d5e07ec56a86e7077a0c341208c7b0dd209fc02382b48dd3122c0fd88dd09da0ef463d835919ae2672186c90d061907ee04c81fb119d1b0e6aa8b4d0ca62c3c50a44238df629920fdc5810afe00cc04c86af11c21b8c0fd85810afe122c33488db08461b0c1d883b9148a1ba4290852514011ba655c800f04e61a1c0af8a4b066e248a361c09911c219a446d86af0dc607ec34588130d86149478e46c3884615ec04c86af11c21b8c0fd866911b61a2c40985811c1a1ba432b857f091631ec1c88b950f3a3d8420086c28f3b09c459a44238132238433486af0dc61ba432b879d03f6127427a8a8908451e7647082450cd21abc37181fb0dd2195c04c849d09ea1e7448684228f3b0264470866911b62ffc35786e303f61ba432b85810afe15ec24e84f50f3a0e8c1d8862f001e108c13e87ab1026388475b47ab9dea1f942e088be8f3b238433486af0dc607ec32b8099093a13d457f842391b62ffc48a868b1662204c40c84230fea231c2f6837f07561e743d58b2f0892290a597c71d1dea18ca57fc8e1048a1abc374830d891612dc63d84ed06b20c320fdc54903f61b2c3678aff0446194a470c5810afe23840194aeb902a214a470c8e10a9202643578b2e922b236c50048e18b0215fc01985810afe02643578aeb11c209d41c88073077218bc06b804f004a245450acd5518b637ea470c48b15d63d242c0857f0af602643578b9511c209bc48ac3671669238648a85810d5e364c5b383b10c5e0fc41f1800f142a23825b3c48b15d607ec3738f49122a15ec5ca86af18f63d8413782b50d0e06cc1cf800e95d724543578b6718ee2e0c317805315d52e162ce868695d715ec65c809906ce0abc57582e09707026400580090afe122c3578c7b1ec2012c208842f17061e6437d819a97071abc5b8cb390da12d9e48a85810132122c3578b6707460ec418f862f001e12e45d38cc907c62d340b186d117fe236c5984b6781321abc63d8b17021a2d343688b2f86ce2cba5b0c62b19d52d7601083b9162d24562c0857f122a00ca59ac6fb1be5245604c891506c61abc597c6fb0dd92c5e24584b719a231ea48acb1706c61abc55a86d11c2e0cec19e83b916ba245463e800904fe) (ReplayFast.packedGroup 6 0xaf450382630b1e204c4088c73185e1e043e285ad0b5e0a1402e8a98847f09bc11f44a797b61fa452640ab9cbe0da4055411790361f7c40887c50ad22fd408b8598872f16c40ea823d008a1abc5868497001e09bc2d88099036e062c0b4888d03f10a9e0d88bd4815702ac019423f81222a7a055cadf01321abc4b08f910156142c0c1800f1c92352a055c26f12c206c47658e83059a34340558ccd03b508f60da8099008a1abc1b8836104ee199c01980df0f220c441d68161169e024444d88cf10f2213c03186fe83e307b431b41eb8b7206ac5a140cf919e0a9c45f4045813201141cb8056808b233c067802d006206d43578045092207ac0a9897306ce36246ea8daf0802366459381f10d161a3c46d82bd1bfe36f443c41f1918e169c1b38031005a1abc4b98d891baa195c409871d0c6618ec0f8881b0e8e20643fa88c70d5e25cc32b83670132236c2f683c31296021404a89f11cae2d820f8cdff0bb907ae0228491019e00b401881b50d5e3734334824703d607641eb894a808b011445440cf847a0d8c0da8045005a00c404c80cf06e209dc6c48d71056a0adc042868f10361d1c53988a8808b233c3578099036a01141cb84a702a61594260889b118e11d4016803112e6362411f88d1111607c42d3868b0d1e1a9c30882b710f2254c43245658aca0e5c02288db0d16204c4be8ef50dbd15961cb84a70132011444c853b913e225c7c18a62898b3b7428e44a7808a08f635781b506c63afa022c4c1072e02640168031036a1abc02281530536231c44581f10d161a3c53a8611056e213c11e886483e300b401880990d5e20440f88f1a888f32340c88b051d0508f600b87a112e507c64b9836704de362409c82b509322c2209cc26f055a3e3415a4045808a233a067c271067207c2022c363072e00c40da81390a7609144868dff008a231c308823d10c9011609c8363036a14ec122890d1bfe33dc32b844705c60e5c113803109ea1a2c4098819103a25743fa84a7118e071c43c85690aca169c4df8c2b0e4217b43a784c5047a033c022895110c9129e22384750d1620443e2813906c61abc2648085005a00c46b384a68a770d8c286c6af0de504e6223836309820e5c04c8227005a00c435788db17fe1a2c40988190fca25743fa850d0cae36241228cf7121a04e429d85ed078609dc6b882b50622027471080b3016218ac12f453b917a293429d450d836a143229dc8bd10ee15a42b28ae7185623f209cc4c1027107c635781f08a27366470d41f183e22054480450d8d5e25ca11ec6270fd608f2223c09911350e5e0da86af05ef0d9c6e641eb801616dc3048497072e36ba0f3c6170b621ee20dac1b51bf1072618d8813102226944be87710f8a03d468886450c861c6c0f3877d098e09ac13481c883cf1d2433b848110ea07ac17b41c9878a1bf20dac57b01321abc0da8057015e07240f388bf0b42222c768887904c6111c43287d70f06066c41486f5173e2342281c2d7158d111e45486690ab606bc1e18a028393026402b86690391079e168826f1841072630b85b11b7506d6467857b115206d422381c9118e18445998864839315ec0da84470132089c2c0857f0ab61abc44d8ed1118e1a2c2d388131032204440d881d0e1e1fd43e287df0e2624fc2648cdb010a09bc1b382af0a060ad406e82b7059e222c0ce8865109e050435281e7039234dc12a8a410e59140e1b182711be60ad437d824119ed06d646784470a0619a42c0857f0d5e14340da88be8a1b184c43283671cbd140e04c857b088e1a2c40887c50ab6226c454850317e906d62d88c590c3206d43dc8e4907a23a3a281c367010a09bc7a64447919e15ec28680990ab61abc223889b1da222a443c88c7140e169c40887c51e862fd4445808506c6140c1b186af094f09dc3438dff16060ad2223c8db0d16204479981398d16206c3ef88110f8a20643fa88130f0225743f28bff044e0d8c44d8ed1115221e445f88c7156230ac5ed84c9127e0af45738f0702720214253884f088e2192286c8cf0a1a19a404c857b0a2606e462c451390f23b4445f888b140e16847a188108a23222c2d08f428a1b144428688ce8a231abc1b185030b0215fc30c8511150e09fc374450d86c619a404c857b0b0215fc2ad850d0c1621e42888a87121a090430383c315622a3c503450d813219a42bd82270ab61a2c409881110361f944ae87810f8a1f7c44d8ed1115221e445f8ab117b614ec15e8ae707863c1c25381af10c9129e0bc84a7094229720d7c621035d141636789030d95140e3428513123639221fac703069e30921f8ce090d190f8e0d88e048217042c29142f983ee311a0e9c36303a50bb61b381b304f20ad2153c61310c907ee3db8dfa83ab1abc61340e38c4e38c206ec3671cf9026606e81d503f6026424586af01c60ef41dc82ed054e1abc1de83b905da122c13783f10d0d0bb618f848b0a9225d428c82f90d85038e06e81d503f6026424586af01c60f8c592826f0d0e0fc4176878918d6151c6d7839f19410fc604c86af164a122c3cd86670b6e17ec10881d9056a04bc01943e389161abc1f1815309161abc2e783f11c02064c04485e50b661edc4f243f189161abc28e827b1ebd0f8e3d585b10b9e2b7440f800e85db026407181d503f61abc7af8a1b18d61bec37840e381ba))) (q (q (ReplayFast.packedGroup 6 0x9b2093c52d08fa157409343338aba20d468d872e83430b4413785bd1dea18fc320847d0aba16843bd84f113de1bd4062852d024f21cc27d888b017e1ab419c8243061e1a2414b40c585a209bc38d871f1a36234c2ae872f083a3a8c4638837107a06740cf81a1154e0ab41588efb038e0d3404287270e0a04ec0628126863f182c4f0431d945a1042186c13504790bae1e883b307f10a8e01289850ca10a6e34186850741096e2cf8a04847b161c003858a842b10ec2aa421188ee11d445141fd916a329445441e787a20eba0ecc67f0cf62d440d88d8a83ab094c1a7878a836b16c457641ad84e20a64678807b1bb104e627188e882271aac18f40d9800e15e41eb88b08133064c2ef404586c21bba003c6af036a001c04c805701b202bc08986170b62201c02284910d0e14642918139183d011604c800700ae03640898617100e16c405780451aca075466f8667035a04e41b486851c9229245a781b71eda34b44fb41ad8b62185c506892703cd04e604c800700ae03640898617100e16c40da86af0a32148c1e087ef01a6176401241138132001c02b81b50226124417a4113822606d435781391659058e30f8a828273001c06c8099015e015c30e81390dca058c2398e4914f22d3c1e18085115223445cf8c231051058e09c86e501b2001c0898099015e015c0da86af1456366c0178163035a07646e08210835b18741e885b7149237a20b1c08f12de0f446f44139822606d409c41539dae361209cc6af0429044e08980070132015c02281b50d5e26dc019411382260364003809900ae01140da86af0dca187450680330d020f8c5158d9b0859044e003809900ae01140da86af0f3a1bca06cc1b50d5e001c37a86ef06d202640038057036a1abc37a89b7008a00ca003c007119d02c67308cb08157037c1084007815606d400380b11bce036476940ab815603660da80070162036408986af092206b401780450272283c6fa85f48273001c1e980b082271244357837104ee117c08940d9813202c400381b5005e124402286af0272058c6f3815303fa2d5c1a6823d08b6114c1a3894b1bea02545b080d91da908f63c48dae82c706d409c80b1000e236c04c8491008a1abc1b0837108be118c28c894b1bea24042a78085012a01fc0408f98827302c400380450d5e30f41ef8667129637d41558db881e7024c18e40b1836a001c0228033016212443578133025e042c4a540b1808a001c0198b570cde39bc730894b169e375473840679dea236c572400780ce06d404c86af000e03cc186829a800f22a412d80b1036a03cc09c8067008a058c347868b056e0e5c1e6800714ea1844137802f036a054c35788db0cb239245858dff047a33d4046883e847b0264357823d03220f046f68e82800f0f3421f868f08ea026478a8757111226ec53a82c71052208c3e387db10c61ef41998a811516016457a8bff117a1c541d3826b04d2001c38387a90e822d620b1c13904b602c40b1425b80ce234211ec26f059a313457a8681098907262dc880082c7204c4be85391d5103ce03380f28273019c0588099036a13d4449889f110203cc0a988991d9e058c29e853f0a76072416482bd058e2114437885b04de04e20e4c31b0d1e2dec0e4864507ea266a0b1ca330ece21bc414826f134a1a3c53182c9058e225c422885b027306444908f35022f01ac6ff40f3808a06d435781628163019c055c1b507d101f60c58e4880cf233c4548067118e02640da80450b4e0fcc03e8153111602c405580f30c22236c223886481e70d340a9809911361abc07982eb022e002424c8cdd0a3a102c06b89851aa9045e13780991bfe33940c58659111a0a8c76340f38132226c34588190fea222c0a9843f005e1abc45f878901e6219416680d915e2195c22f89bf1b5e067412d87f081e71a2c40987e5149a11d42d3877d04d209ac40e871310321fd44ae82c717d603cc00e87b5022e35441c5411788da045a06cc2cd1f2233940c181a91d0633340ee40ab836a019c74280ab047a236a058c8791e362f8a055c1b51d0a222c017809900ce1abc345881910221fd478d823d0f1204e203ec1b500ce0fcc01788c70132011444d837106c2195c231845901b221e450388131032206c4ae87f50e8e01f430880ab10c901f613b8361013226fc0ce8d71056a02144f882d3016202cc1fe83f700fa18aa1f9c1b5008a0e5e6d9866f1d09096e00b825a82733a1451f8138847b323413780990d5e08f4480854f0a9a1b240c983f3053a012479642eb991a149448086c50c7a347211ec45f1bd6146210ac3690de5044e34381130a45036619c8cf70f220364070813914a605845b2411381c237fa055c8db0c1601140da80ab0cde1432055c6af1d0a117c055852512022a2c41983a3131902ae68c851b1bfe246406c898480cf06d404c80450d5e13d411e889b1152233c4458ed10a160a041cb80ab117e21942d082c714be184c639881310322074253826b04d21f944ae8beb0e26044c3338e85069a03cc38d87090dfa1ce41d38aef173a27cc292863b00ce1b441898cca8227297c40e871310361f7c40887c510322fac409871d12ba184c25388a9058e16846398db30de6195c0198113047e213c0a08b3b042a03cc5fc878a842b0d3c17588ef123e1e343818a430429142e2f38f8f10f2) (ReplayFast.packedGroup 6 0x122c3558af681c31524355800901c109fe1df89851c310386245800701c209fc68c8c651732162c6e483ac903f1e8459e864d19c5203e13b8361008a1bb42328c6b0cde37cc1228c4706220cf402780e48f6b1ed44a088408f6b0aec16288568f6706ac6eb41cd9b860f7c53d41298a0a04a40e647a18d5a38523b1c5b107ae264c492849509c51c662028e12839b1b3459c87a080270ae43d987b50e061c6412a8013039a1d8c4ae8781132220e2401c6ed026e2bc204bc097001d138e272861d07ae0bd423284e28fe318744ed47eb876e178a3f4c24107591f862b78bc48f833a040fb46df86821b7a3ddc87117ae159c003887e8d1302346ff8689001d1ee61a089848f5734045e247a18d96203c366479d8b6a065203ac075059e0a62253c4a70da11e6e003855480df01bc00740998c9a02623c5c46504790e2e1c582968f130bac1e8847108b2264a3c2c6230545174e2e984bc8eaf32dc1438cc10516099c1948c68863f0ae40bc860f0b3e1f943c08ab70b8a32dc1438425074e19dc18f4741879e23a2396c26f05ae30146b789d302111c860048a791702337a38bc62105aa1bdc34f470f84e20c3a24ac4950926003a1e4c2d10fe22c3406a8f3d088e0f22125cd1b0c5209bc4b08e5f03623434099818d06d6327c1258a3d0c0d1c3647b822e8dff0d3471746f1972e173a36fcb4d0d991b0e2b08ad080e301c400746c196d20f32357c26f05a233d40168133037634b2353c48f091a003c34086a5877a038a271c4d909c6135234bcbb3155219c423184d48ca3123c246800f03161e12327c221032d18c655087b88beb186c2fa46038c062d0c33845f58b6231321f5c3eb0c0d17c629888a08b0b22d44548879109e23442ae81410a562b22265c6a31c8a2eea0d7c5830b0a0f5c0d7803287c70b3c60243b586ce0da41f18032828b005c3aa8095154604ac0a243a58db208e436e430186261db44168c94835b2cf42578e2481ab0ce413881ad076a03541c881ad001206fc2fa8f87060103561c881ad001217c418083910be20e940df833904e2132c00c81ad01aa01244c28299156a1a5c34c8555086610dc1ff430184e20ce4356830f0602007c01182170aaa2ad22fac391035a002413883390d5a31c4011801f0aaa28522f8c1ad074a09c419c848f00e62b0c14c81930d322cf425c4391835a0e9437a80b70ca2346467e8a4507210ed6039839985a20a62109c47d09f506b60df82710672084c55a81ad07320ed414c8b4d00fd0ed61cc81ad015e084c55a827106720b6c1da8b4d1b090ed62618b4d07690e661d28271067217c414c8699073117c61098ab50c9a0ce40d681bf0d5a3e1c18082d114c10e660df833904e2132c00c8213156a0e943568299192e1a5c0c585db0ba2003c343839907f506b61098ab5074a0ce42f889850c9601ec0d68c970d32176c25f45f18be2084c55a84eb0ca60e940df8439086a2df42fa80190c621a5c1ff460589d62df22f8c213156a0ce401185f084270e9437a81bf04e20ce435686c50ca2330c3028b3d042635a2302c15302b6084c007864f021e181414c85b30d2e1a2668785dc8c9f003c03f8025053231c421b86970f810e9619c86ad0d9e193c1d280070ca3152405b464f86721ab436686cf0876072c13880090c0a009448280491b0d181600f810f18e10e9619c86ad0d9a1b3c21d81cb04e2330c10b8b3d004a054c087815b18e106fe138833905ba0a6403a8297037e02bc03583b50426056c1d284c3130e07da1dac27106721ab430243a584e20ce416e829900d601d40df80af052e1ab41d284cb0316064c4c2800f0b660ed42ee861719ea024407283008487090c31ec15b16c918c613883390d5a0a5c14c8803098601ec302ce2319ed17d613883390d5a0b6c65489d5053201cc03d890501ca00b409781f719ed17c616881ac8bd313841eb861d15f217665dd825e89d30b443f041cb84e20ce435686cd0d9e261432681051dae062c1804109839613a4084809507da136a2e7c33f0d99161e2dd8b928b03186c2d886048aff098c4c4457b995e15bc58a456980b218c223fc47f14d9159627889cd05ae279c3738be68a771bdc4f1450d914214e446c450b84de3132271c4d3026a1ee2262caa10f7204d426c42158a4e15843dd4129969a085208fc11f0db1042616e826f0eee30140948108894f10dc14e8ed7096a1552230ce11097111766248c5287b7007c2ab40479002011c1ed444784de0b445cc8b371a5a262c0db8e3700162e52205c1d9045e147429084cf08ba0c321faca39000e08461fa821111250fd61088b5287e72a4442343e986361afa09cc2d70f8625e404a813904f211845a086c087cb122467383e502710f366288d9706150f0627089ce875f1ab470b8dd306150e5e13e8a1c8717064c012413d8a5a04f2199c79f000a0eaa192c9e91172149c44f431f8f021df4620828b04ce1bf4194871a8343318c03c86c918b6049e1dc84be818b031447d8864818b0c7c27882d70fca1a8c30585a10342170c18f84f113de25f413782d70fca1a8c3058d2711a21bd42de877b024e16840b58177052e031420a8c5a863f0ccc4698e4b11a214ac2de8ef50b420a0423e855d11f6219418f8d1b118e2d7c6d8882910461f9c3b785c30b820c9427c84fb02de10641c080c30086)) (q (ReplayFast.packedGroup 6 0x6fe06d8a9480eb09bc03a41ab892a29420d0c26f07c503964b7808e80e71234072400f80e6003a068c0d1001d036e06d800e80db01b4007406b80d6003a025c04b001d015602a800e809b013400740e5891e003a024c049001d0146028800e806b00d4007400b80160392004c00901c90276004809c833f09bc1f180951ade0da41b389b1177e06261e984e709b5050e0c2862703b90426346861110c9035e29382a0818b00442c240bd8022213a05dc0d7001d02e60378298813f13042ae8eab011b001c45a408380f23cd2009c52b0d85004627889cf10ca00446b2801310f222fc0bc82b90656140c463860f0311004e6b288bf05ae004c00886b709e2140c4ed808d1152020c0a1408d84ee0b5c27883e306c22b32009c5030026234c00388b505ae359445f808d10f209bc06288a9012a35bc0848565036633d2046c8651116004c4698d65117e0b5c00388b50022140c46382b90afe05e423e8477169622a444d852507ca121a041c0bd00ad004e008888b004e21e416e86d50d6e13c4566401191a2004c454801110f22acc0df86f50e59004646880131152020c14089e70dea3b7c46889e70dea234c00988a90106219415c828109e2140c02788b50ac202e4130809505ae3594046809f055e0ac476c8487117e0d340ce80110c1605e43b086dc817323444f386f511a6140c02788b50ac2004c454808310ca0ae427888c7012a0b5c6b28277013e0abc24388bf11360d34305859f02f2127c782409f8912025416b827711d202e41f68486802723444f38503033e21e405d8057116a1304768889b118e1bd44698eab078e277429384f10a06231c04f82d7139e35943518865117e182c0bc859f163e0ea41d3801308da11ec3ed87d9063e253c08f419f89e2140c0148d59117e09bc0d080570287031445a40bb898213c4281849d1aca22fc16b8bd1139e1a8c37a88650c163aac0278bed01750236004808d19e902ee0bc88d3118e1074751872f1276067c41b82670fce2a9c4958c17038e109458340b9855e02ec05c8f7f00ee050a0c4cb9b08b9058e4e5828282a704dc4ab411387ae1fb453c849500fd03e62458e01096e12e431783b90cd9034e2758acc816f04fc2cc40ab8d062c4c72a40a98d6602aa03fc4e31369014e30f86f71505013e054804f120201fc07c833f00a6063416d8ea5053e09d472d40538152015c30e805280fb0cfc34d86950de1014e03f80190152013c480805301f20cfc0698057000e02dc355807d04de1a1c72a8f3d088e37847c385fd0a26148a029c04f0a9a153c48080a900ae001c05b86ab0c2e16c432685dd0312392434381131c92001c029838f049e22c2029ce49063a003c029852282272a84458838f011d03e603f8007015202dc071c0f911a5036630b809881a71a1424b849904ba054a027c04f00ff02a4281805680fb02a402b861d09220bd43f680d8809f02a402b86ab00fa002c069807f1d1a12640058009000e02dc16880e3008e013c30f840b12b1038e003898b126635dc4e8407f80fe01f424c80a900ae001c05b86ab01c614843d2851900a6013c06b811282730b546434113800e1874089821f047a2cdc69d84ca822727ac49840e3800e02a405b80d300fa002c02b86ab068e36640718ca10822116c216861f0362181a071c42f16e1034e03e80a900ae1aac069407f80fa02a402b86ab00fe034e2d88c2680ff1aac36586cf044601f424c8b490152015c00380b70a0a21b432981630f4a10e421a89e3085a162a03ec0a900ae39540898007016e1aac03f861701a626147bc89d90da2177c343807d1671034e054805700fe185c72a811302722a140548057022601fc72a80e3003200842388aad0152044c03f80570272185c72a86ab1ef606ac21580d312ae2d3a0d5c1130152015c72a807f0272185c0038b990e4104e630b8e550d56003c72487a50a3218c455083dd0479038e05480570c2e1aac003876301c639243d28519154208f2071c617030a07ac0d5892501c6375c1f386710476077a03fc0a900ae39540898007016e1aac03f8139169a1b44081851b0a42124424b8b99001e2aa43d98ede8273001c05480b700fe015c72a81131dbe02a402b861f000e02dc7bc86ab16aa1a1c10f8e4903d606ac3388dd680ff044c0548057000e02dc355828d00fe3de409c834304fd0a360108b4d1aa904e608980a900ae001c05b86ab1ef204e413fc00f092e0a3209cc1130271087e003802d1732147a09cc6ab0152015c00380b71ef216e413f41138152015c00380b70d5604e4368821f022600842068b3900fe003c746830706870b6c4714307800e02a402b821f0226103400785b90d5604e436880b716723a3413fcb550791087e0548a58827302a402b8007085e1874089c113060e23fc18e412187ba2b6a089c45f0ce232840168e550ab10386086821f052a0d0a054c0a90c0a044c40540a9872202a4275883281531aac2a4848b09de12dc090806d015204e407040a989de048403680a9117e168400388d3072221e4355854909163aac13f88490e5e231c20e8837106a1f9c38e8b5d1c2e1b4431d8ab70c66219420087ad0a3109fe3558549091613bc25b812100da0386007839515c102a62a4848b0d5602a427784b7024201dc13f40a987221aac245883309c2038405448338a92) (ReplayFast.packedGroup 6 0x19642d9806a8b0b1b4c670807b1309035e2b180d68a6f1694278c2690e2910ae03684ba83fb1bdc4d7802911a610ac30e81fc885334843318355135107f602b8bc31dea0c9440b88d080ff01fc1eb8a79092900a601481fd0dee20c20fec1fd0052234c02dc05b1dbe02bc46888791152226c21488b483fb14dc014c8d30052013c44d805b03fa12c63de852283fb20dc12886d88053013c46980d50c4600a434185b10b6a276c1688cf509ca02145e189fd106e1f240fe40298c4602643c28341149e188c04c8785004200a400c818b09621e2413789db05a21abc67a84e51b9d12c6311809903161e141a0806f0731125e03684b8825f04bc0044429865614c42b78aaa87d339ac18443e780320f8a1e3c6f717f90a2631183bd12f602d41444363876a0b540728b50868f1ac4018802d047a284a193c3b51cbd095616b834682431a0c2dc85b7001e072203ec05b00fa195c05e88d3000e22d409088d10a56095443c8327144a20a441687e70f7a1f7c656889b12f6138424483c705aa3914358837115c2156c2ce8bab08d20ffc1f183a31dea12c445f43278cae048400380c484ab016c4698007116a195c03e812111a214ac05e814104aa22a42ae847d0b2a1f6c4be877b09f213ec31680bf07d21afc6a1888a84ab01f469941218dea352437a869d04ba1a7c00388b5002204841b082d509d6085644d85270f29048612e834d0dea1aa40088363181e3b52031c0190bd1016e02d88d1009e22d405e81410ac2095437f825500b6234405e804f116a01f420e8063042a21e4214888b0d5a15840a08657024216543ee87db0f921dec193412184ee048427084891d2e3c2c0df83e709b10c9e13b88a903fa11f45b7808509f60f0c5a780bf092e0eb212ac0bd00b6234402788b5083a085443c8429111615840a0865d0cbe14b429484f10b8e1b743d8871b069a0c9c48b886504aa1f443cb87df185113c620e84f10272004400c883b0fbe20dc3e4805b11a2018c02788b50ac202f40a0859908d216142f488a88b0b004400c805b11a2013c45a807d157a2dba278c4eb00c510a65ef8a70842b01f403184eb13b5018e02d88d1009e22d405e889b00c6035444585270ac21eaa031c87900b6234402788b5113611dc10a80bc80b710a444d80bd09e221e4031805b0656222c05788b508ee14c45138c9489e31b5427844298daa10a443c84f18d6e01f421544298d6e004436a807d050213c427085850dee10a42c5869e89e301f436a86b70dee1a72051c5b70b72003a03ec07d0c3a107203ec8d301461bd44f380a30dea351c03e8623117d01f6051865704ba0d844458b1d0dea1aa47a98bbf1006013c2de861d09e20b444d686df09d601f46b581971a46027449944f190f222a445a847d09e10f1e1e382d110f10b163588f448147187420e88d311a2001c45a852b0c52219431180bd117e3bd430586b9189605041628829105e21e43f387450e2609bc1688d0502d627e414b805906261f441bb81c3069a304c05145cb8c4228622e3c42d0e4e0db461b44b18b8e17040bc88650c1638fa214c0af09161acc57086b7000e1bdc05780bd00221a0c25885cb085112c605e8141015e122c003828100220d642e98525144a20b43ef85cd096212ea2e6c4e11d561652258c4b10d3a1a842e6837c8ba70a040088359015e122c39244298d0602bc24586b308521acc19585251c022894628882f069a36322e5c6b306560a0435b8359079a0d341af835d171200cc3c98c6512fa2b5a2d1c3590799162e2c58007078f02f44458263190a226c19582810d6e004415b88b50a560b545a58c81078e0afa2c5c88b11a60b5401343e3877a188c27583e28aef374c374439984de0e622b9c6091c4e0ad219fcb3d067e15ca1c8c5b5072115ce2a98b3d130a064c2b9829d0d061fac7464573967a064c2a98985096a15da253c6ad103e09c42b98b3d0a921b140c984a7053a15de2f185d7072115ce13886ad103e0bd455a89850c961be403d8ee90ba62e4a050c55d01423292235c55f0a5211ac2c845698d620c422b2c6b306210d8e37586ed06c62efa291c8b5017a315443c41018202116a28fc0550f3113c6432857f118d138e2db8f0a81e72efc63380f30065136e4fd86bc89970d5c5b9449f859e318224cca7b1e160aac2db8608892f06e42e585a2891f0b4c04a870d045e121e1ee808e88bf02540db8495134111762bb8d1e88b7116c096800888b73dc4096800a85e7061c14e403d807a0bca223c9d70cc2323a217cd8b055910b62b983570db9036637b8aa48173359430b80d904de0b4428587850cb2006401083410f1202e2215c6f71a911096168826f036e0ab4499840b826602721f3c78f05690f962778d3e832b05640ca43e387fe0fec22a83c9877a38f423889c90bca008c3ce43c782d615a21c8c5b3001d0e3e16a8acc868f13bc35143438ac227f213fc17304fe310218fc1b101ca0ad218ece8d05390c1e27287f085eb2ed40c5807285bb0db436d42a1955e313c47e428d86aa1b6a0a2c2d309ce051202ec26700ba0a1a13fc6730cee127a13dc5b70b723d8a13ac4df1bb5034677089b31779025e04b80d11de5097637a86a90dd9093e039868684971adc4ff423b800e203a10fce41049507ae35b8b9e83bf0a042ea41dd826209ea0e3c2790efd)))) (q (q (q (ReplayFast.packedGroup 6 0x1974000801b027e1112000c7370e6a1d2c512882d0fbe208c3b788290f061b741ab83a506560f9c000826501960a1414184fd00d205c422043e7944a208c3b786dd06ae0e9419587370e561d2c11584fb0b2e0f9a1b1c5a309720d8c25d43e79902099c065438f8d6e0e3a1b1c4370aae041448443238fee0f9a0e4c42d0ae21c9a0aac5b90b6e01ac0e4412f8ade253c3b785750e6e13ec080c74b0195016e097830e8053016c281805b005204040aa831b93722efa0aac02900b60404191831b0de619ec0aa43238cce19a47378dc300662d3c73084951962121c26e431b9b8607360e683df092a126426e41018052001c45a853906363254189832302023aa2191c029000e1c2218dc539105a1f7c34e83f30b2211a4014882900b6001c45a84770f7a128c1d187c906460f0c30e83631bd109b668984a280b709b4014805b000e1adc0628301800e0c6a136c53900b61a740148007116a3254416824b8fbe06ae54880bc823f030c136405b80521394008811f000e14e424e89cf00b60b444ed8d6b0c1605ac18d824a80b700a4003853900b60fba08fcd650b7e00a400388b508ee14e424e86b7023e1ac413b83610d8208dc00c862309ca06ac34086df0746128c3de882907dd06ae014836104ee1ac400388b50a7210c457081ab0b66156c5df8f0b1de60ad405f8241186a0c04623411f8052001c29c8a5700b712c44144029893a047c02d8057005205d62588836805300a434e8ba900b712744698029023e05d435b805a82eb1adc38b411f8d6e047c02986b7093a07f208fc6b7093a07f424e802900ae084446982d105021a7408f86250b56142a08fc0290d3a14e445488fb109e2024454849d00ae084445a869d11a614e47928a67069a262c0428175023e3792014c49d00520b444bb86b703f900a635b853b005220a43de849d00ae148a014c2370a721274014841089530e8c2544597807203bc0654445888a165a2d5c5390b3a1cbc2d58878823f1f1c3e4895d106e2a2c25283a7023d1cde21683a511dd1cb66798798888b111447c40b589d602d2392caf519e917de0ac81ba892719a46078bbf0bee390a218c6b108610d96358802d06ca0eb2162c5b309260b12139c2731a2d0e66081845a820304041cc431b86260c6c1cc888b02030d844ce810113151c3600380d28e131adc06246ff8d620112257c5d700b21a0433e84af0bc61b440b583131a721a321cbc67504ca099c58385c481d3154459e85490d5a385c07483968de31a0425c421986a6329a0f1c7230ef107860f0821903c51bae1968d3716f5036627580d88dd312242708ce71042155a36fc0890bba0ffc50b86548d8739141f046bd8f9e26f21f3cd6507cd0a6e14d8dd28d5f00c4016823c8d47043c1a0829883471cac3ae81a288ab35b425e440b8f4e1caa13cc27908150fee00786af1b9d0f861de83fb07fe11541f08c5f1bb50f8e6e186e50dce119a05ac3bd0fa630b43118c5f097e1a9c05a428987820f8c1448018831f189c2a9818e8643189c1198321031f26140c741ad835a01ca2c1c58318cd0f6e01183da8d43060c765449f84de127a0a4c3610292267234fc00f09711a7604f88a884eb122413a469b91162f1c42745d7897e12ec59e85d700e50a2614483e282ff1a140bf44419756105c22087031d3502d605a80188d2b051c00746738f6e12f2338c6811c5601ca336c1910c4e306a070c0e10bc5198e2a88c388cc33c8443f464d96c609045bb410b8d4e2f7206fc48b1632042c72140a98152003406f802d0d6609dc1af83ac8c5f38242e9441197361ae209bc4ed097d02a624586b31ba600bc05481370a0e1e94208802101be15940df81610c5e2de409a84bd096e193414882b28c9b13b46b64643975e2352318c6450c861c6a314c8ab1d4e157400388b68c3f140427e822b0a5a1c7a30bc86711823e04464440b8562102c15646098c22231a303c531113517a623b852712cd123e5cd8b5e82731884247407f89ca18744ad813900fe39142f487ec838f0b4c0e345bf8c4634ca2c5c191125a17920c7cc1b031e2cf2215c5b50b6610aa213c26f0362397c16689611b1609ec14c43b78c16177446d4385805e0fa2190c4df077a1a9c410431d867e12f41df83b718b60c72160c391097908363138191052e1a0c5048e8c840706942c58af4834b189c285417f9ac2060c039412b8c221a32083c48909de1f0c3bb812b020d03c637a8028819b009c1608c30804f0a041018479004e06f41c2877112fa0c8413189491abe1af410684270e121d3c07885bf0002052c06640278406009c0bf88d70f0225f419082810d7a3c9c0d240f1870a1dc45d8814b0b7d009e4be83210d7a0e143b883531762277c0a580f1004e16fe1c2897d1abe083419086bd084e26621c2c78102fe28ec46742bb916a325444d4203800e25f410141539542054a0bfc17f12fa234c0038203944222d2013c1bd004d05fe1318781064205fc44d8a23017905fe4be88f5144a109c3b8835313be03c4131820306421e045d883850e3e1cdc39187590e3600e402c85250daa0a04171849d165601a415d892f029605fc0de8ede82ff05fc56988a8870b0a1415d80bc82ff16fc0bf438387060e12302c535130117f624a8a968bab14942e9cafb0d7117361d88d3f097516f60c78c1a8b17) (ReplayFast.packedGroup 6 0x13e427d87df0af616542c880ed17e6105c3a4871a80b70004468801b00b61ab40578277049e03542758205003e16ec22283e480b7000446886ad015e09dc00d824f01aa16c414487d309d6188c361401b8002234435680af04ee03a400d89130912054c05a401b80022344356805b109216e400d861d0e422d0c1ae8a8d05d63bc202dc8d3116a158400d800111a2234c397805b01a602f202dc8350e3a016a069c277067a0bf422d82b4817b000446886ad01aa234c13b872f106a20f438e871300b60c4c19e80d306220d3443c8b890179034e057827702ce049c2448e3880b72ffc057827701d21ab43688b4d00b5006e00088d1015e09dc0ce81b702ca06a471c8b2100363a8c060c115117d006e00080af04ee23440b28e39091206dc07480b4800302bc1718277018203bc35b88d304a21bdc5e8800109c222d44698b9b1c9a20d436c8de5116a14ac35b88d31452208c4a7899501a60b4400d887680032e6c45a80011c9a20d2000c69d17361adc46988b5093a1b741a6852b0d72000441480850f92374445a88d3194a0362000c69d1736234c4c582af05aa2d7c411882d0fbe0002077c6b7078e02ba06cc8a71c3a21c456788f480031dbc4a787b50a56164c29580ef01b22184452847d00010366295817902e620fc09e816281831adc06c80af815e08da000ca2506560ae44118aab129e1dbc32e800109f613e407787370182101c0b68700815f044c05741758dea1bfa057c0af0422035445a889b017a21e434e8e748227035405788b5022601f411d88d30ac205d444d423791a200a444d417582ea1b62089c61d046e044a093cbff070a013c11d8bc311a61cbc41a871d088a1ab413b80d507ca0c7402d8e1702c20bec156869905ae0e2c093405b80fa013c13b86ad0da218ec6df805b06110f96006848d049e0e5425b83e50979111613b80d50d5a154c0748073049e16ec27580110b99108623e88a8870b013c13b86ad08422cf42a980e90676093c36685bb042e0c3c1c2800a88432f4413b80d50d5a1b2c4478b4d084108ee35686f5047510862758679097e0e2e6b68d3f063b16ec12742e987220c72172c26b10322fac40e871310261dec18c82e505d2287c210837904a60e2a210c5010b1a13fa1c5c5a110261dec3f28421071507562d0881917d6207438988130ef61f94408814103aa0ddc18c838b04561c54174826b08431c14203850109fe158c2af8c7f11f90e2e2d0881b0fbe204c38e87ff0e3e11ac31f84030cca18ca102cb3d04090ca615e8c6e81f7107c2ca871b01f60ca4142433184de0ac46a28cf4863b12f418e83bf0bb635520abc32b057a28cc3478b7b0a7e14f440889a50c8a253c0ab870309960d54198429598ba099c14a40cb8c1a167c15e8e07019605ec13386d71a121c041bf89c2816f11b42c880b70a8903d63758727071603d420f871a871734a4210875e80eb0b3c1378c5b00ea0e2a220c4df18310b06340833f077e0b0208bc5b50b62045c73182cf0e4910c61628f7087d309c4167836100ea267422d82ae87cf01e478143d58b661faa1e4cc51075a2cfc1d0c6af12e50e3e133870486630cc42b588ee8663204c408897d129e0cc436c43258a4a12dc19240e98aa603a21c6c10300110d960988364840b01cc73f8204866b189c2de406d80da003c17041c780e639fc0e3431f859e1e447c38c9685d709dc1f482a787320c4214ac4810ef9080e0c1829500e612e20f3c6270405073e1cc8308832b233400388b282bb125426e415382ba096c1de86190b620cd44e48bef0216073c7b1831f032a05740e781530aee079c3e582a683cf05741ea88e6839f18641de815d14220f4417581cf0b01054e0ae86190b6227241de833517de042c12d8195071e079c2d883a10c320e3c0a981951bb613b41de815d12be272419a8bef02160d641c682a30a360ed435a43a182ba03941d0815d0c3216c44e483bd066a2fbc085825b032a0f240f3c0210c2a01c435581e715b90f2630c85b1032a376c27683bd02ba257c4e4833517de042c619831e874316c40ca8686871f16c40ae819501ca1a1a0f3ca2d0825075e2ad8bc30d6638040eb415d8c3216c40ca8ddb09da006427583bd066a28444e482eb071e261459e84bd00f601c40ae82e103cd0e3e1d0838e85d706541de86190b6227241758add08a638f21d0c619077a28440c58195066a16c44e48bef0c2a12f41c68add001d0e3e30c85b1032a376c27683bd066a27246058bef0c2a11520cac68503ce065430c86a70ca20e3c00c83a109d60b821d0c3bd0c3216c42eb86de871f06541de83350c3216c44e484ed17de12fa0cac6a7077a0cd430c8a110ca2065462c8b450d0a0e3c7ba8dc30f950e3e30c86a7077a0cd45088651032a12ac5a2801907920ffa0f3c6190b6210bc1de83350c3228442d889c9036206dc0ca8073161a376c2768019071e01ec00781e700490e3e3398cc485570aac6c5428b8c3216c41eb849501363c2c1d985590741096e2da86a4840b01cc25b84b9077201c401241c780e61a7a077ca25138e03ba0b1c32b1b6e2aac32e83e681df0cac0b18b4b051619dc13284fb09f22aac077844b07cd05c6201852f09f105160a281c70929032e306820f040a096a00dc281071e11e43da88b511a6289441687df0db21b741ab83a50052)) (q (ReplayFast.packedGroup 6 0x31614786bc81831abc1b8407d86c209dc358800700fa0a9c184407d80fa0d8413b86b1000e02bc018824506e2030418586af1e160b1426884d30b661d942098b7e81871a3c409897d0575030600386b104ee0d8403e80af048a0dc40188f7108b616cc01084130d5e13442698b7e8173000446740af875a07dc00f845a80fb0d8413b86b1000e02a40fa807c81533a5403b409f933a3e1c139407f8d1e204c4be800713d20fba03ec00100c60d8409a8bbf0f16015a03bc309071a0c42031c6fb0dfd016e00086fa80af00042114043800e22d43bd84f909f62ffc3be8043080e100c08f404f9cda10dc1f38d611a620cdc6f7404789da0f82022c1b101ca16c4217402980b201dc4c286d1096a10ac28485dc80230cfc2c24001808e0004445804509ca273c23c8011093a013c02b802911a2011402380010dea1aa44188128809f01fc0224011809e011400888c711363904031404f91363904023804f00b600044688edf000e22d429582bf008a095408383ed1581016e02284e1008e0c8a027c045008e0a2402283c1009e01141e085e70912138402380010dea1aa45e885050aa61734047838b09760e8c0238001111621e44328955117d011600880450002222c04f8057116a084403e8263015e234c5e180a9178a016c293883710761d443ef859f0e760fca057c0451136011404f80b9005202ba05cc04700ae22d40008214813f01f402280011116140c04f88b5000e234c06a80a999b2224a04fc045013e149c44d409f8a06011406f88d10002011c04f86f501c5027e28180451a8e0004023821480fb011c43c40459c82011202dc0011116229c4268e9f13890116008804480a7030c05c4045808e21e4454809f00a6011443240538002222c4698bc518021a6a022c8a90032014c000888b000e22d423e8045118e15fc45f4053809e011c00386790dea0312027c0a9008f00440238623009e0b446a487d301e208da027c0470c460b6c182896d041a06445828236808f011c02988c6808f014c5ff80011116013c45a80d3093a00a4293847711a201f4168826f01da0cc40608047028e35146968279069a04cc02d836b11a6089c2b089fd0dc220d41358b110ef630d427c80c7070e112447840ed85a200a446888b50a4e014c0008d4712ee1bd45e188d313fa092c41d404f80a6001c02b804f1ba1034e0298bff0002222c27a82d101da226c27589ad13b6182c06986f511a23bd429583010d7e20a441187e70ede22fc2e185c102d60e8c4fc8a4f00f614541a488270dd207fc23980730d3a13ec27c81470702106406140d380fa0b4427a805317fe0004469856113fa20dc55385ef0bda06741e189331a5a3b8c09985891c86027406940ed860a226a06fc0290002222c3b3882d0fbe21140a0869d0b2902e630f852909f9014e18388a909d208dc02985b10171014e26084e91a36014c45a809f0002226c29381ab05a209bc21287dd0f7a2a0402c861d10020c9c10f40d98d060552029c007009e13a402981fc81ab00a402788d081a709bc40083fb19e902be38888d08153000476f405b85a21bd40e2404589d6188c1f04001808a391416b82d10002013c13b86b3015e122c34384eb01f2007c2e6805b0b6a16c460c86231df2168c1f0835d01bd016e05780010d6613ac07c801f008a0b5c168848b00b635b425d80a906fa034a054c001009e23440038045015e0b4416b86b309d603e400f805b1ada09dc24586870de21494208882b0ffa059c0b28147173607fc2ce88d301520b8c2b28507056a0c2465c83130436319c1c480330cae089c555856d0ad623bc3b581ed0c69034e000804f11a2001c02280af05a20b5c35984eb01f2007c02d8d6d04ee122c34386f10a4a1044411894f1c8a234c1a68e6b054a2eec26b8f2480b7011416882d7015e13ac000848b0d6603e400f85cd1c8a09dc34380a90b763be430e8c5106ba0a940198ef318ca12d46c040458002013c38680ae8037007c08182f8800300041b086b1015e09dc00d804500b609740ba8b3d08ca0d9419d88150065016e022801b00020d84358827707b6016c08880bd1a5a262c22d87e90ad1016e1b08277188e2674082845b0f81011600d80010d6202bc13b80e907b6016c02280bd133a07740828008817b04441a5404580020d8413b8d2d016a262a00dc0010d620d840578277017a093c00d80451e160e54673404580e601147b88cb9072a39da022c6b1079215a200dc0010d6202bc13b824f00e6006c1b0898b055e0b5c2d18363165612f434c8395008a1bb40df878a817b000400d86b106c209dc02d80bd056a0bb45b18a5b0206077400440bd8002006c3588361015e09dc05a8d711a5a0b5c2d180bd1656027205ecc6b026a0dc205ac6b102c22d8c1cc856880b700043588361015e09dc2dc81b71ae634b4062401b86c21ac405786f504ba05d411d84930cce1e2c1868b4f07b1000605782770002234406a86ad0036093c02d85b7016a02f4069835901b21b44187830b042e322a06cc00111a202bc00d80d90676081206cc4eb015d034e35680af04ee093c27586f0817b01cc2778496816b000446880af00fa02f44548b3d03fe149446988b505c602d205ec00111a21ab405782770036093c02d85b700e61384785892909b20f645b640b58ac211f4669883b0eda) (ReplayFast.packedGroup 6 0x9bc04580af0c76027406a85b9036e26ac1568f5b035a37343688ab5051e38d40b440d5815e21e4026809d04de022c72f80cf011a01cc5c980b102220adc34980d19022206c3e287df115222fc34e884f08fa190431f8141027a166459d8a0a813b09bc0458e5f01a226ac44d86d507ea027404640d18daa0fd472f808d03e6226c04ec5271136033c345881b0fbe20443e2881312ba09bc252805910020b3c45480a1109d013643c826f009a0b3c11f80d0809b02bc43c863b04de022c58682f5011a07cc23981b507760e8c1c98d5518b601342928299056e066c03e80a9013a03543858a8a83371a3c409895d094621145718892815f21e4137805b03361bbc3768e5f01163bd4333878b161a0c3411f8f5b169e00642fc85ff00e602bc12f419b8336370c1b480d98cce2ef477a405184f2014415840b18b7216dc13782cf1cc608bc06c408b863630f43798dcd016200ca01fc44308fa0f2c3d48743011600fc27d423b87ae29e42fe42378e3a1dec33b86750c6e0bbc27f421f84a62c8a090c32d0e0500e62d785ad12ba1dec5408a8b024230d401c873c81b316c406c42159ade091c0d0412d825a19aa024c53f0091008e0118a14823f0a9408f41178b66045a108c6ad103d083627a86b483fb13d42c441f789ea1552004c4f5001107ce27a849a83db13d420940e789ea039a0f3c5211169079628c88b483c3147445a41d39df222d205dc0bb1169074620788b4839f151c45a41c58a9622d20dfc54f116906e62a488b48357103445a41a58a9a22d20bac57d116905c62bc88b482db392445a4163892222d20aac48b1169052635588b482671acc45a412d8b721a5a033c6b700cd04a613b8148824f12342e64007800e0fa2090c47702e1047e15482aa812f023c04b40c58672031208ec02306b5045e7468116822b18841934113859a0692079c48901e504462d88120820f18841da40f98d622052078c6b103a503be244844081db0b640f340e984fa03a2072c01701bd038e28d88b481bf18840d880e50b96078464f8b5081b7107402a88e480db16cc2da8f0a8003000403640cf8002033a06ac0010c51034e00083b6818f000460840c58002129a033c00100cd030e0008a7e8183000474240bd80020b8205ac00110cd02ce00086f8815f000427940a9800222aa04ec001113901fe000887a80fb000442840778002230202bc0010c55015600088da809f132c1d2872680930cbc09f8aca805b0d142cd401b809e3032005c04906c209dc3588007003600b402a82b505da09040dc83090622147c081800a80ab006c018804906c21ac400382eb048209140fa8d7106e20adc2ad80551e16025424a8ae1099e0e5402b832515d6018e517841080af0004024801b000e1ac4018836105d601541228371012a156c45a88d50a1e21445e08e4d1525015600d80070d6200c41b082eb048a030200dc00104ee1ac41b0807f06160c4c00d800700aa02a40b3868700ae079405a804900ee2354460850f10ce018c35d865710520dc43f38bbf061a145c30b8f5b023901de13b800706c2006c3588055016a35c403f830b06260adc05481670d0e015c0428049116a01f416789a306e20274019809b0936384403b88c310d2297c40887c5194902760008019005e342c2318459013a18ac26683fc80fb000413b800706c2006c3588055016a35c403f830b056e02a40b3868700ae11cc0f2815b03e6021402483cd017a0b8404880950166357424d84611a160fc403e881106e21f142ad84c880ff000413b800706c2006c3588055016a35c415b80a902ce1a1c02b81e502b604b46ae8d0b00fa1bec655407d8002012432b8ef5119e2ffc39483f080ef2e6c5bd4063800223543fc88c080af00041b08d4d05a6268c0314055875a02bc0e7401b80920d8413b86b1000e0ad402a81b103520eb40ee851f0036002a02ac27706c20ad435880550d0e05940dd85fb00ad0156000827706c20abc15b82b5033a01243588007116a01540dd8bff02c22d8c03b8311062604c41b8865700fa230446488670c86183c3f9882880fb2ffc1f88e09102620644be87f50bde123c465405586c22d3c039836104ee0abc15b8049000e22d477a88d10002033c44d80b90a62174a024c36104ee1ac403e82b500922d8c623899d04822ddc31e807f037616c410385e30726015203fc00100fa09dc1b082b50d6201245b18c4704822ddc31e82af056e234416681d10bca233c1de807e809309dc1b0807d056a1ac4024816104820c0c1d6404984ee0d8403e82af056a1ac406382230caa10e40248b4f036203540628a108093000400386b104ee0d8418881dd00ee040c005804900aa031c111865508721fbc189807d055e0adc46884bd0186233a063c07d018e034c06ac27706c20ad42fc805681a7000403e827706c2031c0e886b106220ad400381dd00ee06ec0188b34818f09dc1b086b10622040c189807d055e0adc46880c7059a0d2c19a8007018602e2063c27706c21ac4188807d056a031c06980d503ba362411e837081ab09dc1b0807d056a034c3588311169e16c40dc85dd00660ecc06d40d386c209dc3588007005e00c403b81bb0cce16c45508370818f09dc1b086b106220ad400380d300ee031c0188c3d0375034e13b86b103ba02c448540c7800209dc1b086b11669))) (q (q (ReplayFast.packedGroup 6 0x4a607c80b901e602cc46986cf029206bc41b89a50d26182c067842700a903e6356813680c305240aa806f00c212da074cb3d01d204a407c81ba81031ab408e8081017e0d344b888af042606ce2ae8561115d06be454856f034f2f1444541a3918a260c466419b893e38ec00c826f09be160c045847100ae017c54e84b505e616ea070cc5b06720bd432583bf0582038425e41658252311c1b0864c802f1aa413786630b0635cc26f86531b861bc40e38217043a005c0b286e3049a2efa0c0c58301f23aec5df8dcb1b4d056e19f82f50d52056a079c0b901e600ea09ac2af1b9e31ac09a86f281e31ab4078413781661b3a092c26f16a208bc0518621023d03ce0798551024701e41dc813681e702e413782b718b6127c14c829700f600940c68af2815b09bc0568b9281e302cc4b540ad891201cc0bf8093835209e2025c125024500b6329819a802f198c2c1847109be122426b84d5079e3d8c01680170302316c741402d81722be402b84df0912135c26a83cf1ec60f0c5ff80550cc6160c23886a900960a0403c8c5b131e006415b82a507fe00b437983a30cae1a3440988190fca1fd42e085ed1179012e26f848909ae13541e78f63003e01640468879157630cc0d1809301e60024078888a802f007c24481af0096135c6198f63002e03cc0568181034e09640ed41af879e049c00b8b288347098c0678315121d012e3718bbf091209640d781a303de012a0d1c489177e1b9c37187bf035e012e02585868337009459e84b9021a1b420cbc1490d961b3c11181e5168e07820c7c4c509a9062631b86350cba1022085ce8d1c5a003a06ec5c10b921694105817c811311f466983a508ba113c228840a80e3137c1008e6d07ae2be400c83f70866115c2384047817201c40c4818f0216011c1de86270bc205ac04488df00b2054c06e86a710f21a3c40988110f02253c143826104c62e4c469872f03ae3daa038c627077a011c46f81a2808f06240c786a702a60374023867b05d2066c0c4867b031e096c08585b300e2261436883130c4e0ef42f2816b0d4e0ba402c80b914d621e20c4c1b30312054c06e8047017207040cb868e8383234c408894f0b5222a20d9c6270d4e0ef433688df0d060e4425e81fb0fdd0626046815301ba06cc21081888367054c46341898172068c43c800b03122f644b241a382a60374023819b8172065e43c82c3109d011e3138153002e011a0c4c2631115061629585d281bb1a9c26f825b01de189c13a85b31ec6135c2ad832107220ef4100852501ba107436c883512fa0fbc46840dd8d4e137c12d80ef0c4e09d42d98f6309ae1a0c46980dd177d05765a7815c81b320a441b80d882eb13c43ad4145874a171a000c08f00023b6a060c4e7012a05140c482ed0cde370c060408b813a022a0b8c1330f421b340d28e1682b316c430d87e281b3113449c40c5818a0ce414c82971f0e036205ec073095a00340ac8185017a01420adc2e916150246354808d06c205c45c98073095a03a40ac815b19120ad42b4833d012200220b8c5b10b6616d473182af056a0b4c0dd82490741051624a8754827b253c2ba804e822311b42c8410787aa003a075c40103c90366121870e81ab0ce467b87911f0e0a6414e82cd09850016477878d0b42247c20d8005070e29a42f9860f0345034626582dc815f05d40b88032812f051403e406f83ca3d540f34061948a2c9c5e481e080a713b44d3404d875a1abc0f0402f90f202e4016802f00aa09bc04688a90d3a231c45f847d0c7e1904531804d1026206440882cf0ef61fd43e28cb5194a0f1404282b1055e06741b089bf111618b429b8052809b02e4068868a805b00b43548ef4805b00bc43c826f011a00b41138367042a395c77a8bff0172013432b8249048a2afc15a8cf7056e021442788c7117e222c4328141187e253432088131036207438e87470e26029c0e0837906f60d4417383190e3218e2026cef5042a0d9c72b801900ae09bc37986ed009a0ad426784d30bb101362ad821504de06cc24a86870b760e7c1ca80b915e6015431d869310361f7c02686d10a4a00c42ca404d8c76316c364843d00622dd2016c02f10f23bd45df808d005a19bc21f804d18ce226c05c80550d16206c40e87df0e2622fc018803b1a6e213c31f85270b3617a40308a0a805b2efc3798dc3005a013604a8188805b2efc3798dc30c7600b40268c5b0682319c5df86f31b8609bc0378f3b0d4101be5df84950d0e16ec1cd839f08de119a026c2cd04de1b4474182990d46060c0c68495167a1cb201dc2c9109d00c60a0884e805b1bcc6e1834d01722ffc02a863b04de023402b801915e6319c1e9889b0d16144c23b881b103a119c66787df0e2611a4237820f1aaa14943cd802d15de259c075801f1dae00ec0cb814718d100be02686a900de00bc01880d880df01343548ef5009a19f433d863b10f2025c33480330c3206d41d983bb0bbe062c037409790f2013433d867d012e18643004097812e00cc30c8dba812f18ec30c81b518b20f441dd85df036e01be0c9802500de025a026c5e7011a1b54026834d1b860d9c1b48361087e199c05c809d1152222c23e8bbd117e168408380cf10ca1a2c66782c710222074135826905ca1f1438981d50b1e329410f8374813b370c333831b0399013605c804d10f2) (ReplayFast.packedGroup 6 0x23465a83c3194a02141a381b70ae5007e008801f0cc6385c2c184df0d52023401681ed0302374c1d883cf0535007e05c88a9001a2aec34788110f8a0044046869d10f2206c3ef8813003222fc0468ca5010a11f426387e505c61274620801f00aa231c2cf83c5199e099c3a986fd0a521c6c0bd8396803f22fc620877b0d520d1c00f85a1019e1df413083611469007e2f3808d0b42333c1308267040e2f842dc83610a0202fc1d64019827e14b44fa401191a6007c006801102aa12240388155164201cc3428abb1c2200d434784791022253c3e286dd179a0d340d48cb28023007c006801900fe01dc4458353002201042b086dd106e20f43c187130fae2f1c04b80b48083012c008c00d003201fc00f888b062a0d4c0548c0300fa01c427680108033003400f8041009a15840278abb093a006441b88350f0626943b8868d14ea014c1318353062a28ec402828505e2052c06487cd1839014e44388431876183442c81391111006600f8041009a158436c86570686250c57c83d7152e399c04d8a7b146e07f478580191aa5013e55d89470cc10136020804b89be007c008c1b9002101060068abb003e1a3c4098811129e1f14020806f12e234bc75a82390dae1dec5e2842d110632d423e84511882021c02f80888083003455d868f10361f7c408894f10261dc400f81b90292003424e86b7002213b402086d90cba2f1402788430f621f540a0841f016d01062ad87bb1ed607841a98f30803f234c00682e3003e2c8405c803582aa01cc0a3847315763844347881310221dec4a787c50aea0e9436e86d908ba2dbc5e688ef0e56021c38087a700820f2c2f5877c803f234c05c800d1576251c026803512e20d343318e1709be1ab4006827715c20c240b38205003e012c2dd8741024d012e2718942806b01340068abb0d5a1a3c408894f12e234bc11c86d70d1e206c3ef88110f8a253c409877b0f020b8c029804b114a387421681450cba229c477872b15c216dc2dc8035010219dc115832902e603ec1b7828281031dec620808117ed012e11c86d70f8a253c3bd847d16de012c2ba872b0f4e021c22785e70bd63ae46208294810f000c1c38bf680a708e436b8871132e197423e80890006014a02fc59f0529014e2038bf6809b1ab400681b900a6013426f820100be12e2026c00d1576021c3478811129e09dc54d804c80a71ab40298e17026d01360dc86ad001a029470b833d0772014c25e83591ada0132052c1b901f1021e0dc86ad001a04dc19d8e170772075a040c4070e0101ee1ac8d3f075d01c6469807f0152222c0638263043101be438856f0cc1018616980e480bf0d6403d405182aa0434081801780f612f2006c00d18b61544091800d18b6198c0188016807f27b401f401781e602e40068c5b0aa20384028808d00ae1a4c00b881b103a1c4c3ef88110f8a1054189837b115208b423e804b0aba2cec47c859880af033c08a8054802f02e40068313002d0146028800d18b60ce405c80f30d1e20444a78663035e234a028c00d18b6198c1dc855101c20ce418980b901e605240aa84bd00b20a4403781ab001e051c4d5868f1032204440d80510fea253c3a3834d00ae231442a8891115e06541a7858f028218340528085010e0acc62e819d1af1015e1a98f6b13f90146408881d129e1c4c1bb80511e8e27f2028c14110a9010e5f488d280472fc446940179996213a008c15500c212e2006c49f0022056c354808d01720a04006826f005e0a7414c816b059a033c00b8525167a15440d68b93170a066c5028ddf1095005e008815b001a09bc14c82cd019e0a740b58281005e1aa405c80f30d9e1b44011864f0ca6348c0af8439161612fc708801717fe281445f4017819e1a4c40887c5011a20343728d57169d0036008815b001a2cf42a881ad096a12cc1378e3b17260064051805e801b00440ad86a90d9e1b4400b80110d521b4431d815b017203cc0b2800d17fe015434988130fca014400c8057117e170402183a30956317a021c63b017200440ad86a902ca00345ff805501e61a4c40987e50b820e8c502826f1726015c00c88110f8a023414080710ca610d41fc8a9d0786003c65a814710ba05dc021407180aa1a4c02b881b0fbe20443e28813050207fc038869500872ffc02a87e50b82023424e80811152023423e855d00850206294852d003a1e8c1d588a906fe32d2038c019153a11a442781410d3a1662028c6a90da20594006826f0d9e0b347cd810b015a194c436839b026a10d41f1400d84de028c5858073001a06dc028829302d2085c0fc86af05ed004624f807101b606e459e81ad0022137c25d83b11d1a0a740c38f0b126e135c77983d3026207f2008c0db167a06e42928071002202e40798e3b03661a3c40988110ef6253c04081ae81b701c400880b30d9e1b4c33e867f169a12f414e83b91bb101ee0f38a4503c101c603d81290cc6009400880db096a38ec00c84df00e2017e02b805e80e3137c24483d700e2028c310818e81b7004403d81290cc6009426f8489017203cc07c8201038e01841d881871d1a04b406d83d714f5036e469856101b504a6008812903722cf42a881ad096a12cc71d8019037506ce462885510d606cc5d641bb84de02e407988d3019e017c34980571022028c4a786870d5a06ba008c0b30021)) (q (ReplayFast.packedGroup 6 0xba003c0b90042006400280110012001c010826f0d520234409895d009e11dc29384a5094601641d18029092a2c2c2d9806d1de607740738341020a0a742e886d080130084004801984de001400886a90d1e1a2c15b860b0cb200f45798cf500ea192c34440098012001404686d507ea007c409895d0a4e129440d87df0502035c454881b0fbe20443e2855d194a006405080370e7d007e01080110012226400f804d007a216a00fc0050022002404688930aba001c440802111323b3c36a83f510262064408881b0ef61df43fa87c50fbe21cc1358269196a00f41e2885b0dfa0b1c3088d5118ba04ec2c7841f003d001e13780050d52002419c8361000e311c4ce809f018a0c7c31e8de304821abc21882b4804309bc00280110d52023436a80090bce022c1fa804f0062008434740319026204440d87c50fbe25743bd802f81ae22a429384a3094a157465a8ca508f6028401f402d84de0b342fa402984e61ee4112401f862e1c6a008c0050d520024018826f050202340178011112e221c2938477005a204c4ae84a3003e1df45ff808b114a157401c401f8a4e09ac11b8269080600a2008c89b005a023423b88130b421df44ae801f10361f7c38e8811050200bc137888b0a6e09ac29380d7046e101c20281750e021ec447781e90c6a196c00888c701161a72018c26f000a002419c8361000e0352016c0570d15008e3bd847709f2008c203802d0e99008e23b895d004500a6203873c80471dec25285971869004640d87df0a4e0442006cd6f012a06744e084dc800b02e40068011000a231c347804d157600f443240119022253c00288d3001a10740598ae9118e222c5ad8068800b003400280550d150016469800d00121074408894f15d2015440987e5103a1c4c40c87f50e3a1e045ff889b117e008c44588c7132e265436d82351602111c26588a9069a23bc00280110ed6054443c80cb04610036014800d0166234c021888b0062011441b89a500a501164b886dd0292058c2ad8197034a06fc012898502b2173c23c40318052003400a8837134a01143474029801a234c01480431116014c408894f12e2132c36e86db01a2058c2ad87730061014e3458a750c1608ec42740318cbe22fc409881b103a1f943a3871307ae135426e84e7010a213c01882c914de0de401a80a706320c5c30981c3110900a600a8837134a1a2c53a80cf00c2213a00ac8d30d3a069a006c0b30d5a00343d080150d9a385c21b81b4802b02cc00681cb0f4214943568009130a1edc0df889b15761a3c4098811129e1dec23b88d304ee31e2006c05301660024006806f1576226c02e8879117e1a3c40d874710261e044ae80150051003602986ad001218ec5a6805d067209c4078843b03ee00940b181fb13561a1c00685b700d50176061889b15761a3c45f887910361d1c409878112ba00560de81390029014e17180b311a6013c02f847700a61e840e5852515761a3c4b388131022206c3bd894f0fbe34bc43c89710dae1e1c032835704521cdc0808c3480a7013c02f847711a60b8c05980530a4a01740378abb0d1e21e44a3878712ce20444b8806506ae04bc454406f8d5a0ce4366405d80a62d3421d805c80bf02cc02f80698f4205c40df898480bf1ab40598053037e069470b86cd00bb014c292804f0c76017401282211c2e0024138829d19da016415b8ed112cd014e02780b300be2ad43698e17082a22fc55d868f1022234c43c881312ba014c45484751856159c320813d0e35017e027863b01e2017645f8053957621e4347881b0e8e204c3c0895d018606f40308015802a213a027c00911350136163812a809710744a386da808b02e455d803d00830b1c432403d8c4e2bd40c888ad02260434582867b130a162a010c2b70c3216c40228bcb15e6026403a8021054500d61bc8d3506ed00a63c087e5019e22fc43286410b4205e413f805d0b8a31a40328756802309c4008401f88ee0ea444a401183420352006cf3b1f0e2412004c0b90022003455d801f011a21e4004804702a6222c463886504c60c54084861103be204c02c8bd901de1082004c01102a60ef400688791576002401486810d0a122406984af09da02f2014c0090022007c02381530422003455d8035167a154c2a886c9005209dc04880e8805321e435480ef09be160c0c08ebb04c200a403d40358022054c1de800d1912237425e833d09da00066b68d3f00010026008801f02a6084400686a9011a2aec36286c704661a3c40887c5006a1a140398e11194a0214004403591ba13b40b2402d84ca0e3a00fc00d0022234c0598211008e360a008c0b9117e00b40068abb003e00445ff868f1026222c43c8315126a098c046849d0f021df41948a3b050a1214241817304561c1c39c80350d1e1dd418a881d0e26095a01ac13f007900b600886a9005a1224045831b013a023c37983dd1cde1372016c01f001a2aec0088879011a1274016868f10261e0440e871310361f7c40887c5114a221c2ae801908fa098c51d83151e8611fc142814f006e1bf439980690282290407d402d9152003455d801f002221e43478811011a11f4288401f8172007c244800d15761a3c40887c51c2200440468073194a02143428681005a0026354808d06c20ad40b08b6306220cf40ee8008805b2aec34788110f8a) (q (ReplayFast.packedGroup 6 0x184026807105be00cc345882510260c4c4be841100361494298813302c602bc0f281e103a23e1c0e9805300d1006e00088451142225c00d8898804b009c012401f8ba61aec07e849d007e007c2e1871f06660242012c025173601345ff800500c21a2c0288811117a23144a78eaf13290096012802780160012012cb9b17fe0094015804d004d00ae5ff8001118a3ae40178044804f00140308050804b0014030804d00e20b7c0578c670065006e164802a800300040104011829a0242000c00100b2001400880250036009a004c68b102625f40188008804b117c042401180e600140008011012a020c18980cf09b6149404f4011812a0274043809705fe2b82004ca5511350006000800500b2006c46980090021006e1b086ff1956023c3c54009812a0c4c004807300aa14ac26d4009804a0012000c0090a56006c00280610092012c602800111a60d3403a8313083a34f2004c009000a04cc0b180428037026c004c009113614e40334009800a018400d804e80030024000402d805a000200fc01f01b9027e0918000813b02c4000409b81da000204cc0a30001025e0bf8000812b127c000400f801e0002049c0ab0001024600f817c811f08fc000408b92c20002043ce5f000102166b7800081070cdc000407d803e1cc203ccb0d000101d614b800080db0a740004069853e0002032c29900010186138800080bf062c000405783220002029c18300010136166800080930b3c00040438002045c03b403d9c1214c4299885b112e010c44c88eb085200f2020cbff117a0cb401ac44701b1006642d8613112d003634588131022253c40c87f512fa216c44b80431132132c21488eb006a003400c4025800204cc03c815509da3d2425d81c5039e0ec40128ee9030e074c08e400d9a520122002c001000a0adc006808d00822bcc029805703222bd4456805f021a013410d80750106041c000405380820014164805280830014020800101da015e000800d011a015c345881312fa02140104051800220946928a04801b001402080050076018400080ed00aa222c469868b06a620644088e9d0fea253c2ad8f250002234c00282b704de30141a68971118e058c00688be80870b1c42d402f8592212a00dc01b000100160028020802b18ec0434005808600140a98015011a1a3c409897d0c0e3aa200ac043000a054c00a868f102620444be894f1d52022c02180050d1e20444a7881312fa234c754888b178a156c29286190b620144017806901c50146347881312fa3df2017c0010c7601942ef83bb0766064c0c580bb0049005602180050c3216c41eb82cb11623b8c232807c800b00040028057005d001e000826f059a18845a88961023e09ec72e8b7a800b001451781ea800b010c0038015019e1a34408894f000a234c04781ae802b000413782cd0c4204945a88ecb0362109c77187cb01be01b41f58202800f010c02880cf0d1a204c408897d129e03fc2928b9b002a08041d1800680a3000413782cd0c4204940ec8ecb0532063403680510099023e000826f1cce35ca045c531114222043f088928107222c44d8083109d022600082cd0125010e0108043011a14ac34789bb102501ce00083bd00f213b460c84bf00e619c43db8272810f11dc13640858a5603fa041c53112fe29d2025c19f0001010e4698043009502060008191193101fe4498b6b0ff501ee304886480ef2c2c000404f80020024041401f8502000605c887900420004027801e8003013c000808d004f234c008c89b041222a2000c16300020af400885b1004e04cc5704027857a009a027c2bd0022054c000c0b90042013c000808d10f2007e00f889a809f00840008879057a0044005804700f5000605c88d300022aec0274001810a2aec008807f00ee08cc077810f000101de55d807680ff0084040887915761a3c409897d002201fc51240858042020643c8945146501be2ad806e80ff14942958155176d01f61eb861914f20a2c0ae407b918e222c4328611019901de023801080eb06a40a14027804e222a038c35f197d01be4be871d0d7218cc29280ea804f009c4b2405d8c621c6c29986b8809f1a3c408894f009e01740ab887680bb265c0ab8870809f013c02e8994800b0014106406d800a37ba035c0050a1901a6002880680cb00141ce405f800a36b202ec0051d61016e0028f0880b3001402d4053800a214a027c005119501360028348808b1a3447285d3102613dc56240358c8e14f42e9402b8c1a1a34408894f10321fd46a08813155e167c3f2897d007e2074389802b02320d5c60a81e3006900ae306859f088e350400c802b065e1de407b8980807f192435d820b0b8500f63468811129e072438d8039865e181201bc71b143e1da40f84031800a3bd2014cb9b005100be346881312fa123c046401190f2001400888d0804710b40114029945e2d7a011c36d051a171a005c0050015008600288d0803f14c451940198b3e111c15040119736291a004c2150bee35ba003c0cf117e21942d085c1122230ea002c0b9000e001443c82bd0d1e023402780091026004423b8ad8802300140038879011a0af4004868f1026206c3ef804f01ae25742938c5504c6008c2ad884f01821a72004c0050d520dcc046800710f20af4347881312ba013c23b881b0fbe20443e2877b0bce) (ReplayFast.packedGroup 5 0x2e4010800b0006182c0008007000a16c40048af30d1e204c4ae897d001e0234006400f8a62005435c400d800a003c005400991360024002c007000600045cd800500322bcc4764005800a001c0008af3005100160058005001a001c0008af30a4a018a003c011000d00260a9800a800f002c5cd8009000d0046016800b8042002c001807b00ae004444d800500c214e4004868f146223b440983130c76257403684a9010100460058003008e01ea005c05500070014005802100060026000803a8007000c46980390d1a20444a7881312fa008c02e86311975000e0048003001f001403081330b6201e40b6805f036e05a40fa86190c05002646980090d1a20444a7800f0e5d002600888d30012231a008c8d311361a34408894f118e1cbc2ad84df117500263468811129e0024409897d0a8620643fa85a71272111c1ab872711de18c42e98b7b0a820482007cead0d1a20444a780111036207438987df102625f44d2800e802300044268997108d003e68a8d630282132c07a400380060082004c35510bd000e0138009000600445cd800115e60612001cb9b0006004c000800500c20134045808701120d7c6e7800f00ca0c4c4124013800600445cd800500c20134045808705be01c401983df0932234c32b8012802300440028b9b000600040068af30ba90046001800502aa04cc026800d15c2024c0e78082801b05540998077033202642db81d3002d000e0138b9b00220004001800d15e6006c317400d80062ffc5cd801100020014171849d15e600ac348862f16f628144098819102214cc29a832d0fca1c743fa894f0e361c7c2e0879f004621ac466816f1aa2353c01b400397fe2e6c008800100062bcc348862f104a0cb440c8811103603f43fa87c50e8e007400688a110d6233442a81a307ea22bc2a08d51094224fc381811b11dd003600e800300220004579869110261f945cd862f1d860034526807e803b00445cd800300022bcc3488811129e204c3f2862f000a04cc5ff8163003a31fc035800d8022000457986911022253c40c87f5134a2e6c412832d0c5e2ffc006803500b5000e002813317fe2e6c008800105c612740aa8af30d2218bc4128813102203f43f2897d129e0cb400e85c10b8631fc38f87230f3e007c0b783ab000601f41c1401d97fe2e6c45e88c51d7201bc4ca401b807a17c2008c00500162ffc5cd8025037a00bc34588251026206440889a50fca25f438e87f5129e104400d80fd0a621504196801d0f5e004402085c1074e28140c4814b012100461fa88c5140a0044667402f973600940de8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h32 h44 h48 h53 h56 h58 h59 h61 h64 h91 h100 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u6 Z1063 6),Z1852,(R Z2641 u123 123)⟩,⟨⟨(R Z472 u66 66),Z4079,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1269,(R u57 Z2080 57),(R u121 Z2942 121)⟩,⟨(R u70 Z664 70),Z1460,(R Z2302 u61 61),Z3319⟩,⟨Z872,(R u1 Z1647 1),Z2424,Z3564⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3868,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1102 70),(R u6 Z1921 6),(R u100 Z2683 100)⟩,⟨⟨Z528,Z4122,Z528,Z528⟩,(R u91 Z1351 91),Z2135,(R (R Z3101 u122 122) u123 123)⟩,⟨(R u7 Z701 7),Z1488,Z2327,Z3376⟩,⟨Z905,Z1687,(R u57 (R u53 Z2493 53) 57),Z3639⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4016,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1148 71),(R u7 Z1962 7),(R u53 Z2760 53)⟩,⟨⟨Z587,Z4150,Z587,Z587⟩,Z1390,Z2170,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u48 (R u32 Z758 32) 48),Z1526,Z2346,Z3427⟩,⟨Z957,(R Z1744 u66 66),(R Z2562 u58 58),Z3713⟩⟩,⟨⟨⟨Z434,Z4041,Z434,Z434⟩,Z1216,(R u71 Z2002 71),Z2823⟩,⟨Z625,(R Z1427 u96 96),Z2252,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u65 Z830 65),(R u91 Z1573 91),(R u48 Z2385 48),Z3508⟩,⟨Z1001,(R Z1798 u67 67),(R Z2591 u122 122),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3837,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1073 6),(R Z1874 u5 5),(R Z2646 u123 123)⟩,⟨⟨Z481,Z4084,Z481,Z481⟩,(R Z1294 u58 58),(R u121 Z2093 121),Z3052⟩,⟨(R u70 Z673 70),Z1476,Z2306,Z3327⟩,⟨Z878,(R u1 Z1655 1),(R Z2432 u112 112),Z3570⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3876,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1113 7),(R u70 Z1935 70),(R u100 Z2693 100)⟩,⟨⟨(R Z553 u44 44),(R (R Z4128 u56 56) u120 120),(R Z553 u44 44),(R Z553 u44 44)⟩,(R u91 Z1360 91),(R (R Z2143 u44 44) u58 58),(R u121 Z3132 121)⟩,⟨(R u71 Z720 71),(R u32 Z1493 32),(R u48 Z2331 48),Z3384⟩,⟨(R u91 Z926 91),Z1710,(R u57 Z2502 57),Z3651⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4023,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1155 71),(R u7 Z1971 7),Z2771⟩,⟨⟨Z599,Z4155,Z599,Z599⟩,(R u32 Z1394 32),(R (R Z2193 u44 44) u59 59),Z3200⟩,⟨(R u1 Z795 1),(R Z1531 u96 96),Z2361,Z3441⟩,⟨Z973,(R (R Z1768 u3 3) u36 36),(R Z2567 u58 58),Z3719⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4046,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u57 Z1234 57),Z2011,Z2850⟩,⟨(R Z631 u69 69),Z1434,Z2259,Z3257⟩,⟨Z840,(R u91 Z1579 91),(R u48 Z2389 48),Z3517⟩,⟨(R u53 Z1019 53),(R u100 Z1833 100),Z2600,Z3780⟩⟩⟩,⟨⟨⟨⟨Z141,Z3858,Z141,Z141⟩,Z1079,(R (R Z1901 u69 69) u117 117),Z2656⟩,⟨⟨(R u91 Z506 91),Z4089,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1307,(R u121 Z2102 121),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨(R u70 Z679 70),Z1480,Z2313,Z3337⟩,⟨Z886,(R u65 Z1673 65),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3613⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3880,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1122 7),(R u70 Z1944 70),(R u53 Z2713 53)⟩,⟨⟨Z561,Z4133,Z561,Z561⟩,(R (R u91 Z1372 91) u123 123),Z2154,(R u121 Z3144 121)⟩,⟨(R u71 Z727 71),Z1499,Z2335,Z3410⟩,⟨(R u91 Z933 91),(R u100 Z1721 100),(R u121 Z2516 121),Z3689⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4029,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1164,(R u7 Z1978 7),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z607,(R (R Z4163 u56 56) u120 120),Z607,Z607⟩,(R u91 Z1405 91),Z2209,(R Z3209 u122 122)⟩,⟨(R u1 Z804 1),(R u32 Z1537 32),Z2372,Z3467⟩,⟨Z986,(R u100 Z1775 100),Z2574,Z3735⟩⟩,⟨⟨⟨Z454,Z4053,Z454,Z454⟩,(R u121 Z1249 121),(R (R (R Z2061 u72 72) u112 112) u120 120),(R (R Z2856 u117 117) u120 120)⟩,⟨(R u6 Z642 6),(R Z1450 u61 61),(R u100 Z2269 100),(R Z3262 u123 123)⟩,⟨Z850,(R u32 Z1593 32),Z2396,Z3534⟩,⟨Z1032,(R u100 Z1839 100),(R Z2618 u59 59),Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3862,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u70 Z1095 70),(R u6 Z1912 6),(R u100 Z2676 100)⟩,⟨⟨(R u91 Z516 91),Z4117,(R u91 Z516 91),(R u91 Z516 91)⟩,(R Z1318 u122 122),(R u121 Z2109 121),Z3097⟩,⟨(R u7 Z694 7),(R u32 Z1484 32),Z2323,Z3359⟩,⟨(R Z895 u66 66),(R u65 Z1681 65),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3619⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3884,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1130 7),(R u70 Z1950 70),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z577,Z4138,Z577,Z577⟩,(R u32 Z1386 32),(R Z2166 u122 122),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u48 Z746 48),Z1514,(R u48 Z2341 48),Z3417⟩,⟨(R u91 Z942 91),(R u100 Z1730 100),(R u121 Z2529 121),Z3707⟩⟩,⟨⟨⟨Z421,Z4034,Z421,Z421⟩,Z1190,(R u71 Z1994 71),(R u53 Z2817 53)⟩,⟨⟨Z616,Z4167,Z616,Z616⟩,Z1415,(R Z2220 u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z821 65),Z1549,(R Z2381 u112 112),Z3495⟩,⟨Z996,Z1783,Z2583,Z3758⟩⟩,⟨⟨⟨Z463,(R (R Z4059 u56 56) u120 120),Z463,Z463⟩,(R u121 (R u91 Z1257 91) 121),(R u57 Z2072 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u6 Z650 6),(R Z1454 u61 61),(R Z2297 u61 61),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨Z860,(R (R u32 Z1612 32) u64 64),Z2419,Z3550⟩,⟨(R (R Z1054 u69 69) u117 117),(R u100 Z1848 100),Z2627,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u6 Z1067 6),(R u53 Z1860 53),(R Z2642 u123 123)⟩,⟨⟨(R Z473 u66 66),Z4080,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1291 u58 58),(R u57 Z2081 57),(R u121 Z2943 121)⟩,⟨(R u70 Z667 70),Z1462,Z2303,Z3320⟩,⟨Z873,(R u1 Z1649 1),Z2425,Z3566⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3873,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1103 70),(R u6 Z1923 6),(R u100 Z2687 100)⟩,⟨⟨Z548,Z4123,Z548,Z548⟩,(R u91 Z1353 91),(R (R Z2138 u44 44) u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u7 Z703 7),Z1490,Z2328,Z3378⟩,⟨(R (R Z919 u3 3) u27 27),Z1693,(R u57 Z2496 57),Z3641⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4018,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u71 Z1150 71),(R u7 Z1965 7),(R u53 Z2761 53)⟩,⟨⟨Z590,Z4151,Z590,Z590⟩,Z1391,Z2181,(R (R Z3184 u58 58) u64 64)⟩,⟨(R (R (R Z789 u72 72) u96 96) u112 112),(R Z1528 u96 96),Z2348,Z3430⟩,⟨Z963,Z1746,(R Z2563 u58 58),Z3715⟩⟩,⟨⟨⟨Z437,Z4042,Z437,Z437⟩,(R u57 Z1223 57),(R u71 Z2003 71),Z2824⟩,⟨(R Z627 u69 69),Z1428,Z2253,Z3245⟩,⟨(R u65 Z832 65),Z1575,(R u48 Z2386 48),Z3509⟩,⟨Z1002,(R u100 Z1827 100),(R Z2592 u122 122),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3840,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1074 6),Z1880,Z2647⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R (R Z4086 u56 56) u120 120),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,(R Z1295 u58 58),(R u121 Z2096 121),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u70 Z674 70),Z1477,Z2309,Z3331⟩,⟨Z880,(R u1 Z1656 1),(R Z2433 u112 112),Z3589⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3877,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u7 Z1116 7),(R u70 Z1938 70),(R Z2695 u120 120)⟩,⟨⟨Z555,Z4129,Z555,Z555⟩,(R u91 Z1365 91),Z2147,(R u121 Z3137 121)⟩,⟨(R u71 Z721 71),(R u32 Z1494 32),(R u48 Z2332 48),Z3385⟩,⟨Z928,(R (R Z1715 u2 2) u36 36),(R u57 Z2503 57),Z3661⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4025,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1156 71),(R u7 Z1974 7),Z2796⟩,⟨⟨(R Z601 u5 5),Z4156,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1395,(R (R Z2194 u44 44) u59 59),(R Z3205 u122 122)⟩,⟨(R u1 Z798 1),(R Z1533 u96 96),Z2362,Z3443⟩,⟨Z975,(R (R Z1769 u3 3) u36 36),Z2568,Z3721⟩⟩,⟨⟨⟨Z450,Z4047,Z450,Z450⟩,(R u57 Z1235 57),(R u48 Z2013 48),(R (R Z2853 u117 117) u120 120)⟩,⟨Z633,Z1439,(R u100 Z2263 100),(R Z3258 u123 123)⟩,⟨Z845,(R Z1584 u96 96),(R u48 Z2390 48),Z3519⟩,⟨(R u53 Z1022 53),(R u100 Z1834 100),Z2606,Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3859,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,(R u70 Z1089 70),(R (R Z1902 u69 69) u117 117),Z2662⟩,⟨⟨Z507,Z4113,Z507,Z507⟩,Z1309,(R u121 Z2104 121),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨Z686,Z1481,Z2315,Z3339⟩,⟨Z889,(R u65 Z1675 65),(R u48 (R Z2457 u44 44) 48),Z3615⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3881,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1126 7),(R u70 Z1946 70),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨Z563,Z4134,Z563,Z563⟩,(R (R u91 Z1373 91) u123 123),Z2156,(R u121 Z3150 121)⟩,⟨(R u71 Z729 71),Z1500,Z2337,Z3412⟩,⟨(R u91 Z935 91),(R u100 Z1722 100),(R u121 Z2522 121),Z3690⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4030,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u32 Z1168 32),(R u71 Z1988 71),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z610,(R (R Z4164 u56 56) u120 120),Z610,Z610⟩,(R u91 Z1409 91),Z2214,(R Z3210 u122 122)⟩,⟨(R u1 Z806 1),(R u32 Z1538 32),Z2374,Z3479⟩,⟨Z992,(R u100 Z1777 100),Z2577,Z3739⟩⟩,⟨⟨⟨Z457,Z4054,Z457,Z457⟩,(R u121 Z1251 121),Z2064,(R u57 Z2926 57)⟩,⟨(R u6 Z644 6),(R Z1451 u61 61),(R Z2272 u112 112),(R Z3263 u123 123)⟩,⟨Z854,(R u32 Z1599 32),Z2398,Z3545⟩,⟨Z1035,(R u100 Z1841 100),(R Z2620 u59 59),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3863,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1097 70),(R u6 Z1915 6),Z2677⟩,⟨⟨(R u91 Z519 91),(R (R Z4119 u56 56) u120 120),(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1319 u122 122),Z2112,Z3098⟩,⟨(R u7 Z695 7),(R u32 Z1485 32),Z2324,Z3372⟩,⟨(R Z897 u66 66),(R u65 Z1682 65),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3620⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3885,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1142 71),(R u70 Z1951 70),Z2753⟩,⟨⟨Z578,Z4139,Z578,Z578⟩,(R u32 Z1387 32),(R Z2167 u122 122),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u48 (R u32 Z749 32) 48),Z1516,(R u48 Z2342 48),Z3420⟩,⟨(R Z947 u67 67),(R u100 Z1731 100),(R Z2537 u117 117),Z3708⟩⟩,⟨⟨⟨Z424,Z4037,Z424,Z424⟩,(R (R (R Z1213 u72 72) u96 96) u120 120),(R u71 Z1997 71),(R u53 Z2819 53)⟩,⟨Z618,Z1416,(R Z2221 u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z824 65),Z1550,Z2382,Z3500⟩,⟨Z998,Z1784,Z2586,Z3759⟩⟩,⟨⟨⟨Z466,Z4060,Z466,Z466⟩,(R u121 (R u91 Z1258 91) 121),(R u57 Z2074 57),(R u121 Z2939 121)⟩,⟨(R u6 Z651 6),Z1456,(R Z2299 u61 61),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨Z863,(R (R u32 Z1613 32) u64 64),Z2420,Z3559⟩,⟨(R (R Z1055 u69 69) u117 117),(R u100 Z1849 100),Z2633,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u6 Z1069 6),(R u53 Z1866 53),(R Z2644 u123 123)⟩,⟨⟨Z474,Z4081,Z474,Z474⟩,(R Z1292 u58 58),(R u57 Z2083 57),(R u121 Z2944 121)⟩,⟨(R u70 Z668 70),Z1466,Z2304,Z3321⟩,⟨Z875,(R u1 Z1650 1),Z2427,Z3568⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3874,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1105,(R u6 Z1924 6),Z2688⟩,⟨⟨(R Z550 u44 44),Z4125,(R Z550 u44 44),(R Z550 u44 44)⟩,(R u91 Z1354 91),(R (R Z2140 u44 44) u58 58),(R Z3103 u123 123)⟩,⟨(R u7 Z706 7),Z1491,Z2329,Z3380⟩,⟨(R (R Z923 u3 3) u27 27),Z1698,(R u57 Z2497 57),Z3642⟩⟩,⟨⟨⟨Z391,Z4021,Z391,Z391⟩,(R u71 Z1152 71),(R u7 Z1967 7),(R u53 Z2762 53)⟩,⟨⟨Z593,Z4152,Z593,Z593⟩,(R u32 Z1392 32),Z2188,Z3198⟩,⟨(R (R (R Z790 u72 72) u96 96) u112 112),(R Z1529 u96 96),Z2354,Z3434⟩,⟨Z964,Z1760,(R Z2565 u58 58),Z3716⟩⟩,⟨⟨⟨Z440,(R (R Z4044 u56 56) u120 120),Z440,Z440⟩,(R u57 Z1225 57),(R u71 Z2004 71),(R Z2831 u56 56)⟩,⟨(R Z628 u69 69),Z1429,(R u100 Z2257 100),Z3246⟩,⟨(R u65 Z834 65),Z1576,(R u48 Z2387 48),Z3510⟩,⟨Z1004,(R u100 Z1828 100),(R Z2593 u122 122),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3841,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1076 6),Z1883,Z2649⟩,⟨⟨(R u91 Z503 91),Z4087,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1298,(R u121 Z2098 121),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R u70 Z676 70),Z1478,Z2311,Z3333⟩,⟨Z882,(R u1 Z1659 1),(R u48 Z2439 48),Z3591⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3878,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1118 7),(R u70 Z1940 70),(R u53 Z2703 53)⟩,⟨⟨Z556,Z4130,Z556,Z556⟩,(R (R u91 Z1370 91) u123 123),Z2148,(R u121 Z3138 121)⟩,⟨(R u71 Z723 71),(R u32 Z1496 32),(R u48 Z2333 48),Z3386⟩,⟨(R u91 Z929 91),(R (R Z1716 u2 2) u36 36),(R u57 (R u53 Z2505 53) 57),Z3663⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4026,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1158,(R u7 Z1976 7),Z2797⟩,⟨⟨(R Z602 u5 5),Z4157,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u91 Z1403 91),Z2200,(R Z3206 u122 122)⟩,⟨(R u1 Z800 1),Z1534,Z2363,Z3445⟩,⟨Z977,(R u100 Z1773 100),Z2570,Z3722⟩⟩,⟨⟨⟨Z451,Z4049,Z451,Z451⟩,(R Z1237 u27 27),(R (R (R Z2034 u8 8) u36 36) u56 56),(R (R Z2854 u117 117) u120 120)⟩,⟨(R u6 Z635 6),Z1440,(R u100 Z2264 100),(R Z3259 u123 123)⟩,⟨Z847,(R u32 Z1588 32),(R u48 Z2392 48),Z3528⟩,⟨(R Z1025 u5 5),(R u100 Z1835 100),(R Z2615 u59 59),Z3783⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3860,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,(R u70 Z1091 70),Z1905,(R (R Z2673 u36 36) u56 56)⟩,⟨⟨(R u91 Z510 91),Z4114,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1312,(R u121 Z2106 121),Z3095⟩,⟨(R u7 Z688 7),(R u32 Z1482 32),Z2317,Z3341⟩,⟨(R Z892 u66 66),(R u65 Z1676 65),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3616⟩⟩,⟨⟨⟨Z368,Z3882,Z368,Z368⟩,(R u7 Z1127 7),(R u70 Z1947 70),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨Z567,(R (R Z4136 u56 56) u120 120),Z567,Z567⟩,(R (R u91 Z1374 91) u123 123),Z2161,(R Z3155 u117 117)⟩,⟨(R u71 Z730 71),Z1512,Z2339,Z3413⟩,⟨Z937,Z1725,(R u121 Z2523 121),Z3696⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4031,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 Z1174 32),(R u71 Z1991 71),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z612,Z4165,Z612,Z612⟩,(R u91 Z1410 91),(R Z2217 u123 123),Z3211⟩,⟨(R u1 Z811 1),(R u32 Z1543 32),(R Z2377 u112 112),Z3483⟩,⟨Z994,(R u100 Z1778 100),Z2579,Z3742⟩⟩,⟨⟨⟨Z459,Z4056,Z459,Z459⟩,(R u121 Z1252 121),(R u57 Z2067 57),(R u57 Z2927 57)⟩,⟨(R u6 Z647 6),(R Z1452 u61 61),Z2276,Z3291⟩,⟨Z856,(R (R u32 Z1609 32) u64 64),Z2399,Z3547⟩,⟨Z1041,(R u100 Z1846 100),Z2624,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3864,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1099 70),(R u6 Z1918 6),(R u100 Z2681 100)⟩,⟨⟨(R Z522 u67 67),Z4120,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1320 u122 122),Z2117,(R (R Z3099 u122 122) u123 123)⟩,⟨(R u7 Z697 7),Z1486,Z2325,Z3373⟩,⟨Z898,(R u65 Z1684 65),Z2488,Z3632⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3886,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1144 71),Z1952,(R u53 Z2758 53)⟩,⟨⟨Z579,Z4147,Z579,Z579⟩,(R u32 Z1388 32),(R Z2168 u122 122),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u48 Z752 48),Z1517,(R u48 Z2343 48),Z3422⟩,⟨Z951,(R u100 Z1733 100),Z2541,Z3710⟩⟩,⟨⟨⟨Z431,Z4038,Z431,Z431⟩,(R (R (R Z1214 u72 72) u96 96) u120 120),(R u71 Z1999 71),(R u53 Z2820 53)⟩,⟨Z619,Z1417,(R Z2222 u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z826 65),(R u91 Z1571 91),(R u48 Z2383 48),Z3501⟩,⟨Z999,Z1786,(R Z2588 u122 122),Z3760⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4061,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u121 Z1260 121),(R u57 Z2076 57),(R u121 Z2940 121)⟩,⟨(R u6 Z653 6),Z1457,(R Z2300 u61 61),Z3317⟩,⟨(R Z866 u2 2),Z1640,Z2421,Z3560⟩,⟨(R (R Z1056 u69 69) u117 117),(R u100 Z1850 100),Z2636,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3835,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u6 Z1071 6),(R u53 Z1869 53),(R Z2645 u123 123)⟩,⟨⟨Z478,Z4083,Z478,Z478⟩,(R Z1293 u58 58),Z2086,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R u70 Z670 70),Z1468,Z2305,Z3323⟩,⟨Z876,(R u1 Z1653 1),(R Z2430 u112 112),Z3569⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3875,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,(R u6 Z1925 6),(R u100 Z2689 100)⟩,⟨⟨(R Z552 u44 44),Z4126,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u91 Z1356 91),(R (R Z2141 u44 44) u58 58),(R Z3104 u122 122)⟩,⟨Z709,(R u32 Z1492 32),(R u48 Z2330 48),Z3382⟩,⟨Z925,Z1701,(R u57 (R u53 Z2499 53) 57),Z3645⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4022,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1153 71),(R u7 Z1968 7),Z2770⟩,⟨⟨Z596,(R (R Z4154 u56 56) u120 120),Z596,Z596⟩,(R u32 Z1393 32),(R (R Z2191 u44 44) u59 59),Z3199⟩,⟨Z792,(R Z1530 u96 96),Z2360,Z3437⟩,⟨Z967,Z1763,(R Z2566 u58 58),Z3718⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4045,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u57 Z1226 57),Z2005,Z2849⟩,⟨(R Z630 u69 69),Z1430,(R u100 Z2258 100),Z3247⟩,⟨(R u65 Z837 65),(R u91 Z1578 91),(R u48 Z2388 48),Z3512⟩,⟨(R u53 Z1013 53),(R u100 Z1829 100),Z2594,Z3778⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3854,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u6 Z1077 6),Z1889,Z2651⟩,⟨⟨Z504,Z4088,Z504,Z504⟩,Z1306,(R u121 Z2100 121),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u70 Z677 70),Z1479,Z2312,Z3335⟩,⟨Z884,(R u65 Z1670 65),(R u48 Z2444 48),Z3593⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3879,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1120 7),(R u70 Z1941 70),(R u53 Z2706 53)⟩,⟨⟨Z557,Z4131,Z557,Z557⟩,(R (R u91 Z1371 91) u123 123),Z2150,(R u121 Z3143 121)⟩,⟨(R u71 Z726 71),(R u32 Z1497 32),Z2334,Z3388⟩,⟨Z931,(R u100 Z1720 100),(R u57 (R u53 Z2506 53) 57),Z3670⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4028 u56 56) u120 120),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1163,(R u7 Z1977 7),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R Z604 u5 5),(R (R Z4162 u56 56) u120 120),(R Z604 u5 5),(R Z604 u5 5)⟩,(R u91 Z1404 91),Z2203,(R Z3207 u122 122)⟩,⟨(R u1 Z802 1),(R u32 Z1536 32),Z2365,Z3446⟩,⟨Z980,(R u100 Z1774 100),Z2571,Z3733⟩⟩,⟨⟨⟨Z453,Z4052,Z453,Z453⟩,(R u121 (R u91 Z1246 91) 121),(R u100 Z2038 100),(R (R Z2855 u117 117) u120 120)⟩,⟨(R u6 Z638 6),Z1445,Z2265,(R Z3260 u123 123)⟩,⟨Z849,(R u32 Z1590 32),Z2394,Z3531⟩,⟨Z1031,(R u100 Z1837 100),(R Z2616 u59 59),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3861,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1093 70),(R u6 Z1909 6),Z2675⟩,⟨⟨(R u91 Z512 91),Z4116,(R u91 Z512 91),(R u91 Z512 91)⟩,(R Z1317 u122 122),(R u121 Z2107 121),Z3096⟩,⟨(R u7 Z691 7),(R u32 Z1483 32),Z2320,Z3352⟩,⟨(R Z894 u66 66),(R u65 Z1679 65),(R (R u48 Z2459 48) u64 64),Z3618⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3883,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1129 7),(R u70 Z1949 70),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z575,Z4137,Z575,Z575⟩,Z1375,(R Z2164 u122 122),Z3158⟩,⟨(R u71 Z732 71),Z1513,(R u48 Z2340 48),Z3415⟩,⟨(R u91 Z939 91),Z1727,(R u121 Z2528 121),Z3697⟩⟩,⟨⟨⟨Z417,Z4032,Z417,Z417⟩,(R (R Z1186 u8 8) u56 56),(R u71 Z1993 71),Z2806⟩,⟨⟨Z613,Z4166,Z613,Z613⟩,(R u91 Z1411 91),(R Z2219 u123 123),Z3231⟩,⟨Z814,(R u32 Z1544 32),(R Z2379 u112 112),Z3491⟩,⟨Z995,(R u100 Z1780 100),Z2580,Z3756⟩⟩,⟨⟨⟨Z460,Z4057,Z460,Z460⟩,(R u121 (R u91 Z1255 91) 121),(R u57 Z2070 57),(R u57 Z2928 57)⟩,⟨(R u6 Z648 6),(R Z1453 u61 61),Z2278,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨Z858,(R (R u32 Z1610 32) u64 64),Z2401,Z3548⟩,⟨(R (R Z1053 u69 69) u117 117),(R u100 Z1847 100),Z2626,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3866,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1100 70),(R u6 Z1920 6),Z2682⟩,⟨⟨Z527,Z4121,Z527,Z527⟩,(R Z1321 u122 122),Z2126,(R (R Z3100 u122 122) u123 123)⟩,⟨(R u7 Z700 7),Z1487,Z2326,Z3375⟩,⟨Z902,(R u65 Z1685 65),(R u57 Z2490 57),Z3635⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4015,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1146 71),Z1958,(R u53 Z2759 53)⟩,⟨⟨Z580,(R (R Z4149 u56 56) u120 120),Z580,Z580⟩,Z1389,(R Z2169 u122 122),(R (R Z3182 u61 61) u64 64)⟩,⟨(R u48 (R u32 Z755 32) 48),Z1525,(R u48 Z2345 48),Z3424⟩,⟨Z952,Z1736,Z2548,Z3712⟩⟩,⟨⟨⟨Z433,Z4039,Z433,Z433⟩,(R (R (R Z1215 u72 72) u96 96) u120 120),(R u71 Z2000 71),(R u53 Z2821 53)⟩,⟨Z622,Z1421,(R u100 Z2251 100),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z828 65),(R u91 Z1572 91),(R u48 Z2384 48),Z3505⟩,⟨Z1000,Z1789,(R Z2589 u122 122),Z3762⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4062,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u121 Z1261 121),(R u57 Z2078 57),(R u121 Z2941 121)⟩,⟨(R u70 Z661 70),Z1458,(R Z2301 u61 61),Z3318⟩,⟨(R Z868 u2 2),(R u1 Z1644 1),Z2422,Z3563⟩,⟨Z1057,(R u100 Z1851 100),Z2639,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
