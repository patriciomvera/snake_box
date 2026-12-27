import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2346420 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457325) (lf 286725) (lf 286725)) (node (lf 16040452267) (lf 139652607492186) (lf 16040452267) (lf 16040452267)) (lf 58829040083011) (lf 15772442819)) (node (node (lf 401425) (lf 3514795) (lf 401425) (lf 401425)) (lf 66524816023605) (lf 6510223437) (lf 1071986469458493610)) (node (node (lf 10805829787) (lf 14630469637) (lf 10805829787) (lf 10805829787)) (lf 106115557187757) (lf 5973385289) (lf 811091)) (node (node (lf 101716168335525) (lf 119858042454056) (lf 101716168335525) (lf 101716168335525)) (lf 4765294659) (lf 139103053717709) (lf 141304359002337))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 864788446912512144) (lf 136355146301546) (lf 864788446912512144) (lf 864788446912512144)) (lf 981897982156300482) (lf 108203214782563297027211302)) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (lf 136901614280873) (lf 680003) (lf 139104127639757)) (node (node (lf 1008911880453079184) (lf 1187975) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 9298023808194401697964) (lf 104576584825607806998102042) (lf 17181909208)) (node (node (lf 102815948431523) (lf 128654940913716) (lf 102815948431523) (lf 102815948431523)) (lf 15235375299) (lf 69825364451407) (lf 3195139))) (node (node (node (lf 237573) (lf 3457353) (lf 237573) (lf 237573)) (lf 33538661834789) (lf 14027432133) (lf 843817)) (node (node (lf 155035032059931) (lf 3375485) (lf 155035032059931) (lf 155035032059931)) (lf 94905178115550791936065562) (lf 119311307530389) (lf 69826438324303)) (node (node (lf 29139809902627) (lf 11275477032) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117039) (lf 53332555817045) (lf 1711436586065690716)) (node (node (lf 7315267629) (lf 116561118134336) (lf 7315267629) (lf 7315267629)) (lf 954875284611965060) (lf 53332555735073) (lf 3195149))) (node (node (node (lf 647185) (lf 3408215) (lf 647185) (lf 647185)) (lf 846777897163571348) (lf 100949364644900102929465414) (lf 109412288176133265261609034)) (node (node (lf 2214830101) (lf 139269) (lf 2214830101) (lf 2214830101)) (lf 35738222026805) (lf 974943) (lf 909421)) (node (node (lf 1324083581899038754) (lf 1187940) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 11806208975238779568176) (lf 105180088500219139439820828) (lf 69826438225983)) (node (node (lf 1433647) (lf 138551887888456) (lf 1433647) (lf 1433647)) (lf 1646665) (lf 9445746397715736690848) (lf 3162395)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 8781505959783715651750) (lf 136354475212896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979607107) (lf 59930162520133)) (node (node (lf 1450129) (lf 3375461) (lf 1450129) (lf 1450129)) (lf 4362543145) (lf 123709085573325) (lf 7315742821)) (node (node (lf 14966579355) (lf 819205) (lf 14966579355) (lf 14966579355)) (lf 103916399665309) (lf 123709622493385) (lf 1859795)) (node (node (lf 828755251310133384) (lf 128654135607336) (lf 828755251310133384) (lf 828755251310133384)) (lf 5033746499) (lf 9298167940976811344028) (lf 141304358772929))) (node (node (node (lf 1351813) (lf 3506497) (lf 1351813) (lf 1351813)) (node (lf 3959840803) (lf 139654620758136) (lf 3959840803) (lf 3959840803)) (lf 5436448843) (lf 131407143297191)) (node (node (lf 117110136348821) (lf 3506547) (lf 117110136348821) (lf 117110136348821)) (lf 34638710399027) (lf 14295916691) (lf 130307833036972)) (node (node (lf 6644080675) (lf 12886007872) (lf 6644080675) (lf 6644080675)) (lf 1564735) (lf 121510733439179) (lf 140754200232120)) (node (node (lf 129204361715875) (lf 105565599039546) (lf 129204361715875) (lf 129204361715875)) (lf 55531042021443) (lf 123710025195679) (lf 3260675))) (node (node (node (lf 9887797121271134814212) (lf 3342667) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11363464596172608782372) (lf 15906480325) (lf 827465)) (node (node (lf 120407060603027) (lf 3473789) (lf 120407060603027) (lf 120407060603027)) (lf 103916399648939) (lf 119311307415701) (lf 140203773485287)) (node (node (lf 55528357437477) (lf 12483436602) (lf 55528357437477) (lf 55528357437477)) (lf 17114325179) (lf 51133398294605) (lf 14020088513050138345532)) (node (node (lf 90673421238059478307651620) (lf 126456722931776) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6912811079) (lf 12986944728738332016672) (lf 3326221))) (node (node (node (lf 1433745) (lf 3359067) (lf 1433745) (lf 1433745)) (lf 12819308723) (lf 16040730831) (lf 131407546245347)) (node (node (lf 6241361941) (lf 11274616837) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 5973385289) (lf 909361)) (node (node (lf 11745435815) (lf 15704662122) (lf 11745435815) (lf 11745435815)) (lf 11806208974138999439392) (lf 139103322218715) (lf 14093884496544365527102)) (node (node (lf 4228243499) (lf 14227898452) (lf 4228243499) (lf 4228243499)) (lf 99135164195684672269221896) (lf 7181475939) (lf 3178785)))) (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 4362477615) (lf 15704342628) (lf 4362477615) (lf 4362477615)) (lf 129206509478091) (lf 6778560549)) (node (node (lf 14161191059) (lf 3457383) (lf 14161191059) (lf 14161191059)) (lf 12953526453) (lf 1008921229322190992) (lf 68726792478797)) (node (node (lf 4362346525) (lf 15704342533) (lf 4362346525) (lf 4362346525)) (lf 106115557138605) (lf 123159866671304) (lf 8523817079)) (node (node (lf 32438613270563) (lf 102266661453876) (lf 32438613270563) (lf 32438613270563)) (lf 13356277955) (lf 1826911) (lf 141303956119745))) (node (node (node (lf 1630343) (lf 3178821) (lf 1630343) (lf 1630343)) (lf 12148170899) (lf 7315529805) (lf 130857387475110)) (node (node (lf 270357) (lf 3408249) (lf 270357) (lf 270357)) (lf 33539064422427) (lf 1744981) (lf 8523735147)) (node (node (lf 11208532131) (lf 15033491552) (lf 11208532131) (lf 11208532131)) (lf 69823216705583) (lf 122610245001371) (lf 8389615675)) (node (node (lf 1053937981860438178) (lf 123157785346106) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97926681079912863791333380) (lf 140202699612319) (lf 3416479))) (node (node (node (lf 1286277) (lf 3342673) (lf 1286277) (lf 1286277)) (lf 11363464596172608667668) (lf 5436465227) (lf 6778593321)) (node (node (lf 120409073901723) (lf 3383707) (lf 120409073901723) (lf 120409073901723)) (lf 105015911211163) (lf 990910679573217428) (lf 140203773485231)) (node (node (lf 99517145063587) (lf 13422960712) (lf 99517145063587) (lf 99517145063587)) (lf 17114325151) (lf 68725718605853) (lf 141304224522429)) (node (node (lf 15906218155) (lf 139650862661696) (lf 15906218155) (lf 15906218155)) (lf 113812943986883) (lf 123710025179345) (lf 3260687))) (node (node (node (lf 1695879) (lf 3178845) (lf 1695879) (lf 1695879)) (lf 104465954128038) (lf 14966972615) (lf 130307900334251)) (node (node (lf 12684861595) (lf 12482723845) (lf 12684861595) (lf 12684861595)) (lf 35738221977629) (lf 8120967257) (lf 1657385143260282928)) (node (node (lf 127005338427555) (lf 16912621692) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171361) (lf 121510733455517) (lf 141304358887615)) (node (node (lf 7449600047) (lf 138552693194836) (lf 7449600047) (lf 7449600047)) (lf 7969930299079227113608) (lf 6913024067) (lf 3227943)))) (node (node (node (node (lf 873787397950718084) (lf 3522875) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 106114751783081) (lf 128658296356966) (lf 106114751783081) (lf 106114751783081)) (lf 120410416439491) (lf 6913024039)) (node (node (lf 1220629) (lf 3457387) (lf 1220629) (lf 1220629)) (lf 16711688377) (lf 696403) (lf 7315693613)) (node (node (lf 10625756967207516209168) (lf 16912449541) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 139101174472861) (lf 52233044189211) (lf 974951)) (node (node (lf 10994520702001000833058) (lf 119858847760436) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 13624729795) (lf 8523620447) (lf 1157564758855778496))) (node (node (node (lf 900799099506311300) (lf 3211591) (lf 900799099506311300) (lf 900799099506311300)) (lf 12550824099) (lf 14027432139) (lf 6913040457)) (node (node (lf 729145) (lf 3506553) (lf 729145) (lf 729145)) (lf 32439015923739) (lf 12544182333624451366932) (lf 7449927727)) (node (node (lf 12013854883) (lf 16644104312) (lf 12013854883) (lf 12013854883)) (lf 140200686117051) (lf 999920078253801626) (lf 8255266907)) (node (node (lf 3288703019) (lf 136351925076026) (lf 3288703019) (lf 3288703019)) (lf 117111747322053) (lf 1144037465621381278) (lf 3547567))) (node (node (node (lf 1679517) (lf 3473749) (lf 1679517) (lf 1679517)) (lf 103916265447573) (lf 5302214727) (lf 1925227)) (node (node (lf 981886983818403986) (lf 3506559) (lf 981886983818403986) (lf 981886983818403986)) (lf 855787295844155546) (lf 778329) (lf 1144045712696983726)) (node (node (lf 810740302977712260) (lf 14630920282) (lf 810740302977712260) (lf 810740302977712260)) (lf 35738356260897) (lf 68725987057741) (lf 140754468700348)) (node (node (lf 12684992677) (lf 13422592072) (lf 12684992677) (lf 12684992677)) (lf 927851487757353094) (lf 9445746397716005191888) (lf 3408153))) (node (node (node (lf 927837191354318982) (lf 3408225) (lf 927837191354318982) (lf 927837191354318982)) (lf 12752142502) (lf 1712209) (lf 131407411765419)) (node (node (lf 12684861589) (lf 13422362629) (lf 12684861589) (lf 12684861589)) (lf 68723570810925) (lf 991321) (lf 974899)) (node (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 9445602264933595480224) (lf 139103322218709) (lf 140754603065534)) (node (node (lf 12819243183) (lf 126458467762266) (lf 12819243183) (lf 12819243183)) (lf 972891882211803272) (lf 106993846205060452603936802) (lf 3195179))))) (node (node (node (node (node (lf 548899) (lf 3457327) (lf 548899) (lf 548899)) (node (lf 12819226791) (lf 15033204832) (lf 12819226791) (lf 12819226791)) (lf 58829979623499) (lf 15772442787)) (node (node (lf 663569) (lf 3539297) (lf 663569) (lf 663569)) (lf 3825639465) (lf 6510223433) (lf 1062978719843958954)) (node (node (lf 12819112095) (lf 14630821978) (lf 12819112095) (lf 12819112095)) (lf 106115557187741) (lf 8120901717) (lf 811059)) (node (node (lf 101716168319113) (lf 123156577386536) (lf 101716168319113) (lf 101716168319113)) (lf 5033730115) (lf 139103053717661) (lf 141304359002305))) (node (node (node (lf 565253) (lf 3375425) (lf 565253) (lf 565253)) (node (lf 1466419) (lf 138554169589866) (lf 1466419) (lf 1466419)) (lf 1053955576194228418) (lf 131407143526599)) (node (node (lf 99516339626131) (lf 3359091) (lf 99516339626131) (lf 99516339626131)) (lf 136902151184553) (lf 6107586627) (lf 139104127639725)) (node (node (lf 1008911880453062800) (lf 11275395112) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 9298023808194401697948) (lf 122610379350227) (lf 17181909176)) (node (node (lf 129204227498147) (lf 136351522422836) (lf 129204227498147) (lf 129204227498147)) (lf 8338874188302428700867) (lf 8523604047) (lf 3219847))) (node (node (node (lf 368645) (lf 3162443) (lf 368645) (lf 368645)) (lf 29140480991253) (lf 14832771277) (lf 8121016361)) (node (node (lf 155037179543579) (lf 3391869) (lf 155037179543579) (lf 155037179543579)) (lf 94905178124557991190806554) (lf 121510330785941) (lf 69826438324271)) (node (node (lf 55528088969251) (lf 12080021521) (lf 55528088969251) (lf 55528088969251)) (lf 140200686117023) (lf 53332555817037) (lf 1711436586065690684)) (node (node (lf 4094009381) (lf 119859653066816) (lf 4094009381) (lf 4094009381)) (lf 1630279) (lf 12986944728738600517712) (lf 3244301))) (node (node (node (lf 647215) (lf 3424599) (lf 647215) (lf 647215)) (lf 828761849185206420) (lf 14027448523) (lf 109412288176133265261609002)) (node (node (lf 4093911069) (lf 1187845) (lf 4093911069) (lf 4093911069)) (lf 68723839311931) (lf 12618104422856315781190) (lf 7449976913)) (node (node (lf 1324114368627269666) (lf 15435874321) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 11806208975238779568160) (lf 105181121517887267174711324) (lf 14093884496544902529118)) (node (node (lf 3288719403) (lf 139651399532616) (lf 3288719403) (lf 3288719403)) (lf 44535120453701) (lf 9445746396616225063072) (lf 3195163)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 138553498501216) (lf 1450033) (lf 1450033)) (lf 12175256455500821782594) (lf 59930162520101)) (node (node (lf 1712273) (lf 3391845) (lf 1712273) (lf 1712273)) (lf 66524816023593) (lf 123709085573321) (lf 8389501035)) (node (node (lf 14966841503) (lf 1089636) (lf 14966841503) (lf 14966841503)) (lf 139100906021045) (lf 136904298930389) (lf 1859763)) (node (node (lf 828759099802173576) (lf 136350717116456) (lf 828759099802173576) (lf 828759099802173576)) (lf 6644359235) (lf 9298167940976811278492) (lf 141304224751841))) (node (node (node (lf 1613957) (lf 3522881) (lf 1613957) (lf 1613957)) (node (lf 1482931) (lf 139654889193596) (lf 1482931) (lf 1482931)) (lf 5167996997) (lf 130857387704518)) (node (node (lf 810733704834072708) (lf 3539315) (lf 810733704834072708) (lf 810733704834072708)) (lf 34638710399019) (lf 14698569923) (lf 138554371571884)) (node (node (lf 3422871587) (lf 13422878792) (lf 3422871587) (lf 3422871587)) (lf 35738356244527) (lf 121510733439131) (lf 8523849851)) (node (node (lf 129205167055019) (lf 109963645616186) (lf 129205167055019) (lf 129205167055019)) (lf 55531042054213) (lf 140202833862863) (lf 3285391))) (node (node (node (lf 1286289) (lf 3391821) (lf 1286289) (lf 1286289)) (lf 11363464596172608782356) (lf 15906611405) (lf 827433)) (node (node (lf 120409073885339) (lf 3506557) (lf 120409073885339) (lf 120409073885339)) (lf 103916399648923) (lf 121510330671253) (lf 131407411994831)) (node (node (lf 55528894308389) (lf 12885426193) (lf 55528894308389) (lf 55528894308389)) (lf 140200551866543) (lf 68725718605909) (lf 1711436585126035516)) (node (node (lf 11879686315) (lf 128655746220096) (lf 11879686315) (lf 11879686315)) (lf 6912794691) (lf 12986944727638820388896) (lf 3162383))) (node (node (node (lf 1695889) (lf 3391835) (lf 1695889) (lf 1695889)) (lf 12416606375) (lf 13893198023) (lf 131407546245323)) (node (node (lf 6241624093) (lf 11275378728) (lf 6241624093) (lf 6241624093)) (lf 68723570860077) (lf 8120901717) (lf 7449747505)) (node (node (lf 127005338443943) (lf 16643981329) (lf 127005338443943) (lf 127005338443943)) (lf 106115691421881) (lf 123709890977949) (lf 14093884494345342271550)) (node (node (lf 7449468971) (lf 126458065109076) (lf 7449468971) (lf 7449468971)) (lf 119310502125765) (lf 6778806339) (lf 3227941)))) (node (node (node (node (lf 1335443) (lf 3391803) (lf 1335443) (lf 1335443)) (node (lf 35737416605737) (lf 16643981412) (lf 35737416605737) (lf 35737416605737)) (lf 120410282221763) (lf 59930162274341)) (node (node (lf 12013756563) (lf 3359083) (lf 12013756563) (lf 12013756563)) (lf 12416622761) (lf 1008921229322158224) (lf 68726792478765)) (node (node (lf 6509830173) (lf 15704563818) (lf 6509830173) (lf 6509830173)) (lf 106115557138589) (lf 136354476007636) (lf 991351)) (node (node (lf 58827831877675) (lf 105565196386356) (lf 58827831877675) (lf 58827831877675)) (lf 13624713411) (lf 6510338139) (lf 1157564759124410592))) (node (node (node (lf 4899282953) (lf 3227973) (lf 4899282953) (lf 4899282953)) (lf 1532083) (lf 7315497029) (lf 1071983720075411622)) (node (node (lf 466965) (lf 3424633) (lf 466965) (lf 466965)) (lf 67624059232283) (lf 51132995624981) (lf 7449960495)) (node (node (lf 11476967587) (lf 1106020) (lf 11476967587) (lf 11476967587)) (lf 1432179870104240174) (lf 120410684874907) (lf 8523833451)) (node (node (lf 1053944579064430763) (lf 12483067962) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 97926681115943859833552900) (lf 1144037465621479630) (lf 3449251))) (node (node (node (lf 1417349) (lf 3375445) (lf 1417349) (lf 1417349)) (lf 103916265447603) (lf 5436465223) (lf 991305)) (node (node (lf 120409073868947) (lf 3408255) (lf 120409073868947) (lf 120409073868947)) (lf 102816351084699) (lf 972894631594852500) (lf 140203773452495)) (node (node (lf 99517413499043) (lf 14227767313) (lf 99517413499043) (lf 99517413499043)) (lf 9371810785588751483038) (lf 53332555767885) (lf 139104127525053)) (node (node (lf 11879686309) (lf 116561655005256) (lf 11879686309) (lf 11879686309)) (lf 127007083520195) (lf 141302345490649) (lf 3293455))) (node (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (lf 12752191666) (lf 16040714439) (lf 130307900137643)) (node (node (lf 14832345243) (lf 12483338298) (lf 14832345243) (lf 14832345243)) (lf 68723839311925) (lf 794713) (lf 1007735)) (node (node (lf 15503515811) (lf 17046683665) (lf 15503515811) (lf 15503515811)) (lf 141300197728441) (lf 139103053766861) (lf 141304358756543)) (node (node (lf 91277957943850287122169894) (lf 139652204838996) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 936859236700815496) (lf 6913024035) (lf 3408169)))) (node (node (node (node (lf 1089541) (lf 3178813) (lf 1089541) (lf 1089541)) (node (lf 106114751766697) (lf 136354877866086) (lf 106114751766697) (lf 106114751766697)) (lf 129206509461699) (lf 7449927719)) (node (node (lf 3557007381) (lf 3285391) (lf 3557007381) (lf 3557007381)) (lf 16711622825) (lf 6107603027) (lf 8389501005)) (node (node (lf 123705863954589) (lf 16912523388) (lf 123705863954589) (lf 123705863954589)) (lf 139100905971885) (lf 51133398278171) (lf 2039929)) (node (node (lf 10994736874783114616866) (lf 123157382692916) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14161600707) (lf 69825498701903) (lf 1157563659344150720))) (node (node (node (lf 237585) (lf 3227975) (lf 237585) (lf 237585)) (lf 12550824083) (lf 13758980293) (lf 6913040425)) (node (node (lf 10330573028833030733832) (lf 3539321) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 67623924883483) (lf 12544200348022960848916) (lf 8523735119)) (node (node (lf 15235080355) (lf 16912539772) (lf 15235080355) (lf 15235080355)) (lf 12953575599) (lf 990912328639266970) (lf 8255266875)) (node (node (lf 3020251173) (lf 138550948364346) (lf 3020251173) (lf 3020251173)) (lf 918844288368394372) (lf 1144036915530023070) (lf 3383707))) (node (node (node (lf 1679533) (lf 3490133) (lf 1679533) (lf 1679533)) (lf 101716973625493) (lf 7449731147) (lf 59930565173291)) (node (node (lf 2214830107) (lf 3539327) (lf 2214830107) (lf 2214830107)) (lf 846779546229620890) (lf 729159) (lf 1076488969238724782)) (node (node (lf 810742502000967812) (lf 15033171985) (lf 810742502000967812) (lf 810742502000967812)) (lf 35738356162593) (lf 68725987057693) (lf 139104060407996)) (node (node (lf 15906218149) (lf 126457259802696) (lf 15906218149) (lf 15906218149)) (lf 1035937878814244998) (lf 8302034753247350751392) (lf 3424537))) (node (node (node (lf 1187857) (lf 3440993) (lf 1187857) (lf 1187857)) (lf 1515577) (lf 53331750412361) (lf 129207851638955)) (node (node (lf 14832345237) (lf 13422862408) (lf 14832345237) (lf 14832345237)) (lf 68723570810909) (lf 53332287332425) (lf 1007715)) (node (node (lf 3288670247) (lf 105564391079976) (lf 3288670247) (lf 3288670247)) (lf 9445602264933327044768) (lf 123709890928797) (lf 140754602934462)) (node (node (lf 16040468655) (lf 128657491050586) (lf 16040468655) (lf 16040468655)) (lf 1663051) (lf 15772475619) (lf 3244331))))) (node (node (node (node (node (lf 141841429446660) (lf 3375413) (lf 141841429446660) (lf 141841429446660)) (node (lf 16040452263) (lf 126458870415456) (lf 16040452263) (lf 16040452263)) (lf 50033081278531) (lf 1053968771877191842)) (node (node (lf 1187977) (lf 3309923) (lf 1187977) (lf 1187977)) (lf 66524279119913) (lf 101553310987325458780586000) (lf 1071985919098699946)) (node (node (lf 14966595743) (lf 15033171973) (lf 14966595743) (lf 14966595743)) (lf 139101174472891) (lf 6510288969) (lf 679987)) (node (node (lf 828759099802173604) (lf 11275108392) (lf 828759099802173604) (lf 828759099802173604)) (lf 5570601027) (lf 9298167940976811344076) (lf 141304358969569))) (node (node (node (lf 1122437) (lf 3408193) (lf 1122437) (lf 1122437)) (node (lf 3959857203) (lf 139653681234026) (lf 3959857203) (lf 3959857203)) (lf 1053962173398212802) (lf 131407143526567)) (node (node (lf 117108525670547) (lf 3391859) (lf 117108525670547) (lf 117108525670547)) (lf 1116998273120764072) (lf 14698586323) (lf 138554371817676)) (node (node (lf 1335331) (lf 12080701492) (lf 1335331) (lf 1335331)) (lf 9298023808194401632412) (lf 122610379350219) (lf 140754200232120)) (node (node (lf 129205167038635) (lf 138550545711156) (lf 129205167038635) (lf 129205167038635)) (lf 1613893) (lf 123710025195727) (lf 3227907))) (node (node (node (lf 630789) (lf 3195211) (lf 630789) (lf 630789)) (lf 33538661720085) (lf 15906513101) (lf 6912811049)) (node (node (lf 102815008792731) (lf 3416479) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559979) (lf 121510599237829) (lf 69826438291535)) (node (node (lf 55528894275619) (lf 12080783412) (lf 55528894275619) (lf 55528894275619)) (lf 12819325103) (lf 68725987057755) (lf 1711436586065559612)) (node (node (lf 7315234853) (lf 123158187999296) (lf 7315234853) (lf 7315234853)) (lf 4899528771) (lf 12986944728738600517664) (lf 3260685))) (node (node (node (lf 148439304618000) (lf 3473751) (lf 148439304618000) (lf 148439304618000)) (lf 846776247694688404) (lf 14027448519) (lf 109411845445267746617638954)) (node (node (lf 6241394717) (lf 1089553) (lf 6241394717) (lf 6241394717)) (lf 33539064504365) (lf 1777753) (lf 7449976881)) (node (node (lf 11342766243) (lf 15436226662) (lf 11342766243) (lf 11342766243)) (lf 11806208975238779502624) (lf 123709890978005) (lf 14093884496544902529086)) (node (node (lf 7449485359) (lf 119860995244116) (lf 7449485359) (lf 7449485359)) (lf 4899528773) (lf 1859683) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3506485) (lf 1204359) (lf 1204359)) (node (lf 26941189365801) (lf 139653010145376) (lf 26941189365801) (lf 26941189365801)) (lf 12175328513094859710530) (lf 55531981545509)) (node (node (lf 10403094675) (lf 3424613) (lf 10403094675) (lf 10403094675)) (lf 8120705081) (lf 123709085556937) (lf 68726792478821)) (node (node (lf 999903581619609754) (lf 15435874309) (lf 999903581619609754) (lf 999903581619609754)) (lf 139100906021037) (lf 136903762026697) (lf 1728691)) (node (node (lf 828759099802157192) (lf 138549740404776) (lf 828759099802157192) (lf 828759099802157192)) (lf 6644392003) (lf 9298154428528259072156) (lf 141304224751809))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (lf 12550840499) (lf 5436448837) (lf 130857387704486)) (node (node (lf 954848892909928580) (lf 3252619) (lf 954848892909928580) (lf 954848892909928580)) (lf 34638710399003) (lf 14698569875) (lf 1957999)) (node (node (lf 3422904355) (lf 14228185172) (lf 3422904355) (lf 3422904355)) (lf 69823350956091) (lf 121510733373595) (lf 8389615723)) (node (node (lf 129205167022243) (lf 116560715481146) (lf 129205167022243) (lf 129205167022243)) (lf 55531042086981) (lf 140202833862815) (lf 3326211))) (node (node (node (lf 1417361) (lf 3457359) (lf 1417361) (lf 1417361)) (lf 11363446580124630417428) (lf 8707854109071898132676) (lf 8121000009)) (node (node (lf 102815008776339) (lf 3539325) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 990910679573217476) (lf 131407411994799)) (node (node (lf 55528894341157) (lf 12886089792) (lf 55528894341157) (lf 55528894341157)) (lf 140200551866527) (lf 51133398294557) (lf 141304224653533)) (node (node (lf 11611234469) (lf 136352327729216) (lf 11611234469) (lf 11611234469)) (lf 6912860231) (lf 123710025212121) (lf 3211535))) (node (node (node (lf 1302663) (lf 3440987) (lf 1302663) (lf 1302663)) (lf 12819308711) (lf 14966972619) (lf 131407546245291)) (node (node (lf 10805813403) (lf 12080021509) (lf 10805813403) (lf 10805813403)) (lf 68723570860061) (lf 729173) (lf 893009)) (node (node (lf 15503532199) (lf 16644186232) (lf 15503532199) (lf 15503532199)) (lf 141300197744829) (lf 121510733455565) (lf 115457101795695841518534718)) (node (node (lf 4228243495) (lf 128657088397396) (lf 4228243495) (lf 4228243495)) (lf 119310502109321) (lf 6778806307) (lf 3309861)))) (node (node (node (node (lf 1597587) (lf 3440955) (lf 1597587) (lf 1597587)) (node (lf 4362477613) (lf 16912449636) (lf 4362477613) (lf 4362477613)) (lf 129206375243971) (lf 13134568224772871192612)) (node (node (lf 14161240211) (lf 3391851) (lf 14161240211) (lf 14161240211)) (lf 16711622837) (lf 1008921229187940496) (lf 8389501029)) (node (node (lf 53330676293661) (lf 16643981317) (lf 53330676293661) (lf 53330676293661)) (lf 139101174472885) (lf 136354476007624) (lf 8523800679)) (node (node (lf 58827831894059) (lf 109963242962996) (lf 58827831894059) (lf 58827831894059)) (lf 14161584323) (lf 69825498701915) (lf 1157564759124410560))) (node (node (node (lf 9740205152083120300036) (lf 3342661) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 1466531) (lf 7315628109) (lf 843877)) (node (node (lf 466977) (lf 3449251) (lf 466977) (lf 466977)) (lf 34638576115739) (lf 12544200349672429731908) (lf 8523735143)) (node (node (lf 15235063971) (lf 15436144742) (lf 15235063971) (lf 15235063971)) (lf 12953575611) (lf 999920078253867210) (lf 8523833435)) (node (node (lf 1053944579064422562) (lf 126456320278586) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111478853827) (lf 1008928926708908190) (lf 3482023))) (node (node (node (lf 1679493) (lf 3391829) (lf 1679493) (lf 1679493)) (lf 103915996995733) (lf 6376005711) (lf 991273)) (node (node (lf 837756402579759250) (lf 3441023) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844221098) (lf 990909030104334484) (lf 140203773452463)) (node (node (lf 99517413531813) (lf 14228267092) (lf 99517413531813) (lf 99517413531813)) (lf 1581121) (lf 68725987057749) (lf 140754468831452)) (node (node (lf 12685025453) (lf 119860189937736) (lf 12685025453) (lf 12685025453)) (lf 127007486189767) (lf 141302345490641) (lf 3326223))) (node (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (lf 12349489318) (lf 16040845519) (lf 131407411962059)) (node (node (lf 12684894365) (lf 12885426181) (lf 12684894365) (lf 12684894365)) (lf 68723839311917) (lf 8120901705) (lf 974947)) (node (node (lf 15503581351) (lf 17046839422) (lf 15503581351) (lf 15503581351)) (lf 9445602264933595545776) (lf 139103053766813) (lf 140203773386943)) (node (node (lf 11879702699) (lf 123159932829786) (lf 11879702699) (lf 11879702699)) (lf 972888033719779464) (lf 7181459523) (lf 3457321)))) (node (node (node (node (lf 73733) (lf 3277117) (lf 73733) (lf 73733)) (node (lf 797232803100295312) (lf 138553901154406) (lf 797232803100295312) (lf 797232803100295312)) (lf 129207314800843) (lf 7986798631)) (node (node (lf 5704491029) (lf 3408241) (lf 5704491029) (lf 5704491029)) (lf 106115288703145) (lf 5704933443) (lf 8389500973)) (node (node (lf 864779649745649808) (lf 17046683653) (lf 864779649745649808) (lf 864779649745649808)) (lf 139100905971869) (lf 104576584825608357357961290) (lf 1693419988264353848)) (node (node (lf 10994736881380184383522) (lf 12080414772) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 15235342531) (lf 6376087631) (lf 3162371))) (node (node (node (lf 368657) (lf 3342663) (lf 368657) (lf 368657)) (lf 1482805) (lf 14832738507) (lf 991335)) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (lf 94905178124558541550665770) (lf 12544200349672429617172) (lf 8523735087)) (node (node (lf 8338730055520019054755) (lf 17046757502) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12953575583) (lf 999919527894007962) (lf 8255135803)) (node (node (lf 7315234859) (lf 139650460008506) (lf 7315234859) (lf 7315234859)) (lf 954873085387358340) (lf 1843297) (lf 3211529))) (node (node (node (lf 918828892453732484) (lf 3539285) (lf 918828892453732484) (lf 918828892453732484)) (lf 103915996881045) (lf 7449731143) (lf 59930564976683)) (node (node (lf 1946378261) (lf 1105925) (lf 1946378261) (lf 1946378261)) (lf 855786745484361882) (lf 974937) (lf 1144045712696787118)) (node (node (lf 810742502202318980) (lf 15033573472) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738222010417) (lf 68725718556749) (lf 2089087)) (node (node (lf 15906349229) (lf 128656283091016) (lf 15906349229) (lf 15906349229)) (lf 1035941177416278150) (lf 9445746397716005191840) (lf 3473689))) (node (node (node (lf 139273) (lf 3473761) (lf 139273) (lf 139273)) (lf 35737953542185) (lf 6510223439) (lf 1071986469458690250)) (node (node (lf 14832607389) (lf 14227767301) (lf 14832607389) (lf 14832607389)) (lf 95507501207548606221221916) (lf 66526963769429) (lf 1007699)) (node (node (lf 89462576903014139050622984) (lf 109962437656616) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9445602263833815416992) (lf 139103322218701) (lf 140203706269886)) (node (node (lf 11745452199) (lf 136354072559706) (lf 11745452199) (lf 11745452199)) (lf 43435877294147) (lf 15504007363) (lf 3260715))))) (node (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 16040583343) (lf 128657893703776) (lf 16040583343) (lf 16040583343)) (lf 58829979639883) (lf 6778806341)) (node (node (lf 1319057) (lf 3342691) (lf 1319057) (lf 1319057)) (lf 8120639541) (lf 114912858317001) (lf 1941613)) (node (node (lf 12819095707) (lf 15033475168) (lf 12819095707) (lf 12819095707)) (lf 103916399665325) (lf 8120967257) (lf 13651140118577370775602)) (node (node (lf 792726454291169416) (lf 126455112319016) (lf 792726454291169416) (lf 792726454291169416)) (lf 6644342851) (lf 8265136760400524181660) (lf 141304358969537))) (node (node (node (lf 1220741) (lf 3440961) (lf 1220741) (lf 1220741)) (node (lf 3557187619) (lf 138555109113976) (lf 3557187619) (lf 3557187619)) (lf 1679437) (lf 127008828350631)) (node (node (lf 117110136283283) (lf 3424627) (lf 117110136283283) (lf 117110136283283)) (lf 1531963) (lf 14295916739) (lf 138554371817644)) (node (node (lf 2885984291) (lf 12483354682) (lf 2885984291) (lf 2885984291)) (lf 9298023808193998979228) (lf 122610379350171) (lf 16711876792)) (node (node (lf 102816082649251) (lf 139650057355316) (lf 102816082649251) (lf 102816082649251)) (lf 46734412128323) (lf 140202833862875) (lf 3252619))) (node (node (node (lf 368669) (lf 3244363) (lf 368669) (lf 368669)) (lf 93089501971846011145191444) (lf 14832738501) (lf 991333)) (node (node (lf 120407194837147) (lf 3441021) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559963) (lf 121510599237781) (lf 69826438291503)) (node (node (lf 29140078370853) (lf 12482723857) (lf 29140078370853) (lf 29140078370853)) (lf 12819325087) (lf 53332555816989) (lf 14020088513050138345532)) (node (node (lf 7315365933) (lf 12885721152) (lf 7315365933) (lf 7315365933)) (lf 5302198343) (lf 12986944728738600452128) (lf 3293453))) (node (node (node (lf 1302673) (lf 3490135) (lf 1302673) (lf 1302673)) (lf 846777897163456660) (lf 14966989007) (lf 109412288176133265261412394)) (node (node (lf 4093878293) (lf 1187973) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 6510288981) (lf 909393)) (node (node (lf 127004935774371) (lf 15704342545) (lf 127004935774371) (lf 127004935774371)) (lf 11806208975238511067168) (lf 123709890977997) (lf 14093884496544902398014)) (node (node (lf 3154468903) (lf 123159530176596) (lf 3154468903) (lf 3154468903)) (lf 5436416069) (lf 6913040483) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3522869) (lf 1335431) (lf 1335431)) (node (lf 35737416622121) (lf 15435874404) (lf 35737416622121) (lf 35737416622121)) (lf 120410416455883) (lf 7315693637)) (node (node (lf 12013707411) (lf 3457381) (lf 12013707411) (lf 12013707411)) (lf 8120639529) (lf 941365585509941392) (lf 59930565189677)) (node (node (lf 1318945) (lf 15436128358) (lf 1318945) (lf 1318945)) (lf 139100906021021) (lf 136904298930377) (lf 15168323762)) (node (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (lf 97322144410151951708749891) (lf 9298167940976408625308) (lf 141304224555201))) (node (node (node (lf 1368199) (lf 3490115) (lf 1368199) (lf 1368199)) (lf 12148170915) (lf 6241787981) (lf 127008761233574)) (node (node (lf 954862087519248516) (lf 3375481) (lf 954862087519248516) (lf 954862087519248516)) (lf 33539064487963) (lf 981901281160872082) (lf 7449960551)) (node (node (lf 6644129827) (lf 14630838362) (lf 6644129827) (lf 6644129827)) (lf 69823350956079) (lf 122610245066907) (lf 8389615707)) (node (node (lf 837765199746654370) (lf 119859250413626) (lf 837765199746654370) (lf 837765199746654370)) (lf 97926090784102505085681668) (lf 140202699612367) (lf 3350935))) (node (node (node (lf 1679505) (lf 3178833) (lf 1679505) (lf 1679505)) (lf 11363464594523139899412) (lf 1695823) (lf 8120999977)) (node (node (lf 120407194820755) (lf 3359103) (lf 120407194820755) (lf 120407194820755)) (lf 105015911276699) (lf 8117540287063797563540) (lf 140203773485263)) (node (node (lf 88255274378863047984037892) (lf 13422362641) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 17114325167) (lf 68725718605901) (lf 141304224653501)) (node (node (lf 12684992683) (lf 138551351017536) (lf 12684992683) (lf 12684992683)) (lf 12027736546106405347394) (lf 141302345490653) (lf 3244303))) (node (node (node (lf 1433735) (lf 3490139) (lf 1433735) (lf 1433735)) (lf 12819259559) (lf 16040714443) (lf 130307900334283)) (node (node (lf 10537361557) (lf 12080685108) (lf 10537361557) (lf 10537361557)) (lf 35738221977645) (lf 6510288969) (lf 892977)) (node (node (lf 11745419427) (lf 16912449553) (lf 11745419427) (lf 11745419427)) (lf 141300197744817) (lf 139103053766869) (lf 141304358887647)) (node (node (lf 7449468967) (lf 136353669906516) (lf 7449468967) (lf 7449468967)) (lf 972891882211819716) (lf 7181492323) (lf 3211559)))) (node (node (node (node (lf 1597603) (lf 3506491) (lf 1597603) (lf 1597603)) (node (lf 4362477609) (lf 17046683748) (lf 4362477609) (lf 4362477609)) (lf 129207314784459) (lf 1892455)) (node (node (lf 945853788618653843) (lf 3441003) (lf 945853788618653843) (lf 945853788618653843)) (lf 12953526441) (lf 1728595) (lf 7315693645)) (node (node (lf 6510092321) (lf 16644087928) (lf 6510092321) (lf 6510092321)) (lf 139101174472877) (lf 1794139) (lf 1040503)) (node (node (lf 58827831861283) (lf 116560312827956) (lf 58827831861283) (lf 58827831861283)) (lf 15235326147) (lf 6510338127) (lf 1157564759124213952))) (node (node (node (lf 756683911430455428) (lf 3162439) (lf 756683911430455428) (lf 756683911430455428)) (lf 1466515) (lf 100344827939109294114947140) (lf 8121016421)) (node (node (lf 729121) (lf 3473785) (lf 729121) (lf 729121)) (lf 34638576050203) (lf 12544200349672429731860) (lf 7449927759)) (node (node (lf 11476983971) (lf 15704580202) (lf 11476983971) (lf 11476983971)) (lf 106115691405471) (lf 999920078253867162) (lf 8523833403)) (node (node (lf 1417261) (lf 128655343566906) (lf 1417261) (lf 1417261)) (lf 117111747289283) (lf 1144037465621479582) (lf 3514795))) (node (node (node (lf 1417373) (lf 3424597) (lf 1417373) (lf 1417373)) (lf 103916265447589) (lf 7449747535) (lf 598057)) (node (node (lf 981871590655615122) (lf 3473791) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221082) (lf 990910679573102740) (lf 1144045712696983758)) (node (node (lf 774711505958748292) (lf 14630469649) (lf 774711505958748292) (lf 774711505958748292)) (lf 35738356260913) (lf 53332555767837) (lf 140754468831420)) (node (node (lf 15906250925) (lf 123158724870216) (lf 15906250925) (lf 15906250925)) (lf 127007486173379) (lf 141302345474265) (lf 3375385))) (node (node (node (lf 1695919) (lf 3375457) (lf 1695919) (lf 1695919)) (lf 12752191654) (lf 8781650092566125297862) (lf 131407411962027)) (node (node (lf 14832378013) (lf 12885991488) (lf 14832378013) (lf 14832378013)) (lf 68723839311901) (lf 729161) (lf 974931)) (node (node (lf 8486285992611741450374) (lf 98967321215016) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9445602264933595545760) (lf 123709890928845) (lf 140754603065566)) (node (node (lf 11879702695) (lf 14630551642) (lf 11879702695) (lf 11879702695)) (lf 972891882211819656) (lf 7181459491) (lf 3162411)))) (node (node (node (node (lf 172037) (lf 3277119) (lf 172037) (lf 172037)) (node (lf 864788446912544912) (lf 139653412798566) (lf 864788446912544912) (lf 864788446912544912)) (lf 129207314768067) (lf 6912794663)) (node (node (lf 5704687637) (lf 3457393) (lf 5704687637) (lf 5704687637)) (lf 136902151184565) (lf 745555) (lf 68726792429613)) (node (node (lf 1008894837821505680) (lf 17046741118) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 7084401006900703232156) (lf 104576584825608357357961242) (lf 141303956054201)) (node (node (lf 102816082665643) (lf 126455917625396) (lf 102816082665643) (lf 102816082665643)) (lf 14161633475) (lf 8523604059) (lf 3187075))) (node (node (node (lf 630801) (lf 3424585) (lf 630801) (lf 630801)) (lf 31339638579237) (lf 15906480331) (lf 843849)) (node (node (lf 50031738724379) (lf 3219847) (lf 50031738724379) (lf 50031738724379)) (lf 94905178124558541550665754) (lf 121510599237843) (lf 69826438324327)) (node (node (lf 1351717) (lf 11274616849) (lf 1351717) (lf 1351717)) (lf 17114341567) (lf 1810525) (lf 2072701)) (node (node (lf 3288703013) (lf 109964048269376) (lf 3288703013) (lf 3288703013)) (lf 954875284410613892) (lf 53332690051153) (lf 3178765))) (node (node (node (lf 385041) (lf 3359063) (lf 385041) (lf 385041)) (lf 846777897163571364) (lf 7449862223) (lf 61030076801099)) (node (node (lf 6241361947) (lf 1106053) (lf 6241361947) (lf 6241361947)) (lf 1548349) (lf 778323) (lf 1144045712428351662)) (node (node (lf 1368103) (lf 819217) (lf 1368103) (lf 1368103)) (lf 35738221944865) (lf 68725718556701) (lf 69827243532351)) (node (node (lf 8707709976289488486564) (lf 136352864600136) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1035941177349128326) (lf 9445746397716005126304) (lf 3490073))) (node (node (node (lf 270353) (lf 3490145) (lf 270353) (lf 270353)) (lf 4362543157) (lf 53331750395977) (lf 1071986469458690218)) (node (node (lf 8117414157133615939732) (lf 14228168788) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 95509714816837451367415836) (lf 6510288981) (lf 1007667)) (node (node (lf 97318121824421) (lf 116559507521576) (lf 97318121824421) (lf 97318121824421)) (lf 1597507) (lf 139103322218653) (lf 141304359002361)) (node (node (lf 12819226795) (lf 138553095848026) (lf 12819226795) (lf 12819226795)) (lf 50032947060803) (lf 15504007331) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p2346420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ce44fa8a5d05921dd453ac20504f1297652d80c5140e1ccc506872d14161ce44fa895d126229743b88a7508de14e4163875894bb03145038733141a1cb45058a5d0da629ea52eca5b018a281c39c89f514ba2a6453e4a9b887e1d5254cc70d059614da53ec0c5140e1ccc506872d14161dec3c189c50efe282452e830b13360a043568a5b0e7227d437d86f314fa14dc16e8539094a063c1fd8a3b115e280c3dd86891126199253ec0c5140e1ccc506873913ea257449880d100f21b5453e4a5d94b60314503872d14ba282a542c19f05b129d61a6834b00f1296e11980c5140e1cb4505873913ea15cc4ae89070aea01741868733141a29d416a81d114b61d5a53ec63d140929d60628a070e6629f2529c8c51161224645088909493292400240c5818a2a64506441589521c3a062ca531416031420a81ab035a06944ae8931120e1cd453a89f5083e107420b841b003201e402e80d3047615d45424a99869210540628a53141619e45304a53818a10540d581ad034a257449889070e561cbc50689f5083e107420b841b003201e402e8a5301a608ec1a68a9781fa0b5a542c2d7021614da529c0c5082a06ac0d6895d1262241c395872f141a27d420f82c900320b160698536818b10540d68931120e0b14529870d083627d439a8a0d018a2a061a482d694ff2a2c42f40c5920e24c420a81ad14a6106c4fa872f14161c2453f867d1406257452b82c5012a03145408647141129fe4838931082a06b4529841b13ea1cbc5058735141a0b1433686c90eae2a145024a53882a06ac0d2895d1262241c5298a7f141a1cac39a8a0b13ea034406980cb00f2299c52b805d0cfa15cc23a853494ff294c20a81ab034a2574498890714fe282c39789f501a2034c06582c914e2299c02e8535151f112c33e4a7f882a294c16982c514fe105452982d3151e19dc3874a8f92ba241c0798a570cfa17ec5444a53951e294c29e89f50e6a283454ac3490ef92a3e498895d058a294c29e89f50e6a2834538834d14d529fe3ad86710e1d294e20a81ab035a069452989f50e6a28341a482c514d708cc16b4a5392ba24c4483853b059228343958a0b14d615d402e42c5882a06ac0d6895d1262241c1668a7f141a0b14505872f13ea106c29e82c98b6216bc03c42c594fe283420a82c5059225744838a83151e2a445028a530efe1c3c549c6770ef12a462fd870e8f431e840024a8f8e1219f43648a8995122812546c4e5096d2a2e3dd8852951318d45014a87813e092a542c77f14a529fe20a82cd035a06944ae8931120e1cac39a8a0b13ea0c3c539c05d14d715cc29d841b895a12ac00c441592ba241c53584150e121c2c16d841b14e628343958735141627d4187830d0a7629de2b9805c94e7106c53584150e160b6c16e870912ba24c4483834d069629c403c86811506282c39789f50b5e14f220dca6b082a1c2c16d82dd12ba24c44838a75141a0d341a580790822107453f441594d62574498890714e628345428a710d0a105416d82d9047208ec20d8018882b24c44ae8a73141a2a1453886850cfe29ac4838a83082a282c39789f5083a01e41a58a7705b92a165398a0d14d625744988907069a0b6416e870d047208ec00c84150d062a0c505872f13ea16c429e4a83861e295a20ac95d120e107c20a8a7f93ea1cbc505830f061a0172539ca6b12ba24c4483872b0e6a282c4fa8a73083e29d416d8a77847208ec00c4a758e56282c1878a7694e71a0c52b830f0aea0b6c386853a94d72574498890714e603c453580d101a6299c53c8a71141a1cac53b8a0b14ae29d253cc67f0d0a077421f805c94d729cc078895d120e27d453c872f14d529ce53980d3047627d416a873514fb0d245064a7392ba24c44838a67150603440658a73003208e416a8a7d0cfe1a1452b841d141601e43958a7e9507241c49889f50e6a2834541801904722962541ca83120e24c4533823305aa29f420d8684950727d439a8a0d069a298a539c95d1262241c06880cb14d2107c52b868514161cac5394a8193ea035c39a872f01e62834505877f0eb1106e4ae8931083e106c4fa80790e6a29fe1a58a0c94fb041c4ae8931120e081c03c86cf08de283453a872b0e6a282c4fa80cb14ad29e64fa872f14161cd45068a7512ba24c448382c701e20c3402e8415087a104453c80cd02120064301867f0d9229ee502863d14121dfc3bd4a7993ea1cbc5058735141a257449880790da219fc2fd87550efe28ca53bc95d120e1cac39a8a0b13ea0c3420b805c94eb257449889070d061a0430086030032034c06689f50e6a29ce5068a718da21b3c03c4a6f8f9a29b602487a30f8129ae52b8a0a8f3b1e7c3ce800494d3180420f868294cf1804301801894cb0014024879d117a1efa531c23305a9298650186471412297e3bf877894bb1ccc506875914b71dfc51e8a0894b30d2416a4a578d461a8402e4a55883a16bc29a4a538c7a2822528c70b1481293e34a8a4d85e61d0a1e8c3d1149710641d14a4980ca1e8445f87cc948f1f340324a458f66231a521c1670c5d29060b6862e947f05441314a3d8c8e280a51dca2f0e3928e6146871c946f18f44f544f589e213d44eb4a33946628d65098635143528ce323863d141d28c62788a02945f28bc27584f113cd28be4f784e7141128b606a800700b9) (ReplayFast.packedGroup 6 0xa543914aed8f16238c46e834f06a201e42d587770da611a448685e10a1e21c631f88f88ddf011408b8905016e02d447188dd0e262bb448e8349069e0d4447880790b3a2464171871d116222cc3d887b31186209c3a186ef06c116762d587810eee1b4c3f84045817a02d405b8117120a167448e8717008a010447080230042007c576891515fe23b4583891905e609444028807101220343dd87b10f661edc4678825118e216c3b2876706c21d1426f85a30b3e079425c80650ac21f2c45e8870960f2bfc476859d123a008400f8b0304a2093416f82e104460b5c4784b05893212e2581c80d0f6e216c40287bb119e1e2c38b8023003e1d9c39084df0a1612e447e4aff84560a541394aed8e2e02dc05a80bd0046007c38e88af11621eec3d888cf10aa1d9c26f859f0972240447e84a515d929c617187448c8b1e1447188dd0ef61de42d585ad00f21b54102890d04ee0a6c32088e88b3b2bfc48a878511c623743bd87790b4e16ac2d6890100f229c424f86d5040a244448682790b3a1c642f7822311e21914580c707100a23444514aff8e262bfc47188dd0ef61de42d585ad00f21b543f84aff8042007c3c0871d123222c445987b10f66201c4138aff11e208cc13982d705be09441b088ed042e0a4c4744aff80420b8c558836111da085c579c22b15e623a257ec3b709992bee151872295f3155425e4af791622bd646288c295e70a4c1394aeb8f221c82574c2bb10092ae6011801f15712b3e35a87648fdf0a7c39141e784560a44139417b91c21c7445787bb119e1d9c3b2845f15d1058605b80b502be05ec474816103ce1fbc48a829b04ea08cc3918acf11e223d43988737022e246448e878112091fc631e890c8fdf1bfc3798af283db1294575416191d2057c0208001065207b40b087ef0f461f8c06082b5055a09dc14d89150e26008457288ed03df2bc412441e7816a02dc0bd88e902be008400f81ef122a0a6c55b827704ea23b4111870b04661c8c47887f104a2079c402890d0f7618b446786ad0ee22b2c48e41ef816a02dc0bd88e915ea088c389815f00822384572827911da089447880c10b3a0d243f1844f123a1e8c3e6871d00ca22bc0f787bb119e2b2a57ac0b5016e05ec3898af391d2057c010801f15ca23b41268af1900e2bbe3d888b10e391fc617482e1123223d43d3c78d0e45079e02088e10042007c0008251100a1eec408885f057a079c0b087ef0fe21e8c3d387e30f9e030c55e806495db1c4c08b89050ece16442cf890115d7159429b4ae98d8e0192407c7b9101d2b9e18b805c95cb08ac149827495c71edc42d4ae18972223c450885895a31e1c3c68ad095bf093456ec85b15b722044064ad9918a215256bc2a10e4d2b1e45782bb91a2233a123c5450e8905ee0af80b7016a008c010801f048e05ec32a8915156e23b415d8ac70dfa1bfc126880d0f6e216c25c88fd159e23d408b89050a162b563908ad38f0a1e2c568c91d0e562462567c29904ea1c8c119878d159b23c43988918958f113c0af8ab711da02f4471804111c2008400f801b158e23c406082330fc609d413c87a305320ca41a487cd11ea2474032811703de241456588cf0f76201412882df05e624643c58a5b8eb20b6c3ab857f0896296a565c7170ec92b1e55b88ed0c8a0894402880d0f761edc408885b159623d408b82e1120a2b1c15e4acb956e23b4112829904ee0ca439182bd0f1a0ba448c42bb956e23b415d859d11ea23c408b82e10c8a2414403880d0f621edc412885b158e0d82564c50b0e412b1e011801f06520cb448e87850ef61c842d3850b12022ae447e4ac591ba006c11b82350031058e470800100ca058c3e788ad0fe12b0e3c68ab585321c8a322cab711da187e010801f044a093230ec0c10e7a030a30dc2bd0c331eec408459d84660adc13c42bb91c6237414c8277067a0cec03c42b791c623741a3834500f10ac6115829104e9091e0af80b7016a008400f81e7156a0adc15c82b1057605ec2ce86190c8a186c321861f0c3a23e448a8ab711da091c40288070f761ec442f88a3119e209456184df0e0d2b0e271876d0932247447e8ac315771434390459d82f6079c55a82bb05620ae415b815f016e02d402088e10046008400f8001121a058c3f787f10f461e9c3f187cf018601942ce849f0caa245455b88ed048e2014403880d0f761ec43db885f1146209442d8abb0e2e12e448e88fd15861c8c39082990a1623d408b890495871e1c1b088f49583218c45a88d4957f1f3c41dc8ad10752af638c849f0b3a0f342714abb89c60f0c31785e50e0d2ae624d84b894a7294c4034ab784560a5413a4ab58086010400080c103321f9c559c89b0ff92ac611282e904912abe07e858b087a112c3414a9b887a2a6a556c1e303312aae1c1842b08160ec442188bd10612a762398a9c95531b542398078954f06b43424aa58bd21a243314aa38e221d92550c5e90d1a198254fc8c1112723444494a9d840e01e253ec3a114f717fc00c4a61887e296e0e8805c818b03145038733141a298452d8a9494c30314503872d14161ccc506895d0e7227d452d893105920d2c5304a5d8d5e281252dca5b018a281c3998a0d0e5a282c39c89f512ba241c52e876f0eb20c3c186805d0eaa10fc53d870d059614ea53dc0c5140e1ccc506893112ba)) (q (ReplayFast.packedGroup 6 0xa3c14388e911da2b940b687f0948b0cfc0f347fd8e26007c00e80bb0fbe1edc45c871c86cb0a3405d87df0f6e22e452d435d808a02e405e835d06522bfc476836511ea0a645ad827311e2088c3868ac50e46008400f87910f1a241448c82e9163a093a26cca4510110d9619480bd04fe2d3416f82ad14d623c21aec045017213641b2891d09ba13643c3835d11e91f8e2aa8b4316191eae522885686cb011405c84d906ca137613d872286cb1c5c26c827b06ca23d43c8878d120a24642cc8767119e1eec43b85c90b8a120c2aa88f9165e23f21b2c4d906bb09fc14488ed11d22cb455b419d8a162c3447e4001919e1eec411804111c223c406082b70fc21f8c3f3844f0f3e1e8c3d5881b0f9a1ff403286c7000208441b2400191ae1ed440188cf0f762224021804100460084000835d05fe07cc0ce89090bde1a3430a44d9803e007405d87d70fb61eec3d988cf104e137458388ed169a136448e8b5716bb2ad447a44d9803a007c05d87d70f76233c3ed87b3104e137458388ed169a1f643d888070042136447a829916b623c4157824c96b70cd45654b5982da18b25abc0bd05be2a0447882e1160e23b2540c2331501136600e801f01761f5c3dd88cf0fb61ecc41384d906cd137626e88f50f221e1c482891d164f1664322c7170ecd137605e836306ce136448e877f12321914171834911e1136602088e10e2e1d9c3b285a30b3e07940bf40b98042007c27284dd09f213cc26c80b9122a241439087910f161e1459388f512322474194832d15fe23c4476823305e609cc128829b100e23a43d88217104a0da2593c7910f161e1447a8919123a1d9c46787bb10460d8c1b382f3042e2c9c4764b558da61dda5a9c16d15c92d463b18b4f857621da5a6c021003e007405d825116972cec3ec4b49840601e25a3c8570b962d163d9887a9687216c3a287b711952a2e54588ce96830a543924b3f9676209222bc4570ec52cf614f8724967723144034b398772133259bc8d110452cd63d988b2966722f43f04b2795ae23a2564c76708be1d92322c2df05e60b8c47688f10c3b08b416b417f80ca030c3e68161917e1f8a022c0bd016a02dc0b0804511ea05fc164c2c9067e0cd448e873711e10b2647188dd0c3a246439787310e562404478891d04660b74322877b04f207f4164461d91c6237430e88f10e6e1cec39e891d122224043c187790ef61b44164461d84662b22154c0410c3905fe47a810f02fe24141548329067e247438b8599164e245456189190ece2cc646787bb100a214c14c833511e200845588b0d11da23f455b8b2d11d2195c47c8b2f8a1a1c9a596c16d121a2cae31a890895db2bb44024b278b321c5c5934b23919e1eec4578a5a8553241447a80bd0042007c154891505322bfc13988ed04461c341198ac511e21e9c48c82e9049a2c7640487b3118e1d0c3a2853f0a8a1a2c4808911083e14ea154c8f50042007c00e87130e3a22c445b87b10f6a201c3fa82a903ce23b412882df06ee0de414b820b1625167635a8762855323d448282a9017a16744788645846609cc1b982d68b3b2c8c48c42a9817a0aa42ce88ed0c8a088c11288f115930c1416b46458042007c58e42a98e2601044708021003e1e0c38e891d115e22c42cc87bb0f62233c40387670ec607c435d80650f9a079c3d188ed0fc6093412882a9018105fe47a810f008223842de81190fd21e7c3f080c10186191419f891d0b3e2cac48a879102fe24640108ac9160e2ac4476417f8f22008400f817f11da0894564824c96570cfc48e871706522c9e38e8ac70ecd05fe3c788e306760c54115829106fa097c13a81d302fe0872322c8f50042007c322891505321e4457f837711da0b7c56482508c8b191459389189653138c22e8762964f23d4591c02103ce23b458d8ab096431aec3b14aed8f76233c3b3464591ea008400f878f0b3a23b41128b1c8b3b0c541488376808b02dc05a810f017a045c48280450c8a24542ce8b208c8b19145938aed16462472322c6ff0042007c3228aff123a23b4395824d12321e2c564459d8b3a2c9e48c8b258e621cac47883491239167647188dd164624741a783510b3a01e2591c7370e6a1ccc478890112220adc2b485a5083a14e2590c6ff0042007c58b8b1f91da2c761268b1b900e1ec458cc8b114b52c5e115827305261bbe32a88e8808b045c0b080b7016a01141ad83590ddd2c5614d8b1382fa23a2588c30b05ad1bbe19489050042007c00e86ef14b6245457f88ed04a2201c56487b10f0a1fcc48e817d065a23a44788af385362b2e119827294b71c4c38e46ef8652008400f801d116222dc3d887b5100e1fd4128817d15e623b2022c045022e24140b080b7016a02f4010801f0dde245452d891915962c1c4768ac905e60942564c80d0f6e216c5868ac911f92b2e4828785123a1c5c5818acb11d92c0e010801f05e60944402880716062022565c785123a02f402088e104560a5458582df05c60d7c47880c1056e0b6c3f1844f031e1e8c3e680650d7a2b2c0f988d71142200a585c785123a1c5c5858b0d11fa2c3e2858726961b008c00f8b049617214c42a885716071eec3d887b3119e2094463876506c21b943a14a5b821e008400f878b15da24745818b0911da09341288223044a0b7c47888e30036296a584c78b160f) (q (ReplayFast.packedGroup 6 0x248c4be80790c7e1b4c4c347f18cae24ac03c86410da6276a3f4c8fb0ca2242a3f1c3190eb11f863aa8757062e1f623efc283006602ea3eec59513f91f662ba8a768faf0cfc3bd47d587aa18aa3dac22b04e51ebe1408a5a8ddf13ac58646c59142210225ec5930b89115e2fd862a88ab1eec42f84e286b30cfc139435785762302199c6870de106763dd88cf164d046656084e2816f22d4431404191a2217a000c001122a1fc40008915016e008400f80410dfe2c7c52d819d123a238c46e801f003a22e408c87b711ea1f7c05d8117120a2c5c592835106920d3c48c807911e21e042d5873b0eee1b3c488419d8dfe1bec010801f0e6e1cac39a88f11232240458f871300460084185871d11621ec442a888b161a23f42b7819d0eb505ee03283330fa2226c40f40418002245405b835711ea010448e8a5b02330cfc0f388ed0042007c45887b1100e0934111811904e5010647a8713003e007438e88b111721ec43db88070fbe02ec02088ed0c3e23c45ad8119852e1bba020c7130e3a22dc3da87f5115e1eec46788f500822384010801d0456079c148832904ea1d9c3b28b2702be168c08c87e90f3e1f2c0bd8065121a07940b68b1286af000448a80b706b224743898021003e007438e88b111721ec43db880710aa222c46187df161a02ec47e810f022e241422a8b1711da0934128870305be0bcc48c878106ad115647188dd06a20d241a788f100f216ac22a877708d2177c29f857914e2246222ac78112320b8c3a1869512110d6600089150e2602dc010801f003a1c7445788b111721eec3d887b7119e201c42a87df161a02ec47e8455049a094411183590ece1d942cf8901094a1ad4358870f121a17ec4884455803a007c05b8001122a1c4c38e88b90f6e1f7c05d8117120a22c43d88855161a23f445787bb119e237400d88ed04562cac4868b1706521d9c2c8859f120212942b2870f0a6a29f448480a70c9a134428488f88837115422b417b8e2208ac0bd832904e60a4c32188e8856f008c00f8af882c701943d787d4800302dc000816309ba0adc47681630dfe008400f801d049a1c84403880d0f621edc3ec885b01762c3447e850b120a045c5ae42b7960e058e37f8021003e007456888f502c623b413f824d100e1ec43ec80bb022e1f820b1cad111ea1bcc47188dd00362bfc55b822b052a2c9448c877f123a1cdc39a873311e22404488830b056e1074130825f0262106c0b1870f0512299c47480d301460554539416395fe0ca400f801d1612241408b859901761f5c3ed87bb0f66233c413887b0ed60d9c37585c88003000405b80b502c613721afc329164d05f617482be82c709ec010801f02c605f4476827f11ea1e443c6878716b6241448c891d11e2166411282e90fc6093c47e88070a1a1ec447c887906b7120c2e4417d82c62bfc55b832902fa23d43c8878d0f0e241448c891d0b322c9c46787bb10ee17242e284830aaa23e428688fc82fb0ca414488e902da243438c817d120a1e14285891d11fa2b3c5458b0c82fb0ca40be89190efe0d6a0bec35f11e20b8c3f1817c86bf0ca41a4835b923a2c9c46787bb10a62c340bec8fd0a1a21c20b1c27b0e4d000600080b702c61c845ae8021003e05f408b89050a1623f458388ed161a216442d87b50f6e223c4068251049a0b7c179870312320d5e01180210eae06763438615121105f6011801f003a02ec3eb87d90f761ec44348855160e23b45a6835705be24643ac853f097a23f4285856f120a240424f85930a3d058e010801d02c624143c8878b0f0a23d448c891d0e2e06741ad88ed15fe2adc14a80b90652057c28588fd16162c341af88550f621fcc0be8b2d11d10d6e010801f003a0bcc1288b03100e0ca4196835b0f6223c43f9823304e609e414d815f162506763c589190f2223d400f801d01761f643d8885506ae23b40ce80b886af0bcc5a6416382c61c7c1ab811711ea1e343c38b5b1232247447887170b321f7447681e706522cc45934357803e007405d87d70f76233c1ab88f50f1a1e1c5ad8919123a23c438b8599164e1f743624357803a007c05d87db0f66209c3eb87bb119e0d5c57f827311da08cc5a682e111e10d5e1948363164e24743bf834912320b8c478416382c6045c1ab47dd804208941748ab1100a20243dd87b31022233c46382bf05821d8c3a18329031e1ab4358868704e62444385867e82c7058c1abc8f505321c9a0b1c01d003e02ec3ee87b50fea1f6c3d9887b0fae1eec4678021017223b45a682f305c22464478877f0466247438b85990ece17243b18329065e0d5c23e86b504e6058c58a47e195a62412362c8ed06cb0ca457f435d968e12f217fc855118a21e2164c7150d8a1d8a05cc2950e4d02de27280b714d602e2159c0d305b90aa618a8758808b080c1a9404389b21d12000c01f003a02f4022835d059223d4562800106ca2452000c0bd059223d415487e10f3e206c021827f0512137447688e9156e2bfc0b6815f121a000448e83490efe2b32000c3290de61cdc395800112321e2c48286b50b321daa021c0bd059223d437f80430082008400f801d01761f643ed87b10f66201c413824d11da2bfc194836305be0acc47882ff15021ff2562c35d09ca29ae27c84f3122a2b5448247fd8e5624721aec04501720d7448a87fd0fe3) (ReplayFast.packedGroup 6 0xa644a6836b822e171203dc53f00d6019c027804b0a4616342dd8587169a1e042e68b6100f60daa3fec041115d0dae4aa84ed12aa1c341b587fd1056027c5b189448ffb2554386836b0b22214c3dd885f15de1dd44b487fd013e2d944a24aef90a61eec42f8089010e1de41bc82d7129a25245b1894505c22d724b4c85b0f6e203442987bb10be09ec2c887750ffa1be43898b6512da251414c83490496238e4a682e112911ff638489550932022c04284e3078609b43198b5686d70224043872506fa25b44a6871309d60a341b5882b15de21521b5c099013e09844a2407b8a462d84027804b0b0e17342c6806700d616ec3c08b4d12b21c3438489550b2214fc3a9836b04e613b43bc86ad00d61ff45b3885f0f76214c03d8ac5128901ee43087b110d613b424c88e300f601a4026830b129206bc39e868312d2065c39e88610f62225442f87bb10a612d44b085e90c1e198a5b3c4ed0ef20b7c24c808b010a2d744a28b6509c60f0c5a0896d07ee2584326895096cb1c4c14a896c96c72d04149896d0caa25025aec4ed0932027c4158add16b92d86033804b16bf025406b4b5d81160214034804d04f6092c37c822509c625241e182dd03621b245abc96507920fdc4a8436b92aa01340258b5712da1c945a0836b06920c7a5abc2df06522d5c19f894c96af1c4c276828d0e3a22c445987b10f662154413882b01620d8a5a6c0170026148c2574b47875612d25a1c2df04912cc624c84b4964b164c2e14b138c9618d45894b1d8536207a58bc6b10ec52c4e4b2894105362c4a58ac73316292c4e0448085103d2b860b6825d853609d20a1c099162e09744b88647028625b23e5c2a10e45050e4b485e902862b844ae872d0f96155458947cb89ca1d0446387b310ae20ac589479f8f3e1f2c03244c18112021413d881e84bb09742608b1d0c8e25b258ec04f009a1dfc3548756963705cc55b44c192d2050c58b84c10bd2097458e8b2516361d62596c1730c652cae0b9862e9637013c0258b1a964b25a42f4814304ba2c5c2608b1d00d6019c027804b11ce1d6426380ad002a024404684230b7214f258ecb1d12b22c7e2b48758963b022c043806b00ce145c58e84c70b76177a58ec51712ea0264570896d0e2213940458087010a01ac033804f0096239c4aa80ad0936005432683bf12a216ec2cf85df0a7e12dc42987bb10be138c445c3c307e50d6e08b835a89830974027804d0096130444586a90eb62c6e26385869117013c02685d71081130612e804f009a13042b488418d521d6a260c96912ea1ccc12e84e500d601a4027804d0096239c4ae84c112da1e34354894d0d621d6c08b853f098e02bc0568013002a0244118808d0362108c16d853d129216442e28b4f111d13064ba84e50112021438884c111161ec445886370e3a2594146828f129a21044a044c18e362c5c0a189690bd2022c042806b00ce013c30a86370c9a0e944b2895107e6144c2dc83d3098e13042118534962f1a244b44b0b884614f2415c499096d0976415896d05be02640a184e504ba25141438b1b04a1097612e825901120214327818d128120ae4b4868910552226302870e905702640a189690bd220ac570895c90570b7c5858b1711111ee63dc882a962f25a4035804f0096239c39d87391292256418580af0156131c2608015011a108c29d488985be2c2c0a189690bd2139404480850096239c58e871f0f1a1dfc58b894d12ea233c08b85990f7621dc44485c90c2a0f9c3258951128214340c6825d015d2c7602588e70c92254428680af04b21c8a58bc77f12ea2c56358871715a92c2e04c814312d217a427289710e5a1a34570895d16162c4e4aa850d0c922542585c4990aaa2c2c25b4ae189ca143c285895112aa12641d58ae10c292c2e3d58748960b1dfc3914b03852a08ac12f4143828625b409f8089010a192c5818940828713940a187b1116204fc04480850c9e25040c6827b14b5050e0a1896d160a193c4a04613893a29920a1cb051282052c4a28855027e050c14a84e50c262554286865112a1184e24c822b097202641314143960a25040a1814910aa1394471807b0c262544286850f12aa25741d683a909322c2c25b855714c92c2e471807b013a2992309cb0512820eac4aa861302962514461813f12d2013c02686a9052a08ac131825f098e0b7c57f8b0b16261d0c4b84b1380d2019c185831506a61dfc3aa4b0b8e661cec4ba834912912c165828965027e02240428b0a94df29bc03241c3838606fc1b44b0b82da061a582c85516092c2604d824a960b04fc2728089010a18dc31c8611031a25b44a882a10a1a25144aa87a3813e2c123d0c7a30f412c0e14d818c95f30d2413c4ae785020894170824895ab16643b14ad3813e0942568c49b0a8212d23dfc7bf00912b3e1438a5a959b1394562c49914fb027c25b4a77850e1c72539c3c909c529ae346874094cf027c470c8b915c612da46ec33f06f522de17987448ffb1c3c1cf87fd0a521d520cbc193032e147c28e80bf0812100c532488f865a1da2438c6f9013e052c141824c908722f44214323872610ec1df43218646015c1904863894a14da420c297103f05b40c5481b86322b9a408c1710c59201e14b82708ffb2a6c21047f5888e0efa3f9c7f312fa192c4ec47f38cae19244c247f18fe2)))) (q (q (ReplayFast.packedGroup 6 0xc454e40af804e02ba10fc089043d0576014815c82ef00bc0bb43bf80560efa1ddc02b07750f0601583c082b700a40ad41578052055a0acc02902b12ede0438bb6970710ec5c1432380560c8a0e5c1cb043d2fce1198bae97e3045c13f836297df03f42c78bed80b60c9a5f5c41d0bf61b2c33e4be9883a11da5f3cb4f0b91226645088989187230c38e4be581ee161a5ecc2bb11b92256339853a901322d440447cd8b3e27923e0c8c511291a4e395855b0d8201943e688bf0f822f6434986910091230e46188b097c703cc16b4be182120b5a5efc1a505a92f760e881b08ab7156c5edc2fb0e892f663a1874105f60be42ac80488137026c17d824a97af03a412547c7809221d43e34bd58b3e127c2714bd38e5a2f463458742913f15144f2487d913e228443e4bcf91ba2f361ab84be97971cac3a14833915a20ca5e4c3050ead2f1e099815a978b04e409b82d497871cbc5e0c5450e81230e46288c30e852efe364877c977b12342ed4bbb8d7e1d8a5dcc1ad05a92ede08080ed023d2ed614b8b5a9767127c4f246a785ba0b540788a788d4b1a9402d86a691c702544714bb18e5a2a9241bc8bd106d2ebe0b68270975b1c5c50f4bab80b2015c3544ba9894a15bc3ac8863174f14d40ee80f11536017259bc5931331217e59b885e81c7231c43d855b0e8a038c2e24b2b8bfe2caa5d2c983141a26c410b832d06c12d7e119870f05aa0b6c1a38b5e97470d1c54e41ef8de61bfc0f74ba18b06160402e457d8afa15fc02e4b9f8b2e172422984e2973b0dcc1b682709737016402d831e9733042c1a94b9789ce2cc25cac26304be03e40564b93936e0b8c4e548a5914a1c1a5a4c02f16912e46013802b09a52e3e4d689ab136226bc5a3c4fb09362d1a5c6c3510ef52e2e49c8078971314dc29c839f08452e1e2f385e914312e16078853a97070e4c21141438e0e050c2714b81804e00ac26a4b7f8efa1ddc19c879a80d32c4c0344b7d844a092242ac8c510aa29f25bdc4b716f302c42e248cf8ec6215e46a88cf116a234442b887716ef17145bac0b110552dce3bf8776929b25344674a6b8e5a29aa56ac72b15a92dc6395874096df230c462887906d52db6119827896d705cc13c4b698d2a0eac3d5c7410f5612d25b3c8b510ad2d96364877696c708cc387488d916a2232589cb1312c11f6e45a87da907f22d441f4b618e661d925abc67b05b92d3611b80d4962f08ac3874aef8112021c1948b4c95b7045c1b14acd89e6138a549c11706cd148e277852294d3228444f49718efe1c824a6c8d1129321dc1b5485b90b62b6c125487f865a1d923e7c6b50792046608c8762895f004c00b84ae8f671f3c03247b18f061f5a2e7c88110fd12fe396868b0e810b4e00a80d3161501ee386841f14d20b4c29e4069962e25b2027c5070e3901365668b1712da013c026877315fd0136027822b162e25b414a8b57159a01ec577806b00d2019c026804b1682142c26384bf0b6a09841318527064a1c3c1a48779026a0b7433b81b0809f2d5c5668aef00ce013c026804b128a0c9c3d88949150208cc1a4852701ae2d842c580130b9e01a4026870f05aa2a4c0d847b195de25c45ab894d05e62c5c4b6807b0b2214fc53882251186231c3d887b3104a21e44048b5d12ba142c2e7872504f60a6c1258941042e02c41b44b5d89e60daa5abcacd162e25b43c38089010e0cfc5a6c29906f52d1639882e90e892c5e323896094e31cc45384b05808221da577c07b00d6019c2b785790b692b3603d806b00ce16e42b285ba957f0d5c3b14a7b8b8a1d1451ccaf510f1238e4b2870e91bb1ccc58b48b3957e01923ddc4ff06d51ede04f824c8b1b13ec291c4830b8513062fd867c8977026425d40858a0628e203dc9550b2214fc035806700f625d42dc85bb0e2e17342b485270a4613044b8896d129a1cac275828d14b622bc45887bb0f62233c4618767116e1d14194832d128a0b7c30e894880f7013c025807b0b1e169c2c6407b91ba22cc03d85130a7e2c144aa808504562512042c27b04462b3404f885b0f6e203412582990466238a03dc07b00ce01ac46e85b50a4e22cc2c8853f0109259600980150c09050e43088c5114902163878085152229ec4b08143012d0216042895c92a321543d888790b8902164b2895509ce258453f808512a129fe38c849907920eac2718a7f09690216045808515de0e741cb83f295df022c042806b1242013c47383df077e0fca53dc92111ce17f453d48dd92aa12642c8853f011602142e68523098225b44a6871309d60a3452d88af11621eec3d8885f10aa138c25a83c3074a0fc44a883ab12c1130657789550a4625b429f88dd09d61c4c38e828f128213044b2863712c123762758089010e22c43d88855118620ac04f894505220dec1be833505be0c544a489710e621d12459caef12aa148c4b684eb0b2214fc035806712ba16e4459894d11ba296c45887b110aa20ac04f8a4512892376044808704f62372459c4eb0e2622ca577c9550a4625b427587130b2214fc0358067009e012c2e7895d0b72163c3c1894d11670a3408b871d0b8a2d14459452380d6019c027804b0a46173c2dc877f0b1d148e392852312d3173c39045238b2214fc0358067009e012c4ae85b90b1e1dfc2918b411289148e4aa84e7013e20ac42a87b110f2) (ReplayFast.packedGroup 6 0x1374112824d16fa028416f82e50f4a1d643e1853f1869311624d8541188a218443c84e30b860004141808308a6052c24d8c490bd617b461f885310ba20b4407851f0a3a2df405f8429186130fe2f685eb0bce12d41d58c3e9893126c1128c4790022b8c5624c458a82310e56c8ac49883116461fc3cf000a20f261ecc231402260461dcaed18732ad44e14c37844a2b6459d884d049a2df42f585ed01420b943ce87bf0aa630d61d684b4985f10343d288468cbf1dec32f4c27966e266a5bdc9e70b26279256eca050d92281a32fca2f184630cc612865f13de28244c58a1313fa289c4d1854115ba23545b38ac495bb26e438b8aed139a08942a0814b12d625b448b8c2704f6027c1268add1055197e6178c330e2230946118a2f16f609ec32f4c33982628a2618c2e514c92dee5178c2516f627bc48b896d1412262c4b58a1313fa26e451389a30a82126c38b8aed139a309c46a8b6714f9309e38b849b0a82052c1418767186221ec43c88091096309c5be4c318ece0cc411285c30b8a106c0878a4706ee211416f881b16fa109c402882d0fa214742f585e908192bb61968aed11892dee6128b7b185f25e432789b2985b05845234b7b96f630a4615c647130930a6142864f13392dee388865f8e3a22c445788b915b22cec42580410576173c3b3876306622dec112861f0cbe260c4c2897f127e260424f84e30a821474426845d096a0e0c2f68a4896f7265c4cd89990a82126c5bd465f8e221c7445782bb0ece0cc43b188b90b9e0104458884b044a193c4f4895f140627dc24f84e30a82213428e845d0b860e3432f8429148e2114206428b98520a2c1408976985325ec1428992984f0ab428f48c585c22312612c7370e6a26ba611cc230b32167c4fa4c23941a164c5004c21941215144fe4c1f88ce11c41fb4c1d8c9625ea353c1ad0d4d28c638e8a310c9e13c44c14c1b922a28244b58c198b8a170c089847d890211f45374c1781520c4c1304c15941a15145004c13942e193c4c74c118402081409e4c0f82e218ca606c07708da302e34288bd035d3026398872d136d301e233808a980b11c41ef4c038e5e1cb44fd4c01940e15144fd4bff8d5e1982035c10901a9019e03580670b712ff623a86df00e616e25fdc029004e098a5fcc6030b6f08bc38745b38b6e01d42d94bf780e201b42dc4bf58e621cac4de4aad894e180438744f589ea282428289de925f13e44974a7f8bfa18aa52eca5d140d24f63258655142524ee117870f026a097a49cc68b0d2a284249bc9b116ba26a249ac98b1372268c4968a12915b24cc45689350e81246e26980fb099910561188414809b01342b6891a926b1d0c174899b0a8a2662499c72f0e6226ba1dbc393076e248a46fc0130462237a498c731168a1d0434a899c925f13cc504492d85d21cc434a892109b21d0a495c02f04ed24a629d892300b20352493c029004e099a492c031005e18ca491c67d117a1aaa490c14b1561246e2928571117a017246fc0a711a3098c13081d902ad22b645689af0e5e1d02462c22504fa052c12448bf883e0e8a45ec67d03a21a1245ac11705120da2456c9b10a8a26ba455c4e914fd006647f8018914f23dc45348a592362292451c9071145228648b88a09137247c44d48879226221a442c8fb11092206477888090eb243c43a486f921621ba435c8eb10d521a6479886890cf240c433407991ce01e2410c8e7104100b6012802c915300a455641cb83ea072a01bc025006d00e60128038803b01f400e407991be01e2008c01100f1003e0078078801b003403c4019925a0062453c9290031229649d8018914724c400c48a19272006244dc93d0031221e49b8018910b24ac00c4881924a006243ac935003121be499801890d7248c00c4869924e0062433c92f00312086490801880df01bc00c406d80da0062018c031003100be0178018805b00b400c407180e20062024c82100910016410800480cb21d403247c591361f123d6c89b0f591ea644d87a88f4b22b43d247eb915a1faa422c8bf10891fe645f87f88fef22f43fb47d3916a1f4a426c8c5114910de4628436909723144354813918a204a3e8c8d10fa120b64688868903320b440c438f91020e3a417c88110dd200e440886688c3228423041f3914207ca0e4c8a103911c1e4558706900322a438347d3914e1c1a3e8c8a30e0d17e644385f88f9322142fc4461909a118221bc84b086d0e3e417838e83e7200c0f941c990020722032c7d300c91f163e8806480931f2402447c38f8601223d6c7c5009100163d680048f531ea400247a58f4a0012553c603154d065e39d8196979328ec50448e38126238a169c4ad05a52b5638b8ad4911f1cdc4474ba380622e8a5b5c23516d52c461168b108f5f13c43d74aa980622aa20a7c021029d0ec601183b09557008c55543af80460eba1d9c023076512160418484806b17fc521401d803a00d25e3c72b14992a863968aa0955b07345e347f58f1a2f220e5c0890395124e01587f48117022c24943df80620f7a1ecc03107b10f6e01883da87bb00c41ee43bd80560ef224ac08b092912460458490891f022c24740ab804e02aa056c02701590876044821c84430224110411d810e0472090c087024100de01680368247021c0914039805a00e20dcc1b91559047e043811e953b)) (q (ReplayFast.packedGroup 6 0x21842718be510f20f9446985eb0bce194422c8abb13c51166198876308ba22cc1e743e5810601fc2e442b5941a260c4cd8aed156a27120f7cc430b0616040e4ca5710361d5a0a4c2b5065218340a48991137626c44d684e7135e126c2a08855135e26c42c989ad0a8221e43d88936829305245bd8c27041a072451783e50e7a26044fe814b03dd0f9661383e513ea126422c43e58936164c1f241c983921cf439d89ff106a27ea106ca030b2627da0e4cc27044a12641068593130207244ff420d844a282c4c1870716e505260a4873d0e7627944fa89f7130226644ff89fb0296139c41a89fd03df0a140f782e1041920d65b98451840e1b3c1a882af92b20044006800f10cd05260a48a2f055e27a45098909130a280c4ce89f7050a089424c85410e3a22c445788b915b2213402082b98b9e138c15c85c2855f28bc228897f13ca265c4f7849f044a0a1438e88b1109a0abc3bb445189320f94228865f92ee193c4d144518932114422cc90112ae26044fe814b050a1c7461b88b088a3089424c8c45131611443e888af14ed11466228ab90eed10b6327898687cb260c504899b050a089438e88b1109a197c3bb414982920f8e27684f313cd05260a489e9142a2424501899d13ee2dcc2a0822509320f8c56c884b109a12d428e838d08560f94271804110ee170c2288459085a283a22cc9090d9228442c684538bee0ec61d8800510690f962a084b508560e344848459085a0e344848a0f0d9228442fb83e518810f8e24c82250a82218443c84e3188e15042e1845312120e2c15c8853105a147421483e3085b17cc2f78c2e87c70e2c4848a0f0d9228442c685f718810ae61c58453096a0f8c2168c4e829305244bf89e5132e27c424f822516e60abc3e88805118a0cfc4e042af8bce17a44f586c913d9052624c8149130226644ff822503932dcc0e487d1100a2314106c33f138507262f385e913f21b244fd4149893225542a08acd12ee23b44d28b73171e052456c884b096a14741d583a918b21ec42718993008225220a4c94311da150424c886110f2138c2e185c508a62b74429885915c620b428f851d017e0e24214880104520abc15c87a10f4a291c42387c3081a08340a481c8971f179c2f4899f0d92268256ec0b1096d2b362a08499044a31144c68b73188e2ae62f385e9130e1b244c449558932282c4c1899b16e60894383c65f0e0e203c462833f1389197e2f385e915b91836611860d17ca197c5178c330ece23544698b67016e2cd44aa8b8f18a2127c2718ab912fe2b344f74ab990962ae42a0851d096a0e241d58c3498a3284c5668984986b316462b8977185308944264b8f930227f4566cc29146125564c18a0918522f22306cc23136226b44de88f1136626444d7854109ce30943b3860d0936235456c884b016e2e3c5cb882b0a3e14741f083a90142317232fcc2317ca197c4aa89f311fe27a44bf88fd13ce27944cb89f10ece2bb424f822511aa234c4e080b70fa6212c2f385eb0bda17a44f68c430a7e14746248acc8cbf308c5f284990cbe28044fa89f71202255c4c089990ece139c0a588d3050630da32fc4990cbe2424501899d142e150427382250ece235446988d916ce02dc3e9884b0b9e12d4271838b0a3a170c21583e318a1197e27684990cbe269c4bb899b11da1d9c2a088d511a62d9c05b884b096a138c28e83ab0752316232fc65f0ece2834622898e8cbf089424c88d511a62d9c05b87d310962ae4271865f0a82147422c8c3e8cbf282c4c1814b18690ad632f877b0569224e4168893032e198a15acc23056a26c44d689bd11e2251c4d98991135e1504612849b0e2e139c3068ad910962e3c25a882b0a3e14741f083a90142317440188d90ece1d8c22d81f118bf30b40604c5d89c6315c42680c1044e316e3d287e48c1b26b44d884e70e2e26bc24d8c250a82251c430887911a6138c2e185c50ece1d8c22981f102c61f1441e87e710e2147c4368b670d6a1832438c0db018118364d689af093626c42a08b8f096a0f841d483ce856b0ad4347887118aa183438b89a698ab1c5c4f9460d8c1a1c5c2738a0c90e31c5c500468f8e2e285a306c717141a263c2a08ac510ba203c43841c98d1e072215acbe5184618344d3899712ee266c4ce88ed128626642a0849b09ce315456c884b096a147c28e83ab07523164271880311b21d9c3b18331056a116c523884d0bda1e8262ccc57109a08a431d8c4098af179c2f68c4098ab234c3b38c53865a2ad44c94be58e6e1cf4500460d844a308c30689f313d225fc4f389f115da270427989e5093e254c47e88ff12aa2f94425884d0bce17ac2f685e913da310c29f851d0f423124271880311b21d9c3b1833108b6291a624c6511881310e3aa87590632295a5f2c9e5093e23fc4aa8be48c1b308c3068a03142e27dc2a084e718863122628c459189f0ec441888370f3a17cc1e74c4991a630f63b3832d156a271a306c225184630f424d8c491306263c49f88e90a82139c6278ad9109a12d430684dd186d313e4698767065a313655a897a989313b46244c4b909a234a624c14b0936308c6228a0d1416241c4ae8aed138a30d45f2c86109c60f0c14c82730e161c3411a82371256312440d875917ca0dda624ca9b074611242238754986b256c482822515b22cec42685eb0bda) (q (ReplayFast.packedGroup 6 0x24fc28b8c4d03c723544048c2d11a6204c112832d05c2078c15f82bd16fa049c06187e50fce1fac3d287ad029e0ea42a983fd0d2e120421b4c8589321f4a63cc1c9131131de13f897a985b089417380a104952d0e2f587a483c7236c3dc88d31026089419682e1057e0af41b080c303c630b2025c087054e012c39b8975131e28ac4f98b8518ed012e043804b168631e2641c011001a00ba640c24b01ba0afa63cc98d18f2285263fc1610ff231f60cd8c7b81860b0263cc64f144d2d0e5a18c3298ef28a4637c64f142d2d0e638893d1685309e60e89c6968715bc3ac82df0eaa12945c08225054e25044c58ba7184e23545a1828b06330c6440d8a9b089214ec63784d4984f15bc2528b8112822e9c2c88c269687202459a824b0e3a026427284d08097021c0258b4298eb236c3dc81ee80970a9c0258975170a27ca025c04b18e331c44bf4c7383d605fa5d3c7590eaa2e9c29b4c718c9627a25d4c32d108f0b8442387668393310c2b9857503912bbe52b875680970894153804b1709019e2368b82809715bc3ac875503ba0b7c153804b00ce0c7c4318aef017a2c9c63682be970b15bc3ac875503ba12945c08ba9170a03e402e8a9b0a7631be046806a970b0774252856f1702134426a850d08920eec02e839317092386470871c98db206446d4c6b8d6a281261bc14b186d31a62ab855314d9319e1428c57844a315a309c141028e184a42ec54109360894141809f14fa214c42e882d101e147c156824a98cb0a0c56fc09f15be29f627f8a7c98c7258c5374c6188f2170a62cca1b130e0a1438e4c5785ca31460a38248989f085c45a4c4989462922623c48313b9210e42187be988b007c010824c94cf299c38e42b989ce126446a88d916ce02dc15c87d2987b0bfc25a445588aa22ba436c5cf0b85065e40a886d032e0af25a8c6b516a2163261dc0fd0b0d30d6288872098632c142914b8f971e279c27489d6971f139c27789d2968728ac55a8add139d2bb63dc88da9573085c13e836094630a64394496d8bde1afc426890391a61d8a42ac47307b11c1e32b89be8cbf25dc32a89a281132cd453b408798462f940438a03133a285c4fb8089142630f446d87b9156a0ad64e381ef865a05261708bf08113127c1128a0312be261448484f103de22c445788b91676212c42680410576173c27187670ec611741c583310f661c1c0a087a4810f16cc153814918462f9415a808713fe282c4d28a2712322634515849f09e207bc0a58088810f197c6118be510aa021c48189810c9e27f24acc33114dd240e112849f0fa222bc4818a2903de263a481c225093e213446987d1115e1d9c3b183290d5a240c4c584f10c6e28c40a1898704f60f0c31589498e1609ca481c225093e1f44457814b03de24544978859844a127c42688d30ece200441787d1100a21dc383814283df0a14518408790aa308c5f285e910b2021c481898112b227ec0f78aed13852166514898f10b2231452987ae810f17a4043894111d6262c4c481ef051625ec518832d033a22ba043c70102962bb404389cd11ea0a142788a31011322c445788b91676212c02082bb0b9e138c3838766810f17a4044828509e228c456380868113245c4b681ef1441021e3b38329029617a4380822515722e3c59d884b129207bc043808912da0de41428b4292931d9c00d8917050a28c4457894911712e3e3b385eb0bce1c04430887909c60f94328845895731d9c5108911050a28c445888af11722cec42589498082173c38384e290ab08946118be5141a241c4ae898313ea2824576849f050a271451881ef1162281c2f4884c856b308c5f282b51402260461d8998856b0ad4306c4e50e410ad624f8be5056a18341948855134a25bc48c898d145608940a58b2711aa20243e985eb0bda2ae42a38543129121566178329093e08945c787d1109a2014469876710aa263a5c7cc31171e263a618c5e90bda17ac11283291862247442c88c504fa0b844028b3b0c32209415e8361041e084c3d287fb033530c60a585ed0bd60ca459388d511b22ae440485cf0a8e150c1f28001129118363068c2f8c9625da306c49f17ca0894306898f131a25044758b8f109a234c613c767065a25ec0f788dd13112e3e47589410bd226240f7897b15bb0cb4566c2e112ab2c9c423c8db0f722fc2306c225093e2f943068955108e28ac59388d515721f4a423c225093e211c3e88801109a1f4c43b8805105e234c40a83e50b8a23143b3810f13a2000442c8197057a0b7c14c8376908f127c2f285e9108e160c5898ab90ece247c42c8a251742231452b88050eae20b40e7851d07f61a0a55cc5ed0bd6179c24f88d511a602dc42584e30a3a00046244955844a127c4aa87d1109a2014469876710a925562a185470a7e052c2f585ed108e25bc48c8a2b164e23544048949850630c45be48478bd2211c42c88c504fa24de1708b3b104a22ce10b8360908f052c59388d51012211a306c14b044a127c5f2860d0fa22004426814310ee201441788d300021c1c42ac8c5106b2ad44e8470787ca0cc43b1845d0f3e20d42a385430f7e0b94383460d97ca18345158aed156a273a306c14b093e2f943068b3b1096215441ac8350a3d216648f8975144a07bc4e848558a7e052c423c75905be1c1a41ac2ad0e0f0a0c5be460d893e) (ReplayFast.packedGroup 6 0x284a62cc96b0c9e257a349c00111aa0ba43a18b450ab2156c1988517194e203c45d892f0e3a166456a86931442316434f8a1298b323543b186ad102a1a1c1988517044a29b43d68a470fce0b2462c85fb0cfe063c63d4ca791aa20545a285590ab60cc411282e916fa315c64c814114da1f1c1608a470ffe166c0cd86930ec5327e5be8c570282299264ccc5718cf1eb43f380c295e32bc46334089809602245068c99131d022602582a717ea022464f89830a2e32ac141895b120a08941748caf194e1d92657c22505d207ac15e8815101232b64908a029957260c4ad89050a2e0a0c654c22505d232945648ca791aa234c4048af5102630b462b8b45057e157464d8b330f7d329611282e90f8a1e7c3f38ca5168a1d0c2ae855f0f7e186e62b81bd0c362012652c225118e2304404861919360afa651c983141232863278a02993f15545a2819d833a230264ec0a1049d0ade2cd8555168a231c59a82b713160a1c55942b78962145c51782b6993730b406142b78aaa2d14463880916ce089417482b7074e0a144b58a4702c2030c050824f096e050424e43a78aaa2d144638b67056e232c2e788c105762cd440482e915662df46168c5712d605041d34089854e012c5fa832d011231f44c18283138a0a6464d84e50e49326e11282e9013e092c402880d101e2b8c466874309321f4425c860914052ca62d18b2898fb15545a288c717932d9c259c4e71589022625989831316155427e8b450112231a259c3310962145c64c890512b628241428bc9050a089417488b1115e2bd459d8813168a1d0c6338b7d185a092c21a814109661efc3e187a50fa22ccc3fb85f518f932661418c978aaa2d144638809044a0ba454343a7874e2c4e2cd8b12874f1e7c1d38a468097012c64a43198ade1d543ac84a506322e9a64ac9770c962672649c47d0b85323e3df83a90f39321e2f489a0986f1ad44cf4c198d6226825a1c5991335027627e879f148e31a404e849d11c1027604e83a78f7e0e9c3d0497588ba138a3d4c5ed0bd61e82025c04b03c7078c4c144378d7e281a0f1c64b1405021e3588a0680970894043804b03c626345158283086e273c19686968d8f31a453e849d893a1e8221bc437156a289a21bc09f050613fc39b891912de089428b8a7711622cec6168c57049a05041228c1906621aec1614213826e06ba0f1c04b044a021c0f186fd0e6e1cec48f8975131e2894141809f0426203459d8ae3104a29f429f81c90eb2274416f8c4e842709340a58a1683c7078c4c78283131e0894109809f086e274434bc2e1167d10de24c84368427139c4c78973123a089424c809f086e2744170832b022e092c402880d1676010457185cf104a20ac5cf88b50aae154c3cf82130f7d10de4ba891f0fc61f8450b8a570296289412685e91601106e42d882a856b030c15f41e3856a078c20d82871315106e14181e3856a08940f1843708361a5c27e871d11622cec3db469789621b1c1988a2f0d2e16643b186bb0836284c4b58915044a1ecc3d4880509321f442f68b428c0f12e430387d08f5308943db46c7896228bc34b8b268d8702f429b4697942625ac48a88d3093230da20dc2250a2e00840a58141028e284c27e871d116222bc45c8ad916760aec2e78c2d12be306412287610662027c161841b05921b042e185530c261f1c1fec84d09720e1c3e442c389fa1c744588ad907f9091627e871d115e0aec3b3859b0eca22c459d8c2d10262b640a08021044a0b0c4098ad9028e05040a58021044a154c63486130f8e291c42686c30d8e07ac3e48387057a091425c42c38586127425a838710990b0e3d487a50fce1ecc06182c2886f08944c584fd0e3a22c459d87b7130a23a449f8437028a1a5c60c42c383d60b0a60cc4fd0e3a22c459d8c2d115e0aec56c87630eca166c19883fd8f3e1ecc52387bf18d20e9c3d241e3856a078c2cc83fc874f12741d384b487fb145c1fe8767065a31e2589c41b0b850ff646a8b3507fa2734559c4fd0e390ff646a880918ae30b41128c4511b61ee44698813065a0b841b082bf057a2df4107812701861f943f387a5156631340cd41e3844a145c49f898b12f613f419682e103c61c743b287671162166c59d8813185a0afc63982bc856b0ff41418ab5190e166415a49618bf619fa15acb1307fa0ad43568961183223543b3832d191e15d44e3875905be2df4402804107fa306446a8767065a089431d89c909ce126427187d1078617943154c8f91ee295c6454c1990122df41708c7892c30a9c3ab875505be14fc2ba8b7d063e201440681b70576173c3b38331065a23d44a584ff18310ad60a582b512c21d5c3aa83171626242c3ec42b5856a052c2cc8c8e99231ad44e44c8f8ece322619689c6856b052c0108225056a25842cc8c8892c3242c4b087e314ae32363588a10856b236c3dc814b0569322e35889ca990f166464347e38aea1f8a644c7550a7e0ae2643c76311aa20241128c8705be2a1a643c3fd0ec6235440482250eb214fc3db88d510120894622814b057131e632589c6989b12742fa87d287fb16641fe4b3f813e2fc459f824a87fb0ff434b8ba912f5078e46a880905c223a449f851716fa10dc0f1469791d625043588c7887fb1d8c46a8809044a0ff41728437013e093a21bc14d13090ff63b184dd11d2))))) (q (q (q (ReplayFast.packedGroup 6 0x27c27f82830e6e089453b88b116760914126407d810601fc03e85cb01761f6c43d409d813e13fc141822514ee012c4588ad91676187c12681410139012e1428af0806700cc02589a71336183c200864f11b51a461758743037a0af2327c7b90c9e1c8a32ec331148d193e13d8299016a264a200c03300960a9c5fa89a70802183a05ac32d0169183e019865e8b7f1d9c19887450e82170c58982eb086229ba200cc5316861d9a05ac2e315b5013e4a2800d0022003c4404033809600cc05a804e87ff0ffc28e404f931e0a0c60a8b451196173c4638b35141a013c5148c23156a274408b860d0b8902d6019804b080209ec2df8983130215142ca8b451196173c143898b0e4a139405a85c48b7f0a0c200447f8aaa227a200c033044a012c17482a717ea10044c189810a8a16541c28b45065a231c465897b10122cd42e7824b08fe262c14c872509ca2de223fc04f13051006019822500960ba41538bf5080227d43488cad100a203c30c82bb119a0afc3b385191689100601982a700962fd42008c81070a24044ab847f100a203c15d88cd197a1d9a23fc38512ae2404640822505d20a9c639876711a62bd440988ad168a0afc21a8c9888030cb423f8401101e23345a285451871100623f8331044a0ba46228b7d18ae05042008545168a2304465882d0576173c04d84f30b2a0f941f44401865a255c4e1892105321c94272840088ff0cc411282e9071e15145a288c71182232c4048b35105a0aec2e78c4516fa315c0a0804f12d611ee04d892f07d3165458985c3148e29b43d08429094614721c7c38f13f90ece46383a7966a013a1c7c64f13ed0e162a28595168a0d5c3b3419d8aaa2d1446388c1166a0aec55987dd0ecd022604489e513de15145a288c7166a28ea044c331044a0ba42aa83a7168a13f446388c113fa24544b58809105a0aec2ca849b16fa1d8c28e87d30282116c1c68a48806706744c78283011206744f984a5131e25cc48e8a0d0a2e089402582e9054e2fd41c28c81006620144078619119a0afc15e8b45198e1d0a019c9f318de28a41538bf5190225cc48e822505d2092c01988c1119618642e782bf071e3262019c2e9044a092c04c82a717ea32044b9891d168a14fc2ac84d109aa139428683a513c600cc64f84a1078a16fc1128cba870b02240ce898f141a145c112804b05d20a9c5fa8c6f14520e1446388c11196202430c85cf04960e3c04d83b2871f15641c743b3844a20244c78b7d0282315c4b9891d19321f1c64f82c10ffe07a40cd85f519650e3e4f9872109ca14344f1847f0162172a1c2c9f3131e12946378a290a2e0ba41538bf5168a156c3a18559071e202c40286c500820e1434f8a16870b27cc4b9891d14da1f0c419872109ca14344f18033070a0cac41a43858cba291c1e383e909c6183c1c283b287d311ec1e383e88cbb165c523438f8a7e25cc48e822516fa315c12581410f8e02643ff84d109aa139428683a513c600cc64f84a1078a0e3c64c82c10b7f205441f80b707d216fc271438f83d2066c32d865d071e20020cec0890a2e0a9c0258bf5033a260c348828302ff256c482822505d2186c46388c11012186415d824b057e1d9456480dd195e05fa30dc22505d22d143a184350c36158406f80e9057e092c40488148d230cb44e28ca1156a28222b0c5610f5a21ca0cec0890a2e089402582e9054e2fd4348819d127e23a42cc87671993234c57a8813168a156c3a182bf057a331e2ac81bd18cd3316007886a833b0a9c5fa8283033932fe00788a0833b32fc2528517033a330e640822505d22d1429f85590b321d9c46a88d311b2202440985cf188a092c15f809909a213941f28c98990308941748c809983141c53b4c59833a145c11282e9168a156462c85990ece235446988091026311465d4cbf850632fa640c55b118e23044048619190132fe4a988fd0a2e0894174809b18e61d9c46a88d310122bd44098cb5996a2d1204dc55b09b2026a639c59b044a0ba465e88c10c320aec15f82bd18e61d9265ec59b044a0ba45a287430ab2186c5368a470d7a1d9446a88d31012204c65dcc99057d186e112861a9973254c47e851713de0a14027822505d222c457a8b3b10262d142ad8cb5857e156464c4691854e012c5fa832d0d2225ec65a8ab5131532de46585cf0b8932d61438cb191d224fc19882e90a0e1c7445888af15ea2cec15d8b450ab61d0c5be8559038a166453687630d76291a348c089054e012c5fa82830d21329e35f8a1a8d231a4c279832d0d222ad44a546918a2e329c200c2e9044a202404d8b7d0282315c6228331196a232446088cb1132186415d85cf08021d8c3488c990f7e0b043fb8cb10f3d1a46198855919251006198822505d2166c3b087b3148e1e945368c7f08021a442fa8660996b0ba411288090136315c5be8c4506622d143a1855919321efc64f879f0b3632d4160881911b62c8265ac809188a026c2ac87bf0fee050432d8cb389421f4a32dc65b0335329e40a88c711aa00042cc87630a2e1aec6534cab8e1618b2653c3310f8a291c3f38b450ab20ba43a1855b044a29b40de8c7a9243231c1128c45194d1a4e34988c71012248459a8cab09e2284a658c6c103351a4e11282e9168a14fc62c869310122cd412580991956139428389ef094a1342655c9210e3a) (ReplayFast.packedGroup 6 0x92c62b8b4519861d0c0a080990a7e156419884d109ca0f9464c87bf05821fdc32d884d0942327a3eec517008e1f740f7481589ca1c9a3eec2990e6e1d9c3b18b2f09e6237435d8401101200043cf8657129d1e7e1418ab10282315c174822506621cdc04d865d08fa1f7463f855910da205a200c3310e6e0894141809b05d221ec46383e5168a1d0c3cf85590d3a00043df42b784fe10020f7c59903de00cc023898d0f1a25ec1968737108d07be0238033056e07bc4f88815139e0cb413e8400902b20d440a489f8786139c42ec49909c520d646a8809044a0a0c04f824d0296285240ac5990e6e1d9c3b188dd06520a6435686b5144628742fd88150c5618b41e98173114a08dc13941ef8e6e08943c681ef106a0cb4170827d042e0d8441388251046202440982bb04962df462b82bf0ece1d9456480dd0282165435e86b112ae31fc52348359382270c24d8541106a235442ccb6714f920d62ca873710ba1d9a1d9c38b079d07be11283b311aa236c3dc81ef1382027c1418809049a052c4e343b38e6e0ecc41a8b26907f08dc11a88a6906b0cb438343b38e6e2c9c39b832d0b321d8c46e86ad0d6a272c4e485fb0c5a18ac0b983d30d8a229a15bc737056e05844ff859507662ea44e743b3856e05841d98046906720b443b48158cae27823eec2830c1e315c5364793865a1a4e1708ab888f70cb43b341618066011c3c6869302c10e9e232849082c30a0c3c683a70e6e1d9c3b28ac90b2a255c4e181ef02c21af441387c510121f9c30780c2874f1e3439b832d138623dc2ca88dd0ec6272c35686b513920e9c5978706874f17ec316826b02e61c3c55684a9005d0ade02383a7056e1e4c63a847a8f271cdc59342b7874e011c39b80330f1a0adc3b2869398ea31e215bc033008e1e3415382b70ade1cdc63a81610ece02f42c88862874f00cc023832d074e11ee4e783b38532195c59789e0874f0cb43c68c78856f23dc2b784a50d5a1ac435a89cb139217ec3c9870f046e08d44538c0d083e14ec08485b8833b107c49480898a0e14d2023c047074e262c1418a0913160ba439b8225076602244f7819d0aaa2d14460861905760afc15e8765056e1d9a1d9c96b122a28244c58737044a1f744fe8c21070a2d1419888c71182232c404882d0576173c5588c57028211ea1d3cca3050e0e9a15bc1eb056d0e9e1d983a711a90ece02383b30e6e32c459343b3808e1a4c39b83b301120e1465c89e48d2715545598af71689022639b8089192e1a4a1d9c047076616541c787dd89621cdc3498c8109621cdc3498c58876712c439b87670d260e3c2a283b31689011e0238ca28d8b12b411b870e828f151c0a34543944217a45094047808e150c327c93d1315150e46a8b351981011e0238ca288b308d41bfc6030e1d051e05f851e808f011c2cc837f144e0a9c39b87630d6a286c46e8a21122e262c356864f0f2627f414187370ec61ad44b589150ece0894497849f0d8a150c0a38c5710b2201402084588d8b089408986c50c1d150e24f892f0e6e1d9c4b587630d76197435a8915066229b42a18c1b10f602dc3e9845989c60e2c32b84588f2717ec252856f0e1e14d411b8235083e2492327c5b30bf612943878237046a193c492437f86fe1e4c019471d8212025a1bfc599008e19541bf4507821214ea1bfc73711ba26243b186b5130e17ec49f86ad044a0a9c2838a77116222bc020871d0fba26041bf8497109a0b2440a437f91ba262439b87630d6a261c2fd893f0e1e08dc11a886b06fe205645780410a0e1cdc3b387630d6a127c271865308b11f76252856f0a6a218c387841f012608d4435471d8b6617ec252870f046e08d4435864f883e1a1445e81af0c2705d431646078b9210bc2e243fd82ea18ca164c38b09c50916507845714210646077808d0155058611282e117e20afc04ec8131049012e11287dc808f328c0b08191008e26044c5897f0936150427e828714cd011e39b876706621d8c141804711fa254c4f789e50a0e29dc02588b111722cec2e786bb0c1e1974536847d0a86170a023c7370ece217402389fd0aae154c04e41918b2a255c4c089e5048a27f20b0c7370a2e193c2cc87670ec60cc40c8893f11d2262c4bf84fd0d76291c0b08c69050e29dc52982e5044a1c745be8c9b116206ec40982c08323064432a89ee83230a0c39b876706621d8c28b822509fe155c2a9809f013a24544b586bb148e058463482e518ae2014406861915c631ec48a8191093a181c509409d813e13fc14187370ece0cc43b1822514ee012c45888b915b22cec2e7861f049a0f940a58141013a1f1c16486c10c260ff23eec2e717ad1b1639b87630d6a1d9c402880d00821f442e784e30b920e2c24184588d2f10d4536459b8ff2066a122c59b013a0cc4122464f8a2e1cdc11285990ece0cc4327893f11d2262c4bf828709fa29dc04f88b111722cec2e78c2d0496170c172847c8c9f1cdc3b383310506011c47e895313de141c53b804b116222e459d85cf0c1e324a023c2830e6e1d9c1988763044a13fc04f807d0c9e245435d865d02c21a5c172814718ae3194402849d0c320644160804701851a5e48a828309fe027c03e8c1b10f62d9c40486c702820932327c28309fe027c03e873714ee027445c85cf1625183e11282e7161110061128696848b)) (q (ReplayFast.packedGroup 6 0xba439b822518a6101420088c71182202430c882d05762ac41258c570ec623740a086bb148e1fe40cd82c101ba29b463f87a10a9e31241ff440595d6252a200c73705d21d0c345869b168a0bac4678c530662089462189590f861aec3b188d511a6235c4048813156210040a087a5094610143e9838b0dda1182629caeb11e931361748b450e6e1d0c175868b18861a6c198893507d21aec2008c6d0ec5310e39b804b100a0aec3708762856b0ba439b8225168a0bac2af855d0f5a29b43f38a4710a2234c40982b49697168c4a047df813e20545a587de8137231c46088090c320aec5588c57057a21443b28141013520662d082e90e6e08945a282eb0a32153c2a882bf14da206452388db10a12df639b82bb10a22b24652470783d60a0c38349418e6e2d1417589358abe15744ac48b389321152383c2a70caa24d20f5c737044a00cc1538b7903d626344a088eb0f1622cc2c8870709ca142c287897f12fa027c24c859f130215a46298c43130a26241d585e909722b8c40047078b221e2c1538707189a167c4c048b38e6e0894459897b065a0b843b388d5101230b4285897f150f09fc54348b38f162ad2383c78b146107ae5bc8737044a00cc3838ba5116625bc4e7832d05c209f40f548b38b220a9c3c58b7d0a1e22cc629c5690eaa1d645cd81dd063e03c407a85390bbe118c2474b7d8f1616441538c4d11671cdc11285a30b3e270c4ab832d05c209f44598827104a208c404881305762df41258c57057e21443b2814101ba291c3588c7e989b15a42ee87550eb203d461cc1dd063d306e252856509a11c1e5bc803318361c1c46789ce8e0f233c616850f0e0d30ce1cc846b07b1233e13e88ce985b1e2c3904c1b96f22e94019407d989a126403e87d297af1e442878a3097531d8c46e86b514312e963c88ab496f324f4578cc2b131515f6621857f0af907ae0f588b290a31cdc19886bd0ec915f66218aef062e15f22fcc5ef10990126242804910a10b9e11282e71939001600285f8919f1cdc19688b315da1d9a459c2e11165197e04f84b883df236c3dc80b5851202d2019c1ef134e266c2cc803315e21cfc3cb81ef0cbe269c4cd89770cae233a175c2eb16ef1a743a148cf919e26525bac5551687171457bcb6716e9233e39b8299165e1c9c4cb84e50aaa2bdc4674b0996ce173c5bb4af78dce1b842e18a390e812bc60f789a7133600cc4d2865f0f1a16644bb8993042e0cb439b899b0ece2b6e46d87b915270a24549465f83de197a55cc39308760eea533c19109a928ee1968ada83df011c4c781ef0506263c4968a16925332dc5a243c5878a138a0f7c047131e28340198a2b03de1e344e882e1042e24a24a2c4e713e524a650b88c51676209445a49218f7222d2480c3c50f3d0e1608a80e90b8907be0238c3282ff12942b784d080fb17dc3d2404780fa00cc02381ef1416260c4ad89050e6e0e140bf89e712022b243b286bd05d208941418815101e23345a2854b194924064f382e912b6241444fc22511a62bd44098b45057e1a442a5855d0abe319a32dc12f0cb505fe141889f09621cdc0bf8517184522b6404824a913f0ba439b876711a62bd43a188178d2a280a1c2c033008e01f40f78a0b13060e144f3881705d2256c4828737044a205440788cd168a1d0c2ae855f0d3a168c4ac481780fa279c023803303de282c174898312b6241411283e91029166e11282e9102910063e387ff05d2089440b43e985d21cdc402880f057623343b18b450e861aec2ae855f0d3a25621c2c033008e01f40f787970532260c597865713ad07be4c1895b0e6e0894153878d138a0cb4170827d174a07ae41388251046202440982bb18ae2df415e8ac90eca05040f5809b948e1ac42cd407d83de01f404d897f0aaa2d1446388c1016e0aec39b85990ec6237435686b51312261c2fd889f0c55026e03e81ef01361cdc1c28b2711d224fc17482251991026e03e804703de1664196897b05320ba404d8b451196173c2918b2f12f9026e194873f0e6e0a9c29f85451302026c4698af5033b1d0c34a898481371294475876311ba1ab435a8989130e17ec3878237046a0674495407d83de011c20083e90e6e0e14174822512021d9c456828300fa1cdc112809b070a23f46394901850601f4112809b05d22354469880915ea204c0108cb487d30ba4112832d07d22704456c555168a21b64638809102b0a0c54343e98b320fa226cc4d9049501f64a98555013e13fc03e43e986620ba439b82250506026c43688c71182232c4048619105a0aec2e780211562092c62b87630282027c4a9829911ba1aec32e895918fe153c40a83e890db1cdc112828301360cc41748b450e8615642aa854511fa254c345869d12b21f1c35d87ff0ec6235446988091026205e5588c99102d10060f7873f006610043cb47dd894a308a3cfc4a109c510062cc84008043007c010824e880307bc02387dd05d21cdc112828301360a6420088d511a6202405b8af5188a2d142ac854512ae327c27984a105921f4a200c7370ece1d8c46e86bb102a0cc439b82250506026c20088090002315c23e879f108f15145a28a390b851e7e4ab879e906b15145a2447d810611f240bc2c10282066a3eec4a50a2e07bc1748737044a0a0c04d87dd11aa234c46c880915ea204c2e78ab1188a) (q (ReplayFast.packedGroup 6 0x241c012802907b608ac119888111e6093c0b0886a80f3006c48f8717120e001c004800b10b2229442d87c304461c3438580790ade2e44286886711f61cd424f890b10da218442685e70bd2243c44387e907b21b2c135c26b0c5921b627286ed09c6243c1e187e8874f0fd41d383f8832f139c08b8951158901e648388ff093209ec29f822300160024003890b0456220456f829b029621aa02ac22b11dd006e11987c3000e00240058859114a21b43bf870d00a2015400d877908ea065c36a80790b62161c5c8850d07b21c8c3f4c70b0eeb09ac3174197800e00240058859114a1dfc3e1886d0e1a014402a81970b62161c5c8850d0e46002c004800705361fa443541978016001c00488750e321f0c42c88a510da30143bf801b0ef211d4479890710b6088c015802500aa01e42da86d10ade124448988ff0e7617bc24c84e702860f241f9888480371f0c003800900162164452886d120e216c3ba810b067e227c43a801b069e01e200dc8f70eea0ca4479853f04461c3438588e500a2002c004801b00aa001c2d78c0d10ce161c489822b093e1cf45c8850d1102139447d82e10dda02dc0cb489f82161c2c44f847104de18ca44fc70b00f2080c316486d8efe2dcc3bd820710da1b4c44f486d8466241c42d853f0e1a0144005800900aa001c43a886d10ce161c24f8b910a1a139447d88cf98621bb244fc35100f1216e386800b0012001c2c885990b26247c433877f16e61dec103886d069a0b3c42d807890db2dcc3bf877b040e1c34473805300a201541a88079145a216e237853c90b31f0c386805100aa1cfc2c78b910a1a23ec324890a90a30ce43c3877a903308cc43447c3920e1c340058009000e2e0447f84990f86229440c88a712160a6411988f30012001c005822b1102009401487230f0e247c38b80210c6a093c4874819846623cc0048007001608ac44088ff0aaa29c442c88c6901f0eb464747eb8fa223023e1c9070f86247c3868b8111fe002c0048007045608cc44088f3158623dc3efc32d056d1f26236853a8f87014c028877f0eb208ac1198ab5063d1bb638c8a7287970f2c1e68a488cbb0c6c18e805c8c370c341878ba100ba11243aa45a1970a15bc3ac8755061a0c3c224805c8b371264276865e8ac31264276809f10b612e22a7c39107bd146e0e882da89bf0b5c0e782dc885f187416d81ff17b9044617b811106d101263a1874105ee0bd42178048820b041408e43af88560eba251c0c50e7a26c2230c731080b03144d843ff92ba003c00688a287d317b411387d2870f17b4113884c85cf0a5413842b58bfa17fc443424f82da0a6c0c441eb8e16302a097c50b1461026e2cf89f680fb126c28f40658b3e27fa010c737044a00cc0f582e9004224fc474807d013604bc1f4876710a21d94564859f0d62027c03282b50ffe231c46088090c32093c0dd82bc825f1394474893f0e6e16f44bf850b131629dc1c388b1080a1d9a04dc93f05d21cdc112812f07d21d9c428876515921ac404d88c71182202430c82bd057e1f1403287e70ffe06ec173859f01850fa6474893f05d2227a1f3c503013e29dc529824a825f23a449f82e90e6e08942de83e7131604bc20288d310a21d9456486b10136231c46088090c320af403287ff03762ac413d872504fe1e444bd41bb824e06ec0cd412f91d224fc1748737044a1d9c46a88d310122bd44098b450e860bac15e82bf01be1a6c34a85610f8e146c3f687d3025e053c55880b3049d0f9e474893f05d21cdc11285bd070e21443b28ac907ce231c46088090c320af43d987eb050e191c12481270376053a1f3c2e90e6e1b843a1438785d2089446a88d310122bd44098b450e860bac15e82bf0d361a5406f87c70ac21fb428d87d3025e053c143824880fb23a449f82e9044a0cb44bd8af115d61394285850f12fe25f404f849900fa1d842d18941118e23245b3880914d22b1425c824f126a1a740df83e70de101f624c809f06620ba439b822507d2093c08c87b300ca25044638b67016e01f43e984b909c604a41d5838707921f2208cc6bb078e04620cec129029d026e1748737033900860f580330e0e00841ff8283013510161748737044a2bd44098b450e860bac40c82bf0d360f1606f8560813710141e2800105d21cdc112846101360f1400084df100a128a26fcb450a962df2251c59b0789118639b80630b4232a21e2c001078a1016496895e878b0ba439b82250b7a101404d83c4880b1cdc2d08ac906ae186a1ffc02107fe142c287822505d2139425180010802168c2cd880f119a25021ffc02107fe0ba4112886d065a10146298b4a87ff0a0c010832d05d2089423083ff118e202412580991836167c57589c287ff0cb42028c5306620ba439b82250b7a2d143a182eb0d361a2c1ff804b01be201430c82c10b4619743fc819b025e137c3e8446195d627021ffc5610b4225621e2c7370b3e186a010c2e90e6e08941ff84e50a16143c25184610ece23544698809016e2bd44098b450e860bac15f869b05060894174802101be1f0c558814119321e942a5851b078a274a230c283044a0ba425188cf000211844638809102a2e944e044a380fe254c3ef894e88c310045a2854b1899100632b89d287ff0ba439b88cf07fe1d9c4698af50e861a543908791138d0ffe1418331119e) (ReplayFast.packedGroup 6 0x7945234c7f8c5a18ac1e98173006131ce05380a901ad1f2625287c910c531b627380a117ee319617f882a98a712042a988f297ef04542ab85c4974f1c3413a4ba181f202aa5cac63f13292bbe35789a095d3098c048892a8f3f085453745a187021e7a003c0070b41186e003861a8cbb001c32e4a83800e2bba53cc007174d072600381c88fc3001c3f04a61800e320a18cc00706311a9e00386a680df001c037404d800e0132036c00700d901c60038070805f001c0174031800e00c2492c0071249295e0038ba09257001c5ca481b800e206a3ecc0070fb122860038a6080bb001c02e47bd800e29e2363c00714ad02ee0038a82803b027c08b824d00a202ec36387bd0039208607e80f305b11d3605584d486e7001c385802f006221bc1b9862f10ea1d342868c528e9b001c01780310e1618bc43a886f0c722212388c44907750dce003871106e61c34018802d1042133422483bb1256295c3a688a09257001c1b9870d0e22133422483bb09a200c401680f911431d641fb800700e212443c588a08fd31cd42cf87628e9b077438686a917560ee457484d48e2322841b9874d0e222aec4424711800e1c421b9c8a1000e0dcc2bc858100e21244018802d0fd2221428683f68fd3001c1b987118ade219c2bc88a30b26127c29f870b005e00c4277852310f602dc3768c6486e71c2c3aa875b06e6229c388886711421dfc3c5889b1146247c3f487350b2a1da446c85cf12562214277835a92571c342868bf709a1228649588a083ab075410f4bf781f22ba612a80aa9257001c385802f006218f46324711800e1d543ad8373114e1c2c0368c730b2224ac477878b0ba6226c4508c1b123e1fa43888bf715d21daa495c00700da1d6c63987550e1624ac3bf876f114224946364bf785be088c04c825511020a04125492b800e2fda1b9c00706da0dcc4954c738e1a14dc54c8c6f81e20352636c63d10e9319e0e681ae923f001c48f4c658c5e21d262cc0f7023d315e07980d698a303ec0564bfb842e2a4a485c917121622824aec5fb0c65247e35686b5124a21d248bc007005e2ada487c26104ca0a840ab490b8c8e21ba2bec0070af923ce2cc85c291df1e043aa489f85e61d2a2bec78f0af91f0e14b833517e509360a2822704991c1e19f8253852e09da097c791025d006e2fd86cd0f85002e36487788013167c46e40078036243c485800b0012001c323891711de3142028c2ef029a0942013c49f0b26138a00dc90b00160024003801b004e0a6c62940279216002c00480070c7621aa012c3cb09c5006e012801b12160144013800b0012001c4358bfb18ae2202014c95d02ed006e028800b0012001c452889f1102006c48f87a711421c4462c88f3004a1c1c4354025921600940058009000e00a40c4816d04a531665ad805092bb08144ae4c57925a2d6c4344c538c6e2282028c009000e002c485805118a3192c4354c4d8aaa249c3828a7c91d70ca413943598e6a167c3b3402784f6242c0058009000e009c48b8bfb11020a0c47588ef04a5006e00d835897f7006c5fd48ef804a00a4127402784f6006c0138029050e098c4774c498a6a11d433e4c438d9e16bc3be4c3183f2087a605c4eb14b52e46101817697032bd44124b7d82ea09e22fcc72d0bf12dde2a5872f0e892d2e24d854b096d2bc61778c50837f0bbc12481bf06c129ce2f2862c94a715545a24a2d83560b724aec1fd0cfd25660d5834b05b9177629f85dc92970bcc1b0494183620b6a49ac6b116c1249e179809f0aaa13fc125880d10122b8c46384b70dfa22da489c20105b9241e04f84ed083523fe26c874285f30be45bb48fb8ade23de25284d491d3165439a87670a3e0ca405e82d691cf15743a0481d8706102a17ec7ad103a0bf2472c7d1115d233e18282d4913f006c0138029062a09921f3c28707cd03ae3c0877681c303ac1b180e501c220aa075c0eb01ce20aa08cc5a3023121fe10c820890db169c3bd485b8b26148a42cc2e91185006e0058009000e006c4508647121520660a682ef04911fa619688188f8706ac33f46098e6e21fa134caf50e822b644268609096907de39588b680ab042c08482d880a717ac2f6879c80a3014c0128029031206340fb821e8037242c0048007001608ac440801b04d223fc04f8051114a015411186950f86158412583ab10122214463850f0e421e143a1872b123d1f0e003800b00120144452822b11020ba440c42698e1a142c5c840798aba299202ac07900a9094e31a887480f3001c004800b003609fc5d288a680a3006c3c5872300361e2c03c875904a6014c028823305320c7a03cc01b0f16002c004800700f222140b0c50f0e4101e600d857911fe1e2c003800b001215a443380791216126429f84e9075612d442980410e421734134886d0e2e0582134c59f02c3247c134877a80f3006c015c78b0e45006e386802b004e002c0048007120e1f0c29f8859114a216c03c801b0e4a134c3c6875102c223fa00dc079120e001c004800b10b222943e1801b11fe216c29f800b0012001c391878d0ea2058647b8927032e220200dc4e50036247c48380070012002c42c88a510b61f0c29f856f0a1a219c47d849f02c21fa446788748fd31cd438b885b0e1618ac3568763169e148a0b0c007001600243e18859114a15bc00d891f0e2e)))) (q (q (ReplayFast.packedGroup 6 0x23946054d9987aa18c26cbc06914c20034008800f006218c26cac0690ae215b402e4d93893e164c3764d9180d219743ab8d8f83b6099265fc069002232fa5c5c0690b5e16c45c54d8d8ef2347413c4c9d80d232726c5c0fd064936260ee81db04cd2b160348ac49b0f0ca43be4d8180d21b1c33f4cc580d200446624be182162f826bdc4d109aa14241dd457b80d215dc2bd805c996713bc376471d8ada14ea1c7c38f14561cbc500438f8e561cd44ff418180d2325c38e87530d8e1a8c07980fb071e08b46bd82db04ca19c433681ad02ae243c0c0862d14650e3e0348c971afa1c7436385831b0a01a41c78c971afa30944de871d0d8e15fc6c0807700e61b446594d8180d20e3c64b871d0d8e35f461289bd01f61a8c3a98d810ef21ddc085845108da30340f585fb121e28ca6c0c069071e325c38e86c71afa30944de80fb0ea61b3c364845106a208ac13c826504c206040bb471d80d20e3c64b8d7d0eae0c6c32e830b087a30944de8d811b0e06bc38586010ef61de443484750da2003438e825904e506be341867d040206ba6c3c0690eae325c6be831b14ae36162578bf89b0301a41c787570616325c6be8c25137a0c6c32e843d1b02081c6c1c6cf17cb0d44228c069001e00340088868871f01a464b8d7d054e2f9439e838f063619743a9843d1b0627f46c284511b0319f46c086809b0b1cf45f2800b0c7a27e26c1c069192e35f45f2873d071e0c6c3a9865d087a2bfc03482a71b061a0c33e82011afe1b3c1a8800e9b0701a415386030c02219c6bf8681040e1b3c1a8800c9b03180c6bfc1ff035d0e3e034873d192e35f454180fb045609841498295071e26026bec0690ae615d432e8a82992f01a464b87549af701a41858a830eb235e607d8260839301a43c681c88e3b1c2c384871c9aef11ac1cc84209aeb08ec11c88809ae71b543be4d718d1626826b7c54b16e135b606582da9ad718d44ce4d698216041c29b4d67851a264a6b2c351069e013a6b1c51307dd35861a18341009d357e07d80969abb12642748b689ab70f64315464591820aec3224d59819e2dac0364d578c120d5c6664d5582ce06226a9c4710b7121fe098887f02b935466668d4f86ae11ea6a6c29904e1352e21e8422964b139c5924d49939227144e389c10bce155434a8d47893235163f587409a8726cc0a589789a8314f429a80f301a934fe02b858e9a7b1a544d94d3b972a267a69cc99f140a31344e44aef95de267a23fc47f13ce152c4fa44b395b212ca69bc4390a7a14d407984430b1d10e62318439092134d6191853d0a6a03cc223858e92a313fc08b895114f934ce0b482709a6303e41934d2f90022b8c53e4d2d85360b7409b8176926f24dc4624d2b869e349a694c6cf0eed349e36887789a4b081c36d4d2380d2003c008800d11490efe1fa83f708820efa690c6870cfa24e268fc14b15bd34761028a6180d2298261fc47f0e8125b624c8c3e80431d740104047847a011a36cc71512d91b5e03480ef00b9162636b80770db116162c280590b111eae39687aa90b31cc442c4af789da2bda010c23d00411a463988690808f1d74023496d8e6625b2594c71716510ede1cb83b698c72434631447b8e6e11ea493c27f124d2bc613e8af085d71cc417541478e7a051a620c3891881303623a8c0c99f31cc467c4ca98d7e32a2651c4eb10550d6638b8358981f17fc6074a598c06328a1d7c6c912b90e0e1c183ae8cb708cc52c41bd837a196a109c1fd0425319e0998c66856b17ec15a446587ea11941fc4d1b80d2003c006801110e9346613e892c9a2f01a4007800d0022229a3eac7d51a2534561a882789a2701a40068011001e2492688c98b02da286a5a4c069169129860078a609a1f1b7463f4d0d860a1d62142c28514b5342e19481e69a130264683c29504c134161cf84209a0708cc1a482709a03004c0554cff845624ac0098b9099fb2cd452d4b09918e2c244654cfb8b260daa47fc73105d223fa521c3d9148533e6174874299ef08ec3874cf58266055a679c30b0eb533c60b2827099df0ce43bc4ced802604c44954ceb89ae134425383ba99d300540554ce78b32139c5a14ce58aaa2dc2671c71f04e533860ae813c989b09fc62642e784560b9a66fc13102ad06360c6818b0262056a66ec50b19b70a6c3934cd9893e167c3764cd785ee33562af87448f3f08443cf4cd386922bfa668c4ab0e1d333e17a869d118525d614b8bae88bf117c4ba4b2980820aec59442c5895a0b12666c73105c61d0a665c0ad04c9332620f8534998f085c1b443df873a0f7a661c7810eb132f606982da9977145426647ab8d161eaa65cc555097d32de069853a996b0e5c1dd4cb38b6a1dda658c3970e21312e24f8c4b06b132be14d8722995b0c2c11682d4972309d45c8827299531c545b04ca5802a02b204ec09d0579328e0d686829937098c12f80f919353286116825f193b0c1c184805c9937077402e4c998e2616643b184e308ba0f3a176c7410e8a1a6c17687be98bf0a8401b4ac5806e0fca3e2c4ed15891ea622580fd00b9116e42587350a3a01f43b3845b01ba07c43e287b3148e1f9c3d287a9018208a442645218a42147406f8c5e992f1b1c18e8758992705ac3164c8f86861dea641c78319031b541a0877895931e1c57d48938e72224a0f2c7651592) (q (ReplayFast.packedGroup 6 0x25fc62789c08f47279c3d1899a998f13e427689ee85832724663898683370b0415f81e903353ab63988eac9d970bcc4d44ec98bb61e2471c4e358e1a304471a4ec787ca256a714ce291309303e6898c0f12493ade2d48eb69d8b15545024ec39d6227a2760c67d04021a0a6f0c00d1a36003c6f04ebf93e21e8c4d24ebd80e61b7a75dc74b0e8a1cc469e4dcf846e373a75cc69519f13ade29c85db0202035275ac77d1d5e14d2759c15504bd3ac631a89ea9d5f11bc5c14ead85d20b02755c60303461a0a754c5351d4614ea753c70d04f13a965038e9f164d3a8e0848e14991332244d94ea195720eec22385349d3f26dc19689ca9d3b1c340b782789d3715bc2494e99801a035274bc075170529ae73a874514d62e4a74ac6b50d622862749c29f04c13a462d2847683f307fc0fc81de92830d1411989409d1f06943414e8d8b32281a737c10b1cdd3a2e6548dfa9cef1c2c3018e7697d316bc3678be89cd308b47344e898cfe1a0c20e86de9ce312ac00a841f1ce13a1e50689f3134e25444e8456b8ad60172742c49913e13a0e5a284bf13413a0607d80fd04c939fe1498e4c9cfb08bc4924e7b897e26da724c22b1c9139e617482e3132539de04b806c9ceb26cc53889c69c3337bc70c4e73846a08dc0384e719cd614f2737c075020e2e0c29e4e6d8f1a28c2735c0f3020e0352734cc9d04c9399e083806d095a14da732c2c5072614d2731c00d08da32de2568cb69cc31b746894e579cae27ca60ccc19134d397e35a89b49cbb385429c4e5b9372268c11282be9cb3029c052832103be017272bc4e913c539563458a249ca7204c4128bf09ca326fc31f89c89c9f089417082be8c3f187c478439397060e4c0384e4d8456098a6a1cd431321392e11b8b909c930a4446841ef83de11ea723c39107b139164d986471371390e0ac81de8dfb0aec02087670dfa031439989dd19662862720c5af0a6a38fe25584ad00e138f671e87370e6626da71ec9bd0e76289271dc7130e2e28a270ac08d1c2938e6076811c9c6f30244dd873b1445379e51789ef144e12646f34e35895612b40374e3392721d0a718c07300ee16e2717c05900b60c92716c9c705e62672715c10b020e218a714c217138d388649c8e211429389e0d3813c9c4b0d2c1a6800e9c431a245114df19be23882711c7670eca1ad46fd4e219c0e28aa70fc7b917f5387608581070a71386e1a8834f001d38660198e17936618d44da4e1581de03520bec22502f9384e31981390e1d384650289b5139205244cf4e0f93da17bc4f5421d867e0872706c4991359382e3898719143537a66f489e89c1316bc29c4e078e561ccc5114ca7994e2882702ca110d7e283a701c8af11760aec3dc87670e6603144e58bf1134138061508da89bef37dc4f04dff8542097a6feca2b0b32282a6fdc599140937e62ff870e9bef18fc50e4df593c618fc50f4df38e2a2eb25c3cb87142217bc5074945928a28326f8c72b0e5a28926f3ca2113de379c5044def8e322eb26f6c599141137ae2cc8a029bd315545014de78aaa1eaa6f2c5551389247e187805c856b247c35a86b1056a21d26f1c22d0321378631a886e9adb32746b64ddf943a152c4fc4ab38e262aca664c4ab1991226e007889a9bbb12943e48b830a7535560a88d549bb7127c2c984f109c5376638582629baf0c8c1f94373846e08d41b94dd586a216b43be4dd3821208cc16e8be1039e06c26e8c18f04660b726e7c23500d903063df8b33018137362a08a7c9b9705a413c4dc9869e0d44008491b89a6246c0554dc782d209da6e2c3d314a1370e2d580ea9b331b4c6cc4dc185e60d8a6dfc117141936f668e862e91370034008889a85630cf45a482b0835f107c0d74dbb84560a4c5d7421f831606240e9821e976f1b3c3be4a7784560a4c699415780ae055a410c175069e09c210ec79b0eed07d6225878d03ea0de407b805d03a20b6416a8bb7020208ec2b480d683eb112c0eb805d104207d410e437785460dd41bb821b01ee017234bc16d04e917762818a7686230c4c188805c8383070429b41e5894a218c0e0c5350196105c02e40e585e61cac41388c711aa252c1b18bc7116e07040f280e50d2d043e1798827118e0d8c45b810f0bb936e63848685117a084a6dbc29b006d2f7e1868bde998715e46614db58a1a336a6d9c28d139504162f181050bb136c639d8739135d36be5d38165005d36b63ab87550b02197261ec541075630f45924dab869e35ca6d4c15104bd215631688550c5d06a60d4800e9b4f1c340a9831b04c9369636a87789b470b6c08380d686070c0c180805c9b431d6c6cfc30f061a01726cec40314dd366e06b805d020e0c340d082d48f531de43bd820108ea0032123c5171266091a216c42d130a190c507442d8c6e10b2034c0690f51317e0348c5e993701a464d4ca180d232822bec0690af9001e03480068c3701a430d465d80d21972541c069150529e60348a78970b01a45c247e180d21f8218cc06906311a9e03486a6801f01a4007400d80d20032008c0690021295e0348a56974701a45d147f180d21fc240dc06910351f6603487d8955301a455448a180d2228201bc069006d00e60348038953b01a454e405d80d201723dec0690f791b1e03486c6817701a405d42fd838e0bf262bc2db05aa041c62b48e58932) (ReplayFast.packedGroup 6 0x3a543578a24a02f0a545c850158832372457f5013894a159428584cca0230eac4f1500f80522ada7dcc00d1f71403631a8a16a0171e1c3eb4bcd9422280c6f48bcd162940268018295095a12ac7828cff200f04c45d35005826200ba158c22b0561400e14a8bf9200308ac5c84fff894a15bc53c4ffd85c61cc43a28ffb918e3fe65b387c49fef08a41e545298fb214a43518eaa9a8f15546a34fbb9f9e37547dd877c9feb268457389ca8f6f27043db89929fc7085c7f14ff388de108a7f8c05908453fbe08b8a069fdb15bc7d74feb8f0215a40758fd51fda12b458f877b18de3fac6924fed8ad21e0453c4feb88de14e27f4c31b1fb53f9e5d5875a9fcb0d3c3be441980ea005420c80d50a793f8e7c38367022e266a7f0c1d901e201727efc99d0bce267a7eec7d90ea23f6e0aa8ed29fb319544c44fd788e611bc1d180709fab01d403986da9fa71e243eb4e838f12323a5ffc5ef17fd39ee7418e7a9fa3107445e4fcf843a1df27a9cf530e8103b60768ee69f671dec1038fb29f9b107449147bd8f7a073c1924fcb9cea1a543a04fc9941e26d477986950e621d02547c417151d3f1e02c844b1dcd3f161a6806d1ea312b47a8486394ce218a7e1c0f106493f0621e853c88171cc42054fbf90c623dc0838e149f7b08ec7a441e5883a07927ddc34f197d3e4e39d8f929f73003c008886e9e93149c7a44fb7802a108a78acf1514453c965078f2513d12c2e74c801116153ed61a787789f670d446914fb186961a9c0374faf894a14dc70a84d4899f14542674c498c02107c6244f5780ae3d5a7d6c0a7012d22fe25588be9f5715bc25287590eaa0c2c32e8449087e3ea675488f69f4f1b1c2ba8fa581761d627d1c49912053e7e2688f9f1f013e860c884d09f3f06446ee4f9d834a32f27cdc5731b3e1d5a481c7371852240a7ccc0d300e130a639b8c289adb2724140899e912b032c44a8d6c8f1f1e3c58f43f189220fc26becd7d192d079645e81e4860f0c1c6ca4daf895612b46d74f1d84723c727cbc229024e31ea7cac23905b507fe0ff82d69f2708943e84f91813220aa7c7c19f05a93e366ee88f69f1700441ff4bbb8e662eea7c4c0bd1c9d3e1e170828106c13e164d88225133533c611a8cf09f07264423d89929ecf08cc19a83031ecd3e0625284cc9eff13a47924f7d990a231a7bdc0c303350c1e1838155045a097a7bcc9a105d226da7bbc071084506be00b8601035d3dd6300841f11793dce00c855511453dc611d80969adb08b46b6805c9edf034426f8f5c8d4f180c11c86a69ea308ec7a84e39865e38e27b6c347068a32fa0f2cd9503c93dae1168c9d1ecd020603f808106cd33160068cc4923f3d9c5ef891e9ed319743ad4f6785ae0b540658f66880b1cdc202469f8d3e0bd45e548bf8c0222fa7b3c1a500b933563ec81c085f70bec66a4f4b894a14247a54cf5839a33d271cccd714dd04060808e3885630ac41394f65814e23da7b1c28906c13bae775899094cf12945334f6180ea16a45c44e899132235a421c55f0aba1efa014c029108605bc7444f5f9eba36545334f57894a02a47ab4843826e00a2205c2e9044a0af21c6c6670cc60e342f7840b12c6210a7aecd9510c53d6e2118cb69cc7398c1624e8d859e106429e4ca9868e0d1400746fd85761bf46fd8ca91d193d66068800e997b08ec65e4f579b2a13527a9cf530cc13d5625585370a6a032c209805c9ea714fc1fd85349ea3034c16284df05ae14f46ca856b01fa10f42c7474d894a36543a643d187a201c265fc00d197d3d3e2b581c09e9b1c3416e456b8ace15aa7a5c56509993d2626f8d949d0310640084d3f80b634fa665ce8119953d1e30e82db03fe06c27a2c1d9064d3d0e14f88d09e8312ac00880d10a793cfe386852b09bd3cf64f3848313a53c9e0aa82629cd339a411681cd1e4d3cee18182d88fc31e343f04a85861a2a1279cc64b13193cde38b80329e6b11d436e4f338b4a16a40084f31845a1c3a797c9e1131a194450a4f2d93c2192450a4f159e2a281a795cdef17513ca64ee865113113b8e77187629e4f327416a4f2589321bb2624c4ab01123124760801096af1c2c2988b56977308e45dc4f23859a1a0a78bc2391e2d3c8606882dc9c4f08e42ff8e2702e2003a78fc30d0eb53c760d0813c9e3708e47304f199d2a2afa730c06f00e201b47304bd185e62f4278bc1ad05b93c562aa89ec9e2703442d485389e2327ac50c8ec50f55389e713800e9e1f2964038867d1d821b7a786c0331e1726cc784c64b12f13c1e2528ea909a13c16037807100da3782781c63513653c06010899c9dff05d41384efd95723aa277dc63b131d3be62528ea91bba2e0c77bc0751c293bd65078987139223144cf4e4d84560a54726870f026a2342779c9eb1d8b3b1450e4ef18e1a14ec0448b4c90db1e144364d4f9a9e29c226dc49909b612d2777c7451cf2264445b89a89d9739e4765899086e70dcc3874eed8e6e11ec64887629dd718244c94ee993560cb44df4ee78a723b9c06a4ee38ece3b8c74f4ee7895a14d2772ca6104ed3b8e35f8edc9dc312b47674edf937626c42aa89ac9dbb26d419689c89bdb37b45144edb893227ca76cc5a90a7204042ef4c49883a312276bc32d1dab16644d84ed384560a4c12f4ed181e22d32767c70d04f2298474e802e9d9b))) (q (ReplayFast.packedGroup 6 0x16c6c848e58e262392667c713199d31b62ab8c6c98a7139c62948598e262162461c713118510be116842e91c31c4c4704d898e2e36221e8ce3f07a139a602d8e689df3132c77c4e678216399a73bc7091ced3b862558ee0964b150459248ff844a23fa1f3c71307cd2eee38a8bba9f471b447d84e838b5a3a0a7c0c61720313ab61128eac9ce339c4664417d8e6205f2700c22f1c01376e3898dda8bbb1c4c2ee4ed189363732596c5ff1659364e2778d928e3b129438e4cc18e263302042c713010903ae2d380ea9c6b15bc7c04e198e1238d240ec47107b110ae215881c85970b2c7684df38eba37ca6bac22d1ae901a60ee80688fd708942aa87310fd62d12651c0a10aae328a20dc0a10aae106a6c4c59917750c561a88b0a826b1fac777410f821e04d418a81c90f1615a46c48b1f0eaa2e6c36380f101ea1c8429c85df0a1e10742474b138a221c9c485c29b0fe50c56589810f026a35f418a829504562e9c4858fdd0a6e14d407784170cba0982589c315021e04d40e48def175a26d4486896313d628144e48b9f133d118e39b8225162627142cc8fa287ff03bc29b413588c60ffc14a822b174e14dc29a870f01de0e84302813504c5118e18a810f08c61e2c3c687df170e0ffc71e8def1e1a386474a829b1b5e14dc29a88e32092015c06a810704e6088c81786d9936a26c470686d8a05f37bc70c902f15b94126823875b01e20c7a823c43f0d510ffe1ff8463021e1d442ba829504562e9c387826112ca02b2820ca171dd718d450f4e1993e635944de43ff821e118c3c583151c320c5408784630f161e3429f829b0e4e13941ff494d8c9226fa1ffc3ff1bde1f7c71e8add1aca3a54820899b13263bac2cc894ca0832e1c112902f96263b6631a89c896272c4c3044d65923a25cc4d389d1173e2832231c315021e118c583872305363862692c64112f1118e2b48d89163e1d540ee8ed91736118c18f4419a05e285a1ffc9ad136238344d489bd132216644a84315821e1dfc3918295021e2dcc3bf877b040e1ec41a8831507fe1b3c2b48b1f001a31bc6b24315821e1dfc3bd8b7306a22a743918db70e423fac692851108d20fcc5b9846f062a15d420c503b875626aa812cf2914213fee7fd89f29ffb18fc320897c9ff727444d38a2b137a3ff45064fe19de63f267fd8b448db326dc2cc86d89efb23544048a869d8321b43c287770e461c84103850f06a20a6c3f84c6992de24645cfc2e1044a12642738117013e09fc15b8a8708360cac402880d167601042e78825173e0da4523821518d1376628887269b073b046338682990b1e5c6574b419b06264256ec9e7138227cc56e8996924f2bb459343ff87fe1dda40ac0f70219043e6b58927174a249c7618b41141e043c287863f13b1043e5078927021e1e146ec410f9366271c1718731141e249c394827b160e0a6c642899d130a21b41128815065220240874b419c2e2d0431a864913b52d06493850f0e623b0c31a890d12c6272434a82e30e86231c460880905762d043c28def143e3b743048e951efa267c14a8ad7174e400a7bec2e3044a40ea5a0c72916820a6c77a4dd9990a1c9a4b6c3c308f20fba1e2c691078a0afa493c96d2016249a6bcc7870e45249e4938d6b942a352631a8a1c924f249c14a892704562e9c6ec8fe10a7a34fc21e8d8b1af2163a6a3c9b513d6352450249279a8e1be438c89eb140a2724493899e9a8f351c50189e7140a11844e28f851336179c24c87eb149d351e6a389b513d635264e48ffd133d351e6a386ff0e6226b44d489271321351e81e8d470e063f7c4938d489a8f40f46a38f03044a35aa6a3c5551ef9321614a829b20492eb631a87de9627321446a496d951241044da8a1d13d6283c7798fc917ea1a5446388c111962d9c05b82bb0b9e2eb44cf8225143e24346f78dfb09ce12646a384e3162625b25d6cbf5175937f65158dfd1f45411657b88c6a0834104821c63514294106806903d07c640fe31a8555204237ac42b8ad4a07b18d44f4503b84fe027c456c8ad01c940e624c903788f6401661488d29fc303bc13082631c5e3f827e1c1d900b9376611585370e1e03bc6ec82611c9a05547e14ba7845612b42558ba7200a24aa077c08d01de02b27becf7d1ddd360e2cc81969acb1dfc5b987550cd614e21ffc77b06a2081c1948d830d9e35946e48e1b07fe003468b82b70031106624984ab08311c962888724a06b00542568ff30a790c563bf877b0eaa2eac18a50338ae61f6432e81db0ead118e07880f5171214e423185dea0631ee47664ed9963e15a43f1881b1536111476c8ee6a05f278c328898e8fbf271c4d9899d142e27a43ef8a0286bb120c04f811706b940b629f8196a01f192c4c7500780663c226c4c78b0ad22c7c3aa865d087e111476c8fc6862b387477342a98fc21e3414f87e3062a0aa43ec81db1b1240b412f490b8456400c38484ad0956403c48586a1200e326a816c08f015940ae50e89b50e623f2446082bb175b287c5d683651c45360e3bd87771a56360a7fec5551ff9248649088cca05300344375027867609ca812d0250e2a3bea812cf03204a3bee77d8a16a04b18d478050238d6a28aa810c6b5142d3af603a8ebca03f112c3554f279eca08c40538f271b29407645f841907b9406e7ea877c87e300c403883f0a033) (q (ReplayFast.packedGroup 6 0x2e9c58b40f581ea043c05082c1037a3f7a160cfdf021e16c42d78135852a08ac1398b49156d03d608780a101ea267c0de89eb140a267c4e489b5021e16bc2d88d1b069e29dc1738987040a085c3bc877f143a0b8c49082c081eb043c05080f5132206f408785af0b62137422840f5814203d409a810f1c622e6457f8bac826b043c09a877f091e155c6be822b052a33fc5d390330e1e39343ac896501f202b22abc77f195d123e2d785b1091e0bee3208976826b043c2d885af026a269426e8d22826b043c2d885af0b2204d417d8f8b069e29dc320898285830b0453886951bd10bee17d8d1709bb0d3c57f42fb89ce155417d413589321c6439888ed1286266c0278e790aaa139c0f08745026a231c11480b70049123e657829b063f1dcc6e38ee485f72dbc53842c18e6233346f2874081eb043c050899701ea06f67188b9915fd050e102877881eb043c2d885af0db20d3c53b904a814328cc03cc5570142050c03c89b50bce26ca03ccba50e06169c6f785a50b2208f403c85690f162c7c3aa82df03ba2e6c18f80f5037a27ac50f89c91efa3bb20dec78b0bce285c3f5848f0bc613942f387010df61f3c4ec40798e061bec2d38def0b4a16a42de85910a2e0b0403c890d12c6346c50f89c9143a078476e8d4f1aa21d9c2ae855f11a62bd4409869108161f1c3ff81bc80f3179c28b85910b7a169c6f782c1142e3bb44698af5102617cc2f885e70e061bec11e8a151912257c484893105f61a4403c437185361ca20a1c5570142169c6f7814313d626d450f8499044a1cdc3e888050eda1e4426e8a1d0ad21f843c78a0f10361924222837113b513763c889eb093237bc4da8a1f0e6e08943e8880505d2027c26e824a8edb08944f589c9078b0b8454341439e06155c05085a71bde16942d48591044a0f142b4878b0eaa1d640ee814303921f8c40d8e3d208e1114778876d06e2126440088031efe228e31a89d886e3143c2f183710e511db636c8299204d050e3c585690eb20b7c1128def0eda1fac0a1873713c640641bd47eb8f1605823b6c9c113e61cdc19686b50eda236c3dc87931fb90f162ab80a10b4e16441e241439bde12640a189031cad050e112849902860f2448189e2878b2e946f785bd0a2e0b0424c82251bde40bc17487310fa220146b2837b950e274218bca87138d0b0611289c112a623f44f989f105c21cdc6a7832d1aa211ec21a88d315ea204c1e240a18aae02841608317136a118c4e48963121a27ac50286f5173d0c5e16089eb136a3f8450e42c18e061bd437d85910bce0b0418b846306f623c44d689b1137a3b7c15c859c86f71bec37a870105820c5c2f385ef207a2ff471885f30be21c0c2f28591047a00cc151837b140e1b146d7870f046a07ac20f88a286f708f41f18c7d123228ac81187cf0ec6235415c8b670aa60ec475f43178582179c11e87de858317bc2d785b105821e1c1bd831708c707245c3437b936e0de422843178f0e0c5c2f7837b06821de43688a231e2a3f221bdc00d0022003c6918f731f910c5e70783790db10b062f3903d1366179c4e38a030bce1bd482840a18aae164418b8a0513d624344da84e709320894160837b143e37bc39b8c290fa6200443c88d3118e2b8c05084631d8a0f9450e446383922c5450c437b858216bc2d887871a360d0467842c193d612644da859113920b0450f8def206d0b064da89c905c208944f58a05047a351c50e827f022e2a1c3bf8b3b195e209416043178aae118c781903d18d216446f78ac309320c5c3f5890314190c5e8118dfc823f0c5c3f1811e86f30d0469343178fc207243c383410ef207ec1bd83790546206c18b806902ba10fc70c853b11c631ba678c7791a3a0a6413b4c698f0e2ad23f5c4990fd51b660068011209d118e38c855708c626c44d6859113523dc44dd8e0d12a214fc6348bfd1a4a26f4718829b1b5e4014228835308da33c4139822303d61b62802c10b011209cc1118dcf083e1b62634c77f195e3492231c557209a31a42314d65a00a3bb2231c23d1aca1ad42315053801a0044007888498d3155c7b8904d18d21dfc8298caf184d414e31a8a0320a324244af8b9e98d3282c63489cea09b08f482689f30e6e2b72826cf71209a27c2827c00f003141363bf8caf209719044bf50398d5e27b2817c9cf207228aa80cc80500823dfa7f1c225150d3f76657897e9ee3164439f8f71135a26c44d48edf032d3dc67b8903c9f6311f42e44f71847a39e4398822509321f443f58805150e27122abc10f146502860508557096d240e35a890288b7126c22d42c38e260b0a78dc75d1e190bb617582ec9b371d746cd4c3d89ce30f206cc01301b121fe43f815a98971cd46254e7784763c6a3a9c10b0ea507d60fa87f49a2b180473b45bf846e34521f2c3e50b7d007613f801c88b7007c22d4e398e5638e264cc4f11931012604180489e570a3c7f142ed8e620bb244ac89500b93ade0698f708dfb37cc37e4e239e263ada6cdcdef1c4530f624c8c3c8f9f1c5c3e74b3f84fe2cfa1f8c02d07e130263ae8f2a8f470f8c3d14a6b981229aa06ccd9b01b121fe454887e98971c5c62541198e2e04627a3c50b1859106e273841a94cf15bc5334f1b8e163c6a5e8c72d17a1384e1168f469bc300446f04dd38bfe384a3a9c0731ba507d63a981f49b23) (ReplayFast.packedGroup 6 0x12b438482330a72032c7678e91091201740d082d503b23c740b28de49eff1b7c01287b520823a547108df11bee3bcc6f78b631efe0ca41a28f190eca0a544698af51c661d0416f853f127614d474086049eff08cc3818de48dbf08cc01287b51bee37bc2f18f710e1212b478281ad1efe0ca436f841d1e1e1a1434386ad20823df4395876511a62bd469d8a4d03c307844e44f7f895a3c143848f171772032c2998f0f1a9e3df614a8ba69ee308cc2f1837f1e0a034c7a8853d083a1b7a79cce950ec93c6674a876511a62bd47288df7178e34ea789c1a70e013c0e77d80d11ea23c5c0364efb80e601d44004ef381a201cc1a387008f6b1e2c2b48b1f0f6a34341878d9f088a2a6c2ef8f1302390aa603a82a88d57016402b86aa9d8b3c645b84a6f9222259c5374ebf9212257c5374e7980ea01cc068806d1e8206c421e8f3a83eb1e340fa8d0c9caf0d4c77241ff83fe0b6a6f4c01d11a91a363a28bcb1e2a1a346f4437f84720dfa220c3f707ea110424843c59362279c4e283c51335311e62389ca9c1f280c32489d69bfb298410f4de59ffa261c32b89da85b306c416c4d4b8a7a352c29b4c47940e3fbc62385c8969f271c5018a1113b2045c2418b4e9b8f14d423b8573092936be31a87e29afb04ec13c43bf87ea0e5c1df4d3384660d146994d658eb611346cf494d929a271a5a7c5c9169e2eea36fc345068e37821d8c1d902b900a60d6802914b219fc1d8841d040e1b7a6b0c1db02b935460fd818a9a9f07741934d4d9f4e1ed26a3c02f04e916862d08e8e89b313643a24d3999ea03bc16d4d2d942e408456a4d2786ee07d268fcd1f131d2a2e39585550b321d9c545882a804b03d40128d2585322d6a668d04b13d525663948b748b830e0c30a436586ca2c9a168c959141d009601282d119a603d2168c2d1004a37bc2e08a891d8637c463e8cd119ff403c50b4cd19c423a542cc876311a62bd467289179e7228522e0c5c1004a03d41858295174e24ea2e0c02501ea170448b8c7d8f2e1f2a636c64b1305170607a802505a2170448b492b9df6287a48bc22d202d170607a830b045a0a846ff826102aa1702481c34715fd0b4607a8025122e06ac49582d11206200e4018b74920706ac0078e25120524ae3bf8d7c922f03d4012892b0e12180430188950f2e1f2c8044895861622547ce8916912b1f6467986a1112924ae0128c6d002631f480480f5045a0a844954c7d804a31b40a8900898db03d4012822d0d8a178c48b4bfd8b623f125d6cc9d00ba032c70945c181de384a2d0c52d05b1089e15c85a1044d0cce29f836106ce0b7c2e083330eb52dd6530892095e3164454a4ae38b3215540cb4a7789be06c244fc2f3189d0ec61198270844f089c1d847298b620d343bd455795e211f2101c2330e5100963a580251bde03d47618203142e283c4e38a031bd640844ac889f11aa155a44fcc6d09ce12644af8909141e02dc27183cd04660a6c13983290ed609fc08b819711b6154c3cf87b906cd080e1018ed88227044c2e242039d86009431a87e30c92281450f859901ea227c46a8b151432065c29f8202913f05e42738963121a0072101c233053609742f182730406059401783471cc50976119825c8aaf1dac1948af2804b009444f8a0f0aae25663208984913f227c012492184662be23edc9650d8900765b387db1012007244fc6350aae1f8e32589868f6b3e6c3aa4025804a1d2e4ce8635133d009601287e31ad500966b580f50a2e3b0c3a589c7140637a424c84e70f6a24e4508889f0f56009446347b585a21ed2012ca110e5a2f44464889900491ed63da89031f7206ae0d5823b01a62562481c0d11e2e200a3dac34b1c4a0d340089028804b02dc507871912be24245c387b50fa6018c2cb822700491d2e761863513923bcc17986950e96231c5b38d38900701cc2d88fc51003107c7a041ab8da206ac7d18601083e1a12168c5af188610743678aa71c7e390429e8d3f203e0b4434040258e3200923f1cdef151241043958ec30aaa1f8c50789c71bd6408455f81f68fc7155431a8dfb032e27223daca11127218fc3c7caab17fd1db669f901e8e530d24381c29b04e51c0611982731a5a09e22f8c7670ec60ca435686a68bc71804668446386921dea154c07301a214dc29e843d17de34fc2c782db01f63adc1548423002e06c2154c41f035a01b208fcba5023e385a0a1c2950a1e1c9a08fc143023d09a639887371455050e08785a50b52050a0f0c635138d050e14a8de10f6a080c55b411f9fbe043c2d389a70b52169402781e1133e37bc2c889970932250c4768f8311aa13b439b80b70fa63fdc27140f594660284087859101ea047c37d86f50e021c0c2318143053e0aa450289eb1d8a28742738d79143e178c1348a0e8bc7234c1b28766855303d4050811f08c6179c50a80a101ea050c24785e282873f7c08fc10f023e267c154902b0b5e16c40a1411f823e0aa424790430bc740f454484e7207e403226ec3651b35123e14f8d7882871e1c14f833f05ce050c772411f821e16444c8899b0e32047c4d387370d6a1d8c46a88d90b9e123c3c6899d195e401a247c99709ce2dd44d2411f821e264438c8997133612642d785b10f0e358402787791a3a1b444d0873b091e047c4cb89a50fa2155446084be891f088c6a642c1852a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2c38746a78d62277219bcc8d142d02be11c8df880f300a401a87b500f20cdc7818dbc80f300d43da80290b4201e47a78f3100ae1a9c77d806d015e3ada353c52b1ea2057420f80110d9a248a169c0d305a60b121e8cbef17120f0602c8bec866f0d1c295407b9a7e163c0d880fd197900d603d80350e1200a42ff85fd00e2034c29e846b08de10e41628301892618c40b68ac50fe500d601a802900f60b3e0b98d38855311bc2358b2c8343068416d4035806a01ec71f82cf0e1e3a34038407b805201ec15487090bf60f441e080d305a73f0416942a9806a32a401a802905520cdc29542a980f600d4014852b06023c4c15485a1895612b40ae42a981a200a479882a90a7a0e6473b430181a23bec03684ad060114ae76c8b49153a18b2180c0290a6e14f421e841f0b1e057407d8eb680f700a403d85fb0bfe17f41e0857309261244169802d00620fcc7794207840e1b7203dc029006a32a403d42e78d621ccc34485e90cc23a245b0407b80f60b3e2568cf680f70574255870f03b20b3c2ba853d00f60c020fac1230219076629a853701a23b641cc8030806b00a401a81f51ea20f440ec82e70b4214ac69c801709262f140b3830308861fcc299c3d5158914ae1e880291c7e398469a848987ae292a1e8c48900510b9e0ec82e707a208e4489802887a30b9c014803503ea3d440ec8d3f1cc239e425580111e623c4c1e9815b0fe60a8c0b5821903090b9e0ec8029006a07d43b68c0e83eb07d43c68afa83b300a416283c105ce076466a83d087830b1401487090bfa17fc2fd8f051de50b9e01482e709560b141e083d196d639821e0c2e7006a043c16280291e0636f4255853300510b9e16280290a6a0b9c1808e771bf23982180c3991e250b9e01a82c5005233240e083011772057601780310c5d043e3c68d0c806b00a40ae80350e1617f42ff807101a63d4416284df0fb100d60ae807700ea00a417383d50faa11a41e0810f1ea20f4400b803509262b121e8ce3f1a6a0f42087c10f0783057401482c519aa2dac03842e782ba00a435385a107823d446e383d7006239dc6fc852b05ae0b745f7813705cd371e1e080291ea201dc03a8dc709563a0469a83a29b8f386403843c18052168403b80750ae61f641e08f3f0e1e08e411d8e771fae0f5c7408dc68b432fac2d0876c8d4f057466a86a69c3300d43f94cd580ee01d42558e810a691a9e014815d058a01c469c81670fe5076616286cb19921a9c038415d805205747a881d909131c242fe85ff1de634d469b8f0e83b305747a8802903b21db42448c0f1e260f4c73b8e6112271c3c0b8852b12261b72607cf511e06006c008800f0a6700c4607448982ba07643b684890a663b841ec45339e2600a2244cf5100523c0c00d801119a907660ae8f510f2e00a474d85330e463c4c1e98e771cc21c3c0b886dd1c3212240ec80cb05aa095c7a24f138c5e18ac10286dc8a6714cc1ec8399095614d2299c08b02ba3a6c3528f510a663b862558b628a6700a473b8e61077a1c3c78986dd0912076470c80cb0a660b542268fc29d373d440148f031992303c0188dbd8d4e1b340074c0f9b7a303a66acb8f07b2303c36686d920a63e2c44d8d231f72155424c872b16d105760148ee102ba17f42ff85fb19aa15cc74d849105a63bcc0188ac499ab00a42fd85ff0bfa1c2416285351cca3bcc018843915890576087815c95331ac44f64087810e28320aecee100520b1454c8cd50e1a12ac73081710dba076470c82d5061a32b40ae41718c5a05c409b8f211b2d3c4e3198c0f026e3c82787c031005a0fca782c2c50a6a3994018802d08720fca2d0c5731b3e1f642ba86c7034a1682770cbf3005137a66f48b1499ab1c3c29a85371dc239da54cca990e1a247c35084170eb63c8c29c4a998e1e335454c86a30eb52fce14d8bf29de717fc2fe886f0c92221203dc6c700f53b861cc80d11db318bc68e862a9ac312ac00b8cc91cc93536237846b0c5534e631684730c5d043e78287d8805300a401285a7021e0d244364d33869a0d2c5ba492b853634ca03cc05b0ace0702014c025005201e208fcd3904c100a6012802917ae047a2edc03707f10f7e2f78662805300a40128143023d0406209844c805304041948025023e143c6f78347068a336c2ed8de10b4a00a41ef904080530d1c1a28de104660ca42f18f71083a00a438484ad1c7e09b478781ad1ac204f21efce211d2a0f7c1df40299ee210743848e3f154e00a43568687077e24ac1efc72b0eca234c57a8bcb1c5a3b641798c94877f287450a863b13190406012811f0a1e336c080803700e601dc012850f1dc22d8c1ef83be8bb7143c3c585690eb20c3c6cf848d020904062878cdb046635347798de10b4a122c3808279019604040bb8bc5064e176c09d8f059e7e2d8a6a6c78b0f6a35342d285a91e663b84007860516c53b3e24585da856708ec1594e918e561d9c1ab8bca8dbf33147dc865120a512260ec8f4d0a6d061e03980770402347416e82d5030e032c7a241d9858a069c0cf8f5500dd047e01281d900f301e408f425d84660a6c12e8b4904e5076601281d91bca0a6c65785d30e4d07660128ba5004a1ed47798def0dbe37c42c48e2120823dfc25584ad1e0a07641948f7d1e31076624485330a560762244c2331e260b720ecc4ab07b6) (ReplayFast.packedGroup 6 0x134c48d856d032208dc0da85af0b62003433ac34f16f906d600a87f1094a352c03b81b504421a9472c466f852a00bc1a482330cde1c7c4b4872907ba2dd2337c4a51c6a133448d8f491ea10f6e252802f077e0f6c55c8727098a14d40448e411c8e1c8c76c877312910f6e0178acb00720f6c2d785b10e461dcc3b78ee502ea32ac77f43dd869e36921edc4a5005e0efc3f88dab0e461dfc352830704420f6c1158f5711be40546a343db86420c7c5f643bf846a37e218fc1b51c850c1e0b6821e805f2a743bf87850fe21294183850d1b6a00bc401900307b609ec6db831f077e2954621841d0a7e0ca433785af0a7a02f41ee466f939e263450a89bb126e26921eec74b07ba26a44e3854f925a25ea1eec2f31d76230446686190f7205f41b1811713610efe2a78440863f0f6c6db83071b6a1294017900308b20564286891b063e0fd400a8c04805f0c1c6da850d153a1dfc3f884a507b60a5401783b507ba3be4268853f077e0b4473d88c70c6a202453143dd86922d8c1198d7d0c090f6e5978306805f1f6c183850d094a00bc48d4307953a1dfc6fb8a4b060d0c7e60887f1094a2a743bf88030642134c48d81910d8a14f433a866f0cf61df40ef834f04410c1e18f84a508b22a743bf88030fe20f6c2d7876f060e0f7480188bf076e220245fc8bf11010f6e54e84a50efe0c7c401872708b21fc45f483db20062fb402b901d1103392c435886f110221a468c88a687b712943938be908b20f6c1158f27155a351a5f4c4a51d42131466443db8fe22a74252877f100600e43c28bed00b6015c24a901d07b62fa46788c0f1b9e09ca678c351069e37f2401c34903560dfc621880290eb17942f786c510e92fb62528f5e92cb259450c431f9bca0a6c18f8acb86922b2a18fca9d0fe21dfc728802f1a76379414d83071c4238dc18f83fb17da2934464889917fe259631f89dc863f129429a853d0ae2238c735901b01a90c1e2d785b1063d00be252822b052a1c3c4b28ab7027600bc1d08b9102d20e5c7ab8cbd202a0c1c29a4cbd8b5e16c40084c9387223a820f2c4a50b5e1b3c20e81e50a7a18047cc4c8f801a00440164c11894a3d746ca8fa0981f1df46078c4308de14f44718d40981f37f468e8d5097df143456b4b05960a17225f6c9db16c319245074a9d8e421c8c2868a4a94ef129426a8ea901560e847f84a639dea26d2525c29b1bc9001e252856f1f561d640038ba109a925a62d78b548fe3244c3c3896900ee16bc3bb8d790e420a8c28687f092d3244c3c3833f19e1244e3c385b1191d21b63668c9290a31b2c7e647a987b23b62311c64913650f463588d5d13b90ec64d583098cae25e216ccd4d07323b62165c16d053618b43178a9d04ed07d639385d30e45060e366868482bb00c4017806f02ba18c42fd86dc80f700a401a807b00ea16c41a680d10e5221445df886d0efe060c11c82d707a20c240fa418381a20d342d8807300ea2ff42b384ab045a14dc1e88d3f05b101ee01a80290c46060c1198349110a0ec400a80d300f60acc16b85af0f522dd43bf882103560a54165488586922daa1d8c03500520ec42d78b750daa01bc0ba85fd0c59188e01a80290f0e0ce44288da50b5e2dd22ebc40112fd05c62ff8239001e389436a81708bab3ee432490528ba31b5403783d314fd01ee01480350a62004c25680d3058a003429e86d3083a103c5b9807a8a630d2c6b944679d9a279a1ebc72d0e822da446689d7137e387c4be43b1830600d401483b10e1217f42fd8031005a01bc0388fb90c922214782849307e6110c24843b182ba08042958d730021080636983d70c55060e01a886d0052169c3c28b551a6500d60148035030617f42ff85fb04020344085852e860305d431842cb87822fbc7ad42018052060c2fd85ff0bfa1c2c100833505323bfc6a380d30acd081e54d8cb6840300d41038d530052060c2fd85ff0bfa00d4100807708ce11d403883011cc5081e01481830bf617fc2fe80350b4a0b2c1ec820184022d241038630840308046cb863100de07f415942019e6a0804159806e859700a401a818307620b2c2d285fb0bfe17f4385850f0e421c9c3c585310c4600c46cb80d3196e07fc033842307f2317c1e0453187ee0fbc0168323196d14be039806d0476159a12bc53108263cea0c1c257006a00a45b1870d0a5e060c2e8807302160b7478b81370dba18b22e8c00f034e14ac16e45cd8e8a1a54716456794ee0b721d8c5d10baa1c82165c5cd12d1095e01a802900f311c423a862a806b00a403c85fb0bfe17f4384803505a601bc03686dd1b2d00d601a87b5005201e42ff85fd0e1201c40698f51058a14f4237846b0c6209b439185d70e4d090e79f856a80f3090c01482cf00f1090e03c8e3f16c50766446861504861f4a0c3c3d91655060e01485a116c501e601a802900f2076400b81830f223c4c390850f07b1060e0ec823900f200a40c181871c4e01cc06886dd05b604dc3164187847204c4099862d040e0b520c1c029006a076400b80791e260f64287872700261ed40c18c9d0612095c62f8567091a389c7118b8307f1060e00b8f1307b2004c0c183b11c4e01cc68741838472059c31686dd03f630441038183030d076603c80290b423c4c169803103b20e647a0853d00e614ac01a80290ad6067c2d08a6300e6)) (q (ReplayFast.packedGroup 6 0x28cc0da802f094a14c45bf8eaf0da614f47ac82d28ca7194c2b78e210a7e00bc497866710fe0a1c52d88b115ea1d0439686471421199e329856f0e39194e252819f0a6e032c29a82c5005e194c7328b831d5e0ff623583fc83d707ac33349299ed22eac3548b4d123522fe36a816b0c5a1c2c3bc89750f35067e017819f14262e2c325898b14661b540178b8b02d61496316870b04d70d3c13c419f8b6216bc2db802f033e1b54519419f8b6216bc2db826b033e149c252852504623eb2292c02f036a24b40cf826b005e14940da84a51466095c45f8e7d0e1d09ae0cf856f0b5e14fc2d8802f1252004c00a800d04d624bc71b8e21126f1c7443f8741118e2cd456749298b6216bc2db802f125124b61da806f1466204612b8810925328cc12b8612917f095c0d3419f8b6216bc0cf85b78c8e3ee20cfc5b10b5e06d4017819f0b6e08c47b280a707723774064805d117e246e7b4865d1b1d22fe1a78a450f3636322dbc02f033e28cc0da84a50ba2095c2db46fb82d617442ff862c86330d3c6e541a787a60e8a0cfc19f005e069c49786fb1bba024c3a6802f06320d3c1398dcb05491bee017892f002a16bc25288f71d52108c21f86fb0e9b38dc38e887f050e1d3458c487f8c8e26723a6caf51c660ba472246fb863218ce5cd875a834f067c0da802f094a069c1da8ef900de13441f583fd9ba628ca0d3c5af036a069c0cf802f094a23dc7548a7708460e641fe8a32834f01641dc8652833f16c42d78b750b6216bc1a581a7045a18cc64e86fb05aa067c5d64633805e12940da822d07723d94519870f04af17f42ff806e834f00bc51981a7069616c42d781b5005e1de43cd82570c66108c18189288c671e6c02d887f1c4e01bc11d80d3056607fc0fe8b9c84af12941da83d30bfa18cc1d181fd04ad069e0d3834b036a33cc3ad8d9f061a0c3c1dc874d04760acc0fe8278834f0d2c01784a50d4a2eac45f822d195a2c440d380d300de1c3c2fe8a32917f0d2c2d885af036a22fc48d84231b3e24a665b86fb00dd246e25283b9087e299c29d48bf802a0ed43a68a67150922f60688b749143267c4da8eb9141d194e05588f6843b15bc3518f1e836b00bc10e863d036a194a440c1ab16e920764e482e30d160a3446148038c7a2862400c9a31ca6396a10ec1b504390b36252856f0a6a14dc06582cd152a0d246568eaf14cd1ea631e8652859b0b34450875a8f071e0c7ff46fb8472003c0d38e2505a919ee67e88c68ca7194c4ed4665805e28ca30dcbab187101ae4718c6f1fce01aa18cc7830631133e30d8758843b277c31f8a1a83d71bec33241b5894a07ac0da85650b4e07b452a8cc9177e041c1ec8b49075d06d60f581b5094a08745df8e711d422efc7df84918d921ddc5df85fb005e36542b78fd10c9a1e6c1a18d12843b07ac36485fb036a00bc2d8804d092219ea0f5c1eb036a129410e856503da14d455c8fbf0efa1b4c7d780cf0fe61dd440e87a8843b07ac25284cf0ada08746498cb50c5e05b43f9421d899e15bc0da856d0ae207ac252821d0da61b54585880106861fcc4018ff30bfa20761cc8a40900714f406787750f520e8c3148252900300bc3cd8b8c8fe3194c4ec421d899e15bc0f5821c8fb71df41a7816d1b2e11ac318421d8efa00bc10e47a98eea290c03647758bfa17fc036471d8c8e2852326c6d51ae61ddc1a0879a899f12940f58535157200bc65d4491894a17f416c8a7f1d520e4426741eb8b5e1fcc0f583bb8daa05ac31683bb0c6107ae2d885af005e2e2c0f59052891316bc2d88d1287df17f4244801084d70d2c7de806e836b06d413542018bfa0802135c531152a0d2411986d31ede2dd20f5c64d1f7107963248a12836b16c42d78b750daa05d40f5862c805f06d401784a5165e07942fd86c904d62a420f2c02f036a2cbc0f283ef0da63664136877c87df07940da802f094a14343908785165e12441da8d4b07de033c6d5800c87df143425283bf07dd07960da802f094a1434390877f03ca1e1459787f10b5e16c43b78d9709220ed438e806f0bfe37e409cc1390c591c7628684a5165e124477c84d10a7e0e942c8827b0d8a36d405c85e5184e388438e89168e53192c50a471d9cf6231c466888d0f721c741718729042e0da4325811714051ca64c18977022e13cc494471d9366350c30a44918a1a1294266856d092236dc1fc41e5836a143401787210f0a129405781e50e3a0b4c1f8c6d315290b4e25282d307df0fbc1da802d006211021f7c4a5099a15b41f8849107a60fba38ec1e5094a00bc05781b50a1a1c842d785b10ee61dbc6cb85d10476034c7a48ddd0999079601784a515221b242fd837f035608ec0f28925197a200233dc5af0b621ea208ac11506c519be3be81071a9614f41edc39914fd0eee2fe83d8862b17f438741eb8c6217f440e41b5805e12941df81b50bf61b2454886c516c6249420f81eb117a34ac6ca877f076e3ea20dac3db005e12940da8ab9062a19bc2d785b11c8e0eec02c856d0e3a3c1c74c871f07b90eee1dd8cb5197a1b541fe466f99263a842fe87750e1d0c5655c84a5005e0efc5b185fd196a3a842b685af0b6232dc0378b74836b0a5414d802f0cde06d438f896907ba0c542d886de862b00bc1ee8969094a2fb43bd805b00ae0c520dac4a5005e0efc0ac8e35099a) (q (ReplayFast.packedGroup 6 0x5c43128911142226847fa80e1028a08940df8f8704220b0a312c44f14b622ec3dc88af11622b6424c8b0d10fe02043898f871f2608442fa85f7149105c650381711335188e32389b282e326c4501849902e1186e00e81ab152a0d2411986d316ea03445b5856682cf17fc0b38d388b5f165c0f2c1e513bd165e32387f08857188c4d5416b944e288439689ef141225ac0b58de719721a2c2cb88c902c62264424842b17fd0ebe3688fe4860318f44e441ab805e06ac07a807300ee00741808d1d06330d2c5b6430186961df2142c4391bad06ae6d5801d805e16442d785b1003a1b6465e8a61001a3e2c007802d093200c427381ab005201ec1d78451110e1cec7dc83011a463dcc25f8d5d0f56232c82983a50b9e0a12180c5b10b5e00740d58fb90602345c564864b19890c060d5877f0b5e16c400e800f197a0034018802f005229841d7807b06aa2adc2448a61156e013c7c586d90b2240b2142cc6107e506ae00e8b8b0b5e16c42db404d8c7a287200ec01d035600bc02680f4843317ec436404d803a17ec3688612803b00bc00e804d00521e1c640416b9442289c39689ef141228bc6f3868b197218fc46388c9016e226442e8bff0c6a0f34555404d94660074026864f19060d0445f404d8c3600bc00e86d5145e0d041808c0b04f60c6443f8285185608640b5804c86031c4c36a8591115e010442e83c30601186e01789ef0ba3191c4f44571976a149e32a897e898b0a0433d88b6803b007401784c5005114963bf87ca898b1b541dd43eb89ce26c21ddc1750a490ace14a822b1041007600e8a3284d708ac135401d8566007218cc6550c8e26141a78dba856708ac33a401d94660eec00e8a130daa192c4c586fb046e0c6200ec01d005e1b5443f87130c8e19544f48a11140626cc4e389850f5e12640b588af14e63e4a0b8c5e91f25007636a83bb005e28bc2c8834b0ef21e6c1f581711442282449e8a130d1200bc4f789cd134625ac48a834b0daa0f844c586fb02d6034c11d82b3196e07fc0c781cb07f60b7c026827b003a045c413887b112e17241b486eb03d505c61a586d5077600bc51785b10b5e164443f81710ba20acc0fe863107861c4c3238a3d13d2271c45987ae89131d6430d875487d71f642938a84877728cc2d783bb0fe5082641589e6836b0d443be419f82ca09e20c2ca5b1ada2b3c31b899c82df05b46cc41398cce14f206ac1b10cb5023e1a7816f046a09e2026c18511520822017c19f094a01342d385650a6a105c01781ed1992023c6bd80d51c562efc51940d59c2a0d247b5408f809a169c252819f0aca07b429a8417199206446bd404d805e12240cf813901aa00bc51985af0b62003436881b5094a17ec548804d011e0fac26844919406261471488b5138d0fae1f5862a827300bc09c84899466067c2528491177e17ec52a8e2b0a5504e601781b5033e03541da8a330bf61b2424488111249035606a819f027200bc2488a3281ab04e40cf84a514aa332429b84c51eae3d9406a88bd1f5e2fe403640d580e606ac06a44c590c604e60cf85af0b6204e42628cbd14c2003c0068031075e1992262c19f0da201342fd8664859b0a1c42c413982721992129ca1d133e21644da4139833e17ec364848904a6067c36485fb094a23dc5488ea9011e107c09c806e84a716c42d78881033f06d4252819f0aca169c28481ed0a6a094c5c1807509163b242ec4253833e3d2c0da419f805e13140cf82cd04a628cc0da83b90c9a00bc2528fcf04563abc38785350ae21892326cef9094a15bc29b85351d2e24a2262c253059a067c2528f57098a08ac38786650c4b00bc7e784a50c9a1b4c2fe86251a9609e40838e98898b094c166819f094a15bc29b8fed07fa12942b78f651fda1dd458b4253833e06d401784a504a60ed42628a130ca618d43258a330c9a3f3c68886d3197e39bc6e782788ca700bc16684c51372288439d89a31412094c0cf84a50ade14dc3c18535017a273475782e11b0e2002262c02f098a0b34497874c898b094c166819f094a15bc29b87830a6a2e0c824807500ae03544718253094a067c2b785351d5e06d41668ef902fe0fac2728537017a1e0c01786311d6a0ca40b6828b14b6391445888bb10261ee4262873b13963cac4c444c5984e393c795897684a700bc519802f0ca6284c262856f0c96262c0cf86170c9a3f3c68886d3197e0d443bd82530f35199e23583991a95194e332819f094a194c29e802f098a15bc2b6892d0cce40d47e7492d802e108c7f9846b1ba5199e0cf84a50ca614f421c84c50ada06d47bb85fd07a61c3c6e28ac48ca713142b782cd1c6e388429f84a50ca6023426984e5126d194e262852d036a067c16684a51a821dd438781a71b9d13160cf886287fb3f54083877c85a70164209806d01a90b3601782d31442284c0cf82cd0ccd0b4e0cf802f098a0ff416981b507720ed401784a50a6a108c2378b7e87fb06d426283b9076a067c01784a50ade14d4732842308de0ff2298c34b1f1d1316017819f098a28cc116802f094a14c438785ff0bfa194c5bf8bfd0da616da329c4a50ade33cc29a8f65087e3dda262c19f005e194c5108a13098a199e519802f144e12942988b7f0d5a1b4c65f80d10a6e14f429f83fb097e2a7c55044c5894a15bc29b8a670a6a3abc54a42d3898a) (ReplayFast.packedGroup 6 0x1e244e084eb0e7e38dc34580cf118508160268187051a13e40d5c68b0e7e38dc46182e30c45061e0d58187100506fe34d88e6830f06ac0c3802f09d628da0c3c1ab003a1e24180818704f62b2a0c3c04d0d1600bc00e8187089e06ac51b872d0b4e145c52d8ccf118622c416f82f705e62b6457a87c10dde12fc29f855d19aa35d40df86ad0ee20b540c7838c837f00742d38a948357061c00e85a707e1061e00e80f50b4e061c36d81bf16e9061e27c80f5009a2dd439f801d0b4e0d347a8877501a21e241198a8116c60b742b382df048604dc7b08d030782388413d8dbb11861cb4508864b1311059e068801d0b4e2f4c25f82df0a7e0c5c3868536809b059c0c3804d003a169c4b48fb30eed061e00e85a7030e3fac0d580f516ea06d600e85a70ef615a4075846f1c120b1c58f4187835600742b480f50b4e25a40c3800d163e31bc29c8a9b171106ae00e85a70ef615a40838e1d15363d820c3c96901ea25620b3c01d0f021c7207ac01d0b4e03d41a7877a81eb00bc00e87810f12059c0c381ab01ea02844d140f5805e0134401868b0c7a27ac27580f4835700742d38fe5040a09aa0c3c01d0b4e3f94102831882cf00742d38daa819f188c171817080c716c45c6401d805e018c03d81ab003a00a40678291027317ec5df80e106a210745f58fc710a1033e09c801d171a018c017802902ce1dc4067870916d61682067c1670ee2033c1488063027200bc014801d1a6a34dc03a8187036a35646a541b587a62b8456241879b9e37141e98ac482cf04e400e81b4819f018c09c8075005e00a406784ab095a061c03640cf82ce1dc406742cd87320f62067c02f0522007469a80630272244c03a807b005206ac16680cf1a9614f429b8413102a163a067c6a5019e031c57f8b6b0eea0c8403683a305a6017418f82cf94a22b82166c063005e00a4314890b04ed059e031813900ea00bc014801d02ce1c242558d5a82cf01d4017866f005104e609c82cd00c600bc03d8029035600745aa8011001e0bb4384852a82730b341488063005e00a40d5801d0ee204e43ea8d970e1205bc69a8d370a6504e6017806303560b343b8802902721c2425584ad1a260b3c0384139805e018c0d582cd0f0e1dc41488029003a34d41f781390a7e14d40b382a91c3504e601782eb005e018c01481ab0522007469a83ef1a6e01ec16687870ee204e4596816705da39cc23b8071081e14b46af858e85db00346a582ed1a81059e352802f00f614dc29a8e1505da01c420780c900ba059c7268321063d059e017816700510c7e110831e85db00341698422827300bc031807b052238dc5c782ed005206ac00e8d3507de0b343c3832907b204e42358e731c2a350429a80131a7e362c48783e705360f5c7978fc913390f9e031802f005209d431386c487af2e3c710829b1e523cbc24c83d685db38344d989bb16d226aa166c063005e01ec01481ab003a1df43698aa905990a4600e80630efe1dec1a8829085d727a432489d285230a440178063005200743bf8b5500f606ac166c00d14c2003c64785d5050a18bc3848d40852300bc031801d0efe1dec0148b7306a22aa2129c0d11a9506be7fa89b682d734fc80f81ae81eb35b4129408185d6210c17640639466018c07a86cf010210742fd8fd10d0a084c31640f580c600740d58a3301c32efc36485fb06a2344a040c06303560074040834918863c0c5ba408180c606ac00e83490466310c5ef891f16ea1f6420b80d10a71018e01780e1010203d450489ef144e155403189b9148a3f244d1406381ea038401785170522382c50d8a27144227bc5048de702d632e403188c9113218d42db4291803a020419c81ab0efa1dec36982cc81eb020401780e10356007407a833f0efa1b6c23984690c7a28bc51b8499143a3c441d28d630f5103d607081ab010200743eb8fcf0da60b3414880f507ce29142aa8e7b118e195420d8bc912ed106e0b6870687cf06ac00e87d7059a0cfc0f389b11f0a266c17483e6859b12cc5ba429181ea0074040802f01c228bc0d5851714160cfc3eb8fcf0da6348c2598e3713760b344d28291045636ec1388513006e18a42208f2c859b288c48c896f050e089452d88e5116217d42fb8ad910260b346518553083512ce19f823301a20c5c2b381731739106e3ce87a50f7e1f940c982e518f50b3652d84b3116103d6040802f01c228bc4f889ed067e03d44cb8dbb0a4d03d6017868b0ae20b344d6408181c200740178081083603d22dbc72d0c7e1a2c3c744e186a237240068d4684030804739869682cf1df41a881670fb63902161cb5505861dea20dc3490f361dea18bc0d1069a0b5a161c3510db103860708a32837f0d343be40e1803a1ec4040c61b005e28bc04080e11441027617082250e760cac0ca809d0d25038650981bf01c2268a0dfc9b9139a00bc4f781ab003a192c4c5827f139a0b84504822508361cec4b58915037e32fc1a8877d0d5a2e7c08b82b7150e0cac405880d1132173c552819309c23ec20dfc16f0c92277a040c08102e3191c4e34081851a00bc30d8a2f035602042db86230ba2191c1a88a5b11622cec0df8171133906fe11282e1062d05c66dd8b78810300bc30d801d0da61df419486230ba20204070cb5316f102065178a5b11761ee4040844f11622cec56c88af0e26)))) (q (q (ReplayFast.packedGroup 6 0xbfc2e1847906e2214c15d882d081b1c5c4744371896a12dc1d2809904c2317c38f83f885ff126c2a0822d056b21ec5b38d09096d0abe2a0821d8a460bfc5a341c190aa0e6c31741af8d2a2f0a0aec1170a0a172a027c59508f500b624f859f0a42138c1c4840c80231b1c3ad400f8a82126c56f400d8022003c006886f0032191c65f4019809e07040d7889b005a3e2c00c878b1a461c5c0ae8d17001e00340088a61198a008410b827d10d21cac1198279056a0ca43b28aed129500660d7889b0e2e057468b802d1f16003c006801114c2070466282b500321824434823304f20ca41ac87650ed6219c39585910f6a229200cc27d042e235446d8b670f721e4c434823304f20ca44a58361114a0b7c3ac8f470a7e1f1400c41c1835e057414d841a835f00b47c58785035e143c65786de809f04d402741af805a3e2c3c28011001e00340d7837110d506be008800f001a192c437415d82ba00b45758f8a8063127c018415d94c2116c008800f001a226c0ae800f002200340168f8b0a16006424c850f20a6103c68d8029055e00c639a859f0f9d00b60078011001a00c401685bd01d6128c82981af088207048058d16838306bc00e82af001e004400684a320a6143400c85410b26127c5308951096506be007800d0022226c0ae8d1b0d6a16f4075889b001a003c00884a320a605740d787170b321d8c46a8b67097506be008800f001a1cac39a87330e6e229443381af10d200a4252856f043a070225dca61156e013c2de800f00220034018802d0882143400c80291da20aba259cab7009d128e007800d0022192443744a196ce3b4222dc299067e09da20dc011001e00346a382331cad103e20784f720a5103e20d84e5001e00440068031005a103c220878502ba3782207c40f1576106a207c00f002200342074451998615e40ee88ee889f15e4268441b89f232fa207c4ed00310fc65638d8887df015c0d28d8087cf12842fa884c87bf15dc5de43d993e6155451543d78a8216544a843a38e6a116c3b140f78bb2178407b811c871b255c00e897286f7142c60d432180ae162a18fcfef13950c664e38b6f1ce90c5e2ff877504ae01c46cb42f79c3a2bfa176cc1514550bae116870f1bf217f445342d38b322c9c560885c8587167c42e42919db60074135428f969612e44f083ab142909ae24c8bb284370b8c3a3420f89be34c416b42058e661cd44fd41a184720682100ceb300b902165b389f307c200bc0428edb0cbd044e2a3811283cb28144fa84a30b3a28320dac9e913ee150450141ab88fe27fc505854113e1061e17988ac80d301a46d641678132234209ccd4d084503d60c581890436056a076c9f113fe150425e40eb8b6a00742dc40e18896161a067c20f06562a4a050c7970e45021628089f28103336c6da850f005227cc5068b25140101364d389bd0f4e27441708225005227cc1bd8b3b104a274413f8117167e0da4194821704ee05b44c74049845a098465080a903b60172017c9f32022285a00ec02f003a169c760402f946600bc024804d003a1b3c07585a700ee04e2024c01d005e169c0248a3280c72cd4042404d883a1b3c00e85a7154e38fc7a7853d1eea3e62024cbbf069e0382017c04d1442018c04080cf144e1a2c396802f12d2286c22789ef12d6245400e85a70a2e382c24c8fd308c627343bb89b90142012466680ed1346088c46388c90a7e15ac5b388990c7e19045ff898b0c6a0a4c0aa8aab0976098a067c969003a169c0da8fea810301340408a3480931abc2f784990e5a1a2c227801d0b7a17e43e98d45113a225c463855f0aba18fc1ef8bd3199a061c02482f51c7e1bc43df81250fee06e2040c04d144200743c08a270d161e244e680630b4e1b4c3be8329069226e41718ccd119a1ee4040816f03c902064c582171ec5018e02680f5197e018c026801d0f0203d42d380810db63eea040c04d003a1e244e68781144e2884345802f010226e466688c710120b8c4f780f5197e033c4c5864b009a284a067c3511b763f8c4d14081805e01344f78499144200743c08a270e5a1a2c07a8cbf0b4e03441a6816711922264040877d0dea1ab46e886628103013400e8781144e03d465f8a2102ce232444c88c70b4e0d34068872d0efa1ab450985e917621f4c0c7822305b901360268081035625a4401404d803a169c7e980cf010206ac4b4804d0e7e38dc017863d040103b6234846f00ea00742d38e0901da177a100c9eb136a13ac40e41ab810203d40d58063035d06ae07a8081035600742d38fd300c6345a0d5c04d0e7e033c71b8081005e03d400e85a70356018c22886d9002229840078d1b05da21d4386827504f62394112804f0526190c66241ab81ea013404080cf040200742d3877b09d6018c6e48e1b03560bb413d870d09c1080600e85a7005e0b0a067c081019d061e396801d0b4e3d4a067c01d0b4e118a040c04d030e033c0408802835f0044006800f110d020600e87891b6626dc488801d0f12272c4b3802f13da13ac5c9873f1c6e145c60588c3199e22c457a8b3b1026335c0408b330fee06bc5a98fd8835f2e4c4db873f1c6e06bc6b88f97044a3dea067c01d0f12081418080f5009a061c10280cf04f600743c4826b1a2e1954100897a84d70d441358287132509ae6dd8243851e25ea067c02f003a) (ReplayFast.packedGroup 6 0x2152176ca2b141a28041768bc304a328e442d424d80a2093412882f1101d11ce0098b2b18fe11cc36e45b78f161d522dac29b0e461c9c2d8c50f0f2d169e384867f08de1a0a2d0c2f315a5163e1a28a2c87ff0a545d380491c9a06f41ff437780ea01dc1a9404d809a36d44f9404d853612c42c787eb141a013425882910b1e1fac61183770f4e27422c7cb5320810dde25883550b1e00a43f58a01141a150425883768b1f12c4391878b141a2d4c74385411402013601a804c8b0b294434b45238a46279a182c9d90c6a276a10ec9db043a283a0f2c07b0b0a32bc3a8877f060a012429f8c2304d60f8c74385a703ca27044f389e518aa045c2d041e59846163c2d8871704661f1442982bb15c207922d8c5b11ff223522d8c7170fd20d64194895117e632422d3c3e304d6266c4cc8993022e1c5c2d0c5c5046621e443b884b057623a22cec9bf12a2265211cc239095e37e22c7c999138625444fa43779402126c743415d89060572182c07b0b0a0c143fa878d08960cd41bb430386061e3469340a5814a01b20bdc233066a063c4678a1d0eba19643448733054e0d544b182d505be2f2c46082bb1bde302479c85a303d205ea2bfccc9058a01b22bbcdf1175115c60d68f948ad701e476c455f8e1a2ba22a9c741145514b643e86f08a4f16544f345239e7a170a289c6cb0d9a0032270c62b1fae3c4a261c62d1a721b7225fc4ad095601b214ec70b045e08c473042018f1a1fba037c64713ed01b6036806e80e30a7460b8311040101be038806f001912ce28a84d6818f031c29d43bb916e2e0444f416f86322d641dd87f318fe1f5411b816f06a209cc57f82990ef2309c00e87850efe245c25d81e30a8a13cc25944bb93ee192c4c044b38b261cbc5b7845b835e38b43a2431987761c2c2fe831702de2b8422d83bb0bfa0c5c0b785fb0e1600743f98d9907aa12cc19f834904da2cbc3938723006e139428787730efe0a140d58e2108ee11e418c864b130626344bf8981178628e4592431994062854106831889671df43bc849d99c61c9c6db8c1e88b70eec2fe831702de1c2c0068dd50b7e0d440b686270ef209cc3f9871f1b6e11020b7c5af16f205b40b785bf001910f63c48c80885f3aa46f1853a88371cdc39e840f93a200744e143818f4212741c084b887370d3c1a8816f00190dae41688c0804f1c6401342b59b2a3ea2157c76303e21d9a116c00d0b5634a20e5c4f914b5057e14d898882670d4400640fb8eb215fc54140a3847a271c4e0814b09322c043db408194ae130c6d34049861608b4024813303960ca421780fb039a0124009877f0f1608b418582af013203bc04880a305b60dac15a805d0d8e33cc21e84430e1e179433b8080826b1ad417540818c2e308c2d98def07c609ac4818ab7200604d40af8ad708ee14441e1808109c6219444886e70c410dae116830b05b6384c02b82b580b607442c38cf2855f07340248013085e1e2c116830b121e016c02b8587123503ee217878b0efe07346118049045a0c2c15781cb065203ec5068a01093e045c279813313e6150415a85c4839b012400a8013085e1dfc01a84a509460b1465b8f65112a019a0e5c049002608b41858b11011a39a448740fb984603ec1168133814e341a08fc49f0a3d03ee1f180fb140628145a98c6c81f708b407d89f9052a2d4c08f825e81f70d6446c88db0b9e1ee407d89eb17f62d4c4bf40fb8a820daa024c42f0efe1e2c116830b01f633cc024807b052a097c1308099015a03bc02c8bab05b61874338866d035a19cc67a832908360d1c12e8b6307360f8c55b85b308ee05b423c84950102287c4fc89eb02662812040cc23039627cc5068a0101021504632413382660d620e5c6b50c6a0bac4f48a0313ee04ce46c85cf164901260e680fb19e608b4185845b009204cc0e5805d0d5202a40d6890e839711242228e35081e176a099ccf302661aa42248e35081e1fca099c6c70d4202a46754049885e1e340e5822d06161c7c286825f009200e40998cf50d4206c40fe818a88b710bc15780fb19e61dfc3c6878b045a0c2c65682db0652041c14a8261009231cc350843f0892129429a8e350b2238c42dc84e50a1a3cd4238893b1a8e29fc6fa86fd10ee10361ad8635169d0d6e502835b13b5073607d8cf30616016c20640fb885e1dfc116830b0946315c07d8a57039a0a5412f40fb999604cc0e680fb015a243a217c30b0eb210bc22d801d094715bc01a442f86161d5c3ac844b045a004c07d8a8300ba10bc0468d9081f7015c07d890e88b70c2c3ab8759089608b462b81d114ae017466580fb0266243a20dc07100de01b400c4371890630f2175c76b0de61da2157c78d0efe27443c589c506160abc17589c306e214fc679840f052a08b4185825f04c2237c67a80a91b4632b2207c22d06160a847008eb304c2012405380a90d4210bc06b8073020e06c465642eb86161e343c589c50efe2744157822d0ade1294679840f0542098402480a708920bac266850d1ca1103e185878d0f1627143bf89d1055e1294207871f0a1a237c1758e50881f15bc679830b1c6a1124206c29500910dc6185878d0f1627143bf89d1055e165424f83710a460bfc4df4371845a21e443b884b0576103217fc295165d0abe4e3822d00f627044e1854109fe165424d82af137e)) (q (ReplayFast.packedGroup 6 0x3972081cb0f0069032601a8cdd05be007404580071c42031454480c90e86230415d8e211bde040c07a8a1682071d0c46082bb1dd603d62cc85768193001c04580ad942a001c6a4408b806a001c00e8cdb0a1a142c01c808b0f960a843cb80ab903e0dbc6dd409382da16fc07a408b806a01e666d850d007201e2035c29b049e01ac40f4079853605b4127881f0b7e01ae0e9815a808b1c5c6ab4035806a00a411b8ae0806b00a4056801d05962d6403a80730db900be2878038800f001c02287d9005e0c6c01a8155054237fc133823118a100d601b8007008a1f64017831b00d601e42b48029003a00d4115870f1c9a02e40de8ab701de144431382850a7900be03c80450ad214fc0038029012600bc045822315c100be00e8cdb13e62744506804d13c6269c01784e506b9022e049817900f201142b4801d000e00d43ef80c9011626dc4a389ad136223c44c884ff0c9237a2045c0c9012601e40228569003a001c01a8029018a02ac56e87170932022c46988db167621343dc83c502921882064c00700f201142b4801d006a1f7c29f80c5139627044e289930bd2194c24c8d2e81570ca4196829b175e20fc6e2894c812701e40228569003a001c01a87df0a7e19c478686f70df217e203cc0450ae615a43ec87e10f1a206c0eb829906fa0dd40818c5880d71c3425584ad1996054c0364045800e01ac561804500f1022e49a8ea4808b0054009801d006a007457f8ab71cce011203cc0ab0f162b0c03584ad002a001c014801d006a04e429d80890a6a024c064810f077a022c075851119b601e2087c01d021e03ac5cc849c82732b0c055878b003a001c01a806b002a00a4191843902723fcc211846b00f205fe0b6863080f33c342998078827310fc31940ab8eaa1d640ee806b095a29e456180070052007401a8489208e1aa43e58089089211140558007003a2b0c01a84890f961fca055c53302c216e2035cac3000e00a4035801d006a02ac244878b02722eac3ad80f10a7214ec2558e3100da2e645b54139803a001c01a80ab09121e2c01480ad00d63bc4387810f095601b45b58e1d06a502b62fe85ff00d902ae03580070052007401a81cd015a3bc4055813902fd073602c8bab1ed102ae03580070052007401a8ef1015605fe03684ab062902ae035801d000e00d477880ad006e00a46fc8da700ba02ac3ac875b04c2099422484450e3e04c41fc85be8117022c60380751dcd043e00e80731c623b9a055c0ab0e9e2c1a055c007003a16dc1ff406b800e00a400e803501561d6c3f0806b00b2104c5cd80ad00da0a740878139854228fa087c01d000e00a403580ab0b6e1d6c01a87e107fe2e6a055c0070052007421f806a80f31c5c20c406b80d60f6c18b813880d711bc36e8ff300e6095c16c40078ade1294003806b11f63aa4087875b087e05fc0c88079015505fe03580070ade043c3ad84a511f63aa421f86a903b62c0a087c06b0ade129400388fb1d522e143c6874f021e3d947b4825508261c3c036813b156d043e2b784a51d5206440558b9b00f31f247db406b800e3be40bf850d0ade37742528ab9011214d4035856f094a001c77c817f0a1a2ae429a8b850f160224075878d003a0ddc38f894900f1001e2b781cd000e1e2c102810f015623ea087c56f021e081c003878b040a12944e386350c9227244df80af076a01b2103c0070f1607342b7820711f602ac102c56f00260812055c0ab17423f9a103c0070476143427282070f1615bc08784a5003a03146ee80d301a22ae429a85911c6203ac79a84710722302446c85cf08190e460578a7f00d908ee2b781cd0721081e0e6856f094a3e7c00e80070f1615bc252850d13c618fc50f80af040d0316062801d1c7a01ec1c9850d047625943998df48727031400e8df11c7a128c024807b072312947cf430393961ccc4e842c593421ccc4d3423b818a007471e807b094a37c405780070f16128c103c20500da17f4387820707220e4c6b080890ad5081e03685fd094a007447d84e1073210ba102c4a5003a034c11d82c50f9238c42dc8d690acd001e00e84a300f61d646cf8207000d03162f7866d089619dc0628bf309750316102866d0efe1ce4062814b82f2057c39140c58bde19b402487391342081418189cb04fe1dfc22584630cee36942d580c50dfe2624508814b1e52003c390850d13d919de2f78349040919b6601866d1445112e10285ef06731dfc33a43038efe34343fa833908960c0a33ac2330692118c3bc84751faa3632102c205144a1ce4500436b86d6147a339c70d15c119c6338828318ed19c64c9828912ed19be4998eee8cdb1ce44ff4667938229f44e2466593f228146e6899e8cbf195c4bd4655880e3672329c71713a1193e2fd800b0d922d9408580eb181a11c4596464d8a0a26c2321c719133d16b63ab8b9b0b59149e29389e48c7b27e424d89ea8c5f127c500462592fa1bb44c340a3932625ec4d482250145025e04b806c8c43321c4ce461b8ef2042c3bb45f98bf21c5c50645f998aa1c5c68f89a68bdf36c44db873d13f517962cf89f88bc31e1c67745df865a2b6c027447d88fa170a070c75901c21d5a2edcb370b3200744d345d9822e26fa2d6c75518761d5a2c3c01d0f02161a2d5c5ab0b59175623a80ea8b971e1439045ad8b5a00322dfc0170bfe) (q (ReplayFast.packedGroup 6 0xa6c81244ad8b3e1d742a08197052a3062255c6b113f512a64e586af1391128e81c89ea893b0d6c3578c468917283c3578a108913270c2a289ce88d73e0450f433f867e1e1c3bc4455943a1abc511423184623932224c2330bc61122225d023143911262528b6308b215fc06981db0a761f240068e6716ad10e604c843785be0ff21dfc29b0ce60efc3918797015601aa217c70d0999105620487a0881f064410743ff8b26166420743fd8456341a04ac095111103de24580f686971de43bb834b0b550d466e1861b1f6a00320abc3510b95024638788d10abe02440ab8ca486a30ff41ff8785069e0d442d58b5500190ffe1ff83fd8f0a143c1fe43ff8f0a0f621feccaf1bc90f666d283d887f303041f58c2f0e2e00821f5c75d0d1e3c021eec75d1326194c01043938bf62d8c06b8a59055232a45b5435d8aa22f6a19ec47108d614d219dc71717a907262788b2315a9059e19481c682c308dc34b410186760cf400640c18202059c4dd83f91a7a1d0446585cf06ba26bc06089b103920f74634872707fe26a2060c3eb02ce26ec08083f91a7a1d044638809018226b428781610f22336c05c89a9082a26421aec3eb02ce26ec08083f91a7a1d0446380c1135a00740e4850f02c21e4466d80b9085e26a20e4c9bd07d6059c4dd810107f234f43a088cb0b9e231c4d68ce71361059e70b80c107d626b408087eb1362059c4d7801d000e07241c989bd13520d74548822b1681059e0b383dd93660a6c784416793620fac4d6849b0a2e1c8c3d3877f1352308c70b83eb135a040427f811712a217144c8887b04560a5458d8b6715c2059c25b40c1818226f44d583eb135a04041ee89b10b32163443d8b67172e0eac4d943dd87fa03ec1f589ad135613a470681010f1626ec5b489b28183385c060878507b9030600e89af13560fac4d689b1086e03044dd443787d61dfc61a442b95c2050c11a822b007201aa060c59301810fae7858db50855095e2fd8256846308ac1df870f0bfa01b2080c101135a08c42858cdb1e150ec65fc806c84630ec411889bc876326c408089ad003a26bc2a289bb0efe2aec1fe42319e1608c44d48101135a385c184c2a315f62cbc049c0390156024a118c101135a08c44d583091b6a25e2184c179165e0a5438b8f1a846326c424183e106aa385c01c8231022e0c242cc85c910ee0a6c15d8307162a08644db41018a7e12c408085bd0a823b7c4d7842b072700744de8e17000e1c5c2cc85bd07d607244d4814312f20e4c25f8b2b16d60f0c194885d10be2fea1c9c5fb04ae0f4c664841f14fe141c2ea4143846e2b82080c9b10202050c70b89b102020ec415087cb0f1600e44dd8d550a9626bc03884bf023317ec58b4101936204045d289a8820310dc07d810113761e2c1fe4101932209fc01c89ab09d2126447889470a9615744d7801d137a1c5c08088c701ca0e4c08c8e38872700744de869f136504064c88e17101210bc0808392886f10dc5eb89a8886f143c61689bb0a9626bc00e89bd0e2e15744c880fb11e2251c13f8cdb085e231c46a80e505f238e4219c5a3164110be4c88809082b350c1c9440d89fe12f2060c4fb0a82163443d887916ce2bd442580c0821f1dfc5834069821e01a464b43ff89ca33ea1eec3dd0b562d545f2877a87fb26ac3918657053625e207dc3f901f60f6e1ed85ee87f326ec103801d126503ee2be89b30dfe26a411689bd184a188c4dc878b170a03ec0c089ad05be264413f8161207615821f2c7370c45071e0b680e7846e09e2060c8f10936150425b872f0e8a039c25a87410866251c28f81c701810f6e00e8e3c845b1e041168d2b07b316ac3bd43c581ae1c3a016c71700590ef639583e4814719c405143b79c0e1a32169c4e705a50ebe3ae8576856b129415a439982120ff2102c71304090e4e13f85a080131c5c004421b8e62086a161c71705850e463068a2e86fb0334297417b86ba05ea1bcc7170fd10dd62528ba686df1b24260435d8a5212fa11bcdc5014d07260e4800681af129c11b40a7846a035a036c0a700d90336066806c81a7034c0364095812a01b2048c09100d908de254806c811b023403640d7846e01b200ac01501ad004e00980d6868701dc03980eb075d0c8e4ff859314150c5e1f18b08806313dc01843158ec63bb472f42f78cca27aa16cc78706f21ddc3bd86cf06860062165ca0b022e273a14ec787146108b6695835104590a0e20a8aad00d909a610b85de84cf0f6450642578d8a11640364255937a27cc4c789a70506027c47f423b90da075a0e6c1cd118d08c632689aa840f09a45fa89ba840b126427584551815076e119858e83af003436587d4839b2cd466041bd8be61f4a0d1c70b04ea04ec5c8417b894e160452b86a31d56068c2d3842082b72ae41db87110cf9054e19482bb026904e6087830d0176295c3aa410f8eb2160c541404380860922081c10b0a55040609f824e81eb12946ca84cd09a237741dc86d6815b10dc50640718536001c01a8e21011600740628103151237bc03880ad0e4e1c8c28687971bea03d418288d315ea1f04080863f141d040674a8b870c722864450817b0cc502b600380ac819318fc5b04071960e0324700801d000e00d408186a50f2e2b5c5f78b030456055413080711b2a1324053806d0826040417b8c0716b6) (ReplayFast.packedGroup 6 0x35ba191cb070b6202e218ccb9709ce0e942e1896d10b9089e46c85cf11aa02dc5b38b9709ce2c346298226862f12fc38740cf87860fd2013c4f310f6220c05b87b9004e033c1e542f595fe08ac14f8275172233b4098850d16060db459e42ed8bf60242148cb7708722d2a133c09907f9052e5b18233155a035c0d6815d0b4e052a048c29504562c6c04842558bf62d8a127c107002505be3c8803282bb19fc341846f0841052e1e082d5068e0d14006411183a6207c0fd8306810b01345d2804d02ae02ac0438a2502961ab404289a70172143c4f1803903a60572042c15713a21cfc5e888c7010a16d467f408582ae278c042850b19b60572042c157010a278a043c0ab009a055c0a586ad14561fac01c8ac303a61062026c11102961ab4026873f010e05bc2da816d046e25d431883d5020105be04381110296057e1cd829b046e2eba043c04d0d5a05bc49c815f010e0cfc4e2415f8156052c088804d02de093c062873f0d5a0a4417689d104ce154c4f98945118e232c5b385cf105602640af807b04aa08ac138cb1b1e85057e356815f04e10bb639f801d067e122461f83ff062e2702148cb2f053231e2138ca01138617843c3848f01822aec4cc847f1f922792127c6ad131e0cfc4bd416f86aa013439f8111015605bc00e879715762c1c03d8ffa82df01341aa873f022202ac0b7862f184630543cb8abb160e3a1a0b7c14b01db1ab40b7404d8222052c05586ad049e013419f8271139e0b2c0768db5122d03b650584f3064627c40d580ed032e21ec44189a516ce1ee4415809907fa0b7c627898d04a30e6c6dd404d815628ac0558111009a13044c7424f803a001c515410396e6040c52f4111849e052c3568271022209bc0558291049e007412882b7856e275a137c51119b509460d58b8f018a09bc12889ed14462da450842518356195c4bf8981131a094465c426f93ba274c4ea89e11972232c2e7815f8dce2c92088c24f003a057c0a586ad018a00e40e9827104de275c4ee89bf11f2253c4be89d513c21acc2798117042e0a242c9849f0d1615142e2887911062bd442587b90e8e147408882f50ca909be0af86ad029600e40e9826f056f195c4c1426f82be1ab40a5824f0072074c137815f0cbd09c65b98a5f0efe0d3c0858723001a09b4238863084df141424186ad029600e40e9801d018a045c32b89891302164c2e4887915ea0c6400e89810c5a05cc06b8271131a297c137870e84e31a2c5e0424f8156278c0ae815f02961ab401c81d3849e2d640b6829b103e1c2c13881d31861057e055815f15920a8c4f187a7015628ac72a807105d9057e14c815e843711c45b9415f815635e420c415d8cae263a0a5c0ab08d60574357814b08aa1dfc391864102bd0576055846b029611543bf8723052a02ac235814b08aa1dfc33a8aef015611ac0ab86ad14ba052c22a877f158612a439084e514be0ca45b985910182384415b882913d6173c286849c829702ac23586ad02960cfc10d414b82961abc055846b02ae297400e83d10d5a03142f083690d5a02ac23585e109520074357815714ba0f441df815d13ba0bfc08b86ad094613fc57885c482971abc055846b003a055c1e883bf14ba122c254815d13ba0c7c4fd814b15de0bfc20684a282971abc2458b93018202ac235801d02ae0f441df8a5d095205744ee86b90d6e03141dd814b131236d4251448b815611ac356833e877f02ac235815714ba007435789fb10f22bd40d7848a843712a4055846b02ae297400e83d1018a28644fc868b022e13cc2c9849f0b8a21e457a884b04360efc3a3851f136a2bbc16f80bd069218721e8ca5d1802151435789f8877f22dc5e88c0086d326844e588b704fe232c46685cf0f721ab417981171b820da419486eb0efa16442e3418998ea013a055c6b10312288c3ae80c50156281c2568a99077e12f44c48ad70a1e0cdc03883d10a9612aa25ec6b10156281c1df80b90a1e12f21dfc4ad15321ac40558a070eba062451186bb0d7a30641df854b13f601ec0608f7902962e94645414b844a027c13f8a8711fe2cec412814a877f1d7460c83bf095a2a6435880ab140e062451189890992136464587910e45136604f80c505e609fc45b84d9118e1c1466d8b6715191326358815e895b1ac40558a070a161c9c0af83bf8c9632320c5c5fd0bfe01b20a5c6e50d361a740888a6e81571d74358818914461aec35e80c5015630640a5887915ea156c17c86e1077d052e3588189144616f40a58a991e2a13fc0c5414b8eba1ac40a584c8877f1d042ac8a6e82971d740a58c8b0b7a062474a82a3165e00e41df40ab8d62052c6458e95095a00e43f7829f097a02ac4c444ad8296322c14f872709ca16f435881891446143454c8f15031621e457a8e2119c9062e2cc88f30b8a1b8c57b88c719c9052e2de81890eba0d543cb814b160e30620a5c6b1029626243ae81890b7a0d543cb8a2315c62a6455d84bc82971d740c485bd06aa1e5c358814a83133a543568ac3095a138414d8db516b205b401c870b0bfe06240c5827100d6055461844e18d621d74264c9890983192c19b44bd8cae1a9a256c00709562a6424d8ac319161ac43ae80c5095a1e2c0438fef0b2a150427f85c512a221dc60c82bb00923a92256c00709562a645618c8b0d621c8c2568a070fd6))))) (q (q (q (ReplayFast.packedGroup 6 0x4b62648a0480b713244c1404580b6196404282cd09f6030426c8045033502262c8812c80b7138426484fb0b22016c0cd877b0eee2d9436884ac80b713ec3ae8c2309b20b3438b80c10e7e355c3568c6b0bf618b402d8ccd1182186419682e30e36056c0448173097d02263ae8c230b221b0c044415b8eda34fc109842281131cc415f82231521016602c8a8f082e3b9c6dc808880b717ec55d807f02b6016c20b82b489f7132427d807b0e421434391829b056d13ee2c88463184513862648a0689b3205c264c5990b26066c00e8418898b0a5c0b041a18e3624ba06cc58114ae15bc6cf80d90341130638484d0897708cc02485fb07260f143518173035a338220cc419097510e60cd8b5b03ce0fe220cc4190872050c4ea441993f218d44fb41f3822e29ea096c77b16aa04ca075cb05196501de03b807301d504ae095812d03e506560a388330225064e0ca8193083107be50e8a05130e07bc4e444bd90760eea256c49d0d9e04ca255c23504e9068e0d1870e895304cc3b8877308ed128e279835a893b3af41a940818102035a190c05b064108be1178df8891f054473f448b80da1342244c5fb091108c61188b1b01ad1226365868486e70d3c1b941f983f23e3a199c3ff066511c629685c8834f17f40d3434f81ae05cc0e04133869e04ca235cf83134d108e356896104a7021423541dd8466094c00640c7923a243435f891080ab108c06384a51df6107c30080891b2a069474781dd00a9108e063801701a201cc1198253868e159a085c9390e81031e06880c71eba08cc1a384de818f094c11984a502163d24063808884a71294119807504a6042c7a480890846016406882dd06fa04dc6ee8be109aa340412c827688d71ac451040c781a20b5c26f84171e2e031c02e4455941237b42c9801d13f904561788114887319244fb4435930e05e631a8984805700ac0bc40278056009a217c02b149110660158654849b00ac12643a380560e8a016c02b00591036015880e830f00ac0c3440b805629921ffc02b0f3d0fd60158e3881cb00ac07242fd80560bf21f5c02b0a410f560158892879700ac1e543bf8056291a1ddc02b0f65058e0158162871f00ac3d6438d805629b217ac02b0f7d0b361ff89c4859311d42dd423b8bf608ea10fc83d079d086e24d854109fa23820fdc2950e1a1c240488b908223176c4cd41039aee248a03fc5fb0c563f34166892280c317345b8405f835e276201fc62b0436040a01ec05b042500ee1198ae0805700f401d803f00be0184015807f18c5020e3c58cae80ff18d475f402b87760b2449f838f12d600ac4b7872b0106250c56b84e50222256c03f83291b7504461c7896b059224fc041894315ae018402f803f007600f4287894f0c923afa041c2c9127e0e3c4b5829b19b605b439180830f22143c01c8b1d03f6087a041c38f12d60b2449f8cdb09ca0eec015896f0e561d744ad82f500fe21e4194801f17e6251a03fc07f01060e345f38b2680570e3c4b583bf0f4e0444015895282230b2449f838f12d62cbc01c811083f707ec0e9402b859224fc1c7896b077e1c9c272802b12b60eec03f80830e2e0e3424c85c910f602dc27183d1878616121dfc2c9127e0e3c14d896a87770e3c4b58973059224fc1dd815f129d0eee324895e83831c240e0438d8b2616641c643b78e661d9a1c7c64712bd0da605383b5085d0d061da84cc85eb13944ad89730b323b1a164c64b12bd091e19d89fe838b066c17a419d80ba15ec59c419b99fe10ac82040df80720c1a025c36910262cec57a873105d2089467c8745086a037c1438c451562012c0e287ad0f8e1f9c3ff8bd3033a066c061419d8e620ba411282bf1d5a07a40dd419b85d22cec57a80df050e1cc43a2804b19f210d41b48225188a2ac40e287c70ffe1fb43898813093e13e40e5884d115e06740948041033614641648c9e81bf2bd406f8cf90d2a284a0bec7890d92049a0bcc9151491049e3bc8777068216aa06fc0df15ea33e409381570d2a280c41a89f6829f11b43404127803a037e00f814f142d011e38c89c8803f037c023812f003d011e57a8eb9024e037c5078715008e36d431f8304824f2bd439882e90e8a14fc67c868701be0a9c501824713ee38cc2528c4904ad037e57a80df024e053c5298a02829f2bd475c412795ea3ae44f440df974a007e00f8af51d72271a00fcaf5178e07dc21a8813065a05f406f82250d220da41748b3b08160e3c00f87c70fda08f413f8ab1024e053c0bc88c507d5053e34a814e871f09fc125436995ea33e434a895e833b182c0ce4357876a33a4269435589d6131200dc01b00190c8e2f682290fa10bd651482ed8c8e285a155cfa50ea9031e25f80fd01f2031c20f809682bb005c301815c850b0c8c0f3cbd703cd09c604d86350bc9081e31a86951bbe2dc20f3c2f505da079a100c38f00f6081a0f3ccff04020a7c1ab822b0fde00dc138807b01820aac2c88b1b03ce3924080836d01de2adc1ea825f19be0a1469f853885570f8c67f80ab06aa234c48b87c115ea388405580c5179a0edc3a082df1e2a3a4c5d8871701320aac0f1864b151625fa1aaccff1a160baa138ccff06ae0f8c710826b184606ac48b835516e2231c5b384b7013209c21abc0c50052308c6f98e2103563b146b5435593da31545e7433f86ae) (ReplayFast.packedGroup 6 0x66c03580910bf602ac49c806109621fcc01a84191ade01fc4608a1101361a3c5ec409180c21cfc258805302ae08040cd8029060a1064280854b040e21841388d5d1e4901fe0e086951add01ae0358295045623ac030805302ae066c03f89d909d2024420c8359040e234a048c06b09620b0203fc05302ae066c258869500fe10640f384b100520244035407f867e0d6202cc62d00b201fa103c06b15b22bd414841c183822302035c0610fe6018401c805302ae066c258873f03ce01ac20c83050e96126c2a5809f0a020a3c5b388c7168a07dc0608d2503c1018639f84b100a6055c287820700c2336c081c3f90335018669280530a1e336c0b5805302ae1cfc258850f040e08cc0298157033612c403d84190a96126c39f820100c2230415d882d0b3e1c5c1ac83790206147428f83290d5a17ec1fd80bd0cfa0b5c3558d4e840f2b5c142416b886a36bc3208a0e82032ee40d6824f05b5017e25883e30b8611e4445885c80a7040402f801d08321cbc029855518d205ac5bb874105be1a1c10382b31606334c6338a6b0d922582103c05300be31a40b5801d08322ddc0d78e2c82d7014c2aa88cb0b9e12c41f18045208a1712080c0530aaa01140b584e5161205ac080871f00be31a400e84190e5e014c2aa8fcb19a60074565866e82031c8c14d829500be31a4080416b808a017c00e841900a6155414e820716ee05ac46585cf0f76011a103c2df00be0a74022801d08321cbc24d80530aaa085443c820710a620b4104421585be007420c872f1096082628f80bd150202e4765420785be011402f801d0832126c02985551da213fc3dd84b704ce264a0b5c05f008a007420c80530aaa2ddc46388cb16ce02dc2e7858d040e02e40b5420780be007420c8ed100a505ae18c89948203078402f801d0832126c02985550202231c5b38665189a0bea080c72f08b5017e029804502d6040425880290832066c6f9873f04021d2c02f83e1040e1d8c10484a1118d08262aa8a53116e03046928c90840f12c4014819b0e7e08042aa88d315ea081c11341d991b2173c2c682271329073e1368dd8820312c40298555033601140b5873f040204043cb839116120182080c4b100a605ac2aa804502020a6421c84b105323762080c19b0e7e0a6c0b687230f2e09dc3e180c102da0ca40808d39126217ec460808505760baa0b5c16b16a6014c39f84b1040215541428b8f039e23544698b6715ea1d1416f8f9107f9073e258873f00a6066c100836482d70114029855509ce215c39f84b10336080426e405f8aaa0c1402f821d115634b202fc55511a6236457a85cf0b1a017a081c085157e042a029ca8914061a5423084b100a611fc081899b0f8a2d9c4638a4f0e9227141748d250181040e50186950962014c23f8e0f02061394230873f04562c1c14a8b1b0e82231c5b3820901320ff4468815f1b760db463e41039406192c66d898280a71cfc00e819b0962014c70740dd88f62712041c00301ba020c3f940dd8fd6000e0e7800302d628ac796805380f6079c14283f8800728540018917054618d40298a1c80cb1c5c43080b715b2235459884b707520e8a029c1611e59000e0b58a2b00ca073c4f8805309da000a029c9cf02d6106451587171e5a073c100847b06f21d9c4dd86ad0896021c1948143046617c42fd82850256184c1e981030faa0f0406682d6800705ac51588d5016e091c00183cd143a245c0a18f2c800728540e789f102d6106446a8b6701ba08047428a2b00ca02cc05b8247078623642e788d714d2273c79683e11232014c1c68699042a18d450e8003079e20dc427812b0de212142de854105961712095c6ad08ae021a001c16b145602dc1238b670e2e073c7428f2d040227c450a891900060ea42f5812b0701014e50a81cf13e205ac20c88d516ce03741008e851456019405980b7048e1c5c79683e11072014c34c8635079e0ea42f584b902572cc40ec81ab122e26942878ad681bb0eb42a48b308167234c42588d516ce153425b80dd0a3d014e0b58a2b11aa236c3dc88d7139e073c742820113e2285448c82f516ce1c5c1ff83bf00a61af419787d30256103425c80b301620d9a106c2af077d01ae570823500d5079e2158028839f245c66e8d6b0e522634184816b1909070615d837882d728546a48f2d02be245a0adc70904560074581826301f238bc3de832519361b3c0e78d050d05022e43b8323004d016e039834d0acd0116022859100b6402c611405b803a066c02d808b1bd5016e022859105b2066c0b580450b220b640cd8c2300f6056c012873f00b60fe4339825682b7164402282d9184601ec14f815b06260c4420b81c11dce01d415841c18b22011416c8c230e7e08ac0ad8311082e00942fd870f053e01ec3b68d830abd05ae6f5875d184612940b585fb0e1e08ac6f581c102d601e41fc41c18eba308c03d84a504aa05ae31a8dfa811718d46fd875d1846022c111415b808a056c00e819b1bd618d46fd80450116079c3f9415b804a007414f85fb0456097c387831702a204c40f381c080b705ac6644045808a056c106805a856b1fe41df42238c96016a106c64b0419056e022820d02b618d4096415b8b22011461180df853636ac0af80de811300a42529002808b0074022873f0f2d01160228caf00b5011602280890c82)) (q (ReplayFast.packedGroup 6 0x36d428681590296015c05d83570c0902ee18686a3034a077c0fc8220817300ec0268003002e02e42ff83730076013400180b9015e17fc1278473068a3a7205cc0b902d60a6c25540b982e605940b5407f95ea2f0a026cd2500761cfc0268797048d01360cd803b0a1604bc026807f0172336c4e380cd017501fe01d812f00fe013428580b91339033601d8687072624e2026c03b0a16336c0cd804d1b5e1a5401d812f046202ee39f806f007608cc38d80bb04a60e4c54886ab01ae353c08040bb86f2234c57a8bc71929013601d812f0a16336c60e403b809a00ec001803518e101ee1428400809b00ec39f808303c600ec63880bb0e7e020c02680c51a4a012403d806f019a0ce40cd8c231bde1d8c131854103362d4431a82271339033605d873f010601ec11980cd02261dfc1a48779021a016c2ea411383b2066a086c77f08c5033603d8238817701ec135873f01063494024803b00de02ec066810d0226297c0cd8c23006e078c668854100be32444a88c36822700ec024873f010601ec135806f06520d240cd8c231bde1cd43b388d516ce0bdc3208178819b0334086c03b0fe5033601d807b019a02ec0898177046600dc0868b6d0e1e0d1c5d1800d08d20fdc1f9839509262e4438f82aa82270d140fb410d8cd2180401d80370e7e020c1f186ad00f6033405d8d25009201bc0bb8b6d06520d1c1a48ba3001a066c611846905d60fcc46a88db074a124c5b387b90eb61e8c16f8ad108cd033625784588177349439f808304662a442fd807b095e044c01f85b30336053c06686cb007600dc13982790c52110438f82ab0176367c22184471589033611986130c561f541e980cd05ae04341878122807f17ec364803e829f1cfc0418b8f00f609ac6928049007601bc3ae8c230256053c0da818d0a8225fc32889d2829f148c0a782b6831b260c32889d6829f170c241859c82571c5c39a873f10f621dc05b82bb06761d8c090c3c30255044e2fd873f01060d1c1a2852b03ae073c69c40e1829e0d6205dcbe301c1028618681d5031900ee050826f0e7e020c0f2803b040601ec611826d19b6139403781130936066c39a8d25009224ac14d823304e60ca41a38d9b04ba048446a88d316ce212c17b82710d8e02ec13b84b70a3e026405e80fe84ef18d40da42718eb60c346cf81d5031a121c20883ed1ac909be050873f010609ba101c77f05560ce2089c03b014201244cb8d2513820a6c03d823303361c9c272873f0106149c4f586b500de1cd438a876311b61ee446c85cf11ae29a446a80b713ce23f414d8abd022e09fc08982730c0e171419483328143000c01a8bb512560a6c0508ec319b600bc18340a1976a0a6c10180a084db1cfc0418a891d86066c03785950e7e021c69280490e6a098c38a876304cf235446c85cf033615042ca8cdb09ca2d0a0ecc0350466020c03781d918462b8401a8087010600dc0f1805f8a8212c41f1871706f2235446c8b67016e173c59883a500bd076601a8003010e01241538083096201bc24d873518462e3c38b83790002235446980b316ce02dc4258e0f058615040ec84db168e147c28e83a918ba2652131c0350106126c50289c907ae267a12fc017094e0f141cb8ce909a90776003873f01060ce46118def018a1c6c11182471752234c42585b30b1208cc024853f0ea2160c2c080d901ae0f14302839d0742097c0ff81dd08ee1254286835684bf01bc05e811e849f00ec25d42478e461c8414d82438a1a1fca11ac0c11371088e0cd8a28843b1024201840a8297295c0a5421585022062107c6ff05e20454125875f070903a630385c505ea03a4178824a841308ac13a8ced172104261a1820881b3160c06c405b8212016a104c17715f1052e06b8341029504d606b83410269049e3c48127087a3a0c369800c840f035c57e8134840316ac3cd41f7846629d20f6c781045a0d2c33a877b0daa16aa037c41900de27f20f3ca1f003a27e20edc9f7003a285a0e0c59117da308a0aeca5b0ffa376a0a9c6830cfe3af42378d1c8297035c26684d10772029402e413581ae122a071cbfb055a313a055c72b10f6231c46a80e30b861d043a283bd08620bf204dc28d048501860308082812301142e2408d881e134426984470b1603cc54b407f80c20782035c1ad17720f040ae406180c2283c029850b19b61f8a030c06102ae066c38a807f00420304029823d0e7e01ac38484a501ae052c0d686ab1a9e2d7a035c05300c2055c0cd871500fe00840608233155a1cfc285823d06fe2d8c04680ab0b22026c048830500d613441e48419041e0ca427b8135029f2b0419d40ab82ae014c285819b0e2a01fc01080c100c208cc556837f16c602340558de4811b066c0698271011902ae119823d0e7e07b40ed827101221344052820f068e003408e8ece81372d8c1bf8233155a055c0cd871505e6142c11e873f0b2202340ed809109a2133422480a5041e0ee4194834700ba3a4400682c9034a1a1c0a740918a7e15ec0fb84df02a62302046c72b017a034c04684190982127c29f836b03ed01fe66e805280d71594809837b094a112477e406182ae066c39f8939178e230415d80610e2a01ac0388157033609c41d7406b80c218d41684061941e1f8c038841902ae066c49c8bc711820aec055837880a73b0c01ac05302ae) (q (ReplayFast.packedGroup 6 0xf8c0328caf0efe066c6f78c23062a23545b38ae515fe05a41bb849d06a6041c03d870f1a2a026403e84b71d8501f603785411d6206d203dc7090abe055410981530d4234143424065805236140fd900280c3007c00181ab00bf007c01a80130182270453888cb0b9e016408b83e30121012617f801301820124034877f03361cdc0038059003e37bc2cc831511b2173c02f84a31391017e31f88a280930124003801300be1f2c14a900320022adc098815a80bf01243e5805e8093012400f879680bf000c00f8045000e37bc0cd8013018208f402c81ef011201bc2a2805f009e23d44df84f31b2602dc055405f8006016403780071bde066c00980c1003e01140f784f311b61ee446a80b7093e364c31280b5137d012614a8727003a01bc00384e50006007c02280590a8a004c060873103c20b8c0f940398cc6064c3304007803e004c060806b000e012400181ab006a27041718a71119a1ee403d803908cd0126035800700de016400980c100922704583877f033631545a9826912fd0126024806100be2d4c01b4061800e01bc02c854100d6007c1f184c90e36271c3dd8b070256018202fc00700de01ac00f83e304d61c6c02f810f0445017e02c85410e7e132400f871700ca017c09084e2809301ac00f83e300260304003806f0e7a0164264851115ae175c2a0804910f621e44418b6710961ee44158b3100fa026404383ab12fa038c4df4087803e10dc2484007803a0a5403d8375000d01ee0358295003e31f414287970e49001e08c800680d72d4c11840618efe088a02cc01f03c6016400f8a8880b3016401cc29b02be1c8c01c80df0ede074a02cc01f002603040cd871700b2000c02280dd11a6012c63e899a80b3007c0cd8013018227141968059000e01bc14d8cdb09ca0f4407040598286086401c829b060d00be00f80130b59007e04180350e7e055c0cd801301821c6c03589c1065a0b8c03d801f132e0a840178ad703ea27a4287869518aa355c74886ad04a61f342fd8058805f020c01a8157033600a44f5806f15ae139428789d30792038200fc07b010600d403589c100c2020c00980c102ae066c00f882505c60cb413f83610416336c0178b1c80f7020c01a806b002603044e0897f00f6265c0ab819b003e209419682e304fa0d8c11288fd18aa02c40c3407b810600d4035897f02ae1cfc03d406b99ba142c393829502ae004c081405b856a066202ac8790093170c2e284830bb100ee0a2821c803327042a089c4802708cc01d8013003a12940cd8019155a112412b84590ade15942b68d9501a6000c7b381a503c22a2426f872b05b60ca416f8c9d12aa1d2a00cc013007608cc003805b052a0a6402a840f0032137c6ca8f8c8033004c119803b094a1c3c00c8055009209e409d80d30bfa379202ac05b052a004c00380030032012406282330076129400e819b00aa0ca41a2800d00d6032c0c8837b008a023412f833d01a62cac6f2406b800e000c062801d03361f2429f8565008a021a00cc06b002600ec00c8233094a35f4387406b8026001c001801d00b600ec14a850d01ea015c00c8d0106f6031411984a50e1e130429f810b11820aec057819b065237bc02287668033016c14a803b0a1a004c25280f500ae0d5c6db823300aa034c26f83450032025c3e484cb08c9016e01d8b0f0026001c0018045018a08cc01d84a50e1e00740cd805500b617fc2fe80d300d60ca41a280190f92023629f80878c8a042a035c2331dfe159a02dc049002608cc01d84a5034501260098007003a00ec14d8af3066a1c9c391850b0f2d004e119804906921c0c009404d80ae03c406a401380920d2401d8233009a004c035877f14be043452b813908ea016c1868531003101ae01d801301ae013402483491a4a055c190806b15fe0282035c3490466196c13c81fd02ee2a440d84013809a01241a48d2502ae00ec11980d9064201ac043808d01422a041cc80f30025028607e8326811b334c024406b9772180c0d68aae809b01241a48d25009a02340508bb91e2e03c457f8d4f00d5028601d8049046602340ab80d715220422046c0a1009200ec11983c501ae01341a48d2502ae2bfc139840f011a135438f839708c61de41be85d4814301241a48233010e09e40478bc50e0203c41cc8012810f2214024404d8692055c01d877f14be043410181390baa2dac3a94049807608cc0268003009202e41e280a1049e17f403c8087014a064405d875b05b60b5c0e889408177013400180490076028403c80b901760c340a587f281770134001803b0142012403c8242814b00ec11983c501ae130426a80970a1a133c658871f0eb60b1c1394087809a000c01d80a1049e021c04181e314ae06dc29f819b00de0a9c052804d0006012401d80a100f2020c27981e2814b165424f873506f22364417851d0a3e173c00085c50b86036c438842916660bd2050c0b9009a000c041806f03361cd401d82331846040409c80a10a7e1d4452b81a517be0b6c19480bd1b36234c425811e814300ec0268003046602e40808aad01760f1406b80a100221d6c0528cb109a9028601d80cd009a000c05c80bb0466040409c871f00722e44692804912560282080c03b04660f14024860503ba097c1878fe6819b336c02680030172379405dc03b04660f1406b8d250092) (ReplayFast.packedGroup 6 0xaa46bf8f690506015c2c3403f948a00fa005c2190015044e13d8160821f0f6c752410d869207b2084c5170841040e28b842480df14ec03741018a6a01ba07ec53700dd034e069806e81eb15d403740cb819601ba068c0d100dd03ce2b7806e81e3104c03740eb8ae601ba071c5a900dd03862d2806e81bf15a403740dd8aca01ba06dc41d00dd036620f806e81ab105c03740cd897e01ba064c4a500dd031639f8007149d00b639a802c80731ce401c40c18e6a083205ec4ef01d5008e011824c81770f6c77140b3893602ca05cc71705a502d6284819c81631c5c21940af800210ba055c0230819029628483de814717ec0c140a189f2007a04ec78106a1025e0bd80d6812b1744014409390fe0092048c181000d023e29c806e811b0a1c6b340038006329a044c00308a9021e00184b28057000c01540858006150a041c0030b5d01fe0018f6c80fb000c51a4079800638ea039c003198d01c60018e0a80d7000c6884065800624f2030c00309e9017e00182a480b3000c3ca40558006262a029c0031411013600189148093000c4e6404780061e62022c0031441010e0018a26807f000c3cd40358006277a017c0030a2900a600189ee804b000c4d140218006286a00fc003142500760018a328033000c497401580060074037849f08aa001c5138c210a39004e1a48233003a004c0398279011e07f40ba82d505ba0254078801480270d24119801d04f2003c0b681650ace0e6404a804d0029003e0018b78800f000c007806f0e5e001a005c003001608045df400f801e1cac00e81c4801f000c003c71d144d000e009800300d6003a001c00700060f845894007974a001a009c00700321e1c0cd800f00060f8400980c100421c5c0b74019956a001a007c0c90007001c00c800f13a600d40018e6d01061442007c01f0032003c0038ac30049003e00382990f4e003c5a98284801f001c14c87a7000600d401489e718aa066c00780130182265c019804b02da08dc469835f100d00a65eb8006804b014c00140198032001c14c8b2e80330c1400f819b00421c5c00c4021800e0a640498722803f31a40034019860a004c060802104622652007c01301821c6c39e873700de00741114007804a007c00980c1001e00a4037873d04d600bc1128059000e066c6f78c2300323bb4032854111aa1f4c00085e70571001e012800f005200bc0038caf0efe0182003c013018200a4037873d04d6001c02c8cd10a8213244a889c9008e271c2f380a2801f00bc0128059003e004c060871b001e00fc288801904460114390403f801e009400f851119b6007c2888035000625c4021400f801e01bc00e8143008500664e082e100e1003e28b8013018200bc112802500b2007c38d83e3001e14fc2a081ab0032151c47e8b7b05c2045c03882230efe057c01f875512fe3b3404289ed0d0e085c4138471013a20242ab400f804a007c1f18517005e016400980c10e36003c4e08b7b05c2045c03885c50446220c0af9030801f009402f8003003e145c135802f00b2003c3bf8c2312a2066c00980c1000e050c1ee400f804a00bc65780130182089400f83e30e36001c338800100b2017c001851704d61cf4264804912f6199c1ee8195120e003c429822305ca0504416803f0a3a08744e5404980b213244a8402f804a001c02c801f002603044c988ed132e044401a84e70932000c024801d00de1dfc2a0802f0d0e32bc4bb821700aa193c04289a10cae1eec08b887b10ee11c45b383d5090212d432585f508a501560038025132e00d400180490efe016400e806f0a8232bc4bb801301821cf424c801f022223b44c9899f0c861eec43d8027045206f2024c01f000e044401289971326016400980c103361cdc38b832d08f600cc16988d90786173c167802900de15043dd4025800e00946da804900aa2e52038c737065a255202ac0251b6a0a6c02a80450e45015602480251b6a066c31f801301821cdc02c89bf1dd22b32022c05909e6007c00980c1003a01bc3bf8003008a15140258054809300940388007133e00946da8059003e1c6c2798071025a276c0328483044601241234071800e01e2032c01301821cdc02c89c91dba2b32024c01301820074037877f108e000a012c0250087004c060819b003e001c79b4025800e016400f801301820074037873d0fe62aec338877f00063b2c022854512622304466849f105a1ee40a38491004a153c4c94025802603040038931119a1ee47658059004a007c00380131d96030449888cd0f72124446585cf118e20243388059044a010c6228149029a13cc195847c804b313c4bb40078092001c03e8def002603140cd806500fe3b8c46c85cf11aa02dc0128059003e3944038806f060a13bc66c835a80ff166402c407d804a01240038059003e00740378e5100fa000c02285451c4201fc43c8b5c80fb1494032407b803a01ba032c0071bca00960038049004a2864507890d13922e1c02c801f002603040328bef005227ac31e812d00de15043dd8877010a1a241ea4065800e283c00387e2804b001c012806509620a541048035000601bc02c8049018a001c00f8013195e1dfc6118def0336099c18a4025800e007c17f802480cb019417f8c7080cb2fbc81e404984560a5400980c1000e0124014806f0e7a016400f806104d6)))) (q (q (ReplayFast.packedGroup 6 0x167c235400980ae002406482230b3e1cd400f8027004a012402680d7024a01e413f8011046a0894170832d08f6312c46a88d311b617a42f5880910261ee43d28249057a0d843fd82110375004602b801f004e002406b8017019215e4041850906d2019c01b81ad09ae0ee46cf8011007a18d4010405780da002401380d7019201e402b81cb115e0aec02084f900c20bb2036c00901ae03242bc80830a120da401382ed00ae072c45782bb00f21cd42cf85f100cd01a60508a5a80cf00c400e405784f605d414540318e1205cc13a805f02820d145b540098af2020c2848079004e113c02b8009046a01241118025044a1cdc170832d004a02640c8827f0496201415d8359028e1d9a004c0270106015c2bc850906d201e4176802707ca00c40048a910b3e019a004c00911aa2cd404681ca80630f942278027032215e401880fd15221644033c31511aa2cd427c818480af15e4284844f099a0ee401b819100ad01861f283790676167c35683c3165a0c5202bcd9f046605ac28d875a806f064401b80f9061a34040a54037802215c402b814a806315e406484cd089e0644033402f941a0cb44d84027804e020c016c17b001d009e0168071006e006418580270136296c457813b057600240e2402d80e200dc32e802d00320ee42c0830b05be009c04d80c909aa04b406a80f100da08bc01789d1139627144e483f114b500be00c871314b622bc01782bb0062285c31b81e680630cb476a80ba805f22bc45d82bb0f720d8c18f8dbf1d1602ea016c07100c200dc32e8581084e0c2c16f80270e26026c0178207024a00c452d88af057601040348659005a26fc4e889a908360b341ac8331093e2ca448080ae805b22bc02082bb1162212c030871300ea01dc1bc802d08ba0cea034c8af057602044e8806906b10206457804105760494030871300ea01a403bc9bd13c6283419585931bb624041e380ae80d30ca45b5806880eb22bc45d82bb0f720d646df836280631604064803103021342038c22b006e19742c0831d0636020c1dc8509016a01c410384d70e121a8412c827502e604dc0a9402d865e0cb41df8845005900c6064803109a101c632e8581063a0c6c1dc8509016a123410380c9020a005c3a7844d020611b403a811d014900de0138071006e08ac0408a9114ae3f6c2164071830e00da01ec03d0212028c08d80ff020e2daa01ec2a9091100de01b822b02ed00de01e808300e2295c2c084cb098e330c7ed8037074d01c601e875b1986064c00e822b03162c5c06b817304ea096c09e81d1036601dc6d5403d810e295c041803d00e208ac0238d90810f020c01e8071029d019e037806701f901c62bc8509026a134426b8da70772210201ec083004e026c01e801900e203cc52b84cb098e3f6c01b8c1314b600644578041019e0cea038c03d029d01a638980bb06b23b5c166403d810615e4284813502a2003a018c0c9025a04ac266400986b2002474f402781360124115815b00d2021c16f830b0cba1d443a7823500620ee4045807b045a2ab40298089003200f4038809701ae04940c68021022e127c0268055189e009c41385c9016e11e427183c31589025e1d884d481171974034875107720c2c11a874f063a0c6c16f822b0446022c0298509016a04d426b870904b209d4109817302a5022e1968737030500c601a803100f608b402984830112127c01e8021022e02f2018c0690446022c01a8097019200c41a78020812f0464010803101aa04b40b7408b846a088c19687370306014a043c15b010e022c2bc8509002204d4054848f001d022e0ad822b009201340298117029201ec00f81870a7e295c04b8fdb152205e402a8cf50042196c11a873d01120064038849f011617120c3c22b002202a40bbc2610526003a0a4c15b0277011c034408782b608ac01a80870af200440548261052604ea043c03504562ab4043809715220522043c75b00221c44054808682b7056c52b831b1fb6003a0adc15b030e197418d831d010614241dc80b509ae09640bb800e830f007c0418509026a192c02a815182a23b4a0adc00f01360124029815b0616061c111808302f7094400e415b801e1d6c11582931fd205dc130815b02f61aa20c9c9210cb60d245e281fd17b906361498176830f08d416f82531476208c15d8599111d060e4938a3a830303540964179955a0ec4132409b84f605e404d818104561a5a0c0c28d060105ee21f8445029e1c3c3ac8273073a12a20bcc049051201545a9801c82ef035c0bac165095505be06484d109aa174c21d810082d71aa402e8a5709a203e43ad4169876a069a0afc563071e21ca015c4070055056e1158da900d9036e2fd86cb01b5056633e80d500b9028e00681a90145036e06d867c82af1a6c1c64155893e1cd4278871306f20abc64c845f0979053e02387588287037c0a141498c7e0082069c0d301f9051e2c880fc828b014c3dd804882870334080414182da130a02dc1e900b504ee32b80548263004c11a40ef861632b458880ef04c209941498cf4825f2d4c02a412d82023a8c037412b80ce2e0c77b80fc82472d8c2ff85fd01a604862b3807701f9047e0228689003d00fe3c083d8807b17ec364867f06de08ac03d864f007e1c3c1cf811f0266042401e8ea6823f17ec364867f06de08ac2368bb70822) (q (ReplayFast.packedGroup 6 0xc40138005038a000401480530092011c64b80330a7e165401788d90b9e0512017c0330b2a024411580790ece013c19480ef0469009e00e8171005e000401388d5166a165c2e88ab30226003a013c0050e26071401386090c8e37ac4d982eb04660ca413c816d001d00ce64b80f501d61974541402f800a28f200bc0d101c603f2002c1c500f2005c0028235005e000400780490c12235400f801d00522d4c02e402f80aa005e002802b02e2005c000864713d232240198aa280570074013c0310bf60066356802e800b007403c802700ae00ac01b88d3004a00040148499003e012401880050e6a0e1c00c859f0e6a23544048b67005201cc059809f0b3601440554037806e00c2015c027003e00ac00e405580aa00c202ec0230049015e018802700ab1ab435a8021007b17ec017cb59001d009e0188027007a00bc275808d14b622bc15d8036804f0a9c018808307c21ad435d86bd004e01043238a0f09d61264046800514b61cd42cf88b1040a212c0b18075043d010600085d0804f1ad43238027141d00f60008094806f0de4002801c8067018c46a4031805e0004041801d00f200c40228029003e0094325802311aa00ca011c04916ce202404f827f0b361844011403380aa088c0b3893480630bb403c8647142227a4275808d14b622bc15d89350652071c007402f804e0072015c64b025d009e5a9800e803309fc02440058bf6037c002801901c603841f78009001a0c3c065823303fd006636686cb0032038c006400581be17ec00c83ef0009006636686cb001a034404780d50cd6368200bc73701f5004632c824480131b1c0ac400581be002406a80d91b3e017400280cb0ae100265538142800b0334069400180020072001c6c916b20152000c0030002007c325805501060e6c0e34003803a009c004808d0e26000c000809300f6185c00886590c8e24244e38a0313661cf411281a114b6127c45888af167621340208ae70252376c1c580048023000c0138009011a0004049807b0c8e068452d88b11676187c45d87b91172173c45783db0e26271c50189b31422164c24f822515ce3e4c1f381290f3a045c0e180e8800700740008027010608cc1a481c7007900060e28003004e002400880c900f200040248025046a0624029400180f2032439a87dd01ae1c3404681a10002296c01988af05761d9c194819e8023009c00880250092000c11a82e1065a1cdc004895500a500460138009011a1c4c001808307c2068452d88b1115e2cec15d804100321cd4008835906f2187c644801703e200ac4d482251bb6127c22f884d0776179c41d83b2805707c43b0873510961c4c23d8ddb093e117c1c380750796055200cc027001202340d08a5b11761ee445c85cf115e0aec458881316761c4c00184b10e7e03cc00c846b0c3e00ac37f84050e6e26a44d9820f042a045c017402b804e002404681a114b622c40018713115e0aec40980f30032020c0158767191200c431b8edc80632a4405380d902d1006676a8737003100ae0798009004e0f6c08788dd0033164408882cd1daa03f41968f88800707140048061004e002404183e1054e00643ee80790002007c02680c90e6a035c092870d0e1212c408f8045010a00ac010800317762354469888d0f8218ec331866100aa063c2048165027a1e7409f88310b8100ae013801901ae1c34018400181921cd406b8125092e02340d08a5b116222bc42582bb00822ca4157833b077e01d400087a0803307140048061006e00240448079003e009c0128049054e020c08f8045010a1ccc02b88d511a6212c3e0805f093e0fa400c832f00da1024015406d8e660fac36086608033009c012805711aa0114399807900be127c3e9804907d2236c3dc88d30f82223408f804d054e0f8425880190006198c33084090f4a1e743fd883103720e0c30a8241047e0d8200cc07900ae23540138025008a1ccc02f849f07d202dc00483e10032185c022804d06763104173405f91b61ee446c85cf001202240298027004a012402684b10e7e006413f8117046601b41948bf1022a01c202bc0450e6600240448079004e009402682a7055e1d9c3b183290d5a000c36083bf046601b424f808110c2006419d83c302fe00f602f8272806f00dc0138009011a1c4c04183e10342296c45888af05760d641bc805700c2296c4578041057622c442582a700ee00f2040c84b070e10541f5407783e21d8402082bb10961cd4389849f06762ca41dd883b00ea326430b8e05018e0e1c1e5407587120faa01ec1f10ec226846c486c10e6a127c01e815480af1cd415d837903e21d84020884b120a280c4cd849f06760e1c59483bb1076015c12a83cb1409015e0f882a7140e02b41e7803d88120faa01bc00901060184013808d0e2612c439f81a1006e296c45888af117222ec59d82bb0b9e1ee401e8057000208cc03683290ece0edc7018303041e0c7c038c2ef005d01b603080f3004e01b46cf830f077213540c88d01024101b6079814e80cf032c16b403d801200dc02b8061004e0b1401e4061808e04e201ec0f3164e1d8c194803d186d015e0798009080a1d9c3b1832918d600f61198255024500de0798027029e0c346cf83b9038100be2e2860702bd005e01789c48013009c2bc80091986043422888ef045a2e6c354401180f2) (ReplayFast.packedGroup 5 0x24501800b0bf61b2431583c303420572005c001000e001403d8647142a002450185450126073408540098c8e0014005800f00d2001c0008a1502fa38b436485fb0126185c4588af500961d0c4d98d21001230cc008400b8c8e0014049800b1162072a005caf5024e009a004c00104760d34005400585da00ac00280090bf6191c5018019039100263238a03066e0722002c00f0056001443f80230012191c04180171366012c01688d30035005e01180dd0192005c11d402d8c8e00ac43f80a110b1006e003808301ba032434386e11546006c016400980120004003802310fe0014015800f0c8e0cdc0418a111c420374064871311ba24d40588591005a0a9c08083fb039622c457a87c10cc207ac2fb82f900b500b62628c88800b020c0158647000a38b4484887f0e26072c003859f116222bc57a82bb06ba0be43a180b102ae0302015c0010e39006e00b80db0035008e016802300f900a6003808500561f42011c02d001e00a4012801f005e231c0118005010500be0008043018a3ae401740318f8608d2017c2350f860122016c095005a191c4ce808d0002001c4e38a15005e076c2a58354805f1c4c2ee8001000e271c50a8909116222bc59a8af50576039417c81bf01620fd2016c01d01260a1c32385030002285452d88b1009626cc3e1800e8057089409840278002001c4e38a1512722932003c0070003003c00e8001001b0a5c0b080828013235459a81ca800b13140074001800a003401380010012024c03d8053005215040248089032d009e004800d011a0014049807b0082191c501809f04350086364803c801300240008029003e001403d800d00a615040448027004222ac0168034804f002400f8005000200a40068053001e01ec128837100690036006800480130024002400d803a027401f86d3026500260168596800b007400281c5004e003401880470bf6002439a87370065003600688d516ce009c0178025000200a400280531da2013c00688d90b9e23544698027005e009400f80010052001402980490062071403c83e317ee12641f4802b006e0cb4019c033046900de24c8813004a013401982351c9e30a406185eb18b500ce28986cb01a201fc1198b6b00a100ae01885fb004e01240e2802b06520cb411a8233006500ae0028031004e00040148617003e014c01b81c4801b009c01885fb005601240028047038a013c175888f065208d411980790ec61cd400486cd0d9600340688f1700a30b5c16e80cd1b3e19e4075806e809f00140138088806f008405c83c312ba192c03540098e6a1cdc11a83ef001203d4155403387de00241878066805f))) (q (ReplayFast.packedGroup 3 0x1e41968d570dd2252a003c00f001a001603e800381260a1c0024001800a014c004800b00f61514012801f0006005400388c71182202441680450dee014c004807b0a8a013404480010022004c11a8ab1017e053401d401580420072001c00b00f600140298025003e00240d788c100ca007424f80290bf6000a005c079000a007c00a80490446002401280c511820aec3258635011211ec0058235065201ac5b64015800a088c012801f0012022403c807d001e020c34a803100120ba47488329046e25d2000c0010029001e003810a802f000402c4011800e147a005c0070ecd00260008042800b0074002807b0c8e) (q (ReplayFast.packedGroup 2 0x3b401c400b800e000c02480250012007c06288c1000a0004111807b093e00840144001800600040418065001e002c11a8007000601240128009003e031446082bb004614243ae8017000a185c035800d065201fc1a3835901c203da006c0e70009002e003800300920094004801f018a23343dc86950eba) (ReplayFast.packedGroup 1 0x740078b53000e000c012804904fe000c000822300f600240038049004a0134002801f0d2a031446388c91012226400586f5002a011400982350c1e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2346420 : (runProg 6 (evenMask 217) (s2346420,get4 s2346420 0) p2346420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1448 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h43 h52 h56 h58 h64 h91 h114 h120 h122 h123 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2346420 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1152 71),Z4139,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1858,(R u121 Z2531 121)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3763,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1388,(R u56 Z2025 56),(R Z2750 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3921,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1509,(R u12 Z2238 12),(R u57 Z2926 57)⟩,⟨⟨Z979,Z4039,Z979,Z979⟩,(R u1 Z1644 1),Z2372,Z3293⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3613,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z1214 u120 120),Z4159,(R Z1214 u120 120),(R Z1214 u120 120)⟩,(R Z1900 u69 69),Z2620⟩,⟨⟨Z440,Z3830,Z440,Z440⟩,Z1416,(R u57 (R u43 Z2078 43) 57),Z2787⟩,⟨⟨(R Z790 u76 76),Z3942,(R Z790 u76 76),(R Z790 u76 76)⟩,Z1529,Z2302,(R (R (R Z3099 u116 116) u122 122) u123 123)⟩,⟨⟨Z1035,Z4058,Z1035,Z1035⟩,(R u65 Z1685 65),Z2396,Z3319⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3656,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1274,(R u70 Z1944 70),(R u56 (R u52 Z2654 52) 56)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3873,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1453,Z2147,Z2820⟩,⟨⟨Z847,Z3982,Z847,Z847⟩,Z1569,Z2330,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u6 Z1073 6),Z4091,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1745 u114 114),Z2450,Z3373⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3718,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1318 u122 122),Z1979,Z2721⟩,⟨⟨(R u6 Z644 6),Z3899,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1482,(R u43 (R u11 Z2189 11) 43),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨(R (R Z919 u3 3) u27 27),(R Z4002 u114 114),(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R Z1609 u64 64),Z2351,Z3231⟩,⟨⟨Z1110,Z4111,Z1110,Z1110⟩,Z1799,Z2486,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1158,Z4144,Z1158,Z1158⟩,Z1869,Z2547⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3775,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u12 Z1392 12),Z2039,(R u56 Z2754 56)⟩,⟨⟨(R u71 Z727 71),(R Z3925 u114 114),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1513,Z2260,(R u121 Z2942 121)⟩,⟨⟨(R Z1001 u116 116),Z4043,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u1 Z1653 1),Z2378,Z3300⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3618,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u57 Z1234 57),Z4166,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1909 6),Z2639⟩,⟨⟨Z466,Z3840,Z466,Z466⟩,Z1429,(R u121 Z2100 121),(R (R Z2802 u114 114) u120 120)⟩,⟨⟨(R u1 Z802 1),Z3954,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1534,Z2307,(R (R Z3104 u116 116) u122 122)⟩,⟨⟨Z1043,Z4077,Z1043,Z1043⟩,Z1701,Z2412,Z3323⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3670,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1291 u58 58),(R u70 Z1950 70),(R u56 (R u52 Z2659 52) 56)⟩,⟨⟨Z613,Z3877,Z613,Z613⟩,Z1459,Z2158,Z2843⟩,⟨⟨Z858,Z3988,Z858,Z858⟩,(R u91 Z1573 91),Z2334,(R Z3183 u58 58)⟩,⟨⟨Z1079,Z4096,Z1079,Z1079⟩,(R u43 Z1754 43),(R Z2460 u64 64),Z3380⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3733,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u91 Z1349 91),(R u71 Z1994 71),Z2727⟩,⟨⟨(R u6 Z651 6),Z3905,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,(R u43 Z2225 43),(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨(R u91 Z929 91),Z4006,(R u91 Z929 91),(R u91 Z929 91)⟩,(R Z1613 u64 64),Z2358,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z1124 7),(R Z4116 u114 114),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1821,(R u57 Z2493 57),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u56 Z1172 56),(R Z4148 u114 114),(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1881,(R u52 Z2557 52)⟩,⟨⟨(R u65 Z403 65),Z3789,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u91 Z1402 91),(R Z2061 u120 120),Z2761⟩,⟨⟨(R u12 Z751 12),Z3929,(R u12 Z751 12),(R u12 Z751 12)⟩,Z1518,(R (R Z2271 u76 76) u107 107),(R u57 Z3000 57)⟩,⟨⟨Z1009,Z4049,Z1009,Z1009⟩,(R u65 Z1670 65),Z2382,Z3309⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3632,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1252 121),(R u6 Z1921 6),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3859,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,Z1436,Z2117,(R u56 Z2808 56)⟩,⟨⟨(R u65 Z821 65),Z3964,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1549,Z2317,(R u57 Z3112 57)⟩,⟨⟨(R Z1053 u69 69),Z4082,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1716,Z2424,Z3331⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3696,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1295 u58 58),(R u7 Z1962 7),(R u52 Z2663 52)⟩,⟨⟨Z622,Z3881,Z622,Z622⟩,Z1468,(R Z2166 u122 122),Z2847⟩,⟨⟨Z873,Z3992,Z873,Z873⟩,(R u91 Z1579 91),Z2339,Z3200⟩,⟨⟨(R u70 Z1093 70),Z4101,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1773,Z2466,Z3386⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3742,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R u91 Z1370 91) u123 123),(R u71 Z2002 71),Z2733⟩,⟨⟨(R u70 Z667 70),Z3911,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1493,(R u43 Z2229 43),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z937,Z4012,Z937,Z937⟩,Z1625,Z2362,Z3246⟩,⟨⟨(R u7 Z1130 7),Z4121,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1847,(R u57 Z2502 57),Z3501⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3596,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1194,Z4153,Z1194,Z1194⟩,Z1889,(R u52 Z2598 52)⟩,⟨⟨Z421,Z3806,Z421,Z421⟩,(R u91 Z1408 91),(R u57 (R u43 Z2067 43) 57),(R u56 Z2766 56)⟩,⟨⟨(R Z763 u15 15),Z3935,(R Z763 u15 15),(R Z763 u15 15)⟩,Z1523,Z2280,(R u57 (R u43 Z3013 43) 57)⟩,⟨⟨(R Z1025 u5 5),Z4054,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1679 65),(R u43 Z2388 43),(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3644,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u121 Z1260 121),(R u70 Z1935 70),(R u52 Z2650 52)⟩,⟨⟨(R u12 (R u11 Z537 11) 12),Z3863,(R u12 (R u11 Z537 11) 12),(R u12 (R u11 Z537 11) 12)⟩,Z1445,(R Z2141 u58 58),(R u56 Z2813 56)⟩,⟨⟨(R u65 Z832 65),Z3974,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1564,(R Z2326 u125 125),(R u57 Z3122 57)⟩,⟨⟨(R u6 Z1060 6),Z4087,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1730,(R Z2433 u107 107),Z3339⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3712,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1307,(R u7 Z1971 7),Z2700⟩,⟨⟨(R Z631 u69 69),Z3885,(R Z631 u69 69),(R Z631 u69 69)⟩,(R Z1478 u125 125),(R u43 (R u11 Z2177 11) 43),(R Z2854 u120 120)⟩,⟨⟨(R Z895 u114 114),Z3998,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1590,Z2343,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z1100 70),(R Z4106 u114 114),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1794 u107 107),Z2482,Z3433⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3759,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R u91 (R Z1374 u75 75) 91) u123 123),Z2011,Z2742⟩,⟨⟨(R u70 Z676 70),Z3915,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1499,(R u43 (R u12 Z2233 12) 43),(R u57 Z2922 57)⟩,⟨⟨Z951,Z4034,Z951,Z951⟩,Z1637,Z2367,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z1144 71),Z4134,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1851 u116 116),Z2511,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3540,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1153 71),(R Z4140 u114 114),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1860,(R u121 Z2532 121)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3764,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u12 Z1389 12),(R u56 Z2028 56),(R Z2751 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3922,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1510,(R u12 Z2239 12),(R u57 Z2927 57)⟩,⟨⟨Z991,Z4040,Z991,Z991⟩,(R u1 Z1647 1),Z2374,Z3294⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3614,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1216,Z4160,Z1216,Z1216⟩,(R Z1901 u69 69),Z2632⟩,⟨⟨Z453,Z3833,Z453,Z453⟩,Z1419,(R u57 Z2081 57),Z2788⟩,⟨⟨(R Z791 u76 76),Z3946,(R Z791 u76 76),(R Z791 u76 76)⟩,Z1530,Z2303,(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z1037,Z4060,Z1037,Z1037⟩,Z1687,(R u43 Z2399 43),Z3320⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3661,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1277,(R u70 Z1946 70),(R u52 Z2656 52)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3874,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1454,Z2150,Z2821⟩,⟨⟨Z849,Z3983,Z849,Z849⟩,Z1570,Z2331,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u6 Z1074 6),Z4093,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1746,(R Z2456 u64 64),Z3375⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3719,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1319 u122 122),(R u71 Z1988 71),Z2722⟩,⟨⟨(R u6 Z647 6),Z3900,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1485,(R u43 Z2191 43),(R u56 Z2862 56)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4003,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R Z1610 u64 64),Z2354,(R Z3232 u64 64)⟩,⟨⟨(R u7 Z1113 7),Z4112,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1800,Z2487,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1163,Z4145,Z1163,Z1163⟩,(R Z1874 u5 5),Z2548⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3776,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1393,Z2042,(R u56 Z2755 56)⟩,⟨⟨(R u71 Z732 71),(R Z3926 u114 114),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1514,Z2261,(R u121 Z2943 121)⟩,⟨⟨(R Z1002 u116 116),Z4045,(R Z1002 u116 116),(R Z1002 u116 116)⟩,(R u1 Z1656 1),Z2379,Z3302⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3619,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4167,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u6 Z1912 6),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R Z468 u76 76),Z3841,(R Z468 u76 76),(R Z468 u76 76)⟩,Z1430,(R u121 Z2107 121),(R (R Z2805 u114 114) u120 120)⟩,⟨⟨(R u1 Z806 1),Z3956,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1536,Z2309,(R u57 Z3106 57)⟩,⟨⟨Z1045,Z4078,Z1045,Z1045⟩,Z1707,Z2416,Z3324⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3672,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1292 u58 58),(R u70 Z1951 70),(R u56 (R u52 Z2660 52) 56)⟩,⟨⟨Z616,Z3878,Z616,Z616⟩,Z1460,Z2161,Z2844⟩,⟨⟨Z860,Z3989,Z860,Z860⟩,Z1575,Z2335,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u70 Z1086 70),Z4097,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u43 Z1760 43),(R Z2461 u64 64),Z3382⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3735,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u91 Z1350 91),(R u71 Z1997 71),Z2729⟩,⟨⟨(R u6 Z653 6),Z3906,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1490,(R u43 Z2226 43),(R u56 Z2869 56)⟩,⟨⟨Z931,Z4009,Z931,Z931⟩,Z1614,Z2359,(R Z3236 u64 64)⟩,⟨⟨(R u7 Z1126 7),Z4117,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1827,(R u57 Z2496 57),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3591,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1174,(R Z4150 u114 114),Z1174,Z1174⟩,Z1883,Z2560⟩,⟨⟨(R u65 Z411 65),Z3801,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u91 Z1403 91),(R Z2062 u120 120),Z2762⟩,⟨⟨(R u12 Z752 12),Z3930,(R u12 Z752 12),(R u12 Z752 12)⟩,Z1519,(R (R Z2272 u76 76) u107 107),(R u57 (R u43 Z3002 43) 57)⟩,⟨⟨Z1013,Z4050,Z1013,Z1013⟩,(R u65 Z1673 65),(R u43 Z2383 43),(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3635,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u121 (R u91 Z1255 91) 121),(R u6 Z1924 6),(R Z2646 u123 123)⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3860,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,Z1438,Z2124,(R u56 Z2810 56)⟩,⟨⟨(R u65 Z824 65),(R Z3966 u114 114),(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1555 u15 15) u27 27),Z2320,(R u57 Z3116 57)⟩,⟨⟨(R Z1054 u69 69),(R Z4083 u114 114),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1718,(R Z2429 u107 107),Z3333⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3707,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1296,(R u7 Z1965 7),(R u56 (R u52 Z2664 52) 56)⟩,⟨⟨Z625,Z3882,Z625,Z625⟩,Z1471,(R Z2167 u122 122),Z2849⟩,⟨⟨Z876,Z3993,Z876,Z876⟩,Z1584,Z2340,Z3204⟩,⟨⟨(R u70 Z1095 70),Z4102,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1775,Z2467,Z3388⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3746,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u91 (R Z1371 u75 75) 91) u123 123),(R u71 Z2003 71),Z2736⟩,⟨⟨(R u70 Z668 70),Z3912,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1494,(R u43 (R u12 Z2230 12) 43),(R u57 Z2919 57)⟩,⟨⟨(R u91 Z939 91),Z4013,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1626,Z2363,Z3247⟩,⟨⟨Z1132,Z4122,Z1132,Z1132⟩,(R Z1848 u116 116),(R u57 Z2503 57),Z3509⟩⟩⟩,⟨⟨⟨⟨Z35,Z3598,Z35,Z35⟩,⟨Z1200,Z4155,Z1200,Z1200⟩,Z1890,(R u52 Z2601 52)⟩,⟨⟨(R u12 Z433 12),Z3823,(R u12 Z433 12),(R u12 Z433 12)⟩,(R u91 Z1410 91),(R u57 Z2070 57),(R u56 Z2767 56)⟩,⟨⟨Z769,Z3936,Z769,Z769⟩,Z1525,Z2283,Z3052⟩,⟨⟨(R Z1027 u5 5),Z4055,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1681 65),Z2390,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3645,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u121 Z1261 121),(R u70 Z1938 70),(R u52 Z2651 52)⟩,⟨⟨(R u12 Z553 12),Z3864,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1448,(R Z2142 u58 58),(R u56 Z2814 56)⟩,⟨⟨(R u65 Z834 65),Z3976,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u91 Z1565 91),(R Z2327 u125 125),(R u57 Z3123 57)⟩,⟨⟨(R u6 Z1063 6),Z4088,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1742 u114 114),(R Z2434 u107 107),Z3341⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3713,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1309,(R u7 Z1974 7),Z2707⟩,⟨⟨(R u6 Z635 6),Z3886,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1479 u125 125),(R u43 (R u11 Z2179 11) 43),(R Z2855 u120 120)⟩,⟨⟨(R Z896 u114 114),Z3999,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1595,Z2345,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z1102 70),Z4107,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1796 u107 107),Z2483,Z3434⟩⟩,⟨⟨⟨Z315,Z3760,Z315,Z315⟩,Z1375,Z2016,Z2745⟩,⟨⟨(R u70 Z677 70),Z3916,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1500,Z2234,(R u57 Z2923 57)⟩,⟨⟨(R u52 Z958 52),Z4035,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1638,Z2368,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z1146 71),Z4135,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1852,(R u121 Z2525 121),Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3563,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u71 Z1155 71),Z4141,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1863,(R Z2537 u114 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3773,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1390,Z2033,(R Z2752 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3923,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1511,(R u12 Z2241 12),(R u57 Z2928 57)⟩,⟨⟨(R Z999 u116 116),(R Z4041 u114 114),(R Z999 u116 116),(R Z999 u116 116)⟩,(R u1 Z1649 1),Z2376,Z3296⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3615,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u57 Z1223 57),Z4161,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1904 u69 69),Z2633⟩,⟨⟨Z454,Z3835,Z454,Z454⟩,(R Z1427 u76 76),(R u121 Z2096 121),(R (R Z2800 u114 114) u120 120)⟩,⟨⟨Z792,Z3948,Z792,Z792⟩,Z1531,Z2304,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z1039,Z4061,Z1039,Z1039⟩,Z1693,Z2410,Z3321⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3663,(R u6 Z260 6),(R u6 Z260 6)⟩,Z1286,(R u70 Z1947 70),(R u52 Z2657 52)⟩,⟨⟨Z609,Z3875,Z609,Z609⟩,Z1456,Z2154,Z2823⟩,⟨⟨Z854,Z3984,Z854,Z854⟩,(R u91 Z1571 91),Z2332,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u6 Z1076 6),Z4094,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u43 Z1748 43),(R Z2458 u64 64),Z3376⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3721,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,(R Z1320 u122 122),(R u71 Z1991 71),Z2723⟩,⟨⟨(R u6 Z648 6),Z3901,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1486,Z2223,(R u56 Z2863 56)⟩,⟨⟨(R u91 Z926 91),Z4004,(R u91 Z926 91),(R u91 Z926 91)⟩,(R Z1611 u64 64),Z2356,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z1120 7),Z4114,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u52 Z1802 52),Z2488,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3569,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1164,Z4146,Z1164,Z1164⟩,(R Z1875 u5 5),Z2551⟩,⟨⟨(R u65 Z399 65),Z3778,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u12 Z1394 12),Z2048,Z2758⟩,⟨⟨(R Z735 u75 75),Z3927,(R Z735 u75 75),(R Z735 u75 75)⟩,Z1516,Z2263,(R u121 Z2944 121)⟩,⟨⟨(R Z1003 u116 116),Z4046,(R Z1003 u116 116),(R Z1003 u116 116)⟩,(R u1 Z1659 1),Z2380,Z3303⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3620,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 Z1249 121),(R u6 Z1918 6),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R Z469 u76 76),Z3854,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1431,(R u121 Z2109 121),Z2806⟩,⟨⟨(R u1 Z809 1),Z3958,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1538,Z2311,(R u57 Z3110 57)⟩,⟨⟨Z1048,Z4079,Z1048,Z1048⟩,Z1710,Z2418,Z3327⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3684,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1293 u58 58),Z1952,(R u52 Z2661 52)⟩,⟨⟨Z618,Z3879,Z618,Z618⟩,Z1462,(R Z2164 u122 122),Z2845⟩,⟨⟨Z863,Z3990,Z863,Z863⟩,Z1576,Z2336,Z3198⟩,⟨⟨(R u70 Z1089 70),Z4099,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u43 Z1763 43),Z2462,Z3384⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3737,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u91 Z1353 91),(R u71 Z1999 71),Z2730⟩,⟨⟨(R u70 Z661 70),Z3907,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1491,(R u43 (R u12 Z2227 12) 43),(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨(R u91 Z933 91),Z4010,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1617,Z2360,Z3237⟩,⟨⟨(R u7 Z1127 7),Z4118,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1840,(R u57 Z2497 57),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3593,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u56 Z1178 56),(R Z4151 u114 114),(R u56 Z1178 56),(R u56 Z1178 56)⟩,Z1884,(R Z2566 u58 58)⟩,⟨⟨(R u65 Z412 65),Z3803,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u91 Z1405 91),(R Z2063 u120 120),(R u56 Z2764 56)⟩,⟨⟨Z755,Z3933,Z755,Z755⟩,Z1520,(R (R Z2274 u76 76) u107 107),(R u57 Z3010 57)⟩,⟨⟨Z1019,Z4051,Z1019,Z1019⟩,(R u65 Z1675 65),Z2385,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3641,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u121 (R u91 Z1257 91) 121),(R u6 Z1925 6),(R u56 (R u52 Z2648 52) 56)⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3861,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1440,(R Z2138 u58 58),(R u56 Z2811 56)⟩,⟨⟨(R u65 Z828 65),Z3968,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u91 Z1561 91),(R Z2323 u125 125),(R u57 Z3117 57)⟩,⟨⟨(R Z1056 u69 69),Z4084,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1721,(R Z2430 u107 107),Z3335⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3708,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1301,(R u7 Z1967 7),(R u56 (R u52 Z2665 52) 56)⟩,⟨⟨(R Z627 u69 69),Z3883,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1476 u125 125),(R Z2168 u122 122),Z2850⟩,⟨⟨Z882,Z3994,Z882,Z882⟩,Z1587,Z2341,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u70 Z1097 70),Z4104,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1778,Z2469,Z3390⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3756,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R u91 (R Z1372 u75 75) 91) u123 123),(R u71 Z2004 71),Z2738⟩,⟨⟨(R u70 Z673 70),Z3913,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1496,(R u43 Z2231 43),(R u57 Z2920 57)⟩,⟨⟨(R u91 Z942 91),Z4014,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1635,Z2365,Z3257⟩,⟨⟨(R u71 Z1139 71),Z4132,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1849 u116 116),(R u57 Z2505 57),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3602,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z1212 u120 120),Z4156,(R Z1212 u120 120),(R Z1212 u120 120)⟩,Z1892,(R u52 Z2603 52)⟩,⟨⟨(R u12 Z434 12),Z3827,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1412,(R u57 Z2072 57),(R u56 Z2768 56)⟩,⟨⟨(R Z786 u76 76),Z3937,(R Z786 u76 76),(R Z786 u76 76)⟩,Z1526,Z2297,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R Z1029 u5 5),(R Z4056 u114 114),(R Z1029 u5 5),(R Z1029 u5 5)⟩,(R u65 Z1682 65),(R u43 Z2393 43),Z3317⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3651,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1269,(R u70 Z1940 70),(R u56 (R u52 Z2652 52) 56)⟩,⟨⟨Z580,Z3866,Z580,Z580⟩,Z1450,(R Z2143 u58 58),(R u56 Z2815 56)⟩,⟨⟨Z840,Z3978,Z840,Z840⟩,(R u91 Z1566 91),(R Z2328 u125 125),(R u57 Z3124 57)⟩,⟨⟨(R u6 Z1067 6),Z4089,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1743 u114 114),Z2435,Z3352⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3715,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1312,(R u7 Z1977 7),Z2710⟩,⟨⟨(R u6 Z638 6),Z3896,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1480 u125 125),(R u43 (R u11 Z2180 11) 43),(R Z2856 u120 120)⟩,⟨⟨(R Z897 u114 114),Z4000,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1598,Z2346,Z3211⟩,⟨⟨(R u70 Z1103 70),Z4108,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1797 u107 107),Z2484,Z3436⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3761,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1386,(R u56 Z2019 56),(R Z2747 u125 125)⟩,⟨⟨(R u70 Z679 70),Z3917,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1502,Z2235,(R u57 Z2924 57)⟩,⟨⟨Z972,Z4036,Z972,Z972⟩,Z1639,Z2369,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u71 Z1148 71),Z4137,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1853,(R u121 Z2528 121),Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1156 71),Z4142,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1866,(R u52 Z2544 52)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3774,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u12 Z1391 12),Z2038,Z2753⟩,⟨⟨(R u71 Z726 71),Z3924,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1512,(R u12 Z2242 12),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R Z1000 u116 116),Z4042,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u1 Z1650 1),Z2377,Z3297⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3616,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u57 Z1225 57),Z4165,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1905,Z2636⟩,⟨⟨Z457,Z3837,Z457,Z457⟩,Z1428,(R u121 Z2098 121),(R (R Z2801 u114 114) u120 120)⟩,⟨⟨(R u1 Z798 1),Z3952,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1533,Z2306,(R (R (R Z3102 u116 116) u122 122) u123 123)⟩,⟨⟨Z1041,Z4062,Z1041,Z1041⟩,Z1698,Z2411,Z3322⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3665,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1290,(R u70 Z1949 70),(R u56 (R u52 Z2658 52) 56)⟩,⟨⟨Z610,Z3876,Z610,Z610⟩,Z1457,Z2156,Z2824⟩,⟨⟨Z856,Z3987,Z856,Z856⟩,(R u91 Z1572 91),Z2333,(R Z3182 u64 64)⟩,⟨⟨(R u6 Z1077 6),(R Z4095 u114 114),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u43 Z1751 43),(R Z2459 u64 64),Z3378⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3722,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1321 u122 122),(R u71 Z1993 71),Z2724⟩,⟨⟨(R u6 Z650 6),Z3902,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,(R u43 Z2224 43),(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z928,Z4005,Z928,Z928⟩,(R Z1612 u64 64),Z2357,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z1122 7),Z4115,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u52 Z1811 52),(R u57 Z2490 57),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1168,(R Z4147 u114 114),Z1168,Z1168⟩,Z1880,(R u52 Z2553 52)⟩,⟨⟨(R u65 Z402 65),Z3780,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u12 Z1395 12),(R Z2060 u120 120),Z2760⟩,⟨⟨Z739,Z3928,Z739,Z739⟩,Z1517,Z2266,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z1004,Z4047,Z1004,Z1004⟩,Z1661,Z2381,Z3306⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3629,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1251 121),(R u6 Z1920 6),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R Z473 u76 76),Z3858,(R Z473 u76 76),(R Z473 u76 76)⟩,Z1434,(R Z2112 u107 107),(R u56 Z2807 56)⟩,⟨⟨(R u1 Z811 1),Z3962,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1543,Z2315,(R u57 Z3111 57)⟩,⟨⟨(R Z1051 u69 69),Z4081,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1715,Z2422,Z3328⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3689,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1294 u58 58),Z1958,(R u52 Z2662 52)⟩,⟨⟨Z619,Z3880,Z619,Z619⟩,Z1466,Z2165,Z2846⟩,⟨⟨Z868,Z3991,Z868,Z868⟩,(R u91 Z1578 91),Z2337,Z3199⟩,⟨⟨(R u70 Z1091 70),Z4100,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1769 u3 3),Z2464,Z3385⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3739,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u91 Z1359 91),(R u71 Z2000 71),Z2732⟩,⟨⟨(R u70 Z664 70),Z3908,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1492,(R u43 Z2228 43),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨(R u91 Z935 91),Z4011,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1622,Z2361,Z3245⟩,⟨⟨(R u7 Z1129 7),Z4120,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1846 u116 116),(R u57 Z2499 57),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3595,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u56 Z1181 56),(R Z4152 u114 114),(R u56 Z1181 56),(R u56 Z1181 56)⟩,Z1886,Z2594⟩,⟨⟨(R Z417 u75 75),Z3805,(R Z417 u75 75),(R Z417 u75 75)⟩,(R u91 Z1406 91),Z2064,(R u56 Z2765 56)⟩,⟨⟨(R u12 Z758 12),Z3934,(R u12 Z758 12),(R u12 Z758 12)⟩,Z1522,Z2276,(R u57 (R u43 Z3011 43) 57)⟩,⟨⟨Z1022,Z4052,Z1022,Z1022⟩,(R u65 Z1676 65),(R u43 Z2387 43),(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3642,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u121 (R u91 Z1258 91) 121),Z1926,(R u52 Z2649 52)⟩,⟨⟨(R u12 (R u11 Z534 11) 12),Z3862,(R u12 (R u11 Z534 11) 12),(R u12 (R u11 Z534 11) 12)⟩,Z1442,(R Z2140 u58 58),(R u56 Z2812 56)⟩,⟨⟨(R u65 Z830 65),Z3970,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1563,(R Z2325 u125 125),(R u57 Z3118 57)⟩,⟨⟨Z1057,Z4085,Z1057,Z1057⟩,Z1724,(R Z2431 u107 107),Z3337⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3710,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1306,(R u7 Z1968 7),(R u56 (R u52 Z2666 52) 56)⟩,⟨⟨(R Z628 u69 69),Z3884,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1477 u125 125),(R Z2169 u122 122),(R Z2853 u120 120)⟩,⟨⟨(R Z894 u114 114),Z3997,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1589,Z2342,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u70 Z1099 70),Z4105,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1784,Z2473,Z3432⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3758,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R u91 (R Z1373 u75 75) 91) u123 123),Z2005,Z2739⟩,⟨⟨(R u70 Z674 70),Z3914,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1497,(R u43 (R u12 Z2232 12) 43),(R u57 Z2921 57)⟩,⟨⟨Z947,Z4032,Z947,Z947⟩,Z1636,Z2366,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z1142 71),(R Z4133 u114 114),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1850 u116 116),(R u57 Z2506 57),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3610,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z1213 u120 120),Z4157,(R Z1213 u120 120),(R Z1213 u120 120)⟩,Z1895,(R u52 Z2604 52)⟩,⟨⟨(R u12 Z437 12),Z3829,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1414,(R u57 (R u43 Z2076 43) 57),Z2771⟩,⟨⟨(R Z787 u76 76),Z3938,(R Z787 u76 76),(R Z787 u76 76)⟩,Z1528,Z2299,Z3097⟩,⟨⟨Z1032,Z4057,Z1032,Z1032⟩,(R u65 Z1684 65),(R u43 Z2394 43),Z3318⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3654,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1271,(R u70 Z1941 70),(R u56 (R u52 Z2653 52) 56)⟩,⟨⟨Z590,Z3868,Z590,Z590⟩,Z1451,Z2144,Z2817⟩,⟨⟨Z845,Z3981,Z845,Z845⟩,(R u91 Z1567 91),Z2329,Z3158⟩,⟨⟨(R u6 Z1069 6),Z4090,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1744 u114 114),Z2437,Z3372⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3716,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1317 u122 122),(R u7 Z1978 7),Z2712⟩,⟨⟨(R u6 Z642 6),Z3898,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1481,(R u43 (R u11 Z2183 11) 43),(R Z2857 u120 120)⟩,⟨⟨Z898,(R Z4001 u114 114),Z898,Z898⟩,Z1601,Z2348,Z3227⟩,⟨⟨Z1105,Z4110,Z1105,Z1105⟩,(R Z1798 u107 107),Z2485,Z3437⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3762,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u12 Z1387 12),Z2022,(R Z2748 u125 125)⟩,⟨⟨Z682,Z3918,Z682,Z682⟩,Z1506,(R u12 Z2236 12),(R u57 Z2925 57)⟩,⟨⟨Z978,Z4037,Z978,Z978⟩,Z1640,Z2371,Z3291⟩,⟨⟨(R u71 Z1150 71),Z4138,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1857,(R u121 Z2529 121),Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2346420 ok2346420)
