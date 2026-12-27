import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2457780 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14362402902) (lf 155653) (lf 155653)) (lf 8412490009117514285188) (lf 55530505183301) (lf 130857454854342)) (node (node (lf 385055) (lf 119858042454056) (lf 385055) (lf 385055)) (lf 3020251173) (lf 12175328519692063703115) (lf 1957999)) (node (node (lf 118207768879251) (lf 14630764634) (lf 118207768879251) (lf 118207768879251)) (lf 270246767524986916) (lf 680003) (lf 3195157)) (node (lf 12684861589) (lf 855787295844155546) (lf 8389369885) (lf 3309933))) (node (node (node (lf 873787397950718084) (lf 1106046) (lf 873787397950718084) (lf 873787397950718084)) (lf 127004935774371) (lf 56630151028807) (lf 13282196222757233557544)) (node (node (lf 270353) (lf 128654940913716) (lf 270353) (lf 270353)) (lf 8707709976289488486564) (lf 7315497035) (lf 1958121)) (node (node (lf 252219172996694036) (lf 15704457322) (lf 252219172996694036) (lf 252219172996694036)) (lf 279253966913945638) (lf 1761367) (lf 3195173)) (node (lf 10671579287) (lf 103916399665325) (lf 122610245099679) (lf 1089553))) (node (node (node (lf 1237127) (lf 786449) (lf 1237127) (lf 1237127)) (lf 3837174991453258285064) (lf 7896134315035445444742) (lf 59930565173323)) (node (node (lf 10134659219) (lf 117660227125306) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 1695823) (lf 8389492828)) (node (lf 7969822190145161576584) (lf 31339772715033) (lf 122060220711062) (lf 3309881)) (node (lf 2617548835) (lf 12819292319) (lf 6913024067) (lf 14630469637))) (node (node (node (lf 630829) (lf 100065759117336) (lf 630829) (lf 630829)) (lf 10994520702001000833058) (lf 114912455614601) (lf 68726792478821)) (node (node (lf 99516339626131) (lf 13422788680) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 14966972615) (lf 3178761)) (node (lf 981886983952629915) (lf 12416622745) (lf 999920078253801626) (lf 3227975)) (node (lf 29140078370853) (lf 5570601027) (lf 15906709733) (lf 1187847)))) (node (node (node (node (lf 548883) (lf 1106016) (lf 548883) (lf 548883)) (lf 30239321546787) (lf 112713432342723) (lf 1071984270166769830)) (node (node (lf 1302673) (lf 128654135607336) (lf 1302673) (lf 1302673)) (lf 4094042157) (lf 120410282221763) (lf 69826438324271)) (node (node (lf 100615985488019) (lf 983136) (lf 100615985488019) (lf 100615985488019)) (lf 270246767524872212) (lf 5839151123) (lf 3211543)) (node (lf 2214846487) (lf 33539064504365) (lf 69825498701915) (lf 3285391))) (node (node (node (lf 303109) (lf 11275477032) (lf 303109) (lf 303109)) (lf 100617059360931) (lf 98530627489893313900199942) (lf 15638257865)) (node (node (lf 1319057) (lf 102266795671606) (lf 1319057) (lf 1319057)) (lf 3154468903) (lf 6241755205) (lf 1941713)) (node (node (lf 88520954929301) (lf 1032312) (lf 88520954929301) (lf 88520954929301)) (lf 279253416822489110) (lf 51682885648454) (lf 3309863)) (node (lf 14966579351) (lf 1564735) (lf 122609909481630) (lf 11274616837))) (node (node (node (lf 40134926082057) (lf 15435874321) (lf 40134926082057) (lf 40134926082057)) (lf 101716168335525) (lf 40136939708425) (lf 495455339820105770)) (node (node (lf 1220629) (lf 126456320278586) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 6375989323) (lf 8523726942)) (node (lf 10404368998033204142098) (lf 66524279119913) (lf 14564262040) (lf 3162431)) (node (lf 2886000675) (lf 1564861) (lf 106993846205060452603936802) (lf 15301640197))) (node (node (node (lf 1679505) (lf 10201333784) (lf 1679505) (lf 1679505)) (lf 129204361732267) (lf 128107668906181) (lf 68726792478765)) (node (node (lf 1237015) (lf 125358687682646) (lf 1237015) (lf 1237015)) (lf 3691405331) (lf 1712209) (lf 3195149)) (node (lf 6241361947) (lf 34638710399027) (lf 1810525) (lf 3342667)) (node (lf 88253503491431971867082756) (lf 5570650179) (lf 15369543845) (lf 10201653272)))) (node (node (node (node (lf 1335429) (lf 15436144742) (lf 1335429) (lf 1335429)) (lf 56628540153895) (lf 918844288368394372) (lf 57731273498697)) (node (node (lf 1433735) (lf 100067638165556) (lf 1433735) (lf 1433735)) (lf 7315365933) (lf 129206509461699) (lf 13503584176538449985582)) (node (node (lf 6715326495144419672198) (lf 128658162139236) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846777897163456660) (lf 6241804309) (lf 3195163)) (node (lf 4228112411) (lf 68723570860061) (lf 69825498701855) (lf 3187075))) (node (node (node (lf 1351813) (lf 12215001142) (lf 1351813) (lf 1351813)) (lf 6715398561535624495238) (lf 127007083520195) (lf 15638241449)) (node (node (lf 1543675923) (lf 12214599734) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 13758980293) (lf 1071986469257216176)) (node (lf 88520954929289) (lf 104465954168982) (lf 423386199232135190) (lf 3178801)) (node (lf 53328528793625) (lf 69823216672815) (lf 53332622934048) (lf 12214255621))) (node (node (node (lf 110512261243017) (lf 983057) (lf 110512261243017) (lf 110512261243017)) (lf 6789194545579406164104) (lf 468418346611163204) (lf 130307900137643)) (node (node (lf 3556941843) (lf 12483280954) (lf 3556941843) (lf 3556941843)) (lf 11879702697) (lf 7449862223) (lf 3187075)) (node (lf 120407060603027) (lf 11511308765289750265880) (lf 423388948615282714) (lf 3309887)) (node (lf 11476967587) (lf 12685025441) (lf 59930162520101) (lf 15704342533))) (node (node (node (lf 1417373) (lf 10201530392) (lf 1417373) (lf 1417373)) (lf 102816082649251) (lf 8560226109437932765320) (lf 13429788191944845393964)) (node (node (lf 47832447000599) (lf 14362312790) (lf 47832447000599) (lf 47832447000599)) (lf 1482805) (lf 12396644407632502292496) (lf 3326221)) (node (lf 6241361941) (lf 279256166205636650) (lf 8389369947) (lf 3342673)) (node (lf 99517145063587) (lf 13624729795) (lf 61029808136231) (lf 12080701492)))) (node (node (node (node (lf 1597575) (lf 1106040) (lf 1597575) (lf 1597575)) (lf 88859811084653856798556166) (lf 1026932878649892996) (lf 57731273269289)) (node (node (lf 1695919) (lf 119858847760436) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 1053955576194228418) (lf 16040911055)) (node (node (lf 1253401) (lf 128658296356966) (lf 1253401) (lf 1253401)) (lf 34638307680295) (lf 6174687252) (lf 3211553)) (node (lf 6375858207) (lf 11658900734477227884572) (lf 69825364418639) (lf 1089543))) (node (node (node (lf 188423) (lf 13422960712) (lf 188423) (lf 188423)) (lf 8486322024707295297670) (lf 118211393151171) (lf 1925227)) (node (node (lf 1812127763) (lf 12214796342) (lf 1812127763) (lf 1812127763)) (lf 16040468655) (lf 14832771277) (lf 6577340466)) (node (lf 6789122479188201341064) (lf 1515577) (lf 122060287959238) (lf 3178809)) (node (lf 10805829785) (lf 12819325111) (lf 7181475939) (lf 13422362629))) (node (node (node (lf 237585) (lf 1032209) (lf 237585) (lf 237585)) (lf 8560118009301034123400) (lf 114912455614661) (lf 1071986469458493610)) (node (node (lf 3557007381) (lf 125357748158536) (lf 3557007381) (lf 3557007381)) (lf 1450157) (lf 16040730831) (lf 3260675)) (node (lf 120409073901723) (lf 12416639145) (lf 122610379350171) (lf 3227973)) (node (lf 24741763391523) (lf 855787295642878112) (lf 486445941139456068) (lf 1015813))) (node (node (node (lf 647185) (lf 100066832859176) (lf 647185) (lf 647185)) (lf 837765199746654370) (lf 1663051) (lf 130307900350669)) (node (node (lf 84023517438318590189256710) (lf 126458467762266) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 29140480991253) (lf 14027432137) (lf 3260687)) (node (lf 12684861595) (lf 103916399583387) (lf 6510321693) (lf 3260777)) (node (lf 99517413531813) (lf 55530236715075) (lf 495453140528185382) (lf 12483354682))))) (node (node (node (node (node (lf 155655) (lf 14630469639) (lf 155655) (lf 155655)) (lf 8412526037914533249156) (lf 6778593349) (lf 130857454854310)) (node (node (lf 647199) (lf 11275075624) (lf 647199) (lf 647199)) (lf 4094009387) (lf 113813212455107) (lf 69826438324327)) (node (node (lf 100615985504407) (lf 15301640288) (lf 100615985504407) (lf 100615985504407)) (lf 270246767524986900) (lf 679955) (lf 3227925)) (node (lf 14832345237) (lf 103366643761306) (lf 14832730268) (lf 3342701))) (node (node (node (lf 1089541) (lf 10200743953) (lf 1089541) (lf 1089541)) (lf 100617059377319) (lf 56630687899719) (lf 15638257893)) (node (node (lf 401425) (lf 12080578612) (lf 401425) (lf 401425)) (lf 1433647) (lf 5436448837) (lf 16040927409)) (node (node (lf 252215324504653832) (lf 15704490090) (lf 252215324504653832) (lf 252215324504653832)) (lf 279253966913945622) (lf 52232641470535) (lf 3227941)) (node (lf 12819095707) (lf 103916399665309) (lf 122610177982670) (lf 1187973))) (node (node (node (lf 1368199) (lf 1187936) (lf 1368199) (lf 1368199)) (lf 3837174995301750325256) (lf 8486430125394151096454) (lf 59930565173291)) (node (node (lf 10403094675) (lf 119859250413626) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 5436465223) (lf 8389492796)) (node (lf 7969822190145161560200) (lf 66524279136297) (lf 119311441666201) (lf 3178813)) (node (lf 2885984291) (lf 105015911309487) (lf 6913024035) (lf 14630821978))) (node (node (node (lf 9887797121271134814212) (lf 102264782405656) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 10994736874783114616866) (lf 128107668906183) (lf 59930565189709)) (node (node (lf 99516339658901) (lf 13422805064) (lf 99516339658901) (lf 99516339658901)) (lf 3557187603) (lf 16040714439) (lf 3211529)) (node (lf 1286173) (lf 12416524441) (lf 122060556427418) (lf 3342663)) (node (lf 55528357437477) (lf 6644342851) (lf 15638241477) (lf 1105937)))) (node (node (node (node (lf 548899) (lf 15301640199) (lf 548899) (lf 548899)) (lf 56627600613411) (lf 125907571876035) (lf 130857387475110)) (node (node (lf 1433745) (lf 11275272232) (lf 1433745) (lf 1433745)) (lf 7315267629) (lf 129206375243971) (lf 69826438291535)) (node (node (lf 118208171532435) (lf 1015904) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 6107586627) (lf 3227927)) (node (lf 4228128799) (lf 33539064504349) (lf 69825498701911) (lf 3309935))) (node (node (node (lf 565253) (lf 12080021521) (lf 565253) (lf 565253)) (lf 127005338427555) (lf 98531217785703672605851654) (lf 15638257833)) (node (node (lf 1450129) (lf 109963377180726) (lf 1450129) (lf 1450129)) (lf 4228243499) (lf 7315497029) (lf 1941681)) (node (node (lf 84122774184073) (lf 1032316) (lf 84122774184073) (lf 84122774184073)) (lf 101717107859607) (lf 51682885648406) (lf 3162411)) (node (lf 14966841503) (lf 69823216705591) (lf 53332690051153) (lf 11275378728))) (node (node (node (lf 79790579942186610048679940) (lf 15436226662) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 92919941079177) (lf 57729796874311) (lf 495455339819909162)) (node (node (lf 29138736029715) (lf 128655343566906) (lf 29138736029715) (lf 29138736029715)) (lf 1369121227842879504) (lf 7449731147) (lf 8523726910)) (node (lf 102815008792731) (lf 66524279119897) (lf 1794139) (lf 3211583)) (node (lf 6644129827) (lf 1564857) (lf 1876069) (lf 15301910628))) (node (node (node (lf 1286277) (lf 125354526933016) (lf 1286277) (lf 1286277)) (lf 102815948431523) (lf 128107668971721) (lf 68726792429645)) (node (node (lf 30238247673875) (lf 126458199326806) (lf 30238247673875) (lf 30238247673875)) (lf 3959840803) (lf 53331750412361) (lf 3244301)) (node (lf 2214830101) (lf 34638710399019) (lf 6510321755) (lf 3178833)) (node (lf 88255274378863047984037892) (lf 3615931174303144902723) (lf 1062977070777794724) (lf 11274616839)))) (node (node (node (node (lf 1597573) (lf 15704342535) (lf 1597573) (lf 1597573)) (lf 56628540137507) (lf 8412634141899923931268) (lf 57731273498665)) (node (node (lf 1695879) (lf 102266661453876) (lf 1695879) (lf 1695879)) (lf 11611234469) (lf 129207314800843) (lf 16040943847)) (node (node (lf 7895918115861830975622) (lf 15301804132) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 5570600981) (lf 3244315)) (node (lf 6375596059) (lf 68723570810925) (lf 69825364451415) (lf 3219847))) (node (node (node (lf 1613957) (lf 12482723857) (lf 1613957) (lf 1613957)) (lf 8486285992611741450374) (lf 118211393167559) (lf 128108474212521)) (node (node (lf 1812111379) (lf 125356540198966) (lf 1812111379) (lf 1812111379)) (lf 7449600047) (lf 14832738507) (lf 811091)) (node (lf 119307817394327) (lf 101167352037526) (lf 122610110881943) (lf 3211569)) (node (lf 53328528777241) (lf 69823216672799) (lf 53332622835744) (lf 12214902838))) (node (node (node (lf 6198790635083801870468) (lf 1187960) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118009301034123428) (lf 468414498119122952) (lf 131407411765419)) (node (node (lf 29139004497941) (lf 117661166649416) (lf 29139004497941) (lf 29139004497941)) (lf 1450159) (lf 14027448523) (lf 3195139)) (node (lf 120409073885339) (lf 12416639157) (lf 423388948615217178) (lf 3350935)) (node (lf 11476983971) (lf 1548465) (lf 59930430971973) (lf 15704563818))) (node (node (node (lf 1679517) (lf 10201563160) (lf 1679517) (lf 1679517)) (lf 129204361715875) (lf 8560262138234951729288) (lf 15906726117)) (node (node (lf 47832446984211) (lf 14362329174) (lf 47832446984211) (lf 47832446984211)) (lf 31339638579221) (lf 114912858317001) (lf 3162383)) (node (lf 6241624093) (lf 279256166205636634) (lf 68725718605853) (lf 3318163)) (node (lf 125905424130211) (lf 111063963566275) (lf 495453140528414790) (lf 12214255623)))) (node (node (node (node (lf 1335443) (lf 1015815) (lf 1335443) (lf 1335443)) (lf 88859811120685952352403462) (lf 1630279) (lf 66527500738633)) (node (node (lf 927837191354318982) (lf 12080382004) (lf 927837191354318982) (lf 927837191354318982)) (lf 12684992677) (lf 1679437) (lf 16040911023)) (node (node (lf 18143619768341) (lf 15436021862) (lf 18143619768341) (lf 18143619768341)) (lf 34638307680279) (lf 5503483924) (lf 3277089)) (node (lf 10805829787) (lf 12685107381) (lf 69825364418591) (lf 1106053))) (node (node (node (lf 319495) (lf 14362001425) (lf 319495) (lf 319495)) (lf 1384489) (lf 127007486173379) (lf 61030211084387)) (node (node (lf 3422740499) (lf 12214829110) (lf 3422740499) (lf 3422740499)) (lf 11745452199) (lf 14832738501) (lf 1876149)) (node (lf 7969714099905612644488) (lf 31339772813353) (lf 122060287959190) (lf 3211577)) (node (lf 10805813401) (lf 12819325103) (lf 6778806339) (lf 13422862408))) (node (node (node (lf 237573) (lf 1187966) (lf 237573) (lf 237573)) (lf 8560118009301034107016) (lf 119310502125765) (lf 129758144315562)) (node (node (lf 83417800140907063963435012) (lf 126457259802696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1450153) (lf 13893198023) (lf 3293443)) (node (lf 120409073868947) (lf 12416639129) (lf 121510733373595) (lf 3342661)) (node (lf 29139809902627) (lf 1597507) (lf 486445941139456036) (lf 1089660))) (node (node (node (lf 253959) (lf 102265856147496) (lf 253959) (lf 253959)) (lf 1053937981860438178) (lf 58829979607107) (lf 15906676941)) (node (node (lf 84023517546408279781031942) (lf 128657491050586) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33538930286629) (lf 941365585509941392) (lf 3293455)) (node (lf 14832345243) (lf 105015911211163) (lf 68725987057741) (lf 3178861)) (node (lf 125905692598437) (lf 5167947843) (lf 495452590436827174) (lf 13422362631))))) (node (node (node (node (node (lf 286727) (lf 14630838362) (lf 286727) (lf 286727)) (lf 8412526040113556504708) (lf 6778626117) (lf 1071984270166769830)) (node (node (lf 647215) (lf 125355600674856) (lf 647215) (lf 647215)) (lf 7315234859) (lf 120410416455883) (lf 61030076833839)) (node (node (lf 118208171548823) (lf 15435874400) (lf 118208171548823) (lf 118208171548823)) (lf 252230719546621972) (lf 6107619411) (lf 3277077)) (node (lf 14832607389) (lf 104466155389082) (lf 1826911) (lf 3162479))) (node (node (node (lf 73733) (lf 10201735192) (lf 73733) (lf 73733)) (lf 127005338443943) (lf 56630687883331) (lf 128108608659657)) (node (node (lf 663569) (lf 12080611380) (lf 663569) (lf 663569)) (lf 4228259887) (lf 6241787981) (lf 1958097)) (node (node (lf 252219172996694024) (lf 15704506474) (lf 252219172996694024) (lf 252219172996694024)) (lf 252231819058266134) (lf 47834326425623) (lf 3309861)) (node (lf 14966579355) (lf 12685058221) (lf 122610177982622) (lf 10200743941))) (node (node (node (lf 1630343) (lf 15301640209) (lf 1630343) (lf 1630343)) (lf 3837174995301750308872) (lf 8486466157489704943750) (lf 61030076801067)) (node (node (lf 10403111059) (lf 12483035194) (lf 10403111059) (lf 10403111059)) (lf 16040583343) (lf 6376005711) (lf 8389361724)) (node (lf 1269787) (lf 66524279136281) (lf 14564376776) (lf 3277117)) (node (lf 3422855203) (lf 105015911309471) (lf 7181459523) (lf 786437))) (node (node (node (lf 1286289) (lf 117657945423896) (lf 1286289) (lf 1286289)) (lf 10994736881380318609451) (lf 128106595147913) (lf 59930565189677)) (node (node (lf 702645114753925252) (lf 119861129461846) (lf 702645114753925252) (lf 702645114753925252)) (lf 3959873587) (lf 16040845519) (lf 3227913)) (node (lf 1946378261) (lf 833265998702641304) (lf 120960977551514) (lf 3162443)) (node (lf 55528894308389) (lf 5033746499) (lf 15638241445) (lf 1187975)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301927012) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239724216359) (lf 125907840311491) (lf 1908841)) (node (node (lf 1695889) (lf 11275305000) (lf 1695889) (lf 1695889)) (lf 4094009381) (lf 129207314784459) (lf 69826438291503)) (node (node (lf 118209782145171) (lf 1032288) (lf 118209782145171) (lf 118209782145171)) (lf 12685058197) (lf 6107586579) (lf 3277079)) (node (lf 6375612447) (lf 68723570860085) (lf 53332690001951) (lf 3342703))) (node (node (node (lf 1122437) (lf 12080783412) (lf 1122437) (lf 1122437)) (lf 127005875298467) (lf 113812943986883) (lf 128108608430249)) (node (node (lf 1712273) (lf 117659958689846) (lf 1712273) (lf 1712273)) (lf 7449468971) (lf 7315628109) (lf 1908945)) (node (lf 101715094462613) (lf 105015642742935) (lf 47834259308566) (lf 3195179)) (node (lf 8191210140627843104918) (lf 69823216705583) (lf 53332690051105) (lf 12080021509))) (node (node (node (lf 79791760533807327459983364) (lf 15704342545) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 128104984289445) (lf 44535120453641) (lf 486447590205374506)) (node (node (lf 1677893651) (lf 12483231802) (lf 1677893651) (lf 1677893651)) (lf 11879702701) (lf 6375989319) (lf 8523595838)) (node (lf 120407194837147) (lf 66524279021593) (lf 51133398278171) (lf 3244351)) (node (lf 3615787041520735256611) (lf 1564849) (lf 59930430972003) (lf 15435874309))) (node (node (node (lf 1417349) (lf 126454038577176) (lf 1417349) (lf 1417349)) (lf 129204227498147) (lf 8560262142083443769540) (lf 68726792429613)) (node (node (lf 47830433718291) (lf 128657222615126) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 53331750395977) (lf 3260685)) (node (lf 4093911069) (lf 33539064487963) (lf 53332555817037) (lf 3211601)) (node (lf 88255274414894044026257412) (lf 13356277955) (lf 1892455) (lf 11275395112)))) (node (node (node (node (lf 1204359) (lf 15704580202) (lf 1204359) (lf 1204359)) (lf 56628540203047) (lf 1026930679425286276) (lf 66527500755017)) (node (node (lf 1433759) (lf 109963242962996) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 129207314768067) (lf 16040943823)) (node (node (lf 7896026205551489900678) (lf 15301836900) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638441930791) (lf 6241689621) (lf 3277083)) (node (lf 4228112407) (lf 68723570810909) (lf 69825364451407) (lf 57349))) (node (node (node (lf 1105927) (lf 12483436602) (lf 1105927) (lf 1105927)) (lf 8486322021408760414342) (lf 127007486189767) (lf 15638012073)) (node (node (lf 3422724115) (lf 126456051843126) (lf 3422724115) (lf 3422724115)) (lf 11879702699) (lf 15906480331) (lf 811059)) (node (lf 119309428007063) (lf 855785096552431766) (lf 119311441649815) (lf 3309873)) (node (lf 10625473221738958618640) (lf 11732412989545260630046) (lf 53332488618016) (lf 12482723845))) (node (node (node (lf 7379382255801213173892) (lf 1015825) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560081976655523119240) (lf 468418346611163144) (lf 130857723322570)) (node (node (lf 1946361877) (lf 119860189937736) (lf 1946361877) (lf 1946361877)) (lf 11879686313) (lf 14027448519) (lf 3219847)) (node (lf 102815008776339) (lf 101717107974313) (lf 414381199000682522) (lf 3178821)) (node (lf 93469629776035) (lf 1548449) (lf 59930430971941) (lf 983045))) (node (node (node (lf 1679533) (lf 10201579544) (lf 1679533) (lf 1679533)) (lf 129205167055019) (lf 8560262142083443769480) (lf 15906726093)) (node (node (lf 47832447049751) (lf 14630518874) (lf 47832447049751) (lf 47832447049751)) (lf 33538661834789) (lf 14027448525) (lf 3211535)) (node (lf 10805813403) (lf 270248416591036442) (lf 6510321741) (lf 3342687)) (node (lf 99517413499043) (lf 1613893) (lf 495453140528414758) (lf 12214919222)))) (node (node (node (node (lf 1597587) (lf 1106044) (lf 1597587) (lf 1597587)) (lf 96218610196643) (lf 47833655337027) (lf 66527500738601)) (node (node (lf 1187857) (lf 125356405981236) (lf 1187857) (lf 1187857)) (lf 15906218149) (lf 5167996997) (lf 131407411994831)) (node (node (lf 18143619768329) (lf 15436054630) (lf 18143619768329) (lf 18143619768329)) (lf 30239992635415) (lf 50583038361620) (lf 3293473)) (node (lf 10805829783) (lf 12685107373) (lf 105784551419033653416149022) (lf 139269))) (node (node (node (lf 581639) (lf 14362484822) (lf 581639) (lf 581639)) (lf 2066251531580122365960) (lf 127008023044291) (lf 61030211084363)) (node (node (lf 5570224147) (lf 12214845494) (lf 5570224147) (lf 5570224147)) (lf 12819226795) (lf 15906480325) (lf 1867956)) (node (lf 7969822190145161576596) (lf 31339772813337) (lf 118761685827734) (lf 3227961)) (node (lf 725166411895472272) (lf 12819325087) (lf 6778806307) (lf 14362001413))) (node (node (node (lf 368669) (lf 92369177608216) (lf 368669) (lf 368669)) (lf 1400875) (lf 128106595147973) (lf 130857655943338)) (node (node (lf 86321931657363) (lf 128656283091016) (lf 86321931657363) (lf 86321931657363)) (lf 3691421747) (lf 14966972619) (lf 3326211)) (node (lf 837756402579759250) (lf 101717107875993) (lf 122610245001371) (lf 3162439)) (node (lf 55528088969251) (lf 4765294659) (lf 468429893160960036) (lf 1032197))) (node (node (node (lf 385031) (lf 109962437656616) (lf 385031) (lf 385031)) (lf 1053944578930204834) (lf 12175256455500821782594) (lf 15906676909)) (node (node (lf 87421443301523) (lf 14630715482) (lf 87421443301523) (lf 87421443301523)) (lf 33538930286613) (lf 712787) (lf 3326223)) (node (lf 10805813397) (lf 104466222637226) (lf 68725987057693) (lf 3195245)) (node (lf 125906229502117) (lf 6778560579) (lf 128108608413863) (lf 13422878792))))) (node (node (node (node (node (lf 286739) (lf 786439) (lf 286739) (lf 286739)) (lf 1368103) (lf 97926681079912863791333380) (lf 127558852591782)) (node (node (lf 9961593105864873607174) (lf 126455112319016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703013) (lf 129206509478091) (lf 69826438324303)) (node (node (lf 118209782161559) (lf 15704342624) (lf 118209782161559) (lf 118209782161559)) (lf 270245118056103956) (lf 5839151171) (lf 3162391)) (node (lf 1302559) (lf 1548349) (lf 53332690034775) (lf 3211631))) (node (node (node (lf 172037) (lf 11274616849) (lf 172037) (lf 172037)) (lf 127005875314855) (lf 56630687948871) (lf 128108608659625)) (node (node (lf 1187977) (lf 12080627764) (lf 1187977) (lf 1187977)) (lf 7449485359) (lf 7315529805) (lf 1941737)) (node (node (lf 252219172996677640) (lf 1015928) (lf 252219172996677640) (lf 252219172996677640)) (lf 279253966913847318) (lf 52232641372183) (lf 3227943)) (node (lf 12819095703) (lf 12685058205) (lf 122610177917086) (lf 10201636888))) (node (node (node (lf 1122313) (lf 15302008932) (lf 1122313) (lf 1122313)) (lf 97318121824421) (lf 1646665) (lf 495455339820105802)) (node (node (lf 84672462880915) (lf 125356808634426) (lf 84672462880915) (lf 84672462880915)) (lf 8781505959783715651750) (lf 7449747535) (lf 69826438225983)) (node (lf 10404224882845128286226) (lf 31339638497305) (lf 14564376728) (lf 3309885)) (node (lf 6644080675) (lf 860289795624386718) (lf 7181459491) (lf 1089632))) (node (node (node (lf 1417361) (lf 119856968712216) (lf 1417361) (lf 1417361)) (lf 102816082665643) (lf 119311039013061) (lf 68726792478797)) (node (node (lf 810733704834072708) (lf 14362083414) (lf 810733704834072708) (lf 810733704834072708)) (lf 3691405347) (lf 8781650092566125297862) (lf 3178765)) (node (lf 4093878299) (lf 1531963) (lf 122060489179290) (lf 3195211)) (node (lf 55528894341157) (lf 5570617411) (lf 128108474179749) (lf 10200743943)))) (node (node (node (node (lf 1204357) (lf 15435874311) (lf 1204357) (lf 1204357)) (lf 56628003282983) (lf 125907840344261) (lf 66527500755045)) (node (node (lf 1302663) (lf 11275321384) (lf 1302663) (lf 1302663)) (lf 7315234853) (lf 120410416439491) (lf 13503516619794991923246)) (node (node (lf 118209782210711) (lf 126459138850916) (lf 118209782210711) (lf 118209782210711)) (lf 12148056213) (lf 6241804357) (lf 3162395)) (node (lf 2080595991) (lf 68723570860077) (lf 69825498701903) (lf 3252619))) (node (node (node (lf 1220741) (lf 12214255633) (lf 1220741) (lf 1220741)) (lf 127005875364007) (lf 118210990497987) (lf 15638241481)) (node (node (lf 1204243) (lf 119858981978166) (lf 1204243) (lf 1204243)) (lf 4228243495) (lf 14027432139) (lf 1908913)) (node (lf 119307280507029) (lf 104465954168998) (lf 51682885550102) (lf 3309867)) (node (lf 1318945) (lf 69823216705567) (lf 53332622934096) (lf 12080685108))) (node (node (node (lf 79791760605864921497911300) (lf 15704662122) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 128105521225897) (lf 44535120437257) (lf 495454789460115498)) (node (node (lf 1946329107) (lf 12483264570) (lf 1946329107) (lf 1946329107)) (lf 11879702697) (lf 7449731143) (lf 3162371)) (node (lf 102814874558611) (lf 11511025036863824265240) (lf 423388948615282762) (lf 3277119)) (node (lf 11208532131) (lf 1564833) (lf 59930162520133) (lf 15436128358))) (node (node (node (lf 1679493) (lf 128653061865496) (lf 1679493) (lf 1679493)) (lf 129205167038635) (lf 7969930299079227113608) (lf 13429720636300764741676)) (node (node (lf 30238650343447) (lf 14362280022) (lf 30238650343447) (lf 30238650343447)) (lf 92484965266054652776169490) (lf 12396576851988690042896) (lf 3293453)) (node (lf 4093878293) (lf 34638576115755) (lf 68725987057755) (lf 3293521)) (node (lf 95119098552483) (lf 13624713411) (lf 61029808365639) (lf 12080021511)))) (node (node (node (node (lf 1335431) (lf 983047) (lf 1335431) (lf 1335431)) (lf 88858040197222780681601030) (lf 1026932878448541828) (lf 66527500754985)) (node (node (lf 1695903) (lf 117659824472116) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 981897982156300482) (lf 16040943791)) (node (node (lf 7896026205551422750854) (lf 15301853284) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638441930775) (lf 6174687300) (lf 3178785)) (node (lf 6375596055) (lf 11658617006051033448476) (lf 69825364451359) (lf 1105925))) (node (node (node (lf 73735) (lf 13422362641) (lf 73735) (lf 73735)) (lf 8486322024707362447494) (lf 127008023060679) (lf 1049465172316979368)) (node (node (lf 5570207763) (lf 128655075131446) (lf 5570207763) (lf 5570207763)) (lf 12819243183) (lf 14027432133) (lf 679987)) (node (lf 88520954912905) (lf 104465886920854) (lf 122609976533143) (lf 3195187)) (node (lf 10625756950164884652048) (lf 11732696719070832476190) (lf 6913040483) (lf 12483338298))) (node (node (node (lf 7379454313395251101828) (lf 1187964) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118005452542083208) (lf 468418346611146760) (lf 130857723322538)) (node (node (lf 3556974613) (lf 13422559304) (lf 3556974613) (lf 3556974613)) (lf 11879686313) (lf 14966989007) (lf 3227907)) (node (lf 120407194820755) (lf 101717107974297) (lf 122610379350219) (lf 3195205)) (node (lf 1351717) (lf 1515697) (lf 59930162274341) (lf 1089656))) (node (node (node (lf 918828892453732484) (lf 98967321215016) (lf 918828892453732484) (lf 918828892453732484)) (lf 129205167022243) (lf 8560262142083443753096) (lf 15906726061)) (node (node (lf 84022336846697872777953286) (lf 125358956118106) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 33538661834773) (lf 14027448521) (lf 3244303)) (node (lf 10537361557) (lf 279255615845777434) (lf 8389402717) (lf 3309923)) (node (lf 125906229436579) (lf 4899512387) (lf 468430992672604198) (lf 12482723847)))) (node (node (node (node (lf 1597603) (lf 1032199) (lf 1597603) (lf 1597603)) (lf 100616656707747) (lf 56629748359235) (lf 66527500509225)) (node (node (lf 139273) (lf 126455917625396) (lf 139273) (lf 139273)) (lf 15906349229) (lf 6241755211) (lf 131407411994799)) (node (node (lf 18143619751945) (lf 15436071014) (lf 18143619751945) (lf 18143619751945)) (lf 34638307581975) (lf 6174572564) (lf 3178789)) (node (lf 12819112095) (lf 12685107357) (lf 122610245099727) (lf 1187845))) (node (node (node (lf 1122439) (lf 14630920282) (lf 1122439) (lf 1122439)) (lf 3837174995301750325284) (lf 127008023109831) (lf 61030211084331)) (node (node (lf 5570256915) (lf 109963645616186) (lf 5570256915) (lf 5570256915)) (lf 16040452267) (lf 15906611405) (lf 68726792364093)) (node (lf 7969822186296669536392) (lf 66524279136309) (lf 999917878962077846) (lf 3277113)) (node (lf 1335331) (lf 12819292335) (lf 7181492323) (lf 14362386518))) (node (node (node (lf 630813) (lf 98966247473176) (lf 630813) (lf 630813)) (lf 58827026554915) (lf 119311039013063) (lf 1941613)) (node (node (lf 99516071190675) (lf 13422755912) (lf 99516071190675) (lf 99516071190675)) (lf 3959857203) (lf 16040714443) (lf 3350935)) (node (lf 981871590655615122) (lf 12416622761) (lf 122060556427466) (lf 3211591)) (node (lf 55528894275619) (lf 5033730115) (lf 486445941139210276) (lf 1089662))) (node (node (node (lf 647175) (lf 117659019165736) (lf 647175) (lf 647175)) (lf 1053944579064422562) (lf 12175328513094859710530) (lf 1067481769849749676)) (node (node (lf 100615582834835) (lf 14630748250) (lf 100615582834835) (lf 100615582834835)) (lf 33538661720085) (lf 745555) (lf 3178773)) (node (lf 14832378013) (lf 104466222637210) (lf 8389369933) (lf 3244397)) (node (lf 6641602578041397330052) (lf 5167980613) (lf 131407143297191) (lf 14362001415))))))
set_option maxRecDepth 524288 in
private def p2457780 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11c24a6c38506fa05e44a6467d87360f6233dc67d0cf51d763c8875c9557089c1974aa985ca0eac1b94aa7845a0cda552c4230a5d2a8e078852e950315f454086c495430ecc2cd86cc953f110426a84e30d612a7630785f695370f040818330953316dc4f649ad808626b254bc4ff12a12a5616f82dd11512a4e0d38540952316dc2dc89188de71e443794a8f87de1262546c62914e51e163c887849517021c07b86f90f121c32544c2df06012a1e33086c0950b081c2fb4a67815a029c20d842314cd2a0e349860094cb0ea45324a8182da16c253fc5bf0d06291a4c5c681131529f61d486ca94f7035c28f4a798d02195a53bc36307b1044604487e5022229d6062837e94e702b4055865f0cc21ac4349884e94e308843014a6f8d021b2a18fc31f0bf11bde37b808694db171c35c4a6b8a0a161c51c4a698c6220a2503c34d140e20a2533c46f10712996074832294c7141451c4a619052279c4254a5f909608441924a198b6e286252ec6c507520e1c1ec4a5b87521b3252cc3b91069295e2df85f294ab0b741804a33883628ca529c12301d214f2528c1e512bd293e0f285dc949b197c2ec4a4b81ae0c12524c5b7148f08442fa4a458d261952521c0a9014e2906083835b028128fe27e89f6947b1aec4234a3b89fa14aa51cc0f10a5528de34086b0946b13f428b4a338d0217ca518c4fd0a31281e05580a706720d145034a2f845a182a516c22d0c0d28ae05580a70c1a187412d882894531a0c2f94a278b161b22512c4fd0aee1462511c2e50645288621185f6943f1a0c2fa44018802176250ec5070d9d286e33086c2943308442fb4a178a02140c4a146638b72198c20285d894230ce419282dd14211b4e3c986d2929325240434a158c9e1924250847c9427034c1814a1186be20b2507c4fd0b1614a2506c62d0c011b9e3738062940702ac0548339067e0f641dc88308da3210c4fa884f10ae15dc50186d11072216c35d882d015a02ac046808b00d2019c36086c50cbe0e1c1c688350c5e1ac434086cb0d920ea42c2858906fa20fc13d855f003e1262505c3870d8928261c686c48da3210c35d882d0f3e027422385490d821b1432f86670cd20e1c1ca80630dce1b44379885b015a02ac50486810d061ac4311884a94131f8405580a9013a1b2c36483a90332163c1ec808706b60ec44184a0784b2089c4184a0589fa27ca501c857109e211c3308a01908627fe2bb86c093fb186c4f649fb8d021b22367c6d10d9d27e635d882c93ef108c29449f580d201942c149f381ae14624f8c0d7060527be33089ed880617624f5c0870d1e1bec3b9878a8ecb1e443b249e987de12c420b49e786b22796113825893c71a6c115860293c30d6419749c7887e271a4efc4bb0821277621e89db0c02150434d8699021e026a4edc01f087a1804303869b0461276625d841693af012409349d5886a18024e9c4370a7927464b987b48573089412c82b90c05264e19f8992939f07c44e6c21d04ad272e219853c9393087c19949c78d3218024d4c62b0d61262e103860a930f161c2d84983875626ca4c0c7d10cc21f223cec99d0f791d3e3e6897d0f911c1e04383b50df21e243a7405b884617ca000c99d0faa00041a58029004e0c1435b898680031f544c587b101d21eb41a9833300020d343d482270f9a26044c1400193161ec407487ad131a1f741d4805b0f3a009c01280010f2a1b340938197138e03ec0db87070f221c5a4cfc4c51351262e3de898b0fb9266601580271331262e3d687c5004a009c3ea8345024e06bc01489c70d9a1b241d4831f07561a043da839b132e1ea44c582411392267a4cbc35f132d27260148025131609043e6861f086e1ee24e3c02b004e16b428f46fd8eea1b7e04386df0df927161c683729387056c2b349c1870e0dfa4dfc68b0d9119ee33d8076937b161436649bb8b6e17ca4dcc5b70bed26de1dc8330936b089c30149b38b161b324d8c4370c0126be34686ca935b0b0404d49ab8b1e16cc4d4c4c70d9117ee34185fa8e1f1e4438749a78d9a134436549a5810e052437a87118f261c424d1c529099e1b224d0c5930d99267e30686010f992676015802709fa146a4cdc59f0926159a4ccc5770a3d265e16d83d8932b089c19949938052009c16e830493231624366498f8b0a14ea4c6c3530661262e30b8029004a09024c4c5a10a8126063078980930f00ac013851a930b25c43d6498392fa260635d87c892fb16dc4be497f85b6094a4bec02b005217724bdc56f0d8925e616d825892ef10842f9497587520cda393c78f0e4d25ce16f89718052009c182496f8d6e146a4b6c4270a5213442f9496b886e181a3b0c78f0ec125a62df86b892cf00ac01384ff0a352596015802508a6130c22b496385be0e341804961880617724afc5b70bb52576271895c8c8f16e4330864692bb0b1404d495b8b72193a4acc86901ae226a4abc213042a24ce499800c92ab056c2b1495381e20c8a4a8c4030a2d253e1088320929b195c32e829f096a01da4a5c1d703a9252637a86d580c61b5437449478da20344367c6cf0019251606c8943801a018c36787910dcd250637987910ed524fe2fb8904927b0e6c1bf493b87561b2a49cc4370a7124de20188d6926b123c1f94933810e1b4c3c986f492631bd4043492f87de1952496c2270c0d) (q (ReplayFast.packedGroup 6 0x2dde2bc85750da92dd61a48b5385be2d4a289c6b30a2617725b9c1db03c2285a5b8c10706b60cc25b7c56b09fe27ca5b6c5010a061b3a5b5c57516ad2da627f856b12a1143628686d696cf177449884ab0da92d9633880630f052d8e424880f12912d8630f88d896bf041c29d4b5d8a161ae25adc1b50b692d66107820b126515b62b68b5789da16ba5aac10706612d4e1c481e10601086e12282430382086a5a8c56b0a312d3e1d58322969b188c3004b4b89aa13ea5a4c3af075a25225a3c4cf13d52d163c5868e9687029405085b2907f20fc00c8015002e1dca5a0c70b0ded2cfe0da86dd0e352cf62ba8b3b880a145a59cc5b1135615d44a44b37966e0d0c1a48890966f21dc19f8878966b2cd459b88f50b26239a59bc5890b16239259ac90d11e6161c4804b3385ca0c82598c4d709c211d2597c2771299119e23384690d612cb65968879069a2182596c34506862172595c3ef0ac92ca645b866111652c9e1a6804904892c9648b861d111d2c8e15f82c303a908ae115860a964322e4466881d12512c7e57c8654963b026426e865d052e09e258dc6290c012c6627084dd07e504560d48114943f16fc50f4b17920e15bc47d4b1196222c564928661122d2c4e0d2815c962324944108916959b2a4450cc6610bb1258e3cb877d104316e42ec481d87561b3240cc8c9116a0b941d58370902b245c447891f143222f22d2c0950b51168e2d280970b45204635086a70ca9015e0538056901b0434198480980e60572402c0450086182a400c5b704221ae42fb85258a4a0c923fec1d3065d1fc60e887f08ff307944b147f5892a0fca14bc655052e19723f8c29303fd1fb60f1895e8fd3183c4be40218f7e00823f2c7b30fe11f6e3ed87ec8fc71f1c3f447c38fae1f923d1c7df0fc51e5e3e987968f271eec3c947918f5e1e423c7c7a70f1d1e263e787888efb1f2c3be47798f561de23bbc7b70eed1dce3e1877281371e8c04d476f8f461dba3b3c7a10ecd00fe016803e806b1e6401a475380461d4a3cdc0311599015e016805680a700b40294055805a0152026c09f0099012e04f804a809f027c027404d806e0132025c0370095013e01b804e81371e6c04d40198032026a00bc0170135005600a809a8043200401047f18fea00823f6c81d00411fa640480208fcb206401047e3904200823cbc81500411e4e3fe80208f231fc4010478f8fd200823c4c81100411df640680208ef31fb401047778ff200823b9c80500411dbe3f280208ecf1f8c010409181220082047c08f0041011602280208087010c010403f807e008201ac03500411d4e3cb80208127024c010404180820082031c75300c500363a9800c810f1dcc04346db8ee61b6a3a4c7730edd1c763b9871c8ddb1e2437646dd8f121b7236cc7890db11cf63c487788daf1e3c36b47378f1e1cf2391c78f0e451c2e3c7870a8e071e3c38146e58f1e1b92177c79305dd1cb63c9877c8e571e4c3b347218f261cb2380c7930e411bee3c987008df31e443a446f18f221caa2e4c7770b910bbe39b82ee810f1bec04346ed8df2021a031c6f100c51bae37580628dbb1bb4031400d8dba003236dc6db00191b6636c800c8daf1b5c0064a998c222a624eec01913b9276e00c89da92af00ec4ab4a9f808a2a7a54ec5b7153917ee2df85fa961f0d6c54d4a518c26294207cc03901f10b2e05182ca836b02840da41b7814206da0f6c02903d907a601481e883d700a40f540fb807203ea07bc03901ed086601d8218842f00ec10b421b8076086a214c03d085110ae01e842a880f00ac203404d804a0132025c025009513c605284f089df0294277404f804a013a06dc02701b52b361498acc93bf00cc4ef49d980662762222c0450889110602284408887011422144158066105202bc03f00ad13ee05684fa81cb00bc07240e7805e039a029c03f00a5015601f8054837b02a40de495d808a2572089c041022504560208114846f010c11b4231808608c208bc041022d10460198410846b010c11a4239808608e2119c0430465105e0198416882700cc209441980661062102c031040908060188200840700c410141ff806207fa0cdc0a903352b3e0178ace951f12c454749e9806627a2586c05102812c2e249855e9613124c32a4b0789261a7432a4b058926139a581c3b10d952c06028814295ff1d9423e4aed82b20dfa37ac4d50c011ba65788687010e1bd43c986e915da19a4333806295fb102c1f94afb834a0dfa57cc6750cee01da57bc26f06f91bce3798086955f108c5574a578846295a57aca0b07b12bce147830095e315f4577c3950d892bb636186c1072a0e4c2bd806295d70acc158832095d30ecc573c5910d992b96069839506052b8e0b8830295c31adc19246ef80c61dcc3774adf8b2614142944add8d66176256dc5490a752b6607483248da71b4c0064ad78bf203a420d86c90b0a15023acc78f0eb12b5613a837c9583075c5604ad3870e0df2568c38701920c0a3abc7930ead2b3e061817701cd2b360e882049597014409c4ac983a60df2563c41b0c012b162b485b09587084c2e185f49583197c2f54abf8d061b2255ec4ef128325040434abb8b121b2255cc27706f92ade2c286c8956b161429c419b833605d40de4aaf955e17ca559c4390a712ac62b786c0955f1acc2964aad89ee) (ReplayFast.packedGroup 6 0x2f8643b8c0710561fbc3d6882d113e2fc42bb8be1175920b641686291809301e41688770c1a187c30b8895113e301621b89dd145a150408687909807090c12082870595300633486c297fb20ac3f787ad11362a042bb8be290470b941918b410a0602c405c88230a312f960838be5087e15025f2c35b16aa0f045f24bf987520eac5b8889097ef150c5af4a238d9a26cc2c28a23112d2fce5de88a497e3170c10585f497df0fbc2588412977b01f45de807d12552ede27f8516883b10745db4bdb816203e20e5c2a5048500960e58024976f141c2944b85871a282457886c30af619b43734b7789fa14a211ecb850479268e5bb855e80fb01f44d18b95976a24224d1c07d172a201c3e2884111062f6c2a589a3075e0eb45db4b95976a01f25c9c04908a52dde0d2856496eb06d4376871a9643187c0248be8959f08bc30549a584520cba4b9c211166513b616f84ec80fb01f448545c98c4a26c211ec2df06060dcc1b880d10326269203ec07d047a22345f98b6f17fa23f42bc85750b9108f62c488fe80fb2c8403e888d047a15e42ba89270b93035c1a386cd075a0ebc36482df16ea25cc1828b4303ca076c5fc86ef00fe26fc3438b730b9113b61c58ae2847b15e449386cd075a0ebc1a48b7512e62d0c276407d8ad20b7c2c285910b1e01f441387a90fd6222c2b18145047a21741a580d706060e245bb8beb159d08f63f587a9104e163c2c8823d159f1b2c411c37706e60a0c1568b77126108f61d58bf710f101f611e83470b5a035c03e809f024d01f62a5807c847b152c4118855124e163c16f834916ea25cc5bb823d07561fcc5f548238b56162c2c28569159e2e4c04f88231076041c29d85410a86106c41b861f08a92b3e43888ef020e158c29d8acf0a86015c083835b02720f3c5aa4b938b16163c2a5834916ea25cc5bb8b9307522fac3f38b710ffd2c861b38bef172a20745908879105e2ff45f84b9585be16442c7858b172a209c3d487eb111621e459b83ab12762e3c5a08b3315d6035c4f98931060a07045d14b95972a2fd42a5892705be2fec11ec23d007200ec19487f2847b0d244b9823c97f70eac45d4bef97de2fec4468bfd8d9a0eb41d78bfd124d2ffe0ed830497fb2fd45c58bf897f72e544464a1385be0e2c5094b958a962fd403ecbfb124e035c1a3858f0b220b7c5fc807d172a0c125fdc3ad0b1e16444938bf981ae0d1c16f8b7512e60c140ed8bad007200dc0914bef97de22325fbc58b10fe0ea45b84bef97de2fce5a1892717e31b341d683af06922dd45f8897309db206c2764bef97de2fcc5fac0a5014216d25f9c54b124e2e4e1a48973103608f61a48b9304792fc61a48b8497df162c4788bef06b621ca5f7c3a916aa21ca5f6c38f0d860a141b84beb875e0eb44984be9933e133c22a4be78cda1fb25a7c2e5169d2f961df8b5a97c71b341d683af0d8a1b042d78b8b071e129c4a44be1871e1b125efc4af09f52f7636286c1071e0e4438b4b5b905a005400c80170f21047e2bb89310de6021c5d686d50e621e2c003800b0cce129c25582cb0d1e16d428f861716b2047a38bcb8b0de62f1438b84a716b52f6e47a857114112f662b78a08831f063c05c814897af06540c5812497ab16dc30985dc97a7005c3bc4bd1802e1f0a5e7c9930f612d5e2bd8b56979b14bc29480bd01ed2f2e05885090a552f1636a8bc512612f26341891a978f13ac2d94bc58b1e2e2c4cf857b167e16ca012c64304c5000601380250002048a5e1c107027d2f060ed8942977f1c540a44bbd976a24325ddc18b0b61268e16f838d0d860dc4365865f0c7e09743408657120d191632282628b3316644d14bb98b3226fa5dbc34905be0e3450486c316ea2a245c28303095a076c06885110dce1bac36b86b90e1e1bc42e2814904c60dd25dac57714112e2e2c78b8a87f71bcc1fd8930819f1bcc4988b771746146428b840507fa1b9c06786d29767100c2294bb18c5226c25d7cba30a2d288e2a1853b01d2041c5118890975b1bcc4988b77175a2e8c28c4bad81aa03341fdc6e707f61b4a5d5c72b12612ea621b860a974f16f42dd86d2974b1a0c4834ba38a02140c3694ba183a609e24c7c0e9131d2e4e5a98b8503b62e545c983af075a1b1c2764b9f89fa23ca5cec10713a52e6e2c58a3a971b2ce411685410b3e2e0a4e9c54313a52ce6116843f170525c6201851a89db2e340da8b38847b0b7c18280d701a22d4c5c289710d961b342c8858f17362e4437989310dc21c5c39886e70e222ddc0da81490b6a0ddc27681c9009a0b2c11e4b9b854e0ab4158823d06ee08fc0a4861f0e261b940264b99854e0ac411f45c98d72146c1f185c8972b1b342c785910d962e140ed802905be2e540f081db03ca00a416f857516ee2dcc37789310d721a2434682ad0b920f8c1b882ff0a352e565c78b950a02145c5cbc3e30d712e5636c86d70e2a1bdc0a482ad06ed2e4e5c286c90d9616442c783ad17231bcc37b89310dce2ddc1fd86d7171f140c068851887f714041fd851696830c8c5758b4101f12e3638b87190de62ddc5c5c99f0b5d2e26201851e970f09b432b4b8585be0e2c06c83029707006400a8042823f047c1214b818c9212843274b6783ca16dc528868d16cd2dfe0f285de934b0ab44d24b7d8ed613ba5bdc681156d2de62e085c31265))) (q (q (ReplayFast.packedGroup 6 0xd7c1b087cb0ef21e3c30e806d0f1216dc10882890bea19ac336865f0b6e0d9c3d0879900260044011800f0d021a2c341868d0f2e195c32a825d04ea0f2c36285710b021dcc36a84931262061c04d43cb8cd619b43d0879900461afc1e580d502da146428f81210d6e175c07781cd174624c2144c61d0d861b043f6857f0b020f2a036c11f00de003c00880130f5e1f6c018802f07360c4435d87cb06be1de41b0878f0c3a01b414443cb8f42008c632406d80da004c008800f07961e4c314874704f6251e34d82bb0c051d1e13a86930462180a1e5c0130022003c3bc87cb08060124229841b073209d434982310c150e663e580130022003c3e9866112c50a2603787af006200bc08f839b06220f2c1be406f823e1ecc036803300260044007803118aa1de414487cb0fb60e64306861f0c2e17ac3c987cf0cbe19cc037869b0d3209ec04d83bd15a61b0a037c031006617ac339811f00d6004c008806f001e180430185c9086a08c424c809507760aec2d483850b06157c0af43998f661f7c08f80130022003c62a877905121f2c3ed833f05ba1e843cc802318f60e643a3878904220c941908a1f07621e5c4a386810d16195c498825d189a170c2e086d301a22e3c182857f0b02078436a4c4d8f32008c35c8ba303b607324a3c0e90026004400786c90bf2161420d8c4c8e8f00c43d987df023e004c008800f18aa1de414487cb00661f6c1cc86230bd50e6616e833f18f61e843cc80130022008c007865f0d821b0c2b4857f0ae216041c986e70ee619cc3e9839915d6145634386f287331e843cc801300de1b2c36483b10b0a1bcc2af84c109310a261b385150e8e1d0c0f2861d067e0b74182830102de0e641448291048a2dfc20186e101ae01323a3c33f05ba079430e8947060a1d1c180494783ca1e640118b7f0bb60c141f185bd128d1d1e0b787a10f32008c14883990e8e1bbc25585dd0b7a16ec4a34c7b87660c8c0cb86cc98eb19ac5bf8c4789521b0228ac1e50c3a145419f82dd0d820c142898c468a2b0cfc0f282dd0c3a0c0435f851498ab31cc63a8c5498f30ecc077832298eb15dc3e34c5598e61f7c3d987c7067e0b743d0879900461b143608af115d22e2c1c9865f18ea1f2c3358c5498ef0bfc2894c75806600c431885ea98e7004c008800f0fb531c62c486cd0aa20ea40a2837e98df035c3d0802313e6146c0b984a907321b743a2411f8026004400787db0f6e004c008800f0f8e047c3c88bb50f8d047e3ef87b70f660eac17287a10f3200bc00980110046003c01887c30aee282c188833906be0d843bc878f0d82208c5f68ae90d96269c575811e98db00b43d54c6b87be11f2634c58d1775319e07a852a98cb1b743a2839698c705642b38653070931861cd837c987f03a40838c3e95cf0ebc57344a58946129451a4c5f82e605bc5184c5d8a8614ea62dc225059e0b1a62cc38d0d85315e11183bf0669315636a8c53926231461d88aeb0d95313e13a8656989b149c2a080209897311c360451596fe079428a830498931a4c5d84c478d72173c28b4c45860a175c28f4c4389de06cc2da4c398d32180a016c02d006230e2620c61d03ca176a61fca3b0f7d1c7e5b6871f03d130f630086070d3608c261dc5bb0b7a1b3a5e1c02f005a2f0a61cc2db04b530de20283fd128530d627e8a38986700bc01681b9020604e2618c2110b820c9407986d6985f01cc038867e985b18642fb4933884a109c4994c2b81ae146a154c3ed08890a561bf82950709098615481c904c130a635a8300984f210c00b80150fc530962b18567030a12cc03b4c23872619b43614c218b7a0b8435c4c1f807a1b5460d4c1d8d720c8c19085c101d603bc4ab4c1b899a06644984c1986460abc1924c17802e006402045958b2a26fa60ac6930c05027e052809f08ae20da609c2cb0435304627f8550981f0b2c11f428183860a041314c0b885614b20e3c1c703d5302606b8122980f0e3450486c30afe16045a986ef0f02301c3fc866e980f0b7c31fc3710c7e1b2a5fecbfd12611bf637e859c97fb2e9c35c4bf987e2136c2204bf38192146a5f2c3ff08a12f8601e80390a592f76370804c964f018c3b84a238e3606da416c5f30d6614a2411c57d0be30e4436245ab95022d5c37341ed97e62ef4453882b0fde1eb444d887711462f845fc85850b22163c2c58897105a225436585ab11222cdc172832316662bac5f680e9041224c437987311812150420d88230e02187c0248b2701d6114c0f683f90da516ae2c588970b1e16442c2882b0fde1eb451186830d1a24c4379872d0e6230242d5857717b916ae30f834d00922c9c12185f108a6115425185ab0d8a1b041c785d70cdd288e189882b0fde227c5118be510bd288e30f834d0092288c15382b10485288e37986f70e621c9c604821a905b228c41587ef0f5a226c43b86cb105a224459b82e516662bac5118bed04122eb442f482d90561fbc3d68877105a227c34685770d8a1b041c783910e2e0d3408f4bf98d9a2f86451882b0fde1eb444d8877075e0eac1d6889117fa16142c7858b0d8e2fac37986f7112e1c043988727180e2fe442f834d17c222540248c09164e086c1218bf1181616dc0f6838f181b0a3c3614c0b809217cc20d841f0a822d6407482ed024602dc35c4c0985960a2c602c38f0d85) (ReplayFast.packedGroup 6 0x33262bf83ff0a2d299e05480a714ce28c429680c901d204ea663cc4b080d33161ac8aaa998712542af492d8c4e24b2660c4790abd32fe30d896092df0d2c4f880d712dd32f60d885b09977056c1c14cb98cc2176a65bc70301b51bc63cf809d0dd61f84378820b0dad1bc63f0809d0f3e1bac37386d70de20b8413281cc964f2c9c2774cb582b6159252cc2dd05be29644184cb3959208c2658c0c90a312ffe1708bfe94d329a44258cb3158f1b2434084fd158e14a2657c65f0d6129a629080ad014e32d46598caf14d220e427e8529083618bc23a4a698fc202b4055809d0f3e108c4fb852f105a1acc28485070d021a0c34586cd0bee213c0ca867316b229a43584caf908e32c42b48843195e215a65ac5ed015a029c046860d0c2a0aa441c4cb38b16210a658c8430b161484044808d108616a40458089011a13f42948a6707ea27a428b856b0abe20fa657c58b0fc202743cf8a810d82289c5dc89b30cda19ac3468c6912910aa623a82a908ed32b60438729042d19f605580a90cf919e633c840d0caa138c1f94cab877232ac0bb893c99571aec03883b906a60c44197837d06fe074c0ba8201048e0f62292c6b70a4932a645488d114fe232a653c333190a0cc2652c2770cb5328e1d083a300ed2d1e159858b173613f40ca8b470a5114362b785890aa5142e285850c99430bac35c4abd8b122aec28b8405080630443668b8b0b5e06441598abc993f18ac64ec2250c051006335840099370e341c983b50df21b9a64ccb570b5e16c4275816d1291324e4188017002a00643f24c73805600a42ef4c6f98fe0b9c36b4c4f895630ce03187830cdd30962e88c2893170eac49d898b06411e3e4128017003200543c7400f801e309260bc00f182d2ce60078b389707003c5c14b8d801e2e32597c00f165d02460078090963f003c58f408f801e023a020c00f0081024e00780928087003c0214045801e0112402c00f100919ee007867a929b003c4a64af9801e2be203bc00f00ed05e60bc815c97870a4c13c41bd82fe06f252ac33f14a9250e1bb81c904311f7e2c585ae8f9f1a4c30247cb884a1eee24083ea8f4f16dc3d587a70f5e1eea3e3c52d099a14aa3d3c95f0fda1e9a3ddcb59126208fc14586d48f5f083c5cc85f48f57078c3d3c1dd12851e861ac83b9155501b61ac83348047043c198400f80da008c007835b0f4d0c2634f8c4e806715dc2da400f804601b400783530f5d004e0d08112802318ac4da400f80661f2c01187ab00da004c008800f01ae0d643e187790c3a079418283090d6a1adc16f85db0a320a4435f8c6e8b2f14142c385288137110c2a0406b88062e4a018c5730d8900b62cb86cc80471f7c03580230c6a00b2011c0130022003c0118778805f026c119402398e61eac03680130022003c3dd877707720cbc10387c3005e1e4401187c6805f00bc018839b0621008e01987cb0c3a1e8401181e518ea308c578823f0dde1cd416582a7054a1b2a3dfc57714091eee63980330f961eac01780310ff21ebc64c831080d700cc3e580130022003c3dd840300d61efc51a8c330f8d1d1e0ae856280d71eec0098011001e01b40358bc30f1e1f1c0098011001e1f6c01987cb005e004c008800f006215dc61f8b890622035c3c8406b8f9e1834036806b06620e66083854881370b0c3a3406b80661f2c3dd840300260044007806d00d60ee41df83c102ba026c3ed803300260044007839913361dcc27f85710a2d31b635783d88faf141464947cf8fae31b401780130022003c01887cf0f5e0c443ed8c99987e1f1a3e7c7bb0f5600cc3e5861b08061f3a5bfc6830d951f3e01987cb03ca004c008800f16fe17745ea865f0b721f3c3cb86931506180c20d820708a208fc64bc4e905921ac21fcc3f90b76177264ac4e908e1324e2c9852a99231b840254c8f81d20482645c6b713e532062bb8a348f571eac3eb47d389261a5432a47ab8f8e32043d38c8b067200440078013006200bc188879106921eac3e98c8f0d6e0bcc28c8c338aee1f6a3e9c06d186601ac0098011001e0ea41dc83bf0fbe057404d86cd13661b2c2c480210ee6041c4cd83330fa6089c3418788991f00cc3e5806d002600440078aab06621e2408385b70f7e323627e86b899170e1c0098011001e31343ed4c81867200bc0098011001e00c41a587af06221f6c61fc3871899301e27e852c8f6f157c27286548797062c0c686cc8067004c008800f00661efc27e87db0d761e4403683cb0f8e15dc4f987a706b60cc461f858b0fbd0f2e0098011001e32043bc83cb0fb61aec3c8806d0f42008c1d483b90fbe301c3db403380660f2e0098011001e1f0c35d8791069232043d540338f8e004c008800f19021de43ed86bb0f2201b40198031176a2bc42bb87770d822e3c32f85eb0c5e1eec1e587a719130d6c643c107136d0f2e007801100261f6c2bb86bb0f22035c4f9851f0d6e14041ff83cb06093216160823299070b8c35c4c8180da0d64318802c98ff0ba428186b898fb130c2784c558b6a13142774c4d8aee1b125e0c5710d89258e27f85710a31182611286088f67269c5a04799899a17ca3a3c2bb0cad0f2e3d0879900460a260f08bc0823f16ec36b406f8d9a269c37e406d8fae047c1b387b30fbe00bc0098011001e00c403787af07361f6c18886bb0672)) (q (ReplayFast.packedGroup 6 0x1e7c28d851f0d6e15d42bc8b73060928461d58b3293f3019442380690c5e20e24fac0c90a3d212e36285b105220f2c64c41118b1215bc2d7406990ae216c0348a010cbe04440328847015a02ac2f186b080d3210c08884470116022404680690d021b2455d89f50b0a20fc2af836587de1042088c36500ca211c42b8a010cbe17ac4218577011a022c04486bb16b6212c41e8447015a02ac50488350d621a0442d86cb07521b1436483870b0a0df408887f0909714841b2844710a61514534885a86cb0194423862306ca212c223808b0112023438b8b5b107a210c42b85450aee13f45028a6710491c5e0328a3c86cb0194423863110a620a41b2834913f10d96032884706ca27e2275c10706ae0cca1b2c065108e188c42588430c6220a430687e1013a1e7c1b2883110ae15dc5da8b8f106a0ee45b888250e2e035c02489f30836049c35985010bee11540d884eb16b11c5e22388250a92035c0248a5286cb01944238623109618c4414821105ba0c9419081951086215c2bb884310ae28041d4831305e21f84054809d0f3e216c1d88af10d8a0e1c1488c6d0e2e04641b24111815602a438483d906c6044456d4a07803a05724a1c0ad014e150c23b484f81ae0cf4181476f8b1e26fa394c6230c050196032885a8de30744100467d880614360eb851f01920c42227c2770cad0fe610f832e823f006c073411d95ba145a069c01f082d032e16e832480cf18ac12c406581160224046885300ca2d6c065860d0c1e1434033884b1062209450382dd1496032c03388250a1a20c4429861b1072183c425861d1052183405680ab014e075c5158255040e2844078883d136210dc34986d108e9032e046808b011201945ad88530cfa20941a5811d1052079406586b71495032e069884b011a022c044806516b6047441481e510a6210c3f0809d0f3e215c5788c2318ea308437580cb0d6a0b8c62086d707f22a3441c40cb8f3e0274429808d011602240328b5b108619f4412834b10ae308c578811d105231d43758c2103ca1f8418286b90196047a069c85701a60234045808900ca2d6c08e882914a207945ea84ab0b6e19f441288430fc202743cf8af11846308435c86e700c60b8c367877107ba0fe42f9868b16ce13bc0d885910b65034e046808b011201945ad811d105229440f2885317aa12ac33e8825069616dc3d78bbd0d6e0f8418083050522034c06586f10cc2215a08ec08d011602240328b5b10861f8404e879f023a2b9c394844f10ae2e1452186f2889f210c429811d0e5219f4412808d011602240328b5b0696284c57382df04761f8404e884b089e20c41d5881d12760c8c599858915d624c437b87110e4e063c4a1444f8156029c2274729908602ac053858f137e20744258831089f18ac4f3411d811a022c044806516b619f44128843015602a404e879f106a215c5788c23089e020c042858f134e26ac5c589bf0d920ea42bd884b0d02133c37787510c560ed45398aa30d8620f41c389b107b2180c41c820717d20474508444f90a60234045808900ca2d6c421867d104a0d2c42b8c2315e208ec3f0809d0f3e213c33580630dde1b543b887290ede20c41ac83b90e122aac1c3884b184a290c49881b10b2216cc36684ef17ae113c22685dd0bee077c10b4a438d1a1b2c1578cdc8edf0d2c3f0809d0edd213e4218af106961f8404e879f0d861b041c3857b0e121b54418876f85ba31e46294709815602a41ac83b907b119f6046808b011201945ad876f107a213c08c885310861f8404e879f148620c419f8ae90cfa0d8c41481e5060a036406885130d722e9c384871901f206d460c89ab126119f6429808d011602240328b5b067e1dbc41e884f015602a4053867d03ae07944148251040e0c8419283a901d20f64568813894871dbc41e88430152029c1ad8a43020e04e42a180c91072100c28f857710ad213e52c82dd16e220c23b7c08d011602240328b5b1086162c27e8a3b13661b242cc876f0636065415982df19a11dbe27e88430b161f8404e89b30d921ae42db85b9168d19f616e80ab0152029c52a8305070e03241ec8a650271019e03288530b96019c306861d10520d8c66b8a2a8a1b214c05580a70c1a18743078a6080cb214c42188570aee01a40328583015229741cd867d10622bd44cb88290c3a1b04543865f109e0df449e850d0caa1a043498a49109514360a288430116022404684790a1a1dbc41f4af59086022c044808d07521b2c36686810b0a162441f856306f61b04543865f0cae213a33ec3530cf9297603480650b06215c4218577015602a441a8af510620d4c671868114ba1b2a671c8430fc202b4055809d0f3e1b0454388230cbe213c5f186b10cae338c4084af5908620d45738577015602a40458089062624ec40e83c70b1e339c19c8af499cf0eac17288430aee1f8404e879f0d82208c5f68aeb0cd62522672c5770b61338e421808b011202342c28589107e1dbc2b14ce1895a129c2da4bc78b1e2f1a66fc6811761335e66b82048edf12543b74cdd8b6e17d266dc1cf040133662db8613148d335e05580a704b6073c12c4cd584b609640e782048edf0224032876f003609dc0ae476f8116019c3b7815b04f1334e1f8844299a31f8404e8706999f006c0ae4ccd8d9a0654295467d877219f2665c5810d89) (ReplayFast.packedGroup 6 0xf041df8d109a4710f43054d2186b2265268fc3b906fd346e11383590c56346a68ec6290c0d346e4f88cc49a33005400c87a29a2f13940d582c5002d345608685409a270f040468353077e29641994d11802e3412687c69f0d3a2962686c6990d362962685c7230dd5342624a82789a0f0d545554d05887a10fc00a80448043006400a80170041340e1aa89949a0308bc59c85408907120c27384b707e531f62298c7d08ad33fe1a68049024533f61a68049048102a6301822f015133ee315860499f313542204cf7853e1ac228ac6890a292f962528be499eb0d6c4db45558ae21552357c6af0d4e0a821d2c3a7074a01da5a8c4ff16a133ce103821109d622ca678c5630abe054c677c48d00ed09ce139801699db0e7c1ce807699d70ee41974ce98d96269c4f54ce78d2a1a5c00a4ce399ae221430b890e99af183c30e888680cb245430e888c801f01940074b3980ca2ce25c6c06517192cbe0328b2e963f019458f401780ca005a00ac0650029006603280188cf7019433d4af980ca2be24eec06513b9014e032805280ab019402a495d80ca257203bc06500ed334e1488c6499a3228c35d8912997314042818956994701941be837f04de054c03b4c9f8c1e079c4af82910601326e3148699086a1812645c5b70c1e176263ac5b9197131be14d820498af0d745aa4bd180ca00645e84c53916208444824c2d80ca328a14fc29f053a0c4237dc4fd0a3216c45e5816b023606d406d86fb0e3130962c584fd0aee289c57885b113e62e2c36683cb056620d260dc577150d2f4e032801917a527c603283330c0e27c43014c1782f6268257dc1ab15f52fa600e801b082e01d410242798cb6195415f827897cf019400b801500321dda5efc21118592f0e26d83f1092d2e1600f849104f52c8e0a6856292d718b44b54adb821a0cda55ec1f3164529762b584ff157926860d08a5c8e5316dc4fe445b88b6229c1d488a50d9a1614394865f0d8215a456d88a116fe227c5c2843f09b6225c2af89a111312e1645383a90d962b6c4508b7f113e1ca434086010bc21af256dc8a5114e1ca432f86c10ad20ea4366858508b62b6c585889895b72294394865f15191ca645383a90d9a1b2c340845b0e52228432a84931132162444d4a9f8c461af2394c6bd114e0ea43658b7f113e1a0422d86230c02271c21a843b079a2a7a22dcbc30cbe1ca4453889b07521b342c488990b0a1b2c34086bd1786197c5c2889708b6069c0d185410ace158c2f483f10966160c24c89df0306195c56d879104ee074444985eb0c4e07b25e1c89b13fe2292394c8a707521b2c34086bd16b6023415e865711422dfc394889e88a3186c2018450977b012c2294ba982de1b5222dc45b112e2e1444d4ba182a60e0a5c2c8a708c70ea44d9445b97522e1445383a916b606ac0d38541086e116c231889f14de229c1d48b7f11421af45d085eb0cae0ef409d4b8597522d6c0d58b849753229c1d482c505820af45d4889f16fe228432b86bd1743229c1d48b7f0ce622825c2c1a70a752e0e31a8b309397041c4e54b758d0622824d6c63513592dce1a2889096cf084410981e896c716e44fe410b8216023a5acc1a7018d2d1e1d689ae89a7134c5ef4b1d87560b9419449e18446278257ac65f15312b76110825695b7042c0ab80c695b308bc3014ad189c20232566c29b06f914c62cd86cd032a14c2546c5710d8129ce36686c90a9e0acc26589ea943316e450c4a69884618444dd4a6791260b944484a6589661262530c8c703ca21ea52fc0710b052976062815c94b3019400a8c1694a715dc2b888f4928b14040ef8944949327a42b3855f02f628f625d85829457088c197494d80ca09d44a64a29886614e2501c065002e006400a87da940311144fcc47308ea12dc20b49f1834e25724eac05104b526b6028825893170b0c045c06501152006309880092870b944c5484785e2211a499c34b13e101f6178807c90b718e456648578d6a31ba429c3951935211e11d81ec8f5700a43d54843807a24ca41ec02916e520e601d8b588cf3120c33c483581422dd2418c7cd16c51fb630987ec9053139458e48258b7e28a23f0c61317cd1e7e34d8c9e8e2f00f460d470986b2315a012c28500491b4615d8ba08bd3136c669413b83a22f0a056c3f508d902ae0328017002a00643c440a993aa0272053c4351635004e0628012813b019400a8019002e2012046c0651359022e00b8b82811324ac5cd88f080cb019442940698aee27ca032c09d1052215c4218065108e01a441c8633011a022c044871716b602ac05480a7140215dc32f80ad027620c416e85e9104a0d8c12d825903ae081c18280c915b22b2a2f4c08d0116022438b8b5b00ca211c06b8a4b0a3e075c1fa85ea8277023404580890e2e2d6c504883514161c22056c8430aee023404580890e2e2d6c50488351416280a04ec08d0116022438b8b5b069227e442b88431402197c2bb823b011a022c044871716b601a441c8065108e02b405480a70bd217ac1fa809d146a145c06480d7107a1adc412854308ea290409d8437106203a452f45e99402197c42185770e2e01a441c8065108e02b405381d70bd21fc423b86d10cae1a043cf8825128620f4513885a8f3f023404580890e2e2d6c6458a4a813b023404580890e2e2d6c42187e1013a)))) (q (q (q (ReplayFast.packedGroup 6 0x167c00b827106fa0e1c5888df7143236d26fbcd790d9135a61fa8cb5082e126c3bc8ca51622157c2c28de48ef31de43c480910efa00d43b387db0126023c3f185b70aee35a42ee85010a061eac6fac51f02de1b126f9ca431291252e4a5801693d3178c4f445a5813216926f8c22f065d36866d0853a9bdf37344784dc59b8a24726f6c8d711ce241452b89069bd7040c52c4de981e22d3a6e8c925123e223c47188bd11e616fc6e84de7919622244ec88b6825b0cbc09683369bcb1b246f28683123a23ac64089049bcb248c4768c81120d36d66da89229bc7211c4514de18116296419a4ddf9196287c46440c5818a0102510c925123e16fc5104ddd919e15dc4624ddb973e35da6b3cd6712511ede24987b693b30b941a189d89bb30104021806c9baf23142c588c08827178c2094dd5832205226e9c37506e60aac1314dd188462f7a6b4cc271ad2280a6e7cb43108137362bb88e69b97342c0f448058a3605c428b422b813a08ac4024dc981e6210a6e3c8f3117a30d443a4d9d9b3a22a2060c0c1008137162bb89049b87195415f865a9b830cfc1a588609b7f231c49d88b29b7b232440e88b49b5f07bc0ea4d9384d2195a6a4c157011d33660f68d92948b0e341ba49d98756253a22ec2730cad104e4ec845d148a36bc31a807300ea12c4209856516262fbe00d8278948b11740ae8a450c522fbc4f489a297df36f4340869719ce1a544c58d49002e2f4c055877d066e33646494a4597de291431b4dbd93d219526c9c8c710f6366c5ea88c8952b23c448e89f711c1299e54a8a6684530cc41978041045229626c5c1a51af5286642d8d930d9111a66c08a1917f511766c5815d0c1a1054234845d0c5218d46de83f50b0a36e26dec9d9082e27a42b28073162626840d2801b0a7a16a404c8233066a35ce1a98d729b7336e45884dbb8a3613f447488f110b623b26dccdbb14321b325fdcbfb119d28666dc83ab143136ee467891d124622ec341893a943328644634db99b7222ca50cca19119536e645b8b291041362e4ec8d8a88272fbc20984bb0abd36de0f288a49b6b31344834db3857a0adc150415d8bc60572547c8b3067e22720aeca4902ba0fd40d58a8f1b2224bc34a80189b5f18c431a8412983b2cdc6d186cb0d9a269c36086c516ea0e5460e8b7f1b5e36c62c88904983b24644448c1d116d36be5bf86670d1220c26c7c8bd114e0b746c7415d82ba277e4ef89d89b5b233450488a29b570d0c4a74da983da23426d3c4fd11e136364488b75127526f604b89bc93bf18bc4ef4973919e22ec48e8973111935ce0f688cb118e233c6cd8c74937b02641e3415d8bc605746b989e90cb60dec2b2415d8bc60572414c01513792026585801482bb35cc0ae89e91b1a369c40488290abd20264f488089b4f0b1432a4d738bc635ca4dec9bd0f4536965bf88c905be0e3431f8c589b47248c45d891d14fe2232654c8c9195221ea1b2c4b106c936864d085609b3f00043d24d9d9b0a230451c88629b3729844494b7596ea227a6ccc8bd067e229a6cbca59021a10e40224d959246364e341891c9b1727a42af48098aca006400a8809082d35ce4f48d730abd360e0eb82509af7030c6c54d7387ea2a3e30683a90b0a3602208ca3f11e505766b9801f02ba10442f38d7b002e05640d58561151e12346c14d7b8582252e13881d4882305746b9801f07ea27a420a855f0c5206ac00b8271011a0ea4652894b1af50576208862f02b9364616282bd0cad363e4478929114e0d24447891f129e22f20aec01f082e27a4039815c9af72a4430685dd1af6245a208c01f082201cc258815d82ba36360d581a30ac1057600d815d0ac9362e0bb815c944323cc48f8a2111c536264958923143e24724e2c2df1389361e2df85f498a7314c4414d8589fa23026b9c5e31ae5360e31784109ae735cc04b801b003e105c039815d13d215926c0c6cd162135fe21188249afb24845bf891a96232c444954d7b95221b2c2ee8d7897932f244904d7992221a0c4874d738bc635ca6bbc92b1ad224326b9c01f07ea18344f484150c5218d46b94a4f949e229a6b8cd7112393106620892a9ae732945488099075215942af837b0b0a35cc0ea81d70d9a35d62ee89169ae70ee411b4a4f911e293c48b4d71901e241444f8c2511d53106494888f122e2c5462088a69adf24ac478858b121535966b288e89adb24142c588ea95232a4448885bf121d35ae4798c81121935a62bb85169acf23bc2c589089acb162c4814d638aee240a60ec2dd129d2de660e86b907622de26b0cd19192602ac00a8a03184e2f443be87530ece00d430786c10d8a269c5748a431abf19ac6aec2911291356e03b8d59891a2c7a6abc6570cea2be45d0cc2d174135560d080c5022d354e3078cdc9aa30d7c1884d4f836216c40cb81249a9b083c34285f49a97082c6074d19802e3462033c2db00cd25164b08b8f0a3e251428b4d498d2a1a5c52c4d47946a145c27f88e49a8b10242388d43895e0fca56ec1f115b9350617686b89a5308846944d3f8c02182c31382309a7b07e41884d3b8c4e180a387c32d0c15051e38781469a73041c69bc35b066934d616782509a67089c4b54d3182060cd2697c4950ca934b621e80449a57262c3034d298c4e181a693c60b0d321a6c00b4d25821e0f0419b4d11887e) (ReplayFast.packedGroup 6 0x2e045a44ab790f60d0c45440b78c1a0034318862f016e247c49488d11256249444788a705be0e341a4830312d2144450440b787de05e405b8a9583da224a05bca9503da1ed441988bf119221ec4658ddf0d06369441286c914ae106c266841f0b0a0664460883905c615044b480e9020e02dc67f8862952b32a454a88a1113e224453f8876952b2a544238886952b379c341893b108e21e22f0cced1a3d00362f0800c94eb23844a6c57711ad20a62b1855f02a6122403b455d8ad23302208c15b12aa0dfc2b38185070312cc2c1400f852a003c1bf400d8c6218bc00687d31096157468c891f11c60e042c285a108210e0635d87d3109634640ac838118c6158c1bf8295030a356a1c0c3a9078a363a0ffc7f1070207fa2aec94d001a161453a826f0aba2bec3648681073e356a2aec7d3109629d413b826f00322adc34088290caa356c1d4855d073e0dfa53acb7b0cad28860c2838293ef00545e8494d801a212c3e9862f129a27dc0ac85630ace12345108a5f91e213f46b78a94944315a43628387077a328a4fbc0ab002e006400a80210f2613f44fb858b184d2536317809b8fa6212c04d81590ace17a429c8541020a1522425cd91082920be56681fe8bcb17a42a044158d2e253204dc01914b2026a006c4150c5e238c31889250bca00323a5c3b91a6d179648f85850822247c306888f0b7e3534495881f0fba21642c283670b3e16844868d1915022d5c2bb86c50d8216c41c38669035e32640c581b119a621d41dd82f118da0d6c6c745578726300220ac62f001a161435d86c90d9a373c1598b7507321a0c40787cd123a24143748dc517750e6636686c90566373c40987d1124623744838577109627fa1bdc68d0de504d637987310595003631786310c1a003435d8415026a247c6e8890d1442238c47988a7173e15dc1dc8207084614b44f980e91a6e21d209acd71026a23b4483858b1bf104d63418825143e37b441786c9099a37bc41d87bd10fe234c44b8591171e107c41c400d8d7618bc31883670c1a003442c87dd103e247c492890d111e238c49588a70b7e15dc5c78af10d8a1b046a683870522199c36a86eb0dce1d2c09a83b906fa09740ed86d716da0fdc6bb41db83b608de170820b039904d649488a7111e0d2448f8d8f117a0edc16e8211032a0c92006c62f0c621834006891b1116248453f88b90772248448d8557143e106c10385391a721522006c62f0c620574306800d0abe17a409a85390732150209ac60d0c5e18c46d1815d001a158c2af85e912aa14e42a085490266179409a823718da0e1c3628dc50aee36d211bc15907760dec11b8ce4801b15a44a5800d14ea1b141c38a5e94eb1f6442a890b123a248c44688e1114a2e2c3418825143e2e3c364841f0b2220e252fc3b906fe0df40ad855b14ea2b245b883370a9203a452f853894eb09ec15d8091066e34e41f980e914bf106c589882519b1252e03a8a5e801b15a46d186c10d8a0a4460e83a9070e0dfc0bd858300ea126c1d485690d8a0e1c1be87f106fe05642ad815b0d820a4453a81bf1592252c260800d113e22d4482839515d20ec4418400d8ad21b0436282911b6a003442688130fa222dc4508ae907620e545c8400d875215a4362838706fa097434185bf104a287c364864f007a106c157859107ca00326dac883120e29fc4584a758d821b14148827b054602441f9841b14ea227c45a8905072a2ba45c5883094eb1b043628291104a213440987d111ba222445b890711422f7c5748b8b072a2e3c2e183fa905f289c6f6400d8a82266453a854b06fe0df42ad825d07e6193c020847d037e1da436f800d18fe20ba6b9c37f07060af413d4cd999b2227a589c8dd11122c4c4504ce583aa2964247804096272c4c4374cd9910e236c4368b1381ae33fa588c15b12792b4e19b85e381d2301a2accad30d890e0614d83808aaf246c412892088d300640ac856682bb178c0ae8a48857f0114020853e840733b41378ab9040605fe16c8ced054105d615f8ce482bb05d425d8583030a05fc2ab855902ba0fd42f1837f08d1155e0ba855710212a7e2cf85a10031179e2bb88b0882715dc48343ef83da233a0bac41307de05d42af43ed85b60d641ec4179919a378c445417587ea057420983ed07de268c3db8565003a05e458981750bc611a62c2860d18da11a4314863519b20d4c6dc446998da18342f3862b162235cc23445e78c1a18dc16d83d906b211a458843ed88260fbc3db89a30aca179c1f6839b153d0fb62f386290c461a841f6801f02ba0df420c807504f6339615d860a94331a3c3c285aa8bcf054c2f385e307361af22f3c15d07ea18342f38dfb16220df42f383f50c1a36d420486370b0a265c0d78df71432248c67289069b6b16141fa8db500ed37ee2f386bc9bf3237448c8a3f11d9379635f851e9b6b099c00c859f1bc9179e1fa85e7081a36d403b801904ce1aba3dbc9a30f6e370c00c4ddb92422afc48d4db789fa25a26dac5850b3e37946ed4d7f8abe158c258815300ed35a6020804306720cfc19a87e4996b248448888a1111222dc0f28a5493d31384272860a93bf36dc446477984ee0e12209c9df08251056495891d11e2248c6bf88e08827178c20a86290bc6105c24d8413082a05744f48cb507ea183431a8779194a35a42af89a30b0a)) (q (ReplayFast.packedGroup 6 0x91411f874507fa01341038211174629e43d388bb114a03341a98519066616b464740a580660292293c6c508d705b42da40a58fc22e443068bd10b6e2e044be8585088e152c0508b530d96269c293868112e62c4c45888e716e2061c44d83690a7211ac052436986a610cc2178d13101a08a2052c353160a345468987f5045102865e885b7170225f42c5858f0b22256c1b486f680670294050803310812f7e360856919e12f46107868d19b92eee6168ca2975f12b42ec4bad874a0ee4655837d175309bc03b4b918cd6311c6454b81807a00ec2fb4b718b6e191c3f0897d03ca2abc2ee86d50dce1bac1fe875f0e8a2db464186d696a716dc3238a4312fa1b1c0cc8cdd0be600ec2668b1392e61bf256bc00d05de18dc4878885122a1af440588450f922b5c3598b131206358c2c7859113fe1b1428b851912620a442558ba896270a8c34686cb07520eb41d888c711660e6c49e8cab06a6056457c87d31bc12b5e40588450f9218e4223860d1206358c6b2858b0b1e16444ff86c505222b5c34680870dee24c43c087610cde1d142558bae95af202c42287c917e217d41078cf3175a21aa569c57f146a12ac3604aaf872a332a1b4c7610e890bbe006860d09e20bbc1b48aae9593018c36a8771126213bc1e585b2949b18341fa8a4d02b92abe4888a91155d1bc614986f0955f248c3e88813109a0bc43238985120d14a651d8c8d09fa065405d85290636021c421875105d60ed24c2c9ff0aee2a045f18cd30d890da61778919001a24445488637124622243068a430fc216143e88813109a191c1b4833906860d3445b886f130a269c4b98bf711d926163e88813109a0ea43638b550be623b4266897286d3290c3f087d1102621342a58369134e241c2c8895b010e07741058735181d25ce2cd89310eae1b524adc591019d149e4a7821105ce149a1b4c7e10fa2204c42686c706d226143abc58118be1b123a2c00b041610a42fb4647880a19ac2ec45278bee0c9c293819712e50da63e88813109a1b1c2f98985183e10142bf8a3485df13c4006860d05de221c4878369123a1f34407884905e231d442d8a871436078c25481730dba1d1436486cd0d0e2d241cb4369921e18342a5891d0f9a203c4248c7510b62a1c50d828d095205cc03186e70ed20da43238db10a290da62648c6a85df003431b860d0d060bbc1b486c9104e1ea4446852398ea216c5438a1b104a290c5bf828d095205cc60f43698d062afc2c283690a6221521b4ca91088e0da21f2cb8107ca10a423e872b0ebd0da64be8a1f104a2dfc3418199099a0844107803b010e1bdc3a88761076a0f9c1b486b887cf133429183e708510dbe1a9832e86d30bb41b7883907ca256a177c00d110a13c431b860d0a960bc42238915101621143e4868315221b244128d4d14fe2fc45bf84cd0e2e06643ab8ba30dee1ae43b08aaf05de210c1b48c4d0df92abe48a8009016a10a42908a311b7615fc2034a7986921bcc3bd867100ba327c17187a684cb098432742378aee2bc45c786ef0dd61cbc36b8265046d261636485f317e21b2c266819912e7033c37e481987720df22aec1e518e914c6543855d0c8d13c600686bc871710bc022431f9a260cc2139c8c90d06232a0c9c33903262cb211ec0ff0081064e071831081db0e3462c865f01d90636211831f155d016e44a833f11550036006805b0d76234431881ec80b71aec02d4179811e02441a98de080b70034318805b02f103de36f877109e103b61b886cb016f097453c405b801a02dc33987d30c5e18c4306805a815f065c0c6405b84e602bc07b805b110e211c44f405b8626152c07687eb104e223443e887710fe0e3450482df1772016c340865704ba0cd41ba86c717d605a45528711031d016e21186cb00b617e41d683af0b8632b2076c0ed0d021a2c346865704ba08f4366853110320b7c1a48b53066a26141b883771036215447088f10716064c2118be51291206644a845b112e108c569453183a600ba19ac38d05be0dc211ec6c7108e225451f889681db1b2c1d483af108e20ac3d68895112e108c02d8bb9155e17e42e080e9040e20e419a80ed06b6217a07bc54b16261a0432b825d01ee247444f838d103103de5898b370d1603dc3f58827111a21dc43c838d075608f440e40f7966e299c07b894f06e222441c6897281ef0eac56b40af8fee20cc46788bf119221ec44988c108462ee45b8831317221a043468655092a361460385310dbe1bb43b8870d015e309456440af862603dc43180af161e11743bb4b919772108c55786cb0d9217e40cb820f0e0d2dc65dc842311260d2441987f70f6a299c454894f18f62f7c1d886f70b8630c2139c3ef04e62b360f688c884e72b340f6827290a70d241a6885e84e70c4c3da8833117e224c5b886810d1a195c32a84950bd209cc2c286cd118a37742d88b570d8a062c42942739a2a15043bb810f04e52dc6449887b117e20cc3fb83130d921b2c1d488c517222dc44314b918b1e06641a480490e0e072e10781ca959b07b456688c8962724ec43c8ad7908e2242566ca67166e14843fb883310f622a4108894f18f60c941d880e915ae1a0434586550dda12542f4870d0a7a262422e87770a9202bc08c80f8831b06340924ac9809213c62298455094613c205bc6bb016d0dae1c7839106d6) (ReplayFast.packedGroup 6 0x1b14360829103dd14360ab80cf0b0a013428687890fc7158c2af815119dd1e26306863505e21dfc4048585047607a42c785910aee183411d863510120bc40f488230d8a1b04148866b0f121fd459185e58fa6179400b41e9920a235c3e28841100e1f8c2db8b91080606fc4fe89610cda07a438f87250f4f2014377477f917e37744648a990efe1b12286c04d0c6a033c0ab82f11012161430685690f4e1b143608387052219ac3bf83910a1a162c2c7859117de12342f4855b00ee060c06388111ada20ec3de87ff1be5204608085490a71143648288d70b6e100c1af850d12c1202600f8d088f4f033c2b486c50c1a013431a82f102ae1b043bf83910cd60a441c387a70b1e16443c481f10fea060c6a847f580ee123440847898f1200d43b387531be51e9e46b87c51082201c3f184030dce06fc5b685168eff19ac45f87b51066100c28f874782de334a2f2c69708b9093624a83f314662c7a0f7c6c50d8219ac126858f0b2207bc5048391113e20ac3d687ef1be507be3da81ee849b2314504889a83df224c3fb8833049a23220abc071019e161402686351296055c6b785630abe26842f24157809a252c661807103de1d1c2b1815719ce364c40441ef85ae09b45c381ef0d020e1c3628ddd1276179c10f8dae8e8f023c3a341ef83de09b415047458fb2206c48e88e1114a16dc2018cbf0a2e077c28185010dae2db408e877f0dc2147c33880d70f4d1ca624a8296819f1614006804d0c6a033c32f86770d4605fc48a46a38cbe2f7a0bfc91d0e522382067c00d019e245402686351016161412787451ac61b141c3817f19e21a8c13b82750efa25cc0ad8583091a159a351c6a31976160c3be87c3891a32920bfc07504de1b141c3817f197607bc3be4745922a161412786ad1ac63594362838719e21f0c13b82750efa056c2b3899b104e12340c18076849b2bc46f940cf8b0a013431a80cf013635b2067c60d009a18d42c28745049a033c67847918aee1f8a067c5b7170225f42c2824f0fea09dc13a89730b0612342b3815b0f221f8c3c987670fb6163c2c88cbf1486308c0ef80ce92e7060c0a98567092617a441387910fc61f6c0478041184a1504010482788222d6400a47f58d461fd42c146a382a62882126c60d009a18d42c28745049e0934678424f892a1f4c4258468849b183402686350b0a1d1441386a3049a093c4b989df80e6356a4b9c077185a060c18848278b6e18340268635001a16143a2835f07361f0c13b8275104e12344e18793007e010c4adcd83197d209e2b4807717762eb40b183a9077a1f4c6b047c38f860df424683a914de19623fac48d0cb51f0e5d080768e8b252c16b86ad19861d1446d891d1b8a227c20185170d8a31dc28f474584de01d42db8ced0e891e9e02584a708ad1d161508cbb03ae07bc65f87928d5b0e8416b826f080b07e4150404d809a1014299c9270cbe14c64ff8908880b01342028ddb1236003448989210d06249c2c285308a532cbc69787c289e3056c208899b070a168413a8014880b101427844278d16109c2f94405809a249c00689131236222c3068405119a14a44df87e10b6e24243238851102e1f540de86cc8a53013448d800d1226222c49385b712121f8420288cd0c1a191c42888170faa163c2c88bd11262208c36a4405873614a45dd893d06fa1234202815904ea1f4c00c45298fa60eec1de89f6880b32940ad87c286330f9c0c5c3190d7101360068637009a062c487891d0f9a203c4248447120a371454089ff0d921b345c5866b0cda0acc5644369802a2f4a177c5b10b5e0f2c379876b09de101425385d8831701340068637088e062c3e48845101624544818d63150227fc36286c9137e16bc148868d094e2b220c5c04d001a18dc223860d03161ea43f58827111a220c5408b9113fe290c4df866d1591062e0268dcf0315080e4df8b490d9906f64118b48831716dc026800d05de18dc30686c90d021a2c346897d17021b34294818b037a1b341d485b7149a111c306874511e2167c2d08a0304060fbc6768ad4840716841d48bbb17f60d4c1b48b55131a014c29986ad08dd062e02686c90d020bbc0c581bd80e635620c5c60d001a18dc223804d0b6e25f45c086c90d1a1a2c366852907520bbc31c8745121623c40de88a507de277c5288bd50cbe12ac1fe820314f233c40c58ac4837b0ea41d28bbb17f60d4c6368b55131a06740cd81bd0ac51d1636683a90b6e2e044be8b910fc22dc44c2889b177617c6462828b969202862c085f0809b2b5c2c2800d0c6e111c306804d1092203c3e68887123a24146e28d6d13fe163c2c886c50cd619b405080a5048a0d0c1a688b517ee21b2122cb990d960a94157823e814b07742eb851f0a2e05bc50b40a1901e212437980a11061013656b800d0c6e111c306804d0f521fac413888d1106163c2c88577172227fc521866d12621bcc05286d500bb1dac621404d95ae16dc2c2800d05de18dc3068a4d009a0d0c1a6805d1ade22ec5fb887280bb2f443f08033172216dc5c0897d0b0a111c2a580a516a601744d3897311cd02962c785910aee1bcc5e286c501431dac0b6806189de16d202ec8b117ee21a2026c60d17a216dc5c0897d0c72111c05288551ade242c290858f0b22028449886f30dee017403087ed03c60a2c37087610bba))) (q (q (ReplayFast.packedGroup 6 0x9861cd8afb05e2161468f837f117a0ea41dd834304223464193859f03121bec47941ef809a07bc468892b001a245c48f85b7125224342bb8a090d8a229c1c380a50c6a0d7c13040a5921a18344118917123e16dc32387dd10b20e3c373875d0d82207c31b888f088e02946ba83fd049e082c1758bf11372312c26784fd0851093e5b68d410d9d080e20d89b883df01340068917123e16dc1278265040625540f78cc319da1e8c145c6750f85080e49589170c1a2c541018c4084cb15a4026892b141615a4026824f114e0d9c495800d122e247c2db89290c1a24345268a87124a08dc6cc83b91a3e2ae40bd815b049a35a211bc9170c1a2a1c2db8647114e207c3ee8859184609944718635111e293c0f283fd0f5e08da127c39b05e20d9c026892b001a245c48f85b70fba2164306824f03de2c5449286470bb62a1c50d828d0b023192127c04d125624344a5824e84c3238c33e8cbe849f01342b4800d122e18345438925123e16dc32382f104c218d44718a990cda093c6264261801a0134306891f122e223c3f08569150e24942db864705e21b14127c3670fba2164632816315f2093c0b1826100ed09ae13581f50d5d09862598ca513861e8a101c63513da238a0f7c95519861e8c13b8ab90706068c0a98af90bc907a615e837e837b0064613417f80360392067c7210e56098450a409f86b2026e1fc880d1bb1013604f809b009a18d4006860d019d055e33685db051a1b0a067cdf702ae2a4406788db13de24620abcd950d91033e36486830731027e31c809b001a013431a860d0a96027c3ea881710a2246c48988df124e26fc06788a3080616dc4b0864718462abc0ef86e70dd61d945b684810d720b8c36b841f07d5033e49380cf0b6e233430689bf0c8e053442888170faa1b340de8908819f183431a88df0b6e100c2ec865f0d921b3434083a9162214a204fc639013600340268635047618340f484c7019e027c48a8157118d027e31c84c70b6e027c3ec881b11c205fc46788a5197e0a3c0f7409f840616dc4df8403197e00a45c889fd013e2e04366866d05de0a2c44942038f721fec41b88bf112a2e440a68aaf0405131e42487cd11b6243c48e889f18462abc36486cd05660be437387850d1e0dee26784c708a10be620086b31991033e31a80cf11b2245436486cd0d020ea45978a3f11d213c43be8495052e195432e8275153e1a8a067c6390c6a08ec30685b7019e1f6440d885511c205fc4528403197e079c0ef8745095a19c43bd878116da1e9a067c5b70c6a18344be8a43170226fc6e780cf172216dc2018cbf13fa0a3c177898511350bbe55781df0dce2db435c82f90a3507a631c809b001a013431a81e905de206c42a891d122a23840bf88cf0b6e26fc65f828f0d9a2fac396890b16d619c2177c1e901360034026863506f60bbc424880f0f9a236c464814d0d921b3415983af1b8a241464c86c486f70bc431a87c9108a202c46c890316d62612177c1e905e2026c30685b705de26fc4be8b811b9e0dea286c14d03790dee3668b910b6e27f433689850be10bbe2db82f10136013431a860d106e1fec3dc88d70c8e26120f4c09b009a07a436486cd0d020ea44ef8bba819f29d417788d68137003402686350c1a033c46f809b1242244c493840310b5060e2bd866b0d81026e067809b119a249c026863511be0034489891b10a2205c3ea860d121216dc3238a990cda060a132c4031289026e067804d0c6a237c006891312362bd40268635019e161404d8d6683d319dc35641838b1e164441181bd0dce0dec365414d8cda3012067c0cf001a2a4402686350c1a152c0a687c9108a202c4878d7911b2244448a8a1f104a295c5bf82af099a107c0cc87170dfa1c84395857713fe1b14334866706d611f4132414d801a033c548804d0c6a18340c1814d0fb2206c42a891d12462384467817f143e20945bf8cbf0806198c33281e8829b2a4411d814d1522191c178877f0a46163c2c88823183627fc4cc884d102624643368df28307033c0068a91009a18d411d860d03061f6440d8855123a248c470817f143e20945bf8cbf0806198c332850c83071b8c0a6c14d0ab615dc46e88a113fa308c0c146e38c8e0d9c1788523183615dc4ff8999109a237436284030e8e3792291c905120e1f1442085228ab7198463989fd106e148c46d41e9855e07042668c1f03d22faa286c2af0382307c38b81e9974620120c1c6610cd61afc42687d111ba100c2c0896f0daa1b8c3b6804b18f9053654386c511ba22844b0840305fe147a067c6a7019d03b63608c591bb9033e067800d01da231c48a814d02af22746b18a08829b03b40678157101216140068d650306158c2af848d00ee05340a885e50ef9060e026800d0c6a24546b1835f0d8a0e1c0f48bef091a17a42ad80770306204406341e990121df40f8831103061fd2076c0cf0c72013431a823b0c1a03b43ec881b123a238446785b7197e05fc14781e905e207be16f81df0e8a1ae45b684ad0ef619c20f4c8e1123a16dc65f817f051e100c467885510361f6431c854b1216163c2c881e9167a20145b241e98d6e140c38f81c103863374363868d06ee0dc43768167177d03b606781571012161402686350476183428681ef0ad237743f185770a96241442081e905be308c5a980ec83df) (ReplayFast.packedGroup 6 0x27ba233c0fd02660d8c02880df01c604a424080c108ce11cc216842f14b20b4408b4481803e07c435d89cd002e095c21989f888cf030420483a500ee0b5460040fd82660d8c028862d057203f452c843517de11d406f84d9136a26c408b40fd8c5a0d8c0288add026603f40d381b9011e2c0421880e308ea11cc25b83a5090201da099c36300a2273c3168add155a025c09983a508ce2252556c05106c6273c31682b9025e150c52c8435183a0e945568c1906212ab631682b914b210d435d89e7022e007420b8aac983b273c316805108ce305a44ac0fd011e10c444a4133825e273c316836300a22b74099831117fe296407e81a7011e0f642188c19848e181a60bc43509e713cc2384467825e273c316836300a22b7420484bd00821cb416d8d0d08cd303e2388c07897a1ac22cbc8f1121623fc2b585870b2d273e099836300a20b6c31a89ad0efe073c60083a503e2301c020840900a218d427c89cf08e1301e1b1805101fe18d427c89cf03e211c425e82db0d620964161823898032ffc12c83d9065a08e25ffc099012a0b3c12c808d07b12fbe1b18051160211d423981bb096e2f9e1d28d3d00ed273e1b1805117ce0404219842f020a01044e78a5897cf0d8c02882db04b21dfc0e78be5161e03fc1118a59085a095a5f2c239013202545f242578082045c0f8821f04ad2f962228be3803a045a5f0c1a7078d1cb607e81b91595165e51a85970b5e0fd43964bdf89fe24025eac2070c0916365cf858d11e51ab6356891697a705246e94bd18cce19a437547978032005400b879688830fc42204bbf87ea147a5ddc10518b9294600a8a50975f074c1184bad935a1dfc0e78238974322b419f88968f8f1bac37386d70f8e03cc60c4b9982920dd25c6c29304f52e1e1138d3a8f8f1bcc36780f30f8d2e1601e80390fff301c3ff4b7591be100c4894937926e240a5b9c2e5189516362c68c66951700e454544c38aee13f45408a3116ee28ec5f085af0b62130c5b940f589fa1ae42e18b7701ea28ea5b9c189023620d25b8c9050c2a235a5b5cb2311b6186c48746098c5a18225b2c4f70d612d66314800c96a70d7402882d090bf37045b9885e961b0d8c58644a38952128c2d74b39924616e448a4a6991ce29a44814b2f9baa0dd216bc2d703f2096a51bc4e9146d2c8e307861511b12c4e16b825b053a1ac2124c2d507b209241504935926a006253bc1b914ed2c4649089130cc2249a582c61b0c3a21f24cdc2251a75148e2918499133601cc4d04af58d3e327256bc43b0c012b5611786049593025414a49e393c6005a270c4e109ca180214ac29507092b160ac899a953f09bc33b865694f317fc35844db89be136c5174a75946602344ae8602801f05640074a65808601143034935887624d2528c019002e27ba527c89d05ba22ca526cd2b0455291647489171aca2dda519c60713161802515c4df09b618024aac159034e003a425c673109520a64aa827104ce20a4048484f89fa22b2234c2dd109d1046234815908221de40474469812a025c2344a2181ae0c1a50ec7d1102621344a44a178f92202c422894893df01140208540882b0eec20a49ed867a292a168c2d104460962308c91d122a16dc30841e983d20e0a4efc661114127560878a5893971b1436189c9857a19846b146118c2225824e1c2bb05820df24cdc56714ca158a1e1c3c31455261608389c892fb12f420c497387ce17ea145c27712e6355c34a801702b20e0c1458c2c92e71a5c13a8d56928b30b403b81531ae5225627c8470852b0a5413d4469892a11a2428c90d12562c544ff4849957e244241dc2dd191903d607a8dc8904f24a446688271146359c35d891b1226249c47784fd1772242440b88510faa1b3459e850c906f14441814793802a006400b879290570b540fd877e904f2334408c909176a249a406c0d90af21462374c6890dd1063630a818c8feb187c67e455589fe15521d1c3a3195512265a18be284530d4c11441358f6a1222051c0a302691f8e3078a428f9b184c5e8419383262cda0bcc09302f11f0e2df8d4c8f7308bc5c641db8b86076a3dbc2df14891e9e2a189ca8f470d245ff4789845e2ce23c2c0991709127624e8c6a8eff0d8c4ea47478b162afa3a2c6730fa51cb620d8c948e3f142450e4425884a17ea37dc25b04ae0b4411c417783ae0c42072cdc30276196a061c0c302ee0392371c2c104711abe6df89168d5b100c471431d802a0c72351c1cf008519f627e887e8ce3260c43f42299a2608a22f8c8f30d0623b22adcb75114d14a66bc891686770cec45145238abe305c2b344f183f60a82263c4a9175d12264198c64852f124c14b419f833e069c0a0448586be07c4188448185aa0f621f5c4bf0abd0e865ad838d17cd09ae1d0826a87332be43e9431d802e00643be42ef8bee0c7435c42bd8826248a132c4950f6d09860808040849b224c1a58862846f0aec0e9823883df1adc28c40a5890a1224222404d843a34d2006c00d009a245c48f85b7125224ac052863511c624342bb8403197e1b1428f81d7070e032417f8d51114d0296026892b001a07bc48688d10aee029436241ef809a223c495890d06ce07bc2c2800d009a245c48f85b7125218342bb8a4d150e16c4492824d114e0d2411b424d87362bec130815302b62be412685e50f45)) (q (ReplayFast.packedGroup 6 0x6542e085f917e2063407880f310861b3c5ee81ca837b13fc4b4403f837a34641d08019002e005401f86bb0efa06f468c8a030b2e1364649409d813a02aa01fc9f70032005c00a8b5b007e0cfc2cb87e4807f2d6c2cb8c93060600fc1c38468807f2d6c181803f037a346436483a18b0a162c010ca51004100fe68c801700320054022808b0d0200fc3cb868319f602aa01fc1bd1a32165c64982dd15d6006400a80170aaa0e843bb877318f201143b3803f0ea600d404583d107520b6c35180ab001a280c345825515e21bcc0eb830107261b9c24d8ca287a3254c01086cd0b0a29421d0c2dd18f2006400b80150ece00d449d8b4f0756284c599868115d6269c498809d0e221c84055818f16fe084c1bb8aa90506098a181cb5b0b2e324c16e8015002e006401f8a5901161e3c1d08363070e0c0418181d7019209441e881388b2f06f468c8019002e00542cb8dd88743005c00c80150fb606f468c83a10b2f0ea42cb43a19a3206f45ad8019002e00543b380351bb2324c16e8c7b0df61ddc1d0872d12760eac4c1830301661eca37dc78f06c6006400b8015007e022c1be86fb04f60b5414982508df72d6c00b8019002a376464981bd1a3215543b98ca30936123437d472d8032005c00a877707422aa237dc2dd18f62bc43b38753006a1e444ff86c50cbe0e4c32a8bc50d022c0a2aac1bd1a32006400b8015006a152c2c489910b4e1b241d482b31bb2324c16e8c7b0aaa1f6c2c4856f15e21a965c588350b61155600b8019002a29ac2aa46a38c561f3a320c585103908a611487e48b57141c2e286b88b2f006400b80150d9a26cc2c2855593de0082279cb57150216ac5e28b210de5136600a801700321d9c3a980350f221b3457483b1150227fc3628b8b1abd12862bb892a8203041408089e30081126629b81a91465119e06a851888bf274c5d881051a19111635b834b060510b6496843d044e189c61c8b8715b629945538abd13a907ee30e8c74816b13fc5e086c10a2e0a440b784ab0dce1b7403187050eb61e0c22280b501b60bdc21681fb0d7102d600480b5198d111627f85170956100c1fb866f085a036c05a80b30d7219042aa442d8a2e12ac5c7819f833e1b3a207c58b1179102e2f388ba87d713f4473438b965222ea185cb1512550aa647b88ff0cc223ea14dc9630a36095e47084031229092636086c50942059c669422387ba10a2102ca5311fe15ac48541fb98761714337419f98420b84536866e82c328ac24c40fd835216a2052c9b5125a0f044ae407180a20d8c15c804d05b6019c3bf808b03720294038829d05260a6c0fd8249033e069c09c80e717d203f42ff845f162503f623886a516350296028804d05b60d8c033877f044202944f382b900ee081407e86a30862102c23886a51a7d03f61b180dd0e590296039807509f20814207867b14f211c2026c36300a203f418580430c5a0ae456e825700ee0b6c033877f009a022c0dc813901be0aa421886a2809b13e460b8699180d010e1118543061603f41b18051009a032435d8be7159601d40d781b9008618d41c581d705b626b41038467018e10b40528161136e270c15f40a589f200740ad882709b216145248471088a029427183eb0d61136626c85970c1e13ca26cc4f309b2165e4818d630b6113ce6e285b11209136666e895f0d0232ba216c91d122a249c2cb860f1b12339c6ad40438c6a010a1f8c8f111fe15ac4c3404386c601340648051071607c40218978848f10241f88018808703f41b1804d01922b2c0dc830b17ce01440218409048e02341f8c42d09e5091e021822301fa0d8c02680c90716091c1858be700a2150c4c682bf0586169415484f90d620fc432f84bf0abe165c25bca530d81119e02680c901fa0d8c1ea8aca871703f41b18acb06220f443bf425985b626b2026c2230a860d8c026841b0d760b6c4d6820704b223bc4758a9d11d1096612c8927144a242212cc4fd04b2146452282cf8c1e371212cc519148a26e46e2404d809a037c185836300a218d416d82590efe073c154404d86160b3c026809901fa0d8c565863505b60afc1e7898c861703f41b180e303762b2a167c0fd00a20d8c0dc8139012a18d416d877f057e0c2c1e08a76857f0d8c5d6404d86c6014402680df002a2f9c167863504b2262c27c8c0e809b18d40288363009a0aa61b1805105ae01dc1b1805105b613e44d684710812010a111c0fd06c6014409f8223161a037c0dc838b08ce013415f84d90552136423380fd161a06e402883630c5a1aec15c801913f10aa631a82a908e612dc16b807689b318d407e8b0d00a20d8c09f80df04460e2c23381b9009a0afc022843100321c2415486fb03f2120627c8076857f14fc21782be88cf03f40288363027e037c31a836300a20b6c27b82590efe11d40e7842d00850e2e0288b8301fa2c340dc805106c604fc06f85a9009a0e2c07e8b0d0372119a026c1f1009a005a233c53d0b51095e0fc82d50c6a1dfa111c36301c606ec58040fd8c6a03f2099c4ff09fa239207ec0fd026601441118097020a1aec12b801f1401095e0998363044606e458080fd020601440d386fb0616265a111c0fd02660d8c028846717de088c52c8433085a095c00d80ff047225e2111c13317de03f41b18051059e1dfc12c81f104462f94080842f0a6e) (ReplayFast.packedGroup 6 0x1e4428f86c1149600341fa8ac08243048417886bd0606067e313819e8607218c178857711a22c3c360865f0fee30944608c57020e0ea41df83031322133434082731612230a0cfc0a51989048643188930d76231c2bb804d117e1b1430d840305f227fc148813502de147a076c8cf118a22a443d80ed069a0d240cf40ed90f6231446788a901da04840cfc19f10c502d605a8962833f224c35d88c70aee1ed441988d10d8a27fc32f866b19a62a0462f858911821e044614121919e23142bb88930d76231c30e88a90f6a20cc0908519167a0354360866d18ca1b12090c8c50aee224c35d88c7150e232c3da88330d6613fc28786c50c8e230c32f866d0fa6344c4c68c6501d2035409040ed918a21ec2bb88330fee067c35b84ff1b0a03b457888c30cbe1e0443180d71496147c255883c8f0323441ad8b0f020e0c0c19986810f72329c13981d30cad067e2bb8b8f0a32145c4ff84ab0aee145c40687b510661fdc36289ff07260bdc37386ef0d721e041f1819e824305b4090495585c60344182415b82aa2b220a7c1a912a9023e0a7808e82ab0554047410d821a023a06ec0dd011d037e06f808e81cf056c047401d803a039a0afc01d02bd006e00d815e8227006c08941178036045a4bcc1f304a2094c3198054912b0d7c44a495f84ea0b1a4aec4a1121905460a8808e8f6713f42cc450f8d661b0428785d8898734a469f4103802e130a07fc10301fe1eca4a9c16d02e616c2496c57b0d81126621e8498912b0e9c1ec4827920a2e9448647e585de18123edc8b1081f103c45647cf89ee11d23d9c935011d1e5e21e86008f27162455f47919186218c5b788928f1f2a6c00a40c7818e023a084c17b06fd010608480408efb13ac0838b0f0f711dde4418387189a22321e9c3d30d611dd6444866111091dce43b81ed10f62cdc1dc888d06720d2c42e8b5510fe223c44187eb184911c65df847081c30384047476786ba34c23adc6950d2e005210cc5b70b7a08623a9c65709be196a3a6c359136d1d2e0b688348e5b255c66e4721947221a237dc2dd13d91b1e13b83828d4722c440e88c48bdf17045ae44998a7a126429c429d853a0802270c4e114651676696843f002a0e6c1de815506fd165e360892a8aab31cc3e444d9877a0df2257c3bd0029128e43a8345117911a62a0853b086e15221eec1ab1525024e11081f1012318ac4bf408f811e024c048801481e32434078865f12561284360431d8d5a35aa078c62b05b60e841b488bd0d2624a4358831d040e180420d84d509f601c45d8887511e60d140788ae10a590e8634986750d6212bc32a4369844e0c763158c1485df1a6c177430386b629f419842ef8d320052152c211153908ae364892883b3182400a40ab91820b94456409d86ae2d52022c98f169d00fe3698ba307ba146a010cb87085a089c496895d034e0cca00cc0390076032c3f940178d920acc36640159a3227dc501803f06d202740ec879704520c7401080ab002e006400a80450c462932114c61d0ab9083e2bf81798cce1b0204ec20f140602741d48229004202ac349801516b6005c00c817906ce0084055803f06d201143b387530f2e30f430686230c521df43c98a1b150e31d42dc840102e6078c6324229807e0da400c8017002a1ddc10783a9108e0eac5ad81790fc9083e00c8015002e008405580450d961a0411541d9804202ac349809d804202720e5c4a30a2d022e2f78c8c8043005c00c80150fb6346401f836913ee006400b801500421ddc26689d9045100d633986568043008400b8019002a27dc01f83690c2e34643b38753006a022c36586cd134e1a341078343042236ac19383030d6a0ba4173885705de065c1ee88430dbe145c3ba85710549022e00b8019002a296404583a11a32072c364868d002e006400a87670ea6076451d831b01e907664fb8d19007e0da430b81cb137e1b243468019002e00543b38035076624c4108834300421d84385875308d217dc63f84d90d6e2e8c2808325085203e402487f50486076405144d993ee00fc1b48617002e006400a82110bee1d4c01a86b910ae0f743c8851688d31d4c01a86b30d6a170c2e083250dae02c43c885188397008400b8019002a27dc01f83690c2e34643b38753006a1b1c0cc8bf10396083c1a182110606291c0c683d10d6a170436f83250dae1dd405889630a320a962bb859c841f006400b801514b2022c1d041cb93ee00fc1b486171a322fc41d480210eb2005c00c80150ea600d452c808b0f9a083c1d885f50fca1acc2e081790e961b5c5ad878f10a603445c781cb0a3615fc02484068043005c00c801513ee00fc1b486171a321d9c3a9803514b2022c0108b5b06922abc266836708d2136436481990aaa083c1d882a50bea1f9411f86b30e9607843c786eb0afe27ca2aac74d0dee0ed410883d089b3346400b8019002a008426684690ece00d452c808b0d161a3437b83b307430e843f244cd96b600fc1b48019002e005442387768043346400b8019002a1d9c01a80211a3200fc1b489f70c2e006400b80150ece00d41d48179192608441d883b307a21bda234cd190032005c00a8767006a008636586cd134e1a342c286f70b3600821e8c9bf0d1613342fc43a187720cda181c6b70d66185c52386c71b55063610883430c2e17d435a83250642))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bec0468d21161e34943ba81df040e2c443fa86c903ca2a045908911002e0f72238c2b70a82112c56789ef055215bc4c686fb0b0a0234260830b1a420cc419b877501fe0d6c1038b1103be01243fa81e51502244400b8d4f07bb15b415042b788960c2c17783dd12ee043c3408abb055226242ff89750d95023646c808d014f1a64053408d91b202342188470811b23643148605011a0bbc56a8014811b18240ef85e30df6265404682b701fe1dd44e486610ff2232a4e4c44b12ee279c4ef49958c5228b41e2815a8bc70d4c2f1831e8c130d6c2f188330661181620d88d9011a25dc18581e716ed178e046897708e2106c2f14471811a25dc314860107bb1a0418581e70d9102363148437145a023408789c8811b197c04682b70c5210dc5ce805303be15042c2844b0aee26342d786fb09d2035c238408d8c5210dc1ee82ef0c0a02341e6c4f7079a1ac215bc65f06b2089c64d8629155626540d3801505de0adc168860908c21ac23e8c6610cd6204c42687d10a1a232a4fbc44b0ade162454080170b620f2c1b549ef8b42167c00a49ed921e198448c49df8896277c1e4830a93cf162c18549df9222199c33488450f922a0403186e70ee2277c277899f0615277e422880b122216cc0d8830b0a2a289a4e7c0131319273615586ca93930bbc3cb810c930f10f421f898693870b9c536489d86ba2272270c53d0a72041427049bf8f3e0052080c43d087e040246ec2ef0d612276083899484bf097c50a47d783ce112c366801717162d5c6348a8106d518de16d86b08793079c2258dcf15022d5c4e48b8b0791112e4df890287931b2400b86cd06d62b9c1e583b3032a16cc1c5852f154a113422583c912221f2448788c70cd22f4436a87a10e4e1ccc60987748793198433687d114310dae15089110cda2872150c6690cc2285a0f3c5210b160f2207fc65f0672079c44e877511ba2c441a1838b05422c3c177836b013a26346f8832f12ee03a400a822d047a10ec300830b0fae0aa40ae80fe879326fc6b2436b913a1dd4588834307160c2c46e82a11a260ea40f38b0f05de0ce432f83cf079a0dac1e4862916c90f264bb84fd00ae15140a180c9136624dc28d436b913a079c46e83390eea2c441a1838b079e0a846898b0f09d6041c3be822d055213fc4e98d0100ae04e406480df0a360fd458c42a191ba22743ba8b1106860e2c0f383390cbe0dac04e84eb0f320ea4642830b039e074c1e483cd06220a8407187a700ee18dc27a8a6f0d6126fe330890686d722744bb8b1115222374178830b133a2e1427e87b3136a272c35f8c5f146a26dc2558911108a243c2948cd306d62dfa4dbc6610cda21343c88918936b166c666497791da198447448dd913a1dd44bb86fa91b3237433088d8913b223444e88a512ef0d24588489d911a22741c58343162122760f383390616242c44e83a91366264436588f111fe1df46ca489d9216027419880e9011120ce1df83c100291e66689809c88af2fcc18841e788ae077c0f387748df7277c44e4457911a21cc0f3c34d1621077e437866110d5057e16c8076826b0e8c1a983b9136e24f4062c0c50342006a062c0c50342057a08ec9bf0d161e62076c9f1065d012e201861b0d6617744fe81e503ce077c5b686e10dce12b4253851f08ae035c02540a3919e047444986bd1bba03b445488cd067e1b0432f80a30d8a0e4c53389770fee234463d8c51026a129c46285b5171620d209ac8d112ee1ed441987f7178a2312051c977014622fc41987f701ae1bec28f89630a32075c1fa83ff118617ac41e813493630e4c57986c2826b21ec313800c823b377446680a3117e1aec463861b119e0be420182f112ee0474362866d026925de05188bf12ee224c35d88c7119e100c2c08df492ef2abc467494f867e0b7463d49418d1625da293c2dd067e0e5457186c48a4718ac16d830389a61ac2051c303014618a446440a3860617b400688c30c1a028c44986bb118e233c2db85711782191c3608291026a0f6e0b7896281470c0c051863510f5028e05180ed862603b2051c303119a0d2430688a905e2299c4a782110196065411d87f70c5e231c6cd85b7193e354c54e87af047e133c05143038606230446889b511890c0e1ed88c9088e148446880ed139a0c0c46388cd118a03b43da88330fee233c5c887e315d21dbc49886df0ee213bc29186d50afa149a291c8cf0cda27fa181c0ed0626233446287b510661fdc35d889314ce233c6ee89ff06062e3c55786c515d22e2c1c9852307622f1441a8ce08a472d0436543db938603b446284370c0e081c4d88681119a1ed441987f71892117c4e382ef10c623440c383450d961b241d885851282162437b8469118603a4291832507b6215a4e6c313119a0cfc1a28ab71126013443149c391a22304462858b16ee106c4fd8b1a936b162c08188ce935b0654366498f844e33141ac89f09317069c0894987821a043c4f1497f898e2cea4a4c227066d25062c788d0901b186c41047b98192031a3c8cb910fc62522076c0ed11991e061e581b4899b16441e585b08243164465e40ed919e231445488330fee15dc07681211a36232418182f10d76231c30785b70c8e1b0433686c5026a2a0406a816d171216d426288d109de1f8c2c88940860704642bb88930d7a093406b85190d6e) (ReplayFast.packedGroup 6 0x172021c44b061601640a3860f12222afc2c8876f001e338c30680bb12ee06c4021816b0df62a3c527838b15e23144150416b8a8601445a98a4103722d7c5988014828f0c2c223844b00b2003c548898103622e043b78147122221143348abf143e2dfc4128591055e307c36f88230ec60c64383414788960c2c02c876f088e26040d886610cda213403083cb0f2215f40b686c480c31f8c3b781470b221e44379857d0ed601820a3ca81028d02ee1858447089601640078a91130206c40f380bb1502109c00b8a2716860dac6bc83cb0cda051e59385b281770c2c0f380590c1e2122046c5870ade1b1414885050a56254c2d88bf50d7215440c480bb0dce0db40a340798cd22afc5bf8c1f104901664f6800f9622112c007830b0d020164046838b030e06c403c82a912761b2436582c90b1e0ea41d883e906d62bc437d400f88960c2c2bb820d0552016400786c502d60e1c153c3bd15d9003e02c8097001e02341c5865f01fe0d1416d81df0d6201c426984fb0972268a106c08d071601e62c4856f15022e2c191405983620164154830b00f2005426089f680f30bbc32f800f08960c2c02c82a905a61ac4274811080b3003c0468059059201e44bb830b041a0bbc300843f137d05ae046838b05920b941d5844b0bda05aa106c08d07160b2417283ab089617b407f816b98a205aa0aec6b100ff13dc00a40798616112c4c1838a80b3197c00782ef011a0e2c02c83bb002a13044e3897700fe0f3446c40598cbe003c177808d00f21bec0ae897700b20dfc67683d309f2134c25c856482bb0e2c19f830b089606c40f38a2713262ba4540801700322d0c1b586e9099e2444551866d178901e632f800f05de02341c5839b127a0df40a9805912ee01e404c84c100fe236464d84f70c6e32ca03fc30b03ce112c3eb857d064501e600a85a905a6099c41486b1097201da02cc2ef0f2e039c4e389e2801f02341c585ed0362197c306862b0c521dd407f8079056e01640ae830b041a0cac1ee884d1222003c00a893509820a9c1b5807f0896079c29387d112ee1bec21f83c8801f0f74426832b0b0a02341c5860d0c5218ac3ba80ff00b20c2c10682b70bda061c03f83ab001e0b221eec32b011a0e2c30686290c561dd407f80590616083415b81b10cc20f740c3845106d6163c22544518616149c37d83e905920eac17283910c7d0fa60ac893c87bb0cac046838b0c1a18a4315877501fe01e402c830b041a197c0ae82b70362005449a84c1054e0dac2258d650a4e208c21f86fb05920f261cd837f1966349c073432b811a0e2c30686290c561dd407f830b041a06c436486cd07660cac33486610d0e285c540844a865702341c5830b0c1a18ac3ba80ff0c5201e436683b30d9208342f68813109a0cac00a84c113d50cae02c830b011a0e2c315881d05920adc0ac893d138232d202cc30b079201e41958015030e0aa431488d90362005c364805906d6267c267868708a2244202cc0590ae61b140b385530aa20fa4265863d08fe204c5d543c987920aa2106cc5107620b9436582c90d120832195c2a908960cac2c4830a8657112c260808d07162a04185832383622ba423842b78c5603fc03c82b7011a0e2c18583bd002a130419583a90d9a0a9c0d886cb0d120a843308585089635942be843f0d8a15040b780e903de0c8a195c60d0c561dd407f8629056e0c2c1d482a70d9602341c585ed109a083403f42a7811a0e2c574844a841b244446c8c51041a091415386b705ba090c0eb85d70df601241cd81df06c2115a15bc3a90c561dd407f8079011a0e2c2f682c9056e204c426832b16660834674830a8657061c1e342b787160b240d8830b05ca0ea41e381870c7e269c6288391054101e631580ff011a0e2c2f681b1054601e41d483bb0616269c16482e518f60dac02c83910c7e01fa0b5c9a70d9a06c42c8836b00b2208c15b807e80f30a8c31488d90c561dd4306808d071606c4185816b12ee0cac1ee82a90896164403c836b0a4e208c37d80a3073624f41be817504e210f407343dd86560f261ee830a865718ac306830b054618a446c8775011a0e2c0d886cd0766112c540807906d50b2646582b78cc2231a03fc81319d101e603c807f0b1e259436484f30d0e19b4488416b8c5603fc31483c911b1023604682b702d625dc185801101fe0f220d8c66b0cce24420b5c30b03620b240b5810f066e089c3ba85fd08360adc046810f066e081c19883390cbe2c441958b0f03bd0cae30f80490486325c22a416b86560b240d8843f083602343c48015066e0cbc15180e9130e041c19c860d0c56077c5888775009233fc22a812517ae129c4cf816a86570b240d8843f083602341958789002a0cdc19782a301d2261c08383390c1a18ac0ef8b110eea012467f8455134e1b3409284a7015e05ae0b5836a865706c421e843f0d9a16141958ac505520f762c4844a86572c44164810f066e089c3ba808d040e2c3c4c681df0df61fd40f68a60859334440d8c2b7145e02341ee80e9021e041c08681df0f2e00443058acf0c1a1dd407f820706560cb400a80490982090c0918125059206bc0b583d9070e112c18586c5036212b42d68471802e0daa1eec54108960f741d488330b3e0c2c4c882a887bb0adc2a0844b0b0a2b3c4f782a908e200541858187131a)) (q (ReplayFast.packedGroup 6 0xe1c1d286c5093615dc36e8a22838f13fc2b88bc1070e32c41884175807608ec40f803906262c7406583270fde0ea40e387fb0222203c3fb843707360df40ba8cb31a39071e40b8037007a071c1e44307886e150c27041c78806071a15bc61b17650a1619f820a84d30d744c24259806e00e46044111902e00ec01e8a9d0222071c3f74111903e205c01d803d0bf60964307881b00061fdc019881b155e202c4098795100e15dc4ff86c505220e1c61982b7094e04444014259806600f401d85fb0f2a26e45c086b310362abc403857713fe1b1428b8291189d006600c87ee84171aec3f741c78d76202a0b4c033147603cc3d986cd002e0c6c5fe40ff84ee09bc0aa814b091601da05fc36304b1023e04780768103089c033404780861b02019c03310a900963058d0f066500365f8820b1372133c214400598aa16c2001c00305e207b2001c0470476000c0128029079a0e3416f890d12f63164362828f095a1b740e387150d720034002800703862cba023c00310462432006c38d0d8a009419a89c50386153400240038006205c0128029079a0e3462c86c5051e12b40068047066a070c04081e51866190c012802918b20e3436284ad051e0f3437382df16da1ae2040cc59071a1b142568025051e00a41e686eb102e0b7c0e383d7000a1ae2023c025005231641c686c5095a0a3c1e683070006003436e873f02320b7c1d58847038e0d44142400d8afa2422001c307004a075c1c682df05e23164362865f051e12b4001857d0ae605a4276884706e61edc19c87730752070c16d841f100e23d40068b5504b61dfc13488e7008e235c5b883e1120607ac2f5872507ea1d2463e400398b20e3436284ad004a0a3c01483cd05be1b7437586ef0e2a1c8c397807d0476071c35c800301fe001400381c306e20dd41d78148800b009462c828f071a1b1425683cd00521bbc39786eb0e461b7438a82df03d6286c6e980bf029202040c883e48007000c03d8005100e07ac4bd8a1b17a50f861478029143617446e986b90e5e142428386da860f0c1c1c683dc860f2e5403e838d0d8a316432f802503ae00341f085eb07ea0c1a1f0cb95071a1b1462c80251ac6175c183c57712de21a2134c35904d10a1641b86b881ff009462c828f071a1b142568029079a0f5c07f40358d2600d2012c2df071a0c1c01383cd18b21b142568171004a172c1f082850dba30cc38a86b90c860dc41ba819101662f040a4428585be0e3418386c502e23164544828517da0dd40c880b30ae228840a487130e6e108449483ab0821108616f838d060e1b140b88c59050a0dd40598bed032215c40a48711144215dc3348a89079a0bc41a48773083e21a42bb83a9121a241c403836917d6371462b8bb91b99107e19f88b08823211c1a843e9808200521f0c2df071a0c1c28886c4804b0b7c1c683070d8a144401243d38eb6195a012c2df0d7231640218639071a0c1c3628171095a009c54483cd05e20f4c489880b122e30cc1a48a8f050a2fb43b9836906ea243c05985c30b821b6436d87150e5e2f0401243d3871a1b140b88c59095a009c1e682df1846308436e86ef0e2a1cbc6e98571155e0e343628c5905be144406886b9029206441e94025875a0ebc0128b9887a70cd44e283d300490f5e1c686c50ae6316425683cd05be0f5c1f043e585020cd21f0c1c70d710f7610286c487af153428581c30f6d071e1478d0b038d0f4e0408148879b28242bb8840838f17440e343c98c3e114a1b6c3e1172d02d6495857110b21f7440f80b486d713ac6428b5486570c44191c6bb04010c6645e8343111d0b2617b81ee856f1d144258015077a2bec208400d8c560032104c20906490aa62a1846f08ee10dc006414f829e06e40ac83bd15f606b2150c5bd194109a61138252841b37c46f5833080f3199c03c41e78d2e195c1348d5a83bf195c32d84df092d06c634986568313038406341478d2e195a093c393181a30a2090c9d30a8610dc2e48625020a14e42728d2a81ff15cc37540cf81ae219a05dcae90dd101762b880b480b317dc15885f280872c4405d805d09a20164021844b11b2003c0d8830b0a521f8c2c8836b0afa1b140b78b8880bb02ec0078a9100b2010c591844b11b22e040d885f50be61084185805d0fc6164436586610cda0dac4268af110461c5c383870116ce32fa05dc05900862c8c46c800f15220c2c4a0805900862c8c22588d915020c2c02e800f15222e044c089b70176077c02c8043089623643668ae9075206541c58aa506b62d544bb40bb801e2a4402c80431646112c46c8b811302197c05d8661019e0c2c07f86c915021b3434089b706460ea43e883cb02420e2c2d98b1709d200341e986b106fa0b6416983d70ffa09ea07fc05900862c8c22588d901760c2c3f18661019e21340078a911702260432f85890b220aa44db800d0afa06cc41186c50b6a05bc27481270d021ac416d877501fe275a093cb810be61b2c2268707068a049a067c059001e2a444a0830a817701640218b2308962364185805d922219a44228059001e2a444c081b1128235e450f8825157e2dfc55d82af083e307c38b8823019d010e2258059001e2a44223830b0176051c307891110162114294876f157e2dfc2c485910086077c02e82af055617ec1f2864e80bb06c41b586f30afa) (ReplayFast.packedGroup 6 0x1aec05e416580e6268425884bb0ac9051627c8b590a86148408c86bb017a106c23a812b0a7902f6019801919c6205405e82e5127620741d580b918f613440038b40817b232446382a510f502e6019801905ca24ec40e83ab169e314463d84d11682021c05e80b90e5e1ae4554837705061912098c0090a8600ec0268b59028a059420d8437026204a435d8ce3102a14ec32080a2826306e40048433002a0b4c217843708362d640a281bb0a8600ec026836102620e9403b8311053e07d40fe80a304c2338c09f84610d621a0449d88148263002421b841b16b205140dd85430076013427c81670b0a14ec09882a9096212ec6d041678d76028c671881d102905965ac81450a86059427c8475026214f20b2c1bb0a860d841d2858300ee059418881f50a7a04c44d08261165611ca0b2c543029f04a429e4145837204940a289ef022105161cd804d06c20eec0f4837d04ce09d413889450656039c09b8d44824b0e6c2178433002a0eec0f4837d04e2039a088c5430a710026088803b004201341b08119088e049400481451bde0af40a785ab006600646288aa1191a1ecc27e899d0b8e16fc36f86f70ec6059c36b414f857a37bc35b859902ca053c48541658d6e162c4d9831b0a55053e019801905d20b9c35b8aa102320bc44ce8581029e0ec418d86f3126214b437f80db007d053e019801905d21adc08c82f10d961a2428a86ff0d76036c0c7851a828b053c35b82e50a3203240a283110d76028c378837d07521b340238d6e828b0e1c1cd86c5119d00262238009070e0e941cd848d028a1b140a782e5119d05162b48ddd05ca0eac40e83730b0a05142b04009888e05940ba8def0f662a844ce84fd0d76002428d84a902e20b946ee82a7031e0a8c00b80150b0a2c2a0c7c03300320ba417386f71262215c01f83fd148905c601980190f662a844ce84fd18a232341b686f30dbe24c43aa8763080e2e9c2db816781e6302a004c03300321aec6f787b3154213f417880c902e20c44378816718a2323437986df0dee1bfc3b1872701b600245e580f31aca14b41928219100210aa0b3c019006605c417882e905ca036c6ee86ff054e0df437983a90776059c00b41758d76053c35b82e50a32028c06482a706221bc41be83a907761b340b3c6cb002a1614340829719e105962b4894b029e1adc172851901460324145832a829f00640198c7b18a2053c473890b0f8a1ecc56986c50d821d5c6ae414f806600646288c7b17161bcc37b89310eaa1c2c0a787bd10fe23c44ff81650a062e8c07c820882cb145c625836d0956101a0a7c0330032314463d8b8b0de61d5464687df09fa267451a858b07c612940b48406824b0464223803311e624343ee895d125628d436285970eae163414884ab0daa2cfc3b68004822300ec08c8111016b02d44804111823200640998b35040a1b3400b83b3022223fc478890b182216645a883f102ca20d2088c033003202b447a87c500b902b600c801715021a9201ec033133a00f203dc37106ee059c0c7406187760df415a83d8807b317c669403b9176013443c840b1162046445e89ff0d8a2e2c35d88b30cd6018401cc8ad0fb6040a010c021068622c401c8543115a1f6c45e8103117500e60108343009a0d8401c803b007a22bc1a188b11176102c03d89fe80c300cc00c82910f62111c4598b29189222d43e6806107961d2a03dc65f117a1aec594807b061e1bc409e865701d21d6c5cd8105115901ee3e98311032603240f385191926213c2d08bba807b00cc00c802106861ec408c805d117500ee0108343117606e40d78021068622c408c85e70b621f6c00c80330b6216d426284e90f62111c02e88af16b222f42c889ff0d8a338414884ef0ed61db437986d5054605bc649851f086602b201cc021068600de45d838708161b12010c04d111a00dc35d803b009a221443c811900720084360804318920a2c33e8b7310f500ee02688850232221c66b85b70072223c08e8021003200cc442888f0f521b1436082910cbe010c2f2828b030e21ec1c88790807300cc00c87a9007500de019804d0d76221401b88790f520d8401c8311111a075c378829d111e00f44438cd70b6e176c63f85dd00860ff408e865711061a04574872c807b013443c80370d760d8401c888d062200f4447829d0de2075c442807b18ea222432b8b070d021a7c49d801509b22ada03dc04d0c1a30f420d843710fe283c441403d8066006402687a9023200ee02e888080731aec02680370192038c06f888d0072258c4404039809a223444185770d82010c32f839903ce099400a894b029e202201bc04d0eed00862bb8882803304444078019100e202c01b8b850ff631244098c1b1035006601c87eb0222203c00c8b8506b2008201bc817006e00f415b40198fe600ec35d8018802318ac1138011014a1d9c177403b850a205a01cc0390fce205c01d861d101601ec35d82590fdd00e601d88170c3e1fec088880f007200f422f87fe82472c3c054c2ef015101ee40b8349041500ee5c2881f102e0444407803b06860d341a487f30fce1fbc3be809d10060ea44c88806807705d43f9803b0fde09643f38c890fee000c40d403b806605d43f98037007609040eb8243050e0444407807b00721e541a9881b038e200c3be87e70246049406a80c90622))) (q (q (ReplayFast.packedGroup 6 0x1ae41b684358b8605920e1c39307b9063e47c82dd136223f448082dd18a2253c55787c1086a084c220814f03862e3c0c744418882240221ac7c111fa240416e8c51129e2abc065843508831dbc47a44358282053c09580c503861c3456986c1171e12ac53d80f8885723e435d860f11ed108628d880501b505a62cc8ad302d1107e1b180dd0271104619689f088131a4c35843fb899a2e2c15443f1876a0aa43a88bc70e3a1e02056c4cd01590dc630a8a56851316dc4dc805906e105d654085af0d821b140ba84a704c9070e2b887c10afe034a025c7c111fa035c02588f706961acc35b85010a061114572830507260fc41ff81c3051218c444041c383ae1f041fa83ff0bd60444031865f0ce605943b488fb0386192432684cb09390fc606b82050a3d012e201851b1712160402543e58d560f620bcc57b02f10f8e45080d710dd0f865158440803b007413043d78056009c28e41918b121b3400b876f0aa2064415443cf8722079a1e6c15506fd0f261028a96878b09ac0624325933e0c92119c2bb175d057e0e7823281b3106c4dd40d181a203640af423991ae29a44824147847208dc0a343998e1605121c6c4350f9d0dd635d88f685170a2c06243738fe220ba1b8c1450e4e085a1aec5850ac22cd219dc1ab15a10cd60868ca6861b0c3423f43278eca0312192c14116f90c8e34e865c861b1cac0a742e9938e0bbc56c801485cf0b9c00a41e183c20e4c52a42e7878a0a5216cc92111420cfc45b42cd9252245c6a9891e858f19a433380c4858b2cdc445833b117109b61368076856f05940a242498aa2153c40e824882bf057c06242b5880625842ec828f053d05a60a080c4803300640b44033806630ca025c0190066012a02ec0190066017203cc03300f101be00c803300dd02ee00c803301750aa600c80330e0d0a9e01980190f2100fe00c803e851300cc00c8288831b0064019818c854b00640198c36849300cc12440f5806603d214fc0331b950a6600c80330f8d0a5e0198bd0852700cc545428b80321c7a127c019049d0a1e01980190a190a160198c64850700cc00c86fc81ef00cc00c80f684e300cc00c8ce884d70064019851484cf00640198b7884cb00cc6694259806632e2121c019006629ca120c019184908d6019801914b9086600c80330f55082e0198842841300cc60f420180322e8a0fec01916d907de00c803317d507d600c80331079079e01980191691071e00c80331789064e00c8834831f006401983fa82eb00642444171803200cc5a0416780321b4a0b2c0190dad057e00c86ce829f00640198930828b006401986f6828300cc00c86f28263006401986de8257006401986ec810f00640198086825300cc36e412580661bba031c03300c5044601986ea81a700cc36a40c580661b9a05ec033107102d601980190dd101fe019895680c32c145b08884807731d401d400f801e1b0201dc9151672095c2ee40218666262c197401b9b7a247a004c01b0736002403f82050a8600ec010804d06c21aec18680d3070e150c08c845f00c2028c51485850d8a207449540618a42169c0a28538803701fc00485430a4200ec010804d06c20464030801b062202d420d843708661aec062812b0a76169c57d80bc818b01cc062853b028206e42d340c58836148408c8105018a00540f480bc816b0d8400d831100c200242a181310a7214f42c2812b016a059435d89f90c1a13e423783f5097a12c463683a91a2e19546c040b58812350c237401b80c201d4026832303ee07440e7801b061e0184039807f0012150c290803b004201341b08119016a034e0dc81050279006e0e881f700c201cc03f80090a86148401d8021009a046429c8bbb1272106c00d8383017902d60df801b0706169c26e84e513d219740b3406180c200242a1853d02220184004807f016a150c0268361020a169c59884d709ca04ac2368311024a1aec069412586c20c4414c8cf682230184088800880c3002403f8543007600840268361083610dc2178433024a01840dd80770a7604a413081f506210186290836102321aec05e853b020a018400a412586c2169c29b81b9035604f41ec80e302bd034e0698200816b02d40dd812500ed051620d80bc824b0b64317862900420024306807f0372150c01d804d06c2046435383cf0d42049408885850b4e137409882930cb22a440a2837d19510516172881d17be1ae2098c14f06210496350862f0c52148420d8433017a00541358267046a0b1a05ac0090a860d8405a842f086611940b2814102860414071801500ee0b340fa83d90d4e36ca05ac07f0012150c29c83610232161463683a90d9a02d203fcb5906c204c40a283a50012150c092817500fe05940b88015009a14e42c282d307b20ea4162818f00ee038c195418f8e521aec366885082e3150c2cf853880ff00242a18131028a0e9409281750a4200ec010804d06c2046400f81bf0d760c1c20b846d00fe05c40b34175820a168429f41718d5217920b3cce3195202e4428407f854e018403f41258012148401d8021009a046420d84370d7602f41538124828b04c40a2416581be098409e414580ea00242a1836116b213e40a2839b054e018409289ef08da12ec6bf41458012117c27c8b590012150c290803b004201341b08119028a04f40b2846d0836) (ReplayFast.packedGroup 6 0x9163358ab0847f084c5618a9d099e1a42118c3e10c0108be07086bc845311e42a7421b87b60a1210bc5bb0b7a0a62102c2610a81044e1ad811283ff17ac35d837281ff03fc32b40dd81ba031a0f2c5170a32035415241df8176289a0e8c1d11719072653188e682ef12fc259865882e3025c04a82e682db32dc0884155842e07240058a14824b338449640b9934e0b9405c800702e1023e08882a50e061082041c26300f5012e1718164804b240447f808f11f6009444c88fd02ee012c47c81550006230c0418689002e10443658b35115e0ea43d08881045223dc31182e913ba043c553815a810723d447f88fd02ee012c47c80251132023c57887c111f605e42ab80630ee2049439a81110e4e034c00188c3059605b40c380830b222ba41e586cd115e16cc0ca87a109de2204114861f043623dc22686230a5e0ba4472416d831e163c0a7408f840a05b402588f9004a226447f81770006230c34988f515e224043e084cd0d821b145c5865f05220e1c32a865701a609dc0a7808f1a3e1044457416d809623e447f869311ea126c2bd81830d8223dc32f86230caa2f0c3004155920223fc012889905ea168c0b681870b0a23fc012889911ea1f040aa88fb031f02d4364415582aa012c47c862302da06ac0d280250ce61de43498c490caa0d9429181ff0bd505560b681ab030e025c2c288ff02ee012c47c8025113223d447e87c111ee063c00188c303be15740f288fb1202168c0c186cd048a308c57886c9024a1a0439a875105960ed411f8a55040e0e1c691815483bf22044808025113223fc00188c311ee05b40d58187012e161402588f911ea1f040c185a318462bc436480c50d02115416d862b07421e5c6768154831f23dc0b681a90356161447f804b11f2009444c88f511fa1f0430e861b110223544a488af1202168c3648c49017623ea0b6c58511fe012c47c88f50b4624042d384c1087e05b447b818f0c1a2a0c0e1c04313fd063e02588f911fe009444c88f50f821b3436482b30006308c0c18af111860494069878b029e2ba445787a111021574347416d8b4e13942d1804b11f210fc5a6408186b202020aacab906fe0df40aa8275107d012e02588fe829717d42fc85c1085104d615782a882670c0c32a40cf802e0fea025c8f5004a22640bb85770bda1b043628393031e033c02588ae819f05dc2f680251132063c06740eb81d6099a06cc3b1135d017e14887430ed61dec1cb805f02de05b4002866e804b04cc21588f9004a22bc22988fb11ea2404574876f026a070c461839b02961a0434a875b07762bec49e81a10d76150406c88f68297240401288af11ea2ba409988f90ede070c461814b08a623ec46188ff11fa0bc447a87c10d7623dc1028b9113fe1b1432f82650caa058c243849103bd052e1cd845311f60eec55c8c61127a09d4047883f02962c7a0e1c13311f223fc47e88f50f82208c1ba40058a3e100c0024135920223fc178845e826723fc178890108be114c47d8025115e23fc48085ed0896230c099865f096d04ce62486930612195c32a82770a4608c42ce860a804b04d4480831311fe114c47d82f106d204cc0e18585166a31240128549045e14e209ac90111fe23e447a876f11fa1f0409a88c310462b9c1bac45106e902c6058816688bf2cd40e144578cd23012229c63911fe1aec1028046845f0d4c21f843d045a08bc6828041063d10ae21588fc804b22bc1a9890106de20cc1d483330d961a0401288fb16fe23e421f870e804b22bc480836f07520d4c67588c31066349401288f911fe114c1ba4025887e009222ac8fb04d61b22193c2b3064d114e47e88f50f821b342c8858f104611460a682a688970b941d5817711ea20742c8827198a209c207bc4230282324407b444586b608320efcba903bd11065a78c7901d601fa208c2dd18a10f7630b87c30b7e047453f8b7f157e0664154432785560c9a07fc655011f09d413780ff002a121c3c2808e87a71e8c0fe43278c92192c2e2849f09920c9c23e43bb877612ba0fdc66b01a5070e3e088f5040a05d2099c8fd110207ec46a861f03861acc09984eb020e02741038b0f0752240436685850a82340420d85f711f107ee0fd81c3840a282c0e141fb82661e9c3cc41c391fa0d4c44082050a32032418886bb161e075c47b86f103f61b0447d865f07a505de19c88fd11ea0f74440834d0686219c4578177190e240459a810311c905de20888f703860f7447e8881069a0d0c4578339040a23d430e8c3f02ee100c46a86c10b9e0ff433580430cda219c3e088c31046031412781bf054204cc624836a88231aec0e143dd83860dd40e1833911fa0f74306861b0c1e235447c8441115e341c2088d02888323f41a2804d10cd101e3b8800487bb0814360866b0cda23d447e8c1b11f608140e183390f821b141c381770b9e100c46a804d10ce0d14457836911f224043f1811d099a0c9423582a682ef145c28f80c902ee144a0cdc19b07d90c162db811d054d070e44c88fd0696219c19f88af0672070c64382f58006230a0e1c20511ca1b1417e8a3080970bd417f8a530006230c55787c10d822e3c22085190a3e311428084ab1912044443387590096101a067c8af0386000c461895507ba1afc2208c89019e07bc1824441955e1f0447281331a8e2b4c518811105ee)) (q (ReplayFast.packedGroup 6 0xb6c01b86810d62134c341865505b10a9613082c5023e18c416d80370d020a9201bc2c506720d6c53e8036854b1ac426a82a486b71b2c45c885f0372073c02d88b1117622441a5835b002a0a8c0018af107e21644364435b91620b1408f863106b622d44e38a27072d0d6e13081cf00b622e445888bb11220d2c30a8abb00062bc4364819907e20abc50f82d90d2a0c9e2158654806f0b6c01b83d8823f22f445d811f0bce0d6a08fc8b911220d2c42f88b111760bec0dc81bb023e1d6c193804685f716242b780ac823f0dd445c81cf00b60b14458889106f222ec17d834b15e2060c3d88c2301a61c643c08bc7023e0ef452d42fb839e016c45c861b1122197c57c86c305b20bec63a4327916222ec2b7837503061ec44488c2315e2031437c80030d021d6c36586c905b20e2c0cc83270769047e1ba88b9039e016c08f82c505b622c444883791176000c454834b15e2060c3d88c2301a61c643c08bc7018a1be41de85b30d9a005c27483b50d62065431588b5157e2a9416c839706fa09bc13a807708e20f9e10b82e8877b1ec445c85850b220ba4153852311690de61ba88b9039e016c42f82c505b622c444887b10ad20d6c0d781b9178e16c42da859109d222ec61186c115e2011c32f82a70eb626a445a435b86ea22e419c811f058a0b6c458889106961ec41ec83a9117626cc4d384cd0d96000c0c18c230d822bc40238397038e1a04454865f054e0a8c22783bd116a34143158600823f0dd445888bb070e224450d82d900061b1436188a90ad215bc32f8ced042e00940ac83790eb6196200ec11f0039073e45c885f058a0d6c4488339039e098632f8260839f100c1e18635017e014416d825b039e1ac427b84f91176102c03880770dc606ec1ec839f141222a21adc2c51172217c1e183390c6a02fc02882db04b6073c4488cd518de1e6c1ad43c3817e18d416d82c3057e1a64038435b817e014416d863504b6073c58984f700e21b8c45d837d000622a21a4c63505b6026427b88dd057d0cf6178834905e90cc61dd837e844f37c411342b3802a0bbc567425586fa2332127cca1049d089e0118014844328fc46f41ff80062332013c5c5004d056e1d8814082430cf443840278b8e009a036c92908fe01b466840bd987a28cc05dc10f063d01b605e847f1226188c490835b00da02ec466815b138e048427f81a1077607cc0ac843f02c30b8c22684b302c107ce00a89e3128e11ba0dfc585087e11c42d782ef09d20aca0d0c9db08e62772090c9130c46056c4e3865f1212249c3348667077615dc03485170a3221c41fa812103fe237c0df83f7004d056e4778d6709fa1ae431d86c8817701b403e40a58376107a036c47f122602f435d88a30c4e242449087d500da02944778927131e077c45c40a587521e7c31389c7085a005445c83ab119a0294110815b052a10f40d081a50a810296313896b0c0e10f404881f302b5024616d8255012101b6489879f0c4e249c0ed89c70176005445c80a5044e043c03641db9ace1b3205dc90912261aec45187d501761b2a05ec47f12260d6c05e81db1242246c24683e70d76228c4848927090e22e41dc835906620f0c1fc810f021a11c414a8015088a054c21c82e9147a0fca243c6670cd21f5455780d316fe1dbc57483b1029d0f9e23f89131212249c2bb86bb1b59076e49081bd123502f6243888b1242246c5e4835b08fe244c2458969157e0c4c48485910b1e02f41548b7e817b140c3ea89090b1e14042c880bd139a076c30c8a1e83b717ec28085030faa0f9c3af86bb02ce076c451448d9b6e23ba245c8b908fe35f41d883b31236248448487d5124e33442bb8aef058e1dbc0a0448788fe244c35d81ec88df039c1c2435b88fe0d6c46682df19a10d6e23f848b090e24241ad83b9125211bc198448b91720b7466844898b1205d2243c47f12261aec451892710e21adc034890888ff172c588447d934e053a0e8c09503a2136223cc6870b1e1b22239c4710d362b62238c43f08220052233c57908cd11be0748107173623ba236c2e91b160092235c0cd053d119621d8b4c88bf03cc0b340ed845a03b2160c4eb0582027222ac59b135a2a92006c6b30019002e309800a807718e401d41038b16040a14dc4ff053503fe22780fe854b266c15244538a96125a012c565004911362b180248897352401240e781ce00920a8c15100491116247802482a7054c012415982b2009221fc5a1004910ae24980248823167c01243cf892a009210bc48d0049003635a82168017002c006403b8b9600ea1e4c33f08210a1e0c1828686d7152c1e44185871e0f3a091c629024504261ad878e81a306140844027804e03421abc35706d505ae31a816a854b2e1c26140718c5a01c214fc02b054900a6014829e877f0efc4f04421906611121c6c62907190c7e1a9831e880718cc41543e186be2f9a052c62701490f6e31a8b5287972f3c3ea439996e224221cbcba111dd093612688cc80b7016c46f4375951e244a1b9cab711990d966cc892880cb01944934363964a24a2181c7e90fa90bd63b9888a85d3157c01242e78ac20092171c56700490b2e30a8423105a2f34345868d07310ace16986b084c322ec2f386c081bb098406e4277865e0d4c1ac81ec84ab09541b1805484cb1c241df898d03d9098e0158a350f79) (ReplayFast.packedGroup 6 0x18c42e586390ce6008c3d688a5113e224c2bb89ff07e2133441186c50ede2d1c1c3838f010e04ac019872f0e2a12ac67080830a2e06bc35b850307da05241d4883306ee09743a940238d7a19cc31c82db0c62172c05182df00062474121876f15ce2d1c043812b028a1c9438a870d0dca02dc1ac800702661a543ad88330045001e11d8447009e001a05bc8bb17f62d3c49d80b700f5001e16f852104760c4c0b5887312660a74525838901f6001c0f5441d95e205e420e40b595e202d2046c08d1561114e482890707ba220a227c92314fe04d221acaf1123222d405ac55702f202d2067c5890ade033a216c91d1ade2afc49140839122227c452889314ce36341d58a11169e18e45f68082883f19cc099441d8aae031209acb7f157e04d450f4229845219520adc26b1606050205ac0c515d202d436486cb0b1e056a1fdc74d077e2752166caf90a4507ee33681fa842b2bac10a82cc86ff161417141e981fe0dfc0f483bb08e210ac17142a788e20b8a041c2130105055648e811d028a1c9c0988769124636543c98155143d082e0168031872200c2016c14d0c1e16dc08e8b91054e079c01641678d6e0bb44da820b0262053c56f87690f76059a1fcc8c10f4222b2022c3ab008a1b321fbc3cf0cb90fc62c483f0862b197c18a804287e32ac42b7865f05190f361e68014819f033c4c84271875631ec13843df84ea0dd2170c4ff05c1066e0cd8d1e85e721a464488c48033242c4958ae90fb235bc00c88f083df15dc17981ee87b31a4c18443cb919e1e8445d428f904a287c5bf82af0415098e105828882a715c4131805c81ff054c57c80fe80531774645828f00510f0e4da8168877b0b1402e42b78d5a145a059c5890d921a1c00b89910ad613fc5a883fb1822153c26689c3016611ec15b43b58b162b1a1d9cb6911c50e2e1c588a087630d6444e805513c9050e1b081bb01c6050a14ec34b181106b60d6820d906608320d6c6f10ea606b414e438b869621ba03fc2e50b6e2d1c35c8c7f0a0201fa1bac471065d0d9627f856b18e1072645881c910d10cde1e782e2865f044c226815900290c966eb8d9c81d3148440e893b07561614074432390a60bd2186c81d128616145fc82e885d712c422942e18bde10d435c42d988ce11aa121c56b0397162427f84cd0486072c28b854f002e16541ef830c827700d43cf813a83bb16142c8844d17b615a428c400b8016077465f41cb8aea072a101c203058211c2149c5030a02031410c875d03fa258400541e38b7219940f1411b920e2afc482403f802e13f44da8b9b16ee1ae459e814f05520bb417580b1052600fc192811b0b65078e0f185da831709640c5420389d6041c10382030a8103a65a780b901d2046423442c587961eb215fc24f01890986474860f11d504d60cc813484a313f436589b5107604d211bc3fd056d02c627e841d147625c415080b0803313f400c422b83320a0a025c2e1009508760438b4483bf240c30d88d6838b085c07f80248053071401441ad89b60c8a0c3c60f122d04862c3858911e5008610f8020823f08b4010411388560ba207cc3b9045a0cbc089833680e3007c04c867904f5016e12882530c6a015201bc2170cb5007602d801d1ace0d9416282db04c2047c01b80710c6a02fc15f821d0d92051c5e44037806e1a0402d801d1ace1b241b2403780b60074484836511de228c3ea803701f20b640ef823681f3016c493801d1ace24241b288ef11461f54130811f023200dc162822b0c620dd40c18a81184604844d9407f80fe051458e870b01f1007602d82c5023e098400e8187067e246c493836511461f5401b8909035a08ac31883750ede060c57880d915d2053c61180d286930f3c32a422b85b604ca0d6c909124e1a043ad8695000606e408288cd07760d240d681590b1208aa1a4c58504550cfe16d862b062b2a0c1d08b4b08110b5646682559022228a11bc05b124d061e02d892700b601b4298401d858a0b6c02d88a304c2047c19c80710c6a0f0c05f8187057e1dfc3588237043a1b8c1a484f9124e0074637800304a9007631a840300ee06ec00e41878372061a137c2d5073a09bc27843098612113c32a842b079e085c1dd801519da0f32152c2ef0c01025e34e832680b7016c01b811f067e0b14152838705b609843158097137e116c53b40978d321bd4358407180e2025c1a4405b806e0cfc44f82a5070e098408f82c506720b6c18a860d0c2a183c02d837500a20f0c20182bf17fe1ac40dd8480862b00dc19f88a7113e0e2c16c855b062a361a1c5c037067e229c152811f1136046431c838b114a1dbc57480d9072f04c43c181410aee27fc148805f0cde208c0c98ce0871718e401b833f114e0a9444d87ad114a2e442bb89ff0fc61dbc574866d028203141c8805e862b0c5436543798caa2a7c10b807681ff05643ad80fe86b71ecc550814e854b00dc19f88a5006e0cfc626889a851b1b2451b85ae84c300dc299833f113614cc01b833f030222920e7c5d90bbe16f414680288303197c4ff412187620ecc0e3411f806e217c09088a2803b150c028811f030e050c00a801d03022ffa0c3c105023f150c5864037917a0b1408f863105b6073c3d88891117622c413080370d021ac41ad88b5054a26fc27d8187074202d416c435b839e0984162811f0c62)))) (q (q (q (ReplayFast.packedGroup 6 0x1af406882c501f6133405a413b820623b205ac0b5081e063a07dc5e7016a104a068c623077215dc36283871a3e0df40ac894705de03e400a8b4d019710ec0734095938e06841dd81f3012a10fc04140358c461a4c01a8673061219543f88a2b0bd624bc1754085809607b405140018ade162417d86c9002e13345c58001043a063c0ba404b8d7a001c311804b0942229c0788a090d8a1b04557839305922494468865f0cce1e843cf88bd019602145b783bc81971f745cf88f30b1a270c2d58298810b06fc041404b8d7a0b6c31183f10066012c1b387a1058a15dc4ff81030cbe1e7c1468585010623b41fc80b5112d020e4e383bb002a0564171844d01a20e02025c04b1126208c0cf8082809727440cf804a80670b6c31186930ce610240198309027617ac22c8a0c81070b14025889311222284573893b08ae05e41e2404b800622a405a88ca8067188c349841e800f1af400381ed006624a4484892702de23343398909124e15dc48d806f0106012c47781db028e289a041c4ff0b121b243408228809703fc025839f19da0de410b8697054d012e025808280df0c4c0db84ff0321012e01182d308e100ce00386bd0b9600cc48f892b121a1f7425088a7111e36a430b8aaf0d821b1414883870592012c492817912d21f0c16380d303fa07d43998d4a8067001c0f686bd0066241444d890b0f8a23144418617155e114c3398069036e22c462980d9129e07841e8806f0282031456988e680d315c427f89f300b900ce00381ed0d7a00cc1f788a5123a22343b78617089e185c3b787d90c7219cc0cc8243117603fc16e82111b56253c62880cb075205040a781310256066c39887630e1a1a04601818d17e21b242fc814b0402112461581dc8067001c0f686bd0b9615dc4ff89990d8a0e1c0428033113e21dc0ba83dd0b0a162401188a0806715dc36283870522040c4cc85cb15e2012c01988eb1232221c21a8c89058e21b406b83d300d100ce2bb86c505922bc41488b8b099a172c0198149037a03ea019caf10aee1b141c382911716040c4cc831310321fc401985170a3e0714644867d07ba23b2019c65f0b960fd425585eb0066183409a41c581ae0f8c1ee885c810b15dc36289ff05222e2c266899903da21ec56688930c2e0f7457880330956338428b851f0d66035c17f87af0325001e00389291212249c45186bd05aa02140b7c06d13fd021616d8909124e18c4339807111720b7408880851ace076c364814787521a040cd412796de0172088c58901eb15dc14640858ce6020c1c38ced060207140eb84bb0bd5020e07f80230d8e1044238814707761a5c4af40718ce60b6c48489270aee18c40388d670519001e35e85cb000e247c495890d0fba12844538bb5171e234455785970d8a0a441c382c9009624942df82c7052e25a437c876503fa0b842808b9f010622f41098321019606541db80850d0a097a025c6390066129c25585af0a2e161427f8022800f1af4003836702de1e7407a89051136242c47383eb155e2b4c3d98209024e22c40db8827120e16fc2ab896904a20444212804a836f19cc0db4127936a2abc06c883b024e05a2104c571140a01720dbc3b901fe066c1c286810ca60dfc36440f582de001c1b382db0d7a18c42e581b701ea10b408183f10292225a07ac79d0c7219cc1218209123a23c46b78089117626cc00b831b01e908262bb86c5051a0e1c0f5c585004506de003816f0f3a0d9c35e831307720664216857713fe040c3628b8b0522225c47588ed070e0e5409a817907da018c30a81af080d06661dc86390ce6090c0cd80ff0d021784364821706fd05be003816f03d6241c41387c51216226c482811b0d960664557820f0aae04a4062871b036e099c45882dd01b225a410481fd042617ea133c36719121d341798959191d07ae0b787c51216226c48286bd0ce601c445882dd01b2253c037857109fe0ef42ca8b8f04cd01be29080ff00de0ea40cd869708e20dd40f58022833703fc3bc86570caa0de41a4827508560e7c1e640718ce609bc1dc83fb0106027c3a9807119d905be29082db0d7a18c42e5816f0fb2229448e876f0336248c2df8abf0f262dfc2c883a9053a22ec16e8c5103161ae40988a1f0bf614043b1861508510a761fd8083013e33b42228439081a0fca0cdc6390ce6090c07f819b0b0a008c22681eb85c612cc676419b8d920a34340856907be195a0b7c52106ce0b6c1f889ff0aee266432f84cd0d8a2e2c146838705221614011808302922284448889f0b7e2dfc0bc80d903160a140988a1f0bf605bc3b186150446147a0a4c9ff0aee1b141488b8b099a266455782c9086a03ec2df868316fe25a405a841d055214043b282ab142903ee4cc8577006622dc2558ce101b2147c06b819281070ee4644819a804703fc171842b0661001e0118007009e020c05bc8a50117040c44b408385be000c48e88f11ade2ddc04586c8809f233c08188c08047226c48580031189001e35e85cb0046001c3d688a5113e224c450857713fe05d422b86670b1e208c0f38b7e800f08ec0278003123a248c6ca85bf0ede2b9c5a38b7f12760554043812b028a2fec30a87250e1a1b9400388e0809f377446787b51192232c26685bf016a063c2c7841d0d8a2dfc09a875d02820b2430a82af12e61ae2011c2db0d7a) (ReplayFast.packedGroup 6 0x240c6b1806f13fe011c238865f0a82043c05240598c1e2324482814d13fe15dc4118ae71716060c06980c50ba617542e6814f050e145c36586b703fa0ab415881cc80670efc3a78033123e2434468891712ba0b6c4118c1b0b6e1b0402381570cbe07ec3c38059016e13fc5a8805d05420b6428b40b78006080c23885390a8215240878635014b1d6c0ae40598b6e106c04f85f300b2238c1bd86908067000c02f874f06aa029448789031ac62d1c4ff882315ce1dbc01986c5008e197c121814f070e0e3c06984ab024a147c0d780c9132e0c44419842b01c90296001805f0e9e0d540a680a5120a27fc2bb81831046306c32f804304862e2c0f386cb0d020d2404d832710650296001814d05b60efc038820b01121a04413820308e2029429c85410a92043c00a84f7016b10ac27340a5800616dc1aa841b013e17dc02a88d7040e256a02fc035119223146ee88c70fc627fc3b786c5150e017c2668140812b061c48f4087829a022444189d9116101ee3ec891d119e24ac48a890b11762fec30785b705ca03644c886cb134e2dfc5738a11169e021c09580b908821cbc38a836d00f60a042ee408b841624142c4801a810b314441840719aa61b2c10383a904ed01be01a8917120601462b78488800f001c4684037829a022201ac2f1000500761ce8af6802f1d5c1e140118b360ebc3664007819e2312001c011000e000c00e8d1b05ea228c1a3887106721af43118017119a108467a80ed0d32119411e401784aa00460038003003a346c19e8323067207b4449842119d633d434c822d047a10ec5a686bc800700d400189271146242447780110f7e21c2008c0350006359c477891b04421af401a80031ace242448d89291146249c003801d002207b44668ddb0aee01ba008c4470b9604644948927062608ec05f8351040e1cfc39e8621143e248403881fe800700d400188a7016e226a001c035000e0d2c35e800310ca21a443a886d000e00443a3838a8023162c003834b10e60cf431882db0ce603d2001c007006a00740018017006e0d2c1898011077201a40288a5e80d3239c1cc890511ae241c4138a5680a3014412088ea80a315dc03485590f3a1b1412e82fd1462146428f88ed11a617c4359850107fe1074327876f15fd005e35e86730006001c00e833d0c620b6c04581328007001c00e80350d7a005c00180379256247c4868b9f006e2492001c007003a00d435e8017085a001c19e801d07b602fc10f86bd080600d400b827b00a218c400183b900d20df414a8ced02b2091c0734003806a021400188c8810b001c00188c51196361401bc1ef12d1005e01b892b014a005a01bc673067a18c416d877f00a202fc20180851216247401b8367012a15ac03740378c72087c3688243006d021604280a5812a01a63ce8068812b0ee4339819b01172c3c3ad4037806e039403b83cf047a0292042c003009e2312008c01100f335bc478891d00f2238203ec8c11bae22fc03cc455059500d603c88a30d7a01f4438808501ae00d2042c007003a228c43883471116242449380b5176a093203ec6bd00f2228c003801d00fa24244938c8917b2233203ec3391252322404288cd011601f2042c107191209944664079800e1af404a83230c620b6c03c8085114e22941f8889a810b01e4003809506460b6c35e8631069621d443483f110e501e60038339003a1af404a832305b6032c318807900aa152416884710a7214ec0878d9680f3001c00e8323016a0ce416d80cb013e0214087810d00f211141df80148197087c4bc4085810a11c42a040b587720a7204fc42f086620cc04f40958d7a001c00e8339020e32240428095114e229444d8a950c620b6c1f8808a812b001c00e8c89020e021408c86bd06720cf4045809512161f1402e4095812a24ac48e8abb0d06090a04ac007003a0c4c00180cf11a1022e13482db0c62041c238854116aa20cc271843909aa1ac433d815101b902264118ae70609021600e870904ca0cf44494079885e2bf2025c75b0ca900d64b1892680671b043628391168e01e200bc0171255009e30b861510f9005e00188d08023000c46488bf118209cc1b888ca800f005c0088909000e1af401981ed119a00d401340338022005c4848929124e1af4003862305b6009c3398110804f249c0368ab0802f004449389090d7a001c00b81ed119a00d40b74017924e242435e803302dd004600880170f8a242c034889a802f004448687c51216226c35e80070c46000c55788c5004e00d404a890711ce0fac2ab89b502d20a8c1e48017116216141dc804b05de03e400a8b4d01960a52025c15902e2007c0b040279216000c4628aaf0f8a188c01987a1120e020c458855711ce0fac1e483c28023001c35e80270fb224ac452804b0b122d442b580d7039621cc059836700fa1b340088bfa8097009c452892b0fb21af40038623009607b44678035012a248c4788d6f1b4e02243d989b3002e26d40a282a905ba270c07985ab02c9012e49587d90c4600cc491804b0796233c1e482dd010623c46d380890b560d6c4e1845e81071e7c238808280972b9c02583b511e1012e074819f1175009e00385ed004e00043ee8127114d009e35e80070096021401a8623012a022c25088a7124a2e7c28c86c50d82199c17b8291004e1ae2045c08b0276)) (q (ReplayFast.packedGroup 6 0x22c238820703a6009c2a0841b0bd2138c32e86bb015d00ce00180a3000e1aec0198b6b0e9e016c0378031005a01441d9402d920a00b4486405b80061aec00380a300662dac1df80b705b60ce4238806b0a9214e429d84390136043419681f100b501ae00183bf08e202dc275810704d2081c2a0841b0872138c06f80c702a20f8403a86d100d602be54881c3127d01ae0bb83e68067000c1df80b709821aec16d823b062618d40b580af0ae201ac05889030f8a053401940b1808e02c405a40b78006275418f40b589ee1a5435840b18cbe2ac2057c00302d6027c31a86bb077e11c42a0810f002a130427b8081015e1a0429081c3120a240c486811b0fc608ac36540af8006020416d86b109ce30bc25a844507c205fc06040818d2a02d2035c03510da21d44358869069e1ce42bb84cd0fc60502005c7a510da21d443488230059001e00186bb000e2454467800b00d623841b5891511c2186c12b892b12162b9c044808101d222ea044c90b122a24ac3ec88f11ade26cc05887b303ed0206470800f020e043c43980550a9202044468b9308360acc208853880d7001c467800b122a24ac4858ae700d622ec074801880d7242c48a892b0fb20c4c0548b39014a23c46b789b30f6600fa007c26508e2003a003c0030d76001a024c3a90d9a371a007c00306a60ccc4c6854107821e22003c00b0112001c00780431ac625345b182bc801b358c30d894c800f00340058089000e18e427f857100920adc2b884ff0bda02ec45589511165012645f8951118d001e0068313151a001c2b886c5052213fc1eb805d006601ba006c0030c720224005806b016e015c05e865f0cea2be433b83a5017e032c0b1808900c21e7436180cd11a2245c471888f10ea23cc45e838f05f227f40248c35015e0032066c00b0bda00e405d83248197000c1b081bb01c604e41f2832b034e045a05fc0030cea0e9433b8af90cbe015c1a98545063a1b040a18569023e0cac02f817d07c902f60358089001602dc34986550cae025c5fc82330c1502de035808900160da4078833f0cbe1b042b48089001600e41868ddc80d7022400580b700d6197c360800b0c7217b4051895d0176102a035c00b0156018434986390bda195432b8349042e1bc4119860b0836028c05c806b0176238c44786ad172621d205dc2e504e102e600183a506c20c4406f80e304d901ae4558879116601ac43040b780060d4c04b865f0d8215a44ae805f0d4e271c113409780060d4c0208097041902ae349862b0f3e29c4541879708e23414085844b018e0b8c11782cc811f0a84176829e8083000c1a9809710660c7c1b78df1044e004c1168015008206a419b408b88222fda044c003001618a405b80091b3e02ac044808b0d76023a01cc0391179023e04780b9121a245c45e84a1173e2dca05ccde9007300e445840ab8006002c05b800918921aec0058047008625746ee85e7169e02ac07780e8816f005c029c0030152048c05285470c52011c0218569151a263c029838d063e004c07e844c8153000c314835301da2a0c05380a90862010418f40a5800618a41a980ed086e34cc05240ab93fe21a2052c003138e02f2047c8f311ce23a445680ab029a2b9c0c1882307563144069847c811721d4434886113062192044c8d110c6375c45488c10d9228e4551868108362f5429240858ad2011a03dc96700b901c60ab8284804f009c46d861f110d014601a80508017002c00bc6bb0005004600880a10609002e00b8915123a16dc00588f11256233c3ec8da70d720a8430785b7084e0bb44da897f168e0a3c11b8166803735b400d40178016005c48b88e90206240a00bc00b002e247c47581031209005e01a80a3001616dc307874f02ae005c4798b9f05421ae432380a105da031414f896d011e1d94127885b00661f2a00bc60f0e9e028c005860f0b6e055c3f1808911ce0fac00b405f875220cc36685850225002e02f800b0a4201ea031c03504362f0202fc0350016017c48789171206231c3e488b30d5e358c5a38ae90ede0b945088b4f0d061b141cb825901d5017e005805f123e24343ee88d1117a16dc3078c1b1046060c172815700c6031410a86b90f1a08fc0fe405f8016017c4648905116a05342bb882315d2060c5c582e50109017e00585210b6e183c18187e302ae047402f808b011222c435182e518f60a0a019c4ff0ae2258c15080cd03c9002e01988cf123a24ac48a890b168e1dbc57381450ec2053c11a85b70fb2148403886811b2a025444680590016197c57c82010fda058c59e80d2812b000c1a9891d122a183c10185b70a420efc16d8471012a02dc29c865f0a92176c64589fd0c6a075c1118a8504a5025611d8915123a16dc189841b013e17dc14488e103821842019c035000600cc671874f012a245c48188c71ac627fc0ba80470cbe162402c875b0d2a02ea04ac0350066338c3a78521012a247c48688d1111e25743f085b70c8e208c09482930e0a0a8435c85190a2e0bb416c80da812b00cc671874f00be053404a890513fe15dc4118b8b0306306c121865f0086079c5378058812b05345c885b700e202241058681104e016432f8af91916143c0b183fd057d0166001835306920cd432a86570856074c41982768067000c1df803316d60b6c04f804d012a367c5b5860d00b2) (ReplayFast.packedGroup 6 0x161466f86c8805b0bbc0ec40118006002c00b800f009a004407889170616008649288e30d5a2032008c62b0022041408082a48023000c0268119000e0ce400f801704760044467890b11762fec48a88e104ae186c4c886cd015616142c889230a8224ec135841b0dc22ef200fc09300050046001801705b601343158315002226fc00f843d0f2e2dec2a0401f8006037c0638a8d0895004631589c6801f002c003800f1a36007c49580110246005c18e401f80061aec005800f1a36001c01088cf003e048c04488e08043002c0078d1b000e008404580530052070c05f80968043002c007800706720464091879d00ba008436680030b0a346c09180570a8a050c1068699161e00b426d8ccf06ba0164042402d800616140a18b0f041a00b409f823d13421114171402d8006161406f8d7b08761114241858306b900860018007067208341d4836f131a08b411e843b098211141f9897d0832025c24d80a3030a272a007c00b000e0084016892b0fba23444478011069a041c02e800e805b002c0038339004200b400f800b0042001c19c802d011600c42a48029006e0ea46888ab50d9900de001822706de2634035822d021900c6052800a805b000c5aa8b0f09d6041c1d486cd0b0a3402010c62b1a660b6c1d8401f911a0d34439401b9ade1b32005c00300162474003801f10e60d3444686bb122a16dc3078345117624ac46787d91216290c3b78ae7026205543b18235012a006a00fc003001624ac467891d003e22ec5fd86bb122a046449587d912161dbc366858b0b2201fa00fc0030626002c48e801f11c2185408c892b0042242a013c00311c2242c189891d0c2a046449580218d7601e448a809d07522644101401f802e000c48e89150b6e01346718009062624ac3ec890b046a080c3b7801b91e235bc01f89b28023223c1a688748017002c0088021002e000c0038319165a0024013801b06e6007c3a78343010e22ca010c0030022002c11d86bb004200245b5801f11c61d3c48f88d1121a22f447989170846208c17285b70bee1ae40ab840104260a2a00fc00300122dac08c801f120a240c45886a311ce235c11c8a431542134407b4021800e02bc43183451151007e001803500361dbc003811900122dac3a7801f10462d1c573814103261ce4092834f038e0b941d58bec803f001c6eb88c100fa22fc3668317154900460058011003e005c010402985f601441a687a88043338c3a78021024215bc55880510b5e247c4798917094e16dc046402192062314018802c803f000c008800b0d76007c48f87dd121a23cc48b85b7048a023200fc00300160c4c00886bb05b608ec00f8905120623143e288e70b6e183c28285930d721b345dc82a105da0ebc1d68262803f0fc4028860d0e9d0046001800b0022007c35d890d11a2247c4478823122e16dc3f08b9f1ad6023c35c401f80061aec008800b000e338c3a7801f0116013c05a834d110e00dc442401f8022338c005874f003e0fac4828903118a239c4da80a1029a0c1200fc0110016338c3a780070672070c00f82170cea2c3c025401f803e0f3c21580031066042418f89a50479007e00183a5016211b402f82e906220dbc2d2815e8023000c00586bb003e2414481890d118a1f14473860f029a004200fc0030d760c4c0058007003e247c48b88d111e616dc307882302ae008443a8b9f12ba35ac150846b1461008600180350fba08ec08c804d069e238c39d840101a5007e00186bb0016001c19c801f0386008405e80288043085c03a8675004209e205ec3cf0856000c1df802107d20c7a014c79d005202c601a85690b0605ec1bf81748053000c02f89cf0049007e001803504760c4c0038119009a0d3c5b587390e761d0438e874f009e2b9c41181b5135604940a080d3168e0534487400b800e002c0148b2d02320c6405682fb003d02b644183431161007e00b80030052002c0038b2d0012009c051874f003e241448180871219007e00180290016001c5968009004e1d3c08c80a3104602c404d8585038600cc340801e80671abc01986ca803f016c056801f08861504082818108b902b605680588053000c00580a3000e1aec0578119001200a45b5874f00b902be25180af017722c41a28868815f208c57380b5068a22d43d880af116502d6573882310da1e9443580af8ede1142014c003006a1aec11d800b0146148408c800916d61d3c0578905120624dc48688d711621a8c2db811d1722028403f8029056a0eac0cb8213065102be00186bb0386000c051800b02321aec0048b6b104602bc058c0350e9e247c48b895d117a1ab42db815718fe147c323816c815f000c35d800b00122dac3a781190146026c2c2858f015e02c434086af050e1b2a058c003003e016c02c8443042e14e42a083a5025e1212057c0ad05c60ba44a5817b15f209e2056c3cf0bd2081202cc2e300b20ba204dc0ad103a102a02dc41108560b8c089805982f62c7a019c58f050d002e00180a3000e00cc02c86bb19c61d3c005811900b9002e671874f00de022c0058051069a223a02cc0030066028c003833900b6022c35d805880d710445594059800601ac20881c30d2a10ac02c811305c605ec57c408b91060d34434406b906602dc1b782bb134a0b0c19a83f70385016e0018033058213ac083879906ae))) (q (q (ReplayFast.packedGroup 6 0x1404f83bf08e202dc27b8081008d001e00087d4800b249c000c0050002001c49587d906ce242c0598242800b005c003800d000200141b38065122a0f2c03480188003005c0058001008627fc00289030c3a220a000c00b000a0024006806118920d8c0098b2d00020042005c017002a006c2b880470ae20034002800b03bd006e16d80050c1a009c004805504b6013400682b9003e001c016801b1ae609ec0e880e700a60bbc56b8a74803700240138007001a0154033801f0f4200b400780ff067e008c019838315f225f4328811506760fcc0144015800e00343d0802d002a15c4023800d0012001c0788c4900020d9405d4001801a17b4000805e802b001c00680a70f3e0eec00a8159006500460068007001e00aa006c017001a001400d8010801b0014008800706ce003400e8261146a1b1436084ab0079004e003802d00120ee468f8013007d00760088007000a003400784ff07ae2edc54685d300dd004600289150c1e2472002c017003a0044491892b0fb2001c1b3890b0166007448a80111246198c48580631256002443987d9000e012445d801915d211e40ad876b00d222340f180c50af206cc06a800480d318ac0414049800e00b43d0804880c70074495891d0022248c6ca801d122a16dc49587d9000e0d9c485811d19ba2afc5bf81350b22062a008c639003a24ac48a890b04860042024c009000e347c40c803b01861bc4017402b800e002420a83d90cbe1b042b48577065e0fac2c28dcd0e42102a00ec02b00861b0c02382bd003a358a015c0070056003c024405f801207244738593121900ae2b8802b0d8101260038009005a03fc0118d1f00661614024402b89fe15c400383670d8a145c148802b0956018a001c143000501761b78002806b00d40ba4059806a0922029cc61000500f601a803c809f037c001404d85ae000a025c3a5000500fe4c6800280770d4c0014039874e000a01bc0e3000500ce49e8002805f0c44001402d8736000a013c35f000500961b0800280430c3c001401d806a16e43608173000e0d9c63984c700e1006e023800d859e358a004c0030d760022005c00309fe001c1cd8c7101e10026001836100160034446891500ca002412b800311c2001c1cd890b06d60044491803b0cc6075c18880c912e2147c28085030af20862008c003000e0e6c00780ff0032347c45d40098006001c495836700120c4c644812311e235bc48e8bb914761b2436681950d1a0aa2006c00b02320034030800706ce004401a8043008e272c2aa8d63129a05cc20985b902ae1004142400d8006001c0058361073600241dc83a30246338c006801d15722be4195802f0259003601a874f000e0d9c021804715221b0c6b184c702e601c2005c003000e0d841cd8119009a002c00687d91256245445d88e11216095c30d801906d62ba4007892308f22084331803b0cca056c0eb80c5062215e44fa400d8476006c006802516d5006e00d801180f6004200dc0351396010c02389ff1ac616042bf8937039d00460018007073603fc007893d063a0ea40f586cc801f000c1cd81e88017000c003804d0736046464487a1004e054c68f80ff008627fc03440078016003c0038373002202b418c802d00720d0c338400b8016005c0038011001e00cc00d8021017600c62bb8025808e1b0432f833e8043003c008800b002e00cc00d82db000e0ce42a2803700860084012868105de1b2c1d4803f14ed009600580170066001c19c800f0022151401b801b008600840258031096a12fc01281b900a604f46aa81a900b10096025800b002e00cc0038339001e00442a280370036010c0108031097e12d4315802517c6014c02740258006012c00580170066001c19c800f0022151401b801b0086008401884bf096a18ac00f80df009e35545468024809f000c09e813f07aa0c4412586028043008448b403180960b6c005862b0d6212e401880330a46001c19c801f001e00442a2803700ea09f403980170036010c02781b900a604f46aa80fd00b32a3417340538036010c546846c809f18ac00a822518b61f941d48cf9140e0d74366404b8006002c00b800f002200cc00383390a8a00dc00f862b074a012c617867f07c2160c0fc82d70192024409b822507ca0f1c11881ab03460a6c173404b80060e9416d86b109f602644de827f132e06ec2028076806f000c16d862b067e2be407181bb112a04f457a8be0803724ac5fd801a8067000c00580170022003c00383390012151c01b8693006500de003800f0176070c01b40338c5600cc02584311505012e00182db0c560e841d2801f16363054230824b0d620c440708af88067000c16d862b0742005c03382d70da200cc2188657082e1aa423b403388ea1aa40d840298312000a008c0030d76000c003800f002202b40168b2d0012015c005833902320c641b985ed013600a42c285910b1e26640e180330c721a4c02d8059043a0f3c10b82a3002a06e4082813901c60c3c57c80b90cad00b644683431175004600380110016005c19c801f0c5600b402a82b90a92271c00a804b0932042a025c54908d214f4238843d1a0a0a6c0d287b880631a6427a86b0805b001c00780110016128c0018007189210dc01b80170062029c01681a7033a265c01fc387139500c60188468806f22ec1a288728063) (ReplayFast.packedGroup 4 0x23ba001c001000a002c001854910e2242400688b91252244c008888b0682306c490800f008a2332001c001000a24240058b75000632044774003800a0004012800b1212244c004801100ae306c49086930026182c69180150032000c0dd853502710066004869315f22c7c32b82170de202e200ac0090d2600dc010804f163e075410b80b8802700243498025001a08cc32e8657042e2be433b804b006e336c0174011800a0004484800b00620022005c001001a22e40058871002223bc6b38c34802300140008009121215dc6248046801700040038005001218a4484857712520c1c005400d8002001448980091212003460d892103020102006c0050002242401d89130012346c60d8921012e2be40d68037007200ba004c017000200244948001000e00140288908801300040028929121200242bb8001001a03fc007803308c623ba006c04700090026000891b1252233400488b9000224241d58ae70ede1b2c3468141000200144898183000200140038913014205340624009800a001c0008909125215dc0058001000a00244848577008e00ec00680b710661a5c02e89a505760fdc19a40098002244c48d800911be2a64036801111de359c51f4011877e02dc006c69500b500260008007000a24242bb89290012002e6b380348013)) (q (ReplayFast.packedGroup 1 0x24a445c80030ae213fc484858900b100260028009151a000a004c001001201b405488df1226000c5b489088007000400289090aee002c5ba8003146a) (ReplayFast.packedGroup 0 0x2e000400280070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2457780 : (runProg 6 (evenMask 217) (s2457780,get4 s2457780 0) p2457780).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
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
  intro h42 h44 h58 h59 h61 h96 h120 h122 h128 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u106 := (R u42 Z2117 42)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u120 (R u96 Z3299 96) 120) 128)
  have u126 := (R u128 (R u120 (R u96 Z3305 96) 120) 128)
  have u124 := (R u128 (R u120 (R u96 Z3308 96) 120) 128)
  have u112 := (R u128 (R u120 (R u96 Z3310 96) 120) 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2457780 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3960,(R u1 Z5 1),(R u1 Z5 1)⟩,Z894,Z1705,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u7 Z295 7),Z4039,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1063 6),(R Z1876 u5 5),Z2806⟩,⟨⟨Z504,(R Z4139 u127 127),Z504,Z504⟩,(R (R Z1291 u58 58) u154 154),(R u57 (R u42 Z2072 42) 57),Z3413⟩,⟨(R u70 Z676 70),(R Z1478 u125 125),(R u42 Z2348 42),Z3816⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3978 u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z928,Z1752,(R Z2673 u56 56)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4058,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1105,(R u6 Z1915 6),(R u128 (R u120 Z2890 120) 128)⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z4159 u124 124),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1344 u59 59) u155 155),Z2170,Z3489⟩,⟨(R u71 Z723 71),Z1512,Z2421,Z3901⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3999 u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z975 u148 148),Z1794,Z2706⟩,⟨⟨(R u65 Z396 65),Z4080,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1153 71),Z1958,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z578,Z1383,(R (R Z2222 u105 105) u123 123),Z3586⟩,⟨(R u1 Z795 1),(R u96 Z1566 96),(R u57 Z2502 57),Z3921⟩⟩,⟨⟨⟨(R u6 Z263 6),Z4017,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1025 u5 5),Z1832,Z2758⟩,⟨⟨Z453,(R Z4111 u126 126),Z453,Z453⟩,(R u57 Z1225 57),(R u71 Z2002 71),Z3351⟩,⟨(R Z630 u69 69),(R u96 Z1413 96),(R Z2324 u105 105),Z3645⟩,⟨Z856,(R u1 Z1649 1),(R u122 Z2578 122),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3964 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,Z900,Z1720,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z301 71),Z4043,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1071 6),Z1883,Z2821⟩,⟨⟨Z512,(R (R Z4144 u112 112) u124 124),Z512,Z512⟩,(R (R Z1295 u58 58) u154 154),(R u57 Z2080 57),Z3424⟩,⟨(R u7 Z691 7),Z1486,Z2385,Z3823⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3982,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z935,Z1768,(R u120 Z2679 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4063,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1122 7),(R u6 Z1923 6),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z554,(R (R Z4166 u124 124) u127 127),Z554,Z554⟩,(R (R Z1348 u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3505⟩,⟨(R u71 Z730 71),Z1534,(R (R Z2433 u112 112) u127 127),Z3905⟩⟩,⟨⟨⟨Z161,Z4003,Z161,Z161⟩,Z979,Z1803,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z421,Z4084,Z421,Z421⟩,Z1163,(R u7 Z1973 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R Z602 u5 5),Z1390,(R (R (R Z2275 u106 106) u112 112) u124 124),Z3606⟩,⟨(R u1 Z804 1),(R u128 (R u96 Z1617 96) 128),Z2511,Z3925⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4024 u112 112),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1034,Z1839,Z2762⟩,⟨⟨Z474,Z4125,Z474,Z474⟩,(R u57 Z1232 57),Z2011,Z3373⟩,⟨(R u6 Z642 6),Z1429,Z2329,Z3670⟩,⟨Z866,(R u1 Z1658 1),(R u122 Z2587 122),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3968,(R u65 Z22 65),(R u65 Z22 65)⟩,Z907,(R Z1741 u106 106),Z2650⟩,⟨⟨(R u71 Z309 71),Z4048,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1077 6),Z1890,(R Z2830 u56 56)⟩,⟨⟨Z521,Z4148,Z521,Z521⟩,(R Z1316 u89 89),(R u42 Z2124 42),Z3443⟩,⟨(R u7 Z700 7),Z1491,Z2392,Z3866⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3986,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z945,Z1775,(R u120 Z2686 120)⟩,⟨⟨(R u1 Z370 1),(R Z4069 u112 112),(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1129 7),(R u70 Z1938 70),(R u120 Z2908 120)⟩,⟨Z558,(R (R Z1371 u89 89) u123 123),(R (R Z2196 u59 59) u171 171),Z3545⟩,⟨Z746,Z1552,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3909⟩⟩,⟨⟨⟨Z187,(R Z4009 u124 124),Z187,Z187⟩,Z998,(R (R Z1820 u44 44) u164 164),Z2736⟩,⟨⟨(R u42 Z431 42),(R Z4089 u127 127),(R u42 Z431 42),(R u42 Z431 42)⟩,(R u120 Z1196 120),(R u7 Z1978 7),Z3318⟩,⟨Z613,(R Z1400 u32 32),(R (R Z2299 u61 61) u173 173),Z3611⟩,⟨(R u65 Z824 65),(R u96 Z1627 96),Z2548,Z3929⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4029 u124 124),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1041,Z1848,(R Z2777 u56 56)⟩,⟨⟨Z484,(R Z4130 u126 126),Z484,Z484⟩,Z1269,(R Z2035 u56 56),Z3380⟩,⟨(R u6 Z651 6),(R (R Z1450 u61 61) u157 157),(R u42 Z2335 42),Z3696⟩,⟨Z873,(R u65 Z1679 65),Z2613,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3974 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,Z921,(R Z1745 u106 106),Z2657⟩,⟨⟨(R u71 Z313 71),Z4054,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),(R Z1901 u69 69),(R u120 Z2838 120)⟩,⟨⟨Z527,Z4153,Z527,Z527⟩,Z1333,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3470⟩,⟨(R u7 Z706 7),(R Z1505 u32 32),Z2399,Z3897⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3992,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,Z1783,Z2700⟩,⟨⟨(R u1 Z379 1),(R Z4074 u124 124),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1146 71),(R u70 Z1946 70),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z574,Z1375,(R (R Z2217 u105 105) u123 123),Z3581⟩,⟨(R u96 Z771 96),(R u96 Z1561 96),(R u57 Z2493 57),Z3915⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4013 u127 127),(R u6 Z255 6),(R u6 Z255 6)⟩,Z1002,Z1826,(R Z2750 u125 125)⟩,⟨⟨(R u42 Z440 42),Z4106,(R u42 Z440 42),(R u42 Z440 42)⟩,(R u120 (R u96 Z1204 96) 120),(R u71 Z1994 71),Z3323⟩,⟨Z622,(R u96 Z1406 96),Z2306,Z3635⟩,⟨Z846,(R u96 Z1634 96),(R (R Z2562 u58 58) u178 178),(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4033,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1051 u69 69),Z1852,Z2785⟩,⟨⟨Z496,Z4134,Z496,Z496⟩,Z1277,(R u120 Z2049 120),Z3386⟩,⟨(R u70 Z667 70),Z1462,(R u42 Z2342 42),Z3797⟩,⟨Z882,Z1696,(R (R Z2619 u59 59) u179 179),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3961,(R u1 Z9 1),(R u1 Z9 1)⟩,Z895,(R u42 Z1707 42),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u7 Z296 7),(R Z4040 u112 112),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1065 6),Z1879,Z2817⟩,⟨⟨Z506,(R Z4140 u112 112),Z506,Z506⟩,(R (R Z1292 u58 58) u154 154),(R u57 (R u42 Z2074 42) 57),Z3415⟩,⟨(R u70 Z677 70),(R (R Z1479 u89 89) u125 125),(R (R (R Z2381 u106 106) u112 112) u126 126),Z3817⟩⟩,⟨⟨⟨Z35,Z3979,Z35,Z35⟩,Z929,Z1754,(R u120 Z2674 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z4060 u124 124),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1110,(R u6 Z1918 6),(R u120 Z2892 120)⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z4160 u126 126),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1345 u59 59) u155 155),Z2181,Z3491⟩,⟨(R u71 Z726 71),Z1513,(R (R Z2429 u112 112) u127 127),Z3902⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4000 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z976 u148 148),Z1795,Z2707⟩,⟨⟨(R u65 Z399 65),Z4081,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1155 71),(R u7 Z1965 7),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z579,Z1384,Z2258,Z3598⟩,⟨(R u1 Z798 1),Z1571,(R u57 Z2503 57),Z3922⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4018,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1027 u5 5),Z1833,Z2759⟩,⟨⟨Z459,(R Z4112 u127 127),Z459,Z459⟩,(R u57 Z1226 57),(R u71 Z2003 71),Z3352⟩,⟨Z633,(R u96 Z1418 96),(R (R Z2325 u105 105) u125 125),Z3651⟩,⟨Z858,(R u1 Z1650 1),(R u122 Z2581 122),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3965,(R u1 Z17 1),(R u1 Z17 1)⟩,Z902,Z1722,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 Z302 71),(R Z4045 u124 124),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1073 6),Z1884,Z2823⟩,⟨⟨Z513,(R (R Z4145 u112 112) u126 126),Z513,Z513⟩,Z1312,(R u57 Z2081 57),Z3425⟩,⟨(R u7 Z694 7),Z1487,Z2388,Z3824⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3983,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z937,Z1769,(R u120 Z2680 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4065,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1124 7),(R u6 Z1924 6),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z555,(R (R Z4167 u126 126) u127 127),Z555,Z555⟩,Z1356,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3517⟩,⟨(R u71 Z732 71),Z1547,Z2437,Z3906⟩⟩,⟨⟨⟨Z162,Z4004,Z162,Z162⟩,Z980,Z1805,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z424,Z4085,Z424,Z424⟩,(R (R Z1187 u32 32) u56 56),(R u7 Z1974 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z609,Z1391,Z2276,Z3608⟩,⟨(R u1 Z811 1),(R u128 (R u96 Z1620 96) 128),Z2541,Z3926⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4025,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1035,Z1842,Z2770⟩,⟨⟨Z477,Z4126,Z477,Z477⟩,(R u57 Z1234 57),Z2016,Z3375⟩,⟨(R u6 Z644 6),Z1430,(R u42 Z2330 42),Z3689⟩,⟨Z868,(R Z1661 u161 161),(R Z2590 u113 113),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3969,(R u65 Z23 65),(R u65 Z23 65)⟩,Z913,Z1742,Z2651⟩,⟨⟨(R u71 Z310 71),Z4049,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1089 70),Z1892,(R u120 Z2833 120)⟩,⟨⟨Z522,(R Z4150 u124 124),Z522,Z522⟩,Z1322,(R u42 Z2126 42),Z3445⟩,⟨(R u7 Z701 7),Z1499,Z2394,Z3868⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3987,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z947,Z1777,Z2689⟩,⟨⟨(R u1 Z373 1),Z4070,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1130 7),(R u70 Z1940 70),(R u57 Z2926 57)⟩,⟨Z560,(R (R Z1372 u89 89) u123 123),Z2203,Z3546⟩,⟨Z752,Z1553,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3910⟩⟩,⟨⟨⟨Z188,(R Z4010 u124 124),Z188,Z188⟩,Z999,(R (R Z1823 u44 44) u164 164),Z2742⟩,⟨⟨Z433,Z4103,Z433,Z433⟩,(R u120 (R u96 Z1198 96) 120),(R u71 Z1988 71),Z3319⟩,⟨Z616,(R u96 Z1402 96),(R (R Z2300 u61 61) u173 173),Z3613⟩,⟨(R u65 Z830 65),(R u128 (R u96 Z1628 96) 128),Z2553,Z3930⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4030 u126 126),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1043,Z1849,(R u120 Z2780 120)⟩,⟨⟨Z490,(R Z4131 u127 127),Z490,Z490⟩,Z1272,Z2038,Z3382⟩,⟨(R u6 Z653 6),(R (R Z1451 u61 61) u157 157),Z2339,Z3756⟩,⟨Z875,(R (R Z1687 u105 105) u113 113),(R (R Z2615 u59 59) u179 179),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3975 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z924,Z1746,Z2661⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z4055 u112 112),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1100 70),Z1905,(R u120 Z2839 120)⟩,⟨⟨Z528,(R Z4155 u124 124),Z528,Z528⟩,Z1334,(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3472⟩,⟨(R u71 Z714 71),(R u96 Z1508 96),Z2401,Z3898⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3995,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z951,Z1784,Z2701⟩,⟨⟨(R u1 Z382 1),(R Z4075 u126 126),(R u1 Z382 1),(R u1 Z382 1)⟩,(R u71 Z1148 71),(R u70 Z1949 70),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z575,Z1377,(R (R Z2219 u105 105) u123 123),Z3582⟩,⟨(R u96 Z777 96),(R u96 Z1562 96),(R u57 Z2496 57),Z3916⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z4014 u127 127),(R u6 Z258 6),(R u6 Z258 6)⟩,Z1003,Z1827,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z442,Z4107,Z442,Z442⟩,(R u120 (R u96 Z1207 96) 120),(R u71 Z1997 71),Z3325⟩,⟨Z625,(R u96 Z1407 96),Z2311,Z3641⟩,⟨Z847,Z1640,(R (R Z2563 u58 58) u178 178),(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z4034,(R u7 Z292 7),(R u7 Z292 7)⟩,(R Z1053 u69 69),Z1869,(R u120 Z2791 120)⟩,⟨⟨Z500,Z4135,Z500,Z500⟩,Z1280,(R Z2059 u112 112),Z3388⟩,⟨(R u70 Z668 70),Z1468,Z2343,Z3810⟩,⟨Z884,(R u42 Z1698 42),(R (R Z2620 u59 59) u179 179),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3962,(R u1 Z10 1),(R u1 Z10 1)⟩,Z896,(R u42 Z1710 42),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z297 7),Z4041,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1067 6),Z1880,Z2819⟩,⟨⟨Z507,(R Z4141 u112 112),Z507,Z507⟩,(R (R Z1293 u58 58) u154 154),(R u57 Z2076 57),Z3417⟩,⟨(R u70 Z679 70),(R (R Z1480 u89 89) u125 125),Z2382,Z3818⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3980,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z931,Z1760,Z2676⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4061 u126 126),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1118 7),(R u6 Z1920 6),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R Z4161 u127 127),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1346 u59 59) u155 155),Z2185,Z3495⟩,⟨(R u71 Z727 71),(R u96 Z1518 96),(R (R Z2431 u112 112) u127 127),Z3903⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4001,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z977 u148 148),Z1798,Z2713⟩,⟨⟨(R u65 Z405 65),(R Z4082 u112 112),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1156 71),(R u7 Z1967 7),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z580,Z1385,(R (R (R Z2270 u106 106) u112 112) u124 124),Z3602⟩,⟨(R u1 Z800 1),Z1572,(R u57 Z2505 57),(R Z3923 u112 112)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4022,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1028 u5 5),Z1835,Z2760⟩,⟨⟨(R Z469 u106 106),Z4123,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u57 Z1229 57),(R u71 Z2004 71),Z3353⟩,⟨(R u6 Z638 6),(R Z1425 u124 124),(R (R Z2327 u105 105) u125 125),Z3661⟩,⟨Z860,(R u1 Z1653 1),(R u122 Z2582 122),Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3966,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,Z1725,Z2647⟩,⟨⟨(R u71 Z303 71),(R Z4046 u126 126),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1074 6),Z1886,Z2824⟩,⟨⟨Z516,(R (R Z4146 u112 112) u127 127),Z516,Z516⟩,(R u122 Z1314 122),(R u57 Z2083 57),Z3427⟩,⟨(R u7 Z695 7),Z1488,Z2389,Z3825⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3984,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z939,Z1773,Z2683⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4067,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1126 7),(R u6 Z1925 6),(R u128 (R u120 Z2902 120) 128)⟩,⟨Z556,Z1365,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3519⟩,⟨Z735,Z1549,Z2439,Z3907⟩⟩,⟨⟨⟨Z163,Z4005,Z163,Z163⟩,Z990,Z1806,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u42 Z425 42),(R Z4087 u124 124),(R u42 Z425 42),(R u42 Z425 42)⟩,(R u96 Z1191 96),(R u7 Z1976 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z610,Z1395,Z2283,Z3609⟩,⟨(R Z814 u145 145),(R u128 (R u96 Z1622 96) 128),Z2542,Z3927⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4026,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1037,Z1846,Z2771⟩,⟨⟨Z478,Z4127,Z478,Z478⟩,(R u57 Z1235 57),Z2022,Z3376⟩,⟨(R u6 Z647 6),Z1434,Z2331,Z3690⟩,⟨Z870,(R u65 Z1670 65),Z2594,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3970,(R u65 Z25 65),(R u65 Z25 65)⟩,Z916,(R Z1743 u106 106),Z2655⟩,⟨⟨(R u71 Z311 71),Z4051,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),Z1895,(R u120 Z2835 120)⟩,⟨⟨Z525,(R Z4151 u126 126),Z525,Z525⟩,Z1327,(R u42 Z2135 42),Z3446⟩,⟨(R u7 Z703 7),Z1500,Z2396,Z3895⟩⟩,⟨⟨⟨Z88,Z3988,Z88,Z88⟩,Z948,Z1778,(R u120 Z2692 120)⟩,⟨⟨(R u1 Z376 1),Z4071,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1139 71),(R u70 Z1941 70),(R u57 Z2927 57)⟩,⟨Z563,(R Z1373 u123 123),Z2205,Z3550⟩,⟨(R Z760 u32 32),(R Z1555 u32 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3911⟩⟩,⟨⟨⟨Z189,(R Z4011 u126 126),Z189,Z189⟩,Z1000,(R (R Z1824 u44 44) u164 164),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u42 Z434 42),Z4104,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u96 Z1200 96),(R u71 Z1991 71),Z3320⟩,⟨Z618,Z1403,(R (R Z2301 u61 61) u173 173),Z3632⟩,⟨(R (R Z840 u89 89) u113 113),(R u128 (R u96 Z1629 96) 128),Z2554,(R Z3933 u124 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4031 u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1045,Z1850,(R u120 Z2782 120)⟩,⟨⟨Z493,(R Z4132 u112 112),Z493,Z493⟩,Z1274,(R u120 Z2040 120),Z3384⟩,⟨(R u70 Z661 70),(R (R Z1453 u61 61) u157 157),(R u42 Z2340 42),Z3757⟩,⟨Z876,Z1693,(R (R Z2616 u59 59) u179 179),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3976 u126 126),(R u65 Z32 65),(R u65 Z32 65)⟩,Z925,Z1748,Z2662⟩,⟨⟨Z315,Z4056,Z315,Z315⟩,(R u70 Z1102 70),(R u6 Z1912 6),Z2844⟩,⟨⟨Z532,(R Z4156 u126 126),Z532,Z532⟩,Z1336,(R (R (R u42 Z2142 42) u58 58) u170 170),Z3473⟩,⟨(R u71 Z717 71),(R u96 Z1509 96),Z2404,Z3899⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3996,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z972 u148 148),Z1786,Z2703⟩,⟨⟨(R u1 Z383 1),(R Z4076 u127 127),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1150 71),(R u70 Z1950 70),(R (R (R u122 (R Z2998 u106 106) 122) u124 124) u126 126)⟩,⟨Z576,Z1378,(R (R Z2220 u105 105) u123 123),Z3583⟩,⟨(R Z787 u112 112),(R u96 Z1563 96),(R u57 Z2497 57),Z3919⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4015,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1004,Z1828,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z448,Z4108,Z448,Z448⟩,(R u57 Z1220 57),(R u71 Z1999 71),Z3327⟩,⟨(R Z627 u69 69),Z1409,Z2317,Z3642⟩,⟨Z849,(R u1 Z1644 1),(R (R Z2565 u58 58) u178 178),(R Z3937 u127 127)⟩⟩,⟨⟨⟨(R u7 Z293 7),Z4036,(R u7 Z293 7),(R u7 Z293 7)⟩,(R Z1055 u69 69),(R Z1874 u5 5),(R u120 Z2792 120)⟩,⟨⟨Z501,(R Z4137 u124 124),Z501,Z501⟩,Z1281,(R u57 (R u42 Z2067 42) 57),Z3390⟩,⟨(R u70 Z670 70),(R (R Z1476 u89 89) u125 125),Z2345,Z3811⟩,⟨Z889,(R u42 Z1701 42),Z2630,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3963 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,Z898,Z1716,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z4042,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1069 6),Z1881,Z2820⟩,⟨⟨Z510,(R Z4142 u112 112),Z510,Z510⟩,(R (R Z1294 u58 58) u154 154),(R u57 Z2078 57),Z3422⟩,⟨Z686,Z1481,Z2383,Z3820⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3981,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z933,Z1763,Z2677⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4062 u127 127),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1120 7),(R u6 Z1921 6),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R (R Z4165 u124 124) u126 126),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1347 u59 59) u155 155),Z2188,Z3501⟩,⟨(R u71 Z729 71),(R u96 Z1519 96),(R (R Z2432 u112 112) u127 127),Z3904⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,Z978,Z1799,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4083,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1158,(R u7 Z1968 7),Z3231⟩,⟨(R Z601 u5 5),Z1389,(R (R (R Z2272 u106 106) u112 112) u124 124),Z3603⟩,⟨(R u1 Z802 1),(R Z1586 u127 127),(R u57 Z2506 57),(R Z3924 u112 112)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4023,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1032,Z1836,Z2761⟩,⟨⟨(R Z472 u106 106),(R Z4124 u112 112),(R Z472 u106 106),(R Z472 u106 106)⟩,(R u57 Z1231 57),Z2005,Z3372⟩,⟨(R u6 Z641 6),Z1428,(R (R Z2328 u105 105) u125 125),Z3663⟩,⟨Z863,(R u1 Z1655 1),Z2583,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3967,(R u65 Z21 65),(R u65 Z21 65)⟩,Z905,Z1731,Z2649⟩,⟨⟨(R u71 Z308 71),(R Z4047 u127 127),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1076 6),Z1889,(R Z2829 u56 56)⟩,⟨⟨Z519,Z4147,Z519,Z519⟩,(R u122 Z1315 122),(R u42 Z2122 42),Z3441⟩,⟨(R u7 Z697 7),Z1490,Z2390,Z3854⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3985,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z942,Z1774,(R u120 Z2685 120)⟩,⟨⟨Z368,Z4068,Z368,Z368⟩,(R u7 Z1127 7),(R u70 Z1935 70),(R u128 (R u120 Z2903 120) 128)⟩,⟨Z557,(R (R Z1370 u89 89) u123 123),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3524⟩,⟨Z739,Z1550,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3908⟩⟩,⟨⟨⟨Z164,Z4006,Z164,Z164⟩,Z995,Z1812,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u42 Z428 42),(R Z4088 u126 126),(R u42 Z428 42),(R u42 Z428 42)⟩,(R u96 Z1194 96),(R u7 Z1977 7),Z3317⟩,⟨Z612,(R Z1396 u32 32),(R (R Z2297 u61 61) u173 173),Z3610⟩,⟨(R u65 Z821 65),(R u128 (R u96 Z1623 96) 128),Z2547,Z3928⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4027,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1039,Z1847,(R Z2776 u56 56)⟩,⟨⟨Z480,(R Z4129 u124 124),Z480,Z480⟩,Z1237,(R Z2034 u56 56),Z3378⟩,⟨(R u6 Z650 6),Z1439,Z2332,Z3694⟩,⟨Z872,(R u65 Z1673 65),Z2606,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3973 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z919,(R Z1744 u106 106),Z2656⟩,⟨⟨(R u71 Z312 71),Z4053,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),(R Z1900 u69 69),(R u120 Z2836 120)⟩,⟨⟨Z526,(R Z4152 u127 127),Z526,Z526⟩,Z1328,(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),Z3469⟩,⟨(R u7 Z704 7),(R Z1502 u32 32),Z2398,Z3896⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3991,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z949,Z1780,(R Z2697 u124 124)⟩,⟨⟨(R u1 Z377 1),Z4072,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1144 71),(R u70 Z1944 70),(R u57 Z2928 57)⟩,⟨Z564,(R (R Z1374 u89 89) u123 123),Z2214,Z3555⟩,⟨(R Z763 u32 32),(R Z1558 u32 32),(R u57 Z2490 57),Z3912⟩⟩,⟨⟨⟨Z190,(R Z4012 u126 126),Z190,Z190⟩,Z1001,(R (R Z1825 u44 44) u164 164),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u42 Z437 42),(R Z4105 u112 112),(R u42 Z437 42),(R u42 Z437 42)⟩,(R u120 Z1202 120),(R u71 Z1993 71),Z3321⟩,⟨Z619,Z1404,Z2304,Z3633⟩,⟨Z845,(R u128 (R u96 Z1631 96) 128),Z2560,(R Z3934 u124 124)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4032,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1048,Z1851,(R u120 Z2783 120)⟩,⟨⟨Z495,Z4133,Z495,Z495⟩,Z1275,(R u120 Z2043 120),Z3385⟩,⟨(R u70 Z664 70),(R (R Z1454 u61 61) u157 157),(R u42 Z2341 42),Z3773⟩,⟨Z880,(R u42 Z1695 42),(R (R Z2618 u59 59) u179 179),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3977 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,Z926,Z1749,Z2667⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4057,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1103 70),(R u6 Z1914 6),Z2845⟩,⟨⟨Z538,(R Z4157 u127 127),Z538,Z538⟩,Z1339,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),Z3488⟩,⟨(R u71 Z720 71),(R u96 Z1510 96),Z2419,Z3900⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3998,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z973 u148 148),Z1789,Z2704⟩,⟨⟨(R u1 Z386 1),Z4078,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1152 71),(R u70 Z1951 70),Z3178⟩,⟨Z577,Z1379,(R Z2221 u123 123),Z3585⟩,⟨Z792,(R u96 Z1565 96),(R u57 Z2499 57),Z3920⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4016,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1017,Z1830,Z2753⟩,⟨⟨Z450,(R Z4110 u124 124),Z450,Z450⟩,(R u57 Z1223 57),(R u71 Z2000 71),Z3328⟩,⟨(R Z628 u69 69),(R u96 Z1412 96),(R (R Z2323 u105 105) u125 125),Z3644⟩,⟨Z854,(R u1 Z1647 1),(R (R Z2567 u58 58) u178 178),(R Z3938 u127 127)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z4038,(R u7 Z294 7),(R u7 Z294 7)⟩,(R Z1056 u69 69),(R Z1875 u5 5),(R Z2804 u126 126)⟩,⟨⟨Z503,(R Z4138 u126 126),Z503,Z503⟩,Z1286,(R u57 (R u42 Z2070 42) 57),Z3412⟩,⟨(R u70 Z674 70),(R (R Z1477 u89 89) u125 125),(R u42 Z2346 42),Z3813⟩,⟨Z892,(R u42 Z1704 42),Z2639,Z3959⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2457780 ok2457780)
