import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1835613 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 17114710238) (lf 286739) (lf 286739)) (node (lf 129205167055019) (lf 138550545711156) (lf 129205167055019) (lf 129205167055019)) (lf 1663171) (lf 9298154428528259072156)) (node (node (lf 117658348609682) (lf 3211559) (lf 117658348609682) (lf 117658348609682)) (node (lf 105564995961004) (lf 139652607492186) (lf 105564995961004) (lf 105564995961004)) (lf 119310502109321) (lf 1013431976714764448)) (node (node (lf 14966595743) (lf 3244363) (lf 14966595743) (lf 14966595743)) (lf 34638710399003) (lf 16040845519) (lf 7047028777)) (node (node (lf 30239724216359) (lf 3359091) (lf 30239724216359) (lf 30239724216359)) (lf 69823350956087) (lf 53332287348809) (lf 7449927759))) (node (node (node (lf 1417373) (lf 3482023) (lf 1417373) (lf 1417373)) (node (lf 90673421238059478307651620) (lf 116560715481146) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125907840344261) (lf 69825364451359)) (node (node (lf 102814874558611) (lf 3457327) (lf 102814874558611) (lf 102814874558611)) (lf 29140480991253) (lf 120410282221763) (lf 59930162520101)) (node (node (lf 105563922088092) (lf 3408215) (lf 105563922088092) (lf 105563922088092)) (lf 104466155389082) (lf 123159329751244) (lf 61030076801099)) (node (node (lf 127005338427555) (lf 3539325) (lf 127005338427555) (lf 127005338427555)) (lf 106115691372719) (lf 1558297154291458074) (lf 1144045712696983758))) (node (node (node (lf 1812127763) (lf 3260687) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 128655746220096) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 140202699612367)) (node (node (lf 4093911069) (lf 3359035) (lf 4093911069) (lf 4093911069)) (lf 31339772698647) (lf 14027432139) (lf 129757741613220)) (node (node (lf 11208532131) (lf 3408225) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 1531274456747122756) (lf 1941613)) (node (node (lf 89464347790445215167578120) (lf 1785946) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 9371810785588483047582) (lf 53332555816989) (lf 811059))) (node (node (node (lf 1243039678521843730) (lf 3195163) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 16040452263) (lf 126458065109076) (lf 16040452263) (lf 16040452263)) (lf 1646665) (lf 53332555800609)) (node (node (lf 8117414157133615939732) (lf 3178821) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558581) (lf 5302214727) (lf 131407143297191)) (node (node (lf 99517145063587) (lf 3424615) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472861) (lf 1540279456911376406) (lf 130307900350669)) (node (node (lf 58827026571307) (lf 125355600674856) (lf 58827026571307) (lf 58827026571307)) (lf 869299194305052832) (lf 139103322218715) (lf 1711436585126035516)))) (node (node (node (node (lf 1597587) (lf 140203706269886) (lf 1597587) (lf 1597587)) (node (lf 1053944579064430763) (lf 109963377180726) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 46734412128323) (lf 53332690034767)) (node (node (lf 50029859676187) (lf 3408169) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557187619) (lf 138553498501216) (lf 3557187619) (lf 3557187619)) (lf 8560226109437932765320) (lf 6913040483)) (node (node (lf 12819095703) (lf 3457359) (lf 12819095703) (lf 12819095703)) (lf 11584834534455804051498) (lf 5436465225) (lf 15638257865)) (node (node (lf 56628540137507) (lf 3506547) (lf 56628540137507) (lf 56628540137507)) (lf 34638576148511) (lf 123709622509769) (lf 69826438324327))) (node (node (node (lf 385055) (lf 3178761) (lf 385055) (lf 385055)) (node (lf 15906218155) (lf 125356808634426) (lf 15906218155) (lf 15906218155)) (lf 1026932878649893058) (lf 105785658228184424664121374)) (node (node (lf 120409073901723) (lf 3375413) (lf 120409073901723) (lf 120409073901723)) (lf 11363464594523139899412) (lf 981897982156300482) (lf 13134568226422340206660)) (node (node (lf 123158188531868) (lf 3539287) (lf 123158188531868) (lf 123158188531868)) (lf 35738222026781) (lf 1745091) (lf 109411845445267746617638954)) (node (node (lf 1035923583082487970) (lf 3441023) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 140200686117023) (lf 122610379350171) (lf 1144045712428351662))) (node (node (node (lf 10134659219) (lf 3522835) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 117661166649416) (lf 4228243495) (lf 4228243495)) (lf 118210990497987) (lf 9371954918371161194702)) (node (node (lf 6241624093) (lf 3277117) (lf 6241624093) (lf 6241624093)) (lf 11437260579666835947542) (lf 14027432133) (lf 61029808365639)) (node (node (lf 1351717) (lf 3514795) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 14564368581) (lf 7315742765)) (node (node (lf 128104447402149) (lf 1917034) (lf 128104447402149) (lf 128104447402149)) (lf 11806208975238779568160) (lf 68725718605901) (lf 1900728))) (node (node (node (lf 98966516703378) (lf 3440927) (lf 98966516703378) (lf 98966516703378)) (node (lf 35737416622121) (lf 119861129461846) (lf 35737416622121) (lf 35737416622121)) (lf 44535120437257) (lf 106389051217826615441096736)) (node (node (lf 4228128799) (lf 3162439) (lf 4228128799) (lf 4228128799)) (lf 106115288719541) (lf 7449731143) (lf 1071984270166769830)) (node (node (lf 125906229436579) (lf 3359083) (lf 125906229436579) (lf 125906229436579)) (lf 9298023808194401697964) (lf 14564384967) (lf 139104127590605)) (node (node (lf 58827026554915) (lf 139649252048936) (lf 58827026554915) (lf 58827026554915)) (lf 4765294659) (lf 139103053766813) (lf 16980345020)))) (node (node (node (node (lf 17717067785) (lf 3219847) (lf 17717067785) (lf 17717067785)) (node (lf 3020251173) (lf 123157516910646) (lf 3020251173) (lf 3020251173)) (lf 55531042054213) (lf 69825498701911)) (node (node (lf 32437673615379) (lf 3162411) (lf 32437673615379) (lf 32437673615379)) (node (lf 3691405331) (lf 138553766936676) (lf 3691405331) (lf 3691405331)) (lf 1663051) (lf 7181492323)) (node (node (lf 1318945) (lf 3342673) (lf 1318945) (lf 1318945)) (lf 105016045559979) (lf 6510223437) (lf 15638241449)) (node (node (lf 10847144912193109418018) (lf 3187075) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 69823216672815) (lf 14564368585) (lf 69826438291503))) (node (node (node (lf 1433759) (lf 3195149) (lf 1433759) (lf 1433759)) (node (lf 12684992677) (lf 139650460008506) (lf 12684992677) (lf 12684992677)) (lf 1630279) (lf 123710025162959)) (node (node (lf 981886983818403986) (lf 3506485) (lf 981886983818403986) (lf 981886983818403986)) (lf 103915996881045) (lf 5167996997) (lf 13134568226422339960868)) (node (node (lf 3422855203) (lf 3440987) (lf 3422855203) (lf 3422855203)) (lf 68723570860085) (lf 1761427) (lf 131407546245323)) (node (node (lf 1384489) (lf 1376296) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 14967070923) (lf 7315726417))) (node (node (node (lf 1237139) (lf 3277077) (lf 1237139) (lf 1237139)) (node (lf 11879702699) (lf 126457259802696) (lf 11879702699) (lf 11879702699)) (lf 127008023060679) (lf 9371954918370892693662)) (node (node (lf 12684861595) (lf 3375425) (lf 12684861595) (lf 12684861595)) (lf 105015777091735) (lf 15906480325) (lf 13208364209916567371846)) (node (node (lf 55528894275619) (lf 3375461) (lf 55528894275619) (lf 55528894275619)) (lf 103916399665309) (lf 121510599237829) (lf 8389501029)) (node (node (lf 128105521160357) (lf 100066832859176) (lf 128105521160357) (lf 128105521160357)) (lf 106115691421881) (lf 53332555767837) (lf 15571026104))) (node (node (node (lf 47832446984211) (lf 3293473) (lf 47832446984211) (lf 47832446984211)) (node (lf 3288703017) (lf 128657222615126) (lf 3288703017) (lf 3288703017)) (lf 119310502125765) (lf 12986944727638820388896)) (node (node (lf 6375596059) (lf 3342663) (lf 6375596059) (lf 6375596059)) (lf 12416639145) (lf 14027448519) (lf 57731273498697)) (node (node (lf 810742502202319010) (lf 3285391) (lf 810742502202319010) (lf 810742502202319010)) (lf 9298023808193998979228) (lf 14967038151) (lf 1067481769849749676)) (node (node (lf 10994736874783114616866) (lf 109963242962996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 6644359235) (lf 139103322218701) (lf 69826438225983)))) (node (node (node (node (lf 368669) (lf 3326211) (lf 368669) (lf 368669)) (node (lf 7315267629) (lf 138550679928886) (lf 7315267629) (lf 7315267629)) (lf 112713432342723) (lf 52232909938767)) (node (node (lf 10404224882845128286226) (lf 3309867) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1482805) (lf 139653412798566) (lf 1482805) (lf 1482805)) (lf 58829979607107) (lf 7181459491)) (node (node (lf 1297089471455674396) (lf 3473749) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 104466222637226) (lf 123709085573325) (lf 1925227)) (node (node (lf 100617059377319) (lf 3416479) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405495) (lf 52233044189259) (lf 140203773485263))) (node (node (node (lf 1204243) (lf 3326221) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 119859653066816) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 140202833862815)) (node (node (lf 1946378261) (lf 3424567) (lf 1946378261) (lf 1946378261)) (lf 103366241058964) (lf 6241787981) (lf 130307497435301)) (node (node (lf 6644097059) (lf 3211615) (lf 6644097059) (lf 6644097059)) (lf 35738221977629) (lf 1744981) (lf 130857723322538)) (node (node (lf 57727649128485) (lf 1572928) (lf 57727649128485) (lf 57727649128485)) (lf 7084410014100092207262) (lf 1810525) (lf 13577299093589848621104))) (node (node (node (lf 46731190509587) (lf 3227927) (lf 46731190509587) (lf 46731190509587)) (node (lf 11745452199) (lf 117661971955796) (lf 11745452199) (lf 11745452199)) (lf 963883583378350274) (lf 53332690051105)) (node (node (lf 14832378013) (lf 3506497) (lf 14832378013) (lf 14832378013)) (lf 101167352037526) (lf 5436465227) (lf 13208364209366475784230)) (node (node (lf 55528894341157) (lf 3506533) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138605) (lf 48934106488855) (lf 8389500973)) (node (node (lf 8560118005452542083208) (lf 116559507521576) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557171361) (lf 68725718556701) (lf 208915598770236))) (node (node (node (lf 100615985488019) (lf 3227941) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783085) (lf 125358956118106) (lf 106114751783085) (lf 106114751783085)) (lf 114912455614601) (lf 123710025179297)) (node (node (lf 86441664369572614550798358) (lf 3457353) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953526441) (lf 14966972619) (lf 57731273269289)) (node (node (lf 1368103) (lf 3457393) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 999917878962077846) (lf 7449960551)) (node (node (lf 129204227498147) (lf 123157382692916) (lf 129204227498147) (lf 129204227498147)) (lf 13624713411) (lf 9298167940976811344076) (lf 1720444884026638398))))) (node (node (node (node (node (lf 548883) (lf 17114710206) (lf 548883) (lf 548883)) (node (lf 129205167022243) (lf 139650057355316) (lf 129205167022243) (lf 129205167022243)) (lf 1613893) (lf 9298167940976408625308)) (node (node (lf 117659959222418) (lf 3227943) (lf 117659959222418) (lf 117659959222418)) (node (lf 105564995944616) (lf 125359358771296) (lf 105564995944616) (lf 105564995944616)) (lf 128107668971721) (lf 1013431976714698912)) (node (node (lf 10671579287) (lf 3260747) (lf 10671579287) (lf 10671579287)) (lf 33539064487979) (lf 8781650092566125297862) (lf 15638257893)) (node (node (lf 56628003282983) (lf 3391859) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956079) (lf 53332287332425) (lf 7449927727))) (node (node (node (lf 1679517) (lf 3514795) (lf 1679517) (lf 1679517)) (node (lf 11879686315) (lf 117660227125306) (lf 11879686315) (lf 11879686315)) (lf 125908377215173) (lf 69825364418639)) (node (node (lf 120409073885339) (lf 3522863) (lf 120409073885339) (lf 120409073885339)) (lf 11363464596172608782372) (lf 129207314784459) (lf 55531981545509)) (node (node (lf 123156108132508) (lf 3424599) (lf 123156108132508) (lf 123156108132508)) (lf 1548349) (lf 123159329751240) (lf 61030076801067)) (node (node (lf 127005875298467) (lf 3359103) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372703) (lf 1558296054712582170) (lf 1144045712696983726))) (node (node (node (lf 3422740499) (lf 3293455) (lf 3422740499) (lf 3422740499)) (node (lf 3154468903) (lf 138551351017536) (lf 3154468903) (lf 3154468903)) (lf 12027664488512367419458) (lf 140202699612319)) (node (node (lf 6241394717) (lf 3391803) (lf 6241394717) (lf 6241394717)) (lf 34638307680295) (lf 13758980293) (lf 1892455)) (node (node (lf 11476967587) (lf 3440993) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 1531274456747122708) (lf 7315742821)) (node (node (lf 89464347826477860678582280) (lf 1835104) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371806279240076607646) (lf 51133398294605) (lf 24831082546))) (node (node (node (lf 99516339626131) (lf 3244315) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 128657088397396) (lf 16040583343) (lf 16040583343)) (lf 44535120453701) (lf 53332555735073)) (node (node (lf 1302559) (lf 3195205) (lf 1302559) (lf 1302559)) (lf 31339772813353) (lf 6375989323) (lf 130857454854342)) (node (node (lf 125905424130211) (lf 3457383) (lf 125905424130211) (lf 125905424130211)) (lf 139100905971885) (lf 12617996333166656798742) (lf 130307900350637)) (node (node (lf 58826892337187) (lf 126455112319016) (lf 58826892337187) (lf 58826892337187)) (lf 869299194036617376) (lf 123709890977949) (lf 139104127525053)))) (node (node (node (node (lf 1597603) (lf 3162371) (lf 1597603) (lf 1597603)) (node (lf 1053944578930204834) (lf 116560447045686) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 55531042021443) (lf 69825498701915)) (node (node (lf 32437539397651) (lf 3424553) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557187603) (lf 139653010145376) (lf 3557187603) (lf 3557187603)) (lf 8560262138234951729288) (lf 7181475939)) (node (node (lf 14966579351) (lf 3178833) (lf 14966579351) (lf 14966579351)) (lf 11584834534455804051482) (lf 6510223439) (lf 15638257833)) (node (node (lf 56628540203047) (lf 3539315) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705591) (lf 15101272279) (lf 61030076833871))) (node (node (node (lf 647199) (lf 3211529) (lf 647199) (lf 647199)) (node (lf 11879686309) (lf 126456320278586) (lf 11879686309) (lf 11879686309)) (lf 1026937276696404162) (lf 123710025195727)) (node (node (lf 120409073868947) (lf 3391797) (lf 120409073868947) (lf 120409073868947)) (lf 11363464596172608667668) (lf 1053955576194228418) (lf 13134568226422340206628)) (node (node (lf 1335331) (lf 3178841) (lf 1335331) (lf 1335331)) (lf 68723839311931) (lf 1745043) (lf 13355938164705535279146)) (node (node (lf 1035927981128999074) (lf 3473791) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 105015911309487) (lf 14832853195) (lf 7449976913))) (node (node (node (lf 10403094675) (lf 3178773) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 119860189937736) (lf 7449468967) (lf 7449468967)) (lf 127007083520195) (lf 8265145767599913156766)) (node (node (lf 85837127663781805736280084) (lf 3162431) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11437233557518980268054) (lf 14832771277) (lf 61029808365607)) (node (node (lf 29139809902627) (lf 3539297) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 14832804037) (lf 68726792478821)) (node (node (lf 101716168335497) (lf 2064508) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238779502624) (lf 68725718605853) (lf 1769656))) (node (node (node (lf 116558702747794) (lf 3178785) (lf 116558702747794) (lf 116558702747794)) (node (lf 3288719401) (lf 123159664394326) (lf 3288719401) (lf 3288719401)) (lf 99135754527527676485877828) (lf 12986944728738600517664)) (node (node (lf 6375612447) (lf 3211591) (lf 6375612447) (lf 6375612447)) (lf 101717107974313) (lf 7449862223) (lf 130857387475110)) (node (node (lf 99517413531813) (lf 3391851) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697948) (lf 14564384919) (lf 139104127590573)) (node (node (lf 58827831894059) (lf 100067638165556) (lf 58827831894059) (lf 58827831894059)) (lf 5033730115) (lf 123709890928845) (lf 139104060407996)))) (node (node (node (node (lf 17717329929) (lf 3227907) (lf 17717329929) (lf 17717329929)) (node (lf 7315234859) (lf 125356540198966) (lf 7315234859) (lf 7315234859)) (lf 55531042086981) (lf 53332690001951)) (node (node (lf 50029859659795) (lf 3195179) (lf 50029859659795) (lf 50029859659795)) (node (lf 3959840803) (lf 139653278580836) (lf 3959840803) (lf 3959840803)) (lf 50033081294923) (lf 6913024067)) (node (node (lf 53330676293663) (lf 3375445) (lf 53330676293663) (lf 53330676293663)) (lf 105016045559963) (lf 6510223433) (lf 128108474212521)) (node (node (lf 96218610196643) (lf 3219847) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672799) (lf 15101272265) (lf 140203773485287))) (node (node (node (lf 1695903) (lf 3244301) (lf 1695903) (lf 1695903)) (node (lf 15906218149) (lf 109964048269376) (lf 15906218149) (lf 15906218149)) (lf 47833655337027) (lf 140202833862871)) (node (node (lf 981886983952621714) (lf 3522869) (lf 981886983952621714) (lf 981886983952621714)) (lf 103366442524836) (lf 6241755211) (lf 130307766132933)) (node (node (lf 6644080675) (lf 3490139) (lf 6644080675) (lf 6644080675)) (lf 68723570860077) (lf 1794243) (lf 131407546245291)) (node (node (lf 26940786663461) (lf 1474612) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866527) (lf 14967070875) (lf 7315726385))) (node (node (node (lf 1269907) (lf 3326229) (lf 1269907) (lf 1269907)) (node (lf 11879702695) (lf 128656283091016) (lf 11879702695) (lf 11879702695)) (lf 127007486173379) (lf 9371950412022486253726)) (node (node (lf 14832345243) (lf 3408193) (lf 14832345243) (lf 14832345243)) (lf 105015642742935) (lf 15906611405) (lf 13208364209916567371814)) (node (node (lf 29140078370853) (lf 3391845) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021045) (lf 119311307415701) (lf 7315693645)) (node (node (lf 6789194545579406164104) (lf 102265856147496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691421857) (lf 68725987057741) (lf 2072701))) (node (node (node (lf 47832447049751) (lf 3457315) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362477613) (lf 138552827412566) (lf 4362477613) (lf 4362477613)) (lf 128106595147973) (lf 123710025212121)) (node (node (lf 4228112407) (lf 3375433) (lf 4228112407) (lf 4228112407)) (lf 106115288703145) (lf 14966989007) (lf 57731273498665)) (node (node (lf 1026915284316102818) (lf 3375473) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1564735) (lf 14967038103) (lf 1135037413930401964)) (node (node (lf 10994736881380318609451) (lf 116560312827956) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 6644392003) (lf 139103322218653) (lf 210015244632158)))) (node (node (node (node (lf 630813) (lf 3350935) (lf 630813) (lf 630813)) (node (lf 4094009381) (lf 139650191573046) (lf 4094009381) (lf 4094009381)) (lf 125907571876035) (lf 69825364451415)) (node (node (lf 10404368998033204142098) (lf 3440941) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 31339638579237) (lf 138554169589866) (lf 31339638579237) (lf 31339638579237)) (lf 12175256455500821782594) (lf 106993846205060452603936802)) (node (node (lf 123705863954589) (lf 3490133) (lf 123705863954589) (lf 123705863954589)) (lf 104466222637210) (lf 123709085573321) (lf 59930565173323)) (node (node (lf 127005338443943) (lf 3441021) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 52233044189211) (lf 140203773485231))) (node (node (node (lf 1543675923) (lf 3162383) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 123158187999296) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 122610245099727)) (node (node (lf 4093878299) (lf 3473719) (lf 4093878299) (lf 4093878299)) (lf 1499191) (lf 6241755205) (lf 129757943210180)) (node (node (lf 3422904355) (lf 3318163) (lf 3422904355) (lf 3422904355)) (lf 68723839311925) (lf 51133264076821) (lf 1071986469458493610)) (node (node (lf 57728186064937) (lf 1638472) (lf 57728186064937) (lf 57728186064937)) (lf 9371810785588751548590) (lf 53332555817045) (lf 1657385143260282928))) (node (node (node (lf 46732801122323) (lf 3277079) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226795) (lf 119860995244116) (lf 12819226795) (lf 12819226795)) (lf 1035941177416278210) (lf 53332690018385)) (node (node (lf 12684861589) (lf 3522881) (lf 12684861589) (lf 12684861589)) (lf 855785096552431766) (lf 5436465223) (lf 131407277777095)) (node (node (lf 10773132750418941878306) (lf 3539301) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557138589) (lf 1540282755513507910) (lf 68726792429645)) (node (node (lf 8560118009301034123400) (lf 117659019165736) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 105180088500219139439820828) (lf 208915598639164))) (node (node (node (lf 118209782145171) (lf 3309861) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783081) (lf 126458467762266) (lf 106114751783081) (lf 106114751783081)) (lf 119310502125705) (lf 123709890961569)) (node (node (lf 10805829787) (lf 3539273) (lf 10805829787) (lf 10805829787)) (lf 864792845495992488) (lf 16040714443) (lf 7047258185)) (node (node (lf 25841275035683) (lf 3482023) (lf 25841275035683) (lf 25841275035683)) (lf 69823350956091) (lf 1777753) (lf 8523735147)) (node (node (lf 129205167038635) (lf 125356405981236) (lf 129205167038635) (lf 129205167038635)) (lf 1614019) (lf 8265136760400524181660) (lf 1720444884026638398))))) (node (node (node (node (node (lf 141841429446674) (lf 17114579134) (lf 141841429446674) (lf 141841429446674)) (node (lf 837765199746654370) (lf 102266795671606) (lf 837765199746654370) (lf 837765199746654370)) (lf 46734143692867) (lf 1826911)) (node (node (lf 117659959279767) (lf 3309863) (lf 117659959279767) (lf 117659959279767)) (node (lf 3691421747) (lf 126458870415456) (lf 3691421747) (lf 3691421747)) (lf 8560262142083443769540) (lf 1013431976446263456)) (node (node (lf 12819095707) (lf 3342667) (lf 12819095707) (lf 12819095707)) (lf 34638576115739) (lf 1712209) (lf 128108608659657)) (node (node (lf 56628540153895) (lf 3424627) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956063) (lf 1549291054346977352) (lf 8523735119))) (node (node (node (lf 1679533) (lf 3547567) (lf 1679533) (lf 1679533)) (node (lf 11611234469) (lf 119859250413626) (lf 11611234469) (lf 11611234469)) (lf 125908377247941) (lf 69825364418591)) (node (node (lf 102815008776339) (lf 3211569) (lf 102815008776339) (lf 102815008776339)) (lf 11363464596172608782356) (lf 129207314800843) (lf 57731139018789)) (node (node (lf 1008911880453079196) (lf 3473751) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738222026805) (lf 1761493) (lf 13355938164705535475786)) (node (node (lf 127005875364007) (lf 3383707) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117047) (lf 1558297154224209946) (lf 1076488969238724782))) (node (node (node (lf 3422773267) (lf 3326223) (lf 3422773267) (lf 3422773267)) (node (lf 4228243499) (lf 139650862661696) (lf 4228243499) (lf 4228243499)) (lf 12027736546106405347394) (lf 140202699579599)) (node (node (lf 4093878293) (lf 3440955) (lf 4093878293) (lf 4093878293)) (lf 30239992635415) (lf 14832738507) (lf 61029942616163)) (node (node (lf 11476983971) (lf 3473761) (lf 11476983971) (lf 11476983971)) (lf 95507501207548606221221916) (lf 1531272257522401300) (lf 8389501035)) (node (node (lf 89464347826477860678565896) (lf 1867876) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 1581121) (lf 68725718605909) (lf 15638143161))) (node (node (node (lf 117110136283283) (lf 3277083) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 138552693194836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 57729259987013) (lf 53332287299617)) (node (node (lf 2214846491) (lf 3227973) (lf 2214846491) (lf 2214846491)) (lf 35737953558569) (lf 7449731147) (lf 130857454854310)) (node (node (lf 99517413499043) (lf 3506535) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971869) (lf 1540282755446259734) (lf 139104127639757)) (node (node (lf 58827831877675) (lf 128654135607336) (lf 58827831877675) (lf 58827831877675)) (lf 869298094524989600) (lf 139103053766869) (lf 16980476124)))) (node (node (node (node (lf 13020446866) (lf 3187075) (lf 13020446866) (lf 13020446866)) (node (lf 1417261) (lf 117659958689846) (lf 1417261) (lf 1417261)) (lf 46734412161093) (lf 53332690034719)) (node (node (lf 50029725442067) (lf 3457321) (lf 50029725442067) (lf 50029725442067)) (node (lf 3959873587) (lf 126459138850916) (lf 3959873587) (lf 3959873587)) (lf 8560262142083443769480) (lf 6778806339)) (node (node (lf 14966841503) (lf 3211601) (lf 14966841503) (lf 14966841503)) (lf 11584825526706189451290) (lf 53331750395977) (lf 128108608430249)) (node (node (lf 10846928735012546469922) (lf 3252619) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 69823216705583) (lf 14564384969) (lf 61030076833839))) (node (node (node (lf 647215) (lf 3227913) (lf 647215) (lf 647215)) (node (lf 12685025453) (lf 128655343566906) (lf 12685025453) (lf 12685025453)) (lf 1026937276964839618) (lf 140202833862875)) (node (node (lf 837756402579759250) (lf 3424565) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916265447589) (lf 1679437) (lf 13134550210374361710628)) (node (node (lf 2617548835) (lf 3359067) (lf 2617548835) (lf 2617548835)) (lf 33539064504365) (lf 1794263) (lf 13355929156955920744490)) (node (node (lf 1035927981531660455) (lf 3506559) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 105015911309471) (lf 14832853147) (lf 7449976881))) (node (node (node (lf 1220755) (lf 3195157) (lf 1220755) (lf 1220755)) (node (lf 7449600047) (lf 123158724870216) (lf 7449600047) (lf 7449600047)) (lf 118211393167559) (lf 9371954918371161194654)) (node (node (lf 10805813403) (lf 3277119) (lf 10805813403) (lf 10805813403)) (lf 11437260579116744491030) (lf 15906513101) (lf 56631493189671)) (node (node (lf 55528088969251) (lf 3195235) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472891) (lf 14832803989) (lf 59930565189709)) (node (node (lf 128104984289445) (lf 2080894) (lf 128104984289445) (lf 128104984289445)) (lf 11806208975238511067168) (lf 53332555767885) (lf 15571026104))) (node (node (node (lf 116560313360530) (lf 3211553) (lf 116560313360530) (lf 116560313360530)) (node (lf 4362477615) (lf 125358687682646) (lf 4362477615) (lf 4362477615)) (lf 99135754527527676485877768) (lf 12986944728738600452128)) (node (node (lf 2080595991) (lf 3227975) (lf 2080595991) (lf 2080595991)) (lf 12416639157) (lf 100949364644900102929465414) (lf 1908841)) (node (node (lf 125906229469349) (lf 3441003) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401632412) (lf 122610110881991) (lf 1135037413930598604)) (node (node (lf 58827831861283) (lf 102266661453876) (lf 58827831861283) (lf 58827831861283)) (lf 6644342851) (lf 139103322218709) (lf 139104060407996)))) (node (node (node (node (lf 1376393) (lf 3260675) (lf 1376393) (lf 1376393)) (node (lf 3288703013) (lf 126456051843126) (lf 3288703013) (lf 3288703013)) (lf 11953868503918762827842) (lf 69825498701903)) (node (node (lf 50031738740763) (lf 3244331) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959840787) (lf 128658296356966) (lf 3959840787) (lf 3959840787)) (lf 58829979623499) (lf 6913024035)) (node (node (lf 53330676293661) (lf 3391829) (lf 53330676293661) (lf 53330676293661)) (lf 103916399583387) (lf 12396644407632502292552) (lf 15638012073)) (node (node (lf 100616656707747) (lf 3375485) (lf 100616656707747) (lf 100616656707747)) (lf 96111964126363120197550110) (lf 1008925627905638600) (lf 131407411994831))) (node (node (node (lf 1695919) (lf 3260685) (lf 1695919) (lf 1695919)) (node (lf 15906349229) (lf 116561118134336) (lf 15906349229) (lf 15906349229)) (lf 56629748359235) (lf 123710025162911)) (node (node (lf 1286173) (lf 3359031) (lf 1286173) (lf 1286173)) (lf 103366442524820) (lf 7315497035) (lf 130307766132901)) (node (node (lf 2886000675) (lf 3277149) (lf 2886000675) (lf 2886000675)) (lf 68723570860061) (lf 1794195) (lf 130307900137643)) (node (node (lf 57727112241189) (lf 1490998) (lf 57727112241189) (lf 57727112241189)) (lf 140200551833775) (lf 14698504347) (lf 1657385143260479568))) (node (node (node (lf 1220629) (lf 3162391) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 138551887888456) (lf 12819243183) (lf 12819243183)) (lf 127008023044291) (lf 1843297)) (node (node (lf 10805813397) (lf 3440961) (lf 10805813397) (lf 10805813397)) (lf 104465954168998) (lf 8707854109071898132676) (lf 13208337187768711561254)) (node (node (lf 55528357437477) (lf 3424613) (lf 55528357437477) (lf 55528357437477)) (lf 139100906021037) (lf 990910679573102740) (lf 7315693613)) (node (node (lf 8560118009301034123428) (lf 105564391079976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691389105) (lf 68725987057693) (lf 68726792364093))) (node (node (node (lf 1252030385236402194) (lf 3522851) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 4362477609) (lf 139652339056726) (lf 4362477609) (lf 4362477609)) (lf 110514274869385) (lf 123710025212113)) (node (node (lf 6375596055) (lf 3408201) (lf 6375596055) (lf 6375596055)) (lf 12953526453) (lf 16040730831) (lf 7047274569)) (node (node (lf 1026919682631049378) (lf 3408241) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356244535) (lf 14430036119) (lf 1135037413527748780)) (node (node (lf 96218878664867) (lf 117659824472116) (lf 96218878664867) (lf 96218878664867)) (lf 11880144576919061954627) (lf 139103053717709) (lf 210015244632126)))) (node (node (node (node (lf 630829) (lf 3416479) (lf 630829) (lf 630829)) (node (lf 7315234853) (lf 105565599039546) (lf 7315234853) (lf 7315234853)) (lf 125907840311491) (lf 52232909938719)) (node (node (lf 102815008792731) (lf 3457325) (lf 102815008792731) (lf 102815008792731)) (node (lf 33538661834789) (lf 139653681234026) (lf 33538661834789) (lf 33538661834789)) (lf 12175328513094859710530) (lf 1876069)) (node (node (lf 123708011454623) (lf 3539285) (lf 123708011454623) (lf 123708011454623)) (lf 855787295844155546) (lf 123709085556937) (lf 59930565173291)) (node (node (lf 127005875314855) (lf 3473789) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405471) (lf 51133398212635) (lf 140203773452495))) (node (node (node (lf 1812111379) (lf 3211535) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 125357211287616) (lf 3288719399) (lf 3288719399)) (lf 47834057990211) (lf 140202699612375)) (node (node (lf 6241361947) (lf 3506487) (lf 6241361947) (lf 6241361947)) (lf 31339772796967) (lf 7315497029) (lf 129757943210148)) (node (node (lf 6644129827) (lf 3342687) (lf 6644129827) (lf 6644129827)) (lf 68723839311917) (lf 48933972254741) (lf 129758144315562)) (node (node (lf 89462576903014139050622984) (lf 1736788) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 9371810785588751548574) (lf 53332555817037) (lf 1657385142991847472))) (node (node (node (lf 46732801187861) (lf 3326231) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 123159530176596) (lf 16040452267) (lf 16040452267)) (lf 1035945575462789314) (lf 53332690018337)) (node (node (lf 14832345237) (lf 3547567) (lf 14832345237) (lf 14832345237)) (lf 104465886920854) (lf 6376005711) (lf 131407277777063)) (node (node (lf 10773348923201055662114) (lf 3359079) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 139101174472885) (lf 12617996333166656798742) (lf 68726792429613)) (node (node (lf 8560118009301034107016) (lf 119858042454056) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 869299194305118384) (lf 105181121531399715726917660) (lf 1711436585126035516))) (node (node (node (lf 118209782210711) (lf 3326245) (lf 118209782210711) (lf 118209782210711)) (node (lf 106114751766697) (lf 128657491050586) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 1013431976714764496)) (node (node (lf 10805829783) (lf 3162443) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 14966972615) (lf 7047258153)) (node (node (lf 30239321546787) (lf 3506545) (lf 30239321546787) (lf 30239321546787)) (lf 35738356211759) (lf 53332287348821) (lf 7449960495)) (node (node (lf 102816082649251) (lf 126455917625396) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 9298167940976811344028) (lf 1720444884026638398))))) (node (node (node (node (node (lf 1335443) (lf 140203706269886) (lf 1335443) (lf 1335443)) (node (lf 1053937981860438178) (lf 105565330604086) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 55530236715075) (lf 53332690034775)) (node (node (lf 1269787) (lf 3375401) (lf 1269787) (lf 1269787)) (node (lf 3959857203) (lf 128657893703776) (lf 3959857203) (lf 3959857203)) (lf 7969930299079227113608) (lf 1013430876934635680)) (node (node (lf 14966579355) (lf 3440975) (lf 14966579355) (lf 14966579355)) (lf 34638576050203) (lf 53331750412361) (lf 128108608659625)) (node (node (lf 56628003266595) (lf 3473779) (lf 56628003266595) (lf 56628003266595)) (lf 34638576148527) (lf 14564384981) (lf 8523735087))) (node (node (node (lf 13691617436) (lf 3383707) (lf 13691617436) (lf 13691617436)) (node (lf 12684992683) (lf 123157785346106) (lf 12684992683) (lf 12684992683)) (lf 954875284611965122) (lf 105784551419033653416149022)) (node (node (lf 120407194820755) (lf 3277107) (lf 120407194820755) (lf 120407194820755)) (lf 11363446580124630417428) (lf 129207314768067) (lf 59930162274341)) (node (node (lf 123158188531870) (lf 3490135) (lf 123158188531870) (lf 123158188531870)) (lf 35738222026797) (lf 1794261) (lf 13355938164705535475754)) (node (node (lf 819750800968704162) (lf 3408255) (lf 819750800968704162) (lf 819750800968704162)) (lf 140200686117039) (lf 14967087323) (lf 1144045712696787118))) (node (node (node (lf 10109040946669330530323) (lf 3490067) (lf 10109040946669330530323) (lf 10109040946669330530323)) (node (lf 7449468971) (lf 116561655005256) (lf 7449468971) (lf 7449468971)) (lf 113812943986883) (lf 140202699579551)) (node (node (lf 6241361941) (lf 3522875) (lf 6241361941) (lf 6241361941)) (lf 11437260579666835947558) (lf 15906480331) (lf 57731273482311)) (node (node (lf 93469629776035) (lf 3490145) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187765) (lf 1531274456545656852) (lf 7315742797)) (node (node (lf 101716168335525) (lf 1884262) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779568176) (lf 51133398294557) (lf 1900760))) (node (node (node (lf 117110136348821) (lf 3490077) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 139652204838996) (lf 1450033) (lf 1450033)) (lf 48933166964745) (lf 12986944728738600517712)) (node (node (lf 2214846487) (lf 3342661) (lf 2214846487) (lf 2214846487)) (lf 35737953542185) (lf 6375989319) (lf 127558852591782)) (node (node (lf 125905692565667) (lf 3539303) (lf 125905692565667) (lf 125905692565667)) (lf 7084401006900703232156) (lf 14967054551) (lf 139104127639725)) (node (node (lf 32438747488291) (lf 138549740404776) (lf 32438747488291) (lf 32438747488291)) (lf 1597507) (lf 139103053766861) (lf 16980476092)))) (node (node (node (node (lf 1122313) (lf 3195139) (lf 1122313) (lf 1122313)) (node (lf 3288703019) (lf 119858981978166) (lf 3288703019) (lf 3288703019)) (lf 55530505183301) (lf 53332690001999)) (node (node (lf 50031738724379) (lf 3522857) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691405347) (lf 128658162139236) (lf 3691405347) (lf 3691405347)) (lf 8560262142083443753096) (lf 6778806307)) (node (node (lf 8191210140627843104918) (lf 3293521) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11584834533905444192282) (lf 5436448841) (lf 15638241481)) (node (node (lf 10847144907794660253730) (lf 3449251) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 69823216705567) (lf 15101272277) (lf 69826438291535))) (node (node (node (lf 148439304618014) (lf 3178765) (lf 148439304618014) (lf 148439304618014)) (node (lf 15906250925) (lf 138550948364346) (lf 15906250925) (lf 15906250925)) (lf 1026937276964864197) (lf 123710025195679)) (node (node (lf 981871590655615122) (lf 3473717) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973625493) (lf 5436448843) (lf 13134568224772871192612)) (node (node (lf 2885984291) (lf 3391835) (lf 2885984291) (lf 2885984291)) (lf 33539064504349) (lf 1761475) (lf 13355938164155175485482)) (node (node (lf 1035927981531652258) (lf 3539327) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 140200551866551) (lf 121510733373595) (lf 7449747505))) (node (node (node (lf 10403111059) (lf 3227925) (lf 10403111059) (lf 10403111059)) (node (lf 91277957943850287122169894) (lf 125357748158536) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127007486189767) (lf 9371954918371161129118)) (node (node (lf 10537361557) (lf 3350935) (lf 10537361557) (lf 10537361557)) (lf 105015777091751) (lf 14832738501) (lf 61029808136231)) (node (node (lf 55528357404707) (lf 3228003) (lf 55528357404707) (lf 55528357404707)) (lf 103916399665325) (lf 14295802005) (lf 59930565189677)) (node (node (lf 101716168319113) (lf 98967321215016) (lf 101716168319113) (lf 101716168319113)) (lf 11806208974138999439392) (lf 68725987057749) (lf 15571026104))) (node (node (node (lf 1237015) (lf 3277089) (lf 1237015) (lf 1237015)) (node (lf 35737416605737) (lf 126458199326806) (lf 35737416605737) (lf 35737416605737)) (lf 114912455614661) (lf 12986944728738332016672)) (node (node (lf 4228112411) (lf 3293511) (lf 4228112411) (lf 4228112411)) (lf 12953526455) (lf 14027448523) (lf 7047274597)) (node (node (lf 125906229502117) (lf 3457387) (lf 125906229502117) (lf 125906229502117)) (lf 9298010295745849426076) (lf 122610110881943) (lf 1135037413930598572)) (node (node (lf 10994520702001000833058) (lf 105565196386356) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 5033746499) (lf 123709890928797) (lf 2089087)))) (node (node (node (node (lf 1638537) (lf 3293443) (lf 1638537) (lf 1638537)) (node (lf 4094042157) (lf 128655075131446) (lf 4094042157) (lf 4094042157)) (lf 11953940561512800755778) (lf 69825498701855)) (node (node (lf 50031738707987) (lf 3260715) (lf 50031738707987) (lf 50031738707987)) (node (lf 92484965266054652776169490) (lf 138553901154406) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 58829979639883) (lf 7181459523)) (node (node (lf 1297071879269629980) (lf 3424597) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 105015911211163) (lf 114912858317001) (lf 1049465172316979368)) (node (node (lf 127004935774371) (lf 3391869) (lf 127004935774371) (lf 127004935774371)) (lf 96114251527134608856825886) (lf 1794139) (lf 131407411994799))) (node (node (node (lf 13825851550) (lf 3293453) (lf 13825851550) (lf 13825851550)) (node (lf 8707709976289488486564) (lf 117660629778496) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 47834058006599) (lf 140202833862863)) (node (node (lf 2214830107) (lf 3408183) (lf 2214830107) (lf 2214830107)) (lf 101167217803412) (lf 5436448837) (lf 128108474179749)) (node (node (lf 3422871587) (lf 3342685) (lf 3422871587) (lf 3422871587)) (lf 35738221977645) (lf 981902380739608722) (lf 130857723322570)) (node (node (lf 31339370061861) (lf 1523770) (lf 31339370061861) (lf 31339370061861)) (lf 140200551833759) (lf 999920078253801626) (lf 1657385143260479536))) (node (node (node (lf 29139004465171) (lf 3211543) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040468655) (lf 139651399532616) (lf 16040468655) (lf 16040468655)) (lf 127008023109831) (lf 53332690051153)) (node (node (lf 12684894365) (lf 3473729) (lf 12684894365) (lf 12684894365)) (lf 104465954168982) (lf 1695823) (lf 13208364209916567142438)) (node (node (lf 55528894308389) (lf 3457381) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 1761367) (lf 8389501005)) (node (node (lf 8560081976655523119240) (lf 109962437656616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691389089) (lf 68725718556749) (lf 208915598770268))) (node (node (node (lf 1252047977422446610) (lf 3178789) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 11215908654132681343016) (lf 123159932829786) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 128107132035271) (lf 123710025212065)) (node (node (lf 6375858207) (lf 3424585) (lf 6375858207) (lf 6375858207)) (lf 12416622761) (lf 13893198023) (lf 7047274537)) (node (node (lf 1026919682631073957) (lf 3441009) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738356244527) (lf 122609976533143) (lf 1957999)) (node (node (lf 102815948431523) (lf 119858847760436) (lf 102815948431523) (lf 102815948431523)) (lf 13356277955) (lf 139103053717661) (lf 210015244501054)))) (node (node (node (node (lf 147339658756124) (lf 3449251) (lf 147339658756124) (lf 147339658756124)) (node (lf 7315365933) (lf 109963645616186) (lf 7315365933) (lf 7315365933)) (lf 125908377182403) (lf 69825364451407)) (node (node (lf 120407194837147) (lf 3440943) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538661834773) (lf 139654889193596) (lf 33538661834773) (lf 33538661834773)) (lf 120410416455883) (lf 59930162520133)) (node (node (lf 123708011454621) (lf 3359063) (lf 123708011454621) (lf 123708011454621)) (lf 103366643761306) (lf 114912791199944) (lf 59930564976683)) (node (node (lf 100617059360931) (lf 3506557) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117051) (lf 1558297154291458122) (lf 140203773452463))) (node (node (node (lf 3422724115) (lf 3244303) (lf 3422724115) (lf 3422724115)) (node (lf 4228259887) (lf 126456722931776) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 122610245099679)) (node (node (lf 2214830101) (lf 3522871) (lf 2214830101) (lf 2214830101)) (lf 34638441930775) (lf 7315628109) (lf 127558718357668)) (node (node (lf 87650737709102135901454371) (lf 3375457) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 68723839311901) (lf 51132995510293) (lf 130857655943338)) (node (node (lf 89464347826477860678582308) (lf 1753174) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9371810785588751483038) (lf 68725987057755) (lf 1657384043480219696))) (node (node (node (lf 1243022086335799314) (lf 3162395) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 12819226791) (lf 125358553464916) (lf 12819226791) (lf 12819226791)) (lf 1035945575865442498) (lf 53332689952801)) (node (node (lf 14832607389) (lf 3391811) (lf 14832607389) (lf 14832607389)) (lf 1515577) (lf 7449747535) (lf 128108608413863)) (node (node (lf 95119098552483) (lf 3408231) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472877) (lf 1540282755513507862) (lf 139104127639781)) (node (node (lf 1400875) (lf 123156577386536) (lf 1400875) (lf 1400875)) (lf 869299194305118368) (lf 123709890977997) (lf 1711436585126035516))) (node (node (node (lf 100066162565266) (lf 3162407) (lf 100066162565266) (lf 100066162565266)) (node (lf 97318457409704) (lf 138553095848026) (lf 97318457409704) (lf 97318457409704)) (lf 128107668906181) (lf 8302034753247350751392)) (node (node (lf 12819112095) (lf 3195211) (lf 12819112095) (lf 12819112095)) (lf 34638710399019) (lf 16040714439) (lf 57731139051561)) (node (node (lf 56627600613411) (lf 3539313) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211743) (lf 48934106603593) (lf 8523735143)) (node (node (lf 129204361715875) (lf 128654940913716) (lf 129204361715875) (lf 129204361715875)) (lf 1630403) (lf 9298167940976811278492) (lf 140203773386943))))))
set_option maxRecDepth 524288 in
private def p1835613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21aa64acc670dad324e594899499231ed44d1c9a3191f26944b94c8d97ba1f6a645cbdd0fe5322633587db190f2dc44a04c858ef2320e34886d099030a141514c7f86e61edc63ec777100531ee0ab8b2298f306cc3db4b35966a00ba63bc4510e1216342464c758b1a1f32639c1850da531c62c18c6f8a26199a40ec1850f861b4c40e898298db0e045e98c6b858e31a64d488b9931e22e2633c9a918cb263c4b04c6382ae0a8c5a88b2498c326b4411854098bf24844cc898298bb10ec2088aef8ab62bbc2a04c5b84ea1eda62cc4110a81315e316868298ab1dec3f94c538a6a02b2628c4310911313e5db86aa989b1ddc4004c4b85e20b62624c2f70f91311e0d186ea988b068c3734b658bc21fa246dc37b16c9209641288da98871e243684c418c221fca61fc5cf0a862eb43ef4c3d8fbe207e40f895498770bb41594c398a261ed261bc5130f7d30d621d86d498671e243694c3186ea0b22617c74b0fb130b60c286d48e9b1a2c3a684130d512ba621884890b29203e4c9880e902320442058ae8959f2b3c0174c2b843608541e74abb8876144c3da8973134a2aea614c2850591309e3978727096a126a612c11306fe0f32611c325079120be417801e984310443544c1f85162032564cb5f0d5120364068ac8983b10ec2ad4c1b8822306635489570a81305e0f281ed0b42167c0478097182b126424a8ac298272d443554c1186f61fe247ec99111f90dae1fc84c308590da61b5802106d1209e3ed8995104e268c55a4b6186c22d82607c4cd09921aea605cc0b0be21da43f24c0b96f2302a606c11f0be61a02605c7e50fce17cc5b04c09960212a2603c801100a0ea458b4c05899e109a601ca830b1629b2600cc01149a162c5244c018b1a164c5354bff899e10b25fecbfd13ae1bf45274bfd8e021bec4f04bfb94da1bbc5374bf997f2275c01b86f50f3a278a5fcc701006e1bdc3ce8a5097ef2fcc3b4876b15be009c5fac3610fd12fce3f287e706be2b7e2f48ade9303209c4c087c297e30e944024bef86ba0ad25f6c44f0dc523e64bd88f897d71d0435d4be988621baa5f3c179058d2f961c58ba097c708c40134be187021fd25efc7d717bb2d3c4ca4bdb8efe2e325ecc7410f752f5e4cd87d697ab18445e9c3810fed2f463088ba1179f2ce42ad4bcd931e248a48fc9a5123d2f2e5948950979300bc1ca88cd908225c44664bc78a3213525e2c43b0da12f0e42a899110d52e4626e8b9097830d1c1594845927a206e017881b10892efe198830a922b24544cc8940977b1e3c3f94bbb85da1f325dcc35d0fd1223e412888e9117263c4454bb7969e25425dacbaf0fb52ece5af8b249763108c35d4baf903e22b25d6c81f122d2eae3bf8ba98d121b425d3c6890da92e961cc82d697470ebc18d4ba18c221fda5cfc645173b1e744004b9b88a21b8a5ccc7f3169e24fa5cbc25f006d2b9e57389a2972b0bb43e54b939156234a5c8c4df0fe52e3e17a87ca915726644554b8d969e1fd24a9c99912a52e2e3c486d8916b22d44d288d090bf264442f4b898e2a2d525c3c10d07812e163fb84eb0fe920f6017809b107a21864c9886097070d3418d4b818ab613a43f94b7f884a009a5bec2ed05ad223619587da904320844464b7b8f8622a44d2898096f31dac0134b778e162dd617c87c896e717d43f24b719332265a5b7c58b0f8d2db65a788a896d7161c3e54b698b1a1f1a5b3cabd11512ade1cf8ab6903b20744af4b658c161fda5b1c2e905ad22ce41288b296c30d7c01348239046246a5afc54512af255c4bd891896bb246c5adc94911612d6647a8b57933224525aac2f70f992d4e3568b5195e622ba5a7c9a513452d362df87da9697163c3e34883931a220a5a4c2ef0f912d1e18488c1904e23025a2c2ef0f952d0e38187c696831d7c3f34b3f8b221f1a59ec4410ab613ac3684b3b8ffa2ce6491898f13512cde17a87c8966b20fc476c98d11d92cce30c84410ab52cc617682d8965f219444bc971112d2cb6143833105452cae4548b29934a2572593c4cf004d2c9620886ac96471a243554b2181be17fc26284d30e792c7e1ac8026960313145804b1d847607ba58dc3eb0962126c20b88fd1322238258cc6bf0d7a13442134b1789fe2c2258ac79f09fe00da589c2030e7d2c4634587430e4d2c3e0cb870b0dcd2c36345874b0e492c2e4ca8969934a25a2584c263006d2c1e0fe8320960b1de45424b03837e25744d288869603131c3f24aff87660ec401b4afd80e601c457b4afb858e1b4c57cc8bb12c725ec4b14af78312062c556caad00092bd602a854295e720844ab4af1830a0b1a577cae7123d2bb639987e695d7190c320803695d3203c0024ae7904e244a572c6c10d761c440b84ac1800a05645604ae38a6a2b86299800c95bf179c0134add86ae2ae256dc35706aa009a56cc7390e7e08d456bc4c7004d2b560518ab895a71e6c568c799006d2b3e41e8831803e20444184acd8ef21b4a565c80d00b62b264058004958f129c39e4ac580b60174561c0051583007c4058991105d2afe4c8880a957b269445a4abb92ba1b4255cc7670eca009a55bc34706352ad61c587f495671d44558c33b0fb12abe2088a4c955b00bc407899310792aae41e802e903f207c4cd4aa98a5e2a9e298800c954b065c3734aa382c20ada550c0cf004d) (q (ReplayFast.packedGroup 6 0x261614382e702ae0a8a4bdc37505ca0f1a4b8c591129f1c3c3e6494d8e6e08a439f4949844a05c249dc28d06ea0b940c282c7116b22d41e34933944e16fc512492f85ca061400981c2925b0554591492791a625d46ba83ce921f0a146de49098de633d2483c57d187d240e2bf8c5c91ff1bbc5d548cf87322e0a00fc8cf003d0016467800490fb233c43e485d919e2172429c8cf10a500be49d802e902f24ec40b48ef9276243a46fc93b11dd21c649d8870906b25c441a481992e2206240ac971102923764b8890290d326344344813931a204a43cc98d10f121664c68858909f2634427482d931a20b234dc9930d35232e4c988fe9127264c449484d93262132463c991119522464c8889090ff264443f48559322215243ac98f10e90fd64cc83f49187266449748a79332230a451c9a51259212646e884890832374420404791ba011a450c8dd118d032e4a480ca9073252441c489f929224ca44ec949124d13b64bd84ec849f25ec127422192f6088209fc97b027d1f0e4c587c2913726243e14875930a1f0a439c9870f851a6e4a6869a90d3253c34d44ed921213b2433c90709d90fd646f83f4852f229c14b424f9142093a424c8a3049d211e44f824e8443227411048439136088209fc873027d210643a813e81f321a407c40cb90ce032a023c849008d20e64238046805f210c0174835908200ba00fc839003d20ce419801e903320d400f40059032001240bc8170009205640a80049027204c0024cd18dde33426e2c68b1a0d0e5e3bf839698c71bfc6314cd38ea2334a678c68919e1306e3788c1a99971bd46654b8b8d222e2a6a7c6ef1a9d370e3888b7498f71bcc63d4dc18e1e31d25e0c2f51781359e1798d66963b083c58e4cf3898633ca6dfc7110f99202e34486930d2a00140ae880b132221da6dec7c1051e056c3554dbb81be180c6dcc02506e136de1a68b649b6b268c3fa4db3894a1cda6d8c22f07c936be23187b49b5b12943ca87369b570fdc373496f92f625ba6afcd5f001922b64c788ac9b53186c52d496b933225aa6d3c0cd07bd36963b0873709861aea6d1c0d306353686083831a9b3f07ec18c483b907600ba6cec229040d366e3198804990710ec6414d9989861b026cbc5d506861f6a6cac24d04960b1a6c9c3931b23185c3fb4d8f818e0a926c6c143063120de00f893b106d362e30d855a814b02940064d898e8a1f626c3c5bf14b532462898c91188125e64bc897b128936165b889209b0703640134d5b9ab61ed26c0cbdd1939203e407800491cb263447248e39326238a6bfc34d0fcd248e4c789230abd35f63a18a629af7051418c4d798eee10c43714d7793461eda6bac6630f7d35ce2df87d69ae32a9455448cd83121a5436943978f021e0c01788cd072d35be3c487f29adb080c18c4d6b87ba0f8c1a581229ad31d145314d6782da2f020e9c26702f2074a6b2c0fb019a048a6b1c11d0152043a6b0c7110f91323e3da895d991e25726afc0a1063535763db8d5b8fb235665b889749aaf108435d4d5586420c640688ad89aa700bc41d88288edf1d7c39c476d8eda00943b74d5187662b4a474c99111d1353e344877f0da5353615b80491a4d352e0ce82d49a931bf462d4d47851a0e2c1854d45956a1fd46a1c37b140d35060d182dc877b008c010877087770ef401883ba9a7f266c4a185d50fb603043354d3d872618943fb4d3b99222ad2666c7c1199a1fd269cc6d712c325844c789a90fe934de1d68b169a6b17dc2fa80269a6717c42f980269a6307440e7848e9a5f008c01283669a5b04341df4d2b8a261de437a87450f6934a62be85409a4f0adc15980db00d53496516832b1481306e3448c1a99830d746604d2385ca0a34690c375058d30662c18c189a3f22dc4c1c99913061f0a57dc69115f534760b186bc99d3061467486d09a3715b45cb86e89a3310444dd4d178c8e191401b4d159442287c5138d138b063162688c647006d343e4028d0d875200da685c3b5006d342614382851409341e2088d058f861aa457989869a070e9c01b4cff806e2bfc67f4d01806e0edc67fc647100933f62c389be99eb055c67a8c7a99f716dc20084aa99f31a243458a949077264441d4cf78a921f1a67acb51054533ce1fc84aa99e31b445e586a898bf1f0c62f855a90b700bc03a884112e2216a677c287054533b62a089570d5933ae661855a99d32be41634ce78dde10442358ce596b21502671c33113361f7a670c74b0fad337e13a87be99bb1bbc3544cdb8ea2104466cc7d719af2eb42a04917931e245a66ac7931001334e37d87d7103e1aaa4aac98f12a9333666689aa99a31d445d58c930fad23de4c788f6999f22e416448bf91ba22fa666c9630da1332e3448751184133263a889979332265a663c157054d33162ad86d11987258c4924cc186a60ee265fccb111ad32f63778bab18ce1fda65dc58118dd32e663387f2996f1ddc3fa4cb58e061b924cbc9970fad32ce19d87da996325ec4bc4caf887632b6289846a96b705b438386be9237246c5ad82a499570dec3fa4ca38e86328a654c77f0876329e5e787f28a6f001c0058536994b0c8c3f34ca38d161aaa650c7c1058d327e1648afd058d20fe41f802e928f25244a34c9d8e8a1f5a585cb0b0e4d326e3a886a899330cc43ed4c97923e24fa55fc005157e) (ReplayFast.packedGroup 6 0x388a474c3f109b6150c2a0805b08c612dc4744e05937a26fc1b98e0513ba27dc53f8157050e389e4008e4313021f0c4a88913115226143578a390a820e942058a0f05c6389c0be88bf058d390e344868b14f61e4c53e4e059c8638144d94e49901a212c02f4e059c0a26c2721c3731512277c4fc880102ae0a1c71788b71242156c704889b10e61f0c411889f15e622cc4c286af1476167c1d283ef1c73284417182c702fa389a357c5b90fca1fa43a083230d5e14fc1544e098d121a2c7044d159c72345271ec287130534566fb8a27144228c451489ed144a288c2dd857d0fee38f44d48b5711862f3468a8d290a8616842cf84610816017402d8e4a9c7326f46fb89bf138238e454189fb152616ec2be82870fee26a44d389ad122e2f3443a88c3128e15042a1855b07e2167c33384b108c6016c7214e399c72393c50189cf13f21fdc2dd89a9134e26b448b8bcd1186251c2a085430ab6157c2cf866b0822104c20580bf00763922727ce4f0fee2a2c70289e89c9f0a1c4d489a7122e2f3443a88c30ab638bc2dd859f09c23882717ca8913be055c7174e01900a3802726c8a312d2305c3934e019bee38045138a21146228a44f68a25144616ec2be8e3d16ae230c68a85410a8616842cf84610816017402d8e4b113a247c4d6893f0fee1fcc33580e909ca09346ff80989c97156c2af8e4701da260c04c82891026218a71eca21144e15f451285bb124225044d3855b0abe199c33587f70fe6136c073824d103620d447888651c96168449889170efe38f2725c0e7008202dc04c4e3d9442289451385bb1a2a1504230840b08891576047809512422504333866b022212bc26c8117178621ac436855d07be0f8c47e883b10620fbc1918267093a07ac3a7c74f044138066fb8e01140627cc4e789f913f627dc4fa85bb0afa38f45ab88c30a8216842cf84110826102c04a808f012e39242ad889d135a1fdc3f9838d060a139455589830d1e203a724c95309c2391c4c182931026388c48088330de612743a7892c9c8f1a243478e229c7b27cc4fc8e3d13e9380670089bc9c8b1384711849d0dfe103c25a86b09c3b1f943f48361157138061438df71c3a2a0c5498a6d14f216ec2be8e3d16ae230c4c185410a8616842cf83ed00b602542588e010ab63904721c4e111d3105c47088e9101a1a542224e01913a247c4d6893f1c021fda720c55b0abe13842318667127e2d3c3fb8cf51c7f0e3442d4e1d850e37dc4e08e1d13be27a44ed85bb0afa38fc5ab89830a821a2420886a313c6275c70c870905be1f2271fc9df13b638f62be85bb124225044d3855f0cd61fdc0738e01871a0dec7004e1d9c3a38ee4df8e398afa270a71bc6891c6b33d4719c983134d38760ab8df71c3a38145458a8916da28ec7178921134e157c67a806f142238c617782d69c5f0a1c4a98b571156260c344868d0d1e2a1471382df0f921bb43848a4d0822150435885b91c5b1d043f24e27850e0a9c677805d00b60c8c19688130fd220cc2dc8e149c0b0a1c2dd8e27124225042ad855f0cce19ac26d80e71c0a0b8c1738bc30b4224c448b8e2110e92f0e073808f012e045c5e180749c0b136c0ab8e2d0d1a1a3c7108913123a228c45985a10b3e33bc0478097095e3812710c68f0d1a1a242a085430822016c7104e2d82ae0a1c43a87c3126222cc2d0859f130a33bc04784af065a38ae08b8e29903221ba713c5bb050e2d5c45588c3130615042a189850b42167c344868d0d1e1a2c208841300ba016c04a8e230ab6247c49f86670cd61364712c117093a23744374e2389c238862228e1f800a23c270ec15714ea29ac5b685bb1c3a25044d387f7071e0e347004e1d850e2d5c4c18e190a821a2416f841114de292470dc7090f9138661438b571156260c1538cef0d1a1a3c02e805b065a20344178e178b9a385620985409c271274708c8131201383e4fc8e0d93ee181c4fa4e0b94ba296c3038a589c132a143c98a869bfb1a346fe4e07938638044e04e05865a2b0a701c86b022d38062dd86670cd62e4441a886f022e02dc05f85a10a86245c4984b6d86f626145b687f69bff21845554dfd8d1e2ab26fdcaab109a017a4c2c325130937de6fb8df914ee186c5354df98c1618445344df7951629d43038a809beb0a341634df389e613f42464df186ea0cac1e34def8dfa27526f6c2031aa937ae288850b159d37a6033835b0569379e6ea89cc9bcb285c3a58a129bc72a2c2df8a809bc304040914ddf884a1b026eec25d04c2051a6edc1a10dd5376601a84f90e7e25341024dd7938e34ac4dd4dd5936e33d44da4dd389e6148a6e8ccdf136130ce3488c329b7b350c6de4dcf86f60e2c5034d438fee33d46a14dc99b922a743a58a929b9b33d462a8a169b971de43924dc9953a35d45494dc799f21d2c3544dbd943a2f4c5024d758d161aa267ac38b0fed30b654989e91532286c3448c2c98bb14043d4864d80621942324c64d0066192261fc10b01012c165828a86975726c417289b497071d143a88a8e934b2a0c2df8a789333284c4c689ea926724cc3eb87d9066227e42df89f6844709fc11782230e71264e64c87d70ea227ea4c8c3310ea226345d787d8931f1cdc4a687749293050c4a4498d82ae2cb24c5c6ef13c5262615b82b5046205ca499c9330fad261e2c887090f99))) (q (q (ReplayFast.packedGroup 6 0x83e4e18df71c5e083c4ed8b6d135226bc63288251c2228dc735c37b1ca30c947364e118af60f1468a8a710f8e15ec376870314de30cc0c28e011419083e2bd8581041e292c3e8c70f0f8d083e14385391ca238441bd8325174226a44d389af115a21d4453882506120c2c09e808f012e39ac73787d105be0f1c152823b041e018442888970d2207c2737c70f13ae39b613a82e7078d38461438e011c2226a445c89d51466373c5038e3905c60b1c0c28a3e9ca339447278e6b8f8e39a6381870f14a138be6fb8e2f137d399e1718af09c5f38bc4e04e5387160b22717ce2f1361393e3488789130639164d387f29c5f0a1c29c8e2f06f60b9c1928ba11352269c4568bcd10ea229c67782a50ab6157c185814b00760fc40478e589c5f394c72286910d2e1a647178e4e9cbf13fc22c4e2f8e3238bc2ad889d135a3152717c7030a7210c471b86e70eee09843f987a7135226b426b88ad179a251c294855f1c5e396e01c8071001a068c4da4e4f9ca61a4429c8c550ef626a44d389ab135a22b45e688c31962251c2ad855f0862396c7278a510b22108c72f4e4f8d221a6434b87011c9d396e34886990d2e1bb43878a511c9f144c21b87b51c5e1c6c04b85a49c8b393c4d489ab135a2f3465889470ab6157c2188e5b0e02144c21b843b197619bc72285c10b7a039c71b87770f7a09ac1388ace9cb7396c5198a4108461c3c3af86ba9cb7396c2c884230e1e397e00a848a9cb734545294e4f8fee1fcc727877f1c8a1c0c72bc8470f91394e1438c5f130610c44d387f30eee38dc62a877f1c8b28fc68a8a949c6f1c0c3714e2f800a2034478884b088a32ec2e085bd1cb6054c4174b6d8fee0dec51b8d1518aa29c20bdc891101a1a5c0f8413f938a192417e817b027d15761c7838d159d05ee6fb89bf138205ec2bd855d151228044f38a9f0b020a1c5b68a551c0238e450c8e37152d15762ae89b2924f0a34719455d8af615742c089b1139a0a1c5b68e011c2226a443a8689124e28fc71c8a329c230bf46f34e018f96211e17789b88abb0a1c54589df16da38020bdce2f02f6272c2ae89b28e9f0554193826f03ca1d3a2aec373050e15744c189a70fee27322aec9b10d161a3c346828706e6157472b898505ce0c9445488ab1182234c1858309078e025c134826f102622540f8455d96da394a0bdc17b13650c0604b8ac282f726c41438157060215740bd8a9f174226a4708887482f70a1c72289811136260c43a8c5f127e22a444e889f116e269c46286670cd626142af85a10b3e1fdc26d84af0222039c522808f012e0fbc72b8c1706120c8c19683df07c220bc16f82ef04ce20ec4068a1b1b2a05ec4234e4582ae1a2c72f85f71c221fdc72b8a9d1a6a261455c88a90fce228c113859f09221cf2708c68b0d1e1a3434489a9134e25545e688c30ab616842cf80971c2239122aec2870a72399c4c0889b13062544454889d134e157c3fb855c9ccf16e44e58e5f8d16397c72b898505ce0c94732c8ab1cc7234c730c275078d397e347868d02ae0a1c5d089a9134e22b45e688a70abe1fa419182a919de0c2c01d82e3012a3976407885700e9249e3458e508603055c1438539124e260444d898310e6317c4a8893f1152227444f89a7130a157c72e8a450602157672f8a9e860326140ab85a10b3e0c0467782df05c6157272fc985148a055c14385b90b8216f472f8a1b05c601c467782a700c20cb442788329cbf0bbc3e486ed1c5a1aaa72ec0f3071a1fcc2748835107621444378e5b0b4219ac04781169cb70a1c2e085bd105e0cb4154803b00c1249e49389ca9cab099c08883e2924f249c4558e549cb30184406884a9caf2a7468a8a449cab2614729c68b1372394668a89c89c9f0e2c6e78d15142d249e345868f0d1a1a244908941134e156c2af80f3124e199c26d8e4f153a3454522898506ee22a455588a3101e01042d04e4f99762cd2493c9210abe156c2e080f3134e1a343448927166a2a6452b8e3b8b2238e638487c6966b0e343f984e9166a1112493c5b912821a2c37f84371c722a7470e87e50fd229143a0832305ce09d44934e3996da0e3407988350a2621bc08b866e9c5f2a2c54489df13f22db41438e0194763454543868b1306269c62a4d159c3a17dc2fa8ab916c21f9a09fce0106e6345409f89b69c4f230c2d08e4b0b3d383e1db80368d5f1a243458a2b0f2628b209fc13f1c161abc704ca8314da181c53c46af9c1e38ec4df828706e61abc30389dd14fe055c71346af850e0dcc54489df1c5e20040ab88b71c1226044a88913115226143578a3b0a820e942058e389c27251c2ad8e0591d2199a09fc13f127738ec4de446584ea24ea09fce0514be278454189fb14da29e440085bb050e04fc5ab88c31306150c2a0859f07e6016c25884650ab6247c49f866709b2393c7098a8c9c9f1e4c5478c711c871a6442ac417000a239a232c5bb0a8212c42a1805b07e6390c47484e1128a32c470983f30eee2a343c98a8f0d321c6c71184650f6904fe14385bb124225042ad855f0cce19ac26d80e71c86260444d88731226227c2a185410b3e016c1f48463096e105c470885511fa20ec4068075093a06040a581e9027d390e2dd866709b60fc44748913114616842cf8097095e390c709c6950d22384a721c3f1151a1e4c5478c710d32) (ReplayFast.packedGroup 6 0x6d429e8bf29bff17a45fa453d97ee3b1c5368bfd0dda2da20dac9a9115a3afc2cb8dff0a5a28da0bdc9b1050e1fcc4d489a7135e255445688251da23b241c78ec102f633bc15383230fd21f9c3a0826f1d9e1bf4358853d1c3105ee1c787f3135e20947608029135222b47688ebf050e26b44a389a7114e22e40ab814b1da62fcc0da87e906460a94185830900b6039407682c902f619ac2bd8e011d9505ee2e6882f02f621d20dac157050e1fcc4d489ad128e26ac6588c65117216e42f48e13036a2fdc3a08a6d15722a3c63887b7149e06cc2c68c331c722a32769c9af104a3b044dc4ed1865a054c6774ec993621fcc4d488ad1d7e3b441c58ed31daa33bc19187e71d921bb437e8b491d953b563f9815717e63b2c5a486ed1d913b4e2cb87f304d326a44d388a7135e209413489b883731ed40dc87ba9da3165c4d887f31352269c45389af104a09a44568ebf050e3b441918cef054a0c2c0ab805b0136219442f886b022e26b44a388190b9a19ac2bd8ea89da3165c4d887f31352269c45389af104a09a44568ebf12aa1fa43f3826f1d921bf4767cbf713893b36715866a836b1bb40da8b491bea3b2e5fb8a129d9326ac6588ec78e823b163db87b504d637aa137c7410bd22b7c55c876b148228f434581570dfa1aaa134c8ad1d7e0a1c1bd8325078e33bc152830b061209a4137814b00b6026c4318865112e07c44098ec38d2e21d2760c32502260f2275fc287065e3af602e82a49bff26bc41289a7114e26a4456828706f60c941858309054a0f1c01e809b047637fa75dc10107c11cbe39384b50e5d3ae6430889303e20c3401e809a9d6f224c5554eb58ea614443da4eb382ae1ac2758c13f1d5f149c4de4ea795721f9a749cabf061504fe09f89b29d1b1a4c741c695155904fe09f89c29c0f1dec55a4abf914226ba09fc9cd1d2604fc55f89b098df17442e68830957f272c55f8ea113821fcc3bb87f706f60e341c7828705fa26f42dd8c6f1d5215ec4e28e071d06250c4a089c910ea230c390859e98df31bc2bd858d1c0e26ec4a184111bcf245c2a04c6f9c02379a55fcea1138226b44a38ea7157e3a3463785bb1d5215ec2c68eab8cce144c4dd4ea98f8e38044e289b50e0638bc4e34c6f94be28d45318e731c3a3aac38785b90f96291c2bd8c6e9d1b26bc41289a71186229c4d488ad050e0dec19282e7061633bc18483c7011e025c0a5815304d207c444c8895106e16f42cf887507e6204a55fcea913523a342bd89a7050e3a6c4d68947118626f42dd88750b4219ac34c808f012e025455f81169d1b0a1c3e38e4f1d1a2712756ca3d0e0628fa755ca5f146a1c0c1778a611c5e282a754c9a71186229c143837b064a0c244de85bb182d3a9e4d489171d4e0b7c3e5857b0b1a26f44dd85bb18b13a9e0ab89a7050e260c4d38ea70af638644de4ea78d12269c4de89c71c3238e4752c58313753a8e3f387e90bee2ae2750c60b13813a7e289877b0f693a762c387c69d371a5c4c14e99830605fc5564e978b7a143628686669d2b1afc35d823302e13a4e292813e98131d7c6048d350fc93a460c28c329d1f38044da4e8d8e06271a745ca3305de2822744c51314a530263b587e70462089c36087390e7a107c27d8c089c831274110c8fd105d083e2898e68827f37dc09f869d041e08845328a7f151228045398a9f0b7615f41438e130fee33d41bd8a19148639045a44e138afa26a44d68917179a384c43a4e87922a1502742c9470ccd3a0e3af873716db1f943f38b011cb5088611089cc8e3723144988c17061108866fb8b6d14b2276c53489f514d60a1c2dd8e831ce629c43e3857b18aa26a44d389ab135a245c43a88c3128e150c2a086970d32305c2cf85a10cd6017402d8403102a203424a871b012a1afc437882f0292045c196826f04413a0e381870f14de2924702c77f173231c25b6c69d1bee2db47398e0513fe27cc4fc89f70afa16ec74189a9134e26b448b8bcd1186251c2a185410ab6157c2cf85a10cce00ec1f48495011e118c20b805f10a6239a741c7f719ea0dec4f58b4913dd38167398df7050e38142bd8e771c723a0c2be8a871c9e2a12741ca611c9e298a702c9c11c0a270a740c4031cff052435f4e05850e39cc6fb8e051c9e2722739c75f0fca1f9c35d84cf1cb7037c2fd4e059bee0bf473e84611c0a22744d687f706f626e45a48de69c0b1a7470287c905be0a1c2ad855f086238dc373877704c21fcc4d489af115a21d441283f11cb6069c15d8b4913720dec19283c919de0a9408981330076397272dc261001604ac0a08e5b0d7a203c3af88eb0f4e135c2224e059ce638145e74e7d8b2a1f1a73dc1a70016050458c4e05850e29842dd8e051ce71fdc67a837b142a2d2451f4b6d8e1e39dc73989f313f227dc5b689f10b76156c73ccc97197539de73b8a5d0afe293273bc57d0b02291a739c70f0e0639cc5258ca914f539d659c87f29ce71c3c3818e41150a32a45264e41850e1c3c34e8e411ce6156c21d8a470b761dfc3f98e05935226b448b8875128e3812739c89d135a39c63bf87f29c831c0c5308e690b7631c44a18941122e2f3446185430a8216842cf805b012a3902107c13f041e272a737c825135d38be67a838b05c638460c28e10841f273410789b29c2331a46fa4b6d8e061c3c4fe843b13e1)) (q (ReplayFast.packedGroup 6 0x1b0479bc9490e793cd62e08f349c5319ac33380e7022e14447144cc780aa331a3a3c50f0e8e1ed279ac08f0b413cce24e85a497d305e45f44f31822e20d44374f2f833e0b52796c8a711a5363e1438d8e9e471c145cd4efd8ebe1faa6c7c32f1b1d3bee6378aaa9ca712fc4184e259556380e44981f09bfb077c39c489786661f64109830890db0e3c1c68aaa827f04fc4d94721851a394a182c99b132a228c2d0859f012e0c142728dfd10e904fe4e689b1112e04fc3908f2d13851c864e18e0305ce0b8c16f8897027e1c8479189c10b7e21b42bd87ca90db32644cf8947132a2d3c29c838d071e0dcc3e982fd10da3bec6e747219b0e32644cd8995133e228c5a789471382182c3f989bd0c16245c1c7828710ea167c2d084e50e420fcc0478efd0a8219ac33384b71c49361e2e78d869c07270c44b813f1c063cb679589c09c07380c45989a1193216fc4e04e0386f60e341c5838f050e0cc415289c10b7e182c64c899f128e26545a78efd0d6219ac41d80bf1c053cae2df860b19323ca65ee87f69e4f03b4020809a9e4b03dc3078aaa968f1a2437986ac926b0a1c1988c990fb212fc5a385db017a031c18582a5115a23122edc5db103224d2791c61119fa1f2a790cf15013603b42af4b47850e2d1a715c99f128e19aa286c5d30a19225e44b8eae90db0dec1c6838f06e60a1c19887d305fa38042c88cfd137226ec3088f21133626544cf88ad179a2d3c4a38efb0ba61754715886d02a621341548f1f00c13c86308837b071a0e3c1988c991b2e1f642e9875910623c845cc886c9e4320c43c28aaa9e3f00ec2af4e2b906238ac5554f19906a3c64428800100c13c760a982a890db21b455581170a0e19ba715c6150d622e442e98e2b0cdd3c6e38e81f09e3320d455588511d72018401e88750e460c3278bc14b15853c56020855e9cab0a1c76882a5103200f4432809a912f273409f8e55112e270a00cc28713362654456887511820c2c184813d0e4607c400c815301363c4e02d82a89e130a1c1988f0f170a26a44d388ad16e2229c75f8ed119320c2c2eb8f0910be20ba787c287066220d441d88651e1e32643ec85d70bb220bc5a3ced104262d1c4544f0f850e266c4ca88ad11823c241854897850e0cc42e78c99132a23045a7830b06121fd43fb8ba10c2e3c3c44b852d13b5225e2bd899b0b2e0cc444b8f1185c60b9c7474897848e22b41438cef1da23c240a5886510ea225c39181f09e1f173c64c8995169e1fdc30a86170fea0cc414388c10612091c185899b122e165c783883510ca026c786c05d0a853c2e02e82a89e130a1c75f82a500b6026a783c05b0a85395609f8e5513853c164b188729e071f2c780c70f0b292e063118b809dff13a42ad4ef98c462f3c5de4e5593620dec4dc837b07163bf477c82df0b9e32644cf8947132a2d3c4ce8cb1133622b41c6838b071e0dcc14383310d6226d45558e55138a055c154805b1dda21d272acb490dda1c3c38189bb138e144c3bf87bd1caa19c277cc5cf1932267c4a38995169e266c456891706f60e341c5838f050e0cc46778ebf1da20a940a5805b1df23bf62bd8e8e9df719ac3f986670222137c1ef83e3107608b4435836f016a045a77cc4090d631854358440990761024555413f827e26ca77bc68b13fd3bd63bf89fc9de71dec4ff4ef18fd21f9c3b58ade881320bc204880e9ddf232c55548119dda2604356829310213bb6347868d101d3bae308855e827f04fc4e14ee9816e20ec43581189d631dec543413f827e272a71fc145040905ee1c78e3e827f3ac40bd813e9dcf37fc55c8bf282f705ec4e64ee5948a0dd450d491b9236150a771c98112a21aaa770caf30d553b7e252873e9dbb10442a24ed98482092c0df4ecf87da260a204c4090a811ac65c8866682f726c40bd82e713720a1c35889b09c331dec4e44b35928231c2358cdff05c62fcc767815704de254455c89c90d162602137c7411bfe1bf435886ab08221a2c55c8a1719f2294c134c709169105ee0bd826917e637fc3bd8ab9139109a60bd82690c2214b44df4269936209a43bb8e1904de26a43fb837b1cca17a459a8ed914792cd63f4832319de22a448f88af15e626c413789a90fee0dec1c78741050e242451f852d146e15f42ad898108621a343718b350dda3b5620886b09da7163471c4e65957206d2137c955115a33bc191832504de1fa270cc7e7064633bc4548b4f1c3109a60ab8ed504d2055c70c86110c2e3994769875f0a5a1dec5384ed38a5a29b2732c1570292399451e8ed30d793b6e3bf8a3e9ccb1f9c19187f11cca1f9c191815302960a1c2cb8ebf054a016c13a877b0f0e0f1c46988a706160c24597c09b165e07c270cce190fed3b663af8c5514813b4e3bf8eac84d3055c76a8269071e3b4a76acbf31bfe2fdc55c853d8ef62a3a134c59704d106d63bd8a4082f726c40bd86170c2206d429e87f5156a0dcc7648ecf050e2fcc76a88a917e637fc55c852d13023b5e3458a709dab33bc19187e91daa3b1e17789b48a7b26a44d58955115a32c475f8ed119de0c8c19287e90fce09bc29e89a9115a33bc19187e71da23afc4d58cb10dfa3b1a0dac9b102ae06d47678ec89dab0f741178ade9d9705e46194ec98fea38661bd89b8836b26c40a9815702f6184430a8617135226ac4568cb11d7e) (ReplayFast.packedGroup 6 0x1a3475988ad050e0aa44ca88a3118226746588aab00ae21344658305102212ec799405792aa1bf40ab86ab0d1a1a3c75988ad050e0aa44458aab107e238c776888300ae064478c801d04e210543df846903813c761988f0f8fb21d4475cce2f1d5121a6116827e80330064198828719321f647bd85d90bae1d443a28819106620c44328aab16f226a44d38bcd10ea229c184830b03ce026c79380030ac210ec4344e9380ba15722cdc6210c3e0cc41438c991ef6166c2e485cb061620c44508aab135e2de272ac331050e3c2472a8e9316f13896198828711822d3c1858b79170a03c47874923871a0e3c41d890b0aba145402e857f0a85006e4308287003612dc2a3805b1d72026c09e830c83771ed40dd87ba8d371d443da417b82f626a44d38bcd16e2156c21b8cce82f73d2c1c587f318aa1dfc3c2869b199e016c4cd817b1245333e64c8f7b19451a6e4368331050e3c74154814b02ae328c64c899b122e21d42a383ed0d35328e2ec85d70ab930364ca88a30b3d22c645089a09023025c047806080ef01dc4d844ed9046226a137c5ed0aaa1a1c34084f309921f1c23e851e80ef0a1c09f84ed04de01dc521837b064a0b9c7b040778c0a0bf403b858b0b26204479f89be902317843f287e91a5e08d41b380d101ae16dc34184ef0a3d01de302828705fa3ee479f8c0d00ee22bc45488b111562bcc4518b4f11a62de47088a39146e333c30f8621147a2aac0ab86fd1946232c5208525146a3e4c408898100063e7404b8689093a01bc51f85a30af238e422b85b90cfa1f943b2851e9c230dec7c54ccf96860bf43028fb9181a01dc4548b4f147e1dfc7008d4480ef3cfc7c2861f0c4238447128f8700ee26144e24077850e28f40ab86fd1f4e0a9c42b8aab10da016c03b8b791c0226a46678a069c4b3e244c2852514d93846310861f1da20a1c708837b064a3e2c67788d511a623440a58875114e2d3c1848b790fea1c8c7124e11968628fc3bf8e011b9e281c7088d449f0b28e47c2837b1f162d0c4688bdb14f53cfe14386250c46186c51c837b064a0b9c7c588d511a6234445688a7169e33bc1528ed106162de43fa814b01723cfa7dcc5e10d021f943f48f9181ae302e11a836684df272c605858b0b263ee45fe89bf1f72302c2c782870c363e4417189c5137a27040ab8f9f17e62724137868b1f493e467dd8fc1115e2bcc7c84fc19f8226a44aa8f909f831dec3fa89c502ae328c6778fbf92a20bfc4b48b109f73302c2c589bf0c362fdc4e04c0b98163ee44d489551f7627147dec6fd19453ee61438b4518163ee455a877b1f773e7c4e44845908a189a7dcca131f3e1bf450b8fb78d163e946514fb5864633ba606c2df0f95302e3028c0d181513b62768e2f13713ece75385f30fd13e36340868709e6147a717c2e71f1913b609f89cb1f6613b45fe8f9f1c5e26a44aa8f9f13923e464e28ca382ae328a717cc5513912d765ae854489db3e447db8bf7135226ac4d38f910d3a0a1c7dc84ed1c5e162c5388e4f14dd38be1e28ea889db26a44d389ab1f7231945e688b91f223ecc14384ed168a15ec7178e4f138d38be5298c1d152913b61438fb50ef63eec1c582e31c5e0b246fa8a5114f601c403984ec9f77282450a870119053ee63818b6f137e0a1c38187c905be2d2445c8f911f6627243bd89bb136a0e2c1648df500e201cc4e084ed830205f474d84ed15593ede6e68fb10e062d227d9c5931c723ebc5a28fb302ae1bf47cf8fb119f226a44aa86ab0e863ed654a8e2f142d3ece5468e2f14253ec63f98c550efe2a527d7c5930fa12fd660585f317e93eb62c787ca9f3f38742f98f9e9f572edc62a4f619ec23e2a7d4c2ff0fe93e9e0ab82871da23afc153883100b63e4c7768fa595e621ca7d1ccb10f692de61c687870fe914263b48b7889db142421b849709d93e86206846a9f3f3874753835f1a653e76143805b012e20e27cdc77b0fe920a641d882900253e6634889829f2f145400f89109f2b16942cf8097011e170c5614f0b850e0cbc7854acb959620ba7c9c4130ea63aca7c8cb4106c2302a7c7c7430d513e361bd8f8b1cde1fda7b0c8d511a6234445688a7169e3b44677830b1ec20c227c5c3251cc13e262928a369f0f28d44c28a5e9f0b28e44c28a789f07160460e4f819ef63dfc41785d30eae1f5a7bfc5d5066a1f6a7bec2710f7d3dee1998f798eb21f6263ccd4f0ea231e45914f77830a37d27bac7550f6d3dce34a817f0da53dc67158c989edf10ec2354f6d905a20ca7a2cf4508d53dae33380eb0ce13da628884bd0f6910ce219855a9ecf0454063866a9ecb1a2454c4f1b827a3c6a7b1c38f071a20ec48585d70bb215747a7875904e21c0428a87ba9e27055c7898eec9e970cc445488b3169e26843f98c990fb21e142eb85d91e953d865c287f5029603c41238e0395561dec7014f5f96e222da7aec51313ad00664ca8b4f0fea0a1c4ca88c10612091c01788351132219400c4f5b8d7a1b043878426975f2ebc64c4f59975e0a927abc5cf13793d56798866a9ea714942938df69ea3149c4e04f4f84e21d643db4f4d8dda1f327a5c7590ab93d2664c8f47990e199a7a2c91f11e53d0e38187cc997b10c465e4f418a261dfc3da4b9b8e122e6a79fc77b1d722aaa79ec37b0fed3cee27885209e3b0a1c1968f1c9e73)))) (q (q (ReplayFast.packedGroup 6 0xcec6ae5019878e1f6480acb7111a509261249014a02f04dc09682a2a02b08f41e3501380762b0a808c5c50fb5403e2e28542a01b09d4805c5130f79402619b81530545401e19b82a3200b08541e341f390820cdc0f9500384222b0a800c5cf19313db6100832080233db40084fff91a62dc46594ffd84b21ce27fdc26307813fe610083b106413fde19d8381050a0b844d489af115a22e441282a3058e3fd60d98ff29e53171430d8f2919653fce19d83c69fe30a14170837f00e60b2278bc1531e2d3af619c8ebc886f188c21b855a98470b841ba8c229fdf1c2c3e64fed8d22226a7f5c25d06413fa63e587c70e220bea7f3c7510fc1380e0c28e0296bb055c5ae4fe59eb21f627f1c77b16213f860d386ea9ef30d047bc4fdf810e0c6a7eec68918bd3f6e2eb87d69fb30b245b382a49faf090c41d4fd590ea1c6a7e9c4e51fa30fac24d48c980e6157a1a2c81911920d127dbc6fd1f6d3f3e57c8df49f9b1de4348881c9f97095c13f4ec186f23b026c8c38f1b213f261e680c1078d3f1e25b84b90a813f167e283c9018602fc2a14fc5819203142a14fc384da36543db401b8c46006a7e0c27b04c93eee31688049f73181c65d4fa784021ce27cec381058d1a7e5b887d716ae260c34f85409f1704347c3c10706393e162c58b8e9ec71a34347880c9ec307640ee825305012d762088b5d054d3d2e3bf8d5c9e7f09d44bd4f3388763212790c1570dfa09d456088d5078d325e60e8c9718e13c7638484589e330e7c4024f138e2a1f32788c41308162b0a787c98113293c2e08283b89e1304a4090867901fe20123aec75d067a1f8275cc7630ec2009a754c5611d27330c36a4e8f87fe13c422f4e55887e11045564e2f86c60d940134b278fce1f941b18365164d38963f387e50d7a037c5f14e1187ee117a701c95f0da536be18d82270641367614286ef0d1231ec484818512a20cec5948abd0da60b2c1cbc2c701e60e5a668c32b08c9333e121813503dd329e18d831f04b63672651c16d0d7931e619d82e702ae2b02015c6fd0ea209d44d389ab16e232c401587be98231bf4345877b0d522e466a48b8d92a625d2015c7510fb20cf419f832b0fae2b3425c802b09b2136c26f84dd0bb620bc6a4885f12ee25d45e688c30b4a02640208564959b1f643eb833f067a12e47cb4ac192aa22b435589358f820a8a495cc1113463522137c5ed0fca1fa411a826f004e133433e868707b2248e080812084df035c06d826e91c70bb459882d500920eb404048a5875e0c62426c4b1082920463b1876105660adc06d80268c4f131401345858d1e0a2443a430582a22b0213bc68f0512260a11fc7510d121bbc3bf82770fea1fcc07b823f060a1b446788cd112be319425d895316e225dc59187d90f6a032410d882f172220ea182c77f04ee1fd411f87f30dde1a243a8858512ee25d44aa8b7116461aa43eb87d90976032410d83048b370bb416a45858efe09dc3f984e70b0a1fd411f80f70dde1a243a887b51076206c48588f10b361aa4579899d0fae12e432b85148b37139c1f484b70886184428a42778efe1bbc34487511352269c4d5895518ca2dc46588b230d52353c63c87d70fb21edc10d812d097608f40648831106e229443d82771562056a2c2c77f0dde1a243a885850fe626a44d58955196236bc35445858b0a1dfc37786890ea225dc4ba897312aa2dc45a78b230d521f5c3ec87f50436103c064823f060b20c418245858efe1bbc34487510f6a1edc28784630d5225445798b4f133a1fd43eb87d9047e0c140648217106108fe3bf86ef0ea2092411f8d4f08d325743db438d8662171448d430589ce070607b8aaa83770b2412482ca83231a44566414b8c3e2ef203bc58f1689015e30d8a6c803300644d8401b8f0a10dc653401980ee04fc02b801b0296163c2c58593066215ec4de89bf13760644312861b003106de5c6899482973c440a5417b817a176a0a5c17b06620a1c0db814b02f6070446888a91c2206ea0e0cc990b8a38920ddc17b193217642eb83310b8a0a1c72a80f101ea0c2c46288b905923a3a0dbc02b005a187c784417b86620a1c32a817b036e052e4cd8995115a23045a78b2d1da20c241858b790fea052c0788e02836f166c49a417b8c3e2e145ee89348037015c32a87f102f615ec2c7858b0b2606dc4de89bb0322333c380899b133a265448b8cb111822d3c7b18f4f0036150c3ab8e92836f15ec4de8191036e22cc4d08cce836f0e341c78331050e3afc59682a51da2052c02d8ca3199e2eb420441918c4626fa00dc331115a245c3f8838d071e06ec5c8886d1ec620ec485892b0036186c0c885150e0235747a781b71e1620c20c8c4b70a1e16142a0401b871e0e3440d893d107e0a1c19887f11ec621b448b862710ea064425b801b0a8e3b0c34c805b102506461c6838f1076242c7b185150e023d3c491401b803a006a0bdc38b06f63a3a02bc331050e015c2bd858f0b16164c0bd87f71352269c5e68b71114e32643ec8f7b06161d5c05e881910ca26f44df85c51e4105ee4de89bf02f626ea02bc33100ae1fdc4d38b711e1d015e78e8057132a2d3c3f98785050e0cc44cd88ad12aa0e341c78aab1d72055c37e87511e261aaa02bc995169e1fcc3c2877f18aa0e341c5838f1c5e0cc475487511336255437e81570d56) (q (ReplayFast.packedGroup 6 0x45d63448cdca0ef41dc4fe51738dde1b426c3cd8714ba171453b447988ea11e426a5171829205e413381d4a2df13bc2608520a2db3c14642419983320b520f9c2e1050a15f437786891fba1f0c439898322d2110421f88b312c624841ba837d06fe157c41f802f00e22bf44098899220e05443bc81f3054545ae1788321028a06a28b4c57d18be1f0c220843f117e327a8b3c10b21b545961da915ea2c719148b0c7991001457e3cd8802a2bb15f4377843b0822144c7a28c1ca2b7098c3d2515989161234264842ca2af1d0439b8b829a070ea4681515582122c5a685c3b71a15454e5368a3713b60cec3a882e71211436e1308036a187361c3eb439586760e526cec7511b39430637890c09f9b1bdc7e650638de2430a608c743182100663f780189b8f149486d47a38e32371a3d0c6ef20c517f63d080350f4517e62fc80230bf9392e78a8e4a872b0d0c1ca50c18d124302862c6fb21893c861738f20a2a31d446ae51178df6445a1c6c2870719006614c8018a15b1a2c856503585ce40d2804c2e720113e4e37e8f92925b1bcc4964e2387de388a723c3f31c8d37662808dd898871a44621514f8dea3cca610c68b184145363c487f49e371e4c375484d87d62132109c2131e3538fe12c8e3ea0c3050c830514b99b628225f6cbed006d41060279040a2930d343f45147871637d28a2c32300aa0ad28a1c5cf1a51450600381691a4d44fe19d8c8185c232026d5cdab084d44f630585bf0ccd44ee2b487c6a273100425451378c22315289ac3af05a901a600380689df71e0c77d51339a4e3534003901e9d3f1c0474f4fe586623f92898c32b1e7d2a9622c8aa4a25f0cc43ec512d87024202861c689218544ae80a8f3ea253050c0b9512786a61faa892c2030e71448e5ab8540a243065416a511f82260dfc1e4511d873e200a88dc3ff08bd446600381411a4d0b2e14282caa22f104488ac5cf217d04b6347812d0d5510a62aa85290851444e5a2807ea223319c3fd510f991a1fd2886c5cf0fad442e30885cf132e156a884c82b0025441e34486d2a20b05dc0a34eeb8afa3baa881c74b0d1630bc355832302920aca880c14102e543fe3aa882ea1fb0e0434486f3030a258436950fb8ef636d46a450f98c162f4a87bc24b155543d630d8c1ca1e710ec2b050f18fee03cc2af4997932e2482877c33f21db17643ed50eb8bae10342a0506f84da41ba874c75904e61eda873c7030f9143960378b7ca1c70f040a28320a1c3206c49e86289dff13ac77f4b81923e2d3c5c050df9352269c48b8b710a822fae3eb840317d5437619587d8a1b714c486cc06b0571435e26e84eb0f6931fe63f83c6a1ab09d41e750d38f5a0f2a868c7410f5a1fac19183c6a19f02ac18f50cd8e961aaa85fc751217d33663a28cd8a197173c64e4c218df63082864cd2b0b9e431e4ba8b711939431628984110f6a2e3435450c38b9e430620890bf8d522bcc4ce87d6a17b0b8c48450bb92a6248285cc28d1e0942de7199028902b35ec0d34297902a0a5a85ac48d1c22123a859c32b1409304e37f815718262612858c2f10f9142be1a98318a15b1d0c39250ab940a28c47488a2ca15326bc41283c6a03f0b6480f82d6a14f0024035497b86ea0a344bd8f2d9e5a0c22852c2030e79427e15b82b301b6427a851c2b3069f0d3c1a88026a1430adc15986bd0d7e036c268909f846a009a84ec70b16a9426e3eb87db0eae0cd44175099923e156a84bc2f7002942562ca9093802a1222610c7431841424626980df004d231e06680ae906b230c2cf85a10fee1394077803d0172093441a883f155621944098eed01320a4c4c1450d86aa1f9a283cab906ca1fa20cdc19b0dc90e561988341072a231c41740c18a1a199c335850701822b3a847c647211b0ea4402508b8f3e0e9c40142418fea2e140748241155534865218a2f1a422862844c6e50dc6112c0d1800c8d431a8449a406580ca019c05750878afa017483f89150a85237624e88dd10c9421629585290019420e0288c3e9fbb0a147ee5081850a0b8416350538a221734829507f822a1744335507d85aa0b6408480809d1f123c747848aa0f70134036507993e227d437a843b198a41de3bc89fea0eb0b1c0c289c6a0e7273c4fe89eb13de11944f64f7794de3ddc5115071856e0134693506f84e62b3a836c3e90ab541ae06f80d3063936761718d9ca0d3186c3f94281898612a2116c22d0501419e06880aca0cb0d8c69a50638ea22c8a830c2250409417e1ae80d90fd1417606c8122a0b7034c057505981ba01aa0e0c4dd0381415e15a82b905ee05ca82ac625070a1fea829c6110ccd414619d87e0a09f104c2058304a0971a2482490471db2412a826c56109ce157a823cb23125a411a825ce99155606fc10c88309db3060c76c86d2a0930554823c14d158541162c98e38975f2ebc5964fa78f2e3e9a821c793100541060818080a07f186c62a4b5d8dfe10445af8b5ca07b164c3e3503b8c0e156a81cc06f05b940de6588d48a06b0c941438908a06701f416e4bbd8c462ef27fecffd035140c612983e29ffb09847fe502f874602025aec15716ba1f04592502d8c36157a815c383070a2b3a814c61b0fed409e303855ea04b173c2a040e981d203ac3fb502384aa0a02810c0310101407e12f81a8a03b25743de501b84ea) (ReplayFast.packedGroup 6 0x29c4961c5cf19b148c6960849f24614b062db83130fd54afe14282c6a57b282450b8a151a56284295dc6b70016109c26184c90b6e140c18b845d0dbe051a95ccb8316e24ade55887d7146a4ad62e78a3aa567149c216842b099211cc28152b186ae009a957c3a30cf94ab62698736a38f0d3c8e352ab8212040c19052a984be0f02953c7430d163412952ca970b8a29ea1c4c023004a0dba1c3c38707122aaa3c6c1830f1a1b4a951c4c9099e1a1a8b6c69122d9233e56f835f0bd21784467839901524a8609183e0a53f1d04549836b0e6e1d0c54e51b182c246c294ec29510254a6e3c98808a5331b8c3758707034d4a5e0b18b188023045400851b7a36e0f3294ac5b921a10c0638386e4811f023c180529384be069a948c36b09114a3e3a2901aa51b3ef43a18b908aef041c1908da1044e081a03dc1a505ba01ec2bb8ddaa51722c418543618fca1fa41b08508a5131c3490b52878c6e2002941c3b700f20b7290bc79d242d466e03e919a80f740cc03d919b25060032819c3b720654a161d583ad006d4a0e22a86eaa5031a1c318851ea4ff0e6418d4b098a3e1a1a1d1c501021a2c221d0c3a3074200da93ec879106549ee6a08aa8a4f30bac6a5527786561d1493ac2751ab949ce06b8120a4e30d6c091526f8f322022936c2eb033149ae693806b24d300840b9422b845609fa933c4f108b149960b482b6a4c706941da82d4a3371e748cd5261875e202292fc25304fd404e269901307c2036401382290631404e269822f1b46009a6c1c2f907ba0f7c13e8d829f433f1c7d04e53833a0b6258fc5c50b4521de1ad8b1e8d970cec12483c70546401c0d9818f10ee0572120c3810d961a4c80940c3867623544cd89a91fe60f245588cb3043209040618e52a4bb22e443a8693193d496e39f894d1c7d496629a800c97270f1c5c982a2a4af0bc400a4d9f86aa367a92ac7150b220bc43e649238d0e248c33e5253a0fa065400640db8a121acc06d8554a4a31f9c83287e49d0f16ec2088e87231d404e19d82e1050a1fd44d489a7135e22b445c8b71104a0b1c1648cb31562401c1529017018e12fc809524f9f7a2d444c64209844e0822926cc251bd5492e0b186be99731e2465c8c32a4931d843818e370dca47540a2873ea48f05841594b7b930a1a245bd4e5f8dca397c37352458a4a26fa921c1690d8149064d489a712d621d4181c3030e4d48fe00a848683ff07fc01b51a9900246a4401523d84521f9a91dc16506c60ae291cc6eb0dca1c1422c4ddf8f3e200a2a6c54d06c60d946ef454d857248dc2a685090fd548de03382b8a46b0d2c1a48026a4671c145f6523195b61faa917c7e90fca0d5c284522d892a2b3a6efc0270a12377a915cb130e722b7411a84c70ee948a61aa8d34a44f1a2c617874b161548963ce880909fa1baa911c39905a9488621d861b1495401610d9004a43f0b94147817d1f3948760578027020a0d540fb8318995b1044656521b843e0d1282dc31f0632041482d521986320c6c0fd80a3004d485e22786e8a42b181c60e50cd8d1643320bac23102e9484e06880aea42338bc3f3920f84660ae2906c6051009482e407883105124022860c74b2181482640190db05b9481e0b68ca30d7e134484f52059422061454252038d021a14265851e88ef18cc6cd880104c60ee48bf80ff0af211dc34252018c66366c40083b3162e15e48ffc53100fd47f606f836ca3f7405486e51f98b9e33828fbc5cf01961f5c715c1130c2638aa849c709212547d61ab83550626009c56f84a30b6d315e2e285cf13ba315c4ef515585b21b9c8aa86e4a3e705b415b51f19ab21ed26d0c10d1b4147be1c0838b14862f0451751ed84c2069a7a2cf450ac117ae2f585ef004d47ae3fd8c67220d44463bf91111a9d47a61c087faa3cf1cf439b825d04093dd61398f74a3cb0bdc69351e384b608128f0c2ed0569477e2f385e91c5e3a9a283c5070fc947766ab8e24a3b7258c4d591d98efe31028ebc6111951330e0c286f90da9158e6618562a3ab13dc1fe84a881171c2c37240479062203c02c808b008d01ee03d82dca3a7058c6ee51d1801202028e7c79f101147363a289fea39717143eb51c98e0a1b928e3c0a3063d47163c489fe90ff04348d3487790fe21da8e1c1850312056a7e1c33d04e60f1a487c82f106620ec43c890f1f850b361c5828d059947062bf8cdaa37f147c33e51bd99161f5a8ddc7d717ba2f4a8dcc643006d46de0898deaa36b445c4f851b399562f7486e51b1832e07628d7c1a50dc946b64c189a70ff908466458ce08197173c670899d12de2c445868995114632c44cd8955133e1d2c34590bf0e9a1aac3da87b7081604bc108850b047637ac55588931196203c58e849b012e016479a83350cbe032a8d5c039101946a608683a70c6e00da8d3c62b006d469686e91a397ba3cf28d0c78921f9467e17782d4a33b3c74372519b8f3e00da8ccc4a708b1465e208919588761bc467851938afe306a8c8c9ed051a27aa8c7c57d0c0e199a618c2e11861463651f8a3b147a28d48c5c6890b9e1d448c4cf0f0fad461e51489d31456367450251859452055c4e94999933227428c1c2e105ce27428c0c9ef13da0cac839517f82120ee28bec0210c0545ee3a88a28a2f31bec2088583195945de4f989fd199627c28b9c68922e5))) (q (q (ReplayFast.packedGroup 6 0x11944f3536d98ae1f5c9b2899b11a625543548a29142628f489889e0a6cb315c9b2536b824a4da62998bfea6cf0a34682531393c64c4c546536592a62dc43eb8f8ea6c70d3c15c5361a6a2109c01291e6a6bf319c8a6446984ea1de43a28468a02f405c365535d9536286454b8e9113cd4d6e3ed85cf1b12298a9acca9d153e299c52b8a9921922a2a674c2e319d14d5e9aa8d09003228b45028a2b1f9a274a9aac9ed13d627fc4e7932313f942ae51590ab13a54d4e9a38a669de73bcc501535189860fe4213534f8efe28aa7bbca0d1eee276a9a6ca85150e284499289dea69728bc54f801914014d26511801913e94d1e52b857f14e94d1654e8a5714ea2a6421d86910ef233129a1cd4d05b14d063a28a2ca67f1d1454e533d946e28cc8a78a3ea6770a1c192830aa67304fc5185337806a0ee299ac3f9001946168c289eca667293c54789e11d3e2a0a8e2d1c513f94cc621d8cf0a65f0124006532d87ee1162995ca9b0f122a5a994c33b1e413f863858fe0a64f160c5355325830a06426e4ca9d1b9229d454c8a5712a22ca48a752cd95222a6c34592cca22f2a4c5338a9d14ae2a7c545868b222d04960928ae2a6470a347e65321a58e4b3411f92b29f1f2a447c78a9aa63f2e0c3ec531d903e43726e4cdc9153d4c6e23e84c9085d0db6011802506d911ce23983f708554c6651e833b13f504962938124a5f7281c5028a1713a20cac13a87790e8a3572960c2751479315e5c192fb1521049662b800b024a4b0435b8aff262e00dc054810d0b6e33cc2518203084e1ce438287a8a62f097c988c1fd028d4b060928c5700160dcc20186ed085a0dac2158025214a11cc960810d006e2e5c0fe83b107561c2438a9311224e4412988c605258e4c4498a87f7135225543548b8325f71d0c54d52c1a14a0dcc37692c10b6e02a418b8037172e098c1cd83b10756051c6ed81490e2a4c44967d2c7262a1ab4967895115364bec54b531593c22a345478a13229a319c74852cf847e4b3a989ca95182228fa988c9e9153e2a6454e8a1b1b9206144a88b2903214c265318a0b146a297c53091a113b1049662b93090e1e0492987c7f70fea1dfc959530584c6096c39c412598ae4c2423e847308fe002c201842d06d64c1c0119305004a00dc1318737024a1c540bb8b8f172a0eea986c9e9153e2a4c54c8a31153a291413a8779065645425a3c6ad12a22bcc5a7899d1f622a7c5338a9d23f22a2a092c007015a16dc01b82631a160e9c316863d1bb604943f28b470e2a05da5a3c1490dda05849638b47145e2a4454d874326192d1e49d92c717064b145a3930d136d2d1e5478a5f151a1de45a3530d9a0a4c2e14689b4a613002c21584270d6e130c982d305260f043408285b6a60b00dc5cb825b028d4c0e981813f145d4c0e09f8a31260328a411f8a2aa5ff1bb4388813f143e28c45118a2b145a289c21d91db18854bf64fe89f513f2280c8ed92eea5f72d3c8a64c3594ea2a6461a8a5698af149c62b4bbf850e2efa97cd14f12ba34aa977c9fd13ea27fc8a789f098af002c97786b718ae127c7ad52f38d221b4a978ca630d222982902d20513bd315e97786b718ae00d4019800b000e4bc41e183bf1eb60bbc01180ad0b6e18ac3f2871125e60acc97bc13f136d4b6e96d8a74a5eb0ba415952f3a2820e22978d2ef0d6e315c019800b000e4bb405680231eb54bbe62b80350066002c003842d06d610ac011847f015a4bb41e18b45077d47de8fb8a5ea5db19042db52eb93521fda974ca8f14da2a3452792e78876310a972ca8f0f122a3262bc52718ad491e17b9246a5bb4b7452a52e385ee0aca970c18523d54b6654f8a730c222a22918d23114d94ace542861114dd40de4f48a931532280c6ce8a1a98af315c005837308061bb481b870f0d6e1c0c21392b30986181431d862b214a4b643f58311028e05e44e389cd0efe1fec4d48c6518661b5c52992df887629c296cc6050e1e1c0c96c52dd953e29cc54d8a89152e476c8a752db9516295c5338a990b9e325a96cc9cb12760dcc96289cd0fee26a496bcbcd25a34b442ad52d59bae2722968c9c7253f10ec4dd503798ae002c1b984030dda10b41b5842b004a1324852847f08e61c2438a85fd2576181431d862b258e40dc9668d7f224e1fac0bb83230622051c0bc929f25a24b4e5478cb915194b4688892cf947e278c6088a94a53f27a4549929f14063c8452252cd953e29cc54d8a9115121d0c35492cb976e44da81bd2c70c0a40da963ccf9151e1a4454652b99516299c2be8a74a06f2e0c1b9903725724b1c3fb89a912aa31943548a8f151a27847488a12a5730dcc1cc92b9172a27f450192c9847e27ea95cd2b9134e40dc7d892c794ea2a2c8a18a66a57742942fe8502a56714b435b8c570016109c95d84c3214a16dc2fe83170dba051a957cbb70d5148c63088a82a3ef173c5415037922624645a78af30fee372262bc03500160ebc3208c570e1e1adc3818711035a149c0a38427062e130c2db4c578a4e002c3209231073e0ebc01a803308061bb4216836b0856008c26490a50b6e4acc23f87090e2a14b418b92af035a04940a38149139624ec5c18777258a26f45a3d1f7168e150466c89191482279481b8a8e968f173c62b8a83147635245c68b46a3ef28fc5428a9523ee2a32962ca6b14b2) (ReplayFast.packedGroup 6 0x513c0a4817302861cf4963930d26ba4b3c9b68dcf28314f4e056842b0e121c5423f931b16a604949e9847f171d4f4e5ff836b085a0094011836d0506513c0b981430282001c39e93e127a617f43158265006d518e5498a31153e2a6450d86890ea24d9a056c527015a1c3c60287e4a8c323dc632934d25be310c6198c6511ee3dbc95081850876276aa2fca31153227a45228465143551766498c9ca8b734245178a9713ce280450c93b9030a1dfc55a82e318d551664db9457803226caa2ac3811a7102b629380aca8a7273c63989eaa6af290450b8a9508ca279297fca31153227a45228cd1143502b638787030d6e2d4c0928f5b180a02b426480230e1e4d4460286b726ae4bfc35b82f5056e4f0629a806aa6af008c1b6944f25ff1c0c2fe870f0e221bb4296853525fe11749ce935727824f4c9f09450a7831f14a0593c0a6af4d5ca0d5451a106500aa27c53521b12d4ea278b530e061c24293842aa89f149c3f287e7099e2ffc56f944984623d6a8c3d18713d950f654689e3147e26144fe537793c228f46688a1296a7149c5a952a194a64c944eb527d947e0dd450a4b53824a3eec20186ed24fa10b4215836b0046009423f87150a5a2d4c5c7880510060e243218fcb25412d4e7dd8b53287a4ddc5149185144e28ac5108a230d1251129bbd44914be29949bb8a60a8935124a278a91152e279c5398a010d12055ca22544fa866266c48b8d2914da4ddc537543d96a63eec0128535287a05240b9814302821cf4963936512be166c9a6936d152229cc53294458afa33b25a9cfbb283251145a98a5f14ca2984a26c9d9146a27cca25c75120692d4e9ef94490b9e2a444f38a4314021a240ab8b53130951265448a8313be27e451d82e7132151167dd9419004a14d4a1e814902e6050c39e92c7288a297c5328a5d146a1ab4195881f26b551169638c5727be51142e789e714862a6c7c782750ef2254ca23c9750f6d51165448a8313be28ec582832b264f09d48a8527d824a1adc38788051006190c32093ef24fa1e925acce77143e28bc5138a2b14422d645114e779cee29249938a58a8874f7c5305441a7da29ca9bdd37b14854f7e9ef8a96a87f270c2e789caa87b008c86c836d05ea349a8d1d1a3111950ee2ac8540a87322345ee8caaa86f116c2bc54358efe32aa691c1851a4550ce3ed937913da32cc50e4caf952e29cc5448caf14a94fee9bc93fb13d950c63ed87d70e8a3492a17ce6f195550b679e8edb0fe54ede65589eea6bb4d7463393b6a83728c454e8a9913d2286c14681850d22506c43953b1950a289c9d88a3aa857287c1bd8a32a8532a6c543902514c54ebe3fb93af0f12505aa13c7450f6d50966e68c551459508e29a9402a8433244513541f945a00644ff541d809e0032772cee51461506e4b18c34a83328bc51385cf1441505e515837b147d503e085940ea82b0e0450e541394622a7c522933f21b950466208a26a81f040c2db540b8c5e502c2db540da7b21fcaa05c0fb0d0550263088a22a6c30bac1594d8f9b1e176a056d351084e4d8439b873d27ba008c00380ad00661ea296fca9514a63a2496f846aa80f3b045555405950a2f145265403806e4fd400653c990124f242db42198f7a08643da5401947e43544f14245861a0c2c12281f096b3144c21d902516b211aa9ffca2327da32629fec9f3204a27e29fdc33b14393dbe5048a11141a144c7b74da781a2369a9fcca23141a28dc1ba8f76a7ef282460e8a149edf28247b78a14a7eb067c16e53f394c2296452e8f83148d4fc6543819115094fbe6ee8ae2a7db29ac2e78a58a4fb4d449ee803682b749f40ad53e3a7c6282a9f5c7b725834b044f053e9806e376c00653e783164f960388e54a7c70dd451a53e18c5e4f4a9efc5cf150902b605681ff0a0216da9e5ca5f279629929eec73704ba1cf29edca29156a284a9ecc77f1ecb28ac67a8a1499372a4c7b28c9a82bf057c0a353d780621ea2053c0a700194f563a8912ea7a716dc33f80fb01594f460b582b2a79f08fc50953cd84f60f729e5c23f14c14f2627d8cf2a34f18bc8d353c7943a0e0450253c583fe1ce20fcc1f90e7946466338caa9a1334248c853c394e22a1c9d78ba0a7830b54006819f006d4efe1c58a0aa77b055c4e853bb887e156a9dcca2f0716286223ec47f08fa19f29dbca2f152e2a6c50c8789156937965098a171bca35d29daca2906f628f29d9ca2f06f6290a9d8c78919554ebe516837b14814eb60ab8a00a75717945ff53a986ea28f29d3d3750fb6338469253a3a7464e963bf877b15294e8e3fa89ab19621ef2674cce914054e866388a32a73f0bd415a539d8c56140a674ca9914ae286c53a8a9d13d21a4421d8779050a33a29cdc1fb0e79326e5498c9b153d3b5e76b8a6ca7334c140fd93978e721cf425287a8a72b1d1450b53938ef2406a9c8d34914e94e3e2f18026a71b29245358a71219229ba9a0d38726821f5a092c53302494e2e5108a67003227ca9c4c2ed22654e1e64c9385993a27fa9c1c0dd01be0ae2092c52702494dc60199370a7032a6c52a8a73229e2a5a9b5c263100104969b586b7024a133c7ad537f87ae1a129bec61123794dee192936ea6f30cc419589eea6ef1a2485f53759452223451e536b8a4e4daa9b9c16500194dc601a83c2a6df28bc50c8a43152e)) (q (ReplayFast.packedGroup 6 0x4ccaa5fca5720162a2aa25d44b152502b605684cf0a4e52fc299842ca997184452c54c98066531e07e9202a98b373c77252f393b629bc5388a0d030a4bcaa61c5ad1b5d530652e8513148d52fe35b8527015a133c2998f5aa97b277c5438fcd142152ee64e89c8a9730d3c86c54b78fae1d14a5954b593b2061450554b393fe32cc52054b1a5e61b5c21d8a52a95f22b489f54ad8d122f12a55c61114e110be3818709085d52a6113873ca94f2a644f48a9d148a286c5189325294b2be469154a3a46a0c72a50c9d914c6297c51a928d13e5158e641843b0ac5527e50f8a271442325c51553d3a7a64ce2a4eca1f13ae29445048d231465526e12e82590dd552660898aaaa92f251c65d40ad8a6602b2a4acd4913cd524e9ad8d89150d514662b9450a9134b1ca44549185ea0acaa47c5010f4d4cf699e8a40a91b28442e78a0aa8a32a6c52a8a6515225144544548b868e0bd4a41548992aa319435492e8a90f315c4d489a712aa2dc4a42948715215216a428d7513fd521e54789fb28de28f2a42cd751d662792a41c31904a20f72a40c9bf28ff15fc4dd547d8b9e22329d4d3a914514ebe9d787f2a8d71d0ca28c68b0ef643129fec9f302ae27629a2cc5514822f4c50b531ba6a64d12966ca6d15264ba48ed8a82a5770c5439e4de5942e0e045204d7781520c8223fcc550ef635da23ec4fd0a021baa239d311034200da092c1f7028d02b605685270a6a51441b5944f0fca0492141c2851f7a2742092c52d0a4e51e4a359451258e10b4012828308561c540bb847f004611cc1b5931b0a6a02b409284030dda315c006847d259a379418d80a92575379619183710fb22d144cd893b12aa245c43a8de5050a4ff223ed46b0a6a51442939479085600342fe847306d64c6c056812523de4e7401b81fd064216cc23e546b8a4e51442158715085a0094a3c8283024a05dc29a947d001951462938535015a1c3c9a8944f0fca149c35b8f5b099214b4a3c870f08ba4d4438880ad0506049420186ed24b251fca28546193d2286ca2ac2851f9951462fe852d0a4e514473b935925ba4b149d2946d28ce51aca2a80a906360c841919460a8cf294c8eb8a86a8ab4aec19185270a5a39dc96e946d26b24e94a3594550b660c84a30c1df16155156a2a94611336362295dc31b1af616cc95d9310a8a347bc9ce931128a205e46bd832313662724a338285290221d44cd8d891395520634889c6a8ff1adca3e4b0b8e8a2c2c6c4546ba5e21a44a358a96a8fb2014401864128f737743d254798e061c2421553ada75a279aa3bc2851f6d51d67bc8acea8e728fc1c08a14a58b4b145395471947e51be19d8d88a8ab16dc95d80a928a1435652090d513c9511e10183208507149c1415315942628f41c0931485070a0c5ff870f18090a0e141847f08561adc29a91b98f8a349a5a3c03703264c42141c0ad024a2d1c29a912708061bb48dc842d08564c6c2398023004a1c543848283001a4294a2a8323068e4c4e9638c5726261aa45798953133a25d4a2389e7152e2a6c52187791a91515618c814321b1511e61787e126cb270c2e78a62a6274b1c62b8a8d1522278451e8a8f23ee1de413a9365288d0a0e29a91271f7647bc00690a5258e17f49ce803703fa0c64191834728ca0a0c9d2931304ca05e40cf86d3261a257c5b8931ea8a300dc0cf9310a79316cc19051a194de276c51b8a712342283296fca6113b228d453191a1141547be054862f0b6d46e60568125168e14d489384030dda1a7435b87030e221c3c7ad8bc10046132486c832328a246e4a278b950a5a39dc96e92c525ba4d649d291ef240a31045ee935aa373449c201852d28aa2b8c8dc814725be51ba8dcc31503fa4f2497691b8a8df06b40a28ddd064216cc40452df96fa0bb42cd806f056e05e402a92dea8db298454a946ba7be336296fce7725be2a5c5398a5528d62a2296fce77258a4b7c5308a5d148e51ae289946988763d1296fc5451226246459488f927e2173c66c92dea8ab14d4a2754518a6a449ca27852d08ba3eec2fe939d06462f0429a867d0c5e51448f7817926222b8a8f7c6ed28ca4e94a2a946728d21fd48f783811b123ab44cd8c65032151a64d489a718ca2dc46c49380a8cf285450c819119263622a2aca4114a62a545388a1708765152a32ca9f153227a45228a9d267e518e3bc9274a6234c4401b544fa14a003299ac73727ba1ea25a3c4c306d60d3c35b831906364d8c0558aa103ee4cd2056c0ad168e4eac3f2544ba76a4c529e9c13f283e28a44e989ed143a1dec946536d86461f62990d40f0101193601a864ca61b2a5c54889e714862864980c77f21f94bfe11f8a28a59f4bfc54f4b478a4e2d1a855c01913f506960d282d496a727a4501944b14892d1e0568b5308561c543848b4726062d1c056842b0e121c5423f8b5308061bb48558b4528c64456a2d9457230d42ae056842b08fe10b4011931b17fe248a5a3c0ad08561c2438a847f085a2d4c09286ed27a6100c012836b259e4c3417a911521560acc0a48173028614b439e92cd26024b1c9ae9321168d4d76509838b262942ae191936d18ae4d749d287d9133626544aa8c65169e379455a90aaa6db0bd49ee873d0a6a4184693511595262a7c54c8a6715161a2488a530d85ea166c8809132a59f0094011836d172a) (ReplayFast.packedGroup 6 0x28d43a895eba4ea1ddc40492ad076e342c252958b0046314aaf4c68914ce2a2c95c87510b9e56bc3eb828d1336286c4aa891705da579e3d085432bcb052402a82b6866b577c38a833525fd577e73b823f149e297c54191f72462325c53655db951e2a0c8fb8a6d1b03360489b4335866a08fcaed4335878a577c11f8a5f150647dc9188a6d14261dfc2be8cf5237a209c4d489ad0eb20cd45e689472ac1577e17a95deabc70bb4aefc5350a66577c89955e18afe26f25d9c411056a0acc02a81491765577e83e95dd82820032aedd1f7147a48c48d155d994665394a9791a2abaf10ec5e84cc393be29ac508843b198557565e295d3a206257aa08ca23178a258c4d59410818f2d5c06355d193361f62ae7c58b137d3aa6754817905a94efe9df8a20818f15040638544a173275c5298a1f141242e474851c5a38a280aae6ca530f12295a972d2e51525572e531878914cd572601980230bbe127c62955c591723194ae255c788224cc2ae2cbc52939570e146868910e61f0c68289630826102c36886d3119a11040c58afd008e2aaa2eec7690bce1f92063c0c70bb957062089366aacb567cab24cc3851a3c1466155bf850e45b2adec2871ca220943e155bb8e66051aadccc650dad56de01d832b0fb62654143805d13021a54409880f10c620cc42b809b0eb24a2c03a415f832a057c104923c83f32b7c2d5876703f156d6136818b078e441c59488d0ab67150caafc05d2abd56c64b489729fb301c402d8fd8a55b16ac956898eab5f173c8c4528b851a0cac86e8375251556b6136878322a156ae4e98c5b143956a627d84aaab4f2a545208a171a462792833c5e11002567c29a8b65100a419c8ad84fb0b6d56963bc8a6eab47150c510533780664cda597c7e515721cc42db80d10fd108ee1e383c90476039459755a193f61a244fe559f806600c43d2559b9d721cc42f1959aab3b1d5c5614db38f3236caacdc09f0b6d4d069c0959526810c0e4b58b710eee53d4571959b2832510cabf8d890d223e643a28302ab371f5c3a086c102d24d02accc7411d721cc43eb809f0b7216daacbc6930d2a203c72a8f250ab55656a7494412886453cabf559382d200326e5c6911b9556466499106ab1f2014ac6c2631c1d562e252898eab131104ac3c43f15f956169ba95838ea21f5a956c4a3255942f601184d318a53f4e53093df2a5537f639c90610d81086e4a98b7112d6086a670c28d066242f23d1c32b16e2229c86e83090e8237f2396c28d1305086e67087a3185e1d2c86684bb0646032410d8319105e077c47e87271fa61cb2abed57d149d5606309907eaaff4d9454d557d951a3074536557baa6e27c2abcca6114b252b45235577876a200aabaca3d21ba28a2ab9d3a7283247dc9b2874b21ba28d48fc8a3aaae3278451e8d23142555be31685e3023e1a0aab6c3b11bda0032ab5d3790fb155a60fd8738aacf18f440055658752190c403556394e6510451b888d144508f64b18cb10f06441c11e87b6aac338a42af4f6b8f061eac7b58aaa958f07ecaaa8ac70019557e02d904e9c3f387c22155598d125562aaecab90bd2556e56e87e8aab32c8c82786a8aaaf18444e1555583f6433aa04cadf04fa0f72722ce3d1c894f46296925285e70bcc1ae93d115bd4ec6a0493b0aaa7015490851dfa3be141aaa8c39d073600daaa7c29d130524de1b987f48bbb007c49b85dca4a714cc29a9252aa9b080c0a3554b9d7a2b3aa1aca43286a28baaa4c0d501ae0ad2aa3c9b7137222344e555458bbe147433e5543847e2992aa0c23f14e554fe0b981432a490fd621f83f4aa7b1ab45a88c809d77043475d553b850a1a247828e90aa73096c18d5537850e2602629cc530b6d54d691a839b07c154ce4488cceaa63289c14389f8aa5f29243088a4caa5b48d490c552b9456223451f5529943e2234519552789464292a92d1c709461cf28e3d1c7004d548e2d5939aaa4338bc3f4551fa14a35b42519234aa3b1e3c22086d0aa37004c0e25519869e4862958c4db0da1367e90c8d9f2561545e71787ea8abb0cd42ae551583061e4488354d9804e047ca6c55138bbe1352894c4a309a943b61a190ec844b0894894551188261d6c354550f822a19c27e8c4e31fa108861108fd0aa1b18444ef510392a62dc4881550b81f654260668120aa0f055c866550593c231cc50954d780de0b62920c9a72482535a77ed50502de2b7c77e550584621d7c0b48e2f0946479a744ca871d121ed29dbd3b713d9540e146933b186203b40208af6aa0300cc3178cfaa9ff25bc4d554fd8bb2175c41742ff96e225ac17f8d88a4eb0cac93a48118d6a2042a7dc77f142953e634986d0a72f435c273897718ca310a0cfcffd29f2067c9cb54f9828a3ff2a7bc331050e0c22397c1e5105d0bfe199833505fe1cbc2ae54f58d6602b2a79c331104d53c613a8f4aa9df48d493f4fa38a263e8aa76c5b70e6a0c7aa75c7f70fe61dfca3954e9a9ca2952a73cd851965539652385cf1499538e1aa8adea9c30614748828515f23e72a6fd12702de2b7aa6ed0a50406051c252873904c21ea2a6dcbdf0fe953669c78482a9af2dc46c454d5869235ec09244838d06120c3404603a0d6180a9c7c5df271d534e1a087daa2fb00948be54d186360c7c12d8206a99f08c41b854cd933626744aa8cb1290a))))) (q (q (q (ReplayFast.packedGroup 6 0xbb40238a7526a6295c54e843b2bde453a023d3a5008e287c5248a530d221d1492087f5177a0dcc17f859b12be3b2a023c563274a0bb402386550aba288c538869124820e3e3f987f516f24e5c1c788448abb0bb421d855d145a2884348857f22da3aa41b98ccc8abb10ecaca806f1f52298c2bf855c9f531a448a7895f12c62dc44b589ab1b123ea4393455d94c6006c2b08921124a2f345ab8b7111f226a47d08f7b0fb215743fa559585da5652023d3a50e821d643a287570d8228b44f28a6314e205a421d857f0036407c0378561124a24a45e6896313523dcc5e287f50f821a4c023886cabdf259444e856100de56568a0901e8ac74d6473b93a528ce1d14879806f29ca1a449d28563282143ce5988b7d02f20dcc9af81908ac71d149d28e770ac6327477d899b0a262f348798a6a8ac71a449d28e77288256542b1895f12c6188c17f89ab2299519ea338a70a84314b44e580e728422734a5294f527663ae43b1938f0e8226dc3bf86ed236657bc69d85050d06047c4dc55ef940e2b8caf4c2f52281508607389cd0e1e1dfc73b94f50dda4ecc3a094e52bd2508451155e98e821dfc8d995e8a9cb54bca7291bcabd3529440882f5146e373caeb8a3aabab05a457155c78716575aa52d4f505da20449d9c5350a66564c36040e78a5a039a972d32f131132be533827d8822295a073c6ed0b2e039c32a827d145e2a445328a730d1232bc4008777018e295438a859313ce2e3c5ca8a43143247c6a528c72995f2a4432a86ed0b2e2a7c3bf80c714aa1c542c989e7195e315c54d8b8f14864ecc87d40c7882215fca56933112be1d543a980c6995f2a7c3bf8a910e2e279c5928a43286a4c344d58cb11a921d043ae427d81ce1bb48f8876d258e02b413e8e03195e297c5478a6d15264b94ae38715149e4ba42bf843b12be006c8b682ff1999571e376871726ba48fe2c98b9484fb3eec400959f22b62c5cae484f509f648fc17b87cb24a64cdc43b956f004e314c13e867b07c948fe38b8593247d32be8f886ed195e1c5411f8dc994ce295c2088dc8a3e347c44e25563979a319492e856105821b5a7ebc77f145228f49da832b236632aca1c8ccd0eb21d5c4d489a70bb23194453882f0dae3f5c18451f181ce1bb48f887152ac63eec40087770f361e647078d0f0772038c3a895a322a2288cae38a1ea2a31d44aea8a49141228ccae1832b04e64542aeac751199610445799331133a437451b55a38ea2288451a9579192643720e9c751047e299c52b81d314893aa65be806f1d51558e70191f10e2a1bb4ab186890ea208fc5338a572b82286aab1c2f724a547c607386ed0e2e164c6578fbb171e2e5440087770f360ee407f84830d0a16e428291f0a5ff257463951f18ea23bee8f887d69dbf276493a8a34995f039c38b8b25195d380e97f8a30995f578c11f92ce964b164c5c7475d833e2cc42cd8109260a0efa10eca8914e615f43448a55082210ec289915d195e339c307861311ea23cc4a98b29164a1aa4a56821d1df5039e07389ca866b050489940e78dda1d7462b8335145a288c5108a29144e50643bc80cb0afa1f5c309899b133e2f344a3855f01ce19aa19ac75d1c061c5419a8a4f14be2a3c8648a82866b380c38a8e7705ee0cd46d9875d18ae4b1c3768edf17e220043bb95a3263a558c54395d51499558e83195632b5d568e5318a472baa2962701c3351b661d7462b92c70dda380c52f8a8f13c22a0c3bc95af24ea0a3451e8bf11425380e19a8db30eba315c96386ed1c0655cc4cd899d133e26844aa88b918ca251c41295a3231a57c4ad3823d065654443bc83cb25e5568e17695a32ba657bc4ed8a71146e569493a55d393be28ec5829274ab47298c4ec8a350ef249d2701cc57258e0bd45f888010eee380cad18a872ba64d32ad1d30b2b5d380e53189d91416440c701475d866a1bb43ae87152b46288450f8a2908222d62ad1cdb3138a39dc17b95ed1dbf3b7c98e5563851a282298eca6b149229647f3c75120c53b7e00787512bde293451d81d3a63a332a007ca5d148e28d42898751087643744cd899d12aa23dc6328cb10f4211b45d38c370292003c0e94db3abd22a4a3aec3350dda36cc51189d3144228c4514917b144e50642be8edf140a57b450e827505ca1d744aa87a1029a558a3aec2e504ea23544bb899b184a352466f8fe70eba1e0c19f8deaaac715f434487d7217e56bc4cd899d1342102c1488bcd18ca08f4412880f167a30945554edf9452274c1768bf10a6a14cc50e800d1dbe255448b87a12bca568a76fc977133635247f38777064620241598d0b02863b7a6d9c3352ac62a4c52f89e1150647dc536857d1b66284caf68cd1147936ce1768bf10a6a14cc9ba800d1336245c2a18055056e0ad40a0816506da166c3ba8db31a15558e19a86ed0d1257a4ab195ed2be21d448c6832b21ba56b44cd899f1342255445c8947104a54441e593f913b60b9450643cb8d122554354840b10ea0a3414a829313a22844823880f04ea15f483f81151e4a0f2a8c6d18d051a281aaf8c9d91416334451a55ed900a2004af5c3a707522b42ab1c3352bd21bb41768bf12bd6276cab18a370ea2266c93a89550eee1e8440481491a160acc1b6958aabd757b43a895ef13be57ac51d55ef8b9e15f4ac1899b12aa245caf355ed93b2) (q (ReplayFast.packedGroup 6 0x276c97c89e498630a1c3768c3116b228cc52986912b7930c651b928f14e12d663768845887645b44e443039ad23b7a075c9ed139e27fc93b89ee8123011c007870f22a614b438886ed108a34240758a5514e6280421d80912bda4dd2075c00f0e1e454c2968845008e342473b87110dda0c0c8c095ed01d6333451189d3140a287c5138b5928322874a4f82e3030a103420282750676246c02d805d116a0dcc1be8f251012203c90587771656233245ac8b5210103ae2968e770b2e57b47d48ccd0b9e32644cd899f1172251ca4e8c710a2619c40758c311372348c4da4c319932266c45c891713a2275443a854321d6418c6185181abda46029bad16d153521164e5800f0e1e1c448a9852d17e21bb44228cc322a54d0609f89eca06b40d44f694571405454e0239153001d4be63488b66a2a726cc3889035936e348600c89cc96cf3c145e24b539e1e1f62207c3752a05003e293800e880f26a4182cbcd1f05087611f89cc801f14b40074091a6f628ba007c047001e34245a9821d0e2a02445178a9113ce286450082e3030a0c14af68a431a422d9c4c243059f6e2a6a048c7151a1202444f08a131f9a2a3caf68eca81231c548c38d090dda1d44182880510020dcc3bb91530ea21a2438a86ed081e101c68288751302260c2c99545118a266c4a8895f29b21e84106945306622efc63d87df13a21764ae18091209d103e4fa89db19c22832203c98312be1b4cad79204860b28844f989d919c2282a10ecb530dda165c1828a9114ca2954539821d0caa31340634305938a003c5a980470dda40d43a883051446288450f8411189a4cc2182c68925f24de43a88d0913e628d45058a4715660b84945899b1a0a2b047f2803d0172101c2078304a06b2d4c40087770ea240d451188af144140d6376804716a620043bb8751100a0ea41d3800f1a1240d468784fb09ea55bc62985b9263a338c4fa8a49066230f661e8cca99c71a248c9887519c627c298ec9f32af20cc44af8b710fbd40d634495ed10ea260c4cd895f2681003e5a980470dda165c5f8852d001e19547dd8373100231e438a931d145e2a444f38a011486563c81a879918ad4c763bb86ed22a628a44f08a3d24ea2e0c8b0958ea2a71d448a989d3143a4ca44f65153a6f21d44344956b1aba266c4aa8c6510ea1e8436982870366273a63cc77729620edc1da8c791452293c4fd8a6d08760a1c8b68ad1151d31e63bb95a30ea24be451188afa32e287a007c6ed001e118438a8c79145e2a4453289e7151229cc50093ad14861a242be8287130a0b9c13a8325115e22a45c9882112c6247c1bc8377038a2cf44144c798e2a31e452f8a2913c227ec5418a6d23ee28f49ba9379050e15f4173899b134221d448d8bcd104a016c7288ec106ee565a63cc7150dda4c743a891532832274c50e89ed18f2266c82851538ea21a2438a86ed2ad6266c4ce899f12aa251c3d086a92a22102c8a9823d26ed454e4fa828722a54dde6328689179a21d4a988295050e0a4c2be89cf13de203c59e90492b022aaa98ed44d1441003e376871705e24ddc73b800f14be28a452789fb150629b48fb8a3d26ea10ec1438c971336184c48b88f7179a21d42a18fa10ac2418e34995b6801f39dc98e800f0ea24be45139063143d4be63a886892ad6266c4ca8955199655ea007c00f14412d4e9ed8b530e2a4be29edd41116a54be602386ed0b2e14b497c86552842342437693599c064d6452f8a4f14262a4c5369595071615fc21d8a1327b626a400d9562a6b31a2411f875114ce341c52b4fd79c06074c52f8a4f152629b42bf843b1952006c3128fd6a5f34d649bb94e92bbe47dc5338fe715152d4e02386ed16a644545178a9113ce286450095c50d12061471e895f220d44567019115152627a450d8a0305c626425a9c04716a61c5c97c859316892d4e9a58e0321562d4c5494dc99b922a4aa0dd41b1521494e1789252a15708fc85555c58efe2a7aacac77f15254f5e01993d6a9632a445328a55018e29caa10ca9114ca506e52a8a9f14e61dfc063541185e24f428bbd17713f54e362698774a6b34d649bbca91043a29929acd5df14ce2a4c981ca57238229d297cd303008f149c023524198ca571497950b9900a200499b915aa03b567c4044ecba6ee28a2707d3db152536c69d287791539330e402880101cf45943cc8e0e808f272c02380e729ea330c765852d06063eec400915b2b3e13d427d93372b9255bc17a8b8f10ee009c629816f0cf636c436043038e1e1bb438888010eee0e3c9c6830312be25d4a5892bd030a4a848a789e4871f298c1c78a469d97330c02380e729ea3b2c7dd88010f361e642998d0f0772566c36085352b253b2e296804701ce330c400877729ea1c4438786ed2bda33347658a23144e274c5028a1f143a10ec0c2851304ea407436b4ecb9f523b2c4eb8a0919a228ca7d4c9df1422334451d4ecb8a26173c77d8ea98e824eca666d5f11441330e0738b7985da4504571484593921de43a28845143e275c93a8a32908b1d141c790c92ba6289a1c7ca5d25f22962023c52d1396508407387110e1e53d43768597008e0bfca0d838f14a61a4485c438f936e4e9432a855d108a29c49798c67071d21167d489c88abb1d144e442ffa6b239dc9d294670d221d14a72941119863ea48648a58808f) (ReplayFast.packedGroup 6 0x33144af860f16ae1022965c46504ea284c0ab8b92a417010c00788010e2e20141db8b17002a330c8ad84fb09ea3dbc29993ab241649de3e28486a417010c40082f3230a330c3bb920b1452274c4f68a1d251a28b2905c04310021ddc1799185198614d4963852d0dda482c4e3524d94da27d451b89db251a29c2905d07d02f2482c369895f1c7a49064fd874313fd482e83e81790da6257c63289771c7a476e4fd89cf1a9227ba8c2c7170086003c402880117e6301c6ff8ee70752456c27d84f51ede2b7c3f1822f230a1f1400a9369090d461609183e4a3030bec8a9c5950f950bce021800f100a20048ef915b09f63dbc2f38f451c5e454c17993612171454e007804323be2004402915b09f63dbc7a2892b271242e27b7c8050fca0ef46164f458bce2b7c717890f84661f9a021c00f0086243c2f08b650bba1f943af850916f3034406b8cfb0b6e13bc341490f801e010c29684e997ee1c4438786ed09d2216667693391cee1dfc09f8a2313a6287c5138a1d087618442898275213225cc3de44e98e1e39dc5fb871129ea1bb45bc84e9294e2164a3989e3150a28fc1078275274521669d294670d2249044d493451a8a4ec2274c75f2765120e77885dd1c5d010e00784e9008617845b287e5046a1a8469783670ee2034406b85b70d061294241851e8d432d942f08dff16c22c04266940b18a5010e296804285830f949b880ff172d010e7a284e91a12003c376804303621c5473b82c11456298454c8a8d142a27f45428a6f14a20e2c5f29153003626a44d589af147e255448b88ad117221d46588825064a0b8470b8fc5200e3fc4350890e858339dc1608a29149e2a4c5418a6d2b8e284a160cf6f0581010e7a284e9001e21646768cad1dce010a7a2d4111e89454e5f98ee70e824b1c9d290c4a1a332ac815ce3d134d3dbe3448bf31dce1d0497e8db11ede28c453a8a571f230a1c5b34f6f9f223dba7e7ca4d018e29aa7c8c6891f221044862933114d53e4650f952f1c893dbe52c8a5d23b655e27a2c2bb09d2003c376871708c214b47a285e10b262d942418b451f221f927a2c859105a33b609f8a2a90b328a44fd8019152520b6344938b195a3b9c9a0813f2672288c4e99185144e28743bf86110afa09d4662843f088220b442c83230fd61d04ad58b8d18f5216613a82e70c221dfc67685d10b9a2162676c27505ce18443bf8689288a421c209885990b224245c987552055216614582890fe6204c4d488330eaa2b02416c2e70afa18442dc8adf288a421c1068413106620b442c8013038a22244438b57169e247c783905500ea3baa656ccad1462280c4f48a9d050e3eda656d341027e507c51189d3144e4b2c7de44ed89da150247bc41119d913a600786ed11f632b427487150a5a271c8ef82f311ed13a6656800f11f61bb438b84e908c228ac5308a99151a28544f1828d071614b454c8a8514de4acc987857d135226b448b888b179a21d44a38e171dd633e4346868f00e23b9c4078a3f105609d4172907f002641240e24cada2a6271a47dc5e116ca1f9471784c7099a502c85e48f785824b32179c2f317710b0673b868911ee29d452b8a67148a2a2c50d8ee5082210ec2898cad19ce3d1447a88f311f616e44a98b29104a1aa461a86d10582434247bc77f11ee288c50f8fcf144d23de3bf86891cee35144d48bcd18ca55e436886d311ee54bc5248a092b12157a47bc8f708223dbc1468874a2a713a417b93d0a0c718448ae4fcfa3b652b2616d30718a513a6007871709d224ac616852d008530b62c98b652a8a38ba495cbf305ea24aa561c233056513a6274800f0e2e48fc2968db115860bb43768f6b226605246164f6b944628c451489d3144e28b450e861104ea1d0c23f4c2d937230b44f489e113ca32ac3a189a912aa2c8a616c9c5185a30c654e87431a922e345914c2d995626ac6588c5b0e862722561c2ed17e624ae5dc84d3213e08cc56f44e9a3be003a021c043146228a44e98a0526022872021c04306532a0c54589df14224c0451d40438dda30c456184e900860ca43bf892b21fa2832194c2751436517c69182e5064e0ca445d88b9196208f446a924d19bd24ae3bf861112552b0e4f489e113a21dfc6558689124d010e274804314ea4c0450644e9952648c4509828d030a05fe1728c6c80871d0437686890eaa1d4c02181851a46119445d88bd06460ca44b189470fd6353c6168c730b7220c495c84e91ed5010e3448a1b14161dfc6e78cab0c2215f48f58cc5135226b40bf843f179a21d44a38eeb008641fc5614c31948a28f451b8a0713aa3b6c6e7861125c103ae13a8b9281232a344fe89e3287a26445f882e31429003e00789c6808f0dcc872400f8a4e003c38791530a5a1c4402386ed01223eec1b988010eee03ac6188a2f14aa279c5398a01143210ec17181851f9e1b5a618c00f0e1e454c29680470e2202440758d091f7620043bb83730dda30c46b493551dbe2d647bbd2f315f23dda5accb59137530c6a7a89b70e223eec40087991862098c3878d0f0772566c07f86c10292252439e84a30a3e1a0c2dc89b1175e3b7e17189b4986327b44e789eb1a064de423289ee81d703ac5178a5514e62804661828716b103ae5f888010eee3eec1b986ed198603ac61889d3143a4a3c5164c318dda0a1c6188d6993ae))) (q (q (ReplayFast.packedGroup 6 0x629f1cf991391363e0738c2d012234246c78a2b143a28c44f68a0507024f8a6c7c59726f2363c51f8a35140e27bc5228edb1b9e351441389a9134e17642eb8b71114e46ae7bc912f105e338642f889119c1363e4e393791a12195400785971b1e519c50189eb0efe119465591b32872273c4d487410eae1d642ec88750d7a14cc41786930d2a058c8d5800ca8cf34244e6837b28bf26d49f1c2e1018622e443a82412101363e9bc8a6713e6282c9f1877f104e0b8406191b3097e22b43ac8d8ea7bb2a6454a93a50e8a46ca073cc2d0122003c7dd88010f921f1c1318593204a0edc1788bf901ce28fc50e8a37146627bc01b843b050e1e648b68a4081cf30b4048800f0f92409417887c70b263eec4008263076e2fe440080e70eee4f72a26c6832a1216da9eec9b313924a3c4d85025801e1f1c2c98fbb1002098c85c83b92b361aec35e935120494f6e9a88f36a6ef26d41e5c3cb136530b661689caa6b33fc4555531da6a21aea8c8cc1d0ac203d4adb401199be09cc008518dabaa1afa8c3c6911e1d45ee45c88750d22569a8a8c169163144569a890aba7ba4096830873c985b30b44db901d937a3f3e4e189b9137e27342e78fce985b26dc0488c2d1bce4de44de8cc3001e524c4cd89172006100c35f86bb04661dcc26384d3217a4c1c80e5003927640944e14de785da349a671c0ff024d335e34889c8987b26e41ba89b4985b024400787c70f92201440090b90af6098c4de83b901fe041461682f7035a14d4299800d02d256ec35e4c2d86d20bec29a853320f600340b186bd0d7e3ae4acc840301c2266c2dc8de69333335c3ef48af94862a7cae2919111fd02464e5852d0122003c4cc88af151a28a46168b4914da293c21d86f51452284c146935922da57b45474c2d8b26400c3e78a9305ea0be485548af812226640078c2d145628848bd8e03144620048018777115d30b64e38999001e2d240488999001e44543778c2d0f9e0bd468493591f7620041d3937f09ea343a616c6ef0caa003c11f8751139a3eec40083a70eee343c27d84f52ade30b42dc8b371a12482c98e8ce3066230f460051158122266400785930f9e0bd417c91152007164c3e78fbb211a0e9c7ebd37f0a3600da4ccc9991389338645c828d1a8e21d41848f270426062c1664999936e26644e34c79a1ba2654460832b06ea4a2c184803d2005266667089990dde3f5c0078fe7012219542cb8fbb18f220027f3c2ed0f9126666708999012208fc37789cd1f7620043bb826322a2038c1dc4ce18122164c00787c6933302440078a2114c2297caa18a350dde1a243a88a67065620043ec877713362674ad1895518ca32c42c986a90da21ed4201891d8862141424243cb85c226e20bdc89702f60c2a048c9cb27620f2c402837317e2247416f82f505f2461c6668091288647dc2e7948d0ea227e467089de8123461c4c9899b115a22e404889991bea3b2e0c289b0999b297c4f9899113b10f2e4e58fe726ee0bb417b89c71d963f9c9bb82f705da0f2c7d48a2687973f9c9bb82ed05ee0b7c2968ccd0b9e26dc3448ccd231a560c195899b133a267c4d087510dde255445c8947104a08f4a8883cb27f133366668a60a6ef27144e189c7137a173cac1899b122e25547f3800f0f9a15ecaf34fe79fce271c29689c3138a26f44dc86890b9e4f6c4f689f513261d4437793791336267cad795ad217e25544a38d090826102c3d082f126ed4f6e2e789b7050e4be27f3c9c727b6003c63a89bd138627142e7944d13363f9ca94544d92aa332c4dd53db9386271c9ed943d8d1227129edc9bd0b9e50cc4cd891712aa4f6ca108a23145227b42be87a10542150aa10c28713654f6e2e792f8a763271c4e5821d13894ace5448a83150a08fc5454e21953229bc959857d2b5e156c3588e20a7472a7c96c8e44a6f708fc4e25375aa86297a9b8c8750185339ea218ce6a6c328cc8608a409a4f14d4299907d2bba349a9a0c04b019e01aa998c9e90e422742980c9f514023f3c4f752f99e1e50ca976c2f125ed4b2e30889bea30b1a2420884ec9f9f18448d14ce794562a5c54c92b3234628fa597c28d1e1d2cae5418a8b13f2277c5438a110de654ea48ec00f0f91057e2ca87ce808729945108a67104e282a007c527001e010c0af891d15a31774778880510021f94299875f0a1256a48ad80d125d924760af800f1de253d456f87e304621b02179c28716ce26ea0afc00f00860bcc0af85e116ca1f9411a86a106ce419c06892e082bf0bcc00780431002201413183730eee1f4c3768597230a1c5429692cb02be342485c83b901c6041497085b90bd22b7c7538b2f138e0c8c10689c51cee26f47e792f90d122b445248a0d0822431428982e10a821d4c67395b5123a10e4459954a95a31a245688a0905c23f6448d95b500ba2cac966ce55259a1b4297cca3315a228da597ce7713fa27cc4fd89f513e227e4568c43b0a26339a0afc00f1002057c3f287e91a5e08d4597877082bf003c40283b71002098c56f8ad102be2b8a568c26315a14b2e8c287150a5a0be48a9520b93fa27cc4fd89f5232627c28c2c2f3001e010c400880504c60dcc8c2920b1a1242e41dc810525c217a4753832320e626dc4dc8bab136209d49658b9302ae2a32970c8010fca1cc42db4b2b82a223345958c80a59b) (ReplayFast.packedGroup 6 0x1bcc8254c79851a31e2063c6fb018d24be5fe94cc8b133e0c49744778b1211da9f0d1ef27c122d617088b4a9af1604aeb521d85de248a7d0c57f1f4102c690e80b084df163c1374c978b06325a77cc4411df1379e2be8de6a98b1bbcad6423d8dde08f2a04d0912811520e17394e0a4570e6ca41407b8f3e01ea809c203245515de01885768fc71f8c8095211804a4842843c5d1210d414e2be9052a96318bcacd548b8736522aa53c6f32a29508e299942281b71f8c06d478d8d221e328c7c5bb231d3f961438fe49ce7302473954938afe3072984c79b2ad9485631c908c9b631b0c6d850838b0248527e8c4b11fa10ba61748bee918f03ec46345738ae6420a140c3f90501424611a9090830f20c44178aab030e2032833c2870b9e3c3c64c41178cce19c43098116a0c71d7c35e4de780ba174448d48598c2620b6089866a830f1e0c0c386d287731e0c12486d285830e0c3c887fa8087010c160800f105a14b41dc482d9dce178447d8b650fca34bc55c80d101ae1f1c2db86830b26129428f43b9905a0ee4515482d80860b04833882d001e445483183b980860b0477383b920ce20b4007911510b2379ca2550639442289c5118a1f20c628a288ac75f0d76445435e48598b2a271498487cd05e22ff442c482d801e010c160882d25c2419c7738de7136e512e4e393b7927626f44df877f1a8a26a44e18bcd18ca1dfc3088eeb0ab61104782482d80860b0400791dd10594da63bf89c6a3bb1d7c8ee482da0ce0ee402182c11dce271498489c70576271423086ef105a0bc44db877f0d1226f45bc89f913de27d49db861106f626a48888bcd02f2535c7754b79850e2de451d8a370c223912984cd09136e531498789a910ea4bb634489c6a5c31d7c77e86bc957f0dec6558abf26754b362998b18a1732a64a5386f713d1419e1dc89cc9fb3131c3b84f6b82de1af2782c9c7136a27143779587220d330e51d8a411b9e28ca5bcce3319550b061dc8043001e0d9c1608fe725da1f221b3c5e111f62d943f282350d4234bc5bc836685830ee4021800f05821f943f487c919862fdc2ee84830a12034467d803515c6082468482df05f626dc0b194c5028e05e44e693a51a8a26a445c82c71369330e021800f0f8e1f243f287e9046a14cc29683bd0ee22c0426884cd18a600cc22f8cc31a5e0bdc84a4cc385f24252160c043001e179c2f482c10a123892160c04315be179c2dc83b9001e0b04624892b1c5e1f9c3a092c719863c143e3857b0b1a2ff4a2594a7274a3dac3fa8d45285643145134f6b9352269c45c912308225272782c93b138e3c1451486ef1ed53c166618db11e0a35144d489172aa6150a782ca930dde529a661d30914cd0b061dc8043001e330c97b8adf17e608bc11985e716c20be4a0482c103a9330e96383b90a5a330a6e7c7432189330e68489b7298a260c4d3930f13992cae5958a8495a3373c4e643b98086003c3e483b923be0bd417690b887730ee46618043100a20041dc83b7162e003c3e492570f8e14b4833915b0b2a13d42448f051de217745688f6f8fc63892782c80109f64da47b743b98086003c3e3852d0f920b7c400880504c60dcc3bb94931dce0ee4071810525c216e42f385e915be17847538ab9041a0c8c712857b1a1226fc4de89b513663f6448d89c7138626e44e2805d0d121bbcada92cd1e0a2332a49c043001e1f1c29687c9100a200483390b922b62fdc17c8c0707a213d400a85950fd2122429993aa808714b4021545795f21b5a9ecc6f50dee275a9aaca191a46279a96aca111a46277a8d5c99d19624b526c7c4c70d752fe617a8d26977b05a4850486d9ef6173c2be86111efe5582073c5d51385010e00780e7166e010a2acc5131e910bce1438c9921be266c9878bbd122e21d44368f070d261a54407404381ce003c5a480428123270c2ac89c88087039c0488043137e26dc17989cd1b86515a179c00f1f76423440087c71b860e9c2c98bf92bd61ddc4db9355138e272434882f299c341d44d847898f123e644d387f48087272c048800f1b1e010c5108a271446175451840439b1e010c5379441141a27d453a877f29e5010e0488d8f001e010c5308a850baa2a62021c0911b1e003c2cb89cd0086175450889f90efe0e2c3fa89a7114e2dc44d48331104e17642eb91aa8bab15f42e7861121be4f6462040438b2e29744f98a0b277e0cc45f2877f008626a44d385d516e2229c8978ce11f01519e55a8a109b1f039c048800f100a20043e48dc32bd634246c74f7794de276c37b8f769b1f3b1c616c9b113923f344e345598c22393a073c9cb01ce379c0488c2d01ce363c0078559145628745188a050efe0e043fa89a91172319481289d3196f1bdc650c18505ca32846394559801e024461680e71b1e195465b8a3f146a28dc5038a451db60a3455a89a9135622e4632887519621a4c34a902513aa1bdc0c282cd0dae01cc03885590876110472a880f21be09ac48685d70a2a1ef265bc00f012230b40738d8f230e40949678dcf28ce28544f1828d2262234c46887a3169e32daa33c5350a661dfc8d987412b261af2a09c5931711494e3bf91b2a30f4f748c393a5195646cc4d48741272a0a34651917aa30f286c54e9413051a461a812c16d05ee42826c7c00f1fce4092073c9b701ce363c4d989cd24a6)) (q (ReplayFast.packedGroup 6 0x251c2ad88591ca9354e95a89ca90431bdc13a8d2305ca22ec45e88b91042258c44e88d5167a16262c48c251aa54bfe6438c70a56b26d41468981138626e44ca947ca057280c4fc8a010b9e4c0280ed0dd256a1f5a7e0c26110053dc637792ff1a9105ee1768d26812342b43a6849a803b010c00e817b012226da29dc5e10ebe1f92048c62d0c56181404889c726b21a444de89cd0a763c344e5833100321c444e4877f0fe6269c5b887d90e824c7499a4f0d8d1229b4527857f195114ee2c9801905e70be47894091812217843f289c70d121a444e2875f139102463e0862d0c5618bc32a86050b2e02441798037153228fc54b8239282e468c8d287f70bae17644d38b71114e225ca7b84dd906e226410942f38b2e181432a862d01221f0431586890d220bcc26e942d00323c344d48711179a14ec539949314a914eea1689a716e226a4456829906623264ab587410d761af49a88149266a0aa45388a530a7632a226ec09114ea291454f8a5726a6524c26e892116e243ba786d3b514da293c3fb83799672524a179c62d0f82273400c87150b261f3c1788ad11396517c4dc424184823e720bdc9c702f626da13dc77f04f505ee021801d0c5a18ac3178605050e05ec2f087e50fd21d041798bf71dce2d842fe84cd137a0de47868a4914da2fec6834f0d913621cc4c18db1113a258c4b789a72926294c52b8037149e3edc58887fd1a9e275c0ef837302f23f021bcc5930d0e0f643e542f38bc21f941798379137d0bce3a082f29a431c543e342f38b260a1c4c0898312a222a44d382f30f8e1c3c4e28c7b12722752179cbdb139a2b443bf87fc84f71bd45e2417b850e010c00e862d0c0a05ec4de827b14e62a7c44d8983113a269ca498a550b2657143fe8b45277109ee317862b0c5a18140bd89bd05e609ea1bcc3791e1a4d4a179c2f31a421c4438a8a6d28fe0de213dcd2105f21f3c33c8593002e00dc13d83e3172e076a1bcc28718be10ec7868a5685e70a1c4c0899527a905ee81589cc81230a1c51a8a6714ca0c948d1837b234a3cf425f89a716e2229c0bd401d80860de44e387c10c0a1a2400e809126b20bcc5118a21144e28c4a0c8e131ce10bce00e860505e629d4539877f19164ffa179c01d01221a244de8299027e0be44e2871105e62a2c54493d101cd0bce14c813f138a1c444e5893b139a173c1794091936e007432686910d12181414c8c5d027e02443628a6d14e229cc388875f20c6418439c4091803a1a243e086051ee20a6409f893b139a27143888ca9137647740484fcf9f9e272a7b8d01d1395007632086431ee200729accbf71dce4b1a7b8c691006e0e9c401879b13913c3e8af8036803b190c320801d006e1a4434489c513922de63af879b260a200a00ec9bd0c86190430289b70b2e24ec01b89cb047226fc4e186950d261a242e78f711e9226e40898115003a37aa1bcc9c700860de44db89bd16f218147878ee71b6239144e64f0f9e1e419c7868a8a9e1f57149d14b79936e19043218b791e1d457e1d3915e96f3190c320829916f237fc6f0803723232fdc1d3880304ae0f8c1f082f906be05dc9f74f0f944200dc14383a71006095c3cd8f0f17ee2fcc6ff8a5f0e82048c1f183e105be0be4191890913b13c3e1438a5d14ca0cc4787935a96f3270c83389ca86f326dc1bc8b78a05740aca164b79939a1dfc5bc446d8ef2373a008d493179a250c49288f9196210ec2898c970b7217343f2846d0cde1d040088c36927b284c8ae8a0886f3010c3218641137a18144df89b9127a4d648c88287138600dc4d89407210e08e437b82750ef254dcade897311520de43de90091bd54d6614382991fd2165438787c905be270c61e9169136924f64df89b926b2464449e89c4a80f00dc8b289c8a6b324ec9ac82e113694d664e286ef138600dc61e89b50472501c662855b0f022484494895316ae22fc70b9358a80f1bbc1438441087e327c45b88b912a62d5c46a8e17280d39661708c81054a054472c52538ef2298a8c8c2f122a62f6e38a90b0927b24e4a9b88a8927326144d848659e0e5562364c4cd0a411b1e01b8d0b27e91b163e9944114ea468c51b46a1887e317a314c6a117e513ae3df86c50f75137634a86930d221a24432875904e63dec4cd899d132a2f3465888c10d8e15842ad84dd24a618a226ec4eb09ba1eea314c0f50c5224e449e886110363c9c1bb933a8d8f1b1c36490e8803b3dec4cd8bcd122e00742a18f070a822034470841708764642432c325050e53a42eb887910ca22a41bd8bdaa9d30c941438cb31336265448b8bcd11823c1c4098863112a0914793809b01e2157a432c325050e21e440c882f115222b44328891101a230448f899b048a3c9c78a904d29d121e64178833101a21e402d82a505520b9c0ae54e9864a1f6444684bf050e53a40788379267553a63148939127a20c440d8377112d538602e85d10a853c363bf8e449c2f385c823883118de3c32823c75502b22c8a379c6f3208d4b6e9a992daa1373dec84d4e878afa3a1a87dc74321f548763e2921c8163001c0584d278a5a349a03dc3b500f515de08685768fc71f8c6bf54ad8de252b2a6cc6f7264930262938c08a0971e4cab39043173e2004323904aa99b1e4c400862d0c6e200c086904b972e1bac01b825b0e7e4c1426391d49f07) (ReplayFast.packedGroup 6 0x74c51f8a9909d22a5c2f0817b0a0e2854963874c89d32a34021862d153218143a891a483a726cc021862d0c0a26f40e985e10fca1fa428383bd1c5e4b1c26689cd274a05ec2748a71141a0a3472744e995a21ff44d48bcd29262b443fe89a910ea0a3450485931245074e021862d03a629d4107d54114d9074e021862d0c0a074c3e08689258e28f45488a93065646941bd8f3d0e82269c453830903be16c439e41d3937a010c316862b0c5e181432a820f03a650b44d489ab179a21d46589493052a0a4c2748a4315222954ae288af0dde164c220843f1712203c4f3890d04ea35243de87530a2913a6a1689a716e226a45e684e90ac708fc51e44e985da00dc19591a5263e1d04797853304be098c59893c500de4b942af857b171251fa0e9c0430c5a2a7c54981d30b262e24af1420f841e1d3417fd3cf1431083e5228a9f1526286c1958751051a2d4a0d7c5cf16ae2dc45f5914282ff05b45de80e783ba076412981ae81231d0c3bc8af312de08f47778090808f0074021860502fe039c3e0935905fe0bd42748a8514c229bc9ef8a970afa083c54c804716ae2dc434f9143221a2a342018ea8808f24844d38eeb1eca011c3fb420fa6b22a5c32086430f9200dc37683a710061ddc3cd8a95258e1d141078efa89d300740bf80e705fe1a245c782f50f923c044e242ff81ce4d64021860513fa27d44f989f92b422804348857d0b9e27fc64b89f10e1e437c17f8a031dea310217fc6410c863c3a073c0430c0a039c5428a61145627f44958a9705fe2a645fc8a2b142a249c7b242ff8c82190c01b86c5074e2854401828d0f3656bc3a28a9481cf010c30284e91256158c17f8a231442289c5179419146215f4a4f8e0317f21c3c07342ff97f224ac4e585630086181417f8a75141a1d361468e3485ff158c0218c5d12561934302874d137a21b4376870f0e2253d473b92db05fe37f43bf8ca90e825392436c0e713991d369598db3047e284c1468e3317c9158e02186410c86158a362c3a50b363f0401b456385ea00dc1d3880304ae0f8c93883dc89d30f14021860513da27d44f989f90afa13a4501877f19521fcc4f889a9134e26b45b889470ac62fdc77389fb195a260c5ed8d088ac72f344f9886d140113a602189f90c82190c68180371006436c3cd89ff03aa13a46ff8123232113a64f98a011302173c4ca8c9c83ab467c684417f8086181400e859702fe13a45428a6114de28ac51f89fd0afa158c3268a9919ce34b479e89a9134e26b44d788b9179a229c4a388251dd6156c829907f00de0fc45be8a1500e2175454681d513c6487c79f8813064e20ca2eac68f1ec6204c4178863064e3c9c6a3456393fa18143208643006e08e485c8a850afa28fc9ef8a972a56266c4cf8917179a251c2a1855f20fe2164333803b0a1637ea274c9b702fe1a4434487c10086181400e8b790c9a34b481585630baa13a497092f114e22a1c54e93af13522f34775806f16fa07548bd45d58c9a34b43028a5f14da2a4c51e8a831e7a26a45e68eeb00de2df47e74563808631743448605137a1b143a6856315a2354c51d8a451486535c2ea870f2bb1158e7f386ed0e1e52942b192dc9aa71a443e08ad11aa62a2c5438a891e7a1e8c4d3502b93e640acad089ff09d2477488a4b7980861814320864316f2412485cd1df09064b1a824c0430c0a26fc4de89b91386354e4e58c278afa1a5434986890656173c3ed899b133e245c5e689472286150ca49855f0cce00ec7e3885496f31a444fa89f313f227bcad089ff006e08e46138b791401309e2be86950656173c3ed899b133e245c5e689470a86157c2ad885900763952362c6c514e51d365488a93147a2a0c2e791a282ff271c4db801d137a05fc021874d0c9a34b461389b30b362df461fc1a9000e30fa613c74d0086193469682f122422b8a397cbcd1dd505fe00e89bd0e9a010c3028d5302fe27d453a8a37141a53ac4d488b91a46276c0ea944a82ff00744de874d00861814936872f151628ec50889df240a0a340bf472fa4da007402189bd0e9a26cc6a98ad10c0a165c2be904909d24b8485c8db129d63be44d489a7135a22e45e68c6512d6251cad3855b20a610fc3978c27256b2754a6c8a06984f2eac64f89b48e5f0a54149828d10262034503890120fe1cbc613526d803a26f43a689b31aa641240eac2f700861934274816d177a06bc0ea822d0565412600e89bd0e9a3f3e9db89cc9aa73f3c3a6c0430e9a354a4bec3b524d91d3630286410c861d340bd89b28e9b1d344fa8a6b146e28348ef848314e229b43bc846d0e8629247b8893d13b51d363e985970e9a27e450891df09060a345828a83018e52f4526893d85ee1c543e4474d9366477c241893d0e9a20864ea8a07264629023a6c57d1042285c50989d10dde1d0c3bc857d198a316c21f897712fa255443a89470e9a1aac14a907f209120864d880370472208249ec2f70f921bb438a893d1466457451e493d8afa004449e8a53051a45b44c186a1088224844af855f15fa06426a9c0430c8619046a992b52602280295acd53137e010c32186410c0a4ad4980c2ed006e0ed4797cf2f15c539262be85cf111a266c4cf8917179a21d44a391430a8641b414a829320fe392295ac9f913de00dc9bc85cf0afa08e43ed92f91336267c14a8293179a)))) (q (q (q (ReplayFast.packedGroup 6 0x203442a882f178a1f0480448f3887e0fb4368486d88061c443678729a82226d2367c8ad1cfe320232bc0a30641090614282e1048221b22e9c643076620122e8c9d905ce282ca5a82851f39173628885d30cce321c82841c59de206fe2ee8ada805b1d5c28885d30f6a35648284001936627144dc89bf138e270c4de8001005a011c2e681bf0c221dfc843915d038a354a0dfc72908c206fa0e2c9b105ce09d40e241bf8afa0bf42cb89e905ce09d40e288d5128625dc2e881bf0c1e184c36787831556195c3a987550f5631bca8788308caf09d4173857d0dde1a2463d8cdf12a2256432b865f1302208c1e7829f0a851b3e13a82e70dde126c3de87410cbe0f3c1e6832306e61fac6b68ac715bd06fe1738275038a250c0ab86ef0afa421c47987830f0206fc63d8f93208e1eac41894990cdd06fe4a8895b123e223c2ad86cf037d23ce84382e704ea07144bb81570d121bbc2be849b1d6a33143aa843f106220bc41588f31112546a479c98304ee307a0e2c1570dde15f44aa89171116385c88481c48e531a24377857d14ae4574394860f0c2623d4479895316ae2ca470b8c3521ee52b2394c43b22f117364de80010b9a2734308877f0e5117466d885d10c221ca68438d528ba31bbc4bb8db11d6a25b4344857d153a1d0c67345cd979a2734775877f00de2f342be86890dde319459e86d1220e05e46258c651e0910563bf849b0eaa1d4c13a82e70dde1a244aa888b18ca1ab476c88ff2a3a3dcc1f4841511c2239c41d880d003e0e1414583391725126e5c88c7a800300044e240118ef2144c8a786f5191d00064d9802d008e326caae87410b2e26e44e189bf137a4b1c17e8cdd11aa250c4b68977138e00442e68db30dde224c28585110afa198c32b85b90ba21fa41918d470ef21edc6628273087e007c41b89051132126c3948ccf0da6257c4a9826d03de0004aac4d4793ca0b9c86a489399be1ed43bc89e48b9b1bbc6d985b90fd20c8c4498a530b9a1de45e5c26d0f6d0046377857d1a8e00422e6c5d10b9a15f43778a530ef21edc3da82730a16195c5e548938dde1c545ed87c905be31fc139826d136a447c4494db38afa21646d948938dde27243bc88930f6936ce37789c90ef21edc3da827304da224a6a3c605189a465a66ed2c712aa245c45689c70afa538466e86ef08221aac6a385b90a7e1fa419189bb18f626c438a87c905be0a94145904e9a8f3c1c8274c9b8fca538c3f3402d808e00b44fe89f513e627e44f789fb140208fc5018d0313fa1bbc2e7857d13fe4e1483b8e2b019500b601689cb2566326c9e58d470b9e2a345368a3d2b2a32cc5ee8c40805b00b44e54ce78f6e1ed4139826d0a16224c30990871797331441b801f087e2264482849b0e5207bc66780010da62f2caac48938a161de437786890afa2aac6f588931196017484394e115923f4448987291652333c0c8402d808e165c4de8ce714da28f454191f70afa0cec6818b83151e414466c899b005a241a681cdfd1a0500b6547946f133a267c658896f128e21640164d0395fe38d401b84a7894e02ac7fc402d979a2a349638d0310ea00b430782891b65339e4de89c70ea2339c4cd92b699cf270c4df85cf122e25542be94e11e0e339a71ac0a91c0714d4a238ae0894f1e6c1009309094e1cfa6fec4a50f322fe26fdd447001936ce2ad8f1f1ca9354e344857d0dde3314220894312ee26a482982c120aa20ec7ba882e9a8f08fc4e34c9ba5662a6453392b9148a2a4c2e7833b0ea21bbc3f0899b12aa245c64d95b30f41340e5478b831a562c6c6e54ce78ea21bbcaac4cada2fa4e32397c72f12852fe65898ae297d70b5c8b582dc96f30b8445c8bcd1fe2420416493e70ab52d4e3fb87f306e6249e3bb8dec90db0a141c082e126e11d7629a86cd9bda2b82362d55f054519e62e7828523111376253820300190b36021862f0c560a4c3168605006e271c11c892b05ea273410782ff07ea0b34786874c859b164c17987cf0dda1d3467a86890d2a26a44f0959511722f346328185059a1b5c03993e487eb4dd4533429385ea2d141d0827b85aa19e4818803683a726dc021862d0c5618144d981d3090609ec51f8a99152e0dec8d287f70e8226bc41293dd0a664cd42518f5b02da278c3ae9131142909ee0bd827b00861814362862d285a269c4538b710f8218ac3178ad1137a0a4c51b8a73006e223486e832b21de225c11c85d709ba0c22149c6050c5a50b44d48bcd0d2218aca49829313962b44302942d134e229c5b889a9179a22e43e0889707ea1a543498a07059a01c440688132136175c2ec8832859b159436682cc87eb229c5b887c1112e223486e832b21de1e8c2eb83090f5208e426e429394a6290454d870f230d09ee36280430c5a18ac302942d1352269c5e68c6516e20a4c17684e904f621b4a498a3714e60cac86e8d890e820fd4538486d94aa28cc19590dd1b121d0452983f5a7664d4499a427b94b209ec523429380861814362862d285a26a445c862b137a0a4c51b8a73141a4694691874113b61c44651429390da50b44d48bcd2926269c5b8874d1306281c50c8a09052a0a4c44690dd21de3dec38785d70e8220cc35d93351026100c24883f490db50b44d38b710e9a281c50c939521b91b16021862d139913a62c9894e83a726cc021862d0c0a) (ReplayFast.packedGroup 6 0x437c48b8bcd16e2251c38785431dd644344f8805d0eb238a2194c0a31d710ac64e6809113861c442be85cf21be476210dc7612a4d02460008bf7139500461cc82ef0a6614d416a800d1af6547c1a58eb8800326fc1c78671258e011c000859705620ca462b80110122298451a8a5f14c629944ec86ef0ef23dc46a48a0b12ea0ebc10d4091866a0044338838f008e00041948c57258e165c49d853f01222a1451f8a8d142a2a5ca36833d067e104c205882f2b5e0a44147880c81234b1c3948b05167a1bbc48389c90ef2327466c8efb133626744cf840b0a163194048894710b24ad259eca43153628644f387791ee1241e2e78bd914311ca65418a1313c22a4454794d90b9e517229fc9c718ae241c39492c70dde4c4c29f840b160a1bbc4e587e1133626744cf8bcd18ca251c59e89c9256a21640484907951a28f44f08a91151e1bdca314729a58e1ca44838c6f160b28ec5828a111ee2277a637c57d18de2f642a18913122e2ca44cd87e1153653644f34bd9aafe173c3bc8a431ee2279a19ac011008e000415882ed226a0cd4000804705620ebc5be82ed226a00441c7898903520124810490797b22a12394ca83120e2a42008c001137a1ca400892468e53000417b8671008e1ca4008c9c3008e0004338838f0652315c19189c5287e271c17b80110e2a38ac73fc779139138ae37789cb0fc2266c4ce895518ca32c43d0910722e21eda008c6ef232615f4008936114a6440c3bc894110b2032a6a9c29110253176820832086530d4c3f387e9077a2b7c7a28229219e4362158c671071e00041588c5725660fd462e8329153229145498a9f153a27a46d891f917f335646a4432998ae4e9430887f3134e26ac5b88cb1221a290ca4a8a9085630ac41c78671258e011c0008353248e2fe46a38cdd224e0ca43a08a99148a286c4f48db11ee1337600385e915be059486c4329871e0ac4000804706a6491c5fc83290ce2351c0058007258e449c3a083bd21b205240b28143238e3f6485784d1099a0dcc98383c11c2e00d44d4845f12aa354c35586ed212a1212158c671071e00040238cdd18ae4acc1fa8c5d0562323c2e787d7132a2d3c71588e591ca2a62158c2ed203e26246a69041044a0ac418f4e2b8c2253aa70bc6110ff537f651a8a5f14ce298c87d89d89b6743ec4ef4d538d56339e37786fb14a1337629a804700020d4c338838f19ba339c05190d902e608cc2d6912686530ca45424d47951a2a4c4f086f726291fee9d287fa99cf534418f802500420894a5c4cdd808e0d4c17b8729a5c60ad40b587288ce319c4681804698bb0bdc49e91528ce3011c0008ae3000e080c338814723ca578c0d6825f04c235521fac3f514c119c60238001071e2b8c33892b3040605240b081652bc654fc8e38741271a131c589877718ba16dc0548ffb1ada0c8c15687c90dda323c3ec899b132a25545a78c4115322c8c5494c8fa61a2a7a338c203000e0d4c8579247063e028c55c90d9273254fa1c7c047000219c468184830a6a2b8c0b48c350e1e53d43608741071e307c86c89c3191e004454b4c1f8046307a647c5cf064646ac3f0401194aa004454d4c6f920e286261ac6bd0d7e1344a5c8c1f80421dca5fcc17b00010e3e530838f14c92f664838a968f1f05a4aa6475d869e428c15a816f0e534d04a6846718ce2000424187290eba271c472878f14ba28d453189d914ca18443a286f7178b09d423f48e5948a2a7c54e8a1b13d24cfc6d886f729b2257462d478f8f1e270a3aec2f70eb91e3e30893451352269c6328b710eba0bdc4e3878f0f5b2724a6c89b08f1f28649ca910c8ebb3c0c3e44729972a3c047f346718002011c2e68ae28cc71c4481245cd82d2080ca6e87630ec2471a25ec75f29be129e36080ad0d7910262d7831c800300044df41c58dea402a000c001138d03ce1448854805b16e41e383cd0646198c5ec87ea8003270c023802d000203cc6818779148103ce76d8a448003011c000802d038a26f439489cb008e1ddc34e877901e610244ff84a715d6129c40483b3178a00da204c7810f06173c2be877706760a141708de70ce2245c45c8bcd0afa3fc48a182850676173c170891b00b6379c41f88e5097a181440483732102062420487591f86405482844bd8b9e15f464b906d082e12f42e6467186761e0c46a8943133641443d687ab0eb21d5c1e3866710623c92079c779008e1ddc07989ff0eba27aa079c5cf0afa19c448b8f070ce22f343c087830eee03cc2af860524c226d2079c33b10b6044c42c80f31282252c5b8882521a64142338c7810f06250c4cd885920a21eac3ac87570ce20454567475d875e1d72394c9bd005a1ca44e6878f0f223bd430885cf0afa32cc4cd8995133e245c5e68b4f128e3c1c7758bd310b2216a394c047000207144e5402d937a0004023802d133626a43948a3b038a290c2e78c41148a340c64e8a40978b12945fc47298e52270a5c8cdaf040d2b1e17d87c891eb1bdc4d847298e5226ca436c51310d91ca64de8001005a266c394804691e718448f4486da0de1ef2394c1c513960cec2e787da805b00b44dc46cf887e53e2016c9b3008e00040e289cb000226f44e189172286100c01686ed0dee26c4394833b0d9d00b62be89170b9e3c1c8a194e106761a74436802d18ca23cc45689b11ee6)) (q (ReplayFast.packedGroup 6 0x402e054900b23dd40c664d803300621ea40008b651c6a4ab429980a90a6a4c1c92c84dd20260c7a812ca9715221bbc81242ff94360bfc50a4047850a0b840235025a8362a5a64dc00116ca2fe40548c9b206241241b980ff139a26e49d287f51352269c6328b7127024094983950109821a0a824c0a90a6a020c087867b23de54049a884a1098e003419081430d8140c60008b6517f200cc01887a9015214cc6cc81ad1c6a0dcc92c85cd9372273410185cd0e720c7c0a38741064605244e587d9133626544568b4f0fea3bd4815cc811369366629987111632058c92c4c9b80022d940548c9b139a4e946cc837301fe26e43fa89a9134e31945b89381204a402c98350258b72178c9c78cb30fb614d403592ef064605bc15c4d9996ca2fe405485350106043c08d8533064236bc006938f004e050c8f784c71b31326e01980310f52086c64d811b1d7255a4013500b8cfe1304a804c9b806600c43d4821b0a3e19fc2f1938f1d7255a25fcc0a900620eb45f583211b5e14d418d938f0a664c8400684dd028a54042cd802306e12d962f08b65193645241ab8adb099a2c0434191ef02411f8650c8a0713a252345fc87e09ff34d745144fd393fa280c9648a009fa3008c01087749f9f31946394fc1ab9629827d4c4d30ee53de626986ba9e2716347894f759fa62a5a7b2ca2725aa28ea7b1ca2f26aa290a7a2d539063d3c9e7938a4e9e5f2a5c52189e714aa4cac54d8a190df231cc1c0935e9e4f2944ae689d721fa28226b5ca971486279c52a86f91ad53c963ed87d92afe1d2c8fb4f0f9376272486089c49e1b26ec2c189bc9e0b173c5214f03937226cc65989ca9e03286465989ea8993123424584c90a413baead587b50a263ea45444ec785921c84a0a4ea98e220bdc0bf4e2b950629346108a869c5328d43f189f29c432cc45cb8b7c9c2f0bc478940018a5a00026ffd3d913c61c045284d81946643245204d6b9536280454b89e729062862681c2f11ac1330e54d8a0114864a344f34c6f87022f62236c46d141531ae5e28a9498632a645228a9313d22a746d886ef251a30c450181492711310e51f8cb9148130a65fe8a83151e293c4f08c55134640320ccc3ab03312f669af8c42978b278c59ec7431a912cae54a90fd13c92c1617082e5139d241e4f58a17140e4a344e8446da58e11b450b48cf8fd6135456d446d94262854508846d14111fee6618a3c8fc70b8461447ad94261d0c50b4789850a26ca394c7fb28e61fec6b78de48d3f285c5038bc513a1107635d87eb083a2b6a33cc23102ed067e101819f214a1ce416a84a504c61ea2338c23302ed14fe2c68d2088133234a754395846a0dc21c7d55d19350cd665989b881d310249cd4001800226fa048cc6b0fe9011e7ac87da802308949a0831e80030004023809117820d1c17a8011073e1f24a4583dd039a08aa008c09100020bd40238347056a0154008892b01d20fd4959857d151a2a5ca2187510a862eb488640e980220004048892b07ea4acc2be82f5008e0d1c15a80551782052407485cf0a86244c48c8b4f15e61e84158ca932b2a3102074c001012224ac4e540918022000402380e901220e7c40295651006190486d87a50562095c15089bd1386315c963833513fa2a5c33c8a14866b0cd417c89cb1d8e0e3c4e44335873e35aa150c39f053f1f8c8a44091802203a4963839518ae0a7c95983f5139656bc19a85cf0fae266c4ca8955169e02445018a9305421bbc355439581d20044000804717e60d348a48dff15be08bc467853f16560be41ca94088a7f0004023914917e62b7c1178dff01d227348a4853f0fc60dcc4e382f91c2e26a463287ad1d8d14fe1a683dd072b0f941ce812281d3011c681801100023b9c95983f51396011c07489cd0b9e15f41ca89fd151a285414287510d3e44344908941134e266c48b8e20872b4f3c30885cf0efe08fc62089fb050a384a074cee725660f1417e82bb07320bbc5d2952d00de12b44e685cf0afa18447758921179a2dc44a189a91a7e44343ed866b18822e8490d80e9049a0e52008c0010022011caea8bc0866b15f42e785431226245c5a7899b0fae4cfc048c6111f6100464de89c7138600045fb80110122011c1cf88050c0a200c3bb89cb2aca190486d82b11b861a744e48335071f1a442e78745193a56bc4cd828518ca53644e743358d22173c2be89eb13a24e548648cd90dee56bc77d8cc505120a2c288843f10a90ac61779134812300440008bf7053e02444de429f950a2a6454a8a9728863602048c00117ee004404889f915162a1c54482b1053e2842158c7450d220a143c48e4f10ea46241c983910c46266c2eb85d928e90a7e0008bf715122a1c023839905de0b540bc85350a6600340ca8d7b13be0c8c37b8d8919264fc2048c9cd0afa1a749d286110fe626a44d3891716e2272c2e7935b270a150c14f8e128023011c68189bd138e0004023821b246a486415880910002011c0088373073a0e6c19a8a0315164ae450d89e9006e173c14282e3030a135c163925d116e266c5ab89830fae43b47bc8f070d261a54ace4335808e00041cd839d06e60ac40088335261e27e450889df006e26a414282e309ae497210dc21b15c50cd60488001078a011c19a837315c6547c1949446866b18442e7857d261e535c4d489a7135a) (ReplayFast.packedGroup 6 0x22a49d291a7139606ac105826707ba0dcc3fe89a9179a3194979947f18de4fdc4e38e911361082e454820b14e21d1423f420b91524e947d889a913562f34658942718dd06ae45493a50bfa37fc0d5832306b2082c13d826704ca0dcc3fe89a9134e2f346328b7125e63624637427b915209ec5378a710e8a3d2a13dc8a9274a3ec46ae89a90e8a2f34637422384f6088c1e18255260a0f9408f8eb887870f7c1ee811f04ae094475c873884470f0c3d4822307b909ee43b835909461d848f3427980021174315862f0b4e09ec33b85df271e00dc13c953484f7000422e85a70c0a19542cb9149199600042d3914908ba18ac317827b0c0a16bc8d3948b073626f445493a51ad6358c6d78dff1f6226a45e68c6525de4bcca3f93f71ad2271a6d7c2f92799358e45483231f62269c5b88d628b5f169c10d92350b5e2f0417a8d67291605bc11582b5004e03541f245af8002169c22e85b1043648d43158535266a01b42d98eb9023e038213dcb4507320bbc13d45a78b5e169c22e4ad783f63ae439e45af88ba18146d788a915ae16bc4e28f2713521ca2793c9bd12aa37ee4e48dc9984226ea6d7c5af0002117430286550b2e0e3c665c3f5204a326c54c8a75268e295c5498c1d2176332a637ca63152a524c52948a99532295c37a931a8b9b22a464045af800206fc22e862f0c0a005c56b85af137a27349d28fb113522f3463285cd1d5237fc979947f27ee271c65492a08b9b27347d889a716e2272c2e68c6f0faa358e6c489c898df3ec44d489a718ca2dc46374ad780021174317862b0ae64a14a1141bf837e1fa22d7c5330a6a16cc2d8800d16263feca23445d800211742cb865516ca0fd481285af193637223aed03115ae1aea22ec5af000211746e18d630bbe36bc1cc8f2705ea45043ae4daf800242546b1c45d1b8616bc6b1839915c657a47934d63800211746e185af0bfa2d946fd80010a6a020c6b18ae31b5e4d0479382f524c93c9e7938a99153a51845014f27936a271c9d28dff136635a61428d69050a3f344e44d6b943228041428a97153e2a6c99586911ad537ee29a82ef1bf60b545d28533001a051495545af8b2e000432a8b650b5e0fd4812845d0a6a14cc0068f2f073a0e6c01b84a5289e3c9c589420f841e29ba797c5350a6600341018597000219541fa90252a3e3554793c7410eee440c64dd37b138d16be000845d0b5e0ca4252821b2aa254b2194c5330a6a513c19485b68b5f086c2f1938f1d7207ec9cc939b0b5e528a637d0a326792b960b794b88b9b173486090d328e637947978c9c8b9b29cc54b8a9f14aa290c54d8ae51431117664d800116ca19542cb85cd07ea409422e82ff18de315c6e49049263e0c8c2b190b921a626a46328ae3267a491c7938dff1a8e1044a444c6f85fe165c32a83f5204a14cc29a800d040631bc7fd83c10e7e404c2da8f4498df14d429994471bda35b42da87770646513c3a091030fb226545a787f50ac751cc1c0856288bb165c000865516ca17341fa9025193643b42fe8c571b9214cc29a800d08ba0dcc0bd90b888bb14d463785b50b5a1172637cc6f06411176299845d0a6a4e942db80a320aa4e742828519004e07dc18c832304624c7c092899d032a32c46ff87b4a1fb410416b50ed8b2e000432a8b650b9a0fd481285330a6a003410190ed06e64a14252944f0e7e1d043bb910302f643f2881ca9914ea295c8cb8a92a1fb1fd44d489a712aa2dc48bb8ab121ef158c51f50ed8a6a0034a238d6d014616d4a27817b0729173600085cd271e177c29985ad15c607dc0b3831f21223d6a869d3a50fe943064d489a718ca2dc499e938119664bba84ad4c3271d3cbe4cd904918ca28348a78a089ad729cc52a8ce98dea2d9a2e6c00116ca173464d8f2f06e62b8c84a83c1262e05a40b18dff19d24e946b590b90fea4e544d4874511722a54520824113fd42560008b650a6a0dcc571853308ba17f49429095014616d4189939d0a32109c0138167206243647ad86ed0e221d0485c8a4528ca2a7c19d8a02a1734e943fa89a9134e31945b8933d2702428e55892eea12b14d45b285b726a213bc24f9095004207dc0b3831f1eb652e41ca5095804e1dcc36086830286035c18f4f2f8a66117429a85cd0bfa326c0008b651bf600346d780a30b6a3cbc18c81f703fa009c01b851927393cbe29983231e5e0dc4a678395004a3d6a797c66302d237fc96694f50d821d04a328f2f2172425450a90a3152942e65038a41214741246c450959e5e37fc84a90490fb14256a7889d09e5f2a5c54d86911e5d36be2db8daf06424d440fe8143006e1b0424f87729bf714cc22e8535000237ec05185b515c241549ce8519004e109c0fb8167063208d43605055a082500a6fdc53506422b8c637c1fd01022faa572c43b0dea31ba2e6c0010b9a178c9c78eb92a45173629a85330b9a028c2da8eb9289d1736000821b0a66109c29a8c9b16ca16dc2528dfb15ca0dcc9548ffb0b9a2b8a572d4472a3236bc190873515c937ee9428dfaa0631afc11986ba993700045b28bf9015219542cb8c9b07ea0bfc812903117064b1c6e493a520924c7c3eb83230b7214d48f795010942008c006831b063e050c1b990d90fea26a44aa8875050a45da824c99b132a31945a78be12679372654c8dc90dde2a4a5f0d3a517c1))) (q (q (ReplayFast.packedGroup 6 0x65c571427989f613dc371421b8a6a14ccaee92cc837f1b9427f86e680870044021838f0e06074c0cc80a30a121aec0df87ea841706640548bd8837f108456d404380221c0c6cc81d3037e12f402141d3a9862b7a0dfc5350332028c28486bd0d761074996819fabba1b9a0ccc5b719f6130c6c740438ebe418c9ed86ba80230044000862d00863eec1d98f190332164c57f851b0cfa1a142f1812083330004008862d00862d940cc8fbb1e3214b40cf41ab92ee266c62d8c9d13c9067e31688010eee0ecc57f879909f613d462b944d0b5e16e44de8f0f138d06660cc8011000218b40218fbb07660ec478c8801006e13ec27a82792899066600080110c5a010c5b28fbb07663c644008aff0f3213ec27a944d271e14cc57185ad180a059c0fb86c1204a0c7a00ec2f10331004629680010356004400e81d313660bd449584e9059a082a008c001033e06ac2c982f3037e2f041a382f509d2004415a41bf8002067c6db81ab0b262d1417982fd037e086c1cd859309d221fc194c39b073a3f5a0dfc0010356067c2c98b4505e60a7c0df82fd04372fe44e541bf80023ebc0d5419f8002067c19486570ac60dcc10d81bf09ba347447282ff1a8e4e94869903713562cac658823f178913762f083530fd106fe0d5819f0cae158c0df821b80020e3c10d84dd12460d3c3ba80212aaa22a2491c5df094647bc7fd83c104b61cfa10dc21b09ba1d8c9c791c704021cd48f783c089bb4c149cc952507824e3c29a84dd23dd158e32b8329033e248c055832306a60d3c17f8c8f0ac6351c98f8995169e23945f090368ac7323c17f8535219e1d042b18a99148a2a4c4f486891ee21ddc366456385fe158c3ec89950a662d3c00689270fe9433e29a952715c1248e0cf81ab124606fa82ac015091d3cbe34887269c671bdc62d41bf8e1e14d400081bf15c605a461a4d1d952e2a7c52189e714322a6c5f08c6729b1248e10d95188caf05ec0cf4485953e2a4452189e721f62a6a194c19f0002504c0d5419f9a3a067c32b8373000206ac2c9870f037e248c8818677065238cc86985b91352269c80588b916e20f0482a803504b644243ec8323219e3cbc005931708be3d140b380a3004e14742108484a2134e548e687450482290233bca99148a286c50189e9067609d40c288b486530dcc19493050e823ae40518f4506461f644cd8995134222b45a7882515c61fd427493171dea3b6c16f814922110ca610d8373078206b4019862f015214cc3d486770e821d8c9c7832929da496439a832309d2051c3ec82df0292266c4ca89a1115a2d3c41287f51dea3b6c884cc811fe609d44e85103952e2a7c5218a191402279cae28b0521db0a1485cc1850121248e00081bf0356067c32b83730b26272c49189cd1c6616e480590b90781402e31780ff201538ce86989a716e252da491d0b9124530c663789cc97b32b8c0b18b469247086c000865706e6067c0df89cb078200cc31780a90a661ea433b87410ec64e3c8f7925929da1cd40b18323028e05e44e687d91336265445c8b4f0fea3bd476d9081136919de9cc938f0ced067e32b8373000206ac2c98e1712462f640cf8e331861067e1d683ab006e0dcc29984a5033e14d457182cf289e42ee1018671028d2f6600081ab1246164c70b80150cae0eac1d683730e1e13a416790bb17b243b454c8a45140627a499f8db1218143b600a90d3134e2dc42ae87d70b7200dc315851b091a19fc27b950b0b6d2f6654b8a9f153600dc4f3851b0dee12342188bd8a17714cc29a90bb1d1d430637b901aa17700dc00684a50406051c35c90a49c67315c9d290bb1c65067e2528ae31626067c3bb87411c6642ec54c8a451526280c24d89e8a1771fd44d389ab16e232c43ec9319206e0cec8ed5037847e28fa719ca971522290c500849b13cd35a61428e329a3b00040d5892327612fe664d90368caf00040d589230cae4ec256bcc9b1399248e2c985e10fd20d5c56d851d1245195e00081ab0e1e06fc68e8ad70a6a195a56bcd1d000206fc0d5870f15ae2fe40d685351ad12fe629a81bf17f2164c0408beb2846542c2d685b30a3619fa56bcad70001347668e90b98a6a00c401a8533001a064c0b19310a147269c5b889b9156226ca82ac9fd28e22a52824d1d31bd934760d58001037e1c3c56b8ae31a3a058c60f90250d7e35ec2108125004d347668e8ae2a04b307c1ca4ad79c6a00dc3158ad68caf3cbc0fe83190642195c05183950d793cbe74a8f27883600320dfc5e1037d2b5e25283290bc62b5c9c74d699e5e40946b4841b08421ae4793800c9ad335a435f50259ad21af2797cf2f0d7e1aec60f94ce9e5f106c210800d0cae1af4793c1250ee5195e4a48657299d36be3bf80909ad70a145b34d6992920c626b1c34f0626424426385b681570c6c18c80a30156089486c4ccb85f61f2a637c7f715cb2f743ec48a9846652e233bc0a90a6a47bca8084dd0e7116be5398a65152e2a448cb8a548b4f3e744dc445d84ca0c821e1c031006a097486d83210632075c05194ce84f7002c74a42798bbe178c9c7853515c9099629a81fd15c1088e29a8081284506ae0008279003a010c0e9862b0c5e26cc14981ab059a24ac105ca29145628c411f8a2e8357000400e81d313660bd4021862f0c5618145fb801722823aa46ff89bd0446) (ReplayFast.packedGroup 6 0x279ca3b8a00986b2a1c5388a9b2afe4df25f0d1490eda445c215845d0e1620546bd831903ee009c583c4d509ea13c43754815a8a2576c62b8323068e3c944ca892f169e11e42088a5914ba44dc53144799492293489b8a5288bb06fc6bd923509aa13d427886e2885b00d427d8279093e13dc623870b246a2054375421b8a6614d40088703037e57746bd821b0d7e108491a43498086452429a80110a662f84006842d0eda2c1c3848c8f124e1b843d3825727de097422e83190b6a0d1c91a834908f205dc17c81da960f010c8a48be1085a1db429985350a4611645f1442d802214cc29a8be1001a010c8a48703033e06646478927014610c43d393ef04ba059c18c80270646108435d874103a7273449d81d3139636244ca8b4f18aa555c4df41d383a6298a132d31f1395074e5438a7122162a6a021c52d04ca00d401980430022074c384844f17da13d42168ae300162c3c5ff9092885b099400880350066074c3848bed09ea1e543bb81bf02f2113c02185350a6600346bb8d7b161e0c8c8498403085a134458391270f8e15ec61a8d9f94ce2a2c67dca9d25862a7a61acc57258a27143f08c3519f628d451d92c3148533ee4e28c570702121463790fb2a1930d654d957f1bca443a583cb07186a33ec5224c358d46241c467868b186a0a144f78c11139d30d668289831bde22dc5828f9c919f233c4ff46a3942630a43514b07a4822c1c61a8a44960f49043d682850d461d0c467ca411bca279436fc27511691a8e51e9231160a31b20e9ce7704ca010c00886a30b7203a40e9853518ae445ca2887d72bb626744ca896f169e1b7c229800d0b5a0c6c1908dbb03be05142cd93452a5e336c7f18a628dbf010c0e9801101d2445ca288c570b721f5c4ce8cb10a6a14cc0068b0f0b5a2ff418d83210646077c0a286eb0eee489c74440e99b5a03a465646a384ca010c00885350d9a14cc006842b0dbe1db435188cf24ce13dc26a834f160d233e88b94510eda315c0088b0f1aee2ff40558323069e3c9424f84d5133a26542828cb1169e4d143da887f0ef652aa351c04300220994366911728a2576c3b68c570a6610ac29a800d0d46499c27b84d50b6e028c01381f706320c8ca678f25024a26540cb81a3169e24bc9a288cf2a5e1fc42088dfc8d47445ca2895db18ae00445878d7717fa1a7c4678ef3050a4adc4cd892f12aa21d434586a314c6351e76a8a52919f315c5fe869f28a2576ca7294a1083a10441c094870fe91b7e00882650d9a14d4021800d0856351c93384f7119e16dc36f8353160f491c05546df960e1c2c36f8d9e9b3327e44f989f11de6373a34fca0d1422184434f4c2993f60a145094b07837e05e40cb8d7b03462ff419187c905be2c1c5338a4514ae280c50d8a9d13d22a4c208868b02ae54f2583c3bd0e8230a47798e651b322c1c6f28f2113c936669188a13050a31b26a3c535001a010c0088b0f1a8e0d4c0554d4784ca14d4008800d1a8e2c3c0218d990dba13ec2db8d9f8fd20d5418a91049b33099429a80110d9a00346bb8b0f00861bac0bc8d8f939226e45d589cd160f1dec5838743185135de6238d4109f64c826a3c0110a6a09940068b0f008610ac36681bf04f21b8c62281791af61ddc27a835329421074467874122a60b7c6148cfb940630d654e89e9251a2a4a614d4a1083a2c1c483838101221fd414289ab13f2273c4f889ff19623a7a583d23118511b3629a87950d99178e14189c884cb178c29a8043002209946568b070e122fe4647844b001a249c2d68feb0f4d2c1e02185e304ca32b429a8cfb186a0044299800d124616b458387a699f700445fcce351f4e00da132c5e30a6a00445f08bf90e121f24647844b001a249c3d393ef08ba09940518319055a533a647c6e70dc609843d34bf997f230d6299845897f3148c2f1804317c21db429a853317c70044006842b12461e9c22e826527de028c2da831909aa2f8a5f0c535002238d4299800d16572cac6f64bd988b22f169f48b2b8f2e00da2f1c1d30bc524ae3bd8a6290ff3ac45454671870202422f1c87f0086004429a85e30ce21c24299800d124e1e9c13293ef06320d548578176924f1b940d081451aee00da338c0110bc614d443f80430a4614cc22c842b001a248c3d3845d04ca4fbc2da88cf215e19c2491c6eb27d205146bb48f3988e350481087a6915327242f4c77b139903a62f38adb15be17a455c81fb01d121fe00885630e1614d4299800d161e065c21886e50eee24ec1c7c9b9138626d44e6838f137d1fee5368a9314260e3e308838e8caf1f3423d81da8bc7367c3b284a30fd64aec2db45af8ece1faa2b1c2f11a95107651e8a410d161fea1c7cbcf11e5088e37390db0dc5082e22c8b0f0019010e29680110e06010c29a87c9041600cc01a81bf071e113c5718bed161e068c0a08795186a0bea105c0110e06010c3e48535071e082c11182fb0a661374a8c841d08423de226ec7032b2630d220ed51908421d846079128844714d43818223211200c471a87a68417010c0088535071e1c0c49e820b22fa36ec20e8fa90d7a1aec0b18f26883b14d46b68ae084170044381820b0a6a38d42998037209200321c7c011059b16545a1419f88b2067c58c404380221c0c0218033006a06fc10d844f246613d4166909308422b8c56d8d7a859b)) (q (ReplayFast.packedGroup 6 0x81e5fe82071bf923ce5fe8b0729422f1492692c12382241c52b8381146516ae2c9844f002a4562239ceb703dd0f0e3668ae2839f0cec4dc40eb808600442d58ae3001614b40758b7707861c0c384845908de00dc239948b0cf2073a237c00b000e00c41ce87a712450f0e64787c70b261162075c52d15c6002c2d5801101d61c2422c83c3039e11cc01880a90f4e0c7c0a286ea839f05040a181cf0dd50f0e2968ae300160044075870908b216ac0218b650e06315c38586ed000e0c8c1e1847300621e9c49186eb188e0dcc0bc8dfd0ff61f644cd8955040e0d3c8dc85df2015081e583853d040e09f4a4243c3864614b4571800b002203ac384845900862d942d587030eda315c38586ed000e050411886eb271e1ddc2168be311e614146ad87fa81d72b8c2d5801101d60f0c239803101521e9c18f81450dc90f0e0a081430dca073e216831881d70044021852d15c6002c2d58c8f08b2164c3e6800716ca11bc075834f06a20ab484b85df0a3a11cc9f08cf3091d03ae62b832305be002c6478459000e073c33c847300621e9c49386e521120dcc0bc80eb160e1f644d0882506d6081e3bd8206839f065c04587a704ae377421681cf078511be02185930016001c5b2801109ba409435e86bb02ce533c237938f01ae19fa5fccdfd0fea14f45f0d0cd1a8d2f163eb8995169e2674658899b12aa1edc29e9485165637f42088bc514ad2f6658387b725822c346f28a9c8ff72a7c3fd8a18978b1dec5294b2b925e4c0c533492f8fe24d1229ec53d15251fee5218381090916ae0088ae3000e002c2d587090a5a11645e2801100862b8c2d5870316ca1fec10180a9063e0c8c8098777165516ae008804316ca2b8c3fd820303f202a418f8323125e1ddc2d58b2a972f1d443ec40eb9432279c5008a9114864eb414280ea96570dcc4e58b07939a1fd44d38b710fb22b563a889c48b5700443fd81f901fe14b40058007033e52c42c990a50d7a1aec2d581410cfe11bc373492f84061fec0fc80a9063e03fc296800b16261b8c37290130b5611640a086bf0b26233e237867e8ff738d459546df9e9e0d12351c0231b7111e651e87fb150503a687d89b0808703a4021837300222b8c00586a30dbe0e6429686cd119e1c2c381870928f21db41418479178205940a08143063e471c2da85ad160d233e00886cd0a5a00d401981bf032e05045e0892f08f2113c5f6877709ea424c20188ce88f3445c23c94512afe5234aed868b0ef61fd46b48d98925f14b400892cd0d7e48cc2018777119f24ec6cf87f51352245c4e5900313791b3625286cc902b1a2c3bd81d288f3315c88b94512bb61f5c4ca892f169e11e43fa87f70822532c43f46df8d462b8c07480350066010c1b980110782068c30181bf0e161c0c384852d1cee1b3462b91171bfa5144aed86df2afe173c6d98a3a8dbf1f5c4cd8995122e2d3c2a0841108f11b363ca8b128d472b8c35191490b5a0e3a351c04315c60044074803500660f0430186a3062616b43f446a3871e16da301c4fb09ee311a1c7c5e715be2b6c10dc1f7063d03a6021955101d2004410d87030e121c2c0218ae30016001c1b9838f085a315c88b94510a5a39dc22c95db1bfa4fa437580a9028a0c7c1918f2518de266ca978955122e10446109428871f004410d87090e061c2c571800b000e010c101852d17b202a418f90130dba051c11881771ac6549210dc04315c6002c0748373002207e41ce80a90a5a1f1c3e482df043610b464786e508b211c40cb8141028a1afc18f8c57090a0c8c3ec899513422d3c41289c91f360dae5228e6113d1086e00881f901520e74018928506e6080c18f822d04364c1c848873c84370c8c00887c905be1f1c2bd852d22de128c1a7860320260dac3bb821b08620e3a10dc6e7161e05e4849821b0fea26a44d388b916e21a8c16387c118520a144fc89f3236a2802351ca071432523478046038f921f1c0058007033e0bec587819702c611ec0eb41f984462e5c58b86e481d3010c008853515c6002c942852d01d210b40fc870b0e061c2422c93e90dd60e740548179028a0c7c1a98d8e83f3010c0088ae301d210b43728b97073a02a40fc442d84c61e9a0fcc01100862b8c29680e9250a0dcc0bc8197028a0c7c191835315b6179c0cc85b7092207e410dca451406286c36f89e883f307e43514207919e285a0fcc9c90ef61d0c34581d38e4a53fc3fa40e9a3ea07e410187eb15aa0c7a021c52d0022010c14f8535043645f40e98033006a081c0748ae3085a06fc385870904fe0a0c82e83e0885b002c5ff829f1af6065c91a84cb05060d2622790928507205488b4207806a45f438181bf05063ea435e86bb0282133c103860285071e546f68e3708a600320e9c21b0022010c14f917d0a6a0a0c7d4834915c6002c0e9870b0e12445c22c881512460c6412e87a683a7004414f917d1f520d2462b8c8f124e10c43d3825d06320c8c0e943498e061af435d8c8f07ee133c00692351b190a0e10d801100860a7c1418cad17f10a0e5fc87612a59086e02180110a6a45241a48033006a1b34299800d04361db421685b701462f84384844f17da06fc22e8d77161e1ddcaee8d7b08062f04191828314ce2a2c95c8cfa8507315c61a8dad2bb63c94345899b10ea255414194850dfa273a6d6ca911432) (ReplayFast.packedGroup 6 0x1c741ba86e913ea29b44ed832501511ba61ba86e90d161b944fd92c102f20c9445a471d942627ac4c289d08dd30dd45828c5f0f8610c445f8be70dd106e66d68d4b1a1206e44f88a4f1f6e275a0dcd0031a123de47f5868b13f62a0c4f092c114260c948c1851306ea3cfc4bd8b9311ae1c743918cb10371400e68489ef13aa3edc51e4feb9a123de47ec89fb13c2284c1ba95bc9fb31d0c6834f79944e28a44e984f78a2613da6ccc52700221e7c31e87031ef214cc6cc4fd785da498a6d6c70b1b593de68e481a115c53d6614282dd14293cce5438a8313f23ef44ef4c0b8fd2302c3f24f2594b2291c7998a609e432a1452e8a4d292629aa715ce2b14b93c76018803503f24a6a787c19d242d3c061da93f49de71d444f34eb7a122483a758ca9117522a5a389c7132495399638290309c6b567c08288089c631d144ce896f1b9538464e389b5264a26c2701c4d5069d12ee25d84b70ccd066e386819a9bfb2a6c3458a909b9f27fc6c48a009b7729aca568a828d431a4c3504db99ef640547e1416782ce1af26dbc509004e1fac11886bc98170ef46054db3846a3f62679d5b10f691d7613c8cf30d76307c3ae4aa5954a0032692c9e718b6290a586cc5716e225ac6d9931f1a4a2c34aba4db3953642b45484dad8f3e066a6cfca3314123cfc4eb4b5193f230dc4f84985930a2d447de4d998c82190c3fd4d8f822a0f226c6c3fd0dc535de5fe93a7133a32c44b78c5b1d122c344f04d6388b21b8a5fcc28506762fe26a3cbfd035625546a3897516e241449c24d4b876a377a6a3cbfd19f73a243da87b723b64b047de8f5d13bd304e3458c1299870a1c5c94caf9c221322656c2e71361011e19d8046991b37fc66f89e297f33d648284be392ba38ca3d0c9550f412f6637e90be978f16445c44b3f9a12266c4568b3f13652f1686e89b6972325748064b658ef2271a59fc33b05452cae2c88d20960f19045ce4aa1920e00da497c70f167d249e2898fbd171a1ed2491c3a51c61241e321908c91e71e5c0cd47fb88b2088a366cb191d2a05c401284268c7f067417891551a95176e50e89d3145a28bc94789ec842f09e41fe8222815b004410b80ac8bb349ac4c445d39442287c5148dc5145916ce3a086bb18ad16b63cb873e885f010c2e9842e89730ecc051442f80860044217863d0c8212e43848ae30b57002c01b84590f3e376a2d4cc2117c2275c0ab89f089ef1d0c61084dd971a337a25cc043085e19040088ae3006e2bfc3cf892688a70ec46ef442f80860044229842e88df2e7401b445d8d16373a229c3b1239d10be01b8011173a010a215d2c1078d0f56265852087871e7422986e2871f2e7457f420791721f8a054c7431e41028e01881248087010c10380a9021a380c0514283991a1fca051c043040e0434054863f0062028c0088125006200cc3d3800b08de3c7449342078086004414185330a6a14b4103800d0d9a1942103c5b30a5a14cc008862b040e2b8a141c0a300860044141829f22920e641cd85a9006e523c1c784fd1fc20882141c0a3008600441e1870b0e061c2429985350a5a16cc006820708fa18ac0a28283063d0f0e0218011044200dc0fc80ab27910c560d789210ab508de52183811431088627e85010dc5028e0218011014614d4571800b0a5a16cc1038031021a511c3d389271e3a248a10bc4d1085d081e01b81fd064207e4131870903ef11646ed41b58fae05963ed8751263104965c8832081d7095c12986e48157096412e86e48147010c008847d006a00cc57185b30346438a021c011008603ac1e18b650b2e2b8c00580a301561c0c38494790eda04941b98165036a1db462b89cb139a386491a86ed0caa536c3fa89a9134e26ac4aa8b7119624c7c3da87b70192141425c8267042e1a0c08f802703ee08dc0a489c517c2176a0b2c5df271e16b491a821a824b42540da92350b5502ae0058011037e1f243e38141028a164c966842b0eda02ac1e883d5046e0c7c9c784dc815706fc0a0827929aa4e3c22e40a395c6002c008804301d60f0c01a803316ca0884385870328f21db409280a3036a0d3c05583c10c060bb42db82b3056a059455041b5893e2f1a051c011008603ac019803515c6049411087090e061c2c376852d07862d9410381a30c0616dc051831506e60c5c0a38149090a37f42ec853d1de6315c0da8a45265227a20dacdfd0bb214f47798c5709ee06d4558899b12aa2fe22ecc5d919862a422eccc570bb22914501901b13d117663fa89a9134e25545b8931f263213dc86689fe89ef315c4d3948716e210445588a32862b068c00382d51aee13c490e42078022010c0758033006a2b8c0928b6507860884381876d001651e4384870b0a5a135c1e082070b5619e40a383150b6e13dc27d86ea8b570c6418d81f709bb028c2da8bc7004d081e2cb8179028a35ec19080a3040d04969c785ad03ee530c18f83c10462068c09242218a5a2b8c00580070022010c07583c3006a00cc5b28597037e09e40bc8197034605040a283c1064235ec05185ad0442137481286bc8443135c3b685ab0856081c5e3834e840f2ff41918c570ff61f644ca8b4f133625541b8820d040e23cc110853d125e32bca4242218fb226744b78cb113362554a508bd91aba17642eb92c104425212479c7d9132a2d3c4798b2b0a79)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1abc2938011065a1c0c21785dd015216ac3218a2f120e045c2dc957f0332021c3658a351e0a28ea365d419139652343a2928a822f149c00885dd065a1c0c35785ab0c8628bc5718907085e045c3a085b30d7a100c0a481690d9628d451b8a3b148629042be8cd88d97272c9ca9433239a52bc4cd41178a4e00442d5832d0d5e190c517890701c61c0c21785dd0b2e1b2c51a8a371476290c5208a1d140e2bac2be901d051a33640d7899b132a100c4a088c1231a045c4f746cb8a4e00442ee832d0e061abc2d58643145e2b8c58a8b0d0eee04ac071869d085e1b0c66e89cb0fae266c4ce89a1122e22b445c8cb1104a2814365918d127627242018cd88d97342419586cb141a284450b89d113d60b9c13a8ed11b5a379c6f587ba8d970dd45829131139e1b2c8404a05944e288c502914308061afc8c68149227e27b266eca651442282c4ec832b226240543ee4b15832e058c38986bd028e13441148772961b02a429380110b560cb43578a2f0a6a14cc2ee87030eba202491c93072bba45f47d486bc945f1c0c5f68b1504451abe19686af0a4e004438183c3037e2c6429a95dc8d5f149c008832d0e0614cc29a819e8c87149c5838010865b14b47ec890701c61774293842f002202a44028801076e0cb481087090f920b7c62b8a2f138638e42bd84610eee1b0c80586af139655cc4ce8cb1161a190c4da4b0d9ed228a2357cc5720161c244e186c3189234243578fc713690cb6293842f0bba3f6448380a9100a0edc008880118ae28bc3bb8033065a16e498384910a6614d45868cf3041625d45fe8f6e865b149c00880a91002177462b8fd9100a0edc3bb8e77085e241c51780e30066165c6d98cdd1fd614cc29a820b17fa35dc248930722fa47f46a38ef102924124ab9899b133a255448b8cb112de2f842a08e89149e1014196504998ae2a446fe90c514a940de3858c48a04350fc4de501384ea26c2517d01314691abe5148a2f0d5e56ba809ca3b1482287451e868b15d5402e5328a631442282c52f9003851a1a2c8c44f6f9a4a316c2e789de86070c0c5324ef1a70643626a3cc571a8d0ff61fe84589a8f351c4e54db394ca297ca608db3148d35de20e8c57161a25d46bb8d249ccb1c245f64db38df63bea66eca29145e336c50f45dd8a4e00440548801100a2e743c98fd9020a17742968cdc8bbb1c0c77885dd1ede066266ecfd91cca149c00880a910021e4c5ce88050a6614d40068b0f1b66179c66e93ab0a42424c8014cdd95be0d8c66e50038a4e004405488051fb20edc48385350a6600347328b0f23013fae508828d1cee2a1c5418aaf0d1613b2679ca6314be530452386fb19e642b27ecc527002202a45ce85ab006d39962938011015220043c98b9d100a2c5436d852d020a1f1c299845908e23f647328adf03313f66293842f0152301c402801110021e4c58a852d076e1b6c5ce853308b226f407186c3136e270c4da8fc70b7236ce3f287e91b664c1a7e3c4610f8e15ec3e482df0c870a344df89c913722714345874309da104c3214f699a92274a718ce3121952e465c88c729ecb28fc528900d13c538a67148a0a9bdf3d9454248f391e628ea362cb5711561b142a04b1b9ef653f484d486b8f0637ba395c145034d045e48b94e1022d0cb63a28efb1ed2142c28984171636238439581eb1075045e48b8f071d861a64196880d0a2221ac08b4f798d7640c47d44d4b94aa117454841bb906620bc4098d4b00e206ea196c80d102620bc43181e5065a026c1864f2d9f9246da6cac4411b293bfe13987490f6d3abe3db87b51f8e41ba6f7c18b220d36b6192828706ee07ac7968e509b331d2413887b69a9720ec40680712099190e146887512da226c44e88230f86209445f83750592352c03887270e4a07ac0f68e230c863656307855a9a970a341ba8d951dfe190a61bd3a914252fa64368a2c919323245204be7832e06fa557ca5d155e2a0a2d5c52d0152149c00891cf04be149c008879f006200d457186e50e1216aa575ca43140e0a34ad748f3946645e451e48c99466308451e486d943e308451446138c262322321c64315551d3e3a3886c8dd345bc94846439f8a096e8378831064e0f1a111c703044502a657580a90a4e004412d90428c830cac895463da38228ca26ec70b11e5096e29380110f36190c320863d04be096c0fc8f1b0e7e1c248cc40a98a4e02a4845801086df0f741f1923510ee08d406b836e8337309c72440a99b3202a40cd89b10dfa27120cdc5271b3202a4008819b09b913de6f78a3c89bb36b45fe40a99b3202a20dcc2fb1e8502a64e485270c7a24ec29380110c7a10bc75780a91fae18140dc84dd136e26fc4dc89c517561e7c11c89b50e861a2c1ba828d0e3a21cc4d889c311aa25dc3a78275184a3f2437444dd8a4e00440cdc79f033506e67eb879f047236b40dc84dd14d628dc5368a4909ee276a391cb8d186d137626e8a33147a281c208868b0e864d9a26ec4dd1506293c4f092c114260b941ba828d0e3a23544a18977226232ec61b900d252a2a4238ec8b9179a0b1c5f4855a89bb1d0c38e8a0914222744610851309b91c763a1868b051a3f643e1887510e629344eb8825128625dc3a7827505ca309483f86e99bd6337a0dcca1d1ef2287a054c93b0f3e18140dc8709136e36b48d78d092006) (q (ReplayFast.packedGroup 6 0x416e99b88030a022012653c0b311db049c0704445806a0f021a9d07f0b76463c42c85a10b3e136c04c83ef10c623b47dc844484531ae42aa404b86a61fa4025822901521794021404b86a61f9c3f484d32322001c82d8ea7004e329c0259210a0b7008406e905684530d4c3f387e909a6464482d82291a6a009c77880dd0286415a8cfc5131d0d245648a8c70a33337cc2644915922a344a8c8c3530fce1fa45a085090ed6034c9c1816929a1463672f83ff0dcd461e4e289bd136a57044db5181942e3084509517d85ea22141ae8b8f177245f45fa85930e2d45f68be83df100a03646f0517d87520e9c82e83e5045e09fa847d15f22c6423c01b517b8ea235ca357c6330d5d45de1b187e6a2e3293c3a18a529afb35f452f516b830a4afa74cc7c105120a2c4098e99107e1e44369515d8ef238ca79cc75f1e711ac63588f54a2b334cc3f64d7786aa2b746bb5135830a1fd40488fcf93521f047e7512b8e221d7c1aa911496f70a1c5bd4ceb99d61b5a73ad02d0c3639d2654c61b195144a617782db874a0b6a630cc6121f1449e30d8c6ca2430e7c18d4e8380e22bf436b86d50f063a0a88fc0df0c013e4e22883fb22b12b2e53385cf153d05f6173827502ae0e045e9828518da26a45c9817d12aa22b443a833706723e4c153868d159544365dc888522130ef42fd4f7d8e923df259ac9c50b763b4c7869109082215044e68b570c162cd2884ced313752d8e17a859b16c6068c2ec4835906a1fca5cdc45118ee2e6c27a8c8e9be347ec6f850ff9c6e438e8f686e6a0ab05b435c9054a1b319f434290cf81b20482866c2f11b7d1e2e24b878b0e4942ce2c982f289c7424406f86c1099e0fe4a5480268007000c01e8b1f0b42138c24e4115822a02ec1e750af8b02475a40fc7d7103e3aca560cac12ba117fe01085fea13737b4842428386460a0a84ac1eb0611358e3bb86e284f3363413c8d62a11b16fc4e54de39bc62a7a826ca6b14e616fc53445d9931201242ec50498a6614d400681971cbd40864de85bb1381407652e8aaf19ba150280ac7410fb1402e30d89c09fff27247fac68b13893fae50390b314313f6e19589b89fb30c7c18c81051ff53b961b9831915a12b267ec8ac895a33b9456893c69fb329e453f874b14f93f1e2e289c09f77403c2a28f6f94aa10445484f698b8a536a564ca7914b6277453e8a4b0d16104437f8ac89e17283c1c08a389bf32734785934113963da430285b71bf13da63f989a716e244344de4f0ba6c626f470789a716e244344e54f059486171451a4ee9830a10e43c086d6840f2f4c1c0820713513afe508860b141d383e6a293c70fe937a64fc8a3b14220e043f14db394f6182c5424dad8ea643fa6bbc7e90ece34ca1cbca990dee286c0c282e3050a1f5c77d899b11720e5c50d8a99030a0b2a6abc1411cbd0aae21185910aaa015435f814905552ab60ab86fd0ea22b0210ac43508722ab20d9cb230f6e04b410a81b302b5351e52f8a790b762a0a679cd8714fe2a242dd8a6499bb3c344e143558fce1f941aa8d32999b1a644c14ca38e161f22597c70b0c7d2c562dd8540961b316c4d18d448a7b14f470744ab84f212aa583c10b0c95194640d88f10abe156c42d80030889145e225841b0911111e01385091aad106620c8037088e145a325c64b015219422fdc4d30bf529d653a85428a2f145c2444a759b0e16ec53f420f841e29d2581c953219a2dc4345954f185d1c1638286ba95d72a4c533827d268e2b22552c7e5099a1a1a550c4f50a021a12517c169210928a617a8de8943b0b940c28b0318e522161ae87e691031f9c3f2860f8be238ba0c7c18f11022214407802f0c1e10f42ad49118e0606fc91c487d867609d47ff83c690db0cec1c08cb30186268445688b9104a0a8c7fa8f9c8c7722e406146279d721b040b781690c4e479a316c1790db1177e054863b0ada323a2eec87d122109f6533827d152506663458743255e3152054c5dd015218b4400852700222c1cac781988bbb02a4316852700222c1c2ee8aa08333149c00880a9160e18b42ee842f299a3eec7858a29033228a40548fbb0a4e10bc31680110bba3c2c2ef886d10021ddc58394cd06ce14b462b8a2f0a6614d43e38593154a2ff450e89b8945f02a43168527002210bca66836718ae3eec2ee8f0b0bbe21b45318a351416297c3458b2f21b928a629380a900225334217862d06ce20043bb8fbb0bba3c2c2ef886d0dda1c2c381830318ae1c243618a1d1482281c7568a330d16570250ed0dd24ea266c4f289e113ae2554610486d815218b440087770a4e0044583842f299a28845168745143a06642938011085e02a431688010eee2884a668a2d0e8a2874583852d145214cc29a87c70b2621b450f8aa512a61bec4ba95aa943b1bb438587030e1256ac5c6886c8bbf02a43168527002210bca668367139506665a181990b26177c9c78533084e40c2383c707194528160728ee893db0ebc40249078eae3f6a43cc169094d1b2e1928ebf10f11abe9b58d9a8bbb1e7c40045aba6f227b208bc57b1c7239da054c5270152004466a8116865b333451041178a5a149c00885dd065a1c0c054875d085e16ac357811717e224ec29a90890f3a28bc1db8ae31a82068ca07859b0b7245f47d486bb0806272ca19899b122e190e2a089bc822f) (ReplayFast.packedGroup 6 0x9f673c908283671a24205841318ca353c3bf88ff10ea1fcc09b89a7118625ac2d0859f008a13844098895120212743a1847f1622305c58e415b826e1bbc34485c30b8e06cc4198f1111061ab40ad829d04f906ce37790470eaa06ca14dc28b052a27e40258a2684fb04dc0ad828505360ee40c640c7a3ca2972024c70b0e220bdc02480c7039b141c3078fb2818f031c699836302d72b0c8bb40c7a58e163c376804b13761f943a0918680931c2c2c780110e220bdc2bd82bb12fa031c6a681c900920ba452740c78e16155c388858f12fa0aec00886550dda0bdc2bd87d316fa0b641b981c925c60adc71780550be2141c963816b274a031c3fe89a9122e2f34632957d2af23b74174416b95262a743a18aea818f186c9d28a5b018e292a024c557039a1c2c00886550e221bb402582f70fa64d0c2cd8b3102d60dcc03781091a660efc0408507006a012432982b523fa1a0c2828b3b04fa186c9d28a5b018f29ec0638a7884fb2a6413e94689677155c98d855f274a2cea174c70b0aae012c2bd8a511496282452b861b0efe0734a1591111cea05e40378b30839b0bdc1ae82e9056607340e483dd205e2cc24bec2f711ba18dc31c897d006d23764408bf110022014ac6879909ea0ef47848683212217c48ee48659286250448b8b711f764514808485794aa293c11f8a5090473c4c00b43c194a224545464353863e0c6408283c0866f28cc64b8a3e85831dfc83441cb90b2199c04c84d911b9028e05181cb05e226d20e5c9c3039626f429f88230b7235840f9c9c5122a26ea0e5c0a3137a208c2dc81cb142229ac5ed82f11a0629346518a8312062a120e5c0a303e6072c3858e7c83e72f6c4da41cb814626f4411842f0b7207cc53d8a6f14a228542898e871a06072a0f9ce77085e028c4de88231b0617e402585b903e6292c5198a0913e229241788d030f92293c37682c11286250449f8917179a2d3c2a18541204e102c037883505ae0ebc52b42c1a10e21648c785110a1641bc19b891312322d3c48f8af31962409c823806f1bd60b5c3c182c1075e52fa19bd18f0a162164288906f0d123c1c2a0840b209e0d4c8238955066d0d4e418818710ae259403a889d204d0cde4bb90470eaa0cdc42189510f6e091c48f885b204d07ce64b8a0d18e2250c68189171a2629b20e5ca6d192e2a32051c0a3137a208c21785f9009616e40e5853f0576270c4d989bb18e2250c4a389171fda344c4e287111ce5072e05189bd1046360c21785f9009616e44e189c7136626fc4dc89c1210e07cc64b89cd13761c540e541f3850a43e40f98e12839710bc2fc804b13660a144df85b91386271c49d87c905be072c1b983b3076200dc26b8353139238944e286ef15da2d5c43285430e8232943624aed916e24849dd8c9e90cb254c5ab886486a71a448b441cb885e17e43e482df137e012c4d985b9138e24ec40288030a021ddc32580e32b3e38944e286ef0d123314220843f03960c8c5768f8a83970a1448d805b0d8a257c57b910681470aec4de88231b0610bc2dc86c30e16328c3e3857b24d616541a992710396200c402879d0c96041c29b80a287870ef43f341cb87660ec401b879d17ce4a245ce84fd09e60f0c94c81cb17fe1222938c70b0f26335426e9043021a2fb21a9c42f05fa27344e089c313722f4c4d489a7135a2f3446189470b4226fc78a83530ab549ae4de88231b0616e429f9267139a49ac936c381137149ae3fb89ad128e270c63889ba9a232e7c6885267973e2bfc688c8051bbe3442931c9790ccd208e4de86051b0610bc2fc804b24c620044f688050eee098c1d9803709ae1e743cc88232497270c4e08607137d208e29f924b24ce208c4d98fed936a271c4e482851fd9499e4da89b313860a14a7089b9138226ec4e389c90c1a1bd47cc89750e9d498e4e6842f24b3270430589c2a49714fc66e4d83885e27046c189c2a48f306c6014d83885e17e40258b771afe134c1a68d8306e60e7c1cc89c7136626d44e6877f050a182c3fc8e4f1352272443a8b41287948e630591bca46748d418d5231979a245c73b8f2114ea4fca90eca6714ba296ca60913ca4370bb45de816d2432407c5dd856b01012eb68e58bad201d4866176901f006204240d4859aa42f080c18f52118b7e30346b9520f8d26260a2cec7451b9616743ef51fd87a649ca8fdc52b0a520034211871281fb410404080fd01c147e60d08ddd0dc92dfe35e86bb02de2dfa8fbcd330cfa141c3f284cd0ee119d65ff8675090d47d601b81a708f947be1198172a39327344e08e75137d3c6e3c991c91e3547b63058a5ca3cf2a4c541860b14f14796a608666873b0e7418c51df8dca06fc3d3502f809240ba8eecac30ee147663458689139253344e351d78ab65784a3f8a46a3a72a4437e89e69be71f3492b8df2a39f288c1468a0c8183182c6c991b90181433e867867c9e1f0ed41db8f0f006d472671f873ea38f02a48e387390e6e478c01291d4a38f02a43b0876323aa478c39f51c18e2218fa5e7c61b179d46e63f9824d0fed46de3858018a36b144c2df8efaa35748548af9161806e18dc8b050a9a2fa2cda7f5c3550a1217cc1ab87e89b57286c5038feb15a242a470747cf85ea1f3a2a8c6bd0d76071c2a884cf1b5538963af87e50d76133c7124939927227128d2c287136d))) (q (q (ReplayFast.packedGroup 6 0x191c2b38aff0c8a458c400877708da1f049638691264a479450b446d982614944e386470ace2bfc8b1864510021ddc781846d264a37fc4d991a9136911b62368dc913f227c44fd845d13fd3726142898112a237244e44f038a4a14bc55494c1141627cc9789347050a260499f8973264a35f43da45678a4a4854609852d1bae271c554852f0c8e4cdc97593470e82159c4de89c7287a3c0a2b3d2151826191c3138fe922b6159c4004f039a12341e4dd8d071389375e296852519e62aa429792151826191c4e38f031a160ebc6808645136620049a38777200a245c4dc89c9139640ac6598d03133a40746588dd6a00b266ca1989ca9e07149429689c706e64014781535d8e821f5a9adcc87202140164da83cb136622e44568cf313720a143f18af113960cec64082a5196600ec43a89a11016209480253478dda1bd49ec86ef252e293a815c5db0606270c4dd93471395191e323864510093c0e679899b1e05191e32388049a970cec659899b115a40aa323cd4b242a2aa42b38647006e200c3e387cb1bba074417d53598e8a46d29a9d35313854d5650889df28aa2a1a9a9c9bb268f43244e45343955207fc5614d4b8a6214bc40286470c8a15cca014c139826344259fc9bd083a2cfc54d8d4b15112cfe59f9430a503342c22b8c46a277115c03f8578982748545cf8d0b22760bec3e58567242a44ec17d87cb0b161f24381904b24ce20043bb928118262a0c3a18a86a50314b489d852505f61f2438189c10dda19544dd92812657302c88492eaa503272c62b91b4a2772aa4385913b161d48566869113250214944e192150ace191c32287c70f9600dc37682f922be0e9c401877713924cac4fe89cf13e627c44f58fcd219234241508a00a657271c4da869123530a148d45215a50226d4940880507520e9c01b916310023c643bb8525138e34248f28dc3258e26044a89215139147fe8ff89faa42b26f46e4cdc9138947966ff8cd72353260c4af8c731361444e29892151b36162c31991a922264792940cb450ace2fc22f8c5f10ed614243b4932b1a661fa406b92810d0117c6292852f26561f943f385f1289234ca99fc9d914c629847e68a0aa65714942968703138e270c4dd89bd138227342dd92a88c4f4c9429284e38c4e138a994d14115513cde99285250ebe1aec831911526a2012c79b53258a5e2a9c292871102c614fc58c5323996221ca411cea905ee208a98ec52513794c6e051922ea627182c6b75311956a26d2916c49724594c26821879319aa0434325905b1bb213f4623426f8b1e09bc3e55303850e226a700c9c5136238045bd89b2a60316044e14e9388763a4c60e4c3f85ae30fc16a52eb8fce34bc72d52e786ea2cea8f6d1ed14b54b965378cb914e14b769df8a66a5b7280c5498a31148a27a45bd8a98a5ab29b451189f5146e276c5bd8a6ea59b297c51089d914c227cc5bd8a34a593149c0084c618b7631824e9c9d3050e273a962c9e513ae4b9c4ed52c391724baa95fd0f910093bde77b89faa577200c0868800a5732a1c5268dc514b946968d289b280f301e400652b788621b9a609c58d0aae2a1c4fc89df149a300c51d8c13144d4ac634589c8a55f0bdc15a52ad94de186c53d405780ae29e25a8c27513e21c045a8525fa51a26ca8ffc9f1184227ca8dfc63310021b6c2bc50e3a406008c06c91be9a1b422c5cf8d0d1a2134669358802910f497c16a482b8d2a260c09b86d484b734644de41bda1c61b8a009c2e506ea09d449f888711a2463c42c850b0a22096c4158aab002606040de51999f7225e64bc900c9f2f0d743f64ea789b23e5a2fdc7e90bf61f9a1e1c365078503761ae8e1d01ba3a9a7b0d0f911b9383623085949a03458c8b28d008ecb27d470686110152280a271c76509c53c8e3038c968e0f0bdc0b6870703ba08bc0b68f60899346642648579006647fa63bc58d0e1e31dc2288f2309ea13228a8c00b22a14aa63058e04a53338144dd529585ea386a72dc7e51cb61f9a8c8d29106c60d942848b40a2b305bc8ac4b419a661f92593c0630571189e8c8875f0a0e2d0459380df0c4d4a463f387e90ed634ca947c06300194a263b58f6aa1f318dc87c500d8e024032938c8051006567c935c5010c9547f61768fe7110248fc89986b50e2d479658b8578a3bb32a452c517787ee43fa8a2c5170896148427a8e3699c7018c05082b50636038417a8ce282ff1c440bf8dbf0d7e120400b4f3987be0f9412a827e81bb03749cf44e38ebe2d043f280df004e08c42718f5a8ecb1d943f28b01099e3ce2888c9a30fe5441e3878446a1f318e401b4e5f8016397a844c28109f61ce21cbc513072d40be10186bb15d60a048524f8b948a0cec3a08eb915622684412836b06e63db66b68edd81a2511a13dc1bf0dce397c996827a9cf3001c622908909fe1e9a606cc0d0fad360e38690b09ad31bbc3c092b10f6932963fa910f134e17145b88b9714f11116019844497ff27dc4f78a0313d627d44f9861b0b8a46ea59dc28d1a3e37d2575c73909f61cf2480c901006a080418c8263158714bc296897d8e721cfc26384a8920325f448082b292fb25f41768ac304062aa2561c319063e0d4c0829163006d25f65e0834705ea240611282b5063e14949a046ad9ad22f4a307c55b0c0e27021dcc3ab1ed90ba60198035077d) (ReplayFast.packedGroup 6 0x440548ae30e06002c94b816317ce065c5878713011611d43d380eb03ad05ee29380a90086302c293820900d605ec263c4ab15c1082601183bd2a2d05ee57087e90a4e01ac00882350152010c91d80270a5a4c8400584c70dda1c240bd888111f61d04302862b0c5e1164710803727d22b444e693ef0eee27140a487fd2562313a0bdc5270022002c05480432476009c26394790e121bb4296817b0ee22b4410489cd0a4613543a0869f22a60b7c156814702f226dc7ff8b3a8a47148c6e9803318a5131e26384d10fc91dc605480310c9a314a263c527002202a4021852d00161f942668fe70f8e1f2456882df055a47e4104814702f2131c40f80a90a4e010c568801513861dc44e6481fa08a23eca05862b0ff51dc62bd865515d22f42263ca0d1dae2cec51144ab85ee2a8a11ac7e50a4e004405484c7042e1c0c3b882350fd1085e10b8d8d0955085e27d87a72b5200c410b4797815227323b4c527085d0e3e1c788048e471c0413a87430e463ef2286d22f1a6a1dac28647299fd64c6a027c3af13da200c280959f0f4a482412e88a506420d5c02780ae8db7273c7e689fe8d0b27bc14286308ce322e443a86912b4e28b2322c25f035918d632a813f26724e2c50f92a9144918c64ea8fcd148117c63bf86708bb71b0c4f789cf14063bd41c091348ba30a1415d86c323060e048818091067652d40c2910f0b8a27720f9c701082207ca2d4c4451fb22b0a2bac28508b70b9c436421985ce2acc19d8aad133507ce3a8881e80ff01fc4e1846d139a2aa4296852513663c340f9807f0432116c3bb892b0efe29842ba85b91c3a33ca2baca5b23da031c4a088c30b3e1244589925b144246dc372445ba3da53045238f0d08b62e64063445ba3da16e46799149144238743f487e5050e298c5b087411c9e1da45308a5f16ee14f437d868b0f6a2e3435542198a5a27045548525136607cc22d860b0b763c3409589bb136231c428989431282251448b88c3196253842a08f070b3e10142068005101a241410c882e8ad3052458c445b8b7614942978aa905f210240fa8913169e116c30585bb1ce20f0222dcaa9161e15a47f744098e224a5a10cc7011efa08643c2849c83e726cc23685250a5a10240f9852d0a4a11b403f8409137615d4992845a8aeb27346798f0d0aea3a844e589b925fe32ca2baccf3146a47b453280c7190e32ca0f9c9cd137a27042dd860b03e514f60ab89b088b7189c292846d081226ec29689cd1e1a26e44de8513138226c445485bb0c16498c806440980fe270a196c38b1e5507d678681938a82096c4e2407f8326162c3e582f9168a2dbc298807f17ea1c5c0fe81f50c6215d20fac45b155200dc0d08147293607d42b88d3324060f643f441fd82ee19e4487407f8b16064c22d87cb05f20b7c5b786ed168a11b4292852d0a6214bc55484090e0601fc2b88631006e4fa40fe8797065901fe292853100fe1bb42968aa90af215d436d8037268607f4196cc57139626c44e0832d2396266c4ca8955169e2fa429e85a9132227fa22dc033023a18d490144098a5a14c4297807f081215e422d84f126fe1a141ec88c7063640d2204c52d0a622aa4318803703fa40d21cdc38907b2447c58441fd83fa0e6c19092130631064e5b786450c6218d401b858b15521024385871103263f1c3e581d1028e2d1c0ff81f51a66302a204c6450c6218d42c5846d0ba21c5c2f884088ba3191431886350ae615c4298852f15524fa41d18d410bb5102623680370ae61814292852d0a6214bc5548717206a174420482fb250a500a2e8c52d0a622aa49a183a3288e484c6b64409a06a07f420481471b624c5c6bd4409a06a577416c88e51a3a1ca44e089a9134e22e45b888c308120c8c18f80870b423c142e2833b13e5102668e88e5081240446e78f050ba229826d8c6a3204a3d6a322cdb105a2162c298852f0c8a15e4a64807e9f8f11b49d84f5da1ee290a735caa921a61fd41018777158611146aa4e01a86a2a5a6d8cb6f0b160b443858cca8bb7162c6654575806644ea168c58b08da176c2ba8db1250a115c1684dd793fe27bc87d89fa8aeb2aa42c58d410aea01f462385f38be6372655084f5219d36c62c582e9195b17cc646c0ff2405307e2e2887c9827234c73545ab8b56273c99389fa92ff1d6419e8f4a8d5f26e465689b28cfb27044d989b70b8a2eba323c019136d176e2c5852f0f960bc432282d10af201f42ed85f28c0338044db45f3a406438c09045db8b161f2c16f87c70dda11b4292852d0a5e17cc33e86810a0a13bc28c84f52a1649cc0908717084e1fa418d934b1372176c7e3938a8be7162c3e582df0f8e11b4292852d0a5e30142f981210d0a132c38b85f10c0117ce2dc86ed0be6036406980df0d0a2a8418d850509de1c5c4dc85dba69650cc4ce8cb10bb61cdc3a08c8d1df6337c3bf89e88bb74d2c60f86c10292271c6d885db1df62ebc8e6464588b613c401990d888db14bc90a8c130c8e11b42c586330d5e20043228d0b09fe0b42322c633240245fc99b943688db14b429292151826191c1b98dd7138e11b468583af1a02191497588010e821ddc2b393251bfe26e46e4889312fe20944db8f031365224e7198f5d11253c0e72889b09b9327e44ef8a2718b632fc72842d18af20b443e54567a212302a236cc13138e)) (q (ReplayFast.packedGroup 6 0x1f2433180011d721d7c3a0877105ea1f1c49788030af616344de85f919e649ac29b8107020221fc15682af01c121fe35f8403083615040068917164e266c19187d926dd1dc64028062894b1484279933724dd019e331876105da204484f8bbd203e014490d40639d721d84252834f00ce0bb461d8811056a018c90d406790fe12943318761069e000475c875f0e82231c554877100ce24ac4e68f0b121e28b630d8a0d070228da487c8cf0efe243ca75492b939a2446467877f0fea243e4d389ab16e232c447d86f71c66349451c91cb146923ee4f389d923962772467ca97142a28fc53092a5255a46ea114c6f719bd019e03385ef0b1e08a49b14771894a1d841a7887f118e2aa40008eb90ebe1d044678373210a1dc2467c9cb1bee19243a0831b0632028404e82010e6a1ccc00680370a520ffc679893b0a061f5c282899f1d0a270a463c20302d20d4e6b6931706a521fe25286630ec20d3c75c82f5178255241154771939a18ec4e544a59d72129451487708f4f2f7ca064771894a000475c875f0ee20bb43d34771939a1d0456887710cc624bc6ff89c70a4a4c3c4d489ab0efe22e46588eeb29391dc656889cd00ce1d042f7858f125e21fc2aa85251bfe14d435986b90f9a48dc16f83230fb231bc4cd8995255a22e45a7877120524fe243fc2f702ff05b40bf482793c6277c4ec89d71c0a207e4ef860b13b912963af80010e82198c25287a790221f22252c2df05ea0bb456892cf0a6a1c4c39884a50b8a277437b8770894b52d4252477193ba289451c877f16191cc69528a608e271f5ca6d89a11db620943bf8a2b142a44c44f146ff8efe4ab234fccf31bee18eca0690df25b908ae1f2822b07bd18ee9878cf317bd14d654b8f6318d23802299c6f713b9000604f85330a4e0002299c2790e0614d429982f5177a2b82299c2790a4e14d4381852d01521d7c04f8eb90ec21d043e38fe70b2a14cc006816927061afc2388e370eee1cc46fc89c284f3149c3b489b70152027c09f809f25922d0c13c852d0b2909e63af80a9013e4b245a187690e82270c6c1858d1396273431d85cf2882184413c463ba5961f5c4ca8b4f1ba918be3eb89ca8c5328c450f8a27215e288a2d6d28f056912965108a6725ba282c530828d1b5d09e651089f314ce4b741988c6e813f14d404f411b86d2038204fcae102361da475c809f0a4e004438185b50b5a1e5492d81be82371d8c9c78eb90a4e14b400887030c5616dc252873104f232d471b86290b26050401b86bf0236233a315c62f0c5616c42d6c03703fe16b2314c00b034224422f3d44707462c4a2f0c0370f2a2fb212ac94d1e3508ae12a822a86f3186c1bc90288bbf1a0434386370a3d174e2df92388b9b18ec840453d8c22244c5ab8917169e2e044a08d3f1a7a46e47aa4523850a055c4c085cc8a130a140ab8ee289ab1e4c82194cd19aa4c2495d83b123ea192c263c4f9162512ae5da82a289433cdc07544558016115487f4483821a07e2216c451188a2aa21b1c5bb08221bfc60c42658a7a1aaa10bc8e111ce224441d801f163a183479a420b8b221f2a0edc9ef0702280a021c5270085059e5a78e0e80d746cc4dc40438a6a14cc00880eb18ae01ac38580a9008600345f38197161e1b943d38257085a00c410581db08a202046a08167042e0be432b4217a7f6272a0edc0eb015200443858be7032e1b943d382570eee01ac0219117002e51440ed81d70c7e0b7c17c8149137a2cfc4e285d326c9082e29680110e1600340cb86e50eee2f9c0548043041602048598d41139a2b443fa89a716e2272cab589b680d7004438580a9213a0bdc29a836300d608842ef8c8f0b2a11ec22591b1001901ae29a806b094216dc82c84c680d7004438580a9042e0994011806b0905128629a9341098d120e255800c86c7004484e870b0b26162c82442658152128410b41f788b2323a0b3cc5702ce2a745458a311526286c54f8acb2005059e62b816725b21f644ca8b4f03ee184443f9467144d07de5068a71144651043bd882682cf50944d38b7104c903ae29380eb15be059c241836303ed05ae1b187c502d5059e0758adf0a4e0044381876b02ce2b8a241c527002202a402184d50e161e5c241863f1a11120e26a848301d61784054852700860044284852d0a45174e3bd89bb08ba270a291c9c5033e269c95889828a130dcc2b18ad089ab120c07585e10152149c02193d2890703ac2f385e115be2fcc5b0822f06ce0bd407585e10a4e00445bb80a908eb010c97b436787ca0f7407f905c846b1c0c9444209949229b4535946b14e107de299853526e63bc20cfcf9b278505ee1788fee81d714d429380110152010c0758bf717e62ddc3a087e9177219e42968533001a05ec3768709033e16545a28d09027e174a0cfc5330a5a18a48d3862b1bba07da0bdc527002208d4054804301d62fdc5f98533001a1fa45b084cd16ee2ee433c91f902f600dca0592f682f700cc11090bc81d7149c00880a9008605ec38180eb0a1236dc3f586bd2baa34ba075c527002205ec38182350152010c0758ae30016067c11081bf06ce16dcaee80cf01a20ae497b419f8a5a149c008817b15c6002c1048703033e149c008823502f62b8c07587030152120c3f487c901a20bec2db864d1cf1082600887030a5a41140cf40eb8a4e) (ReplayFast.packedGroup 6 0x50c0b39103024e1f2416f8205064616a46b642058fb226544d08b4f104a39ac1b5416786e63b7477241278e821d7c00080fd220624445ff8a1b148a2c147c540fda59e14d49fd8ad127161f6438992a5132a1dfc0b3406d81fa01b43e340b3942a278c51f8f3f145501b609380fd00da1d7c0008645016633cc03187630e821bb4387820522be1f2caf6908f04fe18141148e7706460f4440187770ab224ac9688d850fbd049e3af80010c8a02cc03187410a96049c84782058e1e1bb44e58cf3138626ec28989b9136641444ce8cb11ba1049e2a580b30c8a018c00087630ec21d7c3a081270e1e33cc10289be8a9703f43e3446da0a235cc4fb436994de1bdc4ed411b8d9a0fec74a40fd80c6046c236811b01f9049e8af827f024d08a68af8ebb006e14dc6ec41279e32447491a8ebb24d5046e059858d0e1e15ec3af80010c8a33cc03187410a6e3a5420189bd0a82245c4e089c3133635cc4e5406d8ebe000432280b30bf2018c75c806d04521c3c2c68b490a6e3a5420d800d20f6014c028916503520b7494183af024e046a114c06300fe01b407ec0b30c8a1652036c645016601b43af8b45000233cc0318741002a26fc07e8205939626e44d99051133e251c4e189c11f7226ea07ec001016601b429b80fd0e1e191403187631d2a32bc01a87991bb20814404873f238e45bc24640fd8e1e01b4059864500c600041d785371d2a32bc6f9926e80db2d14059864500c6000475c87610ebe2aa403683af1ed901b6298806d0bf21d041b48ca7006640cc89c925b0eee272c4e389b3136243044dc40b38a4a08a432280631d721d7c3a08a9d01fa14ac2948549001a152c05987c515be2004401907d01021b1c27c83af24b502ce006864500c6000475c87610ebe1d045a486bf0d5e05240a180b31395152e3cd87991a16152c5a48ac31395152e3e28c3f100903f6322875f04522d1454e806300023ae43a0852b0a520034450854b0a9e272c56180fd121f0ebc6f640fd86d203f448783b7194d243e40482dd24b613e414048a184522d143228a9d00c6000475c875f0e821f1c35a85290a56003435789bf13962b0c4018373075e4fec3e582cf028e077c45089b30fb2266c4ca8bcd118253dc48789c721062892450c9f9144e54c44504adf876e200a561cdff016a1ddc3cd87991a1600dc0718adf15864fec6ff8d5b1aba144c288850b20de28ca56fc09d288d2b2e61c8c5b14652b0e4fc8aa393be406c51d40b38e7e12a401984f9024e49841b480b3154616e40708055158616fc4fc8fe5144d2b0e4fb8fe514492a8e4e589b3175e26da54ec70f0b22108c549c0151d1d28c617d8970944701440414a1f9382181c4e146b395622d444e742298c8a00043af8741125e14946ff8229100a200c30287770ab21acc495ca6b14d246d452446b393764c043598a7b236a2a12359c43b213233ac4b98c392409156654b8a1913ce2a245398a55087606142c08cea84531494322806300021d7c1b98229073e457c1d480370f32200430284f90e7e077c4e58d09125e1d042ac857b136e1f2c3e382df0d6626cc450d4f70662231445088ad13420a943ef80550b7215522acc92b14d6288c4fa904d0ab22922495d2d11242229c4d994f7136d243e4f894f7143d08a649785250c8a018c000875f0e821abc4e5890f27f608a2487caff0f32200427c8b132109191603191ab0ee2204432282fb1f5920468b283b722c1191603181ff23563ae405a875f0e823fa42c584a50af6164c6ff89b90c8a266c4ce891711722f3465893f9138e52744de843b183a158430290d701ea20043bb8eae8c8b2f144e545df85ea3ce2252cbab1371019e0338a0c820309d46f8406794e629bc51189db19a228da031c0630ec2198c033801502020d3c0ff84a50bbe20443228800902305a43c78ded262e06b2322c761069e368438780011d721d7c55490850c9617e427e84f319c63c9c24445df80c604040ff875f0ec20d3c252911d00ce198c0008eb90e82200c400864507660ec4302878f024e00dc554908509f217e4679873f13960c5c070805524622f5a252c79b0f321ccc01b83b3063107fe3b883b307624582080c0670cc6018c75c876102021c3c35a88110f8a4e0c16f82f503fe177c06b80d5057107fe3b0800120b644e43af8741121e28c440188010e7e04340ff410180ce198c0008eb90ebe1d043e482df05ea04042528a3102d2454491b852506464dbc114c92b11aa25dc4cd87dd13722a4c11489c69527367c50f4229938616fc289822913b924ae45c8bcd1bde52749fc89c70b0224aa518caa9210a33cc49d89cb0fae266c45c8bcd1bde52749fc89c7125710ec307490f80021d7c3a087770f361ccc0d6887f210a33cc6ff89cb0fae266c4ce88b91962527477589c690ff05a40a344a582021f2417a806700c6198c00087630ec21d7c3a087c720b6163c8a89139094a1dc640288030f3643e2252c2f523c626e44e5873f0eee37fc4db92751361040681e87c905ea198c00a806700c6000475c87610ebe1d042528101266e1dc42bd858d0b2214dc4de8cf310fe1ae488d84888ee300543a090b520aa123c292840319e61dc44de854700aa0ae4191936f0fb2268441289b7136a231e4dc913113611dc66798913122e2af44cd8f750fae3d8a080c06300ce)))) (q (q (ReplayFast.packedGroup 6 0x50e023871116dd03f68468fb8813b011c388852b0a5200340b18cf70d7d01b680590a329d5011e0a181c102ce052c3af87611d7201b4023814301fa00043a08dff013a08a454b95c5286a268c69242298ec23ae4000806d008e050c0b3809d029603f403187410a4a4e44114861b13ee00645124229a7f62b940edc7f3285a4d3a04ec58f0bde14a4292852b001a033404e867f0a3e13bc27a8b12813b080c0ed80d1013a0c6432983a3098d076ea2385e709f24a12066c0d7019a485a0b3c14b0ebe01b40a180fd0002018c3a0892f0a4a059c4e58dff1bee26fc294852b001a2d4c4d389ab16e232c43598edb1466324451d414b8ec23ae403680470286018c3b180770382052c0b3c525027e18a4676414381fa011c3af800100da018c3b18eb90ec21d040a18a9714fe279cae2934b0dee052c6928973169e41a43fa8a7306e63db4554414b85de0e64a779235019a221c1ed414381fa011c3af800100c61d843a0814313ee27f477a89cf13e617148e594db0dee26741b98cb11c661edc4f7826705de0dba0a1c0fd008e01b40a1814b138e00043af874111ea1dfc0b3901b1361059e3bf88470e1e3704274893b1bee33cc86f87f28297011c0a180fd00da018c3b0874114c24e2c4ec877f0dee406c51a82ef29de2e946e09040828703f4023800100da018c3b18eb90ec21d046ff814314c24e2c52d89d9148e1dfc80d91b5146a2974177811f246a3ce20a1cdff01fa011c00080630e8227042e291cb133a26546588b4f138e1dfc0a1906900fe276a0a1c77f0576406c3db826b138e03de0a5801929b61fcc07b8bc8824f26ec4e1925918e103f603689cc808f1d7c000806d00c61d04093804702ce070411487410002018c3af806d024e011c0b38faf0e1e2da431d4047824e011c036875f0002018c75c87610e8203f40a1816703b608a654c8a03150227a450d8a670b8a0a1417187d71ebe2bc20edc167028608a40ed89c6845327dc77a8f6913e5076e3bf81430fea26a44d388b916e223ec76f916b136903f6093806d0ebe018c07e8167953e280454b8a1913ce57140b340fd80da1d7c6ff8127008e0f1400080630e8204fc07e81db1ea61fdc4d489a7135622e45b88cb1045227e45428a1113be0a1473342299ae629ec7a08a4a83b733cc41394db0fae3bd44cd899511722d3c3fb8ebf050a0b8c5788db2824f011c036875f0002018c3b08373024e076c11b8251045248d46b6811a81fb03f454f425180c601b40938047046e0dcc0ed8eb9023e40d43b18761246a35b41f08e9504fe3f2c12893510e7d08de0ed812706e6011c036806300021d8c75c87610ebe1d0411b923504e20f84066831a84e309fc1288318846f0dcc11b8229023e3ce41f087c504fe00d428f90e30d0e18142dc89cb0f4e273211bc323223e035c11b83e30f8a4bdc1cd868709e61a0211bcdff04ce09fc01a80310a3e08dc34386830b16194a11bd33919da3d2c4e5422999e604fc6768635144d076e387812706e6011c036806300021d843af874116d21c3c29b8e950836003402987d10af6164c4e692330d3e272a093c12703831c3c2c884230a4a2a4a093c04700da1d7c00080631d7202d43b087411bfe050c093933928b624cc4ce899519622d3ca068ebf01ee1fc440f838b1e9e3b1451341278ec23ae40238143078a01b40318001016a1d7c3a08126828717bc2c7811f1f19049e6ff8127153e2a5c53f95c514aa050c544412785fa37fc07e812713ee3bd44f889f90287182c8888c38824f37fc0a189df024e275a0a1cdff028629dc5428a11149a1dfc1c88393038217240ed88311556052c6338ee883b709c41a08f4a83830e443eb8efb237a267428781c119623d3c4184143824e2944525877f0ba5049e09385bf14f642bc2928a68824f144c3eb8efb132a267c3bf87870f0a1fc45a78947142a19b46c98f3081fb280c4f48a571bc60e5c54540478ebe000403680630e8203f46ff8047024e2b440ed8205028627a452282e71f1642120a1c75f00da1d04000806301fa37fc0238127040a076ca398f0b0efe050c4ea8a07146606142928a3720d210ec64a4127a20619dc0938edb147e27bc4ea8a0702cf0a1417190b8824f19dc09389eb13a228543bf901a824f2c1409385db13f9049e558833b132a31bc5a787f50a4a1bfa023cdff008e440c0938a03150227a450d8a4514ce0b8c60f4127a206049c0b38a0f13d627445059183183d059e0938b0502ce3bd43bf828513c61cc44364167824e2c14a6d87310ba2176a093cedb14723c14a6d404783b6059c102804728e63c2c3bf8143146a27545038a331e0a472c0c28efb1336118cadc40fd80da1d7c03180010e8228c4093840301fa059e0b38205846e2a7a0b3c1db008e059ca3941db83b627aa0b3c77f1e16050c51a89d5140e3c148e586f707220a140c282e3237a462477d899b0d2a1a4c0e089171172203c2a3803b0595050e3bf838121822742023ca9914062a044f48a1b148a299c2e286f7050a011c1bf901b06fa462402d87811d1903f63af806300da28c40008741220603f44888bff150227a450d8a4514ce1714582887c81fb1d7c031806d220628c43a0800101fa049c20d86b90e1e1f2429882df001a0814101832306a5049e3af806300da3ae43a08001146203f43878e950d7e) (q (ReplayFast.packedGroup 6 0x3272149c58b052626fa2ceca6114c6291c37a8f248527114c0ff82931392453c4e341ab8af626f40d58a531492292c3a292d10b8a265a0d5c57b144a4cf42ce833b25de26f42bd8a1b19b623d496889c5124224a45e6866316e222fc6ff8bab035632749ca8a950fe2279247aca6f133223d2512c9bd12be25945b8889d25a229a4510ca710b8a32722cec9bd1442257c4b28b71118625ac44e92d1138e29a4538859d0b8a1682510c9bd14361f6c4cd8bcd25a226fa50dc7d30e62171437a8a69190629f24ccc6f50cc64bca0e4c0a90ee207242298803100a567c87c825d06420c6406889578012001c0294845a5a222744e38fed1331199662e92088393573c3b88593136e072447d89570cc919f64d98287137619f44224957937619f44e3843b136656fc4e4467d9bfe1bec37a8d031519199668489bb0cca1bd44e34665937621144e3438d9dbe26ca09ecd09136e15ec05482df0f8a26ec4ab89b513622ddc9fd89b9137a26cc1ba87d3139227041b5867d0e8a17141c6899b0cca462466c805d1d8604f42068c7892af02a40d889c912ae088e13d8673006a00c40d087fb04460fdc74a495793761c044e0895714be493c4f949578b8a1d2c4e246739cf609ea0e4c1c912ad09fe87389c4823b04741ef83e306b209fa149c593137507264db95cf0ee2164c0e489c90526257c8a789ba85274c2c7cc41c9ab9e1b0c33987d30ee2162c2c7857b0152166c7f382ed16fa05e4376806f1a9a07240a092190352474401a8261265e201c15a860505260c8c2af8303124224945b889630322280e8088a7c8ce726dcae787710b16164c2bd88fb12ae19cc9c08a9b14aa257c4b28f9908762274143828d0ac228048728a188ce7573c4ab88fb0ee2163c2c9857b100620143bb86050c6e19cc3f2874114064b444de8921143646444e291971375286e68493e294072014401959f0ae648224ccc9ff0d2241e24abc8fb138d24ce81b915103791d2e208874b0a82255c6ba492b951a2e0c208899892232e0c2e2919291f7377c95f48f58af62e0c92348cfa39e3f345064453871e114c87c48b18b263482450c01913dd180e7d39085214a080c3019285006e4aac6a046d598b6268c834424b8daa092c36848878b0221f203dc07b1a2d21f62df94e70ab521c66348be490db0a3c66646258c4a43c2081c86d0206001a436d41d02060022435ca0b2396283a42ec621070a1fda423c33b202116b68259043074a4c2211ac703046a0bb49039107177a00540118365228a16b235cc58319b517ae2c782af02de1ae42f58554905b28bc35e482785da068c16a8b3102130424040481f925e1aca408c70119bd202e38191148fe31bdc3e8caf10f8231ca3d3c57f19511e2e2dd8f228f0320443b846c98d922ec2365c77f0d951d8e75190650a0d19363268d2d187d1c4e30585bb0dde0b044d489170366150237fd0ab094d1b2e1738285070242e2363c6fb0eaa055476a46b38b1a2e2400a870908a2122c2928f928a9b28bc2a64079834601e234fc78707061fd233bc28b00b60a9a336c6fd04ea30947e48f2d107636b466f4665a25e22c4a7b46458d321c9a31dc28d1026203c41f8387212918d63a2877b236918a67d685870c9517be0d190848ba301cc74145cd850e1b2a2d4c2e10b99156605489c08a9f14e459a404f8152013a2a5c53914e9046e842811a8a771a246b445318dea2aea295c6891ee113ce173887c89d7041c71a44e98dee4e4a12ac79304a910260058408898f1a443c5446d8a5a41221e8c57d1b290efe3779046873715f488543978dde21aa1c8c5271a4d0dbe3c98736815f14ec07540a19dce03aa006c0a10019014e029800c809b0134006405180a2003201cc0390019002600480ae810700240414007800e02ba040c00701010c0e5308a2124a60c0a1b5c9bd138240444e5435393ba17144ec4341a8620b2c1958a250b8a2882165cf051471094629285310a5e094416c95dd20e20b2a174ceb915d50b2e6e0807e84e3018c575426b9b922002128c56b155214948a0894f00fd08de17483bf04c64d0a114c9b9136239444db414382d22aa203ac5bb105901b64d18c3880c7000475c87610ebe1d0438c8063008e02740a1807502ce01b44e541f18c3646f2036c06d0b2642cc8668bff139a233c3bf89b9156226545a787f5070226d2036c06d219a15ec4df89cd1376271c65489c080db26f4a4089cd03e226fc1b9806d05f2047c1ef8323246a1f644cd8bcd136e4b441c5861b141d07c64e689bf1376271c1bc89c082cf1d043af8eb9016a00040318047013a1c640a180750caa46ac3b881ff1a064ddc1b98d091372272c9fd87d9133626544d08875118220944db830b06120f241e3813d01ca09b413981f1113221c408c4075937a492c679862f1396370c6798167138624ec15d899f128e199c285899b122e15044cf89470976150c4ca88a3179a27044df8c0d0b42409c78f906d093a03b403a885d1209059e67982368287011c031875f1396050c866858d00fd050e3af8001013a050c679804700c61d040b3908f045208de4d9937713861c440d889b9138e11b44cd899d1342245c6588825136a352c1428bf90292462402d86bf1016100c61582730a8219942754229813a26f20b3ccf30fae267c4a3853f19ba48740a5c1271399) (ReplayFast.packedGroup 6 0x9ae07a915b2b3e09aa125c0f5100a092c57f83b30871092e07a87cb05be1f1c37688b11c7207244028777138a26dc1258781052611de5218a19152e279c34491f0849726dc8ad824b172a4cda125c561050e092a21cc51b21b10f2e07a8633079610e4019851b2226436221cc3cb0c662dbc402911315fe342c23b43cb81ea07245b7863307961e7c3ce91bf298e00da1e5c0f516de1f2c38b82f700fd07260e480f5172a26d40e480f5171e26e40e485d1079626dc07a8439138a1f1c14686ed139622041378741137a476468345d181ea0f2c0e489c50f960bdc2e889b6820304044ed45d1851a47644d8898311a644c221cc80301ea07245ca89b501ea07243e38709138a271c1e580f5171e2e543e386ed0f960bdc38482df05260dcc21c81cd139515460a39084887326c44db828d20ea22ec4b194d913910a4e4db829306e649f43b8882106ea4bea149c29313aa28fc5038435830a1a2459d42938526103e3a890dc85270cac4d0882520260f1a0e4c1c9138e174407a87cb0f8e072414982f90e2d0a4e4d989c50ba203d42a88293079618043028633136e26d44dc89bb0d1203d43e582df0c3210e421a887513064b9c46288b7081d186634489bf10ea317c4cd95e1156609bc4e54601900e4cdc65645d181ea1f2c458855110064aec9438037074e0bea2e6c8b101ea1f1c37689c50b56315c96382659302254413245ab93fa1b6c4f5456198ae4b1c2b0455183920f2c07a85510f9515862b0824b849628022b0c561152a2a5c92789e28ac326044a889950d5631ec9d68ab313a915461788601138d0a4e1e582931a110f2e4018801076243e2149c1ab2349092e4f790770b5507260e49287257655dc01b41c9936a072407a87c70e1626c20e4c1b1057603d440087cb21f2422c17d41ab875e27b44018d9b0c7243e431b825d0cc904f602580f5171e2e5482d888121f2200465691f7208a1d9c3d240f5835603d4149813d03920ed41768f6081eb072407a83a503570a4c2a840f581ea04f42c9903705262ff4a6681ab0b16163c2bd80a904960bb4413898900aa0f2c5198a35147a2904165874b14850f2e5648bfd137a3eec48c891715e6266c2b08dfd0795158623589b68497163c2c981c906e606ac07a94cd027a40dc14984a51372315c4db89cb0656092c73189b088df2624838804d24d2429a149c0f5027a53340d581c90b26163c2c590e70e06464417682f512664cdc0fc848305264cb407f8f790d0504f607a81c9027a0ed41db90f908dd04f609e855181ea53340d5858f0b2626ec4e291d913921bec3a19186827b03d4a6681ab0b16163c2c990e70aa204f44e5455181ea1c0c87381ab0392164c5fa933705f607e424180ff05261a0c699876b0aa10a4e607851e81eb162c4df81ab136e07242c5858f0b260a4c1d28781076a43e407a88010eee173468182f10f9223743768c0b0ac216e44dd85d12482482a2e8d2c7050e2d9c54a8a8d0e8626622e6c1c905260ed487c80f510021ddc3c081ab136e163c2c991fd1bfe271c4dd8cd728422d9a2b0ca61148e4bc47c889f281eb072414983b5076e00dc3c083a50356162c2c785930af6195407a89b7015237fc18189cb0ac22dc44dc832b08d6362453e45619242257c4ba933d138e19f47f382ed0e2e450480f806f0ac210ec4eb8a5308a71d148ae40f589ae26dc0548d0305e24b1c62b84531242257c07a9381267a55f42ce90dd133626544aa8ce70d5210445258a5114a617143bc8e4c88a7315c96389b712a61f24376824b14ca0f2e7b78f8e84972dc44a990dd119228d207acc57015224844af933d27020cac07a8a5114c21cc449540f586564b1c3f780a901ea291c5258a4f14a61bbca62861d0b8a32143bc9227231220fc21f81ed253903d6963843b0ac203d41e594ad0de2494c125891121c10f2e8a78a8e852706ac4db81c906e6163c2c9857b01520a4c22988b712424b4430285cd136a0a342e886631b860f2c4e589c7137a26ec4e086190b8a327c349840509d917464d889b7051a41d416f84a50f9257b45ac89c68b9b06ac0e485930b1e20045fa905b0b9a456a229c4531369173689584e288d717144464453938e06ac4db859308d6114c4dd446b851a4f8a229c43b035626dc146829303920dcc2bd80a92356114c2b086f5138226e49078b330ba2259c45f8d23193e26c4331937688a707241498b570b1e10ec0d591ab137a26dc14688ab0d3a0dcc2c98925125223e44b188bf1372483c37a8d231f4220ac4d8866322564ddc4e589b31b721732149c9c5138e06ac4db8689136a0a344c1857b0b261bbc14992d10c0a257c4dd8c4d29590a4e344858f0b2615ec490892512a623e44b1829314162824208843b295a11ac3d586a8852724840d5872d136d06ae0ff845311ea4b1c0d581c907660ec401b90f910021ddc27a83af073e162c2c78593052627144cb804b06aa1d041de8f090d0616e49058a1b14c2291c50586f51ad5286e4dd8999a32e271a4cbca65152e295462b8f6f232923d60d58feb13950a4e2c585930b1e19545248a5914e229bc5068a730dea012c1aa8feb13ea1d0460182851b8906ae0e483b121f220043bb81ff075e0e7c22983730b16163c2c980a90caa06ac149895f16e223d44b589c90e8a372c4e08599193923d63e98a950e62))) (q (q (ReplayFast.packedGroup 6 0xd9e69a909106cd0f2e01a800900960f0c660905b1bc21fa43f385df05ea0d9e117836682e727343bb95771002345c30286ed02e6340c5ed870b05e24b1c3e5857b079605e41eb89c70ef23a4c53843cb8ae6312a0b9c3630eee200c1d788012aee345c1d283730c0a00240b983cb07c20f644db86c30e063ab45418a6d149e27ec6058f030b72525c46c43e190024aecabb803709fa345c0048b950b2a153438b8c4721090f2e384870f151a1de4547417386c61ddc40183af136e2004abb8d17074a0dcc95d869d07961c241f082ed172a16440b5913302e644040408b3087c341dc357828707c22794520815704ea0c945c943e18ef2278c4c28a3e87971a7440092bb2aee00dc27e8803075e345c1d28717188e421400480eb0b2a2e54995436386c638643cb43639392272c1ec870b13620f643818ff5079626ec1f085e900120f643818c57138627044e285bf22f60d8c669899f02ae251c7dc89bd19fa2e3c4d944558b1e2e3a1f0c3e10873002445443e187b21c0c1e5870b138626c462b89cb137227144e089bb22f6144c6ac881087b339fc4e343d794a21de452943cb93921c245b243b1ab8a2a5a1d3ca3f1c2e278c13a87c7247e1c3c4fe86af151a055c1d38fb31aee0c8c4db941719850e9e9d2928d15290d7e381845485a31c0c35d42cb93820b4416585870b1616342bd89bb139a49644de8c711286250448b8b71201e1f6c02a832323c201fa149c05505250bce289913c85a3162c4e142cb8b0e162c7ab89c285270c8c8f042658ef642b212bc35d04560aca125c2c118ce353a0ffc4230e1e1644247848b09e21b220f7c28d217107562df94d283a32744504900d140d072640088030762345a0d5caf915e103d64fe89cf0fde1bdc07a4159939202144d8413d91ca4e94090835305961cc413a813d0b8a4bc450594b514c60e0465c87450b32074a09eca0f14fa509c4ae8e908243048450389d1142a285c9ca90c722b90486090947307023794a2e92b482434e9486994db13521d1445c8c6514822a5465b89e4819f033c08140f593de27f44f58b050bb501a653895a51eed002609080f50f96056487c813d0762447412e800907b20c62004c12102b243e409e911d04ae0ec407a8009168a2d0c3e3871117ea46ac4e586ed07c20c8c4e4874500d21f7c4cd8c651c2101a607a812102b243e409e911d04ae54d495183b107c20d2c0048bf523562d0c3198b450f8e1c3c30289cb171e02a42dc8069137a17145348a4b2bc22112034c0f502422e3c84280690aa905668d580f500121f2c5a18801100a456c1eb8aa0827b03d40048121168a2e3c8d587cb0f8e1c4438786ed168618cc87c83a710061ddc4e38d09078a272409e88cf13b504f63488b6713ae3f347454121801203d43e3870f168604840ff87710f02059c99b930521f232b2090c00901ea1f1c3878b43024218cc09e81590c02567c2f941598c66002407a87c70e1e1f2c17682d0827b03d40d59200824303d40048b43138e26e400480f50f8e1c444d889bf001203d43e3870f1376272400480f50f8e1bb409e89b71fd604844e5413d9392002407a87c70dda048409e89b32322272a09ec9c9087603d43e386ed2b7d0486234914e810b1d14274400981ea07240048085171e04843cf879d21f232b44024121810a03d43e582f70f8e002438b40858012072407a80850f3e1e7447d90f9006e00cc6464085810a201407a87cb0f8e00240e4871705f232b40198dc8810b03d43e587c700120f2c0e4863921f21ffc3cd826104ba1c5c1788085136603d43e587c700121c5c17892c70dda0f2c0e48777138a056409089b704b607bc09e415981ea1f2c3e380090e2e07442a8413d8d5234144a88b29050a3d6450494ad141904864de92c705fa34244398af31bf500260ac89b3001226dc07a87cb05be1f1c37688b103aa072409e90f90f361e7c31b863907961ddc4e28b95212e0a4c23b826f11020f0c090824b0fd234cc17990a71d6d092e71790911549002607a87cb03aa072409e90f904ba1e7c3ff86370c720f2c05482650496425c18c8321069e0d4493980090a3a1a1c179c45f0ce909960ac81c9027a43e412e82610ffe26cc07a87cb06320ab42a8415982b2072409e90f90f36271413289b704d70a1c7db89c884cb0a64125c0f50f9622c40ea81ab05f507be3a0835518ad0566125896d126209944e2829901ea1f1c37688b103aa072409e90f90f361e7c96382390c0a0f2c3bb80a913aa276c4ee89e528de42b4588874313ce125c24c849504d60bf40d5826f13a20a14439889b1dc20a1414c815102b207bc9fe8899106e205c017805d011201c441c426b936e302c2dc8c168497271414c80f50f960b7c3e386ed1162072409e90f90f361e7c963826b02ae092c43a81ab13a509ae45689550d561d0462b83550fce3ed44db4265932a266c4e288b1039204f487c879b0f3e4b1ca9b824b035626da125c9550bc621d20eac0f505e62e3c0e4813d21f21e6c3cf92c704c21ffc4e287c7168a1bb412582a103aa16ac13287410fce0d7c5a0424b839204f487c879f01ea2d145c7879b04ba09843ff86390152092c0ea85cc84970c64190834b12ad04f60e480f5027a57b43e58e39100a4dfc28d915a827b0724402826301ea1f2c71c88b1049604f4135878105f5) (ReplayFast.packedGroup 6 0x386822813e81af1c3c07080d71b820bec07b842d002202be3878047015d03de00980d701c2370417d8015139a38641568011027a272c15d81ef068203dc51a815914c10d0651c815914f507be5208159152903de2e28745193a266c4ca8c65169e07bc4ea8a3f0dee1e3407b41ef82b2271a09eca0113de273c4f989f7239a27fc4fe91cb1ab2457206bc0e10d5e004c4e680d71c3204f421789cb03de27cc4fa89f7239a27fc81f828197ba472a0f7c9bf13720cec1408a6314b607bc81f4281850226545a7906913810a0619d946f140504f64e68e19136e4d2c45093790b99035e09e80e10e1e035c00882790e0a2b8c62284711c71035e0708013139a035c4db934b11424e2c9a4801913ee171430d91a281af004c09e82bb01c21c3c4e68537015e3a543a080631d72106c006803900a20ee42f080e3075a0c8418d87330646035c71b810f086218140f787f32372272c3ec899b179a26fc2b2878510b507be4d38b7106d504f6070870f139a26cc17d8019136e10bc09e80af21ce018a057c6bd015e1aea09ec01301c20bec00a89cd03de164c7a1813c81c3004c38789cd1fce12940708e19050210bc4db8ad11a8a269c4d78b71104a26e44e5832b1b120f1c13a89e485032734070870f00263f9c00a8281055a04f609e83410a66347209ecd1d13b2298437b813c868334742e28120855b1c3c5cd42818026272c009870f1fce273400a80e103de195470c8461055a0a0415787f5134e26ac5b88cb1068227745348a7d0c461d1451c8275159a1eea1a0c61b14410abe5168f0a855b03844e680130e1e3f9c9a289a716e226e4a5d82ad06a616e44d78825135632c400a81ef0b26386425282750e8a3624719886b0f760c8c1a08731070214141e6848d0222113c34186530906041c018831d0e56477a156ca7d0b8a298a0f7ce190e1e33cc4e5819f1bee4d144d489a7122e2dc42248c9d150d038638780131fce00544e681ef1f5e31dc3e387c909fe17e423a89b70a6e43fc2258471055e014c35d86bf1d720ab47a2831b01c203fc2f044759276272c23a89bc89ff000443c8ae288eb33cc6fb90df1a850abe157928f1d721af2140cda914b107be023870f0d7a1aec0b7816905021084013841b088a07bc1a78d5e83df129400980470e1e1af435d816f02d20a040088015139a26dc23a853515a207bc39c877709fe13d4a1c848d0b26361a140c01105024cd223ac9b7002227340ef8e3f23c6166c252853515a211d40f7c9d5140e28fc76d81ee88eb0cac23a89e306a61dfca1c447584ea25eca7d8daa815f2524210841b0ba1004e0cf89cd0e1e004c05786331c323ebc23a8637a042270a319d0630ebe252435d90890e7918be694857d0806199c48e855a81e726b44a389a9179a245c694857d20a641b478380f31c2511d66fb801513861fcc573844992761fcc4d489ad179a251c4df86670ab6141421884890806190a0cfc70f16d102be00980af08e9004e387804b00264b84075402d80de4722009c70f2512441c1b280131876012c35f841b05660bd415c928f0d7a1d044e686191c3226dc00a91910a6e31dc4e38e0f135226ac45c8c650ce232c4ad3828d256a45744e840138e1e4a2488380b5004600540a48169005a46448a28b3700262eec1769219203e16348e84013a3221c3c0258619002a11840cf89cd1c3226dc2528012833f163422484c8805b012c38792890c3205a48838365016a1184947939f056a478416f81690292273470c804b136e4644554801395a224ec0cf89c3135626bc5a78cb1104a26f44dc80130b7600b413a89dc802726fc4d889b50026270230cd0630ebe180685586bb0502108420d803520c217422f9d17b0f42266a2f4d1190bb1178e8088293201d16ae29490850406174457585aa88df0bb4413846e8bbf041400345dba10a080c56c92168ba31ce439e84fb095116ae3518570874f1c249d8426ba07a1c3c38489b700120b7c2d58593074e26e43bf826b0b9b0dec6558019135e273c4128e6084d70c8c7d9826b06f60c946eb89ce84d728f44ea826b13dd16ae96d801901e915c694283188ac700d401886528a67004409e853314f506de1c081b728dd0f969aa8a8486d30da49794217842e21321eec2f71b7d048e17a835d07ba0f9407f905f024510e621c810c8ac33c3c2b1434988e21f1a03cc2ef21260d2422583a1034a0b5416b8079006d0f664008483100505ce5248a7314b2336c536410d8eee05cc1ec83cb11522004401810d0442192a2a8c7451ae5147635f81411d2913c627e880089d326444d9447793761ae44e24469922e266c31743cb87b238640b98777139a1f1c400880325762e7c68d43639226247c81641739c3205ca197c00901d645f417b8663221a2ee41b3888482e70f643bb89cd100205cc68b85711bb62aa20b9c7090e061c2c0b983630eee273440192bb10020024376864b07960cbc1ebca5313ae293c8b88a0907ae27c21f0c9df150e2a0c50889f90e860f5e3458508865f0d8c4e6877710064aec40081730e161c0c004864b137e0f2c4e189c9138a26c400487772576200432580eb065e44744d9872313710cbe1c6877d0a26160426b8777100218144db905b1a120f144d981571f7a25444ac895b1166228c4a382a306460cbc3f485b90cd2270479880950b41)) (q (ReplayFast.packedGroup 6 0x34e491091e9135222e463287f082fb4ab45308a3f02fa278a33ec9dd13ae0de44ec4675951a28f44f086cb13f519c6a398a3f13c629ec7fb90288cd3278c11f89e08ccb1dfc329c1850fe626a463286d7253e26fa321ce89152a1bd4529463d98ce52b231cc57d0e2518ce20588348aeb27d44ed8a3714e615d4506445b93f6284c6148a3d13c2116c5484623a14a131403e43b785b20edc16a410985b2042416a45e9820e49aa1dbc3b70101175e3e487cb0b1a1c5a2e6c73f09f225f22dac0a9221906060c0818b13c516c61a382b48acb46e469f86b082b317143a88c0d0fae26545a788a318aa056229ac4510e1a35c2299c3471e3248ac68b451b90460bdc128450b851e354a1f2c3e513f113fe176846f0bb2407a175ca590b7629aa0cec19d24f20bac8aa44f1952e1cc4a9544e78eca27e21b1cf0700e20d8a102c381040a18f451e44dba2f627121fec6e32b160ff44c7448389062862268ccf303ea270a25fc995169e4c4225ec13d085e383a249c55b15de24845e68aaf16e2250c65d8a4b090b45ec5274483a296284a23cc70b07b31e4c37184f107b111d62eb8e1488e327347e98bc710ad11260b682b288570d7497a441b87024532207c7030d790eee1ae94908763369c08143a7a0c60e9c944875f0d7642ac30c84c326a234d4a8b43a7897a3bf21d0c3a10b96172441b43a18fb61f5c19f875b106d0dae4a889950d561f640a4832325c50d4e388920686831a2453640bd805227341a08b710fa6002405e4341815200a44e642a980521e5c15489c08663088424142a98052273400482a90b7e270a154cb71193109fe40189230f322c1a0b1caf1030a515a04dc2f91b7d00a60b180290136163c3e582f90031084e14c838d1361058e4e18b7106622d347a8809a82bb1af40b1908481372dc40ae809b2002270a04dc09b16e24f545b88331225e1d0400888ab14be1c0c35e814919de0b7c873415d96e24f54014809b002222ac13f82df05f20bbc596815d0292271438186bf208a084a014c0291371084e58c800b22ed05764c689b0817b33cc64c409b96e20cc43e9836a80532dc465988a706f62efc05e8ab1097e53dc143889711560cc40ae803d106e20cc4178899109e217c030846b013600a4109898282bb0a9415482e7025e20dc559815c85ff142c3048666855b1aec818877280eb183403a423788861384273859e82bb21ec0ae4225842248a47514211aab61f9203ec00b0ba1014e3468097011e3bb42498aaa804301e40108ed32761008603c8021074e3f9a010c079074e01e49d8802100fa37dc67980dd00f2273408b89cb0112014c0d0ce1918ae576c1088c3480a7272c6fb8cf3139a14dc02981bd0eee10c43f984791992269a029c6e30dca112c02981a71e8a08041a88ad8811356145ee8dbc8043037403e8079139a004421787091da63f9c1dd80890eee386457186e5144605140d0925b0e72178425185b50b621dd40878021025101f6822807c827b1fcc15787f4811327344e584a5085e26dc5688e0f134e26bc5b888251372103c195842a80fb195406e807908c227340088f5d07ea01f411287f31352269c4d58c6516e2230c658823713ce2a4453f8a9723a63ac413a8c5b027a1ef43a9875509b61454485890d107620c42e380890b4108de877890702de29e454689e12582171437b897f0f7a3a9c2cf422587ea1dec1d8877f254a278c53d8a8d0ea205bc6068995114605660ac85a0827b529c3c8838312c101f6302807907ea273406e8f5d0022195423081f100fa089495289e314f62a3437e86210c3e1d440b7899b133a265448b8cb11146316c66f878710762aac4858515082612bc09e8b1e844b01e41fa89cd01ba3d74008877f047e29e44f085c50dee089417f838105ca06143fa85f113521f046329504844b3d74a1c89b700220bb455491190b360dcc65294db0646240462b407d8b2601e44e680dd1eba2a5c98682ed155201f44db801522664464112859b06e64a14242851b089a24042438aeb09a20d3a03ec2ed1522273417e837b115e1214218857900fa446411b859a83e3083c02b92ad0c3608fc53f40dd964a03720b7c23f0ea24a943eb41598ea21f5c4ca8b4f1336245c3f987f723721e140778aab119604f4258840b093904f65ec8547007a3bb206ec079166e1c24008813d06ba03741e185fa827b01e41d38b3681ef166c2f48b7c81c30e845b14079939a1c3c00980d701ee038417a8dc1027a01e40ac8df719e60d044e541598b261f3a03cc0d701c20bd46e0813d0e1e2ef400980f7139a38648228f4300f233cc49d8df721fe1fcc21884711352269c2d98bcd16e2156c3eb8a72827b1c3c07080d705ea2ef46e0801301ee273470c8011085e41147a189b700f243fc21884710b66272c09e89c3073626f209eca0d27da0e2ca6d40798e1e0bd4850816f027a1c1403c84cd0ee50386070801301ee00544e68159055a272c8228cf303e10d2683489be83e338646fb81f10fe50d067d881f1934e07be5b894ba82b3004c07b89cd1c32035c3878b49033e272c0ac89f313ee47344fa85c503e105664da8285185903de06b815901ee0386008842f01c226da07bc0d701ee05663878b36827b1c3c17a8bbd0842106c43b8027251e478207bc0d70e1e02bc5a4870f1da614dc74a834921fd) (ReplayFast.packedGroup 6 0x9963bd8fbd12a2254c4b4897504ca2c4424b8499092a203c409890d112a145458e87b883571dec4fd925f13dd03a600489cd0b262d143e387150e1e3edc51e8647001227342c987c70e1e411438c92c70ef61bb41aa87412646316a034c5930f960b7c3e387150e1e002482289cd00d22e3c7cf843901d206ac1b9829f136e34241c58a170f5a27ac50989d118f63efc48441aba08a164c00487c70e1e1c543e582df00d22e3c7cf80e9087227340d589e5142e43b44ff41ab8b261f1c38a8069136241142c987c70e1e1c543e582df171e3e7c0748329185206ac5094329a08a164c96480090f8e1c3c38a87cb05be2e3c7cf80e908724b1c37689c108c227343a1832913d63ef40ab895112b62d3c59489691146223c3fe8ba91db20994263861b0c42206c2cc849911e208da194d0450b2600243e3870f0e2a1f2c16f8b8f1f3e03a421c86ed139a06ac0c28d0923d60a7c302832881d3285454689e313fa51dc54a4069801241142c987cb05be1f1c38a870f0dda4b244e089cd05f6012c0e689b715a210e447a806901d2181447d8901151a278c87d8a9492032b4447d8ad1195626a47fc88b918ca23fcad3843121f615e4037933091f729045038a3f13aa0a340d540e98ffa26a445c8c652b4e03a495a8a3e81d303a47fc48f5a58e186c3fe89a9117231944e395a72a0a1d0c95a8b0d0e9a2742475c68910392396217887100425162319c921179a2d5c4d485410c66150a46ec9a7118626a448b85c70a8602e42d048cf832a5532464c2f120e121c659780108e4321c4390474b81361d2a2f6c5910bd922fe0b48aff110251ec404489f8dde257c4ba8ba9119a14ec70f489b8dde1a244c18873113634144af897512de08f444f88cd0a763bfc10b48b181521e4c37286e3089e112c4be872b84b21caa434c6b318ea425c63b458985ca25944b3889d111e20942c4427f90d209fcaf64869874a00249384141828206a21efc86907bd22be45789cf24ea27ba457c2a912ea179455143f987f21aea454c41116be3b52450c7030f264a6c78e8e37196a36948ea8737129a1cfc92491e324c2069a44bc74512da266c6e585990fad220e06881029103059c35e487b8be629aa067c0cf23c121e6191832b23c226dc067c3af1746033c5be47078da643a48e1448182da1c2c5aa87070d7e154c24081dc90d72a142ac8a6e909f277c2ac89da909b128c92d4611950e29c42acc6110c0e15644e645f5938617d496589cc8c532a144ef8be326990e3e1c78df68beb26fc0548a1e8bcb2b2c61c89d6843729346dd8a84816317d469a85e515b602c410d42178ef2372c7978eb5042e1eda1d4c7e7077a17ea09dd5ed166e0bd45c785330b221c5c82183a9027618a22f4c1fb20ad14ce17a8009156e3c6429985e922390ec61778ba507320ec493f48458ea209d480c476192ea25cc5b88b4f1f02364441d470d8096180c84287670346141e101910481b30bd41ae82570a0e03642fd429385261f6a165c2cb172919ce66f8b8d1d65122e5a78bd484a740c435d848f04a6303c3b942538d76123c24587611e750776204801701cd0766388847902bb02740ae4047808e16aa073c16d0e220bdc0ec81dd04a61c1c1168c3b01cd15be992852501ad152638183d884ff423c00483a504fd095638183310e062d2459b8b431b86422c68882550ce6152428e44fd80120e945f88b45100649c468b856f04c244a227cc7010e86249a12ac70304f61b9c68b8c06849f3024386413b89f213f412a4137826e04ec127418d907e220c0c648399aae1af20f2c1eb03ca48b241ad2d1104316044dd481188463a3a403c20321091ffe4f786d513e91fee777849c835706aca6c47f19c9a25ca2f6c4230e1e3a3c8fd801481b717b42c78b4b2522036c3f247df8012270a3e8c00924e2192c8ad92ba80db01b498947cf8efe1b522ffc0250bfd1bfe00086fe845f1d0c4e24123a4a2048c5dc822f1a691e9641390848f4300d401887fa8f3f144c9318c388c97192c01b936b10091e5e4db837b04511e063c089d48dfb1bf44c547918df626ea3c6d0850a4a068c8c647878d9242123c1c70114911be652486f914dd1e063808a328eeb1c044dd47718e0226c23b5ca4d0e02277a3b2c9cf0e0227c2364c1971cbd154e0b6909d05ee2d6c2a982b68acb42ac36043938d221dfc9cb87f31352269c632896b0da213846e54125806e0eb4092434397061f5a15fc28527790a9e16c82d702f21b220eac783179504ce47888eb077e054400f808d101d03064668e551751018629c85911376270c2df858100c224845e68b71128626a43ed81d50181018614285bf0b020e4c2198437204e184c03089a7135a2dc44a38d9703aa3a5c766406180e20a145d091b90aca0afc41f88ad109e204c0998935054e0d0c0304565928615921c9d0b7130621d41c98941134e15923adc8c316e233cc64e87d70fb616842cf87590eae02ec1f784e11c811d2e49780788e63012c4d9472d8abe37a42be8a35070238a2389c3391b1d1c36739871109c51b2e2fa8d3516c21dac3f34341868229ba364c37323d51ac64e68665836237fc33246a980f24ec2343cb29157a1f42061c2e1018622e41204379939a0e044e08379137519f61c085f18efe19f44ed818505ca17c47e787f48cfb19f43bf818505ca))))) (q (q (q (ReplayFast.packedGroup 6 0x12d43fb87f3237203bc2728ace850728246898a1284d7173c4d389ad16e2251c6388484845310e464583428343271402e89c30b9e1ae44dd405d80ba068429c807915ad0686769832904521c2402e89c3139a1f4c29c85cf0bea06840109459085e0a0c227844b04d61fcc5a987770dca25f410081a684d714e44e189cd065201743e9802128b210bc13589c0850706f437186e7028a1ddc3ca90db05060e72194c05d0a7201e2114c05d0a7201e4114422d8fe635e46c542299da61b0c02e8461138627343e985390b9e17d40448021085e15d422d89c10afa45ec3a8899b24222ffc1cd8bad00b61614711405d845a0174114871516e906864e185cf0a721f4c0d0405d939a01747698c9a861f4da43f9429f8a5a2702135c9a716e2136a116c715189226ca114c9cd1386173c114405d939a270c2e7805d033e24f44d98229937232cc4da8995091626fa02ec71508c2270c4e685cf078a1d2c17c857b0b1a17d4114805d21be26cc6b3940c80bb01744e64229878a1184114805d136508a62248b5b084221da02ec9b50d3a173c114805d137e03cc0d78c411b2646e44a087851ea908a62e789bf0a7a150a057c0a9015d07ae54289df0dee2a1c21c87450c51075e23c88b08003000437f935105a1031688e82ef13da488c5d2850122cd000e5ab8b71118643ac2a087db193a10140628833105e204c47e8002839b293473b8ca914d506ae17a932882eb0bf42dd82bb0a7233741e281ab02ea0dd41e2828d05fa26c40e689b303ae272c320954683af0aec29c8627185a1c0c1af9151154d07364d889bb078a13cc11489cb11ae189c6588439201906ae29c8711264a39f20bac4a5137e26dc1ba828d0b7615644d889bb18e21e2c8cc8943138e1ddc38e40e999ba26ec4de89c5138616ec8c240d58e2e16b4605404981aa04a200dc9cb01d209ac14f801b04de26ec02489b281b718ac5714049801226dc0e6843901d6036c5ca82ed0af6162c02486632282439c016901e809307345ca858b1fce002421c89cd06f60f140d589a902ea297c5318a5921f601244ec41ab995627320bacb950b1600240e680eb138227344aa81ab2052268c0ba41ab94da30845384175979a245c7f386ed172a162c2bd82ed0012073407589c1087227346c580490e2e209c4c480550a8a104423192c10f79036e00481cd01d6270421c89cd078a036c3e487cb0dda15ec2c584bd135225545e689bd035605d44db837b0cc6439c2f889c6835728348c0861b21ce4fda06dc9b50012073421c89cd136e2ad44d4895501b605d64e489bd1842271206dc009139a0b7c4db81cd08722ad44d489ab1962269c46188a706f60a3404882f701d627041e28875027227244de89b11d361c045868d990e8e06aa00dc29f04d6272c0748175001227344db8325050e0dec32a80db03ae08b488a87c70f9210e42bd82df19562afc4d389af114e209418483c9137627244df81eb00362812116c9cd0e2200620ebc009139a26dc992801882eb09ac14f89cb01d209bc4e289b7001227340ba843903ae4b1c86841d7801203ac4e089cd050e0dec0eb92b1216d075e00489cd137e46dc5b74175801227344db830f137a05d40eb8b2f0031075e1438009139a0dec96489c1137e4bb485b4175936e0a641e2800926ee26d44df817525920de44e341758012273400c8fb3050e0a641e28017236e1374364822d02ea075c0bc912708da2702187c29900fd0a7e13589cb01d200244e6804b1aee3fac1378439053e26d41c0830f07021fd44e489a7050a3fd44c1430f93fe47fc5db87f4853f00244e5876913823fac6bb804b04d603a44e68655053e0ca418780090ed227046bb843904de3fac02583c5139a52841788ca30f9629842bd858b23b90ca621c8a53149e497c4eb82f119461f2c528857b1802186c73a806f054d0c3e4e580e91fd60a7c13589c500121da44e083550e8235dc4e68411139235d4608895113622d3c178903f2b9e1f2a14fc6ed21622ff2135c9cb01d20a7c13589b9061b1da41a683b084d7012c4da878900963fac1378d7704d60d543a0830f13761bec186430f9fd62712186cdc5139109ae52f8a3504d627ca14fc9cb01d226e412b8bf5138909966e187031696088a12bc0a113823e7c4db869d04ca11545c78b371f0a0bd41ae857b0dda095c14f828d07762fbc5058a090f5a052402a88a884af11547c28b370dda2e3c2bd835d05ea1a747cf842b061a012438b8257104e19ec8f78f96861b1a74186429f8dda15ec34e829f061b292476b8bb314b10a7e00486ed087227344db861b13921a2c12d829e84cb09bc132429f8d3a34148d6838b0f59099613289b684d73e7c531868b1f6e260c4ec895f05f22ddc3e5858b0b3909967cf89b31392096c3c88287254d06ae3a08009139a26dc04781ab0e3e07ac7ca85a30c42187c2e38ace835700244db830d061e0c8c5689159187503a62c987c70e2a26c44e581ab0872164c0348b45247e1f1c38a870f208a00244e680e9152a290454789ff283e126c3a083548357164c0348b45247e1f1c38a87cb001227346bb826a81d3164c5a2923f0f8e1c5438786ed0012411496489c108c2273432a87190ef64b1c0d580e905120a2c14389b706aa1d0413292c1151a1edc1c9847f12ee25d43108c6512d63a6436883ef0e49) (q (ReplayFast.packedGroup 6 0x167c1f9899f128e31c42d0899b122e14e41768bbb129e39a473b9231146629243488c890a8212ec01e80bf184e072a05bc133016e2e54ad040b780ba02a44e0809b0bea270c2e78b452022265445185a113020114099859f1336255415d8539030e0bb45dd86ed016e15f473b8a6f14da385c43d875122ea54444ed8155029a0fac0478296816f173c808899511461684022859f133e251c4cd8917133a32242a1854105fe12ec05b80e500aa0fac15b814904a2017c837884b10be23f441d880d073612743be8377026d061e808899f128e266c5e685cf13ea27bc4fd89fd0afa157c42c94c507a2216a099c05d0152270404d85f51386173c5a29011132a228c2d0859f133e251c4cd8bcd122e0a64638818720ce26dc1d781b50265061e1a0857d0ab6463c78a8e4711d104ce2e79011132a228c2d0859f133631944aa82d705aa01bc0bc81870b0615f41a08a6f14da2fec5d395110be60fbc099823684a70cec98c8a3f04a21d44344829d2311061e2e790111912266c4ca899f12aa245c5e68c651146251c2a08f0729c2409c2cf85a105fe12ec1f5834114de29b45fd80e5077e061a0dac2f102c906865bd89c4813706d45a2809b0342385c5ca816484a328f42f98a3e82cb017405489c11386059451e8a3f13de27540ab85f282cb1abc02e80a91382270c2e78165133626cc19d89c5155a26c20b2c1651ae5068604d81a083eb173c51e86b91465068656a81a0836b026c02e8d01170616340d0c9c30b9e14e43e9846903e9067623484d08137026c0ce870f1cad067604d805d033a423c4dc419d8136270c0ce8dc31b0228fa0cec43900ba02a44e089c31bfe4d4c52893591529026e02e8539034206742bd8cdd219a26cc4e389b1015e026a0d0c2ed04a106764e1805d0b9e1f4c0ce801500fe1c3c2c680af04a6100c2a08917133632cc9c2419d85e209420b7c9c901df0524440409b810a272202fc99b132a267c48b88a3128e150c2d0907f007a017a02ec05d138614e42e780ef0bea06740da80111382099c0b781a1134e026c5b888c30fb616841918fde834303bc2fa81b5061e27320b7c539002227044e682bb0fa63f4c10781a10afa11840b787f3237209ac4cd8995179a2e0431282c10ca109ae2e787db200232cc19189b71db60bbc5d29041063505be29c8011139a1f4c2e789a716e205bc0794267939a03bc0da8539002206742fa89c30fa6173c1b9930f134e26b45b8894702de31c41338fd301e6083a133c9c30b9e27343e9853901de17d40ce81b506e64c3c00889a716e205bc11c805d1a0601e211cc9ad128e31c452480f313e1026e4d38b71033a270c2e789b7286604fc04d87110af6437a0afc2cf02bd087e5d089be836b087c02e85391386173c4e6819d165e1c0ca2c81b505de488c36e81a3174a10bc4e0870900a210048ab8d73133e251c0a541b593862734384870301de17d429c805d0fa6173c0ce8b2f28b210bc4e0826b1cee1b0c15d81b502e646e44cd8995133e2e045e689470c4a31c4328421f8a72270c2e789cd00ba03bc2fa819d165e1f4c10f87c7022e165403c88e528b2270417e81b5133626544cf8917169e228c4a3854b0a82167c2d0866b05fe26fc25d83eb017200f40729137039646e4798421f969201720cec05d043e08e4385819c847303bc02e89c30fa614e42e780211cee08e44d489a7122e2dc43ed832315ea478211cc0ef0a721f4c010821f00ba17d44e682ed104e16547a185d916fa0dcc3fb421f80ba03bc2fa89c3139a1f4c29c85cf043e008411c8539002217d402e89c30fa6173c4d489a724622dc41494239a61e1fcc1b9877f16fa2944537806f0e5e31c210fc05d05da0d4c56b41a18b9e1f4c42b826b0782240c15840ef80ba03bc29682ca81df06840778ed300fd03be3e985390d5203ba0d0c05d05e23c4c03f40ef9376270c4e685390022270430585cf017738144e340a79c0a2a3202ec53900ba06844e180bb1382000421789b700221c0c4e685cf0fa61d7421c80ef0c0a029c35f82d1206216cc1568fa926ba536c2db899d06e60e2c5688cb11412285c6b285131d3e1eec4e8826702da0be41c483da814f14e402e81a1138602ec4e08001087210bc4db89cd0b9e029c25f9386814f270c4e680ef0c2a17d4302853900ba068405d89c1000210e400887030fa61d7421789b70cc645441af90ff084e301422b84ad0b6e029c01b8239043e2ad45048a17272a27443b08e9e843f185c30a85cf134e2dc43eb87db1efe087c56740ef8a7201740d089c30176270400080110e0610bc4db8f0d01de2732000c011085e0002077c5cf21be373205dc9c30b9e273407789a716e21f5c30588c30b3e12d43ed821f0b4202ec4d6894703421a741aa83eb003e239c638841686ab03bc4d489171386017429c85cf06f103be4e189cd0c16068402e85cf06aa03bc752900f0a82015420189cd0fe61ddca758fb1281a018c35d86c10e721c444a482f50b6103be4e1805d03420d5434e85390b9e03bc3a082d108060de6786854081df273430591b90fe61fdc2e78d73242226544cf84e51146251c2d080ef10762aac470886106f233d41cd85470a860fac2588583082d0e6e01e80b901310de64e6860b18e228221aac9cd0c16173c48989171146266c3eb87db0653087c2d080bb0b3e) (ReplayFast.packedGroup 6 0x5bc847819f26a506be17189d482df06bc0b2813100f6270c2e785391e1a26d414281b51336245c456887502de26e42a094e11e0e44fc34987111376103478b89b0836b173c19a41af82ca04c403d89c30b9e1c3c4da816f13360cd20b7c285017e01744568875137244fc348816e826304c403d805d015227044e18165035e27142e78689036a266c8bd41b5922e21d41428282835f06bc29f80ce835f05940678131017e01ec02e80a91382270c2e781af142630a44f08fcd151e423c8b18253147a11944db81c90f3633fa0d7c07b00ba02a44e089c30b9e1a243a885f3057e46220b2c0bf138d04c60678557017e01ec02e80a91382270c4f589fd2b4227ec077c5cf22f61ae43a886ef0be6266c4ce8b71231242fc0988c65196208f4148840b08260014407853b113e241455587790c1a127490840cf80f602fc02e80a91382270c2e78539136a271c4d98285019e03bc4e280e90d121c5443a899b19662dd44dc40ef819e26cc03d89b5050a26fc05f89c70a7224ec2fa805d015227044e185cf0d3a370c3889377137221f4659833b087612ac0778164819f26cc4df80bf138e01ec4da8539127617d402e89c30b9e26c410980cf138a064c34889c9015e325c4dd4193815227044da89c7136626c410980cf138a061414286a113061f0c43a898118be13b44908931122610ec94f86130b3e3c1ca7080af0962215478b89c9108207a40f1922c819f0a1435086891fba055c4c188730f8626042768441111224844af8af31166244c20986130cee53847c140bf836a02fc0d7807b00ba075c5c181930a72033c49d85f50152270c2e790c31336267c48b8bcd128e150433384030a0a424c218860f137d06d60d780cf0a7239f20d7c0bf13861c240cec5cf08ed061e3848594817f01742a48703017e064c29c80cf127617d403d89c30b9e061c29c893b0d7e05a40de8431062a26fa05fc0cf017e14e402e82cd0e0617d403d80a91382270c2e789b3033a244c48b88a3133616848088c99010e0c8c89089b6833b26cc34e85391276173c2a089b508060a144df8705035e1d044908941026e56ba05fc69d0a72033c49d85f500ba02a44e089c30b9e26cc4dc8cb30676266c4cf89bf122e2f344a38137017d064e06785f500f6017405489c11386173c0c9869d1b8612044dc89b3196626d44df899b133e0a1448b8bcd128e04dc43a419380ba11e43858539019e24ec2fa80a91382270c2e78b8303260a6459b8439068648444cd899d132a267c48b896f1146251c2a185411372168483f84bb07d6017c01e89c9138a212c4288b11101a078c40c419380ba11e429c80cf127601ec4e185cf16ee26e44e283431336245c45685430a8226d44d9955f227d033e06789c30a72017429a847903262e0c05487d30b9e06720c9c0cf0e16064c2288d708327033c29c84091551061e2018541029b245c4cd90cb1391033e0a6805d019e423c7698b831386017405489c108722ff48da89ba829b1c0c0a64175922e064a0a6c7c700ba02a40a68793114215b4371414d80ba3b4c21c80a91382270c4dd89c90e8a03de3b891b4819f017403d8ed3015227044e185cf2096499c21c89b72862033c4ce8cb103a227240ba874514661e048da40cf8b9e2e0c5fe8343133a32c42f240b78a6e4a4a04dc5391cee1f4c249817280f7026c02e80b700f6017404d80b701ee033c40440f78f3a466c685927a819f4a0455440b78136017405489c11386173c29c814d01ee40443eb83230e8202dc7eb8c3b019e4184a1887930e7102de4e185cf00ba026c29c814d01ee02a44e087d70e82404419180b7286645ec17888a526322524207414d85de2d1470d859481ef270c2e7899f128e14e449d85f5137e199c282805d1336026c28989170a82100c5e6855b137610c43848561212502de808943306460ebc87e8ba28137017404d8539016e165413f84610af617d405489c11386173c07b82ed05e2053434e80af296e05962e7899b132a245c45185430a82271c4e4859f0b4200f425883eb0d22215443a82891365053617882ed00ba026c13f8164828321d4099d43d138d03de02e80f7076a026c29c80b70b2a09fc5ed87c90e1e05948998141076e13fa07bc05d013614e405b859504fe2f6c3e4870f01ee0592072c5cf26b631c205fc5cf202232244cd8995133e245c45189470a8615042cf85a105fe12ec638803d07d6039420b885511c2217c47e883b073612743be81e7161502de05b805d01362d142fa80a91382270c2e78323017e04cc9fd93191746021c2d088a3132a45ea099c3230152270443c8c3b0292094205fc32300ba2d142fa80a91382270c2e78133128202fc6388913114616840438ba3136e4fec19582ed129e28ca099c323015227045b888c30fae167c2d087410922021c5d193fb28622eec61d86b70ac902fe19189c30b9e073c4df857d0a8601548f089b2816f017404d85f5015227044e185cf2022266c4ca899f122e2f3445189470b4231c405b80bf130201140a6813305da253c4dd414d8d3a17d44e18289137e15f48a1906d0976215205fc0b70d3a017404d80a9138240444cf8947138617d42e78c7113362f3448b80bf026626fc09bc57d0ab623a48c7413393ea27c4387862e817f017405489c11386173c04d85f50fa62d1480889951146))) (q (q (ReplayFast.packedGroup 6 0x294435c91b5151a208c6ff401f9386017405489c12196266c632800d0006155c06780bf00f64324a6c8049149e208c4eb400d801a270c0018557019e02fc03d805d015227042c68b89171e007c51f8a0713aa012437b8185147a1c3c00a84c9010610c421c8a410dae319444b401f819e0174001858d001a2e244e180a91382183430480bf00f6173c00f87db133626746328cb100aa1c3c00a84c90862020c21c89c9138e1d142e78e3109321a448ae89d123121b641488af68107050c44040559386173c02e80a91382007c3ed899b122e033c001858d171e00345c48557017e01ec065854300aa27142e787db1336267465889550ea21bf4041865f01ca0b7c15b81491646285417289e281cb173c3ed899d1962020c3a889a1104a14e43e983cf28021ebc02487e08197173c3ed89a1104a2674658865d0cb6020c50992c113c20b941e740838ea21bf466f8082803f033c00680030b1a2e244e1805d015227043068609017e0c8c19f833d003e45ec3a886fd133626744d0891719622094065865b1ba1032e3a885cf0a8611d402a882f20de0ad441d87bf0f6e0b7c32f824d0799007e02e807b017e033c001800d065626dc30289c50b1a2e2438780150992113445f8aa8801b033c006805d0a66270c0018557017e01ec05489c10b9e26d44e389b90092271441189b104ea007c4dd935302ce04c49218aa8803f02fc00180cf00f6270c02e80a91382155c4da89c70092271441189b1001a14cc25289b908c21c3c00f87410e8a272404dd02f1551007e0c282750dee173c29c90c32422266c4ce89a1003e222c65888250386075461288288107274402489e280eb124485240679ada080c02fc5df063d012634480ee801b270c06780bf00f614e44db800d0af62e3c2bd8f0d136a271c4dc8b89065611944d8401f89b2139477d400d936e270c00180cf017e01ec02e85390b9e00348478b37171e10e4376858d003e1e7c0d58b82803f28245288a53051a1d143489188801b26dc4e18003019e0a6405f805d015227042e7800d18e2199c17f85110092266c4ce8995122e25bc45185410b3e168479a83eb012e0254033875100ea0f2c38c849d120a017c00f40758b9e265445185a1012e167c4cd89170a820fac79a80751e2220bc34788fd1c9a127203ac5cf132a228c2d080970b3e266c48b854107d60ccc02f8905093a305c913405f8d3a173c4ca88a30b3e266c48b854107d6214c002805f029e0942033c3eb082e215447088e711fa20ec00f849d0efa07843ac86448093270c2888505136e000c06780bf00f6017405489c10b9e14e43e9846b09e21f5c7bf95851ef6281c51987b10f5620c4411828d0b1a1c3c1c38015094a2754246843102c500364a18941122e2dc446185410fae50c4ac2859f08061d0424885648007270c03d80bf000626dc024800d019e0bdc03d80bf02fd0126033804913860174054807b017e033c2fa8003136e0a6400681650e1e059c300888080cf01243e989c300ba02a44e0807b017e033c2fa8003136e0a6429c8e7700ea0774033808314a228fc19580e48107173c64b819b146501d62e785390fa607d41e0819b02e501260678b8f166e270c03d80bf000626dc29c85950e1e00364da89c7051a462c4e24003801a033c02e85330bea02fc4e185cf00060cdc51b4003817e271c00680bf009237fc29c8e770fa601742fa80a91382270c2e7807501ca31c419e894312823194918875b1056000a03ac00d1375012629c800d1cee1f4c067805d0a6601ec05f85f5015227044e185cf05ee077443281f5078231c417f807502e6026c2418a4f087e45ec3a8918b0a16267411e883e801b033c02e85330bea02fc03d80a91382270c2e78539001a10e4024870f127605342a1854100aa100c0418ea9019607bc49040cb8a7224ec2e787d3036a250c4a08c650eb640ec1b44083802a425c8f94049887202fc02e80a91382270c2e78343133e251c29c893b138e26e44e280750dde032c4e4400d8092033c02e85330bea02a44e089c30b9e14e438c8537001a24ec041816f0a86150402a8403056a415c15c9097004a07ec119873b22de475493b86e882df017405489c11386245c4cd84da801b14e402e80a9019e14dc38c80490fa614cc05f85f50bf227044e1870f02ce36940418f6b0e6e009c1fc9139009a003401988ec8093033c02e8533017e17d405489c1138614e40b787190a6e1e6c3cc803707660124387816701061aec18d83fb0149012602e816f0f361e6401b83b30a7202a406785370e3214cc03d85f51382270c0418da1063201242f440838a7224ec17e85cf06460d3c3ed84ad133626544cf8917179a228c4a385430a8226e42cf85a1137e3d9c78f83eb039501260249341021e020c997416f8eee033c02e85330bea02fc05489c11386173c29c893b029a150c02a816f05ee4abc15b8323029205b46448251022627244e389c50dde032a0b7c05d015214e449d89c30b9e033c0a6854300aa150420187d3017e17e400a816e836b14e449d8667137e1414628855a82df567c938864b162e13d427d8489090e1c3c3e2876d1c060ad20a6c14d138505962e78165133622344dc4165894a22e4ad389c727f226e43488e488263160c29c840326a2150439b89190eee32c40e240cf936604c4067805d02ca) (ReplayFast.packedGroup 6 0x844e8877f0dee021480d8a170e824214101807d0e721a8c7ec40218702030a00fc0011379000e139897e8003008400f80030012273429c800105ea3e14a40803121ce00444e0803513362f344df861b25a100d629c802100020bd4001803121ce00444e08f85202226fc29c8021000600047c282f50062439c00889c10012007ca4089cd0c364b5c05f4031938a000c0108001003e3e14a408009139a00c44e085c5006a266c48b8c9b0a822ddc2088a4913ae186c0ac40358ea2472a018c0010042000c00489cd0a7200c470c8034806300445bb842f05ea00c4159822b023e4f049cf403186b221dc1ad938f0946036c6298031260e047201ac539085e26dc010800300222ddc59b80ad0dda0bd400f8009139a1f4c5c1876d006a25545f0814905660c8c43b87d9132a2d3c02480e1093e1464a894049956a285c6108a08806b14e421789b70042000c0088b77166e1bb400f8f8529020bd400489cd133626a498f8ab5064600d450b8a090d162eca01ac93716c5000601a829f000600d42c58001138a26e400f89bb0822171401087d3000600244e687510df6472c85f93b1133626744ca909d12aa245c6588b4f1362151c6e8869f10ba1b1c6a4850f09be20ec555882f00b23bb201ac0010042007c01a82ed009229b4524807b0ea21bec20889c1239617144cd8955122e3b54af285468093008401a82ed000214e4024837305ae01bc02e806b138101760018009139a007c3e9861b00ba15ec2bf8a4f10ae05640bd89d680bb000c00489cd205a01744904049806a000400f8003001227340248a4f0afe01ec4e0902900ba269a03dc0350002008429c806b802221c42374049800600244e680350a721d4402489c110e2000429c8011006a11bc0104049850240a201dc03b059100d600180090002007c3e98539139a520401a89c10b8a05cc241861b040a1fdc0ba89a8806b000c00480010a72273421789b7006a2e0c70c806a806b26d44dc8539085e26dc146800300122b440088001003e1f4c01a87770f46234c89889b10e16022c42683fc806b000c00489cd15aa46ca000c021003e01ec02487030a72454455489bf0006002403d801f004214e40ee84a5139a00d44e0842f000226dc70c8d45136a26a44d3828d11722dc443a8ec713922c6c34c869700e2203201ac07b003e008402494810e0614e40ee915121fe129401a40498042007c29c81dd1bfe012203dc02105da439c4dc85390022270401082ed2282007c03d805d1552520203dc0210a720bb400f81dd1bfe45040018009139a257c4d389c70efe1fd46558373136e166c0bc81a904c209646198d55139101760108b5716e2178a024c9b9000600244e6801f004214e40ee80111382017400180090a7200444e085c50042007c0ee89cd024201244db846b065650e44d0877f104a02ca024c0630091017629c948101ca0174537867d1419017630d92d1167253aa01ac003001214e4010801f22a207744e685c521be12f43bb8439196a069c12f8259006a355499689b715a20b448148741146e04045064021800600244e6853900ba008421794588043007c4dd89c10b8a017401089c5136607cc4d8405d80ba00840018009139a2cbc64d405d800601ec0108009139a01745bb8c9a80bb000c010801f0a7200244e689b3003226dc217807f00b901ee4d98003001214e44e6937700f6004421789b71a122b4405e88b7134e26d41638ab5019e006203dc01f000600244e689c100fe01ea067c77702f2022a010c01f00fe0082065c083037102fe2e2800300122734498899b13520ca43eb4021817e00844e080cb000600244e68dc300f5032e05f8021003e14e404d801f138214e40018009019d02fe0018009017e1c0c06580211382007c29c80cf819e2732072ca33146e1e9c51f40cf937e26ec4e395e11951032e00f807e817f007c03f8b49057600844d989c1003e000c00489cd1372211c4cd8995122e2f345a7885d0b8a14e44df89bb2bc23ca421b902d1e0e0e0c42d4021803e14e40018009139a00442178703136e008404180bf019609ec0d1851d0d9a0fdc71b8777136602f44d38ec88197000c29c80110e062dba05fc003003e14e400880210e062dbc04dc7030445020e3818b6f16920992010c539085e000c6e193fb136e007c00080110012273421c8021134e470470740218a721f4c5b880bd1b9d007e3e98539000600244e68593003e253c03c874b1c2e008404189c1002210bc29689b7013612f44d380bd1365026e3bb8e19060209e40e384a681071f4c00185930012007c3a58539004201e470b89cd0e1e165c2e2807b010650cc3eb8c9d0e82026ca594083800600244e687d30a72007c2c980790e96385c010807b010649b400180090b26007c29c80791c2e26d2041c995169e1fd43bf8535138d01ee4d989bf137226d41c08f2880bb000c00489c1139a271402e861b137d01760ac89b080ab27d453689db043228da010cb890041007e00190450fa6000c00493b0801b10e4ac883428007000c4e180bf019e003400f851b0339007e001805d003e00344e180cf017e01ec29c87d3033a423c0b380491552002c0b48f5b00460db46e340499552080c3c7873904c206b200fc9c9087200344e18003019e02fc03d805d015227042e787452196267465892bd003e)) (q (ReplayFast.packedGroup 6 0x6a455c820120d5039621780450a6e049400e87170fa6006c02883ff07f6053407287c524ae4744243821100660f52072c01d085e039416a82010351053621780450a6e01441d691d0800b04c40a5877f09ae0dcc38c8087029a077c18880050b3e16e42dd82eb0fd628ec3a086d4829b2bac56e831e800b3194098814b000a28f451b86391475052e4f089df0c72276a002c2751ee6316c25a849d120a232c00280931556060c4244131946a27644f98a5f14b2055c20a41258fa6006c217824e808b0114313812524ce013a092c30d008a012c2b7807e822b182c94c40458aae1f4c00d830d0096007421789c1024a11840dc8131021a4b1c02789cd036e182c554812b294216ec4e387f31352269c4d589af18ca21d44618cb1104a16842cf8045022a1bf45d484e107de387a08ac9fb147a2a3c4f092c105ce1bdc6cc8115182904c6092858d03721f4c00d804b003a10bc098814d1552080c89292850c4602e405987a882631d9c56e8177155214bc101954d1ada4a1445282d3089a15e409885cc825b27344e0860b19ba052c063401d885e03843e9801b01462cbc059821100390496025807e81670844027401d939a1f4c025801b0bfa02cc34e90cd264a1c4429b8df70c923ec409689bd135a251c4d388c313522f3448b857b003a27042dd85a10b3e15043338239010e12442018505024a06d423d8502825b1f4c00d89c281671f4c21c801b061a012c17881b1138227340598a3b150627e45428a8714ba1bbc3a1812d1bee18847898e2b155e293495c895119e20a6c1448b4f0d3e0852096c7d300361bbc6b78cb90332393c4d489ab135e06cc14d895518ca32c4412815a816710e418689c1139a182c0e38a5f146a298c5308d7d0dde35bc0368cb908fe06644d489a7135608f41398955118625ac658812d0165071e4e689c10c161f4c21c801b138e16ec3f989ad128e052c4e682f10e2a31d44df8639138906b600089cb08720c34025801b138214e408d81ad0e1206e46fb893b038e0bc40168e52838f000421c801b002a06dc92681c58b7614e449d9069135226b448b8bcd128e150420181b4836f28ec54189f9036e2a1a0dcc709085906b629c80011396046c025807f035906de94689de835b00044e5843900960bf400d8539138237dc73b82091cea41a44d489a711ba255448b8bcd118638ac6c585bb047250ec68985a10b3e102c72589f08237012c381863f002601fc29b811a807f03ac4e08557258e10e43e9801b13060a1c1428289051626dc4da804f139a37dc7d889a9179a063401f857b1cea156c21f8e5c831b31942ab83051b7500fe2ab80eb0fa6006c9638983050a26d414389b7009e37dc4e68fb1135632c44d48c65051225ac21c81ad007e26d416f82e70f9a1bb43db951d0da645c40c68e170486278458889e4807f03ac9638983050a26d414389b7009e27342ab87d3003637dc7d889a918ca0a240d5804f139a4b1c21c80eb035a0f1c1b9838301ca00fc31682dc835b09b413a803f11fe293c70b89e0835703ac3e9801b009e37dc4e68fb1134e25ac21c81df138a2c444e4419d887203ac3e9801b0fd61d0402f81df0e4e290454a8e330c8649544f2405f80be0c620cdcb2f0e1905fe2cb8439139a41a421c89cd1bee3ec4597924c82e726ac65889a912aa33ea0b7c6ed0f921f1c178859117f904be345881516221aac24c812f235a2c74285889482cb1df45e5416386720a920aec2d92232407a01fce550516260a01dc03f007505668458b9d1a1d053e3658360829b2aa41018aea816317dc05841439ada511c08380d1000d04c628093d70c9d048608384b881170e9416d810b0115047e1a78425145e1b0208ec68d0ba904662b8810191060c82078c33b0b520a1480b40ef8d121a6c38384b70bba1452072c31906420d5c08140b984ba09841dc831911060b7201ec325050e235446988ad114e0a94184933b048e03c401e80b9107903864de80db8002272a067c73d0e724f5c27d90da818700644e740bfa0b61f4205ec7d3003607fa059c4c7042d02b64cd89951182228c2d0859f012a025c24c849710ea1a6431d408b9a322fc2042c9dd015227a203dc18b06fa0b1a035c5cb0b920b043bf89a9134e26ac6328b71114e230c65886cf1ee63dec417808f112223f440685a5052a393c122849d0faa13643da40038006006a02ec4950b86167a02ccb5725e215042a18ecf081a2b1434c86951529012600189b8806b080c6b686a300f900c6292801e800700244e68003193500860218009139a3ec429281f08007007c00180210e220572010c009139a007c001858f219a272470c81b71369000e00f833b0012273432a82990fa600840188019136e149c4e080471c3200d44f282e704ea1bdc0018f4b0eae01244d389af16e22094a5b90d51fe6172c1c2881910de0462024d0690a4a29c201ad46f010a26545a790690a4a276a018c021003e00244e6858f05321f4c4f18275006a26dc01885270b72011c6598e19152a26743a28cb120361eec3768dff1e9a14142119257091d00c600489cd003e278c01a89b700420a643e980310a4e011a01ac2a9182500c64f182e70676386454a874528de406c4cd86ed1bfe22b41554021803e00244e6852700422854338852514dd0086004801f139a00644db82990fa6) (ReplayFast.packedGroup 6 0x5da067c43924be2a52036c02d0006272c186804b139a04344d380cf12a619e4aa6806d147a27544f78fbd148101b601680031396012c4e689c1021a033c33c954d0206269c4a989ab196225ac461809d0256006c002853901e6273c4f089df0efe0efc4f287430726059403682170331033e4d58cb1134e25ac00280b100961fac06787670a0d040e1ab831302060b72086cb531f6103ce01680031396012c07992170cf25532079c00313960c3402589cd1f62269c4d589af12d632c441280cf064603cc19083731cda375a079c0050a4a06aa067d2c7000a02c418687eb077a0672016c00313960c3400d89c1139a00140bc81a3028a06547a98525005a02740528b53019e269c4d5874115ba230c6588d6d242e0b4c16780870b4a124439f8777138e0a9c9f540a5813a273421c8fb118864b4c97289ab049632c4635409d8dfa2a3437b89e0805b000c00289cb016248ba001c00305de2e949118399000a42140a28d7b06424aac1a58006800700b44e68003193501be5b88d7280ab0bb41054003805a1f4c0028003013a01542d540038006273401689c1000a24bc6818dff014a007454a863514a100764e487d3139a27046ff80a50c163ec42df80f3003a01ba079c9cd138237fc052860b1f6226a463289ab196226c4229933c814b28ec5438a8513be1d143e7852514d501be4d38b71066a26ca033cbbd210900b60338005005a0bbc2f7922280a32ff44e68d73133626744aa8cb1236a3a2499989f11f7a275a023cd730fb227e419d8a3a805b00142928005008e000c597816f139a17d40289085147a00b44f7405f821a05cc0bf4047800a00ae1768b6b0f49000e3e989cd138200142c780770006011c0bd8067147a00ac4f0806f05da3d342928a6d0daa1ddc21c8603100e42147e88ad900bd01be0bd8a3d00a300ac002852500a1019e002804f8e0638ec3c64047800a01dc2c787d3139a2704024804f219a24bc6ff80671dea273c02391cd0a4a1ffa033c0050b1e433403b892f1bfe27044e682ed00aa10e4842816924ca0acc08f85250e82238c03389b102f2186c36a8c4280cf001417690850a4a04245378a71028a43cc955808080ab001404e8807210a033c43f404f80062712022c0a50f5100ae00287410c062e0a001c04f139a011434e800500ee163c3e9823f0ea200ac92a817b14a2000c95686fb1fa601549638fb1169e0daa02ad08502c2233a015c751139a08fc02780450d3a001403b858f0caa1f4c4e0853900aa29bc33480030dfa4ab436a8fd308722eec38b908508c200ac5a940558ea21a7400280770f4a01463e989c1000a015402884390c063f44842839500cd014683489a713562dc46588ab123b5013e2928004805b068c4ea869d000a0a640168a412176180a022c69d000a01dc2c787d3138227343e58b950f8e0b7c17889ef0dda275402481570a4a01543a8861b15820c8c842802d1482180c6b692171fa2177a016cfab2a0d007616589ca800b038400e842f13821f4c025830d00360114002810d00a22974016804f150a27340e68079036d014602280050fa6006c086830d009600742178051294214dc0378a59085e1f4c00d8e0b003a273408d80130fe629842038a4680a3011400287d300360434025801d085e2704016804f139a37dc3f989c70b7627347028115137e01e431c80f313f500b600280450fa6006c217802d00a201be1d7880313da04849354051835a2732016c42f0a6d001621780450fa6006c186804b003a27040928005005a0144037810f100627346fb801508c2270c0938a6114b204c44d482c0824f4da405c410f803a012c18680150fa6006c230842f13820dcc1d789cd1bee1fdc4d489c70efe04c44e180b9838a26fa037c06f075e02e49b489cc80df1f4c00d842f100627346fb93691382057c73b8e750fe601bc4d482dd179a05e4abe824b138d014602280050fa6006c0288e7c81731f4c00d8e77003a2ff4217830d13820dcc1d789cd1bee1fe40af89a913562f34658957d1e424fcc31c8f6480a310bc02880a5875602e2028c01d000a005402287d3003624ec3bb842f0a6e00b44e081a900a20dcc1d683af1a6e00dc4e68df709ea1fe424489a90806245c4e18b151379014616e842f017200740028015005a0114820944706362b6c0288573083227b49eb402d800a049421780450fa6006c1868537029a0f644e68649024e24ec0528777005a0c343e9801b000a10bc0228537029a0f643248125139a049c052801d05ba1b84108815b15b6132c2679092814b46bc3718bed08960294028831b021e0d5c09441278fa6006c73b842f13821fbc6fb815f0306049c4e181b38b7626f2093c127018d060e4a1893f179a2d3c116415f94d629b452c82eb122a29220a6c045000a1f4c00d83ad075607e42f0815f037d03965e79028800b011400282110fa6006c3848e77085e27042ca89bf0f96039482189cd02b605343bb86dd207239d20adcda30bf5053656d8add16021cda072c42f0fa6006c4e08373075a0eac1d782cf006e27346fb879520521bac4d48431179a475a002c125003a1c5c23086ed085e01143e9801b061a012c4e0853701ca24ec10885b9029a0dcc1d683ab075e00dc4e68df7261e26a44d389ab135e2f344618cb1138e16844df8d8b087e00120a6c2dd1ffa)))) (q (q (q (ReplayFast.packedGroup 6 0x2a026ca350b7628ea005c0050016028c1084033808226ca005c033000a10bc005804d138e2db41b7404d8e620184002842f1382000c4da82fd139a0104002842f1382273400189b50e620a140058061006635fc01a82fd146a28dc51d8a3f0afa0d8c7d3805f1242269c6c584bd08621ddc026405f8afa2d5c4c18d2929c2100c1f682d1147a31643198e2680830a141708bd3040e1ab463689a9134e04e445688c30b42167c02080ed07e6204c431839b02c60262005c061000a10bc0198d7f0096270400189b50d86017c4f989ef13ea27e407a878b0afa27344f880af04221f9c72d89fb2b4201d43bb8c7d0622002a03ac9cf0dee09d4a29852b143a257c353912280bf1f9c191805e80c3001421786051bee20046a8880480bf26d4127805f146a297c03089d8809f1b0c4e6804f241e269ca75405f936a0a1436189c1049e027402f89cd009e052c3bf86931039017e4da828500be28f45368a8313c24b04170857d030a246c45a805b06e60dfc1be8c7d19d6110472a85891ee5018e14282e100c2277c4ed857d1bce246c36288b711a624844ba807b1fe22ccc41d906f1b5a31fa030c6890a45017e34486c31276270c0c989be8067001410880a30ebe012c01a8add157216e400180d300c210bc0ad8f4515520c7c39987350066447426a809d15fe135c400860506e602d43a089c10e3226d417e89c700ea0f9c02f80630d120a4443a88731a0a24c411e85a10b3e024c25887fa80eb000c4da8005009608442dc803515ba2ae4554875f0146034c030842f02b63d1418f87330e6a00cc88e84d5100218144e3809d15fe135c1b980b50e82270438c82fd0072018e02f868900c6255443a917516460a1414793fd139e24b478840638d122354498894312ee16842cf8063050a27cc4f789f513f2273c58281d50afa19b40aa944507d612c40e540638d122604682895107d612c459186f327fa413c4e7405f94be30a451e8a6d13f62a0c54689e105c215f4578925d22d22bb445e894316ae227409b4033885e000c1b989b5139a37dc01995510fee017c4d38063009a03d433a828502fa483c0274063a33a117a019c9cd1bee19241b980331276270c3fb89ad128e271409686671cca14144e38cbd0a05018639592930639017e1f389cd138226d46fb805f009e0a1461489f313ea27e431c89fc80bf26d40268431089639dc0af80e51b160e044928a3511f223ca027cdf7139a26d4a75893b26ee26a445c8bcd138e26fc2d3855f1df22bf2026cfe10dc500d601a8add1572485c0698210806b001421782030c461f92002c225009e14942fa85271382001484294471ada021c1918143009a1ddc40289cd0fe6269c5b888c3006a01d42d2404f800a4214a2385271ada034400380fb009e050c2c78680809b001484d40258b1e01844d9400b89a6131439d4005a10a002c29483170a4e177c01185d1000a3454aa880250f2a018c7e840258a4a00141cf8527139a002c2ef955101a603344e08529062e021c58985cd092213bc0228df70b4a230c4d38b52800b002c18b85270a52177c01185d1020a000c002897d0b9a1114112808080170dcc00189b50a4e01348428203242e1494027805f00fa4294892930515d6009426184c10eee0e8c01b955115fe03fc35189cd008a37dc81187a90ffa0b444d489ab117232c44e1800b01e605e4370909301620a1489681af058d02c64f789f1201a273a005c52500162c3c0cb870b08b2195caa685911a61017e2939085242e013c10189c10e822b744e5805f2aa20e7c1a5923507a60ba44e68ad9099a1ddc1d187950d0601b62e992b280bf421490b8add0e820c8c2928203001601342938373072a017c0368aff0f321734040cfd102ce0764450406d939617d4618405fa10a485c56e804d072a03343518527009e080c005800300121114254897d0bce001402293d71c76147a027c2032122188a026c529009e0d1c9cf92170099013e29389c10096272c1b98003210a1494403921706460d3c1a885db0eee0e8c00280ff076627343fa89a716e2230c01a8623214a047c24884c1008a17d42cf8b97134901162c7867e806b40544e5400595a63fea001c0050a4e0014842803500060ebc0628009000a02c42ff804500be013c0368ba309d6034c003406d81be0dc2027c003075e166c0368b7c808b35b41018b20806b000c1d780c5009e0204022890f1ada511c1018ad301a24aac5be839500690206002908500060ebc02f808105ba3c046bd8beb01a213ac0034081800600140598525010102ceacf810b24c101b60a281011af5017e0018009075e00146a081a30a4a489458389ec809f0ebc0048005100627b405982250a4a1e749358b071a8215da022d0850009000e0028003210900b64ed900d1491000e00189cb061a006c002802d00be3d4c292804f0bda033c036820304e201143b7406d803610e44e68fb11352319499e89ab196237fc03680ab950e2a145358691280901b67b292c5201a26ea02fc0050006272c058830d0096006c4e0806d0336149459780ab17fa38b402f40ab800a000c4e5806d033600b43848e79037e0eac055811927e901b6016800500da1494067c2f1021101b601680050006272c058830d0096006c4e689c101e610e40db860b00da28fc54680cf13c503ceaa686790b5e) (ReplayFast.packedGroup 6 0x2e2a03fc059000e0bdc4e285ed1bfd019600389c680b3149403f80050872019402c8007000626d404080011396012c17d85d6810329844ec8a5f146a35f4295407f80b2001403f87d301d60d3400d8525075101fe0328059000e000c4da82fd1396000429283f514c2276452f85331b3a27ca036c0050872272c5c1800700da2732032c52500ca26f203ec0051afa10e452e8a5f000e298421789c1148e1bc403e89f3236a012c4e5407d800626d41428a5f000e298452386f1000a4b1c21c94c11afa4c8c3da4065800e271c00089cb0036012c2178059000626d429f89b313820a14074405f800626d400089cb0036028c8a48005085e270400392c7139a017c1428e4f1306182c4d3841b1475017e00089cb0036028c8a4804b13f200cc4f74059a63a00044e5804b033e01fa022c55114b900de2a88c9329b1004e37b83e5002616ec01b80b1201a0a147e68a52806f061437b827505ca25dc4ba888b115a31940e18c7329b21b5c95087c113fe119c80480588027298497889d9146a2e44523400780fa001c01b8741008a004c38180031c760b4420f852500af20e413d87a1034d011602280370e8200145c187e7139501160028037008a2e0c4e5874100262dcc56d40518e862792022c0370e82001c03e80131c761c0c16886bd083e08c40b88525107100de01b8703002638ec003807d0a4a463467b851c806f00dc003807d002614e40028003136a10e4043804501d6270402b82a11c76017c0db924d17fa0f5c028858112ee1e7c4568bcd0b721704219855f0fd201c419189b9136627141428e5880af001402280eb010e10e401b800700fa004c00189cd1bee1fcc4d58cb11c7601465fe83d718720f82022c0131c76001c4e58005087200dc03e800317fa014405489c1008a0f5a028c07d17fa00dc4e58005000e10e40018081138201441f04045a36a0f8201bc0030026163c003807d006e38ec06540378102001400984390012273400d858f000e01f400189b50a4a00dc376804500ae0e344e74057842601164d989c1050a01143f9906900ae3b5c53889db1f4a3ef2022c2851352269c4aa88ad16e21f5c2dc89c5290a2c0c20189e5198e155201bcb4b0025001e00980050096272c01b80071ea100de3a08b830e0620b2003c597000626d40498009139a01f40098455094a012c00284390b1e272c14c82fd015e4d144d389ab135e2dc46588825006e46f42dc85c90b96001c03287031e8620b42f586bf084a1dcc3ec820d068a00244e68381136209d40224065800626d40498009139a0bf4002807d0532012c4e5801308aa10e40579345134e2dc44d58cb1237a17242e58065070226a44aa803717fa165c2dc8007135e20944b584a5008a316c960812f13c901965208a3d016a30ba003c0050026024c22a8009139a000c9a289a716e2001c0098093001200142948703044214940fb40078096272c9b680030126002400984550a4a158c5c3858f00fa0c6c08391f500ca001c0118428806f001402580130126115400489cd000602bc9a289ab1962269c5b8859700fa10e44e5829905fa24bc40f870904521f642e485cb064602d40598563066208848ef80370e563e1a05ac9d509ee1b7a059c04b13960014009809308aa00244e68003136a02bc9a289a716e201f4252892f0fb20cf41c082290b72421409589af104a26ac658896b08720bf40228275258227947f183a111322c72022c7bb079a14140888044815f165c0498009139a004c22a800300fa001430d80af135632c4059892f103e3e2402b82af14e243ec4ed40b38026024c22a8005087201f40438a3713b61e0c62d40af8006024c00489cd0026115400284390a4a04f2049c04b1396004c0028093145214cc4e684390ed2270405785d3138502be3a08b830e062dfa049c04b1396000c03e8013000a26d404989cd087238ec05980af1ea102ce5438a3b13be1dac3a283811b6a316a057c0130096272c71d807d0131024e03e804b139602a44e089c30126026600284390aba01bc4ba89b10eea1792049ce3b0025009600289cb0bea10e43f989a716e227040128a71209a3272012c003004a26d2043c525002501f6009852500f90206293801280fb004c3858e3b0f0d01ee958887480c310e44e289c913761a2c3a186fb1f4621ca02fc605071d004e4de80011396006c0099267022e017c051872919461fa43f282df06461d044e180011396012c2178005000626d44e085bb139201844d989c5050a1a2c3e184ed11661a941514061938216ec4e489b3138a0a14345891b10e613b4579955f0d55017e00989bd0002272c00d92670542012c00182fb0f92061c3e54013937a00044e5804b003610bc002805f00c20d341d4801300fe0b32030c05f000626d44e689bd0002272c025801b085e2704002806113de290451d89d5009a0a143058fb7268a28f44d68013128e4e82030c9bd0002272c02f8003136a27340028439009610bc4e082fd07021fd44d489ab196201842dd860b0082273c05880d71bad01864de80011396012c00d895500be00140018f33002601fc04d405f939a2ddc4dc89bd0002006c4e18033885e00044e5804b000626d44e082fd0b76182c019403585f6439a005c01f00350016005801b000200144de400b80160014070400b806a2aa4002842f0c6e)) (q (ReplayFast.packedGroup 6 0x8600689b90e62004c0028021178200cc0b6806d00862702019c9cb000a016400385f5002627347d889a716e200cc0008005085e298c0228a5a8067001c02c85f50026273417a803312e24ec2019c005087201640038003005a26d2017c59100f100b64d889c71bfe194a010c9cb0002016400380051fa601044f9401380b2001c002839f24e100360108033001a00044e5801b014601947168013000a2722009c005001a00044e58439004210bc00d804b0066270402c8007002633e434e8003136a0bf402f92710fa20dcc26b83a915b612b43c486ef1b8a45b443a8d05130621cc1f4896d12ee257c11e8b110f6a3bfc0c888cd199e226446f88ef102e00bc41b84430a2a01c4046861d022603e2006c021085e270402c80130d3a001c0028003136a298c5308a59001a1f4c025801b087227cc52e8d7d050a00b444d400d80b2008452c800714c20014531842f1382004c67c869d000626d44e58b8308720fd4377800914ba382c6798045005a01bc908889b217e00344ce899511a625d424b828f05860af40c5896f11463f0c10b4033804226f40198009004210bc4e08059000a001c0098cf90d3a0f1400189b50002272c04e804b087206dc1d4924d0b7615f41918adb138e12b403180748067008421789c100b20014003801319f21a741e28003136a27341c092df2342186c3fb90b7000226a44e5801b014a22e45e6804b058a1cb2016c461004210bc4e080130d3a467c03e402180ca004c34e83c5000e01640028439005a00cc004801b04de0124010820f0c7a11c2019c059137e004c032869d000a00b402186ef0066270421c8539000e33e40018059136a01444e585f5008e2f1c1b58b29123e20d410d40478dde1a741e28047133626744ca895518ca063443a8cb112de08f44518b2322ea233414290e90a7603bc10b89fe80a3004c00280650dde00cc21c800719f2000c4da82fd0096014454389f9050a21d44c1887322da25b44bb88b712be08f42208f2f1dfe3fc4466847280a3004c002802d006610e4032800719f214c4027cb2b137500ce009869d000a315c0259241000626d4142802d087201940038cf900b21d0c3778a7116ce2cac529402d800a10e40328007002633e434e8003136a1bf4019802d18ae012c9208285103a0142019c009043a006a016c00700261bf40028439000618a40328539000a001c0098cf9000601644da852b109e276c4f28531005a272c11f808522f601bc90885bf113626744ca8975092e42fc147896f047a228c8748216805b0014003801319f2019402c8003136a14ac4ed853113ca14e4075804b1382273c142889a8027001c4e38013005a273400480a9138201640028033139627140278a7114d61d1403789751a5601fc524404f805a273405489c10012004c01989cb138a01642fa8005000e000c4da804f00fe005c75489bb0dea10ec4d98285110e45b4543407f80b2001c2f6404f805a273405489c1078a002400980331396271402c8007000a000c0f58a9d013100fe2c8870f102100ce28689c4802700b44e68009015201640038005000626d44e389bd0002272c025927106e6004c9638a6d13f638245418c2905c245a2009c0011396012c001805901520024002800724e20dcc3e884d7087227041e289b50e522c141f2803300261c3c56340338002272c025800300b200144da884f13b6273c4f2857d050a1a444c18aec805b0f14003800300b200143f7802d1396006c075804b1bee00fc019804f138d00ce01f802d1396012c00d8003136a0a144f9803313f100fe02c89bf000626d401689cb003601fc1708065000626d4002802d1396001c02c801b07024c3c4d3807f050a26ac6588439007e3e6454785ed0c8501fe02580050fde016400392fd0bda27ea01fc04b000a1fbc02c8007007e4904020c5ed25f900fe3a0800501d6270402c8007000626d41c0930f135e20944d389a918ca22e43f78df708720bf414290811fe201040c485b916f21fac19183c7079200fc3d986610bda02aa016c003136a0e0404089a9135e22b445c8825005a26cc170824101e100b6016801f000a2e0c003807f178e070203fc003136a0e0404089a9005a007c0028b8318ca001c02c80171d5210e46ff809301564bcc2fa89bb0b024b5a016c003136a0e0404089a716e226a46328001000e0164002807f010e00b42178a5b14c6298452c92f10fae1f6485b88cd03a6172c19e8291182900b600283c5000626d41c08081134e2dc4558807f1352319402c8007005a4c544fd8bc725d100b600189b5070202044d3800516e22ac4043807f135231940038059005a024c2f692ee8127163c63288b9000626d41c08059000e00141ee892f138e3284962402d800626d41c08081134e00145b88ab1010e01fc4d58cb1135231940038059136624bc74480ab1376198c0168c83138d021e00284388103001c00290d280ff269c5b88001000626d41c087ef000e016400287d70fb2032419e807f085e3f0452d8a6314b24bc40e985c9093242dc285883280ff269c5b887d9067a1f5c0648ab112d626a463286ed000626d41c08059010201fc2bd858f0b2217d43e48059000e0bdc96b86f913b501fe376807f0f9902063f7800700b2001417e91c513fa27fc4fd89f50d223cbc2f681d313e212cc21d882f2a66) (ReplayFast.packedGroup 6 0x30f421a89b080db0064009801100ca012c07080510e3224f4008809d1382000c4db89b5051a01b403a8605189a01f64e389c511d626c203dca3d11d6275203ac9c700c3011c2dd8003136e26d414680611262250c2cf85a10cce0bfc2578095138a1a2443984ed12c6102c1cb87fa80db000c4db89b5051a270402389cd15a2182c3fb89c700c226a2035c065009624f42524065800626dc02589b5051a00640098011000e018c00b80130032012c0708ea909c5018e4e080e9138d018645c88750d1255c2025c04b05da00640098007005e017e3e58d010b2900be00889c1008e06cc0238011138227343058f0d0006076c01789ac80970064009801101c2012c0288bdb002214dc27f405180061c3c30c404b80320bb478980208027004c2c88b950032004c5e380150a4a00fc3b180470006272c00680a9138216fc025899b2b09012e4da8003136e22e44e389b11a4626e2006c0070bea0032009c763002501264dd81db13520c144df40138a4a004c4e58047015227042df80070bea00644e389bb04fa4912009c5250032273400189b7008e4b244e08013008e270400c89c713522f344df9083137500364e6800315a212940068c691b7900be4a38eaa8033006401780490872189c292804a809300bc00c800700921c0c434854d22a22aa2024c049005e011c3598051137a26ec4e2845d13910146024804b805e14b44e080472096153c4de40498a4a00ba011c72703ca1c9200cc023003226fa01cc9cb008e16fc4da8003136e26c4320888c805f26fc011c04901c2155c02480071276000c4db8051008e156402f869d0e064a241d387c70b2a118411a8447136a008c1b2828d005e416c81b95210a6e148400a81bd0b72145c21880390ab626f462f8aef179a0fb44a184bb1c862722017c04b089200ba02fc049137a017c38489c500c2425c3e4406180a2270402385bb0e12155c02480071276000c4db855900c227341ec8fe7075226d4191828d00f6272461e871a80c3011c2dd87090ab2155c0038633017235e42ad405f8aae0124003893b00a227040238559137a16ec7558175128501662dd851323323a1c4f04051809202a402589cd008e156400189b70722350c4d68947134e229c4d48bcd0aae0124003893b015227342cb80470ab2000c4db89b5137a26e4000855f20a641fc4e5874d00e2047407589c50e060e9a025c9cd000e011c2ac8557000626dc16f82f705da24ec4da8ad11a860a3439089a9135a26bc4de8073122e22e45e68947104a156c4dc89b11f8a1d34829921f1e7e0fc419381ba8093149c0018047136e2704024804b136a01442a987031c7638944e589bb01fa252c41288c680a301243b1804b136a012400189b71382011c4e585bf00a211e4ac289b11342209489889b880a3270402389cb0b7e012c001855901122732025c5570f4901262ab87a51382011c2ac8003136e26d44dc89c900a2272c2a689c50092012c4d84051851a0cac3a285bf015a1f72025c003136e0a343a184391a9201ec4bb4049800626dc4da828d008e2f1c0304047800e270a022d04b261101064c88a82805b001c4e189c7137e02a44e08607005a272c2df803184fa26ea016cdff015227044dd86072106144c13e89250b7232c43f287411ba1009629280a9138e37fc00380e119ba340421c80290e82270c4498cbf004900a6003800325d5009601089b91a0210e44d980a91382000c4db8f03137a0dcc2dd920d13763aac4bc89b080430bb45b587cb0ad6057200cc0311395004e46d89b8800f001c005400d800626dc4da828d19c1001e922801b0fa600242c78007001a0f7484e93b0801b001c00489cd0036000c4db8019001a2cbc0094019800e163c00489cd0036000c4db90cd00272b4429389c12052269c01489b2800f163c00489cd000626dc00380131372491400c802101861d9429382750012273400189b700360cac1bd89c10c3640a44d78825078e0b7c7a18ef5004a27f2010d2451372004c4d88009139a000c4db801b0b1e00845dd86ed0e06149c4e0861b138e1dfc012c06b2871008600189b700360cac00489cd06f626d4252828d1e7e235446888b9169e41d470390290e0627244e0809f1059004e4dc8003136e006c1958009139a0dec29289c5137e1d44637861b1ea1001e00d87d3001224bc00382df130e4ec2003c01b0fa600244e6892f000e261c7ae8003136e0cac1bd8669108a09d454683c72b2a50ba003c003136e006c7ed80090006001c1768ad1125e006c4dc89b1108a2712006c01b0fa600240248fd2800f000c0049034800b02fc001c00d000626d40108285000e0014616400d801a26e40168013014626f48a480da802700b40108299001a016402080451372004c4e6852700490116016800d13720be48a483671afd010600689b900670be43e5402d8042001c00d8049000200b44de82f91f5900b60058527000e006c010800b16961bb40018005136a00cc4f1802d258e2e0c2848a8c805b00244e6800700b200cc956800b000a000c4da892f087200b2019c0070036008400489cd000626d41428059000a00cc963887513521f4c0f88fb080672704003802100162d2c3768009139a000c4da828500b20014497843913621ac440e861b0d2229c2010c021006626cc00d800108aa26f2019c00d1371))) (q (q (ReplayFast.packedGroup 6 0x7401b89c6803b00744e58019001a00d4014401d804602a400e89c08053008c0548025003200340038003005213542b340378006008c05489c1004a003400c80470d8600dc00280310e324b5496685590afa018201bc0230152270400e89ca806302a40128019000e093c0024025804a4c9401b4025806e149401886c3002200940068003003234244da8047000e26dc6ff801f1396093c01484390e821b0c34286db11260c949ab8f9912e900de003800d00060064684852500621b0c008802500c500c601889c6803b000400e8a34806300340188019136614940128003136a26dc4dc8375064a3c0c46a88ad12723204381835f0ad100c64dc800d1366000c4db8047001a00644da8d09004a149401889cd15a24ddc4de9325138a3c3438583251376096c63089c100861c6401b89a9134e26bc45688a704ee20941528ebd200e4cec184805b047500de0238019136a318400189b719563cf45c28d63007a10c461191790cb23392018c52508f203840548525001a001c0019325265500be00c89b5000626dc1ba800d27f62112013c68906ea347c3f140258a7e163400c800d1995007600c89b5000626dc1ba800d008e00042df89f309e6276200cc00d000e000c4db8019003a163470b813f003a009c29c802f002200044e58019001a001c001819f1a024caa00ec027008e14e40178011138216ec00c800d003a271c08a89cd004a26e200ec0270002272c00c932505e214e40178011001a001c0018031003900be00689b3000626dc006802700322cbc29c81b9005e2ff435780471e1a0a1c4dc89c5136226ec12d83250a26318c339868d0d1e1d4c3aa8ac516b900be00c8b2f004e06e400089cb0e0612844e080011396000c29c880b08721c0c00689b3008e16ec00686af000626dc4dc85391e1a00bc4bb89bb201a26c2018c02900be159a013d31d003100864f789fb13fe49043f88b3c803300640038003136e008400889c1001e0a1c0238027139a37dc4de942d138e16ec4d488750d12384c4df40278032008400780271a0600640078021004e000c4db801113820a1c00389c717b603a2013c003136e00c44dc8027136100c64de80011396000c4db8011000e271c127927106e626e41438f0313923e644694021803226f40188019000e16540bd80070b2a00340238003004602a44e08045168610e401089bb00b21072018c031138202a459780228063006402381b3003226f400c8709001e2f6c4df8007127626e40238559000626dc00686af064a421c4d88275005e235449889430f2e3c0c76085a1231e27341bb830707b237ac4e4874902a6210a017c325050e245c456854112723a041514019801e000c4db802f0032495402380310152270468189bf1376420c44e89c50d124c0a018c02f00322cbc92a8f5100062734023860b009100be00c8b2f138d00b604785a4803326e400689b3008e26fc2ac8019005e00b44d8402f800626dc4e6942d1cde1e5a016c0150032000c4db802d007e009e0d089c680330064011c003136e001c006813e803338ec3c687030dda00340038003210a17bc022801901aa07f469a8147044e48f2010c9f5149228dc4ed8a710e4629b200cc439000626dc00680071396315c4574017904226fa009c00325ed003e4d9800d801e14940068013002e010c4e08019258e10e401b8047000e000c4db8f0d004e0084304860d005e16ec6a385c114c2291c53186f10e861d3cad88022805f26f4023800d0026005c0218007003200dc786802700421814007801d258e10e400089cb1002483462483a92b3e098c3768cc111920524017917111ee2712017c9bb218a2712013c9c1147e28cc51a804d148228f43a18c1a8043003400b80130086011c4e081b3008e004c01b8439002e3c3400682f70086008462486ed005e1f2c1e1816b004e12b44e08003136e00c48b8851318e2250c4a08945122e230c6588d130b42167c79a87bd151e025424b906e80631e7c4dd402f948e298c52f87430f3d00864e08047000e272c62b8cf3000201bc4a080c6803b14940174017801a0bdc01b80170e222ef4073400f8026003421c8019000e00dc17b80471ac231243e586ed0af6165467e89c7258e156494f8cc4801b00844e58001006e004c00c8003136e10e46ff83030062273402a800d0b0e2dac5ca82df136a2b441468ecb0121003602a8007004200c400c80031396000400980371bfe0c0c00682ed003a3f9c326800e806300644e38021139600640018001002600dc6ff83031396011c05489c10b7e49142ac8030804300dc0098019008e000c4db8dff004226d4252828d138e18c400189b7051a10e41ba89b1030a1a1c57d8973201a294a010c021006e00647f3854d0e2d008601b8019000e2e540108594806f012c387893d1fce015400a804b0026006401b80bd01ae067c0024037936a011c4e58065015227044d88039006e2902032c92f01ad015600c89c6809700644e3801900aa14e402582ed17b605742ec911900420422025c93d009501560328055137901960258bc71379012e4d889b5000626dc14680130032012c1ba8c370dfa10e403d404b894a000c4db89b5051a004c00c8af11176258c9638439013a31ca009c013137a01ac00c80130022019402580e100a226d400189b700da15ec5c489c7138a) (ReplayFast.packedGroup 6 0x370c13d8179002a270428e841f00ae1d044db9147139a053c12a89cb189a03dc4e1401d800a000c4db88b70552053c4e54015800a00443818b491b8600342308e9d04f605e44da90e705be020c00189b7015227341c591470bea4b0a008d2c9002226f40068005000600744e680151a2a053c27e8439258e34244e38ce9248900569228525002a272c32a85f5001a118400189b7106a248415489b2803b149400a89c1001a000c4db801d136a0e2c00f89cb065a27d4a6b89fc803f000c4db801d136a14944e080150c16003423080051a2a10e400b8513138e199465486f5136229c469d8dc3045d0076002801d001a118400a86550fde149468a92fd087227043058003136e007c6e192c71c89007e00a87ef0caa004a00ec0210af614944e58015138216fc305800d000626dc00e8513215e3d244fa401d938200542df800d000626dc4fe8a6f055225047dc4015802a149400889bc802b270c4d989c7138200244e689bf000626dc00d82a91242003487a95e1001a00244e68003136e006c1548921138226fc87a857b116e0a1c00280770f9626d416f82f907163382008c0010036270c00a8011000a007400f908f0a720014000803300363834006401f802200342c189c10b760014000801b0a72118400184fd258e3424276841101d22a3200ec015000a000400d8539001a118400187171692342403140158002272c29c80050022370c271800309fa342461689b4802327042dd800d139a182c05d400f814e00364dd8011001a26d400282ef0f922d14384858d04fd003600a80050022003400787150e12007485480e0803b0034008801f002a003c3848715001224ec00e89bd015227044e189bf0b76009200ec003136e0a3400286052bda007200fc00d002200540078005211e10e438487150dda000c4db828d00f9003e5b48005000626dc146800f0c0a1f24af682f90039003e0118005000626dc14687c905f2003c0028009166e007c4e587c905f224ec1ec8e1d137a16e44e189bf004b0aec09981928047001459b89b2802b001400880a9001a000c6e1870f033e2d2459b89b51a12007c4e58051003a00544d9401d80120014302884f0c2205647e6886a802b26fc0048005166e2d244da801f13960d842dc87c905be000c684893b137a370c05489c11362272461680151242156c218853721fd005600189b716ae22ac4618e9b10da150c768805d15890046006801100f2370c0024011801a00445ed8023004a000c4db801d0fa60052012c00517b60372011c269000900460068011000a000c4db904516ee4a5409f40118046273400889c1003a01a44de80250682270c4e28639138d00960088df7139a000c4db874d1369008e00280231da6163400189b7003a00cc5c78069027d008e2c68021968a001200ec9cb00020fd2006c00d2489005600d813e801b00344dd87df000a16443e5800305ea0be481a400d801a26ec002859116890036002804f002a26ec2c8800d1a2a02f45c789b5000626dc14680199366003e4e489b11f6e2712006c591000a00544da8003136e0a342ab89cb1c7600fc9d880a913822e3c2df89930282266a003cd15065d00164dc8023003226d400782e1000626dc0038bcd1172011c0068375000a34242ac8df5003a271c41a81890e2a2de42bd87c6803b00744e680050e16000c4db8019136a0dd400782e1000e22e46fa81790152011c5e687c70af64adc3074007808e00340128003136e0064003801d139a02a44e089b5001e0b841928375000a342446288d512620c247608713078e09cc136905b0046192c2ac92bb0eee008423c89c9182e48b40f68deb0b7a00b4837843d10cd008600e89cd0006011c00789b7064a02a44e0800d004a0064003899b169a272c82d864b25761ddc4da837511aa008c17083c704da231499d80971d82342401889c5138e1a24377898312be030200ec019136a000c4db8375004a011c00e89a9043d007601289bf001e007400c89b505c2000c4db8325115a33bc0a883751172003468482a500763e74023800503620094003855917ca269c4d788250e26008429c8e590d1a38f200ec9c5003a008e01289be803b00644da8047001e0b8400189b7064a0dd400281b1004a003468480070ab22f9439089a9134e26bc039807118da229c4128249061204d4010801d23f6208200ecbcd003900865f289af104a0b84192824913522f34390807100e60dd449d801c800b0014011401d96f2063a002c019001a001401a80050006003401280191a1200744f789d5147a3edc26a8a40803b00140068025000626dc00c8007015227044da8b05003a139c4fd89cf005e272c26a843918163bdc2dc8020803b00340128003136e006400380a9008e26d4582837513823424192801d1d823cfc1e3884f13c209cc136802713963bcc2df92f9251630343478052804f02a44e08025003227840068007109e00140018d09136e135460589e50b721a2c7ea401d800a000c4db800d004a006400e804711a6236415489471396135471d8439249a302c5fe85590b7232ec1eb4005938e006405489c1000a00e44dc4005803226d43618003136e00340128007003a3424018800520b63a8c04e864b0646038c95d90730eee01ec582846513b62784344802713064b9c038895f0312060472a9172803b)) (q (ReplayFast.packedGroup 5 0x3423080090002001c0078003139a57b45bb82550275000e0028001001211544e18011002a26d40028001001e34540058003136e0e2c3fb89ad128e272c00989c1001a16fc65d4011802a26d40028001001e345400484550016000c4db838b0fee26b44a389cb00262704008800d08c229ac00b82f2802b0004003802b0011003e0038009206e0054008800d08c2003c00b8439002627040058bfd0032272c62b85bf0f3d00660048001000a1154091401580120004003800505ea1c0c03340138a4e0002003c007138d0046292800080170004292800a801f0004004800508aa270a005c0050012000422a85f4800f003400389cd000a00240008455138642bc9224007801a1b0c00280090002115417a80a913822e3c0038b6b138633f44e585f50b7e09f2003c009000a2cdc0038001800a002417a89bd0002272c59b835d00160acc35a88848017002c0068461000a00244de800113962e3c2ca800f211e16d2007c00b001a11840028009137a00044e58b8f0b2a02844e089cd0022351c54191e70a9e003a008c009001600144de800113962cdc4e680a1138200342308b8f0b2a1bb41ae8cdd05ea2ecc344868b0022182c2dd854f0781004600280a1001600245428a8716ee0362004c003002a006c0098001001200140088b77271500560088005000626dc00a8b77027d005600180151a1200440028b77002600342308d0d01360064002801102b2343400a8b770152004c3c99043257602dc23e864a802b001400882ef1a1a007a009c011000a2ddc00982df1f5a270c00982df002a00342308bfd0a4a00440028513003a028468a87cb1382005c4d8838d003e27346fb80230cde04440108373034a0092010c525001a118400280170a26345416f87cb014227044e680230cde005421c80210b720e3415d83c5000626dc3fc89a71356229c6588c390e8249043f6828706460c2c5e191c8804b0f7c1f14023887224fc5a7906919f9008623080170a26199c49f8b4f0691007e0108004803b149400a800d08c2000c4db89cb28b217d44e680a9138216fc00b80228027149400a800d000626dc00e857b0b1e26c400989cb28b217d44e680a91382007c28985bf00473d1c4c9401f808227e2009c0051a2a10e400e89b10b1e0054006846117fa004c00f89b28027001468a8525002a00441f0801305de00865a483a502b2200c36e808a803f00544e280051a2a0084006401d93620054006846117fa0014001801d003e345412b8b4508720f844d9802189f2272200fc01d000626dc27489ca803b271400ac9b3003a00342308011000a020c3818e9d21ce0b7c5a489b50006) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1835613 : (runProg 6 (evenMask 217) (s1835613,get4 s1835613 0) p1835613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z969 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1324 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h56 h58 h59 h60 h61 h64 h76 h105 h122 h123 h125 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3903 u12 12) u76 76)
  have u66 := (R (R Z3904 u12 12) u76 76)
  have u3 := (R (R Z3943 u12 12) u76 76)
  have u67 := (R (R Z3944 u12 12) u76 76)
  have u8 := (R (R Z3979 u12 12) u76 76)
  have u72 := (R (R Z3980 u12 12) u76 76)
  have u124 := (R (R (R Z4029 u12 12) u60 60) u76 76)
  have good : Claims4 f s1835613 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1045,Z4061,Z1045,Z1045⟩,(R u105 (R u65 Z1684 65) 105),Z2380⟩,⟨⟨(R (R Z522 u67 67) u76 76),Z3500,(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,⟨(R (R Z1213 u72 72) u120 120),Z4139,(R (R Z1213 u72 72) u120 120),(R (R Z1213 u72 72) u120 120)⟩,Z1840,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z721 71),Z3665,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1431,(R u71 Z2004 71),(R u56 Z2666 56)⟩,⟨⟨Z903,Z3833,Z903,Z903⟩,Z1541,Z2228,(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3335,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1079,Z4079,Z1079,Z1079⟩,Z1731,Z2398⟩,⟨⟨Z612,Z3540,Z612,Z612⟩,Z1277,Z1883,Z2548⟩,⟨⟨(R (R Z786 u72 72) u76 76),Z3718,(R (R Z786 u72 72) u76 76),(R (R Z786 u72 72) u76 76)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2061 u72 72) u120 120),Z2712⟩,⟨⟨Z937,Z3879,Z937,Z937⟩,Z1565,(R (R Z2299 u41 41) u61 61),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3386,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4097,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,Z2422⟩,⟨⟨(R u6 Z647 6),Z3589,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1330,(R u70 Z1935 70),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3759,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,(R (R Z2138 u41 41) u58 58),Z2753⟩,⟨⟨Z974,(R (R Z4023 u12 12) u76 76),Z974,Z974⟩,Z1585,Z2333,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z3443,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,⟨(R u71 Z1155 71),Z4117,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1799,Z2448⟩,⟨⟨Z682,Z3632,Z682,Z682⟩,Z1376,(R u7 Z1971 7),Z2639⟩,⟨⟨Z873,Z3787,Z873,Z873⟩,Z1523,(R (R Z2194 u41 41) u59 59),Z2785⟩,⟨⟨Z1008,Z4041,Z1008,Z1008⟩,(R Z1637 u128 128),Z2358,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3263 u123 123) u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1054 u69 69),Z4065,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1698,Z2384⟩,⟨⟨Z584,Z3509,Z584,Z584⟩,⟨(R u57 Z1225 57),Z4145,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1848,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z729 71),Z3684,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1450 u61 61),(R u56 Z2017 56),(R u124 Z2681 124)⟩,⟨⟨Z913,Z3840,Z913,Z913⟩,Z1546,Z2254,Z2817⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3351,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1093 70),Z4083,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1742 u66 66),Z2406⟩,⟨⟨Z622,Z3563,Z622,Z622⟩,(R Z1294 u58 58),(R Z1900 u69 69),(R Z2562 u58 58)⟩,⟨⟨(R (R Z791 u72 72) u76 76),Z3724,(R (R Z791 u72 72) u76 76),(R (R Z791 u72 72) u76 76)⟩,Z1484,(R u121 (R u105 Z2098 105) 121),Z2723⟩,⟨⟨(R Z947 u67 67),Z3883,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1570,Z2306,(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3410,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1127 7),Z4103,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1774,Z2429⟩,⟨⟨(R u6 Z653 6),Z3602,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1345 u59 59),(R u70 Z1944 70),Z2606⟩,⟨⟨Z845,Z3763,Z845,Z845⟩,Z1509,(R u105 Z2145 105),(R u56 Z2757 56)⟩,⟨⟨Z981,(R (R Z4027 u12 12) u76 76),Z981,Z981⟩,(R Z1610 u64 64),Z2337,(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z3463,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,⟨Z1168,Z4123,Z1168,Z1168⟩,Z1812,Z2457⟩,⟨⟨(R u7 Z694 7),Z3642,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1402,(R u7 Z1977 7),(R Z2645 u123 123)⟩,⟨⟨Z880,Z3801,Z880,Z880⟩,Z1529,(R u105 Z2198 105),Z2796⟩,⟨⟨Z1017,Z4047,Z1017,Z1017⟩,(R u1 Z1644 1),Z2365,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),Z3320,(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12)⟩,⟨(R u6 Z1063 6),Z4069,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1707,Z2388⟩,⟨⟨Z592,Z3517,Z592,Z592⟩,⟨(R u57 Z1232 57),Z4151,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1852,(R u57 Z2499 57)⟩,⟨⟨Z739,Z3696,Z739,Z739⟩,Z1456,(R u56 Z2025 56),(R u124 Z2688 124)⟩,⟨⟨(R Z924 u3 3),Z3866,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1552,(R u124 Z2263 124),Z2824⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3373,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1100 70),Z4089,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1746,Z2413⟩,⟨⟨(R Z631 u69 69),Z3569,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1312,(R u6 Z1912 6),(R Z2567 u58 58)⟩,⟨⟨(R u1 Z800 1),Z3737,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1488,(R u121 (R u105 Z2106 105) 121),Z2729⟩,⟨⟨Z951,(R (R Z4015 u12 12) u76 76),Z951,Z951⟩,Z1575,(R u105 Z2313 105),(R u56 Z2871 56)⟩⟩,⟨⟨⟨(R u105 (R u65 Z409 65) 105),Z3417,(R u105 (R u65 Z409 65) 105),(R u105 (R u65 Z409 65) 105)⟩,⟨(R u71 Z1139 71),Z4107,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1780,Z2433⟩,⟨⟨(R u70 Z667 70),Z3614,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1354,(R u70 Z1950 70),(R Z2615 u59 59)⟩,⟨⟨Z854,Z3775,Z854,Z854⟩,Z1513,Z2154,(R u56 Z2764 56)⟩,⟨⟨Z992,Z4033,Z992,Z992⟩,Z1614,Z2342,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨⟨Z490,Z3473,Z490,Z490⟩,⟨(R u56 Z1176 56),Z4127,(R u56 Z1176 56),(R u56 Z1176 56)⟩,Z1827,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z701 7),Z3651,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u124 Z1410 124),(R u71 Z1991 71),Z2650⟩,⟨⟨(R Z892 u66 66),Z3823,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1533,(R u105 Z2207 105),(R Z2802 u120 120)⟩,⟨⟨(R Z1027 u5 5),Z4051,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1656 1),Z2369,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3327,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1073 6),Z4075,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1720,Z2393⟩,⟨⟨(R Z601 u5 5),Z3524,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1269,Z4157,Z1269,Z1269⟩,Z1869,(R u57 Z2506 57)⟩,⟨⟨(R (R Z761 u8 8) u12 12),Z3712,(R (R Z761 u8 8) u12 12),(R (R Z761 u8 8) u12 12)⟩,(R (R Z1476 u89 89) u125 125),Z2039,Z2700⟩,⟨⟨Z929,Z3875,Z929,Z929⟩,Z1561,Z2278,Z2846⟩⟩,⟨⟨⟨Z368,Z3380,Z368,Z368⟩,⟨Z1110,Z4093,Z1110,Z1110⟩,Z1752,Z2418⟩,⟨⟨(R u6 Z638 6),Z3575,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1320 u89 89) u122 122),(R u6 Z1920 6),Z2586⟩,⟨⟨(R u1 Z808 1),Z3752,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1493,Z2117,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z964,(R (R Z4019 u12 12) u76 76),Z964,Z964⟩,Z1581,Z2329,(R u56 Z2882 56)⟩⟩,⟨⟨⟨Z428,Z3425,Z428,Z428⟩,⟨(R u71 Z1148 71),Z4113,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1794 u67 67),Z2439⟩,⟨⟨(R u70 Z674 70),Z3618,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1962 7),(R Z2620 u59 59)⟩,⟨⟨Z863,Z3782,Z863,Z863⟩,Z1518,Z2179,(R u56 Z2768 56)⟩,⟨⟨Z1001,Z4037,Z1001,Z1001⟩,Z1625,Z2348,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z512,Z3491,Z512,Z512⟩,⟨Z1191,Z4133,Z1191,Z1191⟩,Z1832,Z2468⟩,⟨⟨Z709,Z3656,Z709,Z709⟩,(R u124 Z1419 124),(R u71 Z1999 71),Z2657⟩,⟨⟨Z898,Z3829,Z898,Z898⟩,Z1537,(R Z2221 u123 123),(R u56 Z2807 56)⟩,⟨⟨Z1037,Z4055,Z1037,Z1037⟩,(R u65 Z1673 65),Z2376,(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1048,Z4062,Z1048,Z1048⟩,Z1693,Z2381⟩,⟨⟨(R (R Z524 u67 67) u76 76),Z3501,(R (R Z524 u67 67) u76 76),(R (R Z524 u67 67) u76 76)⟩,⟨(R (R Z1215 u72 72) u120 120),Z4140,(R (R Z1215 u72 72) u120 120),(R (R Z1215 u72 72) u120 120)⟩,Z1842,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z723 71),Z3666,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1433,Z2005,(R u124 Z2675 124)⟩,⟨⟨Z905,Z3835,Z905,Z905⟩,Z1543,Z2234,(R u56 Z2813 56)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3337,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1086 70),Z4080,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1733,Z2399⟩,⟨⟨Z616,Z3543,Z616,Z616⟩,(R Z1291 u58 58),Z1886,Z2551⟩,⟨⟨(R (R Z787 u72 72) u76 76),Z3719,(R (R Z787 u72 72) u76 76),(R (R Z787 u72 72) u76 76)⟩,Z1481,(R (R Z2062 u72 72) u120 120),Z2713⟩,⟨⟨Z939,Z3880,Z939,Z939⟩,Z1566,(R (R Z2301 u41 41) u61 61),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3388,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1122 7),Z4100,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1768 u3 3),Z2424⟩,⟨⟨(R u6 Z648 6),Z3591,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1333,(R u70 Z1938 70),Z2594⟩,⟨⟨(R u65 Z824 65),Z3760,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,(R (R Z2140 u41 41) u58 58),(R u56 Z2754 56)⟩,⟨⟨Z976,(R (R Z4024 u12 12) u76 76),Z976,Z976⟩,Z1586,Z2334,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨Z453,Z3445,Z453,Z453⟩,⟨(R u71 Z1156 71),Z4118,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1800,Z2450⟩,⟨⟨Z686,Z3633,Z686,Z686⟩,Z1377,(R u7 Z1973 7),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z875,Z3789,Z875,Z875⟩,Z1525,(R Z2195 u59 59),Z2786⟩,⟨⟨Z1011,Z4042,Z1011,Z1011⟩,(R Z1638 u128 128),Z2359,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3317,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1055 u69 69),Z4066,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1701,Z2385⟩,⟨⟨Z586,Z3510,Z586,Z586⟩,⟨(R u57 Z1226 57),Z4146,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1849,(R u57 Z2493 57)⟩,⟨⟨(R u71 Z730 71),Z3689,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1451 u61 61),(R u56 Z2019 56),(R u124 Z2682 124)⟩,⟨⟨Z916,Z3841,Z916,Z916⟩,Z1547,(R u124 Z2255 124),Z2818⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3352,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1095 70),Z4084,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1743 u66 66),Z2410⟩,⟨⟨Z625,Z3564,Z625,Z625⟩,(R Z1295 u58 58),(R Z1901 u69 69),(R Z2563 u58 58)⟩,⟨⟨Z792,Z3725,Z792,Z792⟩,Z1485,(R u121 (R u105 Z2100 105) 121),(R Z2724 u61 61)⟩,⟨⟨(R Z948 u67 67),Z3884,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1571,(R u105 Z2307 105),(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3412,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1129 7),Z4104,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1775,Z2430⟩,⟨⟨Z656,Z3606,Z656,Z656⟩,(R Z1346 u59 59),(R u70 Z1946 70),Z2607⟩,⟨⟨Z847,Z3764,Z847,Z847⟩,Z1510,(R u105 Z2148 105),Z2758⟩,⟨⟨Z985,(R (R Z4030 u12 12) u76 76),Z985,Z985⟩,(R Z1611 u64 64),Z2339,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z3469,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,⟨(R u56 Z1170 56),Z4124,(R u56 Z1170 56),(R u56 Z1170 56)⟩,Z1820,(R Z2458 u64 64)⟩,⟨⟨(R u7 Z695 7),Z3644,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1403,(R u7 Z1978 7),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z882,Z3803,Z882,Z882⟩,Z1530,(R u105 Z2200 105),Z2797⟩,⟨⟨Z1019,Z4048,Z1019,Z1019⟩,(R u1 Z1647 1),Z2366,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z3321,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,⟨(R u6 Z1067 6),Z4070,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1710,Z2389⟩,⟨⟨Z593,Z3519,Z593,Z593⟩,⟨(R u57 Z1234 57),Z4152,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1854,(R u57 Z2502 57)⟩,⟨⟨Z749,Z3707,Z749,Z749⟩,Z1457,(R u56 Z2028 56),Z2689⟩,⟨⟨Z925,Z3868,Z925,Z925⟩,Z1553,(R u124 Z2266 124),Z2843⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3375,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1102 70),Z4090,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1748,Z2414⟩,⟨⟨(R Z632 u69 69),Z3570,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1317 u89 89) u122 122),(R u6 Z1914 6),Z2579⟩,⟨⟨(R u1 Z802 1),Z3739,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1490,(R u121 (R u105 Z2107 105) 121),Z2730⟩,⟨⟨Z952,(R (R Z4016 u12 12) u76 76),Z952,Z952⟩,Z1576,(R u105 Z2315 105),(R u56 Z2872 56)⟩⟩,⟨⟨⟨(R u105 (R u65 Z412 65) 105),Z3420,(R u105 (R u65 Z412 65) 105),(R u105 (R u65 Z412 65) 105)⟩,⟨(R u71 Z1142 71),Z4108,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1784,Z2434⟩,⟨⟨(R u70 Z668 70),Z3615,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1365,(R u70 Z1951 70),(R Z2616 u59 59)⟩,⟨⟨Z856,Z3776,Z856,Z856⟩,Z1514,Z2158,(R u56 Z2765 56)⟩,⟨⟨Z998,Z4034,Z998,Z998⟩,Z1616,Z2343,Z3158⟩⟩,⟨⟨⟨Z493,Z3483,Z493,Z493⟩,⟨(R u56 Z1178 56),Z4130,(R u56 Z1178 56),(R u56 Z1178 56)⟩,Z1828,Z2462⟩,⟨⟨(R u7 Z703 7),Z3652,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1412,(R u71 Z1993 71),Z2651⟩,⟨⟨(R Z894 u66 66),Z3826,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1534,(R u105 Z2209 105),(R Z2803 u120 120)⟩,⟨⟨(R Z1028 u5 5),Z4052,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R u1 Z1659 1),Z2371,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3328,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1074 6),Z4076,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1722,Z2394⟩,⟨⟨(R Z602 u5 5),Z3530,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1271,Z4160,Z1271,Z1271⟩,(R Z1874 u5 5),Z2511⟩,⟨⟨Z769,Z3713,Z769,Z769⟩,(R (R Z1477 u89 89) u125 125),Z2042,Z2706⟩,⟨⟨Z931,Z3876,Z931,Z931⟩,Z1562,Z2280,Z2847⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3382,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1113 7),Z4094,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,Z2419⟩,⟨⟨(R u6 Z641 6),Z3577,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1322,(R u6 Z1923 6),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u1 Z809 1),Z3756,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1494,Z2130,(R Z2750 u125 125)⟩,⟨⟨Z969,(R (R Z4020 u12 12) u76 76),Z969,Z969⟩,Z1582,Z2330,(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨Z431,Z3427,Z431,Z431⟩,⟨(R u71 Z1150 71),Z4114,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1795 u67 67),Z2440⟩,⟨⟨(R u70 Z676 70),Z3619,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1373 u123 123),(R u7 Z1965 7),Z2626⟩,⟨⟨(R Z866 u2 2),Z3783,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1519,(R (R Z2191 u41 41) u59 59),Z2770⟩,⟨⟨Z1002,Z4038,Z1002,Z1002⟩,Z1634,Z2351,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨Z516,Z3495,Z516,Z516⟩,⟨Z1194,Z4134,Z1194,Z1194⟩,Z1834,Z2474⟩,⟨⟨(R u71 Z714 71),Z3660,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1422 u76 76),(R u71 Z2000 71),(R u56 Z2659 56)⟩,⟨⟨Z899,Z3830,Z899,Z899⟩,Z1538,Z2223,(R u56 Z2808 56)⟩,⟨⟨Z1039,Z4056,Z1039,Z1039⟩,(R u105 (R u65 Z1675 65) 105),Z2377,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z1051 u69 69),Z4063,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1695,Z2382⟩,⟨⟨(R (R Z525 u67 67) u76 76),Z3505,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,⟨(R u57 Z1220 57),Z4141,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1846,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z726 71),Z3670,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1440,Z2011,Z2676⟩,⟨⟨Z907,Z3837,Z907,Z907⟩,Z1544,(R (R Z2248 u12 12) u60 60),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3339,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1089 70),Z4081,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1736,Z2401⟩,⟨⟨Z618,Z3546,Z618,Z618⟩,(R Z1292 u58 58),Z1892,Z2557⟩,⟨⟨(R Z789 u72 72),Z3721,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1482,(R u121 (R u105 Z2093 105) 121),(R Z2721 u61 61)⟩,⟨⟨Z942,Z3881,Z942,Z942⟩,Z1567,(R (R Z2302 u41 41) u61 61),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3390,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1124 7),Z4101,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1769 u3 3),Z2425⟩,⟨⟨(R u6 Z650 6),Z3593,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1336,(R u70 Z1940 70),Z2595⟩,⟨⟨(R u65 Z830 65),Z3761,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1502,(R (R Z2141 u41 41) u58 58),(R u56 Z2755 56)⟩,⟨⟨Z977,(R (R Z4025 u12 12) u76 76),Z977,Z977⟩,Z1587,Z2335,(R u124 Z3098 124)⟩⟩,⟨⟨⟨Z457,Z3446,Z457,Z457⟩,⟨Z1158,Z4121,Z1158,Z1158⟩,Z1802,Z2453⟩,⟨⟨(R u7 Z688 7),Z3635,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1380,(R u7 Z1974 7),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z876,Z3791,Z876,Z876⟩,Z1526,(R (R Z2196 u41 41) u59 59),Z2787⟩,⟨⟨Z1013,Z4043,Z1013,Z1013⟩,(R Z1639 u128 128),Z2361,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3318,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z1057,Z4067,Z1057,Z1057⟩,Z1704,Z2386⟩,⟨⟨Z587,Z3512,Z587,Z587⟩,⟨(R u57 Z1229 57),Z4147,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1850,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z732 71),Z3690,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1453 u61 61),Z2022,Z2683⟩,⟨⟨(R Z919 u3 3),Z3854,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1549,(R u124 Z2257 124),Z2819⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3353,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1097 70),Z4085,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1744 u66 66),Z2411⟩,⟨⟨(R Z627 u69 69),Z3566,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1306,Z1905,(R Z2565 u58 58)⟩,⟨⟨(R u1 Z795 1),Z3733,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1486,(R u121 (R u105 Z2102 105) 121),(R Z2725 u61 61)⟩,⟨⟨(R Z949 u67 67),Z3885,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1572,(R u105 Z2309 105),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u105 (R u65 Z403 65) 105),Z3413,(R u105 (R u65 Z403 65) 105),(R u105 (R u65 Z403 65) 105)⟩,⟨(R u7 Z1130 7),Z4105,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1777,Z2431⟩,⟨⟨(R u70 Z661 70),Z3610,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1348 u59 59),(R u70 Z1947 70),Z2610⟩,⟨⟨Z849,Z3767,Z849,Z849⟩,Z1511,(R u105 Z2150 105),Z2759⟩,⟨⟨Z990,(R (R Z4031 u12 12) u76 76),Z990,Z990⟩,(R Z1612 u64 64),Z2340,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z3470,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,⟨(R u56 Z1172 56),Z4125,(R u56 Z1172 56),(R u56 Z1172 56)⟩,Z1824,(R Z2459 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3645,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u124 Z1405 124),Z1979,Z2647⟩,⟨⟨Z886,Z3805,Z886,Z886⟩,Z1531,Z2201,(R Z2800 u120 120)⟩,⟨⟨Z1022,Z4049,Z1022,Z1022⟩,(R u1 Z1650 1),Z2367,(R (R Z3210 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z3323,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u6 Z1069 6),Z4071,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1715 u2 2),Z2390⟩,⟨⟨Z596,Z3521,Z596,Z596⟩,⟨(R u57 Z1235 57),Z4153,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1860,(R u57 Z2503 57)⟩,⟨⟨Z755,Z3708,Z755,Z755⟩,Z1462,(R Z2033 u8 8),(R u124 Z2693 124)⟩,⟨⟨Z926,Z3873,Z926,Z926⟩,Z1555,(R Z2271 u76 76),Z2844⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3376,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1103 70),Z4091,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1749,Z2415⟩,⟨⟨Z633,Z3572,Z633,Z633⟩,(R (R Z1318 u89 89) u122 122),(R u6 Z1915 6),Z2580⟩,⟨⟨(R u1 Z804 1),Z3746,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1491,(R u121 (R u105 Z2109 105) 121),Z2736⟩,⟨⟨Z955,(R (R Z4017 u12 12) u76 76),Z955,Z955⟩,Z1578,(R u105 Z2320 105),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨⟨Z421,Z3422,Z421,Z421⟩,⟨(R u71 Z1144 71),Z4111,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1786,Z2435⟩,⟨⟨(R u70 Z670 70),Z3616,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1370 u89 89) u123 123),Z1952,(R Z2618 u59 59)⟩,⟨⟨Z858,Z3778,Z858,Z858⟩,Z1516,(R Z2169 u122 122),(R u56 Z2766 56)⟩,⟨⟨Z999,Z4035,Z999,Z999⟩,Z1618,Z2345,Z3178⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),Z3486,(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,⟨(R u56 Z1181 56),Z4131,(R u56 Z1181 56),(R u56 Z1181 56)⟩,Z1829,Z2463⟩,⟨⟨(R u7 Z704 7),Z3653,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u124 Z1414 124),(R u71 Z1994 71),(R u56 Z2653 56)⟩,⟨⟨(R Z896 u66 66),Z3827,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1535,(R u105 Z2211 105),(R Z2805 u120 120)⟩,⟨⟨Z1031,Z4053,Z1031,Z1031⟩,(R Z1661 u41 41),Z2372,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3331,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1076 6),Z4077,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1725,Z2395⟩,⟨⟨Z609,Z3531,Z609,Z609⟩,⟨Z1274,Z4161,Z1274,Z1274⟩,(R Z1875 u5 5),Z2541⟩,⟨⟨Z775,Z3715,Z775,Z775⟩,(R Z1478 u125 125),Z2048,Z2707⟩,⟨⟨Z933,Z3877,Z933,Z933⟩,Z1563,Z2285,Z2849⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3384,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1116 7),Z4095,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1757,Z2420⟩,⟨⟨(R u6 Z642 6),Z3578,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1324,(R u6 Z1924 6),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u1 Z811 1),Z3757,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1496,Z2132,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z972,(R (R Z4021 u12 12) u76 76),Z972,Z972⟩,Z1583,Z2331,(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨⟨Z440,Z3430,Z440,Z440⟩,⟨(R u71 Z1152 71),Z4115,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1796 u67 67),Z2442⟩,⟨⟨(R u70 Z677 70),Z3620,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1967 7),Z2627⟩,⟨⟨(R Z868 u2 2),Z3784,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1520,(R Z2192 u41 41),Z2771⟩,⟨⟨Z1003,Z4039,Z1003,Z1003⟩,(R Z1635 u128 128),Z2353,(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨Z519,Z3496,Z519,Z519⟩,⟨Z1200,Z4135,Z1200,Z1200⟩,Z1837,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z717 71),Z3661,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,(R u71 Z2002 71),(R u56 Z2660 56)⟩,⟨⟨Z900,Z3831,Z900,Z900⟩,Z1539,Z2224,(R u56 Z2810 56)⟩,⟨⟨Z1041,Z4057,Z1041,Z1041⟩,(R u65 Z1679 65),Z2378,(R (R Z3237 u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z3262 u123 123) u128 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1053 u69 69),Z4064,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1696,Z2383⟩,⟨⟨Z580,Z3508,Z580,Z580⟩,⟨(R u57 Z1223 57),Z4142,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1847,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z727 71),Z3683,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1442,Z2016,Z2677⟩,⟨⟨Z911,Z3839,Z911,Z911⟩,Z1545,(R u124 Z2252 124),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3341,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u70 Z1091 70),Z4082,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1741 u66 66),Z2404⟩,⟨⟨Z619,Z3559,Z619,Z619⟩,(R Z1293 u58 58),Z1895,Z2560⟩,⟨⟨(R (R Z790 u72 72) u76 76),Z3722,(R (R Z790 u72 72) u76 76),(R (R Z790 u72 72) u76 76)⟩,Z1483,(R u121 (R u105 Z2096 105) 121),(R Z2722 u61 61)⟩,⟨⟨(R Z945 u67 67),Z3882,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1569,(R u105 Z2303 105),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R Z391 u41 41),Z3408,(R Z391 u41 41),(R Z391 u41 41)⟩,⟨(R u7 Z1126 7),Z4102,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1773,Z2427⟩,⟨⟨(R u6 Z651 6),Z3596,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1344 u59 59),(R u70 Z1941 70),Z2597⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3762,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1508,(R (R Z2142 u41 41) u58 58),(R u56 Z2756 56)⟩,⟨⟨Z979,(R (R Z4026 u12 12) u76 76),Z979,Z979⟩,(R Z1609 u64 64),Z2336,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨Z466,Z3456,Z466,Z466⟩,⟨Z1163,Z4122,Z1163,Z1163⟩,Z1808,(R Z2456 u64 64)⟩,⟨⟨(R u7 Z691 7),Z3641,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1386,(R u7 Z1976 7),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z878,Z3792,Z878,Z878⟩,Z1528,(R u105 Z2197 105),Z2788⟩,⟨⟨Z1015,Z4046,Z1015,Z1015⟩,Z1640,Z2363,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3319,Z141,Z141⟩,⟨(R u6 Z1060 6),Z4068,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1705,Z2387⟩,⟨⟨Z590,Z3515,Z590,Z590⟩,⟨(R u57 Z1231 57),Z4148,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1851,(R u57 Z2497 57)⟩,⟨⟨Z735,Z3694,Z735,Z735⟩,(R Z1454 u61 61),(R u56 Z2023 56),(R u124 Z2687 124)⟩,⟨⟨(R Z921 u3 3),Z3861,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1550,(R u124 Z2261 124),Z2823⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3372,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1099 70),Z4088,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1745 u66 66),Z2412⟩,⟨⟨(R Z628 u69 69),Z3568,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1309,(R u6 Z1909 6),(R Z2566 u58 58)⟩,⟨⟨(R u1 Z798 1),Z3735,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1487,(R u121 (R u105 Z2104 105) 121),(R Z2726 u61 61)⟩,⟨⟨(R Z950 u67 67),Z3886,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1573,Z2311,(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3415,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1132,Z4106,Z1132,Z1132⟩,Z1778,Z2432⟩,⟨⟨(R u70 Z664 70),Z3613,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1353,(R u70 Z1949 70),Z2613⟩,⟨⟨Z852,Z3769,Z852,Z852⟩,Z1512,(R u105 Z2152 105),Z2760⟩,⟨⟨Z991,Z4032,Z991,Z991⟩,(R Z1613 u64 64),Z2341,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨⟨Z474,Z3472,Z474,Z474⟩,⟨Z1174,Z4126,Z1174,Z1174⟩,Z1826,(R Z2460 u64 64)⟩,⟨⟨(R u7 Z700 7),Z3649,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u124 Z1408 124),(R u71 Z1988 71),(R u56 Z2648 56)⟩,⟨⟨Z889,Z3806,Z889,Z889⟩,Z1532,Z2203,(R Z2801 u120 120)⟩,⟨⟨(R Z1025 u5 5),Z4050,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1653 1),Z2368,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z3325,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,⟨(R u6 Z1071 6),Z4072,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1716 u2 2),Z2392⟩,⟨⟨Z599,Z3522,Z599,Z599⟩,⟨Z1237,Z4156,Z1237,Z1237⟩,Z1866,(R u57 Z2505 57)⟩,⟨⟨(R (R Z760 u8 8) u12 12),Z3710,(R (R Z760 u8 8) u12 12),(R (R Z760 u8 8) u12 12)⟩,Z1468,Z2038,(R Z2696 u120 120)⟩,⟨⟨Z928,Z3874,Z928,Z928⟩,Z1558,Z2276,Z2845⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3378,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1105,Z4092,Z1105,Z1105⟩,Z1751,Z2416⟩,⟨⟨(R u6 Z635 6),Z3574,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1319 u89 89) u122 122),(R u6 Z1918 6),Z2583⟩,⟨⟨(R u1 Z806 1),Z3749,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1492,(R u105 Z2112 105),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z962,(R (R Z4018 u12 12) u76 76),Z962,Z962⟩,Z1579,(R Z2326 u125 125),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨⟨Z427,Z3424,Z427,Z427⟩,⟨(R u71 Z1146 71),Z4112,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1789,Z2437⟩,⟨⟨(R u70 Z673 70),Z3617,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1371 u89 89) u123 123),Z1958,(R Z2619 u59 59)⟩,⟨⟨Z860,Z3780,Z860,Z860⟩,Z1517,Z2170,(R u56 Z2767 56)⟩,⟨⟨Z1000,Z4036,Z1000,Z1000⟩,Z1619,Z2346,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),Z3488,(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,⟨(R Z1184 u8 8),Z4132,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1831,Z2465⟩,⟨⟨(R u7 Z706 7),Z3654,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u124 Z1416 124),(R u71 Z1997 71),(R u56 Z2654 56)⟩,⟨⟨(R Z897 u66 66),Z3828,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1536,Z2214,Z2806⟩,⟨⟨Z1035,Z4054,Z1035,Z1035⟩,(R u65 Z1670 65),Z2374,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3333,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1077 6),Z4078,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1727,Z2396⟩,⟨⟨Z610,Z3539,Z610,Z610⟩,⟨Z1275,Z4167,Z1275,Z1275⟩,Z1880,Z2547⟩,⟨⟨Z781,Z3716,Z781,Z781⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2060 u72 72) u120 120),Z2710⟩,⟨⟨Z935,Z3878,Z935,Z935⟩,Z1564,(R (R Z2297 u41 41) u61 61),Z2850⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3385,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1118 7),Z4096,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,Z2421⟩,⟨⟨(R u6 Z644 6),Z3579,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1328,(R u6 Z1925 6),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z814,Z3758,Z814,Z814⟩,Z1497,Z2135,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z973,(R (R Z4022 u12 12) u76 76),Z973,Z973⟩,Z1584,Z2332,(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z3441,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,⟨(R u71 Z1153 71),Z4116,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1798 u67 67),Z2444⟩,⟨⟨(R u70 Z679 70),Z3623,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1375,(R u7 Z1968 7),Z2630⟩,⟨⟨Z872,Z3786,Z872,Z872⟩,Z1522,(R (R Z2193 u41 41) u59 59),Z2784⟩,⟨⟨Z1004,Z4040,Z1004,Z1004⟩,(R Z1636 u128 128),Z2357,(R (R Z3183 u58 58) u61 61)⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z3498,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,⟨(R (R Z1212 u72 72) u120 120),Z4138,(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,Z1839,Z2483⟩,⟨⟨(R u71 Z720 71),Z3663,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1430,(R u71 Z2003 71),Z2663⟩,⟨⟨Z902,Z3832,Z902,Z902⟩,Z1540,Z2225,(R u56 Z2811 56)⟩,⟨⟨Z1043,Z4058,Z1043,Z1043⟩,(R u105 (R u65 Z1681 65) 105),Z2379,Z3257⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1835613 ok1835613)
