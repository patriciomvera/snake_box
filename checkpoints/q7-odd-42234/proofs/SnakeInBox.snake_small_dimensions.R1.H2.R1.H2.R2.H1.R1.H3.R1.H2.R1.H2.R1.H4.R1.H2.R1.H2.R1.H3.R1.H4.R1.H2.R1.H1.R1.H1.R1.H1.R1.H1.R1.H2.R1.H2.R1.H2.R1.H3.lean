import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2476559 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 9445818464107210014928) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 3375485) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 95509714816837451367415836) (lf 9224371956933029609626)) (node (node (lf 1433745) (lf 141304358756543) (lf 1433745) (lf 1433745)) (node (lf 3154468899) (lf 15435874311) (lf 3154468899) (lf 3154468899)) (lf 14295802051) (lf 6376005665)) (node (node (lf 10268893331) (lf 3457315) (lf 10268893331) (lf 10268893331)) (node (lf 7583703085) (lf 126455917625396) (lf 7583703085) (lf 7583703085)) (lf 14027432139) (lf 1071984270166999238)) (node (node (lf 10805813397) (lf 3391821) (lf 10805813397) (lf 10805813397)) (lf 3825639449) (lf 5704933397) (lf 68727060930605))) (node (node (node (lf 873787397950718084) (lf 137454121795762) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 1187845) (lf 1368103) (lf 1368103)) (lf 8523341883) (lf 8389369933)) (node (node (lf 1450129) (lf 3187075) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 12482723857) (lf 7315234859) (lf 7315234859)) (lf 14430101703) (lf 15504023779)) (node (node (lf 6789122479188201341064) (lf 3195179) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 125358553464916) (lf 3959840787) (lf 3959840787)) (lf 5302214727) (lf 13282196226605860044840)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (lf 136901614280873) (lf 120960574849172) (lf 1957999))) (node (node (node (lf 1237127) (lf 1144052860663316666) (lf 1237127) (lf 1237127)) (node (lf 8486285992611741450374) (lf 14630821978) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 4094107697) (lf 1826911)) (node (node (lf 14161240211) (lf 3178765) (lf 14161240211) (lf 14161240211)) (node (lf 15906218149) (lf 16912449553) (lf 15906218149) (lf 15906218149)) (lf 127557309087940) (lf 13134568226422339960868)) (node (node (lf 10404224882845128286226) (lf 3506485) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 29140480991253) (lf 136354072559706) (lf 29140480991253) (lf 29140480991253)) (lf 1712209) (lf 15638241449)) (node (node (lf 270361) (lf 3539303) (lf 270361) (lf 270361)) (lf 11584825526706189451290) (lf 991319) (lf 69826438291503))) (node (node (node (lf 1286289) (lf 1153060609606910172) (lf 1286289) (lf 1286289)) (node (lf 101716705222823) (lf 10200743943) (lf 101716705222823) (lf 101716705222823)) (lf 13624713411) (lf 122610245099727)) (node (node (lf 117108525670547) (lf 3277077) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 98967321215016) (lf 12819243183) (lf 12819243183)) (lf 113263389532354) (lf 1892455)) (node (node (lf 1286173) (lf 3547567) (lf 1286173) (lf 1286173)) (node (lf 846776247694688404) (lf 139654620758136) (lf 846776247694688404) (lf 846776247694688404)) (lf 5839151123) (lf 1630362445313294378)) (node (node (lf 11476983971) (lf 3359091) (lf 11476983971) (lf 11476983971)) (lf 4094124085) (lf 12765570287955625000986) (lf 13577312605488510992464)))) (node (node (node (node (lf 548883) (lf 9445818464106941382832) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 3473789) (lf 99517413499043) (lf 99517413499043)) (lf 139100906021037) (lf 6241869909)) (node (node (lf 1695879) (lf 1153061709118423230) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 16643981319) (lf 96218878664867) (lf 96218878664867)) (lf 14295867589) (lf 663585)) (node (node (lf 14429659287) (lf 3309861) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849709) (lf 139650057355316) (lf 132503030849709) (lf 132503030849709)) (lf 14027432133) (lf 1071983720075411622)) (node (node (lf 14832345237) (lf 3162451) (lf 14832345237) (lf 14832345237)) (lf 66524279119897) (lf 6241820741) (lf 139104396091621))) (node (node (node (lf 303109) (lf 17181909224) (lf 303109) (lf 303109)) (node (lf 10846892702916925472774) (lf 10201636888) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 69823216705567) (lf 121510733455565)) (node (node (lf 3422724115) (lf 3260675) (lf 3422724115) (lf 3422724115)) (node (lf 4094009381) (lf 14362001425) (lf 4094009381) (lf 4094009381)) (lf 127007486173379) (lf 15504007331)) (node (node (lf 828750302635278472) (lf 3522861) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12148170915) (lf 138552693194836) (lf 12148170915) (lf 12148170915)) (lf 7449862223) (lf 128108608659625)) (node (node (lf 10671579287) (lf 3490145) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 52232641470535) (lf 7584210991))) (node (node (node (lf 9739988966106397196292) (lf 208915598639164) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339370061863) (lf 15436128358) (lf 31339370061863) (lf 31339370061863)) (lf 1441185969377509408) (lf 6376087583)) (node (node (lf 29138736029715) (lf 3293453) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719403) (lf 92369177608216) (lf 3288719403) (lf 3288719403)) (lf 127557309087880) (lf 130307497681093)) (node (node (lf 102815008792731) (lf 3440955) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 131956697071716) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 12396716465226540220432) (lf 16712016041)) (node (node (lf 2617548835) (lf 3441003) (lf 2617548835) (lf 2617548835)) (lf 138001528627387) (lf 696345) (lf 140203907735759))) (node (node (node (lf 1417349) (lf 1153060608667254972) (lf 1417349) (lf 1417349)) (node (lf 128105521160357) (lf 12080021511) (lf 128105521160357) (lf 128105521160357)) (lf 14161600707) (lf 140202699612319)) (node (node (lf 117110136316053) (lf 3490073) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 119858042454056) (lf 16040452267) (lf 16040452267)) (lf 1679437) (lf 108202919607636519910162470)) (node (node (lf 6241361947) (lf 3195205) (lf 6241361947) (lf 6241361947)) (lf 12819308711) (lf 14430150867) (lf 8389533805)) (node (node (lf 15235113123) (lf 3506547) (lf 15235113123) (lf 15235113123)) (lf 33539064504365) (lf 122610379350227) (lf 13577312605488242360368)))) (node (node (node (node (lf 1335429) (lf 679987) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 3383707) (lf 125905692598437) (lf 125905692598437)) (lf 851282596235411612) (lf 51133398294605)) (node (node (lf 927837191354318982) (lf 141304359002353) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 95669055742114) (lf 17046683655) (lf 95669055742114) (lf 95669055742114)) (lf 8412670172895966150788) (lf 827491)) (node (node (lf 7895918115861830975622) (lf 3227943) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080961229026328720) (lf 125356808634426) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 15906480325) (lf 57731273498665)) (node (node (lf 2214846491) (lf 3424597) (lf 2214846491) (lf 2214846491)) (lf 66524279021593) (lf 121510330785989) (lf 139104396091565))) (node (node (node (lf 1351813) (lf 140754200363192) (lf 1351813) (lf 1351813)) (node (lf 127004935774371) (lf 12080685108) (lf 127004935774371) (lf 127004935774371)) (lf 17114325179) (lf 139103053766813)) (node (node (lf 82814444134824463330082835) (lf 3416479) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 15301640209) (lf 11879686315) (lf 11879686315)) (lf 14027382981) (lf 59930162520101)) (node (node (lf 50029859676187) (lf 3260721) (lf 50029859676187) (lf 50029859676187)) (node (lf 1466515) (lf 126458199326806) (lf 1466515) (lf 1466515)) (lf 16040730831) (lf 16712016103)) (node (node (lf 14966579351) (lf 3424613) (lf 14966579351) (lf 14966579351)) (lf 33539064487963) (lf 122060220809414) (lf 69826572574799))) (node (node (node (lf 368657) (lf 141304224768221) (lf 368657) (lf 368657)) (node (lf 89462576903014139050622984) (lf 16644087928) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033730115) (lf 8523603999)) (node (node (lf 29139004497941) (lf 3244303) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 117657945423896) (lf 3154468903) (lf 3154468903)) (lf 6107537483) (lf 130307766132901)) (node (node (lf 120409073885339) (lf 3309887) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996995733) (lf 131956831289446) (lf 103915996995733) (lf 103915996995733)) (lf 1080978823360118928) (lf 7315677259)) (node (node (lf 2886000675) (lf 3342701) (lf 2886000675) (lf 2886000675)) (lf 105015911211163) (lf 52233044189259) (lf 1144046262788341966))) (node (node (node (lf 918828892453732484) (lf 210015244632126) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 6789194545579406164104) (lf 14227767303) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8338874188302428700867) (lf 1004422578034032798)) (node (node (lf 7822230220957683957892) (lf 3277083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8781505959783715651750) (lf 136350717116456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497035) (lf 128108608643271)) (node (node (lf 4093878293) (lf 3211591) (lf 4093878293) (lf 4093878293)) (lf 12819161239) (lf 14698602707) (lf 7315693645)) (node (node (lf 55528088969251) (lf 3408249) (lf 55528088969251) (lf 55528088969251)) (lf 68723570860061) (lf 121510733439131) (lf 132507192107217)))) (node (node (node (node (lf 1597575) (lf 2056371) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 3506559) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1135011022027194524) (lf 68725718605853)) (node (node (lf 401425) (lf 141304291885296) (lf 401425) (lf 401425)) (node (lf 1417261) (lf 11274616849) (lf 1417261) (lf 1417261)) (lf 12027664488512300269574) (lf 6913024067)) (node (node (lf 84122774184073) (lf 3424553) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959857203) (lf 138550948364346) (lf 3959857203) (lf 3959857203)) (lf 5436465227) (lf 66528037642341)) (node (node (lf 4228112411) (lf 3391835) (lf 4228112411) (lf 4228112411)) (lf 12416524441) (lf 990909030104334484) (lf 1135039063399366828))) (node (node (node (lf 188423) (lf 16980598971) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 14228168788) (lf 11745419427) (lf 11745419427)) (lf 17114325151) (lf 995415378645057692)) (node (node (lf 14161191059) (lf 3383707) (lf 14161191059) (lf 14161191059)) (node (lf 11879686309) (lf 16107044881) (lf 11879686309) (lf 11879686309)) (lf 15637995657) (lf 13134568226422340206660)) (node (node (lf 32437673615379) (lf 3375413) (lf 32437673615379) (lf 32437673615379)) (node (lf 31339638579237) (lf 139652339056726) (lf 31339638579237) (lf 31339638579237)) (lf 14966972615) (lf 16175145189)) (node (node (lf 2214846489) (lf 3408231) (lf 2214846489) (lf 2214846489)) (lf 34638576050203) (lf 999917328870719638) (lf 7449927727))) (node (node (node (lf 368669) (lf 141304224653533) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582280) (lf 17046741118) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5570617411) (lf 69825364451407)) (node (node (lf 86321931657363) (lf 3490067) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449468967) (lf 131951596797976) (lf 7449468967) (lf 7449468967)) (lf 12175256455500821782594) (lf 1062977070778040484)) (node (node (lf 120409073868947) (lf 3440961) (lf 120409073868947) (lf 120409073868947)) (node (lf 103915996881045) (lf 136355548954736) (lf 103915996881045) (lf 103915996881045)) (lf 5704933443) (lf 7449894955)) (node (node (lf 11208532131) (lf 3441009) (lf 11208532131) (lf 11208532131)) (lf 9224227824150619963546) (lf 52232909905995) (lf 1144045712428351662))) (node (node (node (lf 385055) (lf 1720444884026638398) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 14630469639) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 55531042021443) (lf 778333)) (node (node (lf 47830836387863) (lf 3522845) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288719401) (lf 116560312827956) (lf 3288719401) (lf 3288719401)) (lf 6241755205) (lf 131407143526599)) (node (node (lf 10805813403) (lf 3195211) (lf 10805813403) (lf 10805813403)) (lf 104465954029718) (lf 14698569875) (lf 68727060930661)) (node (node (lf 55528357437477) (lf 3506553) (lf 55528357437477) (lf 55528357437477)) (lf 8389107757) (lf 122610245001371) (lf 141303419347153))))) (node (node (node (node (node (lf 548869) (lf 9445818464107210014896) (lf 548869) (lf 548869)) (node (lf 95119098552483) (lf 3391869) (lf 95119098552483) (lf 95119098552483)) (lf 103916399665325) (lf 9224362949183415074970)) (node (node (lf 1695889) (lf 140203773386943) (lf 1695889) (lf 1695889)) (node (lf 3959808043) (lf 15436144742) (lf 3959808043) (lf 3959808043)) (lf 15369543875) (lf 761937)) (node (node (lf 118207768879251) (lf 3178789) (lf 118207768879251) (lf 118207768879251)) (node (lf 7583703081) (lf 131953475846196) (lf 7583703081) (lf 7583703081)) (lf 13758980293) (lf 1071984270166999206)) (node (node (lf 12684894365) (lf 3178833) (lf 12684894365) (lf 12684894365)) (lf 8120639541) (lf 51132995625029) (lf 68726792429645))) (node (node (node (lf 1089541) (lf 2039929) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 1089553) (lf 56627600613411) (lf 56627600613411)) (lf 8523341871) (lf 8389369885)) (node (node (lf 1712273) (lf 3195139) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 12483436602) (lf 3288703013) (lf 3288703013)) (lf 15503843527) (lf 15369789635)) (node (node (lf 720660063086346376) (lf 3244331) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11289668610479358230546) (lf 126458065109076) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 6375989323) (lf 132506789404901)) (node (node (lf 10805829783) (lf 3375457) (lf 10805829783) (lf 10805829783)) (lf 136901614280857) (lf 1761367) (lf 7584211047))) (node (node (node (lf 1368199) (lf 2072701) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 15301640197) (lf 1384489) (lf 1384489)) (lf 1441185969646010416) (lf 6376087639)) (node (node (lf 7748434236364146507923) (lf 3195149) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 15906349229) (lf 16912621692) (lf 15906349229) (lf 15906349229)) (lf 114362498449544) (lf 130307766132963)) (node (node (lf 10404368998033204142098) (lf 3522869) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 138553095848026) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 62127843434573) (lf 16712081641)) (node (node (lf 88521290514576) (lf 3178857) (lf 88521290514576) (lf 88521290514576)) (lf 11584834533905444192282) (lf 712729) (lf 140203907735783))) (node (node (node (lf 1417361) (lf 1153060609606910140) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 10201653272) (lf 128105521160359) (lf 128105521160359)) (lf 14161584323) (lf 140202699612375)) (node (node (lf 117110136283283) (lf 3293461) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 102265856147496) (lf 16040468655) (lf 16040468655)) (lf 119860593524939) (lf 56631493189671)) (node (node (lf 2214830107) (lf 3457347) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 139654889193596) (lf 846777897163456660) (lf 846777897163456660)) (lf 6107586627) (lf 1630363544824922154)) (node (node (lf 12013854883) (lf 3391859) (lf 12013854883) (lf 12013854883)) (lf 4094124077) (lf 12765570287955624935450) (lf 13577312605488510992432)))) (node (node (node (node (lf 548899) (lf 9445818463007429755056) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 3506557) (lf 125905692565667) (lf 125905692565667)) (lf 139100906021021) (lf 6241869901)) (node (node (lf 1433759) (lf 1153061708313116862) (lf 1433759) (lf 1433759)) (node (lf 102816082665643) (lf 16644104312) (lf 102816082665643) (lf 102816082665643)) (lf 15369609413) (lf 1585318752055590944)) (node (node (lf 10671546515) (lf 3326245) (lf 10671546515) (lf 10671546515)) (node (lf 132503030849705) (lf 116560715481146) (lf 132503030849705) (lf 132503030849705)) (lf 14832771277) (lf 1908841)) (node (node (lf 14832607389) (lf 3227987) (lf 14832607389) (lf 14832607389)) (lf 3825541145) (lf 5704818709) (lf 132507057823949))) (node (node (node (lf 565253) (lf 140754200363192) (lf 565253) (lf 565253)) (node (lf 10847144907794593103878) (lf 11274616837) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 11732696719070832476190) (lf 139103053766869)) (node (node (lf 5570207763) (lf 3293443) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 14362484822) (lf 7315234853) (lf 7315234853)) (lf 127008023044291) (lf 1035953273856082082)) (node (node (lf 828750302635262088) (lf 3178801) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12148170899) (lf 139652204838996) (lf 12148170899) (lf 12148170899)) (lf 14027448523) (lf 136905372803303)) (node (node (lf 12819095707) (lf 3514795) (lf 12819095707) (lf 12819095707)) (lf 34638710399027) (lf 12617996332616565440534) (lf 69826572574823))) (node (node (node (lf 11342651529) (lf 1711436585126035516) (lf 11342651529) (lf 11342651529)) (node (lf 57727649128487) (lf 16107044869) (lf 57727649128487) (lf 57727649128487)) (lf 1441184869865881632) (lf 6376054863)) (node (node (lf 29139004465171) (lf 3326221) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288719399) (lf 98966247473176) (lf 3288719399) (lf 3288719399)) (lf 127557309071496) (lf 130307497681061)) (node (node (lf 120407194837147) (lf 3473723) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 136354743648356) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14027448525) (lf 9150666052579048063144)) (node (node (lf 2885984291) (lf 3457387) (lf 2885984291) (lf 2885984291)) (lf 103916399648923) (lf 8120868889) (lf 140203907735727))) (node (node (node (lf 1417373) (lf 2089087) (lf 1417373) (lf 1417373)) (node (lf 128105521225897) (lf 12080701492) (lf 128105521225897) (lf 128105521225897)) (lf 15235342531) (lf 140202699579599)) (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819226791) (lf 125355600674856) (lf 12819226791) (lf 12819226791)) (lf 5436448843) (lf 13208337187768711561254)) (node (node (lf 2214830101) (lf 3227973) (lf 2214830101) (lf 2214830101)) (lf 12819308695) (lf 14698586323) (lf 7584194637)) (node (node (lf 8338730055520019054755) (lf 3539315) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 33539064504349) (lf 122610379350219) (lf 13577312604388730732592)))) (node (node (node (node (lf 1597573) (lf 203416228479026) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 3408255) (lf 125906229469349) (lf 125906229469349)) (lf 1135011022429913260) (lf 68725718605909)) (node (node (lf 1187857) (lf 141304358969585) (lf 1187857) (lf 1187857)) (node (lf 102266259734699) (lf 17046757502) (lf 102266259734699) (lf 102266259734699)) (lf 1630279) (lf 6778806339)) (node (node (lf 1253401) (lf 3309863) (lf 1253401) (lf 1253401)) (node (lf 1080961229026295952) (lf 126456320278586) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 15906611405) (lf 66528037642343)) (node (node (lf 4228128799) (lf 3424599) (lf 4228128799) (lf 4228128799)) (lf 12416622761) (lf 121510330785941) (lf 139104127590605))) (node (node (node (lf 1613957) (lf 140754200363192) (lf 1613957) (lf 1613957)) (node (lf 11745435815) (lf 12482723845) (lf 11745435815) (lf 11745435815)) (lf 140200551866543) (lf 139103053717709)) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 15302008932) (lf 11611234469) (lf 11611234469)) (lf 15637995717) (lf 55531981545509)) (node (node (lf 32437539397651) (lf 3309873) (lf 32437539397651) (lf 32437539397651)) (node (lf 12550824099) (lf 131955757547606) (lf 12550824099) (lf 12550824099)) (lf 13893198023) (lf 136904835915945)) (node (node (lf 14966841503) (lf 3457381) (lf 14966841503) (lf 14966841503)) (lf 33539064422427) (lf 122060220809366) (lf 69826572574767))) (node (node (node (lf 630801) (lf 141304224768189) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582308) (lf 16912449541) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5570601027) (lf 52232909938767)) (node (node (lf 46732801155093) (lf 3260687) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 119856968712216) (lf 4228243499) (lf 4228243499)) (lf 5302214723) (lf 128108474179749)) (node (node (lf 102815008776339) (lf 3350935) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447589) (lf 136354877866086) (lf 103916265447589) (lf 103916265447589)) (lf 1728595) (lf 7315677227)) (node (node (lf 3422871587) (lf 3285391) (lf 3422871587) (lf 3422871587)) (lf 102816351084699) (lf 51133398278219) (lf 1144046262788341934))) (node (node (node (lf 253969) (lf 210015244501054) (lf 253969) (lf 253969)) (node (lf 8560118009301034123428) (lf 14228185172) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1613893) (lf 1144036915530088606)) (node (node (lf 7822230220957885309060) (lf 3391773) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 138549740404776) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 128108608643239)) (node (node (lf 6241361941) (lf 3227975) (lf 6241361941) (lf 6241361941)) (lf 104465954128038) (lf 14430134467) (lf 7315693613)) (node (node (lf 29140078338083) (lf 3424633) (lf 29140078338083) (lf 29140078338083)) (lf 4094074925) (lf 121510733373595) (lf 141303419363561)))) (node (node (node (node (lf 1335443) (lf 1859795) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 3539327) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564735) (lf 6241820749)) (node (node (lf 663569) (lf 141304291852528) (lf 663569) (lf 663569)) (node (lf 3288703019) (lf 11275477032) (lf 3288703019) (lf 3288703019)) (lf 13893165251) (lf 6913024035)) (node (node (lf 101715094462613) (lf 3457321) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187619) (lf 139650460008506) (lf 3557187619) (lf 3557187619)) (lf 5436465223) (lf 62129454227497)) (node (node (lf 6375596059) (lf 3440987) (lf 6375596059) (lf 6375596059)) (lf 16711622825) (lf 120960574963860) (lf 1080994217999302828))) (node (node (node (lf 319495) (lf 17114816731) (lf 319495) (lf 319495)) (node (lf 127005338427555) (lf 14362001413) (lf 127005338427555) (lf 127005338427555)) (lf 1144019321196232862) (lf 1135028616763703452)) (node (node (lf 10403111059) (lf 3178761) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 16107315312) (lf 12685025453) (lf 12685025453)) (lf 15638077637) (lf 13134568226422340206628)) (node (node (lf 50029859659795) (lf 3391797) (lf 50029859659795) (lf 50029859659795)) (node (lf 31339638579221) (lf 125358956118106) (lf 31339638579221) (lf 31339638579221)) (lf 16040714439) (lf 132506789388457)) (node (node (lf 270367) (lf 3424615) (lf 270367) (lf 270367)) (lf 11584834534455804051498) (lf 712789) (lf 8523735119))) (node (node (node (lf 630813) (lf 141304224653501) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 1187847) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 6644392003) (lf 69825364451359)) (node (node (lf 99516071190675) (lf 3178773) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 136349643374616) (lf 7449600047) (lf 7449600047)) (lf 120410416455883) (lf 1044961022799544484)) (node (node (lf 837756402579759250) (lf 3473729) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163571364) (lf 138554572243056) (lf 846777897163571364) (lf 846777897163571364)) (lf 5704933395) (lf 1630363545496207434)) (node (node (lf 11476967587) (lf 3457393) (lf 11476967587) (lf 11476967587)) (lf 9224218816401005428890) (lf 52232909840411) (lf 1974385))) (node (node (node (lf 647215) (lf 141304358985967) (lf 647215) (lf 647215)) (node (lf 8560118009301034107016) (lf 14630838362) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 55531042086981) (lf 6376104017)) (node (node (lf 47830836371475) (lf 3408159) (lf 47830836371475) (lf 47830836371475)) (node (lf 7583703087) (lf 117659824472116) (lf 7583703087) (lf 7583703087)) (lf 7315497029) (lf 131407143526567)) (node (node (lf 10537361557) (lf 3244363) (lf 10537361557) (lf 10537361557)) (lf 104465551376534) (lf 8043744303020015894674) (lf 62129722662989)) (node (node (lf 55528894308389) (lf 3539321) (lf 55528894308389) (lf 55528894308389)) (lf 8389107741) (lf 9224371956933029675210) (lf 141303419347121))))) (node (node (node (node (node (lf 548871) (lf 8892402629997261095088) (lf 548871) (lf 548871)) (node (lf 99517145063587) (lf 3416479) (lf 99517145063587) (lf 99517145063587)) (lf 103916399665309) (lf 9224371956382669815962)) (node (node (lf 1302663) (lf 1153061709118554334) (lf 1302663) (lf 1302663)) (node (lf 3959775267) (lf 16107044871) (lf 3959775267) (lf 3959775267)) (lf 125907840311491) (lf 761889)) (node (node (lf 10671562903) (lf 3195173) (lf 10671562903) (lf 10671562903)) (node (lf 91882494582086001678942224) (lf 136351522422836) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14832738507) (lf 1044962122311188646)) (node (node (lf 14832378013) (lf 3211601) (lf 14832378013) (lf 14832378013)) (lf 31339638497305) (lf 51132995624981) (lf 68726792429613))) (node (node (node (lf 73733) (lf 206716307046456) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 1187973) (lf 56628003282983) (lf 56628003282983)) (lf 8523341855) (lf 68725718556749)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 14227767313) (lf 4094042157) (lf 4094042157)) (lf 15503909063) (lf 15369789603)) (node (node (lf 828750302635278484) (lf 3309867) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1482931) (lf 131955623329876) (lf 1482931) (lf 1482931)) (lf 7449731147) (lf 136904835916005)) (node (node (lf 12819112095) (lf 3408225) (lf 12819112095) (lf 12819112095)) (lf 136901614182553) (lf 5839151175) (lf 8523751535))) (node (node (node (lf 1630343) (lf 208915598770268) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 15301910628) (lf 26940786663461) (lf 26940786663461)) (lf 1441185969646010400) (lf 6376087631)) (node (node (lf 1220629) (lf 3244301) (lf 1220629) (lf 1220629)) (node (lf 8707709976289488486564) (lf 17046683665) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1044949476048404616) (lf 128108474425541)) (node (node (lf 10404369013426501148690) (lf 3359035) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11363464596172608782356) (lf 139652607492186) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7583965263) (lf 136905372803241)) (node (node (lf 88521290481808) (lf 3359083) (lf 88521290481808) (lf 88521290481808)) (lf 105016045559979) (lf 8120885273) (lf 132507192058063))) (node (node (node (lf 1679505) (lf 1153060609606779068) (lf 1679505) (lf 1679505)) (node (lf 97318121808009) (lf 11274616839) (lf 97318121808009) (lf 97318121808009)) (lf 15235326147) (lf 122610245099679)) (node (node (lf 99516339658901) (lf 3227927) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 116559507521576) (lf 11745452199) (lf 11745452199)) (lf 119860459299010) (lf 13208364209916567371846)) (node (node (lf 1946378261) (lf 3490115) (lf 1946378261) (lf 1946378261)) (lf 12819308723) (lf 6107586579) (lf 1941613)) (node (node (lf 15235080355) (lf 3424627) (lf 15235080355) (lf 15235080355)) (lf 4094124061) (lf 12765561280206010400794) (lf 111225344864161882050265136)))) (node (node (node (node (lf 9518817198302440767492) (lf 811091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125906229436579) (lf 3539325) (lf 125906229436579) (lf 125906229436579)) (lf 139100905971885) (lf 8389369947)) (node (node (lf 1695903) (lf 1148555359906676926) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 16912449543) (lf 102815948431523) (lf 102815948431523)) (lf 15369674949) (lf 1859683)) (node (node (lf 14429642899) (lf 3162407) (lf 14429642899) (lf 14429642899)) (node (lf 132503030833321) (lf 117660227125306) (lf 132503030833321) (lf 132503030833321)) (lf 15906513101) (lf 62129454243941)) (node (node (lf 8117414157133615939732) (lf 3375445) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8120639529) (lf 51132995510293) (lf 132507057823917))) (node (node (node (lf 1122437) (lf 17181909176) (lf 1122437) (lf 1122437)) (node (lf 96218610196643) (lf 11275378728) (lf 96218610196643) (lf 96218610196643)) (lf 12819325103) (lf 121510733455517)) (node (node (lf 1812127763) (lf 3326211) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 14630469649) (lf 7315365933) (lf 7315365933)) (lf 127008023109831) (lf 1876069)) (node (node (lf 1269787) (lf 3211569) (lf 1269787) (lf 1269787)) (node (lf 1532083) (lf 119861129461846) (lf 1532083) (lf 1532083)) (lf 14027448519) (lf 16175145191)) (node (node (lf 14966579355) (lf 3375461) (lf 14966579355) (lf 14966579355)) (lf 34638710399019) (lf 122609976631447) (lf 62129856897103))) (node (node (node (lf 6198790635083801870468) (lf 1711436585126035516) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 16107217008) (lf 26940786647049) (lf 26940786647049)) (lf 1597507) (lf 8523604055)) (node (node (lf 46731190509587) (lf 3162383) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 102264782405656) (lf 4228259887) (lf 4228259887)) (lf 1663051) (lf 125909316706469)) (node (node (lf 102814874558611) (lf 3522875) (lf 102814874558611) (lf 102814874558611)) (node (lf 101716973740181) (lf 138553766936676) (lf 101716973740181) (lf 101716973740181)) (lf 16174948559) (lf 7449976907)) (node (node (lf 3422855203) (lf 3539307) (lf 3422855203) (lf 3422855203)) (lf 103916399583387) (lf 991257) (lf 140203773452495))) (node (node (node (lf 1679517) (lf 69826438225983) (lf 1679517) (lf 1679517)) (node (lf 128104984289417) (lf 12482723847) (lf 128104984289417) (lf 128104984289417)) (lf 14161633475) (lf 140202699579551)) (node (node (lf 6641530511650192507012) (lf 3195163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 126455112319016) (lf 16040452263) (lf 16040452263)) (lf 5167996997) (lf 13208364209916567142438)) (node (node (lf 4093911069) (lf 3342661) (lf 4093911069) (lf 4093911069)) (lf 12416508055) (lf 14295916739) (lf 7584194605)) (node (node (lf 1351717) (lf 3252619) (lf 1351717) (lf 1351717)) (lf 68723570860085) (lf 138003676373211) (lf 132507192107241)))) (node (node (node (node (lf 1204359) (lf 2056419) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 3441023) (lf 125906229502117) (lf 125906229502117)) (lf 1135011022429913244) (lf 51133398294557)) (node (node (lf 139273) (lf 141304224751857) (lf 139273) (lf 139273)) (node (lf 102266125508770) (lf 10200743953) (lf 102266125508770) (lf 102266125508770)) (lf 56630687883331) (lf 6778806307)) (node (node (lf 1677893641) (lf 3375401) (lf 1677893641) (lf 1677893641)) (node (lf 1080961228892078224) (lf 131953878499386) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 8707854109071898132676) (lf 62129454243881)) (node (node (lf 6375612447) (lf 3490135) (lf 6375612447) (lf 6375612447)) (lf 12416622745) (lf 121510330671253) (lf 139104127590573))) (node (node (node (lf 1105927) (lf 17114833147) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 12483338298) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866527) (lf 139103053717661)) (node (node (lf 10403094675) (lf 3482023) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 15435874321) (lf 12684992683) (lf 12684992683)) (lf 13356277897) (lf 59930430971941)) (node (node (lf 50029725442067) (lf 3195187) (lf 50029725442067) (lf 50029725442067)) (node (lf 12550824083) (lf 136353804124246) (lf 12550824083) (lf 12550824083)) (lf 14966972619) (lf 15638257833)) (node (node (lf 1318945) (lf 3539301) (lf 1318945) (lf 1318945)) (lf 34638576115755) (lf 118211594469526) (lf 8523735143))) (node (node (node (lf 237573) (lf 139105067180253) (lf 237573) (lf 237573)) (node (lf 89464347790445215167578120) (lf 16912523388) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 6644342851) (lf 69825364451415)) (node (node (lf 46732801187861) (lf 3293455) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 125354526933016) (lf 7449468971) (lf 7449468971)) (lf 6107553867) (lf 130307497435301)) (node (node (lf 120407194820755) (lf 3375425) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447573) (lf 138553901154406) (lf 103916265447573) (lf 103916265447573)) (lf 5839167571) (lf 7315480619)) (node (node (lf 3422904355) (lf 3375473) (lf 3422904355) (lf 3422904355)) (lf 9224227824150620029098) (lf 51133398278171) (lf 1080995317645164718))) (node (node (node (lf 385041) (lf 1720444884026638398) (lf 385041) (lf 385041)) (node (lf 8560081976655523119240) (lf 14362001415) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 46734412128323) (lf 1144036915530023070)) (node (node (lf 1237015) (lf 3440925) (lf 1237015) (lf 1237015)) (node (lf 26941189365801) (lf 139649252048936) (lf 26941189365801) (lf 26941189365801)) (lf 6241787981) (lf 131407277777095)) (node (node (lf 6241624093) (lf 3342663) (lf 6241624093) (lf 6241624093)) (lf 104465954128022) (lf 14430134419) (lf 8389501005)) (node (node (lf 55528894275619) (lf 3449251) (lf 55528894275619) (lf 55528894275619)) (lf 4094074909) (lf 138003542139035) (lf 141303419363537)))) (node (node (node (node (lf 1597587) (lf 1859763) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1105925) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4228341807) (lf 8389369941)) (node (node (lf 1187977) (lf 141304157634800) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 12080021521) (lf 3020251173) (lf 3020251173)) (lf 14430036163) (lf 811075)) (node (node (lf 101715094462601) (lf 3522857) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187603) (lf 117661971955796) (lf 3557187603) (lf 3557187603)) (lf 6376005711) (lf 66527500738601)) (node (node (lf 6375858207) (lf 3490139) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 117112082825364) (lf 1135039063399170220))) (node (node (node (lf 581639) (lf 17114816699) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 14362386518) (lf 15503515811) (lf 15503515811)) (lf 4228358193) (lf 1135028616763637916)) (node (node (lf 14161207443) (lf 3211529) (lf 14161207443) (lf 14161207443)) (node (lf 15906250925) (lf 16643981329) (lf 15906250925) (lf 15906250925)) (lf 14027366537) (lf 13134550210374361710628)) (node (node (lf 50031738740763) (lf 3424565) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538661834789) (lf 126458467762266) (lf 33538661834789) (lf 33538661834789)) (lf 16040845519) (lf 16712016101)) (node (node (lf 2214830105) (lf 3457383) (lf 2214830105) (lf 2214830105)) (lf 11584834534455804051482) (lf 8120885333) (lf 8523735087))) (node (node (node (lf 630829) (lf 141304224522429) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 1105937) (lf 97318121824421) (lf 97318121824421)) (lf 97322144410151951708749891) (lf 69825364418639)) (node (node (lf 117108257235091) (lf 3195157) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702699) (lf 138548666662936) (lf 11879702699) (lf 11879702699)) (lf 120410282221763) (lf 1062975421309026468)) (node (node (lf 981871590655615122) (lf 3506497) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 846777897163571348) (lf 139654083887216) (lf 846777897163571348) (lf 846777897163571348)) (lf 6107619411) (lf 1630363545496207402)) (node (node (lf 12013838499) (lf 3482023) (lf 12013838499) (lf 12013838499)) (lf 9224227823600260169882) (lf 50033349713947) (lf 62129856946225))) (node (node (node (lf 9961593105864873607174) (lf 141304358887647) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 15301640199) (lf 1400875) (lf 1400875)) (lf 11953868503918561476612) (lf 778321)) (node (node (lf 10256524826167014998022) (lf 3490079) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3288703017) (lf 119858847760436) (lf 3288703017) (lf 3288703017)) (lf 7315628109) (lf 127008828350631)) (node (node (lf 12684861595) (lf 3293515) (lf 12684861595) (lf 12684861595)) (lf 1515577) (lf 1744981) (lf 62129722662957)) (node (node (lf 55528894341157) (lf 3187075) (lf 55528894341157) (lf 55528894341157)) (lf 68723570810925) (lf 8191345281055680184474) (lf 141303419314385))))) (node (node (node (node (node (lf 286739) (lf 9445818464107209818288) (lf 286739) (lf 286739)) (node (lf 125905424130211) (lf 3441021) (lf 125905424130211) (lf 125905424130211)) (lf 139100906021045) (lf 1810525)) (node (node (lf 1433735) (lf 1153061709118554302) (lf 1433735) (lf 1433735)) (node (lf 10994520702001000833058) (lf 16107233392) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 125908377182403) (lf 6241787937)) (node (node (lf 118208171548823) (lf 3227941) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 138550545711156) (lf 97318524526761) (lf 97318524526761)) (lf 15906480331) (lf 1071984270166769830)) (node (node (lf 12684861589) (lf 3342673) (lf 12684861589) (lf 12684861589)) (lf 66524279119913) (lf 46734814781461) (lf 110016824881924623227781164))) (node (node (node (lf 172037) (lf 141303956185273) (lf 172037) (lf 172037)) (node (lf 56628003266595) (lf 10200743941) (lf 56628003266595) (lf 56628003266595)) (lf 69823216705583) (lf 68725718556701)) (node (node (lf 1812111379) (lf 3227907) (lf 1812111379) (lf 1812111379)) (node (lf 7315267629) (lf 14228267092) (lf 7315267629) (lf 7315267629)) (lf 118211393151171) (lf 15504007363)) (node (node (lf 828746454143238280) (lf 3457325) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550840499) (lf 136353669906516) (lf 12550840499) (lf 12550840499)) (lf 6375989319) (lf 15638257893)) (node (node (lf 14966595743) (lf 3473761) (lf 14966595743) (lf 14966595743)) (lf 1116994424494424216) (lf 6376054855) (lf 7584211023))) (node (node (node (lf 1122313) (lf 208915598770236) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 15435874309) (lf 31338833174565) (lf 31338833174565)) (lf 1441185969645944864) (lf 8523604059)) (node (node (lf 15944596496403) (lf 3260685) (lf 15944596496403) (lf 15944596496403)) (node (lf 1433647) (lf 17046839422) (lf 1433647) (lf 1433647)) (lf 127556637982856) (lf 128108474425509)) (node (node (lf 87421711769747) (lf 3391803) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363446580124630417428) (lf 126459138850916) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7583965261) (lf 16175145129)) (node (node (lf 1335331) (lf 3391851) (lf 1335331) (lf 1335331)) (lf 105016045559963) (lf 991317) (lf 132507192058031))) (node (node (node (lf 1286277) (lf 1139548160517701820) (lf 1286277) (lf 1286277)) (node (lf 101716168319113) (lf 11275395112) (lf 101716168319113) (lf 101716168319113)) (lf 13624729795) (lf 140202699612367)) (node (node (lf 117108525703317) (lf 3424537) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 117659019165736) (lf 12819226795) (lf 12819226795)) (lf 119860593516738) (lf 13208364209916567371814)) (node (node (lf 4093878299) (lf 3178821) (lf 4093878299) (lf 4093878299)) (lf 12416606359) (lf 102157552558725185994768402) (lf 7584194661)) (node (node (lf 12013887651) (lf 3473779) (lf 12013887651) (lf 12013887651)) (lf 8389107771) (lf 12765570287405265141786) (lf 13577312605488510795824)))) (node (node (node (node (lf 1204357) (lf 811059) (lf 1204357) (lf 1204357)) (node (lf 99517413531813) (lf 3359103) (lf 99517413531813) (lf 99517413531813)) (lf 139100905971869) (lf 6241869853)) (node (node (lf 1695919) (lf 141304359002361) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 16912539772) (lf 102816082649251) (lf 102816082649251)) (lf 125908377247941) (lf 6913040483)) (node (node (lf 14429708439) (lf 3211559) (lf 14429708439) (lf 14429708439)) (node (lf 797232803100295312) (lf 119859250413626) (lf 797232803100295312) (lf 797232803100295312)) (lf 14832738501) (lf 66527500755045)) (node (node (lf 1302559) (lf 3391829) (lf 1302559) (lf 1302559)) (lf 8120639513) (lf 12544200348022960848916) (lf 139104396091597))) (node (node (node (lf 1220741) (lf 16712007864) (lf 1220741) (lf 1220741)) (node (lf 11342766243) (lf 12080021509) (lf 11342766243) (lf 11342766243)) (lf 12819325087) (lf 139103053766861)) (node (node (lf 3422773267) (lf 3350935) (lf 3422773267) (lf 3422773267)) (node (lf 90673421238059478307651620) (lf 14630920282) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8486466157489704943750) (lf 57731139264549)) (node (node (lf 32437673631771) (lf 3244337) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466531) (lf 125358687682646) (lf 1466531) (lf 1466531)) (lf 14966989007) (lf 132506789404841)) (node (node (lf 12819095703) (lf 3391845) (lf 12819095703) (lf 12819095703)) (lf 33539064487979) (lf 122609976533143) (lf 62129856897071))) (node (node (node (lf 237585) (lf 1711436585126035516) (lf 237585) (lf 237585)) (node (lf 57727649128485) (lf 16643981317) (lf 57727649128485) (lf 57727649128485)) (lf 4765294659) (lf 8523604047)) (node (node (lf 46732801122323) (lf 3211535) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 116558433779736) (lf 7449485359) (lf 7449485359)) (lf 43435877294147) (lf 130307766132933)) (node (node (lf 120407060603027) (lf 3309885) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996995749) (lf 139653278580836) (lf 103915996995749) (lf 103915996995749)) (lf 16174948557) (lf 7449976875)) (node (node (lf 6644080675) (lf 3178861) (lf 6644080675) (lf 6644080675)) (lf 105015911276699) (lf 1794139) (lf 140203773452463))) (node (node (node (lf 1679533) (lf 210015244632158) (lf 1679533) (lf 1679533)) (node (lf 128105521160329) (lf 12483354682) (lf 128105521160329) (lf 128105521160329)) (lf 15235375299) (lf 1144036915530088654)) (node (node (lf 7822122132367603810436) (lf 3244315) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 131952670539816) (lf 16040583343) (lf 16040583343)) (lf 6241755211) (lf 13208364209366475784230)) (node (node (lf 6241394717) (lf 3162439) (lf 6241394717) (lf 6241394717)) (lf 12819259543) (lf 14295916691) (lf 8389501029)) (node (node (lf 29139809902627) (lf 3375481) (lf 29139809902627) (lf 29139809902627)) (lf 68723570860077) (lf 122610379350171) (lf 141303419363565)))) (node (node (node (node (lf 1335431) (lf 2056403) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 3473791) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1135011022429847708) (lf 68725718605901)) (node (node (lf 270353) (lf 141304291885304) (lf 270353) (lf 270353)) (node (lf 102266259726498) (lf 10201735192) (lf 102266259726498) (lf 102266259726498)) (lf 56630687948871) (lf 843875)) (node (node (lf 84626873552489231146975240) (lf 3408169) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (lf 1695823) (lf 66527500754985)) (node (node (lf 2080595991) (lf 3359067) (lf 2080595991) (lf 2080595991)) (lf 16711622837) (lf 120960574963908) (lf 1135039063399366860))) (node (node (node (lf 73735) (lf 16980599003) (lf 73735) (lf 73735)) (node (lf 15503532199) (lf 14227767301) (lf 15503532199) (lf 15503532199)) (lf 17114325167) (lf 1135028616763703500)) (node (node (lf 12013707411) (lf 3547567) (lf 12013707411) (lf 12013707411)) (node (lf 15906218155) (lf 15436226662) (lf 15906218155) (lf 15906218155)) (lf 14027382921) (lf 59930162274341)) (node (node (lf 50031738724379) (lf 3277107) (lf 50031738724379) (lf 50031738724379)) (node (lf 1482805) (lf 138552827412566) (lf 1482805) (lf 1482805)) (lf 16040714443) (lf 136905372803301)) (node (node (lf 2214846493) (lf 3359079) (lf 2214846493) (lf 2214846493)) (lf 34638576115739) (lf 122060220711062) (lf 7449927759))) (node (node (node (lf 368645) (lf 139105067049149) (lf 368645) (lf 368645)) (node (lf 89464347826474012186542088) (lf 17046683653) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5033746499) (lf 52232909938719)) (node (node (lf 83418980732527781374738436) (lf 3326223) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228243495) (lf 126454038577176) (lf 4228243495) (lf 4228243495)) (lf 6107521091) (lf 1062977070778040516)) (node (node (lf 120409073901723) (lf 3408193) (lf 120409073901723) (lf 120409073901723)) (node (lf 101716973625493) (lf 139653412798566) (lf 101716973625493) (lf 101716973625493)) (lf 6107603027) (lf 7449894987)) (node (node (lf 87650737709102135901454371) (lf 3408241) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 9224227824150620029082) (lf 51133398212635) (lf 1144046262788145326))) (node (node (node (lf 647185) (lf 1720444884026638398) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 14362402902) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 55530505150531) (lf 1144036915261587614)) (node (node (lf 17044108140563) (lf 3490077) (lf 17044108140563) (lf 17044108140563)) (node (lf 62125695688749) (lf 102266661453876) (lf 62125695688749) (lf 62125695688749)) (lf 7315529805) (lf 131407277777063)) (node (node (lf 85837127663781805736280084) (lf 3162443) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101167016493206) (lf 14698569923) (lf 8389500973)) (node (node (lf 29140078370853) (lf 3473785) (lf 29140078370853) (lf 29140078370853)) (lf 8389107765) (lf 122610245066907) (lf 141303419347177)))) (node (node (node (node (lf 1597603) (lf 1728691) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 1089543) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 4228341791) (lf 6241820701)) (node (node (lf 1319057) (lf 3162371) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 12080783412) (lf 4094009387) (lf 4094009387)) (lf 15503777987) (lf 811043)) (node (node (lf 101715094446217) (lf 3162411) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959840803) (lf 119860995244116) (lf 3959840803) (lf 3959840803)) (lf 7449747535) (lf 66528037642281)) (node (node (lf 86441664369572614550798358) (lf 3539291) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 101716973658265) (lf 990909030104334484) (lf 1135037413527748780))) (node (node (node (lf 1122439) (lf 16846119099) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 14630469637) (lf 15503581351) (lf 15503581351)) (lf 4228325425) (lf 1135028616360984732)) (node (node (lf 12013756563) (lf 3227913) (lf 12013756563) (lf 12013756563)) (node (lf 12684992677) (lf 16644186232) (lf 12684992677) (lf 12684992677)) (lf 15637979273) (lf 13134568224772871192612)) (node (node (lf 50031738707987) (lf 3473717) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834773) (lf 131956025983066) (lf 33538661834773) (lf 33538661834773)) (lf 8781650092566125297862) (lf 136904835899561)) (node (node (lf 270365) (lf 3506535) (lf 270365) (lf 270365)) (lf 11584834534455803985946) (lf 5839167513) (lf 69826438291535))) (node (node (node (lf 9887797121271134814212) (lf 139104127525053) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 1187975) (lf 101716168335525) (lf 101716168335525)) (lf 13356277955) (lf 69825364418591)) (node (node (lf 99516339626131) (lf 3227925) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 139648178307096) (lf 11879702695) (lf 11879702695)) (lf 120410416439491) (lf 1062977070777794724)) (node (node (lf 981886983818403986) (lf 3522881) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 828761849185206420) (lf 138555109113976) (lf 828761849185206420) (lf 828761849185206420)) (lf 5839151171) (lf 1630363545496010794)) (node (node (lf 15235063971) (lf 3539313) (lf 15235063971) (lf 15235063971)) (lf 1548349) (lf 12765570287955625001034) (lf 62129722695729))) (node (node (node (lf 1302673) (lf 141304358887615) (lf 1302673) (lf 1302673)) (node (lf 3959791659) (lf 15301927012) (lf 3959791659) (lf 3959791659)) (lf 11953940561512599404548) (lf 778273)) (node (node (lf 10256777031044682629126) (lf 3522847) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 62125695672361) (lf 125356405981236) (lf 62125695672361) (lf 62125695672361)) (lf 100344827939109294114947140) (lf 131407143297191)) (node (node (lf 14832345243) (lf 3342667) (lf 14832345243) (lf 14832345243)) (lf 3825639465) (lf 5704933445) (lf 68727060930637)) (node (node (lf 88253503491431971867082756) (lf 3219847) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 68723570810909) (lf 9224371956933029675162) (lf 141303419314353))))))
set_option maxRecDepth 524288 in
private def p2476559 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x35963b788469ac70f7c1ad4d618d221d9c38c86b89abf003448788a393fe228a6aec1c108952e9e5d3807c9ab7028c050806500c61f0c5fa879f100935661cd827a9aaf1d8c3ae84f109b135563b78b969aa703441a24d5184421b9a6a7c3831a9b0c641f0834297eb028c050889117e9352e11b82749a931cd438048c19182017a5d1c6410c8e2e8a6a3cb8d13e52e8e2fd8aae914322845d14d458ede21126a1c719157535061fb88489a7f034c1a24d3d84fe0a142f085df026e04fc26b84d1174134ee40b8b849a7330ac35d4875884221d24bbc9fd12ed105623085030921104e20a806b082534de2b585fe9a6b21944318635191d34ce11b82789a63143428486d69a5f1f1c11d87029a5b1f6c2528b6a9a1f12b46874d2b8a1e1242694c7c71011349e597870d16613496031806501461e7c4054d238d421b6a5d5c835106e2d843238b40938b18c45d545d9909a280445c89c513c21d6c2ec88129a43128c3804d1f90361672670c72d0e05246e48d88b513ee20924a1c94319c2209268ec4830db5346e2ca84ca9a3312842da4d17845e0dda68ac81f06e9344e192835e9a23128c687c7c50e01343611e83769a1712342d04d098f861c0a683c2bf00e13416093859d096a16d2681c04b024d34061d1882c99ff26b43d588b9141e21e267ec37d105933ee4228cf99842280267bc70b0e7a1cc46744cf5873a20b2679c73d105d33c6615834a99df27d44c94ced874620ba675cbed135933a65238c151485339e109873b0db133961f38ce38ed2211a28fc51d0a3d338645b89fa91af12942dc48af80fa22bc46b4cdf8f6a291a66ec3ed0779336e663886e99b3157432185e099af22e45078cd58f4a21ba669c397105d33460ac83dc999f1e2c038491d916e2472666cc291049332e3df886e999327d448c4cc7984226b2662c1b319870bac21d4cc18736311265fccbb109130560158029182932f624686d6991f1e3c6474cbb971624f265cc7ab196f1a3c3724cb58d1e1baa659c6970dcd32c634787ab0e1a1b9a657c2370e0531e6196843118f132b63268872995700ac0148025105a20a41cd870b0e861cc439e8a2b1496291c52183030d1e096c35e8ca99922245a653c66b194b1f344424ca3894a1c02650c2371861327e4378c21134532761758090993722c44ab844499331cdc4144c978e5620a264ac3971059324e49d89568a3f147c437493b940a24ea63fcc7f10dd324650289ae991f1e4403848e9935623a2646cb830f563092645cc0110e1322663e8824990f1d0c4144c858f6a1bba641c4890b2d320645989f298ff308c5c148eb93fa23aa63ec9f313ea256263dc4a50b6931e641e83d698ef1eec4384c7580fa050c46788ed93fe23b2639c7790e1a2fa2635cc6b127131c63268c6f8f6a21ba636c7b110dd31ae45c8a0f10e531a620383d698cf0d6436e4c658d2e27dc5db86e698c7123c0384c61864a0e5c1ba4c5f87ce212262ec8b51235316e40989391422278262cc73d1051315e3ca807098ab19044374c538f86221a628c4ab0b71313e29984e0989b2124625c9f1189328145014c47984224e248ac257122a283a622c749105d310e41b85fe98831d246174c3f8e9220a261ec64710e5304e609891a987719942dc4c39893e2e6a61bc749105530d645b8942986727c4502893b068d30c6192839306ed263e502898e985f0e844174c2d8d7a30ae5d7893e985327bc45c8a0f17f9309e3d187e8984b21c4611c9ef184328445074c1f8dca30765f689ee983727cc4fa89d89833198c2dc4c178c1a212260ac68f0d79304e4ee89f698230cc41978020922327b44884c0f8776251645c8944981b0c64605c029004e0d1a604c4a517ed301e39c8c05891a132a601c725105130064fa8a1497ff1294382497393da25ca5fec7b510e12fee24686dc97f3124c3724bf78ad216d25fac7c310112ee65dc893a97e70c941cb837697e312943988705103616d25f7c31907da0d0a5f6ca11136d2fae287807097d31a3c35d4bc78a0a2f1a5f3c5690b652f96164828697c725dc4fe896697c31b6c36c85110f1a01c25e8c53b17a12f7e3e7853b01212f7634887670eb92f6e11887330e092f66348876f0eb52f5e348876f172e1d6c5eaca0117a728444e24bd185de02425e7c89311092f36354802097971a443b14bc9936e24565088914978f141c4304bc5903e0f2c2ff4bc385160f625e0c6a510412efe3e4889111092ef64ec87e2977726bc5dcca0513e12ede4ee89bc97232e440064bb5886a19b44464bb383160f5a5d8c1590bfd2ebe45a89b2975b16c45b34b9f801a07f45cf4bab8c5e01c25d4c88f11112e9e46788a580be22944614ba58f461b9a5d1c89f00192e860068b9f80be227c4fe88c0973b1c6435d4b9b903a2dfa5ccc779172f0fdc4234b95894a16c25c9c49b09be11c25c8c07d114627fc4674b8f919e01f25c6c845171722cc5034b89873204a25c3c2310e092e1608485b497071c4c4124b81894a2dfe11b870496fb1c644124b7b8e162de624686da96ef08141af4b7581d216725b9cb010e262c0a5b8cb230e262c925b7cb6716db12342cb4b6b96d62d2c5a9870d16b12dae5b58b470e262d225b5c70f0e322d425b4c5c1165d2d9e5b385c70b822c725b3cb270b762cd25b2c02f016a05ec0ad807f00e1) (ReplayFast.packedGroup 6 0x22e62f8815911722082729c29107b1392e24f8470916b0cb442e806300c222d420c4dc7803a05646cf48b9810602045e687d4916b0184032885d0c7e18f42b58ac307be20f44598607111a20843d088b5157e22743f987c31092280445c89b71b8e0e547144dc7956e1a34050809d0102297c1b9822103ca1b9c120870f04f6084c55948b581060204449839706e61bec3ea48b39b8e22d45558e53157e22cc724ce5f0b862a5a459ce491c9601fc0318061153e10644598aa318f20cb421885ef02ba006c41e808100c60a441ea48b39c962b0c1fb8e53157e22d4555860718be0c6450388b3127a027c04e85c3152e0e74417812b0e92031454d837f0689397e04f809d074638ca72ec1ed0d75396e3b487e29cb30fb44244e5780ca018431e4e5595661c2c6024e53916a39462e08aaa9c9f27c4458c8b114063502602c0a3013a301270ac70b104a0e3470a4e4d9162280c4224e4b916a371c041807f0c5619c2724c8b5010601fc33b4e478f5621ba6a3cb7d0ef2351a5f6cbed140139065078e3f9422275266bc84519ae280271dc0a3013a1c2c38e84cb091a2aca719c0e9025522d67198abf1c3622d26efccf9109122d671f8e3b157622d46ef8ac31c662afc56386410c0e028c05088250e16390440588090eca1e84722c8451c8733e44374e419c6622d46ef88969c7f38ec55d88b51bbe2b0c7198ac70c82181c05180a113de27c445c88b1141e280c43788450f421d9471ec897100d38ee45a8ddf15862b1c32086071c73335450788b9140238de3b488449c6722d46ef8e331c6b20bc4168743113138ce45a8ac71bbe2b0c3208607010601fc0318061072e106454f83f71092280445c8a0f10e6106c2108aa3065a19d42f785ed07ad38b662489a49c57027c04e8e0d82120e740944ddf9b8e020c03f862b0ce922d6706806100ca198c31e88b5157e38ac04f809d0b9a377a715cdc71c1a018403286630c7a22d455f88350ad2028c04e837d1c561c2c41289ef117226dc7168e3317ee130c0868367091a20845e6874a9c671c2c55d8493094a2adc718c7a31c5f1a5c3724e2d873238a2715ce0d1b8e018403286630c7a22d455f80a3013e027426584c90b2a16bc0918e298b9a2a5a6f3c7a30dc922d644788291bd2223c4148def1bce2adc4478829105a0df455d8835116a388c54f81fb1c52221c2188d4d154538a604180810fa9389e09685e09c4b0cb41ea4e23911e32524d9c79b10c522d63858d89127e22d44d987671bed382e0628e0a9c43106c3f187a1110d387e07183609c37027c04e837d071e377a706c06100ca198c31e8dc7014602844488e0d1016201c3d087c31c362ada70ec10917ed386e70d8743157d386e34b870b0ad2173454b874715360e3441289ef117226dc70cc6e51c2f124c5c24e158e8e2a6a5facab70e5a2fd2708c0e9152d38366e38e0d157e028c04f809d1c22173454b8129025616bc709c595098538461be806100ca198c31e87891566383455f88910d2220d46e380a3013a38447018bf50f422adc387882513de22e44db86e509261322708c37d157e1d942b4870b0fda209444389ef13e227cc45c88b1116626dc4d789590d76106c385837d06d60d942da882109261bc455b86eb0e8e2a6c0fd8245153e11241ca8e0f83822a5a706c06100ca198c31e8891190d382e239859c9bff374c4104df783f62fa26e3c06500c2371c6fb86630c7137de6ed8aa71bee37fc55d4e0983f61af2703caa31c0b0cb41eb4e038146028440488591009380639588089bff171c55f8dfd912a321a6fbcdc7154e37dc6fdc5c7157d37e61eb8aa29bef2b1c3208def156e1eac34b886f141e285445c88b313aa26ec6fb870b0e7a1d243738ab315361d9c6c08cda9bef028c04e84c9105e124c1cd86e50e2a2a6a6fac7650d7137ce2528ab69be32adc6f7c0a3013a37b62528731099137ae06983469bd31d2454d4de78e7a2aca6f2ca151bc727d44dd4de18e6220a24f0c99713c2283c2ef88130eae21ba6efca971bbb04240944ddb80ca018431f4dd9864a0f5a6ebc3e1077937061a2832d1b81375645c89e11025374e00d801d0d553746235846509892f3652f8a250d4e2f326e7c80910161f0c3c48ab70e1e2aca6e6c1fb0695372e3988ab69b930c0c12c4dc7955637162dd8aa69b87124c2614dc187c22a8a6dfc07f00c203040ae4dbd82460dac09540b980c2289405c80f09b77325421884109b730c0c3f14db7814602840328063112a21bc3cf87a1100936d63a18aba9b67077c4104d939b262b0a6d8c0a1013a0e6c6994daf8af2056a6d6c62b0bf5336e34887670f4a336c35d4dab8fb2201a6d4c3df10cd356e38587190e1e356a6d3cbbb0d75369640a8da3847a1c226d0c23d0e09367e27086049b3b108461e4d9b906a22444314d998842365e0e084449b2b20d444888609b2720d44304d918d5620824afca1b088a22de45b895e9b1f1ed43724d8d8f4a362e326886e9b130e5c54f4d87907a221a6c2cb8b1ac9360e1cd8a9a9b0309143f14b8b971626c26b5c3971ad53566050809d1ab135fe3da86e69afb08f40f54d7b8abe22826bcc4d70bcd35de32085fa9aeb1dbc6b9c61d108935c619283609adf181c6b6c4730b3d35ae192835a9ad30ca419580209acf1a443b8847b0d71356e55b8d5b1575)) (q (ReplayFast.packedGroup 6 0x1de47248dc308e62e3635c89b1971a26c2724c1e7156e1a3c4598ddb0b463a5c37289b9140a280c7244e978e1627826e1c0a3013a370a72ac70d0d7139263038ac31bb621143bc8e549b6f0cb41bd4d69944a297c6b4499193ea26420f3c7311166024c03080650c0e395c561882903ce18fc2b58db7142628145018d411c922a7a6dbc893158e19346568db708421a845518cd7907e22e20f3ce5715862aec3b488b30c0e20bc1be8cd703ce2a8c1f3884b140628144ab8db1073a2a6c54b83031ab9335e5618abb0ed22b1c3268cd69caf22cc049862b1b8938a65c586ba9bcf27d44d848b381262aac6f38abf116618ac5538e2b1937172454b48e793ea239a608ce29142d22ce5618aab1bce2afc04985711166018451280650c0e18fc5f385b11c56043464d8ac710763a5c076859d08be30444108bcd0966395c4174e97812620ec55585711166379c55f85b100fe01840418065192a0c940f3882102b611ac6cf4e8b8e6e20ba64dcac310d638ac54b81c10ae2326c71a8e57956e0184512839707362a7c0768a9b1a821674503847313ea39f44d88ab31c131a3c3888e08993721ac2b8808100fe289452f84ab179a30440108821047a20fc551843b18be0f9c210837314060df464d4e559cfa2aca5f6c77919722fb44224de79bce2aaa717c0e306b938a65db86e49c2b1c3c72a4e0f80fe01847014c11944a297c6084e038662056a6fcc6a11be30c944104de7812615c445985b3021238a26e5c68d179a3a2c55b4dbb883621c26d5c0bb07ad26f62e38aa690ab007405d8d9e81270184032863901262afc72888b310aa3a1455b4855916638bc5598093157e215455d85690b62124c70d87190d1e2e0c4fb89dd137a379a52dc6e5092639ca42ac8b310aa296c7428aaa980322443e18e7a94b7024c4d7c5c1157d215642a89af13c3028c04e8a5f010613242658481095d26be72b88551c061e840498abf156e38bc559868f0e1e22cc05180a1013a15a44f088910b62202c24987650dca26e450289af0d7211cc26549e190aa300472b4855956e278442a4a21984621ba4f0c093157e38bc559870f1cae2abc459860710ba21444488ac70c8e288455589e11c2928866fc8e1b1327398c439485581262afc55b8e2f15661a3c3878e57155e22cc4c98ac71cf61e840498abf1c5e2acc347870f116627cc4fb89dd137a21524f9c8251c3639424c9c6470f6a21bc50a89f51376215637284930b8239cc55547ed904a27cc4fa8a1518dd024e72b88b300c601844c98093158e20d444488291cf621543f68dbb10c5215604080831cf620a439887d4822b39e44ad40939326395c7178ab3155e22cc303886b0c8e045440b883910aa20a4551870b1b562aec6e587a50ece1a4452d80931442335450a8a1313ea28144dd8999138e32e43ae84931a7a16c42ae8aaa9b57028c05080810106325c6d541159cae264c7178115190e2aea600c08101061f6470149b38f6a2ada48cc81310de30044f24115956626cc1ef8c95105a20a454f837d073a0e6c3858a971536070418181fb089625644fa8919127a096c08a834a93671f6c03180651365346e54d87490991264e72b8e2f15662abc459885d10a2223c44a8ac71576191c4c98aab0ad237e42d884931be2283e3868cb91bca21ca4c9ce971cae2abc4478ac70c8e225455d885110ba028c04f809d0c0e157474c8a151426283c4fa8a051422264c4cc89550bc204b47038e0f092616ac07a85c3152e04a409188271a35383e051809f013a130c26485950e922a6c1818449104e04ac7074e99955e191c66a4e979cae2abc4478ac70c8e225455d8e2f1d2e0df4051809f013a130c26485950e9204ac54d838b152d3a5e55984931d262adc38687ab19723a566f2886e9d270df4748c731105d3a3e54b8e5f153d3a3611887029d171eac3724e2f80c20194717863c9d13317c743cc4b1049393e72788249d0b15a45ca4e8388360dca740ca11141e39fe3d288709cfb1cf46024e778f562aea735c6c71041381e20d84211c0d398e61188249be7028c04e870b0e2637cc26449e18caa15744f889f313de28144fa8a11133228544f04e2f9c5e21644288e77157e22cc051809d00c2289452f80650c7212342618e51091a15a424e85b30b3a02cc01086a51782077436e4df9883601fc030842115460cb41eb815d1b7e02ec2d949e193c217844398317025a106c1db8df89c5f39ac55788b300c2019431c8e63157638bc6024e63814602847314e2f8e1638bc3938ab69c5f39ec56387ab01460274323886f142a27d44dd848d0986124c7174e778e7a39da73dc835110939e64ee89da9cef01840328c050c7139ae73580a3013a0204030808300ca1f5431c848d0e4e132a73ac7270dad39ae3c4806100ca39ac35087230dae123431c4e6b8f12028c050808101061f644488e6a9ce715a42d84e718d42084c39486da9cdf10844384e6d8ece39a22bdc01b003e15ea735c739101539a634886ba91a3234403e4e678e461b5a732c7891b35373e05180a10e16373a731c789100d26a64d589a883cf10c40f348b9865a208245ac4810b39079e45a806500c222e4448863d0c7e15ac41e8e250102018c14881e903ce2082730cbd50eb922e645a883d1166020403f806300c2223419683d507ae22e40ae801b0521) (ReplayFast.packedGroup 6 0x2a1c01049e394ee00824eeca730041274e547802093572a2c01049a1952600824ceca6b004126665318020932f2a0c010499594fe00824c5ca67004126265378020930329ec010497d94be00824bcca5d0041021e0438020810b02140104045808a0082021c043004100fe01f8020806b00d40104953943a0082044c08900410106020802080bf254c02f400d92a60032485c953121501f64d0807c915726844554965934225f2471c9a111c5231e4e988c6915b274c45648a993a622a2498c9d3126123ee4f688fa914f27b4453490793da241a472c9ed11c9237e4f688de917f27b445f48f793fe23da4b1c9ff12f124864ff8920920b27fc48248dd93fe23722b3c9fd0acd247e4fe891e921b27f448648ff93ea23fa4b0ca0513c513fe50284fe82ef28140bb494d940a26624a3ca05128d24de5088996855f2584157419f92c2067a46ac96111a924d64b0894c91f326ac47c48f3935623ca469c9ab11a502c64d580b0925326ac4ce49279356265222ec9dd08b923d64ee88f483af27740eb481393d6204a480c9e9102523fe4f2881291fb279c40945679312159a47dc98b0acd13fe4c084fe88bb258c22e48f992ca1172191c937064523de49a8322855f24a415748f5924e0aba0ebc90103ad067e47f819e91e723f40cf48d991f6067a0bbc8f302ed235647c817691a723dc0bb48cb91ea05da058c8d9016101f646a807c918f234c03e405f9196017a462c8c500bd22b6463805e801b22b400648ab91560032454c8a90019229e453800c9e9b1c4c55d8a4d0e161c5c5778213091a1b6c40d86a3150e1a9401080e30b3e20741b0818b0dbe0b0c289807097db1c345f64ceb8d1e33aa7a3c835104137fe05f8dfe90ab15e442a4dc78af2371a5b7c82316dd3b0e3478ec29a4b02846924c858d2e3212783c3a5186d3b3e0228ece9daf1c9c76b4edf865e3b7a6fbc3a51e0d31a61938c689b9f1c446fb4d2f9122373a5efc6a91a5d2f6e0228bde860b026418240d7804e035a0ffc02903fd0806014820081ff00e407f40fd807203f2114c03b045108ae01d822a893300f424c447f805611fa23ec02b08f92efe41a8bbe80931aa45ed4025804a01222a4c09b0a912f1640c8bc49e230acc7884db181423d1a695c7331b6100ce0198d2a895f01142574bb5907a2ed22a8c0a30aa103b601780ec81df00bc07740f1805e03c2187c0a1061d0c4e0508312862b028418a41c5813e0712026c03f00992f9614d8be497a301145e8411180820442079c02f01e50c460508310843f00c410f41c3813e070a120c043048112460198490843b00c410e42198062086210dc0310435085e01882169d47140c7514ebd9d7e3af220ac03308293d2e39f882e9e9308141078290913f0034100889f13fa240a7a3c2b106213d161968ee29e8707041c084449e83062c31f8f3f80de106279ec4ad0e113cee72088709e73200c298880a9e6f14ec3eb49cb93ba272a79ac04b02553cce69186d909161e72798c343127b27d449e4f238caa2c7a4e3c75d13e2233e50289c691873c9c3dd807d119e27fc4618f230eee1dd402f4f2f890611c2796c48b0dbd280e50189f09e5706b41eb48cd919a01f2794c2b705213c9e3118f2587fe2122791c847108a0ffc1fe862100bd3c8632888729e3f03441ff83449e3b05cc1a248c980be268446449db8c1a2c7a4d3c9db13ba269a451c8a300193c6e3068e3698cb31944124f1996463c5e3da8b2a9e2b017c23e88c512d727b44b54f138f56362a4b4c9ff12d13c460ed821c9e1f0b941484f0d85660a42785c1e303c20f52784cd8b1c821f8a783c04b02513c1630688449e0733e44234a03940a280c4234f0185660f5277fc7a111193bf640b85b29df7191c6374ef989061b5a6d5c3351b553bde24e85b09deb198c44646838fc21a0c4224ef38ae2208271fc7791dd926de71f89b69de322343d08cb29ddf157458f4eed8fc6211c775cc4913ad3ba624586d69dcf28544374ccf8eca1faa3ccc78d199d1e5e3cb806f0f3137fe0608dfe92df27f44b74ee58d761b04349847c9dc708dc1b949bb93ea26ec3734ee18e3636e276fc23d06f53b76036806b0f353b6e2b5862b10ca34dc76cc5fb058605f45e380709daf1a8476ac4a30e093b4e0d781b317cd3b4632f88729b431aa46d04c11901e30444384c8b991626ea767c42f17a13b36174829084d318d4319807084cf09a413384ca9d9701b403784109a2b0e740848d15025212e4764882c9a2b06040e181a7034a34542d94ec98b6a16dc40f837506ee22046624ec7836610ea762c89310513b0e3878825183a1baa760c35f06b6061c0774ebf907620fc58d4ebd968a20f45874ebb9126321a4f1c9e310253ae610386d8993b010c64e4db7886236da75bc7cb0866221a75ac02f00661672759c7370dbd3ac621c88889d5f15a42cd4ea583f63a946fb4ead95160242755c1af0b7111b62ff860108da1382754cca904ad3a9e26a84d105062e9a466c9fd11993a9661583429d4711842704ceb8dca33ac35c4ea1805e061c6474e9f805e00cc2cf4e9d913a221274dc1e7157e3a662e088b29bb70c641a14dc3911e39ea0f3ce571b862aec45981e71bb6168c74bc74313c1370e0f38ab70f46370a724c3030fd5370e30388b303ce2adc5618ddb0b463a5c73e8ab30d1e))) (q (q (ReplayFast.packedGroup 6 0x40445ab8717104a27c449d848d0b3a03141f08344a0231a84393901294432884412500798b22a3c8038b0715e62d7c1c3901116aa1c5c3f650118d421c9c80c8a151902209438f8b5b1d0a30246879010a00f401c5708b05203e2c0438b87b50d2e21bc50a85cd1bc62b2c37290218926387280fc5690e4e1734565901d891a3024252859d0232131a803d0070ad23ad42468c050b2e09a43ca86d70dbe205415f8862a01b09146bf5007a00e31bc50a8de30e1615a43da86970dca124c2468bf715061674804c10d021203b2803d007084221cc50a8a1b127a320445b90090d4240346a781ed16f140361f08af1201a0dfc3c48ddb03da1b62804c3e116a62bb480483832037353c1278442a0331a8443790178f42328a80ac6a120273a146048ca30a7a40460d88674a01f1b6c36b82c1042d40365788fe516b1402e1818442a00f1c2c8038a1519021c9c804cb5315da0e1c41250078e4e1ce47fa500582120dd2801c3e9200307dc1a14fff84b609640e4822a9ffb0f847fdc30313e93fe62b28563027a2e427fbc97711813fd64378cd51f0f1ed45a84a8f9f0e2a3c62c8b669fe72ce42dd8b2a9fe325244cd8fef9a7a0eea7f6c5bb15f13fae0c58638951f3e1c62c8a8e9fd332b47a18fe7916e286a7f2c30306fe110a7f1ca151426286c49e8947116e3f861a283bd1e8611140b180a703223f7e0a180d711be23ba48cc6970f6a24627eec6a10e4a1c02547cf87151e2d7c7ecc5c1166d2a3e52f8a8f1faf2d847dbc5c116712a3e7c88a8f166a2b9c1c38fb7142a3204412870b0e3e1c5c2468b331fb22cc27dbc86f19aa1ed45998fb716612a3e7c88fd70b822afc528868d0d2e2d4c531848d0e4e348c36b879305822a3c13480e70b413f6e2b6848708e13f5e18c8fd712c215742e08b409faf284c2e08fd69fb31e2435086d69faf21bc66a87b516b22d4c7dbc7890e463eb63508cbc9f0f3e447d68aff169e3e1c5a58f95143622dc21083e11e8628744164f8795d63e647c34fad9f6e3e447d68b3516722b9c51d8aa914ea2bec1c3871d1f0e07ec18c89f113de324449d8c21068621cc43783eb07d210a421386910f761aec5c7877111493eb652f8f9106321a447d68b45147e29e45568ae9168207ec1c3871d1f0e27c44f78c911276308435d834310e621bc3dd87710ee60fac7eac429084e2e9a7d6c3190aba37544f78fad16c23e1c57a4fcd903a0dd27d6c3190aba3eb27c3c3871f0d3ede7c88fb71f9a2d145748c6b15f93f367e685c31f753f362ae83191f9a0c6463589ff127237543478de116ad3ec60fc83e305fa09fc7d84fd390de33543da8b031fa31cac5804fcf827e2e827e6caf50d223eb64b08fac9f97237c4624fc996163f1e2dd8b0c9f8b2cbc3218b3a955f2abc00c8015002e25f27d3cfa713e13f0e5908fc18b762cba7dfc697168d3ef623f800d12d93eee512882c9f730c644b04fb796722b9c6358afa9f6b24dc5e98d3d0eb93ece7ce81409f631dcc47a4faf8e221dcc4f44fad94263e527d5c32f04813ea64b08a129f4f1a444b04fa58d2e25827d1c8a712f53e864b0868f16613e7e57e864315f531ae2108c6b13fd3e764768b8e9f370e341c18ae09f3327bc7cbcc211f2b108443949ff87c227fa7c8cf911f27191c3268b2c9f232ce43218b449f1f18345a04f8d8cd619b400c4f8b8a5e14e42644f899eda11ac2da4f87904a2da438e85c115cd3e162a38545174d3e0e5998b310f461d726aecd5d15913e060d6815c9eff18345a24f7d969e1c7457a4f7b8f3201c47bcc48f0db93dde17482ed03d53dd611d87089ee735945a54f718e5a1c027b7c085011219c27b6c045008216d27b5c1c10d153da629c84ae9aff1a5c6bf4f5f9ebe3d9e3b78b4e9ecb2d745ab8f638f461d6a7b0c1ad02b53d7e7aa8b4e9ebb1a443b786b89eb72d3c7acc3e71ac93d5e4c58f558d221ae27a9c7690ede2d227a8c08b0ced19ce19488208cdf19cc046866e9e9f022404286769e2306c40884ea58902130a531ca7314c5371e35387009b631c6c38f8b4a9a0b0ca441081df06b532e61ae836306520862634c4bf02552a4e2b5859b0b2e03ac751815b0c052a3e5288abf00e12a2e2e68ad494ef183459d49eb93d629dc4224a87950618f42cb4a838b3a06242cb4a7f865615bc4104a7b821a0dd253bc84707da183457e4a738b8217345684a6f81d20492535c5c113b9284600d832b1421299e72c88450ef22bfa531cb350b862b6a52fcafb0b822c1252ec3ed0ef2288c52accbb108d2906036815a946b0114021870893db076c4f64a318e3e2092512c39d1595288e0fd8bee943f1c345764a1d873a2b52508c0e3140b0d7c1ae82bf043127ae4f5884493ff0c641bf81fb068527f641785690212345468249f583820e2c22549ed8566085a4f5c60d161d27a60fc8be8934f1a2c4d387ea93cf1c4475249e5907e371a4f1c70d19710086526802093bb28f44f149d3947227724d5ca5513a5268652889aa933b29644d04999946226724cbca29133126565248996931729144ca4989945a262a4c0ca35131125f6520898092f320e46344953944a25f216eca2312f100fe016803e806b287c01a40238046254a018c0311e21024616e8db0809b00b40264025812a00dc01240198032024200bc0170121005600a80908043) (ReplayFast.packedGroup 6 0x1a8439186d896cb2094385871d0e2e17042e68b4d16aa2cdc80e8adc82c70e1c5608a8d165210847f08cad10e221cc59b85290c8219440b188250e2e3a145aa4a59875220dc5b28a59158e2cac2b5862b10ca218476c82c3207610425b2cb651d3e2c9a7f1c77b0a8e1f8276dc6910ee21d7274fcae5070e29c45528fe30ca2193c3268b1d1af2058e4f889fb1276251c45b831908420f840b14b65a08a0dfc41b862b10ca2184161856b1d3e0ea48238f950c823b6c69b85fb00ca020c5b2904b9d46167a4a1c1fb0e3a250c6ed504983f61b02823c5cf1fc1411641b862b10ca0f7c2b5831915e2411450a8f9b20854116315856b1d3e2a6c76c86411f29410e49e9041868a40f6062859a9473075c2e78a3915e62d8c1bf88291fc240f45a687370e4a2d6c5aa903f8f5639ba81ec82d084227fc1f0893b12ae3d0c81bc39d15b93f8650d88b71426251c50a893d063210841f08fe094730ea451c8ac7206a2caa51cc8370632173c81b8aa714722b945528a711fc61904328864f0c9a2c742b88ed9138a33f481e8b210f2a10841f09041207e21c44ac8957127a251c1a283bd0776029c0b28c7585aa31d2820c3e1063228545098a1b127a251c45b8163868a0ef42218f43088a029c0b182f901ae237c468503d954e28e47f186410c9a2c742b88ed90c6220dc81e895913b240fc3b28c8f164a1e94770503f90c60f7c21084430606321c5924ed9906e21944308ed90bfd40f649e89fe9fc70c642e7842107c20dfc7f188729fbf029c7ef5037875240dc81a503b82fa061c301859f207314d47515037906e18ac432886105860ea40308410a06b20dc315886510c20b0c2b58e9f1db60bd40c38071178e180c05a8f6085eb15ac315859a83af075c17a8af9206a171c582503595f23eee2e48fba9f4f3e9c4125033926a286a7beca151f290bd60eb82f516563df4818c5c716c13df65958cdb8b922a3e67a8ade85eb075c5478cdb05ea3df432390038b8e2c7a7e9c61f0c3622927ccc31920053df62e38f7c8b0f0d1c40685870d793df666d838716523e646bcc8250e161c7438b871f0b9a2c845918b25159e1a8425287890e0a1b5c36c848303b2274c2ba83311a76208217ac2f51f2a191c58f8b411fa635e43238f7d03f60c641c280d3068e24e46ea868f205f378459e4d798c8e190418c85531af23df667a8ad29af307ec1c280d3068e24fc5db8de1190e16c459e8b3f0926278a17aca13129a285418c8d79164e293c5448abd1682155c304864711fe17842ef8137055f04fc09e845b1426253450d8d3d0d3e134426a8751114622844608b8f07d207dc17a82ae9af335e43238b1f1efa3f4e62c8b3a9fa315642ad88a09efb0c6434881fb142a284c4b0893d1bce20a4416870b06fa1af42c383469af331ac50d88b7142a378c49e842107c20dfc7a184431bb6093c18182451afe35e270cc5570c1234f26bcc829105a2874392873716a1336e574864715ca18242ab8a6514562a6418c8f950acf285450988ff128e253480c869f1a7a17842ef8137027e04f426884d5114e231446883e9084e0eea0ebc1d7151e3df42b38aff15fa191c57085690d22336c582871d1af220941c88acb021216d4604849316021ed474a8d8e9af31c743488a9d14d228bc2be89f113de3244610887310de10a421387bb11a225ac6bc800b03e21aec35e877108f935e64a68e1910220c841db8d79114d386680c89611abb1594453499388420e344c94cdb8c8e20b44148d5d10521c2c66d8c87160535763238fd30842286c45b8a151bc61c2c1be8a25038211241818245160635fc7e845679efa075c547856715d62a6c5748d5d0e1620a4578870f15da3a14604901303621a9c3548675205e26226aec6471c322bc44168d5d1bc22bb26aec37d0d22299451583190ad21ed448c886f0aca158c50a8a131436378c81288b71afe07d4451890f06fa08a41ce82cb07c2357270cc6910ad2386457685cd159238ee0848c089c33191c3da886f142a17346f18e191591159e7be81d7151e0c642b485671c7619043238b3b16821a440fd88290b6220b4385849306fa40944dc8d8f1d0a2cf271dc56718d638ea816cab515022e9a7fec8a112ce11f271dcb4b1f2a20a44168a1b116e1d0c5a48ffd1439159e18c857d0b460e1c71d8647167628fc556869103f61c7441289f1192224ec4b086bb0d7a0d0c1a380ab0ee21dcc22983eb0ace230271dd02d0e161c7438b8e3b168e3a14604901303621a9c3548675131640be7c58103009940b61c38f9910493df60eb8a8f1efa2d12814c74316b93df65848af5169e3df48148b60a05727d41ce8adea05320b41be88290e160c640fd85690d2240944eb87430e622d745ab8767204f1e8c7705025992224ec35e8e0b068d3df618c8b4f15ea07ec5628a570afa3df41c3882513e2324449d834307d60fa434890190d761af43b88f14a04715a4803c1090b65075e803864118b22a3c0eb864715d22bf45a083871d0a2cf438b901f8f6a1a5c41289f7176e296a0ebd0070c8231645478b6114ae2a445628af5168a2c241c386450c923a145ab8717104a27c40eb89f6a0331a742b1896083af2edc18c869712c215942b190110dce1ee446888a7050a07bc0eb5011844a088c5c8500798b22a3c2b4900716c22bd458483870632)) (q (ReplayFast.packedGroup 6 0xeec656887110e6029c328814311de237c06b87b50eb223fc47d800520da2ac46018ab4a0870c641f68e590c0e424c43990431429411618c83ed2089303e2e7831907da303c5038a01127a25146108c0b068a0ef41dd8cad10e221cc0538651028623bc46f80d70eb223fc47d800520da173455e4c0f86320fb472c88470c0e18846079075212621cc50a8a13127a251c605834514460ef445680c5014e238406b85cd20f5424e33c8e58a11f0dfc84750459e4e281c500893d128a4112847ca71154a28dc2e783191fc232b4439908f20da3c7e7938cbb1e3d41b6327865106320fb48368a07140224f44a28c21068a0ef41dd88712123032463a506d8c9e194418c83ed1cb2211c3108c0f114a2e3c3de8871142a284c49e894720da0ef2607c319181d3f2e7e580d6a11f173c83f8641211b3f84439508b86320fb44f889ef189224ec4a38c211cb23c9c1de88730c42194483650898c8219348118ae6a10f2e2c423508582120dd45fb8379065e0cc42cb845f0085420e320864d20462cd2840c7bb119941fe5678a39163941f624686dea0f72c9c5a5856b20f312342ce50778212049a83ac3ed157a2a944a1856b16da2ac2839cddb1f3241c60f78ba0a0df121c2cb506d86323e641a288ad014e23c40a1458180d2160457a906b86fe187472c8a07127a0c641f685c7068a2d840698a8ea0d316ec59c458180d210842c050678632281c50088ff128a1d641dd483186320fb446388cd11e220c472c88470c4a189c4608c0f9f320a84607893890630c645038a01127a25147dd83bc8b03173c18c83ed0c3a39645038a01127a251461083bd077621c44398cad05aa1904328864f20c6160454c8a6515ce231c2b888f10b623eec252837d15da20c43d5874315dd160650383ed06fe24f418c83450b021d6447f506581aa0d22831c641149315f45b385c70b9229227ddc3191f3a0d14067814283af2edc47e40698752075c0348a9f160e3eec81a8af89f77171c7dd8b04a0c32c0c3d58b00a0bf20dc43288630f2a271282ec6a10db1416e3968ca2a0b31a5434988a282c71d9473440698632058c0348af316c6416456e8385084224c207fc5590ab6228a056c0ad01fd41662e38cf516bd41563208a3880d3058c03481d690db22fc111802504ad01a6034886c92630f844984cdb8aaa2ce2436c5c719b62d82034c06910da41547cd8af0a0af042463d505586fe21b2829c571209e08f42dc8661208d41463da8b52a09f08f425690469efb1e945ac4e2b812a026412d4d4d859e0b641294cfd99022522436c06910da190418c842107c224c42be8a4d96ce171c524c571200e2b6a51cc571200d21b62e78f950c37285449e8f9d0632302c50d88b71426251c21083e1099e0ef41dd8ddb068a072c06785c702862a2403dccfd11dd01a603d837f00d113fe54b8e2b155501a603d8a3900d220dc1d48a4d09fe1904326886d1efa35344ac861b10ca0f7c522c67f0889186e522876506320ea4317863107c2279c30d8c8f192e29227bec3a9106e1e84431886107be3b2c3188ddb082224ec15d89571efa186e7a184430606186a7bec743100513fe03d80691a9a3df2034c06903f620dc1d48f950c8219345268a4509fd2936030806303ce10444324a45948a29343ca8789138a3b642b887a5166529365228b2f0ae23b643188c8f145913fe41b83a910c621847658631082220dc43182bb10c218c41ef886d0c9a19040fd87a10752413c49d89571e86110c27f8303149a186a827c83710c60aec430863107be07ec3d0831907520d1406984ff149a1e9430dcad90c362cca526c737100513fe597861b15a901a6034842909fd291652287890f4a2932516c7a5169101a62e78a2d0c9e01a251cca391cde28546a6c93d1a9928e6737807b209e193c32880698842285449e8f9d03f6173c0348a1b116e0f842228443012e0c0c51c8a7d0f122a12034ca15127a3e74509894703f620dc18c85cf0752218c43083df03ce18c41a283bd0822033c0a1806911da286c45b8a151bc607b42228443012e0c0c17c8245049e2e3c6bf8a7d15022a14350872517c1413e4378a1b116e413c21484cea09f173c03d886f145b28545098947143622dc5164cfd87d2229a516c93d1f3a0c64605842107c231ac7a184431bb60d141de830303de033c0a188ef07d2229c5308a7d150a0e7439b882a87d3156434e88fe80f733f454d8a2d07d219043268ae70ae23b64318862f06320ea403d886d07c2186c564893181a63d0c64983448c3715c441b85b30b62041c081815b0c0a14cc23384e080f72a6c51683e90c82193457385711db2271414c865114ca28ac54c85cf084201ec43843e9884221cc67e8a1b116e284c4a38a15127a0f842108a6514562a642e78ddb099e0fa403d44ff943622dc267c3e1037611121f4c3e906320a7421083ba80f7285449e8f9d143622dc5098947063210841f08a3908860ef41dd8ddb068a01ec05381cb028623bc4788907114e24c4456820108f20c1430d84cf0ef6151c27f504d8aaa23fa7cec31907d6296606a83449473286c45b8a13128e285449e831908420f841de83bb068a110c053814305923e720b1c1d7147229640b18b62a08f006400a8042a08b0d140b283bca0771d74278876282c72d7c57985cf02c54076246859e9d3f) (ReplayFast.packedGroup 6 0x435484850c38a5a1542848c385112a108418c887310e231dc323865114f22ab459f83e12036430c3d98959118e24f44788a4d068a03240a14a8f8afa173c2108a8f21a621cc6568641166e432c439865118ee21c45608a8d0b9e0c641c283e12036430c4ac8957127a251c526834521220eea547c42100d2173c2be83a921a62a3a864cf610c052a3e31588370ad621cc65686410bf634dc2cd8597215e039c06e8461073a43240ad89dd035606a454750dda15e3aba855c6410c9a42aa865d02315b942ae51c8b36989f2f9c73988e3821a15ac7578597215e03b422f85fd00da313a157d0cb0bf501a600280691086225a127c7b515d901a6034824f11c62bc41bf82ae8c37155c48c42af849e01a44718b27157a2a245278af11426253450a893d06323e7430d90ab1682155c30489610bbe0abc2f0461b80d2093c4718b270b9e186a85ec5551231238e471900d8b8e2ca2471ca151902238c84d4d798af20cc441048e3870e171c6bc8b66849f0ea412786410c8e238c5af90bd1681093e03488e315e22d7c86e8b5306fe286c45b8a151bc624f421083e10886376c127900ca1bb2bc450a893d21b20f841bf8c6b1bb62d2c0f690db8e461a843c486d8a1b3226c00250cf8c1e433a86bc6911695435650d88b7203710845b2c3e11e85238e0348b650b9a15f4002901b15d2238c3ed889aa1a314e433a48e3943622dc5098947142a24f418c8f9b08420f846a783bd0776110c1a282a3026e04fc164830501ae238c499501b80d228546408a1b116e24f41c38825070e10841f0901a96cb01a450a8c810ad643445798b5f070e2d92868c06921a215f42e78af121a70dfc7f050d1875217348688ac90b822b9c864c62b0ad6166c06e80e70b2e20dc8649022a1a3173c2be83871fc1433e09b85e080d301a47ca40fd81fa16aa856c6a1215943363da8b54a19706b430150c98cc23d84863cea30c0543168038ad6a17f08e41b950af82f602d4076406980d242bc85f8b5ea1870c641f08f43077a43064a38956a17f19043238b41075242f2857c5cd0c9a190403490af0c8e19041d490b3217b15ac41b862b0b2e42ee2cd8d370bf642e60bd80b502b642d62308503216942de8118aa8a16b02342704f1d86323c72859cf912163408c56950af95ba408c59b50ad8e4e328a034c0691f2a42ae32390a9963e171c5a050a38cf23e5278ec3eb1e39427627e88a492631e94592406980d224c4578909b8b8e2b92498c9310b9a2c9a526c31907d6354a498c3850ea310841d8c319126101a67ca86410c9a41fc3208a4c800b01a40028b0907622bf4306909b21390ec6002806916121d441d890a31435429e1f7884705420eea851c8b719ea428c5654c038852109c5c743b1800a01a458483b115f21d442b590a71f2a181c320864d18062bea853ccf51596317c50688b7214542963c289e8a14720b41be909f8842365a3a8c00500d22c241d88af90ea2284c6248c5f0c0e427a850c5cd1595427e58290a10ad62b844c9871d213d42863268afb0c8217348118aca8ea300145828069161217343a8509f96da2bfa3a8cacb07622be43a88f94951f0cbc1ba49eb8e161c7438b8aff1f5a2c023a8c6410c9a408c57d43b1875218745478afd0c8e155c84e8a15142631244a689eb109217842ef83b10ea223fa84ecd9d15f9415684d8d9c951f2b84547838b1596187421090552137284c6248c5ea0ab32b4439905515f542662b89056951f10845478a01141a308445b8cad10e62bec3208a391596365e1f38d96a1172a7c00a8019002e2662547c61d18bd20c63b78afe800b01a40028831151d41ae412870b0e2e40545ab4a8f95ea2a3c57a906b1efe396450688b7140e24f41f68a23169e422c5b08cf515be27d41818c9916b9422e59590830ad23eda418c00500d220c48455097989239627cbcf97140120c61bf883093b718744ed4831800a01a4418908b95d210847045015891a348a418c00500d220c42108e09147e2ab48459015168238245568a79147e4114418831907da0ea467a8ad320da21cc50a8a131892251c4f590430776154c3a988fea02b0fb44a18825167617043858717165a405459e50958ad21672820c185025520c618c83ed0842382451f8a79155a2c7c30e8e591402251461083bb10e221cc63b82d50ca220c2704c60d0c8e396467c88728b032c8c3d58b24800b001457a8581151f0e1c1c28a8f16c116062c08005165615ac57a831900d20fb47048a07127a0d145118b4f018a41e45954e0996562bd42b5908316c20fb472c9041127e2ebc7048b2a8c9706743258b8e9c13181c2cb847316da37845a78e0916ad424e34787110d79410630383192081420e595831907da250c5a7908307da250c5a78b2b1cb2181c5b6508f8ea62582844c8ed0285420e503893d181f0d140629078800b16042e7806908420014607837d1f3620b4578507b802e262283ad0891591303e5158a9906320fb48228c0f10e62854509893d1892251c6ed8e5907760a740e5862118eb23144838d650401303e8228a6515320c641f686510c9e424c5038a01127a25146108345077a0eec43880a718e9300e4148597096639ca002c37f000923ee00b89a08eb3420c56d4005a11e15ac2e7831907da41146079043140e280449e89451842302c1a28a23077a)))) (q (q (q (ReplayFast.packedGroup 6 0x23cc0dd844707ca23047e888a1064223fa479c545044a3e1480883e5026604e619083bc81f72a745348a9f145e0ea42be89fd08fa2bec4b388cd114206ec09c80fb11e53f862108873143622dc5708303089206ec22183e307ca3eb450b8e79142a332454e8a69145e1e9481587e90a8e3e1445288bd004a09641128fe0a0571c547f0cb011fbf28947484fad8716070422449eb81962c1458389eb1eff171c57c4e2d8d36088c37342ff85fe347e3b687e293d7032c5828ae113d62bfc38e80cb16122b847cd842113262094320864d13de2bec6108e8510e2342e3da8b0093d7032c5848ae1000a2c14685862b10b22bf44f586471325342e24682d514bd192e3938fac819701a457a80cb06fe192a511ce2d0d15192e57a864b169e288c61a8a0d1eb5192e3258c35141a39643038f7f0c3a2cac4d3c56b16d9192e57a864b16c20fb418c89a707da0c641a280c517de07b457a864b16c2303e39e848d1a3e1b6a325c3ed070e250c2e38b4f1656192c72c8a07127a32045f781ed20d5192e1c385c716563dfc2b59082819701a457a8ac51522295c0028b63181e22545ae83e106fe0c0c0658d0b169e07ec4ff871b127e24ec73c8c5d12ae096c12989f5089640ac221804705ae2b7c0da81bf0d0237743f58b390ef61df4452864a9a172bd444a8b5d06060f847f080cb15ea0dfc1f08319068a031468589a7934e2caa685d0e720f1032e57a889516ba0c0c1bf83e1158a295c0658b4f03f627fc38d893f127639e462e895704b627d422581bf0d121fac012877b0efa22fc46240cb95ea22545ae830307c23f840658b2b15ea0f8418c89a7a1d2257656f845b873a33ca065caf5112a2d7418183e11fc22bd444a8b5d06060dfc1f08ac51522295c18c83451bb603140f782f5168a342c3038859134e255c4aa895d128e25344d4845b037e04dc06590cf0d160ef42b18545083a107c5c8445b86fe0f8418c83450afa2b145488a5720ce116a4d3cfdf15e9116e1bf83e11bb607bc0f68319068a0c0c49b8dd50bc2177c346813f08b61b6483988a90e16151c27888e1134e41b60e080d6a0cf03142a990789fc324ec4ab8fdfa05633ca607c06916c2303c7dbc5c716553c7e2a384fb0fc13b2634e88a6981f01a457a8b61070e2d8c86c83e112862d3c3c48ec913e224ec6078fb69d93209438587171f5a2d5a607c56915ea2d841c383e112862d3c18c8c0e9c13123416a48e381ce0bd216ac5690b2d066e2b5862b16d901ee49e834480d301ec0cd806915ca187472c8a01184210847048873195a2ba43208ec880d3066c03d80690842382457482d515de3c7c4398cad0c822b9c83a8e7302260e046cb88e312ae181c84b4f1f8afa0fb45098fe118920df441787371aca2baa16ace7f07da284c6248ce2833701ec1f683191fbe10847048f1f20ce187472c8a01128a30841de8873195a31dc438819b0c820b52833cf1f1c120dfc7f08873195a190483f4f1f87da0c6483683851c123c7c84642d5a1ca434c18c8a01128a0eec16a83bd140e24f486588c7171e23c4833855b01fe050c0f79064a1d71cf436c506d8c3a43a4822ccbb1cb13c7e1c2904506323c7c7048a3714e241b2874c3851a7d439653c8a61147229d2869caad152a28e4554507fa0fe2c7a822c5c91549410e423861d0ed22c927efc07b07da0c642be90d30c8e194421090e721ca0dfc8229043140e280449e8945068a3f7c1de50e5870a439482150e78ad215ac7c850e5870a438650688b71b2d437e3a1882ea1a715f42108e0921a621ca86ac2ff0f021f8a865c02700520d22859c70b105d238e4718be6a157183472c4fef87da338a70cc09b1f0901ee034800500f62bcc2108fef15ca386432086470c9a2ba4764cae7076228e456443b187020ec270cc3e1084222545778a6514562a6418c88731426251c4a683bb1d9238645744ec9884221cc50d88b720362b241d485bb1d922b9a84cc127025206040e14ec9873a042484c8cf31d922bb45758493141d3fbe03d8af307523fbc32086470c9a2ba4573856b106e18ac5f385ff0b3606a405d90af01ce056a7f7c07b00d22bcc2108319075221cc5098a1b116e406c5648fef15d22a6c1ce8e9119e627f45768aeb15ce1a3c2ae89609fdf0c641f084211426251c1de812d0ad620dc3158a8f8c0617fc81c859680f701a40028a8f00f62ca444c842106fe0ec456e8fef0c8e42ac5a14fef86fe10841d88add18d62d3439b8e81873a20ba2b3c731194501ee44a807b0ace10841f0837f0606110c74089548acf0c645928b3f150a292c55c90cb0c8e155c30485668ea3284c4a3894d1fdd01ee2e78751216628545098a1b128e22dc871807a9f7725c424c407b927a0c645928a85149610841f0837f099e0d146ed83bd014e07bc03d8fbaa167424456c842110e632b43208a3916651d461c2875121aa42462108e7e8ea31d445924a8f863215f45479091151a294c5a1864708420f841bf8873142a284c50d893d128e22dc6ed8345077a406c0f78137027e437a4d1c937134542462be8069000a225484890b3142a284c50d893d116e4384871c4211fcb0f847f250e1928e0c6459f8a85149610841f0837f088a0d146ed83bd037e029c0f790df81ae236c80c88a0a167424421088730c82191c85950cb9b3a2cfa848c00500d2) (ReplayFast.packedGroup 6 0x384e0c48e130c7145b6007916ca3fb1c2c3828994a3f720641ae51f982fe05728fbc37d06f145b63d087ab146a26528b5c35d06c20e8410c4eb594d62e7e40f8f6c8cbf197c212887694530fdc427447b88f611e45cf49e997d227a45144a51844a35343734a3d83f228a60f88ba0805b07d418d83468027043c1ba401187361d14419400f80260044007802d22da00b40098011001e17242dd8a2913ba0e748b5402d8026004400789d3002600440078eb514d628f40168a50a08b41145f7402d8b8628a41ce802ca3eb224444351f38f0a0fe442351f1835204428f7c1a902b947b632a8cd4a3d71c6c89751e98e5e32ba8f3c3f303fa0d2a8f2c13d083e067a8f1c4a10b7147864f791dd984247728efc3e10632279a8eec42117f9476e087837aa3b30ffc068834aa3af197466551d581f600828e9c4930a8213128e8c4931d85473e2188d86a39b10945d340678caa21ca017c83511222222016c067005e00b40d151cb8326065443951c98a6e13828e3c2e10621471644687f31111470e1758240a3831e8c8de51bf85da09028dec30307ee3bb28ddc847237331244ab51b784420dea8dac7a30fc546ce3a086dea35f0b5c8d751b183a607241a151af8596110a8d6c40706c146ae3098848a353225464b500187e640028d3c43307a946961f983430546110a8d1c61d1a8146863978702a33f149c37248b19162255a8cec3f7088541c614883da83ef07dc8384a5987ea29628cdc83910cd1abe3578824a3331ccc417519787ee034c30e9192a32b0ba41ee5193868a24f45038d40a2cb1cc48b251918f4a2f728c7c4f9108927ae1fe89eaa31b15ac2cf518b8c8e21cc2f0841b025a0f5a75ac5691d6918963128844a31314948c3c45109b1461640b8884a307187471b508d8e3642328b0c08b22c146065db89f7170545fe412917d9baa27ba8bdc37d04e1133e20f84cea2f310a4790416d889205b422151778f62193c437517583fa0fcc1a151678842459a8b9c7c320b545c62c68346a2df1c740fd8da79b4e20928b6c5c7134145ae017802d20ed45968b28020a2d3187472c4a5594aa0d128b3c32d1301459607d8994a2c707ec38d8303224e256422141a38256049c0d181c2a187131c86184caa2c302343ea515f88f611e45d0515d9baa28028adc5350c05456619389809cd307f4734515787464556074835ca2a701b4035879ea2a31d0c265514f88d214b4257514d892a125c5c8514b881a103c0384beb90c62184206840f17d5341e43188610db2062c68351498812102c13480710a2221828a3d0350c562194430840908161444038514591fe450e5038846a283117c257513f8aba23fa89ec3d7056a0f7289dca07173144e63f08c1b104944de16881d1050d44d66ec83db05ce3ca2899c2130db144c6181871f0fd144be1fb837f03f6449a880c68d1036440435c512d8e361a443d286b922573b84894cc9113ad4236348908d1cd906f61fd81bd0895449e6f3893d224b1aec891c80f0685448643a8e419c823b8288fc397072a298a88ec83d08620f5288dc4ed08f9446684686b8a22f1a5418d88fe973f07d45cf511588720442741c2211d052fb61fe8785108d25d634a831b12c103ee3bc868f0e1a1eac07d886f12ea1b945f68de313b219ec3f049758f5603ec437870d0d1e1de4293897513b2275c6f38c490d722114227911512e2169c24c511589f225a42c4847ca2270e5c1b949b7807a444a4bac7ab01f621bc293803d10e226dc0ce870d0d1e1de484187e1115e25d488a86b9175e282433d8844a22b149c227864d093103ee3d5870d0d1e1de450a8a13142e379c6f18c491cf22fa435c8c15196203ec422884721060aa40e484f902ea23244848b9703fd444e452910e936f1eac386877905ae0b3465889b70fc5444633587cd1119443e293819d171d0326064910d863a0d12631c59b0b3a062c631510b8096131a5d2c6971749442638e8824a20f122416a5105802e006402051038cb2332a4a1c387128544062398596a1ff30ac8494e67891e399a87ec65910dd43ee2ab85e0a1f302cc07650f79d0a2cda87ac9f110492ee65dc8344a1e71c6457541cf839e0802878c13711a543be3b48eeca1db1de43f04fd58c2e18647ea50e5926a283286cc13f026e035a869cc81104934fe1c08d3ea1970b0c20850bf8e3639b2859cd61212f331c66a508d975e23f2841c09b01321fa2213c42720ff1ecc4384c578f26315a83ace2b03f62ac2736c1fb1cd9419618c83eb20c941ae23d877b2091419e3b386b8a0230f8480540cb93fe2cea002c0cb1612001483386410c8e193457e8afb0ae2108480888710b621294685506788424044439502b8e5620ba808ca131892317c3068afd0c3a2be42b5860707ce2db46b28afe9fc3091c2214f858c421dfc4224d818c460fc44244a0f865e42fa4fec3ef13d71e0442340fb99621de46c08be8800b032c5848ae1000a2c1c4f588951606108407d86410c8e193457e8afb0ae20c0c2d88493094a2c043d58871142a286c6f188b713c63eb457f8a2519e503ee57080fb1fc123ce3038da881f70df4210830310e6286c45b8fad1596285c73c8a13128e28546f18de714322a745348a2f1d2233cc8598b0115fe1eac7168a0f0d1e3f8c6588ee10fd2091c112877d0a8a424c22780fb15f2)) (q (ReplayFast.packedGroup 6 0x2afa6c1c1e506e5352e05180a1100a21f44054d1b8c262112678c3df06952e8e0f3881b0146028404e808100fe018c0418d83154e166c0628e07157648e45598ba30d522f343988e9101c613241be908b043a1bf46a5827515361c6c73681fb19e12e8e91c8ab31c0e2aec55b870d1036079c6c18aa70b2e11cc6c48dd30ece1e8c5d18ac7111e2b0c7ae8baf192228244eb8b991dc22a7c6208a9a9747381c55d87a324722acc3b3870d03ce028c04e8ba319aa285450b8de31cf2372c77084931a3548e640d81e71b062db45534e079036079c6c18aa70b2e362405180a10102020c4498e0715661a8436286c9246d381e6c48893158e2254561881b03ce360c553859b0e8620bc1be9239179a1dbc703523980ca1ab43a18d891126225405180a10102018c041879f246f1f644024e0795862054040807f00c6018404180b501ba038c54b908b083207041fb8b971c0e48c68dc84449b07028c04e80650afa360c91e923122a22aea918d23900ca15f46c1923d156636240f380a3013a132c261870b104e1d24378849315362adc91d8ac7111e2b0c30e923113721e8c91b5231903a1a346488c490d76373c42781ed246148ee5d1923b176e285c66a523d88ca124291dc0a3013a132c26186f10926278c55b4ba39036020c03286410c9a2aac2d88ba308d6138291ccd830ece2aca5d1c81b102a2e8a6c1c6a11b12028c050809d0102020c6c18abb11261cdc3ec88050d92454291ac1590c05360e91a8ac30e7a20bc3508ab70f46028c04e861d1c6e281c2648de30926360c91bc68d0e2a1b9291acd890e7a20bc3508ab70d46079c40a868d01460274041888f158e0e6c54d87150606132c26486c9092612bc4338d8f0b460f7c4e088b713ea13fa918cd63153d36d63cd88609b1320a46da88290e7a20b46c48ab324622b0c414870b1bd21de434681fb0d7648ce5d78a09172d48c63ed882903ce2054031806510c21b0c3cd4d4b80c61aa43508337043a3a6c55988150d1a0f7c050809d00ca0fdc561886510ce1d943cd88950fee2afc1c1916f1a962a6a917c55d1f52019a191c8a9064548b6074859aa4571904637522989924504265522798923552912c407064e0f52911c7670eb548861bb91c306e9487e00e80eea43b43041dd521786be0d6c0c39216a4370c9c1ad840588061014038521986521a941af835b0db21b6c0c38511242f0b0c038507f859a41fa90ac84510921dfc1f888c0a42724a450c52118d4a1b72907c513031601c26aec5631ab948361939154a4171294604905b0e0e371c08186a90085482616f8804a40b10244314fb38bce177c0cc81691f65480e41c886510c2102c5f051fd90ca21a440b88190b3e1b541b0516d9bce24f489186bca2cf0a0c3b14a45948a19e44244a45941a22dc52242cf90e231dc8e582cf171d456e01580290d81289e5138a95119145663818701093e08f4022514f96fa2eec6b0514b8ad6456c69b5149817a3c428a3ca97002e006400a8996a20b207c1b98377035e0442842c4cb229e131a82fc18701d9350e4448f1106f534be6978d4297d70c045d3400f801e2faa829c00f228d413e0079148a08f003c8a54f89801e441262bc00f18ad341e0078d0698c7003c6314ed9801e3b627bdc00f20bd3dbe00790849edb003c8274f4f801e411a78ac00f20a53b060078f7a810f003c0434eb5801e3d3a042c00f0109010600780408113003c0444043801e010a720c00f1ed901160078044946b003c51a4e13801e3e22134c00f04d11e6600787989a6b003c7604c8f801e34d25f0c00f191d271600789c4973f003c5f04071801e01c242fc18b02fe0f623a8cc4912c2211479384530c42187478a4023801e2e7c4c5875100461d9440c881f008a00fc4a9859b0b2e14447208c8f0042217c4328e1309923ad4007881f1eda277440e8085008200fc4478749104e070c4ce8989025245b4326912122b203b2720c00f0046207c3a885970a222e7c2398f6d13ba166c4c587651032011401f80e701d6061c4cb899910ca384c26487f7004239044da88b70b8a26844478749133a262418191671f59390638586b920921a3c4c487351329384e007802301121fe42a84b9f8ea2207c5b6497d8caa21ba42fc2c3103e320c3cd47519d6a003c01188591032254c42f8d35004218ac020804517ee3dbc4be89dd0c8609a43ca898b0eca021c04488291bc21d244ca87d513121e8c6e1899d1c823352011c351004627721a8c00f173d008e00783510c6a021431981c30112008c2a8862b0082011401f8e130246170c4cb4351903221844338751111e003c4ce881f010a01044a9859b0b2e061c1a8848900e2070c4cc80ed081237dc03489808ea32064433802300422684007881f103a010c022859b06a21d444cc893b070627c45c191fd10491d461ef8317018a0d444cc82dd87060d12011c8190046480c430403582fa056a011c00f12a62064902800f011218ac4be895304d2181c18b881f010a0104022803505ba008c1ef8409130248244ce86750c8e10842dc89dd0aba1d446565209801e18ac4a98269081226041ef8607008201145fb800f12fa0c5c01a82dd004627747b7855d0c8600bc600841b132a3fc4903c69711fd481669a9203912a3ad675a89a0a403123c2cf4eb5801e3ad28ffc77917d1) (ReplayFast.packedGroup 6 0x218474d87651a562adc040807f010646a68458dcf187e2a6a74dc0a11c462b1a73bc01b1ced3a5e447837d10560e2c6f44e7783b234d2695d26d1a56352a707c56d1c0312042cb4d2b81422b1c3988829111e2b0c051809d099612042398e0115763a6c37c808100fe020c75186911a562a6c38d8b8d0c1a2abc41d856b0c06383c4104e0191263802708c69503921aea6afcd5f045137be3e18ce09b8b1f0443882d71d1d36fe64886b893c3007407649b39bca21da27fcddf10e1028605084ff1366168c2e185bb152e2a9c1ce8e91156e3a5c73b49b3955637bc4d944ff814213fc4d949af854e0ab422544ff935e2aac55f80a10f4213fc4f989ef1842020403f808313c221cc3208647155e35662b88b949703190474242a5854a0c124f0c9af15562afc05087a109fe27cc4f88c4908422a8c2e38aa70ad249e227fc6f90e161c7470840a189fe028455589af09fe0284555864d0e16020403f808313c234ac54d871b1576334c845886f2352284c9138ac293c313fc0508aab156e1c3455d8e971b89028638586ad00c602844f08abf17022adc3888a9b0736356492b821c970327846f78abe93c31c2c37c871d0e1e2a6c5c08ab681431c2c050809d13c22afc38e870f15362adc1c98d3293c31c2c66944ff93c2108455184ff157e27cc4f88c4913de30846df92789d1f1a3c3734dbf810201fc04185c11d1d13fe4f084211546496c196841b0df236fc55388210b7613fa747caab0ae23a3a27fcaab24de13fa92dc08100fe020c41c883f15862abc93286471c8536fe19686f9010201fc0418dbf0ad249e44108a01107e3084747caaf0c8e21ba6dfc32d0df22aac326886f142631244a98821107249da4a9c32d00fe205c2b5856f0ada36fc4a983dd03c20dcc1bd839d022130962b58aae93c3496c55b868f184a2afc93a8aab0c9a21dc50a8a1b1bce378c45b86e509262aac55b868f014602742dd8aa71d2e2aec4f084c30e9211cc54d86bd060607ec7d68e8ea4eb309455f925b156e1a3c2d184ff10e228545098a1b1bc6312445b86e7044249bc93a92798df249c445c9277a4ca2b0a93ac86b010201fc551843b20362a7c939c325222549c641c88b8a4df15a4936c5c9154d49ae2b888b8a4b7496c54d8d2b157e309661289f2a4b721c450a8a13142e32046248e7924c22afc92d8ac30ede2e5c7708a9f157649a61cb902aa4cf1dbc3488d650d760f7c0f6835aa4cb020403f8083107e2abc931c60d1a89497e0ec8218a4b71ab41218871142a32049308abf10d6496c040807f00c6497c41c8aa3087600141cb8373047a08641ad88531059497e4388a151902498455f8a1b116e285c73c8e9b010201fc041925f1546498c1ef8407211646a41bf900b1575498e4328867112a1d947708abaa4c30e34884525f90d6090c002925d872e3a4292dc32d064a001455152598efa230279dc7a51e763b8292bc0a1013a09ec0ec8278a4ab05bc22252538ba21d6a928c6190c2e2292313c3fb0c4e2122927c09f013a01840958129016603c2926c3a31d212fae17d8bea8f031e0418087e29f570dd47d583789c03028c05087c31c01492e07a8c60a49307841ee52478ed246f2922c781108e0a943f152438af2056441f85fea48308341b0523f88461f044384e0f817e383c1998952a4770f9c42345298a3a14a43f0523983da2fa25bfc72916fd38867108442a2f70c0c225510188c6208270dc71f1b7138466578a9a9bf70d7c0598d349a97173455f46f98df237ec55344af88d612ba5e6c2a708852e8e3b287dd10ce0f7c2214a9386f6098c1ba46f99a9648e42398ba3157e2acc051809d22022aac54984c90926129455b870f0df22aec3d1876719d51be66a58ab317462afc051809d0992129455b870f09261be45db89f71c36209237ccd4b15662e8c55f870f0df22b0c34680a30142363c3728ac70f4222444044a93a2022aac40d86f91586395c2cd923908ca11cc5d18abf0e1612cc5fb85b101662f344a981df03ca45ec3a38a9b15262ebc4fb8825070e0e447088a9e952748e42398d4b15661be45618e57102a1a3403f80830d721af43b281fb10ce365454f8675080e2a4a8bdcd4b15662e8c55f80a1013a2aec3a5917b229d48e637c8ac31cae206c2cb523785aa12ba6a5cd4b1746301455f5101974626ba6a5c6c517462afc40d8e991a951be65d18abf1d321be2703c15907b51be65d18abf0df217042e385cd15562a9c8118a969be71dbc35d49b18ef22aea37ccba3157e26c456385c11556190437c8abb0f4a33546f987690d07284c50b8c491cf21a0a37cc9b10146028404080830df22acc35087391c0e48da37ccba3157e210c03180650d5a1dbc3cf86f9247244044de523997462afc4d88ac70b822aac320881b135a2ebc61089f710e6171c412841b154e17341be8f6f152d1be65d18abf0146028404e870b0e1e201426486f9156d36262ef874d10dd26c6421806300ca26c46c4879f1c0f028c04e87390d92132a6c4c06300ca1e724d8c9b11b1137ee5d18dfa9b9726142a44d8997462afc40d8d4b8b2e26f24d8c08100fe020c6c48663155e26c455d860d08e62e8c55f868d1be62e3455986c5180b30144de4b8d8ef22e324d8cd8900fe02040418663155e18342398d4b0e161b14559876f13623d726c4cba31ca2))) (q (q (ReplayFast.packedGroup 6 0x493e9138b22a4471a3c91152378d1e3952913c5c915ad489658187a31601488e37291ff8e221c3457751f1896a12dc28a51eb84420bcc13951df8a0a13828d4c28f07a9465e8b786050bf605fc285863ea2df14ac2808550a2c7105430285fb02fe143c31f41d783ae38c2681c23306e507160e181c50302340a8a6cdf70096070c0c08126a25b061c20c512587360f740f08240a23b0bbc3ea511b80c2005c00c80151355443e26384c90a121242852c3b115b9421e0d78bd0a0d711cc263502d965e2ccc57383f70ef20dfc4f3500185da26f27edc10f0b653dd67368ad0937b01844de4f6f80c219b47c68017002a010c020837a9de7090c7794e698ece44b2034c33700d129ee3b98e688fa70cc453d47d180c205ec038463b8fa2023c3e946378c6e01b431d4f4f86fe458a779c86b000928f60148a3c88f700a423d4eb7807a4532034c86b00d13a6e1c3916e9d33291c8164e978d22488a73ec37f23bd39b61c091969ccf0dfc8004e5f8f16399a72bc71b20d539462b48f6e9b1f1a5c6c74e139036384a726c7112149385601e910e9c1f1aa47ba4de9907a3ada6e0c839244936d6228911a832f0cb488e40ad832e02b26d5c6a31fb5364e263852d099535a60308017002a00644ca4d5b8a721cc43804d219a4232726a5c0bb23e134be1eb837b035236ac0884c9d80c2005400c801714693016578823716a52afe06e80c29567018464e49bd802e3d3a459cb29014316ec59b406180c22acc050873d157e39440308ab301421cf455f88b3137902860308ab3180a2afc73e80a0980b01846028ab29167168c45980611c122aca695c6970dd534961cb8cf299371f0c8564c25864a0d741b983df0836110a563c8371de52b0e00d820d1a692aee1998820956f15a44104aa783b21c12551c32d08620dca54dc32502120e541bb4a97803603b24f9c3251a6a37ec00d922093630e5c1ad41e7907e208205cc3ed14a902865538c9b00c2116c559409f8c9e332a04ec0e9073e0d7a049c3ed108d020e4f8808198922e5a03fc83d1041018e393870280c3020403f808301422b1c0308a9700c6027404f888f11262b0c55d80b91cbe422c0498a0703ce018c0308a97059b0e9462240938106020403f8061152e018c05c8e5f211602845638093013d02e60318061152e02e41d1882f059a37a237ccbaf14123512166c06301720284563809f111e2b0c553861d013a0b3472689d6859b018c0508ac7013e224c55d8061152e0e8c417809d1dc21cc43d18ab6817302845638063013e223c5618aa70c3a224c55d809d00c22a5c040807f0106422c05c924e83cf47ac54d40b986fa0e9454d83f7145207ec38d9127140d027e031806119ea2a5a04ec06303ce02845638765013a1dbc6c9409d80c60284563888f112626c45614093911e224c5618b991575018e0318061152e027c04e812b01422b1c1668abf0106020403f8aa321160e0c04989f313e224ec41a86f9018a309441080b90ad23942612c3171b812a8e5518abe9833076c10c4aab880e219a031cabf012602845638063059a27cc4f88c9111222aec0308a97010201fc04183950732422c7368a9a94072fe426142cd95861dbc55f809313e627c4624808100fe020c1668d5521150b3655f8093059a27ca049cabf01422b1c3568d5a80c72afc0508ac700c61c2c38c8d2f0125018e55f806314062a8e0308a970b8e170474c8aa7155603a475742cd93e2312491d8aa3064e0284563883d1a8a1be4166882097eb15c460c4a0395861dbc040807f0106422c1fb8a0313e50b761fb912f2285018e0318abe80cb08bc1b9406385ba028456388350d5a395c03180651b692abe1cf80e91e692a7e648893b22490b760508ac717ea028456388351cae1be4040807f01061b842e385c1154e2aac2b48e1510ca383c410859b136a0f7c18b8d69018a30d416e908a81272a7c55d406180c22b0c3b78093175e28240508ac7010201fc0418c25108a18341668aaf1a4a0fdc8454d2590761be46f84c2580c22b0c3b79087012501862e68abf1d3601824a9c3971055018661280a1158e024c2e68abf106a26d445b81c11cae219474b83df088a106c61a808100fe018c0308083211610444a981fb1a4a2a6a4a9c6f906860d2c18b80d310422a9c2b489529a4b30fc612c0a1158e30944478d4a984b024c5d78a0901422b1c040807f01062b0c2e68abf11262aec3bc8c251732422a612d23b154620f44498abb0df20c944108e37059b020403f80830c3a18346128aa68147111422582cd0609024e04985c31165024e9138ac30ede49b40498abb1a562adc34780a3013a020c70791a91a4a2a7a8d4c0931576028456388931a9538568d480a1158e224441a8e5710c21d9455b868f0146027476284cb157e11cc70a86b8a353395c0508ac71c1e224441a88610eca2adc34780a3013a020c692c70b0d7211cc91b84c2953f1ab469240939a562adc347922715861de438686b908e602845638a9f102e20ec049859724d92a7e6958ab70e1a489c561877923fe1a3c35c91a90fb6227454f85c315552a7e0f3847303da044c37c80a3013a0b5426184cb093a209c3a48a9b03f62a7c6b488210aea34d28d4cd4b1a562adc9138ac30ef2020403f8083192a46a261bc3a1186d489e0508ac71cae20d42e68abf111e) (ReplayFast.packedGroup 6 0x4c9c2b48b3311962cbc98b89fb116e27dc73c93130ade15b44ee856b103e205c40d932916f20764103820b15ce09a438f8303266a219c1ef840b088627d420d8ad107ba0dec082815ca66b1d9436887e30f421e8c3818b3096f315a440f9329102e206c5bd93310eca315c5bc840b0f421e8c1ed83d5166206ac21993338e4e3482998c81710361b742478591265f219c996c40b081201c2995c86510c2102c62b53298ad215bc2b689dd102e206c0ed828d03c209a4670840b10ce1d945bd8b790f421e8c0318b3096f315a440d87e306062b9c3a08b7896f7206c5bd53278ad22ccc98b89ef18422ce48738cd49ef313445d34ce1903601c462b8f78919715a44658b390ad62cb4670931713de30844f888cf18922aa453a8a3b0ade207c40b9263166e35941ef83db07aa06ac20d815d10e231dc43981610cb61a443b78d450f7a185c2e888cd0ec20a7c46052638ad22ce42b58b2d0ade15b44ee881f102e3e4461e886f08360f541ee840b02ba1ed40d48edf1661232e2b4881724c62cdc465932591224c846479323881209a2465c56916661d9c2b48b330e32338440f9263166e4c5c4fb8e79190215ac5968a75147615bc40b843107aa0f741ef840b081204b40388f8102ba09a4446818f0f421f843f1830105f6386424481bf0c1e232c98fc0c50b41498e98b89f1189215a42b592631659338698b89f1189215a42b58b2d19c2498c59b4ce18ad2338459c856f0ada2774146827d262e27c4467826926422ccc98f8bdca6432244901531f8ad215bc2b689dd262e338459c81e113e2324440f88170f424c7c5738431154622341bd83991e214c7e2b4856f0ada27740f0828f08621e8440b881b111a361c4488b330f4642fc5988afb262a25e40d68c9c99c34c5c4f78c21263e206c3d085690ade15b44ee81e10f6a2cc43d28ce116654c7e43590e710dd4c763488d650ede398298dc56926322cc4385856f0ada277440d81d904622b9c38e8b79165d4c5e2b4931726322cc4385856f0ada277440d823d1b421c0c76793170e1615a42b7856d13ba4c645988da1103608f4381853b104615ac40f88171dbe4c6c0ed83d507ba05f48f7531b8ad2207c40d8f7724b6041453153198e1615a42b7856d13ba206c38b870f15ce2cbc1038b78a62f4c4c4125315902e206c3e6888d0a721c22989c56926260e0c57d531386fa15a42b7856d13ba207c9898377220a03a497c9310a62708bc988c38d15cd2f361568bcca61f057403881ab08124c3614683d4a617221c44482e90a7a0052984c0dd0b354c1e9838aeb0e2e2d1a983c70f0e3a2bb2907cb4d0e3a2bca030c061241d485e0309216a437018490d520380c2480a90cc0612431003e030800ea0a70184829504f80c2413a823c061208d3e260308f8898af018462b4d0780c2341a631c06118c53b660308ed89ef701847bd503580c240d27b6c0611ed93c560308f149d830184760401780c2005a00ac0610029006603080189f1b01847c64d1580c23452134c06104d11e6603087989d9f01847674ea180c23a82647c061191d2f860308be0938b01844e24bdb80c22f6a5cfc061173d0136030804c97a301845e8407180c201c28fcc3db07aa06ac8fc53058e1e07f45f482ad06854c0e39687c52603128c38352ff80c226f400a8019002e011438352fd8d1e1c3c35c4ddd8732377297dc0610c5a18a403852f9903e15b42b7835f040a010297bc0e9030606148aa881f0b354bd61c18b82a5e70c641c1917da2fa2e0a978c39525b703a496d52ef906a20dc5a2412f918a04bc4684df38d2237ca976c39920094bae35186a513414ba6030904710c64b9e160836091f7018400c88fa9d5b018433386691d594b8e03092e30cda19ac00a52e58c822222971c0610cda19ac00b8f8d13414b86443900106f54b7e03082690f394b76030821322661b6c2889216880b018420252dba2aa0d7c96cc2bf0316105a96bc2c305820d8a96ac731098141ee030801920f5421e03083770e0a421c38152d39dd61f82968c537259f15c43028bf50bf64b360bf926c9e5706cc7954ea99d52424a965c33100362fcc1cb80b314094b2643b8de51d1d26ce3d589b31961369e38c8da6a58f018400b801500322602962c061091a2db436b86db1506144c1608070a587007c14852c18e661c0a5ffc73517fd4afe086837aa57b081c7bb52bb803a044295cc7cf111949b60d4926ca56f0dc438452b58ed22c0a959c7230e054ac646087bd11994abe25085b0a55b07fc114890d12054aae1428fa2a50310e494052a98986124c71852a79c6e2c0a952d137123e2302951c7c911094a8613e82c4a53f0c24403529d82aa3b7c042529b9cf21f8a94cc0fb16054a5e0dd8e18a52b09f43ae52939cde33e491d5291984239ba947c7a125154a364b08a1310f14a2e7218d44a51318746a28a0913962f745ec8a01126e39e45038de714161dbc3488b8d1ace1aec3f087e308f2072c14e8545059238645c7892112c603fc4518be509b204fc06690cf07e21a04469528796061e945845285857e0f52941c23f0e054a0621b908aa4ff3e5c91d527d85d610e44de527ba2ba211293ccb1103f62b8a93bc6050bf605fc0ad527580d618fa937cb150ef22c42936c0bb02b549960308889210e221292dc061002a3e2292bc7d51119)) (q (ReplayFast.packedGroup 6 0x2094385931926362cc438187a1085227f69488a00885315a40b18b37262620940a48b0d08523d6459744298ad24c64598881b0e1615b40b18b3702922c342b789dd0c9612343b286db0126083457d442793e227bc6248c21084e309421487b121f910a621489fd1faa233490a4c2593de308421389f1189227f44398c770cb623345c7925124292de602684c28d5f1abc2b4931302c62cdc0a48b0d07ce208c2b58b2d113a305c5bc8e868d5f15a49898163166e052458683e70ade15b44ee856b165a205c40d8c17140e32043578b3126322092357cc251112221417787cd0d5d30965fd86710f9a14e46d14bfb836206cc76f4b798ad2206c385931926363424598499387062092357c439002d164621b801682c7058c2b48591165e1abc599871902922c342b7856d13ba207c40d899316722fec57d831907060f845bc8cfd04fa07aa5fdc56902922c344c98b3902c6164459786af16661c64612882513de3084848499382c615a42c88b2f0d5e2ccc0a48b0d13262bec5fd8c258ad2207c6704bfb8ad215b42b78149161a164459786af1666058c4c98afb0e32277440f882513f622dc6128d3907be3e841af822f17f53e862b48149161a164459786af1666264c57d882318f934e60a485690d5e2ccc0b18b0d0b222cbc4c98afb1046207c1b08c7d81d2298a612c5690ade15b44ee856b103e205c40d81eb184a0f7c1b0859310ce0adc149808f01163ddc1738671111930962b4856f103e3094221830315ce0e4c1af80e92209309620d837307262fee1ca8ae71ff62b424c9c7190aa60c641c18fa682c715a42c88b2f0d5e2ccc0a48b0d03da058c57d83831a9e24ec4f88b7c82c715a42b7856d13ba0814573820904d207642c88b2f0d5e2ccc38c8817071a2df40f689f113f6324445b899302c6219a4c9c30306a60d6461246af8ad21644597856b02922c342b7856d13ba205c63e878f17c218d43578afb208e4c9c432820511223e445738b390e3a264a357c5690b222cbc63e86910f221d940a48b0d0ade15b44ee8553063234e498d871d0d5e2b9c62d8bfa9a732c341f083830d22154c7d086af03da34e46a746af961a0f8418c881f0aa6206c0f5827d05263ddc173917d167210843578949077545f640b91f498fb15a42c88b2f0ad62cb40a48b0d0ade15b44ee881f0aa6206c63e82690b263bc457d838307c245f459c8d9b056a0afc0f5931b1f430c644a1882515ce27c41188fa0a2fb108461e86af14293bc640f8209081a0d8263ec569102e1644597856b165a0524586856f0ada277440f85531b2a219c59c83df084230f450a8a1b127a320445b926115ce2fec3578afb18fa33861be838f06be03a45684c7d884236642228ad1036a2aba357cc81127a0c641c18d4f0d5e23fa5fdc1ed040a353c57d45918ad20524586856f0ada27742c88207041608341348bfb18fa2ccc6ca800498fb15a40a48b0d0ade15b44ee8591041a2bec1038ae7070e07b440b820b04d22fec43383df1bb624ec4f88b830c962cc25fdc20d15f6081c0f6878915ce2ccc38f8387104a27c449d8d4e96f71a5c8be45918ad20524586855311962bec5bd85910f122ccc5fd8f8116612fee2b48b7b0b221e540a4856f0ada277440f881b1afa07845fd82928b23205c40d88670b221b725fdcf7700c52dee2b48149161a232c57d83190ade15b44ee881f102e154c40d83df17f601ac0c5838319c22ccc5bd932910b63bc47c08b3118fa07ac13e829305ce498c67e8b38a4c7205c808c7cf110d3e0634b92f298fb0e0c1188ae7202231f45184ef1961a106c2108b39110e22247bb853d052635f43ea4cfd8842209467e83ba99c31e246ca86d916721cec0344bfb9036315c5fd4b79845e01a2465c8cb081a103c67048cb903e205c1b093270b26315c43341498ad215ac5968aa914ea28ec98b89f113de31244a68c2111962cbc5bc814916723bc41ef8f8108360f144388c7710e6498c32d8b37108e212427e86190eee4ac27c0d31713e225344f78c210ad2232c5978b7902922ce477883df13ee2edc624856f0ada27745548a3b103e205c40d8f8102c2102c0be8b3707ba211c42481db0eca13f436c8e9f0eee1c2c39d8b31114a2b9c3da8d7f1b1e2ff443782251c293e0698b89f1129a27bc610856911962cbc5bc81491de20f7c2b58b2d189215bc2b689dd266a498c7c053359036076c1468ec0a3df0f6c0d5815c9de315a459c8ef10836439c439518b885a005a778c5690ad62cb42b7856d13ba207c40b83d503b6462c7788b36a3171e249984ef1903e205c2a9860d231505265bc856911962cbc98b89f1129a15bc2b689dd0ad62cb440f88170aa647bc778933500e210c41ea83d7051e04b40bf81492642005c59b87c9111a190430685e0a64f207c07583609de310c41ef856911962cbc5bc91ef262e27dc5db89f1189215bc2b6856b165a207c40b881b1de2102c7c0cc17166d3bc64ee879900e2082c15a86d91d3e07ac1ee870b166208847c08ef0a3df15a42b7856d13ba15ac40f8817103601b40378ec103b2076c218837b23de0f725bcc569262e27c4624856b165a2de459b93270eca3c1299ac06b051a0f541ed843502b94c9e2b5856f0ad215b44ee931713e231244658b2f16f22cdc993932990362fea993cb2d041a2bec3068d4096f3) (ReplayFast.packedGroup 6 0x206c7df808127e22aac433821f07be0f140f5822120524fcc9fa93f799fa2d1a9fac9b31cd22bb29f9cb5116921ed4964502996ba2bd45a790291e9e2c229f8cb5b16c62cdc5a687670d724fb66638d8c8103190442180809f7f1a447df53e38cc220fc30183c710ce4f349edc89919e902066be8899010232545808b0901f62bfa9e3cb6319fa2d52040c0811afa284c9e1ccd51fe535f69eb8b2484c7098c24682631afa2d9a935c63b0a7d35f6352826b907e49aa131c43127b615ac41f914b07a20f1c13585330bf2136c0a880710b6214dc4338333083611cc3858d7d0e96098c10182c505e64f0c9f193c7160d4f8e7a993e327da27c49f58c911ebe19349e753e396ba2ccc32693e29afb1aa46be81d90e114fbe3268b348d832bbc5a48b5916061a4474d426b907e4f6c8a583c710ce05441e8856b086211cc2fd86410cc2122403893d508360ccc320870b1ea64f8c360874b04060b14179826b24364f0c9f593ed904a0e0c52f53eb93e227bc6488c2119aa3d7a360cf530c82106c3858d7d03da3f5c4398a151bce1b049f4cb69169535f63548d7ca7cf285c73c87a50fc54f963548820a7c72d745a4869110e64f8666386b8a7bf226c43053db882a4f6c9eec57116cd4f6e41f85fb27b319845b353d78b762cca9eacb5b16c62d7c8598b4ca7a72c845958b2521662c9a9e8c5c716b14f3e59a8b2f1ac22cca9e6d3cb0b76170c56753cb963a172456853c9907e18041e3886681033d4c0404263907e0814131914b09120f440a8921b00e209ac1624263840a0ccc41f841522c6180440d83d106b6098c0f553c796b62d349e2c383229d4f0e5828b5316962d645af83f70f4638fa9e0c14916d947568ea898aa77f06bc0d483dc84af07ec1bf8256983b1c3c7478c1d10494ef639c8cbc976315e45d853bb844a4ee63dc86e6a6d7005c9b541d78d2e075a9dbc40d0f22218a8d6c327235940a65a784910a1213243b39028a18f15ac8a590c6a09718ac2b58f7b10c2315c0be81872296412c30153b58e320e0c7438b98a7670c8445353b1903a0d7a9d7c14924594eb69d380e90b36143c1349047041e0d8a9d5c88b111a20d444e53a992a210aa9d3c0e921294a5e94b8448a74b1a8439487029f9f04dc7e753a3871a402a99ec4a526794e8620a84c4a73719b49cd539f9d0a3024336866b24b5482e396920aa73b20d444886aea73719ac4de53338d424cca9ccc767165d4e5e08083a6a72b1a8439392c49edf42fc3b3912a9e5706b419683dd1e560ad414846f191164dd41bd936126a50d46378866d0cd60d44440887d26fe3dbc40e8c9ca6ff19b43358f8d047e4dfc40e832f26f21c229bfc23f06f64d1c2d78e0e9f1b0cc400a823f257d0d46378866b0cda0d440868331002a10dc97043518de219ac3368351110e10dc79e8f891c2632721a8c6f10cd619b43e788831f1a3dbc79e83508de34dfc3789394a6ff006c9b3937f086e10e49ab537fa6ce0cc444686ff257d1bc6378888d25724dd476f93790b724c6440f92b780860dea378c437087221fc79e93570de2022435392b726fd1bc67c486f0a72b2224442843926ea2f442db50e587da024c87283bca7270cbc042539187ea112a928c5cd24a243129c7c3dd271b0b941bd51f5906a1f2c8fa538b84660dea9c4c437087200629c3c59d150603b29c2c23306f130e639a8c38a7070e649be53818e6a4c02139c73504e54dfe00c84a726314c063e69300a6fb10e49bdc10506f146863e191a0a6f312ac0225375821e4c9a9a3d1db06f64afc993934726ea01028edc43923b52dfe3508b7ea6ef14f4742537589561c229b9cc0926e304349a3536f9d0a14bc752536d85c2201a9b5c015003226729b4c76722561aea9b3c10d0aea16e29b2c7c50f8e496a404c80910020af41875363920e23129b0c66d021e10e40458edf0dfe4c642dc857501094d7e1ef8c16a6bb4a541ea535b864a0e4c771535986063bb29abc4ab095a00540224f3d847a1aa400b87cd1e794d5600c8015002e2772378d2ff193a1bc440d85b8a5371da494d5353847e3db42dc53518e3e2bb277ac83b1de94d3e0c480eea69b496c21b810d200208e44468041102e3bda188c27904ee0ae4188534b864a0e4c6815349891e165a9a3c6a90d4e01029a2cd35268703bc0358218a6833124782533f8e0608fc690533d8e6a1c1a99dc23f086e4ae440a8702a6731d9c5995337841a0d7a99acc4b18bd4ca611f843706e54c9e3e687cf24b54c6e10a92170db94c667c685730b714c5e218883d1119327e64f868aa1031ef484053139bd2221c3e4925aa5e703941ae52b1846e0dda948c6130bc942763ff87f705890b3e1fb8959140e28548ce8445172e350415382cf02de4272931c5770af22652928c5c70b8205245915215888645f66498342a1fb0e741cd804c9fab0e6c4174fa787260c9490b4fa1a20a08bc02146af991e1abc43188610c66411a74ac839104134e621b823f257220641b94d09840e1b6a67ec7b51d2a35fa670c3031f59316e102835a984b219443086af8f1e411a214c9ff0d1e316a0b1c20d0db90526989842913f622dc4f78c2113e231242b486af1672058c59b8149161a15ac5968aa914ea28ec1f3842118be48ec22284430c2e18645e688a5059d10a62b486af16720524586881b2626))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26842de9354a82310b46185403a88251bc4398a1519022094a084c31810230c4a3d8415287e10ec20a94811482500aa40c6670bf651fe2bb85790111500ea018603003200542b8947d93a616ec4ee547b986251ec41d81ab0875290600c801514821242a3dc83b1862105476385fca8f32d3434893f0a8ef00d44334d61969e2d746b08b60986330c40409476a86b02d4a1a54779eb610dc045808f082a17ec33b84150c0612cc2da80bb06de0104a39c4651041517635c9119175e506ca29ca092475513644088969eb715dc2bc8086986330c4a2e883b102a12cc17582ef0e123efc41b8819102e106c239870b1d7e1d24a3986411eb621cc5098c4920ce514ca3a944d07be07b44d85067969a419c5ad54759ea6211aa39c70b0b623efc44c93f1192a50da75fc83710763afca35cb631ece51bca33cb8b247551763a18c31896611cca3584bf1861510e07d8b589863205417582ef0e121d2c7df88371076205c170841b0e1630c45d686411eb6514ca2e946e98631c2c6638fbf072630c413881ed175a510ca239466a8e32ca42de8b36a8df3d7c5b1546d96322c1c4ff8af2a8d70bbc1708837107612ec71e54639032499a864c06d00de105a040d0c9010251248c554539ea6514c4398a151426379c62486b9108e517e1fb8afea8a72d3c5848b5d1ebe2e2c5cc5431904e3412864c0812192512400b848d286151260d981ab28bd50c6a2982e705d6022c864856b0102006c239870b1d46518ca18946503da51243a487430b3650d48638837289619047df841b10e6285450b8de71cf21af45a6940516922bac7a98db8a8c30dac44c882ca893432404582eb05ce519400d80811d4650c4259946328a615ac239944928c151a62e68adea8931c2c2b5859b106e07b43208fbf0836331ca34944910e628546f38de30d7a2c445a38b2f1b1e17142d28ad511fe03a418c8afea8d3106c41b8cc703da19047df8bf7289221cc50a8de70d7a519e0848a8aa893106ca248b4ea8cb15ac00d9461287b2054a1e54318ad650c42fe546385de12cc70754618b3650d486354579ea6515c5a6545d96be2d348598b5aa8a702042c850c981024324a2986a50da6517400b81570366517e75185fca8bb0ccc175945b851e07aaa2cc433086a005aa29d0c901021054a2981b32315515e3b38b5aa8132d8c5a79409281951565a58e6915e1514e2fe8157231551467348b50a88b4984573540da4c22bd2864c01f0036503440a881b0d8a124420a806d219217eaa06c081288a1b4c751940ca89f21cc43893f90f564feaa06d40d289e06cc00b8ab305ce0cbc0f5544f8bfa052c00b8ab305ce07ac40f88190bf5511604084bb0966007c2398491082a50fc036940d00de006c0ad85fd0b22511430185710ced51367df841b289621cc50a8a131bce312435e8b11169a33945a4544b95ea2d8c5a78b5716362d7418187a307ce38faa22d445002d510e7df8cc72886511e32086bd135a30844398fb6a88b0bbc707864105c207b420d870b288a087c3a494471f7e20dca2194499eb61af2a23c6411f7e20dc69d8cc71eb61af45454cc7998e2d82a22cfbf106e19040f6870b040a51143a18f5b0d7a2c445a68b4f16921da493f4f5b906e26b45d78c21141221cc75f8f5b16c5511671e874aa8872c845978b4f0b7a331aa20c9ad175e30844fb8873104a2d82a06d40d287f06cc0d585fd8bfa205c300540d802e2acca0682e7287b20640f5540d8036005c559815b05ce180c40f81ea8b2310e42c8408181025034a1dc08d011e10eaa07c06916322b8ca078b10a87350cca1bc00516362c4458980fb162950d60bd815aa867001458c540da81a15ac040808d003620ec8a5943182b605ec2cd542f969a35845ad4cdd86323372a0bc70903c62082a06d40d0d4a1b4ca0b85330a6a43aca16d41f16cd43be5a98af116be0c0c3d190eea857049c094818101e150a65898b0116ca2b5aa13cb1516060ec456c542590763a72a11cb250aaa2ccaa10c6971645507e2b885b0a83b33f459154178102023404794170875506e58685551615506625985b0a82f503436986a51076199c2fd857121d62d9aa0acb5f2827173456e540d8102023c046801f0036124420a806d02b6500c21d540b8c3a2c82a01c83b0cce1802040c83f0666500c2b58bc101021d0c0408747107e500c8a583c7281a020421886610ad6502aa08cb4b1eba2d7aa05c4730e161cb4a05540d8102500c41f914b078e10c42b5870b0e5a1d1ca06540f8ede3a6aa06c473255e502e433841b0b363f5c7df8cc718fa3e6c52f8b69104a27c46408c910d7a00a40fd8a6515320b3c5794cc796962d4c5af8bfd198e3d72a04cbbb1ebd501e43894058f6a2d1aa01c0810e86020439c801f01021054248806f0a121d1c9ee94029b6736cc5b15403907e180c2fd83c70cce14f4047886728030c3c71e4db396c22bd45a78f671d362c22131c35b06c20e540774081907e0ccc13180810ad6452c1e3815107a21d242448db300e1316e1d08c5aa7eb0e841ad4db39b664fd29ffcb630c9a2cda9fec64d165d4fee3268b30a7f32d743268b32a7eb023c9f9c31305890206131873d01014f8e7f38ce0a0532d7467e8b508103098c2188333107e007c20d84730e16124420a806f0a1212fc25987310e9249ac320866127c6) (ReplayFast.packedGroup 6 0x1c2ca5f87430e921cc4a6094cd91323252a60c00516222c643b79406a97f33fc25f94b9010212cca0f94bf0b2a10ec0d781a50246298aa5fc08119fe12ec25994b9283e4bec315860708e61c2ca5f87430e921cc47df82e105ce106c44c944b192a513c2099437142a0b145a68de703da1af2a5fc70b05c20bac1778897100e52fca6154b9810233fc315860708e61c2ca5c81b31106199c2598ab3097652fca6084370032005488d801713161d0c5c68020a983199c3318883110206cca6094cb9d5a532600c94c7802e005453554c185c2201ca6154bf8d1a1c247df54b9907633fc2b580812972007423094bea97333fc2b5883b2976020497d862b0b2a18b425f84b3283e10dca6094b90e861d2439881c3062636f4a6288210d56374c0f281e903be04441628bf3082553161978331011152e6a0f94b8a987515ca238b690d722ebc50488451fb152d6a2b94b4a8a7514c5d78f5ca98352ec7518015297f52cc30254bb811a06ac7518604a97310e4a5bc1c31b7a298aa23cb4b16be2e345ac4cff8102143c20a84b3006648f400e8577296633fc41b8605296e06cc2bb843b0366023c33b8e69958e0dbc2da4cff8102143c91e8033097612cc20a8607083611cc38594b91cd206cc67f801927b219843a1873128f2515ca034cff8c82181c20d870b288e1d0c3a4873128963efca5f8b5b20ce33fc5aa545195da51445a354478c82106c38594bb169a2d8c5af93d50d221cb43a38b5515e633f4a018247288d52ee17082eb05de181c20d870b0e12501c71e8f529cd311cc0408415096612ec01994b90c0e1c2ca5d94c10e861d243988e68a98315dc00e94b30c0a16c4a5c8607297a106c38594c128ae21145038a011bce3084a378cad279d5306385872d0e8e53043ec808d0875530600f853f003206bc20d8cc7280e3d9c40c841b24420df441289ef184221c43b79404a9770204019850f09661054239923d2972181c38582ef05d61c24a5d87430e9239a6a5f8b4d16c62d6c7348af2a97f515c20d94079f7e501aa5dc081006615dc25985b1297652f65948b370b7a2d7aa5dc415010200cc287923d05de12cc17587091f7e11cca5c860708361c2ca5d9457280f21145038a011bce3084a3786b9280d52ee20a808100660bbc17084bb1c7a52e600e94b30aee20ec30294b78cce4e22a5acc911892211483354b382fe06ac0ad54b1880a0d82a57c571291552860d580850af217faa21cb4b16c22d7ca218b529863219c204840b091601c2040cc31091a0202090cde517f902060408c3129420482a56c83f176252542fd54ab802a14d491a54a18d8a09ac196883f2942208291ac83f0af248d2a54cb1716be2d647f78b049c3f0cac70f5043a0862122a46c9f113de31246108873163652345b154a78fae3272a52cb1729372d847798af0a92f525c58c50e5962e2d6458283190ed24392a4ccb130f562c52a4bcef315e552365ae8fef161151267cd8824a4c72c5c582831907790486618848d18621cf493186412892048421d82eb05de30c4362841b0e16525ca4684b30e125264a4d8873142a320441287411f3552360908081289210ec7ad8c310966120ca4685b4a92f04849318081289210ec7ad82eb18621b4ca4b9449294710ec0478676a92f2a6ca4b949d864a37ec1bb549786d612cc2da5263a892048421d80811eb630c4246949c930337946c743658ed22c520bcc76916b90486a248c310d8a020420d883b292e121c2b590c7025a50d493188810cce412c4108317017e056c04389ab007e01044c0817907ce37c41b283bd250204844a3914712ae3d0a931c83b24c5525e618873d292d52862bb857928f9525ea4b949f8cc62d9aa4ed4971862020421d808f1d4617f4a4e80bb293e1cf45b34dd78632375aa4fc4b30b71527621d8483010d526e5938b17166a2d4c58283190aaa3ea634b8fa917f952665958b390b7a2d82606cc0d1465525e41d8c310da61b14040843924c6207c2bb8579008600fc020949506ee17f4a1a815b02fa05e487583610e82048c1d35263904217fc2fd80bf292930c6618856b24c620fc04090c702b252542fd83cf107e10c42b5882108ca51caa4acea308c20222860c3bd21823662a49d27915ed52467df8cc71fae513c50a8de720ce3d4c35c8b68a91f2c445868b17162a193485954898ad65222a45c661003200547205263a4c630c4a2480810876522c0478677096612045fb948d821a021aa24c08d2891522e618856b011e022c75194898bfa50d42cd548381760442a33cf53162a2d24a338df29e9f0fdc7a7541196222c5c8a78b14a7930e7c1ae5263986220ec86381ab286a15ac2cd4c3181021054618883f24c64f24a08888110ce0f1ca4185770c05520e20a94830ae215e475a5483907e180c0ac94739c823ad2a08c83f10c1498ea088c310102520c9315441802a0082931c431288220fc19692630aee51caa43ca1310e5498e39886ab19ae15e493189ab23aa2672a42c041244145964d5899d22ca262aa41c081186250443a1944188621054a1f841b08e65104a41864127b24dac00c801511f6262c8598020a9070cb441f8bb10bf615dca40c0411342010c4c5802106ee0df48a7544188e61c2ca20864127b2005447d8747280651ee1c6907aa88320fc20a8bb10bf615dc2b8947f13a6)) (q (ReplayFast.packedGroup 6 0x54eca0c85b50cca198432085ed24b6166ca988e0f0f4254ba2fac5371d450ad640c881528aa12cc3a582b50bda166c0718da50dee14f41bd83730fae01041ab8f76856b2064a2a84b30e9611cc38594191fae519c303859525f617d4a2394b70f421bdc15a8a0506fa522c51042b59032205410481eb056a0d82a5bc819102a1c246d28a1106da030aa45d4b71049519e40c859b245a03ac0718da50dee0dec9368111216a17f26d2c8151b4a28d2a2ac74b0066124420a806d291612440378473102a2064a9b9455043e54ec3a586f7096650642da86650cc2529c7bb92bf008151563a595370dee1e842488033096654e429e87d701160ba433b85b528aa006c0599532a8ab11cc32093d50e1651cca1e81ed103254541be8ebf28ce2884a2a5539903201b420a95270bf954dea9b88150e9612cc38484732a7254ec08685b4aa773f5c002948eaa732054a9c5537882a00cc259874b28ae11cc38595372a76006c05a95310bfa3f5ca3c864124fe523aa9dc81509661c24a9cc23d146954de40a874b09661c24248823d2a672064037821921920d82a27cd3b09660204239870b107653dca9995350c0e530c346944eaa6b20ec85d90c70b3619a4a1a55338e9620ec0198491082a01b4a45c5fb0c060abc7b080bb1c06522aa98c5b5016639029cbc37b06e64e5c020552f800a2c5c58d952d9f3628825ddcbbb212554ae2fd95210c0554a6a1a83609f1300547c4837aaa4f49b41bd4d3baa1234eaa92c81f06f60dcc1ca9148aa2b0dd41b980410472496a69dcd3b2a0a519425995052a2a548e41b90c705ea54860d69434aa2b541441b8491082a01b4301926d0b6a2d9aa85c6031bfe3d82a45c8210de60deaa32c8372a29503e0888374a8074db41be83631f3550064378373142a0df4869536da8062094a8889f113de32446108f5d219a21ba978c0151f1226f41bd4d3baa16522c040870b1a7612cc25d872d0e8e3efc32084732802503ca32951b2a424db4a8b92f124595196a328cc6aa43503ca8d936d2a2e284475a8f1106f207641af859501d63d84863551b8cc219942da87d324b6283c720546586fa20944f889ef1922308443795212809503e2399409a8122d82a00c03309221054301806d00de49b40d685b50cee023c29e94009a77522ca8580810e1612cc39687471a7536166c28f5c9a773efc2f6940f1a763f5ca8b922d16cd503e2f688190c8211cca8d84890b363afc53186610cca16d40868f890082283c11c837d198e3efc239940f151620944f889ef1922308435e886f03da342ca3280eb051201c2a90c7b51eba2d52a8dc4730922546453186410cc219942da810d1f120104507951b2a3f2b6ca8ec5c9164d546e1be806d1f7e503c4128a8b13e227bc6488c210d7a21bc0f68d0b2192098aa8cd031165551be40c8a928df32d3c5b186f928dd545e52f8005281e2c5aa8ac5fb21761052a89cb1129261a4435e551188422c42a87c4211625542ea85872d1f7e458c3a384b3291611cc385941f1fae4db4663940f14be543c85d550b8e8e522ca0c870b08e63afc40c872d1f7e331ca078a5f2a1600cca87d2f114c554362108b18aa172d9c9168a62998f2c5c2108cc6a917522ca84c56b27b9541e0fd8b06aa0b18ac01955038cce19a4a6554c9802a056aa45c08110761cb48e286690cce522c3ffc6ab03d2005c0f287cb110e1ffc178548b907612cca7b944f90424db6a62832f06622684043808529913e1e6a2946099ff1e947c3408199fe53bc9b6873d0102143c9b6874319fe181c239870b096612442b5862b0e6210c47df9457083652d4509842d2916513ca038b62a9ff0c9ca7f5071885a0cb4838544796961a44a2355018d722ebc6488a0913ae1f8c6a28b5aa6db33fc9b694ef88ca15dc66b54b793e2193464893cea6db020467f94ef0c0e18ac9b694b6a9cf1a4459754b78ad61234196842d107e11cc38584b32916208434694c2a6db020425d84bf0966539ca77862b0b2a18b42b58cff112e4db4a4594b6a97706cca5d54ff8666086aa5bc42f296d522e217941f0cc2005ca4554fd8cc653dc5e88884a9f71cd4a7ccfbf298553de331941ea9630c9ca5854ef810233fc01986c529dd53d6a718b5ea9e7350459b54f1864e2082a77d3dd19ad53b64e2840929d7226c7bd54e9835e496aa73c43119fd53964ee89a10b7a274aa71caf116a62d645828769238153866c58b0ca9b312cca0f548d800a2c6aa16cb2b1cd3172456f4cff99fe12347344365a9b20d944224e69a85a02042f48cff0da61b1487584b30e821ce4a4f948d1cd22d9aa6fc89b001d5236320841b0e16537ca4694492949537e2f685e91be153762f4863f29aa536e194832b1c81535ea6b8b2aa9b3396495354d797fa2c8aa6ac18903160d82a16ccff091a50b2a69c3931a2550b667f86d30d8a43ac259942ca9a32c2c595806915f1533e2e585bd15a1491e5788b59248e2c12a60c3951a2552fe53589a0a97306bc0d580850662030aa51c68f1719518662f8b1099ff52e4a5f81b32946530404094b919fe18ac2b584b30b6a51843a194c1a97e1904a5c808119fe18ac303841b08e61c2ca60945727aa21145038a011bce3084439946ea98352fc0d9808119fe12ec31594b90876225c9b6c2ef26d952fea5c808119fe18ac303841b08e6) (ReplayFast.packedGroup 6 0x507491a8327146a1cb4ab4958f2b262d9c2b885b10cc2513aacac5c71641564e354883f011a022c0ab87d707ba07843845569946a0204ab48b66a89f0c9c41f86a9002e0a3c1ee85f7104128d6abe9363107e2aac040941d246a0c9c239870b146a1d1cac7944f16ce15c42fd82af0c82198400b828f07aa0f7ca0495911b0a562e5af8af316aa1ed4ac5559196962baca02958aab1f26842e389d2946b55f49b1883f0102507491a83270e962d9c2b885fb055e198451a558d8f464d62a2dd45b002d562e1c68a20aafb4d8c040941d246a1b4c193883f091610146ec815104c55076193883f0a06105420286d307aa3764a5881590fa20a34a4a5363aade55f441b950510ce4d8c7658da509214d8eabe88372ade541443390470a064d8c2b5952b05e94d8eabe88372ade541414a8867081e411c281840d10c222544138c2d01021c2c3a4873126c63184889926d0442497c2fe95530c823efc8148ff319fe507466a8a151bc61b9cac4c5bb166155f614a87312af9561e002954b16222b8c57b87a51edd5616a9f8110aafb0a543a1957c9ea3023c7a8558390324d8aac0c087011202146b4557d852a1d24616956f287230b444c8c95052955ee07d8b10aaeb01a457f54df94824882875caf52aea2c2285cc56b2a5642e48635043811a50d2616c29520861cc4616504390760a54447903510c2218c01989c5057e1b148754c2daade0a54821957b08e61c2c3a494df16322d346168b54a9bf0a543a490432ade1d0cabd847329be181cabe8b1129262c4c58a926f15ee31cc5c58a28aafb557c5038de7127a55fcabe8b4915de27fc581557f968e2bb44ff8b00aafb1c2ca2b8f5d15d6470457f50ff83f643fc4ff4da58ad63692abdc7490ad620eca6f85952af30c941cb8d13104254d60ef8a04a9bf15aca9a5043852a11cc385956f0066124420a84b30e861d24a7b90432947537c5908b291646528c59254df814216ec5978b3129462cca821d5452086537c5908b2916462c94abbcae515f255d63bc8e7ca9bf558430e8b4d185b2bcc583868f03f630b44ff5043a19220ec036936300de410c40d952b06c2077c8b55043aa8a20ec410857929be07b47df957316422ca435e83e71716410aab9cfbf28ae5584ab5861d15e6419c18187a3192255c64eb87e2aadf1cf414a556daac22c8a9b5d36b166d55ae30e8b5aaac318745aa54df80da4324a6ec36106b60e8c0775363903e180c1578e02852b0a549b194dd0e821ce4ab0956b29be5292ab5c62b29be171ca6854df906e537aa6ec2950e4e5372ab4d4f70dea3bd2a6ec2950e7253727cbcf9718bd559e2d884931b1d5376ab093630c0e53745a98b6116b21eac5af9565962e27f64fe8c5ea9bb55849b182950c0e1b4c385848d0e825594303870b29ba3e6c41289f11892557ca1954dd8966143ca6e941eaacb51c499ad563266a555aab1cb0b0b7a2c32ab0c295091a513aaafc84907ce350457b555d87ce0fdc57b555b86562682869ca071f36434aaacc8450ed2317c58a5557904a546e1c68ae70b7a2b929b1d363052a546c41b88610e72226aa8dc2950e72546aaaaca9b15b5554e192900513e555461b9811b06f5551eaa38872aa9f26f492d8378aa8f1ed4a87551ba6c60a5404095470ae21c2c259848d0e4e1d04a0c951b06fa1904a8c8cff144243be8778b58aa9b35fc589554b962a01a4581554981760102aa3c295091a2d9a877d0ef162e0f9c5af4c3b8ae230eaaa2cb190c3a2c2aa9fc1b12a7d550e9f78b60aa832c6c5b18179247554fe0d485fc99b7336c59554e19cde5382a9ec383161154ee192839306b554e60be8e02aa6f20ec2ff86030cce3a8aa99c83b111a17d4300552f959e3fec57254fba9f62cd459395158b7e2b6aa7dd4cf163a52fe2e28acea96f45ec57653dd95ce45ec5995363852a12349ee9362a8cf207c11c837a9eb7207c7bb8f5aa6d7187458e536390760204a4f93ea9c1f1b144104d3ba6c607fa64ec30315d528d61c99514852b542414a42b5993a383c51a4295856a541441b8295011a3a8c1574bb997722092520c0b300810a5615a950528ca20dc14a952309221054036860302b620dc6ff4295852a0ad4a8288371a764f7a14ac2b52a0a519441b8d3b0102199c75186032a560bd42598491148201bc39a87cf062a383c14a823f05e147565909467165135a600a911b1ad2005c8ea936aa9232c5472c8b02a7270cc49c942b5aa120ad2978d2f1291f08cc1b9837b0732520aa2ac7cf046a1c229f5c88d0bea17ea15acd3b010211cc38582b528aa4fac30386f909661cd47df8cff298652d4509886f28df1904a0f53eba7d651bc6d2548b841e0d6aa37d3eb28aa11cc38584b30e6a51bc73986412a360df475f936da6da331aa37c70b29223f5c210948ea7d7124420a806d0e6a4faca8585faa7d7515439a849100da12cc20a847327d5519e59280fb16454fae38594670c824f4c9e8951b16cd4f469ea837d27a23afc66393eb1049519e2fe926d28dd5156239870b28aa181c25994f729f55156a9a944f896653dc5b342b59a760204239870b0966513ca2a82b51b4a181ca33800528662c4458a86911719519e385874b2176519c2da810d1c81519ea6194bf0d1a29fa85dc32927c9369685d90c72a42166a15ac2b528aa12cc3a584730e16))) (q (q (ReplayFast.packedGroup 6 0x47dea888f5d2a19425e1d383749ebf03b42308577003a3b9c7af88370c060abca3b4f5f9dce03b404084730e163d7c41d9097090612049ec8b670cca00648fb87350c824c349e951f7907619049e988190e161d2c9e88d02a12f03b47738f5f103220ec2418641010211cc385872d0e8e3afcac88cc726da45946d9837d142a284c1b98de718920884a3193c69ebf3d7c0768663212d3d7e076864108e61c2c24191f728ae4f5424093d3261a1cd47af8d72a61b50242e38994a3ef03b47738461090615dc301801d1ec201ac15780352a56190400f84730e161cb43a391a904324706a018cc6a35351ac58d5165aa8e21ba84ecaf903f62b924cacb4b16b21d9c4ca509789022d9a5e2cbc521393d5e16f82c49dcf53bc0764d83880a0f525e2d4ff07a926565a58b59212e3d524c4c23305e1079e30e8e4481e314bc29e880681db03c49b1883f0da602044ca80ed176217eca568bc503ce10542cd88b92b36417a0f3c6c5117103b64ca80ed01e24d8c41f8081207248d430183cb03ce218444788271042360ca3941e7a6c6265441f80f12072180c1e58151246a0f7c07686d30102262470781e703ca3b9c79f84909dcf166caa8905e9333224c6f44989a07248d4239870b133226ac3a18021131251d43b48b8b1ead265607680f126c620fc369808110ce2654a56959306664c324cac83f08e640e491a82af1dce199c4ca83332352005a4cac70b133226ac3a180210ed226249198f56931300843b4870b0e4a1cfc4ca91c113113b9e41f90390c060544157864108e61c2c3a18ee706663c2c1ea828d051e07a403880170a7214f433087090e7a515c7df848927e23d7c422940b29ca3d744d68c2127853b9e81c923522ca1b1466b4e3d93422654010899d23ee54ca5ddc9a11332262c4ca8989289207ec5dd42b59922424a076c0ed0e8e0ad23f6c22d05e10ad63f69363107e03c471e90390c06054415a953f281e1b4c38588670c8211cc1ef840900e21224a8c8db3160a2bc45a58ee716a536cea2489f119223efca9695911a161af40fd824e8fdb03b43a3953f281e1b4c9b1883f01e238f481c860302a20abc15a87ed066602043858db307aa3c2c4f6828d03d2516cacc80709b673efc6d9864108e60f7cac8959f1b0a2d7a71ec0ed2a7e4d8c3f6833301e220fc04085fb2b2612ec2fa828d07aa102415d8e3cab3f51244f88c911f7e5644acecf5d2a0e1af2acdc1e52aa103b69b1883f01e2020436982b5281e1fb4a9f80ed2072180c0a8870b055e4f7c3208333107e11cc9ea8f5f28ea0f7c1ea828d051e01c400b959989124f627afca071402379c6108ff51ebd03b6199883f0bf617fc20a8151003620842cd81e52aa203b2a9fd53f26c603c43f686d3010212cca7b95991b2a54dc0a88333107e540c3e5828f07aa1064184944eab334d8c078883f01024faaa9fd36301e254dc0ab87ed0666503c15a80810e9612cca7b953f0cce4bc2acbcb5f1b0a2d2aa9fc83f27d51fb615a80f126c6020438594ad0c8240e491a89a1132a47dca9f87ed133954fe9b180f1295a40e491a953eab2720fc2fd85ff0a060544038540fa6c620fc07886c515761ce49b180f1295a40e491a89a1010247dc15a89950c821c2ca078021133a54ce3d18a20a3ef010402191f6a81f03c49b194ad091a527a859c15707b90ad6396872701e24d8c41f80812a66431c0ab8159056a503c85953e7a7ce3352ac7c5390a7a1c22a07c6a9066620fc8638151091201c414683d5057e08f4a0750b388e652b432090b2856b4fac33384b32a7e1aa400b87cf056954fe33180872a0554ce39380f126c620fc3698473092210540378735246a0abc2fd821f0c82527c85993d928fb0ccc354945b0476005a859c9a113160084859899ca81f0a340f5526b866655c2078d5930ad612443699509097e01b420a85790ae2207c9b1883f010249ac43088272a6603c40e1940ea4d715aca84873128fa564c248806f0da61d2410f874300da12cc20a84bb0af2207c9b1883f0102560420c83d702ae49aaa99d53f06e9503e095940ea8fb54242b595930e921d0c25f849100de01b439893630da60204a99821f0ad615e40788571103e206ca3e958f104e070c09593ccab271cf4a84526b903e206c41f83d71e1617dc935945a9cc31da47308ce2ab1f20fc4448d870cce3ddc3ea4ee783f60dfc3da916d1dcd541ea838af2aafb2d7c5a58b0507ee3612ab8c08701120214a534ec99d922342ab5cb5b0f4a2d8aa72d56b16495076467875c9e030fdc6714a35913a2222369d363107e020419386d3146a143c2ca92fb080a3c04a584a35946a1cc4369856b0b364d8c41f808101d650741938489080a01c41ea8821051a1aaaa0ec3271c1d409e24794b0946b1b4c2b5859b01c603ac9169363107e02042448327080a01c41ea828d134217344cb46d3a6c60c9c41f8081146a143c01984050da612cc39e83d51bb20d841ad94d502b217bc3e880ef02360a342db94e4946b4d8c040941d246a20fc55584730e1655f424884b300da28d43a187490e62409cac094f728f9409eab883df1f7e515cab486b9175e324450489d71aca2bcc5aa902716b555c619383d503b65372ab4cfbf28ae2d1c5a68b4915d6502c3d18303296a55c2a99c1570cd254caa27c23905e128d625993630102) (ReplayFast.packedGroup 6 0x268237cc8711a162ff455a8a81148e0b3c5aa46c59e162f0a2f4c2bf083112ee35186a5008112466c78b5281030a54398808087a74ff45a740ed8aee00640ab8604810303b41e9862b01024d8c22f8631106e15dc2f484610c0a49b400e815b18762d9a040c0ed07a618ac4e285e901021b4c9b643d3852a17a4076860707a6205c41f936308be1c9c2d8848108e61c2c39686c487a717a41e9849126c615dc2409162892303b42f48081092215ac97d84bb092215ac14a85e907a611cc30281590df222e440e84650d52520237cc72d052912461e980ed0a1e12cc14a85e90c0e11cc38584910e5a15dc2d886c5a97a511ca2b8845140e379c9e78f550b7a2c821e9c727052b17a404086c5106e1be45d486c50df217a414a80ed0a1e0f4c24885770e921d0c20a88370c0a18c40408cc724da318494f4cc7852a03b428783d3092215dc3628837198d1be614a83d301da143c24885770bd24db2362c0ed0a1e0a541e984910aee17a4362883b22c51b1607683d30d8a1d243a184730e161be430394571f7e512c67f94b5142621c4a8695112a0210f46c246f9852a03b428783d3092215dc2f4883f22c51b1614a83d301da143c24885770bd2181c239870b1ad220ec41f94190d8a510ca2b94712ac61be421094068d8b1c2c23983d3052a35a407686070a1e12442bb85e928321d1c41d883f0d8a3afa6b4c29507a603b428784910aee17a48b14cc7a47a22e2362c6c5198d35461fb8b04978738f412043d387a6120cab746c5a66a52f21e9c73d010203b41e989c50da620fc2f48bc30be61b12369c83f103e17c489e46c58da6120c1e98739107e17a4040860502b21b14199888d0112021c3ea46c58d8a3d1a369c73d0da530b6202832729b91b4e39c80ed29da0f4a25dc5f317850f4e076873909061b4c3a082950c0e1c2c1e994bd29c6434c1e543d38d8a09aa1e5c84907ee4a9a14ac4bb185a0a542f480ed1b0612cc73984bb107602044448827238a4bec2ca862d097e12043a48ee702b2055c0e1812b29060dd4a7f833307960f4c04393f2897712ec41f8d50897712ec6a8c48126c512ee2f480ed1b0612cc6a8862b25f615ac040863b178612ec24081590be6055cac0853f06660a346b483d504720aec1784d838e7a0a526a8c743052932e6a5883270566360a14ac0ed0c56181c239870b052a123425994f729f20a54040883b0bd2471214ac0ed0c5615ac2f4860708e61c2c14a848d09663efc2d894c2852b0a542f494d89777011402085b6852b2eec41f848105292eee24080ed0c56123497d856b0bd2181c04084730e164d8c36987471f7e1be45e1815917760ccc14683d507be565cacf944927fa27c4648959c978718146b8913d066a52522f4cd5101da17bc2f685e90a1e02046d98e0f0cc6198433293c709661cf43a487310b6a48f492d8bc319722b1c192929e997318fc0358189031650e41cb8cb8978738145e189c49c0b18fc0c58e04a78f383c33180ed0bde17b42f4808125f612049b1913d1ae20cd4a394f5f95de2d6c5a48b1516062b640fd83852089383e6a880ed1c1e3d7c31593c3911e33d49e651c195ca2c847b78af89ebf35446d980ed0c0e11cc38591c11ebe1cc4a5151c19c1e03b497d80810bde17b47738c2d890230b2707cdb31aa203b42f785ed0bd202048e089c51c1e11947af87491dce37c494fd5872919383e07685ef0bda020470751c19ebe36cc6a880ed0c82181c239870b0e621be47df8ff5296a284a7afc73d1aa1383e9b18d71227a0cd475a4db38e8635467af86631aa236cc70784730e16120c32093d30b8e26545b04f5785d20b943844e3d85ca3d5a6d9d29f010203b42f685ef238227146a88f5f27b22f0c707846508be17a432084730e1638f439687471b662d849e38325158d36ce3208db30b9a2e1456f4db39f7e11cc6d9959122ca28546f38c810d7a20940f6837d2aa52f0e2048bc2a53f03b48e089c51aa2199c3348891097600643e5929ea383383c6a880ed0c82181c239870b23822d9c331848327a6171ca2351c181da143c707863f031606240358d51003e17bc2f686410c0e0204239870b1ebe198c71e86f90e5a1d1c10c8e0523813d7e7078b669dcf0cb489e4e3d89063542707c4811aa303b404093630a1e17b42f486410e1635442488e0f0e721c9c19a8333293e38f26a8c5ef0bda17a497d8d71227a0cd46a84d7186660a341ee4d519c82021ca81947281db0204076801d003e15dc23084651ebe35c46a885fb0bfa52b440c883b0e86120c3a48731283250e4773808b27e13d861ce95849dcf056ca1a803500d645aa6b8c83710ce180c1578821079600d26a8d3c301da11847af8577003e0074239870b1dce354441d95370cd2198ca958f61006a01ac24184810e921cc410c8d711f7e515cab486b9136a30d4a5195452ae655fc5728e7d15f14f467708af2a353556467194e49aa33b9c9e180ed1ebe0204230857708e6120c3a487311f7e190438591a910323afca288cff1fea28549e88de31aa2444a8d4c6410e1654ac8d48ff52af24f429f8c70b08e6120ca3c801f0e6209049399436a7b319843328018a7ab14f43eb53d1a8ae28545098de718923d545a68b491e022bfa9e3d165000a28546f39512a7871d0c7afc0ed0aee3d7c240936da8322d9a986c0352a51)) (q (ReplayFast.packedGroup 6 0x3854227896908f94cd651093350dc94db63da89b91426363c4379335892651ba3a8c76f1922312453d8f5d1be6359419e87508df307ec6f9458397623efc38585cf0df251244f889f71922233c5db858315822d545a6950d15e6562c8668b071afe363ca8383a9084629ec74d85272537385435e87711242258c227913709b22f2a2c1c5830e162ec4a2489ef184227dc5db89f1189235543da8d8f2a5a124c320941f253620fca70529b8c8215ac9fe91f7919e31246a2936d17b1160e3858bb1289227bc61089f1189235543da8e6f17621c2ca2489f1189232446aa86f90b064a6c41f9511292637ca2c1cc4919220c5c1968fa51f0e47dc2c18b0aa5371c2c5d8944913e231244fb8bb71aaa35fc11087b52a5a233c37c841b1f7e0dcc1bd83a70212545c9fe8d650ede4cd26aacb011aaa2d1a5d8c74117624a6c5ab873916ba1e8c41b8b6302f2173c75e870b26b22bd294dcbb1106e20fc385940916a62d7c58b87b50e722d643a0929b15e1518e086849d00894a6e73783032536285a98dc06f263550265d894090e721d04a314fa79f4e4324a9d54638d9e1c2c41f88370b9e51ac5ba9463104a52d61c6838f159151ae41b883f0b9e518c412838d2135518e67f946b13e227dc4f78c49119e2edc6108cd5280e39bca86946315c551ae58a8aef1cde0e34731540f8f6a2c4aa04c741176220dc41f8739281d2ec63a08bb098fb038c8c64bb1a8d62d8463e86cf176252f43618c570f2a50249ec9477967216f45954bb1a8d61ce45ae8af506062d845ab87a30e162c2497a89f71cf21f8c3b28bb1291951aea3b946b162e1ce45ac8cff084239bc50b8a1b1cf222dca618b050e822d6463e870b15e20c0c3f187652969530e7f2874115e152f639c94bca8ef51dc1928c7d0d9e530c3618c570f261b443ca8ac727b2485c1ca94faa9871ce4a3b94bd98fa52d6a7590470c5e4f7aa51ce6f161551de3a09476a90739bc57b54778e7251ac63e870b19fe3e6ca7594492a9654b41ef89f713de27ec73c8c21116e39bc571830322621a04225546b8e7231f45d88c57081653aa773c9cb142d31f63a08ee718fa1ce457a8b6316362d745ab870b02f250e63d193589dcf1d0439c8ee716be31f458b8af116b21da45a987ab0e164d661f393589dcf1d04a3594390e721b3c3859477104a0df4773947aa9030404020547b96ce2dd45315479864a1b741af86a30d4a537aa3bc9ef184233fc737546b8e8231f458c94390e721b3c3858ae328d620941be83911dce2b345868b750b7a2c2aa35cb13162a1eac38585cf13e227dc4f78c49119e2edc610887110de518e58987ab1542553411286970ed2363c71b875b1c2a511c22b84ef12c61362a28c6990dc92dd62b58b74a88f14a429389d91bc6363aa1ccc7d0e721d04a07d433000a552c5898ae315ee0e1c5c192b7a56e27c2a04c5711be14f662b580eb27b14ec61f6831907753b9e19285711be21a8c35286c729be4ec2367c6cf052931f639c8bb10da21b3c3618ee704d650242898b670ad631f42cf54098f3a1014a58921b00d60adc1ca8e0701de15ac6f8540799fe21c286ac8cf0eb53b9e39c8bb10e821d941d4870b21aa33fc773879d0a0e144ca7a8f9b144219042fd85711f36209451089f118924fe49ff91390cf60f2a773c3a921aa3b9c15b82c31c4943565b08b6315ea54f486a8824a8074bec69b426380d644f4201815904c550062709234a7e7054420c53f18cce4a8a952c40913892ec639c8bb129da4f7a8c5c42f2315434e19983dd05e2055c00b4e07866a381a7b2caab042a27125d8c7390e162ec45b08b6321a62c2419392a50d461a94363899d1eca27c4412837d1f6e038c1af4f6596ae1a5c0bc8b5d1892233c71b8f650c0e133491a52a584d63f5a86acb5716ba1e8c34b817914ae2b144f889f71892233c73c8bb71c6e338c7b2875d21aa1b9c0ba84ef2549434e5ae90d3256f312478050d38e1627c441283870e822bd25d8c7390e16173c67f90d327e21a345d886411fea28545098a171bc6233c73c92b7149e2a245a98b5916be4bac2488cfd0ed202943ad875d0fc21464275845709b207447d152b78c821b1c1938cff0e1628841be835f0e821a8c3528a4106fa48825d8c81b064e33fc95b8b5916be4bac3b493631762106c3038cfb99f621c295bc6c70d4a1a8c40d8327256e0df490d806f1a16022404280870e8251ea95bccff0e16206c41289ef184221c420d9363256d4fc6869950929e14f6697d859e9a170c9c0ac8d0b1761434e3a090d2a7a715dc2ff85fb02a2137403853c79c622d6a9b6c607099a17ea869c73919fe1c2c77390d30d1a206c40e86a5256e05649b183dd227a0f5c320827d05220f7c172940116b239845af536382b22ec489e83d70c0a4bec0c585050c7d4ade35286a3103a12ec95b533587be4d7293ac27d07a9434e385873921a63b9e77394f4a1a7434c385873924ea085c19989ed07aa0f740be85e8a54f15ac942d2fb0b2d49d64f682bf29ea3b9c7124b9397260222869c0810db93b9e20d86f891f7005447d4ebf903e0f7271ed285042d35a69b38d689c1f44f497d4e0589be00626d9c06f24e9360ea6a82629ad312ec2dc46f99f3651244f78c8118421be2685c6050a0a1014663cdd907b60b9c1484ba9a5d6208436e8577041a) (ReplayFast.packedGroup 6 0x2ca22cccb3301f62cda16bc74705ae2ec45b0859915ea2d3c5ab868f0e160e3441289f11922253c7d895188b331d1c2cc55298156035a2cccbb105ae2bd45b18b4f16ae1a3c5b09529281a0e3450389f1192224ec4a78fb70ad6173456f8b7516120fdc0fd834b018a35043038598aa6f4b5c14a551985ae5462a99c007063e072c1dd952d8782107c0a1552997620b5c5a78b6119021d1ca0655178b0e26e2173c2e707ad544e18c8dd49b5f17ec6d78600aa070a2c1ea5501906e53fe3158c8f10c22f84750817d218e46322c3cc911276161c4b054f9803603ba16bc74705ad53d66e98335104153be2b58596a9c70f841c18442a8cb2c3418c8afa82df05bc0514065865e01929b6cf9515ed418e53d8b8b17d931ae3108783108916a6201820f064e0d6a293c08909c1124662f8b1285af2ec416b8b5316962bc463587650fee16a441b87910f1e27143da849110de28546f38dcf160a411c43244918b5231ac3c889c50fee0b5c5d8870b0c82480c24885270ad65192635c2d717621c2c04085a920c6149c6358fb18ad618ac2cb4c6b96a62bc467e8221162e2d2c635936d1609149e248862b05aa550a248cb1715e22d2c5938b530f6a1a3c55e8a89149e39bc50a8a171436379c49e8de31f6222dc6b389ff092235fc9dd8b050a4e0884aa1865115362e3c56d88a507160f946cc506385ae2d4c3da85a9106e02045788bb11696418c3158aab05aa2c149f781fb06fe21bc6238cf0a0c70b5c5a987b50e16418c4378a151bc612442498b2716ce17242b88b8515b54db65938b670b9255524c2c98529c5418e32082d714922c9a2d4c2d717622d2c38585cf16be16a4831856b0b9e1c2c2d486410ede2d4c3da9293162e20fc8fb936d27dd16a65a987b5157a293c2d4886f1bca1242831d063164d48ce9198dcea6c70cd49b143ab88460eaaa76c7bf092e1b92a75c42f085a23eaa71cb8f0a9206ec34554d99c9a2e2c8f954c3a5f615ac075859aa97b009412d540993e227dc4f78c4918322edc61091f31b8a3fda99ac641283e4ffa97ec005162141ee00a907a8a37146c37252758a9e145292ad04710cd463e4c18548a1a7171c5524ff78c9e19445c788a51db7188c1fd88489beb08943e08e8e9b0727ec45b89f118920fec92a8848983331246488783231e4bf255ac03d00761baa4a7c70b08e637d414a4589856630621d5c62723990e4641f90d285af0b5c5d8870b07562bb45a3894f0b120e445aa8d8310e6285464092608b1327c49304391948e2a0455a8c91189237cc7ae8d451aca07e423984f902ea3b6c50a8c81104a16241c88b2316ea2b5a76dc8c110de21cc2129080929f2d1c7df870b0b9e3b6c4f8894f16aa51bc41b862b0d5e1fdc04082d527f5360e41b841b2a1e0c942038dc112f205640a88be11556271431582b31b053b6e320882507222b5c513ca3927f5253e3b78a47156a324462488cf1be63d746a28d65055207c427c81751192017c492897f0b4e2f643b087bd07ce0a1a2d3c523230d0eae16b8bb11f7e1c2c2e787b5266a0eac5158a990b4e21bc5108cfd142a08846f18c811b1e16a4579838f15922a6c4a745a990de284c4678c49142a379c9458df31eba35945ec84f9055205d42908ff7230d169e54c8a650c82169c22c838f159216a451c894faaae15ac315922c8b5327dc5db8d7f04422a6c3268ae688b31ed44128c1d13e227dc4f78bb71842363c5fe85270846067403e88d1122625cc114845903a625822d3c641153228ac3da8af30b5220941be88f71372363c24985a7283e2b9a47bc401103e20648fb45a993e227dc4f78c9118922edc6108df31eba35146b28d8f1b8a2ff415484f902ea26da1d5cfbf071a0eaa200cc911892499a1d5c7b5066e173c4128c1d144227c44fb89ef13f631745db8c21116e363c1d588430b520144027809700a60264715844b064a39bc0f683df08020d6c4a783950b9a289a2d4cbfd033a149c4678223044a00ec3da8e1511a224844b98e6f08b216a44b043ab904a27bc6108bfd13ee2edc6c789f113f622dc3da8c1d04460894510833724ea50242b586410b9e0eac5608e6f23ee20fc55043ab833a149c4678c4900763854468892112e611644b083ab0b5323dc02e82871db5116629385a908b2126293acbfd033a149c6488c15044608943da8d670836233c01d83370b9e52f45c7809701322b0422583251cde1dbc1ef8aa10eba20fc93a54bd919e312401d80ff12c223dc1d5c3a907563594a8648f792c6248447b5409904a27c46248c910f6a2ca45528f5d1a8a13e4a04533597622bac3da8fbf0e160e344128a2113ee2edc99a93fc8b070fd422242d79762160c7df870b05ae2bb45808b471d3607ec1c38765104a02044f8893b19e251be2e38b2299e320dc315918d10ce0314678546b81aa0fd41a542d78f6a160c5d8870b2a5a190416b856b0c563b643fb929b8102165a16bd44913ee2edc6bf89ef18422ff416b87b52a5a363c293803b18ba27c4467893b19223e6c7df85cf2b2a305494d8a9d15c22be470a8e2d0842359c490896301fe258447bc8f7001213643ad87630ee644da94dc2d7033a149c01d8a7b25362a6457288cd00fa359c460891301aa00b4114529b94f60b5c293907508423a6c0fd929aa81320944f78c2113ee2edc51086e510e2)))) (q (q (q (ReplayFast.packedGroup 6 0x20843ff846f00321d4428a8747176210141458bc48ea317bc70745f9810656043318b6701065604440866311221fdc04087fd052a1c2c9f789f1192231243a385f88d8b31246488fbf1aaa37cc60a8a5f0ea207ec54c45f98cc64fa43318fd9065a19a4333883b1aca37cc6a283df03da181c1eb81970bf2054428a80710d8a0a2c7c4558181061fcc98b82949c2f4634502835f04124bea14ac0831076385c14a94ff1eb1367ea6480191b3d0a5670b8083052a3d62a8ec7cb2a1710dc4434f5990762d9ca7b85710cc649942d942959c2e020ca7e82951fb129ce21c911a852b020c70b94fd0e161d1c539882527de0a54a244a738106385ca7e856b13e231247c38f590c0e48b4539429594e60df414a851101d24b5c3cf54fd8ad620ec33191c529fa41de33181af0b65385e0418e170cc62d9c0418e170cc622443fb808127de27c462490771fb14fbe3858a730e8e2dd4a2450778106385c33187f7010251ec7accfbf0e161d1ca2489f127d23d646488f5d00562bdc55087509c2f385cab98a3916cd385e04190771c2d4f660598110a0ef15ac3fb8081107651eca7b859d0b66128424e91c50b22290270bc08311221fdc0408e1713e2312449d93d927de41dca61cf872a8a3d64a0553ef907634dc8c69435035647129ecc93b1892181c7c39077969a2c6458389ff0e8e2bca70bc70b0e8e512262ac06b27b12ec6a61807096d32cdc9b58c5f1619116621a9459003200544e941038206010216bcbb71cf21ebc74782cb0fc5020e22c8bb1169e2d5c34782d716ba2d84041874b04861c2c44d87670f462da4584953d25ea453c6d38c1d227227dc0fa85471cf22edc3f18e3105f6113c2e3847d121b24344b34b6996c2253c7db4995819e11ea4a7c62b0ad620dc4328861080e411c28885070a3b54ac8c64459976211645a58a8b0e162ec422c8b4716962da42b8851d142a378c70b8d8e8a3b41dc63744598e162ec416b80830a3a2d64a85845915b6547462a876716a620dc44d85c9164e253c43293ef0586265423992a6aad3257c5fe551d8a3a0b5c041845915b620dc44d886118ab18aca8e494f8ad61eac41b82d50b3612fc857894f18aa34da7d1c59b1f4653baaa9d0af0b35243648682289f4742bc8634d7795ae172c591451d88b2542c041883717620b5c3a582430e16173c7df8cff2b02554c5408a4716a22c0456b83890ece20948a791391b4e28844f88d7709e614740fa88cf0aa63a5c4b0918708a20c747d15553a142554c97a955319fe55a2ac0c459010618acab9c5c70b9a2b3aab7c5cd15b13e162b885ff0b6602ec01a4d7793e227bc4678c211d2e33542668d76944f0564044445985ae11645ac876716a633fc5d8874b0096253c5138c6f0ae2550a513c2d708b22d643b38b5319fe2ec43a5804b129e31bc32090072a85253e385894e88b30b5c67f950b0e16289c16b956f0e162ec43a582432a163efc22c8cff010655cc3b282c31dba01c42888f852b0155ce16b889b0e162ec43a582432a163efc22c8cff010620dc3b3957310c156063b38f7f2ae653baab7c2d719fe542c385956f144f2c041c18a210c82289aab7c2d717621d2c041950b1f7e226cab787650e16090c22c8cff106e2194ab9c62b1efe3e1638592f5070627bc60e9139184200ec04d8f84aadf21a4315946f0e16090c22c8f7f19fe1c2c97a9569870627dc4f78c1d1cf2308401d90831f09116667f8ab9150a2d44581838308b1253e50a8a171bce378c73c894eaaaf0afc15d8270940716f457d494f8fc21504385868f0f56253c501550b81062ec416b874b2a16226c41b955710c22194823851128f5542e04182d711362ec43a58571106e555c76c886110ca3b742039047178e542aaabc62f138a411caaac20f2a75554e67f8ab9150a2d4456c838f08b31164510554d8aa2130a928c571064a401c54d90050cc219945594f8588b231ba041cf8505ae2d745d88b4f16c61de45ab944324a22c2404192f4a4a33e1416b8bb1288651a47c28bb105ae510c3a5839f1fae15c42e38b2b274e48b40749250aa6f4b5c97d54098b822cc299ac56b245a03a45ba9251aa6e4bea8e6c5cd15ad41de32090069fef16a497d4fa18aee15e47d04f8585ae2ec4a21874b0e1655348e68b49168e1eac7c28a2106fa0e3c1c18ad515fe03a4025907727d13e163d58b4d14fa2ac452193fd1f0a209497a8a8b06fa555c57f4f8593e227dc4f78c491cf230843c0887108463e147fb51cd8e1647345a88b5524a24cd441285cd0b820df41c18ad71662555c58053358ef227c44f78c49184247cc422886f22ee21cc31086230f66109474c52518c8249449fd51cda39a2d6c3d59409160e4bd44fb89ef176e30844f18493266a21baa04d1cd0e16502441285cd0b820df4ab48adca813473434782430e1627c44f78c911842253c5ba8add071e554a8e6c70b01f62ae45258a852aaa2c0c1c1882513e227dc4f78c812812312460c8bb718420b3c66591f31e4e37148e6555581f61c2caaa88250b9a17041be8ad92ad31664aabc0e9009641daaaac0fb0d1e27c464885cd129e2dd456c554d85ae2ec4a21959517620b5ca21954d28dd554e5ad87ab15822a34347845910dd55362e39518aa8f0e0c565553fa4da12746cf54db8302060c1ae4ef79dee536aa8ccb2501f6) (ReplayFast.packedGroup 6 0x43ba0ebc26d0e822dbc1368083052a1b3c58b8b5910761c2c5788293052e4584a478b2703ae50948c685b310aa4bac410831709be2c14a848f8489bf0c0c1f0810915b627d464990e883af20ec8b0948f164e2bc458b8b530d2e2d6426f87d5223a400416381d7160a37c419292cf25d5075e59a855516a61e8c34b8abd1512293c18c837f1026075cac38dd5083e125c4ec8939119a36e47ce8f990ed6230226fcb27166a15545788b17011e14ec29b85310bf618145bc863124da056c701801b048248841bd83950836204c582429796de2bc4149829504da020c58b8b530d2e1b3c5ac883b2b5e41dc59a959f052e56ac3fe85ff0bf6137ca628b27286a14ac29988210aaa2de4363881329822c12149c29516de2d64136808306062c5c5a986970d9e20ec40d8553103e15e42bb89a12a4e18049d595af2b420a4c4098b05041a2ea40f5879306d2485a409c3191fca1b4645b88128c0309b4367881b0aee2dbc2bc89a12a4e27142b58b270ae2207c0418b53052a2d643d18b170d2e20ec38591610da214dcac88601160a00d418c88672b0e1d945de46d1a2c21b3ca9389c50faa3ddc368820d10ce3b2c01a846cab6b04141bd499581aa2652485c97f121607faad7c41b275556b65e989d4ab57567cad088faab0f413459a553985f61ebc71f55278f2a082c36e5509938a2164968c2150db92dbea848b6ea3eb2c4c58a8f598f4656ca5b7cf5901060a54136883b16de45848fa8ed9188617ec43f853720024b44ac3953902fa549a7c2c83b18863e14ac3c3252b554b4614a8b6f22c2020c41d91f50bf614dc8008f5904da3b6443f8c432b5e1b3ca4787a10e1651244fb89ef1cf256b4ac387652b6656c46dc8b5128464b4458155b3962a36e457155ad907617ec62185b324da01b4ad691c8a3eb020c41d8f59052a09b43678b6f22c2523c8fa55b195da1a5c5728ae715c21554a8955ab90ce315c36895aa9cd7315c43386dd057e10425b7cf591cd60a54136907716dd56be3a0826cab5705ec1b055a38426534a735c2951eb2020c13686cf0e820a5e4e287950c6218bc41d959f2b4239ec6cf831310ba567414b94c51cd541de041883b20ee56ac2fd95a30b6556ae0419077107618c42d9926d0c0a568e77a883b2b4204341b78e0517820102a47c62b0ff909b6a84829504da45843a58f59010620ecad58c430bf614dc88e87d52b5e523ca9c95a31c0556be41d85fb188616cc936806d09c256b624e94f6ab5709b47ac80830c5647d65b386310c5e46348fa55a9965e2ccc74b95a796621e8c59955a5881a5552acdcb212b362c8a136c2951eb2020c41d826d1886567c6ff803502b6568e76e886684db3d64041883b04da2164442426d852a020c13695a1886e4eaa136cf590c6218bc14a8083107609b4acf8d9ea0ef41dc77a559f88724eaa136cf590c62020c41d826d2b3b023400e84df02b61812136c2950e963d640418e7b10ba02340408631138a20eca6288211ba61aac0ad81e903be1814162916f0a6609b4261559b8f463a5aaccc5c71615565e0be8070a9c72bfc3478b00a5430c646a783e129c607b41dd82f32541564e4e2885d2aa956462bc881f0a6e51fc2fe820d2619562e86484e0ab0f561c41086dd065e380c0358216ab0f207435186a5272d560629d853708e20222968c6972a25463641d853b25a13d668c6829501063d6488e883b14694b3e1bd88558176215430285050bfd3d668c68f59010620ec046853b0a6e4b3c5b386cf0ad61814a9fd4350b3953fe3d18b149ec71a5c7b142978dba0a5c1625425907653fc4444a7391120bbc539518d852a50940414f59a31a020c7ac8083052a463441d8889110a44742b5883b0a6e18142fd8dff296553fe177883b0ae241dc2d98bd125a2496aa7ec10f24b54fbe0d281af02514d8e422884907ce49ba94dc6290c5a15ac8fac83b0b6654fca7b518d913a0a5639c8294a31320ec21a80851f1315e49b14e0f8f96553a69bc61d16452ec60be84169493141430247ff9a6e46340d594348ffb34dca1a918c852f1a9414b42958106292414a889110764c843c8c9c50f22481214ac295010629243ff86630cd2199c41d8bb1064e2d9c3fe8e0e97632d7c5a5876f0e162c145cb8a07225e2ec23ffc08310761ffc52444f99922312446784f894930a540418a491f1246248fa8eac9f130a540418a4911224a6a524c29501063e247ac87f314923bd45b34a49964e22045244f89852a020c41d8f892536471475693138f96221a94dc83b087210dc9f888fa9f131c2c14a8b5f16962c5c1f38d65140e24f46c2847301061fcc7c48ef50e8e2bc44ff947b1609462641d91c49f131c2c14a8b5f16962c5c1f38d65140e283445b893d1b0a11cc20d874715e227fc5828b7515b60e2c6cb4bb18e8e2bc2362c32d1c1d17e658e8d75166d0a56041883b0bf20a5436283271762199c3348e0f88624c4c97046c5810617e43628f589aab1e8498b46c581062ec433486670bf220eca7f82950d8a37a488d46c58e16020c2fc874729fa51244f88c490ad61b1457f8d41172e2f16303876525351b16a2486c513e12ec6041883b052a1ffe21891c489f335147ae8d650ede37cc01584f907be05d415483d5118209f44bb875d23121d823fec3270106220433486670fee02043fe883b0ad6)) (q (ReplayFast.packedGroup 6 0x284c7dc9509872e2c1aa70c39716de18741cd80051f8d01ee03d82ce901755b440554b38aaa3e547dc8a12a90b075c4175105864a15e42bb91051f0a34d2a3cc0b502f603baa13c7111be53f1e7e39426a87f50fc5b18adf1612512e18c8e6ca87f447418c943ea23b2bec88e8b06a86b50d4a2585c914722b32a25c39b000950d658594d1074a50d2a13d427161542965b1950d214950fe0508f75aabe281c47f85551ee943865898b5516ae543c56b90e1092150d65948b2b159e2be4aaf91b92035509e5948b2b163a44763268f9690172c4c5aa8b5727f63e5a2d2c5130a16202a0ebc5a5106e075c2b5862b0a2b166c85c859683af075c39e851498d32c3458e83b115a114560eb87490a2a16940eb8dc3111e3e6441b8889087233d45e8804d223a14dc2988c690c5e4edca5986050aee5414261541996222b8c7b78af6a7db2cbc57d8f6f15cd4f8e3b38afea76f37fc89d52fd95fe3b84570529ba84e2c9289dc01d0af2472430250ef872e27ca634c837111e22244308edd21dd2ea641b862f138a411c16088628a2b075c39e851495870434910426d906e3dec13690468d871cfc3678837072e0c9436185790aee5214192820d15864cdca3c80e518ad14560eb8749175214542d2913b106e31a289dd2fd22762c6c5848af519b60c64846513b8d8e00145868ae327da42fa5d4c1d70e9214540eb8743287114560eb87490a2a2d1c5ab81d70b4a30945a88b1315da2ea49fd8cff0ece448228ac1d70e921452877d43f1b5d31a62b885b3052616c4233853309c201b4317926d188514560eb85a5175214546344ba9864a075c1cb85a5106e15c45638ba90b660a4c0ef846f259d14563d183970e1644ec8778ff3184a340419283971f7e1c2c7378a151426285c6f188cf1cf21b94373849304422fcc28a8ae50b762b9a28ac70b060636e43f487650a820204261811906ba21748238515099a566c2dd95a8a1df44ec4f981ed21dd44ee5868b1b16222b8c32683030ece4f9a877d0ef15ea2bac7378767142a379c5f450ef9dee2d3ca888ad527c639ba77bc7671dc244a45f44c6983ae1694612870b162a2d745928cff1cde28546f18d8f0926507c9eb4c25906e22549db89c5184916960eb873d0b491b0e39f83970d8637c22d2c1d70b4a2d547cc8b5116262d1c3bc8c69160243bc0494c698b4a2d547cc81d71dee31a4589874916a22d1c3bc883b0e162bb49ac923b0f422834442888d116e209c20d8ce1266a2b5a77bc1d70e7a169477b8b0116aa2c4c0eb956d1cb243be503893d0e9255fa77bc1d70e7a16945918c691dee5622634c1d70e9216945898f9916a22d5c5aa8cff0ed21c2c9ac8aec8b4b075c39e85a4978b1da48774bbba4b60054a1546c7800a2bda2d2cbbb0ad61694a1a9419255e4a6c2cb45a583ae1b1c7cc874928963e6436381d7177616945a48aff16220fb418c874915d615aca708a07141a0dfc181893d116e0d1422589f5018a06d456a8a1d18d216722d2c1d71f321b1c5dd8749178a1de438585a515c62bdc897913a8b4b075c3bc868f0e921c2c91d902d140e28246f38de31cf20b5c67b8c73156a542418c8dcf03ea23fc2af85611156244c11485a50dd5542657092251b712f1658a8aef160607ec2b5837f1cfa2f1482254e58f2e0202a70cb110ad651845e28092977750d40eb86c71f322eec7e1544b96322d345798b0728ae39f25ddc83b03ae15c42d9810d021e16c4250849d24ca496c5dd8827086e283a7e1c8b31f861d24385944128961de4a70954515c62bdc8978a07145153863a485bb205b2bec18c902ca8972c5457794e5160607ec1bf9044a8832c94abb8b0aa86b075c3a48f990d8e43aea1c94331f3a50d48758b4ea873552c5ae543581f655d2a18cb5b0f562d8a98dcb490f562d3a942cb1916522d8c56e8b072a1a0ec2339c6a50ce5444e0428089010e367a47bc04501125532363c8f70ad6075c1cb832522261b3c39f86c326364a12361c6c70d8651e2889c32503ae0e5c47b856b1f32533441d8ef710421e5c6e9808118aa509435581e503be2fcc8898d13087203a40885425864a20ec410959d08de4e241498c6091ef075c39e88f6a5a705fc7015223802e51024f4c329158523de0eb874911ee2d343478f9916b627a477b8b630f5615c40eb870b28ae16c424992231372324435d81ed17530e5c5d448f793d23bdc7cc8f9d11ee2d245a787ab1f323bdc5a7945725253bde0eb8749107615c40eb85b30b623bdc14984a1093a499441392cf2b1650c2967ca4114094b3615c82bb06c123de0eb874903ae3e6438588f7289546369698844a1df4d645724f9d9f3a2c6a4f4cf9903ae1c2c8778b1916522cdc2aa874915e62d6c3d19457169a1a3c5608a8d14a60c0c6dc89d913ae277c6f38de311fe233c45b90671ace1aec74783210eba11e412389e9076a05b2877cfc903ae1d247cc94570e1635f66be90e90b762b9cad39358a1d350e457250778b762c927ced57b162923de1cb88f69f331d0c0eb4f8583b2010a5dec7b529c123de3da832511ee26e45098d7f17fa088420d9112975328e44f94b6f96522c2c5908b2b1e2e1dbc94948138f6a2ce2300d405169d137e2de8b24852f15ac3158ed884db1e4c317886083af09b43a081d6852717ec966860483af2dbc14a81d70e16) (ReplayFast.packedGroup 6 0x3f0c4174c69943a0e9441d857f1eea0c64050888f18d23dec1ef85bb15a207041c08d3f127630fc4ab93dc98d3223c19b85bb166631a420d88870f423f1e61f93ec9eeb190419b8b251eea2cac2108f952b16286c45b8fe5073a31145724f75874a4f0c5944e0f911e33d264cc01713a515fe7e48a1d0afe0e9432083371d76001464c8e0f112a3c1a707cb3729662d8a64cc337214a00460028895002115fe1d28b291d7615fc9e64bbd912a32622bfc895066e3c1c00243a59f920e947078bbd08b60c6472c94230aaa2cbc69387790afe5172707c3a51c1d395628685509c1f29c451b8b1d164a0cdc1f38843290a46a45038a090ed21e8c6f389cb1ec639841428d7b12ce36d49e68e5508b62c821d2c843074a55147e3883b0cce19a4449951d258d2ef618c8843066e39642aa936b1ee90e9642183371c1e0014a1f83a510860c645de94c3066e3d2c0024e0f9076199c3348e0f0e6e3b12707c8930632210c19b94c3140e2804506893d11fe22dc707855526d62cbc7ba89ff1e0e56c2707c893066e0f9c59089ff2b623c1c4498acf07363d0c20d8e0f110d574650a8e6eab9f107c6eb55cd8efa07f45f448c38f7a230a9a6c10f26993cee3b38f3a82bf006c0af51058ae24412561c01b158549ae19a926aaa4718aca9154af8cca52ba9bfc43726fd3cae0d98f2aa7a720fc9e955cb907e3e2299dc7cf26754eb61cf93aca523155c94852bf86624afa987c71d05b93b968ad8ee491ef00fc47b415fa61e057a9efc83927bd3aa63888ea895870cc456155398e1a54e216bc70d05ad49ae40e926a998f0c9c6635523aa463ec29bfc7cf26fd505e35494169e57022c79552e980de4ba2ae0c70f1b8944d619391348ea31a6cae046c5907a1b122f6c5ed0ea12e4ea3f8b929beb1c446fa40ed907e03b265cc06f197142e62ca90b8a94306cca50545b8666516a9b7c4a126dd4eee34b93baa75b15a49d640b9863202e2829c83720a53c5611f8f14a4a30e5492853f190764fc26b4c81b1ad152aea55924298b70ca462d53098ade4c226d1c6a91b4557262b492ae80c71a8403153af8b464eba96fc51325bd4af635292bc957f15bc55f504f9072413a7b6c23f1ed9549e35295268b4f13b42d34e07907e381a7adc81b1eb5412e41b904aa66f0ca499b4aab90722aaa8c3c4ed230d397e3508e5ea29316b48a440618586018272cc3190c3a457472c55c7812e026422555c18f5e089c37355bd8f5a2e3aadbc4230f8221daacdc305088d40ce58b85c116193e868ae955e943b2d9c1b3c36703ae3a02405c4211cde40cc6eb4367943a202c7d093cd0ae2310c2d980bb09762b1c1b38cf2a3a711cc02391d2a837216c7969046a09b51e46214fa1943a202c41b8fa1209a15c462185fb28f20e5c19295791a262b1c102846f0d5541367d08a1d101620dc1cb8325220a310c2fd882128f211bc35581df06bd3e8650e880b2b8220dc7d08571188617ecadb806b24da16ca7d0d5bd10163efc50e95c1106e4a7c7f98cff07363e8462185fb1bfe56dc035926d02b606ac1ba8317209a2c4c586941b2b3541367f9904d2b1556deadb886702fa1042adbc5070f35287650e95c708b6571cadf880b10b2271441b81d7279a15c4adb820b28c716cca3185b0ab8f5704ade929f03ae3f52ae2c319209b1084737904d18d14a6e210929aab6f15c436c86a30b6616c425095b6ab871084ab455c190162254adfc1d7105156f640581d72b7156eeaba8b0aab73223c4144c6998d22beaad7c3452a2624e2aa6c8eb0285202ead783971015427e62f91b9213d40de5949037160d50d6a2594e12b562c2c56783e708420704ab4480baa9a15c440581d7105216cc2d884a1093a50d444c883b2b6f0a4c42a8ea309c212ecad4543583ae20a4ad788932b6e2c645948b0716c650cca869434ab6f56bcaa68a3907361b1ea2586c700d256ac585544ba8962caaad7ccf3101556aea70944b0c3a1ed44fe9574a8972c245b18b1b28962b7aad4c5070dad5686109953a9af715846bd5219841a4862acfc50f0dad566e3268918ab231da49495207923a277a66dc3a5105d2ef65038a0118422ef466d9206a87f562c30e8697287d562e58e8b2b15f22b3c210901b2af73f9c6565577874633caabac5c915995536405950999e60e749e6548595f20f9ca1091a92a262802a20c6a30dad45ee9038a0697b30e94679480b97b2202c59494852a1240de5ad8b19206e0f8418c837d0382034c1a2893b0736255c8bd8af29017202c50ec3972909202e5ec94852882202c41d81d7143a15c48b191972a3343f4265544186fa2c4c5a88b471602538452e83a515d92876a209519165e16fc50e5519a8820e7434795190b762beaa8cc61d0b922b3418c8f74a8832c841cd9440a9c32c4c5918b0128962b5a5ecc80b1076224c9f88bcf14e6202c44981d710560e5c405883b112622249f88bcf0f96075c41587a11f7e530c20d883b17b20e7421c85c9228d2f6650089451412272c5858af917b2375ca8984cd025a154c3024bd997b22c82870c899106541368268a149f735464590480ba90a202c7dc837d2ada28e48704fb9a90a3ee458c8b2916c654341cb8b07286650d61d883a515b93ee64059485072e2dbc30e94349017521440594e116322ca45a68b63166e4ffc34785551f2a))) (q (q (ReplayFast.packedGroup 6 0x101c447886310ca3b744e28ba9056e381ca6e4c2d9e1e197c6169457074a46a48ea8b57169e2d745b18af50f4635d47758ee0a3ab515c67f864d10de284c50b8c491cf235cc5a693d116b530b6616865f0022101c62d8f0f064e0e5c1ad81db253530b6787865f002220fc616889923520c9c1cb9221140a34046fd8d4b0b120d641ed51a9913230da616cf0f23aa004432f83272352374c203883f185a0544a6e85892537370420d85bb16422c945958f3b15c947ae6109406a3ab3c3c8d486ab0022197c2038327107e0e849fa835d041e271466393d31bee51e28d4c0110cbe3c3c8d491d4985b0c9c66383db00de01ac2c48c2ca3ab0c9c41f8397117248842bb92cea35300442038327107e0e849fa835d041e331c1669478874b0e9459151899126254a897c669231141a6036806b0f393c3e008865f13660c9c41f839708622a8c63090690d461a9425d8a4102b232e478783dca0d3197c0088397107e22e422d91049367197c4d990689ed301ac10a8b9e9a171e2c77449b38e6e0044193883f072e4864897881b0d4626cc8d48213042a1b3402692211a9612ec6638d0b080a3da42a784c4a353486c3c5848b1d6526ce39b8397243244bc351881b064e46a410989b3244146a68d4878b0e6e0e5c90c94c11d66036c2878eb5295944be1cb8327107e44bc45c8d79244215dc02050698022197c7b2889920d146a61d19124a25f1cfc1d092dca24b0c9c202921b06ba085407280709ecb101c193883f072e1b0c90c835b1eca315c0a89134a23b1b7404086d89fdb116c5684fc7937a496c6db495d8b9225727e0c3f5114937ae89e829099330fdc7fd4a51865a0dca514c49528a1278e1cd8f4a88ab125422a86e49367040425d490d8cd210d4444465faa12197a33dc3f70896255c4ad8c491cf228a433d87e6917b1f8c08a844a8f231dfc2a386210fc23bac5144459907e266444993f108b2287433488888cbf326432f8fc10f2224344d9865f117a28544ec8b3316622ce43d5870d13c619f43b387e093c72cc46378b38917b2ccc5988b390f561c3453a8aa91476379c664893d1bc657344f18ae706fe07ec1818e571c5a424c12d847928d6229446088bd1142009418e8dea93c71d2466d93cc921b16ec32fc79113662c745918a37154a29c45908b2b164a1c3432687ab121a2b9484e837f0606390c3be89e312b2276450a87e90cbe56dc70c81bf2721278e3d58e430efa1dec181837f0e1a1a3c6f38cc91bc61af452889e329da38b4227847d12ce25b446688a100be109418e83f52429390e8958dce921b2c9412187ab0c9a1c3434787671b1a33f49f38a15142e0bec6f38de31cf21ae4708890c936726cc3c88e429f73374c6bc4e43911e390c59995a71f8d390e2dd8e429ef70bec3f14e43911e2c8c7218b249e2f20fc43092a510c5390e3d18c3f238126ce64c87911366390c45949b391661e444d98fc10f2226cc78b956d16a20fdc3bc884f140e489c1ce882f0e161d248978aec9e2f4f5c3bc8f17140e2e5a78bc7791bce373c2e485bb15ce0b34568490d8e1a1a3c373890d1e2d116621984589e2f1c3434786e51fc6125423e4e439fe6475430e8f17168e4ff498d8e431a813c5eac485bb0b3126ce0088b2316422c9438687791732281c6f1912f15ca0e6c551822117491e46008883f136622543c892029afb0cb41ba912506f526ce4d98c999fda2bea4d9c8b3136632642e48b6f15a132662dd89b39d76326458e8b2313662c8264ccb2b0b922b7c5b7c39d21bd2da66108c6e93673c5c1fb8d8b19f235922bfc83f0116055c2ff86050a0a3d046d983db2586138229ac599165d0e967dc8b2a84db084c3a086db24324b74241955a80232d9c64c8697193200447e440a198925562008c3670c820e945b7801101423d4476385bb15f62ce4599839724e631842108f950f5608840d8925b142a26cc6f18b2f0dce1c2c38a895324322b9c44c947f106e06c47a8925b0a6a30dc6fb95931a96180a050c3670cce19a405085bb111e20ec57d935504da10dc9a5426d84da0c941cb8d0113e644145d488212af221946e9818701dd028605083670022199c33485bb15f64d545998b6907ce10dc506934b116e2b9c38a830313ea2b4422d8b2f0ef235f2008c57f1ef630940084f7b9ef643a61cb90de9ef72c24583861d223915fe1b386690cce20ec2bf883b06ce199c3348c6924b626f45f9457fa1164a042bf4b6f86ce0e9457c8f7b1ea22dbc6128ec721d22c8439e8397064a116c9398c61243209041098dfaa1d33d447638b251656108432089b3214b08849394b6f96562dbc44c8fb920d31cf44a94b6f96de2c847e1c73719a52dbe3568b6e9ef70d9c41d86670cd228747bd8b29111e10dc93982ed110d3dee1b386690cce287441d8c691ef62c8459283e708b61e8c21b934b24e62b94a9782210e2a25646f18cb29ef72c941f387790e1a211c5038a091bce378c73c8c7303da43a43d18e5b19660e843a491ea9eeb0e649c243a596ce0e9434b8c98874b0e9464ccb310b762c8a634c4370afd287600a8019193115fe4499312874b3f2450e857f1eea0cdc1d2800518d237de02587491f1619dc0d881a71bed31a619b906925361eacae243a5943a15fc1d28c691ef63f0c81bc88f18b13f0e19b903719e53dee19b8e0f073a) (ReplayFast.packedGroup 6 0x1cc49ee849f24d655c441090b30be246543eb45e9843e572c44c883f00221cc441593dd093e49acab8882121661f5c7ad8ebf23d605441ea83530bd14f76382870105da1f5a10fc6d30022087c35386a9186218bca82855113ca4f5e02292d49863004435486a7103620fc92185fb295a01148b792d4843f20fc61893dd0da620fc00892430e624f5c40f85772ae242cc3eb91eb1eb60f542048dc1043d42ce41f87030476078485992fea7e715444f28045007e13129f1c83f248617eca568045007e45bc26253dda7ba00429ebc83f104217ec62193d724d54f761cd8f44a7af119c0ab93d38e0a400438046d38da6493e44c8c588da7004439286a1107e1b4c046808f1daa128c9998531254a4b54921848b249e4cb478553d18a6e14cc38052a5907e30c695289c48da7004439286a11862271407986d3090649ac74a4c31907e140c0a88c5718621b5a281c5fd08da140cad44e29a8ae3efc4278e291dd54a163028159079e4a1441053c3886a10cc7e353918736340a9c2c53309814dae199883f07220f541ee82bb27e5384e7098adc99a320fc668535d92160f529a1c6970eb94c6e38a8db8a6271e8c38a91bca5872d545a68b5b160e390c57952a58da622e294cc6a30d4a021a942c6a30d4a0222928d0691215493e5c984830111334619a8cd09e073c0c439523d86f6352c1ee5203861e0ac415d83d4843b0b0410e4ebf907e47ac75f85fea3d7490c147828b27a6021a8efcb1116262c6c58a80fb163145363b493e6a1d703cc36b850700e114d629a8b309c272b5c56c80fb15a90d9e8e5844481e71b6c16086d6802300442b880f30cc620ec1b394f70b66128424e9265111e224c8cb8e1324b610cc77a95cb20022aec19982e722c643aa775d4571dd62d22875c6c719822a8c0268f49904e132a709d161176915fe046857e94cf299ca484d1796022c24583929915fd336e5218a7d15622e9a5dec5130f392aee02280410b711b1e084839d0bf240120f3c30b046609e2079c1e721d203cc1b3864103ce00443638bbd19b650cca618d171576512a66dc74519b52ef66fe81e68d8f03cc0f38737177a336ca19845b0d8d336e66d92852b5650d4567838115f12aee5008c2118de493a173c6a5157509ae17383da81e700440f38743105e3bdc660883f0ae20cb4135839721fa03cc88794f509421274022918b03d20f547098f410b5e17ec8b184e10a02132a079c32d0ae21a8c3528e4128c603cc7b24f179bca35fa77bc8951e2e480c42ac63117c120ce5c586be8d871e6436b45098992131c284855083cf079c00886c311323bdc64a94331066538462c90ea906715c4084839d10aa16d425c88329def1b0c561c899187d1b0e0f380110ae220dc6608d171dee0c941cb89f30d862b1c561957903be4d0a77bd48d1dee0df4679929e9def3bdc5918acf15f22c2c0e083e12b853bde00295749a2f15c4084839d105e215425c85b48cbf197c5f946c3872e1b0c4174855a4a204241ce8ac32855197e5598c60862326f418843158c0a477c2ff41e790aa226431d8011192a31641d28c3f0cbe0c5432081e716ae2d3c5ae8af51a2e2c220f3d45719fe47ac0f38a51960e2d6c7b78af2862b0cb441f8571283e16cca3184a1021e462c00b828f04720f5418a82f090ab20fc008857110aa53d47a488550c7600442b8832d24e233048a68f65085a384c2d78a511ded43be8e08b249def2d5c5a78b5d15ea1e8c3868f6f1dee2c240f690ee94a300447b286610c8201342b8927114a2443c4138f171caa130c288923c9c27384c94dc1e506f5443e2638465221d47ae2e48ad494a310b44178a510e1608841728dc127ee33fc67e8b0116a23dbc57651d58eca216c9ae514d8ae249c4196883f283e11ac72081e503d212848c5839107aa0c5615d83149ecb19843328017295d340e196842d1a0504860908d8e9e93004432f8a3902120e74332914c9e1f2d445768d278ece3b8268bc7a31edd30969f18b0290ab309435286a3103a3d9441f80110ae239040ac88550cc2199400a89e301e7056441f85710cbe043421680c307ae061c07948558ae216c42d988550a661812612c9b300212ea631889c518ae084436c49b38ae249c2485c2c30831204e0848d168cbf0cb451c8109073a4014330918b244117e655983768b330104021837688b3121436b42639e921622008c0110b9e197c19b8263163a2cc422c859916663c3c6938b2f0d1e2ea4a2b95a726d62cdc2fc918d140e28245c685470a8a379c73c89cb08f231cc77087811ec62f7426c81cb121516664cc889327e224349aa445984c62cc432f8b3908b226cc59790e90b3113e610993f488b3098c59888131672004432f8c251eca2ccc5978d270ece101c34b8327072e0d6c0f686bb135a2f4c8f58bdd083609f46e042638022197c1938f0f04c6309427c85bb16462c845948ae508b21c445958c71072e1004509490d907e2432616cdb50d7d13e61318745185e197a131cf0f1f7e004432f8327107e173c6168ba928ae098c2dd8b23154a2c845928b2915ca1c343d18ee113ae10c427c51a9a37227d2775cb4715d62d3438a958c84c730b432f80110742098c6bac43100c9098e32f8c2d00220c9c41f8431269635d414882b304c535d6008843118c20c9c41f83dd059a352a5d4c327107e)) (q (ReplayFast.packedGroup 6 0x3baa6a1cde718e5334600a8019007d06060e18181030a166a5bac1f51af5221638d8b8c8d9f1b3c037856b22c24edc93b85f5270d1b3e2b5940325f6554a1a6c56b06990f4606e859c879f15ac91680e9074654dc1d18b75010220ba1a6d52b0b350c4e2b58b6d091a4b1431484af0aa21302010c56b10760084046808f0cce4fc4444888517a214c429b85fb0c0a4bec1a69285079e0f1c1e888210626334478390af0d9d33461d085a886270a5c3cb8313058a077c10d86ab1a020134752434d8042199cadf402190760d3475d87d5110a221c3348019002a005c01093c324b62acc20d9035258e446c67a8bf307ce1da48a392811e8646e4049434d9d760d325fdd57f16250d3641d950b19ea0d32367c8290ad60bd42ce86cf29c90d362b5883b17f633446a1882118b220a4416879701024e1c1a6859c9a8720ec04582ef20022fec4448663103a350a668c56b0c56253c432905320be167a5fdc83b17f635e2367c56b10521b3c2ce4bfb98b2374a4ccc2370736421c771490da7a2119c9e944dba68a2812236c7650dae515a019c83f01da00cc0468669086a055c486888f09b60ccc1eb83dd08da078493944db82ae10d4334808b011a20fc8978d5b0aee0c9c2ff846d1b66394a019c0ed002200cc395889313324fc43e192fe806703b441f8011065a10c45fd8033003a056426d8cd107ae199c9858fc7111e4ca41cb8e0697f710c43548edf047a4c9c5518703104e361a019c99d01da004401986671f8e29263e78087093e371a4cbd4db0385136e008883f01da17dc00d857902b2490c00a86050f9a136c6e18a488bef10cc95c44a9aa5e2c92019c0ed107e0044254881b0d4e1a84022803f01124f8c01984c50a161542254cf610952335c95c801889531f34254870081db20fc00880ed0bee1a9c354899702ae06cc6ef499797f63bdc008872b0bee1aa4353881d01da3ad433086c7132e00542168f8c932f1aa435389d30b92265a75ac83f0cee3d4475a85390a5e14f40ac94ab0e0e356c6d98237061e41c403088049c0f30c47a094009bd71a8440d84a5221e16d4417811d00992fee0088731002203b46f5853917f537ae00885f70d421aa435380ed1bd6023c2978089232a52aa6f5cdeb156627743834deb9bd64bfc383808705ca33426f5d3d505d233440434ddf8116021419a8d5a97f7129433b4bdf9bbe21ba2fbc0ed002217dc3958a511bd62f7c5fd80169bd720fc00880ed0bee3cac3958a5119ae37ac7b08015172633426f5c72b14a200747034a518a7214f438045f781da20fc0088a511bd60ccc9f285f71e7e022c0d987d70e6242ca79fc017051e0f7475fc73119ad37ae00887311bd5381e33b937927a537ae52880ed00224f746f5808b1ea22e4c66b8cd126f137ae008883f14a203b4a5381570366127c9358d5b9bd60f72171c2e305be1c0a5c9c2e505d21c0a528c01101da14f46ad4a2d94a22d32513d3ed1665279611e8ed4933b1cc4008457f9bce1afc1a088fe843f28b45a740ed907e004410f872b1dee03b440d86a9133a056492189ab0c0a36cc04784db0afd267640d8b93133926ae41f815913ca490a076c011043e1cac5138bdf01da02344d5446d9e8211b4618c06d1e7d289e008821f0e5620fc68880ed0f8a4f4438086050952289a076c21f01da0044395842f19ad29266d9857f8c7e0a440c58e06843f087c41f857f1036004435486a701120564302853322de1a848ca92428aff15fc008821f047a3afa42fc28d07b515fe10f883f28fe22e210fc83f043e15fc40d885f186205644f2ca4913c915fe076918b0afd3b9e8058af48aff0044398821f01da004466b93dd0afe34462bb85791ec115fe0ab883f002253c42bf860508ce49aa66bd3d315662f44381421f80221cc4008821f0d421aa43538c310c5e00cc9f949dd85de1f5a10fc01101da462c10f43d98eb63b9c438421f843e335c2bb9570843f15e419a8e9481db20fc008821f0e563bdcae583d90ae22e4c6878f5701d90f6610f8ef72b960044395899d1a220f624d5c7c51a41267635386a90d4226744e9804313ba01144d5898b0c3a1934947870687b33bdc008872b107e03b41998bdf002e055c89e83d707ba07841ec806d031611b21ecd273083103b677b95cb00221cac41f8f610aee3d6c1ec846701da18143e381510e0618fc16f85130a1620127b0c043008a1c127adc83f0bf617fc0ab93d308ce01121eccef71b660044395883f0e0a1c0402187c7200215dc148815729e23d041ec4ebf8e623b524d9c4a325a9217e008881b0d4e1aa43508ebe8da714dc2998da2843f20fc00886d3043e15c47ad89b32b96458c5c9885f1eaf0ccc9f2485f9b6655c49bc84710a0a18fc42f8f5705212aee00c8017157526ce008821f1eb615c44d984ad0b6126ce3178571136627945c94f5b907e15c492188b917271a9c3548aba843f20fc008821f1726207435386a9011205647c49243227a27125c9c21f011e0234369883f00221cc42518d210a623d6c7b095cb1726007c8cac03325a92e4ea3f916317253d869528f5b843e0044251883f24863d849358f5b01113d86047808d0aee38142fd4f5b847a368c76f83730a6e3d822f4cf6f169d087e369883f0022087cae585e910361a9c3548ebfa2c6465c9eb45e9843e572c41f80110bd2) (q (ReplayFast.packedGroup 6 0x2d2c5828b590ece1a443318b351512293c41d85cf218e264c58b831913422dac5a986b922321e8c67589ad192215842af849717a6275c7b193431fc64aac26c49a18042104c22a84730902122481c883b218e264c0968ead2a46414c20d8b7493272d2c3348667107648d40a889a100e248541ef932d057e2d7ca3e8b6b1b091156010841316962c143488ead0cc615f441d94ef0c0e18ac5af8d45140e28245008de71bc639e44c98b1727c611525bac7cf258d264e2f580211d5a15ac2198f8d0bda381c3d087cf103a11c45b58bf916a511561f68b4b16b21d9c3488b351512293c5b58b531b0a1aec3d18f1f08aa11f45ba8966910722746c344138cd2199c3318413280514566da8be3230d104e010883b0a2a21f498588830cd2199c331856b0f9e2dac209930908e612042449039261a180c303899327ae27c4412837d14c64b6c195832914d54c366ff8087065220840ef930d080a4852984c41325e30084331947a93270c9c2f64413804214543e78b6b1f7e20ec43e930b28ae1e5c33388830cc64bc430386290aa2264c2398081284a104a703c5ef25f620ec6b88e069327181c5b58fbf2616515c79f8a6327d2297ca04899313e2508c6488c4909261aec1b284c30096541a978c66300424bc49848a62a5e3008428a87cf16d63efc41d887d2616220c33486670cc653bc23984812072431c043834d066648541ef932713e24bc4a245327a8ae324462486b9285e4c9c7808b48a61718ac430886526160b0c3cd45158cd2199c331851528054f5ea2b8c9118922114a1745158a2a18ac010883b27ad509653193e900961b045c691bea84727c44fb8c49176e21149e34f8d804220ec2198f8d110d500e77594c6a803005c5354b758d222dd4a8953f3a4aa411c97353f18d222d329f1c89d0da53f1e76588668a2b3f1c2b5883b0a294f5e21b92c6a54f1224a774fc78cd2199c9538fc6a76f2d243d18b46a6fb227497053458d4e1aa404353279606338c58352a780424a9c219883b258f227444352a7a58e20ec433932d0812122495352c78f2e19a4333883b258e4c2c270932d246a4854043530b89123ec2963c4811f6135ee6bd8960a58720441de52a5a36e1baa947c37b044232d2942c39506e949b6218926ca503387c889526d90760cb498b913d0f961f24935c1571f8d082e352820b0db148f662b807110ce0afc36c52158666005c147945907a947fe21b8f74a1973b74865504fa09e21928fad5ad0fc146fe5a68b071d362bca8cac1550629450635093d11d461b5c83490eaa25f2d6c38c8b4ca22b1a9c3548084a21f2d6c6dc8af2a1cb1f3c74e50b3927631247c3946d1699417e4489500a0a743945af4e078866381c04350358666008a7c6c62b11392926350848705ce208419a8f6093572d2c3b78b5e83c707ec58240218042078c3318e8483c7008474887311076078c4d587cd26020da444649ab83c600842b587311d763a4441d8a4909020c544d58155267600524d5c56b0e621b3c7c441e3804215ac3988829111e3aec4d58e911076199c334887d25fe29242408f8d010e1aa49f281e30e053e362b587311d224e5452490b90b36181c239837d1af23304669839d0d1a3d7ca2b8f8d15e62d3458c8b07205b27fc615cc2b217d3e361b28a07141a379c45b8f8d07ce3fdc181844b110a34e27fbcae71f43170c5644f8d9622524c35f4a498ad6165c31485512a3126ae01087311d7615ac41d8f57149226ac3e69316935715ac4d58f899f12120401f80450a113e262b585970c5223dc2a8849f0981292641d856b00423d5c39888290cce19a4440887d25fe292419a81590bda2a3a7adc29309c20c54036926c9e0f209c04090530f2d3bde11a87069deb06fc2224e07866a17b2201c3272962100c15983da9a73070456a4bcf88ce371a51cc6a71041213e3e18bce8da710dc80846cf865e4f92189c31324ed010e41d8d390086223421c92771b3e0c4e70286d30a4d010e69c883b0f9a1bdc9be8d9e804315ac41d8021111e224c021866314722f9c086810f255e518c6608591269a496c6e98ef524e60ba4a2b87a10d9e313c9c381972586181c23983df1c0e213c5038a091bce39e47ae91ff1e1d010e01088930626010a6afc1fb07c20c6490a4bc396022bfc3868ef688274504284431399e61cf424690fd1b260c4a021ccc10042224c447856b1076515c209839d072e010c2398481178642e42cd86071ebe357c5aa8af3169a2c6473e8b069abf3efc7038365171a281c386893d17f52f0e21888b9065a1aac0f481e52479283e6a5837a88270084449888f0f2e515c660856b105e02042cb8f070cce19a444085eb2a9e3cfc02183cf08262d545ad87a32585010e41d8fb90ad6010c9c34413a8ae20bc3858cc10ad61e5c04085970c0e3e1c5048e7923ea281c6f1893d1bce283c16392fb0b3a3efc1e780dd1c0e086c209957f010e33dc5e1902d089a0dcc40e8317156a11c47d084930ac21b9437592251c22373c6af4f3f865a17b2783c83b03ae4c5c45c8aa303ca46fa77bd4e3171a2bfa75ac4371119394e1bf8ac89ba70cbc5e040438ad620ec19283971042374c72981e5008611bc75a823308ca315477594251fee17ea775c6670cd2006275ac24105da470c9108f111119394e1cb832517e644541b94e07a8be) (ReplayFast.packedGroup 6 0x1ffc446431387a21224240848d0476010c82f80210ad620ec70283130f8617d43e587c90bf6181414986070c5a53241a689932976444c9c9822f06f517ce0258122862738141e88489004208ec2b5883b1b4a18b41898eb5111a52ec756431387a2369431686071076381485c84890902123411d80210086380c82f856b111a52ec0e184371b7a367c25a84bd0096531429f834d0be64c041898371157d36961e8883b1c0a36924c9d1951b3d0f461e894ef0c5218b470289930476010c010856b1076414c44687c91b3e3f6c53150539c0a53bc1e886290c5a264c010823b0ad620ec21c8ead9b3e4abc5314be3846e4c021e8d4ef0c524bec3168e05047600840218e030ad620ec5f18799041603cc1e886a322252f8ea7786290c5a181c7028993047600840218e0320be15ac41d90231d5a367c21c888d11121f0c3fa8be306993ab62a684cb0982012c251834c9b0b36143024e058476010c75689930476010c82f856b107617ec2ff81571c0a3e248e4853700de30c400b8f8d8522065a7c4c23b262d3ab693692fa9d3b15349c24993808608ec41d85eb8f963ad21a6ce9d1356264a11dc0210086380c11d86670cd200542f5883b20723ab491a834c9d5b010c97d8309091a1f2c41d84371f7208fc38382f109620adc4024e038e5a0a524c9cb05162e2d2c5a98e7d15e117ae11d856b0bd6038c2ce45eb8cce19a411d801500360074010856b07a20cc42f58a410b3917ae21b8e02847719a433386630042532c2f584810476010c3e580871d5a120404386630ad648b44c94eeb842a1b7a2f5d2f1047719a433386630042532c11d848100861f2c04385eb1d5b4bec18482891d5935c62198d709d5b10dca2749939e22262621b8239065e0dea2f5c23b107612040439039069a010c3e5866720be10cc147823926d508ee33486670cc6008411d8ead1dd6500211dc0430ad608ec39c9299258908ee2b5804329de17ac11d8021052a198c97d905f132626245828b17169626ac5a98e7d15e2381c531498984760c2430387cb1d3a10dc703823313123c440188289056e055413a8087100a207425b84709d3b4c1ca2490b313e1381e1cc804b03cd08ee9a2823a9327264ca774e0382aa425a684c9f12891310e54e9075153108ee7258def0476021a4c4c30b13112f8e025922894ff1c7457748858ef22c0a3fecb4915aa2bac64e89f48ce72d348498af2882701849734235969a32dc5aa41d78e8234220aac4372715010e0218885046a00842b5883b02aa123424481d71c0e20ec246848903ae00842b58e9d064a17d441085fb0c5a104a0ebd0b90ad618ac62185fb216a2f8a0aac043110a08d4010856b107631540aa81d71d3a0c9441084131c063ee48b0862924ee11bc8e44413804220ec74e856b21ca1f3435386fb062a3d6c1bd81ab2991075e2b5883b0826075c62a856b107619cc3fe92fb0c52085407986df0d46018494047fd8ad620ec2ff8bf90ff9104e20987270d4219cc7258a7f1ec1380e0108155110a08d441d87fd0ffe458444e888a82ab010c44282350ad620ec3158c43291e2fe441d856b0c5631f4a479115064a3d1a021c043091a221411a80210ad620ec70181551c0f3a747dc91610bea49da0aace070c5a380c02184890902221411a80210ad620ec8728e9d0f9a367c18a8f5b2976055476f91129c0f380c0218235004215ac41d85fb0bea3a72701c0431076221485c82f4808708d441d804329de18a497d88851866075c07986a50c5a15ac3519113004218ac74e91612a7e44ea619c7270d4203ca021d4ef110a08d42b5883b0086075c619916f0be613046c2c53308ce0c52619c04310763ee441d856b110a08d4010804329de18ac93b91611d39010e11a883b0ad630cc302802129de18ac3148d85008644ec74e4d85803e13848e48533282d010e11a883b0ad630cc302916f110a53bc314862d0a4e567424f859d1d4a4e1c7c4811f008530ce41d802129de18ac11a90e51866055400a87cd1d3930cea7785f3046a22142b5883b24ee44544108e4b27252fe68b081ab1119056e03684dd010a056a5eac20d24212dd62199502934f20ec8f591a6934330cc4124885910a18ac11a8021107610c451a48f78eb62f54a3a48858ad620ec11a82478bf653bc2fa9316846b00843318235091a51ec010888513422c5c5ac82350cc615ac5828319134e181c97d862b16be52a41f68a07127a378c531848d272a16745a980c501ba1e8c8c9834925d603cc38587411966091c5784885846a1234331802128f600843318a631342221431586290c0e08d424686630ad6167406e88f725324b143858741289227c462483651fb123de33486671dd6005c47b49a1910a264e2188f3e910b269c11a44558d4201fa209c727228108d601084131d5a2d645a5869108aa2dd423989930c0e4bec3158b5f0f2e2e34040888516d62bc43e78235041e0c1c4d0870693272dd481c8489090211cc22a802108262d2c5ac87671d5a19a441d90c713262c5c85c8be316be4f8c5b5945297c7495476e879b1c064fca5bad2f108a9157e467934288ab00842098b4b16b21d9c3488ead08aa11cc2af860725f618ac5af8797171a2114040888516d6281c57887cf1bce0c1c11a86bf0e0e07b44d0c4b504e9157e22a90390912120423980210826))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x24ec4b0897506960c7445083f5118101ee1fb807aa0d7124c83550e5a2ae03a442e8e4da08e0c8e24485a084c7098c1668aee84c70c8c1ce8c91105e1c2c34891130d760c8c6808c49064a0e74648882f0e16499c5ad888f0d5a2534131869103da07e41ad90f309d2411a191d13316ba383c5ad860d0d5a515c34883370aba190c5258a8515720b3457790e5249a2d44782927b140e28046f389370d761ae472685df0bc207c427684511f9e02bc19142638c1e15743218262a267190c509924d1fe9444e1cb83250d5a515c3b887730aba190c348894d1a02223c879860f04c7433c2f08b15025a20e4203826b07b6098c1ad50f3872e0c945258ab9118223149268b5d0c86292c5428ab91fea33fc8148b51142a286c1108223044a378c1b9837729da28a420d80f5119a229c0dd813b033d43963858ceca1974f4427050b5836219c2262c49f09061312774c07118ae3ba2829c54f20a61f1428888048cef207440f84708937127424d86718ce2008433b50b38a2618e284bcb59174a2d4a041c0210105417e2ab85551659414e251854b098914d629a8b389fb7206440a8ee3046e421a7dcc2f9083a3eb273ac6a11ce904ae07583a325ee04aa7c4c55716893d6e193835d243603ac16080709def323c3f7886691630fdc18188b108853bae19b955e9db32c3c0498afc81732c5c05c8b049d7f20dc85c4eb18c56191c5874ead8d4220826acc0211ab136ce9d78ade9ab3198425293dc99a31a443b393e119a92f165e28b24909f085436c483b8032488a312c7292265149e4928286852b275c3f542938862222211dd5330401056e3bf8624804320ec11d82930042004442785270066056c39286a1228233442b888210bf6181414a92d299a30084149950902b50a5601082930022149c0ad872522821a8411d883b0bf618146d98bbd0296567c038415b80420a4c008823b1ab2056c11d883b052a3ac2652cead16210a56149815b00420044398829510fe329440d8d111dbe04149e64ca5852a21fc29382931126056c0108033002208ec41d9163232e02346528f5b253a0c52652c49f25a90a560ad823b05292f165e28b28957f5354a6e429590762afa0adced919a20a4c010803300220a5411d883b194a006400b815b10363afa76cccd10a4e0a4c0108011052a08ec41d889310fe1cc469092ff1036458c8cb89b282b7005418a9277002a056c2704cd1852600840198011052a08ec41d8889111a224c3e68bdb002a006400b8cd10e623d844c98eea8a4f08ec41d8293111e222421c8ed900420a4c008823b1076223c6528c0100660a5400a89bd002e3344293873113261c14775c81b24ed3b660108293047620ec44788890022370c21c8bda9d5b3b845714e9d928e375a70bd36123b52aee0ab83148f1b1e34402429384760a4c55d8571255d38163e4889c9c071a8439187009bff14ec2d84dbd846246826d8c1070b652aee11d8295052615c47ed8015157536965ad87131965367e3e1889c9a3f10e49c480150b3131563548a0497eb0834688416d82da4a5a55fc439111929fe1808d1e946b0f8418c841d050648747f24669864a19a250ecb7f046e21549c18bda90ab08dc9d24669820a4a12331c237270117ae35482311da9119e2198b5914fe2d22219cdb121e62bc214ac021052a198c0084295852a10cc11d8669166a15c40108b270116023c41d8eb5086e400495f92770bd6119c42a8bf488670a5411d8669166a0084593808b011e20ec219888d20020cb41bd88558212172456d47ff8d424aca2f5c08f10763d6c4c48086852b0a54047823b052615c441d94f70b6612747ad4295847620ec2f588550b8e008411d87ff107617dc14a8669163a2c8ca108af9164a2dc42b892f50f4627dc5db86e5092616c24d3cc492305215641d823b086628d2333cb9f042201c214ac7cb052a199a3ffc327080e20ec3ff46679122199c8c282e11006215476c4993a2de4e823ffc9a716ea2712334c0210b462d9a333c7cb1122222a331c23b107610dc95c45f587c62292299c303297908ee01086630cce19a411d8a1d0b764d52293c7250d424f4a1a6d3cd06270e74748423b8476008400886630f9e4f34398823f073a1c0c40e9328852700845b342479c6e2cda11dc021293d010e39a8ef6806b2194865886080430c4c11d80210086380c2b5883b006a18b497d8629069a12342408595048e0c946f88413259a149c3e185f50f921aac14985912535149e021856b10763ad44468805297615346cf43d1a60e20921a6c03525f618b418980210086380c1a687991dd50d361a68313006a18a4316823b0042010c701856b107637c41e887c30f961f246cf843911121fd42608fdb095d0f4619286290c5a010c2b5883b1d6a223421c8d9f07a23ee4071930117c60da470b43d18ad63a7493b434d806a4bec11d8247a4da010a01ac313047600840218e030ad620ec2fd85ff069a1234751808d048e42e41e88dff292a00d41928df103be0d821e8c83b217215ac2ff922d0bf63a8c9578d4b0a6617d42468da319424c049f5832506d22812123c56b047620ec123434d8ad60c4c916883b047617fc2fd80210086380c63e8c5505aa352c1a687c30f961f2493587ff07a243ac35286a302b6149a1e8c3251be20dec23781e50d550d3641d823b1f12) (ReplayFast.packedGroup 6 0xdea96ecad90b962c9296ad5732a3d4b4e350872724b729449e951b98e5246e2921c4a529f547be8f78b3aa46b2d3c3238b3aa41b456c5214eaba6f21c247558ab2a3f31c0c76a87d6a3ef15e42bb8084a3df1c6459f4eab83663aaa8dcc6a125b9467640e8329065655c28b5c6131655451e59386131681446e3e387c500293b662529455273d0d96a2b83650c1a3b62880c4a31ee1422e0108b2ca0f72d7c5ef8b609f972cdc26d8ad115f62b9c64ccd41237232627adcb3b0e362ba27a7cb330b862b627a4c82f21fa3e2a786c66b0cda129402180149de32c8438c8b249c3f0e548024ddd902e165c2cd848901d601c26c4c9ef184227c44a68d889a0f1e246734cc78aae49ea63ec1f5000e00b41a181711f952f8e21b843917c600520e2c04b200e04246ee81a70389147697d851c981f21bc16d887297771d0465e4a118a1e341a44ac4390029032e0658ae88a1b1e8c59244f984d2164c77840898a22165a043c407064e022428680870d96022400d8599142251e45dd40878d96022400d889517761b2c44a80870b32101c19384f9009a02240a680b518ae0d7455588270c72142c28784ca97770c9c203883907b6331c035806f056e18e45554a118d96022400d8327080e20e48b5806f00d618e49f949b19e762b9a44ac089080e15bc0718e1f042a09a42cd46cb8112021c44780ed1e9e490c91a903918f914360718469872e0d72044c087112a1664193840701122aac28684690d960d7476e80ee8d97021c234850d006602245558895064e101c1d086cb1dba5372365c5891dba311a234c46901122aac3ca84070a1a166441c9479198e0e5c4f444698b32101c19384f9009a0224555808710720d748d68827041a1b543658085104211a4263450d81122aac2868c5701d646b436a85a08a1b26c40448aab010e22543cd80870b3214442868fb1181e01347a48a1093630224555840700de2eea044c087111e16641938407107221647a791f9011209a415989b081132afc0ed82b3010a3c340c4808906ba1a8c41391010dad3c3604280ef00e20d748b5850f104e5102043c40710722194786808700423d3e31580ec9e1b101c41c886310ca144c4de8327003602240389135016a4ba2044c06b031245aa043c4071072218c4328513137a0c9c8fc82b704d201c455f818903b645aa042c089010e021400a4599864e101c1d1835d01ca0d6c906803301b6311c15981db0b3216249c88290988f0c9c2038839188d1666193840707460d7406d80e5241a00cc1ad8839224a13e4106821518ae166435184850dae1c94910810502ba331a74ec5bb165939061358c5b83b63c32508c327080e20e41ad835d142216240758c47a3de3702607c327080e20e41d08c5b29160d7407180eb226a057404581ab052237025ddc3971eb529ae25287311d0a274e7c58508937b0c9c203883910c6219462b879502fe53541068cc693171de478241a599da069408484b90b6d23ee206886291b31d9c590483b8e3a1be232fc6ab1e8d16fe3d1931a885317942788844859f0e0c16743118ae220fc8fb404590e23f9c8ce403f827a06e420f865701f23a7446c4023863210a200ccc471a7d005e0628c0e802b496c00c8017137a005447d8023107600fc8a38cf5073a16641bc8893065a10ea01fc015002e00642df8a6b0b864d52011c7db11f6005c00c8015008a00fc0118311104e1422188c5bf11f6006400b801524b601145fb93550b8633d48a340238032005c00a88fb0b7e33cc4c587db24b626f4188907b17e616641bc908b0046106c7a7911a8623006400b8015007e1d2418845bf91f6005c00c8015007e496c4e98e4126aa16fc8a392d30cbe2eea969c017002a006447d89d31c824d542df839d228d390600c8015002e23ec720881f0b921b1c8a34a6b8ad2390247dc8fb002e006400a804514d6171c2e689d31c3a451a966c7891b293eae166839d19ea22047d552c7905a20bc3a28898a57f00c40488270a57b22646f052b3965618745b152af864a4b72955c5af03624f4a859ca5127a606c42da50a59dba42ca4cbc41b214906961d183251c1a40140d28996a53b106c27f529b809a132a7b0cb7f095608dc39486a11daa215495f8f61065e3b7c95e94fca533143c1b094d50b2a18e294bc1490b351ede26a87b70eb531366268824a50b15b4243859f00c21b72940caad00422b120b3c1bf02ce112a8a1d12722853d3e3bc8f4ea4ef01ac31e45f587ca17d2936cb630c8e2d0a88ac6a9222a4d1404492fe89b72cdc3068b2c8167281405984daa4d70c941cb8f511d8e49cc630823d259e007478852598ad65254a398085295a522285cc8152171417e2a08dec9ddf3bbc82f8b1ca4532c446b28b189ecf3d9c5b1522396761dbc5a14eefa0be3bba769c2e31a5139461f3884a8bf30e748118e5102122e1419785391da617e2908c56905aa12cc5c2512da27a44b41eb51eb880a12249d3503590724cb481a83d690bf0ccc42f51a7a91601c28d0c77b24b1465e10a8070a32b08dc5ff51858f124ef281ac3352069458e2ce84cb103615a42b787f522b2421236dc48d16da168440d80c50db6455e0f6834aa27707ec38d8779224d44ce285881b16d934ee2278498848b2fa43f18e110546091469d4db38b9a36cc7eb511393b62d0c3048b28a1e7)) (q (ReplayFast.packedGroup 6 0x37b42fc84dd01de00441188725133a20dcac282e30a06052c66b8ede85c713746fe85f90022267407782310e4a00847a88f3684631c944ce8837010a344415785fb24b629442558670809337f42fc80110e4a20dc0108fdd0092344415785fb14a219c2024c725040e17ac118804903ae4b0425a87d705c609d2077cdfd0bf200444ce84dd004203b441b80ef0a6e3b74433817d0bfa180c2b885771ea202149ea948b253d14de01085f901da37f40778011133a137429b929e933b1a9c35480848a6f37f42fc80110e6600840769583106e2b1c410899d1a2217ac11887d7258103be26e8dfd0bf2004401080ed106e2f3c07795830a6e2ddc51c4bcf80da3b7492a453789ba17e4008802101da20dcac18537147302142bb8a388a6f137429b499d8042022c7a88dae8a6f20dc2fc8011004203b4ac186a91b8d13766fe85f9002200840768837179e219c4ce853700da137476580ef010a46746fb8b7787422dda6fbcdfd004217e4008899d0a6e137404286a9106e2f3c43380ed1d9646746e3cac7209926762fc899c979f37f42fc80110042141c39885378a6e2f3c88a90ca8d9712ac6e345378a6e1f5c8e4808b268a2432208c187057e0d6420845f98bf23ec475f82f48bf31b2c7d188370c5615ac2cb82f501ba37dc2fc94ba9bef49646fe932f16921a440108b5d0d962c0c41b862b0ad64fe4a5e8f571fea2d4467f8a151426379c46792a7265a219c3b28dcf0eb62bbc2668df70bf552f641b862b0ad6165c17a80dd2977021423288b8a65f18ac2b588372976165c17a80e7265d52ee3658fa38c5615ac41b8fa2a4b320dc31586cb0ad6165c17a90c702a2055c85781c324b20e7441784bf025149661d486cb106e52ec315856b0b2e431c0ab82f5215e05440e1932f24b252f43d2811b0232530c1818f6f168e1c54706882f27fa02043b293e6a9870bd4365862b106e15ac2cb90c7215e046408d94bb02ae05440e1932f08e61e94706882f0e161d2457593ed0c9a3342a5ec7a515fe4da46608ae0a4b320dc315856b0b2e431c0ac80211eae120492c54bb906e1b2c315856b00422c242cb90c702a205649978b4f19822bd47b787a309022d5c7ab8084a65f123c62b932ea96710d400a54af87b609ac1485205a65609a43ca9204a5c30cb42188293110e14f48b087d525c20ba40cb83dd081602ec0ae54ad802a041c2db54ab86fe2e641fb913b140d529e1fb8af8a93f2c0c79d8afe9c27384c56f4e53a92a394c565549587020e2c57052a38cd64a8aa48cadd291f1724594548b84624b02852c591095a368a7f5c035214a3faa9ebd3d716554cae41c932a97ff08c45ff4ca79072223c6534fdd8d4212947ee80490aea17d2a44d39b27a93de626a8f78a90b0c64480547f95aa2b244ff8aca9e230dd41b98f11003609027f5c8631d963faa68fc5911a3d51f63238b1ea8f733f45985473965e2c3457d8ae700462cc2a36cb2116162b94591802315f14ece2108b0e8187030c0424e7b910e06cc73d410b96360c645844041821601027c4cf891655284650888608beb1cc42528b950a7a4c221f1c5f5077e0f0c1f183e5063e0c845d045f5883e10744688b8f0bea0f0418f93b2a35b0c9c2038839235a0f6c05a817b188d4da638d87671b72275c4678bdd04fa2764640926113be22dc4ea8c211ede2c1457b8f3b08364da4a368afca6d33dbc79d8423084a29a454e871b0ece36e44eb88cf17ba3a5c26a8b8f12424da40fc81f1050d51b61968303107e0f541ef8d8d13ea2bec5658a25200925962918287124a259403e865b0b4d4da63489368a8d7021400a933309065602685c7391a1551763b78aeaa8b3121c36e545585ca356aa29c06915c5514632a8f949f5b10846ce8fe71f59513e2459046a71b4e341485011881e40427cfcafb1f3e19340108b08a0830394820544b8e7a37b425290ad0a621422909d2130bc1510624286dc9fd721847f58862a87f1a9410b5435861e2012a17c32906560212a12c0e5072a0d7294cd29910cd037e06f8084909f1e5442754238af60b9aa0bc53d0ce14d968cb835a866b0cd404242738a7206c400a421d846e1cbc77192b1035e421c9b286a9046e1cbc3839303002a0c2c0f38273096e0874402537b87324deaa01c6cd0b3d3e1600f801b1f0a1bdc36c5401a3ce0d1c016834b063a0fd48af486d8e222314436915ea1e70dfc0fd87110d1e324449d8dcf0d7a479c1a384fb08f220448795159893a2e12662c325073a401454d8cc503493cde00d8da11e6e4562756c5751d594fce39a839b21c1146e38687ad0a361f829f5c8a308ee22929f2c32707b515d62ba857301094f8e6549104a7c3039c0c5859aa20b0c0c38d8252a09b0e5c8828df9010e55e4935904ca7af18245a24b9b97364ac2122c70d2b9a1df412253d18b922b2a9d0c7ab12f94e26199857b27c9404676e8862994f329c9e18ca7111240449c3c66d00294e163238e44a70718b400840e181c202129c0c32529820d745028209082d4dae19283972442022c0d7824124e5485e3508d230db2144490b53558ade15b4042881b265312340eb532781722d7a986c48109814c2e5af956516c14c262da92ab0b614bc639392d525d24e52975c6d90dae085424780709bff3ddc9ea8dff0fad4ba62b7856d010a083480a52e785de) (ReplayFast.packedGroup 6 0x39bc1f08319003109b6435870b04da300c66b8815109e3ba4207883716822d645788cbf175226cc56d4cd796be32fc5ac87a52b21300ea4d8cbe84db330c5938cd7102a300c1c9826c98072d4c34b8b590f5632fc1d48a4f15122af458283191a1a2d7ca54876907da281c5048a011cc223fc4e58c21050a03fc7b18ff5280e148c6014d0d863220dc5a0855711fe574266bcb7f19862c9c38584a5166a3f6c1cc9514828f01040a380c2998721ac66b8b352a86330a66bc70b16b2205c40a92c516d634b47428a5127b9330e5ac870b102e205466a8a1318924b143858cbf07522d645a58b6b08661a447ed8393160a52a418c8837084248bc5a04cbf962e20f441c8b5916be1da45b087a5107e17ac5a04c47911e20d4443426382ba2082122c02704c5017602e82449873210c714499d90862672617c02125c12fe607193968a371a3c28d451d8ad614725facdb316c122c61bf88b097e306b45fc4be9a85e4b3a3dbc6970f6d204e197881297a3054c6ef4bcf8e1a57325e2c5752a611f462b587d097530c94a124ba18aea518a4f4c3251c3d15be2b6906e866330e4071415d8ada0cc2071c32f02b902160718084829b05340424147828e02120a9c15301090436086808481b3036404240dd81ba021206dc0db010905660ac8084816f02dc04240c181820212198c56f010902d605a808482bb0cc404240bd817a0212052c0a50109007600e815c8037006c0ae4111803604423e9cb23161614345e244bb972a27a41928b77174219b43358ab317520dd43e9804d0b5e021425d8483098e130c238873922dd2e865d0927d064a4d341ba4ba9864a084c1198dfb1a3e0dd25d0cb9513d20c945bb808d011e12846b4936728d634d41098240972b0c9470f8109153610e421b8ab327362e225bbc81f16ee0ddc2ba898927360dd42c88b89894216da5bbccf3021215a496a4ac795b22b247f28acc957f2e0c412871715dd2aee0258b88949704047a74a3990de3e54a4c4a2982022b624f2c1c115b927165038cc91b9126ce1818fac933b48ecaa2414f829e021219ac3330669264e43386df07be455a48ac18904d218ac07182b3188d1b1e2d186430d8e4fe23ebc81d06ee079491047d181ce18b42cd46c780422cfa2fcc0e9298117ae3069384820333040804223864e47ac8aa410195de040422d822316062d240fd837f07ee0c4c5a887110bd5098e2f085df02ca11445d0422388b62d241ce82230202210c1898cd304722ccc2cc85f884730cb41ce8e1f086238d2111c31304462d740108b3f073a116c5a486c716060c941318b3302122a6c0d28fab04724882363caef162a088c5ae845b16920e740108b3f02020c4c5a8837f004607ec2ae8557208a2ccc5928607242220ba2ccd3350021088e0808b1500d22c0c1d1886b108638d2080cb5b04462ccc0808b031a0216644478cc482032d6c166833719ea223ca1c8b5b19ea223c5ae822316660b34577837f066e0c4c0248b3f0c8e1b1c18b8109073a116c08085f506ea0ddca15882f1692106c11080470e1607ec48a88728d8f2d6c67a888f16ba0c4c0248b3f0c8e088c59982cd15de0dfc5a88109073a116c19685f506ea20bc5a48b2508361c2c34781fb0b0e521a2fac56902120e741968b850bea12e4417422384462d6a2fcc263167d088e1118b031a0216ec592832521c9088e83b85a3062615f422d8b49073a33d4660882f111e2bbc38593f90092088c2ae8b3e8203006c0809220844707ec5ae8b51150a292c67f90291fea24641118a15063a379c6f18be9212628a427d8ffc8beb0dd4094812727de039c0e145eb9ea6450a2bcccbf068515de1ce81090a0e207c68685748a0f0e748038b85095a141c0d98577103a1b1a283c7d30a0d15de5c284ad200e06cc3638bd1065e0cc4755453799ae3b54528837126a5141e9bc85af1dbd140e2528deb1b4215d405d44dd92ce25b448f88cd1142017c5f286490aca433a195c56b25f6165c2cd90c709121f42171c0e90345052e244840481df2074717899c81db2c247b38b96817f20fc55d40bb8bea328a024c5f90092271407780bf09ba103405d820f07424fd41b1832b269d02ee2fc80110e6203bc02685f90092271405f84dd081a0b8c6fe8011004203b441b80bb064a20844ce957924d64b2ca3c86fd1326181205fc0ef009218bc31889c51bfa17e4008802101da20dc39286a10f2a1b5c105814b1a22013441080bf2896140a05fcd11004202fc22f959d27b902fe68890cb010a02fc30245039ea2294400a93dd08be4e4a26eccc1004237f42fc80ed253d0b8e40f85770af22afc104808482971a845d44049809203be2fc8313002102ee6fe85f900221cc42b88b951bd63562024cdfd0bf2004401088370092007407780bb233a007400d802101da0e5c0a580b30e6630ba0a5c02118c22fcca508cc2817701242bc85f9002220dc0a58603055e17ec05d82e2882b0e6c8cc42e38e620b8c7a4867085c73c545f8414b804217e407680ef009200746fe8011106e10548b7814b13661382118c2370e0d052e2838fc681df01242fc8011106e1a846bc40498bf200444ce84dd004203b441b80ef0e4a012462b9583247a219c36c882117ea3b2a024c5f9002203bc392899d09ba08c44f28dfd0bf2004426e80ef133a0124026806d0aa2))) (q (q (ReplayFast.packedGroup 6 0x912419c397064a08f41b98bf30a3b06bc08842af93662c2c47a8b151bfa2c643068b0f0ad6181c2cb824511ea2c5439589b31616147430392691bfa2c643068b0f055e20644cc856b08e62db458c955d16221a4491494930ede20ca28ec8f5162a37f458c860d161e26cc585856b048a49a457b86070d1a1a845888cc10ede524c5cb8a071bce165c23986be855f15ac395882101c6300c035851d055d300e2b595830a3b11842cb42af8ad60abc28e85fb08be496a47ac9b316162e9c47a8bb1959a1f6c1228243009a29ac2e18b0c974f0c4c1224a5b83b2085a4d9c57d0c1226ccaa248f78e6215c405d465d8cba31b2122c24508b623dcadd49758e7a32f247bccc1048a116c62c848d0e7a2b340268cd30996131c0e085410a5a20b475d87f91636503c65e881b0d4a12bc5b68ba10c0e21b63208c9e905b123472a8551197a1b7c037943e8e8b132c263852d1caa15448998cbc802f07b400b43efa55e568c90c825b8d460212122c2451d76096c1228b1107de223c47b8c4115ed0fbe61f825a879f4994739425b848a3aec5898ae3048a096c58a8b1312ea20b2122c86d1bfa2ec43a28b0d163621b4589864d1bfa2c64588871129b20f3c1228b0e879f090c4368b1307de2c6c3a28b0d1bfa2c642b58a5b079e0e5c1928cd31f323d447638f1094b72c44a6c8711048628cc5508a6d15ee524caae82dd06fe1e0c52d893d22da382c1a54a5b8c9a281c50a8f2723ae11d46078ba68e8b21b46fe8b130e8a2c3c52d8bb195c62e761cd92c694b72c6458d864716221c44a6c8245848a28d61cb8e34848b090c58c860d16222a845368af729265574aaf82dd06fe15e45038a010f06204418e831b127a45b449b824506951d164368a350e8a3f5251ac3ef162221b46fe8b1916262c6c3478ae30e22503c3b78a3505aa11cc35c8ceb135a3084249922b283d28d63b7868f0c0e21149458a070c82378c52d486d96263e7458c886d13670124587486d96362c4c4368a171cf22c6c58a87ab16221c3466087672b650fbeadd8fc913662c4c1ce83ef1632437c7ce43ef9bfa33141f78af6936700445878b0b13662c643098b1316222e7451a882d11262c5493793630e1a282473c8c411eb12e764d98b11072e28d657b8ebb11ed26ce0088b131bfa223c41a8b15105a25d461b8fea92eb1e8c1cb941887df00445878e0f163621b450a83ef08b62c42436c64714710fbe585811316262c54386868f0d5a28cc5508a6d1bce332449e8bcf059a2b8c93c837f1cae0fbc35e886d01aa500247bcb15163252ac47accc115c50bde0fa82f712e9232e11b833106f522c6a17836084b72c4458a870d04860c0ca7f825b15ee22c458c926f194a3bb44ec83df1bce3204639926103da35ac58b48b195ee0c9458a830304861c345198a6d111e2c5c930838d183a27dc4fd8221044a39e445b95b30fd21df40b6841b06e60e54427c5cd1599096e58a830304862c44386868f0dc20dfc93c8e4324de2c644478b170e9649844f889f7192239e462e8bb70d7a1fa412d91d30dc920364c58a091cf216fa34fc8cb041a057233fcc192b822e9a2c3c77d07e607f48918b9c88eb1094768445d8f66108c438443396fa312c5cc43f1873207121f7c31d019e0d1a17bc80d1022161a136c9f1192242fa068d0590d761ae40fa93ea819b1a9c3548a4080332d6440a870b00322d8406880cd04da213c76c843284db1c2c40b8815258a2daa066c0d116b200645b0883516be1da40108b41197e293c5448abd164e451c2ab8845141228044e58937019a34f41368b530f464d0a136cb270aae24dc2ef84d509a2135c2f0813f027a2af45448a4f1a7a272c5ac8b5f0ed21c2c40a826d114e3f3c468829907de0bdc3d488f517ba07b47998b4a84db2af45448a4f164e155c38588150d3e405c7da40cd96b200645b0883516be1da40109147108a280449b89451412272c5068b2701a22d0465f8a4f15122af413680cd0d3e0a143b085db07e1033632089cb16c200845a0855716b220d45af8769149e2a2455e80cd252204fc09b83e304fe0a0c3228817171e228c45285b10d3a11d4249845c87c71d7c3b087a90f4e3b22066cb61106a2d7c0108b41149e2a2455e84d709a213542ed80cd07c50fc626b84d109aa0f8a066c5db09aa135c13f8283171e3de445183f1019a19fc46a426d80322d840108649168103465ac801916c220d45af876900422d0465f8a4f15122af459a855d11ee451c4228a07141228044e580d116a61e8c34b87b71ec64d0c47f8fb509ae0a1414183210cae2e42068c8f70e161b84068824304d903465ac801916c220d45af88f70042451c5938b41166a32fc57880d1160a0c643b48845140224dc503893d0aba293c5448abd06fe22c451a8e6714b2107c7bc86430bbd034647b92d501a200645b088350e16450460188f7197e0ea440c8817072a486490b89b3290208548fd8bb10185300e40b88150906392a4d9c0db25a923de068870b109f205c40a92c481a32cd45ac801916c220d45af876900422d043858cbf0752293c5448abd102a2d2c5b584330d2232bc7ed87a106fa0e641c9955d264e2b6c582803f11ee4c74068827f1d4d09b640a8c051fb61c141cc924280331c2c65f8b59102a330c593826d16d610cc6578fdb0f420e641c98adb160a) (ReplayFast.packedGroup 6 0x326664c87a3002d326664c8ced059a3d3a676cc9719da48927a7caed002e52ac22d93b699333cfc00b8f3900421e8c7ac8ad719822bb464c8f4f24493d6630687a316793ba67868e84802f3cfc64b87a114522d740108b3f2b722d6c3068f4f1606292c6a08a071416379c4d485c9164a20bc2b48017073643f441e9317117219043468f6b0a82132c3fa847328ae3ba45a44f538aae3e927a8c04d14d53cfe67f87a51e7e28a40808415009a170c5358b329e9f325c6694f3f8f4a3afc4984f15913220a268ac6a70d52021264bc2e30e6233fa171cf151a2a223c61f82e281f303e48f242e385c61cc439e93b685c734543d08c47086209146e1888f106a542c6ef80490e62325491295a705c61e8c8168aec85c72cfc2ae8c9682570e8c09582e29e731e8c5ab4f3382d63a6200bc017072e2c0a792c83d29e1345668a873119fe2d747908021167e18343a48aef0e7a28a45a494570e16211416e81c10716281c5068b031bce239c45b8325072e37cc0f68d1306b603141ef89f5088a093420d924b022d345639e87311e4233fc3a4870b0f462d5c5a38aed00422cf44c58a071bce1be46f9922503da1cc40108b3d0e7a2d1c4c58a0d116e1d245768325072e35ac1af83df1e4a2cc418189f515ae08e611c8d149e4b16ec59185f90b862b5a790cb550f462d6a78acb5d0f461cc45ab48318e2220c2788d43116a93bae3d28e969a67207c2cb42f98e6a34ca022c37f05f2108c3de80449dd31afc35c81fb15de1c2c7ea4edba15e44b2736cedb0042005e5148245063239b459283f7066e210c080837d167e18341cd90452326005c7af4edb848a2d741cd806898c720f4a57436386c60854631859d06ba121ca17436386be3b6c1b146538ca6195c4684de5a742379465847f5891a1cf426584c70a5a20b21b6cc09094a13241b687f50e0d19663d886591441141e3988ca31036141a22ac33508a911a619284689db72074942942e9db309a42068ed884b71a9412d4ed98c6a09a462b82151db20d8440e9459285d3b6613482150c6a315c2ca8eda90b320e490283271db209a43158859042a4a641b08edb8dba549c12d4ed9864e20e4902869f15561e2462b8793113603aca5894031e8d3b4641e83dc9d9320fc1ee4c7b98f6041c96985b09d7f17245144bc593c22a5c5e24e2fa3222d6a6c8c17b186d35e63b493129ab31ebcade4d3587be0fb41ea8244998703046c84cbf85de53a2652c7792475325e577802316a12abe3b485be932f1a9c0864831864a10044dc8a131afe265c5fe430999221be2125d4b31111079e42188071356079c69a8c9683cf3d4c42188071356079c75d8f6683cf079c2e48cbe83cf3d4c421880713561d0c669883107020fdc6bc886b0226079c7df87651982517400281c10b860914661824b2446183432387b517bd092e196874319a620fc195824b1eca10b414583dd1e7e4372125c06b0ad20fdc3a18cd31ce62f9cae48ba1189e124c0878a970c0e00542ce8d41061212c45038a0d100a378c45b87a108961b9412586ee900f173464b8aaf1c5d0bce22582f3100d2abe42181e71d7e32944f88c49155e3d9c01092230c1a17046a08d591f0e330c0a4883107be20f41938eab275e4e9c135850f02fe18f275fc843155e3d9c7a987470b9a171c2e08c97197e330c0a48e071d57377cae48db100293a9e1cf82e2955f35e455789ef184248fc4f88c490eea027c72b8edb19ad395e2128f209cab0fec3118c4c994b32941e84aaf955e38be2e38cbe955f35e4557870f104638bc2b493e89c5f079c6bc870f260e208c54583f127d138a624e930c955f210c412837d194a0e3c1c18c9710622abc02580e925ee068a16cc6eb05b21b921b3c42506cd387e1ca91549c1f48c44244e0b835a35f26fbc0dd024d37b624e84812215377e3359386936f1ddc6378bfd136e363a6e3c6191e4935e60f38d789b67181c6264d119b4604341b886a70e1108c6397823083cf34440f38cc30626210c2e089aa9a23079c64b85c3198512de2a684c883cf3d4c39684a51b42079c0878d1083cf3d4c39684a51b4215d42da4043846e4c0c198872d1dc64ac40d7801522360b840f38043096e20126d7c8031e721f626bcc76f168d35664218ca5260e313269acb6f1ea534b600892690066330468fc0050489344688d86cb02192e6e1cc8b9a970f206c5c38574973704245cd92b11a1b12ac0714cd78eee1dbc66d4ccb821208f42ba8c7a99871dbc5974cbf8ede2c82652c37d28ae32fc6528af2997f0df4a2b945d194b0e3486f89aa992f1dbc56a4c6d8e5a15344004c37986e06a400d4c37aa9206a400e4c0384120d825d8c0ab20d92e9e66587bf233d26668438372909b1cd404146b38e52020a32dc65b084a21ca2bfc3f723550abe3599170848b0abc5858245062655d2157c57f174e0914426804d055e23d664b848d0c961fe48a8484d974e15fc0268245055e23d44d9457f848a0abc350872526aa4b12157ccc111ea524c5d3804d15c62c4447a8af70afe26d450682af1bfa42fc58a42af91ea2bdc1578eeb163115fe47a8af7174e2b341c082af048a30d45d88b191332557458a834b0686448c39580c510221dbc4268a070afe3784239916297632e9c6fe8bb1162926ce392848d098e132c251882c933352ac58c48f5a4ba)) (q (ReplayFast.packedGroup 6 0x2c24a468b612a7a042c8188b2b16360f845ae842b169e1c645be914f0d222ee44f8847312c203142a9859c8857090c356904b168a10ac394901488570f8452b8a9116ae3ce438992f51f0227c44fb85650ac624ec73c8bb714fe32cc8d8889e87c7242410042c1913611ec41c8b6105822d3c9028fb6858320e45ae86ad0e320f8c5848327080e404443188650a2601c41608413056e486c8d68dc107b60df44a7841b104a51e44fd8453073e22dc77343e38d221d9c38c8839158a295c5488383104a453c6d389f113ee27e44fd88cf1cf222dc1f1842a88a720e41ef85c708a62caa215c719070620944f8893b13de1a4441c83a9158a295c5488dd5085602ac2b2855b068a2d1459583df08a718ac432442b8706453c3488719104a27bc6ea845313ee39e44f888cf12761d9c6d381f503fa22ac006892512da10ac7598a5908f910ae78f84ed1cd10f8e0fa81fd0d221d9c1d48317063a0d0419e83e31d663c7c23b84ed0f5222ac293876087c71a443b383a9037e111422588d308360bec096819907ba10ac13e895107c61d74292807c88f720e41d48b6116ba2b1452b8a910c0e4cac5a7871910c221943b283df265a101c34884e90a222c24a9e8da7104a453c0fe81f513e227bc49d88cf08f62cac6fa831d1d66183c7d88b449d671a4446488c5124a229c2288e971cd31d843d482869beb165c2a98dd488f7187c2c6910d08f522fe3bc930e8a67231445f8532993303742ce49b78eea26da645c2bf030e01c24e9cdf50f82108c6454975a46a25d4323926d01f62cf24d9ce39164925d63238b3e817702ec2528da10ae925060d2924e91eb03b479f82452866552c1f389b28ff33c8c58e41a581da349402481a52a12116c62c8cf30e7a3cfc026944b11ea2c945728b230ff2378c4a048f591ea172456448f58e7a3cfc6798c59009a512c47a8de31d7e489c4a0c32d10721a5c38a86e50926274c2db8d69099214241b585410a964cb41ea89ed0db21d948fa91d491eb2854913886f0c8e2cfc3fcca1513b2256438a809f1df631bc84182ff14f228fc57e8ad30ca20c0c2df845d1ff62e3c3f484f71f8106966928d1e81db069407687f91a4a2c223fcc0ed15ea0dfc64c8cf3091a31646fe8b6307ee1cf422d90fd15be23d42639163099603142a0854d0ff225d4759881b0d4a12bc0f68b6d17420d2c3038641128226a47b540ed95ea2d3c7a78b0901da2d5c38881a51bfa2d8c5a78f6705b9350e6a1898a81db03b45958e690aee3fca076cf4f161206946fe8b6307ee2bd41bf8731169e07ec7488de11ece03b43488a071bce24f435f834b08e6031487e9162829703a48aa814b0b393d3e1cb8f4f1c693e6628584c29a87350c5034f8981d20d8a7c3c0dd0b3506ae0d5801a9e9f37f40d249b3884239bc0348a1b15c222dc80549538c2619545ef436596862ba43bc91bc843f0f54217842d0029069610f80490349087e4d9836516122d7410f8a071bce42fc9278b4e86cb087c5048e7916ba005c6208af506ca2d3c3b3871b1b722d721b2c73d06ca254c0d2889886cb0e5c024873d21c106960d283649e970e5c200495d87423d2a10fc21f06ca493c4ae4c97809a1fd24aecb5d043e0d945b187691656005c5a7898b1a8a2d14303856b19822bd438d859708e617a68958f5486cb2cac1b285e912ba26ce6608af492bb2d5c00b8b5d12ba116c5a7495d8ece390c5848833864a439464a482b8e7a1234417811f212917a65958365002e2d7456f8cc115ea20ac026883316121fd42f4483396ae2d7457a8715002e0e2c0e08cd30e7a2d3c3b387e3117a27641ef8de7247235aa415c30316b90d965958731002e33045ae8af51d020134535836502ba20cc5848f6f13662d3a1b2d39519a6325c5a7421f843e0d940d2c57d105633044ae8b4f16ba1d9c5ab8af50e2a005c72181a49057005c5ae857d10562d3c64cc45b285920ae6608af51056325e7b78b0890574934734436596ba460c5b1421f96ba460c7a741a59612021c122839715ea4f5c7c48b450d222d743b38ac514ae2a4477089d913aa379c7da86bb0c823e440f681a513e5005e6768c991e7e325c3d0821f1672005c4158b36802f087c6768f3f1672008464c8017192e210c1898f4919a63f2a10fcc99043e210c1b293f306ca326464b8f4997c60e6c1988ee286cb32641b283131f413c566e180629a4320f4047808b0ce217da1b2c21f1086325c1b280211e290d9610f8843192e3c5464c8c9706ca10dc21c801526020da4748436599321e8464b8313043e005c4218f49102a20f4380870325063484122849f047a01041f38c611f0e370c1b28a07141a24f445b8ffb28fd3e1e67693cc9e9332643d08c9706260134676888d1f0e3e647a490b49f3320741bd86fd13a53e1e18987a10e021c0c24f823d01c620840ae93cc843f326464b87a1043e20ac1898f598b862b72697cbe326b5087e79f8c9916c60c4ca168f3f1932330457a831315be0e2c00b8303009a33b47488397250e1fd410f90bf03f640b44da8245123a22dc41c832d220a27d4670822107be106c6974f4f804201245b14dc3a72a12340ae81d91a4520ae6e18c47111e10dc0d9882b002a0da429c870699db33b464c8c970f4233046518f511bd533b664c87a10a0d326679f80171e7232647908c972b71) (ReplayFast.packedGroup 6 0x2ab48fb8821107e2a8473781ed013202541284c75813202544378251942a33241c682509877025c04d810f187615d45fb88d7155a2a943208609193d192e39386a117de192a12ac7270d4207b412a8abd0e0a370c325caa50176192a12acab90e4e1a8438f8099012a1c1438082210f4209549039082886712942198aa50c9716ec554443388662ae42528aa90e4e0e2435080990136123432580f30eca4b7c63a8abd002e37847488f1516da0df42d088170ad605743f38357155a076c4ec89d5153a24f461086db12fa2b14447887f1a6a2b0263ac64b0eca10cc55c838903da026404d871f18ea33244ec87ea98eb0e347154433894a2aa42198abd17de16ec5524bef8e4e378478a87ef0c9510ce25285c115510e261c48a9d17de2af463a8ac1107610cc558483b870e07ec38e883b195238aa219cbef157a0e2454e838718ea2b042198ab90e46348c24690d28867026404d871f0ed210ca63ac389153a2fbc55e83870d621c2c6098ab90e4e302a358c6b11572304e1c3805100ee014c03a804f00e6436c66d81fb0e3a0f8a358c3870e3e1ac4605c07700ea01cc029804f00a2336c83a8ca9217d1ac635086b097df2fbc5608dfd15720e2454e88e913b2379c85f8ab10e4a348c6fe8243091a3784447894097df0e2454e88df17230fdc1bf88f5a376571a46fc07700ea01cc029804f0eca335c35087250db10e261c48abd11be2a549348ab911d2277c45b838b2b8e0f7c6b548e98fb6005c04c809b0fce420c3b287670e16417455848df8712493455e475387be571a359c7270db10e261c686b307122aa4062875301d2434a3a9c823012a01dc03a807300a6025c0278051152a4bc496a8cdb1812498407a89f911d2045a359c8230d661c2c38e8ab125e20e5490b46b386c20f7c64495c687c70f8c41246b18132026c38f8585146207b44fb86d91cf2333a219c4331461161638f8a3107c7304c71543898b8a16f455280e9152908d65b190cd0469073e049838721e906660cc86190c2e23220ccc849108a0fec3c188c881270cdc47a8005039e090c0cc80290d62251c62483ed0632305c0498849055613f445688f10b0a0e2400381cb2a59073e47a83e3039e2d8449d8c4907da0cdc424953d1e3916160cc89472762072c1c443e398920fb44248199128e10849d88cdd039605a41f183898332312404982ab07da212427e86b1005231d20ccc93b06320fb41a480271bb61ac44a38c490126212427e81730b0a237c45688f111c21acc1c489610ea60eec1e08199014e2e440a146b391ea073c5b08c4907da024c49d83190b0a1d943598ddb06fa10841bf8fa915e2010c5a948df98921ddc049458591be24ec18c83ed0692312442480931bb6073c3588777015616142a981730c0e13f40628027115a238406b8389203a2c9a5c8d1ab01ad1ace359893b039e353c5ac4a779512293c5c848f591ea00840e7893b18920fb44218319012621243b28607222629dc7c78e690ed22cfc1c18bef03da3a7c59e8fa50aa62db247ac6ad11bd073e0e788de81db330407641cf839e31244f180ed004223d439b86b321562cfa47ac1cf13c603b462483ed075220bc7628ce31cd9237e62481e70125073e6248b97039e1ab40f341cf98922e5c18c89470842429c6a084fd0d6233740b4893b039e302c4648bef276224240e5820107c7090c03441cf839e0df41bf83e31d162baa1f1c381059a278c56a41cf989235044a3842119ba05a45cb84fd27620c6485386b112760fb41f18027014e2324462890911be073c69f8b9911ea376c1c08e4f01ad23d60e588f5040134fe5928d3f145123d619b83a904863c04aa541cf98922e5c6a084fd128e108466e81690632429c35883ed12764ec41f18027118a237c46489091182029c062860710d6210c19b83a90afa3abc06b838117de072c0e7824311e9073e10081cf0ef22a146bd8b3287c70d141a4837f070200a40e58a2911922e641f146b198923b9c3588f0115713b9e85592808d631ac455e893b1892210c4358b970eca3b9c5ce8a989dcf108403b807500e6014c04b804f00a20fb44ff837f15622fbc0f68e9f2ad23a62359cc491fdd1ac63588c49100e024a358c8230d622a9449d8c4907da0c641d48e69155a4a042b5809310921d9430380690d664074062834903da447485c86de9cd3312485546b1989245a20e7c6b1039d393e2c2908e9beb18646264d618aea415a633c3251536470c8024c1b8c0e25467438844929f12044f0859c91a70e646a548ab842241f244fc48102191a560ae93a705aa1674541804d010a01c424e8f988867306c3f542c18d424652111cb5d05822d8c5b085cd0b8e3f5c56f8b2b0ad21a545a7889f090210cca17922d0c0e351c1be822325b5227e9d38433961254f421946958ad212349ca8b6d274e2d5c3038b092a7a1c4c72740838e4e020a293d2190d46036a23dc69f1db203a42cf445390d247f40758c5685830b0444d8b6108a62d3c7db84778d3e123476c859f04b603ac62b8c6710d1114e1608b6120622cac2298baf13ee50342e68fd7275a2b7a229cb2b0d5a2d846b084730b9a3f5c9d38ade88571a5418f8dd485830b0458d8b6116ba2c24a9e90311656114c4f8893b1a9e07b42154453970620945be85c116ae1c2c5a781490d424b12215c2c11136)))) (q (q (q (ReplayFast.packedGroup 6 0x234e35286a3193122c639386a1094a328c38284c11a4607642988575261120ee3968ed31a5220541708c528fcb0c9411b935b0726328484380cd06b91d4e38586d716d51cce046821e812b2cfc6fe8b40809f013c54c8095157a0e6c0278a99012a311455e47098e663d22358c5750c97129463d45278e261e8c89c4455891a4d5454143e3903615d40ec86d884b31aa464c42559db2167c2478487208e22c210dc7190ece44e20e2c6a51931026e9aa8b6c81331d04109835b103a3474a17409786e6234c1bd4095809e2a642e685c70b822a545528aa9073215a40e2407787261d041f7407580e6149cad140738e824aba029c09d040a0572028c0e3090234ca027c255157a0e3422a807300ea014403b804f00a6086c74c87b500e601d40288077009e014c10d8e990132025412a8abd0e2e115404d8097158220944fb8c5d04b208844fd88b713de3084438864b152a106c21083e315422a74193839506e5192e12a8abd0b8a01cc03a805100ee013c029821b1d32095455e87170136025c5608825013202544fb8c5d04b208844fd88b71552192c55286b10b962a52358ca9b07c62a72325c255157a2aa40a4807300ea014403b804f00a6086c74c8255157a1c5c22a882513ee28843208bb72acd026e22a807300ea014403b804f00a6086c74c8255157a1c5c1218ab90f56420c4ec8c81157d025e039807500a201dc027805304363a6412a8abd0e2e246c22a8097153a01cc03a805100ee013c029821b1d32026c3a9840712aa4774550409b80e601d40288077009e014c10d8e9904aa2af438b83251c5607b4358409788aa01cc03a805100ee013c029821b1d32095455e87170486025c04d83370c9627dc4fc89fb18ba26a445b8c430f1201a455095c710720f7c43386070d1617342e385c10c822a5485b8aa48c97095455e807300ea014403b804f00a6086c74c85858e2e209222ac255157a0e34039807500a201dc027805304363a6438b88250c96095455e838d158a115455c8585158201cc03a805100ee013c029821b1d321c5c12189f713f6317445b8c430f121d4c6cd464b84aa2af45628455157216145608891106a1abc869458584aa2af4039807500a201dc027805304363a6438b8585071a20922c2c255157a0e342c28a9d13f622dc4fb8c5d00e601d40288077009e014c10d8e9904aa2af438b8099012a025c12c8221064a112420d864b06e516164fd88b704aa2af41c383e288ab161422a8255157a0e343ed807300ea014403b804f00a6086c74c824318ba27dc55f4455953a095455e838d00e601d40288077009e014c10d8e990e2e026404d8e2b03da1c243a9845512b51c261928255157a1ac61ad864b872a173454a458584aa2af4039807500a201dc027805304363a6438b809901364bd44fb84559cf2309a219c569204638340d38180852b1904811425584aa2b046fe801704aa2b0414a8ac5111e01cc03a805100ee013c029821b1d3237f455c87150486420c4ec8cc918b233d454a8c95292a310a14ac07300ea014403b804f00a6086c74c8255158237f455c8715048621ac3d5908313aa308414a8ab11282066c55683898c8e3fd214ac07300ea014403b804f00a6086c74c8255158237f455c87ab0e2a420c4ea8c2113b2378c66482430d5a32c41108295153a0dfc62142959b7649ca12ac255052a2ae4039807500a201dc027805304363a641c48ac501f633cc558438990d64a043068255052a2ae4039807500a201dc027805304363a6438a809b19e6336c3bc83892319095612a839715390e2614a801684ab0a5455c8255156201cc03a805100ee013c029821b1d321c541c489df116e33cc1be83e387ee571a1c4cab90132026c00b87e884ab01cc03a805100ee013c029821b1d321c5404c809b03f61de412a8c72852b0a548748a9c852b0fdc1bf95c712ae31244ac893d108601cc03a8077009e014c10d8b9119ae09466a086070e6e1b6c00891128437094418b829507122a7410d8abd07c637f456083f71722571c46f895903da3cc21f1c21b157a0e2454e825110322074121809701362ae400b8f6f07c62ac40ee8725201e085c36a806f00d611545608049247a10cc5568607158a191c64f445587122a743b48b908867223c50843e384362af455c8389153a0a541288819103e207447489df116e571c1f083e284370e2454e829504a2207c40e82430132025404d821b15721c7c60594490b0a27dc4fd81ed1cf2317445b87eb0fd20964ae387650f421e9411083e10dba1c245628aa108be115210dc389153a0a5410d872308661ac474f8ac10eca0fdc47a443387122a7414a8251062e07b42198ac107ee45f4ae344338712090c12881dd042e0afc10d8723103a403c36a8819103e366c00283e391722a8210dc389153a0944028807700a601d402780730486336c41d8ac11826077410d4389864a094214ac25106fe0c9454e425599220a52128c25104aa2af41c481ed00a2014c039807500ee013c66d871d071a0f8a12ac05100a601cc03a8077009e094466d838903da3a4c12a871b157237f45608cd71bfa2b049348b911539095604c809b1c56245c6648c9113b237cc5608dfd1572005c3b387e484a310cc1c482550c961a8439387051ee21e8488d81d90f862b1461d8aa904422af40f68c750caa) (ReplayFast.packedGroup 6 0x2324460404f809e066253bc04f14ed00de02780371d6514ce02785328ca700dc0278652936f013c4db4aa9806e013c6ac44dd806e013c26e4aa5809e00dc7bc40d1809e00dc068467f809e00dc33f4965806e013c4b2405d809e0172550c04f23412a56027803727d52a460278c7c83ef013c01b81f6951b00dc02790f29513013c01b9400859f013c01b82ce950b00dc027915e80f700dc027807a82db00dc0b64a81806e3ef253ec037009e2faa4cac04f006e26524c2c037009e26121d5c037009e0eaa53cc037009e3f3a53ac037009e4202213c04f006e109a097c04f006e04ba538c04f006e4a22536c037009e3eca535c037009e3ed2534c0371ab928f601b804f147929960278e1494c3013c75b40ff806e03fa4e2c0371fa126760278fd29237013c01b907291ef00dc70c400d806e0032454c0371151228e01b88a291eb013c01b8ff091d300dc0278ff8914f00dc45348a1806e2282468c037009e2e3a466c037009e2342464c04f006e2332457c037009e22ba463c037009e231a03ec037009e01f2456c04f1159231602788c880bf013c02f48c3809e2312452c04f1149230602788c0916b013c01b88c290a700dc0278d3c90272bb457580fb15dd1c964ce88448ddb2bc45a5942716a514761bb851d06e516462c8837289831d1c26045ab8e3e166638b8b508a0f4bcc03844df89be2cca20acae70e3e2cca14ac29515ce28c459942958b7a2094572871f16490716a17881f01d222d201cc8071e0900de01b8a89052a00dc54481c5082a052453a803920ae2a0220ac03712350c467c2870484a3446c99f41c594e200dc18840bb894a1a8485687270f9a1c149b093d280771cd45cd403780722a0439880370b3229d201bc0391502378401b8dfd00722a04398882f082a02ec87e8a6b1bd500de5468037150a224c5488039150249a4534803b14f215c425288f726e216d201dc039150218343238d41141626a42bb841514c2013482f8f6a806f29b40e28a7d0e362a343bc87db00722a0401d80371132008453c8f05140e28246648e791b9236e41c587a10a0e29820e2c03915021a8439280ba807b1e848564039807209440e2803d14fa1c4461f8a64838b1a5c01d8037156a270448e803d14fa07144748cc10071071601c8a6904a2325201ec03904a2316201ccaa114c22a2401c8a750dda2a845308a890b562a4401d803d1d8629f40e289f7176e271401c8a7507322ddc1f841c5807a00ec7618a7d007229d42e381c510491e2e1cc88128b570a5401c8a75007616ac2e38a710292408c70e848d0c82127464c86a5258a1c2c67e45ab94fa0a5401c8a750b561bb61be85c714e2408c70e849d0942038c80281b315662a6c47a45ab807a00ec76142958b9a298212bc78b1e5909462d58a8d052a29a41288a89007229d401d80370dda29f454a885314ca1c5c12b8891150a2a766e48c5d13ee28c212bc2511512214c5328717007229d414a8a690b562a343768a7d152a00ec01e82571521214e01c8a75052a29a43768a7d0b562a34109953b10a62a745308251154317345444a9dab460e4c409857501b62a663518df0952b2a241be838f071a29845328a9b10264eb4ad184bb01b6226c3518d068ddb00e453a85ab151a0a545348251151200ec01e8ec3071e0e345308a65275a171c53845ab8dda16ac538425784ae2092376c25110860a54534803914ea2a541288a89007a00ec7618a7d0dda27dc5db829514d201dc4e2ca650e2e271254aca89071e29844f4944d20451bb614a8a6904a22a2401c8149104a1c2c962848d04b6167214ac25115120a54548802114f22a543898a8511222a3430683831a82281c64086ec952b09445448383104a27dc5db89c58d2e2ad2376c03d007609445448ec314fa00e453a85cd104a171c53081c58e161c5c5388a6502924b142468ded03890a562d58a7104a22a2401c8a75007600f46428bb7142e1734637829514c116ae12883118b8e2a2212bc5ab13ed094601d803704a229f43768a9106222714542870d1962270448e825714db330453249c586221bb41288a7d1bfa00ec01b803d138a32d44e0891d04ae2e7453249c58e161c447ea8a6486231bb4548825114fa29a44e28a850f6a37f4546868f007229d401d803d0dde26e45db8a171cde21bc12286410c8e0c4453c49c58dda2a441288a7d007603ec3d58cb1151a2edc0438a171cde29b2376c25114fa1a3c01c8a75007600f4010888f112629e45468a850e1a262c5038de319da1ba2128c03b006e33045328d2514d209445488021111e224c53c8a8d150a183438a837f138a3502128cd2519822a545348a65007600f41bf86ed150a32145328a6906fe2a341fb86e11372312449d82508ddb00ec01b803d0f561c543764a959a4a29a46608a65007600dc01e8dfd150a1eac38a837f0ddb1bb45e48dc8937f12eca4e495b8426003c36f4927a0fa084413440398072246e2e08a8891eb0e0c53445ab976e321201cc0390b33170c7408a608073170454480390e862a1201cc03d00761c2c48d8a7d196a2edc50b89bf124e23d453485c115121b8401c895b0b56170c3218a6114f20e8c2cc495b8aba29e40108f131521246e2e0873d151123d62e08a890e1600ec01e8a7d196a270448e874914fa1c2c01d803711d3095c53248df9036)) (q (ReplayFast.packedGroup 6 0x12242a584ca80a308cc13c830705c24bec028837280f7208c5b38a630fa2070c4118a630732012c426812900422ce45b387d1147602fc0828b0d024e3a9c14b8421018a297ca328b37070601ea094cf8b216a19c40d38128852f012c1cc88370c560a5c17a8fb111c6226c244848117c201c406e8ccf10cd20261cc8f3486cb191c3208f9321622c7a04cc72d0f8620ec404409586ca2d0c4188b3f01322cec6608ae9012a005c7b78e2315f9325e893895913b2388239fd1a9108d0d964188b3f01322cec3bc873f19822ba400b836515fa4d646dc824513ae0c9c7a543659062005c59f80991676210c39f8cc106c920c639f8cc115d2026459d8dfd168620c457e922305b920c63a1918901291cfe04c8cc11eb62cfc04a8ae91676224c388902e81f70c9c1ae835b0b124f94399947902f6006c00e80da812b208c07d80951686026459d8b3f0e7e2c7c6608ae910622bf40fd837f07ee488c5b786911aca0b740268a070e16379c49e86bf069620a423980c522c520c6076882301f602545a18b3f24d220c207dc0ed01322cec64b8b4301f62cf43ed92bc9abf1ec44684c9781da1cfc58f8d5f192e0ea404387db19822ba404c8b3b1c17005c9b44d5f99822ba41c5837f15a620cc57e4c9781da4ecc1228cc115d20c0c04c8f5b167628fc64b8b3d0f56274c7378a17143639e445b931b0fd21df40b64c9781da4ecc1228cc115d20c0c04c8b3b24ba357c57e473f9d3a325c5a18e0b0e7d20c61cb8cc115d2026459d88311679382e0768099167615dc1ce882f167a03ec3a18b3e992f3a740768c97010e33140438245104602545698cc115d2108467089551842497481f8b3c992f3a7439f8823012a03b46608ae901322cec2bb8b3d0f5600149b447459c9244a4824473f8b922b4a1d0c56905aa2a0c31e409998b20264076889307422bf439e9577192e013439f848d0e8934c607986d7099634c43ce473f87422bf4abb873e992f0e846208afc8743116c56983a1013203b422d833718b2224c4f18c968d931cf467990fd095d026622d809910d6316444c873f17de1cfc62c809910d6226439b8ad303823304574838b16862cf47058afd07ee0014122832d2ad2106c74588150d4a1b2483e8e3d93da38f2364c6a30d4a206c40a87990d9203840a6859f00c20f5a745c0991c1631644358b3d16862bf444c87371d161d945cb8a01184231bc87392c49d17316404c886b277a2262705cc59013221ac7e188988e7f2b4c1d0c5c9163d026662c8e0b1d161cfc1d0821328360262745ce0b010e4ecc7458b2d195a286c45b8823012a2ba4670957715a53a2e705886b198237f44a085691db22db2736ccc11bfa36b44a04e0b90d637f44f1894118d3116c64b46c58862361c29e8c690d8a06c470546778cee0cd2734c08f011619c2727c189081e0d72715c8cd122208a2714d05b1d0a302439687c525553866141827f1549385640b88150e7a4b124b4c96911a138364b988cc8a3b0cbc28e4deb81c604349104ddb810a4dac95d44af891a131c265852d095e42149624dc9874634d24bbc9771181370e53589d499bb12346798b6d0e7a42142d0935519b936ee40d8cbc9b5b33046fe87f5105601321e7c3cf17cd366e20e8aa49b0b038c1bd49278e82249a6bdc7411c12249e22a8c57124d09be2358e2904de3a9227cc4f902b919ae33595c89abb023c3e494349ab301bc93b4d3f864a387a507c431141e31e269ec0850b3534d60748f89266e05724d8c9b1165d1b1e3638b329a6715a49624d298912411a563c2450842406c5634d1d8b421674134952702b920ae41587f49a0f03a41cf804b245a4be40934ced8c661e3c244927480a7207c0294a1f8c82191c5d58dad16811c6e676871b143d33b6577871116a1337e4b188d08a331e8442a44eb9ed613ac28c88a51309337608f804c84cf1234289850b04ce41f266bc06b0f1a0ae45cf43638ad203a41ca836287df1cec1c983ee912b10dc44a4ccf845e555a658c0eb04b64b4403841639036058c0ae4ca98c66441a651c81527792b1613487e1857e1a0e39c907c88834db458442cb837629f2001c71300060a7e34b87ab288e21bc50a8a131bc6233c37285211ec5000e38987ab0d06335400188cf13ae19f43f040038e260b2c220819d119a2444457897f11a21eac7b193430006281c5048de3190239e46bf88250fc6074412482288007211c4228175053e13bc2e888a500061362341c7130d05110638987ab10e232345098a17189239e442384410fc50b2e34b87ab0596285c73f907f05a62b1472d42cb8f5639e45db87e3059635fa644c0171ef931f635186a501b531ee9aa901c984f0cb4613801484af084c1c98257243531d666f8a5698872b5c2e28b30987f2b542e28b2e98770824244807082af15ac7b28d851ce502fe05f801f02ae022c41f832d184f10bc6ad4c13a60e2542547c1e7108902fe2b5883f066a023405f81b30bda055c5474c0b9ee62d7a5f5c2e717a12f2608491ff25c52e6e3d78f7a97231ddc3ba88c0971f2cd4aa1864300422d02041c48d0c82205c40a92c505aa39cc541859d1dfa020c31e849d0a26290436e820d20112b16a0e89d69583179c2f18a690c1e230a55ec1bf037655344604ab9914e233255ac3f51de92ac645088c0955b2d246fe8b4c8333) (ReplayFast.packedGroup 6 0x7b46b5835f07be3fec11c8adc8ae71d0c3a4873d192a152e00b8a2c8a6b3d6459b44db8f9e20a46ef86f51ce5131e5af8b5916a61a5c3d18e60886b20f404584351ab5118635185731e490ca635184610dad0b8e194924080f701ec04a860d019e281c03d82e31f22224c71b86c6896f248446842fb897e1682067c2e300f63e4444986c7019e12dc04a80170ed20bec7e28ee10d22275c62488cf24a6211217dc2e300f63e444498017127a033c25b876905f6181c4ed84c71f3e0fdc1bf91bd0e161b6a263c84305c601ec7c88893019e12dc6e4804d09b61c2c38a84c7091a1a8469844db819e12dc03d876906060b8c7c88893002e0c5477642fb8ed2033c25b830305c601ec7c88893002e38dc5048a0d1cf222dc3f383d30d020bec7cf957715a20c547fd42fb86060dfc33d40cf80f6025432180ce824f05f461b40cf85f601ec04a86450c920b8c7c88893166628ec06781271f8a131c00b87691e0a281c504893d13963d8c26882cd15a2136c4ae8f9e89b707041c0867b23b229f217dc2e300f63e444498b330ed201ec7c880cf024e0b8c4498017012a1914324884309b62ccc26388451476090c5048a0d139622dc7b193430396134414e8201059a240c4848ad1119223140e082fb05a60fec2234127819e131c121807b012a0b8c7c888930d1e049c5258f9f0ef21c345cc83f7140e2824a9c8de71bc639e491b8c73182a14a40fa85350c9223344b98d3b098e38ac00b86e88a6b378c2ae865711fe38ac18e8a610dd5049e06784c700f602541718f911126049c0f686431a862cca18ac3df07ce11a4122843118f23644630412780f602543218337019e131c34786ad048601ec04a82e31f22224c42186411666192432281270ef21c346a18a091cf2272c5cd88cd120e35aca698187062a07fc0e58f82862b210c14c87811aaa105a067c07b0e123e42040c0cf01aa2ac203dc02101da01ec122842107ce02049fd8bfd142631240498d651f3e34949fe408199820084076807b048a0b8c421889924d201a47cf407b806615ac41f88b905c6210c0108899017e330403d88270fee0204395859d0fae2dbc9ec407b85c6210c010889901da00cc66084b70ad620fc3208e81009a14d41cb8f9f065601ac4a7854b1eae01ec0ac83148a974fec25793fd03ce48ca29ac8430a67008471a44c787a62cc225bc3d315cd0b8e171882887a7193432180ed00420252171c2e30e8603b4326884307a61cc429a43d39086493a171c74307a6008404a86430d8e0914435870b0e7a1d245978ae70ef20b8c9ac43d38c820a4e41e8292870f3a14252866524b50cbeaa193f90e320f4a184c63517c1057e31982690c5620e4996815f10bd0b8624688df277901461c38050852f206c2cd426d8e8e153c2654247884248ba0c2c0e7030a3cd2007c5c1001d066e025839f0336341a119c04b073e066e8208ea6829723144994127966e2cbc59985351316422a03dc4a3096d014638e81fb1341003e4118b670292298c028823314be003c03d848d272a1ce42ce92c5095e2074352811f0232488203dcae7165e01eca2289f1127627fc5868839264a2ce44f8893b19222cbc0fd871d070e0524a738e9b0d7a40943b284731022165c6788607165a3e446c4407b965e1c741c38b3722120c244f8400f96660144573838d10462d9c53181490466297c51889f11276312400784151476091c2ce8a830b2e031403d8607165e049c0a5819b04d2549c06e801d0d461b740f689ed057e353c1a38b0d062e20e41ed424796660144573838d10462d9c51889f1192211cc24693ce846748b488f8d35038a03a48aa94c1140a16740c58c3a829731243038246824f315c123400f80a22ccc4118b670292298c007848d272a2db4598859d1506181c0748a5f25ea27c4624893b29e603a40628ae7071a09a462b952701ba1a8c36e81ed1a9e0d1c5868317107210bc71e400f9046298c0828b3300a210545738b67029228ec597807b024e297c916911f038a052c53791550b3a536c9c0885700c22174007412784da498203dd26113ee31744f8893b19220e344118a6302262d9c06280e914be07ec2c383470696203c1fa85330ef63a6a028c82314c62d9c1cc804b00f61d1c39a874116662cc45978051031e4fbc082937b024e088411780e901ba297c2268383183a3b0c3d687af0347383424c40518346208c5b381490b3a068c03d87410e8e1cd4598870b052e01444118b6714c6171c0748a5f01d203145978b33165a012c0a48a3b03860e0c97a8abb13e227dc4fd8c371922312449d8947129a233c73c8bb7116e2f3c4c5802d166e165c13482332902113499c923705ae146c15cc7a31ec64d0c7f187e309ba36d2119c399065e08bc10182712aae4afc15e943d10be5544586841b2541068e03d874716661d0459782971046298c0258b6708e6068c07493c514bd068e1cc81a280f70a5c4118b670292298c03d8232852f208c5318b6701ce20240c292968467012c1cc8279002a08cc13b80710912132c285859680f7208c531804b07322d9c9f7810511964dec0938b31095e088411780e9165e037452f84810706474426340519046298c025839916ce1f44426805104f201ec00a8105157509e60258399052e01c46c9848104ee08bca408df684ef09dc15c8278852f))) (q (q (ReplayFast.packedGroup 6 0xb6e1bf910913e224ec64881fb0c0e291c1fb87850686448c1a5831b063a1af40628173150a11cc2d08b22845708ac6fe8b5505b624f450384f583ce2e5a16dcb47045637f45aa860d012a5584591856b07ee07ec1bf8607207a0d2a157c22b168e07ec1bf8243066e0abc8938a0709ea24ec4f8884728920b6a27ac1fb06fe448c74d82dd05b72d4c6fe8b54855f2d1c1fb8b551bfa2d4c7df8e9a84572d1c0fd837f04860cdc5238b510e361d1427a82db16a6209445f89f113ee27ec5aa8c911276317445b858717f6441441c822b02ea017c4b6858d1d3641244078693055e11f22c6c24306fe07ec27a882513e224ec4fd88b71922161c4fb8c5d220a08ac45f876511e62d5216dcb5104861c6c3be8b570ece1a1c27a830303f60dfc1218a470f6205d41f9805f12da16344ac89d908923b8416d842511ed16360fd837f1bce24f477290490b1a2a223d8d4b7224e25623becb510606090c38d81fb06fe181c0108b3d0c1a2d5441a888f10c221943b283df192d1d165a88b47185620ac5a88303168e090c38d81fb06fe0cdc3038bfb0efa1fac3a289d908e6379c35d880f055e0d1c98f8b228efb07ec1bf82430c0e1d943bc84fd0efa2d5441c87b113b23324882886707be08ae8d7822a8f630c0c0fd837f0486181c3f48e490eca13f43be87b116a620944fb8c5d220a35346d4822b948e52dc1a591b102d608ac48888c28f631d9443088671746223c1ef82db16ae52dc1a587b1084a3cca415cb51168e25646f390be823f047c5918037206e2d5208fc11f15ae40dc4a0411fa06e37245ec873d1056047a4a0c02116aa00dc59185c316621cf42b4882f16da123483c92c51506356431e86a504b62ef4133821720f9240e2cf80c513251e2e62b80e71a3909e613c8e07002903960728c7d173d184626886110bbd0fc61f8878b0ae9221619b8885000a394c04a80ed1a82282c4d4886f10e61094607803719aa31d43dd81f300b606fc2a541f3856a23744768d41141626a45008937140e24f44398425181e0fdc4718007063605041a283430bc6035c0f984ea91c73504500893710e6109460783f7056a23344768a690bc219cc471486d9db6166c436859c91c7464c449c31d028122164218b9c90db143c31e817f1765217e4f18c68909b06e421295689077196c88188c89063229c4bd48298d521a9c06d8c5490132bec59794ab15cd1f465148ac922762b522b3c02b004e163a0d5c1ab07b50a8e449883d049737a49518ddf049501564498c52806f00dc189803700aa0a8c2b387bfa6fe377a2b3c055006e0a8c3d68709111a20542b347ad8f9a1f3c9ba8895002a3b7c9b0857523b634342dc4709912a1b1685284ad0aea0c5668885b8854715f49e6413b80420c5201bc0551d76015401b86c5004218742be8cc102760e5c66989f30e1607b418a8c388277394c02a8021012a187409d8a07141a22dc75f93d107ee17243fe913b159104ee78288491a822214a2f403780aa33d44498101073a20bc36282cd00aa224c3858021012a155c30e80171f7e2a3c0f38a07141228048c68de71cf2272c49b854719ee1f8c64e86bb171a0a8c6dc8aed268629c40e586490bc2214c09d8131006d1b1622d86c51a4a17244f18acb14522b5c6bc8ac88d8b3aec02a4681912620f4362829280ab210c51a868100aa1c223abc7bf05691c262e48b6f1595015602a861d01da1c2404a86470d0235042e48a0118421d0c7408c6f15ad015630e80ed0e1202543238f970aae1a0439587ad0fa22024607865b10523504500893703ce177c2f0875709ae135493d88d1063a0c6c47688a300aa0502414c5c91fbd202630e8a1318923a046a093d08fa303b4323861d17be0fdc74093d08f5b1a0430e80ed0e12025432387ad0f422f7c1fb85c9144a40aa3d6c6a10d0215f482d95088e131a042be8d2c8d03210c95e868114023084076857d0022025475f86470e12391c913470990864f6a340ccc10c3a15f44a08a8e8ce7029c0b281408a971bac34542398a961d0c11c8e81292115ce849858b15190ad632d8c0f11a108e611c8b630a961c245aa868115ba15cc5a685c3173a2cdc579804d0e860ad43888cd32a0e43346378a151bce378c339906b196d0ad62b98b4d0472152c5ce874319a6541c3848c8716aa2bcc3888681009a19049368e7317ce313c249938321f208d48b189b908e60ad2384ccc10e122bca3a4ca7511811c262a5872b0d02090c026870906db20a41b6882e8e131a0429a46eb8a3e1b6e464918e8a9708e456185730a9608e4a6641b38a720ddc0d98ab28d0308e41ce8e348ae708e462c889908b62b74a4782390d021cf422d89e5105e43f45b18bef0ad2123470a8b6d1ba6132c30390cd17421504436411f99e6008424684af19ba047c6ac859d25be36ea11cc5730472116c56e8ebb105e0e6c87e83970fea523a340c45b0a6919eead192208ae708e4417839b0ae5190e4518fba8ae708e4762801719a628b211cc73116aa1cf45a6868f0e862d6c3a48af30e16008404a83030ae6209c11c8b370aba005ca2b854b0b7e27644eb89d513be379c6f188cf116e2e949a1822124e62a8c6ea86bb083609141d78fe086bf076412042398ae6209c3a1873116aa1cf45a6868f16b61d24579870b28ae152c2df832513b2277c6f388b70d76) (ReplayFast.packedGroup 6 0x2457e92ef1be2080419280951682173456985f901d20e54a9a402f812a2d040748a3a80132d144f188d3168602545a080cb1d7a2c3c1c18b450d2e00240178b3f0e262e0c3d187670ed627c44fb8b3b119e2edc7188ba5044202ac5bd855308620cb41bd8dd31042064c3519549021a136689e8d5b1d9a092e7348eb48157032c5878a3f062e0c6c18e843106f6064c13e87630a42115c41884d8805f032c0178b0e801302545a080cb161e0e0c51f8009063a2fbc59f802f88622244017824b0d0a361a004c0951682032c5878383147e305459f871317062dec3d1852717de27c44fb85470a8a002405588cf1cf22ee47b18a7f07ea150a60ac095168222441258b2d264a27ca5f7c6970e262e0c3d1852713e227dc2a38545119e2edc7b1875d1c622e9422b84d903a220c25dfc31d114d234e5d983f7168a02545a08369167a2efc59d8bef0b822ce42e681490e16234c5694bef93e231246a08bb307ee2d141b48b3d177e2cec3038b9e97b307b43414bbf812a2d043878d6518962ce25d9c09521512e8e4f889ef1892308445a886e973f02545a085c127812e76303859722252ce604a8b4104762092561c095168229be2b4800e93c70da459e415f8c6a057a4eec17d003510d60d68434900f02545a08b3b100e3d522fbc48108e10da61b487bf13b90da604a8b41158608dc574838d158608dc57482210bee2c3c04a8b411672300459f80cb0e3e0c0c57e832513c627dc4fd8a6f18ba22dc9d5825308360da40f68d6327452ce6561823715d202545a08b3913e220942e38279163d2ce62fb8b0f18922d0c62f923b22261fc491149e3812a2d045be85c713c62cea561c5f7161e02545a080cb15fa29c45698a9b001d29c604a85cd168129be04a8b4101962bf43e687cf112a00543348a3b8b9a2b4a2fbc095168220f42fb832d262e1f3400a8e17001d28961108c1c943b079c91d49e58e1e2542244c15d1c021222455c7411155275606e8085074d20ae0ae8e0110552686196821f120f049c1ee475f82ba01b4247859f13c242bc05b83d68d671904510469d90e20b4c277c75d0ebe1a7427785230a8725dc26c429d96761c3c59e4279812a2d0438b871d167a1fc459d4205840a0d640ae859a847702545a0823b071a2ba211dc0951682400c11d80951682066c1c78ad2847702545a0838315f9086e3a3827880eb1d0403a419390720f541ee840b186d064609383d4819726840c989a1075206449d98b45019602545a0871f13ca2ba20c9c30302d7080457440cb944a27c4065819107524ecc5a2841d083e02545a0893b1a9e07b41c1831907c20d144fd88b713ee39e44a389a1147e112c0b5819315d2399c47b87e91c921d943d18b3d0d421aca0c9c44b03822b4c0b586ad147e090c50e8b3d03260aac14e87e307822754554419391ee1fa43f5819311da241411d40cb944a27c449d80cb040302545a0800f0b9a0fc4569419187c202545a08383144a27ec45b8445063227c449d834502d626847f28443234a353c4a38a3f0776375c0e58191014e0b240a188ef11e2241c45688c70402150c3d3821a944b268404a8b4107062df497a8a3116762cf457487f1163e16f42e58b2d00762b4a4f1c7f1163d268659f80951682278c8018b2d075202545a089a10c82173485849f38b7a2c7a4f2c7db012a2d0438991ef167a1fc450e8b1f0b962b4a4f1c5a313bb02540078b4093ab029c84449a1812a2d044d085c11659268604a8b41161e0f841c189a10b9a20942e38ad30e162c7c2b489d5127230847ca8b451d561f2c9058b3d0e1e2cec469c48d11a64b124eac569063202545a08345018a41e459d80cb0e1e00ec59e49a1961e27c44f7809318422d0c7ca8b451327224441a8095168254744ae8ddf001d25760178bbf11291a1641e8431065a1f24a0b90b5035a1a124a0c5750b7124368578c8b07b51fc639386a10fe24b12416c727091a348c10687f118661a8465e92df20d2167c8758e4b01091fc63f89355091a30cc3938d2325d2296c76b89ed0ad2207c40b86a1197a20b45f78def0b420184002821f206520b63f8848d18661c9c3508cbd25be16823f8d355091a30cc3938d2325d2296c0318ed7103e1a8465e87f1105a554444a89dc905b1c9c3508cbd26aa12346198d2325d2296c03187f11dae013441684ca8fe312343cc87f101ce4a6a47ac371210d238e39386a1094a15d4087810d0906243423848bf8d4a4ca2263cd51098d12260ae85970b36122407080709057057469e47dd80fa4ea23d8c68f196a0b6471544298c2e10a2292cd4119760fdc2bc90450696204418d85e10bbe2f7c0b2852511c51df60fa87459ec61edc349c4d705711a1e247847a86131abc3438b1700422d041ef8607061209a414c82bb0d26314c9728b530d2e03c4a8e802f002a4b8c0c78b350aba2c1418c8a4f290a23fc49488f5219e366c2ef469384d20aec184889501e303c45df4687a6464c82342cf2b24920dea2c6cc010f86314c11885391129161e7a98b268853266c503842883271f7455484430326112a16dca1b116e1a1422242af8b9a50241f88ad684570abc1158b52855f090c19b9307055e24ec68442af84864c1c1578765168e07ec1bf83370c0e2fec88482db13e22d54648946f1072219c1ef912306961af406284730b41)) (q (ReplayFast.packedGroup 6 0x7ec7fb41f38e5600cc7408cc1009a0db20f7c8432579059e644897c80ab10c402a40339982059c11c803715ca00cc19681ef107a10c488981f305462c9402ac0550d010a8e03d80331dde00dc41e80090ed23c6c5048a011cf224dc2df85e1164604b4690849b1ab507ce01b8cc115ca00cc00482a3164a1da478d8a091cf216fc17f41ef82ce00cc0f780ed047200dc889947d03e50bfe2818b2283e703b401b8e39164a140c3a18f1919a6529c5ef41ef875200cc6608167047200dc07687f91dde2b9451b8009222626cc0d290e915f1069671c8d4107ee0dfc5008bdf184224dc3dd81f30bc2177c29282b5026a135c0f788a282cf059c6fe80171072021c6608033065a0bfc8779423106237f466081a485ff059c17f8dfd002e021c66093cd022616ec7f693ec91a702340458c269063223c2188d870c8610d4a0b4643911e0a4a24dc03327110bfe6fe8ebf1649059e0b38ca70d99059e0b380871cd9059e2d180871bfa330401980090a06005c7df86cd01da191c24d81c721de1824418855710de28545098a17143626446f188ff129a39e445b85671d7e43ec2ef80af02ce1c6c65b852108ae190a0b3caff15d632741bf871505fe059c16d449b8a061b3441c8cc1006615d45d092711e561aac24d867508ca2e142978b788a071cc46608502906300dc11c8dfd002e2c042e48ad708b600dc2e48ad7047237f45a88b471ede0b345764807837610942224527804e00a41a543c59f7e01243668f911bfa208c1b28ff51426233c2378839065a021c3ab852703564cb40f083c506e60e742a18322835737f400b8049065a20e44338765252a06ac1ea4757803e15b413185f388ca165a237c0490d9a3e446fe882306ca17cc7fa8a171cf2284c467894d0cde18ec00b832d010e20e4303885d0c6a057c0ae82630d5611ac237875707b609ac13e8c270a7e1504660894f1d02040438587e917ba32723abc009025a00742f087330aba09f45998bdd165d17ce024832d107217cc134863502be102413188630d560adc1ed8733003917ce6fe8cf5065a021c41c8861209e3b742f946cd907237f44478c2e8be737842d08543952e2784293c6ab04c513461228b1686d3096c07d436581da2d8216dc4d709a22ac2162c00f0b9a00ec56f429d93de308414e8dd50d1e2d5ca878c3c853b27ec45b89ef184227c449d855714d2158c2b2892f114622a4470829d16360f840518345038206fc06b429d8c8e30f443787572a1d09e61348488834337b419a80dd020617cc06181a1030109561c1917484770c3416242018f523dea0b8c1fb1d3601441a18171154105ae19283771cee488207dc59f04aa123c36a9254812b22946e5400981f62bf40048b43176602545a0816b0c0e2e7c59d922304024c3c574416b812a2d0407d8afd00122d0c5d983f70706313413c816a838b08a40e8800b1aad02ae19688b90d521a9c5e8810d26a60dea004c0951682171c2e6800f163e2b4c561800920ae2cf2004c1c5012a2d042e38b1f15861734569800f001203ec57e823b13de30844fb8bb701562c3c41c8365065a387408488b910e6124c346841b2549071604a8b410b9a2b4c2e38b1f038a003a11dc09516820e0c2e385c10b9a209458f8b2d15a6071613c8ae9007635ec14e40fb812a2d0451d80ab161e0c9c04a8b41072a0804574838d01f644940e28b4317662b0c70f80e904f2123c1ef8db30b3d07161ca80ab161e03ec892809516821a1c80140fb84020e540558b0f064e071441c84071c3e03ea0e2c20115d202545a08b3b24c227c46248c910e3a0e540558b0f064e499c5a140cb864a411c5d491a6815702ac5a180951682032c57e85c70b9a2c7c5698ac3038a48b431990471c3d08ce1ca8325208e2ea49b24219847a28142ba8c5101b5064e21082db214502ae0048421047600be1f38a4510e60b6c7cb4009968a002457e80ab167608645a18369167a08cc4f88c49005e317c3038b9f222500be5878807168a002457e80ab167608645a18369167a08cc4f88c4903260f7c20288490c0e444c0178ac324010d3e12d86cd204d08ce04a8b410b8e2ce458f85cd173e1c5c569823315d108660048afd01562cec10c90470a862d142938793069e02545a08a3b0cf71a943508c7d29020e5433d4543812a2d0451d8b4500122bf40558b3b25de086429390470f260d3c3438369072a37c45bb857b017a036c33d4527a08e1e4c1a783df012a2d0435184850dba1b5c0f6821306a61c2c574838d104a27dc4fd8c5d116e264c59f830327463a0c129434f903a50bc1a7944084330c945388ad304322cb404a8b411c3e27ca10ccb4514e22e5456940ab812a2d04055900283270c9c1ca8431175231e461b8374815702545a086ad00122bf456180ab168608ec0c9852715d2442438e89f11922312440380e910620f7c1f38b0f064e150c1b08b3d03da08648498d591ad920c604a8b41158602ac5a1823b0a4e2ba488489f118921ab49118846900f025451d8b408a8f03a49e445278012149a2a1cb45158602ac5a1800915fa1ab4193807f151e201c68a8d6e8a4f2bf404a8b41033628ea0c9c6ad168a02545a0819304f21c3c8f78ae9167a1aa46de41938d5a2b0c055922300122bf45a1823b012a2d0459c895113e2181c6488f5508e600bc2cf40ab8d5a) (q (ReplayFast.packedGroup 6 0xe5c92e8b470066091457680b30472079c1f3873f060638d475d8b50816749745768dfd002e2d4408a8f0e809349747df8033048a012400480cf0afa00dc3048557047237f400b8397064a33040b582a30166071c73b9273083606bc711882f087603b4163864714724a3450a8a13064230446f3894d19ee43ec2ef813d08ae148455c40498042012451a40cfa4ba3efc01982450b9e0e5c6208263192a334c38587430656223c11c94570c1a04ec4258a07140228346f38937116e48343fe86bb0d7207b42398d131ad603ac8648417150e0e8414c855302ba033c2f085df038e11442768a788657005c1cb85cf24ba3efc01980ed0c8e28e450a8de30dce1b94110849317e649cca1d81af0cea39cc088832a84c70e5c92e8acf16422b941e38dfd002e2c943b38ee1022b045413143c78066091411c9113006e0f9c62f8a0d116e3114417874309510b2e0df82ca878b2b0430585e287371d7470c875a87232074414432b864a28146ed922085f700cc68f412b9d0200cc09580e90bf211a496c82fa84c70c0c0198245104633844fa841b08420f7c1f3927306ca35ac11c835f05da311a0f7c13d077d055e25b8286817f1cf42574089924a44da043c94d05b6177a02ac513011100ce04390fd073a0e5c02a8049065a20fc019856b10420cac035894f017e1a9435090790e7a056476d84af085a055a05fc03300aa20fc195806b010e0e741cb856b03de2a5c2ce80bf04c61d0c78340bf80aa012411c8021010e00cc1cb839d107e0cac03581ef152e0cb42b58821052e181c5478a09139607a40f281c703ce0a6434680ed017e0ea476485ed06f60f546a583df057657241c880150f420b1c5ef86510c9e234449082870eb9098e02a8049047200840438033072e0e7441f832b00d607bc54b832d0ad6208414b8607151e280461090fd01da106c8c5836b1f1616cc03d887283df021c1cb839d006601542b5883f065601ac4a790fd065a208405f86ab02b21cc489e842d06d60054061914b0b2a364a043c055009214ca02ac32d010e20f4218805507364e446ba8375034b356c61b812580d605f47c64055810e10c441e8033065a049402a81a5188e190c134853d086a10245ba8014834b01540928087086220f41968d59034a062c0f7927318c230dc0d5d4551da10696218832d032e31e40bf8c37271901560928087107a0154019832d02be35640d281ab03de31e45f8817f003507be0c584188357021c218832d24e6049c6304125810e20f42188033065a06ac131812503de043423282d483df05740f785f32a9107be41e84d91da10496043883d00660cb40ae8125086231841ba839d10d906ae0438125107a0154218832d034a06ac1bd89891e1635f40be8bf1003506ae0438125107a01542188033065a049c5519273073a3b6c0d58eaf022106ae8b081b1262d049e41e81e11e16049c76841a5810e20f402a8017001208e42188033065a3b7c354823d1eae2adc5519273262a292c85a839d13420a4c507827d03b6209c1ef92510db2079ca3a93411412255c4e58bdd0ff90496218883d0066223c62386430d9a136c3e69417216a3b7c795408780660cb40d28239010e20e40d58263078a1a9c660812503de0f1c857846f10ce0f6c1eb82b720e111be0d28239006606ac2048278878f20e4019832d052e098a0f7c15d1f0d04960d28239006618d4303846f1f2237f40f783c5002e20e419681ab04c61a9c043800901da289c2ae897d142625342f0812d11a6070c1e3839d29020374092446f834a08e441c8033065a06ac13183c50d4e057423743c7875203b40d282391bfa021c0f78033078a005c66083c710720cb40d582630d4e05742e18a2708df04345f385b51e5643421e3cac914524da456a43c5834a08e40d581ef107200cc196826302ba021c13c806b0d561d5c4a785f508dd07be0d28239107200cc19681ab04c6021c3508dad0d9106ae0d28239107200cc196815f03562f042b487f119b906ae0d28239107206ac7ab86a903de37f43988f371daa10b45c989a128cd06ae66081a50472021c07680090752191c0d58b4715da08e46fe8e0b16a106ae0f781a50472021c07680091bfa3fd40d583c71426324450b8e79119e253415181c7006615f41e28ae115de2bac51587ab179e1d9c74b829f04021a4c66841ab9426233c0d543c7865a102c1e38c3706f50f160d282391072021c6fe80ed065a3fd45098a1b119e22dc0d583df08160f141ee841b293e3d0c1bf900b14510f16019832d03d20f142b48e9483573efc019832d02be20e46fe88671dba06aa0f7c1a504720024019832d044208f40f2822f1d2a439c2b481ef06db0a8c11c8dfd01da005c7fa93f7205251ec50b8de51cf23c3a151c2391bfa1c6c5568b470e2a2baa0f7c1a500660cb411c81e51d2a15a411e815f19b906960d281ef108603b41b68975113233d4151436d83de03b40d2800916de191c151c00901da079c9a08a1310de1804004860d108603b46a28a01184231bc71a8397110a2c020f9c53f002907be421924f108606940198737091a33cc87e84af0996153c1d041a580661fc400480ed03ce49747828a01140e24f401981ef0e563a04660857d075207cc03d89371842394c0d28acb0b862bea0d2c60d07ee149c29282a315d62cbc2ae81a48547) (ReplayFast.packedGroup 6 0x31244ed88488447008441e832d086204740d582e9262e023caa48c370d4601b42718e690b5a16bc79741b18022491a0d5cd5b052201ac61b411d88620cb441e8021034a0a3c08e41a5a77e098a08ec011034a4c5c149811d021e381400a411d865a10c401081271546069498b82930022298c5b3811d0fe212bc3f9889c834b0cb40108431024e2a8c0d88ddf002a505c088811d022a1ce47c5411f802210c4196883d00422d7c111825f262e047c131828f1bbe3f6208fc431065a20f40d2837b03560cb421881a506f6097c98b8223107a0084096811f05ca0f540be801d018202d40088b5f065a0554579843106f608fc5aa87170442190473485b5092634ac83c89b9129a00840048b29222643ea08fc32d0862069412f91cf262e088c41e80150a7214bc16283d502fa04547018799023d0b1612f931704460054297832d086206948e78f292666047a0d2c431065a20f401081a50022097c98b8b5f08620cb441e8021011e268414582cd18c6552461b806d02fe138c162801116be16bc6d5900c859b008441e8431011e26841728aa30516097c98b82cd08320e548a48df10d46043473442cd80222d7c0c582a329020424162c56f28e10a8e008941484bf088c218832d107a097c15182c51ab60ba476842c5804230dc035817d1d9a065a151c0110f422d7c218832d06f60dd4110900106fa1f243e68b5b16aa46046d2425f844610c4196883d0042097c131c3d513ba0f7212fc01104460ba400a87c90a7a227414942458022227211cc31d05b5088e0088431107a0084046808b044606c40d489a1262e29cc6138c5b03d222743f787f30db1088e218832d107a0dec11193171e5606b40f08ed084470044196843106ea0df41bd822116be20f43d0822317a208bc76f8af316aa1c5c632422380220cb4046883d003e10d45398d9f011a20f4196801f086a29cc218837506f6022c3ea82410fde47141cc825f0a6a1b7c22f931883bf124c60f416b88e636fa09dc0110f422d7c1ba837b06fa289208fc01106ea0dec1208a9304c2201444e40d981b2030a08ac011110504061c78ade81db171459b40cf8022293c58b813f026e0b6a04ec5690b3a0d8423281df021901269d3850f0a8e02749d6840525b100de11b83310d42266201acb63107215a456f832d2046387408488b90a7211ac01a80dd01860bd40a98674806b0cb40f2918b06f500ce1b28825281a1c3c1628b568047004411140179db2114a008c049006609146608005002e15f40118011006e08e408a80490066223c41a8c591fd5008e01180170afa140a00bc023002e0bfc0118035019e1efc3d68e7317ce1c24446888b095a12ac087810d10323cf47b68591104e4cea067c0350202005c08a804900660914580811f07c2033c56b81c107023304a5b8c9317f500d600b803301da00d4a8780cf00920454019942912b224f4660804d0fea2fea01ac023022a15dc01a412b9fce21d2080c017004604540808b51164a00d66608f50802f04ac6608049002e1b8401a80330472557408a8023286e0084004860d182e281c5068de3116e19ac44a80cf0ffa3d7c34785690e1a2e342398a830b3a253c5e290f901c6124c94740cf80463a0421984b91c3900d608a804910bd005e01180491b5a330406788430046330437082a30ad2045402480330042002444788350cd633d41e788951ca600d4320866d110e32ac30386352002253c071837b0a8603d42ce8473002e04540248033048a2c0c57790ff1691005e3708fbf022a005c0248e530066091409d8ae115922bac0e087671eaa26b44da8bd3186a4794526839a82771b847df813b02d60c64368908d07c21ff20b5caff184a370c693413b9ca604ec57f8c250bd104ee2b2856307c20c0c87f8ad50ffa34e44ac88bd127a1dac526891a82571b8408a804900662c9466094d115ca1c5409595b90e7a005c8e0412b822a00cc3e94023809200cc011812b00223bbc09d816b08b60b34a36416b8b7604ec0898033004604ac0088eef00923fb416694728277008c9e6412b869a008e660802280f710847f44023822a012401982450256008c7408cf50202033c0108009111e08e403d8b0115da047c1bf8a5d168d01ee11c807b00920454080839d027633cc404413b8c1a00cc1228c5f140224dc5048e79140e379c385855d219e17842ef8cf7027a04fc09d831911fe1a6434d88a711462aa43c88781118504ee306804915c21cf457f8bc31a8613b42288a3c817f29e41e240238276012401185c31595008e09d83d3017e008c7d040bf822a00cc12280ed1f2a3f9c5634023827601340958033048a0084004855d017e170c56b802315a904ee026812b022a0124019824515f62b445738b3307c23fec4ac80bf127a27fc597412b819e0454024802100120c4c6f087f1111e08e4525860d101200cc12281150092299c50688b72aba04ac5708ffb159504ae02480332aba04541228a67140e394c2e187d0822b330475d80cf85f6012602483a321be012406788330255033e024925d059a0e8c6798d01020200cc0088009019e00dc11c888f01da191c662836d044249cc20d85bb1361033e92e8011001201241d1882f0e160b346798d01002e040401982450fa62c8446c8ae5111e03b432391208167008400440499a4a49740248ad71882)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c9a158c01116090a360088ada84df00445a9426380222d2a130c0110e95097e0088b6a83c7395c60788c883c3183458341ab8022066c53141a580220fc496a4191a60e5122010cc4900420024aae8c1682f7128424e88951b0904a6008812914c5012602493ae82a700440108009166a15745c78b5f1f1e177a094c3990e8e012c09441279bce373a092c1e71e0903060088de31902209484b4039823a10c4196883d004200e404580c106f62624172823f07aa0f74661817d0039030601c808f023a10c4196883d00422684172828f15460df4060810d268e04242ba88b908ca04945ce941303ce2a3c6098a0719020782092c011023a00e4010883d011e10c44d0828f05ca0cb406085751172043423282e9262e04243208aa3051600245af89ab15b63e3c9a089a50b923dac593854110da09bc34a40c18072008441e808f0862268417482f480730044196883d0862054c1eb83df0072008406081a503d22084092827d024e04740bd8b5f169626ac5788191108e1e8450393171bce377c85a958f0dda54940f1417b865a00842188039107a03040938aa302a60f5c1ef81a503d22084092827d023a05ec1ca9149262e1e8412f8015021e06ac2bd425f8022013498a87c90a7614c43a584c882f700441968021086200e441e80c1024e2a8c0d281e9104204941d38109001d054e008832d004210c401c883d0182049c551837d034a07a4410812504fa076c146811d035230dc0bf945b00da454c0bd93152962054c98b91cf1bbe14bc2bd889d0b423574239870b001e088e008957c82a7004408e87a10f92515c0a984c716bd054e7df89c707a10496092815318f1049621880650732452414993170f420cb40108127107a06940f4827d03b604741ef8125021e15ec0c881ab829206ac2e28adc83574c7461f419180222d7c98e8b4a824b00440924153802210c4032839922920a4c98b832d0042049c41e81a503d2076c0d481259c0a516a060cd5b0356064201cc11d08620cb441e802106f600e411b822f1ab603045f88cc3024a0072060c83d065a10c408e837507260dec117822304c22a4c0608f2b1bbe1a140a986708447454c794935c81830044196843106ea0e641c9837b046e0df408e83a90042002498b87a10f9200540c7811503ce3c145038c8103c2354406041e1904a04ee545870f055d04565a6813b16a903060088021001221ac5af8b4b13562d4c7c78adb108e4c740e08a091c1e272c16987b70fb900e6196843106f6047441e802100721e5c06081e104c60f740d693170fde0a4a060c11d00721e5c8a9832d08620dd41bd883d04823ca43e18c5307aa4c5c3fb87fb12163cac6ef8671072a1014026905280730cb4218837b107a00e441081e504821bcc35386fb17a24c5c97f852f0182045208fc01116be2d2c5788b051e362e2c37c40c1907a480c402403980220cb4218837506fa0dec110811d107a008400480c104823efc0f08f0b04c60f741ef81ad262e1e8401c8b4b16a62bc460587111376281a01ccfbf07a24c1c4f889f718922edc373803916a90306008832d086220f40108edf1ab60574060811f05220f540be801d086a4c5c6cf8292823f10c476f832d06ea0df408e883d00420024035801d086a4c5c3d087c30446515c08f8a2c844701ac1ca921f1971047e008846721de06c43098950823b10c4196883d023a0dec08f8f0b032e31e41728f2918b6088c12086a100fe1b7423180c084470474196843106f620f408f8f0b032e0b94794829100de01ac158822318b631e41ba823715260e645f886df0db2045400a881b0a7a14ec2dc848d2799088e196843106f620f41628a930cce206c3518beb002a1f2498b81538a5e201208fc32d086204741bd883d023e078417283cd1ab5047e1968431023a0dd41bd883d0446054c161879d0a22047c76f823705fe0bec691411f8022008441e832d0862088c1ee8bf104c605f400e80b50182054c161879d0a222ef43b283df023a0dd41be811f0b3e242c423839314120b3412f8e7916b22d4c5578af082a7088c08e815305be0bfe196843106f61bdc08a42df80220474111832d0862054c549883d07ba0dec0108bf104c60904047937c82a7088c1968431107a0f740be811d06ea0dec010815302aa08dc1c98399045e2fc420c8115003a005429e853b018216e445593cc82a7088c1968431107a0f7408e837b059a0b7c0a98bf1200219c498b4153865a10c408e837b05be20f41ee8edf0d4208fc36b80150906054a16fc431065a20f4010808d011e098c12087cd0d42294498b42cd865a10c441e83dd06f6008416f8263059a023c888824085bf0cb441e8bf11c2e2ed2166c011065a10c441e937c84470cb4218883d07ba05f408e837b0f32088c16682df1bbe47141f185b285bf20f408e822302fa1e64196843106ea0dec4c482ed05be15d417d8739100a1b7c25885b485f70d4c71e42cd865a10c41bd82cd058a0bb417ace69262d0b361968431107a0f741bd80210d4a076413181ad238a1b62162c83d04821f0c7018723262e14e479592fe84470044196843106ea0dec0aa8399045e298c6ef85750b650476218832d107a008408e890707a9047608e8431065a20f401081ab011e0ba498b822307ae39a408684610b5a16bc3518c3109c63cba12fc29513e2) (ReplayFast.packedGroup 6 0x1a840d342458f7e444444692b91c2e00520c6c0570eca02cc1b9823f047a09143e1888d031a3a7c0d3c00f08dd0636192872d0e022944139801506ea06b40d3835706a620840ae8637116606340f38d0b232d0dce19283731042549444687c3105a515a1b9c32506e6107e1ca84b8881f1da417d40578562003c023840f0e5a2c0c059805715fe0ac4198870b104a27c4624898b160e20d41a8440f808e0ac42e68acb001e0a6e2528da11ac1026e305809a80af0ac402b8f7e83c31c9c35084a5154e3ab202bc7f1008f0ac4580804715fe1c3c059829b00ae2c1c0f381e112a1015e023829b00ae0ac40e4c1b7001d015e1588b0115fe1c3ca718b03244a30945be8c1d1b4e27c44fb81c9192239e416b80571b724ab214dc331056106de448883512ba54746ef4195883e04f41df83bd0886111414d828510220c840db819505b6179a08ece871ac9011e5808047023a103a2fac697235e4ee22dbc7891cca2b14966440f8166103c3c48e65259a3b2c0c580710fc218e2207c2b106622bdc0598b0703c23a2438b85c715c21a642fa8af8823b011c08e8789081d026e3078a7c808f0ac4007809b0c0a0ac4581866d009a2b840238331153a0884084817b0b6a16dc2ba89891bbd19b6025869881371814158866d0662026c4128b030c0a2c044fb8e79176e1e3c2a092a88f1f2b841588b03244a44c204dc2b10e82430c265850b01363dfa336c2b1091a3dfa02ece3119d626e46f18c91129a233c4ec86bb0eb62f743db8fe30fc6135c6da81cb00b9129e01d8b00881f0ac434c85c70cd90e466ef810f021a16c425380148367155c8ae91aa835f206440b8109170a06cc80340cd863256ba021c6a1072100de396832505d60ddc1b99303010206bc35086a7019a00545f4835d085a010c01b878f21910bae354823d133100de1c9803700864b5c038879f081e1f92164ca9b05d627a202ec2c900b9015e02c80568c771fbc31d400186360002133c69b0fb106e63a0826681f306e407c40fb8d3e03ea2c6c8910b1902061b5808080071da400142598d4e096233dc6a30cf518f641c92048b9f173c31e46758b9e2102337c5cf0ce918e62e786388037173c00d401d8b9e007231bc5cf0c6d13962e784e489c7173c27144e78b9e139a301c5cf0cdd002630180088bf717ec00445ff8bfe00220acc1590011053e0a780088c5318a4004462d8c5a0022318c631001117be2f7800882a3054400445f18be20022315c62b001118be31780088ccb199400446618cc200223fad1f7001115c62b880088ad715ac00447f3906e002226ec83f0011017614d84dc80af015c02e47ef8d5237fa000c001152103468ad80d0805700ac54447dd8f4a4da23ecd3f120cd1f4e306905481e32244078426784ce026a1c3c3872025195e1968a0e81f3195c07c456d8ada253a3e8cda505d11f168df82e88de31efc37840d98aea0362333c1a50599184639d866681f73b6407d458d906a16321b7c5570c2102061b788f4804f009c04042578e72095a0a3c0e3028d096640d82588f5b057464c479d872a319a281c4070a0507de0158a94805300a40fb479780562a12201c06f08051e460158a808f0340341744759a81a0d92065c395019519eea17867a8eaf168c9e047538e6a34ba039c39300e5087e196821e8e9715a475547438f8a31b239fc2ed29111cf63e291008e6f1cd45f1473187264aba395c8351cf5131639384c48e371d1c70341d78d4a075a386c83d16e91c2641e8d708df720f490a41ab83560b3237cc56920f11bce41e932480eb0e7c03a43338f861ffa0afc33302bd1bb6621826e882b105416f46e78d522ffa368d2dd05f51b3677882c48c4b1a8431246c99fb20ba2360d59909a11a6e89782e88d3342841584693aa7a0d92346d20f05d11a0654582628c872dc4162460596e60ac213bc04b0e6a09da2fec5fd00110cc61c1864285f318140044277846e0cc417c8277238e3b8a336c2e115f1190e1c78acb1f360fc41ce421d8e5e08dc9d28caf103a08722fac2e1091a4d5454187988be72c1c1c182e88a7714ec80092e70fb102a64398a151436379c49e8de3190222dc0c8831304de0044195826305620dfc6e78faf0e222ad46e681fb0d7a0d0c3b88e2d0242230422780a9114117b667f825f1441161e40e86a9047e1a9c2c345e98d461a9408645c38e261b9a2d7c2fb04de0cac38a84a88b5b04247ba4591820616d22c3c10d06f5036608180d88af7209438791cc80230044828457780222752184c011061115be008858681070044041432f80220cba233c01108cd151e0088b8e8a87004450f453f8022302a29ac011179114ce0088a768a6300443a945258022435a281c01110b10066008801889b7004498544d9802241ea264c0111759131e00892f08973004496a44b780222fd2254c011212d02e600880b889370044360446f802226aa234c01129d5118e008958688c300446a8445b80224fa2229c011288511460089262886b0044a544433802250421e9c01117f10f3e00894a4879b00447eb43c780224eaa1d3c01127bd0e8e0088c04874300443ac439d8022297a1cbc01114c50db60088baa869b00441d3432b80222bc2189c011149d0bfe008889a85f700445ac42f58022225a174c01116bd0b7e0088b34859b00445b342c58022)) (q (ReplayFast.packedGroup 6 0x232409885e10aba0b7c2a98a1b065a069c20d8469033e03d468c421d837e06ec0cc41a78c8e31bc509894d142a378c50d8313193e02542a4898312de23242128131033e178c2f080f509ae157424c91b71909063e41c83130c0e183c4338aab118a22941ef82b11266234421281bb100e111c1bf8304817f1ab423780a909a2051c1b2864706e61dcc3b887670eca02fc0d381bf031e1094457898706ca152464f418f837e0d9432388771426286450d894d13521a2c36d83650c8e063c098819f0bc203d42a9855d05be16cc1a985b4834f1d9405f864706262294468842510ee28644d48984817f20e432383130c0e183c4338aab114a0f7c468818f084a06ec88d887703de257a033c6ad08de0b1405484d11072051c1b2864706e61dcc3b8876706261d943d087bb00221ef43a680bf043a019c2f186070c1e21cc4338aab114a286c1ef81ef11a222dc4034067907225345098067034e0b7a10ec74d06ca1ef43238313084a29d4460860f037e178c4a689a51426152a05fc74d028e0d943de80110f761e84356846f058a02a426888390c8e0dcc3b987710ece0c4c09680bf083610944bc8a75119a0ac40f7892b1182183c0df83f502ca08742ef899b133e24f445b8dcd0145087619683130aa6157453488b905be071c2c38d5a817f04b441c83650c8e0b143b28873142a284c50c8a1b127a25344d488b7017e2aac30382690bbe100c2ae8d151c520b7a05fc64706260ac40f78ab5017e22947a183df10ce181c4c241ef85620df41bf821d065502fe3238001156a229446188d114d202fc40341a78ad203c69b988b8817f23cc2ef40a9828e0d940d3814706ca10841d486470d5a11bc3b987710d220c4c3b28947129a07bc05480bf0eaa10e407886070bae219c1ef83be817f051c1b284210c8e0c4c3b8877303de02a4467894d07521ab423783730d221d943b1840905060a14303860f017e0f1443388a5089a04f41d988d1062a145c82384e719d907be4a689470c8e1eec3de874f0e9a0dc430788a511a204f42f38811078502a605486ad08de214440b88cf129a051c1b284210752191c3b987710ece1a441898877143622dc0f7876308120a0c142860f078a23141d98933062a48b41468d9903820e2cacd41ef929a251c0a383650842191c3b9869106261d5421c90cf03de175c1e18321063e0b6a0f7c3650c8e10844a38439129a0ea4078c5e101e24a32054c14706ca1ab41b9846f0ee61dc434883130eca02a441c836d0fe6134421081ef10d2181c1348357128e2534467837110ee286c45b84090eaa10e42f090cf027a03c455283bb07c20ac4aaa8d3f06563ee41464439902217741e144098ec6177c1428563017d0dc63dd87bd0e9a178c09e8137033107be1b2883909a21fcc1b6881707be215c18a9047034e10843b987710626251c1b888c103de102443b41ef8e9e07bc53a4409943622dc3b983130ee210841b888c51266233c3b38691245a33b414684cd1b3207043b1838b088e0a0c1824371929a251c867813725850c561b284d108421dcc3b8869106260ac418c831506ae251c1dd8dd70e9e1754946435786ca069c2684353895a19ba18ac421031a069e5098d9c81531ab4237814706ca0dcc3b987710d220c4c3b288630d5e21841ef82b10c0e18ac1348647057610242688421031a284c43b87a10151063618c8947129a0eec6eb8853050a158c53c40a986ca200c39687470151051e356837308de1d9441a8891028e0b1464783091b29051e356846f06e615f408ac1b7059903c6268831f019d03b64a680ed09ae177a076c94d12c243ec18f8a78811f023c076883528ad03b6047805701da0b241b9956f0ece1a02076c08f00c6377c07687d501e2037a076cddf111a225407680f182122e22076cddf111a225406fd5c90971023e0318057064a06dc0f3808f01e2037c6ef95c901d9037e02b81e7036e037a078c1b70f0103b66ef8895002a22340878114811f015c0db81e7011e2a6c151408f836e079c0478ddf01bf0b24151408f836e205c04789e90545023e44a837123c5018e02b832501da205440b883500c60c3c378887b215a45cca2b406381da20d440a8063011a023c3e6933306a5018e02b80ed102a205c41a80f100c6079c7ec406381da205c40a876500ae018c3e780150e4e39d4241848b0db2083406f406380ae03b440a881700c61c9c380406380c60054393928280c71d943938e7500c6127c24586d9047a037e10a80de81e31d94174846f081e1f0c1998e030e464a0c11e86d71ed2117c07880151a16037e03880df028d03c629681a681db015c076818d01e2003c187c8950f9a1efc36240f18eca225421b80f1062a0bea078c58d112203c447d830e862b22543e68439086e1d9c9998262831b03b40c6831506ae0dce17d876704c50d5e02b8325048a003a18ac89118a506360768057064a09146fc869f059903b602b832501da06346298889110e4d6c12294570f9a505c6fc86692a4a013437b86ff0a110636369889508721f3499987650e86515a076c057031a2254076831506a71cf4a2b4315887221fc21b9332834f18943918f691ab902f628e80bd06ed03b643f8881112a206c350804301da12b418a40ed83ce2b74076846e80871aa43538325072a52049588042831b015c1928245031a) (ReplayFast.packedGroup 6 0x9bc8d78c84805715f4189802b0c120b3425c857101520fc41378a8d065500ae2be85c90b1e0a3416686b700560fc41bf832a828b0cdc1898bfd10e2395c63b8873031e070c13787bd043a191c46088ed133a0d2406a83f5028a05dc4ab40cb800215f4158841f0195070e43887bd0565032e00684d10d5a11bc3b28aab080e0004005857d062e20e41ad835d1c9e032c0e183bf047251e21dfce4127c90ace72b8c7711a108e618b8e4f080e0d6c41c857d047218bc03882b304124f943fa85ef0503401c1664239862e0d6c2be863900de0a041668abb24be2a6a065c08b18b61cca05ac31709a20d94356841b04720efc1588aab080e0e546e0897902fe0d6c1ae858918b6076c065808b016a007431743bf884a108c20d857d10220c5c189831b063a0b3408492ed200a0dec195837d044207ec23287bb0c9e21bc50a8a13132224f446783bf0c3e0354015858e88cb07ec08988c90a6622ec23c802507663aa413743bf918a230449288a1050e134c5e541d1880e37044bc947906ba0d841c985888017003426880010afa051c1b28691077e09bc008800b0aaa0b7c0e8841b065a12e408492ed13d240141bd832b05620df4110871103f6545c74741d18002002c2ac855b0d22051c1b2800d077e09bc00883c30ee60c4c5fe8a151426378c46781d106561c447168e8f196e229c491897b226e2f2c2908d5683a30004005855505be0fc411c80008017051c1b283bf04de003400087730d2223fc50a8bfd06ca09bc00889190c9e1944326869112c226e447f89c90786108c46888cd124225cc21c828703a2002c24c8c84887323444b186911796355c00584571b1e32143888e2a8787191c30d43bf8d5a00042be8373062a0de61d984b886930ac4189887118ee063c3d087bd043a23040f78582831f395c53a8870826715c405440ff8ae2401c204842d0f8e161c94140a98afa415c25c400d8d5a00040a3836508de1dcc3b886910626063c1a4864106da151c32386510c9e0efc1588439084204cc49e83c301fe234414188ff0d22156c2ac800d00be22b44bf88f11aae050c05489cc801b15642ad869107d641941dd81f5129600344e5897f1aad03fe49e899d114a0de483281f501fd0f0e49e86910f7a23fc1f4855b08c904ce1588571062625244e4813307760f0c1f5874882670ac42b883a90afa0c4c141828511a222941f58451025a04cc2ff82f90a6618bc22684e1095a132221cc2b106ca193c3288691002210e21e1c3c30ec604b426682f888cb0c4c4688533114a07d483244399cde10841f08a15142623fc1f489470ab611941dd43bf86ca193c3288647031e1a441898421077e09bc0088bfd142a284c47f83e9128e233c2ad843908cb0a0c21dc2850a6510e61dd8d5707ca25da1dfc3650c8e0db410dc32504350d26356837300020efc1a444098cca198400a4219864a0e544f482c9153604247638218877f0c541d98352870b0df41c2900505190ece396829a86f303544c8893d0b1e1adc8324371807612e21a4c6910ee6051c0008771031e09bc1a482b106ca0ea48b28005084228541d8846306af0fc4146434987520d9448c85530aaa0b7c1a483538b920a320c7c36506320ac43488313031e15f41d483150ae212e41a4c9e9059210ec7638db0862b15f416642818212061211cc57d0971086e32085470ae2208485d86a7021a235a0c7c8110c8e063a0d3c23906320ac440883130436411c43086070c5e191c0d3423990220c4c1b687f3031f3e54304818e84372044189886310d20db43f98607034f3e540c7c0ed142506162dd82de815324d41e140018d5a11bc162876500021fcc2b5862b0152166c06ec56b01b902fe3f9862b0ad602fc06ec0f501ba165a07ac5fb2a42002206ed0391d46410c2ff40bf8c5615ac2cd40a98fe618ac433856b012b320c996408d8d521a9c06e40678c5615ac3f98ca9065a0b7c638826f11721aa435381591ab639a42ff40018d5a11bc162814706e61dcc3b887650152134441c8067012a0b1c0c7808d002a000408983970ad232a4996886702be043c79585b280030d94323842310ee284c4a6818f143622dc4678a15051a0b1c00a84d110720b14189832d08d208e408282b100020df41bf900506f20cac16f822f0aba389c613408d86ca191c21188771426253450d88b7143226a44678a1509a220e41628313011a069c1468239056200041be837f0656086c205818510cd000649e869100022ad445688c311e229a407a80be84730cb42038e1e834f20e40898f6b0a820e5c65484a1265a219c0af819f8ad222e42da810d08ca3a94260804c831f0d94323842310ee284c467894d142a134418986070c1e2aac45688c3056223c43078691017e174c88b80f5847223fa05fc0790ec60a0453483c5112623fa04ac0670d5a11bc16280a909a220e40a383650c8e1dcc3b8869106261d9404a84d510de2854509893d119e1d8c05f86070c1e219c55588ad118a0f7c15888e1124a0a1c003831b03960d0c1a4838101ad02fe26884d50a2e20e4323886f1426253446785df0bc61d8c2a9855d025a09f416f8ca9265a138c1ed881d066a12742fb409580ce0b1405484d1028e0d9432386ad08de1dcc3b887670eca02fc1378c6f143622dc0c7864718de284c4a68313043a327c04a85491306))) (q (q (ReplayFast.packedGroup 6 0x51417d81c106261d940a680e109ee03fc134862b0aa6191c64f80110d421c8c52480f282c301ec268800104c6021c174876512aa3084103806788361fc41378efb0c56019c0f0407b8002098c04382e9028a0bec1c081c1008a1d9480d842107c201ec4ab89552ad20b7c4a38c2104de15a41dd86a11cbe1c8c3a786d71a1e21dc24384e10a8505161c081c110d61f6c17f863d09a210841f09569028904ae04382e9000221ac02287650c0e08e4158816105fe32241d3886109a20db4095901a82c30004022808704720ac41c084fd03820ba413183130eca1f6c0a68161028e0aac8be89ae82c30ac41c086070382044c0b081690c1e15ac3f9886704824cb42478e5f0b3e09bc85789e121f22a5c05b956908360f746ad82e527160f4a120c2b109a2406c2108957128e114211cc4fd05d221ac131850309a2108423b82ff032e08e40b48175218108e63ed831304720ab40a342398842098c18987db032e051c6cc82a12439021e00082630eca103c04386070472044c06542398472098a043c40f0002098c3b2808704730b84146420b874231ba043c40f0002098c0228765010d065e1c583ef0655021e08983970df24ef4062825b056211841c09192808b00041318765010e065c022839701961be476c825b05d24ef4207420797fa05163f8826e808b00041318087008a181c06540e187be0fdc8cd82e8810715ac45c40459022021c14681c1028a0d940cb80e1000a134407f804d06560c5c00082630106150402282e90c7a301c17f414d87e60fd40a3404585620e2c0e0876908c201146a08e0f1402109461086ea81070014268834d05620a34195838b0382053417484611a82383c505841b13521a2c1cb86f901063b6a0a6c3650fe2004464f854721ce082c93840ff8eca13a427b84fd09e21dd41748839265a219c31586470d16268c2ef40e1810e12e400082630472103c39d8765048203841098ce7069e1b7a070c00104c608e420782410e7605144218365010e0a340e083170eca0ac4230831b063a0e0434182070422038420c8071091e397c36b826f102a55a420d83d70ebe03fc00540e182ba0c4c0b08b9111421134070814d018604341cb424189a20c641f782b084730514043800104c61d9417481970472134418c82b104261a7c76c953b2692411a11cc3650c7a140c17f8683051a0ac41c0873b10720704103821102ba09a48cd83df265a123c72f890304de24e4ab48c2108363bec033422582b2030a105c5e90fad076e13182b104260e4c4df4145828a021c18b800104c6065c2b481db05620c64268803924e210c42f483751af60d320f0d32d2335076e0a281970ad20c5c000826303b60fbcad1840f04b63d1c17441db81661d940d3c569091a0b545ea8a831db21a5403785ce832f021c25c4145810e0e5a060c3691be1021e00082630eca021c16281a7032e051418b80c1036b20d40598431036a3d1c0ae933102be07640ed919b06f63b442058105003506d635086a30d4a52041ba837b07320904176824a832f0c5c2b48e1d06c6408c08485390562377c44a831906f613441728039032e49c4996848f11bd069e04382c50002098c3b282e1091a103c17f88df05d218f45dd8477079d0306268831905621a1c11940878002098c3b2857d059a06bc04380a98afa0b3408483f105660cac1378317063208e41bf84d105d210c40db837b05f6088438a83030f4616bc06089c112b2276448e87e904a61a2419e844a810f0d943b2800104c615f416681af002209bc18b80870aea05b4320886f142a378c05491590206164425083f115360dec002846909a102a61668575044202a464284930b221a8c241832908e105b62ba90068153088416685750e1633f43208280810f0d943b2800104c615f416681af04de1a94043822103b21b6436e870b096633f432086470ae21322043c00104c61a941b287650afa0b340d78011015209bc40783170626021c38587410e720cac20782fb05fe0ba43b58303034e13444de8839056220841bf85710c8e3bec0848cfd142e286c1bd82251cf222dc20d816d0fd1021e35281c706ca204418b831304161b5c36c848b040e083403882b1000a058418e84d102120dec20d918b17fa2e243308a130c82182404341af8d421c9c35890ad094a0c42054c3650afa0b3418b800104c61d9414c87770eda0ba417d833f035e02a474f881703c106be3b682fb0e720ab4153876504de2ff450d88b7179a111c1be81b50212401455d837724420f8c0d78bc0867f1ce41b282cd0836108497684d1021227a414d883906f6296c1f186df05022e146e98f2b0a7612c49048240867709f499683d485672e541584239908620444078e59038700e4268418f8eda1dac46041779122257434291ce828f017c4e8878681eb1fcc07a414585d20b8420740ff82fe04b4303800104c60ba401c85cf081e0d9472f80110019034e6fc8a991bd5032e25c8e09072d02d60088bde805713342fd400d9022191c909886e801705642f886a3104100060058811001a1344000814706ca1ab41b9846f0ee61dc434883130eca02d4065831b063a051450a8a131436264449e8de3119e22dc015833f06820cec06a80d3004e201c2218445118a23043cb828d14ea24948b68be50e1616ec3b182df09ae134c22b80ff043a) (ReplayFast.packedGroup 6 0x22fc37c87411a661a8c52085b30c8235ec12d848d05aa181c0888cff10de284c62483cb02630ba45aa8b5b0be631fa088d355117e1be43a08d330d4629042d9881d004605546ef40ed82223b7a070cedf1281029e3a080e10aea16d42f48ef9021901ee26e81590bfd016e2ab842110f2284c4a6836f01d901061ca9124804f029c2c740018eca0004131805b06ca010403d840f05d2009c06688ab117e249c24440cd891a20d4137869701660cac08182df0aba0e5c23d88df1a3a0ac406280e706fe033407181b51e8e164c73540cd803e05747a3832d09a20f84066412d81c615dca6f4103891a02cc2b481a71ba62a0c081834d0ada37aa081ce1d093a1eb2052c8670822167a031c535204500a605986090aae09bc17d87a30d2e042402286411bbe14d41648989086e0cac15885750e2a16d4249849d02f602940718221070a1ba44dc89c1060624ec4a6891d14b2177c12984d700510116084816d171226243ea8895078d009e02d836500020114059804104de1a5c03d82fb0eda1dac16685a3058a18242ab840f05d2098c18987650ade375448088ff1372275c4c68929139212e4098858f018a018c32086490c8a05b40e38027031e03541588bd5289e0b8a013c5570f461a5c475896f1192040c2f284d7004e12641588e3100ea1c5419541038bb6459c3394063818a02cc30485570626177c87d812d014e059416d81c70aea05b48ac80630206030c19a84d0826309bc17d85a30aae1a5c48089291baa24e430487a304c60c4c239858b028e177c87d84d709aa11fc4b3896d12de017c24c8131026a1bbc46482270f21051e13782fb0f46190433e816d0d4a2f540eb85310dba0ac419585af0fd207b4124834680f70104137869700b60d9405980450002098c3b28115028a0ba4306807b05be151c2ae8dd5120228044948d4118be21242f082b109a20f7c096883d064e0efc341407b80b60d940008115008a1d9403d40d9a74e121ca178569274e48b428785cf29aa05fc10680d880f715a40598263028a00e40a3873b00f60384071810d02aa377c2d9414785d2183426883e70656069c158837f17b215e20a2c83511224b341848e64822b016c1b28145022a0ba20a2c2cd0002011402d83650082051413187390562016c1b280410002098c0a384b902af0e5490c879c828f0ac413187310cf6076a0a2c0b3058a09bc34b83f70365018e05986090aae19046ef90fb0bbe433c163813d1549010600082630d42016c1b2876500c601043918e9f06661f0c36b8e030962335c402825d14b50106031800104c6016c1b28765081e0ba473a87270081019e18782448083010441a86a101661b64508814501c60774243848500ce085a0a2c8350d4202cc410814503b23684175870317b60d3443f95b4828b085c0ae806f00cf01ac31c923c80831a8439480e110aa08dc5bf86d70f9a117c5ed889501c601041bd406380b60d9419b806280b70004131805b0eca019c0a1c4b9035e0b32097c23723f104ae20485fe80b7019c162886b008a0004131876504de0044095814700b6051409782e905ea103c39d81430616200c17785ad0971050e162886b002209bc0a28263028e04bc17481570e76187417a84dd1b5e0c34148814307be13fc20d832d25da12e20abc2630e7603820a1c14309fe106c712414384c65684230412f8ae21a5c435814d05fe1cec070812f0c821024637830b1426233c0a181570c6218bc42e807104220a2c11d415789ba466c004932d099a0ca42808763066a201413e82ef07b9050e2f7815923361a8c22c932c825f1cec07084dd025e05440ac86a306521b5c308850f0bf504be39d85ff05f218c4317832909c24724038852b061a1e3202dc4d10002098c02280670256051c121826f0d2e004443582c5062639bc2108a151426286c1f488ff128e22dc2ad80ff1086050c1dd83bd00b60a0c15082850ed6228c4538abd025e243c223864f04521f7c67e414387be0f84ad082b080b7156c1dd83bd05060a8414289c5114e24ac4e788ef060a1e1c223805b0376050a0a3c26f07860b12095c26f00ce0b14022800104c604ac2688145078615c426e832d11720b9c35185e91bd605640a385ff0cc21024234938e828f15c426e82e711721a8c0ac832d0bd2030c0058355028e3d02005c57109ba0cb445c82e7001609ac6138409094235a20a6c4dd2656218c0a3c62f2659051616f8547217904ae0228067058a21ac00082630256001420f826f028a0c9434b814d142a3bec63785470ae2051a0a6c32508c623fc2a981479782034a0a2c36d0c361fca095c3a9002221ac03382c501ff0ba430e84da81c31a9475c408785a6055a03dc6a3090e1b5a033c00104c60c4c04382e900ce01ec137820b1426038440a881706da1fcc41c84d108422db43038ed904d218cc31a82b1053201a41f0818d0c221dac17d40e1851a0ba4131886b0eca03fc26880e10c7903fe174826301fe3b64158892700d103fe174826310d61d9443080e185c20bfa03dc0010fe2098a033c08705d20004131811300ce0ac476c80ca80cf070404382e9008a000413183130eca0e040a2807b09a205844d780e11e86106c033832d0fe22854509826f002224f4467869701e6354c0a340f3907213a419d903a81c3021c174807b09a220e400082630256)) (q (ReplayFast.packedGroup 6 0x265c60440e79072005c315806d001e033e16a80cf0b3501b641c8c830b364cb4073806c812b18ac04a862b107201b40a883d6815722e435488b901561a9c216842f021a4d5c2dc41ad865a22e43548bd129020dec11f86fd03e5067e1b282b105be13442928319048d05f61c7954681db284c4678a151bce098c17d80010a4a32247b78bdd065609f411780bd03d6097c72e40bd873209da045c01f103608f405e834d0e6a04bc045842d01d903ee35088b8811b023445c40cfa15e002204ec56b03b5021e2b5818702fa0216004859e803b021c5ee4017802e411c3198217003901be233875304bd0076067801680372d742108b14802f34fc00b806f273a20d4192801b04d218cc27c80fa8037005c037939d106a006a00bcd3f002e0074315826909f20e5c2ce8481285e0d84104810d17ee16cc06184a1035a19ba00ec017013a0e5c2d192968013002481c85fe802f027410180eb072e32a40388017010a18ac2ca9555009a067c0dd83d113de308400e883903c90076101809d002e03ac1cb8ca900e255540428595009a067c0dd83d113de3084192862b0ad2208400e81e5827251a20cfc19f04c2430a0ddcd151c51067e2b484a502f6345439a81ba810b005c0758397195201c42b4809d0406037416a882b010a1204104942f00da2054aaa819f1c520f444f78c21027212da0cfc63b033e12946d1419f8046191c2f6406d90ca08b44334017802e01b417f40dd907208e455540858fe6037200ec815064a13e431a862b02be2454042835b08d639cc2da8f2b06d600746ec41398c8e4592058c0b1166603de8488b0c816319547ca91ed1629027619280b104d218cc27c8ed9081a34fc04e80f7106a03ee7a383971a7e555402683250cd6019c2a88261218637442ca8c030d5503de00080b104d2103404e82fb1db25554233832b060618ac1b2864727cd02760588269081a34fc1cb8203064a02c4303862b04d2103476c82630a4a34fcaaa832b051a4e743ed829901ee134407d809d1c5103ee1b284210c8e0704000831304de004477d89d32ad20f6450c83e5135213aa07bc3250162181c3158269081a3b6469f828d03824e741b2864709f220e4938815f013a1aac008849d193e15040cf40b1816203a47268d3e816302c4067c207208d02c605880cf106a01bc00dc86510ce0e5c41a8325195219ac55b879b112a0a5c41582b7057a006c0f2887d05e2377a067c2fb00020d9417f8c89002e2194131852510720db400c84d110ea448450a832b1bce3974a9d40b1851a080c9ce836501620f7c203904709a232a42108d992af60b7a058c0b117c203ac7578396816301b4292939d051a07041018aab10ce1fcc1b6839706ca13442108817102a00041898e2904de00448b2859b10563774ab483d91426286406281c705320f9426b8947119e0b6c06781390642159407b80b080db1e24651806c813b027460440c18cd61c349e18ddf273e495a04ecd15013901be76c869f106a0302036c7891db21a7c92a80fb06d2219c036806f06b23b02101c2031952089a11cc865045b2f8417f4227844e0e5a040c3251dc64ac468a87350101089e1018633042f03a41914211871a2bd2101c203064a0df48238d3f06ba0d6c0758071041e52d2101c20306560e2c14685f901d234fc15f904704d20c8a101c37d0405081e654839684075694134832503c2080c0758071195256941348d07072d080e1ae8d290b3d07862b4815d00a608bc28e411b9ece2e5c5b14119847a1472083c647144102de32488d0811f1e6c0f0405d9f7e0c4c131800104de1e8c02e401b995219ac44885510ad216cc2d8849d1482006c05b8203208e54ea00dc5690b6616c424e8a4111223a1412f8ca90cd6006c13182fb000209bc19587a31b72390c18189d713be0ac446788b701d2411c0878bdd051a1bec67089f5075a134200dce85112209842b485b30b62127452084931f7e097c654866b0aa220d400d833701d2411c682804d06fa0dac265808f111a11cc3d0882513e227dc6488bb70d721b945a3401b9d0a09842b485b30b621274520806b018a02cc02b833121f2081c08381190e96006c265870908e610ca05bc06b0ad2084405b85b321f22904025874b0236080c116830704e1084624e856d00963a92103c31908ce0f845dc40b790fa377c2b483071e1a081c14480b684173a149cf87cf1e19081e2b48ddf110221f43f68f0d016f02dc32f41e180e209a42cd818710cd075e2b48b6d091a1be43a08d7b022211540eb8607000234cc17487990d4641f44558a4100e216cc2a7826d0c8209942d288050f4221f4722836480b7108443c805b142609fc2af41dd9df60d920edc7f310c2219416185fb0bfe2f1cacb41d98a0a139209cc4d100021d74141875b06260e6c26a80cf07ca04e429941bba16616c20d1c00106ca09bc0088c6f0d2e32cc6c78ba70eb64d0c32882d108ae068a0dac613198d069e3548e8c831f1ecc6af418d9e4e188c511417f8efe22920bdc2d5274e1294742804d0986142c297855082db27bc61089f71cf227c44678c910afa1e944388cd50c82067474293fd0d221d9c35c8eeb17ba14a46da82d312d105a638a8713065504463f8811102c20e5a0b2c381051905863a087f1009612ba0aac60d12a1051e01c8b18826b3ce45ae4111a6aa) (ReplayFast.packedGroup 6 0xce3028b0115ee10842e681211596408400740318fe2007e00b803300ae007c02e826309a200c4137803512ba06dc0008e7d02520caa01ac05d04c600c4137868f002e00cc02b801f09a20f8418c80b30626097c17d803506fe0e04195828d00c60b7c2a3855d12c2240447f88fd1372275c4948949175e433c0358bcf007e107416c87af0ea2114424a8fe314f100fe347855d12c226e401f406b827a573a01fc8f7007e1dec55088a511922aa424b8cb6807f1a3c480892912c2275c4dc91190a361fac04d8a7d09da177a01ac05d05f600c412f826304de1a3c00b803300ae007c26883e101660c4c41a80011cfa1e8c19580350ad2018c14681c1195222f4047830100d615b40718ab70d56071c54b859d08e63d544d689b517a630d47b18a4d01920b6a01ac26f06320c4c16f85470aba3e9448088ff12ae24a44e484cf219e0e6a018c05d0a4a00cc02e8835006a224460087c3191e1cac1848d951d423abc338858d006100d602e80170066015c00f84d1106a00d403f893f127224dc4e5826305f640b401f832a80ff134401a826313fe0cac05e8396807f02cc16f855d0a8e433c1898001017a1cdc331828d119600fc85a8eff0735017600b803300fe01745a38331001e06dc12f8b49104a27dc5db8e3109263874340407f80ba005c198801f0066015c7df807f13e224ec606808b00ae0f844a18319016615f449d896104aa353c1a285650aba158c0fa8a6911522384033808d00ff01fc007408d925e03141f089f913f626a445b84cf0146111420e88cd0a8a19143458607252d022e7df80b30afa2c4c387882513e227dc648894d119e39e45db8a7b011a25842ae8b0d036e2c5404587671c222e92046c70f104a27c46488a7b13ee39e4467894d016615f418d81c901171c3c58a84330ece2e6c3a2407f8ad220d441283d10af61c2c12f8891191e1d2c9f087cb06162f844014067837e2ec202ec033106a003c01ac56900ce1efc18780e3111a12ac9ba85b8806314bc04c401f806a15a401986f3002e015c2be807f05be017401a856900663484059807f0de60bec131815d02be007c40f801700ae20d404584a32786139c00a823d1dbe2a8c139810503524efc98b82930cae0d3481a803101221bd442d91f104e9022e6d18da10f421cd47b7832a80ff29bc01ac033006a32a4996866b0de620d4059808f09c6030419a8481093a19da01ac0170066003c16f807f0de6015c2be80350dc2017203fc00f00661bcc16f801700ae15f403f805d84c609bc347825f0166157417d8313000201743d18497092a022c7d288fd11fe44644dc89d7175e272c16b899b095229fc70882b881170bec13787a31ede00043478313062e0c6c18e88a1114610c44b3890f011626e44eb84a9040208a2045cc91119e3d54079847c80ff1bcc17d8263002e015c41a86e11a42149403f832d117210c435486a71ab655241bd88cb04420e8c23381fb204a245c882407f862e01fc35486a70862356caa488cb06f60cac11081fb27c642fa036c3f5154100d602b837d06fe0e8c5514033806a01b45a780330ad20f32019c01702161a4c5848b1b07c200cc4f8893b068a03141b28d4f03ea095401187db291a090c52b83cd0b3618ac14e905728d101b601a801700da15ac2b48a6f033d01b601a801701160ac413184d108420234036864710e6285450d893d116e27fc80d83570655023600b808b006a067c05f408b802e00d4007806d0c8e022c198857d011a2854509893d1902251c60688250b9a025418c842107c2353c6eb83450776072c09f90d911b64064450409596222b34884870f15c600ec589408d806a003c036864710de1e8409c8c091d0a129482b9373021e368c6a4866f021a01349b7408b86622bfc57b8441000a285464088250d321c3c253406d817e00d601a8569079a005c01a90e714de098c15883130ad605740e3881f0aa6206c2be80010a4a01b4137801118de246450a8a13063a379c4678dcf0eba1d6c195827d09ae08bc0f588a103da259c616406d802e00d42b48a6f0ad605740af801f103620e411e806d0e7a1cb4273870319da4cb477b406d85be0ac440f881b02ce03b4045403580da0d94421808d0b9a00d2046c3cd00db0234654932d01ce098c00b82b110720004292806d0c8e025450a8a131bce233c19688b926e609bc0088dcf0eba0cac13e83f107b6087c85784a10b3616745fb815f113d025663780f104dd01b641c80170c5601b4067408d81ce151c16f8263002e0ac41d480010a4a025450a8a13129a233c091855d222e23fc18e808d084610940a884d709aa14ca0a8ca6d0f761d6a046c0170562025450a82df0246157447f831d062e445c50d88b71426233c6f3800106260ea42be808d00221d743ad84d7114e2284491896717ca36d435f833d0672110a046c09505be048c2ae8a13129a151c41c88b90d4e1aa41cb806d011a52043038e270185048e315806d072d02562a3883910e621bc20d87a100220cb445c86a70d5202545e88603072e0604036808d290209640ec8123097a06b2073c0170662003c0738a15190220942e6870b02a206869b9838682a3005c19888250e160f440a8857b15a90546036815f0341039e073800f187a106c654932d1072005c19688b907aa07a413c806b02a21aac8ac856c82a3)))) (q (q (q (ReplayFast.packedGroup 6 0x17401a8789002e007c25c82cd1f6e199c0d780cd0662171c5728f1916461c5c083401f80ba00d43c4801709720b3439c81af0cce055c00f80050d81022e38b8ae4803f1fcc2b88dd3065a22e435185e902b2022c00f8409085a4e3a045c0f110ba002a01ac05d002e00d408a8263011612e416683650c8e01741f8832b076609bc38880cf1df60ac40938a14819f27a454d841b04423c5c439408b806a0d941318017011609bc1668571059a12e41408b8507e21904249832b18de1c444c0408f87e20caa045c017006a0b1409982cc806b005c01a8fb681131a443b98088806b005caca8035002e171c93080f4806b00d42e389ef184221bc63787a1002e2c8c03f800e811307e435d40358c8e00d203fc07f097100d6047800f0ca2193c3208017006a171c198857116422c8c78c80cf15f2307438783a9104a27c44fb808b1922233c5db842314f601f40448438806b023c00b8641001e15c42e380348117022c2e690c4806b2c84591808b0836108401a8b0a811f003c2b880170b8e173482b8ace811b299403e84391242258c48991371f5e0712045c70f0242124c264407f894a368c6b0405d85fe008c00b805d05f60b140008c8900fe09bc0458185011a285c73c931b06560fc41a9408d83ba39bc07884d08117017403f826f0d2e008c6448001002e0b1417d831304c6097c14f82cd0b46022c50a8a13142e28646f38de3119e39e47aa8d670d7638c45d293431ec6349c3f18a7f039634ec1658971120a24844b188a5133a07fc89b918701aa0fd4878408b802e008c02e807f059a0bec644800104be501c73784d101160694046407f80460174644800105f601fc0478a171cf2038c079870b003201ac195830301ba1f9a079c00105f636e4035832a81c7005c166408f80fe008c02e8c8900020bec6c682df00d60cac181808f0fc61f9c385801901bb150414d80bf009a1314071408f93be22dc04784d11072029619680be811f21d4871836d0c8e023a03fc02300ba322400b82c505f6098c03f8a171cf2349c19582cd00760d4a03fc05d05f6005c16280231912363416f807f09a2108443a836d0c8e15c482b828d0762023e10d82b080ff017417d80231b1a0b7c00b826300020ea441c807f0656023c0458f3a80ff129439a86e7170e465411b86a70e0e02ac08693d5085a232a02ec01701ba01742e3864280bb005c06e807f00ba209425c82cd06620294066407f93de30844fb8bb700ba008c06e8cff05fe005c737807f071203c451c80f3162619042b887131c62124c2dc8109097101fe5a88b151df603c202ec0dd002e017412f8825071a171c07a405d93de30844f888cf0046005c07b807f0216008c06e807f19fe27bc6108e6f0b8e0374011801729ae022c02e407f802e008c06e80f704be27bc61089f71cf233fc4388d8d024601fc21f87e2824733fc4f78c211cde27dc5db8e7913e2233c6488fbf04be288453f8d8d27fa4fec03f85c31c22007206ec0dd002e003c2e385cd159e043e393829a81ef171c59240dd81ba008c00b80f6821745dc3d28e7f021639bc20d8331071e27a4566410b9cae117446889630f4a335473f8e6f0c8e544421991871dd5041601180f78b8e03da081c70b05362b6207bcb2516422c2c2108f3b01eb199c57240f3804603cc6c680f681e71b1c7ca8b1481bb0bfc41c80dd265603cc431932d0a1e39d2079c2ff01ba26f4198932b001e008c00b8c570c62171c5928931020e173438f8acf00762b9206ec3a905fe008c00b80dd01e6171c02e40dd801e20e400b87651dba03d4203832701ba144c31c80710ae2104c85d882100621a9c06d40f58752008c1b8808e80bb2c94366805c81e720e4203886281e34cac0a6863118ad037620380dc81db11e43cb88a714f2185432990fa81cf0e342c240cf96422c8c57c8f190e1e0e0c73194a2819b08cc3ce879309162f52064cb5d162a2bbc5a88cff1cde0e346118abe818333fc4388a151902209432185cb0da2323456b40bf8e4e12946d08eac814b1d04ad182132b4201cc0c3941b102a315c4ad409d817a0a5204dc1fb0ae5026622482a5088902561c0837f051a02f4195409183a608a2036cb7d13e224ec64888c902e238ac708806d2361023e233849b011b023413187dd06550236a248f9b00ba27c44fb89ef1cf2308446787a525fa1f8c1808c9d05ee0072045c017083600d6193803480ff4e64599407b94fa2a843f1406b8d421ca442a8f6105de04ba02ec8d916422be43488383104a369c4f889f713de07f40fa88cf1cf2308400e403593d2074200eccd51cfe1e94294819d003900c6a7c94792269007e3fa807a802f007c0188017028a1fc408880cd0f2a017413480ca802f00c400f87f104de0d9400b82b10002004434b803509a20c64210880b1cde0f6450a800511fe13349aa892718f6177407a4035803e005c31e82ff0f1246141708683103a00d41cb4031803e00c42db87f1106a0444007875704d21e540814069952e2784096405d891a1e2a01fc91f118100c600f801700621e2401f848d277a0b843418815103602944938005109d00fe00f80310f12005c9de82e10d062074007803590721be46548d7b13da2432019c31b177d00c601880170662007c01182ff0c7a044467f803300d2552c58987131442041c3208eb10139) (ReplayFast.packedGroup 6 0x27bc61089f7176e39e468b802301721a3c5d38dc51cae2324466891100a250c45ad8a211fc6170c03d864127fe01b41fa902301223fec709405198922fb4793867e800f00e40038b01001e0144983805913e20fc42bd4059801a04a45aa4051801a2d541fb8c4d04560abc5764007801a00e405c870f104a27c46488c4919d20264006870f104a27bc61089f7176e27c46248c910d1e001c58381271cae00b672a80a8800f0034387882513de30843ed80f5005a001c08d402d8e1e20944f78c2113ee2edc6e2868f174e395c464892b119a27ec45b89f11276324402c83f5037e028c0fd9093068600cc2278d8e800f1c3c41289ef184227dc5db8dc50d1e2e9c72b88d111ba27ec45b89f1127632442be800707e607f498291e7153e0c7483689ae800f1c3c41289ef184227dc5db8dc50d1e2e9c72b88d111ba27c449d857d0b9a014400380d7005901460068add0e1e20944f78c2113ee2edc6e2868f174e234446e88cd13f227c42be80d1102254a402890210f6103464528c9112c20c7401980d103ee3874278849311f103d63ed816f0e1e20944f8893b07fe313403e81fb01e905be387882513e231243478c91024e27bc61089f7176e32040548425059d052e4f88243119e00345aa8ba7119a2444457897f219a3bec0e28d7e823731c459b409982362c2203ec70f104a27bc61089f7176e37144f88c190d1e3244624812713f622dc03e91cb084a360c0a5809880fb1c3c3478ba71b8a02a403e83fb126605bc62641278f0a211c15486ba824320944f78c2110762304085c3fb1be900ee534892e807300e409080b88073049c059810b16fa27c4624898b0216049c02b8039001a2df405993f102e215742e68b3700762b720b8c00d02e104ce00694568217042c099812701721f0c774800e8217049c05c817308ce1c743e1810a82e705cc093817f904a27c40bbcc49024a02ca0b9c00d024e02e45ad87c300723ba4364417193de544c0a34039801a049c02b8af30072051c1f589428073003401c800d14a64fc43e287710ee6230c4b5868d00ae541c579910913e2324435e80b3017215f458c8319203211f20b3c00d169a1f6c1338e2f1dd6335473f82d30a46169c0ce8cde82bf1dfc30b895082a319544f889ef189230846e389eb108e19740bf82b4829b003466a91ed0c8243da099c133001d051609c800e82872f449ab4139a6e638a202ec00d169a20944f88c49108e0ff44f78c21119e25443118621148601745d188b50d3a336a093c0b9024e209438581a1001d04ce01d956e824f049c06689f10253312427a4127801a02e43648e3b054504860078e3b0d01042e2e6800f24162b2207ac17302ea0d2a066c00d16122bfc58380b9019a1de46a38b7d0c0e27c44f78c49119e3084423817501ea15ac00b955c81eb00344f78c2113ee39e44f88c490e3228bc583861723e6117432d88a50215005e26e8016819b2c0c2e68acb07660e7205cc00d019a03d413182b105f60484229825f0172003417482c50166184c131826f0d1e1de44228a071bce31cc6e783390656118c1c0835681730bec00682e9058a02cc309826f0d1e1de41588b8d108a281c6f38c73132a02e4091c00d0071048600680f5058a0ba413180cd05f60ac42e494ab051a0cac01d82cc822b14940798dd4821b0ff40fe9126821723440c7851f21d903d600680cd0b8e03d207bc00d0f0103d657c8b2116524ed459240cd801a033417482b1058a000429280f5016603cc0da40f5801a033417482b1058a18746a08a070b920a345008c211bce0004131836501ea09bc6e78c7106560fc416f40f5819a0b142e4828d0e5a0a6c16640cd866200342e38af916422ca425c82cd01ea2cac05980cd0c1a079c4f28b2281eb00345948a3701ea2c8c387882513e227dc4f78c49176e30845f68f27013e395c33f40f586f20b32079c00d0632070a078c00d0445038e0068057063200e458840dd801a17ca06ac607151d02a63478ba70cfd026e3d086b280f31c44714826e80bb193c3dd8a2080b7158c2b288a311d20b6c02d83c4808b15c4803402b85920d7c54d402989be00ec368401799aa3bac320802a801b01e4006809b00ba0bec00b84b9059a0b141f8832b0606003441a835104de05a40598045015202bc320802913ae25341b7405d80ba003402b8835002e12e41668351021201146ef85c713122c8c59286430a1a50842ba92f503be16d2067c2cd09721a840a184a51162192c3588727215a1c1436a881f1eee1f3439f94ac81373994966818b00ba02cc00b81b70c7205dc7654079801a017441a801700f20b340db809a819b415c40d917281370b3425c826305f60d44137825f0136275c1f8832b016f0c0c057409b84de0b1416684b90626015c64883f101360caa057c001236901e6006805d00ae20d400b833109720b3433381b702120d44983882513e227dc49d8c5d0b8e2c8484e8ae5164a353c88286c1044236da02ec017001a12e45ca82cc80b7191405b40358726084c25d8a9b2939007e19283932371003602e87db002e00d43568789019e0c4c1b282c5022a050c25c82cd04de004434b801f0c8e18242ab8efb00b6246450a8a1314320fc40068991129a233c4d480cd015e177c1b787b70eba0ac426b81d500661e4445188ef0b1e261403c8672819f)) (q (ReplayFast.packedGroup 6 0x1184166803d03b1047e0028017028601e408f816f8b8e038a08fc11f001d050e0028079022904c62de8090823f3edc25c90ad035e1e843b285ea822b0b3425c857120ad01e600b87f1000b01e408a8005023e04a4158836504de0b14268861d08c23504000801114120cb434b8cfb0bd62f7c4e5841b09ba19042a393430eb615c413e84cd07aa05bc2fd411f80f23edc03c81150b8e2be40718b2315ca0fdc073871713de3134610867918dd045603c8666821b038c0498b0a80f3005c03c812905620d941378115000a1344230810d016b04a407e86470c1a02d208ac26f06ca04a40eb810d85be0076000801d18e103c60948093142603c2051cc4d0c0e1d5a03cc00f00f2028c00b40fd865a15a426e88b905ce1a8c2f4812d0449028e2b4848d0e721be4699806715062a5c351812c80f301e4007409f81a2067c6374079828e005c39d848d0eae11543cc88ab20fa01c413682650b49019e2b488df15061b0a00eccf9172d005e00b80b3000e0ac413181290172007417d898b1402019c233825f04160b7c2ae811480cf001c09482630562007417d80170166262c50080b900ce09bc08a811f0aba082c16f406782521de4059898b140e043450089371412272c73c8de7062615f416b8c730efa48da00ec0070252005c059860d0562098c18980b90afa1f6c000852501e62a3c93d8a0d0aca158c45b846114aa15e40fd81fd03ea29a4450892f11b6019c0514017800e098c1588129002e0bec5cc8a011842063c1b280b9003a1c2c0d08078803b04a423082b1003a0bea03cc547191221ba00ec12906ca1de48a181f51732281c0868a01184228244e58e7901e2007200bc007025211840d380b9000e098c1b28017013e04a423082b1062615f472b80790a8e0b7c7ca8c0f10de00045cb8a07141228346f3893d19de272c45b85250f7629d446888cd12ce270c49088e502620cac0fd86bf068636d4408831b063a00cc3b08be5089e27d407e41318dc21f6c121872080f30d9415880f109a22e040a18078813f1f6c094846105620c4c2be826f0e22027c50a8a13143624f462488b717da31ac7938847026222b435a892d11c20d0c1a580a3063a41b204fce5704de027c347812908c20ac42be80f100022e5c5038de700223bec5fe8bd7263a108c28a88d10d7e24840fe81f5050d005e0a38007025211841b282b104c60c4c00b854705be06340f181a7834e284a0f1c26f05be151c1b28129195a3e5420d84d100020b741958f4507320e5a0c6c68f031a28545098a1b1bc6312445b94ed0262201c46884230f8246bc964418d8d1e1f6c04f8e57181e06340f188cd05ba2e5c8a1892b140e28340fe81f5060a378c45b87b108961254530821d00661584310927a802f001c0948461034e284c00b41a79892080200bc007002e0d941588263025202e407884d100020b741958b8102871cbc439886f08361e848f48231034e1b2c40a8587028503c6094809308423e544ab8b650741005e003812908c20d94158826304de005c1d48001002203c45cb914320c62f5c98e8a07140207d46f18c211b8a2594637418d8f061e143b28e57013e56dc43781e3043a23443d088c1026206345068541116e0bca098cbed18d63c9c4524017856204a4268876f002d01e6195937300f10036006813081ff003407f40d9801a036210dc00d0ce9085e00685ce840f00348ef4203801a0a8a0a9c00d02a5047e006811e8403003429f41f7801a08d20f9c00d1c5d07a600692d883cb0034ab541df801a3c420eec00d1e41076e0068e1283b3003426c41d3801a4aca0e8c00d278d072e00687d08393003436441c7801a4fc20e2c00d221d070e0069140837f003434d41bb801a11b20dbc00d20d106b60069496835300341d241a5801a3e9a0cfc00d27fd064600690cc831f0034229418b801a10d20c0c00d2a8105de006950c82e70034864416f801a3d020a3c00d05e904a600682e88237003458340f5801a2b72071c00d1651035e0068b5a81a300345aa4099801a2d8a048c00d166d01ee006863e80db003420b405d801a1e7a02dc00d169901660068af28077003458c403998de33f450991372839005e347831901260fb44f389b91426450c5d38d7f1b8a45e40fa8e2a800f00e40038017001a02cc0718fbf15fe2d340f38b97140e23fc2ae8b2f190200ec0c84051904a28844a889f10ba2435200bc00d000e2d3401c945f002e18346268051001d005e003803915fe003c00b8051a60e00ee1f88680802f00345a68b4f0c02079c510865100b9001e00680390172001c059801716aa18346a38b5103ce17346098ad7001e1c6c3a54017800e015c0598039017215f400b803b001a1c3c41289f119222d6c5e78ce913ee39e4467894d0d1e515c13382d70efa369a01dc70f104a27c40bb8006802f001c3ed868f0e1e015c0598039104a27c44fb89fb192224ec5db88b719d2005c0b88a7b102201441fa81bf0bea0d0c22581fb03ea00ec1824051801a02cc38788250d1e05c44f88c9114f627ec45b89f7176e233c4a6893b028e1c3c1f08d4f0bea07d402d8a690f6e1dc4461401798920492003c00d007202e4003802304be345c41289f113de31244678c2100a22d545a880931a8e262c8ef86070ad6005a028c00d0072001c12f882513e2324467489fb116e) (ReplayFast.packedGroup 6 0x1174023809300b20c0c03186590cb6232446688bb12223ffc2e5802480c700a41c18007104a27bc6108063008f003401d81ad0a3239ba014c0690066011c014812328ed00a6019806900520fdc1c1800d000a04349e689f10139011e002802900d200cc26f83f70706011c385871f0116023c14a841514560542047c007001a21540cf87a12796254ca5f408b800a00a4034803309be011c38f808b001901a601483f70706001c006803300d2025c04d871f011e024c05d8af4811f01a41c183f7005200cc04b809b0e3e001c00680bb011d026e0068825189a27c4309810d165620f41a8409780d200cc0148383000e003443580470e3e023c0498ae5021e172c564409390aa2dfc7678f6080d300cc01483f7070600340028b250c26172c0818c4c808f0fdc1c18825189a27c44f789fb0c32312449d8c21116e27ac293836708ba0492014c033008e00a403480930e3e026c2de8ae6805300a426e832d00d21c2c02380b3001a0e0c00386a1000a215411b8b7f1d9e025c1ee8b93025d026e03480470066024c38f80290e160e0c003800d15ca067c9e64093800a137a014c0690066011c059800d000a3fcc014871f0117514c05e93cc80d3011c1c1882513e2312478080050b822cca023c0b3001a0e0c00386a10ae2011c045871f00d2023e1c1808f28a62bd2047c00d0582001a045c0330ae202cc0068383000e1a840028b5d005201a626e88b88053003400280292a95011e1c1882513e231247808383000a20944f880930ae202cc5ae80471629018e2b88047801a001c3508727013610bc29b40338706001c010c7f1001b0034059802100660b7c2ae826f008e0014079812322f6062a019c005004204a40068047016600cc162857f141239e413782fb0b92103c14685bf011d00ce010800d008e00cc1bf83810656018c1464033804204a4230800d008e02cc00b860d01e604b48c94021801a011c0598005004200cc06880d701c61c4c97a855713ee2edc068800d008e00140ee81d103961b8c0b84033804200cc0a18005001a011c26f92b725e900ce006804700420e0c059803300d22c8c6bb857f140e32041f880dc80d300cc006804707ee008405992f513e2048c0864033801a011c0108383016600145a88b250afe172c5038ad919020fc455f4021801a011c00280330042034406b808b25e90086019800d008e0e0c091806900422c4c07f809313e20372010c00d008e4bd401089f0806700340238383000e048c002803301a2035c01d871307c20c640968bb8806700340238383000e048c002806901462c4c04989f10065028e034800d008e0fdc1c180070e26028a034c00d008e0e0c0038123000a0444054403382220372006c0050046003417d826f0f56063c094846100660b1416685c90c3a0a340ec86410c8e0112019c26f02521184158800501e213440198111016900ce00282fb0f5604a4230854702be2f7a006c00f001a12e41988007001a00cc3ab86f9031201a2019c33100650036007819906620014011800d02de0cc400281650c0a41840d94165800a426c2d58331104a27c462481650367041c51081af8c8201120b2c00502c9003600290230c8206bc0ef800c835f001c0028757091a181c46f8d330e16288462683f720c106661f8800e82cb468c2c04161824613420afc6070c1a15ac5b6409ba15a026c070408389ba1a8404140e1894a1c9c6d088e301c1049632c815f033103fe0038005166216f40888b2281bb28c45c18aec81532d4458a8aef0e2e073a019c0050222001a00ecc8d01ad0016002801d0dc2037405482b103de0dfc1c087a10f86446c19583a3051a00041b2937b085e4a4c268401d800a007402b803306620dfc1958381051a012e1f88161059900ce00e80570166001405c8fbf066203741bf812501e60cac1c08a07051a018c89f82de803b00cc05482df04de0d94158801d025100ce00280a9056205940548365056204a4002803306ca04a41be804b058a1874000801119f603fc20d832d2009012e811810906fa19941bf909900960caa054c3310009019e6248d8122f202a2002c01700ce069c00b80670d4245cc002406780ce04a423080050002015c07980b304de1a5c0d782df0aba45120d7c005002e02cc02b806701e600041378697025211840d98a55025a0b12086cc4923560432033c00f002e001464d8067001d022e059809101a2157434b817080cf019c0458202825b031437c408b80ce022c25c40cb8e721be424687570312132c2a782168117019c00b80050ad202cc091802113e22094065870b0df24b143358189103a1a8c35285e9112a085c1ba81b90259019e00280570166005c09183f100ce034401d805907c21a5c18c871701ce05c45dc8557018a1be4071406787e2001409180570166005c01089f1007a2094385808b00ce51ba045c70b0116019e2468066834f1fc4166408b87da18342e3808b1899068614283c10bba1d820cfc6a1195e2dfc1cc8ecf1e8904360868af8802710bc009403388c209bc18981290002004434b8b97141228044e58c2126861edc3ad865b18de2ff416984d70ba2233401985d8831b1a5c4f889ef1892233c61088450eb6174463741439662047e2de8b2280f31d944a8403d9626039c5714005802e001408f812906ca050c306864700f2))) (q (q (ReplayFast.packedGroup 6 0x5c1c78ad715be2b343da9292802f01240024009806a00240e4801b040500260028009007600d400b80d70132007c02c8a3113de30840bb8e7e8077019c01a801701ae016c5be89ef184227c404c803b00d6038c2ab88cf00b6035c0e381f31cfe0ed44b0406b8012019c01a801701ae016c5be89ef1842053404c4067806a005c06b805b16fa27bc61089f1119e32440b3809880c300144f48a9b047a2acc06d94b8806b002400b80610fe200d4059806700ea0a544f88c492ab2184c5858ce51649019e0048061017600d600480610fe2005c0398075052a27c44f78c491842556401a800900c21fc400b807300ea0a544f78c2113e231240c0955900d63e5432086070e4e1a840338079038617f2033c073001201843f8801700ea0a544f88c4900cd01e6002876503761b642458483042a08340a7807080eb0014030801f001101ce00480610e4e1a8400b84a5215a4f74a1d853d01c101ae00480610fe2558a030c005002e0184037817e80d302f425c406180c2005c0824067a476558a030c017001201840318467104a27c44f78c491842086c0c0803d0161018e00283930e6a0204a6987e503d20812030c01700120184233882513e231249b1860703020014004856b245a119c0b6956e80c3001419283930e6a02047ed94d306ba083c0f4808700d900f6002832526e62ada01bc661008900d63098b2b1616514458e4027800a08dc1c98036802f003c00b83790011005e0a28008801b1f940024009804e080c01384b9001202cc306800d002e00d405089f0806b2094019c70b0066003a017c0f7005b001424680e920f216840ae816300c20b8a00bc0170406005c004801b0391005e01380170e16003400480b3005a013425c80cb001d00b60028325042601dc39895a32b420e4c6fd8173030e3f340388895061a1f242a6878c804f003c00d8008802f003c00b800d0e7200cc25c401d806a001200dcb950009005e0068009016620944f88c49000a1ce4192867b072a342c7b4935f0a0d003600280090166003498380170e1e171c2e68b2303362b5a00bc0050b8e1a040cd8b20801b079c0aa40098012034404c8177003a002404c8177001a02640688667002d0036004809902ee0034002809901a20fbc00bc0591852039a004c0090036005c0318b1a802f001400d8009001a005c5238b1316a2109c06e8075022235da00bc005002e006e004800d00362d5c58d80271656184c74487170cce2bd2013c00507de2bd438b860d1d11006e0178009004e006c8f080e70cce093c572861313f9006e002800d004e2c2c00d82132b461cec072802c804f0014004800d07de1f4c0048a33281e00f457189f7031a1c5c5db87770eea4eec090401b801228cc585803d15c6184c2ab89f113de320438b8c4d12a2263c61083f907f6440c32d923f0242231c21484fb11e2009c0a04017801a005c64680c9199a3d3403a80c0802f000c00d4009802e3edc007802f002e00342b880670e161c5c3608009000a055c5648ae50c3a427a004c005042601ccad095a300ea069436f881502e6061ca3c807b0011019e00b882513de30848b28641008a12e2017cb132a1e00ba00bc00f001a005c385803280c72d5c5ae8b8313e2233c624871302f204d4422884726863d8c34b83af0ba645fa02bc005042646ca023c59915dd00ce0028d3304b61be200bc017001900b62e58acc805337c40024017800a12343ab86f9002e32c43038078801b00cc0068b571636011c5a7400d801a116c006802d16262cc402b9307023e00140cd802880af0f9c0c98e88805b1c3c41289ef18421a3c4fb8bb713e23244624812719d2019c387882513de308434789f7176e27c46488c49024e33a40068b0d08ea00b2023c70f07ce0472019c05b01a21c3c019400d801a05bc0068069260e0f444f88c91189233a4023805700c627c462487250f0a27bc61089f7176e019c3604069801a199a031cb1b03a63a2202bd40b28c1011e69b8490806700ec04c882513de30840c88e6e80530f9c56b8193213d005e3149106801b0034068809900b61a3c387882513ee27bc5db8c211b8a005c01285cd01e9005e04c803b104a27bc610917913ee2edc0a5400d801a0f444f88025002e213a012c005005617e2010c40100090036121800d000a066c09d882513e2005e6248a1c801b081c5898a3316362c443ed807c800f0cdc002c005001a001c1588095002e0084003802506ca0014067800c8043008400b4025804a00340d38016804b001c002802500320034019802906563bcc05284d08067003400280b908ce4dcc8ca4025802e0094014c00d000a21ac0354025800e04a40028c890361001e0068005000e3e6c05e817c800f001c02b800d019a1fc457c8a03000e00340028057019a2c0c012871f05822b82012c007104a27dc73c802515c200140038b0300ae046c95a92871c3500960038057104a27bc61089f71cf227c4624800d019a009457d8005000e2c0c02b8b090cba046c517800d10aa1e84438924512fa520c0418af902b60eaa012c00d000e015c066882513de308400380571612003442a80930f42520a003c0290066038c0988029000a035c0068383000e1a84023802501760262023c71f232a0162012c0290066038c00280d70706001c00686e1104a27dc4f78c5d1842) (ReplayFast.packedGroup 6 0x384a5a403780420014058800f008220944fb8e7913e231240108051008605e401b804d108d010e2be882513de3084002940719fe010c00186d080a30104011804100a201845924051904a01044f78c21280e33fc0218ff50c82407a021c9f71cf227c46248b5119c610f472d40418086001402094ce809b0f7c0744041808601042be8fb680830084004800b104a27c4624898f0c26155c2b386270b9600140208ad68017020426e8571009a0b9c35185e902b2030c06d80d30106002c135812a80831ed40204043801e20944fb8bb7004200240218b23165628dc78c942114421b9432084931ad201340858040809b13742b888b88087008400480cf01fa001402680cb004101064f78c2113ee2edc91f89b7031900be020859e8043001401080f5005e172c071402f8012048c01780210086035c02d800501ea0e3c5be89ef184227dc73c80990266079473f80650389010e002802101ea010c09c802e80871714048402f801200bc0918005004203d41c780990322041a017c02101a2071c02d800501ea00241d480b3013206441c78825144230744f889f713de32444678bb7184237140fb8ba717fa06740464021805e001425c802100a2079c00294b502a90086007802100a2079c0218009010201b405180a11a06004c00a84ad1a22008c3d085ea80a3014400481e70042001401494b51835014601080090ad613740368029117202f4314809c8087001425c81e7000a010ca5a89510c1a079c0028043296a25443038021001200a62b584dd00521b3c06e86a702b20212021c027004300bc010403795ea2d5c2df8b5c8043079c010800500a600dca5a8051182500de0298fbf03ce008400294b5008600dc2b481490dda171456f8037104a05244f7865516d1014e023856b1f7e079c0108005296a001401b868080a3018c8b540218042011e00284b88043003c010802f82460022010c1e71f7e00bc021856900da0082021cfbf000a2d3ca02807500a100860028009010200dc080806b004226e45098d7f1d062ff201bc951104a181c4f8816b0b2d00be004808100da004c68184092b920052002c009010200dc00280d7005e06fc023871f00a60162017c005006e0024017819900e620944fb8e79038a048c0f2402f800a00bc021406588360282030cb2300062caa023c03704be012c030804680a701940704043806e04ca020c6290c5a029403e8070800b00140078ccb013d00ae06480430142014c1e488b8802f020426e856b1041001600780170c1a00ac01b80090102019c00d9005000a008c20d808707be33fc27f4017802e002426e8571008100ae02580178012005c09180370b8e06a200bc0090102005c01240058056001200fc01f000900c6018800481df065c002406f80de0012075c17b000903a6ad0800481a7034c00240d981b20012021c0430009039e0d5800481cb20ac00240e1a372001206ecd150009036e12b800481ab1d4c00240cf87de001203bc0770009014e0298004819b096c00240c99a7e0012060c5f9000902f6077800481734bac00240b58c4a0012058c4c7000902a62018004814f16a400240a5a9620012051cca1000902869ad8004813f2a6c002409d880a001204dcdfb0009025e5028004812b39c4002409381d60012047c0e90009022e1928004810f0d6c002408386aa0012003c00703fd0206193800480fb0854002407b841a001203cc213000901b61c9800480cf0e540024065873e001201bc009024600da020c0050cf600a201bc0370012001433d8d0b008100de01b816f000a002401a803700b6019c0398059221227bc6108099187a106c4f48045013d018e98386130c2e28dc5728b2100f22c8ca6c89d30241015e572871d164101160228004806f019c01b8b4f0eb227c46248fb700c6003a01bc06700ae00da031c00501d203547574057800a002402b80458e5a010c02240578c1a00141ca8009064e003c802841b03ce33ec60987b500f500de0338036808b09442178668806f00141ca8009006a0c9c0078115200a1e7401b918a806b001426e80e90ad648b42ce862d0c52120403894b1041205642014009808a12e40048045296a0df401a800f009300140f083250cd62254032934b07220dd2022c0350036003a01ac0450012015ca5a80350092043ca8d40458012015c024951b0012015c0228072806b00140048057042252d401a80630432002402b80492a35018e039838d102501260048057296a00b4002800900ae52d4074832506fa2814002800900ae52d469f85f9057e01b40c181e901d20c94039837d1c66168425f82eb0091015e002800900ce01f4ad095a3030e01b415d806306fa084c0d2874100ae09ec25a80a7279901f6002800900ce00d403e935b194250ec65f8237267a003a031c00500ee0024033803500c601f61c781da80cf00ec33340618e264d4201ac061001200d4013806680c30014192803500120df401394b5200a0b2454d943b1d8e08f42ba810918a2018203dc38d15d901e61c68ae480eb0e3c56a406b871e2b5a01ac009006a01ac039c38d00b101ae0048035008a019e2e093108093003c022c00500120844a5a8025059227a476380450c1a41543604035801200d41c78667000a066c07a40358cce00141f78035001d00ee0cd8004806b0014192800903ce)) (q (ReplayFast.packedGroup 6 0xc008826300260b142928613171a2a3c5038de71be6359c50089370f5206d400a82df0246003c00580090022000c0e684d10642035407681f90655005600987a100fe002a009c001001e002c00a800f0246003c00580030022003400380050012098c3d08013002e281c6f38df303da3d5450688b7141239e416f87a90f4e134406080d5051a0cac1c580f901120c0c72488d1037a13cc4524017800e000c002800f04c632940b040138006001c00280110a4a098c00984730c1a2e3200ac0d508cd004e007800b00023ba407540118166003e002800d0002001c001800b06ca3224045800f003e0cac0088013058a346c5048a011cf230846dc91ed003202fc16f401380161fc40074011801600040018005000e0024006800f003e0cac350801301160d9464484dd01f61fd403d823d03d609f414791f90e160c0c6dc8eed229a275c1fc83fb1892233c2778e36801f000400680050016000c1b28c89001e0054050841b00220b1468d8a011842191c43b40118002002c001800d000a003c00a80a1083601b40098365191200ac008811919f6181c0724015800600040028009000e098c1b28c890656119c1818d271e7638fc4eb8423084a0fe41fd88cf154a3a5a008c00b0146028400884ad26ee3442007c00b0026005400782cc802b002c0018013001e0b1426e8571002a0cac0088661015500560008007000a000c13183651912349c4d389d6802700340028003000213441b28c8925250046005800308d20282005c0050006001c00880b300260b14309800d108a282473c800b04de0c5400e832b02d202da009c007000a000c008800b04de01dc19581690606003405789d71892048c91d84d08023001c001800504de0d943d5800b0116004c162861d002a05a403680e900220f7c94e8374802b001c002800304de0d943d582c5001a35cc5038a091402378c4e58c211b16068a009c007000a000c13783650f56002c03b802d065605a4146830303820e2c00685eb1e1222f416f83e701fa1342005c00300160cac0008007000600140c780b304de098c3bc880c8017039c0008003031e006c00584b88023022c03c80770096026a006c001000a000c20740078002000c17d4001800e00041664007800e0de4000c0070fe200040068396801f15ac26e80170d9e00a406e86a70c5218b40ac80a900e1003609c800680030014001800d000202cc0038f05140e379c01d8003000a023c131808b0182019c04b81ed05d61c2c6f9400d801a0114003400d80060014268836502260e840f3927e800f00340038397005a0b32003c007001e006c25c400f8006001c00680b301b20a3400180050012070400680ef000e02cc306826f0d2e000409180cf09a20cac72883e71412280450689cb128a24dc45b87b71b2e3ee44fa8195119a0bf40078811034229a2007c0090006003c00884d7154a04dc46a83c1018e10ea008c5e507721d82007c00306420c7c1db853309ae1792006c003000e0034162800f00360612007c4b9001b00140048003000e0004059826f0c1a211450489cb0f6e280449b82630d2e048c268800d05be151c0a9855d19b229ac26b842b027a04fc3dc8532801b000c0028009000e048c26883e70afa0004059826f0c1a211450489cb0f6e283445b8a01126e251450388e71bce098c2d18569001a0cac0128711284e0a347ae81f1071607047dc89f508e60654466824d11ca25ac534859d1b6a03142f280ad022d0036003800b80da0122003c005000600340038365000217aa003c00b059a008c0038739091a00dc017400d800600441b2400b800e002c0114007800600141b28263001e0b7c0098655000e0b14309800c800f000c0028009001e0b7c1b280130caa157401183a904de098c347857d000200440068c6f1232186430b8a151426379c62488cf23e6013c3ae875b00be242449281d509ae25b401c847d0e22001c35f4013801e0b34011800f006a0e5a007c003000a098c009860d001e0d92009c0050006009c146801306560e2c131836504de274ca6c871100460ea40018005001209bc131868f06ca00040088015084a21343288cfb02ea00e4310803e802b000c00283650022000413782630d1e0054547800d140e28243278de7139623447ae875b12c6461a00ac0050012188c31088c5114a2494468864f0071004e001800504c60d940108023004e020403680131a06005420480de804f0014001826306ca0084002800304c60fc401282c50c3a06bc006402380061344001800506ca0004008929280431834007c647001b000c002836500224a2a004c0030625001609480038042003c00280b10012000c00685c700ad0036004800308ce05140074009801e00140048027001a20f40118079016a02540198511013a02940db80308047009c001806f001b0104013800f00d2079c0138003001e1c2c03680a11fb6003420d803d07be0cbc78180228083007c0074027804e003e023800f006700cc001402f8ad600ba01bc093019a1e6405c400f801e000caca870f28dd003e0048123001e000c983825f0ad2000c3858009010201b400980a71a0600540a3854d2b9214f4400805500b9000e0048123000600860028202800700840028009010200dc1be8041006e00840028101000a52d4004806b01b6000c1c78ad88083) (q (ReplayFast.packedGroup 1 0xc0d380008007003c00580bb00030004007806f001e048c0068007000a000c007800b001213449ac80d506550026000800f00de001c0068005001e) (ReplayFast.packedGroup 0 0x16))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476559 : (runProg 6 (evenMask 217) (s2476559,get4 s2476559 0) p2476559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  intro h32 h44 h48 h53 h58 h59 h61 h64 h91 h100 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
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
  have u108 := (R u44 Z2223 44)
  have u112 := (R u48 Z2435 48)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2476559 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z2906,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,Z3873,Z868,Z868⟩,Z1506,Z2326⟩,⟨⟨(R u71 Z302 71),Z3247,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u53 Z1017 53),Z3967,(R u53 Z1017 53),(R u53 Z1017 53)⟩,(R u100 Z1721 100),(R u48 Z2444 48)⟩,⟨⟨(R u91 Z503 91),Z3483,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u32 Z1178 32),Z4057,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u70 Z1935 70),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z670 70),Z3672,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1387 32),(R u44 Z2121 44),Z2768⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3900,Z898,Z898⟩,(R u32 Z1538 32),(R u48 Z2343 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3318,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z3987,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1777 100),(R u121 Z2516 121)⟩,⟨⟨Z574,Z3519,Z574,Z574⟩,⟨(R u57 Z1235 57),Z4116,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1971 7),(R Z2672 u36 36)⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1416,(R (R Z2169 u108 108) u122 122),Z2806⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3155 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z947,Z3922,Z947,Z947⟩,(R u32 Z1598 32),Z2382⟩,⟨⟨(R u65 Z412 65),Z3372,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u70 Z1102 70),Z4011,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R u100 Z1846 100) u108 108),(R Z2567 u58 58)⟩,⟨⟨(R Z601 u5 5),Z3569,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1277,Z4137,Z1277,Z1277⟩,Z2011,(R u100 Z2689 100)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3792,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R Z1453 u61 61),(R u48 (R u44 Z2229 44) 48),Z2824⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3205 u122 122),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z982,Z3943,Z982,Z982⟩,(R u65 Z1673 65),Z2419⟩,⟨⟨Z454,Z3417,Z454,Z454⟩,⟨(R u71 Z1144 71),Z4032,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1901 u69 69) u117 117),Z2594⟩,⟨⟨Z633,Z3620,Z633,Z633⟩,⟨(R Z1320 u122 122),Z4166,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u57 Z2080 57),(R (R u53 Z2725 53) u61 61)⟩,⟨⟨(R u65 Z830 65),Z3833,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1482 32),(R Z2299 u61 61),(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2910,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z876,Z3877,Z876,Z876⟩,Z1516,(R u48 Z2330 48)⟩,⟨⟨(R u71 Z310 71),(R Z3260 u123 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1031,Z3973,Z1031,Z1031⟩,(R u100 Z1730 100),(R u48 (R u44 Z2453 44) 48)⟩,⟨⟨(R u91 Z510 91),Z3495,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1193,Z4062,Z1193,Z1193⟩,(R u70 Z1944 70),(R Z2646 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3697,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1391,(R u44 Z2128 44),Z2790⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R Z919 u27 27),Z3904,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1550,Z2360⟩,⟨⟨(R u1 Z376 1),Z3323,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1074 6),Z3995,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1784,(R u121 Z2529 121)⟩,⟨⟨(R Z578 u108 108),Z3534,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u121 Z1251 121),Z4121,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1978 7),Z2677⟩,⟨⟨(R u71 Z723 71),Z3762,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,Z2181,(R u53 Z2810 53)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z956,Z3928,Z956,Z956⟩,(R (R u32 Z1612 32) u64 64),(R u48 Z2386 48)⟩,⟨⟨Z424,Z3378,Z424,Z424⟩,⟨(R u7 Z1113 7),Z4015,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R (R u100 Z1850 100) u108 108),Z2573⟩,⟨⟨Z609,Z3593,Z609,Z609⟩,⟨(R Z1294 u58 58),Z4149,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R Z2034 u36 36),(R u100 Z2693 100)⟩,⟨⟨(R u1 Z795 1),Z3805,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1458,(R u48 (R u44 Z2236 44) 48),Z2840⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3210 u122 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z992,Z3947,Z992,Z992⟩,(R u65 Z1681 65),Z2424⟩,⟨⟨Z463,Z3437,Z463,Z463⟩,⟨(R u71 Z1152 71),Z4039,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1905,Z2617⟩,⟨⟨(R u6 Z642 6),Z3633,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1353 91),(R u121 Z2093 121),(R u53 Z2755 53)⟩,⟨⟨(R u65 Z837 65),Z3840,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1486,Z2303,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2928 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3881,Z884,Z884⟩,(R Z1528 u96 96),Z2334⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3292,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z3977,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1744,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨Z522,Z3501,Z522,Z522⟩,⟨(R Z1213 u96 96),Z4083,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1950 70),Z2651⟩,⟨⟨(R u7 Z688 7),Z3710,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1395,Z2148,Z2794⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3103 u108 108) u123 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z928,Z3908,Z928,Z928⟩,(R u91 Z1573 91),Z2365⟩,⟨⟨Z391,Z3331,Z391,Z391⟩,⟨(R u70 Z1086 70),Z4001,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1826 100),Z2548⟩,⟨⟨Z584,Z3548,Z584,Z584⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4126,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R u71 Z1994 71),(R u100 Z2681 100)⟩,⟨⟨(R u71 Z730 71),Z3778,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1434,(R (R Z2217 u108 108) u123 123),Z2814⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3187,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z972,Z3934,Z972,Z972⟩,(R u1 Z1647 1),(R u48 Z2392 48)⟩,⟨⟨Z433,Z3385,Z433,Z433⟩,⟨(R u7 Z1122 7),Z4022,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u53 Z1860 53),Z2580⟩,⟨⟨Z616,Z3611,Z616,Z616⟩,⟨Z1301,Z4154,Z1301,Z1301⟩,(R Z2061 u112 112),(R u53 Z2706 53)⟩,⟨⟨(R u1 Z804 1),Z3817,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1468,Z2278,(R Z2853 u117 117)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z998,Z3957,Z998,Z998⟩,Z1687,(R Z2430 u112 112)⟩,⟨⟨Z472,Z3446,Z472,Z472⟩,⟨Z1158,Z4045,Z1158,Z1158⟩,(R u6 Z1915 6),Z2623⟩,⟨⟨(R u6 Z650 6),Z3644,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1365 91),(R u121 Z2102 121),(R u53 Z2759 53)⟩,⟨⟨Z849,Z3859,Z849,Z849⟩,Z1491,Z2309,Z2888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2941 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3885,Z894,Z894⟩,(R Z1533 u96 96),Z2339⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3314 u96 96) u112 112),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1057,Z3981,Z1057,Z1057⟩,(R Z1768 u36 36),(R u57 Z2502 57)⟩,⟨⟨Z555,Z3510,Z555,Z555⟩,⟨(R u57 Z1223 57),Z4088,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1962 7),Z2658⟩,⟨⟨(R u7 Z700 7),Z3735,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1409 91),(R Z2165 u108 108),(R Z2801 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u121 Z3138 121),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z935 91),Z3918,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u91 Z1579 91),(R Z2377 u112 112)⟩,⟨⟨(R u65 Z403 65),Z3341,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1095 70),Z4007,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1835 100),(R Z2562 u58 58)⟩,⟨⟨Z592,Z3563,Z592,Z592⟩,⟨Z1271,Z4131,Z1271,Z1271⟩,(R u71 Z2002 71),(R u100 Z2685 100)⟩,⟨⟨(R u32 Z745 32),Z3786,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1442,(R Z2222 u123 123),(R u53 Z2819 53)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3198,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z976,Z3938,Z976,Z976⟩,(R u1 Z1655 1),Z2396⟩,⟨⟨Z448,Z3408,Z448,Z448⟩,⟨(R u7 Z1129 7),Z4028,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1874 u5 5),(R Z2589 u122 122)⟩,⟨⟨Z625,Z3616,Z625,Z625⟩,⟨Z1312,Z4162,Z1312,Z1312⟩,(R u57 Z2072 57),(R u53 Z2713 53)⟩,⟨⟨(R u65 Z821 65),Z3828,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1478,Z2287,(R Z2858 u117 117)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z3237 u59 59) u61 61),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z3961,Z1002,Z1002⟩,Z1701,(R u48 (R u44 Z2436 44) 48)⟩,⟨⟨Z481,Z3458,Z481,Z481⟩,⟨(R u32 Z1168 32),Z4052,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1923 6),Z2632⟩,⟨⟨(R u70 Z661 70),Z3663,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R u91 Z1373 91) u123 123),(R u121 Z2109 121),Z2764⟩,⟨⟨Z858,Z3863,Z858,Z858⟩,(R u32 Z1496 32),Z2317,Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2907,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z872,Z3874,Z872,Z872⟩,Z1512,Z2327⟩,⟨⟨(R u71 Z303 71),Z3257,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u53 Z1019 53),Z3968,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u100 Z1722 100),(R u48 (R u44 Z2446 44) 48)⟩,⟨⟨Z504,Z3488,Z504,Z504⟩,⟨(R u32 Z1181 32),Z4059,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u70 Z1938 70),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3689,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1388 32),Z2122,Z2770⟩⟩,⟨⟨⟨Z35,Z3052,Z35,Z35⟩,⟨Z902,Z3901,Z902,Z902⟩,(R u32 Z1543 32),(R u48 Z2345 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3319,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z3988,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1778 100),(R u121 Z2522 121)⟩,⟨⟨(R Z575 u108 108),Z3521,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1237 u27 27),Z4117,(R Z1237 u27 27),(R Z1237 u27 27)⟩,(R u7 Z1973 7),Z2674⟩,⟨⟨(R u71 Z717 71),Z3758,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1417,Z2170,(R u53 Z2807 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3158,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z3925,Z951,Z951⟩,(R (R u32 Z1609 32) u64 64),(R u48 Z2383 48)⟩,⟨⟨Z417,Z3373,Z417,Z417⟩,⟨(R u70 Z1103 70),Z4012,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R u100 Z1847 100) u108 108),Z2568⟩,⟨⟨(R Z602 u5 5),Z3570,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z4138,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z2014,(R u100 Z2690 100)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3793,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R Z1454 u61 61),(R u48 (R u44 Z2230 44) 48),Z2837⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3206 u122 122),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z3944,Z986,Z986⟩,(R u65 Z1675 65),Z2420⟩,⟨⟨Z457,Z3418,Z457,Z457⟩,⟨(R u71 Z1146 71),Z4034,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R (R Z1902 u69 69) u117 117),Z2610⟩,⟨⟨(R u6 Z635 6),Z3627,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1321 u122 122),Z4167,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2081 57),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨(R u65 Z832 65),Z3835,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1483 32),(R Z2300 u61 61),(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2911,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z878,Z3878,Z878,Z878⟩,Z1517,(R u48 Z2331 48)⟩,⟨⟨(R u71 Z311 71),(R Z3262 u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1032,Z3974,Z1032,Z1032⟩,(R u100 Z1731 100),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u91 Z512 91),Z3496,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1196,Z4079,Z1196,Z1196⟩,(R u70 Z1946 70),Z2647⟩,⟨⟨(R u70 Z679 70),Z3701,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1392 32),(R u44 Z2132 44),Z2791⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3100 u122 122) u123 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z924 u27 27),Z3905,(R Z924 u27 27),(R Z924 u27 27)⟩,(R Z1560 u27 27),Z2361⟩,⟨⟨(R u1 Z377 1),Z3325,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z3996,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1786,(R Z2537 u117 117)⟩,⟨⟨(R Z579 u108 108),Z3545,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R u121 Z1252 121),Z4122,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z1988 71),Z2678⟩,⟨⟨(R u71 Z726 71),Z3763,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1429,(R Z2196 u59 59),Z2811⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z3182 u61 61) u64 64),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z958,Z3931,Z958,Z958⟩,(R (R u32 Z1613 32) u64 64),(R u48 Z2387 48)⟩,⟨⟨Z427,Z3380,Z427,Z427⟩,⟨(R u7 Z1116 7),Z4016,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R u100 Z1851 100) u108 108),Z2574⟩,⟨⟨Z610,Z3594,Z610,Z610⟩,⟨(R Z1295 u58 58),Z4150,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u100 Z2038 100),Z2695⟩,⟨⟨(R u1 Z798 1),Z3806,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1460,(R u44 Z2239 44),Z2841⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3211,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z995,Z3948,Z995,Z995⟩,(R u65 Z1682 65),Z2425⟩,⟨⟨Z466,Z3441,Z466,Z466⟩,⟨(R u71 Z1153 71),Z4041,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u6 Z1909 6),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z644 6),Z3635,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1354 91),(R u121 Z2096 121),(R u53 Z2756 53)⟩,⟨⟨Z840,Z3841,Z840,Z840⟩,Z1487,Z2304,(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z886,Z3882,Z886,Z886⟩,(R Z1529 u96 96),Z2335⟩,⟨⟨Z315,Z3295,Z315,Z315⟩,⟨(R (R Z1054 u69 69) u117 117),Z3978,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1746,(R u57 Z2496 57)⟩,⟨⟨Z527,Z3505,Z527,Z527⟩,⟨(R Z1214 u96 96),Z4084,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u70 Z1951 70),Z2652⟩,⟨⟨(R u7 Z694 7),Z3719,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1403 91),Z2150,Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3104 u108 108) u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z929 91),Z3911,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1575,Z2372⟩,⟨⟨(R u65 Z396 65),Z3333,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),Z4002,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1828 100),Z2551⟩,⟨⟨Z586,Z3550,Z586,Z586⟩,⟨(R u121 Z1260 121),Z4128,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1997 71),Z2682⟩,⟨⟨(R u71 Z732 71),Z3780,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1436,(R (R Z2219 u108 108) u123 123),Z2815⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3188,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z973,Z3935,Z973,Z973⟩,(R u1 Z1649 1),Z2393⟩,⟨⟨Z437,Z3386,Z437,Z437⟩,⟨(R u7 Z1124 7),Z4023,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u53 Z1864 53),Z2583⟩,⟨⟨Z618,Z3613,Z618,Z618⟩,⟨Z1306,Z4155,Z1306,Z1306⟩,Z2064,(R u53 Z2707 53)⟩,⟨⟨(R u1 Z806 1),Z3823,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1471,Z2281,(R Z2854 u117 117)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z999,Z3958,Z999,Z999⟩,Z1693,(R Z2431 u112 112)⟩,⟨⟨Z473,Z3452,Z473,Z473⟩,⟨Z1163,Z4046,Z1163,Z1163⟩,(R u6 Z1918 6),Z2624⟩,⟨⟨(R u6 Z651 6),Z3645,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2104 121),(R u53 Z2760 53)⟩,⟨⟨Z850,Z3860,Z850,Z850⟩,(R u32 Z1492 32),Z2311,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2942 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3886,Z895,Z895⟩,Z1534,(R u48 Z2340 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3315 u96 96) u112 112),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1060 6),Z3982,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1773 100),(R u57 Z2503 57)⟩,⟨⟨Z556,Z3512,Z556,Z556⟩,⟨(R u57 Z1225 57),Z4089,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1965 7),Z2660⟩,⟨⟨(R u7 Z701 7),Z3737,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u91 Z1410 91),(R (R Z2166 u108 108) u122 122),(R Z2802 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u121 Z3143 121),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z937,Z3919,Z937,Z937⟩,(R Z1584 u96 96),(R Z2378 u112 112)⟩,⟨⟨(R u65 Z405 65),Z3351,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4008,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1837 100),(R Z2563 u58 58)⟩,⟨⟨Z593,Z3564,Z593,Z593⟩,⟨Z1272,Z4133,Z1272,Z1272⟩,(R u71 Z2003 71),Z2686⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3787,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R Z1450 u61 61),(R u48 (R u44 Z2224 44) 48),(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3199,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z3940,Z977,Z977⟩,(R u1 Z1659 1),Z2398⟩,⟨⟨Z450,Z3412,Z450,Z450⟩,⟨(R u7 Z1130 7),Z4029,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1880,(R Z2591 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3617,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1317 u122 122),Z4163,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u57 Z2074 57),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u65 Z824 65),Z3829,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1479,Z2291,Z2859⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3239,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1003,Z3962,Z1003,Z1003⟩,Z1710,(R u48 Z2437 48)⟩,⟨⟨Z487,Z3462,Z487,Z487⟩,⟨(R u32 Z1172 32),Z4053,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1924 6),Z2633⟩,⟨⟨(R u70 Z664 70),Z3665,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u91 Z1374 91) u123 123),Z2112,Z2765⟩,⟨⟨Z860,Z3864,Z860,Z860⟩,(R u32 Z1497 32),Z2323,Z2900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2908,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,Z3875,Z873,Z873⟩,Z1513,Z2328⟩,⟨⟨(R u71 Z308 71),(R Z3258 u123 123),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u53 Z1022 53),Z3971,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1725,(R u48 (R u44 Z2448 44) 48)⟩,⟨⟨(R u91 Z506 91),Z3489,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1186,Z4060,Z1186,Z1186⟩,(R u70 Z1940 70),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3690,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1389,Z2124,Z2771⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3902,Z905,Z905⟩,(R u32 Z1544 32),Z2346⟩,⟨⟨Z368,Z3320,Z368,Z368⟩,⟨(R u6 Z1071 6),Z3993,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1780 100),(R u121 Z2523 121)⟩,⟨⟨(R Z576 u108 108),Z3524,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4119,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,(R u7 Z1974 7),Z2675⟩,⟨⟨(R u71 Z720 71),Z3759,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1421,(R u44 Z2172 44),(R u53 Z2808 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z3926,Z952,Z952⟩,(R (R u32 Z1610 32) u64 64),(R u48 Z2384 48)⟩,⟨⟨Z421,Z3375,Z421,Z421⟩,⟨Z1105,Z4013,Z1105,Z1105⟩,(R u100 Z1848 100),Z2570⟩,⟨⟨(R Z606 u5 5),Z3589,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R Z1292 u58 58),Z4139,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u48 Z2019 48),Z2691⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3801,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1456,(R u44 Z2233 44),Z2838⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3207 u122 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z989,Z3945,Z989,Z989⟩,(R u65 Z1676 65),Z2421⟩,⟨⟨Z459,Z3425,Z459,Z459⟩,⟨(R u71 Z1148 71),Z4037,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1903 u69 69) u117 117),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z638 6),Z3629,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1349 91),(R u57 Z2083 57),Z2753⟩,⟨⟨(R u65 Z834 65),Z3837,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1484 32),(R Z2301 u61 61),Z2882⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2926 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z880,Z3879,Z880,Z880⟩,Z1525,(R u48 Z2332 48)⟩,⟨⟨(R u71 Z312 71),(R Z3263 u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3975,Z1035,Z1035⟩,(R u100 Z1733 100),Z2488⟩,⟨⟨(R u91 Z516 91),Z3498,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1202,Z4080,Z1202,Z1202⟩,(R u70 Z1947 70),Z2648⟩,⟨⟨Z682,Z3707,Z682,Z682⟩,(R u32 Z1393 32),Z2135,Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z925,Z3906,Z925,Z925⟩,(R u91 Z1571 91),Z2362⟩,⟨⟨(R u1 Z379 1),Z3327,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z3997,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1789,Z2541⟩,⟨⟨Z580,Z3546,Z580,Z580⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4123,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,(R u71 Z1991 71),(R u100 Z2679 100)⟩,⟨⟨(R u71 Z727 71),Z3775,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1430,Z2209,Z2812⟩⟩,⟨⟨⟨Z188,(R (R Z3183 u58 58) u61 61),Z188,Z188⟩,⟨Z963,Z3932,Z963,Z963⟩,Z1640,(R u48 Z2388 48)⟩,⟨⟨Z428,Z3382,Z428,Z428⟩,⟨(R u7 Z1118 7),Z4018,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1852,Z2577⟩,⟨⟨Z612,Z3596,Z612,Z612⟩,⟨Z1298,Z4151,Z1298,Z1298⟩,(R u100 Z2043 100),(R u53 Z2703 53)⟩,⟨⟨(R u1 Z800 1),Z3809,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1462,(R u48 (R u44 Z2242 44) 48),Z2849⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3231,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z996,Z3951,Z996,Z996⟩,(R u65 Z1684 65),Z2427⟩,⟨⟨Z468,Z3443,Z468,Z468⟩,⟨(R u71 Z1155 71),Z4042,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1912 6),(R Z2619 u59 59)⟩,⟨⟨(R u6 Z647 6),Z3641,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1356 91),(R u121 Z2098 121),(R u53 Z2757 53)⟩,⟨⟨Z845,Z3854,Z845,Z845⟩,Z1488,Z2305,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2939 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z3883,Z889,Z889⟩,(R Z1530 u96 96),Z2336⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3301,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R (R Z1055 u69 69) u117 117),Z3979,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,Z1760,(R u57 Z2497 57)⟩,⟨⟨(R u44 Z542 44),Z3508,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R Z1215 u96 96),Z4086,(R Z1215 u96 96),(R Z1215 u96 96)⟩,Z1952,Z2654⟩,⟨⟨(R u7 Z695 7),Z3722,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1404 91),Z2161,Z2797⟩⟩,⟨⟨⟨Z88,(R u121 Z3132 121),Z88,Z88⟩,⟨Z931,Z3912,Z931,Z931⟩,Z1576,Z2374⟩,⟨⟨(R u65 Z399 65),Z3335,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4003,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1829 100),Z2554⟩,⟨⟨Z587,Z3555,Z587,Z587⟩,⟨(R u121 Z1261 121),Z4129,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1999 71),(R u100 Z2683 100)⟩,⟨⟨Z739,Z3783,Z739,Z739⟩,Z1439,(R (R Z2220 u108 108) u123 123),(R u53 Z2817 53)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3192,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z974,Z3936,Z974,Z974⟩,(R u1 Z1650 1),Z2394⟩,⟨⟨Z440,Z3388,Z440,Z440⟩,⟨(R u7 Z1126 7),Z4025,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u53 Z1866 53),Z2586⟩,⟨⟨Z619,Z3614,Z619,Z619⟩,⟨Z1307,Z4156,Z1307,Z1307⟩,(R u57 Z2067 57),(R u53 Z2710 53)⟩,⟨⟨(R u1 Z809 1),Z3826,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1476,Z2283,(R Z2855 u117 117)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3235 u61 61) u64 64),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1000,Z3959,Z1000,Z1000⟩,Z1698,(R Z2432 u112 112)⟩,⟨⟨Z474,Z3454,Z474,Z474⟩,⟨Z1164,Z4047,Z1164,Z1164⟩,(R u6 Z1920 6),Z2626⟩,⟨⟨(R u6 Z653 6),Z3651,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2106 121),(R u53 Z2761 53)⟩,⟨⟨Z854,Z3861,Z854,Z854⟩,(R u32 Z1493 32),Z2312,Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z2943 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3896,Z896,Z896⟩,(R u32 Z1536 32),(R u48 Z2341 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3316 u96 96) u112 112),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z3983,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1774 100),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z561,Z3515,Z561,Z561⟩,⟨(R u57 Z1226 57),Z4113,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1967 7),Z2662⟩,⟨⟨(R u7 Z706 7),Z3739,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u91 Z1411 91),(R (R Z2167 u108 108) u122 122),(R Z2803 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z3144 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z939 91),Z3920,(R u91 Z939 91),(R u91 Z939 91)⟩,(R u32 Z1589 32),(R Z2379 u112 112)⟩,⟨⟨(R u65 Z409 65),Z3352,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1099 70),Z4009,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1838 100),(R Z2565 u58 58)⟩,⟨⟨Z596,Z3566,Z596,Z596⟩,⟨Z1274,Z4134,Z1274,Z1274⟩,(R u71 Z2004 71),(R u100 Z2687 100)⟩,⟨⟨(R u32 Z751 32),Z3789,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1451 u61 61),(R u44 Z2226 44),(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3200,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z3941,Z978,Z978⟩,Z1661,Z2399⟩,⟨⟨Z451,Z3413,Z451,Z451⟩,⟨(R u71 Z1139 71),Z4030,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1883,(R Z2592 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3618,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1318 u122 122),Z4164,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u57 Z2076 57),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u65 Z826 65),Z3830,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1480,Z2294,Z2863⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3245,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3965,Z1004,Z1004⟩,(R Z1715 u36 36),(R u48 (R u44 Z2440 44) 48)⟩,⟨⟨(R Z495 u27 27),Z3465,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u32 Z1174 32),Z4054,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1925 6),Z2636⟩,⟨⟨(R u70 Z667 70),Z3668,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1375,Z2117,Z2766⟩,⟨⟨Z863,Z3866,Z863,Z863⟩,Z1499,Z2324,Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2909,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z3876,Z875,Z875⟩,Z1514,Z2329⟩,⟨⟨(R u71 Z309 71),(R Z3259 u123 123),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1025 u5 5),Z3972,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1727,(R u48 Z2450 48)⟩,⟨⟨Z507,Z3491,Z507,Z507⟩,⟨Z1190,Z4061,Z1190,Z1190⟩,(R u70 Z1941 70),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3696,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1390,Z2126,Z2779⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3096,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z911,Z3903,Z911,Z911⟩,Z1549,Z2348⟩,⟨⟨(R u1 Z373 1),Z3321,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1073 6),Z3994,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1783,(R u121 Z2528 121)⟩,⟨⟨(R Z577 u108 108),Z3531,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u121 Z1249 121),Z4120,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1976 7),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z721 71),Z3761,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1427 u96 96),(R u44 Z2175 44),(R u53 Z2809 53)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3180 u58 58) u61 61) u64 64),Z141,Z141⟩,⟨Z953,Z3927,Z953,Z953⟩,(R (R u32 Z1611 32) u64 64),(R u48 Z2385 48)⟩,⟨⟨Z422,Z3376,Z422,Z422⟩,⟨Z1110,Z4014,Z1110,Z1110⟩,(R (R u100 Z1849 100) u108 108),Z2571⟩,⟨⟨Z607,Z3591,Z607,Z607⟩,⟨(R Z1293 u58 58),Z4147,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u48 Z2025 48),(R u100 Z2692 100)⟩,⟨⟨Z792,Z3803,Z792,Z792⟩,Z1457,(R u48 (R u44 Z2235 44) 48),Z2839⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3209 u122 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z991,Z3946,Z991,Z991⟩,(R u65 Z1679 65),Z2422⟩,⟨⟨Z460,Z3434,Z460,Z460⟩,⟨(R u71 Z1150 71),Z4038,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1904 u69 69) u117 117),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z641 6),Z3632,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1351 91),Z2086,(R u53 Z2754 53)⟩,⟨⟨(R u65 Z835 65),Z3839,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1485 32),(R Z2302 u61 61),(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2927 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,Z3880,Z882,Z882⟩,Z1526,(R u48 Z2333 48)⟩,⟨⟨(R u71 Z313 71),Z3291,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,Z3976,Z1041,Z1041⟩,Z1736,(R u57 Z2490 57)⟩,⟨⟨(R u91 Z519 91),Z3500,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R Z1210 u96 96),Z4081,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1949 70),Z2649⟩,⟨⟨Z686,Z3708,Z686,Z686⟩,(R u32 Z1394 32),(R Z2142 u58 58),Z2793⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u91 Z926 91),Z3907,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1572 91),Z2363⟩,⟨⟨(R u1 Z385 1),Z3328,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1079,Z3998,Z1079,Z1079⟩,Z1798,Z2545⟩,⟨⟨Z583,Z3547,Z583,Z583⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4125,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R u71 Z1993 71),Z2680⟩,⟨⟨(R u71 Z729 71),Z3776,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1433,Z2214,Z2813⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3184 u58 58) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z964,Z3933,Z964,Z964⟩,(R u1 Z1644 1),(R u48 Z2390 48)⟩,⟨⟨Z431,Z3384,Z431,Z431⟩,⟨(R u7 Z1120 7),Z4021,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1853,Z2579⟩,⟨⟨Z613,Z3603,Z613,Z613⟩,⟨Z1300,Z4152,Z1300,Z1300⟩,(R u100 Z2049 100),(R u53 Z2704 53)⟩,⟨⟨(R u1 Z802 1),Z3810,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1466,Z2276,Z2850⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z997,Z3952,Z997,Z997⟩,(R u65 Z1685 65),(R Z2429 u112 112)⟩,⟨⟨Z469,Z3445,Z469,Z469⟩,⟨(R u71 Z1156 71),Z4044,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1914 6),(R Z2620 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3642,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u91 Z1360 91),(R u121 Z2100 121),(R u53 Z2758 53)⟩,⟨⟨Z847,Z3858,Z847,Z847⟩,Z1490,Z2306,Z2887⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2940 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3884,Z892,Z892⟩,(R Z1531 u96 96),Z2337⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R Z3313 u96 96) u112 112),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R (R Z1056 u69 69) u117 117),Z3980,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1763,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z548,Z3509,Z548,Z548⟩,⟨Z1216,Z4087,Z1216,Z1216⟩,Z1958,Z2656⟩,⟨⟨(R u7 Z697 7),Z3733,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u91 Z1405 91),(R (R Z2164 u108 108) u122 122),(R Z2800 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u121 Z3137 121),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z933 91),Z3917,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u91 Z1578 91),(R Z2376 u112 112)⟩,⟨⟨(R u65 Z402 65),Z3339,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1093 70),Z4004,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1832 100),Z2560⟩,⟨⟨Z590,Z3559,Z590,Z590⟩,⟨Z1269,Z4130,Z1269,Z1269⟩,(R u71 Z2000 71),Z2684⟩,⟨⟨(R u32 Z742 32),Z3784,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1440,(R (R Z2221 u108 108) u123 123),(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3194,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z975,Z3937,Z975,Z975⟩,(R u1 Z1653 1),Z2395⟩,⟨⟨Z443,Z3390,Z443,Z443⟩,⟨(R u7 Z1127 7),Z4026,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u53 Z1869 53),(R Z2588 u122 122)⟩,⟨⟨Z622,Z3615,Z622,Z622⟩,⟨Z1309,Z4157,Z1309,Z1309⟩,(R u57 Z2070 57),(R u53 Z2712 53)⟩,⟨⟨Z814,Z3827,Z814,Z814⟩,Z1477,Z2285,(R Z2856 u117 117)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3236 u59 59) u64 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z3960,Z1001,Z1001⟩,Z1699,(R Z2433 u112 112)⟩,⟨⟨Z475,Z3456,Z475,Z475⟩,⟨Z1167,Z4049,Z1167,Z1167⟩,(R u6 Z1921 6),Z2627⟩,⟨⟨Z656,Z3661,Z656,Z656⟩,(R (R u91 Z1372 91) u123 123),(R u121 Z2107 121),(R u53 Z2762 53)⟩,⟨⟨Z856,Z3862,Z856,Z856⟩,(R u32 Z1494 32),Z2315,Z2896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u121 Z2944 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z3897,Z897,Z897⟩,(R u32 Z1537 32),(R u48 Z2342 48)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3317,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z3984,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1775 100),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z567,Z3517,Z567,Z567⟩,⟨(R u57 Z1234 57),Z4114,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1968 7),Z2665⟩,⟨⟨Z709,Z3741,Z709,Z709⟩,Z1415,(R Z2168 u122 122),(R Z2804 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z3150 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z942 91),Z3921,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u32 Z1592 32),(R Z2381 u112 112)⟩,⟨⟨(R u65 Z411 65),Z3353,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1100 70),Z4010,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1841 100),(R Z2566 u58 58)⟩,⟨⟨Z599,Z3568,Z599,Z599⟩,⟨Z1275,Z4136,Z1275,Z1275⟩,Z2005,Z2688⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3791,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1452 u61 61),(R u44 Z2227 44),Z2823⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3204,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,Z3942,Z979,Z979⟩,(R u65 Z1670 65),Z2401⟩,⟨⟨Z453,Z3415,Z453,Z453⟩,⟨(R u71 Z1142 71),Z4031,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1889,(R Z2593 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3619,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R Z1319 u122 122),Z4165,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u57 Z2078 57),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u65 Z828 65),Z3832,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1481,(R Z2297 u61 61),Z2872⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3246,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u53 Z1013 53),Z3966,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R Z1716 u36 36),(R u48 (R u44 Z2442 44) 48)⟩,⟨⟨(R Z500 u27 27),Z3467,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1176,Z4056,Z1176,Z1176⟩,Z1926,Z2639⟩,⟨⟨(R u70 Z668 70),Z3670,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1386 32),(R u44 Z2119 44),Z2767⟩,⟨⟨Z866,Z3868,Z866,Z866⟩,Z1500,Z2325,Z2903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476559 ok2476559)
