import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1995314 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 109961363914776) (lf 548869) (lf 548869)) (lf 1482900) (lf 999920078253801626) (lf 1153061708850118846)) (node (node (lf 270353) (lf 126457259802696) (lf 270353) (lf 270353)) (lf 1441185969646010416) (lf 12986944728738332016672) (lf 3522871)) (node (lf 120407194837147) (lf 120410416455883) (lf 68727060930667) (lf 3408249)) (node (lf 126455515504774) (lf 120960776290500) (lf 141303419347177) (lf 327687))) (node (node (node (lf 303109) (lf 14630469672) (lf 303109) (lf 303109)) (lf 3825639465) (lf 139103053766861) (lf 3162371)) (node (node (lf 10182836931263069331460) (lf 126458467762266) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 13490495683) (lf 15772442819) (lf 3227975)) (node (lf 14832345243) (lf 14832738501) (lf 1135037413930401964) (lf 3408255)) (node (lf 102815948431523) (lf 122609976533143) (lf 1024101) (lf 819207))) (node (node (node (lf 900799099506311300) (lf 126455917625396) (lf 900799099506311300) (lf 900799099506311300)) (lf 12752216218) (lf 69825498701855) (lf 3244301)) (node (node (lf 47832447049751) (lf 16643981412) (lf 47832447049751) (lf 47832447049751)) (lf 127007083520195) (lf 127008828350631) (lf 3391835)) (node (lf 12819095703) (lf 16040714443) (lf 69826438291503) (lf 12080685108)) (node (lf 15906218155) (lf 66526426767385) (lf 136905775325369) (lf 1187880))) (node (node (node (lf 253969) (lf 16912449590) (lf 253969) (lf 253969)) (lf 4228341791) (lf 122610245099679) (lf 3195163)) (node (node (lf 101715094462613) (lf 139654620758136) (lf 101715094462613) (lf 101715094462613)) (lf 128107132035271) (lf 61030076604459) (lf 3506535)) (node (lf 11476983971) (lf 1728707) (lf 9372026984762365821102) (lf 15436128358)) (node (lf 16040583343) (lf 136904298930377) (lf 17181941996) (lf 1187940)))) (node (node (node (node (lf 1335429) (lf 10201366552) (lf 1335429) (lf 1335429)) (lf 1396146674501730326) (lf 53332555817037) (lf 141304359002361)) (node (node (lf 1319057) (lf 139651399532616) (lf 1319057) (lf 1319057)) (lf 4765294659) (lf 123710025179345) (lf 3277117)) (node (lf 120409073901723) (lf 981897982156300482) (lf 62129722662989) (lf 3506553)) (node (lf 10920688686960707141640) (lf 120960776175764) (lf 9445818464107210014896) (lf 442375))) (node (node (node (lf 1613957) (lf 15704342568) (lf 1613957) (lf 1613957)) (lf 8120639513) (lf 15101304989) (lf 3227907)) (node (node (lf 12147925139) (lf 138553095848026) (lf 12147925139) (lf 12147925139)) (lf 1630279) (lf 59930162274341) (lf 3457353)) (node (lf 990879889489084564) (lf 5436465227) (lf 69826572574827) (lf 3539327)) (node (lf 129205167055019) (lf 9076770979996205891734) (lf 16712130791) (lf 15704580202))) (node (node (node (lf 630789) (lf 138550545711156) (lf 630789) (lf 630789)) (lf 4094124085) (lf 69825364418639) (lf 3211535)) (node (node (lf 118208171548823) (lf 131956831289446) (lf 118208171548823) (lf 118208171548823)) (lf 127008023044291) (lf 9076843046387410583718) (lf 3408225)) (node (lf 53328528793625) (lf 1712209) (lf 140203907735783) (lf 12483338298)) (node (lf 3154468903) (lf 14564384921) (lf 136904835801273) (lf 1187894))) (node (node (node (lf 1302673) (lf 119859250413626) (lf 1302673) (lf 1302673)) (lf 8523341879) (lf 140202699579551) (lf 3424553)) (node (lf 6789122479188201341064) (lf 128106595131529) (lf 130307900334251) (lf 3441003)) (node (lf 55528357437477) (lf 14430134419) (lf 62129856946225) (lf 16107217008)) (node (lf 62125695672361) (lf 1794139) (lf 2089087) (lf 16107044881)))) (node (node (node (node (lf 1597575) (lf 136349643374616) (lf 1597575) (lf 1597575)) (lf 31339772813353) (lf 68725987057693) (lf 141304358969569)) (node (node (lf 1234000593027235859) (lf 126458199326806) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 15235326147) (lf 8302034753247350751392) (lf 3440961)) (node (lf 981886983818403986) (lf 6241787981) (lf 132507057873069) (lf 3391869)) (node (lf 1400875) (lf 1540282755513507910) (lf 9445818463007429755056) (lf 13422362631))) (node (node (node (lf 581639) (lf 17046683688) (lf 581639) (lf 581639)) (lf 16644513944) (lf 16980353181) (lf 3449251)) (node (node (lf 6641530511650192507012) (lf 128657893703776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 56630151028807) (lf 196819964190790) (lf 3342667)) (node (lf 86441664369572614550798358) (lf 7449731143) (lf 62129856897103) (lf 1187845)) (node (lf 1053944579064422562) (lf 53332287348809) (lf 16577781975) (lf 16644104312))) (node (node (node (lf 1679505) (lf 14362001462) (lf 1679505) (lf 1679505)) (lf 4094074925) (lf 123710025195679) (lf 3424531)) (node (node (lf 1253401) (lf 131957099724906) (lf 1253401) (lf 1253401)) (lf 8486466157489772093574) (lf 136904835915977) (lf 3514795)) (node (lf 6509830169) (lf 62128917192777) (lf 140203907735727) (lf 14362386518)) (node (lf 11879702695) (lf 119311441666201) (lf 1121531562716496056) (lf 13422960712))) (node (node (node (lf 1433735) (lf 128655343566906) (lf 1433735) (lf 1433735)) (lf 140200551866543) (lf 9371950412022486253726) (lf 3195179)) (node (lf 7969822190145161560200) (lf 8560262142083443769480) (lf 129207851638955) (lf 3408241)) (node (lf 30239724216359) (lf 14564352149) (lf 13577312605488510795824) (lf 16912523388)) (node (lf 97318457409680) (lf 1558297154291458074) (lf 210015244501054) (lf 16912449553)))) (node (node (node (node (lf 873787397950718084) (lf 442408) (lf 873787397950718084) (lf 873787397950718084)) (lf 3825655833) (lf 139103322218715) (lf 141304224686305)) (node (node (lf 14161240211) (lf 138552827412566) (lf 14161240211) (lf 14161240211)) (lf 15235375299) (lf 9445746396616225063072) (lf 3547567)) (node (lf 4093911069) (lf 15906480331) (lf 139104396091565) (lf 3506557)) (node (lf 10994520702001000833058) (lf 12617996333166656798742) (lf 16510632146) (lf 14630469639))) (node (node (node (lf 1630343) (lf 117659824472116) (lf 1630343) (lf 1630343)) (lf 1414164371881811994) (lf 69825498701915) (lf 3383707)) (node (node (lf 30238650343447) (lf 139653010145376) (lf 30238650343447) (lf 30238650343447)) (lf 98530627489893313900199942) (lf 1612349146650951718) (lf 3473751)) (node (lf 14966595743) (lf 14966989007) (lf 69826438324327) (lf 10201636888)) (node (lf 7315267629) (lf 66526426882073) (lf 141303956299993) (lf 17046757502))) (node (node (node (lf 1417373) (lf 15435874358) (lf 1417373) (lf 1417373)) (lf 95509714816837451367415836) (lf 140202833862863) (lf 3424537)) (node (node (lf 84628054252200188107210772) (lf 136355548954736) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12101460469257547055112) (lf 136355080093896) (lf 3359079)) (node (lf 1008894837821505680) (lf 8855378520966094717072) (lf 140203773485231) (lf 15033475168)) (node (lf 12819226795) (lf 15101272217) (lf 68726792364093) (lf 14630920282))) (node (node (node (lf 1695919) (lf 117661166649416) (lf 1695919) (lf 1695919)) (lf 139650796044446) (lf 53332555800609) (lf 3408183)) (node (lf 50031738740763) (lf 58829979639883) (lf 1062978719843958954) (lf 3506545)) (node (lf 56628540137507) (lf 14832836805) (lf 141303419363565) (lf 1105937)) (node (lf 11363464596172608667668) (lf 121510733439179) (lf 141304358756543) (lf 10200875032))))) (node (node (node (node (node (lf 286739) (lf 117657945423896) (lf 286739) (lf 286739)) (lf 34638307581975) (lf 990912328639266970) (lf 1153061708849987774)) (node (node (lf 401425) (lf 128656283091016) (lf 401425) (lf 401425)) (lf 1441185969646010400) (lf 12986944727638820388896) (lf 3391803)) (node (lf 102814874558611) (lf 129207314784459) (lf 62129722712109) (lf 3424633)) (node (lf 22542605918217) (lf 120960776290452) (lf 141303419347121) (lf 1105960))) (node (node (node (lf 565253) (lf 15033172008) (lf 565253) (lf 565253)) (lf 3825639449) (lf 139103053766813) (lf 3187075)) (node (node (lf 99516071190675) (lf 128657491050586) (lf 99516071190675) (lf 99516071190675)) (lf 13758931139) (lf 15772442787) (lf 3342663)) (node (lf 10805813397) (lf 15906480325) (lf 1135039063399170220) (lf 3441023)) (node (lf 129204227498147) (lf 9076798002144061571270) (lf 1024053) (lf 1106020))) (node (node (node (lf 237585) (lf 128654940913716) (lf 237585) (lf 237585)) (lf 104466155389082) (lf 69825364451415) (lf 3260685)) (node (node (lf 84022336846697872777953286) (lf 16912449636) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 127007486189767) (lf 9076870068535266394310) (lf 3440987)) (node (lf 14966579351) (lf 14966972615) (lf 140203907735787) (lf 442373)) (node (lf 15906250925) (lf 15101272279) (lf 141303956185305) (lf 12080021521))) (node (node (node (lf 385041) (lf 17046683702) (lf 385041) (lf 385041)) (lf 8523341883) (lf 140202699612367) (lf 3359007)) (node (node (lf 101715631349909) (lf 139654889193596) (lf 101715631349909) (lf 101715631349909)) (lf 128107668906183) (lf 1630363545496281162) (lf 3539303)) (node (lf 15235080355) (lf 1728659) (lf 9372026984762097385646) (lf 15704342533)) (node (lf 8781505959783715651750) (lf 136904298930329) (lf 17181941980) (lf 15435874321)))) (node (node (node (node (lf 1597573) (lf 126454038577176) (lf 1597573) (lf 1597573)) (lf 11437260579666835849238) (lf 68725987057755) (lf 141304359002353)) (node (node (lf 1450129) (lf 119861129461846) (lf 1450129) (lf 1450129)) (lf 5033746499) (lf 141302345490649) (lf 3350935)) (node (lf 120409073868947) (lf 1053955576194228418) (lf 62129722662957) (lf 3539321)) (node (lf 10920724715757726105608) (lf 1761367) (lf 8892402629997261095088) (lf 1105974))) (node (node (node (lf 73735) (lf 16107044904) (lf 73735) (lf 73735)) (lf 136901614280857) (lf 139103322218701) (lf 3252619)) (node (node (lf 10537345173) (lf 139652607492186) (lf 10537345173) (lf 10537345173)) (lf 47833655337027) (lf 1603340847750348836) (lf 3490121)) (node (lf 2080595991) (lf 5302214727) (lf 62129856929871) (lf 57349)) (node (lf 129205167022243) (lf 9076798002144061472918) (lf 16712130775) (lf 16107044871))) (node (node (node (lf 9887797121271134814212) (lf 139650057355316) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094124077) (lf 123710025195735) (lf 3244303)) (node (node (lf 711652314142883974) (lf 136354877866086) (lf 711652314142883974) (lf 711652314142883974)) (lf 127008023109831) (lf 9076870068535266164902) (lf 3440993)) (node (lf 6509830175) (lf 62128917192783) (lf 132507192058063) (lf 13422362629)) (node (lf 4228243495) (lf 123709622509769) (lf 1153058410315186392) (lf 12482723857))) (node (node (node (lf 1433745) (lf 123157785346106) (lf 1433745) (lf 1433745)) (lf 8523341855) (lf 8265145767599913156766) (lf 3457321)) (node (lf 7969714099905612644488) (lf 8560262142083443769540) (lf 130307900137643) (lf 3457387)) (node (lf 55528894308389) (lf 14698569923) (lf 1657386792662171728) (lf 16643981317)) (node (lf 7583703085) (lf 52233044189259) (lf 69826438225983) (lf 16107315312)))) (node (node (node (node (lf 1335443) (lf 138548666662936) (lf 1335443) (lf 1335443)) (lf 31339772813337) (lf 12839492372788972978204) (lf 141304358904033)) (node (node (lf 10134659219) (lf 128657222615126) (lf 10134659219) (lf 10134659219)) (lf 13624729795) (lf 9445746397716005191840) (lf 3473729)) (node (lf 981886983952621714) (lf 14027432139) (lf 139104127639757) (lf 3416479)) (node (lf 58827831877675) (lf 12617996333166656798742) (lf 2023651) (lf 13422878792))) (node (node (node (lf 1122439) (lf 12080037940) (lf 1122439) (lf 1122439)) (lf 1531963) (lf 9298167940976811278492) (lf 3482023)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 56630687899719) (lf 196819964190758) (lf 3359063)) (node (lf 10805829787) (lf 7449862223) (lf 62129856897071) (lf 1089553)) (node (lf 1417261) (lf 53332287348761) (lf 2039929) (lf 16912449543))) (node (node (node (lf 1286277) (lf 14630469686) (lf 1286277) (lf 1286277)) (lf 4094074909) (lf 123710025162959) (lf 3227925)) (node (node (lf 48930482233367) (lf 136355146301546) (lf 48930482233367) (lf 48930482233367)) (lf 8486466157489704943750) (lf 136905372803273) (lf 3539297)) (node (lf 88521357631641) (lf 123709085573321) (lf 140203773485287) (lf 14630469637)) (node (lf 12819243183) (lf 136903762043033) (lf 1153058409375531192) (lf 14362001425))) (node (node (node (lf 1695879) (lf 131953878499386) (lf 1695879) (lf 1695879)) (lf 140200551866527) (lf 1843297) (lf 3326251)) (node (lf 1269787) (lf 8560262142083443753096) (lf 1071986469458690250) (lf 3441009)) (node (lf 56628003282983) (lf 14832787653) (lf 1657386792661942320) (lf 17046683653)) (node (lf 131953275027600) (lf 1558296054712582170) (lf 1720444884026638398) (lf 16912621692)))) (node (node (node (node (lf 1089541) (lf 12482723880) (lf 1089541) (lf 1089541)) (lf 8120639543) (lf 14832853197) (lf 141303956250849)) (node (node (lf 945840594210685075) (lf 139652339056726) (lf 945840594210685075) (lf 945840594210685075)) (lf 8338874188302428700867) (lf 15772475619) (lf 3178821)) (node (lf 6241394717) (lf 14027432133) (lf 1135039063399416012) (lf 3539325)) (node (lf 10994736874783114616866) (lf 1540282755446259734) (lf 1024121) (lf 14630838362))) (node (node (node (lf 40134926082057) (lf 119858847760436) (lf 40134926082057) (lf 40134926082057)) (lf 1414164371814563866) (lf 69825498701911) (lf 3227913)) (node (node (lf 47830836387863) (lf 15435874404) (lf 47830836387863) (lf 47830836387863)) (lf 98531217785703672605851654) (lf 131407277777123) (lf 3490135)) (node (lf 10671579287) (lf 16040730831) (lf 69826438324303) (lf 327685)) (node (lf 4094009381) (lf 66526963769417) (lf 141303956299961) (lf 10200743953))) (node (node (node (lf 1679517) (lf 15704342582) (lf 1679517) (lf 1679517)) (lf 1564735) (lf 140202833862815) (lf 3473689)) (node (node (lf 84628054252196339615170568) (lf 138554572243056) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12101460473106039095304) (lf 136355549880520) (lf 3408231)) (node (lf 1008894837821472912) (lf 8855446076609906966672) (lf 140203773452495) (lf 819205)) (node (lf 16040452267) (lf 16711885001) (lf 1711436585126035516) (lf 15033171985))) (node (node (node (lf 927837191354318982) (lf 119860189937736) (lf 927837191354318982) (lf 927837191354318982)) (lf 139650795946142) (lf 12986944728738600517712) (lf 3424567)) (node (lf 50031738707987) (lf 58829979607107) (lf 1071985919098699946) (lf 3539313)) (node (lf 56628540203047) (lf 14832836757) (lf 132507192107185) (lf 1187975)) (node (lf 1507509) (lf 121510733439131) (lf 140204310257855) (lf 98966247473176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 119856968712216) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1396149973103861798) (lf 999919527894007962) (lf 1153061708313116862)) (node (node (lf 663569) (lf 131954818023496) (lf 663569) (lf 663569)) (lf 1441185969377509408) (lf 123710025212113) (lf 3440955)) (node (lf 120409073885339) (lf 129207314800843) (lf 68726792478821) (lf 3449251)) (node (lf 26940786663433) (lf 118761350267028) (lf 141303419314385) (lf 12080021511))) (node (node (node (lf 1122437) (lf 819240) (lf 1122437) (lf 1122437)) (lf 3825541145) (lf 15101305037) (lf 3195139)) (node (node (lf 10268876947) (lf 131956025983066) (lf 10268876947) (lf 10268876947)) (lf 13758963909) (lf 1053968771877191842) (lf 3375433)) (node (lf 14832378013) (lf 15906611405) (lf 1957999) (lf 3473791)) (node (lf 129205167038635) (lf 8191327264458147414166) (lf 827445) (lf 15435874311))) (node (node (node (lf 368657) (lf 131953475846196) (lf 368657) (lf 368657)) (lf 12550750362) (lf 69825364451407) (lf 3326221)) (node (node (lf 87421443301523) (lf 17046683748) (lf 87421443301523) (lf 87421443301523)) (lf 127008023060679) (lf 9076870068535266394278) (lf 3178845)) (node (lf 14966841503) (lf 16040714439) (lf 132507192090831) (lf 1089590)) (node (lf 129754184655018) (lf 14564384969) (lf 141303956185273) (lf 12080783412))) (node (node (node (lf 647185) (lf 109963645616186) (lf 647185) (lf 647185)) (lf 4228309039) (lf 140202699612319) (lf 3522847)) (node (lf 101715094446217) (lf 128107132035269) (lf 1630363545496281130) (lf 3359083)) (node (lf 15235113123) (lf 14698602707) (lf 9372022478413690945710) (lf 15704563818)) (node (lf 7583703087) (lf 136903761928345) (lf 16980476124) (lf 15436226662)))) (node (node (node (node (lf 1204359) (lf 128653061865496) (lf 1204359) (lf 1204359)) (lf 1515577) (lf 53332555816989) (lf 141304359002337)) (node (node (lf 1712273) (lf 123159664394326) (lf 1712273) (lf 1712273)) (lf 13356277955) (lf 141302345490641) (lf 3375425)) (node (lf 837756402579759250) (lf 5436448843) (lf 139104396091627) (lf 3187075)) (node (lf 10920724719606218145800) (lf 52232775721031) (lf 9445818464107209818288) (lf 12482723847))) (node (node (node (lf 188423) (lf 16643981352) (lf 188423) (lf 188423)) (lf 12416614552) (lf 139103322218653) (lf 3326211)) (node (node (lf 12147957909) (lf 15033204832) (lf 12147957909) (lf 12147957909)) (lf 56629748359235) (lf 1892455) (lf 3539273)) (node (lf 4228112407) (lf 6375989323) (lf 62129856929839) (lf 1105925)) (node (lf 837765199746654370) (lf 9076798001593970114710) (lf 17114783975) (lf 16107233392))) (node (node (node (lf 1286289) (lf 12482723894) (lf 1286289) (lf 1286289)) (lf 4094124061) (lf 123710025195727) (lf 3260687)) (node (node (lf 963857191877664902) (lf 138553901154406) (lf 963857191877664902) (lf 963857191877664902)) (lf 7896134315035445444742) (lf 9076870067985174806694) (lf 3473761)) (node (lf 53328528777241) (lf 53331750395977) (lf 132507192058031) (lf 13422862408)) (node (lf 7449600047) (lf 136904298930391) (lf 1153058410315186360) (lf 12483436602))) (node (node (node (lf 1695889) (lf 12483067962) (lf 1695889) (lf 1695889)) (lf 69823216705591) (lf 9371954918371161129118) (lf 3506473)) (node (lf 7969822186296669536392) (lf 7969930299079227113608) (lf 131407411962027) (lf 3285391)) (node (lf 1368103) (lf 14698569875) (lf 1657386792662171696) (lf 16644087928)) (node (lf 7583703081) (lf 52232909840411) (lf 210015244632158) (lf 16643981329)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 66524279136309) (lf 15101305051) (lf 141304224751857)) (node (node (lf 10403094675) (lf 131955757547606) (lf 10403094675) (lf 10403094675)) (lf 14161600707) (lf 9445746397716005126304) (lf 3506497)) (node (lf 1286173) (lf 13758980293) (lf 139104127639725) (lf 3441021)) (node (lf 58827831894059) (lf 1540282755513507862) (lf 2023635) (lf 14362001415))) (node (node (node (lf 1237127) (lf 102266661453876) (lf 1237127) (lf 1237127)) (lf 34638710399019) (lf 1826911) (lf 3514795)) (node (node (lf 30238247673875) (lf 136354475212896) (lf 30238247673875) (lf 30238247673875)) (lf 56630687883331) (lf 196819494158374) (lf 3408215)) (node (lf 10805829783) (lf 14027448523) (lf 69826572574799) (lf 1187973)) (node (lf 3020251173) (lf 66526426882121) (lf 206716306915384) (lf 16912539772))) (node (node (node (lf 1417349) (lf 15033172022) (lf 1417349) (lf 1417349)) (lf 8389107765) (lf 140202833862871) (lf 3277079)) (node (node (lf 48932092846103) (lf 138554169589866) (lf 48932092846103) (lf 48932092846103)) (lf 1646665) (lf 136355549880550) (lf 3391845)) (node (lf 123705863954585) (lf 132506252353737) (lf 131407411994831) (lf 14630821978)) (node (lf 16040468655) (lf 15101272265) (lf 2072701) (lf 14362484822))) (node (node (node (lf 1433759) (lf 138550948364346) (lf 1433759) (lf 1433759)) (lf 105015844126878) (lf 53332690051161) (lf 3391797)) (node (lf 32437673631771) (lf 1663051) (lf 1071986469458690218) (lf 3457393)) (node (lf 56628540153895) (lf 14832787605) (lf 1657386792527724592) (lf 17046741118)) (node (lf 1482805) (lf 122610379350219) (lf 141304358953199) (lf 17046683665)))) (node (node (node (node (lf 73733) (lf 13422362664) (lf 73733) (lf 73733)) (lf 31339772715033) (lf 16980353243) (lf 1157564759124345056)) (node (node (lf 1220629) (lf 123159932829786) (lf 1220629) (lf 1220629)) (lf 1613893) (lf 15504007363) (lf 3342661)) (node (lf 4093878293) (lf 14832771277) (lf 1135039063399415980) (lf 3359103)) (node (lf 102816082665643) (lf 122610110881991) (lf 991333) (lf 15033171975))) (node (node (node (lf 79791760605864921497911300) (lf 123157382692916) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 105015911211163) (lf 53332690001951) (lf 3178765)) (node (node (lf 47832447000599) (lf 15704342628) (lf 47832447000599) (lf 47832447000599)) (lf 98531217821735768159698950) (lf 128108608643271) (lf 3539287)) (node (lf 12819095707) (lf 13893198023) (lf 69826438324271) (lf 1089576)) (node (lf 7315365933) (lf 53332287234073) (lf 136905775456473) (lf 10201735192))) (node (node (node (lf 1679533) (lf 16107044918) (lf 1679533) (lf 1679533)) (lf 4228341815) (lf 122610245099727) (lf 3490073)) (node (node (lf 84628054252200188107210760) (lf 139654083887216) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12101460473106039078920) (lf 1925227) (lf 3424615)) (node (lf 2885984291) (lf 1761491) (lf 140203773452463) (lf 1089636)) (node (lf 12819226791) (lf 14564270233) (lf 141304224653533) (lf 15033573472))) (node (node (node (lf 1187857) (lf 123158724870216) (lf 1187857) (lf 1187857)) (lf 4228325409) (lf 12986944728738600517664) (lf 3473719)) (node (lf 10404224882845128286226) (lf 12175256455500821782594) (lf 1941613) (lf 3252619)) (node (lf 127005338427555) (lf 14564237461) (lf 141303419363561) (lf 10200743943)) (node (lf 12349513876) (lf 999920078253867210) (lf 140203773386943) (lf 10200989720))))) (node (node (node (node (node (lf 1204357) (lf 123155503644696) (lf 1204357) (lf 1204357)) (lf 1396149973103861782) (lf 1810525) (lf 1148553160883421374)) (node (node (lf 1187977) (lf 138551887888456) (lf 1187977) (lf 1187977)) (lf 1441184869865881632) (lf 141302345490653) (lf 3522875)) (node (lf 120407194820755) (lf 129207314768067) (lf 68727060930661) (lf 3473785)) (node (lf 10920724719606218145828) (lf 120960373522580) (lf 9445818464107210014928) (lf 12080701492))) (node (node (node (lf 1220741) (lf 15435874344) (lf 1220741) (lf 1220741)) (lf 8120639529) (lf 16980386013) (lf 3219847)) (node (node (lf 10537312403) (lf 136354072559706) (lf 10537312403) (lf 10537312403)) (lf 918844288368394372) (lf 7315693605) (lf 3424585)) (node (lf 14832345237) (lf 1695823) (lf 62129856929895) (lf 3506559)) (node (lf 102816082649251) (lf 9076798002144061571222) (lf 17114800375) (lf 15436144742))) (node (node (node (lf 630801) (lf 136351522422836) (lf 630801) (lf 630801)) (lf 104466155389082) (lf 69825364451359) (lf 3162383)) (node (node (lf 118207768879251) (lf 128658296356966) (lf 118207768879251) (lf 118207768879251)) (lf 127007486173379) (lf 8781695141208057757862) (lf 3375457)) (node (lf 1318945) (lf 16040845519) (lf 132507192090799) (lf 12482723845)) (node (lf 1433647) (lf 16711885015) (lf 141303956054201) (lf 442385))) (node (node (node (lf 9961593105864873607174) (lf 117660227125306) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228309023) (lf 140202699579599) (lf 3375401)) (node (lf 101715631349897) (lf 128107668906181) (lf 131407546245291) (lf 3391851)) (node (lf 124256223805603) (lf 14430134467) (lf 1974385) (lf 16107044869)) (node (lf 3288703017) (lf 9150593986187843141784) (lf 140754468831452) (lf 15704662122)))) (node (node (node (node (lf 1335431) (lf 131951596797976) (lf 1335431) (lf 1335431)) (lf 3825655861) (lf 68725987057741) (lf 141304358969585)) (node (node (lf 1812127763) (lf 14362116182) (lf 1812127763) (lf 1812127763)) (lf 13624713411) (lf 9445746397716005191888) (lf 3408193)) (node (lf 981871590655615122) (lf 7315497035) (lf 132507057873101) (lf 3219847)) (node (lf 10920724719606218129416) (lf 48934106488855) (lf 9445818464106941382832) (lf 12483354682))) (node (node (node (lf 319495) (lf 16912449576) (lf 319495) (lf 319495)) (lf 16644513972) (lf 16980353229) (lf 3350935)) (node (node (lf 12147990677) (lf 126458870415456) (lf 12147990677) (lf 12147990677)) (lf 47834058006599) (lf 61029808136231) (lf 3195211)) (node (lf 6375858207) (lf 6375989319) (lf 69826572574823) (lf 139269)) (node (lf 1053937981860438178) (lf 1777753) (lf 17114783959) (lf 16643981319))) (node (node (node (lf 1417361) (lf 13422362678) (lf 1417361) (lf 1417361)) (lf 8389107771) (lf 140202833862875) (lf 3326223)) (node (node (lf 963857191810515078) (lf 139653412798566) (lf 963857191810515078) (lf 963857191810515078)) (lf 8486430125394151096454) (lf 136905372803303) (lf 3490145)) (node (lf 6509830173) (lf 62128917192781) (lf 140203907735759) (lf 14362001413)) (node (lf 11879702699) (lf 136903762043081) (lf 1153058410315055288) (lf 13422362641))) (node (node (node (lf 1302663) (lf 126456320278586) (lf 1302663) (lf 1302663)) (lf 69823216672799) (lf 9371954918370892693662) (lf 3522857)) (node (lf 7969822190145161576584) (lf 8560262138234951729288) (lf 131407411765419) (lf 3375473)) (node (lf 30239321546787) (lf 14832836819) (lf 13577312605488510795824) (lf 16912449541)) (node (lf 132503030849709) (lf 1558297154291458122) (lf 210015244632126) (lf 16644186232)))) (node (node (node (node (lf 1597603) (lf 12080021544) (lf 1597603) (lf 1597603)) (lf 3825655849) (lf 123709890977997) (lf 141304224751841)) (node (node (lf 10403111059) (lf 136353804124246) (lf 10403111059) (lf 10403111059)) (lf 15235342531) (lf 9445746397715736690848) (lf 3522881)) (node (lf 4093878299) (lf 14832738507) (lf 139104396091597) (lf 3473789)) (node (lf 58827831861283) (lf 1540279456911376406) (lf 1859795) (lf 14362402902))) (node (node (node (lf 1368199) (lf 109963242962996) (lf 1368199) (lf 1368199)) (lf 1414164371881812010) (lf 53332690034775) (lf 3547567)) (node (node (lf 47830433718291) (lf 138553498501216) (lf 47830433718291) (lf 47830433718291)) (lf 56630687948871) (lf 1612349146650951718) (lf 3424599)) (node (lf 12819112095) (lf 14027448519) (lf 69826572574767) (lf 10200743941)) (node (lf 4094042157) (lf 48934106505241) (lf 141303956300009) (lf 17046683655))) (node (node (node (lf 1679493) (lf 819254) (lf 1679493) (lf 1679493)) (lf 8389107757) (lf 123710025162911) (lf 3375385)) (node (node (lf 84626873552489231146975240) (lf 139653681234026) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12101460473106039095364) (lf 131957033582792) (lf 3424613)) (node (lf 725166411895472272) (lf 8265082710607389065360) (lf 140203773485263) (lf 15033171973)) (node (lf 11745452199) (lf 16711950553) (lf 8389500989) (lf 14630469649))) (node (node (node (lf 1695903) (lf 139650460008506) (lf 1695903) (lf 1695903)) (lf 139650796044462) (lf 53332690051105) (lf 3359031)) (node (lf 50031738724379) (lf 58829979623499) (lf 1071986469458493610) (lf 3482023)) (node (lf 56628003266595) (lf 14161584277) (lf 132507192107241) (lf 1187847)) (node (lf 33538661720085) (lf 122610379350171) (lf 141304358887647) (lf 17046839422)))) (node (node (node (node (lf 172037) (lf 14362001448) (lf 172037) (lf 172037)) (lf 66524279136281) (lf 14832853149) (lf 1157564758855909600)) (node (node (lf 10182836931262867980292) (lf 14630551642) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 11953940561512599404548) (lf 15504007331) (lf 3211591)) (node (lf 10537361557) (lf 15906513101) (lf 1080994218401956012) (lf 3383707)) (node (lf 129204361732267) (lf 122609976631495) (lf 991285) (lf 15033491552))) (node (node (node (lf 684626317392527492) (lf 12080414772) (lf 684626317392527492) (lf 684626317392527492)) (lf 12752216234) (lf 69825498701903) (lf 3195149)) (node (node (lf 47832446984211) (lf 16107044964) (lf 47832446984211) (lf 47832446984211)) (lf 113812943986883) (lf 131407277777095) (lf 3359067)) (node (lf 14966579355) (lf 14966972619) (lf 69826438291535) (lf 12080021509)) (node (lf 11879686315) (lf 66526963769369) (lf 136905775456441) (lf 327697))) (node (node (node (lf 918828892453732484) (lf 16643981366) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228341807) (lf 140202699612375) (lf 3522841)) (node (node (lf 84628054252200188107194376) (lf 138555109113976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 128106595147973) (lf 59930564976683) (lf 3457383)) (node (lf 2886000675) (lf 1794259) (lf 8855513644349823500462) (lf 15435874309)) (node (lf 16040452263) (lf 16711884953) (lf 140754468831452) (lf 819217))) (node (node (node (lf 139273) (lf 13422592072) (lf 139273) (lf 139273)) (lf 4228259873) (lf 12986944728738600452128) (lf 3506487)) (node (lf 10404368998033204142098) (lf 12175328513094859710530) (lf 62129722712165) (lf 3375481)) (node (lf 95668720124038) (lf 14832672917) (lf 132507192074449) (lf 10201653272)) (node (lf 12349513876) (lf 999920078253867162) (lf 1153061708850118878) (lf 102264782405656))))))
set_option maxRecDepth 524288 in
private def p1995314 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fca4e0c9c1139316843f949ad935a0e524e0c9c106f6178a4e3c4190bc527160a884b8938718e438e874b0f912706028804f0b3a1fbc30a851f06f617924dfc30b0809255e1318956929316bc4a446978e520a0c31bc6370d2d26f629c84b0937714a44dcc43b0bd926de04e8200936b0d442b549b386a215d24d8c539096526be2ce87ee935b02f43e449ab84ba081a484c407121126a627e85e4934f05d425a49a58cee1c7c32b494b92961962312c70f0c4918fe31f806691ef0acc1a8856b0dde1c7c47b49a38296099c14249a184920a0a4cfc37b040118f631e804a931b12c43f24623886a10e41fe87d88c43188c310498985660e4247dc193032e0fc41f780f701f60bec17b88fa930f0d7c1ff49858bc61784218851692f3005c16484c3099215340bf4975878e226a210c423084125ce16184c292db0974141496786fe0bca354c6f70d512566056820092a309b44cc47638ec614143ad494787be173a49fc22b0b9d24de1ef85ca923708ac2e64757841a173a337c76b0cde1cfc2d2875a8ea7150c492474f88761d2e13485f08e6325041c8472f8e0a1ada395c71f0d651b561ef85d08d4307b40c7466f800224d439b466b828e03ba334c4270bc5193e15984b084cb10742f2400180020992319c37f040118be10182848c57019c317864e8003251c00044b986a212020c4c15101bd000600082190e8500063a783c709721d3c00080b30b56007c00e835d12620ea421a86690c66196c06f81510eae25443b981890c5519a62d5835d07520aa4011801d0cd61aa416c874b126e25e43a1462b855218aa318c28d059d18ae011801d0c6218ac3a546318b9613443af873b0e8605d44c244b98e9e16ac00080b3003e007425c87730c2218243ab876f02a2037c32c86310d9624c421a845f08fa102c3a944b9831212e229fc53f0bd912e6000801f003a12e43b986110c1e1d5c3b3815101be1964318869112da0a1225cc74f0b56000405984b9126118ae2f8871d0c721a9416c44b9886a007c00e85f10e3a18e432b80df02a21d5c30b876f0b421d6a000c947000209964b9876a831309a43a140d58c6e19ba000c0010e85034e382866880031d3c2d580b30e621cb400080d304b6080c13487730daa180c300875f08aa11a4233875700f60ef42a8874b0ece24ec154818881a7035406980b304ca1dcc4ba898c84cb03541d780b312b22622000c0b90e9e16ac06a80d301661cbc000872b127e080c13482650ee612e436a86110c1e019c3af87570ece192c1de862b0d420ae40c4c73b004200740f68189123612d249fc5ab127e1dcc36a860f0ebe1d9c39d8021003a05d44b3493f8b56008400e873b130e1d7c49f87570c361d9c0f682850d2218c4334818e930f16ac39d8175130d267621f85f28c1b19dc31c86670315145e28b860c933714bc2584999887617c24cbc467132b156c2ff4993858a130a4c8c5ed131f2534363497f83ba01ea4bbc6310d9525a626785ca926f008400e89688ceb1c4c33a46d5875e0d744a883a90eae0b144bf465d8e261b52306c51900bd14c6368865c897325dc3b585af0c1a183c308876f0ece1d5c1de834b0e9624ec49882a9058a10d422f875f0ea614c4205847f097224dc36349858b96134c26889850ece1d7c29785ee931b25dc3b585af075e008400e89510b961d5c1de874b09a61d9c39d8967831607b433589670509262e26985ca931316ac4c3c931086a17c44c2c021003a1c7431c866712d124fe1de893e93070a941c049818cee1c7c34649758b5625d24bfc3bd0e9525d64bc874b077a25d24bcc16d12f125f6318870292f70d741d3496f8e061c1434849598b56172c4ac866712dd25e649c875f02ea1cea4bbc5af077e25d2306c60d0c121d5c1df876a866717c419985ee92eb25443ab49738b3a1d6a4b8c5ab12611986387866092df1cec010801d02ea063c3af81ed099e1d9a4b6c1ed0e7525ae31c871d0be125a60c5873a92cf18cc34949658c6619aa4b1c4270c1a178a4b0c5af12a1257e2a486008e231c4c388495d878e17424adc3c70b9d246648c871c92b318e438e8931086a17c24abc4390be1255621a83a692a71494262495188aa0d741e183a6929f0d7c20a83fe929b1c7c38e494b8e0a1bca4a4c45f0759251e05e8742928b0aa449d49438cda1aae31a86aa92831adc3828722927b16c449e493f8e9624f6162893b86ba0f141d449398b620b1426883cf0992165c1d449378e3e1b6249ac0ad045607f2499c5a70c220f8c2e7493186ba0f1c1d34927868a249a497c1ab09f524b627f84e4925716a42cc49298a0a138a372c71f0dc9249e0f0807a924b169c30785fe9247127c00c49218a4e22ba48fc1db047d24760c3891b8db2246638f8666922f030405f8178922b19f4489c6f70dbd05e60bc817b11df23bc00249118b5e09cc2348606921f09040a283fe921b02f4103490b82ea0812484c29d070d241e217805e920b16b4481c49b0b311086210805e920307740b346498c12178a31fc6490c4f012c313863e91ff149c25946218c42001247ec4a10946006247dc00500961884386863c91f31c7c33b48f78db212c247ac5150a26017a479c26d0bdd23c616283a291df019c312870f0c9123b6324806691d70a4414784f291d302a410048e7815a0e12472c0ad03fd) (q (ReplayFast.packedGroup 6 0x1c92353c7050d4d1c0e1e2870291cb02a40fe46818d321a023e8c3650b311f362d885988eef1074026c7e1009a26ba381c5b113b11ade48986b8897f023404585250a72163428687e6809b283c0268639097e1adc3fb85a70b9617fc38185770bc11c0e2d385ff0eee149450087e50fd61f0438187050de6274a3bbc04f00a2154c28f85e08d9f195434946b7941e109c3ee87d9087212fc02686b70fd61b3c38e87770fc91c762d489688d9f023404585250b1a27d428687e50a721f9a35bc7d90872178427e87cd0d6e1f9429785f101871c9437b86f5018615b235bc5a90b9613443e887c103da26cc4e186ee897f283c21387dd0fc201343ec86390e6a01442ee86090c2a1fdc3f584390d6e1f541ae85ab12621f3425f83a305521b3c3f289f305920a9c50283848d9f266c4f085f08d6f239450784270fba1f6430487f7087218543f5804d011a022404384070d9e285c391871d0e0a1c7c35b868d0f9a27a43e889f905520e6c1c880b307661ef407780eb0b8a259a4fcc08d0112021c17682f106fe1f040f682850b8a03c44fc49e9876227a2367c6cf0da21c9c50bc7cd1331281e4f085ec91cb08343e0822504421ef447287c4897f0d742d587cd0746174415487d9087201b402885f10e461c9438286f70dba1bd44cd87e513e60b2425f84bd0fa20c2427987c10fce07b427f89b293db281c3e249d58b62240a1e0c3c10b691f3613487c88eef17b439187050e071b744f687c88e0307b4359c7250ae6195637b86f48c9b16bc1d1464b8b5e0fee1ae859884fb0d741d1421584c617ba03ec5af0bfd0136026807d07ae1fba0e6c0bd0432275c134812d93ba081a074c64b00cd01f603e804c818707b43e0407d8b36109c3f9404d875e1f6431c8089010e013402884070fba10cc1bd83fb042a03a41e483dd07be08343ea87d10fde10dc03e87f70b6a1c0c37f87050e3e1b2c35989d507221fac159860b0f9a1f942d685fe80fb0f7c3f783c90faa034413e8407075e10dc4d68999025a17b40e6877700fa16d438086ff0e261c7c36086b307de0fc41c8832b011e019c32686ed0caa1d2c06149ad8e461c1438185b4842b1f741fd8407042a1fbc1e387d5086e0f1c3ea83af142e1f223e6c5250a921f9436fc2b307221ae41f3c6f70dbe12c210ac7bd0fba0ebc20383e70fd61f3410a83c50faa10dc4c6ca1b0e0a28723e6c3af0e0626b438287d50d960f143e8835102a2120a1f3c7cd0fee1ef41b787dd075e18e430583e70e0e1bdc36f89ad0faa16bc1d685ff055214942a4898c935b1bfc38f86b3086e26b21f3c7bd075e286210ac5b3075e0f9c10a85b48f9b101c3e64a1d8d9627ba3e6c7dd0f7a0ebc50d87050d961f3250dc703143308a42da47cd887227ba1fdc0b307f61fdc3e6827d88720ebc20383c907be1f543f783950d661aec38f86d10d8e1bfc393847d133209f42da47cd80d21dec50c80cc87f70fec3e68a1b078e27f64fe87ee92ef25dc2da4215842a1f2250dc7d5086e02cc1d780690ef61f2406683df072a1fbc35d86d10cfe097410d820687f718e4034877b14360fec30185af019e025c1204a1b81660ebc034877b04b61f2450c87d5019a10dc1ef83950fde1aec10d86d10cfe081a50cc3c70fde08042cf87c494231b4436749d986ba23c2278c10b080a13c412245f5802a042c4df43fb8c72014402685f50c12183c2d386110c0e10cc1fd824093970d7c2cc44ed847e13b42cc45f58fde17d43058a1091fb0aa44d345f58fde23f42c985f5047e09044ec859b13952766036806b00d20144027804d021e004c00a81af061213cc2ee8a1091fb18e40358069009e0134303823f04820fec08789d9002628642cc43fb87f6042c2cc806d00d61dec39a892311fa157a50cc4ed035d281e044808704560f7c5034a1787be0f5c3de87dd142b05444eb8a1308f918e631c8a0e94271cac36346398c7201b4034841d084e11aa4adc5ab12b528462cd87f2940b01a43bd80e10126032a31cc639140a283e3f985a10fc128362b58a0b8e3a282638f86ee843f158c27942158112021c1068215043e1f143de83c9140f02b40784a0580da01a420e842708d9280e29384b093ff128c2cc49d586a20eec23d467781a208b231cc9d50fd60134028845508be10cc3ee85af080e27f43f78609078e173c10687e10b4a1f1449f87c10f7a1f240a881ed0c721f944f987d106a20ef42f0848309fa18d631a86ce8c7307b40ba86770c72199c34686ef030e0a14253825b13fe15b2500c4fd0bc119de33b86d9040a12cc12d89ff8a4a18024fec59d0fc127ee11881fe93ab1f844ea89ae845f08bc056823093f305443de49d5809a014422a845f0866182c4ea835d078e16bc2e584cf0fc2134c034877b13f20ea42d287c5127e032c252c4a50b3127e6036877b059e0a5c2cc49f787a624fa4fac08d01161854267858e93e7023404389f1858a13441e782f093df054423e49ed8f8227ae0ba84b293d30d4423d49e784d21d2c4f2c20513c71c8c33dc7050cf5278639189df8e0a1b7231ac9b30c6a1be24eec6bb0da219fa252c013002a1292491c77b0e6a1274491497792ee1c0a4edc1ed03192766034804d0132043a4ebc0bd07292756046808b0a8614342c649d383da15b24e8c5290bd9273e1b6810c939b10742f149cb883a) (ReplayFast.packedGroup 6 0x27450d4ac9878e0f7c4014001803e007400080da958f0b743e74ac5811e0e5229fc4490e6214fa561c5a909992b06422852f10812afe421852910892af620385e2957722cc29488b092ab19e439082070be202cc4aa43d187a20b141d44ab980fe020c0c74ab7879e29ea55ac8bf0a5222f2559c4a3034613d2558c0bd0ff12abe008800d006d2ab601d82dc955714241a7856a95530cfc50c465f8cbe1ca2553c52f11e52a96354865a954710d40598970857b0a2415e4aa1878e16ac2e54a9f8fc61e9431f4a9d82a2037254dc52713a50d36204834d08f52a660f68280952f07b43ae470186a21c0254ac17513612a4e468835111051a1634286c311f608da548ca1313d12a3e4a085ec951b18dc3944a8b83da08841404a8984da081a543c34505992a1644481ed13652a0e26785cc94f716a453d4a8191ea178253fc35105b529f612e886294f713442e54a79810a02042404a7787ca173a3ecc8ad111e10dc44f47558fb20044006800f0d311a8e0f687548cc7198c37288fb09c90aee018832b0576001600286a294eb20ec21b883894e719844764a7194e229cc44e8443111929ce21c843b111529c645c889b086e22aa0cfc19f09ed29be19c834305e129b61a7834b0c7d29ae05e839894d3216c282885694cf04fc0874a6583b6077c0b34a6382fa1332530c50f09e5297e03c833f09f61d840d64a5d807200d41d44a5b8286033252cc3b713ad295e0a8847e949f293c52ac2630be1294e46b85051189294609f810c938327043f04a4f8e9621323cbc79711a2141445f497984da17c24b6c35100760b6a490c831119e269c43147b9868e158c3dac07508dd1ec6039806f08dd1eb61b084a10b311ea615082ec8f4f050c06747a3893a130a043c9211161010604380408f3f1e6c40c82190ff11e6e11282170ff91e5e280850711791e4e45683bf10111e3e456840b113d1e2e1c28127070118e61b1859887eb18e420d83f48f0f1a64205871e8eff0a3c151877e8f0700e401b84cc8eff13cc3b085228ef70834115880f10ba05444b643f587ea107c3b0805e8ef30d7c183830307ea0a9c1c0477187b61da626885d08ecb097410b828085370c1c14d476189e6070427d475d82a20894143475584ba085c0ba82050e9b2604140474988fe1bd42ba473d893a25e200cc76900311cd63a887828e671d143bf472d8ee21dea38fc7590ef11c4e3b6872c8e1f1dd438f47058eca1c4a37ec74d0e1d1bb63a087048da31ce437e46c18ec21bb235fc75d0da11aee39e86c08d5f1d2435f46998eaa1aea345c7350d5d01ee399869880670094019401b80361a2a020c025008100fe012803e807b01fc015803c8023004403d400f801e01ea006c00d00f500663d680188f071e5c00c477f8f1600623bdc7b500311de63cf80188e5b1ec400c471f8f720062389c7a900311c3e3c980188e0b1e1c00c46fd8efe0062376c7a700311b463d180188d831e0c00c46bf8f1e006235dc79b00311abe3bd80188d331de400c407180e20062037c06f003100e601c8018806f00dc00c403380660062345c72d003101ce0398018806b00d400c404b8d16012a002c68b000919ce34586728c5b1bb431646298dfa18a2329c6fd0ca518ee37e863a8d0f1c3c35746718e1e19c2048c70501211a0e38986c08ccb1c4c34146438e3e190a331c71f0d7d04c634c81308cbf1a6434346518d32197a322c6d10d7504c633281308c87198c09840918ca20242025c64500951906320804a8c5b190c02540058c5a0012314c629000924be251892e92f300444bc4917805a245a0bcc02f02f117d61b685f4949b149c327495f8b5a257a04fc01f013d0ae601882b8857b00c415e42bb80620aea050c01f014100f600e803c84f316ac13c4a25811a2892318c0390c610b4e01c82d2859b00e416642d180720b42167c039059d0106019804086af02341ab435b811a0d6a1acc08d06b102c601380b083e3022c0f841f3811607ca0abc08902ad056e044815a807f00cc01f49278072249a065c0350195033601a80cc830300dc0c0417f806e05fa067c035019d05660448158854f00a41534a19862a2862525c15104460a0a37bca0b0bdd1bae37b86ea932716c44c94a4989d6100a373c7130dcd291e2d38600948b04fc120450f8a1e144402f4647834a08fa033c64700cd290e0e081ae948316bc22a8602853f0b6c16e8289053d28fe22085f0947b0d4450689b88deb1bd437b86cc8c4b18940024a3b86920aa41784a39941615b251bc40708f928d629c85ec946706ac11f43a58b2a0e92504c65701b91c46154834905d91b662b5851d94121b6228dc7110de1129628d805d0a39026604c84a4946314bc2594a2f84da08e2498c05b00b2147a096c0bd025a28b213cc141028a24c213bc27900ea09da516c0bd076e0e5a1f3c3e70bdd28ae25b86dd8dba1c1439185ee920f10c4483442b885610b402f4a2986a2149c280856a944f093c4384a25863e0d5a511c21714430974102497f806e25fa50fc551143b09c4300498b8b560f3c4c54a1b86ba0f1c1c1470d82820eb2323c70d0c8d2866147830a942f18244ec4a058b4e183c2e549f983da15d24f9c5b70b3127662d385fe938706ac122499b8aa617fa4b4c5a913951b5e38286d692cf013420e8a0e8cb31c1432c43e787ce))) (q (ReplayFast.packedGroup 6 0x248a027c0510b2e259c1c08291054e134c5c2860f0c2a0e0c046808b00d6013c03687f30d16128c29085650b151fce3f9806b00d201b405486238b461f12044c5970b260234044806b00d201b4028843516fe12443ea87dd07460e9c21c8623052e1d5418583ff0946025c34546238b2e188a5c4c10b08052e163f08b8513912e1e14882a6970b259c2f14b8385222d7a5c0c16f1685132e2c984ca96ff02340448435087612443ee4b7d815a0e0a067c0f101de02940674b7b85e22cdc17947418b5a1d025bcc4ff09c52be64758af896ef213443b8a9510e10b7612e876505ba08da480c4a3120208fa5bac22b007d1b7e1db86de96e70d741e38380885b178c21685170bc10f561aa83d5091d2dc63e4800f001a00443994a2190ea28844304023804600842554b6f815202bc0874b4586be2d144c34b6d8f7a003c008800d0da12dae107820496770bcc59d82ee96d3149c4214b67912a2a2c4334b6596c208141038175017a202a5b1c817108220cc42286a310692d864858890964307ac31f4007800e2c82540c00715012abe0038aae80e3001c03847b1800e1ec2530c00714c10fd600383f480df001c0374035800e00d2039c00700e500de003803694bb001c52e4039800e00e23c1c0070f05241e00389068857001c215450f800e143a4c2c0071309145e00385168843001c210405f800e017a47ac00711e9090e090824296bf0c8c1534b5b888617b25abc3dd01612c7e18a83088eeb001c3ba49a18242043a3d3c49b0b5a13323bac5250a5e1e0c360476d815e08023acc0bd01b11d4626983e10b951d161f08a7a8e83154c3004739859e0eb2098c0f904c204c20c3c1e702d2061a389c44307291a661eb86110b9d15f622185f0835f10dc1ca413987fa0d1c27940578aae118c30340538c0e15f430140298c1e1c72013c6150e39001e0038741004e0802004c61b0e39001e3a280070eea09a4029805700521ca431b800880531d140148751000e1dd434c874f0eb1015e01487510d321d6400387750e8a19ec02ac7230e9d014e02a87390b3e0f7c3b6402583da002e1a8857280131d1434c80550e72083c0298027004a081c05980eb028e056409b81330e25001e02a873900160024003805707be06ba02bc007001600240d780290d32015439c8053004e009400385a700ae182409c80eb019e1e9c0a086028e271d140058009000e26843894ad187922b42014c0550e720f240144b0583c209ea533c1a904e2091a224c2550501099e10782670182081a157c449055e0e424d0c20f04ba268251bc5290bdd1c4e12086ae8d33015439c800b0012001c5828b1e89cf04d40674055801600240038055035f167c3894055800e00240058b1f0016002400380550e6a0f1c014405596ae1d640a88745041e0154029800b0012001c1c583b3017a2d6c34c8437039a0e543ba86bd0e5e169c30486810d96081c12d825d0c061804357834714ce11ac1238075035e139c51b85de96af2d5c003800900162c7e2d1872c805300a40138ad080af014c014802700ae0e1458f835f08652d760bf84cc84df09bc05c820696b700a40138b59883a1a261af83868c5b18b43444b0587b22c125abc3d716092d56340820896a703041ca499d8a6a267208cc28502320a025a8c44f0c052d3e21b89e8968709a4102413982722d0c0ac4b4d898613242a6817e892b12542e18490969707b43b24b4982ea1aea5a3c50700312d1619f8402968704dc3014139827205625a0c43b149d2c061e18b00872f0e5c59fc6b7096928b60ba80bd056600ec51686b90d7a25943288681031a037413f820a967b134c1794b3b852a0cdc16948ef856a0adc4774b3986aa0bc259bc28d05a52cd62d288c4966702f440a4b31849e1a8a0ccc1c902be0662597c241048a076452141cb840e072c1338066965b0d7c587841515ba0ffc3bc8402965704e40ab4b298fba003c006871e825f00c4313812e964f0f0c1c04b258a3a15b2591c13b01950cbe24e849f0e0904be197812f11d9072e10381cb04112c86007801100692c7e013802907112c761d483430c612b1e042807f158d2c6e221888e836b024c058419b884e1054454415d82ba06d40cd4b1981ba2c5e32886bc962b141c2ba4b1385be2c4614682a6961f0d7c20a8382954b2a945564a9984422a62586c9df0c9d2c2e102885c961302140418572960f2ae40b587de960b009c014842707112c0e2138b0186ba0e0a54cc26315322a342f84a9984922a6257fc5a9099e174256bc22515ad0af61de82bc83d307a42ba4afd844a05441424afb851e2be618a82a695ef2b741c34af58b52240a31dc63b0c812bce31b86d285570aac1c84af186ba0f141c04aef86be10741c14aed86a22072575c35d06be29c2536c08514d92ba62d488588ed30f943b448f1879e23c2335c0b30cd51dc62d4877095cf098c545c24915150526240834d029218fa56fcadf07f92b8e2068ae295cb098c525c2491495046e1d8835113d2046c2404ae381ee0fc2570cadd08052b7e09f840295bb047c04a80b095b708e416ec6650d1d0af601d82db057a0b7256cc249047129fe018802b14fe1e4256bc26315a90c4e189835695ab093c569c15105051f163e2800d0022003c3764ad186ba0e1207fc12b011e03fa567c00f0d752b3600787129597) (q (ReplayFast.packedGroup 6 0x2b45684ba5974a0a12606c4db098d302e24f849d0e6530260558128980f20bc40988db12da22da602c3850f1602c2601c48b090e0e02161c55b058530061ac849897ff074c2c64bfd801a004438741c38b1e161c0e181f097f70044006800f0e6925be1268a6c877f0efc4b78bee9787127c24e803493230f645e1838292df25bc2da43ab932211fa1d2c3a507552fe60f984a503892fde1af898707fa0414181805e87cb246c49f83e509ad2fd62d583c704f92cae24c8b2b091d281e1ed84d314090dbe131836e936314e450389b086df0d741b78bed91322d9e2d0888e86df0d742f4835f17d2225c1b78b6706e20f5c564888d14e217c4394863715ca07f441c4b6786de0d742f4835f04662fa444b85950b9e185430b8a710be21ca431b8bed10722d9c40f4bed86ba2fa444b835f11162fb45f9c93510052fb62ca85cf0c2e22345f6885097df07b457e4bed84322fbc40f436f86ba2fa444b835f111608345f688390456200c428881f06de2fbc4468bf18c2e19a25f7cb210e461ca433d863716c22bf401381ed11290dbe1ae8be9112e0dbc2e385e297db0d742d2888e950f131454384c897d715743004be986ba16162ce888e892716142494be7848a04f40874be593f2207a5f1c2f70c7d2f863058984885b07ec1178200837b1864216408d837a02325c0c21717012f7e087805f027a2f760d0823e96eb16842d1883e809b01345ba442d809a10b2540c04d150129860268a60801f0134007400d809a0032008c04d0021241e026890688570134215450f809a143a4c2c04d1309145e0268516884301342104927809a249a02fc04d00bd23d602688f49343091411f813d13410b0e16184c697b722a42be88e28fc301343f0800d0022003c01c84c697b3013420f841b00bd2f5e21b898897ab08a41dc85b4959b01340088acc97a709a446e4bd190aa05d44574bcf84d2081a1f3c52f07cd2f362498497063a0d62520ca03122a081a170c455148201f40f08275173204dc1d582e1092d2f2e1b480ca9317186c4c54bc9893a127c35d4acf809a0044567451b8a3615aa3bbc34106ca10143bb83fd178f048409d497b92f62f1604980ca948b051452241df83be05fa5e1c04d084a10a402f4bc183da2bf449a8812977f17cc4f084b2977b106c2014bbb84d217ca357c04d001e003400886ae977313cc27b84a303b206b25dbc04d0bc610c45404423809a108c5404bb592261c9429789b897670acc1db8a4d0d6f1adc1cc4bb1867a0a4c1844b938aba181a09dc13b17252ebe0828244975b01dc03c827a9757153c2ff403f809a00fa5d4c33506250316062806e974f0d642474ba5829629b25d1c3cd07452406183810b120201c25d0c53900d12e7e18b830a973b083c4d54b9b8b4a21b25b1c835049e2d8a5ccc14104e92e5e20283fd024204325cac8730a0e21b25c9c09702192a7e0268603153e17fa5c8c8330ff620d45c7c21904ba2b52003c04d001a001a5b4c84516d221025c6c1a7047d2e2e2338b238aae17fa581c1e10abd2abe026800f002200343964a9f8282249a531c1df0fc301343f04a2d876e28b252fc2190fcd26361df898c8427084c48644cb809a047c02f44c78996131a516c217145923be01888ee8dbf149c36f477f85221dfa507c75f153d0aee14582ba93eb0d1c52f473d8b621cf24cbc5af132d27b629c85ee87a316c41e847698b521da24e4c49f14c51a662d386988f4f154c3d349af87862c0a4bfc33d141d25ce04b8b22865f126c1974953809a003c00680110d8125264b987f7809a0034008800f0f051fbe026897e8fc3003c557404d809a1f823f5c26902ea2daa3f2c35f12091f7600980b08fab093c5a547c984d22daa3e0c16d12a51ef65aa86e28c5b19544fc42598c5a09623bbc365129101364e4859d0fde01343fb87770c91183629a85728a170e241c18361054d12fe3068208831f00ec112815103da0d4424086cb0d9a034c3538655031e2ab425489b280db0f7c57f404f837206f4143404d8f921f0402780690fca01344d7406b8a1618f2034c26902ea1b74259404d9392013c3e487c1042e09a402687dd00d617bc3de87230e52054433d8637121a0a143ea81ed078e009c3f5404f93921f243e08269009a1f74292804f0e5218dc2ce87ef00d21f944fa87eb03da2bf43de806b8b4a27b2034c52f0fd6185425f404f97161f943e4806900d601b402687dd16421d543a787d50b62013a5c5c9c90a5e1fac25f8615135d2e1629486f78dee274a027c365009d2dfe2d58598964310e43a54a0f85260b3a4fec50d0bbd270621d83b3121a2774535404d809a283a4b3cb0d0e45248e221898883cb079459047f386da042c1ff46a180760894350404f809e166212bc25705010136026861713f91f9e134890c8d170c1c1fe404d8bc610640264521852e0b3a061c29705a502360dc8280809f1f8402789ae8117042c12240518b2e0e0a027c7e1009e259c035806900da014404589c109461284046408b8b2e0f6c5c38386809f259c2cb806b00d201b41c187e1009e022c491404f8b2e259c1c082910fc20e0c035806900da013c251808d8d16022e05480898b4a1f12027c7e10fca2e143f3804f0fee18244e4404f809e1fac29387e109fe259c04480c313a1013e5c286150b2e259c1c1804f0fe6) (ReplayFast.packedGroup 6 0x25c01a4a7d94fa21da677c59515bd33b6131886e99d71aa45564cbb997617b264bc215192e21aa09cc305027133a63dc83fc9973339c2288cb907fd1bb62d186ec99cf0c1422683fc99cb22444eb880a837315cc0dc856a8203040402f4ce38402307a670c913134d337e15989a699bb219c428825d16c1336e427898910b1336653c87da99af097442e4cd583da2092669c0930069334642b859d10bd333e27981db09f1333643688f310ad32ee65d852f10ba25e44394cbb90de25e442c4cb980ea158c65c4bb987fa0c141c18bb9197601d42b14ccb8b42215a653c5a3107904fe6538c0f027e0e0a664cca7181e0e0c2328c24998f2304662c5a5108d330e134884c99830ea40498a5c997f128c0d184f8997304040838cb900bd32f61fe813f080532ee1ff8bb90996025465ccab300dd32a644988b119522662273cc0f15de04fe09f8c2481e303c447284e701d932de43a88cd11aa218429c88f2996b10042488133190532ce131886c99632bec153832107f932be1be8200995b0e0c117c22f03f532ae13188749953098c438410d801a0432653c3fd177201dc50c4b91972220f2652cca50a5e14a44634ca5919214e446840cf819e328e1bf841d194308046394c9f89a60a9a64ec5b10745326e038827a98c7128c63144db88be136c493807c9933226442488610426204a26dc45f09b5325e4dc8866991f26045f74b6396c62122090c36b002a0c1c0904127824e0802643c867017a1ffa634c1e10bfd0efe11483be8bf709242fd4c63813601ba5ffc1e117fd30560088af9801a2abc0078c1491d707640e981c48bf721d443088cd11b61a8c4174121880a048409e810c819f033c6318c6904f5033e6318af9192e31a464785fb019e17e42fe846311d6177c6434c6995f217ec06781d9011631a264bcc6315f217ec067868b0fe601c435f80730bca32562d08aae98d30784475807095f3318c57c827497730d7c1fe83ff15f6309463f4af9819e17ec1af81e1177223ac57c830300e20b9c1c181d303b231a25dcc1e1033e2ee2649c9e113d932463f98c8507f9323e006833f17130db45c44c8d91aa21844668a95105d2dde4378b7710352afe55f884a96c321445b0881e991722cc45788b110aa23fc4114c69814e31a2644c9e1137900060008736980f301c4434c6b91ae140446e45fb8bf6033c607810b190a1794082823d18c631ac13d81d300e20a8c6344c6b84e231ac0088c87982a2aba642ca19051e01ca2fdc5e50bf5320e1af8401184a0e0a2fdc5fb04ed3206054807098f321b44628825115a202462fcc5f14a931de14682cc981b235429c88cc8bf70d7c0678c0f027a309463b843508c617f42fc844f0bf61fbc63c8c0d00220034086805b054e31fe1738382981b04f461281d30b1a3034148859898f721fc42b88bd1176223c5d98808981b01c46068383075e0b9c1ef85c903fe31ec2d18c7d8b4a230a63dc845107e20dc40b883d031e1fea606c6390706026425e82e7181931e6172831b06ad31de607813d06be0ff450c807904e92d762d48b5c98eb003400c48ff82ea23fa635c46307fa0dac1b6807298c323142ce88e0984b02546124c5d86361632067c0cf18c6003c62e8c61019e318c0078c0f0bca0d7c08281d303b207846368c6b18e72dd461e4c6b985e005c6378c7118d6135a638c4d30b1a0c6c1534c6f8b8a07ea636c5e50eeb0cd43ba4c6b854a31a60e2805e98c3033c6318c61001d319e44388d5119a226446d881310c22ece05e8bb298cb0e741664c63828a04f44c34c6198ba01d463082e706be004c6078c250705318603a801700260a9c02d810d181d317e5468ad698af1e5c62b88c298bb128c6274c5b83ba069e0d3816698b309c4139800e98af235427f88da98ab209445d88bd10ae27b4629c9e1152931462f885ef186214bc61b4c4f83c2076427a4c4d8c6e2fba625c81918932fbc3fe4c25823e04325dac841107220f44258845176a3092623c8e311aa26c446640cf819e311603c807704e9310e2d288be984b210441c8843149a20da610c8af10de2104525880a97a32f4441144db86ca193218ac2e705be0e8a067c4db002e033c26982a7062a30845d64c1d9882238a19ac59b1839033e26d80cf17590ba645e85391175033e5a2810506be01dc00b846318420c0419e8335054e0b9c174864d019e184c24740cf82b20e0c11780cf03f62b72610c4631841136e26d835f185e2d14082823d09ae0a946124c418b42231261fc5a1117d30f64618c3b8b4a212261cc8e3113210ec45b4c239846223a61bc8af0876224261ac8c5186716944254c3191ba225421d88b2985f127c49546df8dbe226a4ddc8cf115e224441388c7101626ec616ca8d17dd30ae46e88c913622342614c8c90566221236fc88911ba235c46786df1029309e0c08166984b017c03c8c2489b72d14082823d00f2136c152805f184b07cc0e24c23887622b22c2c585112d26562d6899498430d7c1fe4c1f8eea306e2cf8c1a983b16744614c1b8b3a20fa3bac8c10b42237a360c7750a5e14a419786c0983316c41d44c1784f6090260ac5a10d7d304e02f830314c130460ee827a831705ac110818a8d170dac3454bfd801e2ff224cc31b06421262607c35f168a28642014be98b2629842878af887932fa41e48b7c95a3)))) (q (q (ReplayFast.packedGroup 6 0x31fa69ac82f00d22182699c08101060a12567c00d159d150605980d88537128414d417382e615042594257806200bc25a41e783ce095a698c335083a26142c085e487ab10541ea4d2f904a27ac42b4b9d81521a22095c8d111622a4c2b5408f95b22e74095808f02f134b643988f310b90f763758724875b0f741d648e7919a21d446d88610a5e23cc39189df096605d441743ad86be239a171c3ad05c60e9a57bcd2917b22bda690c35f015e34821ecc35f082a0f62695c5f10bda16dc29784ba9a27344c4704d2997b2261a5d5c4631755349e44382b311312a560ba8a95122a2d0a692c8e90e5934865ec83869a1b04241204b5786be2f641c38b5707012b360068acc999325fc1d647398022001c39c49b992ce26e2651c10b0481327e1b58011021210120d6c1ad118931b61318a7c9857207c44889eb10a12e8e2d58ba296ff327c3e24099994602620cec19d047d1ade467883111ae218c43b88ff122a288a2dec82b119221740ba8c2a892730fc46d44918c9e0acc35b4315916e0a8e2d088ac8523219440e88811446213a067c3f70481026604c80cf092509b61ef8b7c83df0f5c24841cf868e1582067c09906d631b40678291054224ac26b40cf98da0a8c0678099051e31b41488139039e07bc267826d078e170c2de831508c61194300855100210c5618a8c1c84db31b404c836b051e0a4409c81ef099e10d46648c1d04da293a0f7cc6d03de0a8e30a85de83df0264147836b08060414151805f052231b456f8d0d039e033c5bf81ef183934362318caf002107be2f4846f13e634320e7c099051e0a44228844d0022333c63681cf06d60f5c09f41cf81320a3c228844d002231b41b58403020a186c0e782a300be07bc0e24493851e0dac1fe4491892612425f5c5ad17d5346612e886c93a317c468089d10b6d344e134885e98bb1d2c42b41cf839e3172686cd0d037e08fa686c339068e1632680c74b10b531760ce81db18ba017a09cc36b15be04e4667801099ef169c3014caf8b4e183c50f4099813232b62f28c728f6329743d84c9f8b4a1afa646c60f0a86180263dcca50bd931e6134885a98e31f142d18aae986f182c3ba4a3993a214a451c4bd386860d1c2664bbd82fa003a5c6c8cf119212ec4dd4af991b614a447145b797a6217225dc26910b107c60d58246813318cc25d8d0d06be12ec2f2838301522e341af838301522df457c80990976179406785b715f60a9c6588bbd18f230dc0f887b0986f16ac22e82cf12e60ea20f8c4bb013217941af8af9019e0e0c2db8cb115f631e426b82a700ba2b7c2378079068e30dc0f84c5590ae09a462a41f193e607c46384c7986be0e0c05485e50b4e16641738c3782ca08fa5eecc7b117d16de05480af0b6d2e3661782e695f312ec1eb8b0f015202bc067835f013217942db8afb19622b7c22682e7171a003a2dbc2a500be2f7417344bb995e0d7c65641a7893e003c0be81a685bf224440f8893174221420d3c1a7001d02661328098835b32cc62a409999ee026463984d115f60a9c1908af8813316dc67b835f09760b7c2698c9f15f6016c02e83210f720f1c2de83fd08062b7c528846f0026026403c854503590156426805510cd1ed603c87b495f334343dcc35f197a0e0a18ac26d192e32a45278539186d0b7e16f84d6835b06b427b42e780e201cc0378af885bf31cc25d85b719ee0b7c1bf8d1f1a0a2ee41af87b9062a0b9a5dcc8cd11b620bc4308b778a5e01a2173cd0505ce1ee630e83e50b4231e2173cc371a0233f216fc2e706be0e0c16f8d16862b10d418a426d991a1c8c4ef8b770b4209b216fc2a519ee0b9c1af8383015e017c05482df0b6e12ec5dc87b90b5627fc66047b98f621ee45594d059a0a238a2dbccf706be10541eb8b0f0b6e134465c45b799ee0f5c587841506be16dc2698cb995f632f22dbc4d7097616dc68c84bb19ee16dc61a82a507ae10541af8bb9086a293c69087230cf6344c5cd45b799ee0f5c58780a9015e0d7c20a8b7d054a0b9425d8b2b0b6e345c65c8ce713fe01c457c4d19983a3464646426d90ae09b462a4d2390ba2a2c40c4d2190ea233446d882f1092218465581750a5e23cc10889e48bf72d8c2fd85a310e9347e2df81fe9a3b168c4254d1b991a238a68ccd150b46093c4228841102e1a8c4194d1786be32f46078a1900ee309268ac5a31069344e2d18841102e288c41945fb8b4617ea376c6ed0e5934461ac80770672320a687c85b118e1a8c414421f999e04e410f4d0d86fa17240ff4d0590ee233c46e88311662218a5a8c5bf03f512ee67b80cf0b4e34345a884d115f60a9c190835f197a16641c184bb1a09343667b8d0b8c1227325cdcb9b106934162e1860096a3033c67b8d0516a231ca684c8bb0b4a2102682c35f0b4e134c64f860f00a62bec02d8bbd0c021194231855102192d465a88d0510ea22dc46688db105e21845118d0784ba19ec3488bc09a0b33f46808d038b4222ea680cc3f0b4233fe4128b3110ad33f62d0886c99f700645988b7097672194437887310ce1ffc4268bb310e133e612e885896a3169c3088b5099ef31b420e8c6d06fe338a670ca2319c219f2511c175144532de12782551069323664689e1196d33d605e8a8899e721c446a88b110522b5c40643d987b22df2678c343059d025e280856c806b) (q (ReplayFast.packedGroup 6 0x12c24b6c2b312d935c62d38845195e183c5d587c51adf11946b6c2730c0535ae2b686cf050d05360a6847c949b052c24046d98a4e0d4436c8a4c9a8f00c4016802f072d33fe67f81f1082e299e6a3810b14cd07c608481f1194533fe1388c5904e6004467f4ca380ea11946518307193d351e2ac81a91a8e128418384fa9ad3332c43049a582a2086448689a50eb135465f787fa9a2f202442b8c7f93ae27744864c6d9aa22262512c9d30a3a27aa2c7c9dd042516262c78a250b11318e40a89d710c5314630785510c01313e42786a310392f7e0068011001e1bf25d8c31f06b504fe1af813e85c316bc1704b8b8bd231425c2c4ff170904460098110831f0ef40c744e7883a139a56bc4a118c52a562b38ad693db16bc5c547f78aa6350c24d8741132e16bc2ff84690fee076427d8c4f06321fbc5d884cc8797154c2d386110bfe113c24d84590c0205143f78ac30fee076427d8c4f06322ec209fc13f07010b861e582e0905b20b402f49d18bd227423a6c20f0e9914fe01989ec82232f7c08842b7856e14fa480c2211529139e2738ad889d713ac4804b4780222d1a632c37f1a2d318e2cb8c62968308cc5a0419f80b2067a56bc4ad15ad0486090868a87930e2c1e44bd787622f5a5c9c5ad17252c7e1198c6c95b3107463f462186863192299c28f163d05de313863d11da188429981770965197e13182150cbe2b62672cce510b12b562d583d30ba115de46e88c9194a15da525ca4b1302084a4f0c8b9102a29f4431883113c22b526b3c3e30456174a6b2c4fd0ad5358e33d869117de20ba6aecc450c0d356e12e87fc9a972604486c219121934e609a81568b2316442c785110ac925fe4bf88b2974320c4544881889ab22e441188b1174221520d6c4d5035a0d7c4e6841d0b860e0c4c38381023e026447a8d169a5b223c68ec5a51071346e41f84ff108534464e98816938f185c4e34cb59172208c5bb88549857344465a4b61985624545b0474d8e9a2daa0d6c1ad18e5023e12e808e99ff003435f4ccd91b614bc4714cc5917e14bc4624c75864a148a327c9df0c9e30aa614c873112a20ac6148ce110b931be1c085c903f5314e037807300e2136a1d6c5a718a506b626a813309ae06b42d383ad18de314e67b85ff188a2c0a1d6c5a706be27fc1d682a111d20b9a1d6c5a706be27fc1ed89c1075a0e041c2803f083602a43d689ec96ab33fc43649ed807201cc69c41ad826627b40d64b51999a23120d6cc1d035a16845dc4ad7994a149c46b49ed8266135c1af84d513da0a8447482e716a227fa4f6c13309aa135c1ed8b5106be0e1405489ff0f5a0b9a4e0c35f082a0f5c1c0497f90462cc442a4921801e31d22bbc8d1105621746298d2c882f00346a541339ac215dc26a875309a60104099888911c627b444d82b31a3a226c418886301e224840ba88150dc6087405e8b5482671354269841710ea221c09989ed11320acc45b882f12fe218220bc4d509a604cc4f684d31382219c40d886510d60acc21d884d082e293a4e0c04118e603c456b89c1103a21f46628c5f10012b5e446881f10a2200c56b89e19302288a4e0c2630566278440c87f910461e7c4e049e18566278467088550876317a078c0ad04560f7c0784c8993c6082a4f6c5ab078e0d924f0cce10ff925fe4a8841793c2269a1b2c365082e0e9a2bbcd610aee346c26a857709a631044f685a110fe25fc159888e93db2fd415485a112ff22f464488bd196627b20f7c015019504ce1af8415129e0f5c0f781330705105e1d1897f178d1006441853911110ba617488c4860301dc02d8417060210022bbc4d509a6183c2d38cf700a62eac2ff85250aa215dc04c835f1a9a106c20f84db027a101417a8d611aba219c44c8d5b1855358645d8d5f8b4223326aecd510b4221b46ad8d2e8c9f19ec4ef864e9aa321d4443882f1aa221826adc6db0dc61b9c3408d55125230da327c64f05212f1e1fe8bc708090fe621083f90a2a32fa372c6e50ddd35664648d5790ba288c4154d55918e216c51188289a1f22c40a8880c999322442938894926324c42f24a278a4e2de2486c25d12191dde5138d0e89b301dc03a855e89ab136426a42e38b5e180c0f0836519920b8c4938777000d354e127886c968f00340078b470d7d35461598ce0994709cc651806e826704cc6124d4f862e10126a6c9870d1204f46124d37860a34da6a5c00f00221afa4dfc0150615136626c89850ee91ce603b80790a9e09d430244db821a00444df405386be117c2d78d431756014c2a88cc909b60f1439c4cc988be050409e8cc90809352611881fa986f2094511885689b330dc26c4cc98b5e0b8c6644d4784e228cc0384d4586be0ffc612838682731284183813889e3165c2784d2180b234826a1c45f00f90a6e1b5829a9a8332f43444d3f8e4619ec52f46978d2e27b2045c1a5011534f608580729a771b9c5bc4a49853a12aa416c105149220b269cc35b05d9108e21185e289b3136426a4d378ec22fda189c58d062613da26cc4d918c1273e0ec824088030ff44e7840096530044594419f8a1e151c0cf4d31834a0912662c879087621f263fc35f070120b65d7805e89b334c44168d371a6234e446084d90a22143c63f8cc49a7309943ba4d3791a6232c29c806910bd2fde5ec8bf698ff2f641af8d21015e) (ReplayFast.packedGroup 6 0x155c12a42e388c609520f8c5a7027e0d7c09089ff14ce108c6b780530f5a0f94171860100ae07c42928b71155e00345678b47144a0062171ca671ade0d942ff844f05c50d96292855718b10b8e12d845f08c62dc45b68bfb12a600345948acf0f3e054405e801903da05d46ba82848243169c09083d7089e06b42e541218242014c4e685fa8243273402982e3027e169c1af89ff133e23dc090804d14ee00fa171c5a71542117c03e83c705c60d924cfc6030c02015c2328559155e254c0068acf002233ec35748f786be04fc2d389ff139a014c622812107b6172c0d684650bfa09d447b838107061dfc64048f788360fd41ad80c3063b18cc1764121988a0b44029813f0b4e0d7c26b85cb063a17fc0908559196209d45cc8d4d0b3204f41bd8ad6863b0d7c2d389ff08ca17f413a81d9133e0c741abcafb06ae13da18ec29b173a01c2029c5a7027e150c300825b0ea611940298a071756010418e8caf1afa2dc45ef8953159e0acc0ba88f70f8a2dac33e8913096923de56780f1145a2db218ec13f0ea6113c50385a70a8618045d58985063a07640e983130a1e0d5c382cd2118e50d5e57d8b8309f504fe2d3835f027e01e42318bab19ee17fc1a083fd080a2f641ab823d139a2fe22c4cd7b11b50eb647b880f11a21b6442e8a2d10550d5e09f84630b4e2eac1d6413f8b4e04fc1ab855f0bfe18042328011001a003c382827512a60044006800f0032149c4e68c5886af04fc2d3856700a60d5c1ef893f0b1235bc6b885a5082d1626029835707be28142d3893f140e261409f81330eee1194311405380a62a821abc13f140e169c1af835708ca33dc09e8405173e0a642cc435792a62db45ef8bfb16e228b4567431d8b4e2494300846504e904fe18e813f140e169c50f85511a8631440e9858906be0d5c2cc497f915a202442b886d134a223a1abc9850eee193c4bf8a19080e106c1ab8bff09fa2d5c38a89df1767168466f4b578bb616846a94a1986be31ba4bfc98518e51dde63688cc8c9f2e0c04c431d86be10544e0844f14320ff209fc5a7063a17fc3008d4304e2273409f83df127e17ea09fc271139a169c252864f07b6172c09f88eb17b1193e21a8c6717662f74327897f010e1ddc293880b104e063c440431d8b4e0784301845f063a27341ef8c29015602942e780e5127e172c1af85990186129426b809916ae0bb402e835a9853172c1af8aef1bae0e1218ec5a706be166429281e103b627342d3860308be030c1af803f094a30a41ed8d9501320bb418e8380985310d411f864f9766319c4bf824f0f3e193a4bfcc291191193e3bb85010c9e202c41388af03da05446b5464f8eee25fc32786f31452313a6ecc4631329375e252809892db0ecc4b64dd1899e3742478c5a911e1375630b85ca9b6336c41498a629ba7173424585d09b6b00e401b80711b6a131c24d85609ba315243f04dcf905e221c45b818f1025373600b800f059a15744e4476984561da26e5c27117d537262ae807105821e8a6e3c27117250c7618e835a858f156c16384c29b0b19ec6c24dc584d221820eac343068e130a0e8c1d503a21312244c489091a172a6e1c1d703b61312109c83f111e215c10988089b83069428884f49b77238c6dd88609b7f221429488829b7b2ad44624dbb84d21d322fac10b0bea1fca398c731115936e629483dc9a9f068412245f59a9e17d2493ca630fde249c26243dd89c60f742f74db783ba2b0a6dac037007213226c0c85110aa10ec6c04abb957622e25ddc26913c91cc644788c510ae10ec3988bba94c7132453184c29b670dac00b868b192136c61a0833d098536be262834509913166139827118b22dc40088417001a254c5578acf0032141c5124933845624ca12ac27304e2096c3e28c5916e200440068953155e2b3c12a80189b5b368c4094dab826e125a3a6c8e31186236c4178b8511a9095612a81ed02ea1d32666c8cd11c621844178ccd1b1236a60ba89e499bf223c43f88bb10ae337c4124da784d229a2480c7c5159e00444a98b7112021c126d2c4d70b95368e2d088089b4322644668887102620bc51688609b3f21242d0883e9b3b016c02c8522988f2334417886102ea311a31fc75b0f421f7c31f4d9b93c6293a4f0c9e110ed366643588551446208a4e7c9cf04891fae4668849105e1fac43044019102100440e8069109d365e2828842991f323c5114d9585e20bbc18d835a9ab335644394d93903601a44264ad584562b522f9ccc30be5343e432802510352e7e2028b9f07fd2a4e4588d0f1526120251ac8ad117e22f4404887f02a20d4451a46dd994a215c13486dc9b23329463d87230e4a277c32a84b11b1e231a649c8b111a2220c406818f105126f664989bc8dbb22ec45e86dd1379363e46488271b1b13fc4e94d8b918e01a44144d89841e085c40b4d879a3621126c2c20f040d360e42b885b09fe217251ac481131e28d26c0c85b10ba35e440c4d7f8caa19f24f2c9e50bdd35f62d38caf0c1e2eac6b78bfa8843238c60684209af723544308d77105d34d654a8a24905b31544624421919a34d4471408b8842022c323807100de09ea210c4210bca144c4164d778a4e35da6bcc1ed147135de47f851d8a3a274a6bac981041507c6533805703e2254a6b9c3511ae52eee21d8bba9ae707942b942b5856a))) (q (q (ReplayFast.packedGroup 6 0x2fd416482cb078e169c1af8c2f006e17d452e4029805200de3f280528053014c2d3802904ea04ac02985a706be00dc0e88cb0806f015c095829300522bec02985a708c6119463b8a6303622e1c60787b900b6171c086855d027d00a60298121005204ac57d805700a6169c1af8293006e371c658849d058e327a01bc05702560a4c090835f00a630bc57d85a708c6119463b81b1171200da149c5c506f500de2d385cb14c617dc24e8037098d06c620d841d170e129404c8a6282430d7c0298c2f02562bec02b85a707be171c1eb85c906f237646b78b89192206c42ae8549024104ae02985a7052604ac13ac60f099e152409f8a048257014c2d3835f02562b641c28275126a02946178599093a1bb213ac35f02560e0420d83850f160a4c02985a704ea1cd41828c0515ba00545cf430586be02a42cc8c2f093a314a13ac35f02560e042038ad90526270421a832f18ae0c12095c2931382015c02985a706be0ebc1ef85c70b9237644e68c57065e04fc292855d0256101c1c3809d04ea11946a68cf684eb2dc45fd8b2916da2694357413f9bb217fc300846504ea07743108926825704ac09f429380a6169c149860f1756133c2a48d6f03610a4e149837d15b223dc1af829306fa0e1456c8057089e014a26dc14f0505113e617822d125602a424e82e686fb014c6e380570b4e171c6ec8d6f139a3052149c05705262b6447b835f07020fdc1c28053185e270411680a9139e0482149c46508c60d7c0298c2f1382169c1ef85c70b9206c42ae800d024106c650e87e080af015c02986fd0b4e06c41be82930b9a0dee4e68dd6852718240ff8c728363169c2e785d10c12375a09fc8b710c22264443887510260d444868d7f0ad504ae5ab87170e36195431b82a3136a213c4008b8f10c9015e02986fd089e28640d8869906be04ac56c83810f160e1462b832f080e106c04e813f116e218444c888710ea015c409413f96ae1c5c38d86550c6e014c2d387350d320d7c15185a31722239409f899f00ea169c303813d173e101400b849d05262d7209fc5a71b9a136c5cb8c530aba2e4c24e82931b6d04ae02986fd089e28640d886990b4e0d7c1d7812b070e353404e86030c1204fc45b8861113221d44d28812827f16844bf412b8362014c37e844f0e3201d42d3873514321a641af8407083a0dec62b832f027e170c67b85ff027a149420282f5025620bc46a88c313a61b945bc412b96ae1c5c32a86eb13a604ac4948824827f0cbc09f8a51916e218444c882f10ea204c525c25d1a962fba09fc32f18ae2d5c0fe813e933f1494166c56b13a62bb209fc7170caa129462b81f3027e260400b849f0a4a0b3426147198b4e014c39a835f1a8a107c20d87188e6b156c6ae47198b4e136c2ae8b930bfe07742e184c7124e127416646fd8b4e183c541444f943210d40d8869906be113c56c838118ae101c19783058e2a2d5c15187170e321c6c32a8a110c6e0c140f689b3109e1f54432444f80a6286423184650b4e373421a81b10d32113c69088e514a204840388d0b00a612742ae81c7075e169c1af87350b862fac0ee8ac305261bf239ac49d06be36c437ec403080e2f640d98c57065e1e7c37e87159b9e230a37ecb5705461c5438c86590d4e28440008a7f08fa11ec0a5814f14d9113e53389cd18e50cbe22788da83a312742cc41b180a60cbc2318465036232bc6e841b194320cbc37e805306be30bc34c81b11256239424e8071024106c623284630362042c4e7800c83630d7c0298c2f08ca169c090827117d601c430485c3093a36c46e181d103622b841c341b1894a07145ec412188ca118c21a8121082e2db45948acf03622f7a37ec5a706be173c1c085f9019d1886263849d0c410cbe029832f0da31524492432f9432267c1d7835f00a630bc34c8a4b1256239424e832f1792302c0fe871f00321bf439a86d10d7e07b410b809d06a200ec05e84ff0aea252c06d4a4b9496299e3048c729497014c6e385a71bb235bc044c089082d267e0fd899e94330f7c49a899f95b231ca0d8c18f003104fe09f81b1038926062b68d110b4a3352182c823103e27a440e4255966e365209fc35f15ed048623184650021014e0298609024204fc12a860f06c909562d3835f14ce27fc12a8aaf06be0c1209fc0530c1204842d3860f13020d7c4ff85990f5a04fc2d08cfe9303315c2498d031996168445e8d7710490c162318557060a34dc20284a11a7917ee45f85898b4a2112278c159024604941c1425580ee328a0f8c8ad0b4a20f209fc46309e201ca090c12100a6183c30489350bf504862c481ad00a6183c30486110b4e04841e389710ba202cc106813f10ea236c45b8861102609746b18206827f04fc0f88d028243014c30786090c22095443a88db116e2184409889904ba2434090867b0d222f04417425580a6184430782548b13014c304858911ef24d4639458980a61844304860f086a117c12a8875116e21844098899076631fa227c80f10ba22cc44a887307cb352c5c7436598ae0b8e2c488cc84ab04fc0f8880b104e224443788591a961f520f8c5a116a904fe407885d116621cc6ac8981171d048643a88b710c2204c4248a4b1131015e1d889a480a704fc2d381211ade299c0f8805300ae1f142d28cfe80a707c409f81210846169c02982e30bfe) (ReplayFast.packedGroup 6 0xb6c257800a8f0714bc4dc476d87ae2c3a31cc5f10bda293c680825b0a4a126c51987ad0c721e0a38fc50910110c2e126830a85570aac40946d18b420e5440480bd10ad18f64c7874a8bcf2154403890d10d50aae1558860889b223444c840b11150af669f874e8557238c61c81e79a7e1d2a000c4070fca133c2f3800100521bf43078a050a92281c106822b15420ebc01381e710aa201c44682ab0d7a1a04486886b195e257c49281c304e60ce41da42ab93ae10d436841e78052061620580d98b42227a050c1cb0c79009e409882f116e2184454888711320544284803b017a2c62000c4070bce1f9426785a901422bfc106822b004e0004409882f10c20364471815104d230e444c896b076602f44cc868d0cae1c8c14280dd0cf6061410540018142009c57f822b0fca102c0f3800114e222ac429888b100a1a7469f85f08003101c05080270822103c20581e7000216a43f2835f07060e0405482a115ea30bc144c35f190a1ec40378c91190500060138aff0456083426785a90fca07d4000835f07060e0414480a905562bd43d88c9118c90aae24e876c85130d7c61740019156214c4458805076600020f3c4070142133c2d480d98e7a286c1ae80a9185e2972013c4cf004d02863f284070bce0ebc1ef83c707b6230405088e904020dc44958c2f093a1c7a050c3df075e02844318975102a11343cf815101b20802050c40b11d20f7c3cf80a110a6302c4b440a1881e10441ed83c707be0ebc0fa800116cd001601d81510cb219ec35380dd17020b6c55682bd016a0a24002400184d21d3c21d87230e4e1ca432c867b0e5e284431b800114f2297c3fc877d10022e040f382ab0c82194c31480a1017e2b1404848c1902620bc45b886111c630e444c888704d2054410c803b017a25ac504476d851a2d322f3c6150bce1db428b47e5899e16a430d83d70b951f86122823f027a2c123b5ca7d163e330a39aca6910c11c6e52988e28e33227c454850511451a7613488528d371db402f4631963e08122edc24f0bb5009e2d485cb0c36009c18a43318c5618c403b8bc483731a6c34e806700960cc40dc47178e9609a46c287228e1f215421c88528ddb1a344a686910cf6293c5518bce8af30d741d483a3028615e2375c58517891b764e78c168d4b050c5e243ab842a330c2f7427f994a1b741d5827f0bdd0eae391872513be195425888c9115e2204463835109fe15aa13fc2690b6e31e4429884f1b06215421c8351147209fc1d5467395de1074570462b878e0d742d58b1d12e1161603b81430c622fd22bccbc501960e0c00a842f054d024e1ae85ab070a3014049801512e233c41d44509817a0ecc0d7406b8a1201aa215c5e30a2a10aa273c6a50e562f5a235c3d71ba9114663f8862889b0f7c5998974829b10340a644199b7a2d421dac46b005211ba19dc33b068e125a186c21702ea24744f542fd88e60e2c4558a710816285206cc09d05fa036458b81ae85fb22ac1af80a9125630bc24e870e83d726142bc85e4834f00a443441998b4620ca0bdc16d098d03d60d3843500520fa41da876b0f5e1fb446988e110be236468988c11196149c27f8c7b137a2efc51c8db90e421c940bd81eb06560a2c33286e70caa24b42b5830d05fa1ac4339862b0096066407a824d145d0ed60d3877500521bac2258419086a0d7c2f18c61091631ec60d859d16fa1c8c447880912fa2f520d3c1a70eea00a427389cd0916187a0d3c6ed0eea10542f18451089a112c20a835f086a00a4601848b1552303c5878b8918c233440d389d10e4619ec4be85850e2e230443f821b076a16d238bc59d0b4a211c52f83d91021069e15082a5099617940e0823f034e326a376c7750dd700a430f89cc8c4316b44cd45fd802224822fcc5ad0aba17fa2fbcd23106517d63678bee8a7f04245cf44659102009441344639b3222ba22fc1191749113e27f852d032a274c372892c887b346442b437d90d6097442a437b887a2d4a1bccd3303ca189c12582808617092c313430590ae0bae2d28832858f16b43d142c38f862c1c3df42c18a0e2122149c8bf115a20244128cd50eb904060808d28821b043402f42758b42105a014c029085a00a40edcc1b198d074640587fd11fe1fe20d8c1db0bfa08fa0b2c1650b3104fe24e849f00e104ee6e08bf6825705d4430412191ea1792086c41d0a2a1792083c84f16962072067c83d108a26cc41b4057893e1662029c8d31182141446f40378b3a105a014c053005200dc22f8702806f014c1af8905006e014c2d3810d0e6a0434014805306be0f6c2d384d10b96182450380370c221dc402b82a118ca2e7c1c18bd9019e041c0068b93094a23aa067c3db06be134461780ce821b00a4029835f07b6169c26885cb0c12281c01b86110ee2118c23285f70fc2015c150810d185e01c2086c3db06be13443b8805718ca0e0c1fb809b14b61da4639405787b60d7c1c0841b06b60bcc0268c72806f169c01483db00a613442e58611140e0d7c617803700ae371c086817f058504361af85f5019f033c150803300723652067c35f0702106c29f835b05820baa02bc03706be014c61785a700520f6c26885cb08c611942fc85f70fc2372408580cf181e0e02014c05306be00a422f897117ea0b2c1648057120a2f1c1858b9f00b604ea02bc05308be)) (q (ReplayFast.packedGroup 6 0xd242f08a8109fa15dc54a86b7141a0eaa0d0c3a7079e148203dc8e900f5022e03d8015002609d4304835f083a1fcc5c48b9d01162aa20b0c80d10b60ecc50a407b80f606842f2827f056e05841d6869b04ea24d4191831f007e07ec2e282f2875b09d42f284fd0c2a182430b8935082e147c1918b7315b20e0453885970b2a0d840fd85c5150e1b7c5c68ca505be10041d684d4882f23d428980af0a1505860eb816114860804186c0af11e90ade13a82b58b8e07ea13fc27500f606842f286150c12185c11f827f03f50a5640588c9115e2714440427f848a04f402685c50b8e16ec3f0827b182201e45d8813f0b2e0d841ae835f098a2dec5b78b5f071104fe1c083830646132a03dc1a10bca13f413a86150c12185c49a805d00b214540e081fb047e091403d803f0b8a171c2dd810912e60d7c56c827b0b322e1c03c813f04aa36544168971055210d46c8886311ba20c469a88ce834309d430a86090c2e24d4203841d1342241c218842f034a068401f81fb040218cc04485c70b760dd4076859900ee291414b849d06b62fd4176882d14e22e3464984d504fe237444d888909fe1b6213fc27f05be0acc20042758bc60a5420e8274852b17842f18013024e2a045978095040109d62f085e31342070448340ed821e1b72044c07300e201bc003407b97ce08fa01cc3c7058a1344381803794de3652019ca87052a1322008c151077a120a007c007006d003621585e0800f003c0068011000e2ca435f8bf11929006e298864501ba0e540a38435179900663898443151d001e186800f0022003401c803308e602245ef800712a6134400c8d94800f0044007800d095a001c0768473076a0c3413a872d0c12285c5db855e803302241ed8bde800f02245ef800f001a0044186801917fa006c4a9852f001a003c008830d01122f7c00d800712a5006e2d484d11b69001e0768bfb17fa10ec2f6872313be03b45fd82b50876003c0068011000e01ec00d85ed056e1c8c39783950966245c399408981da2fec007800d00220c3400c808912a6105c3c18bfc882f003c0068011061a0064044895306a203b423983b517f6001c0148755086e2f5c35c872f0caa1b2c23d84070f0e1cb43048a170bbe14946b24089801e003400886bb001e0034008830d00321afc0768bfb0112105c5fe80290eaa10dc0c7408996da1264044441781da2fec21d8416893303b4008800f001a00cc0784417801e004400685a9061a006436085ed001e0034008830d0e020062076c00f001a0044076430d882e003400780110b421cb4173c615130903b62d580ec824710dc50a40ed878e1f12071c3e10e29001e1738b6d01c617f4006800f00220ebc01b800717fa169c307893f16fd001e006800f002200dc1738b6d09320b9c5b680e30bfa00dc1d78011001e0034019800715fe03bc07680ad0c46048c39681590c32109c4fe890085cf038c2fe800d001e00441d780370c7a2fec01c8033076e0ecc5ef87151651038e006800f00220ebc01b863d17f60b9c5ef80e3061a0ec41db8b2916da185c3118aae8c7b16ac3e24623875e0044007800d0066001c07680ad0c450c3607182e717be00dc1d78011001e00342e785a90b4e16ac5b8895317fa2fec159852f04d22d2451540e385ce2f7c2b38037075e0c3431e85950b562fec1d883b716522db411580e318e118f61738bdf006e0ebc008800f001a1f145fd83b716da12661158b7e81c7109c31e838101c61264600430d85ce2f7c01b83af0022003c00685bb0f8a2fec1d883b716520c345b647c586ba2972186c0370c2e2abc115862285cf159c01b83af001e004400680390066241449082e70b8a36546ea8c1485cf0044007800d05ce24744b1891d075e00dc53d89530022003c0068567120a248435f8acf000e00e449d8bfb16520ed41d98a1716da14941158b710f8a07b40b5830c923b0ebc01b8a7b12a624745674921806e0ebc0078011001a00e401985bf1b2a2fc460a49058022003c00689050e6524764908b70920b00dc3b88953159e085c0f68175120a2db448e892196ee2ff248ec037001e00440068039000e169c34c893b16520ecc5fd4905806e0ebc008800f001a00cc00380ef01da051c09181590d322ff45a182690fd719ec34882848e2b134c59c463d884e0e0a01bc0371599108645b890510c20d742108715099e2bfc31e891d07051c56256882f0716204c10c88e304d222dc3d9876f11b618745f78ab70d22221c38a83bd06a210fc0024421919a22dc48283c70b56204c43088e304d220bc0ba8421109208b43f58ccd0ba219f42698965110e230c01d818a884322dc48285ab08421eb44904927870a0c8450d49218b560d744ff8d248c7b22dc48285ab078e17441ae8813080e238c4308921007e1cf41c28321054e1c0c4f88435069218f452b4921899e247648e80a9045924761068921123a00a45038a05075e0f1c1eb80269243127424f872c923b16a43f288b707f6241623982ab85562262472c517015e26ba46fc68d129a17c463045038b620e840a18a6283d3140c0f448d98b5627da0efc1df0991234e5bd807714de123e2478497024a055a3ebc7d700521fd2465c43b086e218c014885291832164431852f087217b2273c4e712d9002e0f683510076054424186cb0d9a034c353865513b6) (ReplayFast.packedGroup 6 0x20bc1d288128e8332ac64c46df8dbe21922aac00f0aaa2522310c38b08e610dc3108c30883f02ac20f838286b718246d241a386b60e22076c361085e241c28a8cbf034603b41844621805222921e8cafb0efe2d7c27943cb87be022c20e8aef06b702ac09043478b52126c2a987410796188437a863d04e20d6c1da833f125d031e26883d1068e031c5e147f3926a17ea3dac7cd05130a2425e80c718311e8e1ae87cc8e03101c565433d87b60cf236ccc0d0b420ba2058cc570162329426589b9147a2322058c8d7016223722fec2691095162642a88cb10a10d1e1a3899288df22e45428830863f21c44358873103621942948701146d0c6651b8ca8856b10d40c74289893a127c037415985921e8a058c8890db2233a045c41d06be022c0ac8b59197a179418c8ad907be0b9c15a8add051202c215ac15915b20ad44e64289968a26fa0acc08b139a319457783db0b7210741af85e517061662045c08b02b2073e42185a5117905660ac82e7117e022c2c44159939a185c045841d05ce05641e383df039e2d64058841d08dd02c649880b0839f27340ac85b907b6170c1ef83c7075e1fcc30b841d01160d7c1738029181e042c0848afb07fa10d43da83b5039e0d0c18f8c7b0e4e2844144431f985e1e8c0374289976a0a542d28a3482b31fcc045802902b217f42d2882c82b310741af8381181e041408489cd0c2e0564577808b15ba042c3f980290b5230bc6488289086a127415085e5051a13f418f85c5008203bc05989010bfb205c2fe883e920335e438b88188fe7022c0148c3488df0d7c014810b0fe62d14487846e91e30f6c53d45f999ee26542fc8273001d23a62408a1313ad1f1603d87b1825220ea0c0c1dd03011e1e2978bba8f0712b440b884b15821d561348da882af18243fb4125824a04de09b8bcc824b2f3409281568e67119c2a7807c8e5b236c40988b70022221a38ac5570ab2003a389c8a5087216f2218c60908611c4617c8be28e1b2254401888d031e207a37ac7410c42051408983b48dbf1ffc1de886a8dbb169440b46c185662cfc4c446bf876e07322bcc3c707470e8c1d4857902862f141c246bb90fe169441b445190ee114440a469b845a173204dc09b00dd05ee154817a8c7b18040a285fe8c6b003c1da85511249188e0a286008c2b216c4588b2111450dd658d889e868f0f3c26882c511e20d1c1ba40cf83da159c0674613861623b22fec5a5170a09a44194125979a016c0928ba684c320a4282882484bf097c130824b12dd08d60f681510a4e2a6c6b586f10df61b9c31b84e5046a2fba0efc1df0985177e13189570b7f2a3457e45718c6a00422b0ca110021157e5a786f50049153641c8a75087600a442543a5817a08744eb89dd151100de01b8d9507460e9403b8bca88b3118c48a8c8a8897116422544d98c1233dc30084d9068e0ed22a5c01102a20fac24045138b4e18442e5450b93ba142222dc43718fd112e22d800e867b17442e784d30c390bf61d982fc84f715142a3800e835324544f540ed8b2e13d41a084f880e303b403881a189360d7449540ed81da080208fc4f509f60c6418440ed939e06a411f897304e201d42d58095023e03b41ae83c70f5a25c422589ff0f6101c60fd85ab067a06ac10083690b3212840378cd3012a090413d800f028a0684038427b8b5601dc13d846713da171c1d3433d8b5608fc1228499027a25cc00784670aae27b42e383a7074a165c19e84fa86d30da41b3806e8a0717fc3008a1f028a003a26aca9117ad132e44384c98b4221fa24cc245047e04f413d447b8c8a06ba218c997086209cc138800e8863265c67b8beb08d2003a215c6f508f5100645c88dd00230d4400840a7814e01ba1d6c8cf10c620c4511887682fb127c0be8a6509890eae24e82c9193a114c1bacc190a0632721b6c0af08520e0a1b5c8150a5220321adc00f02fe2f4a18fc1d514c50bc637a857085df23144568439113d008e011875a85bf13146d7856080e70db41b5806e80e30514386406f80de01cc038800e85a715342a5800e857f110c45442b790de2164486880a852f168c46d427f8c26115430242758b6610b212ac57d12821c4a0fec46908ce003a0f9cbd91a810746016802f04121e220e2c00f08b22c8a0b2cd67015a347a0adc3cd1ba904a62d2889e8187223c68b886c811324d4256807b0112169c30485e10bc600fc192820106ea0dfc2cc811306b6030c1764113988a18041a38602811324d4256807b01122bac0e2816502260dd41004113807e0d7c1b1807b0bc617942e288f5167602bc12a80770226056c09441c595d624d403d81fd015e0dd40908165895a0bbc4168cbb194a0b7c3918d930cf6277c6ab8d5509fe07444868d80811301ec100808900ee30940b2408983f612b410080a9015e0adc02e835b038a0224026827516f60a5c2df8598838b24d400b82d3007e07ec17682f106fe17142f14165840202bc15b80a9126a01ec03c827f011200fc0fd81f3063e10741bf8a71057e17840e285bb02c90afe25684fd0a2a20b41778d910e220afa18fc4ad0bc617945a285c509fa1454538882d05de364451d82be85df1adc46e42bf895a32ec65287230e4a364c33d86550ad6355a15bc90700be1794191838084ff080405782bf03f609d615084ad00f6013417787a90b8a))))) (q (q (q (ReplayFast.packedGroup 6 0xe262ea831f0f2e166c02984110712104e1ef871c8713175438d829f0f2e166c02984cf0e6a015455082bd17d90c7e3cb85d50b36014c26785a909fa183c2c38339009e168c099891b063e015219cc60f0b5217e419c8502863f1e5c2ea859b00a6133c18f838888231e5c2ea859b0fca014a169c2d3081f1fbc26343d588c2117400743899542099a19bc8bb0a0a231a18fc2e70e6a1f941f2829e80db16cc03642d7940e1c6a036c5d500a601b41158b7480db175402987970baa01b418f85a705ad0c7e3cb806d0baa251c30782d798aa1c6a14fc8ad0a0a22c2133c8930a0a223a0d3c8830a0a21fa0cfc9b9111d04ce6cb883e80ab20342828808809f2e6c49a813317e207ec026820d109a013c0cf8872809f1ffc43581511036013c02a856703da069c433803910ca1b7c01d80110d961b4c32c80d30c6e037431789da834f0af409181a683ef08944ed40db87ae0024246404f809e036c30b813283cb27fc03740db909a015402783d7001221cc20385a90e8a173c432820d10362e6c49a87ff007606e44338c87076e07941c4809d015e2fc406d8b2b10ea196c1a48b950c59079614e81e506c20a9c02d831b1655079601d836d07062cac04e8349154a036a0dcc3d706ba2dcc1b68b2b06360cda027c04f10e60b9c43a805500023452027c0550b5221ac0dc887703ca013c2078875081221a41af89030115079620381150822103443a88690242022a0dcc86b080e00a4434840b0c9221d2027c5e90ace21ac02a85a9009e219426883db0b9618740dc886b0ffe159c02a803f0072219c15e884c837301543b8820d0bd21da440d8835109a1dac0f681b903ca0d2c29a86b31339079640d81ed0baa1d1c3e5878d03ca0a14140847704a2189c476817113cd0796348868d0cf625345a18b2102e2104a0dcc05513461a4433d8b43179e099c0b680b31272219a027c86b06a210fc0f2804f037207dc1ea83b10882219c49a884d1b121bb20fbc7470f961e34033886c83730b542b3804f103607b436386d3129a18dc18f404f83ca10fc43582d50ffe1b7c1a882d50e8e1f2c3c6881b1a1e27e401d8537009e1b4c35683d505b6019c0dc829e809f089401d81ed02a2194406a863701be1a843ae804f03ee176412c41e5887e21ac1a88567080e1d1c3e5878d0de61bbc37c86fb0d4e2534508863708820f540f284490ffe054424084350876219c5b98bf5053a0aa416b444985aa0c7e40d83df0bd221ac203884d0ed624d410b8b21106a0c7c434844901da048443a444185aa21ac2f486df08f2206c49a81ed109a1dac6c48284887f0b54435843f0a6a343c377894d0be50f562208a4c80cf0d440f28d730aea14dc033806a871f0f8c49f42218a5e08821c6ca9f17e9015602a819f85ce04ce67e887480ab21b402a898510de21cc362886d176e25fa02ac98900aa21ac30d83d7109a21bc40d8175033e04cc269838d0ba61dac391820d0cf60812099c86f07ae2134099886710ee219415989a70dc21914491886906be2c3c4e084151971067e436881b0266219c0cf8723071a21941db87ff126a169441a438d93120154435861b0266219c43b876b149e15f41ea419f90de21340ba89df096a0e340cf40558266206c3578054833f0e3c0cf46af90de21340ba886710ee10ec3a387cb0cf6277c0b9819f1702030405f88ef0969015643b80550267206c426813310d20f1c2d5898910de21dc0ba86af086a10e45fa897110d60aa4059861b096a173c371820d0d021dac10546af90de21340ba83c706ba16ac43b819f01660ea415484b512261c94527419f90de21340ba88770ed6293c10b8c8882670f1c4c482e710ee21bc426881b02ea263c2698133086a117423086af136221c43bc87b9033e2f624c7c3c706ba16ac2e8820d0ed6263c25a82a917ea0ea421a80b31912293a4c7c6e312261a04392820b1546293a4c4c87310de21dc2978d928d8b21c4293886d09fe206c512884c844308843aa400d8c2e0032209c0670d8a104a0d3c1a710ed2616304897f8b4221d2246c3cf0b5600fc55b89f109a20b1401b848d06ba2e8a1eac869086a0f524bac1ed1346046422f806700d627e2290c49d093e334a1acc4bd0a410cde1ac833708a609f2490c2a9086a09f234cc699078e0ed2474c609148d1f1605485988ce722dc1a888da82ef095c0bb44d980521f12013c79f004d12e62f48d2a883f0e2c49043f9876623a21ddc2e709b1087e014821e83e70d7c0f942fd857a0bf21d5c35f0ce50d9e1dd84b886c70da466040ed86be107a039c07301d9043e1b383aa80e70fe403940a986c2043a037c0a900dd040e081806e814b029403740a3814601ba085c10b00dd043e1b1806e812b02540374015802a043a009c013021d032e00980ca801708940054973901e1fe454587fe92df22a445b8437113125b621b8351169e1204205894092d71fcc40749539b8a238a2fec5fd1065252642c8827169621ba003c5a703fa35b40034941916e054440949318b462d8a497c87d10f6200442789298816048e1d981229243339466d8395131202f4400491d90a2226444888671662207a0e2c5a70c22156413982710389156630885a719ee18042ac844a920b110c13488509203232443788a1104e202c45781ed0bbd232e1db8c7e8eff238c43a88611132) (q (ReplayFast.packedGroup 6 0x102c2b8409990661fec3b88837013200a400486fd107620f4422843702a2069e1a883f881331fec4198771106e0edc05e884b0bfa0af441e825507ae1f9441d8845165a069c41f4093902e20cc4208175007e08b43fd8d8901260f6c04c85a70b56212c2fe8839017a0af4105883d0cfa244c25a84b30552038c5604099907e17442e784d3108a2ddc42586090b422122049c833102e3624116884102ea1fec41b8a2d107216ac1e380930c5617442e780b309ae160430d860f013220f442585fd1076322459041ef8b520f5c2e7861718e501a62d5822d0ff617a42fe881700d206d442285ef0e4a1ca432a863717de20f41e685cf107e344430b82c080d3205c034884083732454485406980d220ca0b3c5e902cd06d611681b1878e2bfa087c35d03620f3408781b903de121c212842912e22fd40da8b11070907be5b981ef051a2c040d8810f054e016c3ee8cd30c5625c42d5822d1ba612f43d141ef83622c041ae83cd0b562e8c1d48457178906e62d583cd0b9e043c0d8822c821f0d740d885ab021e2a840dc842509ae078425e859883c30d741e685ab17460ea422b81c5978a07bc1538384821f0f341ae81b10b56043c5d183a908ae121c5e28b00821f185c1e685ab0362002415481c50ba2083408781e100e2002430b827f905a16846dd41e19ad2013c3b58d0511ce124c12786ed07ce2522087c3cd038a0d74087827f03c22c0213fc3cd021e0d7421282a7070a0786617806e838b0f341ae81b1038a300c1c283cd0b5625ec03b835906ba27ca0e2c35d03622c4c212831b038a114c1ac89f2838b0f341ae836d12e234e424a41b1879a16ac0d8893f15aa0d745be8ad1090e10945898bf483630f341ae81b10f6a135a0d8c35d0b5600240ad81b111c6254c5dc89d50e9906c62d5815b033f16840cf41a7970a210a0cfc83f0b46230a0b3c841106636243c141378b462352092c89319922d82004c009024a0f5c30881670a9215742ad819f0896003c03b813682cf04941eb86110a26059c67b81e1034e153c2bf8dab001d069e1eb85130012135a0b3c3d70a260024092844b0aa2135a004c1a7009e04940b3844b0aba149400485a117e204d20d3c12502ce06c42254181809e178c20388fa82cf2fc41eb861114f6169c3a88167024a1494004818118b209cc1a9848f071e168461e41818c220f5c53d81250a4a002402785a1026b21844668135105d059e3088cf6826b06a451141258c22169c0d38009024a2fc42d08860824b0a7c0928bf1113104960e28933053e169c3088135009e0f5c0b380090a26060413f87e5024a10d45f888871196204a14fc5a1001109fe26b827985ce357a0c0c4ad09ae0b9c2d0877682cf071430885a707ae173c1068513126604d402780090ea2134413c85a102ce156447488cd105e236c430825d04fd059e00485a102ce2fc4430416787ae071428984d1001216840b38bf11199059e2d386110ea216840b38bf111b5059e2d38611026a0f5c28985cf09a224cc13c820d0b42276422581d90302311412d804d00520a7c167817516ca19f448984b50552059c17687a90a6613ec16bc201094601ba0b3c48505ca0e042cb816701510b3e3088bb7105d0a7e13f8bf1105d09fe5b2867d122623fc5f888d484f3169c308813505c104963028c4502490716308866918e5069e22a85fe826b18042ff8271089501561738c72801300245f888c280132dd442b882517e2230c00488bf00aa04d40e288bb117a014c6bb405597e2230c1eb8009117e069c308882510ae24cc404804f188a093c3ea86a30d2222ec33d8745121a049422a888e801318442d383d7104a215c499880900121d4445d887f145a015444741a78c22169c0d3860284cf209466a87d50d9e15b20d3c61108962fc4461855900a6169c300819f18a2149445d88bf1a5e3354592419f8c222fac2258cf6826b18442fc8dcb089504ce5058b5a80db22ec174887f118a067c456405587ae281450387e50c36001c4b084550e722fd416781ef04f204d413f857f092d014e2ea859b00a6015403681a70f2e17542cd805305ae17542cd80530f2e1cd46d382190266186c14f81510bae099a18fc0b31289099e18f8697087904ce2ea859b00a61e5c03681a7140e1c6c06884d302662a841c48267053e0af439a438989a60d541f0803f11a50cc61358a3e80db1754036877484c30c845c3406d8712099c1e382d50712099c2ea84110e3201b4130835d0266101c2058a1b16e60a7c198862b0d4a2e8a130c261087b168445e4261826609842ea873508221c641c482670b560c7c3b187970a0a1e843ef8c550e36001c027843d1446093c670867b12421a12003c60f195e1ccc003441182661754014871b0b4231521c4c5d50e6a0c7c1308a2d00ab0154036c5a100d90cde154864c863f0cdc099c133063e14942ea87970a921c6c2cd80530e6a09a42f787290c6e07ec3f2820d04560a7c2eb8ad300a90c7e2ea859b00a61cd43cb831f0e360e2430d8da7053e104402a81510432110438c8b210e5218dc2eb828288831e5c2ea859b00a6133c2d483890c360a7c18f871b0e6a104402a82bd04ce0f1c2e8835d02b208640a88da7045a175c14186910dda19ec5e78c2f016601bc21fc10b013510462ea859b00a61e5c26785a90daa08ac099c5a30265) (ReplayFast.packedGroup 6 0x9c40eb8247006a2b241d440eb8a4a03c42d589110616056400482cb058a003c6e3839d07421f3424f85d1045a0104075430b8b2e0da426184c505962ef214bc0f10b5619dc4ae4211845a25720bdc14f11ba149407884930b4e00243048a170c7a05ec03d811315420ed20bdc8e904b60024014884503021824550414f81e217a465285a9029e25ac0bd88db10ba084444a846b057a2aea108c14f02f6236c04582110bd203c465285a902b62aec21c829710ba234429d853d12d61fcc3f487670f562574106803f045a274401c807b0e461c9c3948dbf009e19ec5088637069a1dec1378612852f053c0bd88db12d61fcc65285a90bd203c41d78dd515760ef41d98885112a082e01f803882f717540a787f3194a16a42f480f1063a172c30e817b112a036c087417b829e17a4078831d0b6e217465285a90ba208344b58525017a0a5c10884430afa1c8c33d872f041605ec1cd42978bd2175465285a901e20c742e5861d052e0c2c55f434f85da25a218ec5e9029e25ac1e383d7079a225214bc5d5052e053e294814f11aa168455a430b92d21db4176c49d093e01ba0a7c529194a16a42f480f1011611ac55d814f06d6185463c87290c6e2fbc414414f8bd232942d480f10daa08ac55f85a5156904be1db83a481e304bc5f880f1194a053c294882b12d608942688dbf007617a43f9812f011608446de8abb08720ef40a889d110ba1c8c39382bd0cb2284438680df0e0211f20a7c12f029e2fc4458414f81e23294097808b09a217a46de8473029e24d42d28abe8423229429488a2829f228c21c8c9281e304bc29283f3001218242d38a1711d218f4078814f076a311403d8b690b4a0ffa0c0c96b114a22cc1088894829f03c41f9812f0c120ffc0a788d90b4a2da20a7c0f107e604bc29288e9142e07f40e3860900fa013c233825b086a169c004808b029e0f3c01f85cf045a178427e8bb10bc6101c0c082ed105621746ac81750cfa244c25a82a906390bb6043852710522034647885a83032324463875f0fc61e9445088af10162164413852b02a207b45f787490d1e1a341a7868303020c2c47680f90172190a0c0c8fb05b9053e07884d682630a542938a9282530bb444240f1825e14941f98a170b4e182426880f103fa04a443f85a5026220da094c12f0a4a0fcc50b80f103fa182426885a7025204c646c813113920da42bc4131873e12f44954129825e14941f98a1701e207f40e3860900fa119c21a85a70c7a002404585e3080e04c41e389070b9e06cc106830502521cfc4218817107a20ec68d87c30f0a07b41a889f90e921bc40a7814b0d061c441f74129825e1824027852511d2096c50b8435001210441248129050215a42004129809e022c348868f01a6199434182c30252169411b88bd0f421d6c0c044118b4a22b2200c5a5104a335412489b30d9e1d92098c5a70fe608b434c85ce81e31344097852507e623a412d85a70c1218f450b800901160ed409886bb01e2084e4b588a511662254422821190ba07a62c7850881e3084c49a812f07e614942d386090c7a285c00483b501e2136408940f1860a04bc1f9852511d2169c304863d142e10d42688009076a0c9c07881f104260d0c020825b080222f4412883f0a5a08440f48207040a02cc0b684cd0b2e127424f80eb87be13c405280ea83d30d441d8867d0cfe19543228a1103d20dec08d834d0c7d100609783f30a4a285c21a84d1001203c40f884010b4a210a200c525142e10d436e84ff06a218244fc86f914222af44f44213825e0fcc29285a70c1218f450b843509a200241da80f1026207c429288e904b6022c200889f1012215c28582128803169400241318b4e182403d811281e301040048879111e1c3444780f11a3902ee05d813087ff22ec45e8527117d0fce1f98bf1025d0fce46b88dd063636f42688889106216a4296852b025e022c45587f50ee61edc55d835106b229c444d83b10b4a2afc49a881518c61ae439786550d9607a40a4435989fe30cc1e3835d11120d444188935102a0e8c01d83bd05520b6c35386f308dd04be1ac812f005236f42d08af8879b2aec15e885c86b304bc0148358871f02f41c4c3b704a905261de843702360522097c12f00120e2457c812f001216846de438980120d666de85a111a904be09782e9887a2352097c49318e60ba42968315025e0d4e41781698b422092097cc5706a61dbc3f888a91186221c1a889f90de61be437d893501a61a9c50886371b9e204c350872d17de11d40b4840d081204bc6034353830a07b449a8da30ae2132218dca95119d0bb6440852711050ba624984d105ca10f426882e50a4e340a172c8cd11b6149c46a42e181163072167c40111110b0616089cf07fe100c19f800e8583042448740fd8e220fcc1f780fd088a29ca14fc2b3076e29aa0dac76d06be10544e0894f185e36cc04a409989a2264c2cb80c6812705b4318407d8b5e01f4300827103f901a60028c1b108d00161168817012616a404c8839053e212c0348005107606d455f81b189361f42002c22d012620cc40b8d89013220e414f884b00d21fec00281b11089001641c8771106e12b439f87850ace14d4087883d077a2c841a880050e450a7e3fd8771106e1bf442281ed078e1bf44228009107a00a441d85a90b9e20fc30488490a0e))) (q (q (ReplayFast.packedGroup 6 0x22e4418814f08dd058e0a481628377126c3d1418981c218aa0c2c151044a03720b1c35d078e16ac0b1818517ea0ea40a18bc5124d06160b18831102a218c10e8889007603c40c28b73085e30720c2c2a91172222440a83bd053a0c8416c8a1b0d5a0274328818882c705fc0b1840716222dca0bfc35d078e16ac5fa83a9028607120b1c831102a222401d80f111720ef4154815b11ba0d4416d86a90d9a0b3a078c0f111ba056e1738c1c81e323142b380f10b4200344714013827a004a0acc4f509f20d04184413394ca158a073c1330ae5039611f87e109320774262405997e231ca00ac4fd094a148c5f6805903820804072823f0fc212641228c5b0ec201d404a84eb002903966d68d69009e34144738cf50cfa168432a849313f2209203cc15907c2134c30d85d306aa1d442ca8079070a039459e40798c361d442ca859309a62a843f2815907c2174c1aa800905420a940ad80e301ca039c3b68991092e058c03c807508e1058e0e1833b061216442b2857b037e13e20adcb3700f20d140e1415986aa186c26983e1007e1f9455088d281e330745f880f11839052649a8c3481e303c461a88dd00f61ada078c8b911ba03c4268888906a223140208831011622ac3fa87730f6e235c01a80250b4a1bc437c884b0dce284403d8935125a2de402788150326065417c81590292226a078c08b01e1056645c88dd06ba00e44448025029f04dc37c40f1906216a445c88dd01e225741ae8c3500f62b54026876b102a00e45f78889026e1a52078c8b9113629c461a807b126a04a2051c49f093a02660378200806b053c01a80091882021e0a780350012021c2d480f108d6238a01ac035010e16a40a780f10132028c44d815902b622620acc03516ce028e0ac80a30132021c3b48b7482b3056401480a302c606142d0889f02f72024091885682c70a8c05141598146175404c80870c3a23c2051c14f014600a404588e2814703c404380990b52028c0ac815b87b604c20acc099006a021c0a78abb14e236f42d2884b0ed201ec094c81507661142051c17b11aa14ac01a896f115203c4043809918ae218463e8771041a0f6c46187f10f661dbc45b88490ed201344098941105e142409183f903da1ad435e840d08120d2432e86810c6e028417982870376292204cc52501e205ec0438035025205640148099112621e44468899089a14041a880a31072058c401801102b61b32051c5a31131026629280f1010e00d409481590132028c61e81638b52075a051c0a3013224d465340a38132028c2d18935106d028e292817b010e04a401480f1013205fc1d885a9086e102c5a786cb0d921cbc34183950722168c2d083f101660aa407984c709860b1c0b1883f0b2e028c04d409982f604a401480350a4a03c404381590132069e45b888710c225bc4098941034d02660948029125e075404c889c83ab1494078817b010e00d40948159005224bc15183b1086e0754365872f0da1028605e8219014107561d8896c8133201404c882082ff24d42d1883a82b719545f241598b52285c4748145076a01e41a181d5098e127c0bf409982f60ef41a880870b5203c429281ed0076089404c8597026e1be434a89f915fa315c12d88e8826f089401d8151077a0d4429886ab1422037c5568011013a242204cc4c3098a0aa40b680988253053c444883110c604a440a8935166a2afa094c21702f607b455d8035029e226c1d8835102a200ec05e812901ba022c32d88e30caa31ac4d94129913629c41fc40cf893e127403781fe806b021c2d480f112ba033c0948035010e16a4078852502b204dc24f815b098e0b140f4806f18e507a61ae83c7143609841c2415b893e0d741e380090b5213041b18a1b070a0c8401f8039054d04de3258129819e021c078852502522a840878993127a1c0c2908487160104a630e8aa0819f00d409480870b5205ec0a780f10a4a056c067813715760d646de41378b5204c43048a1711d218f44cb839d081d033e2d4815b0415026616d894313b500d604385a901e2053c11583d3006a04c461a4035829e30741158c3d025205ec004822b0a4a021c04c820d006a32dc09b80cf0b46205a067c50103da168c14086cf019d00d61158035010d04de027825d033104a604385a9029e03c446b812904560f4c4218137026318242e54129901a05ec0a788d7001222c4292882903da04a457e825b11d20ba2094c69514220ba40a788d70012021c2d480f10a4a182450b85cb156e10d41d78a92810f05ec0a780f106360a5c1728609154205ec0988527112605ec0a7831b052e0b942d380f10c12172c1ed817b029e0c6c00481310a4e07a401488a3101a021c09484e7105107a60a7817b06360a5c2d380f105ca182449b4131829e05ec18d829705ca169c07886090b960f7c0a7817b06360a5c2d380f105ca18242e583af0a4a23a412d8a17086a18f40048087101604c403d8113104e0ed45f783cf0d2a284414a41319016053c0bd831b00522284292829705ca23a412d86090012021c5b4813100fa21640f488908263053c0bd831b00121494078829705ca169c30485cb075e23a412d8a17086a308434a8a1107b604c214bc5a107fd075e11586d481d716ac1fd4035852e149448885ab01e2056418580eb098e130c0b1803503fa2fd201ac5ab0716) (ReplayFast.packedGroup 6 0x18dc147816b02aa1de4658416b809e2c7c17385f681df332c43080ef17e22152077cccb10c20b9c2d588510b4e03c442984430b5203fc65d87230e5e2ba42398bd7109e03bc4198155999621841738ae9011316ac1ed8088822f165420e817681ff332c430807b060903be2d2885681bf309c03740dd8b2a1a241c183db15f5005e00b8b5e810709ec020805502aa186c1f1822b1ace03bc2bf8143092d00c64b5889508b622ca017c94d11f2293c1d6402d89f60cfc08f402b846e08ec08b80fe801b06ec006872b01061e54016803100561edc0148799038a0e6a015c18d0f3a0034395808301be1e52006c65702d61e440418795001a1e94017802d0f12062c3ce802b0efa1da43c2820f041219ec39188f103ba1d3c3db402b805600b40a88219076603720c5c667001a1e940b5879109a216a4017802b07c237543d985a30f0a1da43f2879f0f56276c3c0416b805e00ac0b587810316199c0eb418b81061e540c583b70efa06c43db802f11f224d43c287c90f11062e041879503621edc0b582d5005a00c40c6879d0876062a0c6cbf1031906c60b582d501061e540168031005200243cc879d038a0ec40c5c3930d721aa453f416b81061e5400687a5005600b401887ab0fca1e741d8816b0f6e00a430786fd0f32104c10681c50efa0e4c35e8651153905ae0418795001a1e943d587e50f3a0ec4016803108760e6439787230315020e0b5877d0f02089400687a501062adc3c8802f00560f1c1ae871d0f56043c4ed879d026e19b20b5c08311b21e143c4820f0f4200bc015802d0f0205ac25f4083801a1e942d4818d01061e640d8808a8107063430487b705ce1eac041879d005e00ac3c48781042e2c8448c89da81ab031c11640838c2e0632006c2570dc61a0406a8083001a1e544ad820d03a1020e04180d58f5e1e2410d802f005a00c4042c7bd0969020e04287a10f0a020c06a409993fe166425080988107020c3db87a1005e16842978a310f66244c03d8725042a1e32041c7a10c12020a0eec6090b461eca0ebc9db042e1e220e2c443086e03c4004879c83771ebc2ce87a0831b1ecc2d087a083171d3c3c440df887600b4018839a81ab1eac17380838b421eca006c031005e1e8425a86e10c8a020c3d7802d01aa1e7400487b70b421ecc006808b01bd0356042878501061ebc6a383b3126a1df2042c02f006212d437180d50109037e3cc8443073502163d0802f0056062c3c040838106167c3c24083805e00b40188397077225643be40818a9a20f203ac075093101fe45282e7114d018e02780630e4619ec2d1874080cb0afc44c406391e616242f640618d620bfa01ec8b711522184409812311310076021801d0c7600f2021c0430f7d011e24f81c48067165c0194043808607743f6404381021fc404287f500860b9c01a80458c122eda021c0810fe20184031804500ca010c023807f141e0b9c04187e8810b0184031804500ca010c023807f141e02043f882e70fd214bc041cb090de6277c4f587c680ff01fc3e185a50fbd01fe10080ad0f76020c13a87ed00fe0b9c03d87e90f96021411286fb0c6e098469940858ace00d4584407f80fe020e3f8808180ca018c0308047008601142d0863e80ff1f7c0dd859d0fda16a40eb87e901060204105807b001a1f2c3ed807f050a098c04287d680ff037c24d808300fe1a4434980d30caa06343e08b08810b01ec3e580830102021412284fd0aea1bec31b828504c309743e3424580f61f2c04080850bca1784203860901e210e4131847f15e634ca105c5a50f85075e173859d0fd9037e06f81bb842e1f1a06fc045008e01840318065008618fc0418081010a07743f684cf09a21fa43e780df0376082c3f8850703ae002407885750df618dc14282690f8d082e00681d78fb60ef449a87ba8377037c0ee87ed09a21f3c26787e9008a011c030806300ca010c31f82c301a61bcc10587f1001a1f6c1d881bb0fa5037e0ee87ed099e1fa4022804700c2018c03280430c7e020c04080df058619b44b280d314221a4c379820b03ae1fc2105c083010a2c5206fc1dd0fda133c3f48045008e01840318065008618fc041807f010a037c0b6818d0cda25940698a110d261bcc1058b150fe1082e041808103af2edc3048617050a2c2466c85eb01e1037e0ee87ed09a21f3c26787e9093601fc04280df0cda034c35586f305b60aa456185251611037e0ee87ed09a2133c3f48045008e01840318065008618fc55c82010f9e126c041807f0102021404e81d7158e0b6c25482a9158624d429287bb0ade252c06f41d7813a01fc04086ad0ca2075a0eec045008e018403180650086167431f41d781be02b43dd4177820a0b020a6c0f111c102de0a680b702ed032e381893d0286032a0eacadf076a0ff20e2c0a50709058e2f681290bdd056e5f683750886053e2d088a88293203c42e890d112904a6482869c81e330d40a4814f01e21da40ad848c81e305240a7876901e204a417080f102921da40e28128829f233c07888b91062218c10b8935102a053c1d689e10ed619ec471869105ce2fbc46e414f80f63072094c8151136218c45c8a7105fa04a403d88e2829330740a4881501e222e4444816310620b9c46e88c5031e29c4444883111722374462818f15d610744d4814e838b126c4b4414f9112)) (q (ReplayFast.packedGroup 6 0xa140db8132812316741ae8c1b06462c9c09f401781de0fa42ce85e3002e182c0de82ee802f167442b80ef07da0fac19684351836037c1e4880904520d742f2875b07d222fc084819715e20f1438182a1070622ec037809d015e044447a805f117a0ffc6a782fb036216d43c98963118a106422387870e46005c05a809083631c1c37f8913129a280c19b8b50832f167445f8c1b07922024114887f07821bfc384894d142200444568b0112c602bc46288f504d22ad42f741098b3a22fc60d83c9101208a41ae832302120e0443f83c3078222b42b0870881bf03bc1f4859d0b66037c1ba87d912c6318206fcc1b0b3a223c07785b301be31844b188ad12b2202442b85090c8a1c245ea40df983625642ce888f1012037c0e6885682d703bc2ce886d045226b44ab413f917e22b41e488090f260544114810910fe25dc1b34109854a2bc2082c4a309f103be19a80ef04ca03d62ce889e81df0cd42ce889f06be0bd420e840301e60ff421a8adf005216743ad88c5139a03bc28c85170c3214340f58583027e041445688bd075e21b46598a550e461c8433d872f0cca08ec0c884e1032a065c42b827704362d0c5e7816d03c60f54007888f0e620c9c1bd80bf05160222077cc1b139a00a417a85b30c3e27341af841d07fa16cc24580b101e9038e20a8c2a81bf20241dc888e80f32f641fb82011a9e01ba03ac35f021201d41208145130e101420e82990b3200543ba4075821200a403c80df1a52069403a40df828a343203cc35f00ee291429f4015802a31cc49a80790b4e16ac00a82ab01be01e42d385ab002a368c15540df81c6169c077807901be03c20b2c2bd1159038e00a816a80c30a2c195804b80960182044c0ed01c5005617385a70b56005403c8a7101e216a425c87230cf6059403d8935031a02242f3888c831b0adc44840898e460b9c33d807b009e16ac49a81490e4a19542d380ef01e202242978155136a26a43938a110e46101c5868011100505560aa887881130b9c03c808882cb169c07880ef04d2169c07882e70b52059c2d5801500f2084c07785a701e216a405bc5a5016d056e12984da81fb22fc17388c2816f22ec4128221107d01e605b861b002a03bc2d380f10b5616a407e816502b62244450880b017a01e425d83891101056e05b861b01fa059400a80ef0b4e03c42d5807902b6207c410881d0ff209a41c7415b816e01e430d80fd02ca03bc2d5815b111e2024516887e82b716a405b80790c3603f40b282e70b5616846d040fd80aa02de5f88c730b4e2fc42d480f10b5600540ad8d2b0e4619ec0778bed0b2a03f413680b681fb18cc2d38bf10b5203c42d5801502b634ac391867b17da0f5c0778595070a31cc05680b78f3e1f9c6d64043808602da006c043001a03f2050c043001a02820c5c043001a1c42033c00d0086019a0bcc043001a25d20bbc00d04bd01ae021806a827700341bc4139801a117a047c043011d04ce0218258822f00340218662821b010c00681ca8203003453640ff801a1892076c00d0c5103a6006804311d9038e006804301d1012e021804a81bb010c32040838086189a036c043122d005e0218178802b16a400b89c1082a00544e385a701e21654036807915f60ff462a84350b42311a036c0150b52005c4e385a704fd018e2d0882c802b005c03185a9082a165467383d713821db44e385a70b2601b41b683d9002a04e410f806f0606017c0998ab2802b169c2d585a90b260c8c0fd820d0b7600541a48b2a80db005c4e38c7280c70f5c4e0806301da01e40418be880c716ac2d489c1082a16546738b3707ae164c01f80e3165a2bec1b68cef04f6298200bc0ef0b56169c078801700da24d41ed80630162037206fc2bd0545037618a818b17d902c620e85e5061a2bba055c2bd0ff501b62d585a9002e0f6c03680630b4e03c402a80ab01621dac5c58167009e16a4391867b1a12169461b40b1822e0432055cd9f0b462ee2036c5950836260a031c08b062a31cc2d380f10b56022c5f680ef126a062a00bc5ab0b52165407f80b100da005c2a282d100c6144405581d5197e31cc100837f053601ba055c06d002e13bc57d83070162151c07f859501560e1463985a90b26037a055c5c103f631ca031c0b100da005c13d852501fe16ac2d480ef0b4e03c45ec8cef06062bec27780dd00be040469080ab175e10d4027806312f220e441b89671081005e03680b10b5616542c9813b02ee2f640c681d507fa13cc0f9801713e906362c9806d016205dc60980ff15f61c120bbc5950b2614443b084f5175206fc2c689f30b1504ee2ca8593027637041fa8177182501b62d480ef0b4e03c40c6806d115e21f445882b304d226f20c6c0ff02d716ac5f6406d81fe03bc2d380f10b5616a421d806d119a221c60688d51a4e0ec424889b1040626f20aac2bd100101b62d385ab0b52168403640b181fe169c2d585a917da0c5405880ff0b4e0c542d58bed01e2132c077816b02aa0f7c0c5c2bd1b5905ae2d380f1087616a407784071a561c8c393872f142227a4464829f12d5055607f85ab0b52169c2ca859307020f4457d8ce881ff16a42ca859305ce022c20e89cd0b722b6457d821f0806145409f40ef8b4e03c42ca8ae919962184173885d0a5e03fc02780ef0116271c20e89cd042a16e43948ad90f72) (ReplayFast.packedGroup 6 0x20bc443804d06ba043c0c1404d800a134444388610456204c267849317da01341db835f015a00240788065039901361158813000a1344443882f1186133c2498015030600244818dba800b051c0bd8005015603f42e585d1041a0134115816b092605f40c08813025a1234035892b0052126c6dd412d905e21844618493110e060c004810f12a636ec5f6812d093627fc15481de830722dc33981370df219b44fc84a70d41060624985a11012209403c848d021e21fc086c8ad026e0d4437c869513f2175c14940798b42215c4048bed021a01e20bec49306be0d745f6811500d6168403c880910ae043600480ca80d72fb4461881310c220bc035800901e201940f3406b9026218405e88a90ede22dc01e896f12820ecc284840d07f21ad435e834906521974328868105e60614104810d053a060c03584aa82d708ac00080de822b0d745f6835f022a00240788079110e204c43080650d7d01e62d0880900f2209208ac49306ba2fb41af81a70b422024065885681fb02ac002817b022a03f41b881fe81fb05ec00280ab022a03f20b2c029022104561ef83c707ae0f6c1d7811500020aac0a1c029004d04561e38bed07be0f5c2498111005203c415585a1022a2022088c3c717da0f7c1eb83db015a16843c788090222215a07ec0ab028e03ce0678598815731cc002c17b028e05ac00280aa81c321142d280fc818b1b7441240ab88d6084434d809b9a5a07c4182860901e202ac2d28165101100160a3817b08d605ac0f8800507be1b5409885cb041a03c406280e10bca10743d884390135038606383df0bba2dcc1c18b5f01c20b2460c40c5828e05ec23583df026203c436a820d0b9605ac0f880051a5a10ec04dc59901e20f7c18282e7093e127424d80a5011627441c187230e42101c48385dd0cf61a0c0be804f02861ec41f880f3182e031404d417d951202cc04d80f307e21ec20b5c005028e028e051859882a707b42b841398c422252077c351085626d2019c07b083a022c1fe8033093627fc4fa4033883a0752006c803138a21e2002c14706ba05ec00683db006605b41ef835f08d61e7c077822d000a17342d286090fb2215c4f380f081df05ac006407790ae21743fe88190b12063c427400d86ba0d7c2cb814702f611ac17381310ba203c4575820d00ee003403d822b009e1dac527836f0e461ca433d86370bce052462580e799ea081439b88050ff205b40b88b4b03da131412585250272039a049c89f0e3e215a006c5d1041a11ac09880f106ba0d7c1b0859705ce12b4696822d0fe6024c44f8857104a20fc66a88ad01de00340b682d5150d024e17387f301e202a42d285fd102e2e144218073034501de1b9817b028e17941b9837702620d84054859705ce2d7c1918093040201da049c0e50356070428f4077815205f42e8822d05ce1fcc27e820d08d604c457580f106be0d842cb804f0ed6293c39187210e4a19ec3328655012623d42aa807702a63024079823b0322047c292865f1a21024e182809305bd05ee00b842d198d05be32a86b882d70dc41004147802a04760a38017002a217c2d888970b5a2384663816b084e22d415e811c82d7005c00a8cc70b62225c2d6859512b2204400b885f11c20bd46898a5f0cf61c8c3a5857d086a0ff44534147983e07ec4ac80150461050e475819c815720cc0558838827f00541da800f18d233da099c84519ae0602093c2f1090102fe027826315ca25ca006c2690baa03f43ad843b0e9e1c5c4f387230e421ca405f80c102de05c439786830c6e0aec573815b050a0a041c8804f028e094423c83cb113e00341f888bd01e634c44838c090241048e456816502a203c41fc80290fb104764ac8810822b059442b40cb82221874014878e80f32fb42d088bf10ae1dd4462861d14be19ec34887230faa31740278435036a0dd2000c5a104562024026882510ae005400087e5115a04444478aa1078e1cf430788c5022a1c0c162893d019610d40a18a6f06c6317c2368a1b00f2013a08ac5a10456202400087e50222223c1ae87cd093e01bc0f44111915a059409180f10052227a084c80f112a2294494885c81df2c844f18b4281bf00542e5861b140a1082056c38b034d02460938432802f005c2d98c1f045e005c2d98ce2802f306c4ac859d002e109c456809101de223c203817a812316740488017084e241c0d98c1b080e03bc1f480ad086a0bbc4ac859d104a089c45f8cd50b5e22b41ae875b0b3e166c404879302a20efc2da825b0e0e1c2438586070caa14c450881370c6e14942b6848310fe0a4c18783c502ee04cc08e8541074d02b62ce88ad015a263440440ad92b2306a048c59d002e109c20380ef07d22f8446282ef0b3a31742ce88ad18361c9c5088201015a20243c989ee811319544da40178b3a306c06f83c91012179400b8857021202440448963115a044412d8d19047e070432584e90a3d04462ce88bf077e2092044c59d0212215c00b8c1b01be0f24404822906ba179427e875b01de2314134874b13ce1c8c390867b12fa1b9c103826f016a04441e1836d11ea22f46de82fb05f213940e4815f0111044640482290f2616d2084c59d10ae005c60d80df0792202411485e50eb603bc2cf859b0b66145c28688e517c2045445e88ad0f26231417b815102d609a411988df0506)))) (q (q (ReplayFast.packedGroup 6 0x10e13483048083098c027403380f62edc0278609163d00660bd8bf10006001417a8041176e18240788061196a05ec0018041176e182407882f5000a018429785ef0e46277c25882a90e5218dc3938a110e5e19ec036801900f60d7c20e803307fa0ebc1ed8435083e003200cc00502f6000c0208bb70c1203c417a80610a5e17bc391867b0e5218dc4ef84b1055201b4145832b0e4a1954390868300f6013c5f884dd14e2006440288090e6e01245718aab0496012a00cc17b17e2000c0208bb70c12001407882f500c214bc2f787230cf61ca431b89df09620aa40368a7100f6013c26e852f0bde1ca431b8bef02a21c8c4ef84b105160cac3938a110e4a1954412873b1042207c5558049076602ec1258043003101b65db860901e201ec027801506ba0f1c1d480b30f3e2f3c6248ba080c301ec0278bf105ce22bc0308b8b12ae0f1c01988a080c3202c45787290c6e2fbc413404182f62fc40028d09000601045db40498e461c844ef8665096612c411b823906560a2c0e4815f01f603e4074868701fe012417f404183e205ec30480f10a5e17bc39486370e4a195406289811aa21694187817b00061374173875b107e20241118bb70c12185c0788cc503e217bc391872913be18dc258815b011a0182001c17b05ce00540028bf100da182400183bb04b6026c5008040813700541ef893f0fe6251c0e780c5041a0c146848083837223fa020c00502f601b4001804d002a2fc41dd825b05ce00d42ea804100f63112020c0e103e2020c2d280411011020e0f887fb008303142fa8980800705ec03680030047182402381fd00fa09c448f400382f61754173800301c203140f6808b0f62073c0368609008e10d401a804f0bc6101c0118d8709fe137c12482dd10ad008e4c086f30dde1b5c0118116800701b40bd8609008e07f40e3800505ce2a8426b82d5086a256c106838b17e2022c01a81f500f6178446c804f09fa11642f18407120e06cc001801d9192217441581a91aad000e041800311761d7c4638d8f0037045c3774003800620a4512885a80070bec17c82f701361cec3fc8819022e054412e86570082007406e818b0036194c05c8003013e035a04dc9d3046a1bbc39b8116810722844518821046a2012036c17b010624d40bd82e717e201b4041807b011600142bb804f01e200d404d89130e4a085204dc0f11202013c1e3835d006a005425882a904fa0ea421a80b314aa1c8c33d8d550ed61e7c62a8b851741020e0bd8bf101e2022c17380050f6207c421c808280db05ec078808b05ce00d40028a7118f61c8c36b867b13be026c03d8935120212c4259832b0516356402780f100da228c406882903da177c458406d809e03c462a876b0f3e13fc5c28023174233740368818813705ec1738005010731ec3928655006a175407081cf130213fc62a40778226013600a800907761824173813f160618f2023c015071a25c2020c24d01ee2b6c141401b8106037434f80ed057202d4520401786a2152a002c0170036331c00d800509a2133c63980410b860f5c1ef81f1139a1ec45db804c8083006c00284d1099e0bd40238c73002a173c30480f103de07c45ba80e1018a07b402083051b1201dc03483ab013616943d8835d10fe202459081370e4d01de63980150b9e182407881ef03e201dc59083cb0f6101de13487230e5219ec31b8bcf0cd60a12039c87f16961b3c012404d96ea038463980351402031402685a510fe202466a8351077a05442b883eb024d013641f883700ee1fea023c005003631cc2e289cd099e134400a822d009a011c2f180a91a5a1ec40628b7501c231cc203842700e607c401a855f0d75011e00a8599185e127402380a5170e10bc1c1404d86ba0a242cc401b814600144ac801b0b92033c26785c309a2013403d89690222124a026c3c707ae02ac2498165009902ae3cf89cd176e178427e80ac81472564051801b06e227ea051c20105da04742cc401b92b2006c6a44033883a1ee200dc00509a2133c00d8033126a00542e780cf022a24aa026c0f117da013c02685a11026221c61c83b70efd0136404882510ae21fc611812e8067005400d85cf000a033c26884cf002e0bd403d86090c2e013c49a80f101d61e7c3b5806b006629c40268a4f061e1c8c39287270cf61cbc32a8a110292081c33780a306de02f42f380c11012200408d83b1055e019a051c015003603ca019c01506be00ca026c0f114e224d403d804f05ea1e7c0558a4f0e461c9433d865502920134292876109e6241c20b404d80d601342b5880706a2200200dc005099e134400a820d0b8a08ac00d807b139a2edc2f084fd015a0d7405140ad809e2fc4055c06b006a013440488070e6e356c4b588050ff22004401880d07620d444da84370abe07b417b82f9089e1bec093840d0c6e052c09d80e8809b01344598895027222141d88c7e809b013443c887b103a21f4284816f13a501360268065111a222c40f8077831e0fac0a9406b80ee2152032c90d0cfa19544da89d31045013642b806b111d006e11580050b8a083426784d105ea124c02685a11012209442b887f007601945f680bd076e01ac00480f114be073433f843506ea006c0da830101c501ae4568351024501962d0887f104a20241ae810f0219013600284cf092608ac26888c31026) (q (ReplayFast.packedGroup 6 0x16fc5a0405d80da217440c885500e21ff400a884f00d60d7402e89031b0501b6173886100020b9c0364071926a0c1202ec351026e1be44fc404b80060fba024c60f002a044c3118634807b024c4474037802a134455b83cf058a183c01b403b97e2002a00bc53702e22792005c00b002e23dc1ed84d301bd002e4178861007623340ba88f710260874443803d00c20f1c00588e308422d0c212867d03c2244c47e403d90c200ec46688f710262264516882e8077005c3f284cf11ee002c06f83c70555005e01d83c7002e23dc005803f0072043c2104039802a00e438189f109a2122201dc03b0016238c44c801711ee204c00a88611b76254c05e849b007a134444383b704aa272c454403d8936002c47b83d7113200542e8822d007a0124072403d89ba002c4a9886111c623dc4098015009e243433d87230afa18e45ed819b086a0d7c3b6868b00ae01ba01dc00b1872005c46d88f7118618744788dce802f002c5dc88e28017002c5038016803b0c2427b401780160f6c01d8015002e174447b88cd1186236c0258009116e00a403f882f003a08b4038803c8097002c1ed803b002e28141b2403b801600ec3b48c3c807700ec307800b001222dc014807f10262504025848d11320ecc3b8820d10c2142435e8651136e1d62025c00b045a1dc201dc8f10015005e00584d3002e315c26882e2802f002c41784d1119a21840ba84d311b6230c00488b7005201fc3b78217007625bc44c88f7002d00ee47b803a807b218410b8175009e341c510403b801620bc430821709a6236c0f684d1119a05d44618009128200ec0388c3a807721840278a2104ba1faa00ec89912de20bc430821702ea22dc3b780179026250401e850907f2103418886b90d7a0d2c4b28681030e0282005c009116e00a4443800b002e25bc44c83b1105e00ec267801c8077002c30780150b960f7c00b8899001222dc44383b102850076466812b0d81005e005860f002e0074292854f0aa2003c0fe8cf704e604d4027401d8016005c466860f124a01f4234804f10c220bc46185a51092338446c82a90095005e30784cf0a921c7400b89250e6611a41ce82d2802f183c4af400b801223dc4098017128212b4005882e802f236c44388f71186002445b8813077a19cc014807f003a235401a8c570ad61bc437c86e71422005c5bc401d803a101c46688f71186236c00480290936154c6e783d116e625ba00ec8cd11b6221c00488b7003a00d462b8089001223dc01d401d91ee204c4438009003a00ee366872c803b20bc01d88db001222dc1de867312ca1aa416d82a90f4e05b40fb4019803207a425084a30149006600c83d1003a1c5200cc009005202bc5b9805d062e31d42798ccf0aae07f400780c912e1002e1128009116e221c1de88db0ce600a403f88cd0016139c203889900322dcc32d829d19d5036609c88b28003133c00081fa81af22bc0658890819f000c1ee40cb887610dc078802900fd030615180c101e210ec5b340c185461754014807f086e2fb205dc51b0bb502e645988230a3a322a05bc5f914e102ae268896906be193c17680cf0b920e1203fc0d9115202e445180b7114a227c410807f0012227404385a5107601ec02784ff03da15b437d863710a6097405540b980fe036402288a8816f227c173814e80ff227c0a7807f17e2227203fc89f0b6602dc03f814e816f02dc06c88a8816f214c0788821042e09a43d8807b126a013c4028a4b17de1bb444540b586622a344d1406196e6018450d40af86ba0f1c5b9878b086502b651980a881572fbc49a8804814706540c9818a813f315c2498d6906ca1684133409d8b422fb46d68d6906a6032c03c80091ac203c466287548123213c400887907ca21f2013c31517da132c1d880270b421f64061408d8cf633d2036c19910c10186375862a800b25e45518a888007000c0028d68803b16143154005800600141a9401994362dcc04e85410c550016001817b000a007400c80350087124c6b08c571449006600e80190f36000c0bd80050086281c6b081750f360184371868114460824027800717da368405e8da280c3183c6b0817518e600544f584b50a4a0aa44928601028a012c5d98da0809700541ae83c707522f1410040439ac205d407886d903522d0a00ec01d00321e6c001817b000a0bd46398d61008619f448989eb0a4a012c28780af1941012e02584f2808705d400a890b1686096c64680f0803b00643cd800302f6001417a8c73092600746b081750f0e03c401480090222010c27c81050b2e12840378383070a0c84048404398e613f45128525009613ea00ec003092607b40bd8019000a06440308049003a013c0e08523008631d41918bb916e603c40048a5080c331cc025c4a105ad0076001817b000a0bd427980490a4a013c09a81910092013c00e81ed0085012600a81ab0f89010e12782dc8033000c47b817a800705ec001804502f60b9c00c87f3000a24d40788033860a02dc0b3401982f60b9c2ea800500320384464807b006620ac6ac867d122612d40ba885c806705ec00185d505ce00640708bb70c1203c400288c9006601ec027826317e225ac15484af105608940218a550e4619ec5854043886a2fd4618403382f61754173801901c201ec0278005003900660bd8003003200cc021804501e1) (ReplayFast.packedGroup 6 0x183c3ab80848087001c02780c104ba085c00582e70249008e007800900320304010c0450015003e003800f0042006444a8045123900661e3835d0042005426b813112ba0064016822d0f5a0792010c009000e00543a9860f0a8601244f6860106ba0f1c0fe81d903a60d5c189878b0a1d003e0048007002a003c005801d07763114026401d85ce182426b8aa0802722c41be8082801f003c00482a2801f001c027802900d6288c0108678800f001c173800b0b42008a003c00f0046004c0038c5700f616946c340138b4200ea003c013001e00d400e8007008e02e4021889501b220ac4b585bd13d60ecc05e802900d611ec3704043803a011c5128353003a011c512807b0189007601180070026003c4638043006a015406b88af00a201746c785a50de22104010801c80a3004c011800f118e010c4648051008d0156011800f0026231c02188c9008e0024078805184d22e144134043802609e40114039901624d44204023802622ec2d98023029a0024014806b000e00e41738a070016030444788ad10fe008435a8bd6807316cc011814d005201ac00480390016001c060800f008e22f445688bf00421b6c47f88248073002401480070026003c023801500f60eec12d8213117a20fc10780831049008e007801318a9001e009800f0046001c0788c5500460b9c2d0800a8047014401c800f006a010c005807b03e2022c0358013008e005401180f108721c4c0b38d8b1642364438b84ff063e01c2011c0430046002a028c00f0086002c00980231059010e00780350026011c2ea85a10086209201cc013001e0024031803a803b01ec0054013803a13f4009800f00a6002c01d82e7011617942f0803500d6101c30481f101e210e42f6807d0e41007600980550072004c007803500a201d404580870c1223c400e81f11a5a1aec1d885fb157a03ba043c00f006a004c02380f104d2033c0e7405180a201ac007808b00eb004c6394051802601442188c7280a3004c639835d002601442ea80f1001e00d401c801303e210e42f6807101c1014606a8770807300ec5ba8013801e01ec005801307ae014c01c806b069e2c3a01cc075001e004c3f2800901e2011c01c89d10e4a195402887230cf6021c52f896a810f011c009800901e2003c3f2803500722744392865504d2274c067882880eb01ec00987e5126a1e7c00580db013a23c201cc3e90026002407887e5126a003c22180390e4a195402880db06ea04a4449881f170a2252028c0130fca003c01a8051103e274c44a405180261f9408740398026002407887e5001e00d449a803f02c600e4087401380f6002c49a800f008e004c0788001006a1874043805100d60d7c03a80ab12d230bc55082ed093a033421f4087916222cc411850104d21bda028c07b0026002c00080f1001e10e44e880210e41004e49a807b001600a4035801300a2021c02d840b001e00d40608109011214040b088928113042401086f10599021e028807b0026003c01a802900d6002c49a8047091a014c06080210d6a1bc402f89d30211017e3fc8509103d014603d8013001e00d40058935116222cc41181ed00a223c4246807880a324d440388b3008e21f404b86f30e5e014402dc64b05da00b2028c0c114b22232016c3c706ba024c1c282a7051a05fa00ec435016d004e26785490c1e32bc19c81c2801f003c0568013001e00542764013801e09040098015001e28cc3d681a5012a080400e890718e5007600a800f14661f143d68095002608042748cac8027003c519801500261eb404a8246802700740098325062e13da009c00f003a090c009401d801e28cc054805b0705004e007864700bd003e00a800f047a04f43d680130152042c04a87c50206021c028802d008a23d42178bad00390146028805b870e0f6c1ab402d801e00543d68013012a3282009c00f047a00544ff835f0f5a128c009805b02b204f4043811f005a2eb43a980451b39003e4e180150f5a003c0228088801f00540548599175a02246988907139e003c0a08ad7014e0482044c089033e002a049c3c7124d022604489c30151022600a8098810f1c54582407f903e21e4012889480431a0c205804a803f007c01081f880e31c9432a82cd03e101b605989aa80d701fc07a88a680bb233c01488a0808f35a403588630012215440c80710ffa00543a185d505ce182442e806d07b6173c106805d008e10d411681ed02a201ec5db884d010e360c4e98d6b0bc61be437d8407142218dc52b817717dd017603588630c12005403683db0b9e01740388609002a08b403d8bb700ed01b6173885d00d6218c304800910aa00a4429805d10b2206403887fd109e135c2738aa110a101ae02e88591032332c43082e710ba00ec42a85e900d6214c460872313be05cc39486370e4e284438780710ffa1d0c0448407120e06cc0368bef152e295c03d826b0202094c419408980ba332c43082e710ba00ec42a85e900d6214c46087250caa216429788191352274a035cccb10c2215c20e808b00d60f6c05882ea80d7332c43082e710ba00ec02e807100c201aa03ec683009501b6431881900e21ff43b58c2d149d01ae2b3807100d5017602e8ccb00750176036885d103207b4038803f0ffa005442a8ccb10c2017426880390ee20f6c0988851045a218c03d884d0ed6))) (q (q (ReplayFast.packedGroup 6 0x2c01080130012001c0278035002203c430e801d0046256c10680470ed627943768175171e1fe2011c00d00220004018800a803b004407880030042000400480070072232467689ba8023000c0008009002200e406b802a8023003400080030016004c014806b08160024003804f008e003c1c580cb01221354197400d800600840008047001a00741c5800f0071003600380470f3e0084045806b00060004173803500260024078876b0aee10e44f28901001a00bc0ba80610d8e1fe440e84070021000e01080010026001c02780031176202c67c882700460b9c6b04023918e00d446485f51b19000e011800300d5008e01080010012001c00a8029011603c4005833d00a60834023876b007a1bb46798539019d000e1f480210f3e00fc4128829004620ac02184ff004200d40238007009e097400080150b66000c067802d16f2053425886e9003a0aa433d806d1275010e01080350002001c04f804e807f0fa401f802385ce281c011403f8006011c010803513d600b60108001000e013c36d86e30dce1a046aa8d59144e30da010c001126a00b401e89350f3e00b40008009000e0b9c5db860901e21dac0108b8a807b004c004800b018200c4014806b081600de01b86c3009500de0238013000e013c33d872f031a288c02f4031801203040064023800e0024078800b0046013a016c01506ba0262015c013104e220446480431015003607880070ed61e7c006402193c60112006cd9b0089000649a8001001a0d741e382e7091a005402b802d07460b24037400d80020b9c01080130012001c02780150b66225440f800d029a18240248035126a23c4401807f008e1bec12e8c4c804f139405184e2801b0084000881f17e6004c1738895000e013c023821704c6005c0f680b50bd200545f785df0d221a3c346806b01a619ec332894d011618c454488f3146e0ccc24d816d0a4a03a426286610ce21344015887902ba1a82000c02100260024003804f0016009c0008879018224d4038824f100622541de800d0da618dc54b881e80030004013800b001200c430e88d9006e005401682ed0fa100de0788007009e0024011c5a1004500c649a802900d60004018835d078e000400580150302173a018c79f0016004c2058047000e013c127800300622e3c3fc87d50ef500c6003804f0d221a3c33d868313562a8c1f740278ed2009c038848c804f1da400588f100e201e2010c07100420d7c1c580151206002401480f10026001c0458c57006a187464b88f10e4a19541668492804301c4023802100d6001c49a801301960e2c0278027176e1824078876b12a21c8c39087250e4e19ec39786830caa28440a4803d0a122b8c39b803102aa0ec41a682af06f6019a018c0470026001c02789510e461ca431b867b0042126c49a801509a21e7c07340278042001c49a838b00120054005802700f20122013c007126a0e2c004861d11e2009a010c935002600841d9880d0ff201c44b5803710110086010806b0026032c1c58009000e013c02380bd101a01c401880c30ff200de2b384ff006a274c02c86f0804301ac00981af0d7a1a04003804f008e1e7c4d540138012001c027801500a2034441180631166004c44680470bce19ec34887d5001600843048055009200d42f088f109fa019443e402180ba0134023800900c622cc003804f104601440688013111a179c33d86910faa002c391837d01e225e418c8a710846171c058401380ba0144068822d000e013c02380091046018c4598051044a16cc03a814d006e22bc00986a3049e008201bc5b300ea0534004805101a200fc01b805a80eb011c004882300c622cc028822500ea22bc5e8878680eb0024003837d00c622cc41181a111622e1445640638012018a038c2e700030004005406385ce0c5202ec00903f607c202cc0031a7501563048bb7003901460048807126a013600481f080931fdc37a4043831e22ea01cc881001200644648827115e001c02785b319f200e40a684d71176010c34986551a1216842328ad50016149440582b5142d010e0f68007009e2a2c57e884115aa202a01cc827008e085c003804f19f2006446481ed001222bc01d8ae715fa00e201dc0070dd9006617380191ac1008e456882510120bbc62f401987160024023800f00310026003804f00760024078801507ae010c3f2861b0b96173c10680590456011c3b58023008a19ec3918a55086a06b42d08374808b001c027804716ca2a245588cdc808700ec0218169042e011a021c05903f6010c61f803a808700240038059008e08ac027803b01e201140218b66808b001c02780470076002407886ed0faa05a2021c1690b421f54404808d0d21008e30d895b13161f9401d85d5009210945ba893503c20aa46b085d5000e013c670835280330b9c00c88f70f3d006617380f111ee0b9c00386ed1b5a0b9c0058007009e2e3c18a400f801e008c00c881e8047003c021881d008a0f1c00a835b004501261e3835d07062dcc0c4806080470114004802900d6208c005840b001600d4003804f105220ac1a88022808b0b9c1a94043801e207a011c5010175007600380150c1201da007c023001e10d40ba8009000e013c02183c7003a25c45fa800b01660aa40228035096e1b8c4ef86810de6355c231829114523552022c175002a) (ReplayFast.packedGroup 4 0x1a542d18a11001618244788d2d0bc6032c20389e90d75001600280011a1100160068001000e12b400289310015001625680550007001c02780470006006c1c584ad001e03c412e835d078e00040068013002a36240b3803b12aa092405f86750cca1fcc00f8aa70f0e041c39183e70cf60ac4156808e800700040108841000220fc00d8837001a21140238007009e09741ae8013002a3624034881703da16840058005134604641e5806b1206001c0278001001a211439f8013006a210c6c3800300490016023800d0026001c02785b30d221a4c346867b0caa253401280050039008601085a51049008600d800d0072310c023820f000e013c124825d0036003400985b315161a44346867b0b4625342d2800b000a01cc00ec14d02ae00d200dc01b079e000400a801d026231ca00ec01b008e00340008007009e1344639860904ba256c1168bb70135006e006800101e2006c2688b750066038200dc00101e20d74006801512ba08b43f980c70065006641f88431b0e006c6c64011800231cc2ea8d2d000e013c078800d0002004c06580c50082038454c85f1185a1fea006c2e700162dd4000c9350001000e372802680030024009800100060034005801100320074014806b0816030401b401d801a002c0008003002200640184011801a)) (q (ReplayFast.packedGroup 2 0x5c54c87250e5202d439f883f0caa18dc5a58119049604043068178800b001400680010006001c0278009005204cc035800f0e7e020441f88170b42002c3048347006a178c2038018801f00340008003000e013c00480290266011c124800f16960312007c005000e013c014800d0002000c00481330026) (ReplayFast.packedGroup 1 0xc00081da800710b4000c0030002001c023800d0026013c00280f10ed6004469680c50fe6032c4a8821703da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1995314 : (runProg 6 (evenMask 217) (s1995314,get4 s1995314 0) p1995314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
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
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h52 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h106 h114 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1995314 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4020,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R Z2326 u125 125),(R Z3259 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4107,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R (R u32 Z1609 32) u64 64),(R Z2460 u64 64),Z3579⟩,⟨Z610,Z1880,Z2755,Z3859⟩,⟨(R (R Z949 u84 84) u91 91),(R (R u106 Z2164 106) u122 122),Z2896,(R Z3945 u84 84)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4039 u84 84),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u32 Z1386 32),Z2363,Z3317⟩,⟨⟨(R Z447 u42 42),Z4134,(R Z447 u42 42),(R Z447 u42 42)⟩,(R u106 Z1721 106),(R u121 Z2531 121),Z3645⟩,⟨(R u70 Z668 70),(R u70 Z1949 70),(R Z2804 u114 114),Z3882⟩,⟨Z1035,Z2214,(R u58 (R u57 Z2951 57) 58),(R Z3965 u114 114)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4057,(R Z190 u84 84),(R Z190 u84 84)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2392,Z3375⟩,⟨⟨Z493,(R Z4150 u114 114),Z493,Z493⟩,Z1775,Z2636,Z3735⟩,⟨(R u71 Z729 71),(R u71 Z2000 71),Z2824,Z3908⟩,⟨(R u70 Z1093 70),Z2243,Z3088,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4075 u91 91),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u32 Z1537 32),Z2421,Z3443⟩,⟨⟨Z556,Z4166,Z556,Z556⟩,Z1831,Z2716,Z3791⟩,⟨(R u65 Z830 65),(R u121 (R u106 Z2098 106) 121),Z2856,Z3928⟩,⟨(R u71 Z1156 71),Z2266,(R (R (R Z3206 u94 94) u122 122) u125 125),(R Z4002 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4025 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1346 u25 25) u59 59),Z2331,Z3291⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4112,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u1 Z1644 1),Z2466,Z3602⟩,⟨Z622,(R Z1900 u69 69),Z2765,Z3863⟩,⟨(R Z974 u52 52),(R (R u106 Z2169 106) u122 122),Z2907,(R Z3949 u91 91)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4043 u84 84),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u32 Z1394 32),(R u106 Z2368 106),Z3321⟩,⟨⟨(R u106 Z457 106),Z4138,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1746,Z2560,Z3656⟩,⟨(R Z682 u94 94),(R u7 Z1962 7),Z2808,Z3886⟩,⟨Z1045,Z2220,(R u121 Z3027 121),Z3970⟩⟩,⟨⟨⟨(R u6 Z260 6),Z4061,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u32 Z1482 32),Z2399,Z3384⟩,⟨⟨Z507,Z4154,Z507,Z507⟩,Z1786,Z2644,Z3759⟩,⟨Z746,Z2011,Z2837,Z3912⟩,⟨(R u7 Z1122 7),(R u106 Z2253 106),Z3098,(R Z3986 u91 91)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4081,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u32 Z1541 32),Z2427,Z3510⟩,⟨Z574,Z1841,Z2733,Z3805⟩,⟨Z858,(R u121 Z2106 121),Z2863,Z3932⟩,⟨Z1176,Z2276,Z3211,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1377,Z2345,Z3296⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4126,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u65 Z1676 65),Z2483,Z3616⟩,⟨(R Z631 u69 69),(R u6 Z1920 6),Z2783,Z3874⟩,⟨Z1004,(R (R Z2191 u41 41) u59 59),Z2911,Z3955⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4047 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),(R u106 Z2374 106),Z3333⟩,⟨⟨Z468,Z4142,Z468,Z468⟩,Z1752,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3670⟩,⟨Z709,(R u7 Z1977 7),Z2812,Z3900⟩,⟨(R Z1056 u69 69),Z2228,(R u121 Z3039 121),Z3974⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4067 u91 91),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u32 Z1492 32),Z2412,Z3405⟩,⟨⟨Z527,Z4158,Z527,Z527⟩,Z1797,Z2681,Z3763⟩,⟨(R u32 Z758 32),Z2028,Z2841,Z3920⟩,⟨(R u71 Z1142 71),Z2258,(R Z3102 u122 122),Z3992⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4085,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1575,Z2434,Z3519⟩,⟨Z579,Z1850,Z2745,Z3827⟩,⟨Z903,(R u106 Z2147 106),(R Z2883 u64 64),Z3936⟩,⟨(R (R Z1210 u84 84) u96 96),(R (R Z2299 u41 41) u61 61),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4011⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4033 u84 84) u91 91),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u32 Z1381 32),Z2358,Z3304⟩,⟨⟨(R u65 Z412 65),Z4130,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u65 Z1685 65),Z2487,Z3620⟩,⟨(R u6 Z647 6),(R u70 Z1941 70),Z2794,Z3878⟩,⟨(R Z1025 u5 5),(R Z2195 u59 59),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125),Z3961⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4053,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1451 u25 25) u61 61),Z2385,Z3341⟩,⟨⟨Z480,Z4146,Z480,Z480⟩,Z1768,(R (R Z2620 u49 49) u59 59),Z3721⟩,⟨(R u71 Z721 71),(R u71 Z1993 71),Z2817,Z3904⟩,⟨(R u6 Z1073 6),Z2233,Z3084,Z3978⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4071 u91 91),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1506,Z2416,Z3434⟩,⟨⟨Z550,Z4162,Z550,Z550⟩,(R Z1823 u52 52),(R (R Z2697 u84 84) u114 114),Z3784⟩,⟨(R Z789 u96 96),Z2060,Z2847,Z3924⟩,⟨(R u71 Z1150 71),(R u106 Z2262 106),Z3178,Z3998⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4103,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1583 u91 91) u96 96),Z2448,Z3574⟩,⟨Z596,Z1866,(R Z2751 u125 125),Z3831⟩,⟨Z913,(R u106 Z2154 106),Z2887,Z3941⟩,⟨(R Z1290 u25 25),Z2307,Z3247,(R Z4015 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4022,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1339,(R Z2327 u125 125),(R Z3260 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4108,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R (R u32 Z1610 32) u64 64),(R Z2461 u64 64),Z3591⟩,⟨Z612,Z1886,Z2757,Z3860⟩,⟨Z954,(R (R u106 Z2166 106) u122 122),Z2900,(R Z3946 u84 84)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4040 u84 84),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u32 Z1387 32),Z2365,Z3318⟩,⟨⟨Z450,Z4135,Z450,Z450⟩,(R u106 Z1724 106),(R u121 Z2532 121),Z3651⟩,⟨(R u70 Z670 70),(R u70 Z1950 70),(R Z2805 u114 114),Z3883⟩,⟨Z1037,Z2217,(R u58 (R u57 Z2953 57) 58),(R Z3966 u114 114)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4058,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1478 u94 94) u125 125),Z2394,Z3376⟩,⟨⟨Z495,(R Z4151 u114 114),Z495,Z495⟩,Z1778,Z2641,Z3737⟩,⟨(R u71 Z730 71),(R u71 Z2002 71),Z2834,(R Z3909 u91 91)⟩,⟨(R u70 Z1099 70),(R u106 Z2250 106),Z3095,Z3983⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4076 u91 91),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u32 Z1538 32),Z2422,Z3460⟩,⟨⟨Z565,Z4167,Z565,Z565⟩,Z1833,(R (R Z2721 u49 49) u61 61),Z3792⟩,⟨(R u65 Z834 65),(R u121 (R u106 Z2100 106) 121),Z2857,Z3929⟩,⟨Z1158,Z2268,(R (R (R Z3207 u94 94) u122 122) u125 125),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4026,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1347 u59 59),Z2332,Z3292⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4123,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u1 Z1653 1),Z2467,Z3613⟩,⟨Z625,(R Z1901 u69 69),Z2766,Z3864⟩,⟨(R Z975 u52 52),Z2170,Z2908,(R Z3950 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4044 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1417,Z2369,Z3322⟩,⟨⟨(R u106 Z460 106),Z4139,(R u106 Z460 106),(R u106 Z460 106)⟩,Z1748,(R (R Z2564 u49 49) u52 52),Z3658⟩,⟨(R u7 Z697 7),(R u7 Z1971 7),Z2809,Z3895⟩,⟨Z1048,Z2221,(R u121 Z3028 121),Z3971⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4062,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1483 32),Z2409,Z3385⟩,⟨⟨(R Z521 u91 91),Z4155,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1789,Z2645,Z3760⟩,⟨(R u32 Z749 32),Z2019,Z2838,Z3915⟩,⟨(R u7 Z1127 7),Z2254,(R Z3099 u122 122),Z3987⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4082,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1544 32),Z2430,Z3512⟩,⟨Z575,Z1846,Z2736,Z3806⟩,⟨Z860,(R u121 Z2107 121),(R (R Z2880 u52 52) u64 64),Z3933⟩,⟨(R u32 Z1178 32),Z2278,Z3231,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4030,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1378,(R Z2354 u42 42),Z3298⟩,⟨⟨(R u65 Z396 65),Z4127,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u65 Z1679 65),Z2484,Z3617⟩,⟨(R Z632 u69 69),(R u70 Z1935 70),Z2787,Z3875⟩,⟨Z1013,(R Z2192 u41 41),(R u121 Z2936 121),Z3956⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4048 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1428,Z2379,Z3335⟩,⟨⟨Z474,Z4143,Z474,Z474⟩,Z1754,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3716⟩,⟨(R u71 Z714 71),(R u7 Z1978 7),Z2813,Z3901⟩,⟨Z1057,Z2230,Z3052,Z3975⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z4068 u91 91),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u32 Z1493 32),Z2413,Z3415⟩,⟨⟨Z534,Z4159,Z534,Z534⟩,Z1798,Z2690,Z3764⟩,⟨Z766,Z2042,Z2843,Z3921⟩,⟨(R u71 Z1144 71),Z2259,(R Z3104 u122 122),Z3995⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4086,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1576,Z2435,Z3525⟩,⟨Z580,Z1851,(R Z2747 u125 125),Z3828⟩,⟨Z905,(R u106 Z2148 106),(R (R Z2884 u52 52) u64 64),Z3937⟩,⟨(R (R Z1214 u84 84) u96 96),(R (R Z2301 u41 41) u61 61),(R (R Z3236 u59 59) u64 64),Z4012⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4034 u84 84),Z35,Z35⟩,(R u32 Z1382 32),(R u106 Z2360 106),Z3307⟩,⟨⟨(R Z417 u89 89),Z4131,(R Z417 u89 89),(R Z417 u89 89)⟩,Z1687,(R u121 Z2525 121),Z3632⟩,⟨(R u6 Z648 6),(R u70 Z1944 70),(R Z2800 u114 114),Z3879⟩,⟨(R Z1027 u5 5),(R (R Z2196 u41 41) u59 59),(R u58 (R u57 Z2947 57) 58),Z3962⟩⟩,⟨⟨⟨Z161,Z4054,Z161,Z161⟩,(R (R Z1454 u25 25) u61 61),Z2388,Z3353⟩,⟨⟨Z481,(R Z4147 u114 114),Z481,Z481⟩,Z1769,Z2621,Z3722⟩,⟨(R u71 Z723 71),(R u71 Z1994 71),Z2820,(R Z3905 u84 84)⟩,⟨(R u6 Z1074 6),Z2240,Z3085,Z3979⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4072 u91 91),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1534,Z2418,Z3436⟩,⟨⟨Z551,Z4163,Z551,Z551⟩,(R Z1824 u52 52),(R (R Z2699 u84 84) u114 114),Z3786⟩,⟨(R Z790 u96 96),Z2061,Z2849,(R Z3925 u114 114)⟩,⟨(R u71 Z1152 71),(R u106 Z2263 106),(R (R Z3182 u61 61) u64 64),Z3999⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4104,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R Z1585 u91 91) u96 96),(R Z2456 u64 64),Z3575⟩,⟨Z599,Z1869,(R Z2752 u125 125),Z3832⟩,⟨Z916,(R u106 Z2156 106),Z2889,Z3942⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),Z2309,Z3256,Z4016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4023,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1344 u25 25) u59 59),(R Z2328 u125 125),(R Z3261 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4109,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R (R u32 Z1612 32) u64 64),Z2463,Z3593⟩,⟨Z616,Z1892,Z2758,Z3861⟩,⟨Z957,(R (R u106 Z2167 106) u122 122),Z2902,Z3947⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4041 u84 84) u114 114),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u32 Z1392 32),(R u106 Z2366 106),Z3319⟩,⟨⟨(R u106 Z451 106),Z4136,(R u106 Z451 106),(R u106 Z451 106)⟩,(R u106 Z1730 106),(R Z2537 u114 114),Z3652⟩,⟨(R u70 Z674 70),(R u70 Z1951 70),Z2806,Z3884⟩,⟨Z1039,Z2218,(R u58 (R u57 Z2955 57) 58),Z3967⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4059,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2396,Z3380⟩,⟨⟨Z501,(R Z4152 u114 114),Z501,Z501⟩,Z1780,Z2642,Z3742⟩,⟨(R u71 Z732 71),(R u71 Z2003 71),Z2835,(R Z3910 u91 91)⟩,⟨(R (R Z1105 u82 82) u94 94),(R u106 Z2251 106),Z3096,Z3984⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4078,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u32 Z1539 32),Z2424,Z3467⟩,⟨Z567,Z1837,(R (R Z2722 u49 49) u61 61),Z3801⟩,⟨(R u65 Z837 65),(R u121 Z2102 121),Z2858,Z3930⟩,⟨(R u32 Z1172 32),Z2269,(R (R (R Z3209 u94 94) u122 122) u125 125),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4027,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1375,Z2333,Z3293⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4124,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u65 Z1670 65),Z2469,Z3614⟩,⟨(R Z627 u69 69),(R u6 Z1909 6),Z2781,Z3866⟩,⟨(R Z976 u52 52),Z2175,Z2909,Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4045 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),Z2371,Z3327⟩,⟨⟨(R u106 Z463 106),(R Z4140 u114 114),(R u106 Z463 106),(R u106 Z463 106)⟩,Z1749,Z2594,Z3660⟩,⟨(R u7 Z703 7),(R u7 Z1973 7),Z2810,Z3896⟩,⟨(R Z1051 u69 69),Z2222,(R u121 Z3036 121),Z3972⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4063 u91 91),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u32 Z1484 32),Z2410,Z3386⟩,⟨⟨(R Z525 u91 91),Z4156,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1794,Z2646,Z3761⟩,⟨Z752,Z2022,Z2839,Z3916⟩,⟨(R u7 Z1130 7),Z2255,(R Z3100 u122 122),Z3988⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4083 u114 114),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1547,Z2432,Z3514⟩,⟨Z577,Z1847,Z2739,Z3823⟩,⟨Z898,(R u121 Z2109 121),(R (R Z2881 u52 52) u64 64),Z3934⟩,⟨(R u32 Z1181 32),Z2291,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1379,(R u106 Z2356 106),Z3301⟩,⟨⟨(R u65 Z399 65),Z4128,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u65 Z1681 65),Z2485,Z3618⟩,⟨Z633,(R u70 Z1938 70),Z2788,Z3876⟩,⟨Z1019,(R (R Z2193 u41 41) u59 59),(R u121 Z2937 121),Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4049,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1430,Z2382,Z3337⟩,⟨⟨Z477,Z4144,Z477,Z477⟩,Z1760,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3718⟩,⟨(R u71 Z717 71),(R u71 Z1988 71),Z2814,Z3902⟩,⟨(R u6 Z1063 6),Z2231,(R (R (R Z3077 u52 52) u59 59) u64 64),Z3976⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4069 u91 91),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u32 Z1494 32),Z2414,Z3427⟩,⟨⟨Z537,Z4160,Z537,Z537⟩,Z1799,(R (R Z2695 u84 84) u114 114),Z3776⟩,⟨Z772,Z2054,Z2844,Z3922⟩,⟨(R u71 Z1146 71),(R u106 Z2260 106),Z3158,Z3996⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4088,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1581 u91 91) u96 96),Z2436,Z3564⟩,⟨Z583,Z1852,(R Z2748 u125 125),Z3829⟩,⟨Z907,(R u106 Z2150 106),(R (R Z2885 u52 52) u64 64),Z3938⟩,⟨Z1269,Z2304,Z3242,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4036 u84 84),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1383,(R u106 Z2361 106),(R Z3314 u96 96)⟩,⟨⟨Z421,Z4132,Z421,Z421⟩,Z1693,(R u121 Z2528 121),Z3641⟩,⟨(R u6 Z650 6),(R u70 Z1946 70),(R Z2801 u114 114),Z3880⟩,⟨Z1032,Z2201,(R u58 (R u57 Z2948 57) 58),Z3963⟩⟩,⟨⟨⟨Z164,Z4055,Z164,Z164⟩,Z1468,Z2389,Z3372⟩,⟨⟨Z484,(R Z4148 u114 114),Z484,Z484⟩,Z1772,Z2623,Z3724⟩,⟨(R u71 Z726 71),(R u71 Z1997 71),Z2821,(R Z3906 u84 84)⟩,⟨(R u6 Z1077 6),Z2241,Z3086,Z3980⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4073 u91 91),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1535 32),Z2419,Z3437⟩,⟨⟨Z552,Z4164,Z552,Z552⟩,(R Z1825 u52 52),Z2700,Z3787⟩,⟨(R u1 Z798 1),(R u121 (R u106 Z2093 106) 121),Z2850,(R Z3926 u114 114)⟩,⟨(R u71 Z1153 71),(R u106 Z2264 106),Z3198,Z4000⟩⟩,⟨⟨⟨Z315,Z4105,Z315,Z315⟩,(R u32 Z1593 32),(R Z2458 u64 64),Z3577⟩,⟨(R Z601 u5 5),(R Z1874 u5 5),Z2753,Z3854⟩,⟨Z937,(R u106 Z2158 106),Z2890,Z3943⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),(R Z2323 u125 125),Z3257,(R Z4017 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4024,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1345 u25 25) u59 59),Z2329,(R Z3263 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4111,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R (R u32 Z1613 32) u64 64),Z2464,Z3596⟩,⟨Z619,Z1895,Z2764,Z3862⟩,⟨(R Z973 u52 52),(R (R u106 Z2168 106) u122 122),Z2906,Z3948⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4042 u84 84),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u32 Z1393 32),(R u106 Z2367 106),Z3320⟩,⟨⟨(R u106 Z454 106),Z4137,(R u106 Z454 106),(R u106 Z454 106)⟩,(R Z1742 u114 114),(R u58 Z2559 58),Z3654⟩,⟨(R u70 Z677 70),Z1958,Z2807,Z3885⟩,⟨Z1041,Z2219,(R u121 Z3026 121),Z3968⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4060,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1480 u89 89) u125 125),Z2398,Z3382⟩,⟨⟨Z504,Z4153,Z504,Z504⟩,Z1784,Z2643,Z3758⟩,⟨Z739,(R u71 Z2004 71),Z2836,Z3911⟩,⟨Z1110,(R u106 Z2252 106),Z3097,(R Z3985 u91 91)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4080,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u32 Z1540 32),Z2425,Z3508⟩,⟨Z570,Z1839,Z2730,Z3803⟩,⟨(R (R Z840 u82 82) u89 89),(R u121 Z2104 121),Z2859,Z3931⟩,⟨(R u32 Z1174 32),Z2274,(R (R Z3210 u94 94) u122 122),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4028,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u32 Z1376 32),Z2343,Z3295⟩,⟨⟨(R u1 Z379 1),(R Z4125 u114 114),(R u1 Z379 1),(R u1 Z379 1)⟩,(R u65 Z1673 65),Z2482,Z3615⟩,⟨(R Z628 u69 69),(R u6 Z1915 6),Z2782,Z3868⟩,⟨(R Z977 u52 52),Z2179,Z2910,Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4046 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),(R u106 Z2372 106),Z3328⟩,⟨⟨(R u106 Z466 106),Z4141,(R u106 Z466 106),(R u106 Z466 106)⟩,Z1751,Z2613,Z3663⟩,⟨(R u7 Z706 7),(R u7 Z1976 7),Z2811,Z3899⟩,⟨(R Z1053 u69 69),Z2223,(R u121 Z3037 121),Z3973⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4065 u91 91),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u32 Z1485 32),Z2411,Z3390⟩,⟨⟨(R Z526 u91 91),Z4157,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1795,Z2678,Z3762⟩,⟨(R u32 Z755 32),Z2025,Z2840,Z3919⟩,⟨(R u71 Z1139 71),Z2257,(R Z3101 u122 122),Z3991⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4084,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1553,Z2433,Z3515⟩,⟨Z578,Z1849,Z2742,Z3826⟩,⟨Z900,(R u106 Z2144 106),(R Z2882 u52 52),Z3935⟩,⟨Z1193,(R (R Z2297 u41 41) u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4032 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u32 Z1380 32),Z2357,Z3302⟩,⟨⟨(R u65 Z405 65),Z4129,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u65 Z1682 65),Z2486,Z3619⟩,⟨(R u6 Z641 6),(R u70 Z1940 70),Z2793,Z3877⟩,⟨Z1022,(R (R Z2194 u41 41) u59 59),(R u121 Z2942 121),Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4051,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1450 u25 25) u61 61),Z2383,Z3339⟩,⟨⟨Z478,Z4145,Z478,Z478⟩,Z1763,(R (R Z2619 u52 52) u59 59),Z3719⟩,⟨(R u71 Z720 71),(R u71 Z1991 71),Z2815,Z3903⟩,⟨(R u6 Z1071 6),Z2232,Z3083,Z3977⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z4070 u91 91) u114 114),(R u70 Z276 70),(R u70 Z276 70)⟩,(R u32 Z1496 32),Z2415,Z3432⟩,⟨⟨Z548,Z4161,Z548,Z548⟩,(R Z1820 u52 52),(R (R Z2696 u84 84) u114 114),Z3778⟩,⟨(R Z786 u96 96),Z2059,Z2846,Z3923⟩,⟨(R u71 Z1148 71),(R u106 Z2261 106),(R u58 Z3176 58),Z3997⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4089,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1582 u91 91) u96 96),Z2439,Z3572⟩,⟨Z590,Z1860,(R Z2750 u125 125),Z3830⟩,⟨Z911,(R u106 Z2152 106),Z2886,Z3940⟩,⟨Z1286,Z2306,Z3245,Z4014⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4038 u84 84),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1385,(R u106 Z2362 106),(R Z3315 u96 96)⟩,⟨⟨(R Z446 u42 42),(R Z4133 u114 114),(R Z446 u42 42),(R Z446 u42 42)⟩,(R Z1718 u42 42),(R u121 Z2529 121),Z3644⟩,⟨(R u70 Z664 70),(R u70 Z1947 70),(R Z2802 u114 114),Z3881⟩,⟨Z1034,Z2207,(R u58 (R u57 Z2950 57) 58),Z3964⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4056 u114 114),(R Z188 u84 84),(R Z188 u84 84)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2390,Z3373⟩,⟨⟨Z490,(R Z4149 u114 114),Z490,Z490⟩,Z1773,Z2626,Z3733⟩,⟨(R u71 Z727 71),(R u71 Z1999 71),Z2823,Z3907⟩,⟨(R u70 Z1086 70),Z2242,Z3087,(R Z3981 u84 84)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z4074 u91 91),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u32 Z1536 32),Z2420,Z3439⟩,⟨⟨Z553,Z4165,Z553,Z553⟩,Z1828,Z2710,Z3789⟩,⟨(R u1 Z804 1),(R u121 (R u106 Z2096 106) 121),Z2855,Z3927⟩,⟨(R u71 Z1155 71),(R u106 Z2265 106),(R (R Z3205 u122 122) u125 125),(R Z4001 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4106 u114 114),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 Z1595 32),(R Z2459 u64 64),Z3578⟩,⟨(R Z602 u5 5),(R Z1875 u5 5),Z2754,Z3858⟩,⟨(R (R Z945 u84 84) u91 91),(R u106 Z2161 106),Z2891,Z3944⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),(R Z2325 u125 125),(R Z3258 u125 125),Z4018⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1995314 ok1995314)
