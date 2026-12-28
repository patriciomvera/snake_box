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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 14362001413) (lf 548869) (lf 548869)) (lf 7583703085) (lf 66526963769431) (lf 1974385)) (node (node (lf 139273) (lf 14362484822) (lf 139273) (lf 139273)) (lf 1564735) (lf 139103053766813) (lf 2089087)) (node (node (lf 50031738740763) (lf 16643981366) (lf 50031738740763) (lf 50031738740763)) (lf 8486466154191170060422) (lf 141302345474209) (lf 3473689)) (node (lf 1368103) (lf 16040714443) (lf 1071986469458690218) (lf 3473761))) (node (node (node (lf 565253) (lf 17046683653) (lf 565253) (lf 565253)) (lf 1396149973103861782) (lf 136903762043081) (lf 9445818464107210014896)) (node (node (lf 1220629) (lf 17046839422) (lf 1220629) (lf 1220629)) (lf 139650796044462) (lf 69825498701903) (lf 1153061708313116862)) (node (node (lf 6241394717) (lf 126457259802696) (lf 6241394717) (lf 6241394717)) (lf 8560262142083443769480) (lf 15906709731) (lf 3391797)) (node (lf 10920724719606218145800) (lf 8855378520966094717072) (lf 15906726061) (lf 3285391))) (node (node (node (lf 684626317392527492) (lf 13422878792) (lf 684626317392527492) (lf 684626317392527492)) (lf 3825639449) (lf 52232909840411) (lf 17114783959)) (node (node (lf 84022336846697872777953286) (lf 442408) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 13624729795) (lf 140202833862815) (lf 1157563659344281824)) (node (node (lf 6375596055) (lf 128657491050586) (lf 6375596055) (lf 6375596055)) (lf 6241755211) (lf 128108608643271) (lf 3473729)) (node (lf 1053937981860438178) (lf 14832787653) (lf 69826572574823) (lf 3187075))) (node (node (node (lf 253969) (lf 16912539772) (lf 253969) (lf 253969)) (lf 105015911211163) (lf 53332555817037) (lf 1153058410315186360)) (node (node (lf 84628054252200188107210760) (lf 119858847760436) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 47834058006599) (lf 53332555800657) (lf 3178765)) (node (node (lf 6509830175) (lf 131957099724906) (lf 6509830175) (lf 6509830175)) (lf 15906611405) (lf 16712081641) (lf 3424599)) (node (lf 4228243495) (lf 1540282755513507862) (lf 132507192058031) (lf 139269)))) (node (node (node (node (lf 1597573) (lf 15033171973) (lf 1597573) (lf 1597573)) (lf 1482805) (lf 66526426882073) (lf 13577312605488510795824)) (node (node (lf 1187977) (lf 15033573472) (lf 1187977) (lf 1187977)) (lf 8523341883) (lf 139103322218653) (lf 1720444884026638398)) (node (node (lf 102814874558611) (lf 117660227125306) (lf 102814874558611) (lf 102814874558611)) (lf 48933703852041) (lf 9445746397716005126304) (lf 3408159)) (node (lf 56628003282983) (lf 8781650092566125297862) (lf 68727060930667) (lf 3359079))) (node (node (node (lf 73735) (lf 1187975) (lf 73735) (lf 73735)) (lf 1515577) (lf 16711950553) (lf 9445818463007429755056)) (node (node (lf 12147925139) (lf 102264782405656) (lf 12147925139) (lf 12147925139)) (lf 4228358201) (lf 52232909938719) (lf 141304359002337)) (node (node (lf 14832345243) (lf 138551887888456) (lf 14832345243) (lf 14832345243)) (lf 58829979639883) (lf 129757943185604) (lf 3473719)) (node (lf 58827831894059) (lf 1761491) (lf 16175177933) (lf 3457393))) (node (node (node (lf 630801) (lf 14630838362) (lf 630801) (lf 630801)) (lf 8120639529) (lf 1558297154224209946) (lf 206716306915384)) (node (node (lf 711652314142883974) (lf 14630469672) (lf 711652314142883974) (lf 711652314142883974)) (lf 8338874188302428700867) (lf 140202699612319) (lf 3219847)) (node (node (lf 10805829783) (lf 139652607492186) (lf 10805829783) (lf 10805829783)) (lf 6241755205) (lf 9076870068535266394310) (lf 3342661)) (node (lf 3288703013) (lf 14832836757) (lf 69826572574767) (lf 3416479))) (node (node (node (lf 9961593105864873607174) (lf 10201735192) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12550750362) (lf 68725718605853) (lf 2072701)) (node (node (lf 101715631349909) (lf 131953475846196) (lf 101715631349909) (lf 101715631349909)) (lf 56630687883331) (lf 12986944728738600517664) (lf 3293453)) (node (node (lf 6509830169) (lf 136355548954736) (lf 6509830169) (lf 6509830169)) (lf 5436465223) (lf 1117024664621465800) (lf 3359067)) (node (lf 11745452199) (lf 122610110881991) (lf 131407411994831) (lf 10200743941)))) (node (node (node (node (lf 1335443) (lf 15704342533) (lf 1335443) (lf 1335443)) (lf 12349513876) (lf 66526426767385) (lf 141303419363565)) (node (node (lf 1204243) (lf 15704662122) (lf 1204243) (lf 1204243)) (lf 8523341871) (lf 1826911) (lf 141304358887615)) (node (node (lf 120407194820755) (lf 128655343566906) (lf 120407194820755) (lf 120407194820755)) (lf 12101460473106039095304) (lf 1925347) (lf 3211559)) (node (lf 56628540203047) (lf 53331750395977) (lf 68727060930605) (lf 3506535))) (node (node (node (lf 1122439) (lf 1105960) (lf 1122439) (lf 1122439)) (lf 66524279136309) (lf 16711884953) (lf 16510632146)) (node (node (lf 6641530511650192507012) (lf 123155503644696) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1441185969646010400) (lf 123710025195735) (lf 141304224751857)) (node (node (lf 990879889489084564) (lf 126458199326806) (lf 990879889489084564) (lf 990879889489084564)) (lf 129207314784459) (lf 15839592644) (lf 3440955)) (node (lf 102815948431523) (lf 14698602707) (lf 16980484301) (lf 3252619))) (node (node (node (lf 1679505) (lf 15436144742) (lf 1679505) (lf 1679505)) (lf 12416614552) (lf 121510733373595) (lf 136905775456473)) (node (node (lf 1253401) (lf 16107044904) (lf 1253401) (lf 1253401)) (lf 13490495683) (lf 8265145767599913156766) (lf 3449251)) (node (node (lf 12819095707) (lf 136354475212896) (lf 12819095707) (lf 12819095707)) (lf 13758980293) (lf 9076870068535266164902) (lf 3424585)) (node (lf 7315234853) (lf 120960776290452) (lf 69826438324271) (lf 3383707))) (node (node (node (lf 1302663) (lf 12080783412) (lf 1302663) (lf 1302663)) (lf 4094124061) (lf 12839492372788972978204) (lf 68726792364093)) (node (node (lf 6789122479188201341064) (lf 12482723894) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 118210990497987) (lf 123710025212121) (lf 3244303)) (node (node (lf 1008894837821472912) (lf 139654620758136) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 6375989319) (lf 1630363545496281130) (lf 3539291)) (node (lf 16040452263) (lf 9076798002144061571270) (lf 140203773452495) (lf 12080021509)))) (node (node (node (node (lf 1089541) (lf 16643981317) (lf 1089541) (lf 1089541)) (lf 1482900) (lf 14564384921) (lf 141303419347177)) (node (node (lf 10403111059) (lf 16644186232) (lf 10403111059) (lf 10403111059)) (lf 69823216672799) (lf 53332690034719) (lf 140204310257855)) (node (node (lf 981871590655615122) (lf 139650460008506) (lf 981871590655615122) (lf 981871590655615122)) (lf 8560262142083443769540) (lf 15504007363) (lf 3424553)) (node (lf 126455515504774) (lf 132506252353743) (lf 132507057873101) (lf 3441003))) (node (node (node (lf 1122313) (lf 1105974) (lf 1122313) (lf 1122313)) (lf 31339772715033) (lf 9150593986187843141784) (lf 17114800375)) (node (node (lf 47830836387863) (lf 136349643374616) (lf 47830836387863) (lf 47830836387863)) (lf 5033746499) (lf 123710025162959) (lf 1157564759124410608)) (node (node (lf 6375612447) (lf 138552827412566) (lf 6375612447) (lf 6375612447)) (lf 981897982156300482) (lf 196819964190758) (lf 3350935)) (node (lf 129204361715875) (lf 14698569875) (lf 62129856929895) (lf 3449251))) (node (node (node (lf 1417373) (lf 16107233392) (lf 1417373) (lf 1417373)) (lf 34638710399019) (lf 999920078253801626) (lf 141303956185273)) (node (node (lf 31338296188937) (lf 12080037940) (lf 31338296188937) (lf 31338296188937)) (lf 1679557) (lf 9371950412022486253726) (lf 3383707)) (node (node (lf 14966841503) (lf 131956831289446) (lf 14966841503) (lf 14966841503)) (lf 14832771277) (lf 15638257865) (lf 3342667)) (node (lf 15906250925) (lf 1761367) (lf 132507192090831) (lf 3506559))) (node (node (node (lf 1695903) (lf 12483436602) (lf 1695903) (lf 1695903)) (lf 8389107765) (lf 123709890977949) (lf 17181941996)) (node (node (lf 7969822190145161576584) (lf 15033172022) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 127008023044291) (lf 141302345490641) (lf 3277079)) (node (lf 124256223805603) (lf 14966989007) (lf 131407411962059) (lf 3342687)) (node (lf 62125695688745) (lf 9076798002144061472918) (lf 8855513644349823500462) (lf 12482723845))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362386518) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7583703081) (lf 53332287348761) (lf 1657386792662171728)) (node (node (lf 270353) (lf 14630469649) (lf 270353) (lf 270353)) (lf 4228341815) (lf 15101305037) (lf 210015244632158)) (node (node (lf 50031738707987) (lf 16912449590) (lf 50031738707987) (lf 50031738707987)) (lf 8486466157489772093574) (lf 9445746397716005191888) (lf 3490073)) (node (lf 30239321546787) (lf 14966972615) (lf 1062978719843958954) (lf 3490145))) (node (node (node (lf 1122437) (lf 17046741118) (lf 1122437) (lf 1122437)) (lf 1396146674501730326) (lf 119311441666201) (lf 8892402629997261095088)) (node (node (lf 29139004497941) (lf 10200875032) (lf 29139004497941) (lf 29139004497941)) (lf 139650796044446) (lf 69825498701855) (lf 1148553160883421374)) (node (node (lf 4093878293) (lf 128656283091016) (lf 4093878293) (lf 4093878293)) (lf 8560262142083443753096) (lf 15638225093) (lf 3359031)) (node (lf 10920724719606218129416) (lf 8855446076609906966672) (lf 139104127639757) (lf 3375473))) (node (node (node (lf 900799099506311300) (lf 14362001415) (lf 900799099506311300) (lf 900799099506311300)) (lf 8120639541) (lf 1558297154291458122) (lf 16577781975)) (node (node (lf 118207768879251) (lf 12482723880) (lf 118207768879251) (lf 118207768879251)) (lf 14161600707) (lf 140202699612375) (lf 3162371)) (node (node (lf 6375858207) (lf 131956025983066) (lf 6375858207) (lf 6375858207)) (lf 7315497035) (lf 135805726957799) (lf 3506497)) (node (lf 1053944579064430763) (lf 14832787605) (lf 62129856897103) (lf 3219847))) (node (node (node (lf 385041) (lf 17046683655) (lf 385041) (lf 385041)) (lf 104466155389082) (lf 68725987057755) (lf 1153058410315055288)) (node (node (lf 84628054252200188107194376) (lf 123157382692916) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 56630151028807) (lf 53332555800609) (lf 3195149)) (node (node (lf 2214830105) (lf 136355146301546) (lf 2214830105) (lf 2214830105)) (lf 8707854109071898132676) (lf 16175145161) (lf 3473751)) (node (lf 7449600047) (lf 1540279456911376406) (lf 140203907735759) (lf 1187845)))) (node (node (node (node (lf 1204359) (lf 15033475168) (lf 1204359) (lf 1204359)) (lf 33538661720085) (lf 66526963769417) (lf 1657386792661942320)) (node (node (lf 1319057) (lf 15435874321) (lf 1319057) (lf 1319057)) (lf 4228309039) (lf 16980353229) (lf 141304358953199)) (node (node (lf 120407060603027) (lf 119859250413626) (lf 120407060603027) (lf 120407060603027)) (lf 12101460473106039095364) (lf 9445746397715736690848) (lf 3440927)) (node (lf 56628540153895) (lf 1712209) (lf 62129722712141) (lf 3408231))) (node (node (node (lf 188423) (lf 10200743943) (lf 188423) (lf 188423)) (lf 3825655861) (lf 15101272217) (lf 2023651)) (node (node (lf 10537345173) (lf 109961363914776) (lf 10537345173) (lf 10537345173)) (lf 4228325409) (lf 69825364451359) (lf 141304358969585)) (node (node (lf 10805813397) (lf 139651399532616) (lf 10805813397) (lf 10805813397)) (lf 58829979607107) (lf 15839592674) (lf 3506487)) (node (lf 58827831861283) (lf 1794259) (lf 16175177901) (lf 3482023))) (node (node (node (lf 9887797121271134814212) (lf 15033171975) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8120639513) (lf 122610379350219) (lf 141303956300009)) (node (node (lf 963853893275631750) (lf 15033172008) (lf 963853893275631750) (lf 963853893275631750)) (lf 1613893) (lf 140202699579599) (lf 3227907)) (node (node (lf 12819112095) (lf 126458870415456) (lf 12819112095) (lf 12819112095)) (lf 7315628109) (lf 9076870068535266394278) (lf 3227975)) (node (lf 4094042157) (lf 14564237461) (lf 69826438324327) (lf 3441021))) (node (node (node (lf 1302673) (lf 327697) (lf 1302673) (lf 1302673)) (lf 104466155389082) (lf 68725987057741) (lf 8389501021)) (node (node (lf 101715094446217) (lf 136351522422836) (lf 101715094446217) (lf 101715094446217)) (lf 56630687948871) (lf 12986944728738600452128) (lf 3326221)) (node (node (lf 123705863938201) (lf 138554572243056) (lf 123705863938201) (lf 123705863938201)) (lf 6376005711) (lf 1925227) (lf 3391835)) (node (lf 12819226795) (lf 135804250415255) (lf 131407411994799) (lf 10201636888)))) (node (node (node (node (lf 1597587) (lf 15704563818) (lf 1597587) (lf 1597587)) (lf 1507509) (lf 15101272279) (lf 132507192107185)) (node (node (lf 1812127763) (lf 16107044881) (lf 1812127763) (lf 1812127763)) (lf 8523341855) (lf 53332690034775) (lf 141304358756543)) (node (node (lf 120409073901723) (lf 131953878499386) (lf 120409073901723) (lf 120409073901723)) (lf 12101460473106039078920) (lf 1859779) (lf 3309863)) (node (lf 88859811084653856798556166) (lf 62127843418185) (lf 13429788191944845393964) (lf 3539303))) (node (node (node (lf 1237127) (lf 12080021511) (lf 1237127) (lf 1237127)) (lf 3825655849) (lf 136904298930377) (lf 1024121)) (node (node (lf 1237015) (lf 126454038577176) (lf 1237015) (lf 1237015)) (lf 1441185969377509408) (lf 123710025195727) (lf 141304224751841)) (node (node (lf 2214846491) (lf 128657222615126) (lf 2214846491) (lf 2214846491)) (lf 120410416439491) (lf 1892455) (lf 3506491)) (node (lf 129204227498147) (lf 14430134467) (lf 16980484269) (lf 3375481))) (node (node (node (lf 1286277) (lf 15704342535) (lf 1286277) (lf 1286277)) (lf 16644513972) (lf 122610245001371) (lf 136905775456441)) (node (node (lf 18143619768329) (lf 16643981352) (lf 18143619768329) (lf 18143619768329)) (lf 1614019) (lf 9371954918371161194654) (lf 3482023)) (node (node (lf 14966579355) (lf 138553498501216) (lf 14966579355) (lf 14966579355)) (lf 14832738507) (lf 9076870067985174806694) (lf 3457353)) (node (lf 7315365933) (lf 118761350267028) (lf 69826438291535) (lf 3408255))) (node (node (node (lf 1433735) (lf 442385) (lf 1433735) (lf 1433735)) (lf 8389107771) (lf 15101305051) (lf 1711436585126035516)) (node (node (lf 7969714099905612644488) (lf 13422362678) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 118211393167559) (lf 141302345490653) (lf 3260687)) (node (node (lf 1335331) (lf 139654889193596) (lf 1335331) (lf 1335331)) (lf 7449862223) (lf 131407546245323) (lf 3178845)) (node (lf 16040583343) (lf 8191327264458147414166) (lf 140203773452463) (lf 12080685108)))) (node (node (node (node (lf 73733) (lf 16644087928) (lf 73733) (lf 73733)) (lf 31339772698647) (lf 123709622509769) (lf 132507057856721)) (node (node (lf 14161207443) (lf 16912449553) (lf 14161207443) (lf 14161207443)) (lf 140200551866543) (lf 53332690001999) (lf 1153061708850118878)) (node (node (lf 1286173) (lf 117661166649416) (lf 1286173) (lf 1286173)) (lf 7969930299079227113608) (lf 15504007331) (lf 3457321)) (node (lf 10920724719606218145828) (lf 132506252353741) (lf 132507057873069) (lf 3457387))) (node (node (node (lf 40134926082057) (lf 12482723847) (lf 40134926082057) (lf 40134926082057)) (lf 66524279136297) (lf 1794139) (lf 16712130791)) (node (node (lf 47832447000599) (lf 138548666662936) (lf 47832447000599) (lf 47832447000599)) (lf 13356277955) (lf 140202833862871) (lf 1157564759124410592)) (node (node (lf 2080595991) (lf 139652339056726) (lf 2080595991) (lf 2080595991)) (lf 1053955576194228418) (lf 196819494158374) (lf 3375425)) (node (lf 129205167055019) (lf 14832836819) (lf 69826572574827) (lf 3473785))) (node (node (node (lf 1679517) (lf 16643981319) (lf 1679517) (lf 1679517)) (lf 1414164371881812010) (lf 990912328639266970) (lf 141303956054201)) (node (node (lf 84626873552489231146975240) (lf 102266661453876) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 1630279) (lf 1843297) (lf 3178761)) (node (node (lf 1318945) (lf 136354877866086) (lf 1318945) (lf 1318945)) (lf 15906513101) (lf 136905372803303) (lf 3490125)) (node (lf 129754184655018) (lf 48934106488855) (lf 132507192090799) (lf 3539327))) (node (node (node (lf 1695919) (lf 13422362641) (lf 1695919) (lf 1695919)) (lf 8389107757) (lf 14832853197) (lf 17181941980)) (node (node (lf 7969822190145161560200) (lf 15435874358) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 127008023109831) (lf 141302345474265) (lf 3375385)) (node (lf 29139809902627) (lf 16040730831) (lf 131407411962027) (lf 3375457)) (node (lf 7583703087) (lf 9076798001593970114710) (lf 9372026984762365821102) (lf 12483338298))))) (node (node (node (node (node (lf 1204357) (lf 14630469637) (lf 1204357) (lf 1204357)) (lf 132503030849709) (lf 66526426882121) (lf 1657386792662171696)) (node (node (lf 401425) (lf 14630920282) (lf 401425) (lf 401425)) (lf 4228341807) (lf 16980386013) (lf 210015244632126)) (node (node (lf 10404224882845128286226) (lf 17046683702) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8486466157489704943750) (lf 8302034753247350751392) (lf 3522841)) (node (lf 56627600613411) (lf 16040714439) (lf 1071985919098699946) (lf 3514795))) (node (node (node (lf 1220741) (lf 1187847) (lf 1220741) (lf 1220741)) (lf 11437260579666835849238) (lf 136903762043033) (lf 9445818464107209818288)) (node (node (lf 10268876947) (lf 98966247473176) (lf 10268876947) (lf 10268876947)) (lf 1144019321196232862) (lf 52232909938767) (lf 141304359002361)) (node (node (lf 10805813403) (lf 131954818023496) (lf 10805813403) (lf 10805813403)) (lf 1663051) (lf 15906660549) (lf 3408183)) (node (lf 1400875) (lf 8855446076609906933904) (lf 139104127639725) (lf 3408241))) (node (node (node (lf 237585) (lf 14362402902) (lf 237585) (lf 237585)) (lf 31339638497305) (lf 1558297154291458074) (lf 1144050661371723990)) (node (node (lf 118208171548823) (lf 13422362664) (lf 118208171548823) (lf 118208171548823)) (lf 15235342531) (lf 122610245099679) (lf 3187075)) (node (node (lf 86441664369572614550798358) (lf 136354072559706) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 6241787981) (lf 131407277777095) (lf 3522881)) (node (lf 1053944579064422562) (lf 14161584277) (lf 62129856897071) (lf 3375485))) (node (node (node (lf 647185) (lf 17046757502) (lf 647185) (lf 647185)) (lf 12752216234) (lf 53332555816989) (lf 1121531562716496056)) (node (node (lf 101715094462613) (lf 126455917625396) (lf 101715094462613) (lf 101715094462613)) (lf 56630687899719) (lf 53332555735073) (lf 3244301)) (node (node (lf 53328528777241) (lf 138554169589866) (lf 53328528777241) (lf 53328528777241)) (lf 1695823) (lf 16712016073) (lf 3490135)) (node (lf 11879702699) (lf 12617996333166656798742) (lf 140203907735727) (lf 1089553)))) (node (node (node (node (lf 1335431) (lf 15435874309) (lf 1335431) (lf 1335431)) (lf 4094074917) (lf 53332287234073) (lf 1657386792527724592)) (node (node (lf 1450129) (lf 15436226662) (lf 1450129) (lf 1450129)) (lf 4228309023) (lf 16980353181) (lf 141304358953183)) (node (node (lf 120409073885339) (lf 123157785346106) (lf 120409073885339) (lf 120409073885339)) (lf 12101424440460528091144) (lf 9445746396616225063072) (lf 3195173)) (node (lf 56628003266595) (lf 53331750412361) (lf 62129722712109) (lf 3424615))) (node (node (node (lf 319495) (lf 10201653272) (lf 319495) (lf 319495)) (lf 31339772813353) (lf 16711885001) (lf 2023635)) (node (node (lf 12147957909) (lf 117657945423896) (lf 12147957909) (lf 12147957909)) (lf 4228259873) (lf 69825364418639) (lf 141304358969569)) (node (node (lf 14832378013) (lf 119861129461846) (lf 14832378013) (lf 14832378013)) (lf 12175328513094859710530) (lf 15571108036) (lf 3522871)) (node (lf 102816082665643) (lf 1728707) (lf 139104396091597) (lf 3506545))) (node (node (node (lf 1286289) (lf 15033491552) (lf 1286289) (lf 1286289)) (lf 66524279021593) (lf 122610379350171) (lf 141303956299993)) (node (node (lf 963857191877664902) (lf 15435874344) (lf 963857191877664902) (lf 963857191877664902)) (lf 42336097181763) (lf 140202699579551) (lf 3252619)) (node (node (lf 14966595743) (lf 128657893703776) (lf 14966595743) (lf 14966595743)) (lf 100344827939109294114947140) (lf 8781695141208057757862) (lf 3342663)) (node (lf 7315267629) (lf 14832672917) (lf 61030076833839) (lf 3473789))) (node (node (node (lf 1433745) (lf 1187880) (lf 1433745) (lf 1433745)) (lf 4094124085) (lf 68725987057693) (lf 8389500989)) (node (node (lf 119309428007061) (lf 138550545711156) (lf 119309428007061) (lf 119309428007061)) (lf 98530627489893313900199942) (lf 12986944728738332016672) (lf 3162383)) (node (node (lf 725166411895472272) (lf 139654083887216) (lf 725166411895472272) (lf 725166411895472272)) (lf 5302214727) (lf 61030211084363) (lf 3440987)) (node (lf 16040452267) (lf 122609976533143) (lf 140203773485263) (lf 327685)))) (node (node (node (node (lf 1597603) (lf 16107044869) (lf 1597603) (lf 1597603)) (lf 12349513876) (lf 14564384969) (lf 141303419363561)) (node (node (lf 10134659219) (lf 16107315312) (lf 10134659219) (lf 10134659219)) (lf 69823216705591) (lf 53332690034767) (lf 140204310388959)) (node (node (lf 120409073868947) (lf 136351925076026) (lf 120409073868947) (lf 120409073868947)) (lf 128107668906183) (lf 1859747) (lf 3375401)) (node (lf 127005338427555) (lf 62128917192781) (lf 16175177963) (lf 3359083))) (node (node (node (lf 1368199) (lf 12080701492) (lf 1368199) (lf 1368199)) (lf 3825655833) (lf 136904298930329) (lf 991285)) (node (node (lf 47830433718291) (lf 128653061865496) (lf 47830433718291) (lf 47830433718291)) (lf 1441184869865881632) (lf 140202833862875) (lf 141304224686305)) (node (node (lf 2214846487) (lf 131955757547606) (lf 2214846487) (lf 2214846487)) (lf 129207314800843) (lf 61029808136231) (lf 3522875)) (node (lf 129205167038635) (lf 14430134419) (lf 9298240007368015970476) (lf 3408249))) (node (node (node (lf 1417349) (lf 15704580202) (lf 1417349) (lf 1417349)) (lf 16644513944) (lf 999920078253867210) (lf 136905775325369)) (node (node (lf 48930482233367) (lf 16912449576) (lf 48930482233367) (lf 48930482233367)) (lf 13758963909) (lf 9371954918371161129118) (lf 3514795)) (node (node (lf 12819095703) (lf 139653010145376) (lf 12819095703) (lf 12819095703)) (lf 15906480331) (lf 16175145191) (lf 3490121)) (node (lf 11879686315) (lf 120960373522580) (lf 132507192090855) (lf 3441023))) (node (node (node (lf 1695879) (lf 1187894) (lf 1695879) (lf 1695879)) (lf 4094074925) (lf 123709890977997) (lf 141304224653533)) (node (node (lf 7969822190145161576596) (lf 14362001462) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 127007486189767) (lf 123710025212065) (lf 3293455)) (node (lf 2886000675) (lf 14027448523) (lf 131407546245291) (lf 3277149)) (node (lf 8781505959783715651750) (lf 9076798002144061571222) (lf 9372026984762366017742) (lf 442373)))) (node (node (node (node (lf 172037) (lf 16912449541) (lf 172037) (lf 172037)) (lf 34638307581975) (lf 136904298930391) (lf 141303419314353)) (node (node (lf 14161240211) (lf 16912621692) (lf 14161240211) (lf 14161240211)) (lf 140200551866527) (lf 69825498701911) (lf 1153061708850118846)) (node (node (lf 2214830107) (lf 119860189937736) (lf 2214830107) (lf 2214830107)) (lf 8560226109437932765320) (lf 15772442819) (lf 3506473)) (node (lf 10920688686960707141640) (lf 132506252353737) (lf 16980484331) (lf 3309933))) (node (node (node (lf 79790579942186610048679940) (lf 12483354682) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 66524279136281) (lf 52233044189259) (lf 16712130775)) (node (node (lf 47832446984211) (lf 139648178307096) (lf 47832446984211) (lf 47832446984211)) (lf 13624713411) (lf 123710025162911) (lf 1157564759124345056)) (node (node (lf 4228112411) (lf 123159932829786) (lf 4228112411) (lf 4228112411)) (lf 1053962173398221003) (lf 1612349146650951718) (lf 3408193)) (node (lf 129205167022243) (lf 14564352197) (lf 62129856929871) (lf 3506553))) (node (node (node (lf 1679533) (lf 16644104312) (lf 1679533) (lf 1679533)) (lf 1414164371881811994) (lf 999919527894007962) (lf 136904835801273)) (node (node (lf 84628054252200188107210772) (lf 109963242962996) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 47833655337027) (lf 53332690051105) (lf 3211529)) (node (node (lf 2214846489) (lf 138553901154406) (lf 2214846489) (lf 2214846489)) (lf 14832738501) (lf 132506789404873) (lf 3359063)) (node (lf 3288719399) (lf 1540282755513507910) (lf 140203907735783) (lf 57349))) (node (node (node (lf 927837191354318982) (lf 13422960712) (lf 927837191354318982) (lf 927837191354318982)) (lf 8389107741) (lf 16980353243) (lf 16980476124)) (node (node (lf 1269787) (lf 15704342582) (lf 1269787) (lf 1269787)) (lf 7896134315035445444742) (lf 141302345474257) (lf 3408153)) (node (lf 29140078370853) (lf 13893198023) (lf 129207851638955) (lf 3408225)) (node (lf 3288703017) (lf 1777753) (lf 9372026984762097385646) (lf 13422362629))))) (node (node (node (node (node (lf 1335429) (lf 14630821978) (lf 1335429) (lf 1335429)) (lf 97318457409680) (lf 48934106505241) (lf 13577312605488510795824)) (node (node (lf 663569) (lf 15033171985) (lf 663569) (lf 663569)) (lf 4228341791) (lf 15101304989) (lf 210015244501054)) (node (node (lf 120407194837147) (lf 109963645616186) (lf 120407194837147) (lf 120407194837147)) (lf 1646665) (lf 9445746397716005191840) (lf 3277083)) (node (lf 30239724216359) (lf 16040845519) (lf 1941613) (lf 3539297))) (node (node (node (lf 1613957) (lf 1105937) (lf 1613957) (lf 1613957)) (lf 1396149973036613654) (lf 15101272265) (lf 9445818464106941382832)) (node (node (lf 10537312403) (lf 10200989720) (lf 10537312403) (lf 10537312403)) (lf 139650795946142) (lf 69825364451415) (lf 141304359002353)) (node (node (lf 10537361557) (lf 136352864600136) (lf 10537361557) (lf 10537361557)) (lf 58829979623499) (lf 15906709701) (lf 3424567)) (node (lf 58827831877675) (lf 8855446076609772716176) (lf 16980517101) (lf 3441009))) (node (node (node (lf 368657) (lf 14630469639) (lf 368657) (lf 368657)) (lf 3825541145) (lf 1558296054712582170) (lf 2039929)) (node (node (lf 118208171532435) (lf 14362001448) (lf 118208171532435) (lf 118208171532435)) (lf 15235375299) (lf 140202699612367) (lf 3195139)) (node (node (lf 10805829787) (lf 138553095848026) (lf 10805829787) (lf 10805829787)) (lf 7315529805) (lf 131407277777063) (lf 3547567)) (node (lf 1417261) (lf 14832836805) (lf 69826572574799) (lf 3391869))) (node (node (node (lf 385055) (lf 10200743953) (lf 385055) (lf 385055)) (lf 12752216218) (lf 68725718605901) (lf 1153058409375531192)) (node (node (lf 101715631349911) (lf 128654940913716) (lf 101715631349911) (lf 101715631349911)) (lf 47834057990211) (lf 12986944728738600517712) (lf 3260685)) (node (node (lf 6509830173) (lf 139653681234026) (lf 6509830173) (lf 6509830173)) (lf 5436465227) (lf 136905372803273) (lf 3539287)) (node (lf 12819243183) (lf 1540282755446259734) (lf 140203773485287) (lf 1187973)))) (node (node (node (node (lf 1597575) (lf 15436128358) (lf 1597575) (lf 1597575)) (lf 11363464596172608667668) (lf 66526963769369) (lf 132507192107241)) (node (node (lf 1712273) (lf 15704342545) (lf 1712273) (lf 1712273)) (lf 8523341879) (lf 9298167940976811278492) (lf 141304358953151)) (node (node (lf 102815008776339) (lf 126456320278586) (lf 102815008776339) (lf 102815008776339)) (lf 12101460469257547055112) (lf 1892579) (lf 3309861)) (node (lf 56628540137507) (lf 62128917192783) (lf 68727060930637) (lf 3457383))) (node (node (node (lf 581639) (lf 327687) (lf 581639) (lf 581639)) (lf 31339772813337) (lf 14564270233) (lf 1859795)) (node (node (lf 12147990677) (lf 119856968712216) (lf 12147990677) (lf 12147990677)) (lf 1441185969646010416) (lf 105784551419033653416149022) (lf 141304358904033)) (node (node (lf 14832345237) (lf 123159664394326) (lf 14832345237) (lf 14832345237)) (lf 120410282221763) (lf 15839543492) (lf 3391803)) (node (lf 129204361732267) (lf 1728659) (lf 139104396091565) (lf 3539313))) (node (node (node (lf 1417361) (lf 15435874311) (lf 1417361) (lf 1417361)) (lf 136901614280857) (lf 121510733439131) (lf 141303956299961)) (node (node (lf 963857191810515078) (lf 15704342568) (lf 963857191810515078) (lf 963857191810515078)) (lf 1459208065340948484) (lf 9371954918371161194702) (lf 3350935)) (node (node (lf 10671579287) (lf 131956428636256) (lf 10671579287) (lf 10671579287)) (lf 14027432139) (lf 9076843046387410583718) (lf 3375433)) (node (lf 4094009381) (lf 120960776290500) (lf 69826438324303) (lf 3359103))) (node (node (node (lf 1695889) (lf 12080021521) (lf 1695889) (lf 1695889)) (lf 4094124077) (lf 12839366271999406604316) (lf 8389369917)) (node (node (lf 101715631349897) (lf 139650057355316) (lf 101715631349897) (lf 101715631349897)) (lf 98531217821735768159698950) (lf 12986944727638820388896) (lf 3211535)) (node (node (lf 1008894837821505680) (lf 138555109113976) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 6375989323) (lf 1630363545496281162) (lf 3490139)) (node (lf 12819226791) (lf 135804653068439) (lf 140203773485231) (lf 1089576)))) (node (node (node (node (lf 873787397950718084) (lf 16107217008) (lf 873787397950718084) (lf 873787397950718084)) (lf 12349513876) (lf 16711885015) (lf 132507192074417)) (node (node (lf 10403094675) (lf 16643981329) (lf 10403094675) (lf 10403094675)) (lf 69823216672815) (lf 69825498701915) (lf 140204310388927)) (node (node (lf 837756402579759250) (lf 138550948364346) (lf 837756402579759250) (lf 837756402579759250)) (lf 128107668971721) (lf 15772475619) (lf 3408169)) (node (lf 95668720124038) (lf 62128917192777) (lf 139104396091627) (lf 3391851))) (node (node (node (lf 1630343) (lf 442375) (lf 1630343) (lf 1630343)) (lf 8120639543) (lf 136903761928345) (lf 1024053)) (node (node (lf 30238650343447) (lf 131951596797976) (lf 30238650343447) (lf 30238650343447)) (lf 4765294659) (lf 123710025195679) (lf 141303956250849)) (node (node (lf 4228128799) (lf 136353804124246) (lf 4228128799) (lf 4228128799)) (lf 129207314768067) (lf 196819964190790) (lf 3277117)) (node (lf 102816082649251) (lf 14698569923) (lf 1957999) (lf 3424633))) (node (node (node (lf 1679493) (lf 16107044871) (lf 1679493) (lf 1679493)) (lf 1531963) (lf 999920078253867162) (lf 141303956185305)) (node (node (lf 48932092846103) (lf 17046683688) (lf 48932092846103) (lf 48932092846103)) (lf 1646789) (lf 9371954918370892693662) (lf 3547567)) (node (node (lf 14966579351) (lf 128658296356966) (lf 14966579351) (lf 14966579351)) (lf 14027432133) (lf 16712016103) (lf 3539273)) (node (lf 15906218155) (lf 120960776175764) (lf 140203907735787) (lf 3473791))) (node (node (node (lf 1433759) (lf 12482723857) (lf 1433759) (lf 1433759)) (lf 4094074909) (lf 139103322218715) (lf 140754468831452)) (node (node (lf 7969822186296669536392) (lf 14630469686) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 127008023060679) (lf 141302345490649) (lf 3326223)) (node (lf 11476983971) (lf 14027448519) (lf 130307900137643) (lf 3318163)) (node (lf 1450033) (lf 9076770979996205891734) (lf 9372026984762366017710) (lf 1089590)))) (node (node (node (node (lf 303109) (lf 16912523388) (lf 303109) (lf 303109)) (lf 1396149973103861798) (lf 123709622509721) (lf 9445818464107210014928)) (node (node (lf 945840594210685075) (lf 17046683665) (lf 945840594210685075) (lf 945840594210685075)) (lf 105015844126878) (lf 53332690001951) (lf 1153061708849987774)) (node (node (lf 4093911069) (lf 123158724870216) (lf 4093911069) (lf 4093911069)) (lf 8560262138234951729288) (lf 15772442787) (lf 3522857)) (node (lf 10920724715757726105608) (lf 8265082710607389065360) (lf 15906726093) (lf 3342701))) (node (node (node (lf 79791760533807327459983364) (lf 13422362631) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3825639465) (lf 51133398212635) (lf 17114783975)) (node (node (lf 47832447049751) (lf 12080021544) (lf 47832447049751) (lf 47832447049751)) (lf 15235326147) (lf 140202833862863) (lf 1157564758855909600)) (node (node (lf 4228112407) (lf 126458467762266) (lf 4228112407) (lf 4228112407)) (lf 5436448843) (lf 1612349146650951718) (lf 3440961)) (node (lf 837765199746654370) (lf 14564352149) (lf 62129856929839) (lf 3539321))) (node (node (node (lf 918828892453732484) (lf 16912449543) (lf 918828892453732484) (lf 918828892453732484)) (lf 1414163272302936090) (lf 1810525) (lf 1153058410315186392)) (node (node (lf 84628054252196339615170568) (lf 117659824472116) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 56629748359235) (lf 53332690018385) (lf 3227913)) (node (node (lf 53328528793625) (lf 139653412798566) (lf 53328528793625) (lf 53328528793625)) (lf 15906480325) (lf 136904835915977) (lf 3408215)) (node (lf 7449485359) (lf 12617996333166656798742) (lf 132507192058063) (lf 1105925))) (node (node (node (lf 1187857) (lf 14362001425) (lf 1187857) (lf 1187857)) (lf 95509714816837451367415836) (lf 14832853149) (lf 140754468831452)) (node (node (lf 50031738724379) (lf 16107044918) (lf 50031738724379) (lf 50031738724379)) (lf 8486430125394151096454) (lf 123709890896033) (lf 3424537)) (node (lf 10773132750418740527108) (lf 14966972619) (lf 1071986469458690250) (lf 3440993)) (node (lf 62125695672361) (lf 53332287348809) (lf 9372022478413690945710) (lf 13422862408))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf7251fc7b90ec128ee3e8875c947310c4332419f9482067a519c01f0036288610181a293f700044ec87e8800327ec0004a1b890a19ea509c2e50a6d283628886308e0702a408a809e804311f433e40018fea008440c80010e0520161e682188e0718cc523881c8003008440c823d100200040598805103a1c0c0b4880914661ad44108815051e192450387b3101a1b6432187cf14351c0e0108819047a000400e801b01c61c0c36a87bd0c91279610e82b28ef31de4367c0690d9e1bda402c633103100864fd80208fc30e5c276471f8f121f443a7471b876229920cec16901c500860ce80208e3329a43a8419d846a1fd2010c801082e1c644008001016618f400e801b0752275c1fb849100421b4c38080e302d220245098821033a1c7a010c63d07520fdc16d802100361c6c3a9830f0ffa28ec52787f48e3f0b6c38f47dd85760bfa38fc02100361f7438f87fc8fbb197c2af880d0fda1fd40c58a5a8e33200431e80010166007400d871910421ab43528809103a05a407186ff0da21dfc4eb8491098613a423188048e33067438c474b8ba61a0a38cc801082e000400e801b0e32208435686ab101220540b480e30dfe1b4439f8a3f05651c66400863d000202cc1d489d707ee124416d87190ffa008400d871f8d0e1f3c36c874f061d1c6624883a9003a006c34387cf0db21bec0718169101213cc366c2d7079d00064fd80008a7f045413542ed8b52017a000c001103220042078809082228343fe419d851e1fd206bc6d70e3d000600087f481ab1ee438c4001900218f405987e30fbe000406a8281043a0a3c4108a530d3e1a7440684bb099a132c404807d081a17943fe881513c20b6c0ce40d581ae035405982ed1042292453042ed81ae0ff40598a2114bd000605b88010c7a035c06a80b30fc200043ee89e5043a0a3c14588210a7e294c35686ab00d2203440488150de21034366874b05da06763f6801f0036080c0ce89c30a75279631e89e51042294c355880d102a1fb400f801b031628e24f2c63d003e006c3f68a5d101a279440486b7102a080c159873f0da21c640d14a5d8c7a1fb40c58a5c94fb12843444a7b85ae14a22d7c5a70cf116b62d685ae94f312743434a77899629d62f8869a94e70bdc2a44a718d0629be502877a94db07bc03e4a6b89de29a6368877e94cf156c32f4a3b803e006c51d47218f921c82532c4b107e9294e1fe83a914260fdc40482f714a516be2d7805e949b265c38a4a4b8f7a170e3c287028a7f293440c864114961aac356881d102a2024206838f0ffa27844eb82db05ee1244261880d100a170c23184eb0a7e298e4ed877a94b7197c2b3855f14b6205440685c10d09298652688190c820ff400f801b1426197c404840d0ffa159c40a87ed1473067c101871b14720aca52fc63d14bb275c248868714b7007c00d87cf0db21c5451d4a5985ae14b24f2c40d13c9295e2e5853e94ab1c8c3e8873a949318f45244a53881a1ff2524ca4f0ffa10345244a4f8302293a528c6d10f6d290e3db87b90e7d288631e865f14421c545214a4f93ba20340c587ec949b19042078a4894971aa43528809081e2062524ca131011291e3f180190cf228bc33d4a458c7a275a521c7ed1483007c00d818b03462034101855b102928fe10187ec947b171c3414a3b833e1fb251cc6d30e8128de4db8538946b1b4c38d4a338c662074518c4850d5219ea517c48b091a28b62d9805e945719045094a298bba1a72513c7c90f8d289620b86649447105c3314a218db21f3c4eb84910d0d287e210865e943b125c3434a1b875205a440486870826286624883f4942f12ec1fa4a158b6e152a509c4bb0752104c1fa4a0f8756283a508c33708b9283e2398456941b106c319881d14170ea4504c2d7090a0f3a4f9c9f3061d281e2e086490d0a1ecc502c7d10f9d280e3db87b90f4d280626183fa93ff0b8c29b49fd8ea61eac3dd49fb81761fd24fcc2d7064527de3aa871c93eb155c32f47558daa1d524f9c7530da61eec32449f18b3a19e24f7c42d0cbd27b63b087b90fa927ae3d8874a93d3190c4f149e7894a0bac1ee49e58ffa278e17b89e1875210541fb49df8d6e197a4eec64305ee157c210854f0c5e0fda4edc7d10f112766056824f0429275e1d4841707e92756296852b06be16ac02f49cf870a273a4e9c1bd0b09274631d86308f2b1f443ca49cf83e601f24e6c6390d561a6a4e5c51b002d270628989c093930a6c13349c78b72252a4e2c19b13871e243e887149383145400b49bf8a2a18c24dec0bf017a26d24ddc21f0a7226e639489b78f561e3a4dac18f032226364c680029367190414e84cd0d4526c6133815908ad26be05d8220935b062c10f49ab85960f524d4c48b00bd269e14e8266934b1a6431849a38c7e268628b8630933f07bc0bc46ef8d4a19ea371c6ef0d93012c36486e2933b16e429c46c38d86000a4cdc51d0a3e005a4ccc00300961b0c3e086e0932f1f4439149958f1214da2d1c5a50b46017a4c9c335098e11524c8c2950d09263e17b83f0931b01a436387c30ddd262e377806893130afc15e857e930f005c4c2c0a90431260e05683d2930325e4324497f815a085a4bec3fd079e0b5c4bdc97b125e102c48d497b8802101448f49798452084c4bbc237048623624bac025012e049c08b806b00bd) (ReplayFast.packedGroup 6 0x298e05983fd00d620a4140887513962204066849308620f8444c8765046e1e1439582209397105c44c82190c6a21c24e0c7850f051a3e028804d113a1a3c247899b8d5a278a35dc3a9131d1a3e227868f075618c41d5844b10521f9c35d899b022a11742be82688d770eac225806f00a21aec4c3c013022a2b1a35dc8290fce27022bdc31b10f9113e2258051009a15ec35286ab0c721ab4351848f089e099a345c3ab0c6115ee44c857b0d4e2c6a2bdc8990af618ac345826504ce1aec36cc63315a11aee037806d00d60144027804d0232004400981c1067215fc33a8b1a8af7112c036806b009e0134351826504ce113c08c8add002215ec318444f889e0454318806f00da20a43f389cb133617e2225c44b10e915ee2bd81c088972c9444c8a63112a261c44e844b1102124422f86bb09e6222436c840310d22cb658b8ae28db32cb4597877b0db21d7458b8adb10d12c5e0458089049e10c458b4b2f8116022427384e9072e05a443e8869085a093c58b4b2d913a2b8e31b88708d77112c44086bb164a226431c8987113a124422f863710e22b8c1fe865f13f61594434840710f92b8e595865f0cc627ec2b2822910d221f44368adb00761d9c06b8ae2965710c4214886911122ca60b48adb164f2c8c2744b25930e2c6a58ac2d70a5d298e4c3889d0d76298c35589e294c721d422f844b11021aec4c3889d0922278c31c8b150bba2234531886c964728ec3bd4a638316158432f83fd086210b4214886910fa22240b482e509d2298c29d4b15811e02342b08626930f112c037806b08fa121426846bb889601bc03584d708e61362225c44b0d76261c44c8a238c7a288a4c3c987162a2c6e319889c8d77112c4c38b15113a228424886bb13c718cc44c46bb90ea0ea431e84170cbe1aec1fb82db0ac2155c44a888d10da17040c586d18d062bc429e46bb882e18f432f822910ea02cc2b08557112a223443685c103161a0c3ea86d10e4e088a225c875130e228458a889d0922117c037806b09e6222426a844b0d76226431e84170c6e21c458d86650452278a58dc8a10ac22c6c2b28557112a21f444683970b821a0c590c603163f1f3c58ec7d10f45278e31e824f10da21a41478a4902d21f3c3ea86d90da21dec39384e9043e0884206818b016621f44f1888c96372254037806d0b0e162444885570a222c662fe857e8d77261c2798b150c8e1aea118c08b011208a4118823d10e221a420c8b17815a03ea58ac06f00d611f424284d4962716e429b4b118a3e18c2587c3970816139a585c0d104a11b4e36985870f522ae24c3cb0b112a013402884bb0986123c4448641130e226435284170cc62c3c32f46d58daa1e0a587c6410aae1594446887d10da0e5c11486a504062c443d186d910ea062c5874b118d4a18342c38678961f1c8c3c4821f0a722c3614085b70d39261e31a88710c820ea441487e70c6226fc28989869617013402884bb0986123c562804d00a212ec26185a7091d2c2612980ad04a92c1e047808d0c4e19d43114b0585ee157c2108320960710843324b0182d213a257fc86d15fb062c29c4afb872e139a57cc28f14922bde10f8af58faa2bce3dc872695e31f54577c7b90f192bb62e085bb111a2244575c5170afd1b5655c86d50f592ba63b287850e55272e41487e70a32272a573c08b011208a412580f910d129a653487b695cb0a3c1124ae38aae1584446889503162b8610181a095bf28ec3d94add80d6013404e811895b702ec1f04ad98406181256bc5bb0d052b5623e845495a711f433d4ad188fa2272567c5b70d352ace55983e0959b05a43f04acb8f661b643e78ac9949221d2563c33b08b928761448a1c958b1a9c33c4a018c822802561c6a70ced1d163ed82b10daf1b5c3a24ac18b9614da55fc5bb157b12743414abb872e180a55cc3970c192ade11b8874956b172c29c4ab3817621d2558c49108a92abe1418220955b1ad433b49ab88be26aa555c5870cf92aa60c5853a954f0384552c7230fa21bea551c4171101028e0b180a301b91b1e3e186c69543059c371c6e300d12a7e38f830a953b1e8c4cac7d113292a6e2e58a329533058414682b2952f09b41584a9587920862370c6e100952a4e29b888c8d8b124424b86c49523104c44046c588aa2212361c6c50d852a3e17283dc951b069c0d58445088603fc081832b064e2662545c3ab08ad2a261ad83570a512a1e2f081950a9529fe17d8a7e950b105c49d4a838c5e0f4a540c283056113fe27f83d68ea71eac3a94a7f8bbe1522532c50f0a592986056821894a70b5c1eb4a33851e1a124fdc24f0cc51fd6218865e8fd3093c330419f8452198a000c001033e08ac3fa419f903227ec3f84001903227ec3f88a530c6e207400087e9086202cc3fa87ed14ca20040cf865f0c7618e4406882103160a3c10f87230db21c5451985af1029067e2b28557033e1ff4406871505ca2982532c63d0752197c1fb8557033e0b6c406871514c3062c52fc6d90f1214ea52dc5d71399067e00f801b033d294e40c89fb0fe218dc40e86b10d4a1acc40a88211012296c529880094bb14a433a83ce94a7007c00d87f50fda294c52746098b0e182252dc0b30c7a275c248801f00361fd43f68a4914a7080c3e786d90e2a068a527c49d14930a3c3434a4785ca127453c8a4193da)) (q (ReplayFast.packedGroup 6 0x304442844b011e022c04487e710522d3c44482d706360b6c43682490f6e2204249840107ba2b7e56f86488f6f0b5c32083a905e20fd41e98095137e005a391c2311132036406088850896023c045845f0f6e2d3c444840b16a619041d48ab70d460fd4324828101661ecc3e88723044221d23dbc2310c020db43db84851111298e14788748f6f136c35f436d8462226406c80c1110a112c22f8a63112a1edc1b689f9811e02244fc4a63811e023453147b7966a22342ac836d90fa21b4047808b0a162224205836d1142125c587877f0f721edc1248648966b023c045850b11120db4450875d8b822cd21b6c08f0116142c444808907d6220443a8493080208dc32487b306da1f4443e875d05ae0c6c16d83dc966b023c04484970d061f543e787b90fa21e343bd8b0f10fa0b5c18d82db0a6d08c606c80c1110a112c047808b065a2254118889116ae2cd42b2855710fa223443685b9169a22241cb8b610d36155c44688a1092e1a0c3ea87b90f1a2bfc43a4b618d4a228424b868316bf080c5aec7d70c162d6e3d587a8969b1acc2854b3596ae03641188891065a225406088850896117c32f86a50cea1acc4508889092e2cd41e08b4d16b3143c2954b4d85ae20a4037888d0fba0fc456b8b4d11012cd632f86b311120cb404780890fce20a40378529064618bc28785130a2a21f41e982ff002e0fc4052888110d20ffc59a4b5781b208c4448832d112a221431c863b0c7a22844468875110216ec2538ad70faa1ee43c68afe969b1f5416582d70f7221f43a88b4787fe0ae61728397061508c603780510b3a14442bf8339057a14ba06cc0c100da01bc15c8b4d01b222641188b470bfa2d562ab852a968f1a9433c423180da01bc33a859d0bf617e431f89f481b30ae45a688950b6e0304442844b011e022c044806d00de117c5a385870cea167428585f911120364118887d0ab20c8a118c40b072e180c3d387a90f721eac3db87810c922c3c118849311010366045808908be0b2c16b83cd10fa102c1cb86030f4e1ea43dc87ab0ea21edc3c083130c9213bc06c822901f621a25a6c06d00de144428785f8968f0ae444a85b7110a2d344468b471142117c2428889092e1a0c3e787d10ef62c3c43e855914f52d1e060808b011e112c5a78889168e2d34446863f110a117c5aa85290ab2151443e8b4116a52d565a6888d0c7e0f043184b538116023c5a788891102124c1b68b51956e19225a7c6a90a152d3603782b900da14cc2fe889501822214225882908be12144448b47162a21f429787dd07822d24440849305ca2d2e5878b2307b92d2632083f0968f10044408b458c822d0e1d48630857316dc06088850896023c045845f0b4e2d0c2b585d70baa1444450888d065a226437b88890572102c43e87598ac629ea37bc6b50a150cb62d3808f011a1ac42b086288573125c412807f0d061f543e987cf0f721f243e8878d0ed61dec27384e90a7214dc221844506d20ae419f8133065a1d6439c86f700d206244364b438b4e16dc0608885011e0234045808908be2d0c28785550bba14a431488a10d621ad444c8889092e0b5c1e6868310fa1f543e7840b0f721f443db877b09d205a443480fb045219225a1c06d00de2cfc2ff4b4187520fc259fc5a715892cf6144868487d7190434d40c181820fac2148898967717041728b3994821a0a59bc0bb046a2b6c1478b3395d20882378c6f100d1272e288852e8f6b0b941f146f98aaa14a21f5c3eb01811bce101886c87d718cc242889c81830ff4442844b01160224026805108be222424783c907d6272c0788419085e10c4114888110fa226424980c1114219241b6c7b70f661ee43e8877f0eba2c3c1ee889505ca1a9c599888d055718fc34d40c18862226420c888101a20aac22f83fd09262cac53c813f0d06078c412807f0c921ed43d987c90fa21dac3ae8443088a0f741b6809300d21bcc3d086f914920302595c7d50f721edc32449cb91120fac22f89cb1132105c440849316552cd62498895072e139c3bf8ab38f721d845594b2b882e22041fe8b2b10e92cce2db85dd111a2cc61728b2f87ba1d8c549c7ab0f1e14da4e5c86911120ff422f89cb112a2a4c59884151102124c592cb250f722cba549c3fd0f6e2cd43dc88810efe105443e839702d213ba4e5c9cb114221a41dd888907fa112c3538b330f761eac3c78b35110219041fd869b05b616dc2ee8a92966b1ecc3e8875d09262aca599c86907fa2b72598c64707fa10e411886489397117c4e54b2f8efe2c024e5c88910d20ff459287b90efe272a592c7b715bb092c32449cb892e2c021f5c0b307d622844e582ab892e0ff422f84190862220444c83e10eba1d943e887850ef61ecc3ec84e914f20aac32449cb80d620a44e580cc95a308644384a6b94de13a2531c5a70c49113e57a822087d70eec1fe844b08be113c43c8a63082a106420b83eb10fa21a444c823115a2125424c8a6b0c622b74287888c94d71a9c32488950f6e0e5c0b48a6a95bb1a7c34d82810b6e02cc412807f00d620a43f188750192024411087290f561e3c29c853705be26d2568c86902d213a4534ca690c9108c6118887494c7220424980b307fa01ac4148875019a10c41f088990eca1e143958283046e0882227c44b00d620a4531844f0d3e1904067809904cd) (ReplayFast.packedGroup 6 0xd320a2c70902891b9e385814480d31bd4034404b8dd6012a372c6e500951b2e373804a80071b2c00149d38a3e274a4dec02b137926d601689b4930f0ee44c34bab8a222eaa051c24101452ee62dc8a12945318fc5144a878a362a1a0bfc01f02fd064e016819285df00bc177403f803600fa01ec01b00792ede2b28b0296fb023c5be47dd806e1f721d2c08f07490c1601b830485fb00dc17e4301806e0c02181c03706050bfe01b82fe808700c402143a7811e0e9a1cfc08f073d0e8e04783a28743023c1d040b1804a02c2103c08d040d05b6045816c82e3022c0b84041806201024e7c037139d032601980c8819b00cc06640cb8066032a0ccc0350331065e01a8196819f00cc067416f811605ba559c35115652ed62048ada976705a412082b097630cd422a47ab963e1a123cdc7ab0f352ebe0c082db0a9d29fe3218a7e94e7190c53947978f921e5a5d6c6390d392eae2cf857f06a214a25d4c15304cd2e9e2cc859b00bd2e960da82648ddb1bb40344ba383ae07025d0c64109761a7a167c31106260adc16746e980961ddc3744b9f85960c2a5cec39716422af23d4c7a90f561e023dcc0bb045e088c57483e48ea31ee43a883108d8f1b1c0014b9b88be13a25ccc5b70d452e5e0c78538972b172c3414b93837a09921f9c62d07e52c0e31e8b02972318f43324b1d8c061e2658e8788971f289c3d24b8d80d21bb436d4b8b8b0e1832176c5ab05d92e262e0853896670a5412e42a381762ccc5c342a1854601dc1504b878176101c1f14b8595261a125c1c53d0f1b1e343dc87d50d0926a624689a897030e5c2dc85890c052dfe139891096fb0d6c1cf4b7b84662de6141821e9377062c4dd468f83161a3c29b4a6d806a29b25bbc5e505361a7257fc5610a612b461d4841707a12b2642e807c8f8318e432089368ddb1f043764ab3857a0cea520c945085a24723e7c6c10d35034e060847d01a51d8658383dc8d1f26e410f40d98d4a2aca069c0d30792227431b8ad081a7034c44a856101b22284118c6390d56197a06cc0d3112a117c060857901b211cc4448561111a0f64347887d05ca0ffc047808d01160224036806f0d02127452086230b6e17fc55e85110faa1f3c29487b90fa20f343b0877b07ca13a405981690461290624e85951122172c5208abc8d1f159c57d40d381b22234225806d00d6034c2db85c11592228431c868e8f1f060429d464b84061832069c57901b21e3c44e80c108e62224446845f01a515ee325863086db023c04482db05ca15ea069c63710e20db458b887d10d221d41ff839705ca034c57f4b758f462b8e101860a8f1f0364446842d10fa15e417280c108e622241cb843110d20ff4225806d00d6117c069878f0c9a14dc2db85c111421a3e347829f0d451e3e1728ac90a6d034e3c4878f0fa21eac3bd874f0ec60c441f180d309dd2b262db85c111422ace31c869a933706f41344879885a0db23e3c5e70d35036606c851701821e0e31d868a81b3155c3c1863b0af2117c5a7889d0cbe036435b86ab1112228424e87c70f9e1f443bd863710e22c5c434840316011f1e35b88890d56266c45040d98c7622443c18b4f113a22542c480c108be11cc33286bd0d1e21e413986730f8e1f2439e80d9050621d23c1c50f0aae0ff42bc845f156613ec444843110d22b8c35588a1093a05a427487830f0a1f645644ab395662b8e028804f169e16d41e3852895670304047808d0c4e17744508b710af2023404786270b6e0ff424e868308621f5455988688af3030423e85788dff1ee437f4a9395261f5a2bcc5790db22a8c44c4579913a15e45714b6784a219922bcc0c108e6222436c88990896220431e83b107ea01b4035882900de014458b8869019202645ba88a10c622d9c22e85790d460fac347829e96eb18f41d883f5013221d4037805116ee0a0414a8b7510f12dde31e83b107ea0264059889d10ea1a04036806b00de01441538169046a2dd443c8273056229541104b75930e09ac318857d08b92dce3dc87508d77105435d4b7188e622225b7c50f0c612db605482148e5b1d1c3964b6b8a2214a236cc6d901812da623980c096cf004c04c8ac696cb19045b1c3b10c612d862e085bb111a145c44849fd93fa0c2a5abc6430c612d4e2288266969f11f40604b4d8b72224259ac3cd01e51aee32186ba85571a9c2ee82aa960f26dc3b14afb811e0224414806f06420c8c168830495db2d6c3a04a678c76299a06cc22901b12b2e1ff8afa93af16dc576499b94c629e23dbcaf10d051d76434897f10e108c6079886881b31bcc15740c18182112c047808b009a014406c889d091e142c37b80c101b22274118844b13c60ea4036806b105218f44eb83f1016618dc4388b1706da1d7428785570cca08a443a80c9051e0884008872d032e1d1c2a587db0b6e1a123aec06b105201bc17f801301911c9e2ab854a8e47104432442318896023c060808b009a014406c848f0a16227411886f7933622821b6c56513f108c64408885094e036444e8ac90faa1ee43938a6310ea18cc31b889910e22c5c4348235135d036606088850896023c04580d9046222641b68723112a2c1c37b85630d4e222443e886d1142102c24b824915961922391c4850e4621f43db88a104622264060888508be22244fc85590eba22323dbc2311132))) (q (q (ReplayFast.packedGroup 6 0x30761368c1c9417106c5054cd5884e334e23983ab0d99334631d855b0cc9320e1238c82856f103415b4ccf88be19f2666c24702d20aca665c295140d06160c28538999332441ea4cc788fa331a63ec28918f9331e2d3867c98f3156463c4cc58ac21af2541c42d0aca0b5c541852c99871b7c3724cc1995e0c2a65fc2dd07b932f605083d499770ea420a83ce997310641e84cb7875611f41e84cb5875611f4366480f886e203a659c39711892a4e1d483ab17c91d2e2e982e315261d2a658c2d707a50e560438394995f28ec3a74cad8c7623ea655c4170aae2e42414c4371051263e210898e905b18ec4164ca98e161dea653c289180709b46014ca586ee0e8a651c04301f5328621686cc993f2b446488a8a9927324c22a4c9d8b2a14a264dc289176709b45d94c9987fe0e5c565812109d9325e1c9858b0c05325601d830e9927054c22d434589da0d142744c91824e025c0584c8f8e5e1cf215bc03b06220adc1894c8d84da09725f8c02f00522fc441f4c8b83162562644c55914e5321e2ce867c990b167429741f98b9207e2641c28918fd32061a7839e98ff09cc63ec169056131ee438800b001e00343b74c798a1e29ea3bac3a907a511be23786cb0ee931de006876498eb1d4c1854c73801a1ec2638c557186530962358c2498df0a544804c6d8b96256a1c6c38d09d931ae20b8431115931a616b853098cf1b3443d4c65862621ea4ccc17b1331318e16983ce826f04dc2744c6191d217044724c5f91ce16ec4744c5d88be19ea62dc18b11b131662e5894c98af253c2dd894c98ab14442954c5382ee06fa50cc7250fa6088434380b31431313621b8c4c8847108c17b83f698a30b2c2974c4f88422fb2626c5650cbd287e31e8a1e989710841914c498a3e06cc2c04c478176228a01ac00f001600d2622c5110b4214ba621c03b062530b62878c2c98830dfc5594c3f8b76264261ec7090fb530ee4a585c1129d30e62e08990986f0e5c20684e6986b12440598a44856f0adc1774c33882e18f432f488b9116213c3714c3182d20382617c5b915b130b62aa852a984715546114c2b831206144c64c2988320f3a611c50f1845309e2308c258722139a611c5a70a5530862d3861e983f2a241cf4c1d84060aba60dc2030ffd2d7e1cb8b5e9833062c55a4c1792c20e5c4914c158b6619e2609c5570ac230041cb8958982327042734c0f85962992606cb231595302e4f6868298131b5c3ed4c078a2216742954c058ac214aa601c203047e0aba600c5570aca24825ffc29504412ff61c282fc97f7143c2ab863b0a912fe61018ab885930eb416982c897ef143c29441f983f2182a5fac55b0cc12fb631d8bec8207040c4cc4bf38b4619e25f8c39706212fbe141890497db157c32f4beb810e020c2764885910a003c005800d0e8d1e5610187fa826b1c2c3ca8a8d0ae1041609a8093023a041251bc7bb031628da5f4c8e10926237a5f3c9330bce24c25f2cbe517ce24f4253892e97cf125c24e892c97cb255449d849312912f8e1bc838306412f865e882c507ed2f7e1418273055d0e561ca838f0dc52f7631987b097b702ec1f2423d847a230412688a6847b08f411d88a297b3054c08c4bd783da07c40bc4bd5832a154a5e9cba70afd2f4601b803307ed2f3e45b88b3170222aa5e6c15701992f2e2038ada979322dc32588a2978f2534231894097832f045e2c2890d0d2f0e2dc856e978329244784bbf852a1a1a5dec39700760c42267c4cf070e135403b81570bfa15141fb44d380ee135a267c4d300f2133a5ddc3ad0a3a18c2424c849081610444584849923e103c455483d909220f2540c157019d271e28c854890cb271c4a640438112010a430c85d118208d4451485d848e08cc4534859915e02ec47b4849909224bc20488b090ab0f4c09783ce90a30ebc318484d83aa1602424c401081e22b2422c7c308021f7a420c74708c61f0a41ec951126e100c45c483991c6237c20088ea906b00dc01a8552906308a412788b711fe05a4540482d885a20a62af8664904f0a0c11982ae903f14441d582d3102f0cdc1644813885a203e2b28664900f15fc0eb85848fff05a412382b48ff70a0c119818b043e1fbe52a82ae8fcf262428882d9067215fa3f2c4eb0f52183200bc817002d1f7e40188288fa31fdc41347c9903e1f7a3e1c80b0fa11ec640d87c88f43208c3e1478590261ec23bbc7ff0f411dbe3f987848ed71fac3bb4769901e1dba3b2c7ef0ed51d6e3fd87688e8f201c3b247398fce1d6a03ec7e50e8d00c601180308033006439c40438046010a020c023008100fe040803e807b020401e403f805200fa01ec0290079003e007807c801b003403e400b801601f200bc859002d20a64228016904f20e400b47df90c2005a3e8c84d002d1f2642e80168f87219400b47b190aa005a3d0c841002d1e1641a80168eef20b400b476f90a2005a3b5c831002d1da641e80168ecb212400b475b9052005a3a3c827002d01ce039801680e301c400b4037806e005a01ac035002d00c601880168e731f7c00b407580ea005a019c033002d012e39c804a80d31ddc03446cb8f421b2a001c7b100051b7e3d886de8e1b1f0c38647358f921daa397c7c90e5d1c2e3e887688e131d1c39a47058e8e1c121a6c78506991bd63c2876e8dd71e143b2434d8eb6) (ReplayFast.packedGroup 6 0x2254436875d19a621f4412807f0fc602fc05e823b0c921ecc50289971476368436c8cbf147a0a5c4c646d98db2365a6d0c23b1b390a5e14b85c90d1136760c18d36947b281451e4c63875a318a573c75d01662b9c32487b3140a36726cfc2d31b3d367657d888d0a1e36742954d9f8e720ebc05483d1196e03026cec633113a16742d38891112a1b646cb8ad68aa318ac2a8475d90da1b646cb83e10dd61ef43248635045209343ae4d9b92fe21a26cbc08f0116124424e8d958a0a2222669cafb111a27e62ac89f895f736546cb87b319a6366457d887c9b3328ec5474afb8a660f6457d856305ae22541b685c11329334e34083d9011e022c035806f19a5365e34083d9011e022c035806f16a2334e2008405111221f466984d9018214126cac08f011601b4035806f0922129c24e8885111211cc2824d9388aa22126c8c0ad07a1363e07d80f9014a033a6c6c3211a2a0c8a6aac63f1aa9323e478891918322442413c283104e323c12d4d8b837a160a4cfc99f04c9362651d83dc9b0f093c0204b31880e2cc22d6c3a90b59361628a852e8b5b105c1e744898cf612242d686789b0721d4006800b001e1f426c0c5130a2a1f426bfc91716f2240a698c3ab1a622a2a3b5c869001a003c005876a9afb08ac10f4d1f8646347c18f4d7b8b72239a6bcc935180624226bbcd73043e08840c580bb116535d645f88e511b223a43ca88da9ae726b44984d0184021b8a002c0051a0128b60028a2c9a5300146944bf3800a2fca01ac005006901ce002807297a700145e94071800a01c2019c005006501d6002807497a300145e84037800a00da41ac00510692f860028be0935300144d442ed800a0bb25d3c005174d16b600285ac93ab00144ea405f800a017a2d1c0050b4535c625386829adf10bc0584d6d885e03ca6b5c351067135a609481189acf145c31f85529acb02bc10c4d6396b62ae26b0c6430aa5357e14787d09abb12742734d5b8d5219da1b8c3e306e20f826acc0bb01b9355e2b384330cbd35562f3869c9aa7129c56b4d5189260f7269ec4c507e934be17f83fa99cb129c1f04b3788521ab43314823894e1a1a40dc49307c1202e22a8803870e15fa30ac6a30c2a1a7a3fbcb0707c51fce0f081dd055d01562888c84804f02cc0c08224804b1ac45334005800a1fcc0128218800f1adc53340058fee0014411828f00aa206c01387db0dae001a013c7f7004e200c002882319ca293c405481b804e200c672880b000a208c3fb87eb95e61f54527405580aa1fac31a843110352a06172818b0b822e0a0e4c20300a70e5c3054023886203ca003c7f719ca01543f5822b00a6009401182210166001c079405785360992004c1c9055d001e0ad816f0296051c69e400580aa1fac0048007000a015c2188b3680af00140048007166e009c67280550fd6014c0128023000a18e402b86a51a5e03cc0678a8102aa1a7a69ec7f70012001c0028a971a791dd620c87749987330c01e402780aa1fac20c80269a9f07cc1534d4d83760a6c1354d4b84f20aba6a4c22b051a02fc110499982fa266254bc22b05062a5a6a1c5bb0d0934f6133875a99cb01543f58009000e00146728d4897b303dc07d8b9b8292033a02ac009000e001402a8b378c6a1ec202ac005000e002402a8d48871b126c1c640558012001c00280550fbe105c01340559a7a202c0b487f7045601540298009000e00141ec84030176350c3a38493166e0f844118767147e18e4352872d0efe088414082830d3e1a743ad838717b213441358077038215d45cd86769a7b34f400280070012352631b87c899fb09443314027804e00943ba405780a6009c012805707a633f41d5848e9a8f037c55282229a8b062c3dcc2e50f710a662e786ec816f0a6405b82209a87009c0128d4188fa34fe1d583d48e6f1b2c39b4ce58856339269ec42919c934ee3968222826f127c09b4a7d8b8e29f208fc2b3023e0aba59cc6a90d3512b62568b389a73124c5654d37851e087a697cd2d1a5e05ba69ac203104d329618f8ca5064534ce0c587649a630dfc22d4d2f82961a7a696c14d02dd34ae2098ce09a5316842cf805e9a4f0f8c692cb070a75348e38f8310855b062c05d82e500762e1c3b18767146a1c1439681a101c20ab41124d218ace0c8a68fc2c306ee0c1268ec2e905d6263268dc10d08b534662ca852a9a2f0e741904d1585760c12689c39d0a1928be5178d118c6e25ca517c64f0cf219ec4508823145d343e13987949747099c13481eb174509f613e8163056934360a6816c9a172224006800b0f85050e01786c9028534263c486049a0f053c064414386e2050c4c54d05844207841114d03890a140a680c00d001e00ca67fc5d50a9533f6012802707ad33ee1fb83830fb933e62088407126d33de1c287dc8df30b6437c4c65810e02046324cbd859632f267ac6b50cf52ce62e382e1167133ce07087050ecd33c621588b88ef30eac23983d0895f1de425749f58c7627d2677c2c106fa0bf266cc23f19b133b65778a1299d70e2c2854ce9810e02143054ce78116023c2bc8508945b16c45164cdf82561432225c44b19bd33960128027090a0f5a225c08b011e112c2864ce3890a33861d483d099bf022c047850a99bb0b5c66dc55914c932262878c88983b0a2460e4cd98512307466bcc090d0d)) (q (ReplayFast.packedGroup 6 0x1afc33b8b1a904b1bcc2c383d90af219f40458889072e102c37987a70efe191c30083d90af22274360858f104a2c3c2768ae702d230a443448258c820224036806b00de12441f585b70c1620945b18884904b022c4448463092a1264277816710491bce3d3808b11120e5c379860c965b09cc69a4a9385e20c6a50ac63f0c6121e61478d7c8ea321e443e407f80fe278a0e5c1cf0396066a046c3ab141901fe436808900fe0234446863b0ea21f8e1de86308ea321b403f808d111a155c39bc0890a590db6165852c8693060450a41e18142170c071408d882e2204045888910f221f45968869081a00ec172808d112a0e5c3a881e0811b105c0468880811f34ec3c9408d8ac221e443e82e5165a21a401d80d301162224047808d02d2091c1a488a10d56189c2db85370f22170c39b88748693022c444824702d20b94206803b093a36243bd86fb0e9e13a4071830f15ce32f203fc08b111221e443e886d165a21a4206807f028622341a488950ac208c45c888a1110212741728875149227b45ed43498116222443c887d165a21a4206803b01a60e5c0f08b7318860c44165836d0b5a22020f0c08b11120e5c3d3864a8287155c31d866480ff21b4596886910f221f411481e10ac222540458889072e103401d807f0fc6050a0f0c2290116222443c887d10da2cb4434840d007601fc3f18a93112a0e5c0a1c1690406192c3d387ad0f5e03545b989c10dae06840d18c43062213bc27682b5056609f40f081cf0692050a549c2311142022c444822910da21e443e8869007605a443a87370df628145248a4f1526220431e836a8e6f022c444887910fa103406980e301c2028405d8ad1110109fe39b827e971b2e3401e4cd3885e0f4215fc08b11120ff420082bf110202b46704a01876228025b8c63906d52b9e045888900da01ac037846315cd2da60bb819696c3028469f478f95de1e3a598c01301610136045888900da01ac0378491092e22140268456962f07340e982b486970d2c1a384ee809b0cdc0264ae7875622123c6c28f03161e3429c4add8b2e19f2548c5bb0f571eac56c47398c7a18c2026c06b009a1ce400881bd022d1ce6036804f0e7204540df4a63892e2922510c2c105fd1bde2cb86768117022c43e8a21089721e444c40c199da1f52045c44b0182227437b808b16d2023c510889908521414248868114c60224035806f1522220426c83ab0d061f54318863b19da2232548ca21113218f45484aa390d22c5c57d4a6388962a8c35b8a62956f129c5474aa39546228422586ad14c52a8e44a844b16d20304044808f011601ac03786810b821ae444684290c761414548868b09b12a460448b428897112c2148a63913228860608b1a93f308dc1124825904a01fc3f1897583f634023a5c5570cc1107e1dc811508ad0dce01d824714410dae0448630860b09ec157429786d60dcc30140c1811e022c060841f0d661ad43548899052e1244282830515211b162dd8b3c860b107c35988990d521ad414b88a100da01ac03784a7060a221227dc28f135d11de19b8454883f030433d4305811603040478297092214141fe88a1112a10ac4348add0f66281464383ab08aa2a2c036804f00de01444488ab3067616ec1ea80150d0a25d40e0828104c90a5e4508a63052d030623b80c0852f228444a830510d21a1c3ea8a51156e107c440829707fa192220fc41f0c6a21c40568ce2860b092c18288810d0e1f545288a0b0e4621f2182c297081213ec56e87b3140a2b5c6438890858b0b1417f41dd858a0c12090c1cd055d02260ee889d0242226431785130a2a1ce431a8871015202242918b4f07a9022655189f90242226428a85130e7218d443880a90a1e2234288889103ba2274317874b112a16e432487bb0f661d4c4db8a050a6e0b6c044887d177222042bc86c507aa0f4444482cb08320e5c4348c4310d92a8e09088990c6a21c428a81dd113a18bc1fe82bf1b3e0f3a4fcc1211132145428987390c6a21c4054875d8452085a044c08f011227e2362c50f111a144444881dd113a1b1435488a1153621d2362cce70eba1b124fcc2d706391d2e047808d00da01bc2d386230c521a9c2ff45218a4219f2362c49115ce2282196c11504d10afe060857908022dc20eec9e3024318bc0698121194221f2090c12111420cb444a89f91112143c446851111220afc06981dd0dde22720eecb810f4e2bbc5dc8aa282430cb444a89f911120e5c287888d0a2222442dc805100de144c19d82bf07fa034c412807f0fc61b14341874b0faa1f5c3ec8aef16b627045dc8ab5192e180c30584e709da22042c681dd02421094364886902ba262a4fcc429057d0cb628785110ac227e4292832d113a1454289873901a601b4035806f15f618bc05483d493f3023c046806d00de188c31486ab0bfd0afe4fc88950c5e034c1e782bf07a218ac047808b00da01ac03780510a1e144428a8ca1111a0bfc448833b0e7221f42dc8097014a025422d886907ee22144408b310922124c6ca49f98c5e034c1e789f9011e0234036806f0d56143c28885230a4a17fc3114afb8c6e31ea573cb610d051b1631786c4947b045422d49f98c56197c069862f0a460f3a3aec8810976339a04dc09b0c611b6604d80ce852f2bec4468297080a27e443e429790ea2bec4468ae70aaa) (ReplayFast.packedGroup 6 0x298c3ea87db15e61b5c6b98ccd004a080c49a43bb875236bc49b83bb0cb619ea60ec22907521a041d58daf126e09b460e8db5085231ac4978be519ae31f260ec2290d021ac4359893517ca1a1c3ed86d7183a231a6dac3a91b5e24dc316865f0ac20ea447a83a91b5e24dc49a826d118e1e544fa893097fb152c5fe854e837306e40064d5b890a356a6d9c5f30d3936c6516867c9b5f0ea431986351272237c6d6cd65145a18bc29783c10cf936ae32588c69b530c9c3714da784262c2410c44898d6a12220e7c2e5094e2472090c1d3024100260e780089b3b08cc6ce4d8783620992026c04d1b0d12260268488945b01345164d29809a34a25f9c04d17e52f4e0268bd2801b0134006400b809a002a007c04d001d26a602689a885db01341764ba7809a2e9a4eac04d13a9273e02689ce80bf013402f45a3809a168a6b4c26904ca05446b44da5809a00d4005800f001a00dc2a64da3809a11fc23d805e9b43124c5474d9f8496102432447b5880a1ed26cdc5130a2a1ec2639c04d001e31ca564c04d098e13245644d97809a26a42da4d95851e25b26c9c8f90316252a6c5c28f04412e162e08b849af718ac52c4d758a0e142c1ac83a09acf013425d8ba107d60a744e78b4907f234ee1da80c898ef01340078c76971f2e3c3014d1d8702341e1d8845d14021154680c1291131339e04a80c8975305645d44ce383e2065a660ccc107c5285e20e8a1699c30134241848700bd32f61018ccd13b222ea640c3ff151d314e578853898570a3c3444c29809a0034005800f0eb506fe0f581be890301342408bf2982326dc3eb85c115792fe624e8b3a97c30b942038bb9160e0f925eac37d05820ce25bac04d0662017c23c810708ad2dc6283850908360e8244cc14f11312d46095816c969f16244734b3782b22cda5a6c5550a952cde0a88456964b04341344b1b85e60fc2573c07900f60a9a551c5cb11cd29be5378a78954325dc4754a778bc61a6a063c0c700e10106026804094db0dd46404227852a089a517c3a10a0528865ad860493fb075410349e382c20e524ebc41d07e1268e2e5878c931306540bc498186a60cea450c22b155d227646d82731ae9226604c811690eb013434f88750d35225611a828318fd0016026800b000922464748d7b11c922360db8264869f0dd41a783a29117132c444c5ed0d3522060f985f890fb0134006800f00161f2243ac155139d21c60f88035809a00d2436c407055913ee11a84fa8fcf103c592422f845e26ba2fbc62b0fcd1546026812700bd15362a8854c8beb17d403d85f6855b08cc1564869805e3472414c02d18551cde2028736904b2034445438d87fe0e3237cc5a90df11f9e3178be08ea3190453b46f38b961a12211c643084519ae31d88288af3146c5ea444b8a3e362a164c639166d0afe2f38d6681a7104c671408b8c7228ba044c513059101fe0f48c5280df0df4510406d8132341a035c04d001a002c007876880a30134005800f001a20d2027c04d14d900d60068034809b01bc036806b009e31ec026887d00a2159431a889880a30134028887c809f21b4027823310e901460448a58809f01fc028804e80ff01343a84051809a21f4225808b1112103c15f8868809f013443e82d711320224297804d10fa0b5c04486f3112a14b42ac864910da22343dd820316b6161c4128b4d0c090136044804d0de6013c6028898809f2c6c02686f310e10136027887101162224036806b00de2274026840b081a2a8c44c404d912a22745a888910116260435e857905a62284027806d00de014403f83390fce275c2fe8633009a22641de89f480ff225444e808b13021af42bc82d311420c1c1d5804d0b6e170444689e300de155c5fd8c3305f901364c088a1112a22745a8889100fe022c35e804f11120e5c3198899009a1a0c3ec866b1821013606988a10116222424e804d18e222024c0c04f0af226244c08b7111312626036806b00de0f041e2867d04322bec44e4981809e2a844488989111a2254045888908160e5c2bc82cb01122d1444082e513fa26024c4c579011201bc02885e7131215fc19c83ab13452a86027889516a22274438cb4f0cf90dae0b08aa0809f22542c3804f06d6226239bcbb905ca2a7a1b5c08b1112102c438886c809f209402780510b6a2dd435288910b0e022c4448895072e0dac1d4873686d7013c02888250b6a2dd435280d31122161c0458889112a0e5c1b5863b15ce22325bac0d3009e0144412867b0b691cde39b888096a3162403f4b21892e118c2734a0394061922026c08900da01bc45085fd0b0201342bf4ae7912a16e4045888900da01ac03788a10c061e943d18797140a15bc56b83250922125c6c94737912a022c4448ae7114115e62bc873695cf16ec5908abe8af32b9c44c85791102158444a886d0aae22345a888a101a6022402780510a5e209437785b496a30b940458889072e17044ca8b7495cf15e4573886d0aaa2254045888911020ffc044852f0b0e21c631a887116a21e9c5288649045209346cd4b5181162fe44444ae78c8e0c1c5738568904b161c2ce88248af315e45a84bdb802202c25a8c89515cf1bcc044852e8de7161c2d388248af30f642bc86f30b5a2262379c6f314a2022c444840b16a1209603f889c8de7022c323860107b215e43798587104a)))) (q (q (q (ReplayFast.packedGroup 6 0x8bc45d4e078986381a72ece17036a16042c183350bf9396e0aa80049ca325c44b188d312b625a472889009caf23bc47488e511ba394c46f47b9921a23c4461891911b6241c48789091152062c24e83ff0f710a8672b82a09cb32af44844e578a46395431c868a913b22744764e55837e11f47128805037d11e623c805e9ca70b945c24e37825e0862711c6390c61383616b85689bcf242405d88a89bbf38344744cdf92ca24a449c895d177225aa5eec1f30d352ec60bc80729487092c52147a184da1e824d2c1eb03ce076a3d0c917120625744b5879511a91a664a9840112711a5e03c8151156611720dfcde70d3206fc2918e17190e0b4c1d58e2305ae0b6415286971c9201d43d085610aae0e842fe8581036a017c506857b1bbe194426b8cdf07a11a5e15283ab1c2e107c5c48075036a16040ed8a0d0c2e150c2fe42a5875626941d58b89036a160434b8a0c837f388c34c85231c2e06fc15247a180162f720dfce230d32148c6f381bf075626920dfc3ab1c2e2a2c3d0811700b206fc2c082a50d2e18c23d0c3b91762002a34cc67d1bce38dc291828105a60eac3128e4d022a18c434c8bdd0ac2155c3d04bdd97ba1f223d0c7d10f421e1400b87650ed239467198e4f95e21bca684c2030b7216246844e4d883e392e71e84549c93002c1bf8a3d877228f2723ce2712dd39164b2890312ba306446a4c8f921e323c4614c5f98be23ba6b9c8f51ae6231a721c94f1296253447c8e33119538de71b82a09c8318dc46f4e3f92ce16244b64e378a460eac4d2845708aa054471b4e3d95660af403a4e3b875638ec22c4aa39546239271dce1507a10aee15d82fc9c7325942e5895c9c6f2acc03d829e9c6b002c00b4e3383162672121c2430456240270ac0971c2938c628a8e209c5f19641094de79bce388c00681eb009e14540bc4e2d925225944ae893912d622ec71589029a8b2564468892511fe22dc6a289349c5702ec5f04e259c4a38a63198e278c6e23aa712c96f0c6a23b2711c15902a22a2a710c1ef036e05e270fc29b053a003270ec6f31c372bc460c4e198d0e1a146fc85c11bf5385e0f981eb0b01385609381169c27239446f88e311de23a46088e0c9c2325ec493893707fe25426f3cde71c1f01ec03c829e8e6f0e5c39b4e0d91ca237c4738bb911b9382e4a5890f11ca2ecc4594e099b26232a703c3b11691379e03d8de71a62098428a85551bd538161728ac09c0725c4319897298db31b44b14e018d5e140a6ffc9770c9137d64948df512d537f64b98939093a254a6fdc94b093a24c26fcc96d126a12744a74df78a36274255fc95f129624c4466895711662afc6048c1c9beb25cc49c896512a625746088bb89be724d44b6895912c237bc6f8c5cb165d37be4ac82e5124937b61308deb833205e26f3cde700f2145469882611bbb37740bc4de9926e12744a84b9d8b762e726f3cde70c7214543454de78a2a0eac16b8a150ad1379647988ff11fa23ec5c088f894eb18fc53a4de38c860fda5a8cb510a0937864da821e9bbf04341d88457098a0a9c1334bd380be0cc45e94ddd83de0a9a6edc14f0132033a23bc3b708ed37663cb878a858b18bc28783f707ea0e0c1624dd78312173429c4dbb801a36ea4fec35706ba1432312c3ab1a622acc22d41e58c4a07944fe4dd5892610041ee4dd38bce1a8a6e8c4cb099a360a6e7c2490406280a6e6cdaf08323642661c16702d2330a4f1c9e30565280e2058a031571040e07f81029b9707bc0cb4dc98186027a6e3c0ab02612c6e20a8b1a9b8b0f4c42a80b09b8713dc27983ce9b830cdc2bf4dbf90e2153a6dec3a10a1936ee005800f0f41002600481fd03450766313861f03b2081a6dcc2f905f6002c01b4db7801e002c00687de8a83369402885410c5e0fea510c589144136d613883949487103c5218c1c9af3017c16c83ce9a1b146c28c8032974310ac67083d09487290c3244b75896e2dd21fcca7109d50a662e8829887e70fcc1fc461d8c3a18640ed4b8987562ad65458455021a0cc402f4a6b876e0ee43b447b78c7a105c5a0461b8d522e821dfc50d1a1a140a1ddc42d0ace08c2012c289004908562e587b7156900961d483ab1b5e24dc1d783ad0fbe18b43178025127209cc10a83bb077e1a1c2488a6b0c362e2449a461b875236bc49b862d0d6e299c32f89310c361bcc2818933090e2e9a5c4c6850b6e16ec2e0893312622a362cf855717f6152c5ea81770b0929ae1d483bf0d0a18bc6d789370a5615842ab89350b8224c21dfc62f0752009449c82151b5e24dc1d783ad0fbe18b43e9872f0faa2bbc579827304b606940bc8181077e19940a1856112622e2449a43bf845234dc47a43bb8d0224b443f8843100224bc5f284630d0e1f4c513872f0e6a19cc2218587064a096c0d28a8d0b0624ca10ac681075236bc49b83ab125a0ff42148c6b125e2f940b4846314d61a1a012c3a90d020eac6d78937077600941df842918d624bc5f286870fb61b5c64d821511bd00961dd83a90d020eac12b8daf126e18b433186b10d662f9434387db0dae009446f8d79118d00961d48daf126e0eac496802519af276445640258c5a198c359892f004a23d260ec2031999009611a8025118d0eee1d48daf126e0eac4968229183a237c12788ad11ea231c1dd8025125e31f63598a1a804b) (ReplayFast.packedGroup 6 0x2b421c4b538a5e144c28a86330f912af62e580c181822af24ebc11504cd17d6199800e8af7144c28a8032879706fc2ab83ca88a32cb4576864a874f0edc007811308b90e262f286a086bb0a245f740f1808603c21a8c8c712622bf447a43018c7a275a091c1230dc106fe76483cb06a211cc7768da307563b7c1ae81bf0a46159416983a70af62d4c133811508a2044c1c48301035a09921c4c63d1d390c062fa8301071236ec006806b1a1636dc1508017156a1dda776c56107952d4e5a98e30953725744b28a9b12053bae01b803307e50f2e1a883cb1cc13ba648388c512422dec4794ee7881624a276fc2d31dbd3b9634686309dbf0d440df857b1d57113413341b1836209aa744c3870bf536ce31f8db286a30b4c1a84ad78d0e304456b8ed69c930a3c4804c11949223f2405c3b71926202c744800e974b18e434f4ab59822284a229c6390d562dda10ac8ef11ca0854473435188a60eac2bd83cb037e19f455a83511c992ad6620845b021a2ad413281b105b2017a55acc41147a3aaa229c3ab0af606fc2298ba51569114e76f83ab08a62c6631c8a0c88a739240df857b1dbe0eac291855708a62c62724c5611dbd185e26481151a9a39220edc61703b5361e150868286a3361c22a845706a2043402f4ee3851e23f2229c45304cd3b8663d863710f91dbe31a876e9dbf0f2c33e8e249dbb06c40bc4edb85721c7c66f4ed992d616ec4b94ed79b2a23fa76ac28f11f53b2e0de826a879720141d583cb0a463b2c31843cb87960eac73240ed843203b41094ecf9262231c49989a311e9380625a8e008bfb15fc74485fc89a701ec2694ecd8b821e32756cecf12e515ee010857a9cd72bd46be4e5391fe300c460457b9cd615ec1e682191d592fe66a28bf912ba24a44b589391caa394a5fcce410c6e2fe446e83ff11c52a7631b88dd11d2239447188e7153a2e02756c5610aae3a1644e8ead1bcb18dc48b4bcf9bea3b3c1508e590faa1f5c3ed8af315de2d6c36b8e951c86323c6f28c8305122f3a6a2c75b12e52fe6720863711ba23a44728bf911c52bc6492893511d222dc2038d448eb718dc477457b8eb60b6473585650aae15842918ec90af63a1457889729d0b1ee431b827311d2239445f879511b12d461d58b9b0c4a2acc03c8e148f7318dc46d473980f20dd45a8457b87561ce42bd843108521ee4756889c97632dec46c457b8756202c1e88e8515160e84021857b0c62194c5d8889d09ae05340ab80f90f723ab631b87a097630eac4058ead0a1a04ac0b680a517623aae75587c88eb70eac73585570ac2148c764875b16323b32769c3a100f20de471d4ed191fa255c3ca88ce9d9b0eac6498ecc96333a244058b188eb739ac29185610aae1d6c55980791d992f3e4d78bce9d9f24644af896d11ae343c4824ecd8756148c31286311c2a19441e8475b87561d6c765c65304251d6e4288b110eb53b2673583ab0c723a72715c907121e244c48488a911e238ac4884ec7850623ea3adc7650eb6005c3e887691a1e1f22735ce6b08fa3b1a537c9511c2224dc5378d5c9d8f39ac1e68ea29d8b2dec4804eb591a6240474ccb7b1d321ca25bdc18b16f53a6e4ae893911aa240c4948e9b1d690ae64ae893912d6254c15c89289d8709cc13c88da9cd719f47584e458c6a23ba578ce4515e239aa67cc0bb17fd320e4888965129a233c64188b496db2db467c840912353b062158d909d7f0e0c17f4ebd8c6e239275dc5890c0931be48a8c6f1ca1026604c8032969f2d3c4744bef97de246275cc289121d11660ab84589d6f1d4c6214de99bd225c275ac6330c923ace46a823b120511660a784589d0f3a1c3414e59967a39644864eb19b4e3892757c0ab1741202e19a880a976306e45d84803866a200a742ce851c293ab625984b71d0a115a755c6370edd12ce19a84b308a92ec62c08871176217f2754c94b1426247a753c93115b622ca752c925116e23fc6f78b86839b182c0e686029d4708647124ea198e63a7e319887c9d3b148c3184e9b85ca1eec74cc9b7155103c612980f09d2f0b945544e95921223d41418d729d2723cc54788fa9d232454469895b12d2343c4804e7d956639f426386a09d1f0a0c47f457980a215e441a4e8d832202f44344e8b812a00ca744c57f03da160a743ce870b8223fc5df89129d0f243c5df88fa9d0b01dc2fe8e729d0717bc0d785809ba718fc6e94c499892017a740c4b1168139fe31b88e29cfb0e045594e7b851e23c273cc51f0372160273bc51f0366160a739c107022239cc02f4b9b88aa2e6c22d4e7585062402739cc4900e139c670a82189cdf24e44ae8a8f1251388e499894d1c4629e2736c625196e2e6e0a98e1496db22b420288aa81f703ec5b68b9b01ed39ae48b895d12ca240c2e589909cd3116428281471c750f2e1e582189ccb0f4472ecb090425395614489169c470a2448843ef8016045a0dfc2d3037d0a8615085c10b76255a150c9590b9625820dfce55054206fc2b083ef0a46155c1d58da31c4639721f7ce550a460eac34b8e23054e0a8472a81bf06ba148c1d58e23079a11cc1f78e649ccf190c1f84e31836a160a1f7c523054206fc1ae807b1c6201cc08a809f130e0fbc318469782b21a5a732c07b00ee38c426b898700e5398e2618e07139e0faa730c47d1c49397e49c88ed1206)) (q (ReplayFast.packedGroup 6 0xfac777888b03e634ba776c56101213b4652a8b7a81f702b4127843101f53b1657a82249d6b18f420b8b6587622d941fa4ea1802603225b2c3f100de2d92748c93b0b9624ca739caa311dd34065798aef1a01187648b892911aa18744814d0194263ba209bc64107d604dc34f415f82be1a8209bc13711012d9622a8d0108b92b1e05d82390445024604888d3038a2b1c48a896312d2256c48089d7137238ca563c1bf0a223214048896f038a3a42307c5b30a5d02461d580908ad30e0419d40918122071456384570ad2183c33e8b651459381e0a08db09a3b2564683c8ff16f62342663c95711fa2dec467460f88ae06fc3074b7f80b60cea5b2c12704312c6e4a6816911692b1e23e8090946f144c318457b8af618c2373c9310b7224d2199c07900260ccc08b845c8c1f331c7914317850626ba18acb7f1da10c1603c80770bf1057e2398d1a812302440e2815e830b11d45ba845482bf33542b44137870a3472048c305038a0c5404885f900ee15a42db81bf042a3cfc09b863312ba254c46a8939080238944c18edf146e240a09bc6410c1d02460e28569062a0c142db821500f20e141c08d07037e0eac79f845d08be11fc07e8e15022e0f4c04883fd085e3b7c3dd87bd14a226dc4e0863312d6207444d895d12a623544b2893911762c4c6eb818510d2127c09b80b902be1b9a18ac305042a14442db8b650c6624e44ae895311aa1004481823b146e1922182c1bf038a18cc481896b12ba254c1828965062a235471989b71c4a1eec4c18f0e862b07142b44305837e07142b4881f1e7e0eac40f86cd15160c5c18a8304903f31146d14305820e34a440f83051ce5201e19a8806913334a44e546198296055407c460f88f611fc1d584151dea381c44c82f1158d0d4e3208b1a838b071430c860f038b0d4c4ad8215038a158c49384c3126e0b9474dceb51229275e762895a8c3b0b9474c435386a6275c30cc215096a130c26484c70ac606fc1d586190c3a3bc42d582ed1b46215469f80ab0871187610a861d0c562ddc4d24619842a187430c86931e023bc24ebc60f06a526960058ea092f70a744eb80708c1f0854307861d8d4e2b4a307c2150c2a3bc47128f010c1e261414d829d1d4118562d58f0505d9183e28985151c4a261403a43ef8a223bb21a9c215167e08540e28563096a130c319897b1d3507160df8215038a185431583530d42183c2974147828e04941f74353837e08540e286150c56186429741db86a611720e2c61d037e346c23f8da3042a06fc17689cb0a5e269431585150d3607140ed461d837e346c6d18619134a06fc68d86191396187268dca8b1a7e054470a461d8c32368c297861d0a2a071230bcac90bca0a6c68d8eab0c2d2d861658b609e570cd479545978b2e2b127a6c5391202062c4694f4b95e6256c76288d29e87254c48189391e8622ea7a4c3ef001e2b1a7a3c3ab0986190479e8a770c2a17947778e63082a34ba777c4c302aa0544777845c9e8b09541094f4382d23562777c6411dea3bba7a0c29b172601ca79fc3ab08ae38541ea480b8a3a0cdc405414180b2050279ec4c307d5205e1db88169e77030c0194f39973634fa79bc7d515e613ea3a2c7450de53cd6471840f11493cce08a80749e6310bc1e74cd38756334a797c0ab0ef13cb61d1831a8903120433d4f2b900e2e226e4c3ab022a3722790c42f1b212e9e0de8b9304d205440868ba71e413ca60f582669a17003c6854f279236127448f4dc1810e020c2774d1b97260eac6e087b10b362e9c19b8da31a353c965e288da9b9302946e44f2387560f3a790c51f1dda00342ed8e789e3f147419b88069e3b2c941988582964b2c9402f4dc197261ec428e8dc09e37174c17585369713368c5c44ed59daa1a1a3c6c8d50f1a240a78cc083010a0aca63bc00b18ed3c5e1338265021a3c5a06ec0b301b9205e28e88169e2f06d402f4f15805e00b429d430586620d8a0fec1fd060939460b384ee9997051c092816c998f34fc2178c9098df02cc0704b53967a080c510ca210fad26d60548d3e842b369c10a8e4512e1085675881bf00aa0852450c961129a305c3014215998e08545a98c6e82773234450813b012626d25a9cb531d6206fc0108a2d0b6605025a9ccc7042a2d4c7584cb59226264447f4b538ad225dc31a8cb511b623a447288d907fa332a10aceb1037e2d4c51685b302823ac45a98a2d021a331c2ce85b3042a3942789c79b0fad085631a8f0311ca22fc46c849103160852663ccc71d613c46748896e930710bc4c14f0f9176103c76f4f0d87fa20f44c1c3ab13053bd61fd831507e933267818da3199129ae535863082830eac0578ef48273050409c80e09e170eac2398ec0837f149c0df4f098d0e1a0c76b85c11da939467248e509e0f0a843424e499c9225c2782c10d1e07368c5454f018c56185426384c913ae145428980731d4129de2638a769dff24a417289389dfb08fc60c890096a700845a94c19831630644dc8d369df706f40bc4ef9930a366a77bc9850f913bd66d183d4865f0edc22b8455021a0cbc02f4ef38226099a778c3cb0a5d31ce0058c7288f30034007800b1b6e10143bb447588ea11e2777c06f07f534be00780051a5d3bb619a85d90afd3b7e324863311aa093445d4b53879638944c2852f16a6366a764c3cf07aa) (ReplayFast.packedGroup 6 0xeac32f81bf07a534067158e2d179e09cc4308898979f2f3c4ac4899862a162444c88b3119a252c101816915d9226618a88991a021e9c5c08f2e9f9b15944f74fcb8282017a5dec40317793f2617e8870931f18ec4c74fc78d66197a7e2c7b9122d3f0e2c385288bd717ac2c2466b849e19aa7e0caf31f112a1e543800c9f7f0a3c4814fbd87060e1c2a44fbb83d207b42a544f189e213cc32f4fb985f60c027dbc9250b76248a0edc11503b6107a4c3c8f91afa238a0edc1db130d3c4e438804f139e152a2fdc56f1e261a120f8c54f0a9207c42fd4dbf9b7e15e262bcc5712a93ed61478af690e3153c43885489f670e041be85489f63152c1c2854e9f5f117408a8fa30c6109e614e829b050231ec70f8d83001e002c035887d18ee09e400b4fad86ee142a7d5c37d063109e613c820303161fba7d4c95d12e6240c46a83331f163e9e0c58af69f4b144c28a80729f47144c28a80749f43062c2e08af69f3f31ec63b800f00d6360c60c8784865f107c0db81ad065e01ca7cec511036a34a42c14dd99bb215ba7a0c93912ba24a445d88d510da240a4d9c07913660a747a0830490232044429888f0dc53e6e1b085b49f3300dc01983fa9f2b2bd45e04c7f98fe24627c2c90d11f22dec4654f299e5209a276ac3f5018615ea60bcf951da90bce1d883f107ea3e141798c169f2f0ec41f883f500de3e0a7cacb9518213e4e176852886af0c8418f83570745347668e89129f23093c7a846899cf61a227c7c88b09d93e3648381c91185305e036898188ba260422b4b1b929a2c6c60b84ec9c9f393c5604f8b845608cc45f4f89845608827c3c7891c653e161d883f107ea0b047c1c06d08b93e061d883f100de115257bcaf70d091e364b98e390f193dee7bd895e8f1b25743c689729ef306ec0068e1f1e81360628a85131b02005c3c287c90eca3de43b44f7f80b601642da4f798b7216247bc4efb8a223bea7bec05913a93dee4b9896d12ce241446b8e3f0aa63de67198f778f122b62592c59f1649182629783cb0a55139622f82b309ca182433e4f75872e25d4305453785d214da5dec2e517793dce2b08c9c9ee30a7434f4aed8c0a2bb415a4c6f82d231ba0b2c16509d13dbe0b084ec9bc30a3c1158de0963b16e41cb8b1d17713db60fd86049ed700bc015802d1a4d3da643e8d4d853a3d020ddc1bb022a35327a0c1131d960e9e03b84c912f60cdc1d341bb8bde06ec7a0851d066e1612746c22b15e628fc6a48d7d04423a341ee4f678d0e0a045c94c9d8a2232727b2caef06a13d8e56d8ae9062d3d8630e89389ebf2b643c48afc98eb1d8c1658c749ebb10cc2b2808a9eb716744b3408b8116197a689c2510ccd2df62198d128117022c333422f95d208ba313c62716fa18827acc6ab0bca1a72797c8f30f2a2312780c00b001e00343bb4e6d86b60e8a5a9c5bb16a538663408e18951b18ec5464cc388fa39b2445c0831985150632185408aa7180478041eb8c82222a028c5e71e7a145c6aa87510c821a6c266805103d6161470b8355009e2f542a94de1844202fc05e8de095af1a0456b42a58a220a92546c51b15192a762998a9c8fdf08ac3f74a4787fe291a782c0311e09306611f8c189cdb39b46b54cc38036330a2a0c0050a81328e4078ca29acf19046b34b51879a2d42791c42b1e5d3c062998f009d03104c74042c58c560b126e6c3d91b99365e1b08d969b430ffc6d04a178c7a285a1aec25706b9183e28a860e9ad711f47914b6d8c8e2db237cc50f0df10af615e8d6a9ea71b24370898b1ea61b0a7abc083010a0ad27aac49f02c213a27a9c5c5031b063429c43ef8b2a0fba61ec289167a30f46464ea79d4e23ea7a8c63d084a199265ac96d12b20a8465a4ed1976629541174c7f92aa22f45f7890511ae3b4463f4f4f886a093c3334f49845608d44524eef8b0e180a776c24f101d3b4e70786a29cd328dc19d4bf998fe29ae52a8317846a0c5a4d1c50b0a0604b40a4816c8c5318a4313859b0bfd2266777894e826f2554465894d134623e2048c091026e0eac569847d0cae0f4454583cf024e0f2c2d18b508ad3004c1dc856908b911464ca87a30c1504de0488137037e3bd44a58c1312ba3bb44ac88cd113218e44878a6b12ae162422888fa94d70eac4df851114d5226609b895d11323af2108ced31cd104de77682111e5a084404881bf1dea3bb42b28bf9026e3d240488bf907562c627a4c637153b237446f889105ca2a726b9c351137235ca3f7c7ef1af92fe604885651d6a02442b281bf04223bb477a8bf89e5b1e84476413b850604ea3d0c7a1122d04de1d880910c7204da199c96b0b8225ca108c091075606fc44c86391e9222640df80911dda368c62282110cb23c3a108cda3037e0244622847b0aca226475a83ab0c7226fc0a08eed042202a47968513066614bc181858701120c945e78f4f1c3625927a7cbc30b721e64680caef1a020d425e7c913126a23446f78e9911fd226604881bf1dea05042b28eed1d6a22641098229049e2f3a44cc1bf11313d261e78d1b0cae1a7a796c07100ea01cc7a44f0f8c722e9434d8e0f11013c1601b80751e593c0615085b912cd3bd61d5847308520f3a777c8cb1a1e23e271ac00d1c69386e18a8910996b258446888ff1c3632d2691cd230a6d2c1e583853c826f2d9432b8ba5026e))) (q (q (ReplayFast.packedGroup 6 0xe043e786a10c5637b2076c279075606dc22b8cbd0d26024430f8b51196e10e46ed8db1024a03b40784693836e0eac22b85a9821a36c2197c6411f0208161fd841900d9015e03d83ab036e115455980771e7e0cbc02b41f582c225d20dbc4b5098e16a423d839f1b46117c0db8b3f04f232f426184c9038a1a546398927126e25bc4ad85e5040a372417286270c46245413986930b0e075c33981f50f1e1f2a34ac1b7197a09e40e284b5098e16a423d839f1b4611fc59f86950bca081417686228d2b13242638e9e8b5316a40db8b3f096a130c65e8279038a1d7434a8b511d451d760db8cbd04f207142d48b3f098612d470884910c3e2d4471286331cde1bac3de875d0c91187e1d58ec91a7e0f3c21c80a50a5a144c28a876e8b53132413c84c70c3e31cc0db8cbd038a12d426183ab0b5226fc34a8c4105a628f40394695875634fc1e78439015602941768d9b0a51187e0db8cbd04f2071459f84b50992131c26183ab1c4a18cc2d48ec910fa18c46208a3d1f4916a634a868d0c5606dc25a84c70756307c30f85a905da131c086845b1e520bcc19d41b784f2130c25a8e11197a12440db845f08fa3e3c39b86331f1d1cde4ae893912520b945a541b784f2130c25a8cbd036e1cdc1658f8f1c2218cc76d473784f2130c25a8f33036f06dc13c84c3096a384465e8cc308721ddc1658737124e24dc4b1895112d2256c1728397153e2ee239bc279098612d40db8cc308721ddc16982cb15a61a3465e83ab0f8626fc39b47c384f2130c25a81b7198610e43bb8625021636c239bc785002e1f0c39b87de8eef3cac69f41b7896a132426384c3197a3cb47a38c4105a628f43b4800d036e387c13247698f0a005c3e187df0eee1da43e4858916393e3e4b1896912de162476a4f4784f23cb426184b51e670eac7648e249e5b12d42618cbd04f20eac569868d137e3cb41658c4105a628f43c280170f861f7c3d887378eee1cdc3b44f2d875634fc1e784391e5702ac6d84ed5924e24dc4b1895112d22c744ad4ed382222602664c5e70c7e1a6c13c8cc8997b18fc65e4ed18a32146c0384eb58a4e0f2a716c6a915a5386e4798d3511892de65bc88f8969725ac4a98939169624a26e4c29b1d55360647188e915722372680cf8f0621332623e86c084f309e431c8cbd87562dba659c1670561271e16089c694d70a0c5358c1c979f180c56c8cb2953b0bf42a4497b8be23b4a446c6390d562fd2381cf4712d515ee2ee89cc874f08fc451431587563322179c4c70992003a13cc2790d561a94356863907560c542bd8953074e223426184170f6e0b6c3818ed505e51c0e4b5895d12ca16e44948b1315de1c0a446c2790d4a0c542bd83a70d561ab41d5897b11190e9e31c83ab03762c441d38b1910f9223613c86a50d5a15ec4a986ab12d624a44ae8cdf12ca2bbc2dc87038f4e072446a457b862a09e4355863907561c0c2618417148a1edc4d98a9d0af60bcc1a982f11b920014775829b111915ee18a87030986291420b863907563e5c6e4857a953b18e41d581bb16222c640024703862a09e435586ad07561c0c4bdc42d0aca0b5c52c8bcf098e3e8c08a845d069e3eaa381c3ab0c72283413c86ab0d5a2a741d58639062a26fc13c86ab0d4a2764318851312f63604066870296330eac26385ed066a3cac22e851d1e651e260b7812b025a0f421d3c079074d0c5618a82790d561a944ec8e84862b0c5404886390f12105c75a82f31133144452c478984f21aac35286ad0f12245c4b58953120622ec49c8283062e2c64579873f197a23523c4c789085a0c5404882790d561ab431c83ab19420b5c5e78a5908f60f4c03c8e0f0a223e8c70a85690d451e2613c86ad0d5618e40468f471da2218470d85b90f1209cc44c431584f21aac35286ad0c72130c26383151a0227647964d019a0215945e74d01875628346804e2b814a0f4a680c9d9153b18dc54e4315875618e450684c70986124413c86ab0d4a1ab418a4bcf875610b465082d714b211ec0ee83a306310c560208faf1c5638b45e78d01062a16e47684faf875610b42b28ca11b1a11ec1d14f47916e23fc4a7893512263c3e53588949da322cc4668931121e23ec5358b2c9a3b347452a889497c32c8c2764b19922e254c48188bb11da3b4449c445185ca0e5c2284a778862094213cc3ab163209e23c4c90911e2230c48385f990da22a213cc639075609e4263869b07023ebc13c84c70c7229dc787453f8f12072213cc6390a7e3d1c2fc869b0d3a3cf424884c9001e002c0068db70f0a0a7c5f0843113f62b4c13c4be18c72360c035800f0016003400b876b01762f847e687769e8f3d1c7e88fd588623f4e2b082309e8f3d1c6194fd18a7e0eec31c83ab1fa213245d2815108ba260416386309fa301ac3b58f0117f336dc6c1886d18ed14fe5fc853f077618e42f28f591f9f079c2b086269ec33d844ae4b7f87560f545cd80b1058e2dfa797c52507952fe61d584731dea12d455984548a7f18e429f869b0d3a3cf414d8ad317f210c44fd8e8497f31244140829b15a618e47e68e2d1c5634045e78865062a16e437388b311f621845fc453f8c7214fc2188f2f014a0eac7d286308a7f18e41d586310b6e07cc0f6853f15a6360229fc53f1f9d2a7654e88e49f9f18e47e68ad30d3e130c2488d009e5f) (ReplayFast.packedGroup 6 0x131c0a3827903762b240db814681db03b40a3c05719aa0e2402b82d7028e015c13c8e6108990b061be82c11301130e02b844d87563cc41c6439b88fa36c21c4c2791b4d0bce5778e3311a50a960078f04828f015c13c84c305ae0e244b18969028e260c45c8ef9126e14b448085590176234c4ad8e33031608e4047418595de38ca0a3c279071206140a3847d1c8d051e13c805705ae131c1d58d3f1736051c009833b06da391a0a3c3ab00ae0b5c366842f098e2dfc0a38ee515a5061613c84c3071224dc4a889691592258c02b82d707560a6c0c28f0d13060bcc45c8d3f0736127c050896f12b616242dc82a4830b09e41c48ac905363aac0c2438980ae0b5c261849104f20e2423e85971e1a260c76f87b3147615a2179c44d08f6015c10c89851e520f2417945a5979a027a179c4c9098e0bcc0068f048b2f09e473083888ad318cc49c88bb096b2ed4481438987560e24261897d0736015c366842f05ae34fc0508633047a24e445d8f431496367a24fc50f14290e6e02b82d71c0d0e2613c83891c49051e1d582d70d9a10bc0a38b7f1efe14ba0c2c3ab00ae0b5c69f86cd085e324422d839b0992131c02b82f30016061419d439b80ae0b5c69f83ab0d9a10bc64889c887130eac02b82d71a7e1b342178c9108b6131c569868d1cd20db62d8867c854b09940d28169120208d46ac86fd0f2e15c20e2cb510431067675e895c830b016c16a8146829f146428d8072828f0eac1e78d6f1a7d044647c819d114d015e13c814f030a32f40a3809100ae0eac0e28511022211fc10dcd290a55044623b8457020e0444694861f0f61071602b83ab0a2207144c985ed100e368a0e2c0570a2209e40a78c73038a11fc6d18d291d05071665e8147030a024402b8279029e301c4b783ab08ae39c47134185829e015c13c81bb066a3534639414f80ae051c0a7847308ee283c65e83ab07120714048818508e607140a38e71141d071602b83ab028e11541988b891e2e16841524185830a04442d0861f00e106ce0d9851f1bd5053e02b8cbd04f2053c0e2821a8573062c481421b8a2234620afc5971d61053e0a38057197a0eac319849f043619045b2815f073601e40a78da3078e311210dccbd028e18cc24f809100ae09e47088c070a22240c1b6892912d6254c1cb895d12720b9415c8cc10e9e1d4c4ed87bb0a76086c32443898c66127c13c83891c49127e0a38057171206ec19a832d1ed10e6e02b8147197a02441d58641180e09e469786c103d50e66288852c866b17b419a89d31631053e23b845705fe053c500438d8756115c6488d3e871332f40a38091180e015a197c5a30cf90cb623e85a50cf9057e65e814700ae06ec04885ef04f23cf460386c0828f09e426184b51c22124402b8cbd028e057c493861712b624dc48a8a8f0ece234c39689d6858f234c11f82b482bf015c0a38cbd167e130c0af86331ec1057e26484c7036d051e13c84c3096a384465e84c70606124402b8147124e2b244a8895b126e25a40dd85ef05ca0e5c102830b0596057c78842059b321d3a0afc47d075635046b58817173610e419880a5015601cc2d18c48828f09e426184b51c22124465e814702be117c319873682bf32f413c84c3096a38440a3815f09220eac76482cb0c6639bc65782b8836f06ec74f415f84f238940a3c05701db11f46434057836e32f41d5805708e6115403780ed0c823a02076c3ab036e015c2398455064a283c07e8e2d197a09e4076892712c6256c4b78937058e25a43578205065a0e6448a8901156609cc141815f04ba1794398814715e6141c18b8cf0858f16e42c48dd9177103b61d581b700ae11cc22a8e2d197a0e2404880ed1e160cbc102839b07322acc19d8141058e3df402f4389836e015c7168cbd065a03b4785832f8c660cba1bac2e5170d0cbe49c8cdf117626dc3dd8d9e865b283c08983ab08e61154357820507360e6419d85f505360e22102c6af141e11cc70085090856332a076c27900ae38b4712405786ea190413c8057065e25bc4a881b7197a03b45b28915083222e448088951e961cfa076c3750c8209e41978cbd036e0cb40e282051b4611ec07642058c8232f41d5845508ae3e04037820486eb32f413c8057124e256c49b82e51d36015c13c8cbd065e3e3c0e283751b46389477c8f7c86eb015c13c8cbd065e3e3c0e2896f036e0eac22b810d0d2a3b24713432f80ae06dc65e8279075611f456986a708ae1154037832f124e256c4b489630b7225441cb847d112e216c1d58e11126e3b541728bb90b1a162c691879115de1d544e087a70616014c0e482cb03f6222c7648d4109da0e34648849f01a22e32076c3ab0c2a26fc0768f990a260b4c296432d8c8209e41d586c10f9e26cc34f8881139e398c1c083fb08323e0a0edc2791cc103b608a81db0ad211741ba862303aa0cb202bc05708fa03b2349c2791c4903b613c8eb080af06dc65e83ab08aa115c037832f0eba0eac0db845708aa1a4c55980791ce209e407680568ebb32f413c8057038a0eac0db8457021a1a4c34ac3ab1c9a0bb430fc5150a550a7e13c80ed967e389202bccbd075606dc22a806f08ae0cbc02b83ab036e115413c80ed0d82187c3498e7d0d2e0a7a349c0ed04f23cca30fccbd01da09e43608057075606dc22a8457083e044c2fa8769001a)) (q (ReplayFast.packedGroup 6 0x34005800f108a36dc204876b006200dc23c800505ae0c6c0db84ff01e506de05681b683b70034005800f06da005c1fe8037000a076c7758de317a2124403586411b0636ec2e086830faa2bbc57e876483b731cc006800b001e36dc23c884508121dac2b181db18f5158e2fb8f208abb12141e8436d98e60ff4006800f001600dc002855d06da0ea46f1455d8aba31cc1fe800f001a002c10a8563108a3bac1d48bd10c8213522b1c5b10ed610442b18f008b6317dc2d883a90ac611e22fbc4851d3d16c61fe8d91036d157663983fd001a003c0058031000a15747808479081610442fb8eeb1a161dac1d485b1133a0f4405589d4933b13d459a45b1879e0f4c27a8b0901f115761fe800d001e002c01b80310a430b5c18f436d801a003c0058037006211e4422839d0aba0c8218ec5a71585093616b803700e201d40398031049a33542138a0b110a0c7c18d8db70ab2158c1c58a3100d6005c63b8dbb0406129c2e08b5d0d05093616b824d0ac6169c298424d80ea01cc0388d0b05ae2dfc6db824d08be11f424588851e0a124c216842f18e61f9c3b5424d849a0b5c01b807500620db41d185210639093616b824d0b6214ba126c07500e201cc16b8b7f1b6e005c685803700fa00c400c83a31e0a0c741fe842d085e1564639876b00d6085463b824d110a19243dd87b3136e28ec6ea881b13ce0ba405a80b91052267464285f496ff32ec20a848b1e0928262138a088f1b1e345c6855b16fd2e3635e89f4969b15847b988990fbd1e364a98b4d082e18f44818973051e1e341288fa90ac219923c6c953169a18f43c68bbb0c7a0ea45888ef696ff254c5a6863d082e19945b2c6f904a12d3626d89c7938e24e2438c491097639ba20dc41b05ee0fca103c627040e0762019c0c501862a1c01943ed8c860fb40ab8870969718ec2878bfb19c6153a58cc909043e2bcc3ea8a789603363403c8be30a06142c564c12d02d92a864418057113d2a7e24e8493120a015c47b4a9d87522b441e98a9b85b2123a349c9790d25131620b83b10c7a16b41e887df1302339c2628b40952b23ec48285c1092e1a0a3d8c7b11779014e1018397007605a4277877f0f0203545b98b5b15c20c4429a8052818317040604a4b9d6a3bd21cfc4290ef1081e1cf805d040d28f602c848e906b1a1c3418bc118220a042db851717262eec428883484e32bcc4eb41f584e207d2503cbd50afd271e4e388ba93af23e445883171219271e4eb8902829f271c0a78fb31539053e28d8ed1029e01d46d24a01925e24e4231892c93c73cdc52749d792e637f479b8a48939f22ec46a89531206251c494893902d21f1c01d80bb19e527262ad863b0d6e10a432f49c584d209940a88d4e937b0a04132835d97de0d7473d49b590b224b24d9c28f11ed1be6287855b1efa1be46b2805e934b22b4580892e871318ec1c485df0375264e1398672930b1adc20e865e930712f420e83f493031f7c3ee807919cd25f6524828f1f821f52445c8f9092e23da426c73b140a1cfc5798bc1186a362a3e7c7cf19cd205e47188f9051e3e22403c3cb1ad51f7e20b83a90c7a33ec52247cf80f2055c3ee87b6812b0ea431e83d31b8a02540098a451d7e0fda3e3c0bb0806206a3e1c431075e38aa1baca3f06e91ec63a78a3b1b411e3e2148fc68f0b3d8c48247778b4e1d623b7cca10ed318bc296475d85b62fea39bc3590c5e32820b2c46502c91cc656c8713963e2cf2268c4d100ae135a10ac05704291c461bd83870a151b1e2b28d7a893708cc0c589c515f90b9e26d83d912922f942318b288327064c38887130d8e01a424d82e707b91bf602b890a8d8718dc46c46af80ae085475a85ac8d2b143c5ab468d8b7628ca311c1810a990f6e66e88dc85e7124402b868d07b6258c4b8890112d2256c6c382f30fa90f6e34a80570d1a0854311897312ca240c4ae8a9b051e08dc3ea8e4f140e2bcc16d83fd1b160eac05983db127212c41fb89531af63b9a34ac62312d51a3624880570c4625cc4b7890315ae1f545798a3f14a21a342588e251e1615a2346c23700ae25cc4a98d8b01661a344f489290d27102c324468d846e1a64324462380ae0eac569847d0d7e13dc6e18cc30b5316a431246178b36213431046158c7e1f1a302c00f1c6917d6007800b001a1e122cbc63f0be61a6a29fc62b0c11132672988d8898f1cbc64644c38a7e2bf2226c11313010e2628785550a910dc6490833583922332170cf851295000e37286e100060b8405e8d04865b047c4f142eb8402163430241ff8b1a07fc30242e18dda1b0c05e83708583143c5a642a5921a0a0c47c429f992e3dd213cc2e905d626f41f041f584de1b220ddc5570a1e21c20d9c59d1de2301a0a3c26d0fdd05061cb82e1157207d42764117967e3a7a02bc2791b4e015a076c2c108b9015e14f80ed19aa015a076c05705ae06cc4c281b3028e03b408b8cc9028202441cc414188f6051c0dd8a950281076e31a8c728367076c08b4141828e015c19a8f791a9a0a9208bc0ed028e0eac4c9847708aa115c1988389028226d402f8117065a3cfc68d80711ba606ca196c14704f2044c19689a4822f01dc0dd81168713130c076c147103e03b21bec243154106de31a8c7a81db06dc0a383ab01da050469f8b9b0662311402f40ed81da1a4a0dbc0ed0992) (q (ReplayFast.packedGroup 6 0x12fc4444605894e37c22faca350ea62b845d7830e8b5f129c6a9883489fb15942fb82d70d8e3f34026832309fa1dba2d1c6810d5a022a2bcc41d1f8d1506707869d070e1a7a263c8b511fa109e2018b2881f303e41afc67d0643359451642c3815e168a0d9c8b312b2252c5668920822f0f3c1e8835f0aa103e607c86750426201432c853081f319ec08b847d01f1045e33c867b002238dc5f98ba3012e086207cc6790cf635a40eb89a880d7105c17b855f0d7600de5f18356806b2ff4161854e802f3144621400f82d21034277400b80160034007803718ee131c03580351b76109c31f8117002e143c2bc8dbf0b6e156478083210f9203e43dd8b5b15b207242c38d5b1a15045e0028c73006a045c6dd4035800a31cc74f84c700d631dc0028c73001a003c0058037006a092407c87b3140a357c2a085170b5e16dc6b08db7104606cc3a345af800a31cc63b824901f21ecc502800f001a002c2d745418016003400784c700d6357c0028c7318ee092407c87b3140a17d42d785b70b76181434384910a8236dc53c84891a1503e60028c7301f219222d7cd5f0d09131e007800d00161f440ddc00518e631dc12480f9037636ec32487b3132e062c69b442798ee00141248c72864300143198c728377001463981bb1d3d093621386cc837731dc0028c7301f2092432487bb136e360c0dd89f10bea38cc2d786048377003c005800d18ee001463980f9049219243d98d8314761eec4db824d1e02015c44286a90d4e342c00b8da11c6636dc6d785f5028b1904506403195be1ed200cc50f0a9d001600c8dbb1b060a3c006800b001e001400b803718ee08cc0a28b4b006105166c18c77003236ec14783211b6e0034005800f000a005c2ab856500d62a0478040319f4201aa00cc0311a1610a4007800d00161d94006800b001e00643e8407d8202057414384a90172131c0a24019801a002c0078005002e06ec03583211b6e080c0188d0b0d5a18e407c807d0032062c35880bb017a02fc3b589fb18f621046be828105161a7434f85b709221d84434817b09351d863b0853c90830c846db86ad0d021ca44db8f5d1d2e3c02358c1bb00d6062c119800d0016003c0028017064236dc10180311a161ab431c80f90d621bac1f0849104461ca45798b5b0e7e2e9434d82810b6e0acc305815b19d51ac60c582330e56088a0ddc00d0016003c31c80370375158e2e186eb01c20f840ad84911ae911e667284a718150e262538b3a80630e2478084db000a0034007800b006e00c423c83890aca3c0223cc42d06ad0e261908db7001a002c0078005002e0e240358479018236ea23cc00d0016003c0028017071201ac1cb832109b613446db80f900ae22142498da10ec628fc5ad877f09ce117c42087c90d4a036433b85b71ddd0e26006800b001e00dc31d81ba86430034005800f08f10016007800d001611e4006800f001600dc01883891e0206dc68585671b0636dc268842d07760c7c6dd82a705aa0c843a383ab0f1200142b18e4a800b003c006800b006200141e68d6d13c61daa2b1c3ab15160f4478b8e148643003c006800b07123c042b38031006e10b40db8d0b077636ec190838b1b6e360c07c8a630fb227045908d5d0f92117c358867a8713003c006800b0eca21143b5800b001a003c23c8db7006e0e2403582e51b06158c6dd828f03162aa43c9872d1afa276463d4845801a003c0058037071201ac23c8bf88b631ac42d744798c7a11e22b1c00f001a002c35585630b5e1f222b1c057110a002c006800f0c7211e46db8d8301f2158411884290862342c420876b0a43124c5944479882e27820dbc43308f103e62b1860507fa06dc07c8fd31b7503e6005800d001e0ff40db8a0b1b6e158c3028037006203e468583ff1e02159c29040f9836e03e42d8876b049e31ec005800d001e0ff42b186050d6e299c7cf86370f921bde24286f681f316c43b585630c0a06dc1fe800f001a002c018800519a203e407b80ad13fa04ac3e4816f0d6a121437b8f9e8b63158c302800b001a003c1fe81b7141636dc01b8031080e100c78084791a15158e005800d001e0ff40db8a0b1b6e158c78085b1108a0ffc2038d0b0ed61acc4fe887c941718f44f049fd87fa003c006800b0062001407b80ad15f521162d885631e0206dc1fe800f001a002c331863b0c7218f46c1806b1b7636dc17285c1051e34cc5c145b18ac63c0430081b707fa21142d8862d0c7a36dc1ff84071a161dac12789fd1dc116c642285631e020ff4007800d001600c400289e11b6e0ffc2038d0b0ed60db42d887c9090a28b433b49fd890a15741e780e913fa36f22d8c1b70ac63c04005800d001e0ff44f08db7080e16c43b548458ac63c040db83fd001e0034005864f13c236dc1ff84071a1621143b549e187522f42422c1b70d6621f42d8c24f15f5158e0db83fd001a003c00580370062158c2d886590a4116c62d88fcd036d16c636381b68ac7003c006800b0fa206dc416806b18ee08cc101818b0ac61dac2d88ecd1b7517de36388128b6306dc006800f001600dc00286390592278468584031b6d158e0db83fd001e00340058031000a03e407b815b025605bc1648dbb1a6e0a3c579873f056513fe2538af888f3159c68b41db850235f20dbc1db075206da1b6c0ab02d603ca0dbc3fd18e6) (ReplayFast.packedGroup 6 0x19fc4ec88e911fe08ac2188357124a03ec4ac808b1b4224d461988d119c61f22045ca3f0faa298c4b6808b0d4a1f2233fcaa912da0e1c4ec88e911fe0d5c49280fb12b2234429385230cfe253c5ec872b0dd636845a2893497b325640c5822b124a088c05987df126a0ffc2498c408cff1ab44ec88e90cfe1f22283c5070a1a12fc1d04aa9870e2764218835701f623fc34088e904560c5618a8935094e316446843158d0223a431e83a90fbe02cc18a86370922125c4b583f1129e1f741bb86b31a051f0e055847f07a10e1e218838712d635ac4a189d911d223fc468822d06ae010c3e180fb15522f640558ce30cc618ac516852e99c71acc352894f12da125c62c4aa9870e25ac46889d911d223fc218835701f625646718729136e2aa416d8def126a18f41d4877501ca0fda671c8ff11a225640c58d7d199636525ecc77517b1331602b894286af0d5c1c3c637070d0d5e1c3896b06ae1acc4a786a512da03ec5cd8943092e234411f8c5992da256447f8ed71e121fae57a89ac86af0d5c49a863d18990d5e4b5838707b210dc07d89590d8e15941ab8fc711a223fc76b896d1bf2062c7358686884731e416b8675145a02ac1eb40fb81f6155c211896d166e18ec21888ff0fd6253c7e387c88fd7050c114893518b206043f58d3698b3143c2ab863b17db29642a74b9b8862016423e8cb701560cba211c42316bf10c44fa474b8c761d2a211c6a5086225ac31b88e9049e050a07dcb3711d219ac02180fa870f276447440c38abe108c1c380c31a192cde28783a916ad2c7600a82f916952b060ac8f12953f199402c80570cc6292c6624a85929629ce62c89549363059c276464d972a2b042d4c4910a4b0b6c3db44d7851e23ba269c8f9153e23d21c6c3ab071a117471e8dc4883f0ec421280c51a790e1e1c38a72871b0ee400980791da50c564b688ff12fa23a20e0c3f51a5a03ca0a7c911121a244c46189070b762d7c6a140b19a86388a02cc5b100ae0eac23e805915a61acc0588d6b0b5a35041fe84310cae10b43268b9b064a19f42c38a2d0b6602bc05383150922134c744814f0382259c4b68955150a24ac58e895e83830a846c387d30fb21e5c4e0856f163502c602c8ad316a232dc326847d075619f4292863080b32b4c35980f908fa0eac02b89b1082e10c432685a91a820e3464884d31a62135c59b841f0162016413189bf0381107e23e841e8b5311f42d449b188fa0eac2d483ce883f0eac02b8115083e34c44d884d694eb10b45f64597974a29d42cb8cd1853a002a56dc4ed16462b6a665c6a50cf719ec60acc151351332662688ae998717047da45038a6622fc4778c6106f70a3c7d3416d82da1c441bd8502945f05b41d3c14b1ae9090612083a7114909061208247117d05b66ba8a2f02d92ece5d98c031145330626585e307d532f62f685ef001532be2ce851100de015467b857e899f0fc41fb8157099e13541bf857e992f18f4642c3a9141931ee24b8b9498ef0ca46d44c739aaa18540ac854109a13126454840d121931061728d25151d1e1648c87851179307e144890a9823233c4628e05118d027e04f80708c470b6c3114c0d8d3a056434d4c0b801613442f289cc931f23f44a68a6312810e1e210855f05ee263c1c383ec95db080c3008d8083eb07d44c54a2f9aea016c0968a2e8d8b234446186c5119d2ab62428aac84df0a14143826f1b69096610181690b7230bc57687a50f5e1e5c36b857104b23072602c289143a302466646d58daa003a5fecd390f5207225f4c56d1571286e3528a1a95d3237c5f4849d00ae23ba1f9c0bb04722b6c5748bfe86af18e43528c4c806f00dc1ab83f107e601e469d4bf98f2a232a5fac90d1152230c483886100a52fce0ac84d08fef0b943fb41a78b1a069c2b84bef900a19f2260c4bf09812f8e0c0854e97af093c21a814297ab1a945e8cba50d3a0c145e6c38709a12ed60078169087a13b25d7c6390d5a197a5bfc63d076a18c2399c5110b2a3012389c4931ec51bd638981c889831304005444984ba112437a87328a5310a435b808a8897301c68842bd837a14442948b7f057a112a173c40305cd153e7d8854f057614b22a3c5470a5517662ec85db00152e8e31d8bf4971b26e457e4b7f8c5e16041c0858296ef0ea44e84b6d8b0216141aa8338876b0ed41d98070966b1a6c34e8b7702b2002a42cc3dd07c6124c42c4b298c7a0bec7de87b6802f192c2c38016964330346d042a784d209940a882a696131d445d28db315f713340054adf91d22294471800f11b915f64aa896d001f0e5c00740ed93b201b4318845d04d215f4076447788ee107c0384a1192be241446b8b7b12310ede1db8a1083b705e4132818103b50c6616883189593146c540c19517ae152a505c51905f227f673384b907db378c1f68e6693db2db449b88b9080e249a4f0cce11af12226057848707a1221645e85bb1169178628b835517aa178203ac971126e11e44a240738b7625a2038c07100ea01cc00545e18ae61522083c10708b5177e2f085df001521f62538946908b145c67f4841921e23ec18b88b2906b390449c47d191d21f2631b896a8cff121433f45039592140a3dac6471b4d1dbe411876b93da33920ddcdd1099a132c0dd47659b463ce23b0c02b005a088c41b47478d06078c34346b18016)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ae22fcc91304062bac4838057121618e446d89f1122e3b0c3f7828108ea1a7448685b708c62ff20f5c5f908622bac483863909f223c41d48a1b013607ac5dd82ff16920fdc50784cd1e7617bc73c4a1b921e230c48989110b72130c7e28a1b121917e657589070c72230c478890f115221b4484841719f913e647888c3121e158427c86ab077608c46198907086217e448444f9918623c457888db160a08cc35b890d06ba24642b0890f03162a9c21685f705ae01347b9831f1632244416d84f914ad2a9e46188f115e2236c58282330d6e24341ae8919121e062c48389d9076e22a458c803b02d213e46478b4d01662a9c1124b058ac2243c46188f118662bac484890713b217e2578c5b11bc92bae3638fcc95b7105c5c84ab58a2601c2554c4630df92a3e5918da090eb21d43db47738fbe0f4a37ec493164e368227cc793136e1cb43eb8225186a2f021bdc23f06f511c6376877308e10a5e37e891883bf0e5c55d860d052e077c3764037884218f40208c4f160a157c17b803709f20ea41804a0f8996133461442918b920a4434240d38752190c0698a0f0c61294e475897d1201283e28c851b1d151166209871b096211cc22c8e3a8abb157424280ab18c628b430f80a494170e841bb84b9168127ce3528bac939f02a4318498992a60e5c4b5489d8aae304c4a548519e2a3d4a102c3ff0409200e1db8bf48fc321844e743b9877225ca3e1c6811e111d962018ada8d7316c45ea42e793c60b9a34cc40b0fc1043e0878266896b0eac3e143af8766282a1a9c3a906a504662f38aea81530eb408c4071815201c2084c10900e1043e0878070814b02940384115822a01c204ec09d00e104661d78070812f025c038401380260462008c0110231032600880c8819f00440674053848e014a13cc8b71146300c4544129963e2aea018c59d1272026c4b780311176003433f8d9f0f6628ec25a40318d72167404d896f00621a64006867f12a6251c49c895d1136207469482370c921ecc4cb8a3b1aa239bc13c8d7f015610bc16b885507ae0ebc1d68129133601c235cc59d120503d621780f48063167404d896f006234a2358c0ab090e294a018c93912ba02ac243842b07ae0b5c494840505ca1ac40598eb300611ac6055842b090e0f5c165816b06da03d401c822913e519fe4a38953092624e2322c493072e34e4276846302e117ae231800e8b4b101c1c445a3811622da2b9c8c91f4224fa04dc59d013616540dc850789ae0b2431b81ba89af3ea43618f8b0c6e140c47242c99f7e25ca0ddc4d711b1001631c81bb1ee200120b8c95302d222ea04dc09b0aca226204dc511168a06e42ce88350a2216542ce8d29001a06e431c82c9013602ac021858702e2008c0598ddb0ae6141c09887cb113a117c3d085759d8619ca2b9cddb141a0ebc1d68071019e05547654507947e2bcc77482e107fe206c464893f12162dec47b41718a2216542ce8d29001a06e431c82c9013610c4055812d024a0f5c1e882d3075e01c44cd8e848137161c41a8f410136141c0b8812502960534351857504c6032e31b889c8137026c06545079e82141c2698f410b3e15cc249894b119621b44584573919224fc43688ae8a0f2bc4021859f0ae6141c3b18b5b0c6e2bb445f459f923e247445588f30aef118c290c4030a41008e05580228ae70ff41ff8407116202ac07945079d4e3a4c1f08a8f017622aa164c639037234a42cf85950d5a0b2424384291f9a09440b585068aa324d4282c50511e9142648688f911623d8c4974505927224c44848d0f118d06662888efb172638840cc44c58c721ab423a829d05361ac2259ce1b120d11d63568639174a1a742f784c088972144225445d894e0a3c47a44578a0a196c284444b977601c219bc959121e24fc46688b31296080c602410b8a220eac19b8851021500360dc800c870f14443218b62801b167471285110f06167400686471c4900362ce85950fa200342d08d29070e015c1d58da301561f0c66984310832249c4b8895b12a2030449b43b79892241a1c3c59d001a0c542d085871b4638941d58ca1098a067402b8d450756328402b83b9070e0eda1dcc5c112a624e455a8928876f2464483890d018224221c3c5c1075632841c387d716b618dc73f8abb11b90e1e34189910922327c269400d87561444006863083733594694410b937e01c2083c10b00e1003608382bb00ae003432241078576168423a80571a52167c2ce8595076212c42598457024a1ae45b840a78c6e2292006c0a70b4211d46948511075612cc1c38107037200321c3c5a108ea0eac25980a70a222dd42bb89890019029e2d08475062a34a41d58f23066e01c408580a7141e34ac2d2433787560cdc1698764857734a41c382bb015e0e7a1c3c5a10b3e15441cf42bb87560aea0dcc1b90bd50aee2d084751a52116c22b8573092212c479185a108ea12cc18a80570b3a16546508ef514960aec5fd835706ba395c743835d0faa18dc5798e5e86af112c47743159a5204342d08357133615dc18a845d076e0ee403843159a5204347948ba9062a002a1abc511164a3c7218ac51100ae200c2cf8ae71e2d03ee1ec84db092633146fc408b93b223a43e484310116250c1d587c30735022e4ec88e911fe08ac1c380fb08620d5c33f808b129e168c18a896c8117) (ReplayFast.packedGroup 6 0x28c430e863711ba1fe445f409d8c721ab463e842902da17e44fa819d18fa11d435084290c720dec0b6808b0d5a17e45d78565013a237445f87f911d9027663e809d0c6e235204ec4290c720dec35689f5074e1c7418285b718fa1a840b6808b175e159402186630452015c10186371252337c48182e50f221e4c577818b0d1e1bac06b872d0f4e0a0457082230d3e02cc26084bf10e20db40f683030612181c2c3809d090613d44ce833d01e6361404480a4813b318c1358011012e02741e844758d5a05b41d386390bf2239c63e863712c90e9e356863908522ebc2b289f506f6131423a809b0a22150470b83a68d431ab40b686390bf2237c31b87368ac724cc3738d72830b12ec5a48fad1ae905b62148baf0aca1ab44fa863906f605b42628475013614447078e17098228ba0b6c429175e159435689f50c720dec0c284bb0ac61a84182816c8ac710a43568d66830b1ab431c84290cc608a45d7856513ea0dec0c289311242255c4ac88b3119a080c01d840711f628c405d8f410fde1c742db85631d751fbe47d8007108229545ef418588522ebc2b2863906f6061446888c7118a233c4518bb905ca1e443758b871181061621486ad13ea18e41bd8185126624d437382030e6e3aec7b287a6830b10a45d785650c720dec3f78803124a061463e8928830b16e41018ebb0f4e061447948038fde10a45d785650d5a27d431c837b1006001c38e8c7d0b6e3d0450987f90f221bac37b480385ca1fbc2148baf0aca1ab44fa863906f63a644018a311e81200e47f87f99a122ee23f7c429175e159449188b510da23f22b1c7a70f5a1bfc2b180e102b61c421d3c4c1001601e41d347b99206257446a876b971a2dea0f9c1f31cb51cde63e89388d431a847078a2e8e3b1a7434d829b09811c6654483a08def3a9449a46ef83021c9a35dcad90d6b2c7c6b846898bc633445d245df8d6e10a433345d393b21b0a05cc4a901720f820e0cf3b03810c661788318800b1aac2298cc100090f2e1e58ef48b43132c57d44dd822a027a255c43114cd12861288ba288e31aac31d859706f22cd2209c643082511be2ef804f0a9900ce17c82fb0c8600ca209c41305f60fc21b5c4e709d20d1c1b5446d8d6a1bda149c5d313fd078625582930d0d053e1bf8bf2821710d47e340078216236c57881e1000e24340a7810b08520ede1288142800f244c0a78041118607842ab88a9000e18ec26d82f5120e0edc235c00f0bea1e02211c4910d750bd62ab842d05ae0c7c19182f503d5053e08588db1bca07840a7829794ea10c4211414f8216236c6f281e10862053c48c86a513e9053e2d8829711e20784147814f0aae301a14bc10b11b618dc63e8916821727640858c7d052d042e0f082971392244c21488c30aae143c5d7891906ba14ac2c3810b0b422a44488410b852e07844e4850f0aae14ac29682d908522ebc48c84fd120e244c45488f10c7616d4085805f121622241d489091bce101c23642978426013411488f103c20a5c37c8912852f22a448681691186001c0f0860104060a5c484806b120e0edc01d800f0efe1e1c37f80d50dae03844f28ae0852f278c290829684eb1c6461b41fd848e2b82003c27508d61acc48b87b903c22cdc13a842909fa2424478827508d6078421488c30466001c48982030d5a0d7448c86b3122e136c31d87f910ee241c4ec88a91bce00ec203846d12161de477a80a10596037c38086ff0ea61cfc621811f03fa0e4c237446d8ed616ba235c1e104ea10a44fa427584ea244c2d8891703c21be43dc427583c218ec4868471123211b413a846b122e118448583ab13420162236c45f023611b4232891712160cbc02c4471921a117c02b890b08c61bbc48b438f8b122e7213ac6810c0224340f0863b0942241c2af842d0cbe1af413a890d115218040f0804100d624244f188f084eb078441682290d0219ac46188db11e20d74101868904ea0e3c2e38b5d14f909d646182030cd21fe443b883b08e20acc15784dd04ea1b244c5818715f111c639f873b15e6281469b8a63030e11c2344c1e115321cfc5798d371b1635240c080b313ba2422250c90d094207841838f8d0b76244428b83971186192c2c38b548947091c01d820302d21c1406b86d701c60dcc3ff8b17041619c413f44a1894224341cb860108be1fe443b883b0f4e1e8c3d687af16e628144e086d70d12128c4ba871d115205a42768491093a24242d687b705960b6c185471d860e230c2188681121a117c478835d13b208cc53188db029e242c6a584b5065e245a344c307121a1a041db84e31186276410188f106ba3e2c15944a1860e243425085c71f1a1e8c50286888947128c7b745f5848e00ec2878c0f0be917e621a89fa89f3159453d437b8ac2277a0f5c2d71cda14c20f0c90f09f2244c0f5837b03c210b42fb82d70aca01341d1c323063e0ddc73683a30e6e29ea0f0c90d118623c4119818b120e276440183b71152117c01d886d02d22b84484871d03c22b421bdc4f91226230c478823303d6243c0c5842909fa241c4ec88a9007621b457089090e2a18f44ed8e33190a24420f5c90f118613e448988f111b607ac48c822d8b820dea0f5c8db03d61a946f241eb8c72230c47888db045a243c27c891303162bac48381eb12120b942fc89110b721a3c7e282811462)) (q (ReplayFast.packedGroup 6 0x293457044c18f060e7c25fc5190a3601c225dc681110a136c2dd84af054218ec34084a30d7a197c47e89e3082e24ca257c5bb054218ec34084a300b21e3c62b84af110a263c77187db0dae307446744af80b2108c34082a10c76128c3c78c57092e16ec2db8a39045223f457c850f0ddd128e19885570541108e4a185bb12810cc61988ccb084511d62d18943129e11d449a4483836616e458d43b5876a249223dc5a31286253c49a88e908eb23fc117c22f0f8d11b62188789014a03ca211c96d0aae0eda20dcc5713c623fa207c4070edd0cc62ab856505420e9c19883b5076e015c04e8865081e255c466893f0b12118c10186d51d7a2764459440f8b72233c5e383f5116a18dc4ec88e687eb103402943b78aa6257a1dac9210b72248a198c5a30aca2494150896d013a253c20683a700ae250c23189590c72022c2db81690dfa24d41da80690cae0ea44df833107662dfa1dac8ff0b46347400343b383e6148c1e943a792ba25ac2dc896486670ccc4ae4301883a0ecc31e830107ee12f475043918aae2c721b6c8f912aa315c4c8435f8aae2fda1a5c57d12550cf62ea85808663105c3348331082e0cf416b83b70fbd0cf61d484170c7a0fd41e78855067a13c424783610a610cf620b85570aca0252198c3a906620f4c42a8b311d150cc631e83a91d3a18f45b3430383e608620f5c2d70aca10b4191831f06ee07aa17bc6811046129c1ae8f6715ad0ade1d58f17174e0cc42cc847b08b6202c08a429b8a5e07ce28a8ab4827304e410c41d385a614ba09cc9a9091a28b41e68138828f19ec1af89a90cea2fbc10c81398a5e183c55a41239182072447940d38c6a234c4808969122a080c141814680d319041f5869d05361682027c04f11da22fc19e88eb0012239446c806911de034c57e89b70f7619ec3548f351bfd034e47680d3167e2242069c9f10d4e01547068c0680d301a4470804f11da002419e88eb114a23647c588bf06060adc6308aa308da238a034c04f11da002419e88eb11b23e2c45f8057042a23bc1818c071545013e19e8e2880130cf40048e24804f145c5a240098272048c19e88eb114a236400488df081202ec18b88db004e23bc0dd876e804f18fc01388e30d521c742f885f309823dc4005402791be02ec204881b0dd61ef46ff40098cd2048c19e88eb114a236445f886f0fe220cc02788e90406002401388e31e6a05a45218dff051a0a2c14187bb0f7a1efc5ad89c10dae1ffc03480d303a6108c0b241d384fe0e541a5864a81a7074c56c85b7191101a645288e302d223a443787f111ba2bb456f834b08ca128a013c6430d52186c25d8751167207cc5154009867a23ac02788e9117e04e409188a511b23e2c437883311de06ec1818d9d056e16dc62f85c90b8e238c28b80d30c921eec3d987bf146a281436b868703c21244034870f004e237401d8373001205fa013c2f70836009c6b040d391d6104446e80d313d1013e091833d11d6229446c804f11de0adc24488e2856f103c53187d5053329446ff404f8c860aac2ee86a70ea228a4266804f058104e646c88a5067a23ac39687bf1f161c8c1ed4123867a23ac45288d91f162384091840902721cb43df864882732364452805709f623ba091c8df0c860cf447588bf11b23e2c470805711de0c0c0dd88a5074e0db41fe88df0b6e23ac470805711de14cc46c8f8b117e21bc3f8883311ce17442e78c8911ba00ec39187bb0f661ef43df8a350ea628142e186d70d0e002409c82990d9e12bc3a68169056e038c158839102450e9e47088df067a23ac45f88d91f16015c47783030b6e06ec45283a7191223721d3c8e111be0ec4321805711de21bc419803b0e4610443d987bd140a170c1c388e70ba2173c343849102720fd463784ae86db145c5b1433d84a20cf41b68cab11bd0db646c88a5105a23741b68057013a223447088e311d2124c0b483a1872e1d921b6c8a511b223bc4f1830511c50cf645f88d904a23e2c19e435b9d8a298a19ec8e5031622942fb88dd007621b446f8417012a2b6c3ef8561016623a4184cae10e2a265c11143058852050a181c8a50d0206ec46c8fa711ca1a143ea8af314a2362c4d780b311be27a439188dc85f726e44d6416d8d0205b2135c0c900f20edc3ee4199883a18f400989fb049e0ea46c880ad0a02328a073c63d141a06641da40c5846626b2009c3a9083a18f4009865f04d6143c4fe83af05f61c6407384f307ea03141818f3a81cf18f420e86650a1e0ebc1d489fd05f62b4407380a5097a0c0e564800a81cf107431e83f501ce115a135c63d0af206b604e85068027004c359809d0aae141a0c2c63701d105b647288d91f16140a074c2c91f51004e2ab863d083a010c1d48663045205b438d83f513060fdc16284b90fba0bfc005826b002603a43ba40138aae0274079850d025e004c2428ce1030a06b426b828104c509ae1d0835b0a5d05b631e841d0cc60ea4073816d092235d42858377060105b631e841d0cc608a42ab809d02da027431e841d0aae02cc3318c7d0452067468881ed9e121f545798d8a833b18dc481418586ba3ea431b816d91ca140c46c409d8c721ab4214837b175e198c2b2816d013a0ea450b80e703090276356816d085218e41bd808b0bf22ebc2b289f50d4211d404e819d11ca18dc518895c833b) (ReplayFast.packedGroup 6 0x3b74038400392aa000c0bd88bd00d624ac4b688d7072e00ec206806912ce25cc2c48abb0f4e2dcc18982cb15de07d42ab817c83eb01a4495896712da25cc2c48abb0f4e2bbc532817d92be2bf4482417b800625cc061c9d90eb501ae35e8aea8007000c03588d712be01644aa8069018624ec5f2817b12560b941ff8b2e82f707ac363881301d62a0a061c96d018605360f5856505ae2b6c07587748187257c4aa892b09862412035c00312be25544b68069117a235c061893b075201ac02081ea818725b402c88bd0082235c4a489550f6207ac49540038aae0164034800280d724ac0e4804d8aa61eb2001c8d70c7625544b684a3000628941d480c301f23e44026835d117a01ac60e892b0aa61d0a061c3a90c76289420b82510186010c287839114ba2ca40a68f3b01ca0f4433a861e829b105c52284d5029a03cc01183cd1b61000e482863b1292255449d8be503ea000c416829704a1000e28788ef1276235c1198203113e2084431892b0a9e07241ff8bfd03021e9c232846101aa2bcc51f819b1a9232fc0bd817d000507d607c89d903e9128e619865f0cc224ec5f283fd08621e1407c825086bf0b2c1af422f80e20862034c0b701b202742db84a300d208bc1d085070c6e23bc31d84290cca093c45e88d71276143c2a4854b05b6060427a872b0dd62e1c27e892a8a0f036404e80b712090e8605b80d9013a01a431d84a30f1e25ca087c29d021d07d645e84030f0903660348cdd0b6e128c0fa8069045e143406c8057074224cc48d892f127228042c483970b8e237c28388ad001e146c3c045c78c6e24e21d0c5b7094607d4034822f0a1a036402b83a112a624a433f898907fe143c5fd82db07ba1d8c2918753173e3f0a291c76316b6192c46a45078c76141a1d0c5230742167e4ec8e7e8a470e84291863713b22372291c5b703ea01a42868057074216641ff849308c634e43bf8a3f0eba0f721d0c1f50a1a015c11785b7094601a406c852312a624a4481867f117605c41d045238a1a015c2cf85c70a4624f22e3c5b7094607d4034822f0a1a036402b859f0b8e0ffc2e1877f147e1d7442c45c783ea143402b85b7094601a42cf88f91162101c2e387630c7617d446545c78eba2e1a2e1c3ff0c89148e4578523119116664ec857d8c6e238228dcb5b1b55036631d80d913e60564268807b07063ef42a6851b032d15e61fe8a41159a22ba291c1f5081a0e5c03484a30b6e00ec12385228aa7091c01d8169081a0e5c2e187551382038c621800f014226aa1dbc3b70a91148e31d850f17f60ede2a582db03020eda286c1f5016e24ac46b8c57045e24ec1ff839700d218ec25185b7120a143445e84310cbe1af402c8be50a1e2fec16d852d18ea0f72286c23303ea080c62b822f016e24ec1ff839702d200ec05d850d01c20164380897316b638fc55c450d92762f943b244f592762b1c48244bb8a3614640388216890701c4128441b8d7a30ca1dbc31113ee2b821dac637117d0e9e352865e845f2cdc034c1f5016e128c1db841b074e1a9461981f500d216e449981f5016e0edc20d83a70c72128c352865f085a07d405b83b7013a01a42dc822f00ae250445a8865076a1ec4467422f816e07d41db841b0c72128c1d386a50fe901a605b81f5076e106c1d3863909461a9432f8431016e07d41db841b0c72128c1d386a50cbe0ff42db89f3050203642488c0d013a2194459806901f2150446684d1183a10843a189c1036501a645980b703ea0edc02b893f0b6e106c1d389f305021a9404e88651122120c03488fb045e24c2241c0b703ea0edc04e85b70946106c1d386390d4a197c1fe89f3050203642488e0b0e8627042168482883713d425d80b703ea0edc2dc86390946106c28388b4883703440fa80b7076e02744328057083616e431b88910a1a108c499450d80ae250424984c689eb07d405b83b7013a219402b841b127e143445984f51262148447d450d8c6e07d405b83b70c72128c4488507849e28e2281c63d168513d625d80b703ea108c1db44bb8c6e224220dc865178e118c2dc893e83eb128c05b896d083607d2257c251144907d62db81f50fa1108e1818b448837168c47f84a3016e25b42db81f512d602744a780571286118c2908935075202dc4b6863905430c0c31841f58c72027435280d9181a07d407c8541186613420fac9f30502027402b88e908ea1a9461940b789461a04150863b095e168c20d896b11fe02dc49a878f13c6315a05bc4af083625ac02c84230d02128c150863b0af2315c24b84bb11fe25842e785d10b46022c449881510ae2894114804104a22b5c03580f90faa1f643ed8fb7000e2bcc4e086d7184e20c405b81f4897712bc20d896b0b46022c150863b0d02128c1fe8fc718ae10342018925126a0104035441b895e0a8420d8b371269106e25786810946106c76b88ff054218ec33282290b4616dc05d84bb0846129c41187d515e628fc112862307cd12ee3408669054218ec251841b0cbe1af425d84c118bd135e25f878288371a0425785a3082e10a420d8934897719a43e484af854218ec34084a3095e12ec218865f0d7a12ec2dd84af12ca0a843408bd70c6e317a25dc4a3054218ec2dd84bb129a10a433282290d02221425789650b6e18dc62f850f09fa1c9c7db88fd119e060401d8d37098b))) (q (q (ReplayFast.packedGroup 6 0x16a418844eb910e18dc43780051126021404386811542118c29483131b821e045ad84eb0c1514a628380d5176e14360308063008e01940228049015a2094042808104520c02275c50716e618f431b886f000a224c04280870b6e01a4275878116b618342c385110a1a0c4c6288c648a1b00142b2850c89d7221c3408aa108c60214041808709de13ac24886a305020c4c294860d0f5e1b5c1598229102514a62c3851b8a2213e2189c31310f5141e31e800511260184031804700ca011402480ad104a021404180870e7e1dfc3d3860b0b6e170444f8aa1013a221c23184eb09221a8c1408507056514364498085010e1834305858718aa01a2002c50700c2018c0238065008a012405688250a1a3d5c78c8273050221dc439828f113e18e4002809d0d561a7c34e8ba91799143639f80d5086b0184031804700ca011402480ad104a021404083018342062c439421d85f20c02056c0ad10de087411dc635112d087610e889b0c76155c11d878f110d08ee10e889b0b62224c11d8059110618ec02380650092018c0228061102210d43d187ad140a27042ab850b10fe354c249889f17d60ff41d3450b8a1e2dda10ec0ad0a19036e2878b54815b08643da8897014202b4433823b0df2224c21a87af0dae1e9c06a86ff010a0204041824701b63c64439821d034110d6300806919d108ee285889b04760d263198896847710d4285889b0a3608ec37c8893110e18ec28b8cdd10f60c4c10d89d900b6219c123846b06923d5c78c846304e60a044418f1710ed10d631d823b0a5208a41238665086a219a294c9c91126027444f863b0692136478c451b8a16226c286c63710dd0cf62ca833c8a1708ec60343498476145c04280810e7e1d0406a8b5b03420d246744507846621ca26cc28f10e50c4e443840d13b2219a11dc5570aaa156444b887b09b2190c439887f0476101418944d98aae225c2ac887b0aaa145c283831309b218c2189c893112e145c0428081010e19243dd8b5b0ea60c4c1658b8b0a5d141e2ab889709eb08ec43944d9880a36ba26ac2ed0b563aba25bc85b10322632251cfbd15810cf628b833c88bb04541344385800625c210bc3cd042d0dce0b280b510a10d7e64984d108a90d5e0f9852c8697156410a42758a2209d2185c473022612dc54542ad814a0f4a102c5110c1106be2ed8581035e2f4a076c68301da1a120ffc8b711fe0c5c49a40ed88ba26ca073c7d50fae2bbc5ad8dd703fe1b8a071c565143d030e3598aea8007039c06180e3000614442b2806b0b3a29ea071c0c3040a23bc16b8d6505da2bfa061c0e311de03b445e892b0186235c1c286f90a1e155c00182459aca086a071c0e3040a000a105c50f17c5038e46b80ed117a0914495803b01ce2554061893b07fe18dc4b985b10b3a25b415681690eae1c1406b86d701c60dcc1058c1a855b03b445e80e712aa24ac061893b07fe235c399896d072e2ef4621835f12bd09d6006860881db276447780ed040b16c468840ed81ce030c4aa892b12760ffc4b68003072e03b44af82e50a22026c297860905962f94102830a81db000c4ec8356818703b421280e7018625cc2d880030ad63d6c603880704e9030e06180ec81cb03943ef4275980e155c288859d0b6218f465783a9099d055e0b4824701c103b61d4841704ea03b41e98855012a07cc0ab85611f25055e001809b0a5d03b613a815701da26045684275882e07d464b800283eb2d940a140ed85a6055c16d88d7117a241411c83a9082e18f407383cd03ea16c42b089730cca094437c8d6512be0bfc3ef8a9d18fe0e0c07641f588be0b2c49588bd0076255420681f5061d055e1d4841701ce255449588bd081a18f446b87b707ee12440ab8ce715a20f4c22f82cb055a25b41cb827518850ab61d484170c7a0fdc3db815719ce0f4c56885610cca201412841f58ea61e041a540e791ae07d4495801512da2724214895f01ce276445e82ad0c7a0dea1c2c2ad12bd039e477801512da158429440158c02000c0738357013600521abc55706ad005625180150c02000c28886090a5e0b641c281bd05a10e1630080030a2214ac2ab83851d59039e07386010006144426a8e2f0a55128e07386010006144425184d50a56196410b852f05a601c226ac6010372000a251c60100060e146a240e783ea24ac21489f512be039c3008003070a25cc46b82ad018622f2156c93b080e0ab2073c4290c02000c1c289f50c02000c0738eac855b24ec1568904870b1acc4f8438182a200420fac1f508660e0427e88ee870310cc2af863b1f8e3442168c5810b060e0419c41f581de0274001856505ae026c5b541ef886613f205bc5b7016e281c2a441d58d6a182a0dbc265138a0a9c0f7854a82fb18dc0b640ef82fa10cc2b386b70cce0e746ab862d01de0f4c0758d2081df1adc6ab862d0c56159c61989c902fa10cc333839d013a0b4416a81f5036e03ac077839f1742142c0ea807b00ee13620eac1d90e220ce431485ff0c2607542c141f59a2a01ec1c281d882fb0e7435b8567086601044e48c33160105ee34088e511be23840dd88bf0fd6208a001c00318fa25cc3ad896712da25cc2c48003085201a427e892b11ae3dec56c85570a1e050c5eb87a70f5e14ac11488bd01aa1b5c482803b165a2994570800705a60b640c085b50432) (ReplayFast.packedGroup 6 0x9264f188aa844f089c48185b111fe18f447a8cad0c72000c3638c7d11e623e426983ff1675089e11388ff04921ccc47e4249849223e431e88f50d8e23cc6568639157a000a124c6c3044e23fc11dc4290c5a222431582378ac22752113c63d11ea32b431c80030c5a18ac36388f3018223e4214863711b222244ec89e1114e169447b8473073e3bd4525860918c6086c0eb820580e22d4431c862b133e0a9a0fec2bb040905ee46a890312ba3bfc34740e182f62362017c5a311a2250c20384a707e500b62d189350e26253a015ca05132e2f0450840298b0a0dfc5b64015805e216c016802b106e08dc111802f10b600a44258015109e1cb43df8693049100a6017885b005218cc42f4029805e216c41b802d0056038400a884f0e5228d40148c2310ad00a6417802f10b620dc11b802d00522b82070c9f9051e28c4431402f81c228ec1ad8843005600bc0fe886300ae211c11383e683fb07f442580e114760d6c11d884283fb03844cb8015109e07f441f802d00560274431882d04522b9441b424999ba20fa070c6fb03fa20fc1ad8843002a213c016802b106e092442580e1105619ac419822b04462bcc3ea8a750626293c43140e1805200ac0b4823508060382124c715002a213c0fe883f0abe18ec016802908663f1c42f8637106619ac4e4886110ae2b8441741fd805a00a4186882f03fa1c5412441fd86b6210c0fe840710560e74431802d132e27644198879106d07f61868015109e07f4415882f086200b4014802b028608a4184883683fb0e74431835b108600a401783bf094e1274423884b1dea0b2c187875701ae07f21dfc35b108600ac01783e50ec628d40fec30d005a00a40fe882e873b0c34183835b108600ac0178057013a211c425822707fe0f7c3b1875317e10c361ad8843002a213c014802b005e215c4e4884b07fe0c3443180570d56223442384ab0452089c41583df0ece1c14618430d86b6210c00a884f10ae272442583ff005600bc24e83e5147e1f54186435b802a2cdc42743498a1e1e0a056c69d07d6385c2d040159e2a1e4c3968349015a00544218a2304521d82056c0ad0693216c41b8237005a00ac017808f811e14ea15bcb110c62147411740ad856e20cc056886306271a9431b885e8603270c57042b7905e00b401480ad10c61aac42b89d91056091c570871513b63c52056c82f005a00a401780ad10961adc42b85c10a7a1e4c06b824995c208cc41b40ad802a210c31e8533015a211c1d8841704921abc32c8eb51b46311454f4249802a210c31e802d005600bc56d8229106e0a3c1128729136e295c5068852815b0054421802d0056125c0568adb045220dc147835a815b00b4017856110ae17043684015802a211c016802b005e02b442d82271a4a0f9a113c4a70926000c04e884a8257021452c4015802a216c095884b08023daa095c01510b6335441f84051ed5005602b8863002a00b4014802f0756089c2148ef508e60b2c09588570b820924415853d0f221d54366883f080e0c3a124c02d1d8220cc41b822b198504ae23983ab0b62217c0958ec10c6e20ca095c8370bbe08a41cf80a1005a00a4015882b025620fc2038d4682571adc239839f08520e745be812b077d089e02b8863005a00bc425849d04921d8c3b38a3f136e1cb43ea8a5710a60c0442b8a79050220dc02b8863005a00ac11382b7000d0c36527883686031704341424980ae218c425823b893a00ac01783e6802b02b442d802d005e15842b28857002a212c11d8a5f0e9d0056056885b0ac2215c016802b005e027400a85c10a7a1e443758a4b108e129c1f3423b907e0ffc5f840ad815a18d441940ad805a00ac0178d270812298441540878c5e021628a85130559020e4a788cb1c122b82040cae911c501964a185b11289018e43e893880c303442d189390cfe24a44c4852307b901264a98947120622ec29089388037001400d80290dc50016002886a808f043454540358c5e00d2022c42b0ab90016002889709ea001444b8045010608ea022c08700c2018c0238065008a01240568825010a020444985c119d21e9c06a83008107020c24488868107020c4378005112e10d451a87bb0c920ff4200840b1b5e04e46334087913e021c4498249167e226a124c0050691021e0028897010e08ee319889a810f001444b806100c6011c0328045009202b4412808501020924041886f0602021c06a87a70c96161c0eac1390cf9020e11d8005800a226c0ea889f010616c403481ef8d4a27c2041c00511360184031804700ca011402480ad104a16c4041889283ab0184031804700ca011402480ad104a001444d85b111261704041cce90f4e2bbc57e8872800b001431b886f09b221fc0ea81ef112619a444380831106015c0354083810a020c043846309261f942c385890a36223a0eac4d910fe18dc437800511260184031804700ca011402480ad104a020c43d81d5110e0c4c0608aa9154107560308063008e01940228049104a0b940428081010e027444f85c119d207543d3888316e63bd4165830c89b30014449806100c6011c0328045009202b441284eb013a227c2e08ce90f46281426c868489d7141c06a850d16e618dc437800511260184031804700ca011402480ad104a020404384eb113e170467487a3176e281443d83130d06)) (q (ReplayFast.packedGroup 6 0x28b40578130849b124c3b6844501fa18d43bf84e902b629843f884e70716059c7aa87d5049a071c2d981c306261d1c4778ac511d22b2c46e82d718f210bc30788e5015217141568b2f05b60222126c9a91b8e28b402f82d906c50856587840b14d1075e3e386eb0f7a367a0eac16106bd052e16a8cba8043052c0eb802103a908466d6813905360f520eac14b0c6a23840ea81d7829618d40eb832111c1075e3198647064a0eac23e8455001a169c179414b8c66251c31986471c4a085478588bb064a075c108814b07560934494841100ae380c12986850faa294476f4253801a259402b8252842b0c940eb82110c6600344b2864700ae389410a825384a63b6210ac64700ae380c0a585871c4a1a143ea87d7147e2d6c10a82539aca0bb210ac64700ae18cc4a983ab1c4a25ac55d892905ae3c8465d8dfd0ad1052e319800d12ca161c32380571c063894239847f12a60bb44b58ed91a861f5c5ad8303157624a416b814a8423191c1088e2483af191c71281d7042308640f9860883af075c02b8633001a25943238e251c0635941768ed90b0e0a0434187d30f2e15c40d282650c8e015c70186331ca9075e24882810c8e015c70183ab0c6611546d181d704ca39520e2c00d038a11cc1d583d51dea07cc10a852c82b311cc0ac873906750566239821082ab143c304407380d201ca0a5c34b0a5901ce0398962820f041c0a58ef282270eac5068624820f041c08983ab02aa283434b826682ab044c1338107022601e41d581591516207c51b844c829705641d58253062a0cbc10a83ab02b2044c129831507a62a2c6d3815502960c2c34a8cdb01e20e3218ac11302aa0eac75a869705a60c5430f809e871b0f1c66d843884a7044c0ac8a8b1b4e0eac1e483cd065e08542ac838d0086094c30c438d82262a2c1e683c908fe2f6c40f838c865f01e429683990a26113207ac04f04a603d40784047922a082423e866905ce321c51685a705e6011a173c0211c49089e4a889371bd2124c02b8944831f10541f84185831e089c31d895d030a254c197863900060b2452386c71251089e0c2822705ce39fa113c32f0c72089c001863b149e1f5451f82e707e618dc4728da10d8e23721f9c2e7020e15f2173c9d9030a18e431e818f138e0b9c0c28639065e089c001863b116622c41478a470d8e0922173c32f030a18e4083822700060d6c36382e70176247c147840e86b70b9c49e432f830a18e40c781070c7a2f941138003125e280452487d913820cbc45689a5081a1b1c48d432f8c7a063c49c863713b2237a0c8c5c114e230da0c7c5b10c7218f4083818517ca000c31d87c30faa2bcc0c780f913b207fc0c889d7125d07fe420893083231f542d88af301f2001c31e89d903fe1f5c5ad8639044e000c36385c103222aec55587d913821f5422f8ced0457003c45641918492246a0c7c6390006089c14784090b6218e431e8107030a2f94001863b0f861f54579822708f608ac404894b11c6205c4c38d49017a063c0c8835b170908ae31e8107030a16c423d84090c722f94001863b0f861f6c36b87d913821f5c5ad87d515e6089c31684fb086a203449f88e511663524115843107e61b1c49083ff1a7212b4613845f06be0f4427280ab065e036221ac63d020e06142d8847b0c72000c5f2863b0f861f5451f84091902089c3638e57045a2312204c5b10c7218f4001863b044e24c449a88df045a231a1f9c27719650f7e4cb89ac839f17040c582331706073c3f58c2a847738e40bd41858c5a18ac0c2856104761354295423b847606142b086b70852344a11dc23b03090dce1338006830b31f431c8227000618f431d8185126224d476688c6830b18ec31c800306e6084c0c243738d8e18ec31c81070852089c001863d0c5a18ac327865307e622247a7821b07ce01a41f2837303160f7a1f9c63b0c720fae0018185830a05b21f3c8c71192233446888a30b4a23121f2c921126224fc45980bb080e11e21efc4a7039e24744a188af170e170458343738316314c3414239817608e41124005800a12da073c00506e5005600a800501cd0dae00a800506d5077e00a800503bd0f2e002801518ed09be00a826e877f001400a8998832700540028192865b00541964141800a00540a0429f802a001414f439d800a3a321cac015000a3dd21bfc0051bc10d7e00a800512e904ee002813a82070054002810284ff001413f4135802a001409a435b800a21a21aac01507290c4e00a800513150c3e00a80050de10c3600280150dd90b0e00286ca840b0014374404b800a012a0fec0050dc9070e00286c882f300143704117800a20a2083c6390c5a18ac0838473073e3bd421481790c4a2d4408981c3022e075c1328c631bba025a0e1c1071dea11cc0bc862508520e7c1e58c630c3e025a0bcc1fd020f1b1c083410d88fa19f41618cb6820f18f431d86390c5609d402c81070a7e16ac0eb8df5021a084c10c86530a5a0b4c102410d8c7a18e431d86371c25041e315860904ea0c3431e8da300b218b4187862505b20b4c08b805f0862041c086817915660d7a0bcc2270c72000c00382950c7a18ec315807b038605e44e38241030218dc7398af6861f368c316862b079e1944296430d9b4618b429f830d08b618941aa8fca861b368c31681170caa084a184c78b06a1) (q (ReplayFast.packedGroup 6 0xc14114809d0006143c46c854f030213fc4e78df707560362079ce7f12a50046084850f008a004434580d98afa251a008c50f008a2cdc5f68b37064a0114069810901b228fc0798af30876136c2878cdd0a5a0b4c03d8197032a37dc295817700f23ef41de865f03e23dfc008826912f61af20f8c5e90b09065666e850f0a5a0b4c17e8bfb03020dec26d8b4b02ee151c6fb83bd0cbe199411481950bce1af20cac58717f616dc3e8850f03e21a4456c82650f4a35fc51384630ae901ee03d80771f9103ce59b8cdd0876136c287852d01e624a449c867f07fe0f7416d8bfb0fc6092a079ccdd008618dc23188dd15d2237c1ff83dd07c20b6c0598bfb0b6e177400186830fb22704274815b02d2229421881f501e503663d38255071a0c94069810909b6143c022852d06f62dbc05483bd032a05dc2958587054e1f4456c85b713a60362153c231054d0e3608480d30faa1dfc2878045000e0e341e487d1143a000c3558a290af6383c56043c999ba18dc46e84631a722cdc46f438d8212034c39f837b000e1f54476838d0fa2240c1418c02871b001c50e8003046229dc446437b876a235212ac0450a1e2cdc5f640fb81f624d2121c8ad159a246a0edc861129e247c5bc88b1119600ec262410981a616c4022814706de299416b810901520ea41de8035032a05dc1d386650302301c001822900d203b43ed89bd054e1b5c57b84c9000d034e287852d0042369c2878e2505ae249c47580451202090c08480a907560ea401a8945126e06040bb88d3184614ac4b4858709fe080c4b880d303b628c43948d6312a1042628780450c61022614a8a6e808f18c43b483c5043101160c28255071a00840c28643126e18fc316837b004206141c68325008e051c47589010c8624dc31f89710c5a35ec0228e1112a2060c5278a530faa02cc5798a3f10f20f740c082db01121534052809f0b6e03f461e8db1021224521c6c62b091a28b4295437b917200844808971064a392427d8af30faa2924411849108aa251203ac4850cf9011e1bd8021030a234c32189370c7e25c430f85870b3a169c4b1896900e60e346bd8021126e240445c80bb12d2051c475897113da1cc40238074871b06143168d7b008a249c5ce895086f7061412ace25042629840c2825486df06141d58a0d00b10d2e458892f11f202ec40b43419dae11d219fc18509a2002c5ee8ba4867723a4747847484f3001c1448c9b04f1087e21885b105ae07ac075818787ae0f4c4d4860f0151060e4a88491092e2b544a240bf843e08840c18187017a02fc002432f85ca0a8a190c9e3084e23bc231805711c10c560c2842906f50c2e45b8935128615dc47f4303916624fc2bb88fa85e303ac02042d59aca08da14cc18104520f4423f88e111b20a465318af51a6d046e49482d7193a2594010896f030a197c35b8953077625cc08d88ed12ba20744a3832b065231ec3ea8af305220ea449c837f12050a4616b885505da31a2126c1850cbe1adc118878c849727d4108c611185907d661682ed015607d20f0c42d023504c6509871f1929008601086471c4a397401086471d45046e16b876907a607cc52c40f58c5e14ba010c0210c6a04c407a82d70236238c2428a090c5e36bc3bb88bf00aa28c44748c5f11de05ae55586ba82370c8410840f58f6a04c431a88e3090a19f431a813111c6121464388e7146223bc07a88a50fe2093451685a7023623a462f8021049619243dd87b316b62814175829103c20f2a07ac6350262238c12680210c8e0a646d78485190e19f45188cf518be28b44778479015605ac05980f4853318d409888e30856121414c424d826218d41fe824d11ba238c2028411090a36bc4528299879e0114293867c849b0ff432381391b5a3992098c6350c8e0c9426d81310802102c0e68e111092237409c8dcc839b36bc1fe863505ae1b341e989a90272183c79a88df049a0292098c635064a04c46d7814711be073416b8415047a0f4c4d4860f049a0294027424d85e202220e6c67b0c6a04c4010814711be1fc46d788dd039a0dbc21e8497093223bc35388e9072e051447383271bfe1ef412689c10ada13bc0b38298849b0e5c3dd87bd16b62704728829e839b18d419280210262051c46e82d50cf6237c12688e70a2215fc2db81cd11d21a9c4bb88ef16561a0a0e6c63511ce144446e87f10c6607343418b4511dd07361cb87d70fb22d6c4e08603039a2c3c613859308ca012c3cf424d8c6a04c40a388df1b5e093431a88ef12ee0c0c34a88e486072cac5ca424d8c6a00840a388dd05aa19ec35388e912ee0c9c1948649042a2944232824c85ab18d401081470fe2191c2c38a2d0b3a169c08d88e711d20ca41938299053629441be864885331fc4323849906be0df4501423d85ae32ea098c13114a20a64324822912fe08f214cc29902610ab616b8054849b1dfc34c81610fe21e9c192829b072a16dc2b688e703af14442bf4131804204c4232834108be1dfc2498635190e19f42c38a2d0b4e0c843f888e711d20ca414d88dd049a02ac452816903ae13b214dc7a70efe1a640ea8ab884a73c9447741d78c6a28b42d3832111d20e5c46e824d015622940eb88d8849b0b5c31a83d7085e013a098c77f0eda00842498635064a111427484e701fa056c0b4833f06ce093445281390cfa) (ReplayFast.packedGroup 6 0x4421881851026010c65180f715a20f440a486d8825f10c40b9812f079a060c1b08d85014a144c2974183830a123c13a8a9e82e7061451c843119460f4c0968eb5153505ae102879d0b2503fe17d8e3281872474249891e80cf256447f88d1171a341a010c0110b620014192836f01fe000c0618c7d17ca19ec0b580690042361c3ea87d715de2d6c03385870cea05dc0a28bcf02e505de16b85f71942159468f82f107ad019e00880ff000616c40618005064a0dbc63e8be502d6361c3eb8b5b0faa2bbc0108147030a19f422f80670cca05dc0f5821f008105de0088003000a2f946c387d913821f5c5ad87d515de2bcc0348e13028a05cc0bb891b0ffa248478d853706fe23ca0bbc39715960fe4498893310020a4c08141738b4624942068df280cf00440348003000a15940a28067126a2494509895880cf0014008806906e214e4608818b00cd05ae33d836f18fa2f9400181470b6214442ce82ad190e17f42bf8583180e12344d480790b6e06d432b865902de1a0c00380430faa1f6c1448af30dae05b41a08d8f17660d2a010c011085a10c41fe8be50006001401080691be6361c3ea87d70fb228fc5778b5b138205142bc81b304862c6c1958329064e339455b82eb000222ac05c80e6828b3aa4497413d8c5e29ea061c011000a051c09a84170752061406185ad07a626a43078a370149030e0088005028e04d406183a9030a0b4c3ef89bf1e7504d606184170752061404a81339d3a12ba061c5b1018607ac0a68040823b150405140ff99960042051c185013a1ae435285b1067e22046064067824623fa01fc18510ea2912008c0211b4e3894008803f190e258a01fc0211b4e3894008800512b6047418e896901462bbc3d3803f0b0e30bc469403f9b4e389433e801181462bbc3d387930dae035c3c587350042369c4758e2500222514002895b1032117c4d48485038e254407f8963026625a42dc88d3047e080c3058135007e019c24c832d027a111209ac48512a2059c13b82c6807f16e41938329004212144a889a9038e20640fe829f06be0f2c36f88d3047e06240d0819b007e083460d41339b4e389459f811c8207059c0b0829e81ff00846d38e25023a1234516848512a226a422f80a30f2227040088945064a27c41568e770d4e249c05489691a72051449b40a3823a00846d38e2500222514002895b10320c940998915014604d424689a9145a071c07f8102826b0084099891500222514051843f088204746d38e25000a256c40c816b12c603fc18e89690b72163409a87a305d504ce0108da7000a256c08e8e250cf61a9c4b4813312c616e47a641339b4e389419285110b3a38c44d4816a814704740108da711d638940088945000a256c192891502e61aa435389690266117c33a80a30207258c28889cb055a15fc1e089270b6e05145098936814700844a881031626111416d8491044e028c1d48641031e249a099c021023a369c71281730d4e25a43548951122a23ac0088945000a256c099816b12c6040c589844505b6089c051823d124d05ae6d38c871c49028e010881906520c9c08185b91772111449b87c1092212641d483f107f60ff420c80b31172003c3bf87810dfe2d6c0518394826700846d388eb122a0474712817304da1a9c4b486a912a200444a2800512b62064232867d190e161c51689630b7204cc01088eb02d602ac45c824104b2234a0b9cda70cf63892099c92715761e9439781330356097a0b5c02105ae0f5c469842f047e096445c41038ee21c240108e75191903fe193832b0202040c07f83cb0b9a0632099c5b9064e0cac3978797034e15c408181a904ba0a1c1e5411d804200144ad8971002225146d388d3026623ac712867d090a254411f811c826700846d388eb1c4a00144ad859d1dfa258a094c3971769049e2658352823b2404084c18b052102fe1d48cb88113017451e40119d620c941d5847d08aa1244010805712e200140a38ad300220f441ea84f705ae254449382e70b0e16742d38d8700e604a44b44011875611f422d8127073500160108325002205dc0848e251c5215540028945075611f475a845500aa0bca002c50f000a02a450a8005023a10ec0448021021200440bb855512d2234c712897100e602fc0b58936817f02a434a40058a1e02fc5ab8004817f0ea4002c021021224dc0b9843b0112258c194832b002205dc2aa896911a6156449388eb1c4a19ec00287a70faa0bdc05f89710d52254205fc20317d20722002c901047e24dc5798a3f1a9202fc1458e49000a1aa405e89511c22206a08ec177021238944d4811d01520f04307411d821200840bb80110ab215544b4845f1c4a12144938951072e26a40e3843b0112234c08e849f12e10476010895112c625a440c832500e6060c1fc86830fa61f5c39a8b5b088a07e4099811d079502260108109002205dc2aa89690ab2249c2878e25064a167402a81190afe25c42a18545032a321c22f848d135212141e08f9d12a2133c48a8397011224020cac3c70cf905de5308f450213155c00840d3862e1ca45ad8abb15b2232a023c0570fc101161de876880230044022850f008d004608480d3008a143c00880f3013a000c59b8305045205dc31b8cdd0a9e06044e78df70756240c0318af882ef33740698045021200440798b3711be))))) (q (q (q (ReplayFast.packedGroup 6 0x2324119864700ca16c40c6822d000e03e40b6403f807e15840968c33125904b601f85b1128e04b40d2809d127a06544578f0f11ed06960c2800708a61a2434d41959faa00fe04e893d032a00fc457812d174a24fc140894311ee232408dc235183a0f7c39d403f807e24fc04e893d030a3134464891d023623da0cacb5f025a23dc2cb800713ea027449e8943115e065420b892c832b29ac464412d830a04b42878557094628a44a1812d030a143c2ab84a3013a24f434e8b09179a24b45af8153115e23dc4648a6b06e504b649f809d030a04b42b0819501c6168426585e51eb2079c31341958ac208c447b8aeb123a2324496886d086222ba096c8f7007e24fc04e893d030a250c0348195025a0a04464823307be130c39d891d183a33220cac03f00d2250c04e893d01c6247426188c8807f063c04d8511030a23dc0ca80ad0bde168401f418f8a2206142ab818f0c29065604e89f1128e061449f819514b61a6c5d289430bda0cfc14e800704e61e544644195813624fc496809d127a27c44a38511030a12440a785b70bae250c575891d07fe0b941cb8451132a080c100877b0e9e3094680414f8d3a053c2bf418f894635520c6c2950ae505ee5f08c8082df22bc24988b082631fdc509412991e622ac48d8f0f123d038607080f2821f1b0c48140778d0202cc0f684911345017e10c80218f9e1f7a00dc9290c6e2372008ca8f1a71001600d80210022240c00280a90c6e01dc46c40458f4e1e8c5778a050c99001600d800500be043c00888c111e623ec4538185137e0eac1d488f711ea0b94203812911fa18140018045013a23fc3d888f8808b15840228fd28253043c00d88f300be229c0088185137e0ea447a8407000a23ec172851511820c9404d857f01ea16dc1658130821f006c01089030022006c31b80d711b1019e16b831f06460ddc0ee8a588037008400d837b0036008400880d700ce235206bc56503c1019e00880d70042006c02f80051146233443088c511a2019c4638375065e1dfc147800300ae027446485c31195019e00d80d7000a004402f88d1118a218446688a3030a0ea420b810f119602740018067051e233c7838e4f0faa0b6c57983f70166362a087c325072e05a4206810f001e04a4276845f15622322087c1850f022d6c5c08a0d119d037656885ad014203743ef40d78036017c0108011030a001406b83150ac203647a480f301c222ec4ae824d1272271c1fe842d00ae1aac77f89290cfe0a8c5868b2e81c318dc45288df15d20c8206cc561062a078445188d5119a231c46588c513c605a420180031552015c46440d78022006c010837b075201de0c282a080cf0614506401b80be01040108011000a019c03b8069003625744ab89591166162456c87a30f5a28144e080d71466000a06bc95900ae027449f81eb129617ac490401b800a00840338077002201a402f885d0082062c57e87910f261bac39689ad044634dc146828b0166000c04e81eb00361bdc20b82c51689006e57e8aef0f4e1e4c06b818b10ba080c5708ad90936182c1a181d106ce006c06c89891251036657787a70f261b5c75d827d116901de00280110042017c06c818500ee0ea4150407780220014010805f01b215840f0831500ce21747a080e10a26145403b8003051e043c69b8af715e62a143ea8a791d2224c2087c18b1b2622cc4f1893080ef01dc22980f70bc6043c60540f78d562734103837903b101de355805710ba061400385410506302c6bb80770e52081c4db85b715fa0514181835081c30044002802100be0b5406cc18504a2013c2b08813144a18dc7a0406780221ccc008802100be217400283250a22026c2bf84f90b0616dc03388bb12ba25ac494818b15fa00ec1804067834a0384003806704060362070c185037a273a06cc273104d017e0108011030a001421889d906f603dc070805f1fa6022c06c863711b2080c506812f91ca239c4488f871d7503660088431000a008402f8fd300ae276407b80f306f6257448180d9023624a416b8565029a05dc29880891f35046e0458069098503660088021120600144ae805f13b203dc079837b064a144404d857f09f216dc2eb89290986022a02fc005002200844ec805f01ee03cc1bd832500060fac06c863712ba240c60c873312c90366001822911ca23640dd818b02122bdc06c85b71ce600340eb40f7813a0c541f540e1875200440108431000a27641bd80f301c205dc08d863711ca236446e88df15d203da08dc3a9075624a433f895d1272240c07bc3ff03163102070c3a9075618bc008805f0452001401089d90862022407b830715d6159427c809b1f361aac08d80030c6e038207bc3c10042004400289d90752017c1148431030a0dec07b865f0ac2022c1f58681032a0cc40c6812d050205ec31b8b4e825b06145e840f7878218bc32c852c80bf00442188185000a008440986630086017c09783c3194603dc09681490a0205ba097c185147215844ec81ad025d017e00280110042061451c856113b206b402f41738d76237a02fc005002200842188c6302e602940558185147215840458813008627641bd832503060ea41e2818f00be06540c6858706c60e9403c816f1b1d065604d89ca831f14542978587188a06360348ad90f4e2bbc66f86371bbd060e0c289be82e7) (ReplayFast.packedGroup 6 0x1a8c14086370102134c6c9823901b106962888185035905fe09b81a500d601fc2888be515de2bcc09b8185092205fc26989ad035606b62ab85e71ba61c9c6e58a8d16b105fe5f2813709220a046e981ab15fa134a0aac1bb036600340358be50d56024403f81ad0ad62f9c2db803f125e125424c866914022bbc06a8137040608240aa827b0552134c0c58b970516066c0bf870d0625055610181550ffe335a0d9c07f00d62f940d6856b17ce2bcc09b80c509a506b6006806b17ca1aac04881370cd2280424881850d460a0431b8081125e055460e8cd682ab1d0c4e080fb81ae2764115891a81b327640b7407f801a01ac5f286ab00fe024607d894e80ff063c2c48137040600340358be50d5601a4002856f0f2e1e9475d406b80d6001c269805700060a24139800d0cd21af42488137046606ec37c80911bf627640c58b7b15ee1c94579872f0e7e2ccc07e807f0b96320a03fc4911e06166c62a406b830a0eac08389bf0376276431880cd0a2607cc26e400d830a12440068155031e296c5f2806b035a001a035c155031e00342488a5b000601ac0c2866904ae134c03f85b70baa39646fd87d515e618dc32f8b7b010210c406c407f826e00342488155031e296c2698273000601ac0c2807f1bf61fec330865f03ee10c431081b904a101fe12b8517108a185c03f833c82ab0614248800d02aa2f940ca800709a604dc2bd869b035616dc3b54195830a06ca0aac4d3026e003402b8003051e18dc04086f91c3a37ea070c66901c1003609b800d02aa06ac0ca800704e601ac0c2866903761fa426987950e0506ee31b80808357252c0468930826f232c04688c6801b00342b58069032a001c09b80030512055e00285fa82ab015c0068195026e2d7c01f856b00d2001c33480050ade1e643cd8af30f9a264c500846313ad0036248818f02aa003430a8be4801b0554006818e82ab063c0aa808d01f60654334850482ab065400382730922253c0d580030c2a055c4a5400d801a05520d5c68104ea2f920cac13700d6061424881950756197c0d5818f162211dc1e383988357065402b8003030a197c2168f27075637e40d584d3030a197c0468c6b0b760a3c34287d90aa6231a0d5c19500ae000c0c2865f085a3c9c1d581ab036b143c4e841ab925e37e40018dfb0ff2232a0cac18509222f940de85970d3e0a042698195125e252c330865f045210b4218891f065e05ba0cac0fb011a0654498418f929a0234499413780d6161c09b894f0b1231544a641378b0e01ac07d8589011a3154499408d893a124c0018057007d01ae0c28137031e2f94001849d035603ec0358589011a24ca035c0fb000612745f28669036a24c42e0806a836b069c41a406b97ca0eac07d8003093a19a4035891b179e231c31b87ad15d2154c66b41ab831e000c09b849d17ca0614248855b012206b4767418f8ac204dc0d5800700ae00fc2318493092203ec0da891b072e06f40eb85891266063c0dd41d7971e264a0dec185159d06ee3348550836b19a42af85508357015c01f8493030a12442cb89310d3e1a6c14e85b711ea0cfc2f185ed01f624cc2c481959ebe231a09bc185092206540d5855b026e06ce34f869b053a178c19f4137929606142488be5026e06b608383ab17122c442ec81b51e3e11720d5c92f030a19a44a78557129606ac5f2806b0756247c46587f9141a25320d5c94f0aae0614248869f0d360a742db833f0bda25340d4c589129e232c7bb8e42834f1e0c1d58f2f097e12ec32e83d2834b08cc2694195800e155c4a58561129e09cc0abcbf909a504b616b80870eb10196323883d0c6a298441c40218b5a0084568403f807e0614323806500060274355812d11c2055c48e85651dda010452082d70745055e09688e113b222bc46480650006055c49f88f710da108c496415780ca000c04e893d025a23844ec88af081a00fc3558943030a155c464803b0bea1c040ab8b37136906362888185141a02a41d682bd037a026c2f081f10bce2db2096c03f00ca000c3528637128d02de2888b4480cb02dc032818c816f00fc46488af048e02dc35b8943025a23dc4d98572825b02dc21481430aae143c464803f0d6e250c1018065128e26cc1288245128625040348a211a8502de03289470d0200fc35e80b70df215f205bc8af127e0194340894711ee26cc1ad892d0752105c464818b048e061405b8af315de08940598a0d07ee250416d8a56816f06143ea86f30351019601f80b701f2307c359893d025a24b453c87db0dae191c03288c9183a2764457412d816e03e4003803f0d6616c43238065119204b448e8195192e01a20cac6f5127904b61d48139194102de323806511c2232405b812d127d02de28785030b6206140ca893f0a1e155c0d285b700d22eac2ce80b6834b065449f8681007e1acc5f2893d0b62191c03288c90d061f5c5ad81c9123a07ac14b8040832b23843238065119204b611688f6807f00fc00188f7034a24fc09681a5127e065445788f7007e251c0d38943119206ac496835b10da03bc48e41ab834e250c2b08c32835328344a041a7807e000c0d2893f11ee06544578235051e170434287d515e626b446441a5832a22bc47b803f000627d4638892d13c610a449e4195832a2d7c49f4195807e000c47b812d031b16644a3412d8a66)) (q (ReplayFast.packedGroup 6 0x19ec48140c3849e043c0c2810b1736061421883a7120a037447f88f901be161c2ce85b3145a365c06188fd01560b5c56888f3173a23d206fc43101be03ac1d48b5901c503ae0c28431074e241444580dd11fe23e43238c0700e6048c3d18a05036a305a074cf2b07a1038e2d88669008a23e40c283a701c62e6c01f40e391ea23ec47f88c1040624142e0845111e61aec2c380df94f60b5c04340dd8b62061451c824f021d0366217812c81af1f1438580c9800a110a063c5dd0aaa3082044c6370089005e4ac809d1296022445980170cd21a944f88aeb07422484063800f0f022d6c19a40c78d4a317200bc09d1296015c49f895d08c6005a044cccb12ba276475e4017813a252c02b895d002e100c2068931124230041d48ca1113202247cd8c68802f02744a5816912b2005c27484ef001e1244006838b113a248420b83a9148a0c646588a590a2a3a2a00bc9590efe1df43c08b730f2e2d6c00b895700d21624002856e802f02744a58511013613e449088cd072e005a061ca2d0156061a03fc429030a11cc77a83ab0226318c4df811480c701b40638db91e263eec131406189723ee2029c38104d101264a7894d00d206a2023c221154a037a022cc7d006300c44b98185008e011449c804900a6155c2878429028608a42a78903030213fc3c1894680a700c44ae82c900c2014c4b2406184ea011c4ae8049062a25ac01882c91206011449c8973039e2352029c047008a3bfc0188e4f12e501260228031138e240c46a82330092254c0228047006225cc0c2805312ba143c5af854f0d7a06041488947086212d44ea4053846600c44b9828f008a011c29980530e6608ea029c3b912d501260228047006215842ab896b07722572022c045009201140298047030a15844c28953006225cc2128f5114ce240c1148033007e0a440c08211058100ce1c884250ac2143c53f8043030a26141d8841f07da2a1c019846c80a723540c280450ac226144a9803112e6257402984251f223d444768229120630640848965128e14442ca83ef096a107c0d7800a80a70114024c561082e0932022c3a9082e25ac0238929006225cc0c2804912a61af44fa895d066623540e48045141a2592024c3a9082e00c40c280490aae03a41d98b428093014c023819900920614512841700c229143db80c900f2052438c84570a5a201413540619866061427984b9097a0084540800a80a7011c0cc8c33030a289420b805309e62b44631848280a71edc52280b312d6011c0cc8049030a28941148417006225cc48182c900a60ebc0638e8b1b7234ac7dd848700c21f545798f89043223b2030cd430d0a25942db8d290b01014e01889730666113c3424049830a011c01889730a22143c4b2895d00420b2427885251c9d011e0188565008e038c21080490d7a0ea416b8a5907a6370c28985151d162912024c0470aca108412683a905ae04aa023ccdd12ba00c44b981851206011c21b8eed101e23540748229031603bc4a98291128e12d4176812c808f240c49c88bb017600c44b989c7086613f466a88ed00c625f2018c057013a00c4030807f0122011c0c280530d56012477688ed0f4202f60c2880f086e027402b82d700ce02140c680eb01120f4c6cb813c8123117c042c42d02ed01fe0238031160610841d482d714b20f4c04281f304a101ae0f48b6880c333740184053808e00c40c289ee808f1594018c09d12a6015c494803100a619fc49c83ff11aa011c2ad8060808f00c435581850cbe10c40298939013a254c49483ff008d01864ae82b91881014e01886ab00a601842db85e30bca002c2d08ba5053a1ee4003406180621aac04e8185139a330434e8fcf0b41014e355855b0bba299c02989cd198213341f4846e80a71aac514403180a601844ae803100d224a44b5809d12a623542618902806302dc218892912d601844ae809d12a6015c01f89391b421d8c51f87530efe2d1c69c82cb08be0f3c31780310a5d014e46a809d117605c40308247013a254c494840d12d6262402b803f12ba014c3d8845f127203742d6870105963ada030c8d5125202744c485570a1e254c02b803f166e24e41ff852d0596018445d8c430e9e28ec3e3890280c3155c2878185166e01ac2a78181013a254c494893907fe015c01f867f11aa25ac4c488ed103a28e41148903040614ac2c38ab900c2148c3d387ad05ba206c06a89c1017a066c64c8c27077d01ae494809d12a6015c4ec88bb081a2cdc3f0400d80d6030c3348a0100fe1e9c39f8137001a2f9435580910406061424881bb13b2035c0b7866f048e0abc1408b9915b1035e09b806b0cd2030c50089d902de091c01f846310121294254846908ce01fc39f800d17ca1aac04882030b2219c40bc82af061a0a2c26940c380fe1dfc006806b17ca1aac04886370102030c04680fa818701fc3e5806b007e18dc04087a70eda1cfc09b800d17ca1aac0488203030a202449780d901ae030c00289d9088e05bc07e824704fa101c082899315b2001c034899b02631444225410580d600fc25284a900fe1cfc09b800d17ca1aac0488203092216242c8866d031e0b0c0bc82af056a0694383830d03c606ac14281050261035e31b80d7010103662c780d701860e4c325407f80d62f9409b803f030a1244579807f02aa124c0d2817f0b6e) (ReplayFast.packedGroup 6 0x1063238035070a015c02f809d199600c4011800d002600a4005804908c614842d18b2100b6018c0878041085a159403340638406002c3238035070a332c01880130052276431b812e80b7008c00988c51146159405e4035801600a401a803100b2017c0098023008a0a3c2d88e190fa61cd43408be50192117c3eb8b5b00d2016c0ab80851141016e2c3802900b2017c011801300160a3c2d88e190fa61cd43408be5199e032201ac00b051e016c3e980290c6e00d439a87d515de004c011806300fe0c5402f806d1bbe0244082406d80fe10a45778af300160a3c01180130052276427e83e5018a3042031c00b051e016c3e98637006a1f54577806315e6002c147801311ca031445f40638026008c00589d900e20d440a289e30492284c45940358d02008c0098029030a191c0398aa3062a00d44ec800d150a007c02f83ab020e18c44df80cd0a26137202dc013004600a47838c17062a0032029c9d9116900d605781f3046d008e01183a90a2606143184023875206144df80231d1608641d480231d16105c1e98f3b030a04ca011c023082e0ea40098185148a0fdc04f8383014a01c417f4023882e0ea40098023012e0264061877280470ea40c1401380da155c0c281b50a1e33741d480350a5a0ef432f806b01522d641a48013005206dc3528f7f00a5004e59b855700c6036c53282d30b6200c402d8cdd0086143c00981850a9e01ec035819716b227543088bfb05fa01e457380cf01c2008c092826281c3038400540db89561282009c50f00fe017c005809d000600a44e48069030a10a40318cdd0aae050c12880130116153c07681810faa2bcc43c8173117d018e07c842900da018c02f84d70ef101b62c380da80c700a407c89c9013a000c005806315ae1f5c5ad806d0faa2bcc07d84fb0b4503ee00580f9013a000c01489c900d2018c56b87d716b60a3c56c8157119d018e21d80f9013a000c24884a700c61f5c5ad806d81f2272401480690a16231c56c893480c703e404e8003030a272401480690852276407686850752087452284130f6e0a04444806d13c2143c2ab81b100c503e607c803113b200a400580fb00061be403486bd0226044402f83ab020e069c3c18df7186612fc28c80cd09b9044e4a6894f1196162414787aa822303e407d80310df2000c014849715ae007c3e940fb93b203e4018805700be016c07d8cdd166e043e231802900d20034185810f0b12131c499410f8616007c3d28bce81fb228c3e388c681f703e402d802900d200c44a6894f1196080c66e89d91162253c005891f1d761e9c51f8b37001a2f2c497409b96be09443a5405b8ab61774355845308e20762014c029172603f2014c1850262043c130818516220eac5dd851f0702016c168815101f62db4014809b15cd043e4cd80fc821723740e488be8137069404d4105800a18dc22184a711bd03f60c2813081f732f46a7401f8e6a118c064401d803a007c107405380a60992077c0071229038e2df8f6c81bf139c1ee836906d503762ca85110b021d642bf8a6d03c9030e20a8cb08183143c6d68630812b143c33e852f0782127a044c51303a501360a989a6807f01344a3803f128a18d46d688e080bf00fc4a286330c6a251c0a388e0809b00fc3198944806f16fc189400b812a0224005803700e223cc453805f11ea101c47d82e5118200ec481804d11fe0c5447c84d310c205a46c48aa90ef61bec3a7803f09d2044464a845f16c10136044800b009a01c447988a700be23d4203890511f60e24060803f11f20e7c525807f03e60714295405f830a105c1d4805f012a0ecc3184095806e043a02fc089030a2894128800b011201c402f83a9082e02541ab83d280e301040c28565102610b40338251075218c40f98cb0809b002c0448041013a01344798565085a0b5c1dd8067189632941ac85ac809b00dc481809d11f2015c47b8463001623ec02685610d5630cc47a84d31b421d7c030c73501910136460800b11f6240c04e88f900ae23dc2318089114e0fd447f4037801623ec04480411182229c33485b1008a23fc47c804d11e600dc02b88f70f6223d401081390269013633480450b6207aa01bc669008a23e404488a711e610342d888ff120a002c47d8037004223d42698b3a806f19a402288f90b6223fc482800b11f60224453845f08fa222c0c8400b8aae030c01b8061001601e40c2807101ba0ea402688f9097a260c28787190292086422b83cd0a59013606184db0099037656d806080e302240308185095d00de03080890abe2c0c12886f9011200dc030c0dd1392037a005c0c30112061406e842901be08741d480610aae050c005825104322b2403840df81be23cc47f85570112229c47a8407013a2414460818501c623dc2d780eb8bea1f5a071c089030a10a433284c104a1037e2148089105a13f412840dd818601362ab804d1206301c03488ff0112010417a85570112229c47c8169118206144798123081a0e5c2fa87ad0f02154c27683a909a5013647c808910c223fc46088a7030a155c2878a5911e600ec206839708d60edc23185b7007e048c1d5804c81871be42d8810e8113276446c80dd018619642188185102615840a188ff11f6022447c819d0d4a24142e081230f46281454a803f037e35aa061c431030a030c33240dd8ba6))) (q (q (ReplayFast.packedGroup 6 0xec1dd891f080e1422023c0151616010201dc013000e2f140014019804a004c497804101a209c200ac0190006009401d892f0026001c14480411196091c40480471296018c4a78c3b1c32080c3ea87d70fb62bbc5ad86d715b2182c15782b3023e04841a3827302ba05ac78d801480c700940314047804a011c4a780638b62084c079404782860ff43a585570032000c012803b0026001c14488cb0082061430086bd085a301c48f80eb016100ee6558025119601045db891f0076006400182470026001c0298c3b167a1f5406a8082803300640c28a250aae2edc023401980820094465824701a2004c4978063111a20b44a7891f007600640c08ae10e2a265c4eb401980820094497806300de061403682db0aae0062037c0bb001501b6012892f008220b448f840701a2004c1f187670e5a275a031c025125e232c020894b0bee247c436800a80bb1a9402e4041804a22c44ec8025119601042d885a30026001c32388e300da252c03783850d4a018c1ec800b15d600a2037cca70b82302459e406d8026001c01288e304da22c421888cb008216c42d181850016155c60383a706da302469a406780a231ca020c031004a0102031c6a50a6601764f880488037006c472805d00ce256202ec601002d006e00980070036231c46f891b115a09b40338935106a080c1fa8c1b0d4a117c3a086d30ced006e02e801b00c6168c45280678b6218dc018406380ae017c6d08763136e05a403180310b621a944f880691425018e1ff8aa8803724942d8801a80bb015c02f849300ba00c42318b2100350176300805700be004c00386a500ba23143fe88ab13e201a4051892306ca23740b48403092609b460d807d0e7e1d043a18a3f15de2d6c4e0853705d6206c1a280e680bb180424983ff1b420e5c590876302f6117c5ad81690cee161c5e4404787b2011c011c0530c8e008c00b83848047233400582330026001c763805312b2080c012894b00b6329c666802280b7004c4264053804a004c00385b100621584029894b082e2b6c7e982290006002c4268637112a008a029c02500a6232c0098007082e3f4c00182890ac22b6c114800b1b261ccc5398af680a716c401884171fa6000c2b08adb0452004c003828900a6093c00587330c6e0dec7398fa680a7004c00385b10062105c7e98003051209cc2b08adb0452014c45181690e8a1ccc46740538b6215840098007082e3f4c001828915b608a4012800b0e66062c4268c830b962bda023c0290015009618a8024808b004c003800b1aee2ffc6238e94805f2bcc5d8402588520114334809d0006004c003805d004a18dc01787d1076a2d4c47382750406027400183d90026001c02282730512017c41187db0dae0abc11481431cad00be0128013000e0274001828900ba016c02985a3124a018c01d800b0b46101c04e80030852004c003802f01761de4050804680b7276404e800307b2004c00382890852061446288a3080e016c3328229001633e405d8af30ede1f5402f86c507561444444821a80b70274001855714960f9a029c9d907b2004c003804504e6027400182890016218469a873f0e762bcc5028d77062e30fc41185570a1e014c02f82bb0a55009602e805b004a017c03388c700da24d202dc0450cd21f441da804500ba18dc46f81990482027400180450026001c5a9805b11cd00964ec8013000e0274001828900ba002c430802511a224d402d806915ee2cdc64540258852004c003809d0006002c012888913c2071c4ec8861008a09cc144805d00da231c3f688a3109a016c15882af00d2233c0ae816303f616241e585fa80db10a40098007013a000c005802511122764430804504e6191c69a87950e7621344988a050aae143c59e821b00e5019e0c284291dea0b642398c630ef2004c0cc84b11d0211640ac838700dd018e2d1824711a101762148045013a000c27e8cdd02f9016e18a83a9013a000c20e81850332144402d888913c20174505821b188a002c2ab87df004201dc32c821680b7004c003809d0006011431b81851d8622fc46e80a711d200ec1018289055e1cfc39d80d5140a2b8459e81810b6e1c9c63040298052016c05b88c680b700a403188c500b61a945118c15082e0ea41e885ad01ca008202dc067013a015c02f88cb0062118c01880690026001c46788d1072e016a033c4171fa5018e01488c680b716240eb404980260614352811c8053016c014849103160274009800700c6105c0248a450f6e00c405982db00ce01a429e879315de1cb43d38d0705c23ba45c08cc680cf062c0c286ab033e023a031c013000e00341418233006216c42b1405b8052027405b800d009b07bc0184029802600a402680b7126a07bc282404d813a1aac2eb80dc805302740098185005200c402486b91c1e028a024c5b100d21a940c28417033e0ea40c585390f261cb411180b3058a18c201ac94d054a03fa014c09d005224bc01a80418b3e22c201ac417013a062c009800701a23f4c0ed40298026001c02b805f16f6007c39240239166276447240138046004c3238035070a015c04e80291262252c00b8fd30b6210c41818030805300a43238035070a1aac2b08453004602740ca83bb01ee01345e640298c8e00d41c2809d00ae017c0118013005201a46658031001a0104497801f0611) (ReplayFast.packedGroup 6 0x2374472801511d225dc20586490f6628ec6d088df0c821eec5ad810b112214446d786308073005426d897711d223943f88021008e00e445f82030092237c03280810c921eec3d987bd0f7e2d6c51a8a3b13821b5c0d081a31baa206c0c4853515c62b640e880df065a119409f83548093011c00a88e9117e00e401082d709b625dc4728c5b15c21c5c51a80d50e6a1eec3d3864900b2001427084df0885011e023801511d2136c4bb83fd0c921efc36b87bd13821ecc51d87bb146a23943f88021117e080c20a88df0102375440d89e705d210bc452816914861ffc05c87e702ca02d4276834504de045c23181cb04fd011e010801505ae136c4bb804707b201a43248035039a049c024834f1526018a034c8e911ca1eec5ad89b700b20e2c18d82db1626239c00a80550c6623b202cc8bf11d2192c57185870b6e2244288805900aa006a023c021002a23a416b88bf09b6237c03280811bfe1eec3d987bd16b628ec4e08dd505b60c6c1c58ae309ce2244156800a808b238c00a804708160112033c979004608cc017406388760ce202fc47d00bd01761d5805e80b708cc08440598c8202b202bc6a7018d014e21786b0809b0ea406140498916052a023cf350029011606c88dc80030004636404380020df2020c001044d00fe00080f080770004724403580023892019c0011c2100c6000883c805f0004469402b80022542014c0010d7d0096000896280470004480401f800225a200ec00112dd006e00086c0803300044934017800224da00ac00111d5004e00088b8801b00044ad400b91da118c47140098002057a003c0ad029d000e6d38001801a000c00d80190016002401281851f160004040816d15f233742ab820a8003006c0048019004a004c003863700620dbc02f833b0026001c136801900163e2c00680050006006c1ae80150c8e125c50e829112fa336422487d50fa61f6c0008093118e040451f872f0e6a1b5c12d8443152e1fcc0ba84e3073a064a006c01b0012006400a80250026001c02b805f0676005c66e809b0d4a00c4761800d08c6007c39e877d096634e47204017803a002400b401d801200640098533003a032c018401d8a66017400dc013000e002c011801b07b214cc014800305060ea420b8019001200540c28f8b02da016c50c826d04f21c84397808b003a30e46618e1b0faa2e1457982e305be04ea011c02300560ea420b801b003200940c289f50aae143c59483ed05f218dc01884af14ba03a402183cd091a19d430f81c08057006459b88e48037002400c8025030a1594512814d04a1002600d80090d56006406d40098036156c2d880310026001c00c8015030a000c002863706f63374144800b001208cc2188a3903ea00ac1d48033143202fc02f873508be125c221402b99ba143c2a78b5903020bb414884b5007e0a6200dc025003616c401880190c6e0dec472802b00a60032015c0190026001c129802f0fa9006e1dd8fd3082e10c400c801b002900664ec80188043015c02f4019804a005400c8021006200ac029803500ae017c231800d008d00d60108031003200ac029804480570084018803b002a0094009800700d200ac00186bd006a0104511822900160d7457b884d031622544514041804200ac00c8045006100d601580030076006401280130046256475c8abe8057006400b802100320104018801500ae017c23180250026001c005802907b202340948b210e050086020803b0032002c010804907b200a401140218026002c430803b00b2017c02080190b6201a400a802500060d7465a849715ee0cdc01a802b031600843bd88a3118a117c0074041803201c201dc01913b2010402689d910c2010400c8025002616c44f886a500060d7401d8e18809b00540128031001a011402b805f08c6011e023876d0191011e00580150026001c5798a3f03fe2dec07e4045804a003401a4041830a0ea415b40358006004c1ae8861006900ee57a8044806b3e54022402d82ce075200cc03b003200540128013000e00c466e802d123600344ec86f904e622b449a840d04861e1c36b8c1b118d00b62ab8f910df20614016805700be28944308031002a118c0058013000e09cc0028035112a228c5968830806b004c003873f0e7a2bcc39a8aaf186a110a016c0250835006600c80570006004c4ec83d9002a009400386f904ea337403480591cb200c43ed86d70e0604a41c78c828033004c4ec83d9002a0094003805f0032002c37c855719ba301c01887030252170c3bf8787147e1b5c59680fc8033276400a801908060ffc66e88aa8033006402f8015011a0f640128013000e002c05d88b50df200b401a803100770614060403584e6162423180d70ce5006602f801510361d9c3968013000e002c4308aae802b00940098007030a010406888cb0032253c01a892f0016275c579873f165a00c400a86a500ba019c034867914ea161c069891e802b0054023800b004a00644a78013000e232c02080d1006a24bc4eb8af30e7e2cb401887d5054a000c5df80b117ca120432d810c806b004c003800b004a232c00c894f0082091c323803b070a2cdc4a580350f2a09cc026403b801600944658019129e01041238b371296382466140198032014c00a804101a22d9200cc0250b6200c402080d1002624bc00680190faa)) (q (ReplayFast.packedGroup 5 0x3e31a801b004e000c2d3804511c625dc00788ef0c921ecc5028a6311b1003e01385a7001d009e00d8026803b017c4f88add0051006e518801b003a282416b8053145a03d200dc489003600ec1c2802d090a321a00dc485003a006c1d4842b01d1006e2428c87003a10ac00184851c8a000c074804300ba36bc00d87d514a21924202863511b900762428cf5090a007401d8385190e00b6012800100e6055a00ec0030c6a013a00dc01b094e2b5a00dc93311ea1a3449a400b89da1ea432540018006161c000800b155a00d2005c5870016007403a80018b0e00041c2802100360034016800b003e0074018801905ae008c58a8037085e021a01bc02b002619f422f8521005e005c08d804d05020a0c07781391922099a018c01b001a00b4012801f00621e9c57785b900462bf40174031804a003400f85b900560724017402d803600340008385004200ac2c38b3f003a118c01b8017008200ac00280c90eda28fc6d0801901b2004c0188169005900de0008385167e161c32083a9006a26fc044822e805b110c65484e88037161c6168001070a002c00e8587012900060128001005a003400d87d515e61a0401d8023003a051c02189ad005d00b6000801d0d0219ec6118028804f00a433d40018016161c000401b8de60a3c01140018d0230b4017800d0002008c01d80671375003e02f867c801700942c4801e801301ac15f4007800e238c5188034800f00e41ed8015000e161c01a85a711d2373c45f40078072001c474800909220aac01a4009800e23a40048021001601843be400b800e23a400480150816139c1c580350072001c02b88e88013136c010845f1586002a003c00711ce00542058977007214cc3f88021072e19243dd87bd14a22d6c3a989c1001e309c34c89b102c205a400d858d0012070c02585bd0dba1d240e4803d059d006e14d85bd1575003e00a840b0c921ef44e087bb0ea62d6c1cb87f109321254249801b1406373c0ef80e30db60c3c4f58027001e00b401e8327069a0c4416682ee804f1184023401b892a126400a840b0c921ef44e087bb16b618cc47683970fe2002466784ee801316342c581670206070c01b4007800e2ba40138038800f136c0048007003600544bb88e90072145c3f88049168a237a024c40b0c921ef44e0821508be0e5c4d88021184e1ecc51d87bb16b637545558140800f005420584db12ee002447486490f7a27043d98a3b0f762d6c01c85e70a2e18fc3f8802100a2185446f8081000e32646ea8c270b0e0502016c40b072e00b4501403980722cfc01a4039806a00e451888e2808f11941af402d805a13ba01cc0210072) (q (ReplayFast.packedGroup 3 0xb5c02a8cdd001a007c0008025005e30bc3d38aef1c66008a002c00f000a14445a280070036003c59f801f000a00240068019004200ac00b801108be321a004c59d001100160078007004a000400c801b167e007c015800b001a16e455d87a50f2e00145e1400b801e025400780070002006c0158b3f003e00641cb8003145a127c1d48017008200cc017864b00161e9c0ad8169147e004c0558021103602cc01f400f8036003c4f88029000e0e140158c23001a0074011805b005d003e0038385004a006c33d80291846001c0068003002a00bc60c802280132cdc28885e70b0204646778008800f000c0078635000d) (ReplayFast.packedGroup 0 0x3006a001c0078b3f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1287 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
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
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3919,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u32 Z1178 32),Z2229,Z2859⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3996,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1534,Z2365,Z3211⟩,⟨⟨Z596,(R Z4074 u91 91),Z596,Z596⟩,Z1796,Z2477,Z3436⟩,⟨Z898,(R u71 Z2000 71),(R Z2748 u125 125),Z3761⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3937,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z1345 u25 25) u59 59),Z2257,Z2907⟩,⟨⟨Z421,Z4014,Z421,Z421⟩,(R (R Z1582 u91 91) u96 96),Z2390,(R Z3261 u125 125)⟩,⟨⟨(R u6 Z648 6),Z4107,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1850,(R u114 Z2568 114),Z3564⟩,⟨(R Z976 u52 52),Z2060,(R u114 Z2786 114),Z3823⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3956,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u32 Z1387 32),Z2291,(R u121 Z3037 121)⟩,⟨⟨Z495,(R (R Z4033 u84 84) u91 91),Z495,Z495⟩,(R u65 Z1679 65),Z2418,(R Z3316 u96 96)⟩,⟨⟨(R u7 Z704 7),Z4135,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u6 Z1914 6),Z2623,Z3617⟩,⟨(R Z1053 u69 69),(R u106 Z2148 106),Z2811,Z3866⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3976,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1468,Z2331,(R Z3100 u122 122)⟩,⟨⟨Z552,Z4054,Z552,Z552⟩,Z1751,Z2446,Z3372⟩,⟨⟨(R u32 Z749 32),Z4158,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u70 Z1951 70),(R u114 Z2684 114),Z3719⟩,⟨(R u7 Z1127 7),(R (R Z2193 u41 41) u59 59),Z2839,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1269,Z2233,(R Z2883 u64 64)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4000,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u32 Z1538 32),Z2371,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z612,Z4080,Z612,Z612⟩,Z1817,Z2485,Z3462⟩,⟨Z905,Z2005,Z2755,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3942,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1375,(R u106 Z2261 106),Z2911⟩,⟨⟨(R u106 Z457 106),Z4018,(R u106 Z457 106),(R u106 Z457 106)⟩,(R u32 Z1588 32),Z2395,Z3293⟩,⟨⟨(R u70 Z668 70),Z4111,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1866,(R (R u114 Z2588 114) u122 122),Z3577⟩,⟨Z1019,(R u121 (R u106 Z2093 106) 121),(R u114 Z2791 114),Z3829⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3962,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u32 Z1393 32),(R (R Z2302 u41 41) u61 61),(R (R (R Z3077 u52 52) u59 59) u64 64)⟩,⟨⟨(R Z521 u91 91),(R Z4039 u84 84),(R Z521 u91 91),(R Z521 u91 91)⟩,Z1687,Z2424,Z3320⟩,⟨⟨(R u71 Z717 71),Z4139,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u6 Z1923 6),Z2641,Z3641⟩,⟨(R u6 Z1069 6),(R u106 Z2156 106),Z2815,Z3875⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3980,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2339,Z3158⟩,⟨⟨Z565,Z4059,Z565,Z565⟩,Z1760,(R Z2458 u64 64),Z3378⟩,⟨⟨(R u32 Z758 32),Z4162,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u7 Z1965 7),(R Z2698 u84 84),Z3733⟩,⟨(R u71 Z1148 71),Z2201,Z2844,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3929,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1316 u82 82) u89 89) u94 94),Z2243,Z2887⟩,⟨⟨Z368,Z4006,Z368,Z368⟩,(R u32 Z1543 32),Z2382,Z3246⟩,⟨⟨Z619,Z4085,Z619,Z619⟩,(R Z1824 u52 52),(R u121 (R u114 Z2519 114) 121),Z3500⟩,⟨Z916,Z2022,Z2768,Z3791⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3946 u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1379,(R u106 Z2265 106),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩,⟨⟨Z468,Z4024,Z468,Z468⟩,(R (R u32 Z1610 32) u64 64),Z2409,Z3301⟩,⟨⟨(R Z682 u94 94),Z4126,(R Z682 u94 94),(R Z682 u94 94)⟩,Z1886,(R (R u114 (R Z2593 u82 82) 114) u122 122),Z3593⟩,⟨Z1035,(R u121 Z2102 121),(R u114 Z2796 114),Z3854⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3968,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R (R Z1422 u84 84) u91 91) u96 96),Z2311,Z3086⟩,⟨⟨Z527,(R Z4044 u84 84),Z527,Z527⟩,(R u106 Z1721 106),Z2430,Z3333⟩,⟨⟨(R u71 Z726 71),Z4144,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u70 Z1938 70),Z2645,Z3654⟩,⟨(R u6 Z1076 6),(R (R u106 Z2166 106) u122 122),Z2821,Z3881⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3984,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u32 Z1484 32),(R Z2354 u42 42),Z3178⟩,⟨⟨Z574,(R Z4063 u91 91),Z574,Z574⟩,Z1774,Z2462,Z3385⟩,⟨⟨(R Z790 u96 96),Z4166,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u7 Z1976 7),(R (R Z2722 u49 49) u61 61),Z3741⟩,⟨(R u71 Z1155 71),Z2217,Z2849,Z3907⟩⟩⟩,⟨⟨⟨⟨Z35,Z3933,Z35,Z35⟩,(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),(R u106 Z2253 106),Z2896⟩,⟨⟨(R u65 Z405 65),Z4010,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1553,Z2386,Z3256⟩,⟨⟨(R Z628 u69 69),Z4089,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1846,(R u121 Z2528 121),Z3510⟩,⟨(R (R Z949 u84 84) u91 91),Z2045,Z2782,Z3805⟩⟩,⟨⟨⟨Z141,(R Z3950 u91 91),Z141,Z141⟩,Z1383,Z2274,(R u121 Z3026 121)⟩,⟨⟨Z481,Z4029,Z481,Z481⟩,(R u1 Z1653 1),Z2413,(R Z3312 u96 96)⟩,⟨⟨(R u7 Z695 7),Z4130,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1900 u69 69),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3613⟩,⟨Z1043,(R u121 Z2109 121),Z2807,Z3861⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3972,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1430,(R Z2326 u125 125),Z3096⟩,⟨⟨Z544,(R Z4048 u91 91),Z544,Z544⟩,(R u114 (R u106 Z1736 106) 114),Z2434,Z3341⟩,⟨⟨(R u71 Z732 71),Z4154,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u70 Z1946 70),(R u114 Z2676 114),Z3670⟩,⟨(R u70 Z1099 70),Z2170,Z2835,Z3885⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3988,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u32 Z1494 32),Z2359,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨⟨Z578,(R Z4069 u91 91),Z578,Z578⟩,Z1786,Z2469,Z3427⟩,⟨(R (R Z840 u82 82) u89 89),(R u71 Z1993 71),Z2738,Z3757⟩,⟨Z1170,Z2221,Z2855,Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3920,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u32 Z1181 32),Z2230,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3997,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1535 32),(R u106 Z2366 106),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z599,(R Z4075 u91 91),Z599,Z599⟩,Z1797,Z2482,Z3437⟩,⟨Z900,(R u71 Z2002 71),(R Z2751 u125 125),Z3762⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3938,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z1346 u25 25) u59 59),Z2258,Z2908⟩,⟨⟨Z433,(R Z4015 u84 84),Z433,Z433⟩,(R (R Z1583 u91 91) u96 96),Z2392,(R Z3263 u125 125)⟩,⟨⟨(R u6 Z650 6),Z4108,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1851,(R u114 Z2570 114),Z3572⟩,⟨(R Z977 u52 52),Z2061,Z2787,Z3826⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3959,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u32 Z1388 32),(R (R Z2297 u41 41) u61 61),(R u121 Z3039 121)⟩,⟨⟨Z504,(R Z4034 u84 84),Z504,Z504⟩,(R u65 Z1681 65),Z2420,Z3317⟩,⟨⟨(R u7 Z706 7),Z4136,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u6 Z1915 6),Z2625,Z3618⟩,⟨(R Z1054 u69 69),(R u106 Z2150 106),Z2812,Z3868⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3977,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R Z1475 u89 89) u94 94),Z2332,(R Z3101 u122 122)⟩,⟨⟨Z553,Z4055,Z553,Z553⟩,Z1752,Z2448,Z3373⟩,⟨⟨(R u32 Z751 32),Z4159,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1952,(R u114 Z2685 114),Z3721⟩,⟨(R u7 Z1130 7),(R (R Z2194 u41 41) u59 59),Z2840,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3924,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1286,Z2240,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4003,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u32 Z1539 32),(R u106 Z2372 106),Z3242⟩,⟨⟨Z613,Z4081,Z613,Z613⟩,(R Z1820 u52 52),Z2486,Z3463⟩,⟨Z907,Z2011,Z2756,Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3943,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u32 Z1376 32),(R u106 Z2262 106),(R u121 Z2936 121)⟩,⟨⟨(R u106 Z460 106),Z4020,(R u106 Z460 106),(R u106 Z460 106)⟩,(R u32 Z1593 32),Z2398,Z3295⟩,⟨⟨(R u70 Z670 70),Z4112,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1869,(R (R u114 (R Z2589 u82 82) 114) u122 122),Z3578⟩,⟨Z1022,(R u121 (R u106 Z2096 106) 121),(R u114 Z2792 114),Z3830⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3963,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u32 Z1394 32),Z2304,Z3083⟩,⟨⟨(R Z524 u91 91),(R Z4040 u84 84),(R Z524 u91 91),(R Z524 u91 91)⟩,Z1693,Z2425,Z3321⟩,⟨⟨(R u71 Z720 71),Z4141,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u6 Z1925 6),Z2642,Z3645⟩,⟨(R u6 Z1071 6),(R u106 Z2158 106),Z2817,Z3876⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3981 u84 84),(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R Z1480 u89 89) u125 125),Z2343,(R u58 Z3175 58)⟩,⟨⟨Z567,Z4060,Z567,Z567⟩,Z1763,(R Z2459 u64 64),Z3380⟩,⟨⟨Z778,Z4163,Z778,Z778⟩,(R u7 Z1967 7),Z2700,Z3735⟩,⟨(R u71 Z1150 71),Z2206,Z2845,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R u106 Z2250 106),Z2889⟩,⟨⟨(R u1 Z379 1),Z4007,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1544 32),Z2383,Z3247⟩,⟨⟨Z622,Z4086,Z622,Z622⟩,(R Z1825 u52 52),(R u121 (R u114 Z2522 114) 121),Z3505⟩,⟨Z921,Z2023,(R Z2778 u50 50),Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3947,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u32 Z1380 32),Z2266,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z474,Z4026,Z474,Z474⟩,(R (R u32 Z1612 32) u64 64),Z2410,Z3302⟩,⟨⟨(R u7 Z688 7),Z4127,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1889,Z2594,Z3595⟩,⟨Z1037,(R u121 Z2104 121),(R u114 Z2797 114),Z3858⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3969,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R (R Z1423 u84 84) u91 91) u96 96),Z2317,Z3087⟩,⟨⟨Z532,(R Z4045 u84 84),Z532,Z532⟩,(R u114 (R u106 Z1727 106) 114),Z2431,Z3335⟩,⟨⟨(R u71 Z727 71),Z4145,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u70 Z1940 70),Z2646,Z3656⟩,⟨(R u6 Z1077 6),(R (R u106 Z2167 106) u122 122),Z2823,Z3882⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3985 u91 91),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u32 Z1485 32),(R u106 Z2356 106),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z575,(R Z4065 u91 91),Z575,Z575⟩,Z1777,Z2464,Z3386⟩,⟨⟨Z792,Z4167,Z792,Z792⟩,(R u7 Z1978 7),Z2729,Z3742⟩,⟨(R u71 Z1156 71),Z2218,Z2850,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3934,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1330,Z2254,Z2897⟩,⟨⟨(R u65 Z409 65),Z4011,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1575,Z2387,(R Z3258 u125 125)⟩,⟨⟨Z633,Z4103,Z633,Z633⟩,Z1847,(R u121 Z2529 121),Z3512⟩,⟨(R Z973 u52 52),Z2051,Z2783,Z3806⟩⟩,⟨⟨⟨Z161,Z3951,Z161,Z161⟩,Z1384,Z2276,(R u121 Z3027 121)⟩,⟨⟨Z484,Z4030,Z484,Z484⟩,(R u65 Z1670 65),Z2414,(R Z3313 u96 96)⟩,⟨⟨(R u7 Z697 7),Z4131,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1901 u69 69),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3614⟩,⟨Z1045,(R u106 Z2144 106),Z2808,Z3862⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3973,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R Z1450 u25 25) u61 61),(R Z2327 u125 125),Z3097⟩,⟨⟨Z548,Z4049,Z548,Z548⟩,Z1746,Z2435,Z3351⟩,⟨⟨Z739,Z4155,Z739,Z739⟩,(R u70 Z1947 70),Z2678,Z3677⟩,⟨(R (R Z1105 u82 82) u94 94),Z2179,Z2836,Z3886⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3991,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u32 Z1496 32),(R u106 Z2360 106),(R (R (R Z3207 u94 94) u122 122) u125 125)⟩,⟨⟨Z579,(R Z4071 u91 91),Z579,Z579⟩,Z1789,Z2473,Z3432⟩,⟨Z847,(R u71 Z1994 71),Z2739,Z3758⟩,⟨(R u32 Z1172 32),Z2222,Z2856,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3921,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1193,Z2231,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3998,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1536 32),(R u106 Z2367 106),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z601 u5 5),(R Z4076 u91 91),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1798,Z2483,Z3439⟩,⟨Z902,(R u71 Z2003 71),(R Z2752 u125 125),Z3763⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3940,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1347 u59 59),Z2259,Z2909⟩,⟨⟨(R u106 Z451 106),Z4016,(R u106 Z451 106),(R u106 Z451 106)⟩,(R Z1584 u96 96),Z2393,Z3291⟩,⟨⟨(R u70 Z661 70),Z4109,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1852,(R u114 Z2573 114),Z3574⟩,⟨Z1004,Z2062,Z2788,Z3827⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3960,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1389,(R (R Z2299 u41 41) u61 61),(R Z3050 u91 91)⟩,⟨⟨Z507,(R Z4036 u84 84),Z507,Z507⟩,(R u65 Z1682 65),Z2421,Z3318⟩,⟨⟨Z709,Z4137,Z709,Z709⟩,(R u6 Z1920 6),Z2626,Z3619⟩,⟨(R Z1056 u69 69),(R u106 Z2152 106),Z2813,Z3873⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3978,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2333,(R Z3102 u122 122)⟩,⟨⟨Z556,Z4057,Z556,Z556⟩,Z1754,Z2450,Z3375⟩,⟨⟨Z752,Z4160,Z752,Z752⟩,Z1958,(R u114 Z2687 114),Z3722⟩,⟨(R u71 Z1139 71),(R Z2195 u59 59),Z2841,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u58 Z1287 58),Z2241,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4004,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u32 Z1540 32),(R u106 Z2374 106),Z3243⟩,⟨⟨Z616,Z4082,Z616,Z616⟩,(R Z1822 u52 52),Z2487,Z3489⟩,⟨Z911,Z2016,Z2757,Z3787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3944,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1377,(R u106 Z2263 106),(R u121 Z2937 121)⟩,⟨⟨(R u106 Z463 106),Z4022,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u32 Z1595 32),Z2399,Z3296⟩,⟨⟨(R u70 Z674 70),Z4123,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1875 u5 5),(R (R u114 (R Z2591 u82 82) 114) u122 122),Z3579⟩,⟨Z1032,(R u121 (R u106 Z2098 106) 121),Z2793,Z3831⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3964,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1395,Z2306,Z3084⟩,⟨⟨(R Z525 u91 91),(R Z4042 u84 84),(R Z525 u91 91),(R Z525 u91 91)⟩,Z1694,Z2427,Z3322⟩,⟨⟨(R u71 Z721 71),Z4142,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1926,Z2643,Z3651⟩,⟨(R u6 Z1073 6),(R u106 Z2161 106),Z2819,Z3877⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3982 u84 84),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u32 Z1482 32),Z2345,(R u58 Z3176 58)⟩,⟨⟨Z569,Z4061,Z569,Z569⟩,Z1768,(R Z2460 u64 64),Z3382⟩,⟨⟨(R Z786 u96 96),Z4164,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u7 Z1971 7),Z2703,Z3737⟩,⟨(R u71 Z1152 71),Z2214,Z2846,(R Z3905 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3931,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1318 u89 89) u94 94) u122 122),(R u106 Z2251 106),Z2890⟩,⟨⟨(R u65 Z396 65),Z4008,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1547,Z2384,Z3254⟩,⟨⟨Z625,Z4087,Z625,Z625⟩,Z1833,(R u121 (R u114 Z2523 114) 121),Z3508⟩,⟨Z937,Z2025,(R u114 Z2780 114),Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3948,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u32 Z1381 32),Z2268,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z478,Z4027,Z478,Z478⟩,(R (R u32 Z1613 32) u64 64),Z2411,Z3304⟩,⟨⟨(R u7 Z691 7),Z4128,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1892,Z2613,Z3596⟩,⟨Z1039,(R u121 Z2106 121),Z2803,Z3859⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3970,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R (R Z1426 u84 84) u91 91) u96 96),(R Z2323 u125 125),Z3088⟩,⟨⟨Z534,(R Z4046 u84 84),Z534,Z534⟩,(R u106 Z1730 106),Z2432,Z3337⟩,⟨⟨(R u71 Z729 71),Z4146,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u70 Z1941 70),(R u114 Z2674 114),Z3658⟩,⟨(R u70 Z1086 70),(R (R u106 Z2168 106) u122 122),Z2833,Z3883⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3986 u91 91),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u32 Z1492 32),Z2357,Z3198⟩,⟨⟨Z576,(R Z4067 u91 91),Z576,Z576⟩,Z1778,Z2465,Z3388⟩,⟨(R u1 Z804 1),(R u71 Z1988 71),Z2730,Z3746⟩,⟨Z1158,Z2219,Z2853,(R Z3909 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3935,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1339,Z2255,Z2903⟩,⟨⟨(R u65 Z412 65),Z4012,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1576,Z2388,(R Z3259 u125 125)⟩,⟨⟨(R u6 Z635 6),Z4104,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1848,(R u121 Z2531 121),Z3514⟩,⟨(R Z974 u52 52),Z2054,(R u114 Z2784 114),Z3816⟩⟩,⟨⟨⟨Z162,Z3952,Z162,Z162⟩,Z1385,Z2278,(R u121 Z3028 121)⟩,⟨⟨Z490,Z4031,Z490,Z490⟩,(R u65 Z1673 65),Z2415,(R Z3314 u96 96)⟩,⟨⟨(R u7 Z700 7),Z4132,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1902 u69 69),(R (R Z2619 u52 52) u59 59),Z3615⟩,⟨Z1048,(R u106 Z2145 106),Z2809,Z3863⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3974,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1451 u25 25) u61 61),(R Z2328 u125 125),Z3098⟩,⟨⟨Z550,Z4051,Z550,Z550⟩,Z1748,Z2439,Z3352⟩,⟨⟨(R u32 Z745 32),Z4156,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u70 Z1949 70),Z2679,Z3716⟩,⟨(R u7 Z1116 7),(R (R Z2191 u41 41) u59 59),Z2837,Z3895⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3992,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u32 Z1497 32),(R u106 Z2361 106),(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z580,(R Z4072 u91 91),Z580,Z580⟩,Z1794,Z2475,Z3433⟩,⟨Z856,(R u71 Z1997 71),Z2745,Z3759⟩,⟨(R u32 Z1174 32),Z2223,Z2857,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3922,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1210 u84 84) u96 96),Z2232,(R Z2882 u52 52)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3999,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1537 32),(R u106 Z2368 106),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z610,Z4078,Z610,Z610⟩,Z1799,Z2484,Z3446⟩,⟨Z903,(R u71 Z2004 71),Z2753,Z3764⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3941,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1348 u25 25) u59 59),(R u106 Z2260 106),Z2910⟩,⟨⟨(R u106 Z454 106),(R Z4017 u91 91),(R u106 Z454 106),(R u106 Z454 106)⟩,(R (R Z1585 u91 91) u96 96),Z2394,Z3292⟩,⟨⟨(R u70 Z664 70),Z4110,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1860,(R u114 Z2579 114),Z3575⟩,⟨Z1013,Z2063,(R u114 Z2790 114),Z3828⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3961,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u32 Z1392 32),(R (R Z2301 u41 41) u61 61),Z3052⟩,⟨⟨Z513,(R Z4038 u84 84),Z513,Z513⟩,(R u65 Z1685 65),Z2422,Z3319⟩,⟨⟨(R u71 Z714 71),Z4138,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u6 Z1921 6),Z2627,Z3620⟩,⟨Z1057,(R u106 Z2154 106),Z2814,Z3874⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3979,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2337,(R Z3104 u122 122)⟩,⟨⟨Z559,Z4058,Z559,Z559⟩,Z1757,(R Z2456 u64 64),Z3376⟩,⟨⟨(R u32 Z755 32),Z4161,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u7 Z1962 7),Z2690,Z3724⟩,⟨(R u71 Z1144 71),(R (R Z2196 u41 41) u59 59),Z2843,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3928,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1290 u25 25),Z2242,Z2886⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4005,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u32 Z1541 32),Z2379,Z3244⟩,⟨⟨Z618,Z4084,Z618,Z618⟩,(R Z1823 u52 52),(R u121 (R u114 Z2516 114) 121),Z3495⟩,⟨Z913,Z2019,Z2767,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3945 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1378,(R u106 Z2264 106),(R u121 Z2942 121)⟩,⟨⟨(R u106 Z466 106),Z4023,(R u106 Z466 106),(R u106 Z466 106)⟩,(R (R u32 Z1609 32) u64 64),Z2404,Z3298⟩,⟨⟨(R u70 Z677 70),Z4124,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1883,(R (R u114 (R Z2592 u82 82) 114) u122 122),Z3591⟩,⟨Z1034,(R u121 (R u106 Z2100 106) 121),Z2794,Z3832⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3967,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1417,Z2309,Z3085⟩,⟨⟨(R Z526 u91 91),(R Z4043 u84 84),(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1718 u42 42) u50 50),Z2429,Z3328⟩,⟨⟨(R u71 Z723 71),Z4143,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u70 Z1935 70),Z2644,Z3652⟩,⟨(R u6 Z1074 6),(R (R u106 Z2164 106) u122 122),Z2820,Z3880⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3983,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u32 Z1483 32),(R Z2351 u42 42),(R u58 Z3177 58)⟩,⟨⟨Z570,Z4062,Z570,Z570⟩,Z1772,(R Z2461 u64 64),Z3384⟩,⟨⟨(R Z789 u96 96),Z4165,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u7 Z1973 7),(R (R Z2721 u49 49) u61 61),Z3739⟩,⟨(R u71 Z1153 71),Z2215,Z2847,(R Z3906 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3932,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R (R (R Z1319 u82 82) u89 89) u122 122),(R u106 Z2252 106),Z2892⟩,⟨⟨(R u65 Z399 65),Z4009,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1552,Z2385,Z3255⟩,⟨⟨(R Z627 u69 69),Z4088,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1842,(R u121 Z2525 121),Z3509⟩,⟨(R (R Z945 u84 84) u91 91),Z2028,Z2781,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3949 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u32 Z1382 32),Z2269,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z480,Z4028,Z480,Z480⟩,(R u1 Z1644 1),Z2412,Z3307⟩,⟨⟨(R u7 Z694 7),Z4129,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1895,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3602⟩,⟨Z1041,(R u121 Z2107 121),Z2806,Z3860⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3971,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1428,(R Z2325 u125 125),Z3095⟩,⟨⟨Z537,(R Z4047 u84 84),Z537,Z537⟩,(R u114 (R u106 Z1733 106) 114),Z2433,Z3339⟩,⟨⟨(R u71 Z730 71),Z4153,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u70 Z1944 70),(R u114 Z2675 114),Z3660⟩,⟨(R u70 Z1093 70),(R (R u106 Z2169 106) u122 122),Z2834,Z3884⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3987,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1493 32),Z2358,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z577,(R Z4068 u91 91),Z577,Z577⟩,Z1780,Z2467,Z3390⟩,⟨(R u65 Z830 65),(R u71 Z1991 71),Z2736,Z3756⟩,⟨Z1163,Z2220,Z2854,(R Z3910 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3936,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R (R Z1344 u25 25) u59 59),Z2256,Z2906⟩,⟨⟨(R Z417 u89 89),Z4013,(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R Z1581 u91 91) u96 96),Z2389,(R Z3260 u125 125)⟩,⟨⟨(R u6 Z647 6),Z4105,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1849,(R u121 Z2532 121),Z3515⟩,⟨(R Z975 u52 52),Z2059,(R u114 Z2785 114),Z3817⟩⟩,⟨⟨⟨Z163,Z3955,Z163,Z163⟩,(R u32 Z1386 32),Z2285,(R u121 Z3036 121)⟩,⟨⟨Z493,(R Z4032 u84 84),Z493,Z493⟩,(R u65 Z1676 65),Z2416,(R Z3315 u96 96)⟩,⟨⟨(R u7 Z703 7),Z4134,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u6 Z1909 6),(R (R Z2620 u49 49) u59 59),Z3616⟩,⟨(R Z1051 u69 69),(R u106 Z2147 106),Z2810,Z3864⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3975,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1453 u25 25) u61 61),Z2329,(R Z3099 u122 122)⟩,⟨⟨Z551,Z4053,Z551,Z551⟩,Z1749,Z2440,Z3353⟩,⟨⟨Z746,Z4157,Z746,Z746⟩,(R u70 Z1950 70),Z2681,Z3718⟩,⟨(R u7 Z1120 7),(R Z2192 u41 41),Z2838,Z3896⟩⟩,⟨⟨⟨Z315,Z3995,Z315,Z315⟩,Z1506,(R u106 Z2362 106),(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z590,(R Z4073 u91 91),Z590,Z590⟩,Z1795,Z2476,Z3434⟩,⟨(R Z870 u50 50),(R u71 Z1999 71),(R Z2747 u125 125),Z3760⟩,⟨Z1176,Z2228,Z2858,Z3916⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
