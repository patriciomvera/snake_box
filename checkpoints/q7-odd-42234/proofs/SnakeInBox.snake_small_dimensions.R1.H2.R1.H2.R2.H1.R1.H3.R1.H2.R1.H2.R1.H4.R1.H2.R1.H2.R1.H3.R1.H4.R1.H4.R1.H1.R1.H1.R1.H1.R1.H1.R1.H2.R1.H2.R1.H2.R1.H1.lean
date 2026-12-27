import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 68727060930637) (lf 286739) (lf 286739)) (node (lf 127005875314855) (lf 1376296) (lf 127005875314855) (lf 127005875314855)) (lf 106115557138589) (lf 119311441649815)) (node (node (lf 47832447049751) (lf 132507192074417) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288703013) (lf 131954818023496) (lf 3288703013) (lf 3288703013)) (lf 9445602264933595545760) (lf 12839492374438441861148)) (node (node (lf 120409073901723) (lf 1157563659344150720) (lf 120409073901723) (lf 120409073901723)) (lf 3691421747) (lf 114912455614661) (lf 8302034753247350751392)) (node (node (lf 106113677893785) (lf 3195197) (lf 106113677893785) (lf 106113677893785)) (lf 106115288719529) (lf 8707854109071898132676) (lf 66527500738633))) (node (node (node (lf 13423149193) (lf 132507057823949) (lf 13423149193) (lf 13423149193)) (node (lf 3837174991453258285064) (lf 123157382692916) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 4362592287) (lf 66526963769369)) (node (node (lf 963870386419859607) (lf 9445818463007429755056) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8707709976289488486564) (lf 128657222615126) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1613893) (lf 6510338139)) (node (node (lf 10805813403) (lf 3195149) (lf 10805813403) (lf 10805813403)) (lf 103915996881045) (lf 8560262142083443769540) (lf 59930162520101)) (node (node (lf 6644097059) (lf 3162443) (lf 6644097059) (lf 6644097059)) (lf 9150449853405433594024) (lf 14966972619) (lf 136904835915945))) (node (node (node (lf 1204243) (lf 7449960551) (lf 1204243) (lf 1204243)) (node (lf 128105521225897) (lf 128655075131446) (lf 128105521225897) (lf 128105521225897)) (lf 864796144299262110) (lf 1117015867454455960)) (node (node (lf 119307817394327) (lf 16712016089) (lf 119307817394327) (lf 119307817394327)) (node (lf 11745452199) (lf 136354743648356) (lf 11745452199) (lf 11745452199)) (lf 56629748359235) (lf 123710025162911)) (node (node (lf 2080595991) (lf 3227927) (lf 2080595991) (lf 2080595991)) (lf 105015642742935) (lf 120410282221763) (lf 61029942616103)) (node (node (lf 10773348923201055662114) (lf 3195235) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 104466222637210) (lf 12396716473473078771788) (lf 9150666052579047833768))) (node (node (node (lf 1243022086335799314) (lf 1080995317913600174) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 102815948431523) (lf 1572928) (lf 102815948431523) (lf 102815948431523)) (lf 106115691389105) (lf 122610245001371)) (node (node (lf 1269787) (lf 7449862207) (lf 1269787) (lf 1269787)) (lf 11216124826914795126824) (lf 127007486173379) (lf 436900847076114464)) (node (node (lf 8191210140627843104918) (lf 3309863) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 66524279136281) (lf 6241787981) (lf 1071984270166769830)) (node (node (lf 30239321546787) (lf 109961363914776) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311925) (lf 5839151171) (lf 130857723322570)))) (node (node (node (node (lf 1335443) (lf 110016382146554406048989228) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 125355600674856) (lf 127005875364007) (lf 127005875364007)) (lf 7084401006900703232156) (lf 118761685827734)) (node (node (lf 87421443301523) (lf 132507057856721) (lf 87421443301523) (lf 87421443301523)) (node (lf 7315234853) (lf 1785946) (lf 7315234853) (lf 7315234853)) (lf 1597507) (lf 123709890977997)) (node (node (lf 981886983952629915) (lf 3187075) (lf 981886983952629915) (lf 981886983952629915)) (lf 3959873587) (lf 128107132035271) (lf 9445746396616225063072)) (node (node (lf 864779649745649816) (lf 3277119) (lf 864779649745649816) (lf 864779649745649816)) (lf 136901614297257) (lf 6376005711) (lf 66528037642281))) (node (node (node (lf 147339658756124) (lf 9298240007368016167116) (lf 147339658756124) (lf 147339658756124)) (node (lf 101716168335525) (lf 131953475846196) (lf 101716168335525) (lf 101716168335525)) (lf 4228309039) (lf 123709622509721)) (node (node (lf 18143619768329) (lf 6577340466) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228259887) (lf 123159932829786) (lf 4228259887) (lf 4228259887)) (lf 1459208065542299714) (lf 6510338079)) (node (node (lf 10805813397) (lf 3326221) (lf 10805813397) (lf 10805813397)) (lf 1499191) (lf 8560262142083443769480) (lf 468429893160960036)) (node (node (lf 11476967587) (lf 3211601) (lf 11476967587) (lf 11476967587)) (lf 9150449853405299277976) (lf 16040845519) (lf 132506789388457))) (node (node (node (lf 5570207763) (lf 7449927759) (lf 5570207763) (lf 5570207763)) (node (lf 8560081976655523119240) (lf 105565599039546) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738356260897) (lf 51133398278219)) (node (node (lf 119307817394325) (lf 1153058409375531192) (lf 119307817394325) (lf 119307817394325)) (node (lf 16040452263) (lf 136354877866086) (lf 16040452263) (lf 16040452263)) (lf 56630687883331) (lf 1008928926708973726)) (node (node (lf 6375596055) (lf 3244315) (lf 6375596055) (lf 6375596055)) (lf 855785096552431766) (lf 129206509461699) (lf 495453140528414758)) (node (node (lf 99517413499043) (lf 3342701) (lf 99517413499043) (lf 99517413499043)) (lf 1548349) (lf 123709085573321) (lf 61030211084331))) (node (node (node (lf 99516339658901) (lf 62129856946281) (lf 99516339658901) (lf 99516339658901)) (node (lf 129204361715875) (lf 125357211287616) (lf 129204361715875) (lf 129204361715875)) (lf 141300197744817) (lf 999920078253801626)) (node (node (lf 50031738740763) (lf 7382745150) (lf 50031738740763) (lf 50031738740763)) (lf 106114751783085) (lf 1035941177416278210) (lf 123710025212065)) (node (node (lf 53330676293663) (lf 3260715) (lf 53330676293663) (lf 53330676293663)) (lf 31339638497305) (lf 7315628109) (lf 66527500755045)) (node (node (lf 56628540153895) (lf 123155503644696) (lf 56628540153895) (lf 56628540153895)) (lf 68723570810909) (lf 12470404365078690807826) (lf 130857655943338)))) (node (node (node (node (lf 1122313) (lf 132507057873101) (lf 1122313) (lf 1122313)) (node (lf 1035927981531660455) (lf 136350717116456) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 9298023808193998979228) (lf 53332287348809)) (node (node (lf 118208171548823) (lf 141303419314385) (lf 118208171548823) (lf 118208171548823)) (node (lf 12684992683) (lf 1917034) (lf 12684992683) (lf 12684992683)) (lf 5033746499) (lf 139103053766813)) (node (node (lf 4093878299) (lf 3260675) (lf 4093878299) (lf 4093878299)) (lf 1482805) (lf 128106595147913) (lf 6778806307)) (node (node (lf 1008911880453062808) (lf 3195205) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 136902151184565) (lf 6375989319) (lf 132506789404901))) (node (node (node (lf 13691617436) (lf 9298240007367613317292) (lf 13691617436) (lf 13691617436)) (node (lf 97318121824393) (lf 105565330604086) (lf 97318121824393) (lf 97318121824393)) (lf 106115691405487) (lf 136904298930377)) (node (node (lf 3246879176145877778440) (lf 2072805) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 7449468971) (lf 126458870415456) (lf 7449468971) (lf 7449468971)) (lf 125907840311491) (lf 6376087583)) (node (node (lf 14832345237) (lf 3260687) (lf 14832345237) (lf 14832345237)) (lf 30239992635415) (lf 58829979607107) (lf 15638241477)) (node (node (lf 29139809902627) (lf 3178845) (lf 29139809902627) (lf 29139809902627)) (lf 279256166205636650) (lf 62127843434569) (lf 136905372803273))) (node (node (node (lf 10134659219) (lf 132507192090831) (lf 10134659219) (lf 10134659219)) (node (lf 1400875) (lf 123157785346106) (lf 1400875) (lf 1400875)) (lf 292768064666533936) (lf 423388948615282762)) (node (node (lf 101715631349897) (lf 8389492796) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737416622121) (lf 138554169589866) (lf 35737416622121) (lf 35737416622121)) (lf 12027736550504854511682) (lf 1843297)) (node (node (lf 12819112095) (lf 3277089) (lf 12819112095) (lf 12819112095)) (lf 31339772813353) (lf 1053955576194228418) (lf 131407277777095)) (node (node (lf 125905692598437) (lf 3252619) (lf 125905692598437) (lf 125905692598437)) (lf 68723839311931) (lf 132505178579145) (lf 495455339820105770))) (node (node (node (lf 1237015) (lf 508967238281003056) (lf 1237015) (lf 1237015)) (node (lf 1053937981860438178) (lf 136352327729216) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 141300197728441) (lf 53332555817037)) (node (node (lf 87421711769747) (lf 141304224686273) (lf 87421711769747) (lf 87421711769747)) (lf 132504104607919) (lf 40136939708425) (lf 123709890961617)) (node (node (lf 53330676293657) (lf 3244337) (lf 53330676293657) (lf 53330676293657)) (lf 66524816023593) (lf 14832738507) (lf 62129454243913)) (node (node (lf 10846928735012546469922) (lf 131951596797976) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 106115557187757) (lf 52232641470487) (lf 68726792478821)))) (node (node (node (node (lf 145140367032329) (lf 130307900350637) (lf 145140367032329) (lf 145140367032329)) (node (lf 31338833174565) (lf 105565196386356) (lf 31338833174565) (lf 31338833174565)) (lf 35738356211759) (lf 48934106505241)) (node (node (lf 118209782145171) (lf 9445818464107210014896) (lf 118209782145171) (lf 118209782145171)) (node (lf 15906250925) (lf 119861129461846) (lf 15906250925) (lf 15906250925)) (lf 13356277955) (lf 1135028616763637916)) (node (node (lf 6241394717) (lf 3178761) (lf 6241394717) (lf 6241394717)) (lf 270246767524986900) (lf 128106595131529) (lf 7181459523)) (node (node (lf 3422855203) (lf 3162439) (lf 3422855203) (lf 3422855203)) (lf 136902151184553) (lf 14027448519) (lf 136905372803303))) (node (node (node (lf 1433759) (lf 7584211047) (lf 1433759) (lf 1433759)) (node (lf 97318121808009) (lf 119858981978166) (lf 97318121808009) (lf 97318121808009)) (lf 105015911309487) (lf 1117015867454570696)) (node (node (lf 101715094462613) (lf 2039929) (lf 101715094462613) (lf 101715094462613)) (node (lf 11879702699) (lf 138553498501216) (lf 11879702699) (lf 11879702699)) (lf 125357748953282) (lf 123710025195735)) (node (node (lf 2214846491) (lf 3195157) (lf 2214846491) (lf 2214846491)) (lf 252231819058266134) (lf 12175328519692063694914) (lf 130307497435301)) (node (node (lf 55528357437477) (lf 3211615) (lf 55528357437477) (lf 55528357437477)) (lf 105016045559963) (lf 62128917192781) (lf 9150666052579048063176))) (node (node (node (lf 1220629) (lf 131407411994831) (lf 1220629) (lf 1220629)) (node (lf 10994736874783114616866) (lf 131953878499386) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 292766964886405152) (lf 423388398255423514)) (node (node (lf 7969822190145161576596) (lf 17249050813) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 62125695672361) (lf 118211393167559) (lf 53332689952801)) (node (node (lf 14966579355) (lf 3309861) (lf 14966579355) (lf 14966579355)) (lf 35737953558553) (lf 5167996997) (lf 130857454854342)) (node (node (lf 1026919682362613922) (lf 98966247473176) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 68723570860077) (lf 1080978823360118984) (lf 131407546245323))) (node (node (node (lf 47830836387863) (lf 132507192107217) (lf 47830836387863) (lf 47830836387863)) (node (lf 1417261) (lf 123158724870216) (lf 1417261) (lf 1417261)) (lf 141300197695665) (lf 68725718605853)) (node (node (lf 120407060603027) (lf 141303956119745) (lf 120407060603027) (lf 120407060603027)) (lf 132504104607913) (lf 3837283095438648967176) (lf 123709890896033)) (node (node (lf 106113677910173) (lf 3211577) (lf 106113677910173) (lf 106113677910173)) (lf 94300641436780481776779288) (lf 15906513101) (lf 57731273269289)) (node (node (lf 100616656707747) (lf 100066832859176) (lf 100616656707747) (lf 100616656707747)) (lf 103916399665309) (lf 423386749323591702) (lf 68726792478765))))) (node (node (node (node (node (lf 548883) (lf 68727060930605) (lf 548883) (lf 548883)) (node (lf 100617059360931) (lf 117659019165736) (lf 100617059360931) (lf 100617059360931)) (lf 139101174472885) (lf 122609976533143)) (node (node (lf 10256632915856673923090) (lf 141303419363537) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4094042157) (lf 136352864600136) (lf 4094042157) (lf 4094042157)) (lf 9445602264933595480224) (lf 105181121531399715726917660)) (node (node (lf 120409073868947) (lf 1157563658807279808) (lf 120409073868947) (lf 120409073868947)) (lf 3959857203) (lf 119310502125765) (lf 9445746397716005191840)) (node (node (lf 123705863938201) (lf 3277117) (lf 123705863938201) (lf 123705863938201)) (lf 106115288719513) (lf 1695823) (lf 66527500738601))) (node (node (node (lf 368669) (lf 132507057823917) (lf 368669) (lf 368669)) (node (lf 3837174995301750325256) (lf 125356405981236) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 4228341815) (lf 66526426767385)) (node (node (lf 963870386419851410) (lf 811091) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1433647) (lf 131955757547606) (lf 1433647) (lf 1433647)) (lf 55530236715075) (lf 53332690034719)) (node (node (lf 10537361557) (lf 3244301) (lf 10537361557) (lf 10537361557)) (lf 12685058213) (lf 7969930299079227113608) (lf 59930162274341)) (node (node (lf 6644129827) (lf 3195211) (lf 6644129827) (lf 6644129827)) (lf 9150449853405433594008) (lf 16040714443) (lf 128108608430249))) (node (node (node (lf 1543675923) (lf 61030076833839) (lf 1543675923) (lf 1543675923)) (node (lf 128104984289417) (lf 131953610063926) (lf 128104984289417) (lf 128104984289417)) (lf 864796144030826654) (lf 1794139)) (node (node (lf 101715094462601) (lf 16712016057) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819226795) (lf 138553766936676) (lf 12819226795) (lf 12819226795)) (lf 47834058006599) (lf 122610245099727)) (node (node (lf 4228112411) (lf 3277079) (lf 4228112411) (lf 4228112411)) (lf 104465954168998) (lf 129206375243971) (lf 61029808365607)) (node (node (lf 95119098552483) (lf 3178857) (lf 95119098552483) (lf 95119098552483)) (lf 855787295844155546) (lf 114912858317001) (lf 9150666052578913616040))) (node (node (node (lf 86321931657363) (lf 1080995317645164718) (lf 86321931657363) (lf 86321931657363)) (node (lf 129204227498147) (lf 117660629778496) (lf 129204227498147) (lf 129204227498147)) (lf 106115691389089) (lf 122060556427466)) (node (node (lf 32437539397651) (lf 901214) (lf 32437539397651) (lf 32437539397651)) (lf 11216124835161333678124) (lf 127008023044291) (lf 436900846807679008)) (node (node (lf 1318945) (lf 3162411) (lf 1318945) (lf 1318945)) (lf 35737953542185) (lf 7315529805) (lf 130857387475110)) (node (node (lf 56627600613411) (lf 1245208) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311917) (lf 5839151123) (lf 130857723322538)))) (node (node (node (node (lf 1597587) (lf 110016824881924623630434348) (lf 1597587) (lf 1597587)) (node (lf 819750800968704162) (lf 126455112319016) (lf 819750800968704162) (lf 819750800968704162)) (lf 9298023808194401697964) (lf 999917878962077846)) (node (node (lf 100615582834835) (lf 132507057856689) (lf 100615582834835) (lf 100615582834835)) (node (lf 7315365933) (lf 1835104) (lf 7315365933) (lf 7315365933)) (lf 4765294659) (lf 139103322218715)) (node (node (lf 1286173) (lf 3195139) (lf 1286173) (lf 1286173)) (lf 3691405347) (lf 114912455614601) (lf 6913040483)) (node (node (lf 1008894837821505688) (lf 3309887) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 136901614297241) (lf 7449747535) (lf 62129453998121))) (node (node (node (lf 1417373) (lf 9298240007368016167084) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 136351522422836) (lf 92919941079177) (lf 92919941079177)) (lf 4228309023) (lf 136903762043081)) (node (node (lf 18143619751945) (lf 2072825) (lf 18143619751945) (lf 18143619751945)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (lf 1459221259950268482) (lf 6376087639)) (node (node (lf 12684894365) (lf 3162383) (lf 12684894365) (lf 12684894365)) (lf 34638441930775) (lf 8560262142083443753096) (lf 486445941139210276)) (node (node (lf 11476983971) (lf 3293521) (lf 11476983971) (lf 11476983971)) (lf 1531963) (lf 8781650092566125297862) (lf 136904835899593))) (node (node (node (lf 1812127763) (lf 7449927727) (lf 1812127763) (lf 1812127763)) (node (lf 8560118005452542083208) (lf 109963645616186) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356228129) (lf 51133398278171)) (node (node (lf 101715094446217) (lf 2072701) (lf 101715094446217) (lf 101715094446217)) (node (lf 16040583343) (lf 138553901154406) (lf 16040583343) (lf 16040583343)) (lf 56630687948871) (lf 1008928926708908190)) (node (node (lf 6375858207) (lf 3277083) (lf 6375858207) (lf 6375858207)) (lf 104465886920854) (lf 129207314800843) (lf 468430992672604198)) (node (node (lf 125905692565667) (lf 3285391) (lf 125905692565667) (lf 125905692565667)) (lf 35738222026805) (lf 132505178595529) (lf 59930565173291))) (node (node (node (lf 85772108734610) (lf 62129856946257) (lf 85772108734610) (lf 85772108734610)) (node (lf 129205167055019) (lf 126456722931776) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744801) (lf 120960977551514)) (node (node (lf 50031738707987) (lf 7382745150) (lf 50031738707987) (lf 50031738707987)) (lf 132503030849709) (lf 1035945575865442498) (lf 141302345490641)) (node (node (lf 35736342732825) (lf 3309867) (lf 35736342732825) (lf 35736342732825)) (lf 66524279119913) (lf 3984911095072614334532) (lf 57731273498697)) (node (node (lf 56628003266595) (lf 125354526933016) (lf 56628003266595) (lf 56628003266595)) (lf 95507501207548606221221916) (lf 1761367) (lf 1941613)))) (node (node (node (node (lf 40134926082057) (lf 132507057873069) (lf 40134926082057) (lf 40134926082057)) (node (lf 1035927981531652258) (lf 138549740404776) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 1564735) (lf 66526963769431)) (node (node (lf 118209782161559) (lf 141303419314353) (lf 118209782161559) (lf 118209782161559)) (node (lf 15906218155) (lf 1966192) (lf 15906218155) (lf 15906218155)) (lf 5570617411) (lf 139103322218701)) (node (node (lf 6241361947) (lf 3293443) (lf 6241361947) (lf 6241361947)) (lf 29140480991253) (lf 128107132035269) (lf 7181492323)) (node (node (lf 1335331) (lf 3227973) (lf 1335331) (lf 1335331)) (lf 101716973658265) (lf 7449731143) (lf 136904835916005))) (node (node (node (lf 385055) (lf 1957999) (lf 385055) (lf 385055)) (node (lf 128104984289447) (lf 109963377180726) (lf 128104984289447) (lf 128104984289447)) (lf 106115691405471) (lf 123709622395033)) (node (node (lf 3246879176145877762056) (lf 2072757) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 4228243495) (lf 128657893703776) (lf 4228243495) (lf 4228243495)) (lf 125907840344261) (lf 6376054863)) (node (node (lf 14832607389) (lf 3293455) (lf 14832607389) (lf 14832607389)) (lf 34638307581975) (lf 12175256455500821782594) (lf 15638241445)) (node (node (lf 55528088969251) (lf 3195229) (lf 55528088969251) (lf 55528088969251)) (lf 279256166205636634) (lf 62128917192783) (lf 136905372803241))) (node (node (node (lf 10403094675) (lf 132507192090799) (lf 10403094675) (lf 10403094675)) (node (lf 58827831894059) (lf 125356808634426) (lf 58827831894059) (lf 58827831894059)) (lf 292768064666533920) (lf 423388948615282714)) (node (node (lf 119309428072601) (lf 8389361724) (lf 119309428072601) (lf 119309428072601)) (node (lf 62125695688745) (lf 136355548954736) (lf 62125695688745) (lf 62125695688745)) (lf 113812943986883) (lf 53332690051153)) (node (node (lf 14966595743) (lf 3293473) (lf 14966595743) (lf 14966595743)) (lf 31339772813337) (lf 1053962173398221003) (lf 131407277777063)) (node (node (lf 125906229469349) (lf 3187075) (lf 125906229469349) (lf 125906229469349)) (lf 33539064504365) (lf 132506252353741) (lf 495455339819909162))) (node (node (node (lf 30238247673875) (lf 508967238012370992) (lf 30238247673875) (lf 30238247673875)) (node (lf 1053944579064430763) (lf 138551351017536) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115557105825) (lf 68725987057755)) (node (node (lf 102815008792731) (lf 141304224555201) (lf 102815008792731) (lf 102815008792731)) (lf 106114751766697) (lf 44535120453641) (lf 141302345474265)) (node (node (lf 10625612834976808796184) (lf 3309873) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 66524816023577) (lf 15906480331) (lf 62129454243881)) (node (node (lf 10847144907794660253730) (lf 136349643374616) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115557187741) (lf 47834326425623) (lf 59930565189709)))) (node (node (node (node (lf 110512261243017) (lf 139104127639757) (lf 110512261243017) (lf 110512261243017)) (node (lf 26940786663433) (lf 109963242962996) (lf 26940786663433) (lf 26940786663433)) (lf 35738356211743) (lf 66526426882073)) (node (node (lf 118209782210711) (lf 8892402629997261095088) (lf 118209782210711) (lf 118209782210711)) (node (lf 12684992677) (lf 123159664394326) (lf 12684992677) (lf 12684992677)) (lf 13624713411) (lf 1135030266232406172)) (node (node (lf 4093878293) (lf 3211529) (lf 4093878293) (lf 4093878293)) (lf 252230719546621972) (lf 128107668971721) (lf 7181459491)) (node (node (lf 6644080675) (lf 3211591) (lf 6644080675) (lf 6644080675)) (lf 136902151184537) (lf 14966989007) (lf 132506789404873))) (node (node (node (lf 1695903) (lf 62129856897071) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 123157516910646) (lf 128104984289445) (lf 128104984289445)) (lf 105015911309471) (lf 1008925627905540248)) (node (node (lf 119307280507029) (lf 17249018089) (lf 119307280507029) (lf 119307280507029)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (lf 125358017388738) (lf 123710025195727)) (node (node (lf 2214846487) (lf 3227925) (lf 2214846487) (lf 2214846487)) (lf 279253966913847318) (lf 113813212455107) (lf 15369543845)) (node (node (lf 55528894308389) (lf 3277151) (lf 55528894308389) (lf 55528894308389)) (lf 103916399583387) (lf 62128917192777) (lf 9150666052579048063144))) (node (node (node (lf 29138736029715) (lf 131407411994799) (lf 29138736029715) (lf 29138736029715)) (node (lf 10994736881380318609451) (lf 136351925076026) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115691421873) (lf 122610379350219)) (node (node (lf 7969822186296669536392) (lf 16980484317) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 62126769446957) (lf 127007486189767) (lf 53332555735073)) (node (node (lf 12819095703) (lf 3162407) (lf 12819095703) (lf 12819095703)) (lf 66524816023607) (lf 6241755211) (lf 130857454854310)) (node (node (lf 1026919682631049378) (lf 100065759117336) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 68723570860061) (lf 1080987069898670284) (lf 131407546245291))) (node (node (node (lf 47832447000599) (lf 132507192107185) (lf 47832447000599) (lf 47832447000599)) (node (lf 3020251173) (lf 125357748158536) (lf 3020251173) (lf 3020251173)) (lf 141300197630113) (lf 68725987057741)) (node (node (lf 120409073885339) (lf 141303419248833) (lf 120409073885339) (lf 120409073885339)) (lf 864788446912544936) (lf 3837319124235667931144) (lf 123709622460577)) (node (node (lf 106113677910169) (lf 3277113) (lf 106113677910169) (lf 106113677910169)) (lf 106115288719541) (lf 14832738501) (lf 66528037642341)) (node (node (lf 127004935774371) (lf 102265856147496) (lf 127004935774371) (lf 127004935774371)) (lf 139100906021037) (lf 396364601467912214) (lf 68727060930661))))) (node (node (node (node (node (lf 548899) (lf 68726792429645) (lf 548899) (lf 548899)) (node (lf 127005338427555) (lf 119858042454056) (lf 127005338427555) (lf 127005338427555)) (lf 139101174472877) (lf 122060287959238)) (node (node (lf 10256777031044749778962) (lf 132507191877809) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 7315267629) (lf 138551887888456) (lf 7315267629) (lf 7315267629)) (lf 9445602264933327044768) (lf 12839492372788972978204)) (node (node (lf 837756402579759250) (lf 1157561459784024256) (lf 837756402579759250) (lf 837756402579759250)) (lf 3557187619) (lf 128106595147973) (lf 9445746397716005126304)) (node (node (lf 123708011454621) (lf 3162431) (lf 123708011454621) (lf 123708011454621)) (lf 136902151184567) (lf 5436465227) (lf 57731139051561))) (node (node (node (lf 630813) (lf 139104396091597) (lf 630813) (lf 630813)) (node (lf 3837174995301750308872) (lf 126455917625396) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 4228341807) (lf 123709622509769)) (node (node (lf 1253401) (lf 811059) (lf 1253401) (lf 1253401)) (node (lf 3288719403) (lf 136353804124246) (lf 3288719403) (lf 3288719403)) (lf 55530505150531) (lf 6510338135)) (node (node (lf 12684861595) (lf 3260685) (lf 12684861595) (lf 12684861595)) (lf 12148056213) (lf 8560226109437932765320) (lf 486445941139456068)) (node (node (lf 3615787041520735256611) (lf 3342667) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 9150418326558640242840) (lf 14966972615) (lf 136905372803301))) (node (node (node (lf 1812111379) (lf 7449960527) (lf 1812111379) (lf 1812111379)) (node (lf 6789194545579406164104) (lf 136351656640566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 860289795624386718) (lf 52233044189267)) (node (node (lf 119309428007063) (lf 141303956185305) (lf 119309428007063) (lf 119309428007063)) (node (lf 16040452267) (lf 128658296356966) (lf 16040452267) (lf 16040452267)) (lf 56630151028807) (lf 122610245099679)) (node (node (lf 6375596059) (lf 3162395) (lf 6375596059) (lf 6375596059)) (lf 104465954168982) (lf 129207314784459) (lf 61029808136231)) (node (node (lf 99517145063587) (lf 3195245) (lf 99517145063587) (lf 99517145063587)) (lf 103366643761306) (lf 123709085573325) (lf 1925227))) (node (node (node (lf 99516071190675) (lf 1076488969238724782) (lf 99516071190675) (lf 99516071190675)) (node (lf 129205167038635) (lf 119859653066816) (lf 129205167038635) (lf 129205167038635)) (lf 141300197744825) (lf 999920078253801626)) (node (node (lf 50029725442067) (lf 901182) (lf 50029725442067) (lf 50029725442067)) (lf 11216124835161333661736) (lf 127008023109831) (lf 436899747296051232)) (node (node (lf 35736342749209) (lf 3195179) (lf 35736342749209) (lf 35736342749209)) (lf 35737953542169) (lf 6241755205) (lf 1908841)) (node (node (lf 30239724216359) (lf 117657945423896) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311901) (lf 6107586627) (lf 1071986469458493610)))) (node (node (node (node (lf 1597603) (lf 132507057873125) (lf 1597603) (lf 1597603)) (node (lf 1035923583082487970) (lf 128654135607336) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 9298023808194401697948) (lf 122060220711062)) (node (node (lf 118207768879251) (lf 141303419347121) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879686315) (lf 1867876) (lf 11879686315) (lf 11879686315)) (lf 5033730115) (lf 123709890977949)) (node (node (lf 2214830107) (lf 3219847) (lf 2214830107) (lf 2214830107)) (lf 3691405331) (lf 128107668906183) (lf 7181475939)) (node (node (lf 1008911880453079196) (lf 3350935) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115288703145) (lf 6375989323) (lf 66527500509225))) (node (node (node (lf 1679517) (lf 8855504637150434525356) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 138550545711156) (lf 128104447402149) (lf 128104447402149)) (lf 96111964126363120197550110) (lf 119311441666201)) (node (node (lf 3246879176145877778452) (lf 2040037) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 3154468903) (lf 138553095848026) (lf 3154468903) (lf 3154468903)) (lf 112713432342723) (lf 52232909938719)) (node (node (lf 14832378013) (lf 3211535) (lf 14832378013) (lf 14832378013)) (lf 34638307680295) (lf 1663051) (lf 15906709733)) (node (node (lf 93469629776035) (lf 3342673) (lf 93469629776035) (lf 93469629776035)) (lf 34638710399019) (lf 1712209) (lf 136904835899561))) (node (node (node (lf 5570224147) (lf 110620845065368920025317422) (lf 5570224147) (lf 5570224147)) (node (lf 8560118009301034123400) (lf 1523770) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 35738356162593) (lf 52232909905995)) (node (node (lf 119307280490633) (lf 68726792364093) (lf 119307280490633) (lf 119307280490633)) (node (lf 8781505959783715651750) (lf 131957099724906) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12027664488512367419458) (lf 1008928926440472734)) (node (node (lf 10805829787) (lf 3178785) (lf 10805829787) (lf 10805829787)) (lf 1515577) (lf 129207314768067) (lf 495453140528185382)) (node (node (lf 125906229436579) (lf 3309935) (lf 125906229436579) (lf 125906229436579)) (lf 35738222026797) (lf 132506252353743) (lf 61030076801067))) (node (node (node (lf 98966516703378) (lf 62129856946225) (lf 98966516703378) (lf 98966516703378)) (node (lf 129205167022243) (lf 128655746220096) (lf 129205167022243) (lf 129205167022243)) (lf 106115557171377) (lf 122060489179290)) (node (node (lf 10404224882845128286226) (lf 141304224751809) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106114751783081) (lf 1646665) (lf 123710025113761)) (node (node (lf 53328528777241) (lf 3178801) (lf 53328528777241) (lf 53328528777241)) (lf 66524279119897) (lf 14027432139) (lf 57731273498665)) (node (node (lf 56628540137507) (lf 126454038577176) (lf 56628540137507) (lf 56628540137507)) (lf 95509714830349899919622172) (lf 52232775721031) (lf 62129722712165)))) (node (node (node (node (lf 145138219417609) (lf 139104127639781) (lf 145138219417609) (lf 145138219417609)) (node (lf 1384489) (lf 100067638165556) (lf 1384489) (lf 1384489)) (lf 35738356244535) (lf 53332287348761)) (node (node (lf 100615985488019) (lf 132506789224625) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879686309) (lf 2031736) (lf 11879686309) (lf 11879686309)) (lf 6644359235) (lf 139103322218653)) (node (node (lf 2214830101) (lf 3326211) (lf 2214830101) (lf 2214830101)) (lf 33538661720085) (lf 114912455598217) (lf 6913024067)) (node (node (lf 2617548835) (lf 3293509) (lf 2617548835) (lf 2617548835)) (lf 136901614280857) (lf 7449862223) (lf 128108608659657))) (node (node (node (lf 647215) (lf 62129856929895) (lf 647215) (lf 647215)) (node (lf 101716168335497) (lf 1490998) (lf 101716168335497) (lf 101716168335497)) (lf 106115691372719) (lf 136904298930329)) (node (node (lf 88520954929301) (lf 1876149) (lf 88520954929301) (lf 88520954929301)) (node (lf 7449468967) (lf 131956428636256) (lf 7449468967) (lf 7449468967)) (lf 112163609419970) (lf 6376054815)) (node (node (lf 8117414157133615939732) (lf 3326223) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 279253966913945638) (lf 12175328513094859710530) (lf 128108474179749)) (node (node (lf 55528894275619) (lf 3277149) (lf 55528894275619) (lf 55528894275619)) (lf 270248416591036442) (lf 53331750395977) (lf 132506789159081))) (node (node (node (lf 10403111059) (lf 132507192058063) (lf 10403111059) (lf 10403111059)) (node (lf 58827831861283) (lf 126456320278586) (lf 58827831861283) (lf 58827831861283)) (lf 292768064666468384) (lf 423388948615217178)) (node (node (lf 6789122479188201341064) (lf 17249050861) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 62126769446959) (lf 138554572243056) (lf 62126769446959) (lf 62126769446959)) (lf 118210990497987) (lf 53332690051105)) (node (node (lf 10671579287) (lf 3195173) (lf 10671579287) (lf 10671579287)) (lf 66524279136309) (lf 1053962173398212802) (lf 128108608413863)) (node (node (lf 810742502202319010) (lf 3219847) (lf 810742502202319010) (lf 810742502202319010)) (lf 33539064504349) (lf 132506252353737) (lf 486447590205374506))) (node (node (node (lf 47830433718291) (lf 508966138500743216) (lf 47830433718291) (lf 47830433718291)) (node (lf 1053944578930204834) (lf 1638472) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197728433) (lf 53332555816989)) (node (node (lf 120407194837147) (lf 141303956250849) (lf 120407194837147) (lf 120407194837147)) (lf 132503030833321) (lf 44535120437257) (lf 123709890961569)) (node (node (lf 10625756950164884652056) (lf 3326257) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 66524279021593) (lf 14027432133) (lf 66527500755017)) (node (node (lf 10847144912193109418018) (lf 138548666662936) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 139101174472891) (lf 52232641372183) (lf 59930565189677)))) (node (node (node (node (lf 11275534473) (lf 139104127639725) (lf 11275534473) (lf 11275534473)) (node (lf 31339370061861) (lf 1474612) (lf 31339370061861) (lf 31339370061861)) (lf 4362592311) (lf 66526963769417)) (node (node (lf 819742003801809042) (lf 9445818464107209818288) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 15906218149) (lf 125358687682646) (lf 15906218149) (lf 15906218149)) (lf 13624729795) (lf 1826911)) (node (node (lf 6241361941) (lf 3227913) (lf 6241361941) (lf 6241361941)) (lf 270245118056103956) (lf 128107132035209) (lf 106993846205060452603936802)) (node (node (lf 2886000675) (lf 3227975) (lf 2886000675) (lf 2886000675)) (lf 136901614182553) (lf 16040730831) (lf 132506789404841))) (node (node (node (lf 1695919) (lf 7584211023) (lf 1695919) (lf 1695919)) (node (lf 128105521160357) (lf 125356540198966) (lf 128105521160357) (lf 128105521160357)) (lf 864796144299327662) (lf 1117015867454570648)) (node (node (lf 88520954929289) (lf 17249018073) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819243183) (lf 128658162139236) (lf 12819243183) (lf 12819243183)) (lf 125358017413317) (lf 123710025195679)) (node (node (lf 4228128799) (lf 3277077) (lf 4228128799) (lf 4228128799)) (lf 105015777091735) (lf 120410416455883) (lf 1062977070777794724)) (node (node (lf 55528894341157) (lf 3318163) (lf 55528894341157) (lf 55528894341157)) (lf 105015911211163) (lf 12396644407632502292552) (lf 8855486620552901755048))) (node (node (node (lf 29139004497941) (lf 1080995317913796814) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816082665643) (lf 138550948364346) (lf 102816082665643) (lf 102816082665643)) (lf 106115691421857) (lf 122610379350171)) (node (node (lf 7969822190145161576584) (lf 16980484285) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 62126769446953) (lf 127008023060679) (lf 436900847076180048)) (node (node (lf 14966579351) (lf 3211559) (lf 14966579351) (lf 14966579351)) (lf 31339772715033) (lf 7315497035) (lf 1071984270166769830)) (node (node (lf 1026919682631073957) (lf 102264782405656) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 35738221977645) (lf 1080987069898670280) (lf 130307900137643))) (node (node (node (lf 47830836371475) (lf 141303419363561) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094009387) (lf 126457259802696) (lf 4094009387) (lf 4094009387)) (lf 7121298999747529801888) (lf 68725987057693)) (node (node (lf 102815008776339) (lf 1157563659344281824) (lf 102815008776339) (lf 102815008776339)) (lf 1080961229026328744) (lf 3837319128084159971336) (lf 141302345441441)) (node (node (lf 123705863954585) (lf 3309881) (lf 123705863954585) (lf 123705863954585)) (lf 101717107974313) (lf 15906480325) (lf 62129454227529)) (node (node (lf 100617059377319) (lf 105564391079976) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021021) (lf 423386749323493398) (lf 62129722662989))))) (node (node (node (node (node (lf 141841429446674) (lf 68726792429613) (lf 141841429446674) (lf 141841429446674)) (node (lf 127005875298467) (lf 123156577386536) (lf 127005875298467) (lf 127005875298467)) (lf 139101174472861) (lf 122060287959190)) (node (node (lf 10256777044239291965458) (lf 141303419347177) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4094009381) (lf 1753174) (lf 4094009381) (lf 4094009381)) (lf 9445602263833815416992) (lf 12839492374438441746460)) (node (node (lf 981871590655615122) (lf 3162371) (lf 981871590655615122) (lf 981871590655615122)) (lf 3557187603) (lf 119311039013063) (lf 9445746397715736690848)) (node (node (lf 123708011454617) (lf 3211583) (lf 123708011454617) (lf 123708011454617)) (lf 101717107875993) (lf 5436465223) (lf 66528037642313))) (node (node (node (lf 630829) (lf 139104396091565) (lf 630829) (lf 630829)) (node (lf 97318121824421) (lf 128654940913716) (lf 97318121824421) (lf 97318121824421)) (lf 4228341791) (lf 136904298930391)) (node (node (lf 13745439023113) (lf 679987) (lf 13745439023113) (lf 13745439023113)) (node (lf 3288719399) (lf 138552827412566) (lf 3288719399) (lf 3288719399)) (lf 55530505183301) (lf 6510338127)) (node (node (lf 14832345243) (lf 3293453) (lf 14832345243) (lf 14832345243)) (lf 846777897163456660) (lf 8560262138234951729288) (lf 486445941139456036)) (node (node (lf 11208532131) (lf 3178833) (lf 11208532131) (lf 11208532131)) (lf 9150449853405433495704) (lf 16040714439) (lf 132506789388489))) (node (node (node (lf 3422724115) (lf 7449960495) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034123428) (lf 138550679928886) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1581121) (lf 52233044189211)) (node (node (lf 88520954912905) (lf 141303956185273) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819226791) (lf 131956831289446) (lf 12819226791) (lf 12819226791)) (lf 56630687899719) (lf 1008928926708973774)) (node (node (lf 4228112407) (lf 3195163) (lf 4228112407) (lf 4228112407)) (lf 101167352037526) (lf 120410416439491) (lf 495453140528414790)) (node (node (lf 125905424130211) (lf 3309933) (lf 125905424130211) (lf 125905424130211)) (lf 104466155389082) (lf 132505178595533) (lf 61030211084363))) (node (node (node (lf 99516339626131) (lf 1974385) (lf 99516339626131) (lf 99516339626131)) (node (lf 102816082649251) (lf 123158187999296) (lf 102816082649251) (lf 102816082649251)) (lf 106115691323553) (lf 122060556427418)) (node (node (lf 50031738724379) (lf 770110) (lf 50031738724379) (lf 50031738724379)) (lf 97318524526761) (lf 963883583378350274) (lf 123710025212113)) (node (node (lf 53328528793625) (lf 3244331) (lf 53328528793625) (lf 53328528793625)) (lf 66524816023605) (lf 7315497029) (lf 62129454243941)) (node (node (lf 56628003282983) (lf 119856968712216) (lf 56628003282983) (lf 56628003282983)) (lf 68723570810925) (lf 6107586579) (lf 129758144315562)))) (node (node (node (node (lf 13020446866) (lf 139104396091627) (lf 13020446866) (lf 13020446866)) (node (lf 1035927981128999074) (lf 131952670539816) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 9298010295745849426076) (lf 1777753)) (node (node (lf 100615985504407) (lf 132507057660081) (lf 100615985504407) (lf 100615985504407)) (node (lf 11611234469) (lf 1884262) (lf 11611234469) (lf 11611234469)) (lf 5570601027) (lf 139103053766861)) (node (node (lf 1946378261) (lf 3227907) (lf 1946378261) (lf 1946378261)) (lf 3959840787) (lf 119310502125705) (lf 6778806339)) (node (node (lf 1008911880453079192) (lf 3178821) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 106115288703129) (lf 7449731147) (lf 108807456308923179341512744))) (node (node (node (lf 1679533) (lf 9298226494919463764140) (lf 1679533) (lf 1679533)) (node (lf 101716705222823) (lf 102266795671606) (lf 101716705222823) (lf 101716705222823)) (lf 106115691405495) (lf 136903762043033)) (node (node (lf 3246879172297385738248) (lf 2039989) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 4228243499) (lf 125359358771296) (lf 4228243499) (lf 4228243499)) (lf 125907571876035) (lf 6376087631)) (node (node (lf 12684861589) (lf 3244303) (lf 12684861589) (lf 12684861589)) (lf 34638307680279) (lf 58829979623499) (lf 130307766132933)) (node (node (lf 1351717) (lf 3277139) (lf 1351717) (lf 1351717)) (lf 34638710399003) (lf 53331750412361) (lf 128108474212521))) (node (node (node (lf 5570256915) (lf 132507192090855) (lf 5570256915) (lf 5570256915)) (node (lf 8560118009301034107016) (lf 117660227125306) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 35738221944865) (lf 52232909905947)) (node (node (lf 119309428007061) (lf 8389492828) (lf 119309428007061) (lf 119309428007061)) (node (lf 1450033) (lf 136355146301546) (lf 1450033) (lf 1450033)) (lf 12027736546106405347394) (lf 1004422578034032798)) (node (node (lf 10805829783) (lf 3211553) (lf 10805829783) (lf 10805829783)) (lf 35737953558581) (lf 981897982156300482) (lf 495452590436827174)) (node (node (lf 99517413531813) (lf 3342703) (lf 99517413531813) (lf 99517413531813)) (lf 35738222026781) (lf 123709085556937) (lf 495455339820105802))) (node (node (node (lf 98966516727957) (lf 508967238281003088) (lf 98966516727957) (lf 98966516727957)) (node (lf 837765199746654370) (lf 131954281152576) (lf 837765199746654370) (lf 837765199746654370)) (lf 106115557171361) (lf 1810525)) (node (node (lf 10404368998033204142098) (lf 141304224686305) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 132503030849705) (lf 44535120453701) (lf 141302345490593)) (node (node (lf 53330676293661) (lf 3211569) (lf 53330676293661) (lf 53330676293661)) (lf 35737953443865) (lf 13758980293) (lf 66528037642343)) (node (node (lf 56628540203047) (lf 128653061865496) (lf 56628540203047) (lf 56628540203047)) (lf 106115557187765) (lf 52232641470535) (lf 68727060930667)))) (node (node (node (node (lf 145140366901257) (lf 130307900350669) (lf 145140366901257) (lf 145140366901257)) (node (lf 26940786663461) (lf 102266661453876) (lf 26940786663461) (lf 26940786663461)) (lf 4362592315) (lf 66526426882121)) (node (node (lf 118208171532435) (lf 9445818464107210014928) (lf 118208171532435) (lf 118208171532435)) (node (lf 12685025453) (lf 2064508) (lf 12685025453) (lf 12685025453)) (lf 3615931174303144902723) (lf 1008927827197264028)) (node (node (lf 4093911069) (lf 3350935) (lf 4093911069) (lf 4093911069)) (lf 270246767524986916) (lf 128107668906181) (lf 6913024035)) (node (node (lf 2885984291) (lf 3342661) (lf 2885984291) (lf 2885984291)) (lf 106115288604825) (lf 14027448523) (lf 128108608659625))) (node (node (node (lf 148439304618014) (lf 7584211051) (lf 148439304618014) (lf 148439304618014)) (node (lf 128105521160359) (lf 117659958689846) (lf 128105521160359) (lf 128105521160359)) (lf 106115691372703) (lf 136903761928345)) (node (node (lf 84122774184073) (lf 138555109966004) (lf 84122774184073) (lf 84122774184073)) (node (lf 7449600047) (lf 136354475212896) (lf 7449600047) (lf 7449600047)) (lf 1026932878649893058) (lf 105784551419033653416149022)) (node (node (lf 1302559) (lf 3178773) (lf 1302559) (lf 1302559)) (lf 279253966913945622) (lf 12175328519692063703115) (lf 15906676933)) (node (node (lf 29140078370853) (lf 3342685) (lf 29140078370853) (lf 29140078370853)) (lf 279255615845777434) (lf 62127843418185) (lf 136904835670185))) (node (node (node (lf 84672462880915) (lf 132507192058031) (lf 84672462880915) (lf 84672462880915)) (node (lf 10994520702001000833058) (lf 128655343566906) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 292768064398032928) (lf 414381199000682522)) (node (node (lf 7969714099905612644488) (lf 17249050845) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35737416605737) (lf 138555109113976) (lf 35737416605737) (lf 35737416605737)) (lf 127007083520195) (lf 53332690018385)) (node (node (lf 12819095707) (lf 3227941) (lf 12819095707) (lf 12819095707)) (lf 35737953558569) (lf 1679437) (lf 131407143297191)) (node (node (lf 1026915284316102818) (lf 92369177608216) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 68723570860085) (lf 1008921229322191048) (lf 495454789460115498))) (node (node (node (lf 30238650343447) (lf 141303419363565) (lf 30238650343447) (lf 30238650343447)) (node (lf 1053944579064422562) (lf 117661166649416) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197728417) (lf 68725718605901)) (node (node (lf 102814874558611) (lf 141303956250817) (lf 102814874558611) (lf 102814874558611)) (lf 132504104607917) (lf 3837319128084159971396) (lf 141302345474257)) (node (node (lf 10625756967207516225564) (lf 3178809) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 94298575369917379513745432) (lf 14832771277) (lf 66527500754985)) (node (node (lf 96218610196643) (lf 98967321215016) (lf 96218610196643) (lf 96218610196643)) (lf 103916399665325) (lf 423386749323591750) (lf 68726792478797)))) (node (node (node (node (lf 13423018121) (lf 139104396091621) (lf 13423018121) (lf 13423018121)) (node (lf 3837174995301750325284) (lf 117659824472116) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 4362592303) (lf 53332287234073)) (node (node (lf 963857191877664914) (lf 9445818464106941382832) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 15906349229) (lf 126458199326806) (lf 15906349229) (lf 15906349229)) (lf 111063963566275) (lf 53332690034775)) (node (node (lf 6241624093) (lf 3178765) (lf 6241624093) (lf 6241624093)) (lf 270246767524872212) (lf 128107668906121) (lf 1876069)) (node (node (lf 3422871587) (lf 3342663) (lf 3422871587) (lf 3422871587)) (lf 7084382990303170461848) (lf 13893198023) (lf 136904835915977))) (node (node (node (lf 13825851550) (lf 7584210991) (lf 13825851550) (lf 13825851550)) (node (lf 101716705222793) (lf 126456051843126) (lf 101716705222793) (lf 101716705222793)) (lf 864796144299327646) (lf 1117012018962432152)) (node (node (lf 101715631349911) (lf 17249018041) (lf 101715631349911) (lf 101715631349911)) (node (lf 16040468655) (lf 131956697071716) (lf 16040468655) (lf 16040468655)) (lf 1630279) (lf 123710025162959)) (node (node (lf 6375612447) (lf 3211543) (lf 6375612447) (lf 6375612447)) (lf 101717107859607) (lf 129206509478091) (lf 1892455)) (node (node (lf 10773132750418941878306) (lf 3342687) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 104466222637226) (lf 12396716465226540220488) (lf 9150634525732254580904))) (node (node (node (lf 1243008891927830546) (lf 1080995317913796782) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 129204361732267) (lf 109964048269376) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744829) (lf 121510733373595)) (node (node (lf 7969822190145161560200) (lf 1153060608667254972) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11215908654132681343016) (lf 118211393151171) (lf 436900847076180000)) (node (node (lf 14966841503) (lf 3227943) (lf 14966841503) (lf 14966841503)) (lf 66524279136297) (lf 5436448837) (lf 127558852591782)) (node (node (lf 1368103) (lf 105563317338136) (lf 1368103) (lf 1368103)) (lf 35738221977629) (lf 6107619411) (lf 131407411765419))) (node (node (node (lf 47832446984211) (lf 132507192074449) (lf 47832446984211) (lf 47832446984211)) (node (lf 7315234859) (lf 128656283091016) (lf 7315234859) (lf 7315234859)) (lf 9445602264933595545776) (lf 12839366271999406604316)) (node (node (lf 120407194820755) (lf 1157563659344281792) (lf 120407194820755) (lf 120407194820755)) (lf 1080969475564880044) (lf 3837319128084159954952) (lf 9445746397716005191888)) (node (node (lf 123708011454623) (lf 3178813) (lf 123708011454623) (lf 123708011454623)) (lf 101717107974297) (lf 15906611405) (lf 62129454227497)) (node (node (lf 127005338443943) (lf 109962437656616) (lf 127005338443943) (lf 127005338443943)) (lf 106115557138605) (lf 122610110881991) (lf 62129722662957))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10dc047834499ef295c1e88a6c99eb15e42eb4cf386060c045174cf182b61832677c70b0e1a2b12676c9d3125533ae24d855099d30c0c18b4ce78fe2233a672c2dd10e9338e389884119312f9e4198be6986b30d44724ce18826120a66fc423066d337600584e3013a183266dc8330fc533661cb847c99af027466ac0550781334e25f860499a306ec18d4ccf8e1622a264bc611192d33360fd875a9997004c1104cc9882e2392663c7ed198b1c343934cc386661d32660c33701020cd265fc92f006d32f6419889c9977108c4734cb98fde233a638c00b020631c265bc5df191132d61eb88d2996706ac1384cb190c61f82657c7eb119d32b63fd88ce995720d4654c7130e8d329e2dd861d0db93296180831698ff12fc63f4c8f8c42323a651c1bb169932860dd8728993f2fa43f04c9d9072238a64dc7eb0e4932660f48748992f16ec36e4c9581260e0c06e4c9381260372648c06f00ad323e0b886de991b0f244694c8b83760c7a644c07b0bf1321e16e8870990b20cc44d4c8387920c5a640c66f0e0931fe419874698fb20dc4714c7b8d4a1b7263cc0290a66268448f4c77840e1d8a63ac2070ebd31ce2a8866298e315443364c6f882e2dfa636c5510cd531ae41b8c698d4a238a633c41d06693196184833698c716ec4374c618b7621d262fc37b090d3176253872498b717844834c598d3a198a62bc7f111a13156419875898a71c343f6877b0e4931460b5805d0159242e4ea890a96372c6c01b490992121f52627c28705021162626c07b0671312e180833698931f5c3e8855d0a65311e4208bde988b017418c4c4390821d22620c0710c1930fe1b3830307960c5a61ec7a30eb130ee100834a9873247c0144c378826239257bcaf7124124261588256920f24244834c3588260f242414c33898e17da618c3e111a530be01b884d126626f44e64c2d8cee19e401449a193a62682206c49b0ade12ea205c40d0056102a5dcc5d3177130ae1c08c29840209325b5c40716d5309e42b82050eb530961c083429847061434a870297df13945f74c218afe00c434a882e983f15ec25a4c1b89c6306c3ac860d10ae215460ec09b007d306e00684e318331d643af88570415305e2bd84ba982b215c44f4c13802602ca608cc1114fa1e145054c118ed61db44ff4c0f8c0e141c3064c0d829e056c2414b238d222c8a605c4df093d30262d18597113d301e1cb818701b9301631987069807136c3ac4c018d7e1bfa5ffc85716812ff617c847e97f7228415f889697f307145fbc1f704952fd626c860897e707e41a34bf18d7e13643054bef90aa1d625f6c41311cd2fae26e860897d320cc4714be783be1d8a5f2c207068d2f8e25f876297c3108c5c84bdf883a23925eec6a517b710744734bd9806e10b449889cb13112f5e0ef874c930327544c04bd58e261dbc5e9c4c70e8d2e862c48ba096eb0e345ba4bd185da11f25e7c38d05f211f24dfc9bf122f00dc48b8934979b0f5c1d94bcb8b761b8a5e4c41317212f1e24c84e8978b12fc3064bc382060f1a5e0c82100612efe42488e2977b1a9c4744bbb904a22825dcc82111412e6e4128b9a976f20e45dac70b0e8d2ece385874a97631c2c5d7c8390ece1d225d6c42f06892eae100875a975313743ac4ba7858e00fa5d2c6af108a23aa5d1c6a70dc62e862c588e2973f18943034b9d8d72181a5cdc82700612e6626e860a972f21043a7494593a625125cac15f08852e4e473859511c9251e4ea894697231a944734b8f8a9a19aa5c6c3f507812e2e41e88e297130be42424b8787a2234a5c2c6c30a9619b25c1c69d11c52e06100834696ff1a844734b7d8d3a181a5bdc37b06892de6362860c96ef1a744734b7585f2121a5b9c8330eb52dc641988e496df0f2c1d84b6d87320be41264b6b880a00c25b4c71310821d1a5b3c83911c92d9633988d296c713143a34b6193a2257a5afc0370b0600fa5aec5f70b26238a5adc4dd0ebd2d664e8899c96af1c4c4544b55897e1d1a4b4c94b139625a25a9c30307ae0c5a5a8c715169f17844544b4d8e161c9a5a5c801100600a25a4c5a716792d1e13687e8968b1c343f687d0968707ec3d0875e9683215401f4b3f8e1a1fc43e74b3d859600fa59dc0fb0206040459d800f04c2099c018853d007d2cee07d81010a82151c018825d007d2ce62a6826d001d2cde38687d6966b15cc3354b3384ba0f0a040c08100fe2cc60f681ef15f32be40034b2f81e60f02596c05906352cae0818666965301ec19b4b2783d20cd2592c60f0c0a2b6a591c68f00612c861fe8b08963f1f8c3f4829f0ae600c258ec92113aa253a58dc92d163300a4486c90d12412c5e0ff82cc920f241c0034b158a9a1f9a589c0070052241c4e9891e96231dec3934b0f9256274c4d34b0d8e962ac2585c91713592c2640e881b00612c1e1f783c0960b108c4724b038ff62c061f088d095ff13743024afd89a62bee2a3849e95f300dc48589d512592bde4868af5925a00da579c49b0fc12bc6049860895df08043af4aed944a1dbc5144aeb86ce28c2574ca3106e227e2573ca8f0ede2a4a572cae51536187453b4ae58c26185c53c4ae39466185c51b4ae195be28c41b38a1495bf0d541ad8a1895bb2b745608ac90ece2b4a56ecadd15761dbc55f4add8ed21dec5634adb952a2b6654386131515) (q (ReplayFast.packedGroup 6 0x35e66be8a971af22a4c17c87b508fe093c12683ef07e235fe0d381da9afb006c31683f508fe120417682f3030200fc01884d90b86148c2568c170afa237a6bcc8390ff635c26b5c73b146a2a346b68a950e162a1c6b589e306c235e45498cd7065b1ed417c873b146a350423e883307920fbc3a488e5143a077c1968d7b862e06bc1234cd7829e11dc66b4d7990ce20e45db84bf1af223cc54583f50e76335404e815502ba053c471847d0d420bcc5448b230ccd35e647e8d7791c618946bac69d0c0935ae546870b150e18b400d808d1ad62a4c17c87b5049e09340d781a7001e135429384a10e5135ae6b58a8c9ae734dc3f04d6b950e18b46b54d718e161c9c4388749035e0b3c6b7c1df048935b654387b70c56232447b8a931ad720e46b4c8e30d3a359e30284bf176d35962ea81851a79358e0a681210315356625980309aab05fc08081609a7f006c0c3863301b92c7654a8a870c1e2b6c30d89e30036301a462cd3f0e8d1cee1c0834304022a3c39d8a951ab223143b28b1d115a2324546876b0ece29d454986310c6e0be46a94b1d918a0e041a18201151e1cec6ad8a94918b35644628a8707022eb439d8a95068607e458e8d55115a358c54987b305f2232423f80c1115e04ac1f8818b03b618c400f824e9ac70e041a181df04022a3c6938a8c9ac30f244684d5f87920fd454b8d5d8ff623426acc381175a1cec54a834304022a3c0a78d551ab6121417c8d589ab723dc6acca931aaf1d9c6a74d55918a2a1c1c0873b152a0d0c1008a8f163a121424082cf05f22a4c1fa8839152e22b4692ca8d0ff621c258ec3811a4923161c08bad068607f439d8a9504022a3c0fc81df0136026401f800f163a29d4462876b1a9f22b454648c587022eb4049834303be0804547873b152a07f40fc809b007e02640078b1d003e353c31388c5117a22b44578a8d0e161d24419883910822a4c54882f91132093c40981da918b23141198d53890a11fc095818a9a9f354c46488f7115a353a6a9c7ad0f66353e5468d4b9a4e2a4a58ec4df0f6e18ac58e4d398c1e185430c8a8b14ea23e45d7c7b711912c766a788c911ee22b45498baf15191cee1c0834303f207f45d688b90e76183c58e8a8715b6185c30d8a7513c6022c00d8cf9030e003c06f803f09a61724294823308fa34d61f783f300d92c763078093013602644f1803f001e188426f8a8b0d7e181239dcd35150e0e041a181fd175a026c01f81f90132003c26f809313c6080454788b903be01c42238d4b14ea007c3ba8d391066168c2d4874d0e92181438587130c822394471849f151a2a44368814b096222d44288a1d11621cc439d8a9306da2a5c12782cf05e621c4439803109e6042c0588b4b163a05da69cc3810686077c1008a8f175a026c0fe803f03f2026400784df117234e43a4870b0e262a3454885490fc21cdc24f4d3987020d0c0fc8bad0132003c0fe809b007e0804547883910822a4c54882f90a9234e43f0880d101e22da6a5cd35150e0e041a181fd175a026c01f81f90132003c26f8201151e352c3b28ae70ed20be42e58a8d095e127c29085a31812151c312889b11e22a2454587eb152e354633988ce9a970e041a18201151e07e469a8a8703fa2eb404d803f0132003c26f8d4f1172077c3a488331a95353e3858713151a2a442578d4d8a92127a6a5c381068607f45d6809b007e07e41008a8f107221045498a9105f21ed42e58d39113e226c478880d116d35262d48d4782ba00fa6a1c5df151134d61c0834304022a3c6a187751a6a29d26a1c3810686080454781df175a01c469a8a75098e1d2c69fc8a30bf534d61c08bad068607f40fc8d351066080454788391526210454882f91a7228742f588b900e21ed469f89e31a8a2a2c31e836d1a85351647d85d5113d350e35285fd097e35040b180b10dc600442d685289a83121423e88f107920fcc1f88a9711a200c43f585d1113534fe3da8381175a0d0c0fe81f905f234e4045801b19f2003c127803f09a634cc2e5852504ca12bc0ed4d3987de2c1c23e83bf02aa0484132803f1a6e00c440887e09a6b0e041a18201151e07e40fe8bad1a721d9457387690eea0be45468a7511c61a9469a8a8b030a23ec2ea8d3d9056228269dc4af0a4d34e61a181df11c61a743558a890e921d343858713098e2a345488a751a7200fc0808095078e2ce43364d398a9619b4081800f095e2bf269bc53f0a9200c400783f301ee0f0269ac69d0d4a1aac5458a8911f612041f983f10062174c34487049a670f1c1df8125163d34c615d82c108fa0fcc58f4bc1869a0d5450e83ef08f917d63a4874d114a17d419c482b90462f02414c829005e20aa697c36706aa29842178a349a5b13344b68d2b93a62662694c7270e561c3c2544d278e1620e43a44d2591ee23e45498a8b18d22e4441c8413151e348e10083429a4308046124d1f8efe321a68ec30908460eca68dcb0511ca346620b8a309a2f081c1a5443f89b61d7a21ec43f007210f268ac4c70bf9344e49289cb12a2247c4e9892b11ce238c15b842b006e2e8c2c981731a2301ec2fe4d0f8cfa234c08b86de9a1b10ac685c6b511cd342627385990b4e226a683c43b1691341634986950061340e3508c8e9a0300b4017840899ff057c2204cfd8b7620d43b887ef10dd33ee3b4874a99f3) (ReplayFast.packedGroup 6 0xcb42f5847d02c622b454a8b1d06aa35b4127824d035e07440ef831706360ce408d807b00fe278c02f8181127600c44e88557124600a41f38db48ec31d8454749358e7628d41968a8d1abe24d41e483ef07ea11dc50e8a97060226646b5ca9517820c5c6b581af03be093c19c801b161701ec4f14999951a23dc6ae8a92926b2a346af8d3b0e7628d419685eb09da11f40b18dc1152a2c746b6824f049a06bc4cc8a9311e223ec54b8a8b18d21a945d18d0d17220adc37186df006e19ec49a8b0b0b7d26660ef816309da08546938a8f03fe37144f1807b06c202c419c8019114a229c48c87290bf217ec4e986b3091626642674dc59a7e05ec545803f0d4a136c63e8a9110b21d626e0ca8d1abe23e46e18d909abf1ed45498d5f0e7628d419687b7152a17ac69d8b1d0f6a2a4c3d18a8f08fa058c6b88d6d8022006c4f1807b06c202c269dc73b065a17ac69d84751ad934ee39d8a351a7622d450e83010f5e01c419685eb115a2a541aa833903be09346b5801b08fa053c0504d3b9a7611d419685eb0e7635b666a8d6d014534ee5468d3b065a17ac6e3873b065a17ac69d8dc5152623ec6e04dc58e760cb42f58dcb152e219c3fd88fd1b8a006c319818701be11f469ac0511a69372e1fa8dc988fa33540a780a29b8f2a3439d88f711da2a4c54b87fb1b863716050814f1ac211f26e1c01b049e09344578dc29a7334e445789e30036093c1268dc3834e076c14d828f077d37066c188331a82053c23b8cd5014536fe41c88f91b0534ee19687a30f6a2a3c5498d3b048635c641c8d8311e635c43fd8a969a771ed454987a3151e1cec19685eb1072360c4798a971a761fec050815d029e32b46b8866f0a3a147c3804d3b8f6a2a4c3d18a8f0e7628d4223801b0c6634ea6c1cc6915150cb639d8a35150e0cb454784dd0f46360c45a88ad0ebe1d6450e8a9503be20cc18083551b330ce40388d989b072a1c1968a8f09ba1e8c6c18dbe9b7711fc24283f31b3b054c0c54d83950e36741968a8f0f461cec54684dd1b820be41768a931b76360c54b8c551b01370626e87a308fe12146bc83ef07e60fc40a7809d0316002431281db0c0a091c35f81ff007d3676543832d151e13743d18d9d1b7f183462a8b829b3b367423a82ed150e0cb454787a309ba1cec6dd8d7a9b7b077c19c4dbb8c5a006c0488529007e36862cd86049b3b2a34543832d151e1e8c26e8d791b3a36dc6d08a971b762a4c47d8d91079211dc62b8d41109e2a426ddc867152e23f43fd862511a2182c1e486ef08f936de31586089b3b2a1c1968a8f1af21cec3d18d9d152e36dc5498cd71a8211f442783c91b73315c5484d9d87ea36726dbca970ff623441e48d9d99ae11f26a4c7a309ba18ac3af87590c0a07fc6a44d798f461374316801b049a14a40ff86090c0a02442cd803e865b2a1c39d8a35042a0cb46bc871f0f5e22d44568a1d152a0c041aa8d9d1b6211fc24082cf05f20bcc549883910e616b46ac89e31b1636d64588a969b170d5441c8db30602239421584291b1536ce0f687170e9135663d7862d003606046ac852a9b630f241fa83f307e20c5c54b8031035e12cc4688daf8fd61cf26cec8ad0e7628d42768d9d059e0be4549883910e221cc2b188b11b5b23f436888e311ca2e842de814b08522c3a6cec7af116a287439d8a35060222b454a83551b3a36b454988fb1b220f241f983f1062e20ac01881af09661cf26d6c8ad116220e443388fd11c61a745cf4d9d8c5a006c06d80dd00b211ec18d81af049d35e65468d791b3a369c54982f90f6a11fc6d5c3c907ea0fcc1f88a97006236a62e888d10fd622826d3c8391b022a5c1fa847f09020b3c17988710fd6237c6828da39ac60f026cfc7b70c5623226cecd79151a0cb45438d9f1b3a2a4c17c8da29b4b21044714da3952623ec54588f1152e36441e483f308ee0fc44698c57006235043378673152220cc5448b830a8a198a587cb0f006d36766ce8a8c9b430fd44798d909b3f2a343da8a931b3b20e45db8d9b897e36665c1860c9b2f1a844714d9584da0efa6c9c5a9007d36461e08d6308f9363e26a86089af32a341968a870c5a006c06e817b1af218b400d80dd0e761cfc23d84771b1e1ed4126824f034e084c16083be9b1f18b400d80dd08f61cec51a84471a762a4a6c6c8b31439361e2bc85229a7720e438584ed042a35c43fe87ff1a4e2edc0ef81ef097e09140d787290942122c2548523132616b44e8887312e20b7a596c05307810cb639d8a35150e0854038832d0e3e1ebc45a8a1d060222b454a8b2d06aa0cdc19c842b0852077c0f68d3b13c6360c54b8d87059e362c17c8a929b1720e4438887310062e8401b892d13aa362649089551696070402e831a9b0f11fc1238d85879235f60d783169a771ebc048862d00360234126824b05da071c01f800f09b234ea596c7af0e7628d445a8a1d060201c459689e306a60ce40ef8d6b1af7335404e8d6d82aa0f02596c8b5143a1ebc316801b115a2a541aa83010672077c126824b08f606bc59680de9ad70f2423a8d7a865b1cec51a8a8d0e1635b454a8d6b1afa278c1b08d83152e361454982f90f6a0cb423f814f07920fcc468818b0fd617544504d85907236026c1c3f5090233540a7809c9b031fec43888d1059e0f2423f4d7d9ad62a3454380910036))) (q (ReplayFast.packedGroup 6 0x20cc6938a8f1a97137461e4d27906613b4420883915222a4c17c87b51a8a226454587eb101a203c5468a970e163784454491b816202b400c805b1236242e4858006933b368c241499590e221bc16f855f12e612a44de89948ec31cec51a832d071a28741808399152a0e5c4f1834d09da111c10a899d151a1ebc693861b00f60ce419b82b308561d844718d830d6623ec479803715262a5c4958daf13a6200c400896d1b5a0b7c439476183be1d82693c32d07322a541cb89e30e7628d41c68a1d08f211c41a6899d151a1ebc5438d27060213b410a8d71151e352c54988fb1516188447188e50d521a9c21480371ba224ac19989d312320064057805b16621c543a384931151352e54684ed088e22c46a54dd18672366e3a680711b35352e54a8db306022a5c6c588e5055236bc4018d4b05be27544b74daf952e219c4378dd1119d366619c874d1b1301c425f860a9ae31ebc6cc4d4b90063622693c8331b5e2a4c6b88b2f90662104548880d0fc6099444d826b0ba2172c0188b2f007d2676196834d07322a5439d8a35071a2874180839713c613b46a5899d0c3601ec19c83371a4e360c47d88f31bb62a4a6efc2df121b00a4486896e9a4f077c03d8761906623842fe84bf0e8a1d824cecd4b065a0d3439d8a35071a28742388479060213b45438ddf152623c447d8a971516378c47288e3085210ac34e86a7006e24bc4e8899d1bce2a3c26e860d00e2349c19c4de78e161d1c4548de5892613326f1c8331ae220cc276870b1092212c42088a9152237843f58805100e226c2e885cb077e09ac132803f006204dc0858b1a9bc32344467872507d20f9c33d848f132700a4254892313a2264a6efca871a960cb41a683990e7628d41c68a1d08e20c042768447042a36bc6ed88f3151637745af8a8f1b3313746cc8d2783be1d7a5afcd2703de2d7c5db4ddd9b2e2a243f68a91077e09945c18b230cc62cec3334ddb90ce2a5c3fd886f195a37462b08dac9b5f20cc41c8d7197522a3a6b6c2a9054e0cd26a5c32d0e7628d41c68a1d06021e8c3da8a8f15261c2c6a58bb71072238c2f788a89a971ed454987a3151e0cb439d8471072e2a1c5db8839097e2e0c6bd860c9a5b09ac1df4b5f8e162d34392887110de06f424582df0b6634b249ac1af1b5d0cb639d8a351a9622d450e8dd113c60d4c18087af126a0cb44568a9516be35b40b18db109012d7e27682151ba2278c1968d4b126a22b454a861b0e7628d445a8a1d06a601ec18087af0672077c12581af062e0f2424081630162006448c89d312560cdc1598ddb05f22a4c1768d71085605fc5af4ddb8e7628d46a588b5143a37444f18353065a1ebc49a847f090a0f240b18dc11ada22b454a4d6d8c3635b26ecc3c9077d374649a8d351516006c39d8a351a9622d450e83010f5e0cb44568a9506aa361417c82ed05e62a4c6e88dd9030205ec018803f0966170c29284db151e20e46344dd9890234ec1e480590631361623f8d85049d375e35a88e1006e0cec19b892f0616374e4e8895f03e537164538c889adf27544c84d3f9b46120269ac01b1a6a34fa6a5ca8d126a1cec51a832d1a96278c03d8d6f059e0be41798a931b8a2a5430d83611b4e2a3c3d18d710bf636044388a970fd6372e1fa8d0511bd17ee419875b0eb2077c25f8339114e17ea6e2c73b146a0cb449a87b7119218c454582f91526372c634883310721d6c5474d6f8e7628d41968d4b13c601ec49a847f090a0f241f78163143a0c041a98d39152a186c18b83391ada06bc6b74d398e7628d44f1847f07de28741a9848502c60f2403d87b71a72370400880b09a9724d41968d4b05f20bb45498dcf1ba234fc6e98a8f0f46371424083ef07ea22da6eac7ed1521374e41c8d829ba324d46e7801b065a17ac0388d3515b6360c6b888390f462a3a69ac633030e037c69a84809b9f1edc31b88c89a97006c54689350e7628d423f83c907de28741808dc3152a0d5418b81af049e09143d187b503be352c5474dc38f6e370a6b5c83311c235aa6e6c4bf0bf936fe029812300d935ae2fe84bf0eb9357e0d481da9a77006c06a4b0f82c611f249acd3b0e7628d419685eb09da085449a82cf05f20bb423d847515262c3c54687af116a287418088ad152a2c741aa8d5f13c601ec6b8833911e6077c54b8d8b151e1d6c419887110e620046d64d5f916a287439d8a35152a0d5469f8a35143a0c043d7801b01aa016418d81af04962e3c1098b2d001612bc26b806d0a4a1d64016859d0bb52e3e0d583be961f24d417c8a93059e34ec39d8a35065a17ac2768d5f1ad62c745c789e300f635c436888f3152e1fec656887510e234342b08ba10b7a20fc5874d719b0620e46df8a8e971f1cec51a832d1a7624d46af8d6b05f22a4c23a847b05e60bb400d8d3f01aa2a2c47e86a518fa2a446b881df1a4e2a3c0fd8b2d09ae1d6441988591b2e00fc5448b2302022e3a596cb2d001d36fe54586a51b0617f441984bf0eb135c63528d71151e2fa43ad4d6b85f22a4c23d88f9151636fc5478d6b13c6372c5b98c689b9701ec0ef88af143a0c046e3c353067135ae00d863701b9357e49a82f915260cb43d182431ae22a3a49ac73b146a0cb449a87af116a28741808d5f079211dc4568d6a9b830c046be824e9abf1cec51a8935116a287418087af1a76) (q (ReplayFast.packedGroup 6 0x23cc545861d0b7637744198839106e2a3c54887591a4a1d6c27284e302c62e3c6988df39b8e00fa69fc8b5151930b623d8867065a232c47e8def0da217ac54a873b146a07bc53a82151a7e1fec4018a8d116a2874180835511ca238c214842b1be61bf416788730b6200dc496893113aa272c49089bb16961adc1f48c2d11a537ce34e87fb151a1fac1e483f307e2234c2fa8317006219bc0cd81af11521cf4322856f1be3198c5444d3f88f6219c19688cb11fa37bc39d8d3f1ac21bf26f7c83310722a3c3ac875b09ca138c0ff81fb007e003c360817f01fa37a604b816088f707bc53a847b152e0fd44798a8b0b7637a46eec86f1bba37b64588a8c9bd30cb454a81ef14ea18742dd83f5106620e441b8a8f152237a454386a50dc6058c23e82cf05e608cc43a87eb077e1f841368d370ec637ae24e84e69bd320e45478837152220cc1968a9503de29d430e85bb1a4a058c6f4847c9b8f379c1e04d258dc61b9434e86a10cde2a243318667167634ca2fac80311a60c5c18c81c1023a25642fa8b4a96a323444378dc707d20f9c2db890c924f00a42fac9bd124d11ee433832d119623f454a873b146a07bc53a8447042a11ec54386171a1a349447288e308521acc01b892b13a625b46c587fb151a22d43cb8a1d151e0c041aa84c716a217d404088c49b172344438828305bd349630b8d0d0da2111c10a8833107e20e441e8a8f006e1e5c4968931151a27544e587fb1366254446888cf0792047c0bb84f113c6061c23e82cf046621d43b185b7097e19fc66ac6ab0bbe17da278c61700f60d840588dd70bfa17e427888a30e4911ee19688cb10ce23f46f58ded059e11ec23a824319aa1e5c6924cd5865a2a54433873b146a07bc10a8a8f0f721c7c45a8a1d1b16278c3148c0701be335443988e300da16b434e81310e0137b619688cb10ce23f46f58a950e7628d410a86fd07920fbc23b8a1d17820c0446888d3062e0c643fd8803023a2a345a5879712462a3c4e88db312ae07026f5c73b106620e441b8a8f15221e5c6f186fd1bd30bb4119876309ca138c01f8d33078209b46f3c0fd001d378e1f788b68dfb11f437786fd030e335c3034d998fde23425afc6410c0d2cb63398a88865b0e641968b2d1b322d7c54982f908fe12141f983f100620be454383991192376c41988e318d21a743558a8b15121bd437d86630ae622826f0c6fb1141376e44c8579113d374645a8a1c9b8f21c446883e705bd2d7e1cc8b2d11562a5c6cc873b146a0cb454381ef115a232454688af0ff628745af8c69151618d44f1801f06a6371c1e48871059e37026e3cd3f08fd2d7e39d8a351b320e6459688af143a22ac54b88ad151a1fec464832d150e07bc53a883310722a3c3ad81df16be2a2c31a8daf9aee278a5afc5bb1ac22d7c23f4dad82a612126ccc32d150e07bc53a87ad0f421ecc5468a8f1526131c5db4b2d865a2a1c47c8a8b165a31a26b8c7fb1a9d2cb61968a8703de29d447b8a930e7628d41cc8833107220dc5478a910f421d643ad81df03fe07ec4578a1d1aee278c6b88b2c9aef0c0403d8dc69ae323dc54988ed152e0f244568d5d15192cb647c8a8b0d4a23dc54985bb0c2235c40078b2d19aa22f406c81630dc535c6270849d007e1f840bd87eb08fa2d7e1678874865b0e640f78b5f115a0cb454987b305f2232423f84850c4e18bc45783f11ac6359e00f83c71abe093a196c39916be22b454688ab152e0cb40f78a750ff6359c464862718c62a2a6b3c1ef14ea0cb45af839911562a5c4568a8d0ff61e845478d711516189c6b0847f09020bb40bf803f0d7e359a6b8c5bb132934fe167887096bf0cb40f78a7511ee23b447c8a93152e2a2c2dd8b5e992319ec4674b5f9a9e26563fd886e865b0e64419832d0c022a4c3d982f9113211fc44f83f307e215e4018460190660e6441c8837151e2a443d088c9115e1d643ad86270c5e180469984e303f634fc1dd800f0ec30fcc648432d906623dc4768a93152e20e454787a10eb21d6c27284e303fe07ec01f800f01fa22b41e08a8d079235720f7c32d07322a541cb89e3071a287439d8a3506021d8410a844709da0d340f7807b0c360cdc19c81df085210ac5a0899511c52d0635286b3006e24c449589cb13a6254448c8019015e02c402e8176932b186c6938a8f0f4635aa0f7c32d072e1d840f78a8f0f46265454982f91b56120c4ce85d51a8a05fc60a8b40932b0cb41a6838d143a1cec51a8301072e1d844ca8a8703de2a3c3d184dd1ae22d7c6bb899c96bf08bc3af41ef950e35c419683970ec207bc54982f90f6a36ac4ce86250baa2d7c4504d7b87ea2e6c6bac18509052d7e3f58b5f1ad30f241fa88d1152d2d7e2418d75030a1d1c415891b8e162a320f7ca871ae2085439d8a3509da0cb41a68399152a0e5c4f1838d143a1d841808db31af626540f786251b3235d46b48747151a1c5447283331162246c54b81631b160b3c24141ef950e0c040f78dd0932b0f241fa8a9711a21fec54687af1b6107be0f7844713c62a2c4ca8a8d11622a5c6c582cf133926563858bb716be26546ee8a969af71cec51a832d069a0e3450e8301072e35c43078d69151a1ebc6d888e30d3a35ec3034d75897e35d447149958ff6234439283e7091626526cccb831b3135c639d8a35065a0e3450e87610602) (ReplayFast.packedGroup 6 0xcb454a847b0e7628d40f78a75042a0fbc45a847f09022a3417682f302c606140bf8187007e00c44f18da71bfe13c46c088b3152d13c654785c50b0620cc41f883710d62a44278853f150e1afc27285aa8d2f0cb454a847b0e7628d40f78a750c3a1a5c54982f908fe12141e483ef07ea0fcc1f88163143a2a5c018830106aa37f418b88d10aae0a246b98df911ca2e8c4af4ced99da00da34bc73b146a0cb454a81ef14ea187423d85bb1bfe287418083550d2e21bc43982cf1ada11fc24283f502c62a5c37186a71b151a5e39d8a35065a2a540f78a750c3a16ec6ff8a1d0da211ec419883f107a20dc5488d25059e0bcc43a87eb0fc2362c54b83f511be1204096857116461a5a6c5cd731bf2362a692c48502c634926ffc47b07de11fc24082cf05da0bcc4398875160e20cc41b87eb029a0484548803f006214fc3f04dfb852609c26dec6d10602278c22385bb10de21cc16782851ada0b7c4b789d51242344c54b83f51339344e02e8b4a99530c0423f84850792061c18b89e3003e06bc03d8dbd048924be2638ca888f71cec51a832d152a07bc53a847b15260be447888fb152e2a2c497834d072e0e344f18a1d0db71b6c48fc61d1bf20c046b98215123e239447184290d4e00dc49689d5124225546fd8b5111a60f9c01485630ace1b9427f80a901560ce418d81950381247e180861d1ae62a4c6fe891f0d4e162c2c986dd09fa23340558318923f0c046ee88330fd637e45498037125a24cc4ea89bd124227346fd8b51151a234c3d483e7113600a42d685670fee1b7427b884d11c21d1419a46db9ae637d448f89d312561b6c47288e308521a9c01b46db8c3a37d448f89d31256233c1808d73106637f46ee86db006e21242c98a8f09fa1e740548dbd0eb524be39d8a35065a2a5423d8a9311e22a5c0f78a7511f62a2c30e82f9088e24bc5438c690d4a343c6898dff143a0c041aa8dfd1bea058c5a88c8d08f937fe23d8a930e7628d44788a97065a2a540f78a7511f62a2c30e892f150e2e4421486a51a1e111c6898c691ae60fbc5e788b502c62a345d186e31bf600dc2da88d1126600a44de8287139a2d34393870d109924be39d8a35065a2a5423d8a9311f62a2c4788a9703de29d430e8d7305f237fc47288e308521a9c01b892d13aa24844978a1d06020d546fc8df516a2234c1f380290792158c23e81630dc92d4633d88cd00520a2418b492f85f21cec51a83ef179e22d45a88b07077e2a34162814d125e1fc401f8851152137fe39d8a35065a2a5423d8a9311f62a2c4788a9703de29d430e8d7305f2111c4198b51143a0c041aa8ddd1bf237f40b1847d079223444698319062e19ec36d82890052247c49289d3139624ac4a8803702e6164c05584fc9bfb18746fc830106aa37744198d73042a2e8c01b892d125627544e98921132224646fa87eb1bf62a343d4889b0b5a1b8c37288e10cf6233425583370632029c00a44ab89fa13fc24584aa9bf7201440380289bf319f46fbc3e911a537d646888cf07d20f9c33d80289bbb0adc15a83349ae710ac5f1c6a911cd2d4654582f90e7628d41f78bcf116a058c5468ba3125e1fac3f88a91077e3644132826d04d605ec6b9803e925f0fbc54588cf0cde19ec3398a891b222c1c1df817b1676040c12886630d3a1b0c473803f085210ac1358267006e2a44007892d0e1a12244ea87d5134614ca23dc73b146a0cb454a81ef14ea111c10a847b069a0e5c1c689e3143a0c044978a8700f60cdc19c84290856077c5f186d111e62a5c02e8d8311c62d443598d8b95ee2d2a6c1c42b085201ec3118215107220f454780371ad624c43cb89cb151a25443fd817709e12f8e03d8a950c462a2c6c186a5106620e42fe8be3151d24be19681ef14ea11ec1cb89e30e7628d41c68a1d060211c41a68447042a24bc4798a97161e30b6472842908562d44401805d1696247c49089d313aa24ac4b7803705be16c4439405d80ba0fa418c4b0f871a20e46f78a8f0f2e22da497ca950c46219c54588fd0b7624bc6ee495f88522c6a497c5bb06020d34419883f107220f441b8a8f152234940b38037125e27444af8b0f0eb61d640ef84bf067202a427e4b0f951e0c041a68215046e1e5c3b18a8d097e13f405480ab06720c6c0da81f288f71cec51a832d152a07bc53a8447042a30b4543847b161e23cc54b8d0d11ca238c21486b3006e24b449589d513a624844b68d8b0ff62d2c54688b5143a34de18083551a630fa46eb88d2961f2a5430b8867151623f42dd86a507ea21cc37182cf161d11ee39d8a35065a2a540f78a75185a2a1c30b847b106620fc41e8837152234c436888f3152e343401b892d13aa24844d98d37059e0bcc6fa87eb0ff62d2c3f08a8d021622d40188a1d0ade0c041aa83e91afb35f439e4df591a221d4467811f0b6e19fc01486ab0bbe0a1c1f385f7143a13bc45a872b151934de41e883f0e7628d41968a9503de343401b892d13aa248441c8d37030e11f45e083c907de23444698a1d16960c046ebc11d063134de53a8617042a278c00f807b06c209346eb81df1912229c19c4d31906e2a4441c8a8f10660cb454a81ef14ea30b4543861708f6219c54588fd0b761a941fa86e302c611f416782f310ea1fac1df87e104da1d6469b8dea985b11ec1968a9503de29d46168a9707ea)))) (q (q (ReplayFast.packedGroup 6 0x1d6a36dc2ed0db5360e09084808c0320cc0f787650e7628d41cc8601150e20e454788ad0eb622bc54681df143a1df453a8dcf1b5d35a63c3877d139b353c54a486983de11ec4198765139a0fcc1f880311bb62a4c4348d689a732a1c4568dcf1a71273623d883303de1d9423f848307322a544e68a750eea1e1c3c08a8f15262a346ed8899113e20ac0c285d71b0316643ac49cd83de1d94419847b08fe0e5c4e6899d1a8a2a4a4e6c1ef08f611fc1cc8a95072e24ac1c68a1d0e7628d418089e3069a1d944ce8def150e186c03d8339066e077c6b5492b90661d945478ae710821da444c8a91101a2a3223dc83303de1d9439d8a3508f62a4c17c88f7152a24ac1e483ef07e611c423b83f1143a2f040188301139a29d43c08a8d1056226c2ba8d7c939b20cc6a0492b88f62a4c4788a9711ee2a5439d8a3511f62a2c17c883303de1d9449584ed0f022a344e6834d071a28741808d731bba35ec5978a909af737e44228037125a275449089c31be92cbe40687e111362c5e2cb856d0bad27360f7847b152623dc54a892b0f022a3447d8a8b0c3a1dd44788a970e7628d417c847d116a058c50e830106aa37e46b98ba31bba00dc496893313aa26f449089cd1bea21344e1c7f90fee00a2495ca7508f62a4c47d8a8b11e22a5c17c883303de1d9439d8a35162e2a444208847108a2a3c3c7892b1136270c5c781ff1bf60efa4e1c24d00363642495c2f9165d1e3e10a838d143a35cc01b892d125627544e98921138637d43f8878e965f247c0ff875d0a16093258bc83303de1d9458b8b2f151d35b60c08d90965f0efc135891e962f11ec54988f7152a0be40f787650ed22cbc546447b906607bc3b2847b05da11d441c8837151e2a443228a950f0e1b6c53a4b0f895e127a48fc75b0eb22e3c2fd46db877e09b42fd87588c8b1d943ad8759171e124c2fdc4db09ae37ca23dc1ef10d235a441981ef0eca1cec51a8839151e11ec6f788f9150e2a54322834d072e278c30d85fa8c8b07bc4198839151e11ec47c8a950ef62a343c38a750eca37bc543873b146a11f445a8dc9030e287458e89e306aa17ee03d85fa88f7219c0f7847b152a13c647e877b1bd911ee0f78765073211f43ad875903fe11ec249ca750efa353a23dc4db007e05341e0432d82b20f02117c5df150d07be23d873b146a0cb454a81ef14ea13c41a68397071a278c50e8623045e2a4c17c891f0c8a2a5c1fa848302c626746bd818502fe2c5c472842b0925191648f822f15260be41968a9503de29d4278839713c60e3450e873b146a0d3423d88e30d3a1b6c545864507920fcc23783f111a600c43378af78ba61c12322c73b146a07bc53a832d152a13c41a6839713c60e3450e822f15260be448f86db1516188c472842b11c60c0423d848302c606140bf8493161e2c5c54787eb119e2bdc3228a9089270c046168a9117fe2a3c3898b570e921d1c2498333098a2cc4692c05b01591916337869d0e262d5c3e786451a2714b46f84c2d90a6214401f4b17913a22642e985cd047a00c401f825d05411b6e36d8a92923f08bc54982f909e20e5c23d8833123e2a5c1fa8483133a35ec44e86f911bd247e419822f15260be41968a9503de29d4278839713c60e3450e873b146a0d3423d8b1707920fcc1f888d100621fac48f889d0ba62a2a58bc833045e2a4c17c84f1071a287423d832d152a07bc53a873b146a120c0b18dfd151606140bf8b0f151e210457b8a90961f1e7444f8ddb11321734018803f05262c5a57bc5f5113a0efc2e9869584ca00c22fac811102600c2117c1ef14ea13c41cb89e3071a287439d8a35069a11ec2238215045e17d454b83f51b7a2a2c5878a9115ee061434a848311be0b3c3f58870961f31f4472814b161e1fb46f64b0f860221c44378d6d0b6200dc49589d312da0b7c1418281062d2bde58488df1a0a1a5e13283be8beb0c04616422f89e20e5c23d8833107220dc5478a910bea2a5c34b8241045e1d6a34bc3f5090626740c28b090fc6237c1328d048beb0cb454a81ef14ea13c41cb89e3071a287439d8a3506020d3422388cb00ba171454585f5161e2a1a2fac07b066e0ce40ef8d828b8b20f441f8d8b1ae62bdc6fa44f188f61cec51a832d152a07bc34b8a8b09e22a4c17c847f090a0f241f783f507e60fc40c38a1d152e00c400f830106aa174c46883171b0a1fac0d787a90f3a22741228a8d151e20cc0ef87210e9113c634b8a8b065a2a5423d873b146a07bc53a85c5143a13c42fa82cf05e621cc43885b10fd62d2c6e58a9696970d5418088e5085210ac01b892d13aa24846988b4a9953047446945f589e21cec51a832d152a171450e835506021a5c545847b03de085423f848507920fd40c38a97003e36046c288d1151a17d43cb8db3151d13c62e28a1d0d2e2a2c23d8837152232a417984f1152e0fd4682848111be26460c28b0889e31a5c54585c5143a32a417982ed059e20e4547883d107e1cec51a832d152a0d54180847b03de29d410a84f110d61fec4008a8d0f2e37bc54386171a1a00dc496892b13aa274c49089911232344c00a84aa89e320e441b8a91106621d446883c90902058c0c2817f030e00c401f89e30a7e13c43f08817151932a641c8a8f0e7628d41968a9506aa11ec0f7847f19520fd45438def0f2e378a2e2c6971516) (q (ReplayFast.packedGroup 6 0x2a543c38a93109e2ffc47888fb152204dc54b8a8b11ca238c21486a70d4200dc544892d020227545838921143a37d46fc89c2887f028453a81ef1a9e1e043be8a9511ee2a4a11ac1ef0eea1dac4e640a1887e028417682f907de287439d8a3506020fc41f98031079211c407e81ef0eca08d454688ad09662a541aa84930b4e218440b8d7c892712cc3af8231044e17ea11ac0a105f22a4c21f846d09e211ec0f787650ef62a54464863109262a2a050c43f09e207bc3b28869152a0284546877b1b562a4a050c4f108e221a421f83f107e600c41f78a1d01fa11ec0f787650e7612cc050846f072e278c51a8a9506aa1bf411a85a709ba00fc5438d39163a173c0ae88e30e0a1aac3c7c689151108d6259875f045208d42fdc73d0af21492050c4f110d212142fd843f07de287439d8a35152a0d541f883f3006213c4238847b03de1d9469a817f0b9e028426e86250a4117ee278848508e210fc1f9847b1a7213746bc818b1b76053c306443f83de1d9407e847109e210fc3c78a9505f22a4c3bd8b4b151910fe07e847109e2120c0f787650f1e1cec51a847b087e0d341cb89e3071a287466b85fb1675335e5ff8c0d02a62c745e0c4dd0c192cee2788644887f03f423884f108fe0bb40f787650f1e2a5417c8a930ef610fc546478f873212044648dcf0c62368a278c4f103de03f423883c908ea0fd454b8b3b0e7628d454a847717821e3c54683ef143a0c043b28db08f1f2a543bd8a93109e36e2278c4710e7e13b407e847b03de1cec51a84f110ce23c447d884f152e2a2c5488cd711ca238c21486a70f1d335e23880fd17fe0be423e817b1b211bf61c68a1d072e00e41648b5b0143278c0508a3489e311c459d8a9503de2a4c3bd8a8d01fa1d9427885fb0dfa2d2e176843f85e62d2c1e083bf19ae218413881fb087d335e3ed885904da1cf401f84af1bcd17ee1c68a1d072e278c39d8a35152a07bc549877b151a2d4423880fd08f61d945a083c1077e17ec430803b0b92136c21f82350a521894050c0a1163917ee1c68a1d072e278c23880fd08f61cec51a885904da00fc2fd815902aa183458e4b41858a0efa37ecb3b152a1cec51a8b5108f622d423e8a1d030e278c66b86fd163b13b42238215150e2c7403d88e30d6a2d0469ec42911c92d2e0e382270bf61d7a278c4f1167723e423d8a8b08e2180448f499d87820efc59d81011b26198a4ccc01b01bd124e315891e88e307bc3b28a8f08e2124c1e483f507e60fc454b803113322a54573876905f2174469e8a8c93331d946ab8a9305f236a237dcdb91519124e2388a8f03de1d942498a9515ce1da417c8a8d09063594322c47f072e2672249c399133211fa238c73b146a2a3c07e81ef0eca11c454a8ae70ed221dc5468b5109260f241f783f307e228740188301096635f2249c47b03de11c454a8ae711f62a3c3b48a8d1a7203f444182f90e762a2c07e847b03de1d941e083bf058a124c1cb88e30d3a1a8454481030202027401f85a70c19124e23e8d91003635640e8824e88e32a3c6ad81ee81fb11ec0f7876508e203f453a8493151e191454a87870f022a4c54682f91132227c41583f30906061469c8bef19e9191653a8765073222b44648a8d0eb21df454982f91132227c24286fb0b3233d2249c1ef0eca1dc43ba876b15262a5454682f911320e6441583f308fd03f6238847b03de1d9439d8a350c8a0f241f783f5143a2a5c07e82f908da2a4c2498d41152a2ea454388e30d662d2c4684d419b3e373c54389e30eb6077c6bb40fd8c8a0fc41f9803108e211ec0f787651bb62a4c2498869152a1dec5468ba91a7212cc3ad875903fe07ec26d84d7007e003c0bf80fd090a0f1c1148271102e1cf269cca8b123f31a454348698732367c69c464583de1d9432282f9123e124a322c47108f607bc3b2847f07322a5448f84830eca2a3c573876911322a344068a910e2621a2238c1ef08e20be41768475152635046a48a750f0e191454a4d4983de1d946a0847108ea247a6a0c47113330be4249ca9303de2a3c5738767139911c623d81ef0eca124c54a847114ea1e1c3ba8a93151e23ec54588e318d21a743508a8715122fbc3ad8759133207fc0fd84e308ee00fc00781011bd12d461aa8dd09333238c63486a1150e2a245f7875b03fe00fc28ac101078111c639d8a3509262a540f787650a2a0fbc1fa83f308e211dc1f88a1d178200c46a08a9513322a5c1e4876515261dec5468b511b322a425a8c4b30792205c39e875b045637024ccc765151e2b9c3b485d1151a20ac44d45158a2a07bc3b2891f8eb607fc48f44f1952a07bc2788a928db71aac54445158e7628d42498a9508f607bc57388f111f62a5c5458515069a0e3450e83011bf223944718d7308521a9c3508037151224b44ea89211bea2d443f588d307ce00a43fb8a91077e1f8459d83c08a2b07bc5478769151a11f4573847b0eca1b6c548871310d2226c2e8851490d31fac4158121078609443e8451588fa226c28a81d11ada00c228ac24f0a2a1cf236dc80d077e1f8444d826b04ca165c2e8803f02f200c2249c1ef11ee2a4c24988ed152e0e6447c88ad1b8636441e489988c03352426e8db688f707bc3b2883308f621a417c82f31526180454a8ae70f0e1dec53a8a8d106e2a4436d83f3006212cc40b873d044e) (ReplayFast.packedGroup 6 0x1a843528a989b470c2419a4d9f8b3616942944d91882a362e1e884509b0b09b46994d818b7216cc58d4d7f9afe27e41ba89da9aff0d841af89d69afb126c3354d7994821fc451e4d7786ea004c1124d6d858a0b240d64d69840a1d8a6b3c5f50fc1359601e85a10fd227041374d5f8f361d62697c5a509d5310e3898c429a3334646974d5b882e108c5184d1991ce32ec68c4d599976290c63e8a409aaf20d43e74d4982b204126a0ccef1a6b1fc43924d2f94922f6c5174d278e1a1c9266bccd7159a1fc455f4d1594aa28fc184842307611b2601c86cc8d8f1b2401d86c699f721f444387e099f333e467d861d0c4627a267dca790c42278267ccab713e6187c5414ceb8efe1e245604cd78fde1fec55e4ca381320d1262ac2fd05322ede14687e293ab00b408245f38be60ce24e9c7e1138220c24d9c1a9136527460dd8b5293970c0c1b181bb062d27162a6849e93831f8414987e8937b05c41b7845893670a3c0ea4357861210541ab8b26935f06e45a64601860218024d5c767176d26362178b8c8b8b0ae42e24029931a00a2003c98d000d25d64c68974806f26f401b4913937a244a4d1c9bd1355254e4de8952924b272c492491593962452488c9cb1221243e4e8890e92af27444ab494193a2250249dc9d1127524764e8891c8e3b275438e498593aa27124b2c9d51365258e4ea89a292b727544b2495593aa255249cc9d5127124ce4e989849263274c4b1492993a6256a38ec9c10e3917a64d785e8806f24cc01b4925926200da014c9290051248e4918028922b24940144007922a001a489c913000d24464888006921f243c0034c518c2e3452611c70b19f52f561b28c50972f20d45ea4b5f8e262e5a5a8c38319f12d2e3b68ca2967723cc61149cd851e357a496c56f19d524ae30d8c888c03229418581bf0e4d171614682fe89e305c41b2845288c704cc34d845f805e104221fc01b01b907be2a587e6814302842188433007e117c0f7843f05f22ffc3ce8d81113d10fe54981ef08be02842178a35086210cc01f8413087e0d341cc839708c60e3450e830109e22a2c472834d106624b43d182370ec6166427285a50c7e1c1a278c301082613c454b892b186d10fe54981ef014210bc51a8431086600fc209843f152a180454585c511662874180835511ca24ae2098833106e2a444958a8911ce0cd435581df150e1bf627287628b8b028420988e501422a5c54a81ef08be10bc51a8431086600fc2098833106e2a442e28a1d06020d5449687a30f2e2a343fd8cad0cde234447383c90d3a273437e45c583de028441b8a9110662a5c22f842f086210cc01f841307de22d454687fb0b8a233c473866f0d3a273437e8c54939b166427289c38e0a1bfc0c3863e9257152c3f087e916120ef4348866a887f07bc22f80a1085e28d420987a1115622bc4648a1d060210fc54586350c4e278c07e8a86887f2a5c549841309e107be0f78a8f08be02842178a35086210cc01f8583082610fc54585cd13862a5459d89cd072e0e344f18a1d11ca0c0417c8a8f106624ac693889f113a29d43d487eb151a1c2c39288e7066a0cdc2518149163b01cc59849cd814210c4219803f0b9a0be420989cd163a239259dc0a1085e28d46978361143a278c1f7818716e92c764198841113a17d454849cd87e6061424349c385f20e6445687b3119211c445786350c62007c127824d053a35fa21fc0a1082610fc472499d8302121a21fca8f014210c4219803f1066210454884131722239c21f8a86892716a42cd889e88e322642ce88a082f3104c0bc445f8142117c47d8a8b08e21e742198431007e104c5f7847a88bf02842498a9508e210bc51a841308be1e5c45a8b51143a0c04472892d906624863ad88ed83be0cd222fca930142104c3008a8b11ca02842098431086600fc2388a8d11e62a5c3fd8833106e2a4422f88cf11ce3154337869d11d9117e23880a111e62a5c232849308be10bc2188433007e104c46788e70cde1a7437e88ed8b3e13943f48a87077a1aac2fd46fd8d3a1d8c11686fd150e1aac434ca890e77152c33146fd8c0a1834314809d00a20c9c45b460195260284209860111c919a62a588590fc118060508431086600fc209847b106e2a44419841311ce10fe350843e8b8b136c3d18c5511c9124e456849289e31714472449391f22a2c05088f7152623b454b84710f4210c4219803f08262a343fd849314ea1df42dd84f08bf719a454444f190de2e4462a84e5150d124e209860108f72e44543417982f22a3a238c0a1151e10c4219803f082607bc47d8a8b11ca2e44473883310822a1c3508a91087f2a242a58b85077a1fa211ac01b0a5107be54780a1152620e461b417996ce2a4a07ec353165102860f780a114ea03f417c8d69152503f60508a75046a2a3c07e847b03de1d9439d8a35087e11c454a87870f022a4c546885510ae2ffc5a88493071a287418088e302f20f241f983f1062e20ac01881af114215d439e4179890605e40bf882b1516228435085d7151215dc4ce449381fa028453a8235151e07bc2388a950f0e2a4c5ff843f08f612140bf8153029e05ec5af8d3888e310fc0508a75046a2a3c07e81ef0eca0e6423f8485115a22bc1f88a8d0efa2a4c5ff814d02f6359a21fc0a114ea08d454780fd08f607bc39d8a35087e))) (q (ReplayFast.packedGroup 6 0x2a544f18a6111e22a4c7038ca7107a20e453a8ced151e39cc4a68adb06061b7c0b9810b07aa043458483b504a21f8a46bc47b0d3a1aa435386a5152e2a544f18a8706d6024c3038e490c1e18b4530802114ea0e0c4788a930b761b940b180d51b7e235c333447b88f6287275ec3d911a209fc1d842d3907e0b4a75dc427084a2bd22d7c5af098613f275ccba10b2613f24d7c807135d337e1848cde9d6f239c212842711a6233c36e8e6507b2158c58d4def87a205c42294a059d62281223dc47b151536f61d9864711cd11ee23d8eb31bdd045673286df19da04546de4eb5951e20e45494eb395123ac63398cb49d5f050402580ee9d5b051c09e80b09d571c2c3b687289d43050c750447b88f62a2a754c30307ae32d446885691c1a017474dc67f136b24544da4e038ad219fc4db8e0d005111ee6f78e0308f62802737c3d7196a234433d830319d20ec447282891cdd39de022805e88f73a6c752835106c60da451a8a6113c639dc23d4ea591ce0ac66fc86a70d5232d433d8e0d16322bd4472830307ae0ac41d84de39bc6017a74dc6431d232a541b5830307ae32d46fc83b311ce19ec3548ea09c07380c5004e158cf638524e3c5fd0bee013404146d5884627e420b8425084e104c18183d71d22188465a8df911a233a418c867b0512016c36a8b19122a30e449388e315ea252c49889c71af620f40778809076a06d412c4e9193fa275c1c18e9b0c263a4274dc3d7196a37e44688ce90cf60a246924e039bde3a947518369069a105c2118a3514c2278c73b8a871d36183c70188c91a9e1d943d8879f03762a4c54787fb16993a9e02185e30bf1349658c8d2515e93a6e3528417084a109c1eb8cb51bf2234433d8ea716323a6a753c8071a9d3a966f78ea31b830dac54a4d258d4e39945d0867b1b821b8a36ac4250846109c18186a70d4a1b544928af51296250c58c827f076a03bc73f8d249d3328d44f18e99150d3a8e3218cb50cf637e4212842706060f5c6748e0d1d4206c458c8927076a2bd44b586a704b235ec4714ea18606383418c8915008a252c0774e9f9c1a2c6274ec001000a17a274dc94f15ea2e840b986e28f9b1f3412c4e998c5e387a74bc7b111912d763598b5c9d2b164c2fb4e938d662efa748ce0f14053a3e12c83b49ccb1a9c7324def9bde2872746cd810db93a2e514883914493a26513883714513a1e3cd8ba89d0b258c57a4e8389ba1d8a740c7110e1e242a6f7cdef151539fe02580869cfb0b3c2424e7b835609ba73cc33711ce2df60388b7c9cef0e6c3178b510126181c1a286c31ceb10d401f4e7381262fae3168bea9ce3139401f4e6f85622c6a736c8df0cce39ae1e48e6981c20eca733c3371bba370c0424e6597421b72731c83914d525a6077896904b1398655f88371579397e536883714dd39763868aa09cb718ac2954e3384c61f8a6f7ce331b9237bc54b4e5782a6120a3ebc013044515763e8855d0fad395600984fe9bdf0c0c5008a9506d622c454681bb0f06393c1e483cb07aa0f4c530831b00b237bc34e86a90d4e39444728b05082610941d68a3515ea33b458c896d1caa2a4472c8a93101e237c3488e57164539663fe85b910dd395e43382f705c6120c23f821f0706077c0c58c0d0695395638687f30fa1394650088b1151a06ec4198df51522389c5478e5111be199c331881d161203d407c854b0fba15340ee800f035a394e102803e9c4f06ec3858b4b1096389a6fac70d108e37d26f7c36b11622a340dd83030f060c6c02c8e4f079629841e983d5079237bc47388e31522109c21288331ca2237c3f5880f0e561c9c549870f0e2220f457a8ced1632242c4a685b90aca016c0b986e09ca3236c59187e10fc6197c2a5854d051a097c131800f007e303402b4e498606105c1e58e489c9f06ec6744e4d83761caa725cad510722b2a724c319076611442788453008a0434168805f127632fa723ccc5152139162d0892c9c6728747198a8a9c871c5438b8af89c83211c4724e3f89ba1e6c71ec84f0eb138de41b8b049c6738cc71b8e3b8d422a2271cc36b1c1b0c0c7064e3794020dac5448a9711ce238c2138425106622c454681bb0f0633a46f783c907aa0f4c1d78a911c421fac40787271526228c41e865315ea38d63388b189c431f8471088de9c6738bc54b4e3190722c12717c8ab152938b62dd861f0db938ae2f3890e9c53105c4734e218a5a3882713c72915ea159c58c4e25884e239a6f7c1bb0e1a0dac3938def19d1388e3c68a7a9c4319bc32a4e1f8126181a70ec7191c3717944544e1983ce078c57c4e178ce238562da86dc9c270b742284e118706383e04983449c1b0f4c705c1b7062d38261128223032a07d2703ca9118fa2a4a702cd5b1b45380e3088a749c030b741b184509bff1e4c3ac4dfd8b32175a169c2d310e537d63938af50fe62c626f7c8e711c621143f987f507aa37a6213842516352c4e38688a89223017c488893c81d703ac5894de39276248a6e8c36919d1373e02586589b970c0c4544dbb9b7603b26e4c8ab152d370e4a08cbe9b8305cc48a89509b7b25340b94dbb928e2bd26dcca0106d628726dbcdb706e20d9c4fb4db793fa0dac50c4db391ce36c620b8a609b5f36bc1af836b142936be4fb835513f136ae65d8a3493970f2c4e54da99b4e2aa43558a9a9b4f) (q (ReplayFast.packedGroup 6 0x2802728c6c11c131afc01f4db19b6238247748a93152e3b3c7638a950042394445887c30f1222c453a8f0f11ca2c1477186af06d62c144728789151a3b8c5448e4f17421a2c1e48eed10dd3c3e3c48f0b1066165441c8f0f0d623c42789c1bb04413c461b587891c722a347278af507aa2c643fe84a71c993c3e1b5869d07562a1c5468a8f151206ec782875b0c52077c786cccb13c53c2e2128f09907e2392781c9e31de3061c1c184809ddb1fac46f4ec79d9e2a544738cbb11c620f4763802111621e24771ca87151a28d47718c9513c53b1e45888e3107a20e441988e7084a109c65d878914ea2a3c5468cbf0c2e3bc477189411d8d3bae74088a8992b061c3148c949c1338246d8ceeb1b622b547768a729c133ba47048a93152a3c0c54b4f078a9e274a781cecf1ca23c0a782cb3b0d163c04333817f020a01545ce4f038d3a37b454386250c0a12fc26e8efd93562a3a728c69d0d6a1acc3558e509df320dc4724e9f9232005a728c36b1c720c0c3c488b115122a3434581bb1c9e0c6c1e483d500b2237c72887eb11ca3934437855f1bd139f61128221054e0b8a704c4ed1dd23b3c5498ef915ae0dac3c488e71976238c2098427084a291c4198839107a32fc57a8acb123a2d8474f89f5002e061c1c18e7d1c113be67678ef91df93c0634586b90e053bf677e8a949dff16f401489ac9dfb239c65d841306d6278c4588a35030e2a341c18e4f0792120277ccef915293bee3f687249df31e2447388e3107a37b4771c369188a0c0c7068ebb1dc637a277bc17f09053bd63148e1e9de7185c4e34ef18eb222c43e14eed882e3bb2777cba10b2213f2774cecf1dd223fc6d8cdb11dd70dac1b18a709b633bac6d88a611ddb0f2c7094eeb95a60dac53783cb1c9e22c455f4ee991e62a5a773c62515fd3b9626b800e9d3f1e241b583031d3e3b8c56187950eb61d640ef84bf1dca04545534ee586d60c0c30d85f70bfa228c24a81b1034a0eb418b4ee383761ff418d872700b63a02770c747114617da76fcedd1c2a30e4716c67b1002233a70ac67d07b6234a0b3c5bb0c3e38b470a86e30cfa059a76ec3d91db7200c4684ed987b2234276bc099001d3b562128427122e37a44e783d9109a3b4e3fc88d09da302a41114ecf821a287273ac4371ce92f5e25f8bd69d9318b470f41e38e2e078c3a44ec1893615bc25b4ea59ade2c640dc8d289d4316e42b3886e9d330aa4111410d821a2a2a23dc92712d60f5c1818ea085632004437410d94023b04086847b1d920ac447386a50d3a3a641a88ea48563239c1b482b09d93105c53088f71ae30f5c4688d7115253a865a98ea11d913b3616c880310e13b2e41f8259124e25aa764c3b503620962763c4bf138d3b066e4810c9d6702541a24eb18c562bfa74fc369188a3a7a700c3cb1c01059e0b38b1a9d4716642ed4e918b3e1542737cec10cc504360868a94940b2d4401f410d9516043436ac36b140104360868e91140a190c36a88e717261aa46fc8e6e9d2304347518eb11d213a8e7518eb289e30f2c2784ec58c2216ec64b81190dc53b0e329855b0cb1068e42281a29d8305643354ebf82e624944a84eb98dc6158436f4e498f1a004c75c4e3584121d8a24ac0751216178445484950bed381e10183429baf07a46d1471d80061342369c3030e39068e0dd87831be904360868a8a822b1e545d4410d88f6043471d8a0111ce105c212842711c604541b48a97152a2a24530862111e238e4549883d188a3aec58c8d810ce21b7208ac8e7082e238c54b8a95151229841b588f1152620f475d8e39022a19d471a4115997628d44718839151e278c54a8ca714ea04547398ada822b239c212842711c620f44928951082e0c0c369811507aa0c62086c47b021a068c50088e7082e109421388e31bae0da454b8a9514c238e44788a930f1220f46228af5163215a42b288b11c9a2a326ebc8e7082e1094213841311c632ec1818a97152a278c51a8a6106d623c41c18a93107a24944a88e0f15b638e4369871d87aa375a369c1731b021b8a0d1ca010da61a9c354869d0cde0c0c38e8369152e2a5471c8e490cce29840708c4511e22a4c3c48e0711ca0edc4198837107e09445488af512b62c643f182590aca20540d881a31d1b1ca45464e0791c23aec43788d78ad22c6238ec6a50d4e1aa434e866f06062a5c54a89e3150e0dac71c8e490cce29840708dbf11e22a4c38e8a3508462c146d18ddd076e20dc0f08af512b6096238ec0930c0e18b40108093070603542358e0e821b11ec0868dab14021a9c354864306061c741b48a97152a28d471c8423160a39245308c45066e368c6ee88f100e6078457a8a93128e256c41b80ef04b20eda38ec6a50d4e1aa41818a97152a28d41b58423160a39245308e67066e368c6ee88f10002000c021804d03d22bd4549831b115220dc0dd871c821b11ec08688d71402239c20b8425084e0da454b8a9514c2188471c88f11526311474648d794021a9c354864306060da454b8a950c4238e47248a6111e22a4c3c48c4511ae239441b883f15ea36044a3895b0dca381c18d81bb1bd9381e1b4830300b602ac07783b3076e0c5412c819d0441235e35386a9084a238467688d6988b0c0c1ea8c4491af2a543c48c391cb237b2086ca0108f6235c47388e3084e109420b8833152e) (ReplayFast.packedGroup 6 0x12a27c2c20d05923e127dbc48108fa224c47e4faf8bbe3eba7dac84111c93ece251870f0e513ec62e68896802b246400a4faf8d5617e27d6c6ab11cd1a7e2ef869f0bf13eae2a588510fc13ea6331813f8b521f8209ec13d027e239a7d3c2bd05fd3e961c1809317593e8e049862917393e86163820c9f3f0e0c0c3847c9f3b077c1a54f9b860e22a27ccc3430696024c1d44f97833e065418b4f958b0e17027c9c6610fc93e4616e8f8f8b7621ca705c3dd1c153e3614084509f1709ac1e34f8992ae07027c3c5910e8d3e1616087e29f0718a43034f818596110a7bfc3e108a13df613883c489871acc26185f69ef7239c5c989be9ef3189c3034e9791ee3a5a7bbc83716893dd6105875a9ee7082c3b14f718cde234a7b7c84519d93db621583370292239a7b5c565119d3da602280ec9ecf0efc16082709db70f9c76d4f65885601dc19b44f989ee13e431180149ec71a844738653082603841e0498387da24544c14bfd91e22ff27b0c6d30ad23a6a753c6351d4d3d7e2c7848d891a14ca6aec3d71ab93d7648a898307d53d6e080866d0fbe0f1a7acc3ef077d2f8e2138be2977b20f45de4f5788ae045c2284f558c5a181a7a9c83d0d4e238a6eec2d51bba21c27a8c1ff05da0b327a7c3d711a13d360fe843506913d2e0de83dd062d3d262148ddd11c93d1e13587e29e8b05b43724f438f0606ec3934f4182b20f0a79fc83316093cf63878711120d3cee41c88709e73131c6554f378d562f6a79ac80f0fc13a8e2938ea30a553cce3cf84e69e631d2c03c8e189e5f055c3364f2d82a60632662c1bd19893cae40c881700613ca6016802b105d3c9e3d8852a9e4b13242658af89e4717542944f21893213aa78fc5d50e113c761e08291078d0ab6156819d04ad3a962de8ea513513c6645283169e23054c0c44f058cce19b4099857100613c0e1f38ed5900e2342761c711060a22a2701c70b0ece20e470187469c9335bc2544e039072238c2c88e4911ca380c0a587670e161fec4378ced122e269c4cf87250b22122c2af84cd0d4a16f2754cb190929392641c87670e161fec43784ef0e49380e1598bb0966322a419b83350e2a01cc03b8b3096a7055404e44958b2211b60a58af48817016c1838318836311b478b88671d9e06c45a9840b152a1254701440b8756232c20588fb152a219c7248e0386d632d4369830307ae0c644688e390da2393c4f18629150e29d47018f111da9393e31989e29c930f5c46887eb1c721b4475485d50f4e225c4198f1111c52d4e23683d716a62d3c54a4b53951a2d4c78b8ecf075611b446581b1081623ec21184131c9200847274ea7830e037a727c40b146a278c1c18187090a037c14b812f081d392678b8ecf0756232c20588fb0baa28d44f18383030e121438482970266103a5a9cb531529391e3578bbe96a73b3c1d5846d119606c420586d11d52029400e8f171d4e3b3a0d8c46d1e2e3b3c0d88ec2969f0dac727449587ae0da472441b1882e2984211841311f6391c1eb83030da20da454a8e391e222d3c3128cb511a231145a988e3150e380c0d884949de3213c3ad4ec3882e298423688cb1e2e3b3c45b88fb0846104c3688a95146a391c778801d1d4e3aa671c8b4e9d4f23ec2ea87a70a561cdc25988a105ee00c40c28f150e1139267278a8c9c8f3c0c51a4c018b9a3002710c6230c322a925a7c369152a29d43118f1111c632d47548e491e1d11b66e480ac87a711b45dc40ad9e2e3b3c0568b4f152e2a541e4836b07a537b635788e2969f2a5c54a88ef082e104c4588a61151a06ec3c18ded11be1bd45a74ded8fd6203c7234b4f89060bdc68249cf8ba61c221d7c2f7090502b654a84171e2e3b3c1b580ad0d3a2a5c5308b3b17360ebc1e9ce4f1bd90ebe54b88ef06d6105c211841306060f241ea83d3075e22c454681bb0f060c6c02d88df0d162a243578ebb1bd23a0439385670e5121363118e54815b0dac78b8ecf015a393c78d452f85ee227224ac61b0bbe17e42fb84950b263aea056c4130846105c1e480ad075f2a5c4f18a3514c223bc77840ad91c60eb41d783d307aa10942138867060602b45a78ebb1bd2245c4e78ec31146179c2f2890b0362069470c884d0a5e1f542b48654969f238c41983af0792211454b8a9111de203c71040ad882e0eac0568a9714c22a2454388ef062b1ae478240ad91c60f4c1ea83c906d6105c212842710ce0c0c368861b1e323aec48b8925006e273c4a8897302ee0b8c0568ea7062a2d3c42681a31e3736d45464b4f8eee087c3a18b4f1c3102b618d80ad0362125278cc8e3108a2a5c5448a9111de1a2c40788de9e2f11ec5004ecb876236c60cb827b04b135c63bd8a088337066c0e0447b9b6235c423d4e8f86d2278a6e0c4810576191e14b82fc88f736c46e08a93152a0f5c181836b196a234476e83171e161b4c40087ef036211ec1d88ecb11c911ee369830307ae30e423d89310c8e3a3a3e4c3b10f922392788ccb507ae23442b4836b0da637a43578e029b8336c454988e71b823c444714f158cde32d2788c83d1c1a0f5c65a88d10da620046f44f0f8cee19e46f44ed58bbe185c65a85f711c6047433b84c709863b52776c505093212da771c77f1dc526fe4df86b69dd312742cf84e69b6337246d84ee38376331a763c8e318fa20e45624db19b62))))) (q (q (q (ReplayFast.packedGroup 6 0x453e14d81daa29b0e1c707514b86ca102a8a4c90b16320c147055147883a29ba8a2c7030e0e15dc2ec5143853e0a7419351419272253a43ccb090fc521de43b8878a14b0d1c3af90a50eb544fe09390be865b057c196513d8592082a89dc00b001212ec01781daa273107447451378fce1f84162826ea26b0b0c137513383d21de43a54fd7873223dc7eb51318b3e12742a7512f8d1a199a896c00d0a9209c2895c54500621a34894c0f50ccd449e3d0875a96b71e8c5ad512581320d2a891c1c71ad9448601c803d09ce447e005809ea17f055485f511d8f2222da88dc7910eb5446607d83c4a22f2d9c5144bf581262fd288ac6bf215942863da90a0a2270d8450a511191f64072887c01b048944362db84a709ed442e0c387069ed3195c32881451ed144263da88a0a20f077c834510585ee121a881c8db0a5e3412880c899112e0bdc2e98d0521ff2dac46f4097812e003a87ec15b00ad3c86790823f003943ee58b8896a1f3022400750f7918222ec37f50f5870a05740af8344a1e70a3417d50f18dda06142fa889ca1df07f461250ed8c564172875c1fb049543a604b80ff00ad439e3138604a1cb08243ad50e382be1d6c3ac85a5174d43864208a26a1bf0a6c1df50dd898e436e4208bb4a0c7210483150d991ce238c32882b70b1e30ba86bcf330eb543564578a1c9a6b1c3469a50d38f6217543188e970dfe0e6c1cc801d21a33c9c2948499182d433e3d886310a41433650b83091429432e2b88550a193296452989fb1a822952863ca53037627ea862c66d0cc6049c08250c380561a6a860ca590ff6294a85fc055020942f63b5876715012cb65968a8aa17742dc3368663024e42e62bb869aa16f165c2b685daa16b10343368663024e15ec34d50b383fa0d0a0c7c18d031e04a400d80daa16309ac69950af825e1042856c4d90c0942ae27590a98a4e14a42ba84baa14f1fac3f08cd6a14b056c5a450a38036093a850c01b0499427e164803ea13b026c3034be786122f9a056c31101593ffe1f08ffe9a831fec5a541b1862206c223dc21508f50436188810c96530d645944cc58f8a350242fc7f51989217642e803d10bd3ffe1f48ffe836308540d850238eee326278bc3111e2d406629d9022a00b1c3480c4e0b86c6382a2d7c6110b5d35962d48d649aef1e346bb49af8eda26ba79cc7711e713d3642b90049cff0e047a64141828239fa73dc2c11cf541762cf905c9fdb06a47f64b5380aa2d4a84dc5270b3214aa601cc03007d3f3602a8fcca133108c6d150978792329284ace151bd1424e18b831f060e017a82dcf0920b54246009836f0449423e049837f068d42360058104a1171a745f650898d4e2efa7fac41d1fe9421e309869ea10b06a40eb50839232005c1114b5596aa148a840c26d0fc541fe03f833898cb07e41a14415801201b2170c41518c90aa6229845905520b8283ec00d097541ee1808338a0f301dc05841958e220652663c77b198d41de42588e5056641a22d9c5b3107a21ba76ac3d91da903f618080fca0eb027c80a4f219e4e3c842945073850a0a2c22c50718ad2158c372506f85060b82836c6a920d7108447350698e161d22833c1dd035941963ff8c38a0c71c2c830c76d1931347e41b8d1ea0bf1a845ed505d893a13a20cac1950e4d416e41f8872a0b3046422950578cf219dc58c48c5898e231282ac0090209414e4738ff3828e17e216ac2d51fe5414602c807101ad413e2098b709a7b20fc69e4e958b2a3a52826c41f2097212c472504987a22342823c5890b2a21ba594c41d165141162a6866295df1e5c57750438ec61d6411b87c2a08314b4331503f8f12321a81ec28508a140ee1a58237068940e608183c4a06f1fc43935035900a233a819c677119d32a61f48ca9063d40c632887c711c540be081866aa05b2e3c105502b885220fc474502981be037402880a299a30dac66850278a523c842955025806e25840f85023902e12c4810c7e10b4e127a80fc42f203e048c583501f916a00ac217837b064e0d0c1df83c1035604840eb822708f9407617c8898a037101c58450198fda1f3a2f9c8a70be5405e5178ce314ad40561a38fa10689404e005806aa02309b43f3500f87ee0fe401845938d4a238c2fb8593099d3c261548f089e63233c469880107b630e22fecee10bee17f442488a30bc2178c798500d8596111401d8860a01715fc09980309c57179471550098242041a803c79b09ba18943ac860510ae39426ddc6590ca2050c0898dbaa00b1e74801c1ff0eb540064028c5c9fff0f5c1f3842d126630e27fec8f105f222827fdc8e5172604f41558af49ff3175447d87089fef00a44e4880897cf108c5828be706693fd6180834f06693fce16d8b1a9fe304cc09383c29fdf04940824fed851e09ba7f5c6ab11c53fa609484829fcf04b40c54ca586aa3292236c58908d93f960ce81f29fc71ad421088e89fc301e435a85f89fbf0e042178d229fbb06d4182831a9fb7026c1a24fd987123f5e3d988c89e8f216c7a34fd58d5638a27e9c0131caa3e5427d4fd1900e0f8c4684fcf909e1f827e6c155013d3f2e3558c7c90f321e43824fc98f3a2eaa7e3c3dd037a0c7a7e2c5df0d5630ca7e1c2d70372087a7e0c0931c3e183431684e89f7f0f947dec67911a53eee35888e69f73026c1a54997932e) (q (ReplayFast.packedGroup 6 0x495413287e30fce152c43152cb82b600fa964c3a5090d321e3f78835190d4a8639892a0a58f196c3f085a910c54b165288c69149d2e1e5c38a60a5870d7c59352c18d1a00c295fccb5257b28a465c8a26a57720dc54952b995223ed454752a780764a9a923d24714514ade7678a4ca56b06b400752b3949a3c5c50e41ef84c607bc01f52b182b6055c957c057001d4ab61eb83d11431375e52e8a471596375c50951ab859646aa955c2010ec54aa67678a5714a629749409036a54f00f422252a58076055c496866ca5470bdc93a52a188262ddc9504efb99de4a8c77d52a1a432103460b800b254219b2951d25d119d4a86093815702091cee39d803ea4db2b049368ad6a53f28f41b089eaa5072cac9418662a53b00fc2d0902ea5373ed452a830307ae1f247a7529995a2291c5658ce314254a5e5488d9915254a5630686050c5e2d4a80bca55202e27ea949ca750c2e2a1a948c56f093612d2947d0bf0cc94a3652e8f1714594a2e5278f17143d3ce65318a5f14d63ce4537528986060f2c1d9433d81ae0cf406f528794da3ed45355285920222743dc52838936003a940d0c7142d43868708a24a4ff1b0c01f527d80aa027a93dc84115953dce28985750bad2bae3d08f7295bf2b7c522834f14e12b7e56f8aeaa4f329841ad8a34a4ef2b0c568870d1df549d6478889ca4e7049485f527191be22cc6808125211a12ea937c4a124214936029924ca49f22bc86a924f021a297266bccd711a149b65648e0315a5275625c84bd00162752935c5130aea12f2934c5751139499e28284990971499653483e11445498e0e482a0a4c317fc273525d99ae4974561525f84ce06b292ecad10fda2b5292dca9116d22a3a92cc8e711ca495e9128839244d495616582c30fc53a366778e8ca4a723ec44e5251a496493e7678a5314aa380c52c524d82460412925cecf14b918465728a83154a184455b524986062f32923ca25143e289c79c8a1aa48b1c4c3a4524395221c4c547524195ae2b545688a13148e2b2c41a8713204548fe5488c43151d48f63928a8ca4772af454e8abb14f6131c5b452398e52331451381bb141948c615081af246148de91a8db7246e2b447da8acaa46f23949178cc514da235c5135235959e3ed45645233a45e2392918ccef11ca1ca4917cabd10822aea90cc731081a4862916ca0b19422aea911c2fb12022272910ca8524462b52763cec721b72b1c5668abf1546488486d522b954e1a9455c5229a44e380c90ad2151539489e55886a5153d489655186a51569488e5538ad11e722b2a910cac7098e2a0277dcad515a23bec5614cef99de2af43898abaa43f2af455d8a0919c628f290ecad118862b2a90dd01110ba16aa90cd08b0cc5485e5688cc7158548563528aaea4271c343945211951a2a445498c531529483e7718a0099fb28cc5218a41147e33f451d520d86022c9a904d20915ad482e5808a60a4132b545688c531585481e1fe8030a40b15d425a52038ac23a6a721c0fb025e0f12598cb31115210a472152018afe1f828ffc03123fb15146b351fb8fc620442fa900f223147e60ad8155078d47de1638442a3eb055402a80a2a3e700b4017840ea3e306ec1b18220a21723ec88551ef8ed241a28f6c1d3071a0c9a0a4c1490161210e0f388430e91273e47d89cea3d715d42bd8708a3d30bb48f3c4350909479617c879d0499478e44e889705720a343d482faa3c312b429291df8ada127a8eec1c521d530162ea8c04a3b71d643b18797041547663c382dd18c1475e0e78326a3ab024401f51d38f2e1d6a075c0e701d5384e1b88e12a3a30b1c10551cf881a14928e6c08b0751472e080803ea393024c1c18348a38f07f41a551c585da09128e1c08f06914706271800ea37f0f8422951bd89ca46ee21c843b007d46e684f875ea36f026c21b834aa36b10dc21a8e70a367138c3b151b187022e028d7c42f078146b610083810f3a429469051ab857a22728d4c5a902be2cf28d3c0990c19469642d8859007d468e44f889705320bea8d0c9571245467e2a69136a33b0df4691519b825606228ccc37d1701465e1048e710c193e5602180868a7714ec2d58575093d13fe27d8f9509fd0bfe126824b052a0bfa8cac375002602ba665c3751995464e3ad8209180546462cc84e6a2571af4895518f90a64636177889aa3170564366518985760bf28c3c39908fe1204179812d00613dbe4238f6ea30b0e0c5d651838f3a3ff28c0c893110e0a821ffc40107fe00c28bfc6670cc603ec8bec54500613dfe20e874311c9235e1f08f7f08a62c0461882851ff6046446b517b87160e2400e517987f61a5a8bbd17713be0d6c4ed517786e60d845184f118e123c4437f4273852209ca8bac78910dd415e1eb83031b7a32d2787cf0b20ae3c3c798c83d1bd93c3e2138edd1e1e33b479850579e163b744738b930d6233b457a90571e6145ce00e8522a2e309a401f516f882e0ec28b6c20703f21f02448c8910e0545ae1f983f1006145a63ca8c02a2cf0ff41fd8030a2cb10bc1a1516391ca2e4c617503d851640f27c6c2871f194586429803ea2bf457c50487771575457e3b48783141545761458f5ca2b70efc1e0915984ca455e07d8030a2ab1da40de8b4d05160c5a8a9c79b10aa136c3ae51518e161da43924c93870e324a81bc70d206d) (ReplayFast.packedGroup 6 0x4dfa9c0d22f11c54dfe817800f2022198c9bec69d26b94dee559937998d22a82101c03f0406497a9bbccef1d194dd60ef923ea6e741dc58d5371951e418e5008a9120c628d292fd25f007d4d1e808800ea4531f8498b8862990f1cc4206446f88de22ac64350dba68e027a364c03d0d913b1e91090db24523b1a981ce0314a549469b890c984120d0a643c73108de12e43d887b70f3e4dd4928937508de1cc425c879f0f6e1ec425d802d081a305c0c68c8726ee4c0c9b990c8a6ef0e149bb4c87a6ea11bc39884b90f3e1edc3d88517097600b4206926b182e06346588765190e4dc49bbc345217e19aa9bac8af08dd4dce78b8a29144a38c450a4c87a532321c78b8a2513ee28641ab8a14990f27ec52a8a591492321c52b4cb1a62e3ea46585371918e0e2c788528fa51e181a864d0c9142d11be398846ea6df12fc5b4536d8d4a38a29b5c37114014da653c8a9b156224bc55952ad91a64ab450b8c3114914c8e9569323142d4d9e047803ea6cb1ae43315363999228629b0c07b19bd4bae52b8a0d25b629024ddc89509092626420871316d2310c47182b30b22052c49289bb13121adc2168bd313fe06c450d40b9868602e41a54e21a5d6388430d8a76a6bf046422c535d91c64d6e5488841151d4d666cc8a42a58b1fbc4384d599ab24b1452b535794ae310c52a535594b23c5c514535394ae3c5c513535180aa003a9a7d22726154d3652a841714d54d1e0ae9346a69728ec3528a36a6931074524534782aa1992962cc7d14b143368668cc925894d167db824109054d0e1eb8b0514293ea62a58fa8a683097c99fc2e905414b6e184835f25b54cf68b892b4a67745c40d6413f8a9604fa99cca510d4a293a731ce6314dd4cde14b840ea66b1b4c74d52738d72199c939860aa66700ec98286c50ccd4cc699786bd260a199a997c54b0d76198a95ac7e3213e4ad2996c3b1028603ba995c3a304890a16439828510dd4ca654a8a870c36278a993c3b507660abc12c5325898e1d32991c3e11491360e0928d82a64308cc23e531da63a29327f4c12f1fd14c7e07c800ea63b0f5c50e531b88fe120c1cb8d62a63346840df527b807e35a4007446fa4f611ba028c051001d49ee60b840d24f6198a97bca8d25ee2a5a98bc7e1058a1f9a98ac2c10ec54c4e1aa836d13b54c465298b0514794c3e471930b1072290c986ccbb14b14c2e52a8cbb147d49ee60b84bb081a00b4017927aa61307dc0d65307838606b2982c03910c633ca981cad515964b845b3530181fe003a97fc25f1cf54bf601f81fd06860d2c1c3927c88df11bc93752fb97d21d8a97cce0314dd4bde5498e03151d4bd63da84b8a5e730b43f052f19492107451752ef82fe3fe2976cecf14a627ec9408eab14a94ba61eb83b4a5b7108c59352d9a2e21f8a237cc1708dd49ee3358d4924e3002489b446f88de49c42068e6e99e703d407f8cf3006149c6616840d0fc147361a58343239a003a866ca6318d2299a7e7c6630a0a19aa760cec11f9e1efa679ce33001d144e67990cc896f0d0c0078203007d11be0c684a10eca12dc60b92db0972145c28987b509761034016866b217e03840ac927b11de1c2446f927111660f242378345143a2a546d792d8a5bb108c51a52d9a5b233a468e8a3d037627e293dc4b709721ed4250876511663b3c96c450582b2493225bc76525ba141425b85130f36128435e86bb0d3a00fc8e388fb24330bc45f4889ca38f239c90c92d7198a49ec47144b7a5ba141460b818d094212dc01691c725d14bae4f2861713c14ba634e87651a694b9e42b82f124a534d64738d3525c1471e35d892d0d7a4b9c3df866b217e471c01f52e78cd642fc01f92e584120d2a282d2dd031a1d9425c85170a0a144c3cd87b525ca128434e92e2a5cb305c25d840d0cd600b40178d49217e056400486090d9a00f42d4820d24460d24954c37b25514b8e96f8d3511cd4b8652e8423148d34d66bc84231a694b7e52e8acb15a2291c4208b049a6b34d45294d799af228f269acd3514ad35e65208d791a4d4b7660b92db881a198a96cca5314ae4a0490952d794a6105c53452d19d8212dc952c57b0cc54a8652e841714e5486652b841714d93bee0dd8a2c831b1cc40c64d939b2620e441b8ac49b272b1c4208acc831b4a849688d93031a48642bd866f09421d9425e87b10f3e22ac77d527f8d7616aa0c6c731031948f616182bd054148c6536908b8fde29ba7bec4391ef9063695092d1031a364e24d87e724aa2bcc1de866d02be364a0c6c18d24dd41d66298a909d1b497491e4519947a0d54511418da5a2126c95092191d1a2c8c0c6833d84ca1f9a0c6ce8d2542486459183fb0d221a2c2bd84bd0f6a1e6c28c851724d64b4424c849b001a1284952818d08624a8c01f88b30b52076433683bd25ad06361fd8765211649fc221800d001610ec0c688b300da0cf41d49074a117104c16182bd24613a3690c857b097a1e6c95092d10936126493584a10eca422c85a866d0d1a04041de83b900622c5496b81af1d194b5e8c082a1235622042d5803ea54b057c9524e5d9cba2a7296acdaf253223944738b93119e234c87083e925ae3ed496a86a915614b5e5628a0d241a290296ac7f7108e2c6a969cb710fc549fe93f844302b6057c305527f887649fc30252d1a4324b3e3988c16a59b))) (q (ReplayFast.packedGroup 6 0x3ec7378e450d3a321c46c818d0f5a1cc476387a11e5a0e248594f2d91ce451c9c68a971c062a32763c03d0d9a3cb424c800b09421d94763879f26ed3b1e25e8021005e230446188af0c1201b420880df077e027416083428f5b126c7378765007e1b0c39887ad0f6e3b1a3d6c69d093639bc01f85a90d8619ac07d8f2d001a002c90488c1118622bc1a2834300da436c10680df0f3e008239ad0dd08de126c33580fb1cde391464388d9031a1eb439a88bb11863dcc1e4921999ae2a5a3d6c69d0eca00fc2d486c324321edc3d68ec78f423b1a90cc00d09421d94904838506861cc410692770f3e12f401782712731482624c800d15d64e8286ec46f093639bc35d803f190e063446c866b01f6391486e849b1cde1aec01f866b01f61a74398926b11824e84928902ea1bb1a7486e91c78f424e8286ec73524ba12843b290d5151a349c7268a0c9ee70efc15c847e8e6b1cd4258916b262a00c277dc2f109053916237849b1c8a23643d887a5001612f40168d490cd5391646c88ab11b21e943d884bd005e11bc24d8e6f0cd603ec77d818d1ee64374361803f117622bc72291c6a1bb1ecc366803d11764e727b9c8d90f321ec43d2846f0936321c737926b0d3a1d9447b8f730d86486401f4f738d3a238c7b9922e9df72364455846f11b23bec24d86bd0f621e944eac9d50cd53dce86e8a909df711bc35e86bb007e236447a849b0cd603ec722818d0f4a1ec434e8efb0dda12f40178f73115e471e20883be9ee723d490c4efb91ea1e9493588c10e112366237849b11b2198a67bc38126423092448c8910e012366237849b11b233dc643873111661284737866b13aa484434e87650f363bea7b3c35f146934d653a861d1515313651a8c4d13c533de237849b0cd623646438fcf1cde06343988d351ece128434e920924ba1d9446888e719ee349c96b4f6780163524090802b1fde1a7400684a11ece075c9598d5906f60c9a7b3c7651ece23f49a24f678d3a1aec01f82ed1ecd34d6250818d08de236424d8e6f190e19ac0058fef1a92048439892a9005612643b291c70f3a34d4480939d007a215c7b993a89a6b1a7435d803f10ae38d469a51c78d3a12843b291c6a5531a743b293b91f6e4aa43cd87b525da0dec97152a99f6e1d9497a879d255234d29dcc8fb0d76120c9d9c2f1007d4bd63b287bf05f23d9e23e83811a692366237849b0e62321c25088d9242135e616082c50ec5236623793b3005e126c6bc873124d6321c7378499001a063497a879d1ece4ee442b87630576236444e53b987ea23649ce53b79432107450a53b5943a06ec5004f6791be21f47b38762a76711bc24d8731190e128425e92110f364bd29d8c69d24593bee3da8efaa75f0aec1504d7988de126c64384a11af24eb63989210a70323f498d533f87e24c52817c8e7205e31f48a3531584ba4cfa88ec69d274135e6237849b190e39bc335869d031a12843b2938110fa224c9be8791262a0f241dd911d07de240435d803f059a08246bc5315a6fa1e6c3c8887d093200340c683bf097a00bc98a8270a75729a45ed8a3ca1bb2a1c53a90dd151d4e4e870884115960f84535539184ba4e44150538188de126c643866b01f639bc24c818d25ea1e749c99381201e0fdc1f78575273a215c9d4c89d05761d8a574cae906b60d7c4fe4d7991ce35e45398bdb148d4e7601f82fb24d14e061df93811c8b0ae47225381801a4e0413853938e6222da9c0d381007d49be250876524dd4e06934937f851a0efa97ac46f0936321c9be526f952e2a446628a8ca4d3166c2d4889ca45b239c471938d108240be5368bdb1481391612e82c524d200c2643ce6f1f524c5c01f446f88de321c331446f9c8a11bc9c9869d245a4e82237d02f08de321c91c522d9c8a1e943d884b8a05f11bc0c6902f0d2e45fa817c18d08de3654937902e9c8b3914237818d245a4bd49168e4508de063434e8c9f0ade456a97ad2390ade48de91c8661270a0f1c132826b006204bc007923725394b46914926f8cc20f0291cc66b07761f9a91bc15d00ad48b6722846f22fe099433381010cc6152c0c683bf16560a6c0078d851ada00fa722d26f0e624bd4722869d273a1cc49bf84a10eca3bee67788e327024384394922d037621045064e45a4de4e742378e450e624dfc0c684a10eca4b448ab87b504c20efc1fd829b07e23bec91b81df27293bee677938124723bec394523799de48dc4708749245a28929d0cd9311c5455e33186670ade455a8b6c76504c24e541df81df22da0fc46c988e5271a4914941ca41083a29b2722c46f25063914817d02f001d4e76237818d273a19a47a393a104da4e9e01f93a582020f1a760c79b0f3a3b029d1c69d17d14e86398846f001e1034817539f9656003a9cec73124de1e6c25c539b86a231329ccc3bf0792335a9cbc5a50b521d8a937c73124dd394e729925ea72b09840d653938f261e7c25c5391845a0b3277dcefb1425451e8a38a42938723ec4e1538f925e297a9c6ca6b083a28fa52fca7d14be311c519538b9b3232e43f7811f10e21f443e982830e3231e29c4c3e11b314e1e1308030a70b09b41e35233947a29a420e92329af335e4468841d14d21fc4536537fa59e1cc425c846f190e40bc45984a126fe1e6c00790110eca4e0e5468e8d0e1a2a429bfc46f190e) (q (ReplayFast.packedGroup 6 0x239c6188e4521861a9453351e3a18645fa8e3c4e90c09437e92a8d2ca1871a249604fb78f4e3eda7ffc62922153ede7698fab1f3200fc080866d20ba181430680910c813e6692a8dd89df7437c0ea4ed39f563b4c209925511ca00fc419815b0fc241743064ed39bb200fc0808f5b225e3c748ff4dd990a642c2564c4311df502fe9be80be94ff0f9c76947ab99da25b417140c590961d1a05fc7a70eca02fc56488b5152a29fc05f87a70f5211bc3b287ab0cc6417406286050c1a024c32040c58eca02fc3d387a908de29fc3d586670cc6417459586050c1a19040608733018a37647db916b077615040079375035937660808431077a08446ec4f7f8a8e00fa3d5c7ab085e38443208605097e496a746c02f21851eae3378d352532233c469828b25aa104c1e483c1024e1a6c0178557082619bc46983c9077e26cc1e081010cbe040c467828b1d1a2e3c92f85830f56289451f8ab107d235cc4af47ab8f562a42746c8cf11a60a2c13882a3001e127c25f8e8d144a28fc55883e91ae6399458d4e8d96d22a4253fc7650f4e02fc53f8ac9951e2a1c5648b3390822a42564cc6926d129fe05f87a70f521d9453f866320ba22d430686050c82024c5998ac9159e29c46238a449667471c9c687ab250529fe05f87a90eca22d4337890114fe2ccc20991c715ae29c46188a2a9667118c1e083bf024e1a6c017857723c60b141388b8f1f3129fe53f8ac914222b3c6718a4494ff19bc6db92991ffe48249c687aba45e310a1d7c3c1078a0b0c13840bf875e1e9c3d480bf14fe270c2e9866701f61eac0184a7f817e0ebc3d387a90eca29fc45a936520ba199c22386d10c8618345a9832915222a3c4c4c9891f6929fe3148187112129b62978030817f0ebc3d387a91d1a22d49068413152a1d94536937506860d2c1d480c5017e2242536cdb71ffe48b49c688e125ae2ccc9c78a7f148229b47bf8bd2a41b48d48e3cdb71fff4a1c47290e11ffe3ed446b8aca9fff235c5684e8d916a0ebc33381010f4e4d9482e8b2b0f521d9430686050c520ea404e8733247e077c1a183bd087237660d6803f0a8e003a6a4cacb14262b5c5398a47145a0dc49064517853610421d7c6890d1a00c43d48517075e1eae45a88fb0f56104c218843311ca20cc29785cd007d1eae17b88fb22d6471c2418f9f02fe3c741df927d04c20a3c6a4834a875f22d4344868d00621e9c3d483af0c0a41744ea87330f550ebe344868d00620bdc47d916b075e1bd4314842f25911cd61af920c8a2f2a5c3b287a90f4e19bc39a88b51c8a48246ec8329119e1fdc46985172726238c35a8a0124862a3c50e88431ffd376690488d32726145c9c7938c8e6b22d43d386890d1a00c4337873520ba234c9048dd90826145a6ecc9d51bb2234a4eac66d0206098412e800f09be1cc239ac6890d1a00c43d4846f0c0a183437986f10c521cd40ad91ab088600fc04c83410e664e5457d800e8e6b0ea43378f1d0206197c5a98343093e003c6468b8e8a2f4e4c472446f88de15ec08287350a2d1cc601f81010cd9145e082846f1d1a15ec39884bd0f461a2c28b89d49d832c1451a451788de3a3459181050af61284398840d097a0cf428b4e8d820a11bc33787311d1a3b04776ca97152632b45464e8d8af6128425e85178f36484224dcbe714690636302862919b9041608288ab0a2d0416398840d08de15ec25d849b0a2e19b4348800b09420634082803b1d1a48a49084e8d8e6211bc2bd8517031a1a2c25e87b513a90636398840d08de15ec24d85170cda2c8c9358eed031a0fec19e81011d1a1eec42e85ab007e0b9c9c84e8d8e621034237857b0a2e2c8c19e84bd09421d943da88b319de2a349da87288a2f11bc2bd87310976126c85a868d081a19b400584bd0a2e49ac33784a124de041401d814d0e0e3a3467d92289d1b1d946778e8d11f64aa2937c46f0af61cc4206849b216a1a34018833d24dd48ce9b89232a5c71a945434d499a9208321d7c68d0dea1bcc1d78030a5af280c54f8aa1146e07a492252cf91a62a5a954ca9724ef2e1c5265251951616ec53a524f8df2120a845c8d3119e4af490483e1211548be50081e9146948265138c3114d9471e47d82f722d6120c23f81870749391650f8c3114c52cce922874d098e29fa3dbc70b17a51eae17b916b05411cd63c9879f0979126e24d846f0cba15ec0c687351c8a1ae436186c5238e1eac3db879f007e2ccc455924e966748245998b22a4131a6c09983c0a38f11bc2bd87310979436e8b583c29dc728045488a8d1dc62872722c49b11561cd424d846f0af606343988e450d9212ec25e869b001a1edc3cf802b258e09c47f890da918f120c463847c9c8b1cc439a849b08de196c34e857b1e5a12f498b879f2741352616093ae96670fec59949d591664ada24dc49b09421cd49d648d9952e2a4c65c8a908e6b11bc2bd849b0d3a1cd425e879b26b91cd63c8935c8937126c9d18af289374b3c237c46f0936236445586630e6a3914237849b190e23648e38d490e6227543db879f249d35268e3849b00161cc493589d50a2e19ac6a4812111761c224eac03913a9471e34e8f2d21ba471c86dc8af21b5437636186c5007d436e767928b26a64d546358a509e7316a44304f2d8d763b1e35e803e8f5b3ce453647358e6a4374237849b0cd6) (ReplayFast.packedGroup 6 0x104c81d8427084a1a746c987650c8617ac8a680990136431482e86050c821b445cb8acb15a22a144df84c516d12e5e209903b0136026495f8b970cde199c85f8fef024233dc9184b979e9e23445148a27075a48fa2d8cd930c8629745258a5514b2295c5cb87ef11c621bc47285bb0b6e16c40a5938b055e26fa506c643141a364c96f9343160a4d645204b27943a0d5451a4a0d9b2629745258a5514b2295c5178b970fde21bc47188e50b7616c4215892f885226fa03ac8b500e913ee07c866680eb01d454a4149922e26b427d40ad876223941288cda80eb02fc497880d1f561e9c3d487650c8602b45268ecf0da2052403a8acb1416289465a8f4f06d6283203ac3290c8601d450989ff13ee280c1eb8cb506063a4c27e88330fc6094452d83b511c23aec0898c51128e3aba27ec4c711ca2f4c3a68425084e1c5c812407580ea20cc3f1825109fa287454b8a5b87ae0c0c1d844fd8362287203ac8e50826109c20b81b11436286450f84c70c2e2f4c74988c50e9a1c5403881df1c320d2403a838313b105266cd88330fc609440a48acb144a0f5c68a4149940236bc2898149164e0ec450a83d71bad05262118a5a815b190c2f584fd159629745098a85145a492c056836b0da2375c7d189f50c46004c47288e71726212c4df813d029113f632184fd1416289452a836b1d9e1b4465a8f4f141b38347b044fd941a17ac3218a4d1d9e1b4435c8fa3140213f441987e10a9a41748d3860d01364b6400744fd91ca06c427e8a1a9d330dac1ba89d889fb109421381b113b2188c00988e3137e2e8426284fc9c73079c74c4a0d9c72283452a4e399b5e3b3c35c8d9b10661f8482e86050c1a18a40388b5319be199c78a8a149b37239458289f914b706c450a4a0d8a2636bc2f589fb145e07a45938f6d067210a40388d9b106621243f089250a9a41744a1860916f2183496c86b9001e190402080a5010913ee27d84fd0abe17024c4c16b163524be45a892e8e5f1cbc082492f8eca02fc3d487a70c8624bc5658a5d15a2492c94c88410da20ca44c4492f925e28445158a5b036248d2497c64324820ca44978a17144e28948708ecf0da22622497d2410652190c4978ecf196a3d3c3688569247238e45068841131333244c44e399c720dac99a492f949629544fd8a5726ae210494d8b6911c624bc25f859109821a740a58a4f0c0a386430783070c1a2d5c0388093009246544ee5241a02e49045138a25142a338c4fb5241a48248e6505923915894906975884125362c140d889f8a47306c494d40bf8e5a02fa91bd16b235d45b63ee83c4a23b239c471914710724e327f8cd9311c93e7e1f88293077d33f647e848691b34a7459540bf916222d446c80bf19fa04fc7cf92551f6f057c01f4f9f827e48a42a6865b0a8a48dc9684cfd88de02fc46c8f9f21163edc9a38cfd0a8a152c13681cb0fc645fc018886324aa3fc27dbc10324362cac33692cd24aa15142a580311f6e00fa67ec46f19f93e7e8108f9f15962b5441c88e50826486c67e508b8a9a127c3f085a724513e7e8108f9f19f94086808826d035a152c3f182c910c53e7e081921b165619b42099255143a19bc2a588e5007e30c42198e6299fb33f42a59021001d33f69148cab8a9a003a46cc8b511b1302e26a849e91b302fc6c9911d186e236454a495f8cce198c07d8541006123663998c0b11b21ebc05f8d9310ba11bc3b28e4501f604040188cab12be0efc0d683c903be07dc01f853d0cc619bc2bb85ab097e234c3a68aca92bf03ec01885570202364c42e876504ce06ac01f85830a7a198c33790c30aee4e8450e85ab097e23940a5895f15962da4568495f9b26239484588d3184a0fa41f3895f19f932ae07d921b19560efc0508410995703ec01882710776003c15c85410cc6127c33790c3097e4e048458acb15a232ac56a4c0b91b21ebc05f846f03a245b478e810302023e7c1e483bb07e20a5c605800f152e364c91c81fd007e151c7b886629817364c42e82cd248248e481d8343007e003c1c385471816027a91cc8e5228e36649414f9f9e3a040408183bf04a209741469241247240ec01f800f0a8e198c24f866f1d1a275493e8f9f211549065658ad115aa2a1401f800f172e151c6058aa6a473028491c523f8fde32e43e990418cde410291ccd9311ca451c941938d0e261fbc3e8521b82062cac78e83c10cda430c09985710d35236605f911d017e486c46c92238202391678e8e44a437364c61b48d98e662362906d0c30a35236605f88d895fb0fc45c7939491b31f046c9846f0eca30dc57e8e4501f600c446c920d24be080c5c7924107924a5a906cd930b8614f42c0921b218612fc26c8a8f16d24dea46ccd93186e2364722cf050781236608180fb001e00c42a086630cde236257ec7651b2630dc3e0885d08de2bf412e83bf07920a5c16681df1c89146e382851b0e052bf66c98c371e3a040c57e8261035a0efc0ef83c91c8b4a5c90e4afd807e2bf400740bf9c8a02fc3d387a90d3a4834132923f0d7a0cb454b83c91f323eac46988e30cde20cc91c91ff0a8a0fcc2eb9222a47f3eac908cf99007d48369d187e29f6f056c7db520982660f12722c8b51c893ede09880569c8b02fc7cc8fab1f6e00fc08086670cda151454b866f0202234c1e4915b078a104c50e843304ca)))) (q (q (ReplayFast.packedGroup 6 0x43f690d90fd007d482690492470d35482607d9208a53715347d58f990e614a6601691fea50f04c4193528581f619b2931c0750a961f7c2eb9284a48f15143f351079d1a41145958a8f04ca003c71993071066441a903c69d00ea085c45b91fd23c508662e98218a3fb0fdc17a82652397073c15051618206486c5c283c70d8a43fe135803e899721242658746842f085c54a4f9384c6498a605c54d181534567d28a16937b45ac8ad498b937a017a370cf6b1fa241dc82c4217951e085c03a8d150f7e1b844c5880f08de3e4c40790ff14c223c45b588b311be3b3c5918a4d04ca0cf432f83c4a1ff38a452688e70826326a7c9c80f0a8a174434785809c1b23c487f4c9ba2b645e4903498b901e1a2c47785d5248e237c90686bd0d762dac8b0889d0fc60ae414b82fa8dc301d45468a010dc2262c10b80751a2a1efc54b8a6109da219c3b288e3106629b454588e310923dac4d788e7212a2934209884b1f2628746fc8e0d193610ac56d8621146a38444f151598dc63aae4d385be9a5b45ac6964a6d805a47f2370c98b042e01d43df84ed10ce1d947138a9715163f447b58bbf11ce108457a8ced134e1b824c5cd1500ea1efc2ea920d042e1d94713898b0d723aac4718bbf11ce20cc54b8a611ed626bc47d8a6d021637a458c8a4d15ea03ec2159237146929b62fa8a6c9f270ffc8ac8b069d5738a47138a97150e29347b589af1d26238c47388330826108457a8b19021617d401882651f263c724c5c0751a2a1efc2ea920d042e3aac5308be9131545668ac83be9d571d947148e270baa483454b8a4d1ed626bc4718bbf11ce20cc209842115ea2c6408585f5006238cc78e826502062c54007421780ea34543df869d2442085c9238eab2396496c52a4eab8d3a491c75591cb24b627ea8e5c80f249609941fd8fab21be472c1e24eab8eca389c385869d248e232c3e2886715161a9c3548af5130a22cc7678a1d276a29347a18eab2496159c13c880aa4fb104c20b8a4d22f2492a937c1710c4241c4372855f22a149ae8bc8b22842f085c547520d902211bc10c42179402085c91080750f7e48341af837524831a745458a3513c61a947648a86a41b219c9068a97135e3dac3b28e270d3a13b454586a50d4e1aa45438af519da2c6448c896d134e19f417185bf11a6045c372860f0c42005c4f182231c3e48ba25bc37b09b2135473a84b6a41b2a5c4d78f6b0eca389c54590598d4e1aa457a8b190cfa0f944694e4f919e19bc8bf421780ea1efc910870b1a2a041410b8a969c4f079c42590689b13403c8ad4d6f8ad21c9210bc765042d262e2ea88fb1316204c297498b806206149064219902215143448580842f3dac83b89af0baa1b44385869d09da190c10b821906e20dd453089e31c9e442a10cc8e510662e4c2ea8219150e1ad457a8b19021617d42548a6111f614bc861924089530f9482c88d2843323944198b930da21a7432185eb0c4a389c4df8d8914c204dc09e8a3508a618141e483d1173a136426a8a4d0132003c01f84391b29085e38588e1029641a464c81e30e8e164424a89bf006e35bc2648f250bde262c25488a91d560c3c10c821708593dae4028f6b22a1085e4d78ea909520f9475592cf042e4d7a92dc8b31d9d492e591917ea48f203c34588ef0baa237c28d86ff025618cc3338663029a15145b58188a48300c491cc5450b01389e47d85d50c4a389c37f8813218540d633d9034993700a458c89ad15ea16fc09e86e2820b1d942508c9b02091b8658c85bf0cfa05bc3705085851e421268acd15152136260f4874b1b120cea68acd15151d3c562c6848c9a2b345403a87bf0eca21049108f1511c622cc91c523f908247bc5b48fb5188e164420f814b006e32fc4b08b5903e237940cf88a8a473284c91ad037198a339c62b8b6920ee3ed41438565023e3aa278accef09da22cc42091ef03ce3c526f2c5910bde3792918c37b06853c564208a97198a339c2b28f14a44301d45464d159a2a2a428d3c3f511bd345668a8a8ea32b18cc820c14d1f4704840c44f618baa189437f4d1580ea33bc3b28a1d151a190c500884111c647bc5b48fb510be0acc2c881b11e8606ec68a4f1591c61d1c472849509163922713c8fb0baa189435c852f21861bfa706c8491c4d375e21783be9b3706ec81b4d15892a1ca43f9895b12c6122c1568533166d336e6739041167d330e26a800e972f278c3118a74941b39d41a248c58ba600c23e0c37106e6275a03ac8b100e91cce5268cc914c11cbe9b18a168e5b29645828a428b631a94531407580ea2a5225bcca3096d13f6045800e80eb22d403a40bf8e2a1d1a03ac0bf00ea13f43d792b2827f04fc286c60d0a1a181a27ec5b100ea02fc39788c5149a1cb4399908b0f821d945068413207604fc75a8215065213f4506841311c62e5c34e8cb50cde198c7d486670a8a4c1497e413f8132026c007933d0a9604fc86244fd95962a1456a8aa710723a4c27e4a0d91ca28341818e8a972f289450d8b97143d32be3378cae918b01d42d880bf118a144c96e8a0c972f1acc27e4a0d91ca3a2c72583d71e9e1fac05648c5817e29323d6c617098e330c46245b1817e01d43b292b30f5e28342d887af1b26238c34e88e51992104c81d8b97248e48843d68cb50cde199c85f805502aa3fbc0908cf6972f) (q (ReplayFast.packedGroup 6 0x3e48be8b23103a1a4403a87b90f76006c9068c9b1526398c17381c30542171412283872495171607c917d19362c8c40e846f21161a2c03a87b90f761d940ef800f0582084c963813f011640ec2099069244e23a2173c81d0b8a0b9c43c87e70b46218a731c8331cc620e4745887914aa09441e5830322dd326e591881d0d1e4b3464d40ad882e0f2c18180aca4e303e48be8b23103a1a4490680750f762734116823d053621e43f388330b46197c43183c524c749541a1924b9a36293291fc633072601a40c18998a46b173c91c520d916645f28e2d23f1b492b2e55c862113e926de64e8aca83ef07dc8e24683805226dc34151fd939a09128e3c3551895467e13681aca2334464546517da2fa2a3a8c0c6250c0914262848604a2fb01d454680f9223144a634485cf0dfd44665498e03152d441e5518e03154d19161fa84310c8943c6024805ea12b23c446f848703022e6a769c4bf176539b640892089caf09840e491809c9f0ae444e4e0d82be395a536d11901f6202e16183c089f70bc442990f089ef209c20288de84f745ac2188482843300240354217871a073c12240f980ea2a3454780f90eca01d410b8cef042a09ec27b8643108208646d244f781f22a4213dc2170f6a29d207cc27b01f213dc40584fb11c620cc536880f149a38a47068a609017238c47388330826326c8bc92988b6b459c46f44fb9646196c4718833138113de13d80f9042e1ed427b88e7082642543318545149a49f465d85b489ef4254471883309ee13ea13dc27b152913de3458b230d1e203c27b427b80ea03e410b827b151918461c085e998ca328c00744f7a5463eac2eb427b8d3a203c23787b50eca202c30887650f6a203c237880b0d3a13dc13d922689ef13dc2f44e33949e0c0c50f4c7f94a20c0c510487f94ee1a9453c45e98d3a42542f444f78d3a09ec407846f0f6a1d9427b82918d4a2a2a13dc80f0d1623bc13d88df1f56199c092803105222c7c43f88530e0a053401f46118c1e3884308868b11de09ec44886ff030605f443f85cd139300c401f825f10f1202e547869d212a393c2f58ed309ee17a633185450bd21a7440788b3212a238433380e1149a287418192891cda23c453044f794ea1a7438590950d1e1a4463f84f70bd323942098a4d24fa2c142daca61220e28d227bcb23101e1f144198595109638cc54586a9164609e438588cb10ce190c49289171392293400780411166287418188a90bd2128c260872509ee16d4405510796d60e045fe5095901e4a6c92583fb05ea09940e19039001d3b4e407868b11de4cbc46f90450cce13a4092860d1da642fa727c60f1a6a1a2c9979045238d36262f188a88483046415440f9848203e49ae4cfb900e1c9c14388d0991b0c0c18c4889942e38a450c4241952a01d445b8a9700ea2a34547824101f22efc4448f6b11ce2a2c5268b799daa4252444c24101f2085c13d88e70826125427dcdb31499125617c838d11f60ffc23f427b8ba64832120c217046e03e447188e71066104c94c8d8881f303e454a4237902647f210ccc4316d23ed41598591092a13040a58cbf12b6258c5b08c49033a07c421182ad0fea09ec39340f980ea2a3407c8765152e2a3c91a8a9081f301d454680f90bea204c44488870fd6393c3b2810b0d3a086454b8a4d11a2233c1ec8a8b0d4e1aa433d9373151d086686187050242199a07cc075151a2a5c7278c8d04821a743b28237043213ec3378a4d01f2003c5bc813715161a9c70a867b151e287483b8ced0dc33c0c61c44fb91a6233c145910684330904237869d0432430c01884fb0d3a33ec0074237991a393c34e8217259208dc37080f98cce198c07c917c8dc31d94120869d1516003c5478b790dc2199c3318a6102ae05342a283ff179d33ee8948b799f56488211bc2170f6a393c64692c904821a743b2866f046e234c467828b100a29341ed8a8b0d4e1aa4938854520ba197c018813100ae2de49b9922696f302343208604848300348cf42379c9e19bc46982170f6a323496483c90d3a003c0e28fab09d22de4016812702620c9c336838d046e090493181ac96f33eac018854523fe1f9c67d8833110245c4472866d082642fc98d8b7921994b26237869d0432430c01884fb0d3a430c822846f043200c43da92c9001e4b4443e887f0dfe1c140c1863ea5a33eac822846f04324b64679912ea593430c8229365265e44ac0079221807e214c96c520791f62dd2646cc8d244131fe2a6849f18fe359a883c8d3119e201490386a70d52441c65a83db26e62892903ca51196a2882883ca17240e2952646ce4f0d3a323410b8e8d208a441c007866701fe30b4960873aa20f098c7198833149a2c1451a81f9260d32366468e4f00ea085c88388b68387070c13182a0a20f1a7496481cf005e0ffc88393410e754b2634e90450eca4b2400782631c664c1c41981df11ca41a49a652c98cce4cbc07f803f185a4b0612f87e2991b01d43378c8d116d49de1cb8187090d323610b8e4f152e073c17a8c8d0542097c7d5803f24ee441e47d817f16e9393e34e910710262a5c3f58e4ea20f01d48838a8ca413151480852079bf24dca883c765042e1a749039107241245fa923c413078d482634e929b241209b413592470d36151495fc66d253b040c0075247826203ec336854b001e) (ReplayFast.packedGroup 6 0x154209cc45108a60a9409c896892eb15946b74929a18644ac33149058c7a45ca3a5c7131aad1cbe2a589c08cbb05440ad80dc8cb70e340e283268b7b151490045b385e611f22c3c57f0cc5157e2b8866c8a3f2a3c9178c4c8a13197478e448f87ee395a204c5f51f550cc61b589d0862b339c6628c570fe240dc2b283c9023e0a1c1df8c3904a226843e88f5f0fa90a063a58331115109a64e58a00847b2a3c54387b714e904fe5268a8d15221fc4082d04914c103e60c2870481030e5c242407d8a9a321a03ac08d001d016603a8a8d152a2a3c3b2807501f21eec3dc84ed241a016403e87eb047a28740828a930e1604fc0118080820b1d9407c80750f7248343dd84ed00fa08f46c98a1d0fd608543688a93020a008c0128b4d22a221c443789ab176206d415385870b7a122c4d389ad125234ac4838ced12ea07c4266830705be0d6c20d8cc0847b1d9403a80f90f7213b48be920d00fa1fac584810b143a0a0409fc839020a2d348a88ea1135606f4014848b132d041641c8b4d22a221bc4d581bd0abe161c77f40819b26085450e8a9301022a2c4f18a9101420db45268c530b662d9c75d8ea1188a2c6203ec0f900fa04fc08241c3815a278a082ca931b260414548413f81f201f403a8cef241a45f43dc84ed0f761d943458a8f1b2604fc5498a1d15162a4452687ed0606314c5ab8b6710de16cc2478ebb0abe392209fc215014202060408a60815b1884545407d951e11bc03a80f90f7204fc056807501f21ee48be920d08de04fc18a807d16d6237c479823c80fb01f4056c545038648e203ec07d120a237c54991671072433203ec07d22ce02b441c8732815b09a4514407d8e16102403e883913561cbc4718a4d1b9602b42f78a6280fb29bc03e8a288813422c9988fa921be00fa18ac13f00b245f403a80f90f721eec20483150a8a32c218ac46f062a302c9998b6b152620e45c18fa90cce14346b18b53007e495467b431591e648d431288df22ce0c52204c07501f21ee42378c0b22fa04fc02c8409120a237c5498cb11072151499991671706199c28680551fdd10262378c0b246a1ae431293310cce3e8c2848700827f45f407c868b027e08f62048a92827f45f4591807501f21ee43dd87650bd604fc179823d0a3e2a4c41c80a111c62ec40ef88390cb606bc122838110c73b04526465b9356164438584ed169a1ca43fe848b099a1716724899a85cf099481c413f80b2483403a80f90f7249c45498839047a147c5d881df170603e48be8c9b00ea1ee42378c0b0d222c8c3dd813f05ce4caa11ec0f9047a1b0c32d9228847b03e403a87b9047a1444302423d80ea03e43dc917d15261a2c347823c8a370b040d58212824b0574366405980b22a3a082d00518fa14b462c405981f201d43dd87b922fa01641408105024a029441c80a1152229346d28b0524810416140807501f21eec3dc917d00b20494082862d081320e469c4105850201d407c87bb0f72006c08287eb16a90416082828100ea03e43dd87b922fa0164092801b08de32c485b8523097e26aa082c28100ea03e43dd87b922fa01640928397003648343478b23103a0bcc5d8810503be42dc2ed82450b3a27343f2423d9356041425f8da10bb5070e2e19228824b0e5c00d868b11e6061c319851b1e021aec35e902923d200fa02cca9500ea03e43dd87b900b233bc547821514c213b43b28081a38a2a4202cca9522fa016446e80f901020a0402c81c300ea1ee43dd801b241a45f47d48cb1216e15148b38a8f047a398c2e28409025604940978f05133234ec0ae862d0d99171614d8297048908f641c801b070e041468d862d149229445178a4f0d4a44e2040c05922fa237403a80f90f7218cc140805903861eec00d920d22fa1d94237923522ce2a3c41c80810812060c09780df01ae0e1c0388d1b1492285c11e8a2e810320e4385829705362ec44d581df097e091493983871a36292450b8a4f145e132c264841d0102471a140c0f9152509a6537923522ce01f60568a5880b3070c8be80f900b2241446f87eb1612042c5498a8f00ea03e43dc84ed0f7608543b2870b10721c9c8a8887110de2ec44d58281054e157c0ca8587091630e44918b19125234ac4838ced12ae25bc0f884cd00fa06fc16f823d883a471a02cc1c3241a45f403a80f90f721eec549823d0b8a060c13487eb10c632345358a25269a29541b383cb06060c6402c8e690269323603a80f90f7218cc3dd801b16ab20e43b2886f0b5a0412431c183005600b4319801b22fe1a7435c86bb0d7a218c1c3911c820b1d943858839020a2d52431d029007e10e48ad42698b8a060c0168633003611bc845932f2662218c1348387191a29ac51280ad14a9323641c924a84d3037406f803f00c6014413492b490c729b401f45c5961211bc845932f19621514018933105ce0a8412fc25f007d08f603a80f90f7645f490681c30f7218cc00d8765035e2734116823d0b8a00ac0c181db01be016472188630fd62d345358a2514aa0d9c1e58c8c90c7060c06f812300561f8c3f3912f0b46218c89586b92352381c81445c596123ea443c883310c6437c93141c3a41a45f403a80f90f721eec591869124e2070c1fd829720760e1c2e2924aa077006c1228a930b8a398c5358cc914a9398e0ef8bb08b8b398c54941c3a4e2))) (q (q (ReplayFast.packedGroup 6 0x147c5249173115a22e478f842f070a0d0c0ef8f5b01422a345488c1118853d6e2178385068a0d0c74b8fcd1c8a0f1c78e86c91965147e4568a4922e622e478f8f5b151e435428f88ab11ee0be43d983991b5a395c204917f0cce204c08092108a3f2a345008a3506a20c048998e970a3d44ce51a870b14ea131c8994f5b949222e478f842f070a0d0c4de802d005e204490491ff1f0a30b43d98dad1eb5350654780a1143a2a345498a971a8228028b9c8ad11564bda524c8af149145465308a8d15262a4468f8a009cdb09b48a891fb10a200fc08083c51cda403a8b7c0650112015a8a8c85304d647ea59ac83119ee2cd21d7d00f006203ec1d74f8f8ee23e3a89fcf1d04e144e620f8456a25f16ec16a8872817f132405f4919923230e400b81b7044944b607d83c6949322b44558a48a25705a43714a4994924bda886c54d0e61441e7468cf69f570cb478e90af00ad2e0e47388e3082620cc6c24b39883a0d3c46b4a49950e22ac86a8b3914923eac3f5920b152d10262a5928508112ce645588b91e3e2e0c36686c9065a05640ae815f08c60f1c78e866b082200b4097805716712e0e45588b91e3e440c01f8a6d150e29265478b8315151dae5438a8f151a2ccc53a876b149129b67cc88130bea45fc2318a6ca20700e408086670cda15c42318e8d0d360f14098900b16732ce42a8800d04e144068838a9ca1fb17d492950ed8c6a40a2866d2f914d13c7e78f8a94a117093c12582bb04253c7e86a8b4b15292ebe1cc8bae96972a3c52688ab169536ce3188f1e9697422c86686bb0d7a1a741888b4b1b65434e68d87b10c6217547eb90d1803a409a68dc8f90246061c1cd86351d2e1ecc010902901be0374045803f00da0bc421a8fe8969700fc54b8b4b115a44625a5cd4f05e223e438f8b4b1a36048c0c3839b0c6a1ecc2428021086a40a268dc71f003e346c3d98bcd87322f347eb4b4b85e21ec43188d451fae214c5a54bfb91ea1ec42ea8bfa9b5b23dc1cc82f909261b340af8dac99eb227c67a8898a19b2a3c84590cd21a21a7464e8a92a1a343445264e97873618dc74b50d1862223dc5438c8d1d9e0be43d9849321ea1b32867cfcd068943368458a4d0d3a36ca851c2f303a220ea11ac6330baa08d2845c06b15292eee2e88bbaa0931ffc0de8b4c9af7211c6bd47ad8eea1eb2665c78d199540ee368810c8f6f1dac3db501f87f2407a6fac8451be9164e3098592979b23ec5e6500b820643f2322c2ed0c892e2e3598b8a937726ec091418d89c606327b9c4311ee5402647d91029fdf23dc86946ef8ed241da23dc31108f507ae38b81ea89f71bbc27d4e278eda389a421c71310853ea63be910c9f4723ec880421785e6085a7afc30325d12fd63168bf49e4317548674f15841239c227bc8f109ed15662ac8f1495bf0c4456f4e2191723882780c5a524c13b0601e912c891b1564246414d829a4022750c29f201520ee1cb90a283d720ec0f587489cd30114993406b915601aa731c60721da18326f7c57310592c2e5858a8680d722b40354de1a13e093262dc5e318b532365458be11469316631a8c58872b18d41ca88c898b30e744644bc9825a05824b4cd5b146a29844f18359151629846f789e280d701ac54b47a591ea17545e488c8872323d431888c912d20e42091c8f90c6a0e6c464406ba5ee01ac09187a4979325a438386ff025a053c0c4496991ea175460286ff01a243421c8c8f50baa1c1c37f812d2186062401d80391e42228444f881310c9048e47a8a8f02460e14869839107320e6c2898d5712d22a1a091ca4d069a298409190d48f4b293403587a511ea23245e486350c62007c4578bcd151a22bc68d4bcd85f2093412781a7229e076c243829d1bc12f2603587a511ea232431a90d514c2278c1b28123882e235a035ca8f22322a5c457806b191a29345308a1d0606105c33380e1179901ae4578e6915163234091806b151d048e3d288f7119218ac33386631b424174306809b217e00b40158d83086a00fc2a585a30b2e20bc44b406b8f4a23dc4648c8d115e199c3318a8700d618dc6b192b705f22f24242406ba56e316417c85450a96175c45087d9113d014e029812300d5323664688f71d41323664688af0cde398a750c66f2551323645787a5191a39a61cc92b6991b395c17c8c8c9cc74ab454b4e579c92395c34d4e498afe392272bc133025a121a724c5771141390e6df80d48ef31de450447a580b222ac3d24dd19d9e295268fc7ed1a3d1e965478059115a1e9488c4da18cce198c82e92949adf20e456a4d2b90722afa67bc57f1061326e2cb856d0bb1272e9818a588f4b2a3c54b80590f4a272c5464c8799ee26ea4e5c059193634ac6438a4d0f66280450e89cb14c134ae52680590f6225a44578d2b0a2626ec54387b31aaf280451a922f143a4e6c4f149bb91ea1ec43d980210736061c31a80dd0e0e40a40ad89ba9a5733dc3d98d1b940228749da89e307ae374267bc3850f621ecc01081870c6a037406f889101161a340364cc58c32278a660c1a7001d32c65f08a02993701643d98c8d915e4ada643c8af00b131665458a8717072ccc6344b4b95222a345008a1d0fe22d2a5aac00b01392c8e96e8a4c92d3189c5ce860520ba25a2524ccef17a527462e983fe935b0d4451549698cc644fc33642a58b46) (ReplayFast.packedGroup 6 0x2bf2121c23d047e22bc18a8243004245cc4dd8d56872347ec4de4243814208f211fc31511f210bc1c28bad0686090c7968385085e0c5447c8c59047e061c319912922d61202121c2c105760f1c24281871f9908fe1c2842f062a23e445688af1c8a31646df8123030e18d4643824301bd08f645688af11560c548b988f507221aec35e823d081218c43d885d51192409c866823f073e03446d98509218508fe3d890cd241208fa204c31507221a748b988ad1e5a1dac5f68dd8847b0c541c886bb22e623d411e86310f621754464917b204d08f618a83910d761af420491731e5a49cc4568779151e353c599823c88134a1401f4391a2e622b418a840907221daa951c66f152e4a6e86a90cf986229821c8c7b1072131668678e44881345cc455831523c6204c7cc8408925323d43d98c588813102401f8d531252104c132881325a54a161c48c4aa3f700bc344917ea1a323e43188baf0246434257ec9cd00622bf499f800f23f600fa731ce6313e908fe3d8823f007e227c45082c520c73ca483150cd9f02433422152098f6208fc01f8853113d363e6c79208a4ff1c4c3e84ac395862b545398a131a3e2b42904d2f914d547ee2e484d31efe49fa896c6bd1aa5304689685168ef330443bc8a7a9aaf28d450e8301150e355c54749bb93761af48104bcd91ea1ecc5e68c59003d1de63bc8abaa21b0bec1468297077d4406861895ea1db00e401e82c5213e0f1c1df824901f6145a866c2bd113d42ce595826704ba257c00747bd98aa11fa121c7bd04861212810c39b030e43b2808c2651e561f9a782d101153d398e4f689f11c0627aa6f0d0cd14d5368609e84529b1f364c5ef4d539a82040490d9385001d350601c803b221929b66188a1c8a3f00ec88143158a3e29b418a88af1a8218ac8b98fd7256d3506457851f062a01ac36286c314da45cc95b88f707323f5c17c87b30c5e33d400f8de086a70d4c19a4c0b85e210d46a94b85805a00ac418476185921fa218aca6d0a3e404495188ab062a18ac5c286c30d8a22bc4568d4111ee3a5c3d8801d0ec2363c01f826708620bc41df916b07e24ad46ed47618d8a1b0c0058103007e42a440586030ec12e1628f83150c5622ac5c2901114da482474b90b2862b2e149be88ab25464044536851f1b423a3445788ad03ba302c0048315086610c410881ad077a19b4731905d013a18bc3024315981600345c288ad19de40444558a9714da45cc47b851f1b42190c72280fb252a1a6c27485a70b3215fc44b87651a9e0c545484c0b9156147c8088da11d1a2e145368c0b086610c401f82711e0a003c7bf84df24c13c160818f052071302e5c288ad19de40444558a6d22e623dc28f8da11d1a486c94c8e45001e03ec94a869b097e137c2bf8577007e0bc4724889d0eca20cc3a38a8e970b22ac8088a6d0a3e2e143158c0b1d2e4a6c30390ad23f62d4c9568e45001210cc04e4c0b8a3e2e1445592a314da408436186c5250a22bc456803f086209ac85889bd213e00bc2a281dd0fce497c2be8c0b001d408631586050c0e136426a92ad04da47e445788ad007e10c481090b11f3e4ad60ee8d6ca55b003c02891610862402a5c2c8ab25464044536851f115a45cc5c2929b8d861b1401f84311bb14a1636286c322c239b6218803e970b147c6d08e8d170a4a14006826d1cda10240ee84e9035a4a541088f0510154a1694288112536003a942c51f250a3682954d14f077d4a8e0508a6ca53300ec01c81010e6209c42b890da970b4584081843308622e1401f52858d3648d607d8cab0cd94046536842f1156147c1c28bad01360d0c70788ad20221b0c01f82bb05820f1c6b1848511ee4bda808d23514da10bc45588ad070a147c7078a97068640447228d6325ee23dc240924187921bea808c9bd005e15148bf857f20223e1291ac51f14da0e145d6809b085e328c91a8c4b18ca00fc007854709be19b433180fb11561a6c2bb857b0afe16ac4e2885d11ee0be43d988a094db147c536806b1156490445690d50d8a45cc93e8a9724161fac5268d5b14b6094461687e2a48322bc5369241256d2926049838b1491490645588ad21aa147c536806b0d8a1b0c1c4803f03fa0d0c920927d827e2a5a920c03f152e48e492a42ef85de336e0fe824c94932924707480b90160f12536ccdb22e6147c45590d5115e29b492093711a9d29b68b98a6d14c222b44558a9721aa0f8437d4a6d915e22ac28f8a6d21ba49ce21c8dd8a4e3228444b82bf05f5363e007809d1b1d336e4578cdaa4c72a443f88a8ca4c34a543364cdb99b645cc9308c47951e29845488c4714694986455851f21aa490653686c30d8a2a5c01f8f9924731fac9054a6d94da48e266dca8f0a3e45cc1c48c4b115622bc91a9239115a2a345488b3319b62a5a91cc409220600fa91ac38918964372904c6050c0e47ec26c9208a3d31814303905d23d1176e29485270aea176a908c33719be4d22906ca61069e2872904cb53219719b48658666a16722b497b4ee39dc62a4a625c43921650d3e1a78c4aa403074439e51fb8c0a181c24e91e996a619b2810d02121be471614d81dca2fb0a740ee51338c0a41743315063877e104614f84109eb70a7c59a4bf381262fca78fc57d097929265d383468a3f2a1c547851f149222b445c8f1f1eb602848318a8c9eb7)) (q (ReplayFast.packedGroup 6 0x14b63cc803904ba257c1df424380d607643cc83bd0a1e10441218c868a1f213c8f1845b84ca204c3f142e7801a002401c843310c21daa102c1a703521d6c46383be83b3076400683bd05ce01ac45788ad2196040401f8e53040a1e8445d88c303ba0a6c7b99150840b00348658101007e08141338e53115a22bc4558afd12be1de415f83bf08b60a6c47c812303ba0e6412688c90a1e007a22dc00d08be1544331866d0d1a040462c41d983b201ac45782e70f26355a0ecc2e7077a22ac0358afd115e10440078c87093a135c34490c30e6200e44af845b115a20a429688f9267e45ac8c381d88a5b0ef445590c304ba1a341df806b0eb622bc28b8ee308c30afc8768247073a007a22dc8af03fe22b477142e7877a01ac173845b0f3e22ac23091e3117623048a28151007e394c14e8f4688c3354c42e445b85ce09b41de88ab00d6478c01584610826257c080845b078911866a98b4b053a394a173c06b08c21e7c3c983bd115647ec8f185d90a5a0b9c3d2855e85cf2cac173803f1d423d1a2afc00f0a9a274a296d1e3005622bc45580391a8244b4007900b02a201bc45d86350e0d11861de88ab00d647ec8f1846112be486c5a5800f1032153401f885b13a511861de88ab23c600ac1328d41225a003c20982e708b72dc458f44118206157c59543bd80d60ef43cc84110ea600240068c270a5a00ec42a8bef047a300c3ac81fb040e06ac8c880210886028c45788f7113e119c230845b11920f14721863a968f1d5c44d445f805a117a3a9c06b077a1e64296885507221d6433684e1253914b61de88ab082201ac3cc8d1a8a3f152c5a343bd882222ac639851f217631c4456925d1efa0ef42968a8d15262a4438688370f9d0ef603587a1115a0ef43aa87530b553df603583910cc619bc92e902c968f21645a343bd915e198c3368e8d077a419a736c5a30b3e31da684c261078931ce28f803d082201ac639842f1a12168c1c88e458b3e2baa684c51f00d622ac331866d1d1a03ec0818031001e3dfc25884e1093d31c603588ad18e131ce03584110a3e22ac457803d0076110c4568c711efe040c5958e8d08c63df2638c6690a96441c331455f8abe31c228fc411137622ac0358e450f261e8428f8e6d001a01ac4578d091ca607740178e8d18e539b60358e450f261e8428f88ab00d622bc684803f1ca645f47a34e45882222ac0358d1b92be10cc684c8af2205147e208851f137710cc736451f80d6147c3c989bb162b1e844578ee2937701ac3c988ab082226ec08183bd001e41148838b14937701ac3c988ab082219b433385710a9a441c34d92550262402c007451f91561044035895f115e147a4afc409174e2d243ad48c785962182208c06b118e1e642088bef12bd104646388ab243601ac3cc89bb007600f442a823d0722300c3ac84e10b32003c0fd81ab171e0f1c07d841111ee45ac2c3889688231e648868d09115e10424ddc06b0f32257e4af8d1b11ee22ac90d806b0f3226ec0078c871d1a4a64204803f09ae0bc442b8cf492bf01ac3cc895f1a37309c911803e92bf22ac90d806b0f3226ec0078c8712be1274398866d10ae03ec3ad869b057615fc2bb889a990f198c33381010812127400749bba4362d2c91a85f492bf22ac746806b0f321d7c3ac8857213e09c408088af08c60f0a463c06b137622ac90d895f1d1a321c01d803d115a346c7bf90b3047a1e8417e8e45118e3f9c1cd90d3917611fa859c8ab1c8a2e3a7bfc06b001e42d457dc4e115f5321e64388ab12be22b43378f7ea05b233c54b4f7f95222a5c6738a8c9b0b0e640ff82ed048d321e4af806b137622ac64391071695321e4558b4b102e26f24afc9bb00d62cac4af8c87001e36143314e45a4822a5a6ecca8715162a4c6358a909b0b00f42d183910a7a167c63b87a122d640b43b1495f93762cac03586630cce04046c2803f12be003c2a888af1ca600bc45680a103b9257e859895f07e20efa6c2c9bb165641148bf83f11b2a003a62cc5171ca526ee4dd803d115a01ac45588af18b2346c7468463077e09c40d5823d1aaf1e847714c59937622bc455921b115a01ac62c8c870cc6003c2cf8b431dc5346e334926b220d321e01e803b1efe198a62ccb2b10b241146c2800e937722ac4579103115a01ac4dd910708c631641df803f05820b148938ee2937722ac45791031c8a03ec90d88ad00d626ec331803f21660efc28b8e53001e12744ea8ee298b301ac5a5cd5316673d1c01f4afd8ebe1d64164886093ab1e840ff875e9377486c0358d53208a003c42ecd850f4b216c01f47798eb608140d593a68ed71d8c93d81ab2749142695d8a9088131d7c84f8758873f139c5a1800e8723168c2cf8758847b1d6c2d3875e80d70c5445c90d5047a2d2c35c806a847b22b445788ab062a08f435c862721ce181c204839f11f214248568fef225200fc21883908a131ae430384092266417434490c322d627541df842f086247a401f81870b321c1a1cfc315047a1ae43138607115a0e7c8b987b10f491026080815b1c890e7e18a823d0d72189c89982438cde4354455823fa19e2a5a11ec8ad115e22ac18a823d047e090c35d86bd073e434c97b439f915a22bc45592f7179a346c6ab4243847a0c5445688ab04863fbc97b4391a2d6391490d8391077e040407d885d1052) (ReplayFast.packedGroup 6 0x77c3ae45ff8d8617fc57e50e78c3a2a02869c6c309ba2bf21acc35913e542ce4098bb71131419e3fb87f9124527f64fe837513bd02060bd8080a0c72a4c5468eb314ea1df443748239046226a81cc7910eb13e465358a7d1f22282a805d20d1469400e6ad84f09eab02447aa4fab81de065c1da4f7f8356082a278ca8b14c2287427889e29efb20ec0d382128b0b2a2c2c28a969ae30a3c1384d578402474a655c08f195533ae3c3878913fd309e0fd823c982330445698d57157d30466758d71142120d641a8ad3157e1e045404835906a304454148358ef6309a2c2ca91151e2a4c57387ef106a32e494b874b10e221bc05f867b0cfa0a0c2c28c789eeb25540df4f5ba16e473a1e6c2d516320f342284f33879a2c62207c7a10ef104ae23f848522d60ffc14f812b081d3b8e558877514f13b7e53d8a7d0f022aea4b4ca4d12d22a5a763ca0107962d3a50cc7a314313ace9288a92990f321c53e8787158d39167f384829c871e6c02c4dff870e006c1774d578f06283a570ca130ff6283a56fcadf15c228aa6aad3132226276221fc397087d354e26b849e9a83289c5148d991459347e5258a530f6e293a679d0450cc6199c2a280f50bea33ca68dca9b0f6e2aba66ccced1dbd32ae1bf8344990f1dbc3ba8a8098e70bd40e7824e98e316b46424a7b8ed21dd453d4c6d85ea093c14e889a98b3120499b8484989b03fc8654c278f0e29ea608c77d15810a86179847d04520a825e1d21715a92d2e3f6886e95f72bec01f4b3582f6336258ac7810f0627fa561c4d70a4128660ff875c937b05bc22948d9893a1d6242ecfcd06951e4e759800e8ef3216c80144e789ce10223a9c20107121cbe8528d22877b0e4424e840885cf1e841008389224e1d7c5a48d2283b3216c3f4410382060ef435e806b05ce1e640ec86c51b5a057c080803921ea1cbc42793851ee91cbe03582e7077a040c080815f0f32081434e86ed17d21de2376c0390ed50ef6035810305ce1e6410283bd08df309c01f43bd83b201ac173879911ee040c1028409077a1b34271895f11b211bc00743bd840a3b1c42b82f1182a376c376827a85cf22b408183bd03b2057c08082e711561a744de8f1d0a8a2cd464f451f8af612f2173c103077a057c08086c500720764035876b007200ec430800d05ce3ccc3bc4463851a09c21dec3bd1156040c03584630f2631c4397851f007d1cbe035810303b20ef445584630f2631c401f88ab0f2631c43d093970b4216a4334872f04161fa462a8b35085e0e141dd90d288c708144568c71007d0ef6455806b077a1e4c58a43bd80d6040c102895f007e11841df83c9115a48620ecc10300d607643cc88ab040a0ef40068c27007e1af4080815f065a4e14457846308be31b21dec06b020607643cc8205115622bc1de884f08b647fc07d87530d7a313240cca73083a291a3a9c95f0ea600fa1dec06b020607641de803910310ef63cc88af040a22ac4af83bd001e00fc237c46117850ef63cc820512be002c01f885d10ae118429688f5115a418c44c42058b4a16a43ac41d991560764081806b115e0ef445682050f4211bc080815f270a2862237c06b0206076445783bd115a08143d090d5007e31c462c4205840a00e4080815f270a21843bc420592be00fc729826718e2304410243bd80d622bc0ec8103077a1e4c6398ac318e200fc0808b4b001e153473791070fc211bc3a889c498e701ac1de879303b2040c5618ec718e33d1c42d826b0fd219847ad880a958701ac1de87930f4222bc50ccac319ae499462c8a29144e286468f89f698b32b0c92e920a90bb1b348e08408877b0ef40ec810300d6217462c86cd0812257c8b091c098b321741de88af02060404626c15f1696003c2a68e6f08c60f025a5c15d02be3eaa595c8cf11a61fec93248d98d9a39c4204485d877a0764081806b15fa217401c86c908c2257c5e191c090bb0764081803f103304040af876ba27e0f1a1dec06b03b2040c35e895f1d8e1d4c45683bc8ea7216c13587e9178632aa1dec06b03b2040c35e895f007e11841de9399158514b615f82bb0eb5118616082c50eb50ef6081806b0d7a076401f895f081222bc0ff9127058a2f0c00784d7058a4aa423041d9915601ac08185a90b4a1d643d08dff272e00f401d81d90a3e081c221852c83b301ac45781030b4a16a46ff87590b421aec01e803b03b219a44e991070afa236457d800e83b31aec01e803b105211bc57d800f11b23a3423182712071040e1de806b03b2040c3cc88f510aa17341c8889f112e0a64121452d971e0f24208d25d11a22b0a081c1d9077a1d4c3b5806b0a5a0ef40ec841102061a24861916b04c20efc20987a58a1223923b5c6630b2e43da3a9c06b077a076408188ad115e104411e81fb1dc51cc627290e6820701ac1de81d9082200f4455852d0e621e4c414846f15f6003c081921b0cda10bc2d18e448e6301ac1c886630cda1a24081800f09c2127c3ac859d0abe22b425e455f824623e43188529175e0072296c06b03b20ef4208852d00d61e4c3d091508a5b22ac03581d907224a8c331450f989a2a1a208c54b10b21cbc121d0c30cc507661de806b03b21e642878243001a309c01f81012195090e03583bd03b2143c47a87990822003c64391010d12090c8b582f70a5a00fc2198c0d1aa9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x135c257852502120204243815b025e0352084c88323b5022e1cb806322510226016802f0ba2076c259882b168e149202bc397003602242c381d30f46475c8ee85850062015c17c91e51076022c01f817b01aa019420184d71981022e2e8850310aa15f444d40578b0e1614018801b03a61e8c1cb91d704260194894803f0a0615ec044808b0c66136c45a8f5b040a015c33180a10211084e2c385850062074c1cb801b0f4647741098ee503a60e5c00d87a323ba170c00745db906631a22e1c08b0036074c3d18633116a3d6c6a9458583a61e8c89f41d39166074a0fbca8d0ed22a3a0e9c8b50112006c1cb81d302c6035403281f7097e4bdc2c3839705f21ed485084031076003466041f7811618dc1cb81f683a7022c31b839703a612fc45a81f7a5ee0be485081df152a2a346118a8e83a722d404585c3019201942c3858503ee00f431686330c6e183c1cb801b03a62fdc12684d31076069c190840311fa317a2e1c5870b0a07dc01e808b0c5a18cc31b860f01120e5c00d88b522fa34ec0e98bf7005e170c12684d3107614945bd9185034e11ac8a8458781120e5c03481811a75161645a808900360e5c0bd80d50072022c31686330c6e183c0e98bf71076134c19084371669134e1cb801b1efa09320fbc08b0c5a18cc31b860f072e006c0fb8065007e22d48be82ed09a6074e3da805903a5134e01f86cd049a427c16084d30ba2226c2be852489a7074c7ad864324da3c142c285870fc907de045863709a607dc02c803f0112006c1cb80d505da461c190883a83ef022c31686330c1e07dc3d787b503a507de00d839703ee022c31686330c1e100c45a81d288070e5c00d8c73080600c2269c01b072e07dc045862d0c66183c06488b522fa134c0e987b50805074e0e98da719f9134e319862d0d9a18dc00d805908063d6c00784ad0cc615dc2924403803617442928213895a003a045c089072e006c06d8c07042610fc032817b1166100c04581f709a6330c8559027062a01642ed50ab8116022421f817b00360e5c3d191d7007d409e85585dba04e149c2ed857518e600c2661c08900360e5c06d8065080610fc0bd808b03ee134c4598213180e003c26b849d198642ac044843f00360e5c06d8065042622cc201808b02f607dc269800f09ae00fc73f9027211622d40e780310ba24bda661c31500b2198c85c902689a7330c305408ba2e6100c00d80890426301c045831500b2134c17980310b8614f4952852a89a745cc044801b180e0e5c06d831500b20194109824d1076069c00781cf09a6478401851738426006c3d184db0a52170c018913f839e0bcc41d408b9166022400d839701b6019460390ab227e22d4045513f872e006c17c85cb049a20ec29481a709a6003a855c7af0f6a022a201c8b30036100c6cf87af0f6a1e8c97b4cfd8dbe336e5968a968807022421f817b00360e5c06d8065180e1b340fb8cc30036022421f817b180e100a0fbc1c503ee00fa5fcc065001d100e30486cc842f135426986cc84270e5c03481811331028e10b803081172a5c54680a31525022604580890f5e1ed48e941d3956a2ae455780a3965a32b2045c08903a6006c045803b012222d4051800d2155028e0e98397011605ec4cc8089011e006c192908a811702240e983970036028c8bf88b5080600fc26c84d322e6002404588b3042609345fbc2f925ed100e0e9917f01120e5c00d82ed107609340e281fd227e023466140a38112074c1cb801b00ca01a405a8bf700a2100c29384d309aa00fc05182ed19b52fde00681c5116a2fdc01f917309b242a2201c051095a0ffc01882f3239d02260e9839700361e8c8eb8089007e136c8bf852900ca16745d58ba9014502263d18397003647740e9808902b605ec007899909ae01a429485270aea0ffc2d9803083a70e5c00d81d30f464774201803b19fa47541ff440380360e5c0e987a323ae02ec060862d0c6618dc01f84db08060ffc8f48bf9064d47a61ff87a323ae00fc26d88b51856028c00588b30976121c29285cb11f9100e0e987a30036100c28151d783fe0bb412651d58112003c26b91e099fb02ec0e987a3072e006c8ee80c1064e461c01f808902b6003c23e84d717f3089c3af450389b6170c29244038176074c45a87a3072e006c8ee80c10c5a18cc31b84ad0a0615ec007912900aa22cc2018327230e00fc11e8759044e215467e4403881a183c1e480710cd6100c5538ab90d3e2ab2201cb2d11a5074e1cb80bb116a2fe40e9832708064bda0e9cbf903a6474e45992f697f303041cb801b05f21ed4850883b034e473c1ff81c503a6474c00788b3095a4bdc00d87b50ba22fe429251d383a60e5c00d808b11664bdc3da85d117f207140e985250afa22cc97b82f9113609341648212a39f461c126847d0682084a8c3c03d00720bb41268ba708f945fe1cb801b133214a429381810aea45f61ff91d700612fe61cb801b22fa023426c84d50122003c5fc803ea2fb0e5c00d917d049a20ec0d3913f16a2022c0fe803f09a645ca89fc213007a00e489f517d85f222cc8bdc8b525ed45ce00780a322c307140fc824aa2a31284206857d226e228456e9382a27f13ac899c00b014544b60ad8444a25302240bd8d3aa227348c10090a4a2070db4183805b063544062ce85a90e0d43d68ea8606a1db) (q (ReplayFast.packedGroup 6 0x15fc7508cd8a20b11f49bf91890685101668284052209479617891e6a387061c319870898db31b43ac516f91e6237a89ac6a5143d41164338eb310dd40b65918ef880cf019c00750298a024812813c5a90d993f3e2408487057a0bf26a3c5a51a8d1cbe100879d0e5d3e2e1c391c280c302c4059804300c13d6e385871103e5297601d9026894b242c2528b1887f30c241808a5d07f228b2783c7e30b461f9a37ec8590df939be1c08bac9c7710e47c54e2185ba1dfc10f4e1b807600f42204dbf878a0efc0ab84429b0f20e47f54d799c762a2a6b2c5bb1eb533661e08f9f024e00c2660c3f5077d2e5e3548cd8954b41149cf469f9b7e1a7a541c26d078927ce425842511c9218e51d8cbb14a103e647d80f88fb71c5470d461989c6104630286bf0527182467e86048473388455289f30c322a0a04cc1c3265208e430786090c0a1a740ae86b90d7e026401f809d17d238d20e1c1c3152902661138b970f464ca430782390c120264302815d10c60a4c02a80090d3a10441058d79101635648d287e2841700fc105939688231814304815d0fb60f240ae88b319820fbc80784111a9b46943f08f470a7e00fa660c15d0d3a35648d28d650fc61d8c97f803e972f183c11c8cc12651218e3cd873a8fb71e5439d4293a652183c11c86090c0a05741138293003a1cec3ca87db0afa361a3edc00b02ba12ec45985231052166c8d28f068ea30a740eb473b840a1022149c8b3052622d44144293a652183c11c86090c0a05748d287590ec61e8c0ff8e5119f108e699484dd044f2e5c54a40cd8ae644c48f24065916647b4795822700ca033400781fb038a06b414987dd04da33dc7e7873a819b089c19280cc8467057481440cd8466138424e84e3044e22cc8f68f2b071a08e4419885b0ea21d5c01f824b048e05ec06682f3106233dc2bc8e6f11c61a743808da884730e3411984e1093a003411382390fd2270490b920d05da02841374239846612743f489c1014239ea119c22700ca015c45991ed1e563c7c11988590ec607ec6a6800e8467089c0328057116647b47958f1f04721d643b181ff03f6003c119803f138a10cc39dca9715262a2411dcf0f149908e61138057116647b47958f1f0fb21f6c0328325093e003c0fd81ac845b10cc1df4227871a0c9c113817b047246941164239844e05ec0c3838d116647b48be85731e56450c67b87eb047200f42d2873b19b640b211cc65b071a00fc90d82ed081e23f423f4227871a22cc8f6917d0ae60c9c795914300ae3c7c89a82ed0476089c11c875b047a035441987db23d200fc0ad81550786218a89ac38d0cb611f490c916f243621643f480a1226908b63ac822d0ec5486e90b81d9007d45be0ab916ea4330e3423e84130cb6003c24f84e1242e2dc43f45217a26a0b0c219803ea3db00b4015840100d247b4418520d88fa031c122423383fe08cc59a803ea01b4034904847f05da089c3ad823d10c148260a892a712bd40362438481044e40343ad51ff8c1a181c26e864099e3057c67851fb8f3a0be412351e99cea467254ccaa7149e2a8c7878a98a3cb1f643ac51db909e204444d91d78ada1f828eac8110ba6225a8e9d16b0866120a8e7c1870c6610fa8bfc2010f3a3bc28b9c7050e06175431f51519ca21832611c1e9184544fe4798b6b090144f626d8d5ea27715846725129951a1dec5495125851a0bf2891c00d005e15f489b4cb78c3632da85eca4f061228da85cc37f1c1d42be65d85f119bd2df65be8cde9dcb18cc00d8ee49bc7069c1054c93836a00047ee83170236378a0c7c01b1c3e024c6498153031d2d266ab8c1904022bbc5a4815b068d42ae47182b711cd2e261cb8b88a13f3fac51b506591f22322813c03d08853df685e87489ef31fec6a84f5b82e2187c3724dd59baa2a32799c7f7119d260e18d831702360a2c4c14e9f802605222c8cbbf109216443a647ad914e228c3bb8c9911c24b0a03dc1e906be1ddc3a488a506720cd40a387150e9a078c3d6807b00fe3c944838e9f1c7117de2ef86ab1b7617dc24885349e470d9c46b4f059cca3afc36f4ee58baa1ed42944dc585f21ed46a24b6d8d3a32ea3d9c7b316d9369e31887b11e45356e2ea85229aa700ac13288789a8717c44754b998c4a2e6269dc1330d3115d62ba857b0e090236048808d08de003a67ec60302ba1022661c62b09ba1e7c660c605040a10240ae860898db44f43af4c2b97d63a1c0488bfe98332bbc27182010f2e08f46ab9125001e345c8918c1c982b1bfc383812d03112ebe47c8631175d0f3e1e78f32980f37145944bf7893230625a3c3c5077e055c7c04af99a862a1a532cd5b25e10cee51a8b0b067528e62e99270931328e420e8a64910714b460a47618d823de234fcf1d215e0f0231bca5914a626ac52a461580f6185434f45c38ffa41922c3c20116b5131626084c515f1161624584cc8a0f387c1a383450d821afc5d344038e3622a2168c7a10ea50a86730931085371274109c3910aa1074e228845305a22622084ce7b0ec1022e5d58aef086e2d22044c4d7095e1492040c01b072e475c02b82f923ca20ec01f817b010200ac14e828f0536074415084870cba056c06a806d227602243ab850718d9022629288831abd020600d805705f20e5c8f2883b03f602240bd8c2b23ae00c40ed808b1982) (ReplayFast.packedGroup 6 0x3ec486250cb9f9a2dea862cbff007e0bc444c44038616100a85dc1c523f52e061c38b80a16b182430280910e7541ae2bb85d6a0cb3d3401f408d89c613940464b8181262e02831c6331ff1414e35a9052a093498c54b502f9cea42e2806c8fb07fe120423f818520070bdc0184fe78f36172c44b4f878d4232ea7becf7d02aa00227bed35102aa041a79cc4e50c092efe5df88491f0d3cbe85283429c0b18a47024177827a05da796c35506023db25b1c84916c53c4e4278f019de242cc73d4eb18f3a0be480e889b11f62c5a72fc41d1e45395e358906a903f237440f4b89830e23ec5c44e0587060e7a6d6c14711cd300e2ea88fb11062ffc6014d85840234841c090a49adf104c60c4d0b870a419204fc15b013d33f6354912a8efb1df42dd82d5225e21d441f8ced0b8533d60c38383090930862ca82ab19d92cf68478ef503fa394240fc2f90baa1ed46e288a1101e207c4138b9b184203e40c285a91c1a2cf42414ca38d8202445cc4c4da33a08043ce90a4984f3dac3778b1a98131ffc1ee81bd1e322c425fbc4211a152fc641f8bcd883e23925e5c17117452ea634e860325f52e76354813d0dbd022e3cb808b1a41063e1c3862d031d2e5e4b081f2894b3a043938725036a12925adc17f0e092d2e0ae91a495732ae42dd8ad483a70dbc0e94b43917206c257ec70b1ef92bee1948e04958700345fb4a498ef62d2a516c77719c51d9e30e8bca8ddb379c37640f78ece4122078c84f1acd003e07b800e80db03c4007406380c6003a020c041001d002e005806c820f002c08340098012041a04ec0090139027e004809e9427284c6658a8494571364316860a86a70e341a949d58d5628dc20e8a6292d3041452648c788261202430cd6f11c9139e3bc84e6903743545154815993a1a9c7858b968f674c8c46847538c0e183431284e883b3076401f47319646239a0ecd17103b118ee7398d348c571e2450045ff902a2a5a292c4af1585141e0c386330e01139e01f8859180505363128bf080ab10bc660898d07ea3dcc23f84811b0644941468031175a319402a800f04e2053440d926b00f910062bf848108fe04b414c8030873f024c283439983d20d443b68f1281d303a458d4389860222a2173c38b0c5e387c578838919460b9a1c4c62f15e2139470f815f14910d4e200847c85cf47043018d16857f05bc37142a597fe1d72121c103249508f68f38ba881ff01ac3d088ab115e03fc11e839911ee0be47a68243054a2ebc6d68e570cce198c6b18c09090a055c01f42a59fae2f3431d424380d63d3416882f911ee0e647eb87a10c4e18ac5f78e57003e00fc67a87b30d8a1d5c94a8666847b040c455927c81ff040c07f823194c229342848cc881ff0a9400488af00d61e84081839901fe08f41cf82310486093c6c2801f007e1b14758424387320024457806b0f42453c0ed802b00de43a44af818b08f908f61cc87a111f22ebc00f82d1057e093a118c06b0f421b0c7588731047903fe17680ff11f20a94457806b0f42040c45582d104620e2211ec8ab24ba01ac27287591066418a118c231007e39c4102835284631b1417340ff85da0e64152806b0f42040c45588c905a203fc273863b1fce0f2412190b521760b9c01f84db047a08c429244e78bfe0b9c01f8e7106a70e4493042e7801600ec6264243840a1b340af8153090103fe1cc87a11192002c5d7862701fe08147808afc81ff0bcc8618baf00161e841218667072203fc27342bfa29e4032152c10300d60b9c430912703be22bc28988ab054a27d452392e106a628b2152c103057e01ac430912703fe1d4c1cf8f2d05ce1e843ac849915f60a94455925d115e231c4b4924b11f205fc1218f2f090925a645788ab24ba01ac3d082bf054a1d4c1cf800d05ce218489381030eb2135c0ff8f2d118e007c7448969049e090c5808e5e84870bcc12149699d121e848a78b011cbe23e480648c782060e645328a4d11ca3d3c744486180d60afc3a9839f05ce040c3d0883310c227540ff852d09ae007c12683992495218603587a1054a040c796886100764312173c06b0f420b9c5d5803b007221823a9c00d0f42470493689d50ebe080479c439f915601ac4578103152e0b4498e8fe687133f9c98e8a96857f01ac45587a10206003c61381fb16861d6c43082bf118e00e467e8389073e137404f8d171fce0f244b4839908fa358c865439f80d61e8461381fb0eb6218415f88af0206007c12687530732400a1c4c06b001e07ec3d0839f0c4e2d6c5ce801f013a0e24126439f80d61e8400781fb0eb620cc6138103073e027c5d78d17249533f603587a1001e309c0fd875b10c200e4463869d19fa1ae41cf809f175e345c8174cfd8d3a01ac3d08c2703f61d6c4308039118e0afc36690d319fa007c68b824d073240ba152c54105493f9e92e8d5911a248aa46cc48708fe05447f342a5854a2364109526d89c61d62152c5a310c20a9401c83bc84230b1c1084de19bc229ca79dc8031e7549960fd8b5a9e733ce4430803b19b9400e8018a4ca46b0b0c71a8deb03b1488e37a8404a4371a4c5b5521985e249d21a4c0c10691485e01d803910c948367d68a1ea40b049c1e04095812a003a8f6c2c9057622628f3c62b0f3e137475885a9052546260c388fb090d302e01c8c0a88eb226c23a889699b3))) (q (ReplayFast.packedGroup 6 0x442401f801f05dd0c762e68471113e124c7508876808b0c0c1eb831d19d21c6c7a788d30ad2047428c871f0dc2011448a8ff7127a24441b688a90f9639dc1da4ac19e9e077418188a903621f2c52d427f86d628041aa8d5c808b0c0c1eb831d1e9e09fc1da80451d7a050c20988d3023a32d467488cb12220dac61f835506da280402f8937128a03bc3218b651582357651d8a3117124c4a560c9e314c2336c17c894991f633d2488c1dd15291c5e04a803e8dc30c0c1eb831d11a604747a78ce903ba0124370827f1d7a0ed40a1864b01de252449d87168dc3012408e8569122a24f438b451986060f5c18e88d3023a33a40ee851900921b8438bc05f06da2a52370c3d711a63d3c2b48303126e24f44a2891504fe3af41da84270c9603ba28cc30307ae0c74469811d1e9e15a467481dd115214641b6805b15823cf43704519860622a47a792630f8a0f5c18e88d3023a15a465a8ce90e3607741888d5d15823fdc1b5851904fe28048bf83b51576011438b8715122135761eb88d3023a3d3c2b483031e06357265ac71b1525259e3688e9a8e37077454a871b10ce3d3c3fd8edb07ae36644698db108f638040898f5f196a065c7c489669c033d3c3fd83d711a615a476d8d9906062454493819b129625644b588a9038232d40278197265936c61eb88d31e9e15a476d8d99060633a418e836d023a357648a8927127a25ac734471b87ae077443388d31e9e15a476d8d99060619e454a8915124e248c49e896b08f60c54674831d06da39a218ac3d711a619e47a7856906060c5438d4d3b9b62296a65ac3d706060ecc7af82af1b611c6e0cd88a884a72a4c3fd8a8c81d70f5c7a788d30cf2419c2b483d7060603ac18a88a881d71c6c3fc80ea81d311fc8f9812a81cf296c924825301ce03a2075ce1d0f9603aa18ac64b1c56065c7af40eb81d60ed20cdc2892342066a0eec31503ba01ac1eb83ab1e9e1fac6a7871f1aba1bec549884f11ee1e6478087e2862b34ec53041dd9a76298465a8315151223e418183ab115a2a346ae81dd15261e64454870d1522213c71e8f130fd247548984cb59196336c65a43159a9e2a3c69d83031c061c2c4548a61151207765498cb511ee2be41eb88cb06060c441d58cdb0c960c541d98fd708264ed450081dd1d1e33a269dc3031602105c61887eb14b649241288d3b1a9e1c7c931927d151e01ac3859299151134ee61884172492044c580856914b60c0c75e83d71a760114493892312b224ec5498b031c0233a41b2805e9c03065c0e0841706220eac10a8e0126a934ee18c831d06c6065c5498927160634ea94cc64b11514a563ce901c83371c840cd527185e223ec0c39189090a3a848d55261805e00ac34c4fa1a11e3e84707512f864e433645a81d69e4f0e1c7e64f2180de002c27e83449b671e4402c4da78f3a01622e2c62d0a4614ac26e8058899f17142674d3b92b2070260bc201048d2d1e049834b04122d1c01f4c03a1924d9c1a24b478c5242724eac117023602ca2cfc3811cfe0d1486e8e750b3e18324c4c8e311ca27544c44ac38b9e12cc29546db8db62a1a474d1b90fc5147665a8a4c85770aec23e44bb82e20dbc058439582fe474a1c5c79f0c62030c2ea8e97115a157c00e8c0309ae14ac60b92ee83bb048c1cd8187090a12048f98297006204cc09787091d4e14740104109877e2d1c6df82c70eb503468dd83be819718c4295852909324982061c7b111ea175406580c3005e15f493840c3819644bc31887b111ea23242ea80c31b661bfc068817d0306367c6d3803f09322fec41584ba8187032c31887b111ea2324897838b0baa22ac4568c17158612640358da71a76030c06886090e0e23a401e91012345032e89786310f6223d446485d511563c8479380d10e121c1c2d288ad252a032c44191a3007e213c35e869900563ca493840cb8f6223d42ea8631119244bc79380d10e124a544568f210e0e169406180cb07160e54455806b226234ec34c802b024e49c40ee8f2911d2135436092af007e43349c28109267523a634e86cf00720cb48d1883311d14a56017857f24e123a653288e8a50b00f401c86cea25f175447a87b10c6200746d3852b093244bc930c8ad097546fe2108165237d1e2e3c582d9100631828d4cb0321a928ae0498e0f202a09b48dd8a2b235216843f443158c4e2cb4457862f24c203fe59683150cde03fc9424cf38f42103c4278bef21ba33cc01f40ff8f4222b47a68bef01fe437401f884f19e54a165968103149a2a4c45690d51aba2a3293ec84f0fc5019e03392aea00b20dc802527b8f4630a2939ce571bdb33b47b78dec9cd3017c0008e68a4d71e8c5d551b988c243cc44d4beb97d618b426e81150f2a024430285a9237132de3558cb6a4c33b3c0818a4ca4bb19e449151e787920f5c1df8a4ca3830b2c965517182fe00fa8b0d0d5116d453e0498c9517d6008203cc5df0d5a01e42fc513d859e227211ac01b22c2175431982350a5612645fc84fd01b54276360909c9b4310846d0512f805a174c2bd8f10a21323ec17c85d5221137de33c8df6a257177c454488582fe23ec44285d323a5145621985149d0b172c01f46639d0a14d22cfc5a50b3e198a893c3410ec51d763ce82010eb943a642a913ca1a701c45ea4865913211c443250c59ede31a27d8c8fb17fe) (q (ReplayFast.packedGroup 6 0xe3c35d86bd007e061c34e8a35197622fc1f78a4c917f293445ec431077e0ae423e48778c66061c2ea92711ff11a262e786890e011f2e7b387ca9077121c14c8fce903f18cc0c388fb1ff2442c24087c9254e057c36747cb80ae28023e4c5d5221649c472847af830e418a3c3c78718c51e865b891268e430e045a446f989ba189429446e196a21b4e5ff91928d3f1e8c26e862d216918be35f8ef48b7b0e1c5f9451da13a00fa207ce1b08820b2c91a439da26a288217fc26d04ca379c079854300610a4e01c803b01a236fa121c7b5203908f689889d280db028403640ff960a4d2c471406d8f4201b471e875910b208f414986270c5e03fa11ec7a100da1d6441982d1048501b645582d121aa22b43d0806d047a3bc40ef8a351fea298211ec6e1152501b61ce840f0f42138c272823d007e007c03680ff0d82189c3b08097029e07ec8a288bf05fd03fe45588af152622b407f8cdb16562a5a07fc103152e4c8c07f88d280db103c01f82d111561e844278ef103f6025c3b0806d02061b146799301087a16f45e4869a80db22ac04b8761109e08f445790d519b62a5c28e8607117a1a7c0368d670bea43ea34fd2af00de00b42eb9239112d147645790d51156438c0ac92af0d3e14721cec2d1081e1e841ce86d3125222ac54b8a6121aa07746188a4d02062cb2369ca930da622ac86a88ad0dc31b840818a4d03ba2a5a370c6e1155a29cc5238f37154d1b4e3698e708dc329845818a8c8487090c4c446d3915618bc04888c90ec2240a334c7fb155d178e17c88fb1b8a44244198bff0fd605fc61a88d08927173424986fe8bc301c45cc44ff85f213fa2cfc81f221113fe1cb90a088f7003c018440b86863c9c1a543d7830e0e0431987af239e006c4cc90a3011e2b0c018812f0262461c01f85c91b3e141a1dac37d040246743d190a486f3104c1ff85d306622ddc38243318afe32f447243158f522ee2177cd831ef909fe406927c8363026c8d2419b89c61d8c3028b4b0c1104368d2876281df3c2416f40eb82fe1be4616925281d30e3c8c4407d84ca0f1202cc54d00fa0cf4861404585e600c2008c04512220f5c00888d3062240ec6db810d05de1b82022c91107ae00444698215008a1b4c027c36714c101167a783d711a615a40228289060624540cd894b01dd004638d801100b201141eb8f4f11a60a242b480e90362296c0cb804f042a06ec7fb80451e9e0f5c469856905120c4407589671d9d013e7a783d711a615a4022828912460c0c0cd8315009e22a20d8c0451e9e0f5c46985690512016400880e9122a25ec49e81dd014a111c18184230362066c1bc831921e222a2074c1dd0e362b4c1eb88cb06060c441d5810b0cfa044c3698ab707660d3447d818708263162008c059088e01140d7871b03ba0f5c1818f4f11a61fac1448569196a0cc433e867902261b4c17783b31ebe0d345008413032e0be413f89491552369c707824f107603a454d801114f22b94771840b155e070439e89590942268c27f43319e9e0f5c4698569008a0a24181891512960cc40868215033603be4548669009e00040cb83b1076a109c077404f808a3d3c14483d711a615a4493896b1246255c48a894b0606070462b9327009e03bc01981431a750cc636882ef0661102e1448c570e424c9c454896b0bc617844894059808a1c6c0ee83d70606016456989f108f63d3c469866906da017420582890ad2245449187c91d35016602c8911021a08542cf866907ae234c08682151e9e15a402282890606279c554836d00ba102c48a89230f931f244a5895718ae21da2cfc0591222190c2cf871f021a08547a783d711a615a4022828906062a2c4f187cb1bf20db42059067122a255c4a5887783822f8c7d547cb87ae278c1b6840b0f91167e02c8f4f24c61f143218911021a08541eb88d30ad2011414483030b3e4c4c18c86d3122a249c0cd893d12d622a473480490f91167e0ee80591e9e1fac1eb88d30cde498c03e87c5122204346d3864305f215a40228289035e0c0c1c0824703f201043e489e913d637e40da87211246243c45485e113ca3b5c2cf47c99e9e0f5c4698569008a0a2438d830306da017448a89271d363fdc4a5896b036a4c9c5f180ee81d30e0460b405980b22442073c70f1151016607380590da20f5c46583ab11a60bbc07486e18da60cc2074c8fb06220d3498980e914010cc602283d711a63d3c2b482890da219a474d42ef808a3d3c14483d711a615a438d833116860dac92486d31fee0bbc56040e78da2011438d83d7060624447a788d30ad20a24073833116860dac36987c91fed039e0ee80e713ae19a46d389e68cd301147a7828907ae234c2b4831524b9039e0228f4f05120f5c469856906060db402e8e9b062a248a02cc8fb0b9a1b84368866903ba160c01d80450e360f5c7a788d30fd615a41448059155619e46f480e7159e3fdc61681bb113a0be450846698b06011438d81dd07ae3d3c46985690512016433489e701d619e47fb892303760c52334c0451e9e0a241eb88d30ad20c0c1b6805d1d3637a46de40598fd636cc02c866924c51b8647d86d112223d3c3f5847105f201147a7828907ae234c2b4830313c628041b68b4300ba415c74d451981aa03643198020863b061c18e918885df192c74d40e985f239d424280e902fe) (ReplayFast.packedGroup 6 0xe3c052800d039a06a40d3828f03260ba405a84bf09b20ebc36584331e8102d634e862d0c1202d405b827921510ba631684dd0c124e5c04886ca8327083c016821700b218b42f58a350f96015c1c780a5032605ec04880d8851f06a40e6820f005a085c02c862d0bd628d43e58057014a18147aa8aff097e0024147429d88620f0a147c3c5075d064e0c98009078a1b2c2d085a9272e1fa428a420f842e0164316820f053a0ba4147817b0d961a246cf428f853a0164316860905d20a7402c8217041e18b402b838f01221b2c6cf859b016e1484193828f116a075a147c38f064e085c0158295051e3df423e83c5254d0ba614e82fd00b10a7602c8217116618b451a87cb00ae0e3c45c84bf09ba135426c829d05d206040188607016a01d40e4832685d322e42f5838f014a22d41d78607012200fc218848108fa0bc447e429d871e1b2c301817b02be0364240847d00d2400c47e41d7a0fa075a107c2e9030200c40bd8217116601643168057071e22e410788fd053a1a7436588e709b2104c166829508fd0a7617e84dd116a1eea107c17b042e01642f58a350f96015c1c780a50f361e9c17b820f08fe0a74365803f05fa10c425f83ae853b18b426c82fd059a0a74934420f85ee1e6c3e580590eca085c0bd862d146a015c1c780a5110e11ac43e820f05fa1a7436585a1059a0a3c3f28cbb077e405a166c475064d083e43e87a70f3617ac25f84d9075e00fc247825d041e0b32174c8b300b218b41c788b9065e135426c85110a4e037406f809100d200fc01882e9039211f4243923d110e23f2197c8b300b218b4302838f0d3a09e613c832197da1204449847c84f322e447e88c711cd085e1c782790a160ffc02c862d065e1714305803f0c0a1a7410b82f10641182e31686c30c09171604886c50c1514568af804b202d0cbe02c85eb146a1f2c02b80a5097e137445a83af0a2a0cba285c279116622e402c862d0bd628d43e58057071e0294017850b11fa085c7e783ef0c0a12fc26e85c48a4f2fe403a80d88a1700bc02c862d071e22e472185d10a160fbc28a88bd065e4374290857b22ad142e02c8c2b0ba222e472180590c5a17ac51a87cb00ae0e3c052850b01b2149c29084bf0b8b22d41d74527805a42fc2b7857b0cd5142e2e888b91c8618b42f580a5116a0ebc25f8529016e18221d7c3af06122c1465d842300963db42ca80018002399a1d7ca5514a6308c4fd404b86122c1465d842319be3d247b685951cce00dc026804b12d622a468e83b704fa1f3213cc8b3117201643168a3504f2390c1d785270a1602d43038b6d1499142e0bd805909b200fc17884d51172390c1d781810c5a28d41c785c507fe00c419391430392293403a80db0a163cfc44d45c580b222e472183af030218b451a85d104e61a7430380bd0b8a15bc2bd928e8a4f390c1d7862d0a4e17442948689817a1822293c1810c5a0e3c1ff869b00621a2419381c90c1202f485f80751afa149a344c62d08eb02d430443af82f60cbc1d790dd05f90ebe1f78057071e10c440583bf04ba09ac13383af225e4a7406391e0865f0fbc26a84d9007e10c440583bf04ce4a7213cc059042e09e417ec62d0c0909e602c88b309ba45ea10bc05921ba1a7445988b911fa28d41c7821704e732ec526421787de3dca0f7c2b9224901660f78059146a1f2c052844709da22e456d88b3042e09cc5438a911a1a09e47a48a8b152e31ac3528c690cfa19ec4228f6f1d7e456213cca8711722b6c54588a70d4a2e4419785f884e722e456d844704e5085e45c8adb088e085c1e483ff07de1514139866f149a0c242118cbb07661a740708664842f111c13c8a8715161a945f088e7149a104c28a8b8322b60f04552929d042e12b44e2427991722b6c3378273950e2a2c54b8d0d0d4a06820f7c059146a029422388b311722b6c6d48cdb11ce10ac54b8a8b034342ac6878f0480b3015c0c38059116607bc01785cf04e623ec13c85070d3a4a1417e838f03420fbc190cbed08f909e613988fb116607bc2ab80590622111c33781a107562a5c57c88d3119e1b6c544915d0222194a139c8b303de00bc02c818700ae0e3c1398fcf07de0682139c38f00b222cc0f785cf04f2207c43b91c30ae215fc319818723d61c1c017868908ea14848808d470d9e0364139884f1a5e003489b4273864209cc90b84d70eae06b45fc4689871e22cc0f785cf2386061c31987070d3a15c42bf879b26ba1f84616888102be121213cc38f10ee22cc0f785cf030e18cc383869d238615c42bf83ef090210cc01f85a91fce1f849ae41ef8c660ffc02c818700ae0e3c13c85d51ff2207c34c88b500d207ba13cc3ff071e06845438a930db62a247e588e311ce2a4441984131a6611f4135912483432a645918fad151101663198187117e1a243688a350f9601640d08d0d217a3db202cc187117e18cc13c87cb146a1b4434488b3120600fc2e48701116a016454b41ef864e036484291f507890166861866f007e233c3f592630a9607bc02c92be92070ffc09b851503432934321838f0612337c7a48423213206845824279917e28d43e581870c661a24368838f07fe22f41518643149a0c2466f909908462c147b681a180e22e4c7bd80d9124a00dc8578069129625ac4548031034209e43e688c987620edc0888eae917f)))) (q (q (ReplayFast.packedGroup 6 0x11c021400197260c24000804a97a31e241124bc989b200fa5d7c307121d2dd668b86ec96e32d943538af496cb35ec4714b4b882634825a4cfe511912d0e62091c6965b080437e8e751a4123b620989bb11da1bf2595c7490e9a1c5426642df850a0b7a58ec2b317b12c5633d8ebf0dc926268558988856316e41584af780e62cc2572c42920952b4e3fc8ed8959f19bc0e64ac19daa309a262c839114a0c141838bf1098a1d1a2f0c5e1069d00562638ced002a052255bc62318252ab61c3872e8dd72264375889a912b0e0c601488f91f62bdc3dd431585f20c52421ccdf1eca2c723e9c3011e911c662ea87a7112d1c4e3bb88430e262efc6718fb51b4a052c5ec458d85fe1f8223dc8fb08f62dac34985d3104a1c14239889c88f723ec07c847b1736223c6ba447b8ba623ec7d187bb112a493a07cc8fb2012237c07c8b9a85ff09ac13282ff007e14fc760847a8ab71f443e987190ab6163463c4aab8af2475a022c8f316d644fc23f81850089264647988df13221c12554c2f9071a11fa552c287050635da54cc8051631296e5fa902e9473045c3724a118e162efc61349fd8cde16024f3ce511de92716159874c937b0be48c4441b88362bd24d6c19506160cd24d1c561091d26765ff911a877b1e5426e809b1dae12bc1de849e9333071c3cb90ea932f213c44d4989973a39945ec41a1973a06824bdc70d225503163858bb3018a40923e0cd0f0dba233c4698eb70ac645720a8c7c113f9028e2e685d311f612541ff8b7502a206145d380a28eaf18943ab496784fe213c8dc489187ca4d7a446c80122751f5e1ba87d68f63061c1bf83ef085e120447d91048eaf13743cd8c750c323b5c304466380d6372232ec03712e519461cb899c8c6b0dec2e985cd1cea4032318c2f924ed078684c81e1009511f623e888d0901189e3b4903d1f1a2d32076c30701d917f633d8f32899342ac5ec406b915a01aa1cdca35245e3fd2035ca8f00d6298446592f70736132459c8a34899323d47ec860f0c62189c53a8a8715f21b6c619439b951a01ac54490cf0cee19e45478a611402389c4d78c390423395c7238cec835b107451a41238d561c2c2fe8e2709963f8432884c90cc5002e31a806b00420e6c7538123030e0374108815d035a002c704451f872237aa19bc2db1e75010e0218336882b09ac923438b805e28e2161c7e321e62272108c0df11221c1c9308131118906b647a86350246061c1cd80dd035a084432e815d090a225488542118736061c47a8757204106b631a81870736037475388f500761734810910b0e1216842d2851f0262127c20a84fc819700fc2e686bf1ffd002e0c3809305e2462424291c5025e084416181ad001601d2061c7b10baa030c5d78fef0716007435f86c10196396a2afcbaf11f218c4685858f0f3e252a1c5c7b10baa0e2c7f7855f0b4a4342065c0cb007e15f45fd494b870a10bc177834506860fcc7be93851c7608322c7c385085e0bbc1a2834307e20fcc7be83c7058232ca0a1c8e711c642ac32886530286163c5ec494987923d8a49ec3db1bd10646094819087172ebc1c549299cae42ac57a491b83f2467a0f2c1e50669244e7b78c3892232e846768eaa920716941a3815f174d231e1608f7e834f069c10644bb802612ea323c647090122fe4ad8af4917b29e468d8ab0800f229418283070e52001c4cb41218022294206bc0d702424aba45cc0111499093626d85cb0a51092e12582950499224e610845691030f8c83988d0846b1ed411a487d83760c041a88316872b494c2e685d3072a00fa43bc799109e2262177c385175a10bc17791ae903f20f457a47cd893a1f323fbc9b31df51f3626f92288f97360467247c982fa43e406b47bb96d645ba3abd1e5007d0dbe41288de816705c41b784bb1f2a02ca3a5c14f0689199634e86651b511cb65ac8cbe8d973b5c80a46898872381a305c8590fd1180e19f92ae8b8b12fc81c45b197de2ffc872803e8a4f05a416a452382e20dcc229427d8ede09f441c904711c509f663e876f0a462d9c0a58af510721d2c93f88d1119e047c13e855b1631148e41c8871054e310a290c8391e1221c228ac03d070239d45e8447588ea00fa288c04d0109142e0db83e71949139e807880a891f047c74d447588761daa235c7f313050ebe9898316865f1fe43fb8c388643196432a8e2b0cea248a17ecdaf142226b452242e984c600c2166c3df13790aee48d8a8e851f23e41cd818724ee20ea13cce371541085e2d88a66818724a474b80c2841f2c547118a08839b498c4674193913a46ac17d409f868e027c1a140b78f46139a05ac8cf0e5a1fec988405980b202dc51a87cb016a0fbc26e8be7149902d602c80b5016e328c0c9869d0d7e00fc05b8059071e015c05a818709ba238c41987631ad2474415d419389ba0bf205bc0b5116601641c7917b030e18b43e48ff8816b02d445982170792336c96740b5842e016431685eb146a1f2c02b838f014a083c05a8327032612fc26e84d9116a073405b86070d960cb41d741cd805a073430380dd02f61b2a0e6c4bf0bd602940488f7d007e202c1d74193871e02d4193820f005e0164459862d00ae22e416686050c121a7405b8193116a42a419088fd1f9d064e25691df0a4502d6107802f00ae433402c88b3042e17ac51a87cb00ae) (q (ReplayFast.packedGroup 6 0x1a3e3478a888d8b1b1454446bd8d7a2a2235dc6bb15111ae635c8a888d1b1a34544468b8d162a222a5c54b15111b0e3618a888a7b14f4544454d8a9a2a222a2c54515111f4e00684e318d90cc62bb833086ab0d543e94967901a259a0f2c42903c928361c19104938740d45bc493d87b224f24dbc3ab261d0c7647d831c8dc31e6c370436586ca46fa30fca130c3d252e1b38c08826704cc90249319786187a156c2ad0b391f5e3c687d6899f0dd455b448b8916133a426c78d10990a4e1bf8fa0845b08b4149423586fe08d2379c6f324451016479840481031e8c0404435886a43ba44ace75112909363cd824c920f1e8c6c2490586f62832200cea1080114963ca85248b3f23cc2cf49018ade448a47fc38d22f902263ca8088873f18a41cf48fd8f6a37fa47ccacb0c3d23de312911485ff09b417f48f5a2520d8a46ccb2706c5230e571865491832b9c1b1481b95da206a45fc499205122ee5ff8fc88497006c3d1824a916f329c3b3867d0cf63b6c855813d1a49013e0278a1c8cdb19b4544484b8eea131c7708ef31092212c6e148af88760d12455d1e31511092e100927b04963e9c69141fd9dea39440fe88aa915b18342cc8c0f09d122ae0498387068d1d263b7874890fb26dc56a41a980ea06a243bc34306f60e04767400b80162b7a17ec00b05f920d60058c108fef002c8ff47db801645ca3e1c00b10691efe0058b248473002c11c409980160262113c00b044d070e00581c28f7b002c48247b9801635223cfc00b13851e6600593288f0b002c8e6477f8016410a3b0c00b19f118e60058638874f002c1d343a980160ea236dc00b11fd18f6005863c8747002c1d143a180160e821d2c00b074919560058a448c8f002c47e46418016240231fc00b116d187e0058ad68b3b002c56d458d801618fa2afc00b0c81149e00587b88a3f002c3e144bb80161efa1e1c00b15b90e661248397003d0e260e2930886c7002c54a435981362f921a8d06d215633b2190c16f0dbd0ab600581c3031e34d2147c51f0eb1096e385912a84af002c8bb8a4506b229c211ec0750c19082e39e88b50fed07762c687e28353018c95741a58c8e12120a9c8d911bd050e0b7852682070c843388654801743546e4800b03ba2932061c1a91ae101ae45f82568017002c45680c3028601ac6778a3526b62a3c5009061151901ae06180a1020601ac6e44103814212ea066c96b0559030e6e480c314c2050c51a88af16722872061c0c3198629d40508a01115e28744558a9700162a446a787851b35030e4578143146a040c57c800b152228744568a8d00db1c341c4400b915a06946e4800b014201ac036800b834a372454681030286002c54780c31526033447c91a914c10336546800b151e033442c885b02a622bc01f81a51b92050c08180c315261fec50e8b0311a229841e4822c82a706946e4800b151e033442d8859007e2a340a1810301862a4c3fd81ef115e287458188d114c20f244dd8ef6819b050c08181a500162a3c06188ab019a09b4132826b118e0d8c3ad823d1556096c3f08cf7118243dc38481530415096e29f8543007e0f0c04b8760819b06946e48a8d1402050c081800b151e030c549877f146a22ac3f187e9170a15cc0669131163e20c43cf8763053229d40ef90d506a22c0c0dd8a61051e3c32061c84f11ea1e648ea87590b3a1d6a005c1a51b921cfc005806b80d64352005c1a51156446447a8a8d1402050c39f8a35115e030c50e800b14ea278c0098398834b040c54487c5028628d41d588ab152e2a2c25d80a11402157c91788ad151a22bc3858a1d276a0c046bc887d07d20f9c3ed88a9206a179c61c8931120e0694855825a8abf22b42af459d918e44c43f4455f820635e45c18143146a040c54488ab152e2a2c54784bb151a16744578a1d060202845008351276a0c5c1e4855f23ce09ac463875b1176230c3cc87bc8b3b213c6a8858f8ff62a4a2afc4bb0142040c5448143082626ec8e886fd09d73eb454344bb94c2040c0a18a351af22f6a1e1d0d709d50e1646391d107850da603f8e8086c72bac3ac42ef8b52167438042e78afe15c43f242d1829e062a110c61f0975050e0818a8905a222bc86a8a011a9e4ed42c7836314c20e142179165175a077c103807104422a1c0a1855f11f2008453a82ef07e63c847538cc51f5d050e08188ab06c6298486a82d11402353c45793b50b1e0e148b281df04421b6c57c8a8906520eac66d814284430b9c66189e314ea0da4009878504410d8e2c782d11156353c86a88ad152e040c5008b0315260d8c1f0844711ee23d446888d70fd6498c2098f47221a21da2c7c8ab152e040c86a858f14c201ac47bccdb1861163e45588ad05a2040c97b88f71296163a23ac03b007211d2168c8ab05a1198e723892885a3040c54b80a105a2336c94d42d1915e287416886628b47437c3f387e31b7e168c0684c2386ce3d2a610c1bb1e86334418b8c178236170a5b8c6dd057e25d461c47f987c20d9c61888d10cfa19ec3fc88d7163241b420f8b7098273c941838d8897f71da4385836722aa189c0de830711c21ca4485848b176906760f8819d000a31225fac5bf0dba0afc342460387be2f548a58086819f024c70f860d09c646f4707834b1a2e033c3018de71e292fce6878eb91871011e8388c908087) (ReplayFast.packedGroup 6 0x150e2a187e09bfb15146a4866a9b7f1aac5318a4f1cba0f2c20b8dcb0c9e36fa444ca1f0d5622222d0ca1b0c462762125c38704950986018916704c216841df86b914ba15446f8416ba76e4832035c06b16890596228845302ca05aa684cfad154518564ee8615149d182e736860a99bb3fac47186a1153516861308d09045a00222a4c8a70cad097e6168d6710f2152412f45539946154c01d85a119b919762a3865c8a372dfc7d68a9a8493149c28d82489bd707146f541f986e2281c501936d13f5027e0fc809e9bd707e46328347048a056c15e84409b93052c7f946a3840e027a0b5c16b05a9106e3518af48833106420d440b88160f026e1c8e7108a0adc8298bd89b7f38cc1d98a4e9b7b489477c8aa0936b26d43424c6d8f2a13746364db7951a0aec3934db3830a119c87e47e78f1e32441ff82f7102603ac24345338faa1f444228532848f091412387b5003d0ede2a287e684ab09541db48879116221c23f4b1f87de2c7a6d8ceb10fc136be2a687e09b5b38f48ed8dfd132d0c763ce82f91712444418e8bff23821b047c14cf399e62e2222ec8f108ba4a9c22288df20d646aa21fc17b087d36a6783833c9ae3146c8fe465f91e635c490d91c30b9e2daa0ecc4d30a8a44dc3358df102b2076219ec265067a26ec32f90da9b4f0fd458fcd811e8e21644dd8b1e9b3f18a47a38d4e9b3718a46a7446d9a7a238c23688e4838f071c0fd82469b1307ec8cf4cf98a961b3c67c46b7806a1ada6c0cf4721021f842a5854d0a8a26ec01f916b1b8d207e41f881e9afb34f46b9881f11c535e65ff875889a721642694d7583421b94371866f0d3a37c26aecd5d0fc135c6479927711be0bcc6824d698fc2116c6aec5450061353e72890f49a93040461681dc8103020412142df8b760b7c7c74c7191e61a2c46f46dd91c631c436e4d3b8e4a1cac388828726312cee85a808d0c0d2c5617c8b9b11e22c52416c66f119d15e635f8f388467061c4798b092036194446d8b3b05da3944119429f830e20a4479829f105a15e4396496f81f62a0c09a80630a9a19aa077c2831bbe03bc80084a712de1c447ba872a9a3716ec3c38875107e32b433e867b1bbe0a0c468443f812218b421f429f85e60a7c93b4bbd8cde1f9258ac4070ca1195632a8bbd0b7618746858df91db62394354883f162a3492687c28f138232446f84d0b8caa187445b4cf999221f962a5865d8d7637c2177c7010bb2165c17787e4850b1aa435388e110e60a14784865d01dd06863508673034133de2a28df099e723ec5b5840707ea2e6c90d85d3254e46ac7db888e89ff1d9c7628f5317c63c2c75f423381ba08cc38144d38a961f82040c4ff0f6a0be416484d310aa0202396c8f31a0a1c22309c0fb0cd5164e2ef86131fd642ac82985931d2a1cb23b9c773140133ae5128a29073b0e7464e471b959a1c6c52b4ce393760f0266dc68b1be131e68648c78998b29143334cc38baa227444b82970f6a0bea0aac15506950d2601f8bff1c69034e38286ff2336034c1a44c1f807a173442a889d112e0a5c3ce82fa852b00f401d88550f2245a481c8d571136138417d8295183e1cf265ec9e7044d32d677a8226996700bc0158698994f42ac9394ca389c6127a649c7910b6132463c7868d006131e67ed803e8dd305fc5ff46e791f6237c68286e90dce402417b85a91cea120a635c53d1be10c5647d831498c70bc4162889c88e31e3c346900308e10d76009835d044511c647d8471114226ec9274c5982021af43334c578b9a1aec3824b1f963e00fa146c28d05d636fa624cac9007d31066f38160986b10a46764bb98f5223ec17c817f1772474a619c3ff0ba63ffa24ec49d1d2130467358666981331b4204809b1209084e33686670ae2084a5f2c03f08de118460448578fa6215c60d476b8dda1dac271815502b218321ccc2f9073247ea5a0caed0ccd0abe3d4886511320b2c5a0406b855e01aa2aec55717ca15725c1c6911705302652283c697cb09448b383be97871a843e04463885e0efc8b28f7308fe2e3c2314b838d1e00c2061c3c51016030a5bcd06d16bf2e4c57a4b398c1e387c2ce4b378072030c116476d95ea258c3868b37189200142488b6916be1db48124b27819e024c9728aec84133d3421c820907520d0a592cf6f11c92c7e08083c0960723c48d3485795da215c8724af98abe1812576c6c50d8600fa575c09b0fed14166f885050cd505a60b7816916352b9e64582a895c733ac507878d15012b7e6ea8a9293eb449c306461f8c3e27d256ecf5715b9050e2dd861d0ece050c15f816919da2b762e18c60828716ec3718e1702852b6e03f890a95af0db4526801113e926765d3899c95ab1e6c7974acb840e3cba55bc8710ac621ca555c8f7007d0b1e84782c721712a560c1868d0e011dc635a8dad18a1131613580d085cb1dc426240ef81de0b92544c30519250c8633e832092cf1e444b347cd89c61f32506c42f1419077684081dc84fb1fbc13e46cf80564042321c6430d9d1a6632186988013190c00441078c86041a2a9c6430aa5153e321854e8aab190c2aa46c78c861b1a335c66b1511199e3338a8894e34c045444a45a53a2a22509d31f1511151e2a38a888d231a44544465f8cbe2a22330c661151103d607a8a8881f703ec544410182022a222a0c5411511))) (q (q (ReplayFast.packedGroup 6 0x17be3458c588bc31784530922d257233bc941938d083a238452f8a7b17a628da2f0c8b314c223642f08a651a321a740b5868b149a199c6f880e11dd24a245f38a1482d736fc0b545e194c206b405788b311b2298447288e710661a7427588ef0d16199c07d8b9b0b0b237c1e4916708a2174c89e40af916202ba2b5c6b91de912968a38a43141e1cd45634367a29a10e44f342e59c321d22057ce2f015e22cc02741fd93f607f44ee40af815e2982162c3ab05ca3cc447288e303eb052c58e41b18d7218120cfc5e10362216c72840af833e02bc25281f5058a18941b38cc911c61a740d88cd30c6d06c62f081b117310d9e41985e11d690b1668c924b0d3a3b9c75a419f894a07d417280af08222a4c1628367151a0ca45f88f311cae17ac2768eb5116632fc5ac8b6105762a3c50e8749135617bc2c28ca1033d0d9e75a8366858b12940fa80af11660b142f08833186e15aa2f0c4dd1c6a1a0a162c1f5116602bc16293ab144628f434e841d0bc10b1605781f5058a22cc26e8a930efe20cc1b3477f8ec6077c38e44118c4a1d941e184dd08210b96590881d05c90da622b906f08a507d60fa836285c31e8c88941f583ea1ccc5468a611d6a07d45438bf7106602bc549881f1b1a0c440278a4d25660b849358a3485c30c2485782e106d222a20fac1f506c5124634e8868879b2adc1e641f583ea29820f8c5450b01067e0cf81f083eb07d454984a511ea2a3454388b3143a3fac7f1816505762a3c24887468bdf33b46109025032a38247cb449191c62fc42f7849083eb2a4c25280af106620e441e883f11662a345438a1d151e013c0b286ab0bbe3b0c72b8bdb006e28d44b081f524d61c7650093b51c411a1e35d803e894b129411846839ca23b9a30cc37313c50b1626e86251dce49943d186c11ca218643048a1926a23b5c1628f81078d1a063868b10894b22cc252465798721a0c3558ca6894b0eac0de836280d73b0c42f806a837b2a4c546877b037a2a421e7c50906cf2f7c51a40af815e0d8a172c68b1c662c8435c866710d215341fd8265020200fc52283bf05964b620b2c68b06ce059435e86bb1aa60ecc01f83fd01f6202a057ca61116202bc20b8a931baa129452683cf083a107c20b842108260b92207c0fb00610b9651a88b3143a013c172856b1a66103c1358cbc85cb2a344a58a750f862a3c15d8b6315fa0b9462e8af519da308458c902507be3e5a2b5c85b10b231e401f8b470752026c61d440f946a2a348bc88b3143a252c53a85eb0f862c8479888e3124a32fc57a8ced0d3a250c5ac8ef5081e278c385860318ba30e2252cdd5152602bc2098421082e10741e78833107220f440f841f19da24944a18cbf16b2103e2f587c314ea2a345268a351a6609ac4598e51143a3bd44a5822713c6180c2e18c39094a1c747d443cf883a105c2099293081e0f3a0b2c85b10b213e40b245399c7600fa1e7ca75151a2a1c39987b71fd60f3c547836710b6216427cc6bd007d103e9498413106620e41e7ca87149a28d4547887919aa3ebc25f80710efe0d12057c8b1015e23921e6ceff10e50d9e34581651aa6336a0b2c85b10b2051601f81010ccd02be54980af1ba905063688f7a822f46748cc815b081d038e45988d8815f1f0c53a8a8d022e28d407180af149a05140a0837102230dcc08841459c5205149448d8c828317ac41f883d1072207c65f891d16b205042db87fd18ba129c672870f09a213e20a0c3cf1c260594088ca0103fa278a057c83310722a3c51a8879075617ac53a883f107a1f1436888cb1392239c40f8925197e33b434e896312862d845ac80cf044e278c1b9836711461c4438781f509a23ea40b28535015e047c0888656815f0dcc4b289470d0e170c58c82d51ed2195c4a58fc310ea050469d84f5015d0d9e1b98c5d02ca0d9c1ef8d8c86cf170c58c8f8d1621038e41c8a8f14ea20f441987c50da2232c5438fad10f229345fb881f12420ecc08580e306ce3632071c0e318ba0f321d9cb091ab9038e4b28963114a1c3c740853901c600942db87fd094e1a042b540e3879e0f3407183b2924327044598ee925564aca43ccd5319b61af435d803f04d6179e21c8d32822f20e45478a8d14ea20f41ad88790bd6045c526830917ce3db425f881f0002188c7d48e42822f20e454785eb151a29d441f883d10661f0c6a989c9197e33b45b08b211cb6248445185e71c56317473389ad02ca21b42e1811708ad396e1808d8c92430cd445489211eb6085428f4b218d72336a43cc35b10722a3c4199293150e3eb443c8a4d0612337c8578bf7115201fc740881e90f31a2c6a98cdb0d3a1af435d8c07007e278c1358f4710f22c840c1896e99b71a2c66d85450a9a459c0188cc501f62a0a4e4c1371cae1ae43458e330cce21a42a280fb139137566ea8a909c870f3c0b24dd59baa2a4c41b87329bab37547174e338d72336a6eaca9111621f0c4598a93075606f66ea8a8d143a1c3458881bd036a01aa711c14b137d01ae63e8ef9106e411c0a5806a9c3f2a445498fcb150d2ebe1828bae8837387c3718b190835387e33a8f449c130f7c2e14c5d8ffa3172041ccd51f5e12fc03880830eba0d14609c0a5075112467618c128007000c2488dba9c0342ac4718ca710be211461c81690cea1b7a6ffc1b51c5526d636f8eb91369) (ReplayFast.packedGroup 6 0x38ba0ded16d0c2502164588a61010a0f0c02488b3151606f4549804f151a2a3c50e891f17be39644a589ab146a12fc471869d0d4e1aa430687bf00e2024c4f1817117aa0b5489c8b1a837b3ad4042c8b1010a29820b4cd5307661a441fe80fb0cce202c5764143869a0b8209cc26b10b6179a042ca9301a6021402488f502721ccc5ef8a35123e365c0a187eb1e8e134c576803f019e2baa0a1d03f037a411209cc8f5151a2a4c0698085009204e40a18169146906f62c38a0082d320fc41e8833119606f469a8a751d6608c467e87ff0ffa21b43be8169057e1b94470811f08a906f62c38e831402077c1b881bc846320fc41e88330b7618748ec8c6119fa280416d881f04022e044b2876313c612fc0b88d651f521d9c20d868511c2047c2914143809202140698139107e20f4419873f083a0d6c1188d3514ea3acc67e8ced15ba21b44d68142846313747418c3d03be06f6459871c82870d6c41f883d0b7618748ec8c6119fa0b6c40f803712aa258430081f318cd04e641f883d10662b6454386a51c5229345ee8a35027229d49358a01116628749da894b02861ff443581690dc5050e67285b91a520d444c741399066354c352883f107a325c3b381430cde058c0b883b313c60ff44b740d380922a2a042c0851c5d02be0578c52810b021411840af891a4012042c8b1075622cc0de404986c602bc06980490109043e18183cb1d9630fa062ccbf15ea3b0c3b48c2317f603140018bae809322c445987c514c228740278a8d02720aec0878a4d082e0c0c1e58c3f1b9638a49448f8d0091043e53088b3009e22c4087860f101e23bc7cc8255082645e468288df22ce0ff42e98f110e121bfc0be8e51185a330c949413991622a344598a1d14c21a0c8bf8ec71499043e4598a1d009e29843e28a8d04d22a3c15d8261149a105c18183cb187e38a46e58627251201261d88319036a0124327810f0271098654688b3143a013c5308269151e1da415d880f0f8a23bc1d585b51f32395c723904d04aa33b457a8cbf082625b44b191791a0a237c1e4916704c222a46ff831684c3174c2ab8a8d14c2219c1838baf0bee2a1c7288f610e0a29d413081631f66085462782a884d322cc50e8a610d0645fc1348a4c81a722c4069829a81cb23f44f340d394c20e2c459808501a603946778a91151a2a3c50e935b0ed2238c34e8ef513c6217c5b492b9209a12fc2099273230218342ae8c39044e434a1c5c0d301ca4d6c7f58a8686df4a4c5478a871f8a29d2069c0d305370394140d35b0e65034e34580af01ca0214477816b0bde237c8b385d301a5098625d838a81a72a34547935b23de238c0ef869d0cce0ee406940e5815e039404241938a6215220c6ca4d1faa2a1a072ca6101ca22cc5468a4d143a0f2c5a78733140220cc7e440e5831a22cc1d586d111962a445468a61143a1c3402781930826108420f80e50eae29d43c0885f24e6096c50093b51e863ecc3f98c3907be0c5c64588a7175e047465f86af2061096e3ce82011f7216c2072c41f08261c3454385df0d5607b45008f4311c61fd43f990310f8e211432b8dbb01ca19620f6cfc904022ffc1a58f8b00e21e647d74193951a1cfc43386d109d617ac3ab8a750f02395c4728b9311ce20cc4238cbf0d3a3f245ac8ef514024ed47d984d1044e3a7c4f1418d916623bc34585ef17fe3f240b588df07f6459c60f91c50ba60e2c101834903261d5493387850a8216020b5c5ef0d162e6c46e80fb10161a1c33340859c5e2984057816b031a052404288b311b21f14433825b14ca144c51a818924962e4c72b904d24220cd465f81ed0e8a1d0c3a08e2b0501096e51a88b311b2107412ac80f11de2394419845b1a0a16120c6c0af0efe02120c4ce57014f3d248b14085814e021453292b8814f0214532816b015e22c40538a3510ce29841ad873f249634645c98e57031222947a4829b22c506265488a4d108e0c2465f88a91c56193c12a40a791de22cc34586b91c66199c0c4849d014e18120c4cd0106dd02160428c46829323bc34586b91c66199c7b0905d0362029e306862916a5021605788b3116205ac0c486d1146a298420e886711ca2e4c4738e5710661a7474388d90bd62a4453a8a8d143a402c42387810e1a0c045a18071197e22a425f8607128238ac026860f010a3f740538148831302bc477868b0d7217bc333818d01f6291413085d30dfe1c14314818882d722c40b5825b015e22cc2898a6511ce1a74275880f11de1a2c46f8c11149916d640788ef0d1637f42da425b815e05ac40788ef11661edc40e8413271a4edc8bc8d0511be459c6fe8a35083a0c04534825b14c52076057816b11ce239434e883308b613ac66d47b7815e05ac3bfc8b3101e213c3f182510d061cd65328a610a2629345b78a1c8d07213c40788ef1e8e116c68288df22ce174c8ea85e18f3a0b0a0b5c8b102d61cd434580af0bc2175447793b10d051cd691686ab150d1a0e37f8705232a199a31bca9105371c34546416b8c6e1784057879b11661754477816b0d16492c68c88330d3a357c44b8df1104a0a6a0b5c16b1a3118de2f080af0f3629842ea88ef21d2220c01f85ef0c6e1a0c8d14637815e17842ea88ef0f36220c874803f0bde298431b86839066239420e909e8c6f02bc4778883112e333446e8dfb0211)) (q (ReplayFast.packedGroup 6 0x3be463e8a4d0b1219340a58425137d06f65488a1d0142483a062d02d152101ae03580c5037a009447982db149a0dc4459835686e30094459822f143a1a2c14d834f1e2e10d401f4357943a0aec6e5434f8d161f9216dc02507ea10bc4c68055198236541c1838104d6083442e41bd804a2a4c16d8a9d157620e46c393110d1606f216dc02511662a4c46c86d105b6229c51a822f00fe1a2c52681bd87ea31c458480fb03790b6e01288b3143a0aec51a8a8f1d6a372c81182cd949a0284500406b818a0b344598a93143a33bc1e18a8d1b260094479806b05b608bc550868b05a90b6e7f582da80d700946e5806b158a295c5d8842f131a01540ef838310b90a7e14f865e859b22cc5498a8d146a0b3416d416585421c9a081cbed1a4103160628103116600941178a931e62287454380ed8652111c35590531f5a42ac2098bd91a423c5a062c68b020622cc012834f144603140b2829b14a60d4478b40c5957e288c345802511e6398455e88e5082603b469080c481db03b4012434f8d16040c4598025069e059414d92b306a308048d88d21086a043473a8d4710d10d3e54982db8d162a4416acc7d200a1a74689406b8fda01aa10fca9115be28743868dcb00d5040e081868b116628d410f8a8c859b087c55f8abd1f962a7210fc21f15250a6e14d802485431fac39182799906237a081c103152622cc5468279146a087e1178f311a7a28741808f2d1152087c57a427991b21b440b28513149a28d403fcf0b1eda108c65d8b0519be3dec40f807f0be23baa081ca931166009447980250206398455e8a9d05423fac076c3f501da237a081ca351c3e23640818513059a29348578278859b2c4c54841038206009215fc02507ea10cc46f83c101e62c2214dc6bd0462199c3dd80f51611087e7408a8700fe3eba0b7ca4d146a32ec5f3869d1dd237c2081c3f511be2a44076cc7d1df21a742098df11f3e37ba062cf1726a6294c8638cc6815b15bc2a74085951e2d5c548404d857622a2024c32d0d9900961b188b30536013404280250092031469a859d1c7e22c40e1859d012634d427682ad14c202b48af8e5715161a845bf8d972156104c50e8a8d14022a3c4248cbf069624740ef801723e103160128049010a203c026829b116622c40278a8b14c21a8447190ab16fe1f144338e5718de287454680c51cca323c36f8929185e05bc224894712721c2c07688a721e20c62076c65301da22a2062ca8d143a1a8433a8671018a229c32586491846040c58c8a89179624a2062c6710cea31bc5268a8d143a395c35088e321562dfc194821f151e0aec7238663115224e458c83071f8e0f7406282d71315087e20987c510ce1cfc8bf8f47185e28049da858316ba2e8c3c1803f150e113404d8f9d043d0a6e026804904110a0651a8bdb14c10136458804c821f09fc7a68fec809b0d8c5308085004a01340878281082e2932087c085004a013414080491516293414d8a8f0f8a239c35386a9209a00dc4b5810f1b190a6e8bf925a8503203c6a482810d1e37f2140ce3b22ce0f041e2843b04ca00fc018854b0d22184a0d1c2310cce1a44018404d810a219c0248281034629840128085101e352414080491166013c545906d151a28d454782bb143a10745ee8bdb209a189c8448301069e0b3445488e50d3a2de402686671632399c337926e850322cc0428025101e213c3f182510e6a0094042880f109e1f842a28daf1a923d1c8408d6922ce0f045ca8691198909a67b68f7a83472a2c5308a35151e10741ad8a4d0e6632ec1ab8be113e62f8c2ca800119da068a12dc3c50d221a3c34a422195164d6c6cb42099516298482f8a34834705c44b68368819b20cc2e24025916200941b140838e1a1fd40d1402594c22a3401280cd1522012472b90ab11c6211449289431b4a1c345ed88e7082620cc042886715162a3c51a88b3143a020c110820902e2278c5c08e7314ea083c70b8e00841342ac93989a711c621143718eb90b7e1e047004083943a28d456c8a870bbe3e6c0414025804a03349ae41b9956636945584025804a29820d1c1b90e4d034e48886e2804b034c0668a9117b628d40128085009238a44738a4d082622cc1048268804b2a1c0248ad9151a2f6c51a808510ce232c71488e321562fdc5c88a4d108a3dbc4928413134e26c44a188b30346013c01241a391961e043c18bf51402155c10091670815009650e8f6f12da21144198a350e1a1cfc433885f16e2096c4e384bf0eba28049da81a324260094277848a84b705c464789b5023e04745734209964e082457640cd809203343508a8a844318ec0e140cd94c2088406986a90d4e22cc5488a8d151e4d6c1408a1d23de1da41d58bdf11ca107c42f8037019a1db212ad08f0126077c769860c84432984546825501a61aa435386a50d3a0884459825a84d3033c3fb820901362ffc01f8e8709ca2be212dc049010a2a4450e870d11ca1ccc209841f083a24946768a351286033c4f181c30aba096c3018c3914021e0c42f422184aa034c35486a70d4a1a74042804911c222cc4198a910e1a211c492894304d2088452692b7170213c2110c269019e278c3fb8e871f9201c453a8221140109a650e900b146a01c418087f711520294288426199be000403880a50fed095697180d284631a3c67b4085810a) (ReplayFast.packedGroup 6 0x2f8c7a98f0b15ea258c54885091b2e02ba07bc04100aa009407b8a8b256610bc4c691791982068c13582ff044a3ad46cb4225820203ec01f8b0900621f842d482308347010401283f5085e26346b18cc103de120c11286a10345089607d8224834700944c688e3106623540ee40f781ee040e4f1836d143903de0208055004a2a2c14f8103042a0ca452689e3143a2a3c62280f682072cb49718102832b0eb477c40f79e161dec07b870b16ce2ec45df8de9084e40943fe819480ab015454940ff99761aa40ed40e7a42a32ea02ac8b300a900060008b0481c728ec52883090345015651a80e32566010407188d900aa029428981a301ce08547a98d3d1eda2bd465f894716c203fc52641a3947629440d18f6d08462c142f580008347218c54d86ab05b5038e0718a92823716ec14240e3951a038c4598a350082015414f81a30756029408d4233857e27da08dcf53023508965848da70049046e500811b1439068e3bd83ab014a009422388cb1476281c4598a21060206ec08d883d174221bc3fe8982823734f43bd8025088e232c1808f2d037633446768ca5023625fc1f682830b86009c11288751c9a13d448c4049804a0fd4024416995da051202ac16900aa01040d1925b14b1068e0b48055008222cc6bf85131d9e29445298a17145e27ec4ee90c71eca440c7a98d3d19da068c57a416991662a4c1198a3504e6010454586a502d22a1a162c66f0ccd05a6139804100aa2a2c3508a0102d23ad454782bb204509ce4598a93008201546bf8a8b04e628d215fce8b20462892139d02b151a287450089e3276a0c048818f6d1ea635f467681a39d0230820b6c07917b103fe718909919be0c242118b4880ab22cc02088d901fe0a7c289805505b605b4971873082db010446c829f0a2603fc02a82db02da1aa40d14249a4ca2f0405b8b53012e06d62a6866c83472a4c51a8a4d1c62076c547416d853e05b407f40558a2613b454586a102da0154549416da61e238c4198d4a80930b1415f90df028a2bb419690270092354c1d9414590d2051207fc8b3008203fc54588d9053e356435486a5146a2a1c0da81db149903fe45980410386007c3e18215004a23640cd81a30a2609245498273067e19bc52680ff1e160b6c7a98b9d10d633b463d86e5153a27940b685c2867f010400f80250336068c124833f149a03fc92b89b684e728d413988391c62347a19fc0410492007c012819b034623640b742738a26236451a8273242a4ce48238f0b21323db465f81951ba50b6e5578ab5147601fc52842cd8a9a1f3424f42618c0a181c82e8b530cd9092601280410336007c0d1851311b2157c16641db8bd632ec58284230d3a09820d1c02507ea0b1415f88df1b4e068c2328469137635c478341a38a4e00941fa8d9522f233040ed908b08f20922024c02507ea00ac07d86130346152c02442bf858a009446a8b090c8a0afc309854b007d0b1601286910d1e2c2401882651b5105a601281690d221a3c46d803109a60cf20b4c0251b4e235415f91a502d1066e54580a101cf2c8c5bf40c593e2188455a405599ba146c41c88e110c6015451e8a370bbe039c2c9405599761852022ca43244a4c32020c8b1018a01040128045116601540cd8e05044e23dc1ab4055804a183c21a8055030e3814949865f11b60b6a02ac60f0f32087c1134045818a00944798045033601540c38383192a024c010814d1cea33d46e091c8843f4274555405580822a4c113860f018a01140cd82c50652009422380551b2622cc9598ff11e62238c1d5814b17b223dc151851c80ab0104113860f018a01140cd802511e6026426e92b300aa182419f8ba915fd066e020802511e61e641c188b300aa4aca022c0410c1e087c1b88cb506e200941c088f303361bfc3498045215a39d21b8c025086a39420cdc025070217242e7819a869f3a6450042db804a0e0447987030e12173c2cd819b9cea0112062c0c50786066a062c0410c1e031416d88b3069e15e41abc06b25650d3e01288b30082183c9498799030e4acc012806b10b217246a9872c85b703144598a93046629349a98f171c6e2852119c025037b06f454640c58082183c45988d9018a08cc2bc806b0a260b365918e79146901ae01288f3137645e46608d0500d508ce012860f25261e6400d865f072e08ca062ca93053e0312162c02511e61a2c71986b903621bfc2b6849c853f0284012421f8c1e0094949829f0f3106d65498a8f16462d9a020c8b10081067e78482b30fad01060208a8c80d70afc87f4041804a087c0358041033e0ca4459844715262a3c75a8b6723de104c0ef82c5184a4aca0cfc34f0337009454982bb146a2a3c75a8c991c620b32020ca8d00d6087c0128041165a067c28f819f004a2cb470283291166111c54989e314024ed453a8ccb2566077c5b982c480832a4c16d88b311b23cc451a8a1d1a7a0c047968cbf19da01044518e2b036a3f7418b8c171621010654982db004a22cc46c8f31146a28747968d3d15ea0c042f58ec311523a041b88a4d07ea02844768357077e36544638625033601021b8ccdf00e6012a1abca35004a0fd405088ed1b2a147c3e98040869f10443e142db804a1a2c71986b9069e151477385d916d6264210fca8d00d617ac01286d1152622cc3bd8a910a12087c0de8a49200a))))) (q (q (q (ReplayFast.packedGroup 6 0x9447883f5085e26341ab80fb02020e0c5cd818b1606120c17b8b82809322c401280a10091020601283f502d631c2024c10304e6039c07f88b311b202040248a37149e2c2c66f404982921aac2ef804904e60094073859f0102040c07f82390a2622a40cd870d147a32244f5419b948232244f74149809209cc08180e701fe00942cf82f911e20204459868b11b2144c526858d02921e747a68493007e1af416d40ff804a23c407f414999de22a451a8cdf08464d6c6a140e78206009404080a1029101360738a3c809309cc14f8a8f0206009413988b3053e203c040804902a60134035c06b160617344289008809b08bc289804c82a70094407868b18e213dc14d8407185a0eca024c0251166040c0408049045e02842898ccf063901260408103009205265268c8d150d040e717802504e602040a981030b3e0dbc01288f105f20e0419e859f01021a2c21a803f0b9a1aec3cf410384e6040c0a9935b0291054e8d680248293020469c410384e600941c082f911e2040c61684370e961212081c33f101e009417c88f1113a090c58b8f3481ff061c6798630810322cc458802504e623c40a48b150102054c08180ff26b60d8c76f80a1151a2a445478a4d20d23ed40ef841310ee2c8a040c2250101054e13980ff020605240a98025072e2c5417c88f1151602843508d9711ce20cc2098b230bd211fc2a18b6a82a7068c0128397162a0be4478804902a62bb41188b6b212a19442438bfd170605ec22e825f185a024c4569274829309cc07f81030292068c1308b9b104e009417c87b511e22eec5b5819b17060dc41708381086a121c5768d630ccd0dc601280fb0c8a2d02130c02505f21ed44788bbb16d6090c43288df242e0b2c722419b84e605240cd81a3804a0be43da88f117762dac40782431ffa30b46068e0d181d0526081855f01fe09cc012814904c2068c05082e195222a3c5918fb48347009447883810346302c57686070c0a41746f8866d0d2242fa130c1490337040c07f82208293040c2af80ff04e605240a98aed0c0e1814130809b20ba30b479a4153901e00944299317162e48620a4c273004a203c08182f911e2066c1c0815316d62a2c3508d9711ce20cc20985430bd1040e1398103004a061c58a83970c5210144e787ba820705241b88025070203fc139859f05c238bc76f8cef003e0be44788a1d01422a345488a8f020629341818b69188612fc0ef8605048a1bcc0d7872905422d321abc02507ea118a0a4c0ff04e60094170814911b202845488b23146a2a3c4f18a4d0a26387419a8ba510850b8613980250b3e03fc17c833f05c2052219fc025101e0be44788381086a0cf4616803f0b9a49d219ec17f086e1212170c0251c5e3b7c40782bb05c230b493a87e10ba617342a7905d0f762d54378860885c3009446c880f11e200ec0bf86c100d6223c2898a4d243622a424185e5082629d451a8a8f13c6368c5b1884281ff0b84139879d004a0be447880ff0d3e13745dd8b6b067a2ffc44f8a191d090cf66068e0d0fed03fe17082730f3a009417c82bf11b22a2c0508a3501fe293218ecaaf147a3e1c52942e184e60b8401282f90f3a167c15f88d9053e23c41b18a1d01422a3454889e3164629d451a8301149a1c343c0885f188a3d9466f909900e2077c1cc81af0e5237d439388eb0fd60a8434e91830de2181a170c025162a0e5c18e42df9376120a16dc02502fe1a2c333888f01ea2e6a15fc3811702007c614429f804a23c4427880f2529087e312821e84e7010471740df871e060403480de849309243d184dd0d8a1cea020c8b100810216526830315222a3c4608ff1010a327421384250d4a1a9c49292451d3a40920dece7518f1067619e854b0d9d010654988b3008102be05780f79cea300a057d0851e0e182c3a84055804a10bc660404180aa010401280af01ee06f40ce8e61157a09cc5298ecf053e0f0c55d82bf242a327215fc0931cfe365c576936f0c1909ce7d2921518f906760de80f7015e01541948041004a09cc7678215053e364c67782bf1b2e3c2c5f18f53274232fc48b86a5244e2d844d28aa1033a2ec215fc0931cfe365c57682be853f2e045a588e7172236f2139c1bd01ee02bc02a802504e60b7c2178fa505b633046c9829e85bf4d4c9408cc685b700941c183f5131a283444a918522ca2d440c0820709fa041c2708547093e128483a4273837a03dc0128055015e01041398d9305b6295c3f687871496238c34e8ec926710b6e07b8d93037a02bc02a8025085e3e94660829f84a22d149bc42739fbe2e0452b933918f903de54680af00aa010401281bd01ee09cc76742258126089421f8e7f179109ce1398215088e0a7c50e42bf8126183425f8efc853f3d4c7858be3197e2d64676896d0ef63ad454782bb11c626ac16f8de51b9509ce1c180a5088e2e041708a8714ea1a9427f40f78082015405781bd01ee2932112c62d15e103de1948025088e0eac217898d1f4a03dc6608ad91b2e1a84363826b05fe20cc41f883d1072239c5ec8137027a051c01f87670dc6421c53b85ad153e136c2d541bd80822a2a057c0af151903de012842f131a45e4660826b05fe0892057c02501ee02bc0de92b2815f010407b80551516068c0578a4c834700941c083f5085e26346b18cc10a2a16cc6328270815f) (q (ReplayFast.packedGroup 6 0x1a8415043fb95ee0ce21fac69d0cd90fb60c983c1101626ec57683eb8a9619b200bc61d002d0f7e62c81930cce1a7435d88e7082a00fa1b4c76920ee3dac3858cfb048204f421084a9121a0da2120c7690e162efc83b8a11006e0f944b9824111a50f7692983950ba634b21eac3b907970f6c7de43b99daa1da43858bbf1ed6309c6f48fba8767185c7e243b191f630b444b88990b9a4eca1c5c2111f7e30e20b6c16d1f590c3e453830f20a63c9448b8af519aa26944858537092d0dc642d843121610d5e2368872867f293c7ef8a36863b2004819430388462df447342ff98b20b8e2698b32856f0adc44b42e194ce28ec20e88d685bf0a3c30942db883e3902161c7eb24c6213c3f187e105721e6c58b8e4f05850ae63f190b311320ae417d42d78a9a1fa215bcb170fc10a9e3f58dad24c50a866a886730fd61b7214fc5df0d563fac5ae9053215630ba0dbc5df0d5640c486c405f804606dc16b8e0b063e116418381752282017a14dc6170bbe09846e48fac850723347b442799cae3dbc5e6927284e732b43fd88d1023e34f43bd8f310cee09cc58c81f31cae0882139ccad0cee34f43fd877b050e0a0c81b8b1110e2228c452870f1eda088465f89631d022d8429a8f5b066a0ce44708dce84b3061402441f396323d744ae8309084642647a489ad03e5009e08f87fb04b6229438687111eda08844a3895b1302259433f802704b20fac21188c919bd029e2118f6d014d0946311801304a109c665687fb11a2047c7988f0f1ef219dc1388f5d18722fc472b8cec84e31dec14382d90e5621d45e884f51d4909861218f6f1fd5097e42785d50f3623a212dc11f0e4e25d41438e9a84a32c64491894f127605dc03042438c2e177c7d68feb20a6130c15b8c2e846317543cd889684432bd440f8ba1132906ee7c78b2a806b00d478483cc8347236448386d483372da46218fb505663c920c9c0fb0bea35220c5c6b90c4a17547b087010cce23ec820416b8c4a17547b0870909f639420b2cead11cd054e0038a9722fe028407cca351cbe2982078c6b90c0d03ae3c08a7481cf001c31f40e19be2153466240818a9a328a035c6b91dcd01261f982de8087248c7d9890e804b23ec17c8381067a22ea004c10118b23c746484007916222cc1398049140238bc0708a8d000e0094004806b149a054c40788f3009236340dd80e72436341417b80eb090e120c2099255010228d495383a51b360294117830319d20c6c1ea804300be24dc79e8dca8103009468282f7243623cc40780eb0906020437384370de230b407c40e7804a01ac52683030376203c479827880d70094407806a8103009447986e70e0e173473a400786c60124500800701c2020454640e180921b546c64081952200243c18081149a1a2c01288f300921c3450e93b5060605943944007809228040038a8c80db26ec01f805582fe1202003c055004a00244798007030e03841fa8ac9143a039c117806d1521039e012818711e618a46cd8e510b9a440407c40e180aa2a44194851300120094003818711b2012450e8a4d145a2a3c0dd8b13045e18a4615831b19be00848284007865223644338009152203c46c6830113c6039c276802507ea23cc5898007045e038447b8ce281e30ca42898049003a219c004870d13c628b489580e7151e2a1c2ea879b0df101560248a01151a0024012805511e603c41fa8a350706118a078ca9100aa01246dc80090e1a1e0c012818711e628740dd87290e4e28d452683830606101415040558092280454889e3001201545468049069e219c07384ed143a1e0c041870d03761ca43938a4d0fe60c0c6228e1d1325039e024834f143a1e0c041870d004a111c0dd80e70e5229d462284a702d5015654889e3146a2a34024834f10ce03c42ea84ed0e1a01541288025131a038421788f3000e062c3e88feb0fd6287c631821e831700941fa883321c211ec80390e9065a190a003c70d0f0600941fa83ab088e232c0dd87270fd61fcc46f89830cde064c00340f1875601241a78a1d01cf1e0c041870d004a111c46581bb0e5229d43938ccb1aee129c25182a705c6260c5d78970801322cc00440418386016469a400986c622c4020804901e2002495b880f004a0fd46a4825b16050026024800911b2009422388cb1d9e28745468a0101ce2a420a4c6a7108a238a081c1c3185634d2078ca8b0082009400480490d423b3c5bf88e3082620cc078880f1e6a1f8c52682ff171903c654888d90092009422388cb143a2a3450080e7946a18dc18093b508d63d0a004c8b31162009413988f1029203c408183f5085e263402a8fa501ce358c4e68ac909060bdc1388b8f236e497c00481331606222c5f7822082d7249c00989731cf903c60a4827300920094407810307ea10bc4c680551606365417f826b024e3cd40788c2d041a46da0aac60f03862ce457880930706240c7084149804a09cc478814902aa0fd4217898d00aa0d5c1c18fcd1ac60d2c564848303560bdc138415582aa0524717832902d62abc5598a9b18fe25ea0b5cad90092009422386a11d9e295c52785df1b8633720aac14904e6012407392b6829300941398049101e040c1fa842f131a01545818d9505fe049c79a80f1185a3e140aa410380924ada07fd0e90f361374204885718ea1b14538821281cf) (ReplayFast.packedGroup 6 0x1cf41e4828c8013040435e803b01ce00242ea8c590f1e1a34648882b0cda074400e825f011215420e8c79105ea07444cb892d0e79072e0be879117fe072c109868d192220ac14a82b9007d084e0e58bff052e066c3c886bb0551072e5ff80090f2217540e58c9110460bac17a910d21d226720e5c5d50426007404481ca842741948a986bb0cba07ec662417d8012066c3c882130d7a04040be8c590cda1a34774929110561cf4261828d9c7a2cda0bec17d02021af401d87910baa18cc2928a950e0220ac3c78c911e3a10ec14689970aa219b2109c79117fe084c14a803f052e1a34648882b05730bac44c86f711350a5e5ff8791007e066c15482df0f2220ac29686ea852b00240cd87910b9a1aec154868d192220ac4118295051b0a5c14642a9851e37c2109c5d50c6614940e5d0e90395002610984330011084e47d879117fe084c0c282a8842723ec3c88bff04260aa641588971132174c801421391f61a341f98c571891080e47d831522d618c20cdc7910d722fbc0cd88570396040462c82130d1a213c4068d6883971e444ce8be483371e445f786b900d63d3401f810118b219b43468c91252220ac900404980920d8a08ec4b3095e45ac91b8dd701f64e1c5224049943a02a402482b903962a3c21f86d110ce29845438a9107c22c046188a7f1d2641345fb8569006e3a6c4b9811d02320c641548305060e1ddc0cd41cb951e10fc05482b9009216b407385eb0da229849ad924307c2072c53a877511c62d8c8268da1137d072e35c862511ca107451a8ec9213a06c4078818b11ee13546488ed70396080a15cca8f0152039c2d68049057210fc3e2871f0da2219c5308023150d0ae64068cf903261ae4333866d0d1a32442a68d6904ca30b48fc875280932a3c07380a90b5a0ae4024844707560e46500871315210ae64068cf9137616e46168c590f1e06746484049862a1ea4024916b0d1a20ac23842af8d721f946f8905d0a9a183404d92211dad06de3bb877513fd054e8b5803104ba0342024c2f9062a23ec8b582af1056061462b8048821f23ec62b8e750909040e40683b081530d8c54580a901ce219c081843f0e7e19cc08785cf14da05c2087c67315b22e740b88d51186206dc50f4103887e02a4081810f08ba039c3c88a1d24161fac0a98a910ff229820a9c84f0571040e08780a9087e039c3c885ad072228742d680e702a6040a1c8cbef1e9a2bb401f81010cce19bc11f8a1c86ab0d547968dec85430cbc8198c38821f043c545427f820211d40068212821f043c21f414788062b6a087c44701521cfc0738867021e17640b8410f81ce02a408782a1015a1e4413f8a1d01ce040e0818a91150e31a43528b91106635ec81c81471b9909fe5f7885713762f9401c86c50a01040e081859c815b1e44427827f101a36043f089b307221cf457980ac8543043c95b41718ce61a8447190ab173a39946178b650f81043e05480e70bb20be43c882a1021e02840b8450197de26ec01f81010cda199c0998571082105c60b88a171c2a022c2e24171811616fa087c2f90f22213c406899702e23604087873d0a0230f22ecc59d0b9f34d45f581c28b8b16fc50b8a15144e2f8c5828ad30bfa244a2dfc011145e162452b41718f22213c59740a986c602a4073871f10ce05c2251c511094505c60b88a8a81531714767844701ce219c50e843f15162a3c5268a010eee37e438990891522173c2df8a35245e2b94796850b20f633b461c87ab129a19ec11188cf20e202a40b945bf888e0ca42cf85be8b9f2a2c8448a010eee10fc223859d0386188430e8fa5146a48bc5728f2d0a1633b43d590828b8b0d8c545886701ce170c38f8171943a10fc5478a61047e482c6fc908907c21fe4826906d0cf633b47fb893711020a240b890928b8702842d645bf901a10bc0c985b9078e20cc3ef83f511c516ce34e85b28b73064c9c287e30fc235a46d7826b0a960fcc6f945b5870210bc2c29237203217a22d9c1930cda152c67145ad943a16a65268011087d16266fc8a7f0bfa16222cfc6a10ce626245bf41f59f6a36940fa8c428a7331640c987e50a710e5601e885107290ade4278f470fc20adc58b85e0890710bc7d291af077e358c0f7848286e30dc44678d510b2719bc0b44589987235cc6bd88e311ca1a9c61a45859cde10d460e4385a35e0e143b186fd236639c44dd8dc6800f001c659456f800e187a2aec0070d3115260038ad68a87001c43e4541800e23e211fc007047d14de0038b848a63001c8244527800e4582291c0071c9514760038e628a2f001c4304515800e2ae2288c007103113fe0038de087f3001c1fc412b800e04aa27dc0071a8113de0038eec89eb001c570445f800e117a278c007220d13be003921c89b7001c49844d1800e4bda261c0070a2d128e00387b8893b001c7464497800e48aa249c00725c1122e00392a088f7001c9464479800e3ca2236c00713a511ae00386da88d3001c5684465800e191a22ec0070c8111660038a4688ab001c539443f800e2a5a20dc007150910560038aa68823001c34d440b800e20ba203c00710611016003882887fb201c54c41bb92463c241598b590375008e6188b010ad200447918e9317ee413457a8ced12c625944c2894d1012008c83982890cfe05d4881861b0bed0f7647d83dc8543))) (q (ReplayFast.packedGroup 6 0xc05480ab14422894514839d000628a47d28815142d02ae03180a980060854223808908360894047c4970a850226547800315261dbc54585150a2e0a142a1406f898e2712036c40f246d000e1b18a1d00061b542e1804e80c7028445c405f95b2293c99c8a4b0ee2212a012c4d509b239d430840239c2a2f8c508400f8ce62a2a004c4d5161d000e1b18003004a10fc07c8a1c8007111c2d683ab001e008c39f800910ce017c3cc822f150e1aac5ae829f20a63eb48558faf19aa000c5ec814715e9017e2d680250012008c05480e7040602b41b1843f143a2a4451a8a7f1bee0d541504025801e008c00480a901ce009402f8063150e01bc1d4801d00da1e4456585d50da6022421d879280df1e445d58aef1a0e07b2031c05f004a008c00780e7001202a4031806d86c61cfc0738867252601b420a8feb019a3352036ca1d14c22a1c5808df70d560a7c653832e80c71e4403185d50c66259c29286d3011e10ec5ba406397562bbc1c38d071a45017e012800f001216a44444025801e039c0118791001202a447d802500be018c0bf843700da16342d6806f0266157466c85d30af61c1c105815d1a2d01be0bf88fb139e1f6c0ac923680db039c0548023001e23ec02f8063086e009400e87910baa02242d680ad0dda345c5658fcd235e0f4c91b40638f222ffc8c990e52072163401f84e10b4a464437f8707112e04b4415405f804a23ec0c3838323ca017c01d889480bf1e445ff803f0eb640e42e6820709c2225c27e882b00c61462015d09f1fd62c14527400f86c6039c054802300be003c055806d00560ea436087911836072c50e8ee70072035c419875b03be231c03787eb105604241e488d108aa11641fc8c6681af239407c851080df1e444638de30e7a12d422f810880db039c05480230012017c00780ab0f221b04773801f0056035c1d18999007201b4406882b104237ec072883310f601bc12787390aa50396079926d012e4abc097822c80db007c06b83a3133200e40368833109e01bc2718cf10ed501be04b8de7255e01bc0948c3702c1035e21d8c1880db1e445f7926d199a379c04b92af00de04bc016854f096a1cf43f08b368057039c054802300be003c05587910d823b9c526806d18360ea406b802b0fd61ecc21f40d7a23620cc925809b068d00ae03683a903be2bec51a809b040e0d14958806f005a00ac25a81d50e7901b60368833249635bc472406d8eb62eac0ef8a650a260cd451a400f81ce1e445f78bff007e324c204895f08de0454936875b1e9a14b423081df00420e8403680d701ca20ac00783c681cb1e4444d88bf0415035e50e80d70fd629347a7843e81af144c50e80e70f22226c45f873d035e0d8c2b79323075d01b63c8926d0c52023406d860700c620ac375405f815200240118a1d01ce017c360817f007223ec3c88bef0b5226ec5dc819b183602b42aa80d7074a01b41e483f322d6174c2ba80e5105627f2072c8d3087d035e04d8d17188102ae01c879117de366a02fc8fb0f222fbc5ff803f192610244af846f022a49b43ad888305e23d348f685d3004220ac0958fe9074a18a404680d680470d8c02f8103001202a40738a1d087e2a3c43386d10e3e29845438feb1082008a02fca1d151e039405581030b5a0024054843f0da2053407c805f1826072a0a6c0390076039c3d480f914c2026c21d8b01068a0d2c3f5822922a22f1c39e40e5951e10fc50e80a901ce02ac08185ad001229840a680e50752084c0e5c09b115d039636080e4829b18943d385d5029903960488b9e8157287454780ab01ca040c00480a901ce36d40db86d110ce072c6fb8e47044e280402f8a6114ea08fc1f0904d1cae3a7c33b914b15ea13048a440ab951e039408185ad001202a40738db50da2039c38f886703a2089c72389e314c229d411f836507c22c0482687750cee33b41c5898f134e220414485c1063e02ac25541d186ce03e2072ca1d0152189407387a70baa040c2d6800901ca2a3c0e883a9003a14a426c84d5007e0844109c39b14c1084634486ca83a310fc2ea87a70c4a29840a6cdf718622c0482682110cde19dc3f5832f18722a44839918f02c6394438040e5951e02a408180e50b5a074450084a30eee024c0a6803f08720d2c0ef82c9216213ba0e8c0a90012040c07281cb814a1b4402fca6114020f844698677209a395c02f838a81cb039407c843e8207287400481cb06de072c2d680090152040c21986c1033610fc0738bb902fe23ec22383ab0e3e219c6fb8a8f07221f14406821303a23202109c22714ea28044f1877511a6233c1f38ff70ace158c72a41d1886605fc47d85d3110a45ac0ee8481246e0e920cdc6c102fe23ec31480911ffe1c0c0b085d3024e1572081c0e71b6a072c2d680a903a22a3c07380a111f6066c0818c2d042620343f0876503ba0e5429f9237059e29d45008a35245e0d744f14213985a23ec01f89bb05e2096441583dc83a323ec314818701960bc4564827b07923dc44e741cb8152039c2d6800903962a3c054817d01ce2ee41d588fb088e2a1c1c886ab101a2fa438c41cb951e1e9c081819b888e0eac050839082fb05fc47d85d50d821894383404994aa293c1d98a4a8013039c0248791015216b40cd817d03961af4080800918b219b4337868d1dd24a4421f88d31056) (q (ReplayFast.packedGroup 6 0x167c06b8483079245ac94b88d3102e3d1c2c940d79ea63b6c4ee89fb149603462dd82d3018a1aa40b3409d8152002407380ab000611943ca811509ba20cc3af88e511c60b24209869d017e0e9463681a50fee053c04e40bf89ba1e5463a83bd0c1902a60558ecf014a00240738003088e03445f58ae3015202fc51d89f9146616ec685865505a6052c06240a980062ad452180a9141e37e4180850b1ae63d24692867b008e399475f40d19f4a2932055ca1d01ce03cc05580bf9e5a02fa062cedb1bf2040a05fcd3d1db634dc0818a8a815700440048721014228ba054d0e7156901be798831d1635002600480199b6a039a004ca8f143a0064054806f00320db41b588d9001202ac05f86d5002215241eb8048817f00440fe40ab800602aa037c01900de02a605086d480df0064079876f11b200240018839015202ac05f8c9d0d6a1acc36a8329088e00442a483d711ca292c0378bd8817f004452740ab8022272a054c8d900121ae477a85488033006450e407380e632443c78cd90339006600c8a8e810b022403dc265192100662d683ab01ce1c7c07980090da2111c00c8df70ede0c7476d827d10722d9c79888e302962c6461c89271246261c57a89451342256469e852103d60acc0548e2b0e9207044528715062e0c6c29a82828033170c07980190b5a002441c8b67010a280403d8a86810b0eac3688447140220e4471814b0ede02146988a87114a0c1c74980bf05c9021641c88e302963b6c0428b19150e2004749852117b1021641c88e30296261c062842d05664c9401a4019951e00242d6808500320eac07986d1088e02846fb8edb063a20e479888e30d6202ac5728b1a815727e458c8987015102165478009003203cc2e1876f0bd61b4441c8b6711c6052c9178a350b2224ba00cca8f0b5a3e9400480e706520eac38f80f30da2111c76d80a1003237dc18e876f10722d9c72388e30d622f640f582b30e921c5461c8933015202144eb4019801203cc2d680a1003101ce35c866701f605a467b87e502a5006635c876f1f4a10bc223883916ce238c50080191f4a0ca41d58447072201cc05540c58296261c4dc86b7085902ae0a589e314ea004c71c8eef17b1006635c83ab044e00641c840a98ede20e45b388e30d6210b482d81e7006a38e4279874c811331643f2803e80e710bc00ccb9f230223dc10f84bf09aa42c41358ed7106635b40688747035e0f2478c40178d6a3892004c003002e02ac50e8a8b151e278c549836d001211641808019140207a483d807700e6327484487ad16610066055800908b2005c2a089e3088e085400c4085924e248c4ac811a8033000c5478a93143a0db43b78a8b0a46145c0448c9d085610a484482850d4a32fc36c891d16b2006407c8b2a80130024194800301562a3c54980e70ede2a2c22384650a4611ec7678c9d2112365c0fa869d092e120c234916b0bfe15141db83bb0cd9002610a83290156287400b80e700062a4c5478a8b088e148c28b8089193a365c209841b092e184405480090a9a0212055ca8b0156005c06b8d55000603145128a1513b228a44fb8c9d046607a435486a7114622941fd40c58156005c06b8447018a3554767812d01ca1dcc41c8c9d16ce0c0435486a7085234c457a8edb05622c62062cd5500062b1c5218a0f13e20314180850b03d20ce4039807725861ddc2c88429166233b43d587ad1da22fca08dc1c12206243a07cc333016102ae06b80aa819b1dbc41c8b6701f20ac421480cc81af287406b8ecf01e604bc5458003088e0ca408d80e5907231a4072412f951617ac06b80f31d9e0ca42238a8f01cb1dcc41c8b6711c61aa43538edb1bf20ac40dd8bd881af085406b80e51516000c92c8edb088e00441948df901f2046e54f81079d6a31a207ccf530ede20e464e82b118d21aa408d8b1917b2266c1598b2a81cb000c06b80e70702119400b80e5156209f45b38ab3082600443088a51015216d40e58d83020d039606b80e70652005c22380e513da1884008859f01522952072c0e7042a000c223876f04fa20e45b38d9711c6104c00880a90236184438d8a4b0a9a002206bc0e70652005c0018447156a0314008859f14b202a49128eb511c502a621785850c221b0c2a384df00122be200bc0a9002e035c22c8a1d0daa28040018a8f15260c040f4833900e21dcc29188e30e9a1a745e2849681af02a400180170a4611ec4718fa5092d005e05480a5088e035c7678a8b0006005c745881b144a285451489f718d2238c5b381e90d521a9c2148cbf15ea2d6476682b101ca2cac58c85bb0cfa28e4469401785fa005c096883918d203e2096ca3f14160c040f28d310a1635cc081cf531c5a2c6a07cc77310722d9c47186a90d4e37e476d82b101ca06ec69240e58d4e1aa441c861d0dae416c1428cbf17b207a45ac8b2a802f0bf40018ac71486283c3bb830103d24b0c2858d31085610a42c88cbf1d7e2bd43d5891d1632088c00b804681af2a2c00180d71f4a33ac7d28ad9015202942238df901e63b6c0728a8e81e7000c54940e59ea61dcc41c8c9d18d20ac43548a031a4a00a416981e7133e16ec59540d7800602a49aa8dd110722d9c63484131c224a2a066cb191bbe0d5a054c0a90157028400180ab1172124c056c517151d02ae0018a25142a28a47188a168153) (ReplayFast.packedGroup 6 0x2d9c469841d00e1021e21f8009009e0ca450e80f300221b445478edb00f230c4038cb010ad201c203cc00914c101c61f08da117e220e43b7838b00e23a6c16e889080e30e2c74d8d31114a0c143a48bbf204900461b18009009e01c4045800305c2002402780710116000c51a808f042a00440438e5f00f229aa001c00900061444056408f8006002402780710116129476d911d05c237e435481031a7a2fc4518408b8012000c51293b7222d021e0048003228e235c537407180e2021c21f82150b5a0eac5478777143a00241d4804f065203cc9058edb10722d9c64e880108260d0c0ef87490e9a22946988ea917e203945334087887e16b41d58a8f143a03cc545807996ce32740a58edb1bf203345f880c480e301c403c8003011d01c60388093011603cc54580030012321c0438f9111ca238c209869d06962f5c306408b810e238c34e8ec8810f000c75a4071800601c40478079800633ac0018079020e2a2a03cc0031546002476d8a9b14c637e45f8906d020501c60018179229901b61f8869680c71ae4455405d870a09ac14e405b986e1002004c363087e002450e40198d76172428340098032236400486d50116039a01ac4271f75006650e808700c60024073805b000600643688447006a01b43cc8a87045e2a4c5ae80a900b901b601a805b00c6021c0018f17088e08e46fb806d1e620c7476d8071163202a44f28a0314ee004c05e80c080db2a8c4f88d090bbe1aac03c8cb716ba132201ac00900321b4402d8063010e02ac07384470f3203cc76d8035150e01745008a7500da34dc51a405d97163b6c3cc84ed0f2a28d41808f2d1a7a33b44a689e314022c2c28780fd00ba1e240ef81771ad602c410d83cc806b000c0798edb0f323c5c00480e700321b445438035140229d403683e91a6232a446989e306260342036c9e31716004c06b80bf1632030201acedb0f2a0474036862b09da03b401a406d87d232a449a88d0806b2e2c036883f006901b62178329088e2f6457a8ef911ca2c6454888330aae36047cf806c81db04dc35a8be92325034608c84ce8183207c57a819f11c902fe35a8164810f287404380f3017e000c03180870032061c02d8009015628345a883c922d6234470f87eb1a99021e50e80f3010e00640c380630012039c02d80031db628d41808f2d1a7a02ac5438b8b15ea28043c48d311632155c400916b119e19bc2b0886f106614246c0896f1e55021e00180631e2e002400c8087149902ae00192b2810f0e0c0c38bad112a28348b2916b040e1e3c32e84fc80e72a8c4f88cb71485018e0318a1c80e3021c18e8a371186177c76d8df7213e414c58c881e80b70064004805b11b201c436a834f0156149a038c0090e42039a02dc0190012111c073805b01e601cc06880c1142a276408d801d13ee1e24787831d142e01c469e81150b42286c00980f901da01bc33c80fa822b18943ca811518da2b0c8d2826d22d608b208dcf0f0142285a060c0c101a1021e1808d311db6021a068c0d1143903ee4ea88d281f3200c16c88d1050e35da076c13d20f10346004801900e601ac02d80f31db6000c0318ae3146a3cb469e8d37044e278c5008a750026034458c80d7900216dc46785651099034640f8af51dde238a039ca1d00e60306079805b017f3b6c6fb8a35010f34f4796806e80e7287402d80030032002407386290362138c078807509ca353c0438a3500e64aca043c3970f2e0bb40e340738c5206c407884e309ca024403a8d4f1376099c72983bf035e425a02dc05b143901c60018e89257a13ec76686791eb9016e004801901ce02ac0798721065217ac368844700e6278c5008071063a089c53a80131db637dc4918915128225440bb84cf0162016c04380bd8d620592039c0f31db6000c00480e70e42006407986d1256628042178073152214243f78cb91b32268c8ba40ab8e42453a038c115274602fa00cc071003102766a88a8a80e3287403888d900121b547ef8121001201c446c86d51fbe0db40d1809d088e03cc00880aa80e3287403880bc8153002400185df01d901c654580710012000c04e80e715b20044054801d0652111c2cf80c115c6034476d8f5301ae03e406290ab20b616ec43f40f980661aa40b38a7481af27844f286a5116d03464f88a81141e4894551801311ce42ac2d78ead17b103063ca88b90c7a0474751852b213642dc2bb8df1231619aa038c071017b2a2c07980fb146901c604e8ad90006004400480e708ca0e0c05e8a5115362eb48b2889500e2081c7d784fd09c2151c24f84b10e6e45ac2698462817b000c0048465013a039c03180bd014a004422380f30156000c04e8ad901e6111c05281a107060024232842f175a459444a90c9040e069427e81630a8e49446ba40bd87061e5445c842f175a22548648acb09fa069425780c1017a140c75140ab95b24ce445b8a4a81530ca47ef8d57067e176c528409d81563b3c04e88d90daa34541a7409d943a02a40558003013a2b8c06b80f91516034407dcd3d1e5a0312068cf531db6276c4fc80d1146503e605480ab01ae0e9404e876100060024073871f08ca1cfc55a93551486283c6fc83011e923cb42c4850b22c62b3420983710fd63fdc7a3804702c6069206bca8b015202743b080f30652000c0558ae30012039c7678465088e)))) (q (q (ReplayFast.packedGroup 6 0x2fc4438bef18f101ae001837b012a134c07b4019800622d400c404d8d3e0922015c3b5000500660158019008b2a342c78968803300ac03b80190056011400188b50809011600188b50006111c05b8059008a013436880ce808b01c4015806b049220d402240b7800600ac00c853700e21fac1bd8907119e19bc46883c9015e02dc3518751064e404c28280510a96241205bc003120e0dec0358465017e20ec1688b7a815f000c1bd80af01ee0c9c2a58504804f34f40134019805601dc00188b50056006493181cd19ae293454983d9023e2a4441b8c7d1df20eb42ad40b199ae29345468a93152206547bb4019803200ac09e80b701622a4c7878146816300ac03884dd00e229345f380b0828f27745178cb7149d02de00188b5003201c4015813d088e02dc41a80450da201ac067ca4d019e28d49b089e2808b01c40158a4d008a137424d40b7805601c400c813d0492013403880b70d7a040c08ac66f09ed040e00186671be2014c07a854511fd0136526812d02290116022804d119e234408f810314a2277499c8a2f149e294c81a892b114603ea081c11502323b74785801726c2040c51d404da1821fec026413d80e2006404a802b00ed0256001837b09a639d44829231219231e47e68207007e02540ae81b48033000c015807100b20e3c07b813d00f201dc001805900e20e3c07b81410056498c467866f003237620a0c6c31d9104f6038802b09a601de11d8a92805700ac03b81138fd625a203bc07100ee00ac08985d50f3629945308a35149a36441678c8511c904ce00185d50c6622d41c9801b18e614ac2be840a823b000c2ea879b0c660e4c00d8ee523ba093426b811d17f21f2208ecbff231a00fa089c003116a00ac0388077027e1d5c089818d14c1044e3cd8ef1040e1b4c71e84d7012a015435e8a7104be199c95781310be90156001820106fa2b52015c003116a000c038807700aa0164089900724c60734468866f023e0f2408e801d149a0f640998137024219dc5488c391ede00aa099c79b17fe3ec46a2847905e20bdc018803f0afa140a090c8fb02fe1af43ed411d8006371437492068227401c47d884f04621fac2fa88cf030a19bc3ed8a4d16da28d202ac07700e201e400188fb06f604743cd926311a20f24369843700a901de00180710f3601dc0898121116a04be4b487eb025e299422e8071027e213c44c82cf1a32362c10b412fa6723462089c00300ee117403889690fd6044c3cd884f22fe439444c8bb705f50486001807700e238fc089c8b5027d01de00180710f36048402c804100ee044c08a8079025b04649b08a3480ef000c038812100b201c45268a3519be278c03b81da824301e408dc003023a1b8408d863d0f360734931866f013a361400e824d120a3f340928666823b000c3cd837b159638f487486d309ae0254482411b80061e6c1bd8acb09ba161c08d40ff9c7e03fa08dc00317de302208cca9b153a28dc85e8ed517c640d470a84231e922c645af411593d2276c5f089e48227277499c8a2f149e238c6448d11106612fc87685f2820f000c1be809e81fb19a455a40fb8012294c07cccfb1eb901c600188b500e103ce0018187071e18a406e403b80761aec82a85fa81db01bc51d40e7800623ec1bd802d030a1a348068c571ce9039649e8b2481af06dc53e878d141502c67878a42800300d42f580a5146a108c000406f801201ba03cc8b5000501c621f8a8d151e01c403c870b0ed233ec3778a4d07aa008c05880171422298420b84a88163298c54d83d1082e36840a04071887e2a34547807107aa2932038ca8f016201e4385876919f62efc06b86d1149a033c00b8c2707b6234c0388a3481af1da43858cfb011f023c52640cf815228da058ca8d151e293403c84d100061da43858cfb00462a2c7b583d50162498c1bd80c511f618d417c82f70fce0f543b48f6b0e1633ec01180b10fe21fac5df86ef150e280400b8c2715ea042c1ed895b0062234c2a281130b021f842508833176a238c0f185ed061e4c9a05fc4131cea12444734079887e01e454640a988460c240548cba80f301e454740a99e922e4c05f407980f21b4405485eb0dde29341ea80ce81a3000c47d9263071a0be405187e716b60302067ca3516460c241344079951a2a3c05485eb0e161da43778cfb177e293403c80231476218c18480bf9eda26fa054c43f151a2a3c05f80a9149a0f542b5870b0ed22efc67d8f6b1c0629844f183d1082e0da46d081d2817f2a3405f8a8e819b05f455540c5800618d447d837b067a03063f59263185a227205fc0a90da23dac52683d5016202b426840bd8006189484e84b7036102b6001926306f623ec05687e702d502c63b4870b19f6233c24788d0815b000c47d837b0fd6498c3f382ae815302a421f40ab80060dec6d786cb0fc21f8c2a581ab1cea21da054c1f7151a29345478ed5011f008c545408b8a9616aa043ced50046281c96d8a3a80f30f5455886a1261501c60898d1c80df19cc5e1404f9daa008a004c31100070d8c50e843f01e6000c03c83e10012013c46986791db63684008cbf100dd000e2d68009009e01e4079938907c2234c58087eb0cde000c6d08bf1018a2a4417f8a8a8017033c593843915d9000e1b1800914c203cc0438003011600443688a8f07c20024005876f066e) (q (ReplayFast.packedGroup 6 0x13a404a86050c1a151404880bb07fe4b6419387eb035e36da075c0eb012902ae0018023149a000445a810501f62c8c0554105820a28ec1b089e8820b38545f1811306c228fc0828a3c82272f8c70a89ed13d604168448ac081f72a2c00188b5004629346d586a7006a000c45a802300b229346d5869d0d4e03ec08288332622270c472410580060034072809509d21514302860d07fe02ec32d40fb81d619b46f8849d024e17d489b40eb8a9a417411e40958cda02546f840e58d86152c3368869012b049c6b340258d4e270a011c071088e000401180250006025485c841301572dfc545409580de029a012c00300462934000834d004a029c45a800322be02542c186c3006a21442a580ab10d219b409385f4814f281c1ba89e8812b39d404d92310582381c0ef82c90d960b5c01a8591151d00960018023149a0b1c8478093205e0a4c0a08aed03be06ac2c180d70c1a12fc82e85a70fd222d404a40238006293400088b5004a3b7c01180a6816f0ee45584023813a2a3c5468a8b100e008a053c003116a000452680251dbe10d404d82f9069a2bb4053855f0c0a181c26f85e91dae0d040e28246814f000c21a8aed0136160c84780930b7a077c30684bf09be169c5fc92af142623fc0178e7b0116025667780351619022e1738cf6804b000c21a809b116a0be43da80251516022c9318d508117022c04a409b8006307448240958b96214444d408b8fd63542012c003044a00943da84ed116a10d41a68aed0c1a026c01f85830b96022c04a88330bd6029c5588aaf03721bbc71188e4814f33bc00185eb17c6239420984250bd248c465f848903be2d64266874f151d0256001808b05f2226c2d584790ae6151c47f821900a100d69318e15039a2344548867b07b22f8c01a408b90a2022a038c1550082000a019c033056a1f5c0ba404580060df41009199170246cc00f8deb1dad0006000843e806b30e46f48b24800301e4000804501610066001837b068e2dec30684371e290006022813f088e219c0229263003201c439f80a7041e073404a88d107b60f6400080b70cee00d453a8a8704c230e2025c00311f60e3c074818705e20bdc62b8481007e056c35e80d50f3e01a44624001808a111c00c80a7041e02540e68001016e19cc02589e2816f006402280a7088e083c04a80b70399038e8da89f480030734107802124c602dc04e8c95000102de93188d107b20f6c5468a910e1a096c4ba814917c6039461c40a780e21e7400c8d85014e02a60758a8c814f01c410a8447008a498c00c873f012a23441ed83d90012498c4688a91146a2a3453a8d27094e07ca04ad263039a234408f8a5714a61c344ba80fa808b029c0228095149a041443387c500e21cfc5c3803514c2233439984171c5211442ca82ab185d025604a80a780ee011204ac09500e2219c02287c500321cfc04bca7504862a1a04ac8670f8a04f4001809710220ffc2fa807110ce111c022837b012a23ec0c2900d18be10dc44585b0812f219c04b87c50279025e0018071109e219c223804506f6025447d86350a5e4b9c3f087e304de0d6473692d88097002400c86790cee29d45268a8d0096280204ac01900e21cfc69a81711515012e76a8250808b0254025804480ff045c001404b812a00643e280710e7e012c05487eb11a2233c1e4866f012e147c03f800306f62b2c3a883270a0a1f641474097812a02a43f588cf0cde012c3e280710e7e01fc001919d086e0d4203fc0970da229340538a8d146a0c2403f40a7814e290a054c095022a012c038806b003205ba04bca4d146a04640968be101c5012e0018095012e1fac29b88cf0cde293402586b90fca199c05490bf1209012e0018095003201c404b87eb119e19bc78f8081149a02dc28f804b06f602fc1a28acb1dad02de00187eb119e19bc46883c90a6e2cb403280b70d72199c67b810380a623fa04bc071012a01ac04b8a4d009602a636885eb015228d2025c5eb00321f0c05b80a5146a2a340f08423009613d44d6409780e2025400c8097149a045425c806b09a603d405b86b90206199c67b91a5025e1f8a07ac4d301ea1ae46cd8629030e199c67b885b025e0bba07ac00308ca17740f883ff019219440c0806905da04d407a803e8193000c1ff803111fe0bcc7c98bf8812f0b3448084bc812b0254089814f00e2025c00c884f0fc21f8c774814d00e2213c0a780190fc23ba42a287e309a6025404b80c90692293409786bd0295053e04a8a4d029e1fac082414f80e2025404b80c9149a1ae442784d30fc21f8c2a2812f0297199c3378b86825f36bc09780312582098c538803e825f36bc07a92d91425032622e82c312d1025e04a8071109e00648bf879d087a025c0978d190d3a343a04bc79d109e1d649368f4d199a39c4576809714e2181c0b092af0cce032437a8190812b1f1400c8071012a052c0a7812910ce04f609e80708253000c40883ff102617d43f5802106f6039c31c88cf01be19bc351912f017e04a423e414f812a0064038814b109e1f843f1806b1dd2053646387628297025400c807122fe051c3f588cf0cde00640b78070828f213c6d8409580e2025403888670f8a04f639f8a4d146a029e18480a6819f000c1ff838f064e2fe403482e8816f28d42af8302812b000c1bd806b0fd6204446783ff0cde) (ReplayFast.packedGroup 6 0x1c000834d00760064370804f087e017e003873f10ce29341e58a8714ea2a3404b829b1daa0a8200cc003037a215427286bf18ee00640718ed70a76403201dc003116a10fc003803b235a2b642238001011e029c02f811b149a01bc70a90351daa2c640568b93006a04a403540ad8006104c75d8b7b0b0639947e681250589023e003803b15b2111c000834d0dc2026c04788e700061a748d686e1004218e406f80f710aa2d440568e6d20aa199404a8ace815b000c34e80df16a203dc05680db09fa42fc2a3866c815b000c34e8bf9249a13842a3853b08221992047c00300020d3407b841324622dec103808f09f9026e0378a8a811f13842c18547093e3c7c25e806b0aae293449e86fa8077001c000834d007600340018e0f16a2423c049805b8826239c34e919680771e742c382f9057d0036500837513c5001e003800d004749e4000400d800e00340008015a6d62982006c0070076000c0118215001a001c43380a5046a01e476f8a8f14c22a3482692930e162efc53a8a870da22fdc00a4023800e008c006403b800218645304023800208540888a60801b001c011800d000207e4530400d800600040a88293058e42e40068e1b19fe3f02011c0070046122c01d8047892e239a01dc00300460004003845506e6278c547818f058e423c85c841b03be11043ba8cf1097e2ecc78d40238006008c45a81f68047000c0038a8f1a7e25a4403808e800f10fc0018001000e011c01d80231afe01641b740238002011c011803b00f2278c1ba8a0b14120f544fd40238076001c1b7803b0046011c3d7866f00f2061c47d8c050d3a0004467834d0fd614c402d8571193d016e00183ff201a157473a80691e0e4214193403b8006011c003802311f600041a6803b1afe01640c38021009701248c483790909012600182f105ee0124648804b13a21e7a01dc001008e0d34011804f000e01e401d805b00bf28241ba89ea8077000c02780e711f60bc417b8049192200c43ed812108e600fc29e85fb0076014c897405ba2be1b4406288cf016e2342027c0030c6a23ec0c391e500921c143c78c9107fe0bdc07440498d7613e2023c003000e008c00088b5008e016c02f80bd253e012488487eb009d01261ea804880bf016c00380231712104c275405b800622d417c802311f600041a6805b00be026c2ea87b5015902f64f68361147d02ee00183ff092a481c95382cb22e1026e0018023116a016c02f8001008e0be400388fb069a3b7c00f80a311a20f249038aa902fe4a9c2228ba70596091c6d981af19de1c9c91d405f80060be447d87eb2212007c05180d10d7a030202dc003008e001c0118001069a01645c489bd08260ffc3c785d316ee1e7a023c023008e000c45a82f9018a013a023c023000e000c000834d116a0be4062863511f6011c46788d10cde0f243cf809b1551011e47d8dc5221220cc02d8003008e23ec6b08aa91cea1aec02f40ad91a20f2405d409b8d7639d2023c00305f2061c4de810f0f1e0ffa003c003004623ec000834d008e001c6bf80590c52061c010801d81ba024406582f1090e12141ff84130662273a003c003008e008c47d8001069a18d40568079000e12ec02787eb0a62031444b82f110a2026a003c0031c0a0074312817d096e356c05e80070af60ffc2ae81d7250d02f6001862502fa12dc702801d1ab623ec7b08c011ca239d4703900d095a1b2a056c00300f202b405e84bb0d72039c31a88fb00020d3446788d10cde0f2438280bb05e20bdc233809b006248c429e803b041902ee44f904f08fd02de15d825a808f008c000834d008e01c4055ca35013f0d844f14071800618a40c38b89137a01c40af844507fe174c93889ce80e3000c61989bc80bf039c635800311fe014c33340478006008c17c88b5018a011c027c8cf0cf2293454683b9151d011e0018435013622d417c80c511f6233c468866f07921f9455484132571008e4338023009e017c03c8003000235fc02c80d7269e2934023835f010e28f202fc003009e008c4338215116a017c023c00315b2016476f80a5008e2ac45578a3b10c62a6c53c88bd20ee34342ca801480bf000408289dd06c228ba023c00300124d3c8448ad9088e0004052805900be38544f98be319da3afc4bb804706ee349418484231d79017e0009339149e017c52588e706563142027c023088e013c03c8ad900de2abc52883cb016d013e00188b500e200048af809f014e293408983751416013c504409f951601c40118ad900020d3452680fb013e15144088b5125e5027e04f854d0a96000c73a8a05120a381c27e409f80060ffc22380bb0a0a02fc6f8832724621b240d340719516000c45a802315b200041a68071149a03ec04f81150155027e2a2802f1022027c89b41158a9a152c0018435013e1c5c48240fb806a422454740ab888e02ac05dc0090cde104409383f50f8102ae00180bf219619aa038c009042a0ca456c8447000202941bb897712f225f44a98a4d17c638540b98ba3008e33b458c89f31daa2aea011c447000201c401180ab1afe029407581a1017503ae503835f147502ee03c80030156008c0008d7f00b2035c52680bb1562021c55740bb800602ac01180011afe016406b834d149a36ac34e86a7006a009441980ba804b4c4401288e48177000c07280eb001a))) (q (q (ReplayFast.packedGroup 6 0x480785d10002064c4088545112e4e8c33640278002064c1e084130876239c01f869d07d5009600180010792403c46986fb102219bc6fe402394c22a345458a87151e1a941b488e71ed6112c210841f01a5008600188b5087e000c010801f0002008c3d88025003b2a4c0048a01151a007413840258006007c00080230f621b440108447106a2a3400e8a93146a32b43fd88d10012009a011c0030042007c000844708ca008c02c800900020eac5008a8d14ea2a2c27b8a930f161fec81a867d1eba2342011c003071e0fbc217847f03de375a010c43f0006000400f838f07de008c010820f004a00bc0c388fb01d22b2424084130866032c2758048805f111c00083ab005a026c00b402d8012073437d8a8d14ea047c548870d19f640047ae4025800600041f78d352526061c47d80f31592024406540238006000400f838f07de111c02c842f203e1b848af802300da36542fa912f1f0a02e2011c00900020eac93181cd19de23445468975023e03e200fc0a10001005e001800107de064c58384130b66239a003c00307de0fb2000c001002e005400188b50006000400b802304ae001c1a6802d040246748cc8e1b2382056c22082bd005e007c0228245004a44840d7810d09b500be00080170046095c0038143005b13fc1b9851c8047000400b9279002e001c0118b81049610fc012c003116a005c03f813e802f000c45a8016803b3d9c5004017802e00040068003004a1b440038017088e000400e8a4d011e01647b3803a803b10fc0038077004a001c00b801d00020d3407b8a9309ee2ef441a8a01151a1fec5488509258a08743404025802e0004006843f000200940038a4d002e00b41a684d101ee01dc058854b00d6216485384f111a20f2405740258006001c5268465002e111c000834d005e147c69a8041011e03ac01e80b11b561a740128833008e2a3c3ad88c701161f8c1ff8407053220ec904812a808f20d40438d2a8083001c01780170a3e20d4000834d1c1e104c47388e50d3a20cc02091b50eb10106001800700020d34707841311ca2a3c12a8d2a805f000c52d8058802f000400b80ab000600bc3688215088e015c03c843f000e293401dca9300123c3c7858edd0f8613dc53a8a8d0ff623441ed80ef240621d200bc43f0006005c0118007005e4674526841323d2239c472869d15263c3c01d8508802f000c004802323d2160c194802f042a111c00080a51c0a0ddc4bb8007149a2a4c785801719d900ee00187e50a961a343c781030cd900be00188b5088e085401d802f008e001c3e18041149a28d465d922510fe48543fd8d1b1515011e001803b00020164055402f8076000401780aa807b06841b080ec805f10fc0018007007a008c01d80770162011c01787eb1ac20192017c545005e07643f0866f106602d2023c00307fe12f4032808101ea032409881270cb606a201ec0030076008c003800100b201c403b804d016100ee0018023000e22d48ce91b10826239c47288330076125c91292150a363be46568a910cde02fa01dd1b5224d005e00b8a868047000c45a801d800e134200cc0030f3a48fc08e85f50265001e00c8023000622d4001801d003200040038d7f00b200ec0c388fb0042023c1a6805f009500ee00380190002293400e802d81d628d41af8cb0800f000c00e8019000e00041a6879d05f200b447d803b00e2178c00f80a3113e22845ff80bb0afe05fc2c689ce8077000c47d82f90f3a015c5c489bd07fe174c6ed8e4917fe057c3cf402d800200640558019003a001c03c803b00820be4000834d0c72011c016883317fe23942099241166900b60038079007600041a68019003a18e4023803d005a15cc2bf804f02f601a406c91f50cca1cc2027c03d000e01e401d8001069a006400e8639008e00b42bf857305f21e746ed804f226601a4033404f800600f40038079007600041a68019003a18e4023804124c600b42bf857305f21e746ed804f17f2019c8fa809d0cd5019e00180d901b611dc193822b0eb500b601e82f9000e1e7444d8577011a00ec7588001069a013c00c801d0c72011c0178275005a01e4020926300ce05ec03480d923ea049404e85fa80d30104931809d0a09019e3ce803f03fe3d4415284132322423433288e6807b000c00380790032007401d8001069a18e4023804f0f3a0ffc01e8479081623fc20881cf18e60e6406381ff08fa1114147841302be055c27585fa807b000c1ff82f91136175c01e92a704ee2f3c0c091cb0061011e00182f90f3a051c2fa806903020d4c06c87792259010624980468077000c00c805900020064055403580ce000a00ec003003200041a6803b1afe0164010803511f6061c314801c806b000c45a80030002006401d80eb011e35fc02c8021000e0d3452684470e7e219c0208dab00de1a7435486a7006a00943e2884f01ca0254617854d0a8a0a8c01f817b0122035403483250bea033c3f1408f94020d7c22c403b8002006401d80aa811b21542e3889a80e3027c22c403b800e0064000834d00e21e7401d8091011a35e201dc001069a013c01d843e809f000c0fd90ba8077000c03c82f900ae1e74153803b20ca013c271860d013a1b12027c00317f24abc04e8a7080771e745f74019800200641a680070e5e005200cc003116a001c00091ad001a) (ReplayFast.packedGroup 6 0xc605b800100f200e40058097082610e421d80a3119e19bc04487a4804f002c549401d80f20072008ce5700210076005802700620074013800b016a008454982150e7e00c45308a35151a0d6c05840318072000401d808f1c1e072c3178ba6804f00e4314800b004200042b586b9004e3b9c30280f10af2138c048803f00ea394c133805900d6147c0844027800200840058039008e233c00580390ad628d41e1802108d61ae400086290cde015c62c87030dfe060c64d856d0b2e0234018803f04ba0efc8fb82bd004e012c6c7921e8097038403d919e804f009c037910e808f1fac56f806304ca02142d1403980f200e4007800b09ed00e603c805b119e011c01c8a87052200841404039951a002c549866f00b600840008047016e012c46882d507922a440b4803904d6216c858810923ee3a0c28f404b951a002c549877b0cde016c0008047016e085434f804b02d22344135885b079202b416b8a450789016e0058252808f01e405b805b008e08bc007800b00020274469894901f9011e03c8001016e024c023805b0016280441a80a311a2233c5498a87023e2a2c01086a517222984855842107c61f2a051c7eb05c62b7a049c43b0145016e01d8001011e383c04981cb00b5011e05b803b0016000404b809f1702312c1008413087600fc47388e5244a20cc41b87631522138402384fc816f01e405ac00b09a1002600482708163002413940af80120942001cb1f000502b61c4800281573d6400140618012018204cc0990005029e0049318814732ac00140a180123d7204fd1990005025e8ce8002812b450c001408fa11e000a046d00f0005022e00481be810f0c9c001408587ee000a040c3ef000501ee0e4800280df073c001406b838a000a02cc3230005013e1be800280770dfc00140278726000a00dc1ad14c1006664883de801701e421f8021003200ec107802715d2002c36880010036013c46988cf039a0f243f5828b00b2213c0ee83c1082629747d68d9f150d0166546802114c22a3c72b806a809f0084052867914c219dc5468a351fa2395c48a8c39083a2f6c4a888e502ea224a00dc00100de083c36880010cde0f7c00d40278076002c00c8867004e000c1bf804f00f61cfc5468ce7073e025a027c00300420dfc000867914c219dc0328a8d0e7e3f4461c8279012e423c04982c703963c548a84027803200ec107800b0da200040278027000100ee00c80590076008403d8c2b00ff298451a8f37150d00ee02c8019000200ec03dc02100ca457c038ca61151e233c46983e50516395c5088a8c80cb298433b8a01151a2a3c4d78e270715009e46981cd0792064c71d802680b3002c00c806500422ba402c879b146a01dc03888cf0fd6097c931407794021e0c54640718cde0084530841d0baa18cc3688bdb11ca1a744198701152a058c2298457119a0b3c44d85f500cd0166000805900df234c0e683c900db064c405808507890166001866f2466064c02c40658002002c00c8065007700ec00140658002457c03288d3039a0f240c9853900f60f12032c6d10002013e33785390037498c03388d080170084000845d0036002c04e87eb009e498a005c0190036083c010845d00160124574803d05861bec5488a8d008300a451a400b8032006c107802100020eac0228041005a073437d8a9107c62a3453a811f0e1a40040058a8b18722a1c83690c48037006400d806500420822035c3e514210196001800100ca00ee3cd803a80cb003c010915f0046000c1bf800115b228ac0e6401b8042117400c801b15d20124161879b11a200bc5468a35152200a43c18a008053002438688cf023e00041d58d2712ea33ec01489271eba26944b5841d17b62f7c2ac89ad121101265308a3517b628045468a8b151e26bc81a8e2720b1006e001800100361d948af803b8da610ec655401b8036000402286fb079200ec3cd86d3065a09fa01dc021004729845008a8d15162a3c8368e27135e40d401d8a108037000c1bf800115b2383c0a091ba803310fc00d802300320854433804900d61e740108a61146a10745ed8fad0d3a0194543406b804229845468a35151e0d6c1b4405f84f20a82024c003167a2ab41b740198046006c0018019046a0854433802114c22a3451a8a8f1cae3f441ad82408047008c054802300360124010845d042a000404e804b0fd6013e15b8040803710fc027801b0152000402f8069a4c61b4446881cd00cf2a3431b825a80cb18a459d405f800608dc0c98c9100b319ac044854509cd006e001804f0726006c3da80190c6617547728c730a561264648840d00ae34bc6f840578d7237c2027c2150042008c024804d807a02a4025c00924c600041d588d1005a07341f283e3151a28d4548835b083a26b4386903712ea4c6201ec001004a00d60018193007900960008193004a00d2024c00300460e4c0108003189a0102023c003038a246a022c001032638ec012802680833b7c69a8a61151a29d454582bb151e3f4481a8b6320da41dc613803ba0b20c82017c0030002064c01e8001032600bc01ac3c510160f045ca84430cda056c3ef854d0fba00d46b440238046219c01d403d84da2a0c8078811076d00ee010821514c22a345458a3506b60da4547869f17ba2a1a011c02109da0854433818f055a0154011402f8006)) (q (ReplayFast.packedGroup 6 0x2e5a000c00700aa000c3b2800109ba00240808d78800b007c10a800700061d94000800522fe013422e802e8013202c1e08b950ccd001e03c81f7000701e4001843e800b0064042806c8007002c0028011000e000c0e680050cde2a4454982d51519000e00880050016000c003c00d151a002454940038022002c00780050026000c00383a7004a233c337800b013200a4000800b0cce05146f880531e8e151404a8406800f0004007825311a2233c1e4866f002a001c3f284c50111001e000832d0d9a001c28f8204802b038443491bb1b29001e000800b065a1b3481382e30a96166c2d2846d0afa1ef2001c0130002004400780050102009c00187eb119e19bc04480068027003c000801100160014009801504a6234446783c90cde05a442d826b10161fa40848b530cc2143428f40158002003c12988cf0cde04e40b44013804e000c6578168802308540098011002a18dc0104015800a004400e8cd68023007c005800f000a004c23580150046094c039801711a23efc00840238002003c011800500160264009801f08d6005401288cf0cde0384014c69d14c22a1c51a8c0713c500960028252804701ac6c4401580160004027809f012e041c7e6843b223e014400a8cd70792030c043401584020004005804f013e025c21d8c4b007e3f34015810d234a4e5c2c68ee90b32429c3368c150139004e0028013003e00541e78a60802b004c005801f04ae0854002800f0e7e00545468a93016228d200ac00f0002094c46888cf079219bc0b4885b03fe09ac056880b23662912009c00f0002013c04f80971896072c209803f09ca1e82008c3e30021001e23280010016009c00181450a6e1a7419690271b3a239c62a8ce0800b001c00a926311a2073408f80050cee29841f18a9104f230e2002c01524c623440e68057000e002c0118151002a498c007809911a2073408f800107562a445468005206e1c3469389e30052020c0d9897501422c6461c893f1342004c5438bf718b63dbc5ae848d0f9d004e51a800b013217ac07f8a751516004c83680b28047005493188d1003b073410a8005823e498c5488a8d206e1c3414389751872029c4d08005032e14ca00bc00b13be28c465b8a62802b001c433800f0e7e002c3e28099002a054400b803113c61b445468a0114c20a7c7e88e57150e38fc53a80131f7e007446788d10cee2c64491894f12760184224844f11ca00cc8b1401d900a004c1fe8923135224ec7e980610e4642442268ffa802f00040038035008a009200ac00b001e1f1400388670e7e08548bf8257002a2a345308a35003601fc7e884a9031238fc452830b061a29d480080a700850056007917f0079001e00083ab088e001c93181cd11a2047c00f80170cee2a3454880151401005e003926311a2073402b8007003e002c007926311a2111c00083ab005a2a44546811b1afe0102003c00b001e0264433873f00021f14427845b000e005c00c829f150d005e2238039002d001e00f800f109e002c2238001000e38fc01c8a750da200344f18a01003a1fac2fa88d1119e042c33b8aa5015d007604081dd2102017200ac0830141003e00083ab001e498c6778015003a335c467811f19f61c944ba8b19014230e44d08d9327423fc401d85590842107c59f822115990056011800f002a012402c403b807609e45624023801e498c023804b0046003c03440578da2019a011c0150045012e00a800f0093111c00083ab07222a3a023c00b0386089c3cc882d0315003e26887c5002a002c0078799008e08bc02489e3151a2a3c5008a87088e3dac03281228093002c3cc80010756278c54682bb151e2a1c2659077196e05b2023c0010326011c1ef804b1921011e00b8046801f005400780570091016600a805780ca01c2024c00103260124031804b810a01f2024c00f008f00540228048801f000400a8447000e00e40078027119e234c3f5828b019a005422380390016089c25d89e3076200345468a8f140229d409b8e470026275461340398016070c04d400f8002001c223800b0cde003c33986770cf2278c0068a8d151e280447d816b007229d201dce57142100e64d780ae8043498c0e68021151900562688867003e085400589e314c22a3400a8a8e8063002c4f1800f14c2340c5454027886209ac05540218cf219dc3938cfb014e06640cb88a90bbe19243ea8aa0803b2afc55d827d157900561b98368801710fc03c8015001623d200ac01500f22a3200ac031004200ec0238a61002a28d41ad88cf0cf2009c18e88d107c624544a8892316c2255c58c8c39003a08bc01c86d1014a012c81f82dd19ca162c75284190c2e115c0ba813b0d5a17e2025c8d107c60d6c30088a91bba3cf47ad907e802b01e401880270042011c3558a8d00960054004c0091401012e05b8bed012d011e00e8a868063002c018804700f220d2023c039004200c402388cf11a2009c368811f14c2280444683e31d35011e010801d008e00c45748027100620045308a87146a10745f88b8b17ee12a458d404780f2000405b80930016028c013803100721b440108a6114022a3446788d11fa222342474031801601e447a8027007600c403c821500720074368802114c22a1c5468a3500360d6c46789ad11a23f444728bf7091e207c2b2895501161caa01dc07900b5) (ReplayFast.packedGroup 2 0xd8c21f8079000201dc001400180f2000447a8002800301e400f8001000a498c0e688d114c219e41f1805f15210016000801f000e000c8bf807f1c7e02a2000c00301520014931801f000e085402a81cd11a219bc1e480010016095c003873f13c629845488a87003628d416d8bf716520cec5c980370616)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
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
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h42 h58 h59 h61 h63 h64 h106 h122 h127 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2767,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z933,(R (R Z4037 u42 42) u106 106),Z933,Z933⟩,Z1519,Z2205⟩,⟨⟨Z493,Z2892,Z493,Z493⟩,⟨(R u6 Z1069 6),Z4109,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1636,(R Z2352 u42 42)⟩,⟨⟨Z622,(R Z3313 u127 127),Z622,Z622⟩,(R u57 Z1220 57),Z1826,Z2483⟩,⟨⟨Z777,Z3599,Z777,Z777⟩,Z1406,Z1952,Z2661⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2791,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R Z975 u148 148),Z4055,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u63 Z1544 63),Z2242⟩,⟨⟨(R Z525 u67 67),Z2911,(R Z525 u67 67),(R Z525 u67 67)⟩,⟨Z1105,Z4127,Z1105,Z1105⟩,Z1693,(R u63 Z2385 63)⟩,⟨⟨(R u70 Z661 70),Z3373,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1312,Z1846,Z2548⟩,⟨⟨(R u1 Z808 1),Z3661,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1423,(R u71 Z1999 71),Z2682⟩⟩,⟨⟨⟨Z368,(R u63 Z2817 63),Z368,Z368⟩,⟨Z995,Z4072,Z995,Z995⟩,(R Z1584 u127 127),(R Z2275 u106 106)⟩,⟨⟨Z560,(R u122 Z3092 122),Z560,Z560⟩,⟨(R u71 Z1148 71),Z4150,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1749,Z2415⟩,⟨⟨(R u7 Z697 7),Z3425,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1365,Z1883,Z2601⟩,⟨⟨(R Z868 u2 2),Z3767,(R Z868 u2 2),(R Z868 u2 2)⟩,(R (R Z1477 u89 89) u125 125),(R Z2035 u8 8),Z2698⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u42 42),(R Z2856 u127 127),(R (R Z446 u2 2) u42 42),(R (R Z446 u2 2) u42 42)⟩,⟨Z1035,(R (R Z4091 u42 42) u106 106),Z1035,Z1035⟩,Z1618,Z2317⟩,⟨⟨Z580,(R u63 Z3231 63),Z580,Z580⟩,(R Z1186 u8 8),Z1784,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z735,Z3505,Z735,Z735⟩,Z1385,(R u6 Z1920 6),(R Z2645 u123 123)⟩,⟨⟨Z900,Z4020,Z900,Z900⟩,Z1494,(R u57 Z2078 57),(R (R Z2747 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z4041,Z942,Z942⟩,Z1528,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z501,Z2897,Z501,Z501⟩,⟨(R u6 Z1076 6),(R (R Z4114 u42 42) u106 106),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1640,Z2357⟩,⟨⟨(R Z630 u69 69),Z3318,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u57 Z1229 57),Z1831,Z2487⟩,⟨⟨(R Z786 u72 72),Z3610,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1410,(R u7 Z1967 7),Z2665⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2800,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z979,Z4059,Z979,Z979⟩,(R u63 Z1552 63),Z2256⟩,⟨⟨Z532,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z532,Z532⟩,⟨(R u7 Z1118 7),Z4132,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1715 u2 2) u42 42),(R u63 Z2392 63)⟩,⟨⟨(R u70 Z670 70),Z3380,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1322,Z1850,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u65 Z824 65),Z3690,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1427,(R u71 Z2004 71),Z2686⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u63 Z2823 63),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1000,Z4077,Z1000,Z1000⟩,Z1590,Z2281⟩,⟨⟨Z566,(R Z3103 u123 123),Z566,Z566⟩,⟨(R u71 Z1155 71),Z4155,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1760,(R Z2431 u127 127)⟩,⟨⟨(R u7 Z704 7),Z3445,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1373 u123 123),Z1890,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z876,Z3817,Z876,Z876⟩,Z1481,Z2042,Z2704⟩⟩,⟨⟨⟨Z459,Z2860,Z459,Z459⟩,⟨Z1043,Z4095,Z1043,Z1043⟩,Z1622,(R Z2326 u125 125)⟩,⟨⟨Z596,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),Z596,Z596⟩,Z1191,(R Z1795 u67 67),Z2465⟩,⟨⟨Z749,Z3522,Z749,Z749⟩,Z1389,(R u6 Z1925 6),Z2649⟩,⟨⟨Z907,Z4024,Z907,Z907⟩,Z1500,(R Z2086 u42 42),(R (R Z2752 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2782,Z141,Z141⟩,⟨(R Z949 u67 67),Z4045,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1533,Z2228⟩,⟨⟨Z507,Z2902,Z507,Z507⟩,⟨(R u70 Z1091 70),(R (R Z4118 u42 42) u106 106),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u1 Z1653 1),Z2365⟩,⟨⟨(R u6 Z641 6),Z3323,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1269,Z1835,(R u57 Z2497 57)⟩,⟨⟨(R Z791 u72 72),Z3633,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1414,(R u7 Z1976 7),Z2674⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2805,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z983,Z4064,Z983,Z983⟩,Z1562,Z2266⟩,⟨⟨(R Z552 u140 140),(R u122 (R u121 Z2977 121) 122),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u7 Z1126 7),Z4141,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1725,(R u63 Z2398 63)⟩,⟨⟨(R u70 Z677 70),Z3386,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1336,Z1869,(R u122 Z2581 122)⟩,⟨⟨Z847,Z3742,Z847,Z847⟩,(R (R Z1450 u61 61) u157 157),Z2017,Z2690⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2835,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1004,Z4082,Z1004,Z1004⟩,(R (R Z1609 u64 64) u160 160),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z570,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z570,Z570⟩,⟨Z1168,Z4160,Z1168,Z1168⟩,(R Z1772 u3 3),Z2435⟩,⟨⟨(R u71 Z720 71),Z3472,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1377,(R Z1901 u69 69),Z2626⟩,⟨⟨Z884,Z3854,Z884,Z884⟩,Z1485,Z2049,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨Z474,(R (R Z2881 u64 64) u184 184),Z474,Z474⟩,⟨(R Z1053 u69 69),Z4099,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1626,Z2331⟩,⟨⟨Z607,Z3305,Z607,Z607⟩,Z1198,Z1803,Z2472⟩,⟨⟨Z758,Z3547,Z758,Z758⟩,Z1393,(R u70 Z1940 70),Z2653⟩,⟨⟨(R Z919 u3 3),Z4028,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1509,Z2183,Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2786,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z953,Z4050,Z953,Z953⟩,Z1539,Z2232⟩,⟨⟨Z516,Z2907,Z516,Z516⟩,⟨(R u70 Z1099 70),Z4123,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1670 65),(R Z2380 u106 106)⟩,⟨⟨(R u6 Z648 6),Z3351,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1292 u58 58) u154 154),Z1841,(R u57 Z2505 57)⟩,⟨⟨(R u1 Z800 1),Z3642,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1419,(R u71 Z1991 71),Z2678⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u63 Z2811 63),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z989,Z4068,Z989,Z989⟩,Z1571,(R Z2270 u106 106)⟩,⟨⟨Z556,Z3052,Z556,Z556⟩,⟨(R u71 Z1139 71),Z4145,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R (R Z1743 u66 66) u106 106),Z2409⟩,⟨⟨(R u7 Z688 7),Z3413,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1346 u59 59) u155 155),(R Z1878 u5 5),Z2586⟩,⟨⟨Z858,Z3752,Z858,Z858⟩,Z1457,Z2025,Z2694⟩⟩,⟨⟨⟨Z421,Z2844,Z421,Z421⟩,⟨(R Z1027 u5 5),Z4086,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1613 u64 64) u160 160),(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z576,(R u122 Z3197 122),Z576,Z576⟩,Z1176,Z1777,Z2444⟩,⟨⟨(R u71 Z727 71),Z3495,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1381,(R u6 Z1912 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z895 u66 66),Z4016,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1490,(R Z2060 u72 72),Z2729⟩⟩,⟨⟨⟨Z481,Z2888,Z481,Z481⟩,⟨Z1057,Z4105,Z1057,Z1057⟩,Z1631,Z2339⟩,⟨⟨Z613,Z3309,Z613,Z613⟩,Z1207,(R Z1822 u164 164),Z2476⟩,⟨⟨Z768,Z3582,Z768,Z768⟩,Z1400,(R u70 Z1947 70),Z2657⟩,⟨⟨Z926,Z4033,Z926,Z926⟩,Z1513,(R (R Z2193 u59 59) u171 171),Z2762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2768,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z935,Z4038,Z935,Z935⟩,Z1520,Z2214⟩,⟨⟨(R Z495 u3 3),Z2893,(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u6 Z1071 6),Z4110,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1637,Z2353⟩,⟨⟨Z625,(R Z3314 u127 127),Z625,Z625⟩,(R u57 Z1223 57),Z1827,Z2484⟩,⟨⟨Z778,Z3602,Z778,Z778⟩,Z1407,Z1958,Z2662⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2792,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R Z976 u148 148),Z4056,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u63 Z1547 63),Z2243⟩,⟨⟨(R Z526 u67 67),(R u57 Z2926 57),(R Z526 u67 67),(R Z526 u67 67)⟩,⟨Z1110,Z4128,Z1110,Z1110⟩,Z1696,Z2386⟩,⟨⟨(R u70 Z664 70),Z3375,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u122 Z1313 122),Z1847,Z2560⟩,⟨⟨(R u1 Z811 1),Z3663,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1424,(R u71 Z2000 71),Z2683⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2819,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z996,Z4073,Z996,Z996⟩,(R Z1585 u127 127),Z2276⟩,⟨⟨Z561,(R u122 Z3093 122),Z561,Z561⟩,⟨(R u71 Z1150 71),Z4151,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1751,Z2419⟩,⟨⟨(R u7 Z700 7),Z3427,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1370 u89 89) u123 123),Z1884,Z2607⟩,⟨⟨Z872,Z3793,Z872,Z872⟩,(R Z1478 u125 125),Z2038,Z2699⟩⟩,⟨⟨⟨Z448,(R Z2857 u127 127),Z448,Z448⟩,⟨Z1037,Z4092,Z1037,Z1037⟩,Z1619,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z586,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z586,Z586⟩,(R Z1187 u8 8),Z1786,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z739,Z3517,Z739,Z739⟩,Z1386,(R u6 Z1921 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z902,(R (R Z4021 u42 42) u106 106),Z902,Z902⟩,Z1496,(R u57 Z2080 57),(R (R Z2748 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2777,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z945 u67 67),Z4042,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1529,(R Z2221 u123 123)⟩,⟨⟨Z503,Z2898,Z503,Z503⟩,⟨(R u6 Z1077 6),(R (R Z4115 u42 42) u106 106),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1644 1),Z2358⟩,⟨⟨Z633,Z3319,Z633,Z633⟩,(R u57 Z1231 57),Z1832,(R u57 Z2490 57)⟩,⟨⟨(R Z787 u72 72),Z3611,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1411,(R u7 Z1968 7),Z2666⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2801,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z4060,Z980,Z980⟩,(R u63 Z1553 63),Z2257⟩,⟨⟨Z538,(R u122 (R u121 Z2973 121) 122),Z538,Z538⟩,⟨(R u7 Z1120 7),Z4137,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1718 u2 2) u42 42),(R u63 Z2394 63)⟩,⟨⟨(R u70 Z673 70),Z3382,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1328,Z1851,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u65 Z830 65),Z3694,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1428,Z2005,Z2687⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u63 Z2824 63),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1001,Z4078,Z1001,Z1001⟩,Z1593,Z2283⟩,⟨⟨Z567,Z3158,Z567,Z567⟩,⟨(R u71 Z1156 71),Z4156,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1763,(R Z2432 u127 127)⟩,⟨⟨(R u7 Z706 7),Z3446,(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1374 u89 89) u123 123),Z1892,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z878,Z3823,Z878,Z878⟩,Z1482,Z2043,Z2707⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z2862,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,⟨Z1045,Z4096,Z1045,Z1045⟩,Z1623,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z599,(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),Z599,Z599⟩,Z1193,(R Z1798 u67 67),Z2469⟩,⟨⟨Z751,Z3524,Z751,Z751⟩,Z1390,(R Z1926 u166 166),Z2650⟩,⟨⟨Z911,Z4025,Z911,Z911⟩,Z1502,Z2170,Z2753⟩⟩⟩,⟨⟨⟨⟨Z161,Z2783,Z161,Z161⟩,⟨(R Z950 u67 67),Z4046,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1534,Z2229⟩,⟨⟨Z510,Z2903,Z510,Z510⟩,⟨(R u70 Z1093 70),(R (R Z4119 u42 42) u106 106),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u1 Z1655 1),Z2369⟩,⟨⟨(R u6 Z642 6),Z3325,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1277,Z1837,(R u57 Z2499 57)⟩,⟨⟨Z792,Z3635,Z792,Z792⟩,Z1415,(R u7 Z1977 7),Z2675⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2806,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z984,Z4065,Z984,Z984⟩,Z1563,Z2267⟩,⟨⟨(R Z553 u140 140),(R u122 (R u121 Z2979 121) 122),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u7 Z1127 7),Z4142,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1731,(R u63 Z2399 63)⟩,⟨⟨(R u70 Z679 70),Z3388,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1339,(R Z1874 u5 5),(R u122 Z2582 122)⟩,⟨⟨Z849,Z3743,Z849,Z849⟩,(R (R Z1451 u61 61) u157 157),Z2019,Z2691⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2836,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1019,Z4083,Z1019,Z1019⟩,(R (R Z1610 u64 64) u160 160),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z572,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z572,Z572⟩,⟨Z1170,Z4162,Z1170,Z1170⟩,Z1773,Z2437⟩,⟨⟨(R u71 Z721 71),Z3473,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1378,(R Z1902 u69 69),Z2627⟩,⟨⟨Z886,Z3866,Z886,Z886⟩,Z1486,Z2051,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨Z477,(R (R Z2884 u64 64) u184 184),Z477,Z477⟩,⟨(R Z1054 u69 69),Z4100,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1627,Z2332⟩,⟨⟨Z609,Z3306,Z609,Z609⟩,Z1200,Z1806,Z2473⟩,⟨⟨(R Z760 u8 8),Z3550,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1394,(R u70 Z1941 70),Z2654⟩,⟨⟨(R Z921 u3 3),Z4029,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1510,Z2185,Z2759⟩⟩⟩,⟨⟨⟨⟨Z187,Z2787,Z187,Z187⟩,⟨Z957,Z4051,Z957,Z957⟩,Z1540,Z2233⟩,⟨⟨Z519,Z2908,Z519,Z519⟩,⟨(R u70 Z1100 70),Z4124,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1673 65),(R Z2381 u106 106)⟩,⟨⟨(R u6 Z650 6),Z3352,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1293 u58 58) u154 154),Z1842,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z802 1),Z3644,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1420,(R u71 Z1993 71),Z2679⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2813,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z4069,Z990,Z990⟩,Z1572,(R Z2271 u106 106)⟩,⟨⟨Z557,(R u122 Z3089 122),Z557,Z557⟩,⟨(R u71 Z1142 71),Z4147,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R (R Z1744 u66 66) u106 106),Z2410⟩,⟨⟨(R u7 Z691 7),Z3415,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1347 u59 59) u155 155),Z1879,(R u122 Z2587 122)⟩,⟨⟨Z860,Z3754,Z860,Z860⟩,Z1462,Z2028,Z2695⟩⟩,⟨⟨⟨Z424,Z2845,Z424,Z424⟩,⟨(R Z1028 u5 5),Z4087,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1615,Z2304⟩,⟨⟨Z577,(R u122 Z3201 122),Z577,Z577⟩,Z1178,Z1778,Z2450⟩,⟨⟨(R u71 Z729 71),Z3498,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1382,(R u6 Z1914 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z896 u66 66),Z4017,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1491,(R Z2061 u72 72),Z2730⟩⟩,⟨⟨⟨Z484,Z2889,Z484,Z484⟩,⟨(R u6 Z1063 6),Z4106,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1633,Z2343⟩,⟨⟨Z616,Z3310,Z616,Z616⟩,(R Z1210 u72 72),(R Z1823 u164 164),Z2479⟩,⟨⟨Z771,Z3585,Z771,Z771⟩,Z1402,(R u70 Z1949 70),Z2658⟩,⟨⟨Z928,Z4034,Z928,Z928⟩,Z1516,(R (R Z2194 u59 59) u171 171),Z2764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2770,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z937,Z4039,Z937,Z937⟩,Z1522,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨(R Z496 u3 3),Z2895,(R Z496 u3 3),(R Z496 u3 3)⟩,⟨(R u6 Z1073 6),Z4111,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1638,(R Z2354 u42 42)⟩,⟨⟨(R Z627 u69 69),(R Z3315 u127 127),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u57 Z1225 57),Z1828,Z2485⟩,⟨⟨Z781,Z3606,Z781,Z781⟩,Z1408,(R u7 Z1962 7),Z2663⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2793,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z977 u148 148),Z4057,(R Z977 u148 148),(R Z977 u148 148)⟩,(R u63 Z1549 63),Z2254⟩,⟨⟨Z527,(R u57 Z2927 57),Z527,Z527⟩,⟨(R u7 Z1113 7),Z4129,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1699,(R u63 Z2388 63)⟩,⟨⟨(R u70 Z667 70),Z3376,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u122 Z1315 122),Z1848,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R Z814 u145 145),Z3670,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1425,(R u71 Z2002 71),Z2684⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u63 Z2820 63),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z998,Z4074,Z998,Z998⟩,(R Z1586 u127 127),Z2277⟩,⟨⟨Z563,Z3095,Z563,Z563⟩,⟨(R u71 Z1152 71),Z4153,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1752,Z2421⟩,⟨⟨(R u7 Z701 7),Z3441,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1371 u89 89) u123 123),Z1886,Z2613⟩,⟨⟨Z873,Z3811,Z873,Z873⟩,(R (R Z1479 u89 89) u125 125),Z2039,Z2700⟩⟩,⟨⟨⟨Z450,(R Z2858 u127 127),Z450,Z450⟩,⟨Z1039,Z4093,Z1039,Z1039⟩,Z1620,(R Z2324 u105 105)⟩,⟨⟨Z587,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z587,Z587⟩,(R Z1189 u8 8),Z1789,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z745,Z3519,Z745,Z745⟩,Z1387,(R u6 Z1923 6),Z2647⟩,⟨⟨Z903,Z4022,Z903,Z903⟩,Z1497,(R u57 Z2081 57),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2780,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z947 u67 67),Z4043,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1530,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z504,Z2900,Z504,Z504⟩,⟨(R u70 Z1086 70),(R (R Z4116 u42 42) u106 106),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1647 1),Z2359⟩,⟨⟨(R u6 Z635 6),Z3320,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u57 Z1232 57),Z1833,(R u57 Z2493 57)⟩,⟨⟨(R Z789 u72 72),Z3613,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1412,(R u7 Z1973 7),Z2667⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2802,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z4061,Z981,Z981⟩,Z1555,Z2258⟩,⟨⟨(R Z550 u140 140),(R u122 (R u121 Z2974 121) 122),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u7 Z1122 7),Z4138,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1720,Z2395⟩,⟨⟨(R u70 Z674 70),Z3384,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1333,Z1852,(R u122 Z2578 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3696,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1430,Z2011,Z2688⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2829,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1002,(R (R Z4079 u42 42) u106 106),Z1002,Z1002⟩,Z1595,Z2287⟩,⟨⟨Z568,Z3178,Z568,Z568⟩,⟨Z1158,Z4158,Z1158,Z1158⟩,(R Z1768 u3 3),(R Z2433 u127 127)⟩,⟨⟨(R u71 Z714 71),Z3469,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1375,Z1895,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z880,Z3824,Z880,Z880⟩,Z1483,Z2045,Z2713⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u106 106),Z2863,(R (R Z472 u66 66) u106 106),(R (R Z472 u66 66) u106 106)⟩,⟨Z1048,Z4097,Z1048,Z1048⟩,Z1624,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R Z601 u5 5),Z3303,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1194,Z1799,Z2470⟩,⟨⟨Z752,Z3545,Z752,Z752⟩,Z1391,(R u70 Z1935 70),Z2651⟩,⟨⟨Z913,Z4026,Z913,Z913⟩,Z1505,Z2175,Z2754⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2784,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z951,Z4048,Z951,Z951⟩,Z1535,Z2230⟩,⟨⟨Z512,Z2904,Z512,Z512⟩,⟨(R u70 Z1095 70),(R (R Z4120 u42 42) u106 106),(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u1 Z1656 1),Z2371⟩,⟨⟨(R u6 Z644 6),Z3327,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1286,Z1838,(R u57 Z2502 57)⟩,⟨⟨(R u1 Z795 1),Z3639,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1417,(R u7 Z1978 7),Z2676⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2807,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z985,(R (R Z4066 u42 42) u106 106),Z985,Z985⟩,Z1565,Z2268⟩,⟨⟨Z554,(R u122 (R u121 Z2981 121) 122),Z554,Z554⟩,⟨(R u7 Z1129 7),Z4143,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1741 u66 66) u106 106),(R u63 Z2401 63)⟩,⟨⟨Z682,Z3390,Z682,Z682⟩,(R (R Z1344 u59 59) u155 155),(R Z1875 u5 5),Z2583⟩,⟨⟨Z854,Z3746,Z854,Z854⟩,(R (R Z1453 u61 61) u157 157),Z2022,Z2692⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2838,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1022,Z4084,Z1022,Z1022⟩,(R (R Z1611 u64 64) u160 160),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z574,(R u122 Z3195 122),Z574,Z574⟩,⟨Z1172,Z4163,Z1172,Z1172⟩,Z1774,Z2439⟩,⟨⟨(R u71 Z723 71),Z3489,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1379,(R Z1904 u69 69),Z2630⟩,⟨⟨(R Z892 u66 66),Z3868,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1487,Z2054,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨Z478,(R (R Z2885 u64 64) u184 184),Z478,Z478⟩,⟨(R Z1055 u69 69),(R (R Z4102 u42 42) u106 106),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1628,Z2333⟩,⟨⟨Z610,Z3307,Z610,Z610⟩,Z1202,Z1812,Z2474⟩,⟨⟨(R Z761 u8 8),Z3551,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1395,(R u70 Z1944 70),Z2655⟩,⟨⟨(R Z924 u3 3),Z4030,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1511,Z2188,Z2760⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2788,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z962,(R (R Z4052 u42 42) u106 106),Z962,Z962⟩,(R u63 Z1541 63),Z2240⟩,⟨⟨(R Z521 u67 67),Z2909,(R Z521 u67 67),(R Z521 u67 67)⟩,⟨(R u70 Z1102 70),Z4125,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1679 65),Z2382⟩,⟨⟨(R u6 Z651 6),Z3353,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1294 u58 58) u154 154),Z1844,Z2511⟩,⟨⟨(R u1 Z804 1),Z3645,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1421,(R u71 Z1994 71),Z2680⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u63 Z2814 63),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z992,Z4070,Z992,Z992⟩,(R Z1582 u127 127),(R Z2272 u106 106)⟩,⟨⟨Z558,(R u122 Z3090 122),Z558,Z558⟩,⟨(R u71 Z1144 71),Z4148,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R (R Z1745 u66 66) u106 106),Z2412⟩,⟨⟨(R u7 Z694 7),Z3417,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1354,Z1880,(R Z2590 u113 113)⟩,⟨⟨Z863,Z3756,Z863,Z863⟩,Z1468,(R Z2033 u8 8),Z2696⟩⟩,⟨⟨⟨Z433,(R Z2853 u127 127),Z433,Z433⟩,⟨Z1032,Z4088,Z1032,Z1032⟩,Z1616,Z2306⟩,⟨⟨Z578,(R u122 Z3202 122),Z578,Z578⟩,Z1181,Z1780,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u71 Z730 71),Z3500,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1383,(R u6 Z1915 6),(R Z2643 u113 113)⟩,⟨⟨(R Z897 u66 66),Z4018,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1492,(R Z2062 u72 72),Z2736⟩⟩,⟨⟨⟨Z487,Z2890,Z487,Z487⟩,⟨(R u6 Z1065 6),Z4107,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1634,Z2345⟩,⟨⟨Z618,(R Z3311 u127 127),Z618,Z618⟩,(R Z1212 u72 72),(R Z1824 u164 164),Z2480⟩,⟨⟨Z772,Z3586,Z772,Z772⟩,Z1403,(R u70 Z1950 70),Z2659⟩,⟨⟨Z929,Z4035,Z929,Z929⟩,Z1517,(R (R Z2195 u59 59) u171 171),Z2765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2771,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z939,Z4040,Z939,Z939⟩,Z1523,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨(R Z500 u3 3),Z2896,(R Z500 u3 3),(R Z500 u3 3)⟩,⟨(R u6 Z1074 6),(R (R Z4113 u42 42) u106 106),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1639,(R Z2355 u42 42)⟩,⟨⟨(R Z628 u69 69),Z3317,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u57 Z1226 57),Z1830,Z2486⟩,⟨⟨Z784,Z3608,Z784,Z784⟩,Z1409,(R u7 Z1965 7),Z2664⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2794,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z978,Z4058,Z978,Z978⟩,(R u63 Z1550 63),Z2255⟩,⟨⟨Z529,(R u57 Z2928 57),Z529,Z529⟩,⟨(R u7 Z1116 7),Z4130,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1705,(R u63 Z2390 63)⟩,⟨⟨(R u70 Z668 70),Z3378,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1316 u89 89),Z1849,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u65 Z821 65),Z3689,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1426,(R u71 Z2003 71),Z2685⟩⟩,⟨⟨⟨(R u1 Z376 1),(R u63 Z2821 63),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z999,Z4075,Z999,Z999⟩,Z1587,Z2280⟩,⟨⟨Z564,Z3096,Z564,Z564⟩,⟨(R u71 Z1153 71),Z4154,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1754,(R Z2429 u127 127)⟩,⟨⟨(R u7 Z703 7),Z3443,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1372 u89 89) u123 123),Z1889,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z875,Z3816,Z875,Z875⟩,(R (R Z1480 u89 89) u125 125),Z2040,Z2703⟩⟩,⟨⟨⟨Z453,Z2859,Z453,Z453⟩,⟨Z1041,Z4094,Z1041,Z1041⟩,Z1621,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z590,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z590,Z590⟩,Z1190,(R Z1794 u67 67),Z2463⟩,⟨⟨Z746,Z3521,Z746,Z746⟩,Z1388,(R u6 Z1924 6),Z2648⟩,⟨⟨Z905,Z4023,Z905,Z905⟩,Z1499,(R u57 Z2083 57),(R (R Z2751 u113 113) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2781,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z948 u67 67),Z4044,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1532,Z2223⟩,⟨⟨Z506,Z2901,Z506,Z506⟩,⟨(R u70 Z1089 70),(R (R Z4117 u42 42) u106 106),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1649 1),Z2363⟩,⟨⟨(R u6 Z638 6),Z3321,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u57 Z1235 57),Z1834,(R u57 Z2496 57)⟩,⟨⟨(R Z790 u72 72),Z3632,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1413,(R u7 Z1974 7),Z2670⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2804,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z982,Z4063,Z982,Z982⟩,Z1561,Z2259⟩,⟨⟨(R Z551 u140 140),(R u122 (R u121 Z2976 121) 122),(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u7 Z1124 7),Z4140,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1722,(R u63 Z2396 63)⟩,⟨⟨(R u70 Z676 70),Z3385,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1334,Z1860,Z2579⟩,⟨⟨Z845,Z3703,Z845,Z845⟩,Z1431,Z2016,Z2689⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2833,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1003,Z4080,Z1003,Z1003⟩,Z1601,Z2289⟩,⟨⟨Z569,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z569,Z569⟩,⟨Z1163,Z4159,Z1163,Z1163⟩,(R Z1769 u3 3),(R Z2434 u127 127)⟩,⟨⟨(R u71 Z717 71),Z3470,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1376,(R Z1900 u69 69),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z882,Z3825,Z882,Z882⟩,Z1484,Z2048,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u106 106),(R (R Z2880 u64 64) u184 184),(R (R Z473 u66 66) u106 106),(R (R Z473 u66 66) u106 106)⟩,⟨(R Z1051 u69 69),Z4098,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1625,Z2329⟩,⟨⟨(R Z602 u5 5),Z3304,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1196,Z1800,Z2471⟩,⟨⟨Z755,Z3546,Z755,Z755⟩,Z1392,(R u70 Z1938 70),Z2652⟩,⟨⟨Z916,Z4027,Z916,Z916⟩,Z1508,Z2181,Z2755⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2785,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z952,Z4049,Z952,Z952⟩,(R u63 Z1538 63),Z2231⟩,⟨⟨Z513,Z2906,Z513,Z513⟩,⟨(R u70 Z1097 70),(R (R Z4121 u42 42) u106 106),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1661 u161 161),(R Z2377 u106 106)⟩,⟨⟨(R u6 Z647 6),Z3328,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1291 u58 58) u154 154),Z1839,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z798 1),Z3641,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1418,(R u71 Z1988 71),Z2677⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u63 Z2808 63),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z986,Z4067,Z986,Z986⟩,Z1566,Z2269⟩,⟨⟨Z555,(R u122 (R Z2998 u106 106) 122),Z555,Z555⟩,⟨(R u7 Z1130 7),Z4144,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1742 u66 66),Z2404⟩,⟨⟨Z686,Z3412,Z686,Z686⟩,(R (R Z1345 u59 59) u155 155),(R Z1876 u5 5),(R u122 Z2584 122)⟩,⟨⟨Z856,Z3749,Z856,Z856⟩,(R (R Z1454 u61 61) u157 157),Z2023,Z2693⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z2839,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1025 u5 5),Z4085,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z575,(R u122 Z3196 122),Z575,Z575⟩,⟨Z1174,Z4165,Z1174,Z1174⟩,Z1775,Z2440⟩,⟨⟨(R u71 Z726 71),Z3491,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1380,Z1905,Z2639⟩,⟨⟨(R Z894 u66 66),Z4015,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1488,(R Z2059 u72 72),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨Z480,Z2887,Z480,Z480⟩,⟨(R Z1056 u69 69),Z4103,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1629,Z2337⟩,⟨⟨Z612,Z3308,Z612,Z612⟩,Z1204,(R Z1820 u164 164),Z2475⟩,⟨⟨(R Z763 u8 8),Z3581,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1396,(R u70 Z1946 70),Z2656⟩,⟨⟨Z925,Z4032,Z925,Z925⟩,Z1512,(R (R Z2191 u59 59) u171 171),Z2761⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2790,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z973 u148 148),Z4053,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u63 Z1543 63),Z2241⟩,⟨⟨(R Z522 u67 67),Z2910,(R Z522 u67 67),(R Z522 u67 67)⟩,⟨(R u70 Z1103 70),Z4126,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1687 u105 105) u113 113),Z2383⟩,⟨⟨(R u6 Z653 6),Z3372,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1295 u58 58) u154 154),Z1845,Z2541⟩,⟨⟨(R u1 Z806 1),Z3651,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1422,(R u71 Z1997 71),Z2681⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u63 Z2815 63),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z994,Z4071,Z994,Z994⟩,(R Z1583 u127 127),(R Z2273 u106 106)⟩,⟨⟨Z559,(R u122 Z3091 122),Z559,Z559⟩,⟨(R u71 Z1146 71),Z4149,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1746,Z2413⟩,⟨⟨(R u7 Z695 7),Z3424,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1356,Z1881,Z2594⟩,⟨⟨(R Z866 u2 2),Z3757,(R Z866 u2 2),(R Z866 u2 2)⟩,(R (R Z1476 u89 89) u125 125),(R Z2034 u8 8),Z2697⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),(R Z2854 u127 127),(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,⟨Z1034,Z4090,Z1034,Z1034⟩,Z1617,Z2311⟩,⟨⟨Z579,(R Z3208 u125 125),Z579,Z579⟩,(R Z1184 u8 8),Z1783,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u71 Z732 71),Z3501,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1384,(R u6 Z1918 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z898,Z4019,Z898,Z898⟩,Z1493,(R u57 Z2076 57),Z2742⟩⟩,⟨⟨⟨Z490,Z2891,Z490,Z490⟩,⟨(R u6 Z1067 6),Z4108,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1635,(R Z2351 u42 42)⟩,⟨⟨Z619,(R Z3312 u127 127),Z619,Z619⟩,(R Z1213 u72 72),(R Z1825 u164 164),Z2482⟩,⟨⟨Z775,Z3598,Z775,Z775⟩,Z1404,(R u70 Z1951 70),Z2660⟩,⟨⟨Z931,Z4036,Z931,Z931⟩,Z1518,Z2201,Z2766⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
