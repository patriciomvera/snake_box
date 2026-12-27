import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2458783 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 2031736) (lf 286739) (lf 286739)) (lf 11363446580124630417428) (lf 999917878962077846) (lf 14020102025498287898684)) (node (lf 10256777044239291965458) (lf 139100906021037) (lf 139103322218701) (lf 3277079)) (node (lf 8117414157133615939732) (lf 56630687899719) (lf 7181475939) (lf 3490133)) (node (lf 100067236438178) (lf 6375989323) (lf 16980484325) (lf 3383707))) (node (node (node (lf 13691617436) (lf 125358553464916) (lf 13691617436) (lf 13691617436)) (lf 105015777091751) (lf 119311307448473) (lf 2105473)) (node (lf 18143619768341) (lf 69823216672799) (lf 52232909938767) (lf 3162411)) (node (lf 12819095707) (lf 1035945575865442498) (lf 129757741613220) (lf 3318163)) (node (lf 7315267629) (lf 53331750412361) (lf 17114718443) (lf 128653061865496))) (node (node (node (lf 10134659219) (lf 126458467762266) (lf 10134659219) (lf 10134659219)) (lf 66524279119897) (lf 12765570287405265141786) (lf 3219847)) (node (lf 10404224882845128286226) (lf 5570617411) (lf 122610245099727) (lf 3522871)) (node (lf 123156108132504) (lf 58829979639883) (lf 991335) (lf 3457387)) (node (lf 4228243499) (lf 5839151123) (lf 140753462198448) (lf 139650057355316))) (node (node (node (lf 99516339626131) (lf 128658296356966) (lf 99516339626131) (lf 99516339626131)) (lf 11584834534455804051482) (lf 68725987057741) (lf 3260685)) (node (lf 6241361947) (lf 11953940565911115702338) (lf 12987084341976316379168) (lf 3227975)) (node (lf 99517413499043) (lf 7315497029) (lf 13355938164705535475754) (lf 3408249)) (node (lf 167129056133164) (lf 118761551593620) (lf 140754200232120) (lf 117660227125306)))) (node (node (node (node (lf 1597587) (lf 117661166649416) (lf 1597587) (lf 1597587)) (lf 103916265447573) (lf 136903762043093) (lf 1153060608667254972)) (node (lf 100615985504407) (lf 851282596235411612) (lf 9298167940976811344076) (lf 3522841)) (node (lf 4228128799) (lf 118210990497987) (lf 6913024035) (lf 3424599)) (node (lf 10920724719606016802824) (lf 7449862223) (lf 16980484269) (lf 3506559))) (node (node (node (lf 1433759) (lf 138552693194836) (lf 1433759) (lf 1433759)) (lf 104465954168998) (lf 136904298930329) (lf 70926889590881)) (node (lf 10330428900450345598984) (lf 140200551866551) (lf 69825364451359) (lf 3178801)) (node (lf 14966841503) (lf 114912455614661) (lf 61029808365639) (lf 3490145)) (node (lf 11879686315) (lf 14027448521) (lf 17114718415) (lf 100067638165556))) (node (node (node (lf 1220629) (lf 139652607492186) (lf 1220629) (lf 1220629)) (lf 136901614297241) (lf 53332555817045) (lf 3350935)) (node (lf 120407194837147) (lf 13624713411) (lf 9371954918371161194702) (lf 3506491)) (node (lf 2886000675) (lf 12175328519692063694914) (lf 827465) (lf 3342701)) (node (lf 11879702699) (lf 51132995624981) (lf 140753327751344) (lf 116560447045686))) (node (node (node (lf 117108525703317) (lf 136355146301546) (lf 117108525703317) (lf 117108525703317)) (lf 1548349) (lf 105180088500219139439820828) (lf 3211535)) (node (lf 6241361941) (lf 125907840311491) (lf 141302345490641) (lf 3162443)) (node (lf 98967590576290) (lf 13758980293) (lf 1071986469458493610) (lf 3506553)) (node (lf 3959857203) (lf 52232641470487) (lf 2072763) (lf 126456320278586)))) (node (node (node (node (lf 145140366901257) (lf 126457259802696) (lf 145140366901257) (lf 145140366901257)) (lf 103366442524820) (lf 123709622509721) (lf 1720445434923434078)) (node (lf 118208171532435) (lf 1135011022027194524) (lf 53332690034775) (lf 3277083)) (node (lf 6375596059) (lf 127008023060679) (lf 1876069) (lf 3391835)) (node (lf 58827831861283) (lf 16040730831) (lf 69826438324327) (lf 1245208))) (node (node (node (lf 1204243) (lf 125358687682646) (lf 1204243) (lf 1204243)) (lf 1515577) (lf 9150593986187843141784) (lf 17249050873)) (node (lf 7969714099905612644488) (lf 1144019321196298414) (lf 123710025195727) (lf 3424565)) (node (lf 1297054836638056472) (lf 972891882211819716) (lf 15973802150) (lf 3309923)) (node (lf 12685025453) (lf 15101206729) (lf 140203773452463) (lf 116560312827956))) (node (node (node (lf 29139004497941) (lf 136354475212896) (lf 29139004497941) (lf 29139004497941)) (lf 1116994424628740248) (lf 51133398294605) (lf 3514795)) (node (lf 120407194820755) (lf 46734143692867) (lf 9371954918370892693662) (lf 3350935)) (node (lf 11476967587) (lf 1053962173263995074) (lf 61030211084387) (lf 3482023)) (node (lf 11745452199) (lf 12544200348022960848916) (lf 2039929) (lf 126456051843126))) (node (node (node (lf 954848893111279762) (lf 139654620758136) (lf 954848893111279762) (lf 954848893111279762)) (lf 68723570860077) (lf 139103322218715) (lf 3326223)) (node (lf 12684861595) (lf 125908377215173) (lf 123709622460577) (lf 3457357)) (node (lf 6912598055) (lf 15906480325) (lf 68726792478765) (lf 3375485)) (node (lf 3691405347) (lf 1540282755446259734) (lf 1925339) (lf 1638472)))) (node (node (node (node (lf 147339658756124) (lf 139651399532616) (lf 147339658756124) (lf 147339658756124)) (lf 11437260579666835947558) (lf 123709622493385) (lf 17249067247)) (node (lf 963857191877664914) (lf 69823216705591) (lf 69825498701911) (lf 3326241)) (node (lf 10805829783) (lf 127008023109831) (lf 130307497435301) (lf 3195229)) (node (lf 837765199746654370) (lf 16040714439) (lf 69826438291535) (lf 119856968712216))) (node (node (node (lf 5570207763) (lf 138552827412566) (lf 5570207763) (lf 5570207763)) (lf 3825655833) (lf 12765570287955625001034) (lf 1157564759124410592)) (node (lf 1269787) (lf 1597507) (lf 140202833862871) (lf 3359031)) (node (lf 123705863954585) (lf 972891882211803272) (lf 8121016421) (lf 3309929)) (node (lf 15906349229) (lf 5704933443) (lf 17248936145) (lf 126455917625396))) (node (node (node (lf 10182836931263069331474) (lf 128658162139236) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 34638710399019) (lf 68725718605853) (lf 3227913)) (node (lf 1286173) (lf 55531042054213) (lf 53332555735073) (lf 3227973)) (node (lf 3557072931) (lf 6241755211) (lf 59930564976683) (lf 3506547)) (node (lf 16040452263) (lf 119311307415701) (lf 17181909208) (lf 139650191573046))) (node (node (lf 47832447000599) (lf 11658617006051033448476) (lf 121510733455517) (lf 3277077)) (node (lf 14832378013) (lf 1630279) (lf 9445746397716005126304) (lf 3375445)) (node (lf 100617059360931) (lf 5436465223) (lf 13429720636300764741676) (lf 3473789)) (node (lf 33538661834773) (lf 122609976533143) (lf 2072701) (lf 1835104))))) (node (node (node (node (node (lf 548883) (lf 2064508) (lf 548883) (lf 548883)) (lf 11363464594523139899412) (lf 122060220711062) (lf 1711436585126035516)) (node (lf 87421443301523) (lf 139100906021021) (lf 139103322218653) (lf 3408153)) (node (lf 1302559) (lf 56630687948871) (lf 6778806339) (lf 3539285)) (node (lf 126455515504802) (lf 7449731147) (lf 15906676941) (lf 3408255))) (node (node (node (lf 385055) (lf 126458065109076) (lf 385055) (lf 385055)) (lf 105015777091735) (lf 136903762026649) (lf 70927023841401)) (node (lf 18143619768329) (lf 11732412989545260630046) (lf 69825364451415) (lf 3195179)) (node (lf 14966579355) (lf 1646665) (lf 129757741613220) (lf 3375457)) (node (lf 7315234853) (lf 53331750395977) (lf 17114718439) (lf 136349643374616))) (node (node (node (lf 10403094675) (lf 128657491050586) (lf 10403094675) (lf 10403094675)) (lf 8120639513) (lf 14967087323) (lf 3227907)) (node (lf 10404368998033204142098) (lf 6644359235) (lf 122610245099679) (lf 3359035)) (node (lf 123156108116120) (lf 58829979607107) (lf 843849) (lf 3195245)) (node (lf 7449468971) (lf 6107586627) (lf 130857723101360) (lf 102266795671606))) (node (node (node (lf 117108525670547) (lf 136354877866086) (lf 117108525670547) (lf 117108525670547)) (lf 11584825526706189451290) (lf 68725987057693) (lf 3293453)) (node (lf 2214830101) (lf 112713432342723) (lf 123710025212113) (lf 3342663)) (node (lf 125905692565667) (lf 7315628109) (lf 13355938164705535279146) (lf 3424633)) (node (lf 11879702701) (lf 120960574849172) (lf 2089213) (lf 119859250413626)))) (node (node (node (node (lf 1597603) (lf 119860189937736) (lf 1597603) (lf 1597603)) (lf 101716973625493) (lf 119311441764505) (lf 2089087)) (node (lf 118208171548823) (lf 1135011022429913260) (lf 9298167940976811344028) (lf 3162395)) (node (lf 6375612447) (lf 127007083520195) (lf 7181459523) (lf 3490135)) (node (lf 1400875) (lf 100949364644900102929465414) (lf 139104127590605) (lf 3539327))) (node (node (node (lf 1695903) (lf 139652204838996) (lf 1695903) (lf 1695903)) (lf 104465954168982) (lf 136903761928345) (lf 17249067257)) (node (lf 10330428900450345582600) (lf 140200551833775) (lf 69825364418639) (lf 3309873)) (node (lf 8191210140627843104918) (lf 119310502125765) (lf 13208364209366475784230) (lf 3514795)) (node (lf 11611234469) (lf 15101206735) (lf 17114718383) (lf 102266661453876))) (node (node (node (lf 29138736029715) (lf 125359358771296) (lf 29138736029715) (lf 29138736029715)) (lf 136901614280857) (lf 53332555817037) (lf 3416479)) (node (lf 102814874558611) (lf 13624729795) (lf 8265145767599913156766) (lf 3522875)) (node (lf 6644129827) (lf 981897982156300482) (lf 991305) (lf 3285391)) (node (lf 11879702695) (lf 1531274456545771588) (lf 811091) (lf 117659958689846))) (node (node (node (lf 117110136316053) (lf 138554169589866) (lf 117110136316053) (lf 117110136316053)) (lf 33539064504365) (lf 105181121531399715726983196) (lf 3244303)) (node (lf 6241624093) (lf 125908377182403) (lf 123709890961617) (lf 3195211)) (node (lf 125355869642914) (lf 14027432133) (lf 1941613) (lf 3539321)) (node (lf 3557187619) (lf 1540282755446358086) (lf 2089195) (lf 136351925076026)))) (node (node (node (node (lf 1245321) (lf 128656283091016) (lf 1245321) (lf 1245321)) (lf 101167217803412) (lf 136903762043081) (lf 1720445434923434046)) (node (lf 118209782145171) (lf 1564735) (lf 53332690034767) (lf 3178785)) (node (lf 4228112407) (lf 118211393151171) (lf 59930162520133) (lf 3440987)) (node (lf 10994736874783114616866) (lf 13893198023) (lf 61030076833871) (lf 109961363914776))) (node (node (node (lf 1543675923) (lf 126458199326806) (lf 1543675923) (lf 1543675923)) (lf 3825655861) (lf 1794139) (lf 141304224751841)) (node (lf 7969822190145161576596) (lf 1144019321196298398) (lf 140202833862875) (lf 3473717)) (node (lf 1297089471455674396) (lf 936859236700815496) (lf 130857387475110) (lf 3342691)) (node (lf 15906250925) (lf 1008921229322191048) (lf 9372022478413690945710) (lf 117659824472116))) (node (node (node (lf 46731190542357) (lf 138553498501216) (lf 46731190542357) (lf 46731190542357)) (lf 136351858475160) (lf 68725718605909) (lf 3547567)) (node (lf 837756402579759250) (lf 46734412128323) (lf 9371950412022486253726) (lf 3547567)) (node (lf 11476983971) (lf 1053962173398212802) (lf 61030211084363) (lf 3359091)) (node (lf 12819226795) (lf 1531274456545656852) (lf 8658034745) (lf 128655075131446))) (node (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 68723570860061) (lf 123709890977949) (lf 3178773)) (node (lf 14832345243) (lf 125908377247941) (lf 9445746397716005191888) (lf 3457359)) (node (lf 6912663591) (lf 15906611405) (lf 68726792429645) (lf 3391869)) (node (lf 3691405331) (lf 122610110881991) (lf 1925307) (lf 1736788)))) (node (node (node (node (lf 1417373) (lf 117661971955796) (lf 1417373) (lf 1417373)) (lf 11437260579666835947542) (lf 136904298930389) (lf 17114718431)) (node (lf 963870386419859607) (lf 69823216705583) (lf 53332690001951) (lf 3359011)) (node (lf 12819112095) (lf 963883583378350274) (lf 15839568068) (lf 3277149)) (node (lf 1053937981860438178) (lf 16040845519) (lf 69826438291503) (lf 123155503644696))) (node (node (node (lf 1812127763) (lf 139652339056726) (lf 1812127763) (lf 1812127763)) (lf 8120639543) (lf 12765570287955625000986) (lf 3162371)) (node (lf 50031738724379) (lf 5570601027) (lf 123710025162911) (lf 3408183)) (node (lf 123705863938201) (lf 1663051) (lf 6913040457) (lf 3359083)) (node (lf 8707709976289488486564) (lf 5704933395) (lf 17248919761) (lf 128654940913716))) (node (node (node (lf 10182981046451145187346) (lf 136354743648356) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 34638710399003) (lf 53332555767885) (lf 3178765)) (node (lf 2214830107) (lf 55531042086981) (lf 12987084341976450695248) (lf 3293509)) (node (lf 3557138469) (lf 7315497035) (lf 61030076801099) (lf 3539315)) (node (lf 16040583343) (lf 121510330671253) (lf 17181909176) (lf 1523770))) (node (node (lf 47832446984211) (lf 103916399665325) (lf 123709890928845) (lf 3162391)) (node (lf 12684861589) (lf 43435608825923) (lf 9445746397715736690848) (lf 3391829)) (node (lf 127005338427555) (lf 6376005711) (lf 15906726117) (lf 3506557)) (node (lf 33538661720085) (lf 122060287959238) (lf 1711438235534458972) (lf 1867876))))) (node (node (node (node (node (lf 141841429446674) (lf 2080894) (lf 141841429446674) (lf 141841429446674)) (lf 11363464596172608667668) (lf 123709622509781) (lf 16980484317)) (node (lf 100615582834835) (lf 139100905971885) (lf 139103053717709) (lf 3424537)) (node (lf 2214846491) (lf 12027736546106405347394) (lf 6778806307) (lf 3359063)) (node (lf 126456052433063) (lf 6375989319) (lf 15906676909) (lf 3441023))) (node (node (node (lf 647199) (lf 128657088397396) (lf 647199) (lf 647199)) (lf 101717107859607) (lf 136904298930377) (lf 70927023841377)) (node (lf 10330428900450345598996) (lf 105015911309487) (lf 52232909938719) (lf 3309867)) (node (lf 12819095703) (lf 44535120453701) (lf 1892455) (lf 3408225)) (node (lf 7315365933) (lf 1513254010252525640) (lf 16040911055) (lf 138548666662936))) (node (node (node (lf 10403111059) (lf 136354072559706) (lf 10403111059) (lf 10403111059)) (lf 101717107974297) (lf 999920078253801626) (lf 3260675)) (node (lf 87421711769747) (lf 6644392003) (lf 140202699579599) (lf 3391803)) (node (lf 2885984291) (lf 12175256455500821782594) (lf 8121000009) (lf 3244397)) (node (lf 7449468967) (lf 6107586579) (lf 1153052362329948336) (lf 1490998))) (node (node (node (lf 117110136283283) (lf 138553901154406) (lf 117110136283283) (lf 117110136283283)) (lf 11584834533905444192282) (lf 68725718556749) (lf 3326221)) (node (lf 4093911069) (lf 117111478853827) (lf 141302345490653) (lf 3424585)) (node (lf 125906229436579) (lf 100344827939109294114947140) (lf 13355929156955920744490) (lf 3449251)) (node (lf 11879694508) (lf 990910679573102740) (lf 2072811) (lf 123157785346106)))) (node (node (node (node (lf 13020446866) (lf 123158724870216) (lf 13020446866) (lf 13020446866)) (lf 103915996881045) (lf 123709622509769) (lf 70927023595583)) (node (lf 118209782161559) (lf 1135011022429913244) (lf 9298167940976811278492) (lf 3195163)) (node (lf 2080595991) (lf 118211393167559) (lf 7181459491) (lf 3539287)) (node (lf 58827831877675) (lf 14027448519) (lf 139104127590573) (lf 100065759117336))) (node (node (node (lf 1695919) (lf 119861129461846) (lf 1695919) (lf 1695919)) (lf 101167352037526) (lf 9150593986187843240136) (lf 141304358969569)) (node (lf 119307280507029) (lf 140200551833759) (lf 69825364418591) (lf 3375413)) (node (lf 53328528793625) (lf 119311039013063) (lf 131407143297191) (lf 3195235)) (node (lf 12684992683) (lf 14027432137) (lf 131407411994799) (lf 1474612))) (node (node (node (lf 46730922074131) (lf 126458870415456) (lf 46730922074131) (lf 46730922074131)) (lf 101717040857240) (lf 68725987057755) (lf 3449251)) (node (lf 120407060603027) (lf 111063963566275) (lf 9371954918371161194654) (lf 3277117)) (node (lf 87650737709102135901454371) (lf 1053955576194228418) (lf 1621361843396968520) (lf 3309935)) (node (lf 12819243183) (lf 1531274456545771540) (lf 679987) (lf 119858981978166))) (node (node (node (lf 117110136348821) (lf 139653681234026) (lf 117110136348821) (lf 117110136348821)) (lf 33539064504349) (lf 123709890978005) (lf 3260687)) (node (lf 10805813403) (lf 117111747322053) (lf 141302345474257) (lf 3260747)) (node (lf 1368103) (lf 15906513101) (lf 68726792478821) (lf 3187075)) (node (lf 3557187603) (lf 1540282755446358038) (lf 2089179) (lf 138550948364346)))) (node (node (node (node (lf 1638537) (lf 136352864600136) (lf 1638537) (lf 1638537)) (lf 103366241058964) (lf 119311441666201) (lf 1720445434923302974)) (node (lf 118209782210711) (lf 34638576148527) (lf 69825498701915) (lf 3211553)) (node (lf 6375858207) (lf 127007486173379) (lf 7315693637) (lf 3490139)) (node (lf 102815948431523) (lf 16040714443) (lf 69826438324303) (lf 116558433779736))) (node (node (node (lf 1812111379) (lf 128657222615126) (lf 1812111379) (lf 1812111379)) (lf 31339772813337) (lf 51133398278219) (lf 17249050849)) (node (lf 7969822190145161576584) (lf 1144019321196232862) (lf 123710025195679) (lf 3506485)) (node (lf 88521357631641) (lf 972888033719779464) (lf 15503769766) (lf 3424613)) (node (lf 12684992677) (lf 5839167571) (lf 17248936173) (lf 123157382692916))) (node (node (node (lf 46732801155093) (lf 139653010145376) (lf 46732801155093) (lf 46732801155093)) (lf 136351858458776) (lf 51133398294557) (lf 3383707)) (node (lf 981871590655615122) (lf 55531042021443) (lf 1843297) (lf 3178821)) (node (lf 93469629776035) (lf 5436448843) (lf 59930565173323) (lf 3391859)) (node (lf 16040452267) (lf 121510599237829) (lf 206716776947768) (lf 136351656640566))) (node (node (lf 47830433718291) (lf 68723570810925) (lf 121510733455565) (lf 3195157)) (node (lf 10805813397) (lf 954875284611965122) (lf 8302034753247350751392) (lf 3211601)) (node (lf 56628540137507) (lf 1695823) (lf 68726792429613) (lf 3416479)) (node (lf 3959840803) (lf 122610110881943) (lf 1794235) (lf 1753174)))) (node (node (node (node (lf 1679517) (lf 119860995244116) (lf 1679517) (lf 1679517)) (lf 11437233557518980268054) (lf 123709622493337) (lf 17114587327)) (node (lf 963870386419851410) (lf 69823216705567) (lf 69825498701903) (lf 3457315)) (node (lf 14966595743) (lf 1035941177416278210) (lf 15839568036) (lf 3293533)) (node (lf 3020251173) (lf 8781650092566125297862) (lf 13503516619794991923246) (lf 125354526933016))) (node (node (node (lf 5570224147) (lf 123159932829786) (lf 5570224147) (lf 5570224147)) (lf 3825639449) (lf 12765570287955624935450) (lf 3187075)) (node (lf 50031738740763) (lf 6644342851) (lf 140202833862863) (lf 3424567)) (node (lf 88521290514584) (lf 58829040083011) (lf 843877) (lf 3391851)) (node (lf 4228259887) (lf 6107619411) (lf 17248919729) (lf 136351522422836))) (node (node (node (lf 99516071190675) (lf 138553766936676) (lf 99516071190675) (lf 99516071190675)) (lf 34638576115739) (lf 68725987057749) (lf 3195149)) (node (lf 1946378261) (lf 11953940561512800755778) (lf 12987084341976450695200) (lf 3342661)) (node (lf 6778429477) (lf 5436448837) (lf 61030076801067) (lf 3252619)) (node (lf 8781505959783715651750) (lf 120960776315076) (lf 140754200232120) (lf 109963645616186))) (node (node (lf 47832447049751) (lf 103916399665309) (lf 139103322218709) (lf 3211543)) (node (lf 14832345237) (lf 47833655337027) (lf 9445746396616225063072) (lf 3424597)) (node (lf 127005875298467) (lf 7449747535) (lf 15906726093) (lf 3539325)) (node (lf 11363464596172608782372) (lf 122060287959190) (lf 1711438235534458940) (lf 1884262))))) (node (node (node (node (node (lf 1335443) (lf 116561655005256) (lf 1335443) (lf 1335443)) (lf 103916265447589) (lf 119311441764553) (lf 16980484285)) (node (lf 118207768879251) (lf 139100905971869) (lf 139103053717661) (lf 3490073)) (node (lf 2214846487) (lf 12027736550504854511682) (lf 7181492323) (lf 3408215)) (node (lf 303113) (lf 7449731143) (lf 16980484301) (lf 3473791))) (node (node (node (lf 148439304618014) (lf 136353669906516) (lf 148439304618014) (lf 148439304618014)) (lf 105015642742935) (lf 123709622395033) (lf 70927023808609)) (node (lf 10330428896601853558792) (lf 105015911309471) (lf 69825364451407) (lf 3522861)) (node (lf 14966579351) (lf 12101424440460528091144) (lf 7449927779) (lf 3440993)) (node (lf 90673421238059478307651620) (lf 1513262256791076936) (lf 16040911023) (lf 139648178307096))) (node (node (node (lf 84672462880915) (lf 138553095848026) (lf 84672462880915) (lf 84672462880915)) (lf 136901614297269) (lf 1810525) (lf 3326211)) (node (lf 102815008792731) (lf 13356277955) (lf 140202699579551) (lf 3440955)) (node (lf 6644080675) (lf 12175328513094859710530) (lf 991333) (lf 3309933)) (node (lf 7449600047) (lf 1744981) (lf 140753461969072) (lf 109963377180726))) (node (node (node (lf 99516339658901) (lf 139653412798566) (lf 99516339658901) (lf 99516339658901)) (lf 855787295844155546) (lf 68725718556701) (lf 3162383)) (node (lf 4093878293) (lf 125907571876035) (lf 123710025179345) (lf 3457353)) (node (lf 125906229502117) (lf 14027432139) (lf 13355938164155175485482) (lf 3473785)) (node (lf 3691421747) (lf 1761367) (lf 2072795) (lf 125356808634426)))) (node (node (node (node (lf 4899151881) (lf 125357748158536) (lf 4899151881) (lf 4899151881)) (lf 103366442524836) (lf 136904298930391) (lf 69826438225983)) (node (lf 100615985488019) (lf 1135011022429847708) (lf 1826911) (lf 3244315)) (node (lf 4228112411) (lf 127007486189767) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 58827831894059) (lf 14966989007) (lf 1957999) (lf 102264782405656))) (node (node (node (lf 13825851550) (lf 123159664394326) (lf 13825851550) (lf 13825851550)) (lf 104465886920854) (lf 8265118743802991411352) (lf 17249067233)) (node (lf 6789122479188201341064) (lf 860289795624386718) (lf 123710025195735) (lf 3391797)) (node (lf 53328528777241) (lf 119311039013061) (lf 15973802182) (lf 3228003)) (node (lf 11879686309) (lf 15101206733) (lf 140203773452495) (lf 109963242962996))) (node (node (node (lf 46732801122323) (lf 128657893703776) (lf 46732801122323) (lf 46732801122323)) (lf 136351858475188) (lf 53332555816989) (lf 3482023)) (node (lf 102815008776339) (lf 1613893) (lf 9371954918371161129118) (lf 3277119)) (node (lf 11208532131) (lf 1053962173398221003) (lf 1925227) (lf 3342703)) (node (lf 16040468655) (lf 1531270608053633044) (lf 203416228479026) (lf 123157516910646))) (node (node (node (lf 810733705035423890) (lf 138555109113976) (lf 810733705035423890) (lf 810733705035423890)) (lf 68723570860085) (lf 123709890977997) (lf 3293455)) (node (lf 10537361557) (lf 125907840344261) (lf 141302345474209) (lf 3342667)) (node (lf 6912532515) (lf 14832738501) (lf 68726792478797) (lf 3219847)) (node (lf 3959873587) (lf 1540278906820018198) (lf 2089147) (lf 139650460008506)))) (node (node (node (node (lf 368669) (lf 138551887888456) (lf 368669) (lf 368669)) (lf 1499191) (lf 136903762043033) (lf 1720444884026638398)) (node (lf 819742003801809042) (lf 34638576148511) (lf 53332690001999) (lf 3277089)) (node (lf 10805829787) (lf 127008023044291) (lf 13134568224772871192612) (lf 3178845)) (node (lf 129204361715875) (lf 14966972615) (lf 69826438324271) (lf 117657945423896))) (node (node (node (lf 3422724115) (lf 136353804124246) (lf 3422724115) (lf 3422724115)) (lf 66524279136309) (lf 51133398278171) (lf 17249018081)) (node (lf 7969822190145161560200) (lf 1144019320927797406) (lf 123710025162959) (lf 3522869)) (node (lf 123705863954589) (lf 972891882211819656) (lf 130857387475110) (lf 3424615)) (node (lf 15906218149) (lf 6107603027) (lf 16040960209) (lf 125356405981236))) (node (node (node (lf 46732801187861) (lf 126459138850916) (lf 46732801187861) (lf 46732801187861)) (lf 1531963) (lf 68725718605901) (lf 3178761)) (node (lf 981886983818403986) (lf 46734412161093) (lf 53332690051105) (lf 3195205)) (node (lf 1351717) (lf 5167996997) (lf 59930565173291) (lf 3424627)) (node (lf 12819226791) (lf 121510599237781) (lf 141303956054201) (lf 138550679928886))) (node (node (lf 47830836387863) (lf 68723570810909) (lf 139103053766869) (lf 3227925)) (node (lf 12684894365) (lf 1026932878649893058) (lf 9445746397716005191840) (lf 3342673)) (node (lf 56628540203047) (lf 5436465227) (lf 13429788191944845590572) (lf 3441021)) (node (lf 1482805) (lf 119311441649815) (lf 1144052859522465978) (lf 1785946)))) (node (node (node (node (lf 1679533) (lf 123159530176596) (lf 1679533) (lf 1679533)) (lf 11437260579666835849238) (lf 136903762026697) (lf 1153061708313116862)) (node (lf 1253401) (lf 69823216672815) (lf 69825498701855) (lf 3457321)) (node (lf 10671579287) (lf 1035945575462789314) (lf 15369535652) (lf 3342685)) (node (lf 7315234859) (lf 1712209) (lf 16040943847) (lf 126454038577176))) (node (node (node (lf 5570256915) (lf 125358956118106) (lf 5570256915) (lf 5570256915)) (lf 8120639541) (lf 12765561280206010400794) (lf 3195139)) (node (lf 50031738707987) (lf 5033746499) (lf 140202833862815) (lf 3506487)) (node (lf 123156108132508) (lf 58829979623499) (lf 8121016393) (lf 3441003)) (node (lf 7449485359) (lf 5839151171) (lf 140753462198480) (lf 138550545711156))) (node (node (node (lf 117108257235091) (lf 139653278580836) (lf 117108257235091) (lf 117108257235091)) (lf 11584834534455804051498) (lf 53332555767837) (lf 3244301)) (node (lf 4093878299) (lf 11953940565910847266882) (lf 12987084341976450596896) (lf 3162439)) (node (lf 55528894341157) (lf 7315529805) (lf 13355938164705535475786) (lf 3375481)) (node (lf 3288719405) (lf 120960776315028) (lf 16711876792) (lf 116560715481146))) (node (node (lf 10256632915856673923090) (lf 139100906021045) (lf 123709890928797) (lf 3227927)) (node (lf 14832607389) (lf 47834058006599) (lf 6913040483) (lf 3473749)) (node (lf 127005875364007) (lf 5302214727) (lf 15906726061) (lf 3359103)) (node (lf 11363464596172608782356) (lf 118761685827734) (lf 1711438235534327868) (lf 1917034))))))
set_option maxRecDepth 524288 in
private def p2458783 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x62002c6470009191632280048c87190c00249fb8baa2142295c5070a5526c61b489b09157007c14847558eea1d5445543918b820e442e449f9846a224a3a0c7510e811dce3b985d493e72314308473d917e259a358c7650d6119a63ba873c8cbb27d42ca80270cd21dbc32e89f30ae215bc00c47738ee61d824fbc3bd103515fe02580a48afb15f42bf80208ccf199c01349f588c609dc2ff49f38bfa17ec13b827508c20062150c2a113e3127c30a405180a209dc0ff49ef81d207fa331c0190e42198a4f6c4a313d70ef41f549e9889a20724f3c8e10e0d18fe31f80048db71c8436d46d98eba1b624f2c04903fd1b5e3b786d693c70e7c17c833693c3163c4efc2f90a5d277622685fa93b7001c02282670be6066a3b9c7750ee617f24ecc42b0bbd275e24a89d58b2218424e9c3bd10392746177851a921b161448646df8eda1b7a4e7c1ef053209824e6c8810f89272e0be822e85670494094889e85630acc01482b093431ddc3938463134217fa4e4c2a1095a18524e3c31b071a0e642e141d584ce17cc0ea819a8907121c2428020890312042418020938b007400f8288938704a415a49c18426083c07d807086db0db41d949bf8eaa173a4dec2d90fe126ee3fb87f3137322443f847dd8fbe1f743f18891876e22424dbc1b1051126d60f481e70f8526ce20483de92e713fc280886092bf257c4b987048ccf1db433349b185920d324d7c5cf12e60faa4d6c1e903f926ae31585d8935315b42fd49a78b3e14ba37ec7650df91cd63b287348d0b1d9434246e58eca1b924d2c40710fd268e3b185fa9343039426e46c18da61b024cfc7750ee617ea493c9270795232e31a84fa8e031c0446581fe933b0b3c1e5466b8cd6009a4cdc07913330c041f749978b02146a4cac3bd09221c124c9c0270cda1d2c34b8130910b22142ea47298e561ca24c8c2eb0a35262e4c584dc931f15ac28e498d84de17fa4c5c6cf0e4526262fd8987923a1842221c443099d2616127806b04a522b6456802693070c4420983369303104c2ef497f80aa08024bec21912f71e1435ec7650d791cde3b2873692f31e2432883ca92ef160428e49758e161cac35f49738e0e1dd43aa4971876a0c0416c83eb111a0f2a265c4cb0bda13424b7c6cf0ebd1c1603c83ec8cab1be403c86550e0a0fb24b6c3b5079525ae1da83cc825b04b426f496982fa14d24b3c4990c21259631a860892c70ee41dd888692c318c42ed495f83de173a4aec58f0a5d18fe3b7863e91132224013495b80f20fba4acc1e70435255e2b3856106b60d124aac05103fd23a602a88e88cb7196c00c4953848217524a8c3b50c7b01541e6463b8c7a18ea4a7c30107d525363b4865107991d8e3bb864d8c9a1d8c2ea494b80aa07fa3a6c0270b3a19bc390874c8dd306340c8843b087202ec05f8343067e221a146c76d0dd10a2e146801b051525260a782250425251e1b6836b0a3525162d3817b0a611abe18c86ae92870c5c4a0852f0806169c2d28095005d25060058317127f14bc29a85a7030124f62d385c6927720642a4885e815708f400780aa927314f42a48810926f109c27d4935861e14ba499c5a30a5d24c618883fe925f17240e785be8dcf1d4437346af8b4a14ba325c64b0d5d24b62b5851a9257168c29849298532240a493c8c90ec124960b6853092470bc41f049218496177248fc5fb123b23143b8491b882e1762384c7650e11246612585da8d9f1e0438242a3804e0a8c336874b0d9d245e2bd851c91f719ec3b6869286f70dec47d467186220cda324c0270c9219c248ac26f04c11bee37d87750e49244e163831c92231664308490f848e177a486c5830041242e2c0890985e2146a441c587110521e643c86b0920f21e437e49058462176a481c4990c292406188852e9117075c017477f91161dfa47fc627093a23f626f88fb86fa184247cc7750d5d1a1e39586868a57164429548f785da0f7247ac64d0ec51a2e3b6868a91e718541c4861291e3009c06186690d1b1dbc34648ef87d60e1c30848ed848e176a475c2f3004123a61da83ce8d3f091c115464f8c9e1a7a473c58d0041239618b840291c71d84470c7750ee5237e20485de91bb10242ec48db8826176246cc627092a185246bc48f07f9235620284b907f9234e2c785308c97192c35bc7610ba9194e32986b68ca3194438048d1879e233e10088cd8e02232e39586b491931dd437d48c7881e2292462c7810efd230e31488c1889a17fa45fc77f0caa22f63af85d49177097c361c6550d8522e618888a8916f0bc419c48b58c621762459c41f0bb122c61f58617115f1c243b28784915b19ac370c75d0dc122ae28385ce86070ef4250830307d522a620383fe82ef05dc35748a7848e08b2452c6370bb1228e1888534914307a413781fc913f10241fe489d8a3e14741b885850041226e28f851d06e20bd244bc399112d2266280856d0abd1cee3b887810e75225e0ed802e82ef1dd43b0417582ea05dc43ec87d0009225602483cc912701e410d489185b20f2a447c17304312236382888b8caa1be2444c6690c830064320865c8c7718ec0024887800a006431d876d0cb522163af86b98f021ae2441c5890041220614c861290ff0c441fd487d804e18fc3b7866890f719a401348798c9a1dda43bc08d07fd21d63e282370f59) (ReplayFast.packedGroup 6 0x28dc38388c9146928de3fe83bd07d60be4297858f0c221e1437e8a358f220f543f94a3384ae28cc37987890bb2176c21782490eb928ce1de83eb05f21ff429785350bb2176c0ec842f049228c60c0800b029e226a1eac05508920f320a6c07f029a200c40287ad0ff227fc3fa83d50fed28be061805b0cee1a3a516c29904351f7628385910e221c2e3c1861087ab1f7438585d90bb6108c20f858112ee146c17583d50c1206d41268169029e25a4298839987320c6a385c70b144f141c3fe470b877a07a41e389af0e221a7437887070e4a1e0c356870b07da1854227815712ed05361e3807f0a2227fc0a6884710a61efc437883910e60ef40f4823f0baa1d843af88f90e1e1c444628378829b053436fc7bd0b02146c178854b0f5d053640289ff029a20dc11f88bf0c22163c2f288350b221b7c419414d93fe05345138a2b8f0a23d4510880094530bac1664a2794521c3c47c85cb0a2218442c78a27047e28ac2f285d510861d7c28386cf1082277c1f54a2b8c2a0a6c14e86110b960f1c1bc85e5109e142c286855b0b2a110433580bf0c850de611f861505360a7430885cb0baa1d7c3b486cf0e520fac1f682c30a520e1c227866b02b20de4337414d83d228a438883bd077e0f04422823f0baa1d9c3af88c50c2a184414e829b0b1e179442185910b2a210433586430a6205640c8816d029928a63b087831442289e308858f143e164443186df8b02146c2df852f05e20bcc1c683b280ff01fc3fd43798c86156c1bc407f84ae1b7c03f4a25853a288e14d8888944308fc2ea4a1f8bca21a236fc9ff0fea1b7c3fb4a1d8bba09243c846df8dbe1fe250dc4230492177236fc6df0f592866039822a8fc702fc44346df8dbe07a41de87e30e221e0c30a8804942b17943d046df82ba07a41de83c70fc61a743788711135e1c8c35686f30e161e0c1f68805089f044c14d8611070e198433386790d2e113c21d84dd01761b7a227c1e9089e112c32d826b040626b401987e7847a016a3f1c8030a021f762f287fe8dbf096c098823d13590de601d8440868f0a6c3088387115a0c12192c23f03d20ed422485d50ec21d7c3b488c90e221b3c39483eb05b7136c1618379079a0f2c027832506ba1b7a083c1e90e2101fe08385e310521fb442388530f7e20e442e849100fd041e4ff83470fca1f7c3f787e70f561f8c3f08449076e041c464870f0fba0f2c4b5843b08720c8c16a8057009e0b6c37986cf0f121c8c30a861109ba04241c181c7140b281406042db87d60fb450a810d0e2203040f586430d1d041e3ef87e50fc60edc22487070e4a1e0c1f583ed09b6137430a861106f2041c0e386490cc21bdc3488a1908761c4c37e87dd07960c8c16d83a49433041c01d80db0181285e12485da868f0d1c3d64a1589fe14141bf4347868e1fca506c5e510490d1e1a387fa8dbf0b7436a86df0c76142418248fb8536281a1a3c3470fed1bb626886e38e221e0a1a3c9ff0fea1fe403fc3b703d211241a387070e4a0fac1f684db09ba0de408386ed046608f403f843b0e261bf437186a680ff041c05d80bf026223ec03f46ed86f205741db86ed0a06141437186f90e061b4c329843b087226b405d80bf06aa2832371c5050a0613fc1e5896b05b2013c37146ed82ba0edc0f486a70de2173c38986510ca610ec21c896b135a02ec1aa805504d60dde09886470d2d0d1e22483b703d223243878711079625ac21d843909fe140c282850105b20b6c02b8055009e02f41bf83eb0d9e1c8c26d84dd06ee04c41a386ed0d2d0dfe1bf86e3860a00143714a138bca210a508c1e9119223e43888201135a140c2828057009e09ac31d865b08b60b6c1e54a0f8f36281c3cc4a0d84d6221a505c63b017a28263498130940f0edc22484db09ba0dec33086970262036c071843b079a1bf43894a058d1a21ea47fc4dd11fe116c4444a03847e1eb24ffc9ff140220f4251882e9403125424c882c93ff215441d8491109127f60f78218937f214422688448fd71314263802e8f0301e41f847758476090c3c6476f82f614da3b6c7d50fd613444384765909e1134421475d8eb21f6a3adc2990f891d6626887c48eaf21b42b6885e89a30a6430a44cd80521342264c4cd005613223a9c12701311d46425844d107d1d2e3cc80790f991d0e1f080fd07b91cce049822a8e5f001c397472182a21c82398c15d11411cbe032872d842608440da816a8e57107c2ef4721835605a2368c62512cd00663688018800b1b4400246998da21a62013c721004d1c76390871c8cc31d2c33046478e96191a322c74b0c891bb63a586ec8cdf1d7433746438eba190a33fc75d0cfd19de3ae86768cb31d7432c450f8ede143a38cc76f0e851c563b787188dd71dbc37546a38ede1a8a33ac76f0ce91a863b686a08cf71db433d46a78eca1a9a388c775137d1c3e3ba87108d8b1dd4362469d8f021a72332c7810cc91b4e3c0870e834f1b4c0d346cb8da61b2a344c6d30d111c2e39587148de71cac385438b8ea20e2a1b2c75106c905363a8814c8b9f1d6c2e746f18eb2173a353c7570b9d1a763a985ce8a1f1cb4287469b8e66143a337c72f0a1d19b6398850e87171bcc1c543658de20d920d3c6a7034d053634e814c8ccb1a6c0a640278cde009a330c66d004d006633280188cbf197c00c46478cc2)) (q (ReplayFast.packedGroup 6 0x127c24e81bf0b36199c43d86570d261aa432d868d0d0604c406184e104ca0e8c0a4801103c206220dfc1bf038607140c482650186152c34786590021191638883cf057a19b22cdc5d50ec2232450841fb8baa1d7c4628615093a127c309876111f2202c36288c902b207a432286c51192056c0ac815d03d2116c34189630cc621ec38885970b36070c33682bd04be07ec1e74645941619141dc83cb057a1c42322c6450c861a4433580c303860992509c5d50ec223e4405875f118a23243088613093e127414d8a118cce19ac43d865b0d060b4c5058642941f17543b088f90ace202c3b48729119207a430989cd0536199c335887b0d26196c34182d31416190c0ac820100aa1e44098808d09c20ff41d184150fe1282e1dd804f04090b4e1dc82d30795281e34986950cce1a0c4fdc37b09b5273e02a894d85b20f4a478c42b0bb1233e1da83ec901707a4136805703fd0d5e1ab88388df707fc06e82608dc3147c28d814f14651a8e34686a30326098c01a80c286bb163c2c8889d10ca018c298851f02fa0bac00643578a82152c43289a5102d01fe03f85e710050c960e188f0860f00d4517407f80fe1eb2102c94d0ba905c625484a71486143431f817110f5069e1db85d50ec21d7c464870f118a0f2c21d84390c2a184405e83570706288a0b8c29b0b2e184a03fc7f9100a0c9403f81a7047e081424a849f093a20744238547107e17543b087670ebe1da446488f90cd2193c4628729141e21ec33586670d261aa4183867f0d0618f41e583cd00ae19041ae81708d07117c22d86408cff08fc2b3c1e90df50c1e32c881d047e07a42e583b90776190c0ac8201135a015c02a83c904d604c432084e1073e0e8c1aa801103c206242f289fb0292210c2c78566840b08fc3f985d50ebe1da446287290c2208142a3883f108e163c2f288430b2228dc42042058c2a0a6c14e86e9140d077e2a38820834f200c0f483e7034e233c24a849f093a20744228683141e21ec33586670dae19fc370891b0f3208f402a89cf040a077c31e815b0df21bfc381869d0dce194c0ff826d0cb61764209880b001e0b5c1d183270a860b0c183420580aa08f40f484d708be116c32d826b02b6081435686b50d3a194434383cf01560af416e49cf893e12540f483b90776282c31f81590d1a07a41f3823d00aa08042ec86ad0d6a104c36186510d0e202c1e980ab001e0b5c09780a70c82030c040826b139d283e14d86130b2e284a505c4d70792117c22d8963142a293a4b1c15902b6258a341c49503d20574505868303be293a341ca0b092a135c527815d047a01545088683141d282e24a81e9143e293c0ae823d00aa080435a865107a60b645054a1f89ae0f2450f8a4f92361e6250fc15d142b08f410086b50d0e283e0558a0b91b6202a467c7f71002184430a829b053a07a43f983b708921ba42ec8417141e179439387250f421a9c387855b08711ba622483b703d208f402a863d0df21c0c36986530876096c0ff41df847a0154467863c834f1e0c387878503d2282c4138845076e112424a86a7087610e405d80bf017a287c16287830e1e1e2c374850d067e0d042aa863f0c76196c43d826b02b6077c0d34a0b8f0a282c24a881d0d621a1437e81e90bb2176c20b841304621e644058055040207fc055815902b609b426b863d07a6294416b865a9417282c40e8a15107e1e2439487850d621bf40f485d9082e104c3cc880b047a015410081ff02ae05640ad826d149e196c52883cf059e147a528c3b9077618ea527c45b147928562ec84130a92202a505c7850dfa282c50683b7089218f42ec84171429282e3c286fd0f0607a452187890e521c3c3f983b708921a9c21d863d09ba143405d80bf141529361e28642948f179442c4a3b853a1852192c32500fe291c46e885b0a7a152440a8a3b10c5291e36f85470a8228ec42b46df8a8e152c407432580fe0c9436f848f148e214452689a5147d2936428854b1019292e2058a49811a0ff2523c6df091e0c9403f8a47092a211452489a50a822102524c54b1015291e36f848f064a01fc4388a45134a2902522c54b1031290e28583c30e2105c609884e082df05c40b7887c8dbf1b7c4024a418a82219a51fc54110991b7e192807f0dbe21bc51f854110c928fe2a58a3b102d28e62a588168dbf1b7c51c8541147e150c40a4a3f85e2101c1ee84830b1a146a51ec3a309b528e65158a389477269445c89010736049c2674a398c22163c3fe8a37920214bc18c88fb13f528d628f851b146706dc0b449fb8b0216fa47dc94707652126046822a8df709ac0ad81fc864b237403f42db878a0f0c05e887c829b09a4304407f80fe0534401851113fe28cc16d887110aa20ec4158849064a1f0216dca3313fe0b6c40d8837105a1ecc41783b7089208fc2ea87610ebe1da4464870f118a1ca41e6843b0c2a015405e88fa85b71eb44ff8a330bca07a451a83bd05b62144427823f0fba27ec37d884c946b07a440e884510860ed411f87dd0baa210437dc75f0d9e23141f589e10c210b6e0f485110df60ef43c287890dfa1c2447a86a70e520fac51082db104d1bee1de86110b1e1fcc22485810b7e146c1cf82cf09b61bec1e542db88920b6a519c8050fea1eb43fb87f903d217944ff83bd14661f743ff4a33877a27fc51985d90856) (q (ReplayFast.packedGroup 6 0x9bc26c410d886607a4137810d0eee1dc435886c3118a07fc1308615006a127c061868f0cee0c9402d410d886600960f4826f131a17f423083a309ae18543c287830f121a1435886c50e5207fc13086410c8e00d452e86f50cf20094086810500b6137c054800f074900ee32d86470cbe1a2c33c803b00b6030c101810d02b20fc41f682c10c8513664fa87770ee21ac436186fa80a327d443c8050864b127424f81e904de135c3bb87710d621b0c46281ff04c2097c309804b0649135e24e849f03d209bc4c685fd08c20e8c320866310f61d1c26b86130f0a1e0c35886c514ba098226bc1e904de165c0e1825f0af21b1c3588730874707a445d438b83d209bc3b0875f11c223e436288c5131a27d4130861508c2127c52e433d88c228f2051c55d00fe028c482807f0aba288c05142fb80920f7a098c48f0932292c41b40a385f610cc0518131034309bc0f486b103fe012c02889ad02b21cc42b385d105360a740d087790ee21dec3a086c3118a1ca419e86110716297432d82630d4229a4333438b8c220a6c14e81e904de11844fd84db004e21ec1d187390ed61a8a19ec29b053a07a4137849d0c1e19ac43d86430c821a8c19e856f0a16157a0d0c26f03d21ac40ff804b00a21cc42b389ad05360a6414e898d0bfa118452e865b0cc6298c3338747093a068413186cb0f16184432e857883431ac402884610cb6199c24e86a10c8e1a040ac86850292064c353865d0ab20efc160861101021e1c1c584d9030e02a2098c6b104de07a40ff85d1053210cc0d0877b0e5204c423180e309ba123c24c879503c228743ad41e18812108c3cb413183421dec3948771118a1b0c358856705360a74098849d13f60dec230837709bd04c613786b1135a056439881e903fe159c330802710f619e434b87390c821a8c02d813108c200e427086a70746141c2a641a184de1ac44d6815903d207fc2b3829b053a26344fa85fd08c2297432d86410c8e1a8434a86790262016c01c86670d4e12740a482630d921b2c394878b11f905262ab8192814710cc36387270eee1e1453586b30d5a1ad432786870a4e2634230826f0bfa27d421984d70c221b3c13785fd131a11844fa829b05320a74219865d007e0dec1c384df0afe028c2f887d281470a6c14e829304de05240ad81a111ba1fd41f88073014606240b6822e829307a432d86630cbe1a2c355874703c215e40ae88dd0fea0fc41f5807501460efc06181890c860524131457f8be2209201fc29b053a198443d8691007d135e14d8299053a07a424e849909ae198443d86910d0219040cf8263018624c42bf4527886629ac3568777131a118413785fd13ea1e14363829b053a1a4c5368a530c2200fe4c6846104de17f44fa829b053a07a4320865d033e15d413180c3007e0004001869d0a4e143a536c29b053a127443d86410ae229262f887fe8f2b1f243ca8a49103529ae3bb8a6685f70bec52dc77711ea296a534c5950325296e2ea88008ed716442a642fb931a27d422384610ed61ac4372870911ea07a42b386470cf209bc0ff80490c821cc414d829d0baa209c42d887b093a0f7c1f182cf05e220541d08a5b0096003c53182fb064d296e413805b0f4600e4019840b07da20da3b5c43314ce194c3b5878504de17f44c6846113ea0a6c14e85d514d2184432e8a5a94d30a6c14e849d10f619042b88a5a94cf1e14363898d08c227d414d829d03d209bc4d6856714ba0564320866304c621ec352849d032619743084a6185360a745304a6585e20f72531c9ad0ace0f060ac888680770f0401d83ec94c317543b088f90ace190443d849d14a5297e17583dc94bb07a42b381ff0c8e00d434880c294b717c44344a538f0a1c9c34a8a5310f519fe325867e8d271e1439386910d161984349849d14a70dec09884de8abb15744024a2f821213722aec07f145e294c3fc401783d21ddc3b886b10d4e1b0c130825f029615740c9801702b6030c027820294ab07a413786610cce1a4452a898d0bfa1194233865b1177159c0cf88bb0d5929560f487770ee21ac43618a5504c1296652487f494a711744c68771118a09bc0f486c304be09843bb86fd146e185424e849f0c26070c358843303d2294a52bc0570405294e330887b0d22294a524c417149129560f4880b03fe013c0614a538186015c528c203079a05645034a378776013c1e64a2f80fe28bc51b87f891df12ac4774a4f870e0faa51bc2d3047a1d6c50b8790945f0a6c14e8433145e2144519c23f0baa08fc0f4826f0ec21d7c47088f90d8a26342fe867f135a202c0ff836302b2013c1e4865b0cbe190c34e868b0d42142c061819304c528be1698a23847e2002169c45d131a1dec3948771118a1ddc35886fd05360a740f4826f135a202c2b381ff02b2013c16989fb893a27ea169c66705a621ea50fc5010f752856333887b0d0628545038204942b014c02682d38cb60b4c31f4a138a0a140c31f4a118932233a503c3b9077618fa498c03b010123fe29783171135235e03988d68d5317543b088f90ace202c3b487290ebe23140ac81fb14260a7414d860f037d196617a85208caf0ed441d459b838a100c260802e84cb105449841c5863200ba0dfca07026223fa008c1e90baa1d8447c820100aa013c2b3880b0ed21ca43af88c50ece193c36286130c2a) (ReplayFast.packedGroup 6 0x103443f423388c609cc2ff40a18e121bf446780a112d5070e13885fc829705cc4fe405180a21eb20a4c2c906d20bda088c3b7079501460088804807f101c1ee402788160f7a008c0110ff100960a58148802f238435d401186ba09bc00881e9004a00fc17087f308ba26343b886c3118a098430a88f30c2604440f487710d86097c0e182610eee1ac4013866110f61a9434880170776281c061815914ad00fe13781e9053a0a6c3f9875b08ba26343bb87710ef61bf435888c50e5200ec3c889fb08d2294426b848f0932296201dc23d129500961ae826f002207a401d83c7007e123c24a849f09320de40288233058200943bb87710d621b0c0ff830704c108ce119845a80a307a411e8051092a0c921bcc75b0fee1fd42048a4b07f61e441bc823d088e11e44c687770d621cc445087fb02ae227201fc3c7007e0e8c17086150f0623843c88423004a08c42ef43a38eb61e44098c423021b09242ef403f878e08f401f82e109b100fe0f4823d00a209bc14e829b007e1fdc226898d0eee1dc43bd86b10da6231439481ff1142159c0258159074500fe11e83c704de07a4219854d007e18443c287830d6223840ff898d0092111c39589b30fe204343fa403f83d208f402883c704de177c204841f0fea1fc401f87770ef61ac4384872903fe159c19e804b144a298c1c383bf07d500fe007826f0bfa15ac08686b30d5a1b9c361803f02621524167851b0ff504364c6846104de17f4007829b053a07a411e805114d6159c22786e50e1204322a6c26f03d2175c2a681ff11421cc402481570ff60f7c23c889c8c8b1ff42bfc9d50ffd153635689f305360a74329877d0cba29221bcc89f136601041bc4529882e177a270c3b507d51326209887e889f08f42ae85670c810d7601d835d0021112e20f8a6486f310244d983dd0ab201bc1638445003a17c41c9834c86bb18c440143578af6146a008c03b002217e431c4011945600421aac8f51441004600887f8868f10ec1ac84408023200401d80110c710b6e091804682f30124100815702ba0d7442e401180220d5c0bc82db0bce1fdc11f861505360a7451087610ed223d447c87290a9a298422584dd13f6264a16dc23f0c2a0a6c4a985150ec21da447c870f0e5215742f387f7068e11a4320844b09b60d5421c843d04b60b6c0ac89ac868f13241ba8911099e049c2a587f111721ff2161c0750c7e0efc38882c307d505e611f83570c2a00441e381e90bce05e427087f70baa0ef43b0875f0ed21c4447c870f0d9e1ca41bc83eb07da057422741798fee05e4184c54b0fe105e626886150f8a027c14983c706460d1c3fa840707f60ff41868309012a024c0068255005e05e4114434792a61d7c36787610e1e23e430a829d0c2207a41de871107d60de42818529068d1566077804300dd153630a829b053a07a413681fb09ae07fa1abc8010932123c0088357092a149e2f387f689c31e443fa8a4b0eb507ee0f481fa88b71f143c88a4b0fe900463fc8011037e15343f986150dd215fc422845f08b6149a0dfc4950fed00462708011037e1fcc22f845b1002149e02a823d0c2a0a6c14e861103d2254c28a8761119223e4100815d02b2156433189110b2a258c32241bf837e1fca0fdc26d13dd06fe22f88010c2a0a6c14e8515037d00460fd87f30866200424e85150d0611a400844e184ae138434284d10eda1f2433f85268d0b07ec3f9843310021d6c00844e189c207ec33fc7f30aff185414d829d0afe2002325c159040115fe4a985590ed21ca44fd41fb83f61fca2aec1e904da25520fdc4330aba200402a823d03d2254c3b088f903f608022aec29b093a127c400855980aa08f40f489530a2a1d8446488f90402056450a44e189c215363f988010a4f185414d829d0a2a05dc0dfca210ed21ca40df44e18fe613842198801002308fc354801082ef08fc2ea81771015145611f867e89c312643fa84e10462183c24e849f091e283c40044e1852621243c844df84e217f40cf825e88d30a7414d887a871707bc516403b80761eb2169c61505360a742ff85fb09b627ec138835f111106862a0859c8077201401d82310bb6288c01d407f88ba27a201dc7f9007601fc0d082e10716175442282e105820b4c1e384690f320c9426cc6150f062384012446985c211a43b888c51206246c416446985c20f1c01241a18342194c3be898d064f11343fb410d8cbe1b6408641a185a60c9c14d829d03d209bc4d6856703fe05640d0844d092a26343b8877b0da623143948469131a1dec3948771118a135e4fd84dd092f199c0718a0883430a643e68a6b143606843cc4327864e113452d898c88d3014402583a3892a27ec26d887b0c8218fc1aa83c308710c9e42287630c96193453342d383d209bc16982e1103a11744c687710d86231412f86130c2a23cc0e1849f14a90b862268495131a247430a42d385a61fca15dc0190ddd07863b1898c807700ec402410d821a21ec17f813107d6145415d82e082630e8417f8326821b045424b887a807700ec3fc40a388d2191c38d403b8aba01fc05181e904de1fcc0868231046608fc11e81310c2a1e143c186b10e121b14130825f11c210cc0f4826f131a27d42fe8461033e20042ee803b03c104c624c813103c21772098c7d502621e8a086c2c10219009601282c183d2)))) (q (q (ReplayFast.packedGroup 6 0x12ae22985fe87830edc22983cc82b7056c1e042ff89560bfc1f5457785aa190a2b3c3b712a2128c32a4523881e0ff228ac19b0a27169c0e885308a1f165433345038baa25bc1f744d7876e135a24dc49b145d09e632386cd04f1135e02a825888e30a744f8446991c211a42fd446b8b3e2402234c8c90e22144c1e5444f8b4a14c221ec5030a0a18ea1eac50f014d0f1634e8770874f0ed4382888d0c790df620283de86cb01ac108435d84d208521aac285050e00821a4c6c10b9d0d1e1db83d486430ed402a8701079d0bee163832085bf047409e42c38a0a0b060f586a6857b09d42ba85fc853314140f5871084db091c114425984de114c0ff88cd079907b608f809683c30efc17e83ee834f012c0f681fe82ef0f7c1f080ff11d500fe176803e826717c4422403d8266200411f803d05360a74519845303c104ce01e8051034e09640bb84190265096640087f3083a09643c8425b8b3e14c212cc23d04de28843b088e111f217f40efc8a10ad605ba0d3c03d00a2288c40087f30a8e1fec18482f114ca111c23f898d121a1ddc29186b102f3055c45041338dbe04cc40a417783be209a052c3ff072e244a01ec051007a200c0f4817704d202944528429081e10943c887f50fe2015401d83b50d6a19441e782cf05b2265c3fd417783d202944528429081e10943c887f50fe208f402a83b502ee1fec0ae84d682ef18dc2c0860909d612040b8c5c9035e1472052c8a508361fca01ec051007a0294401825910010566179851a814b200c05288008267152442d40a5814a14540bb823f03d228843b0875f118a04cc223847114161fdc1db81a70bca1c440b887fe8267151c31a86090b021fea052c6350fe6107423e85e70f2218242c0823f03d228843b088f90ebe231436780a50a8e07f4410883f02660564202861102f220c2052c25b014a151c099c821107e10142518830814b08fc510876111f215743af88c50d9e1c3c28a86110a8e208441f8405026620c201ec051007a2004052880304b3151c3fd858103d208fc1348258814b02942a388030ff607a411f858104b3096447c81fd02df055c28e40a59006151c0b787fb014a09663b08a20814b18d42c08609088e179412d826b04da1c3c12c83b7094e10fc05287fe84b311c43fb416f944218d412d826b04da1d843af870f118a18440b7844708e21fdc0d0c3b7087505be30485e70bca160441f8859076e16541a38a24807b00f44004081808201ba01ec051007a1fcc247854702de152c2a088170102219425189a5107105be31a847d09e60ec4184403d80a200f43f9823f00a205bc401863508fa181c32683df0f0a03ec308858f0b8216fc0d883af004105be2a381a1100611f40b741a19442027c11f854703d21d8447c81ff00920c1c42e801314720ec445b4179877a0fb41f582c3070e11a201ec355007905be31a86090b02220c1ef80690f39029619f8a24807b2884134803d0fe61e14308871304b609ac136823f03d21d8447c80a502de11a45128675068e0f141e1805b0c9618fa0b7c23f0b2a0e0c21e844702de057417d416f900618d43048581148d02963b088f9053209a43f987850c2208fc0f4816f0d0606842a38685014a05e43eb41a185360a74324874f034218420b7c6110b2a0d74401403d94421e14308873f0e26096412d826b04da0a6c14e81e90ec21d7c3b488f90d9e1a1c01e8133057a11a451286490e9e0d1c2e583c5078618fc0ac866502de167419f856506c610f215ec7850c221c4c12d8299053a16541c18441087a0f141e18447057a01241ef8a0d10510af6136823f03d2135410081590c7e19f2099c3bd07d6110421d838706b2289201ec61104d609b414d829d09aa159c33f82bd08d2289432486610dae1bac38a87190dee1a0434b846b02661a4c308826b047e0a6414e81e909aa00f2052c6350c12179c2c0883e8103211c42e82c1102d00f63b088f9040205743b486870ece02ac05283a70102000c01e82df0e220d242a8855b06c90d262bb834906c90af633f86930b2a19b41c1837d0b2a16643b0823f05320a740f484d50a96113c15e87108cdb0d74414444f89aa1a0c22742bd8ec223e40f4820102ba05643b3826b04da0af4001866d0cde1b6c38e86630e8a0b7c34c42bd8ec223e40f4820102ba05643b4868704da19f415e867a889f1d8447c81e9040205743b486870ece09ac13683dd059e19ec01e80a502661a5438a8719089e1a6623586988cf71d8447c81e9040205743b486870ece09ac136867b08d619f438c844f0d3315dc1b2467d8cfa1a5434d467b8e2e1c7c33d86990d37020409980a48acf09ac136823f05360a740f484d50ace11a4330869702661a6c02486850cfd1a6e3b486870ebe1b3c3b088f9040202940ac82c28acf1d7c36786110b2a0df41c183870a960fc41f58075077e159c33fc8290bce20722b3c76111f21d9c11f84d50ace19fc100869380921a161ef868388fa11b4423467f82b20574321863b0e8a197c36a857705be0d922b3c76111f2111c23587170c76056417dc2fb0401143e344870c857b0af4287454d8ee21b4c21c44d98ca21bc226bc2d911a1116e46683ce87771a5409943a3884a17621bcc58b11cd0d762f285e710850c9620c830788fa0f7a002c0050d350b863fe89a50fe90b062368a6484e7) (ReplayFast.packedGroup 6 0x247e48f861288eb11d41f1443187ba0f8c03584309563059c5384aaf836a0a42549c75b1009213e31b8a92904b20944274aad94ea2012555c8010c4f201431387f8955316643c84aa7876a253a11dc23b0f890e3e1c7839b0b892a960ca815495471fec2b687fe904b1174412482b90560262266c02d09992a860bf82288e331c64530820e81a7034c1fe47c38f8620e254fc5ff153b29dc3ed4a9b811200ba54cc7f5076a1fca54bc41d0dad2a561cb831c808b0114006482b824e047c22246578cae20aa549c4b5088a045c27c4a9180d22852547ca1504a5098641987050f3d064e13182610382064a546c7c7129e1f424d7c1ef135d1f0e417845d10351b8e37187c2951701040064a8984a61cb2543c0d1001926d640289678fea259c3fc47ab936a1eaa0e9c803039b1fec4d487fe8377074c0e681ba950b200c541c8010c521fe2540c829076a20e207ec0fd01fe085253fc7e100f21e3a53ec245042529ee092812114f3011c0064a7784de1eb253ac80314e718943fc4a7184f60852537c9b3081201041ff40d381a61112536c061008d1b8e52987e10e0a1e3a33dc5070dc619ea535c7ff0cf61ff2534c02d055d1eee3dd87b894cf0b1c18d487590ea2002532c5ed1009298600e801f051d29761f9831a94b704a40908444922b07a448a4a59904a141c4114a538fc20ed43ef482194a62082496c3671259295e42c859110ad295643988390932214a4b9c97310b2141c42b485590762154332882a94a711744254a518bf61fcc22e87f8949b0cbc519c36b05e924de23c89b28d430a5414b887a86cf1a8440042e385c60ccc1b382cc920f0ec449b47e38832246a3b7c091080516c605d87e2898f187c2d8822f146628b2262c4c7098a187430d802f02fe08bc48383f90edd2836046841107f923f620388fc80df0f843a1806e862700bc1898a0c84b301543ed8259100516c604a85b0920f294448385b1149a0032528c2ad0cf9293e00a80b0949b0c5c29b4a478b4a28f62d3802e9473220c30441b38b8e16fc0d981e49467131c04a852d080528be48685c2945b05fc0e28402945716ac2d4802e944b008417983dc93832704038801b02d5288e47089dc944314c40bf878a943b0e3418d4a1b83ca271a50ac41d12620f7a507c165042516c62d785b1005d28363f5840294170ed44d7450f8b2e143a504c067042110fe229843e940b26cc36380fb06e200824fcc40907f50b7e27e82df09e527ce20f89aa873314c41cc8534832f065c017428383ce1d52140c283050200824c2c20f130a08524f8c5470a82215a4f7c54710b927a60d28278933f15ec2b4447588f211d40104993836e08524c3c8bf0cdd25be0da896381fe0a3a4aac45d13511c76312871c906308b429a88310a61254e0208096926311ec23f8020925b1a8c437491b85e2299428d851f0e860dcc0db802092230e4c165834a920f024c11740d3823e034a2ddc4f70b7613d21cec31907560e72482c0f5027923fe22985fa91fb0c341fd47bb8b221eea479c1e30b8923be048800c91cf020c00648d183520792466c17f0a6122ee38887830c2d22de4c389a8911b231436986150c2210e40e383830e991eae3d581ef0f510f161e285fa90ff049415740d3808a034a03fc07f103e114c41e487981160ff2418c125112d20760ec802e902b02541fe403d83ee00f212cc3b704b100460fb8010891703bc010448989120074245425983d20962008c60b0021135e0f484d69017240447f41598b0605621bfc2bf06fd1e562028306804b067c012419982a206620f6c04503d91e2e49a802e8f0f1a24381477d892a113426d476d919225b23b5c08d048a08b23b3c6250bf51d3e13785fc8e8f01ac1f1474580d6085239fc1e704391ce60f389f88e3f0024037471d88ba17ea38dc4230bbd11a624c83b508ba11a41f54719829e05aa38bc499112625d43c047158c2a044e08983ec88d3267c383446788ce17fa16bc46505ae0f2a16ec46905b91c0637483ca87130e2452746fb8d9e231447746f582ca0852377c7850f061bf447086d907951ba6167892c8dcf241c1e046e5842601044e045538872154c30846db877a1b8c33740b5816e02d4020809c8db30b3c49685fa8daf01ac1ef42fb866e0bec19c464b845a192c11543878426083c07d83868dab083c13dc27b04fa0082366c213041e147428f80fb06e20e1e0dc8020860b1264313861107d60e1c18246c98496004a363c40907b91b0e1b980ff00410f0e1e18a4c873b169425b839c8cc31c3c21c81a10c2a0e0c087803501ba071c330866b10f61a443218a13018207d438846b3888210e408780e114091aae1f1851904290e861d8841909e50cf620283fa81cb0cf426d84dd0742039444446a9934a22e409380968d47200c350c62310091a6e298852f061605f4006469980321d242bc414b8296086410d817300f21e7a0a5c83302961f8234bc37105ed1a5625186108d270da41a5419983560662342c16b04290fbe24c84da870b0fbc1c283ec8d070c04340c3bd09220faa33fc077094a233a33ec095045d19d61de86748cf71644309467589460fb2337c4a30c2919b61de849107d9199622e896c821718ac2ed41098212042c30a4655827a13ea325c1d7030519264ba83ee8b970b44443459d82da087a2ccc079119d)) (q (ReplayFast.packedGroup 6 0x29444f4b458056049c5a1c91313f12d064a9809707be002424282f6952b227c54a83fe967f059c0104b3d8c62073c4c08b3b835e079259cc00b166f053c1cc407f80fe211c429844910512cd621e850b0af107ae14c81eb0af22cce286871096630e4c1a6433386160b9c19949d180420de44e84b2f876e0ed441642e386160b8a595c9390b85073e596851b005a073c59585be965b146c1c885c916570cbc47d4b2987fa022c017491d8eba247454f4b278c6a0e82592c7c50f2208e4591c7c50ff61e440f783489643059c28e46f78eaa1bda58fc56f0ae2197a121c2430f210866492821886931fd43ff88930a020d2258ec5850b852c6e0a9818095832b043ff41ab8356066a586c08916192c6622e8a9e9583141c3ed8ac10f592c5e280895e962b2b043af4b1394061752588c17f1255264e29c87fc91331b0c4c9473b8e762262166c86b0a0221720e4c30b059906660e48198961f23ec2e14b0d848a08aa585c015015d2c260b1851c960f1dd42ea4b0386160cc257ec4230496177a56ec31b07292b5e44d8a3502d2007c17a49c193821cb2378c6f10fe504fe561813e955316bc553c3150a5d29264a2802e939f0e5c1cd852e9273073c0e585309157139c27485d88fb320ec3e087d90e721e9a44bc4eb0bb1215e00e88aa8ef30e5444588970a610e5629a881d0a5d0e4e1ca83930a5d12ce26084b3095e17d43bc46f18fea2aa43e244b3898217442fa86f10965203e49c880f0a86215a4bfc615123a17f24bec1b10b9125c603c87908e830ed434e86ad15a11cde0058a348a77079c3d644c18bda1302295c7bf0fae079c3df87d70f4a08d44bf44c18bea1de4247853b0bce13042f887fd155a1d041188af308262bf403983ff05f220143ae87850e6e1ffc29581730f891bae4bd875c89831bac29d85f50ef2130c260824710960fd42ef46eb8bea10cc2f385f10dd524be2e485bf039e0792426c543109924a64e787fa92431fcc22e88028a53092c294484b914e222c34f46a792fa184a26cc4d90c7915de37e86a7079607cc0f885768eb32ab430846ed854e023c34f408380ba020c02346d58b0627422f0c01b02ce227222fc27b0daa08440b38067004104be22f812f09b914ee2e885f50a7512ce3ed87ad0ef212cc258863712422b7417dc637084a0ec42f086c905f51b960f786ec8db3117446488e10db2199229dc8010ffa1f6c29d892f09fe1de42f684cd13861eb42f387f30ff61b94123897104d91b9627f87fb155a1fe449488028a771ff43ed892f0fe61de42f685e7099a270c3d687590d3e09b412386e50fe214ec425897195f2060a372c5df08561b940a781828eb3123c3fa83b5155a20143ac878515ae1a9a497c8010de31bc43fe850714911bc63fe87db0bce2c0c58384b1096a123c3f987f5125e0ed40f486f10de62a9c31083a30fe124be1da81e903ee200c378869d0de61dc45538ac7005e15ac3f88637076224ba425c85d10be25c442545c78b8e0db61b685c0960f1f6c58385ed0bce2ab2583c5ed03ee0142582c42b13552c0e3bc880085a718941694661876e198232ec5970cb9259e53a8966887f0edc21f4a058d86281232ec6250cb911a63128468807b182c01e477d8c4a1df22cdc17f0b3528160dc8a04960312e45064aff82fe071252ec1f710e91a4e1cb8a5c85930b2434946c383721b0a570c0350325281e02a820484c309843e847798bce1de24dacae1109926062e4839107651de64da88c7136a1de450385d70be218ac1fe80730c422604123823115fb1f6c402875b0f8a29ac57dc97b0715281e4da85d908262bd24c0c5f1086617b4375c803155a1bac3f947798ffa26d43a0c98115e51bae3fe87f9100a117454f87790ee21dec3a088c50e5227ec32287ff093e141c2c887ad0fb623143098ac105360ee443d86eb140e06444ab4af982ca1b3257bc62500212b7647688050eb61ff43f987f50f8a1e4456e87f0924310a4490410d885204324dac9b515de2bd63fe8af38a861fc2578c5850a352bbe31b83a2936b200c4da87fc95db1d543c14ae382ca226a4dacae30bda1fcc3fc845d155a17c43fa8805076a1bbc4da492988ba1fd43e28805076a1bbc4944aeb84962762574c2f9073e0cc2573c2350f212b9631b85da95c71ff429e87fa959f01c4108821314c22b3a4dacaad136901c602180ef00e1225644a8210939f1fc44e7879092e31fc44b887fa95c314f44254adf89b20f2a56ec301076a05cc55f4adb95161cb256cc1af0362085256bc1ef0f890c8611e8320957f256c03c8239157e1c3256ac14f001925c63f987f508ba25c24dac7ff0b2226d24b8c49912e120d641d859110691eee3dd87c094af295c42f4ad391321fea568c7f30f5a25fc3c84a69805629a2567c1b501e20082157c1bb055d2b3611f8730904b20944354acb805600b42d482af0c3d2b260e68821104a1fcc4aa87f8958f29dc2fe4475803611d2562c087001917362e683cc92b308dc4ac4ac381ea03dc10846d788421b5a560c1e90d392afe360821e8def1aec10c457586021e020e1c57503850e9615e865a825b006432086f710f60e940964abd86c217ea233c27708cd2aee23085730bf5045e08b80ed02792ae623683a0956f27343ed4085810a003223ac06d08e92ad613781e904bd2ace15382a5005d) (q (ReplayFast.packedGroup 6 0x27fc0fb809f085e200c3e288050fea1fdc37882f58e121e1438942cd89e2005c54c82cd15d60bd44b082310ff21e4410f87db0f8a20143fa8b2303de269c17c871685eb13c454c82cd15d60bd4217c4f10ff10bd6556821f0fea201424c813f12050b36278801705ea092c48c89610c4220143fa87f9043e126448187850f061c2447083eb05f2269c3e28ac9059a1b943f642f589e2005c21788b5169a1fd4556821f0d260be44d3893b0932240c3c2870905ea1b8a349c7f3155a087c4028499120622bc270465789461382291c6570bda0d2a278c6370bb21094244c01707ef1fec1ecc5490fe1054e18d8a1d005a054a1a5c3f7165e206a17acb25043f2a4c3ed420b93fa29fc10f41ed8eae21ca0eac0710c2d050641f88470ada210a068c81705b22172038c4a30fe9005e00b800b02ca1474068852f0b6a176403884250836226a038c0d10a5e168c00b8af9048e002c0b2851d0b6a07542ec85810af6163c2c18b31113a15ac12580fd0a3e2ab43fc8141155a20140f680710416123c2228a00841704fc3ac41ed94e21fcc55b878311c21c7440141d591ba236c44d414187b2201410a8a71156e09a40a040d185f2075431b80d083ab005c0b2851f128a002c2ec832b1136237450e831b02a716940d940d1802e059428e85810ad62be412582470462227407e89450016188431585d70b6a14c40b6815301a2202c03689b281a303f4068806d07bd05063c188e10bfa200a068c89b0f1620143fc80d10bea031c4ff827d0526185409fc7850e121bc2068c7f301a22a4c09f89fd0f8904fe35d86bd11c21e1438e8a550eb9005e00b800903aa18dc1a5813f121e091c0a0852f0a621a6c18b82c7062a05fc21780150a3600bc09a890c8283075431b80170b6a2d3a09fc017127e0c5c00b893f058e075428d85b50a620604014816d121a15ac28f86310c560be41a58637027e177c118824b040e082c0a082f50bea122440281ed1005122658781d483db1fcc38e87c503da1dda17ac489100a040405c82f4827f075431b801707e20d2c21780090a3624342da80670a620604014809d027d0fde59789d287e30c2c49f434b83aa005c2f0815905d6008428d874300da175c16dc3e30d8608420eac01711da176448c8941127e0be4163830b062a146c2c0890d03aa106c23a88fb038a06cc2c785a3155a20144ff86110f0a1c243fa83eb07e20ef43a541d5802e23b449f85db058e147c28d890d0b02081c1ab831505960c2c17c85d9128224642f0842f05b614c42d185a70b6e00bc1a5880503aa1fda1a5c473109d07562c784330bee031c0ea82930fea128c1de88b085b7005c476893f061624642ec8941085e176c163851f0a3624342c0820704160be40b681810a5a075c0e288ab09d613c430f810101720b6c2fa880505eb1fd43fb84a3077a0fac383870f08760bbe40184530fe50b6e3fa87c50f221f6c3f98a93076a2afa0f6c6bd0e1202443c787e114a6256a048ca9313f9005e00b809111da176449f82db083e1094195899703d90b6e50e831b038a060422741ed801a0244476893f05f2176c11885d91232005c2f0842f0daa0084195830f065a147c28d82070ad607140178181036624ac2c782f500e604944ed88050f8a259c3c286bd071603443f241c5927224f209fc24b15d604fc58540d18fc21f7c23487ec812318dc3158631002e00342f08091005600a406880c505ea01cc092808f030214c429a858f0b3e16d418d819b0a36242413e832b0fe62d342ef82310f8a20144b387850d7a1c241c58a110fc103460488029005618ac3188017001a178448680210a360bbc1b4831b134e14d40c086ed01a217da048c0170bc2026c0788091121a008428d82ef14ce271c0a1c02d03c903c6298844f1479026e29785a5072902460068061003a18ac31880170a5a0244123824b0302026c0168513008e032c066834b133e17da048c52d00c2007431586310bc2177c108827b01e2258c023809115d61e2c04d81d71541024618d8693005a0e4c22281e50bee15ec4e34017801a1abc0a18091072a00bc3bc881d062224e428981c50ad61604486857b00c2231c2e3862b002e175c1fb821101e2011a00bc8c700c22bfc29485df04620b6c03981ed04fa17dc49b87c5100a200c3fc87db0fe60e2c00b871c84fb09f413342db808e0ff406684ce838b170c2e0863711f5024635785e1005202440f2876f05b60bd448088fb145d050e00685310a6a163c2d185a7038a024445382db05ea243428d8143059e2d4217ac0c514d90b6e25d85228287146c18886af0a52178447d892f0c62050c16d85de8287024420485d707e60bd400e81430256033c5674b5181220a4c15882b3025204842f485f507fa011c2078aad00fe012440286130f0a1bf41e987f28edf0244296818116a61dba5a7c51b0b4e16942f082c705ce0ba40178535002a00840c0890f048e2b0c5a88b4f128602545a9c1290d3d2d460448b50826b022409a8b5180ce02ba5a7c99105ce10ba068c08f01a21a7c0238a5b00c20dbc0104b4d8bb22c3e31b87f885b7147435781650416003416d8395005e0c442d38939161d0b6e04882db07f92d2e25c84f28e271ddc38984d1089a0ef421d84390bf617fc1ad80df13d12d262268b478bea1fda5a0c3ff07f6049c5a040a58812) (ReplayFast.packedGroup 6 0x15c413a85fc859701a409d80b084f30efc285871084cb0f841b789b28283171c0a081b2845b0c5c1fe80878116021c524800c8417071449c85a706d907b61fc8127072907ae4e78395024e0ffa0e9c6610c21020e0208083048e0b320dfc2651202022c52340f989e613ec02cc0f9027900de1a085930abd006647088c9076e12ac2fd83cb034a039c1b0865b0c8e006433c86dd0e92074c01b805903f206fc59a8710806f000c01b82dc83a723241db83cb06c21c3c16c82d10af206fc02c8037006a1c442aa843e837f23241e58361146e07ac31d412193660f84179848c81a713c43fc80d30242123c4028041048e13c431589ab0b46187c49985ef14d21de401481b3065a171c0a0c3b3003e0792090c0d3100a005c0418121028217ac0e641418c5617b43bb86fd0fea236c46e89bb0ff50486090804104961e42090c0d30082091c0418017100a1f142f6862b0b4601e409087f70cda136c383839f11c216fc2b589dc82431c9447087270e1217e43c0899505f217ec4d381ed0bda0502069c5f90082091c00b860b03a61224217812101a61fea090c525091e126417040d38082091c3e2860b0082091c069842f0bf2074c244841f0d92092c1188083037e26a411687850d7a1ffc2cf853102da048410f820a84db006c246422d82421d720dfc7770ef61c2439487910fea0fbc4f1878081a7010412385f90c16074c24486c9049613c44c189a5062222e435483a9024e110c537404189e2042c02087f901a606fc40240d392c2034c401412f831e097a069c22d0be2020c2ed862101a6005c2ef84130fe607343bb87350dfa1fec3f887ff05b22534280856d025d08b608584f100821fe411687f4825f012428b81570425010606987f309e21fe40858805010625842ed8621100607dc02086f911921bf446287250eee02b64d084db0ece17fc1af81a505a609e2020c0410fea005c04185df12c2176c31080d31006104c09783d3015a01243c188e10bfe09a4108412f937a1fea056c5290bb618841e583d3076e012430a8293168e1d7434f826d0e6625244e0404192c2200c085880509e2020c2ed862101a601043fc809f015a1ddc3b8877b0dfa231439489fb0da2240c0e387f30936137424b896a815b005c04185db0c42034c0208aeb039a269c17c87f10ff61fcc27082d901431db4383404189e21fe400b84f10106042c4b085db0c42034c056880303ee1e443fd87c5100a1fcc02084dd025e02843bb87850ece17fc169857313d1010639188c50e4a23842ff890304d20a4c107826d0d3e053c02040ad842e0f9c0fb87f9100a1bc405687f70e1217d43c2875c845b126440241218be61ffa069c0170e560fda056c3bd10061e443e282f50e09020e2788017088e034c487824702162584041871b08121cbc05681210be208b419d82cb0b1e20142048326859714c4297817d05960032193c9670f0619a43ff8ad3100508b64158a5b0d3d0486069824712c213c43fb87f9089a200a068c82f1072113441640ad81a6091c00b80830e5e243c204871b0132212c11685a502fa2a9c006408381a6091c4b0810b09e2005c193807f0bea091c48780d1015a08b434f808302fe048415a40d195d6243c20b824704262ce43964083921e105c3e18aeb00fe17d44768621048e111c116869f02fe05f414989c3056a1cb42228083009217c419d800d059614bc2c7836b10a620a44398a8101a2240c3bf83ce86d72094410873b15910c9e27880d3048e258403f85f50216243c00b836b064e0fd4261859b04590dae278844701a6091c4b0807f0bea2b3c00b84450be20e4c1b5822d02fa27040048b31003e1c621b5c247002e0104524817d024a09b2020c72d00822702193c247099a270c136869f02fa2b6c004875282932d2440140d3888e13c41ec858701a6200c3fc85ed064d034e22383d90b0e200c217844d0fee111c1ec8693085e113406981490bbe1b2412585d909e2161c2fa836b05f2087c55688050fea240c24c87850e121a143e2436b8a5e16e419b41498fee0f7c1ee814900ca199400641498bbe092c118858709e2005c0058945073205b455683dd0d2e0bdc00f836b03ca170c2c785f5043e299455b87850d7a082c3e240d3888e0f64349842f089a177c1258017128226cc363806500da003435481490d5e29243fb85f50986034a349c4f1088e0f642c38aad10061fe4402844d0812108c3c887c50fea1fdc11c8079093217d43ae8afb0fb51a163c087908ccb0b1c49f4607864e200a2c3c01712c222d4318841f0b0e0a14104860706aa24bc1b583e28b0f18c430485891106161c03683e30d0a002c17b43d989e210bc1ec81d30bce1fcc22487f687b317b42f1807e859b0b340e988b50826005c2f485e70ff61f143f987f70fb61fc41db81ef05b20f6456f89a70aef14043ff41d3859a13c4556842f03a6200c40284f100fe005c3fd87c50fe61fdc24a83b707b2269c3ff850112aa22dc2cb87770ee216542bb88c5054219aa1ecc31107b1074e2788aad002e0b3429485f50cca17c4349877703a51a4e3ed86bd0f221fec3e28239012205b445183d88ccb248421742cd89e21fe434982cd0bea005c2f484f1155a27fc0fb88030f221fec3e288050fe61fd43fb8aeb0fe20b6433286f90dfa23143894693859a17d42f484f1155a))))) (q (q (q (ReplayFast.packedGroup 6 0x15bc2b8804700b21fd401987c50baa1d843af87691192231435c872907961fcc0ac813d0ff210140ce848f094e12a41fe80730402184c14f887b0c82036413b80210bc21eb2100c58f0c1e1674298419d8ebe23143b0870f0aa504f624a82a101cb0c9c0724047808e1f6c2fa87f700b20c241db87f30fea0ce40ce87fd05c222e44e781ec808f01643fa813d100a17b43fb83b70fe6011c3f8833902f207ce3fe819d8a720f620bcc5a31201011e09e88050bd61ffc2f188030bda1fdc02c87f5006608ec3e2804705260a5c14a853f0ffa168c0a687f9089a17543b0876911c21ca44ee8233118215c42b780e50c82124c350414d8c5e12e430f4047828a011c1af4145806608ec4424047827a20142d1823b008e1f1209ec0590fea00cc11d87c50c161d6c03e875f118a1ae44e684d101220e2c2c7848f02da01cc1fe813d0fe214c41af413d867224043fb85f114d501f6019823b0ba90166019823b0f8a01643fb85ed0bea20143ed807d117a231435c84d107d20e2a03ec7c500b21fdc2fa87db03de17b410f85f10ffe2014019823b0cf61ff42ea875f118a1ae44e6858f0431016602c803304761f141de807d100a17bc2f587db0ffe07bc3888a430eaa14343fe85a30a5e0be42ea85030ebe01ec35c86cf0c7e08641f584a10d4101f61de80590e1e00cc11d87c5094601f412b85f30ffe04f43c2866f13921a5432283270b1e165433581450e22290c286852f0c860be403d8502828b07c40f9864306861aca09ec0330476193203ec4a3006608ec45f875c80b300cc11d86b6806708ec3e280590f5a079c01988050d4617a42f285e70fb6087c3ff87f700fa1fec280813d0fea0ef425187110d761e0c048861702da163c2c887fd0a6e0be44d7413d80661a8c2f287ff00fa1fec28085e70fee189c09e80590f5a1f140f386210476051447c8711076e1fcc23e8795009201a40ff88830299051609e80330c4e104435185e50ffe01f43fd85e9043e1f6c402823b0f8a1aec3c1838b00e60ff424786170b221ff40df85450fe101f601986a30bca1ffc31385e9043e1f6c402813d00b21eb43e281e70c4208ec0a287f5082205e435d807d11ae0e2a0bcc8f9119216042f387f70a3a146c0ab82cf03fa080413480490c121e5422381110fe505162c085e70fee17943ff88050f8a079c1de84a300fa23e43878a430e22143428e815703fa09a41358609088e10e421d833f0b6101f640287c50d761e0c048861702da163c2c8819c806704f402c87ad0f8a188411d85d10bda178c2f785eb0fee200c54287db0ffe29dc0a28033097e12f430d83bf00fa05d62a387fa80fb00bc2978a49038a28d41d88a66806717b43fb87c50476188402c87ad027a178c40185d1150a17bc3ed85eb0ffe29dc0a287f5077a2b2c1b8861f052600cc3fe807d0a021fec298852f0ef205b409c89fd120e1aec53388f902f2147a03ec5ef0fb6079c38886bb008f24944fe40338c421f1402c87ad03ce04f42e885e3150a17ac3ff823b0bda1fdc40185ef0fb629dc0a287f515960dc430f829306920ef4283875515821bdc2e786bb0e0e1ab40b686cb12b222840ff891504be00cc03e8157009202e40c58155008e003415c830302e90dc62d185ab0ffa00bc09c89070a7e1fc21a4c5d10bc618842f78acb0bda1fdc3e2823b00b21eb409e8803150a1f6c2f587ff14ee05143fa83bd03ce01cc1a485a30b561ff4017875502721c1c48389990fe10d2603985ed0fee1f1411d862100b21eb409e85e31006174454285ef0fb617ac3ff8a77028a1fd41de81e70c3e0a4c43f895903ae1aec3aa819d8a621ff20a2c1e7082212e41fe8073011628ac30f829312b21aec47088f90d8a290c450891504be02fc05d8145033a190c2d88b1f08ae180a09ec0590f5a188411d85d10f2204f42f685e30bde1fdc4018a850fb60d2426b87f306e212e446a840515960fec1f7806f863a244c004806e87df17bc2d185310c3e075c43f43718f220d243f8813d0bda1fdc02c87ad0f8a079c11d87f500f20ef429f87fd0b4614c4297816d05f2192410e4349827a17bc3ed85d10bc62a1440185ed0fee17ac3c880590f5a188411d87c509ae1fcc20c837106920f6648d87fa86e30ec41ec413d8f8a01643d68791100a1a8c31385e9043e179c3fb813d0fea0dc418443bf8a821ff21b8c3b1081a150400986710ff904f603c813d0e710166310823b0f8a17441b887910612094c1df88050c4e1a8c2f385e90fee1f6c10f81ef00b21fd40f1c079112604f64ba867480b30ec4206813d00b212ec465811907f9016601784b700b104f6014813d09fa120430281e30b9104f6561813c80b3232c02c84f287b312e41ec8b4b09f600a402c43498bda1fdc3fa83bd03de1ffc280834912be0a4c247861f0b46264a1ecc3b10bde103425c8acb07fa13ec08c802e86931fd41de834887a7053c0c0437186e20efe18486210ba2178c54283b10a821ff41cfc5a3038a06ca1b8c6210c4e1a8c184854706e217843fd43718762109c240892f09fa04ec441436d80d60dae20e830686bf14fc3fe4341900a0cee2f687f686730ef41db87f5080e1fca193c611038e185217ac72b05e222cc364833909da112a16ec2ad005d05760fb87fb0fe605743a042d98c66225a169c37107b90b3601682b684eb) (ReplayFast.packedGroup 6 0x86a0bdc38b0b1a00b4014817b15ba0e541638a348b1b28c41c54587919a047a2bcc8130f42266c3e9429788a62324470875503ea0a5c13885710c05129625287fd0c5a168c08f861f09ce0712252c42515e50f1622683bd052a156c1e243ed877a129403b83ec8aef114c00c4573896e23f22b6c4bb10290d96122836486df00741d7836f05bd159e202806f07f5157e2fa87da8aab108c2ec4553849a176a29bc2270a6d153625b84bb005d151e2d289348a7f188c39e4539819e099a295c4b3010617d402887da8a2f033c54385f683e307c45994087862e0c640434503948e170a279c4ad0e29047e1ce861e8013002408f83128013011408f800889d7138c1ee832914cd133641882288993104443b4041848e0102261c14f02d112fe03a804d09530f3c3c380a6894f02941f0449f8922262c34144938c56236a232c5d50ec223842328abd0925105624f810909b9006646480190781100603483790a360bcc175840100410c1e203891a825f07bc321863f0cd61a840974219860e11f40348a5f06f20864200cb0900bd0fc604780c514f10f9e20e83df14be017a130c3e704c10bee00583f081af174401e4091842e024201bc507006d035627882fa80cb11f4593400d80ca0032065c0cb00190316062800c819f033c00640938126003202fc05f0019017602e800c8087010c006403180620032004c00901a9001e00380d68627001c06a4097800e025a04ec00701390aa6156888a841f0bbc3fb418381ce02343b582ad05560aa4189888b0fd61004516818302ca283c2f1820f00ce2434530865888030c3420a8400894314ac414449b88a6159a058c069084602c2130c261151a0fb44a780790f25125e3c882390f890336066800c80c32be4030821089270ed449385d485cf0b9c581448980d629f219cc44d0671120605e8888825304a43bc444f948e14ca1c8c3910f890ea61d483368887110c480444b862e14ba20bc0fb036a0834144441383ae061211ec791047a1eb21fcc7f30c7a1e4212cc7f30f221eb412c87f687232b9c3d6434b90061fcc3fc8aad16310cbe1fd83ff1682049c4a983e085b325cc38840998c62176404c841f05b105763fa83bd0fed026631885d90bb617942f485e70bc602640ae84290496105c215824913fe1fec1a587f3065e087c3d587f5101e15dc45d89e1141505760ae82d98fe202642a487fa82bb18c42ec85db046217942f485e70bc60264209834b02ba091c16c415d8c62176420985db0bca17a404c82310ff615dc3d687f50fb607a40ae432f8bc624ea16cc21f16461f6a0feca1f0f6d023e047800c83b71fcc1db87f683b320cc2518840813318c42ec80990b0218c40e740998132160428e81af0a3618c420d83f902d224bc0058a4c8133160431885e50b92170416c80290b4e076c0ec85e70a36147416781570bd20fe42ed85d904622cb4463841b085213ac1a58a4d0c1200241348099045e1eac3d681fd0d5a1ad434e865114b20f3c02a879085b3160431883910b8217242f2851b0bc60fe42ec85b3065e2cb427582d8839707640e585c0839f2cb40e7851c8887104c18884c9073608b221fc47d12c910be0058ae285b318c42ec85810a3a17a430489c505b22cf20e7c1cf16750fe62c086310bb217841f78b2d039e07921fac1e50b850fae03383ea87df18d4240892f0c120ebc1aa43eb848a0842030c06100190fa62c68b2087b3251c49743d5865228ca1d1c3d307150b662c0851d028a18c41d188c709e22584126838b02fa05a40da81af0c120b642e4439d897a0e721e8c62d0bb10e9e59f820e873b12fc01742c9883622920ccc5bf0b820eac16481990ad10e2e22785350732299c39b43718016001c56a851c859b00ac166435180d203fc1ef43498632273c4fc42b5805600b415a43438fea1eb43e283a70f210ce6312849513110cc6079802080c7018c006430387aa233a170c6e711fd0a5e1db83c107960b5c029804d0b950a56226854d13b90a0e2f889110ad1077618582e50661065e017817b032e16b40ee4277862e0fec25b822d87fe07b41fd4219926228920f9c11909e906de28e851b02ce23aa0bcc06d08fe0f7a0b5c1b702d5051621488a4827b209c229884481cf0914424407d950a178c55540599696235425c847f012a1952023c3dd07be0bb40368020806700cc11d87c5008e01643fb85ed0be217d440287ff0fb6087c0f7867b0ffa0514048816d00fa234c55b407d847600cc45f40598f8a016440185e90fb607bc2f18805043e17943ff8047006601f43fe8aed14d501f63e28059100617a43ed85e3100a00cc11d807d0b1e22fc440407d806608ec2ea87c500b2200c2f487db0bc608ec3af86b901cd016611d87c500fa1ffc2f585f30fb601643f8835f028a167c073c9250121016603e87ff00b21fd42a0846b0ff901f6019823b01ce1d8c03e40e78a9e17e421980590fea111c177844d0ff210141ee854b0fe20bb4172835103e622e44d2839d03d901f601989a90bfe17ec3fd80e7100a0c243e285ef0fb607bc02380590fea05e403e87fd0eaa1d82073c56f0ad6153c2fc8433008e01643fa80330f8a182c2fb8257027a1fc448487f30a360b3c03e8761033a2324247849507a21fe4073827313d20a0c3fe42018d5e08b41fd413d8ad608ec1af851b059e)) (q (ReplayFast.packedGroup 6 0xa4c4348ab5031a02ea09bc07f0c5e00bc0e287790a5e187c27384ea81f302f42758394817b18bc25c814d080a23541d08b4b07f60f7409283ab0ef2244a045c4470c5e16842d185a90b5616dc1ce802f09f204dc48682d8806f01fc2f6800503d207dc0af80370b4602f443180d10eaa17b442285a90b5600bc1ce85a30c5e0edc41388d5080a046404584fb0762159a05ec0370b5216ac01785a302be01fc2f681e901f202f40b78033080a15b2097c41110f103e601b85a302be153c47c826f03d20b640a3851c817b17b40ae403782be01fc2f681e9006e02f407c814d0ffa05743aa40d181a2211207cc07f0c5e17b40f482ab055a187401783ab0fee04bc58080f9080a05be3fe81db0ea904be3fe83990fe902f601b807f0c5e16fc298858707560aa205cc6c505260aac1568ab5122a00bc0c7818d017a0dd44444037817200dc03f84b9029a18bc2f680050bf207dc12b85c10d5e24e4017812514ba23541fe841104b100de0af86c500fe02e40a68293156a06340c889150bda001413781e9006619a436288450faa218c52180bd017e16c4097856f006d02e60af854f000a23e40f480b90eaa061416c816f10c5061603f862f030902e603f862f017206162df85c10a6214bc1d583b112720c6c00581808173182c291815f0a9e01fc31780050d8a23e4470826f0bf207a40fb82570516297445081ff02ae01240d3861f05262ad448a818b017206141d08af4830b111c4988603055e06ec55181250a420bac0c2815514f1069e30585230c5e0e740d383df09c623cc49841a788322bd20b7c7d1046e05ba0afc00511f2057c2f58869159a21620afc00511f209bc28e8157135a17ac11f8868828f055c11f89ac80ff0014541807e81771b1455a8915031e02ec24040d1906e0e64431407f8bda0014470826f0bfe26fc03f8751047e2384282407f8bda1444470800500fe211441e8629046901fe28888e104de01fc22681e080ff001403f88f904de2144068815f0ba626b2068c8e104de0344301845708b217b433481e90cbe17ac3b285010e2210d41e181910ac9034628881de80ff144413c400580fe23840a3800504de078203fc14703d209bc47c807f009207fc118810a80ff07a413788f900fe051c1a58621088e118c2ae89f307c603444998a67071a00b40d940d18bf2051c02681a703d209bc47c807f06961884223846301a20e141f687648abb17e40a3804d034e07a413788f900fe0d2c310844708c603441c287650b460fb2231c409136616342ee43ed834e07a43fb87fd07330ef43aa43858bd6051a1a5c147000a09e6470823583be1d3a03fc34b100a069c00288e104de17e4026807f03c3180c0efc5eb1545001600281a78bda051e1a58804800b077c1a588e104de20142cd80050aba1f34137834b03be2014026883d11f217e40f4807f08c61184204842301a21e6411a81a714c609e42f588428253273c09440058696077c402804d0aba17e42ce807f089a102420f84230f9e20bc3cd880d109a0ef40f4871111f208d4450814702ae09bc0d3807903be107c20485110d8a149428f82eb073205b439f86bf0de60e141f681e1025e00122cec1df04de0d2c40288e10b37180c2b5898d0c4201340e7455d86962014026862b0bb6285c11887f911f222840ab891703d2077c470826f0bf207dc12b86070ffe09643c886030ade10242ae81a70fea09e453141df91f223842ec85df0c4208c40ef874e8697166c164834a8b372bdc3fc40238046030a1a5c60b11c217e40fb825706961fcc47c826f03d218dc2ed81450462252c3c845939192267428d458d84622792282c74f0ad623e40b7c16f114107e60fc85cc81c7038c3a341f58a0a07d434e457995422a6c115455f836a03ec01044e18c2201c43fb44db92da0b3c26d8ae909c10cd617c83348a672ab406944a58be61f6a24cc1e5003e0a0a248c06b02ed121e04c8aac884b177c00b824c875f0ebc23d82de87a325ec44743bb83ce1f721bcc07700ea21f2050c0a109c10d0620f891a866f1b3c33a421385f227b20bbc21302ce05dc1084297892212641a0400180b6000457040d591720c4419b82250b7214ca048c4b3083e024448787c4812312cc3fe85ed042e03543c286bd15fa125c0b980910abd035604c85ed100a12cc14b862114ea236c55c84b101a90a5e2f88644850f144c46885c2843728d428f851b029e16d4298420b8416038e241828501c5082e105837900da0a1c355420b8a36082c03682f307d20082105c3df07c60bcc17883550fe2084430485d70a962002071c48302ce08542418167090e0de41ed85208153082c0a0404d87a2013427885ef0852106c2f685e3047a0962026c40f009a1094053c8090a8620ca026c4a5009a0aac156802f0c5a0eac2d481b2809b17bc2528293081e1094214804d0d76029c3ed81ef092e052a053c7c70a861f42026c40f0bde1f6c305841b0a461094214804d0f921f1c3c687d1014e17ac3e940a78bda1f3414b85e30fad013620785ef0fb61294149860b0836148c212842903de086c40888230f3e1c442f5886104f2143403c85ed108207bc26a800f0472224c35f86870de602a4053867f01c6013431f83ba843717bc3ed84a50526182c207841b0a46109421485eb03de1c4428385790f421c3403c86c10472) (q (ReplayFast.packedGroup 6 0x201424a83b70c4a117437c86fd0da61ddc3b385ff01bf069421d80df08720d6c30a8611064e043c1c1888881cb1fe44028625078e013c07281338a561fda082c08300a1039609988050c4a11741db84950ff61fc444886f911921bf436987250eee10ec26e87670bfe04140d280e482672014312845d0f06238409f81330fed04fe1e385ff096617d40418a9c8267117440286250f0623840e6854f0bfe1d9c0d2870f0f0a1bf41db8495087210ec1ad80df13721a62051c0550aed013e05187f9009e20141e384b30fee1254312813303a60f1c09f41d385861d72099c805078e12cc3fb84950c4a11742158aeb123a1fd409982c281471fe40278805078e12cc3fb84950c4a11740e98511046a14a448e82c3092a0edc312878311c21c3c3e287fd0f5a0eec05142358f8a074c3fc804f055220141e384b30fee125431282af0fb61d7410f87fd03de1e143c886bd04690abe24a862508ba095c161878311c21d9c25587850dfa0edc15783cb06c227a2161c5f30c89074e3fd804f0a7a1ff2027c7f9100a18941e3845d009e020c0e9811f0fea24741da86d90bea1bbc38387f70c22278432b41d391b60c44480893f0a6a16d41b8404f88860c8c3fc811f0a4a201431283c708ba020c3fa87fb123a0ed42fa87f703a6195c17c89a71546073414a87ad05c21ddc02782c306fd0aa628887f9100a18941e3845d05aa0aa43fb83b7092a1e441fc87c500aa1be437e81e705c22314369877709b218442a880a285ab07dc3fc845d023e0d0a15ec0991005074e383870911921e144b683cd05aa074a099c78502661e22157c7830e1e1e1437e8455079a037421d42ab93da278434a42a9888613020e8c1d116350a66315804d0b4624cc4668141062a054a145c62b009a168c35780a884f318ac2d185d90c3e0fcc4994057809e015c443426f88fa188451c426d80d2220a131c30f0751097e3128aba849717cc55141338dfa1c24099424193d217fa11fc4090d8e1d0c246409b8682005c28e8721007217dc04d823702fa0d240af8ab30cf9026e00b851d0e4205a40da81af01360a9c29c409b8136057c4e34239805a00a42654237966e147211ac239111d07b648089a5117216940f642258b1210fa10cc17905bd080e247844513fd07ee20f890e83c32d1405241df8846092c24841db899e2d0a0e2c02d0b520fd20ddc01f04d906de00683de834f00b40148adc8347093446f419f8632113a0ccc3171451050e497898102860eca0c9c7f10f5a150c00b87fc83232134406418d844a29e20c5c01b163a06bc44e417780d609142058176830b0aac16e4059880a01620b7c4170a41057e3578a47119a00ba0aec0690201051e21083e4827b15c42b7865a826f059428f41338e52136a048c091023f1fe414b87f481f324340db40e980662002068c0d107b903864988419008d035e498837c81a30dbc17b40c39412008205eca47144102ee25b8a0c8173101c49140af8c6e15ec1ab89170be60662051c625089a27742ff8439087606941ad80df0d31022e27085f5156d016e28f82c71135012e20e8218807b0b941ee40398af60d5c2cf85f10ad20da448889a6806f008449888f6804724342c28a90800300dc0008804800b11fc44e40018002001440040018c46004426a800111c2188c3a781a304de17fc1b186c511f207a456680d7047e24540ff81fb0d3200f41e480228003001401b83670001009605780b3084e0052011c4370145000647c81e904de080c4d686c511c21d3c2ff836301d2000428880250072191c34c86910cf2012c12087110aae097c131810f006a008c061404b806e001443888e104de17fc3a7836311f207a410180e9007200042888699004a00f6470874f000a1b140f48711007a155c55a403991f209bc4d6823f03d21b1447084df006e001401e8870804b23e40f4826f040623842ff80e90e9e26b400286c5079200e40128571033e137c131810f086e030c347867700b609040998868804b00e41e480e906c6191c33c87e6800323e40f4826f040623842ff80e9135a00041e480390fce238413785ff0e9e0d8c01b86c503d219cc33c868b0c8e0af40cf84df10be098c14e84370185000647c81e904de080c47085ff01d21d3c1b189ad000a1c4400082410096216c21e83a4800307a4470874f1546153c47c826f040626b40028001047e216a011c4ab00b50006470826f0bfe03a43a783630d8a07a415e82990c8e198c34886790d4a00040c9845311c2119c13785ff0e9e1b140f483c9009e1c44061810f156a24540118024806f01fc2f688e104de00dc2b58603088e022c05c815d0c5e02f420285b7169502e6470826f006e15ac30185ed0bf2083a045c03711c209bc2b586030bda17e410781e9006e1c4404587fd0a0e13fc3ff857b0ff5022e0f48037017601fc470826f0ad6180c04584470c5e034405c84bd073a071427380f8817301fc0f4803711c209bc2b58603011602ec317861f0bd600cc3628293122a03842f687f70ffe115c05c40d18c5e00a408f82ad006502ee0f4800500fe2384137856b0c06022c223862f0bda1b14422813d08ae116405e80d1017600a408f82930bd62ad448a88690322063405f8a43110d034643180d110d21c442bd84ff10b502ee2f68005108a01fc31786c5026e00b41ba811f0bd6) (ReplayFast.packedGroup 6 0x1343d6409b8812099200fc5f5003d00d607f8290803f17bc00f82bc806303bc07989b2803f00d40188805003e1fdc2f989b5092a1fdc40285f914ea2a8c51187830c22295c3ff87f7089a17e44028a7513521dc446289d50ff900d60a0834115ea007e01885f90fee20140a0801f01be17cc53a8041006a0e2c0be86e105d6026c2b58585121a018c06587f9031a29e4226807301ba039413486010eee1c2433a87f4806b05042f9815901c603540af81990cfa026c0be8585140a033c072401f8be61fdc4028031049601042fc8a7502621dc410b8257003e047c3fc844d0fea0ef401a413193ba1fe200fc1410812035400f8a470b4a19f4296822c81ab050446f82a7054a08840cf802e803f112c0a081310026102446e88df01aa057c298817d019e053c17b801f0291053e0a086c7047e06ec0a4c85701c905163908aaf04cd050604c80198032200a09fc40707bd04ce122835507d60e9a087c7610ebe2384462865d0c2102be19380ae821b1074122849082172a3c1084109876218bc1cf403d807a06da082c5c109d2170a078c5610ac6142c1ac838105760d12074c6230baa1d7c37d84651111039628a826681c70e4c1a740df9236108420f82f10a3e037c072816504a2038a072c0df1236107c21082f1146a2424486806d07c61b0c129821081bf242448682f101be03a407285a3162228d42978935005e01b418583f081d324242bd890d0b020bc457880df01ca28d4036847507c617dc079851504fa088415380f081cb246c210841f05e2147c0b2825481c71cac07440df899a0bc4578851f121205f4261891b0842004c16d806d001a0b8c01040dd844e20c2060c59f0b8502fe09381f2815f1da4394805b13f60a8a056c40107bd02ae39387770f0a02b2054c2f301c5029e2c0897702ce0fba050c36d00f9020e2068082811700e42cf828681070c444b4827701260ffa03bc33f08a210e202dc7690e521d7c4628414809b2bd401887fd001e1fcc4f988050bf22ab43fc81f700a21f6c2f987ff029201343b888c513ae2d1a026c341039900ee230856f0ecd00c616480198fe6003e01883f70032231c0418019009a201402d8621006217e41e387f10ffe1fd445283b50852176c3c88231011613c43d68055049a0e2c007821702da1b840be82cf15ae23a425484bf05720b1c37c86ff0e0601dc29788c50d9e1b4c32786890b1e0bfc055803b04ae17d43fb820f0946075421c81a105460cfc06d81bd02b6062201dc01900621fc43fa88a508521e4404584f10f5a0e2c37082cf11d21c0c32987db153a07a401d408b8a861ff2041c0310032020c045804d100a029c2f887f708a61fc43fa87fd06ae128c18082cf0141029e1e385f10032016c31085f90bb617641188429014e17cc12c40a789e20062045c03107ed016e02d83c700320134402863709e212cc3fb83b708a6029c452840f11da1bbc045858f015e1914251883503b1029e018805b003213c4407405b815202fc3fb8453014e016c01880c10eee1bf449440c18fee114c0e6898d094902a602d8031015102fe00c863700b600c42fa85db0fb608c42f88aa3158e1ddc35880a90e621fea053c0a7021a0062054c7b70a921eba053c019028a00641268ae480b7006446380a900b61fdc22983b700620f1c00c804d100a05ec4528429014e128c13087070e12238438787850956037c2fd40a7878e00c4054817b014d02a600c88c70032043410b805b047a1eb43fb8453076e0064026880501521e443fa84a312a200d437c40a9878e17e412b825880b700c41e38019096617d43ed8a9d00b60434041838b0dc20b3c3d681e90f220c843fa4083918e006202dc01900620f1c25988c702f500c65778019803217bc00c862b0106236c08f8b0500b600c42f687f7076e1f6c2f587f50f8a1e443ff8a2712bd020e57a805b8152016c041811f006200642f687f7076e1f143c885eb0fea1ffc3fd85ef0a02257c3ed40a9802e016c0188019049a042a041c01909260a2a02dc019160a016c00c862b0b4609e430f89cf0472050202dc0190c5600c400c88f10bde168c53480a8809f0c6429b84028063006431585db048e08c400c804f078e17b42fc8030809f0064124810a806317bc12c40198ff2201431283c702661fe4402862508ba0edc24a801904ae00c446286d30c2a18441938471087210ec1c180bf04ba21ec34e855b058a2234284863e806300c43fc88050c4a117437c87710bfe2a7c134804e80331fe44028495076e00c410b862508ba00d437c87710bfe09a400c87ad009f091c44a40198ff2117440287710ece18941e385ff034a1c8c37c8495076e00c41a383f913ea09244ec87f105ae006426e878302120dda01ac8c50da618543088327087210ec0878383054500c61e387f900621fdc2fa87db096620143128104806300c43c286fd0f060edc07287f908ba0f2c22e880511c21ba43b340318ff2201424a83b701ca189422e813f00620f2c16783570c8900c63fc804f01ca04fc4028495076e18941e3845d0c22163c297853105f2016c0a78701100a125431283270c2218541db845d13ba0a5423487770ee20e0c369843b021e21ec346803109a20f3401a80dd018100c62c78525100a12541db83c70f8e1f2c22583cb111a00c416880830ab618fc16087a8827f)))) (q (q (ReplayFast.packedGroup 6 0x286a0d3c7e302b2264428e81b50abe008406b8b39034e0fc40f2802f148e0eac2e141b7880a15b40af41ab8b8a06c40f241a5848a117a0d1c4ed0b8105060a081450041015e285805683430a7c33340c98192036a02bc50d00ad067e08e83548303147449585a30a3605940c0852f033e24e42e1832911f5054628e8b0902a2292401080c704cd03e6174851a81df0a940bf807f0451013e3d685eb0bc6068402780f90c3203bc027856b12020534495819f02fe178447d83f48343178c2f5856b0f5a0684077819f8b5e067c29741a18bd6178c0d080ef954603ba0d0c7ad0ad6168c29788cd0a361784533832907e9067e1c6819e809f06142d784c5009d067e2f081c480f701ec31f419b8a821ee20ccc17d099906563b581d701cd064e09d814509e90166580805881bb088c06e4135848a04d20c4c43309a505ee21985f682e710cc26740078866001a0b6c433069d056e2198352819b03343fb40c981921fda0a9c4770fed053e25a87f6829712c43fb4149895e1fda0a2c4730fed050623787f6825f11b43fb41298be21fda045c57b0115002e00582368243054c18f409981322b2208ec01d075d042e205820081ff026452840f9898a131a01bc419006d01de1db807681ef1074165403f890a00fa079c4bb025d03be4f7804081db0b1c1ea40338066005a06dc4450fed02862f1809c8013002405040d58012042a069c00910e902e60048a8880fb002403e40a5801210c204ec0091555026e0048984813300245414097801224b2048c0090859021e004825280ff002412a404d8012093a022c0090fa9010e0048638808300244374035801220da018c009104d00ae00487bc803f00243d1401991c217b43fb8a9d11861f9403f87b4802f0024400400f8842246a004c0991006003c3f98019001218ac4f988dd0532002431580170311002600487db002e056c24380508033026440180d5002f00d400b801903ee064c4074019802e1ff400f80190fed007e020801702b600243ed85ed09822014243872b0462091c3e2821f03de1ffc2c881730d4d006600c81fb0281006621980170132006400f8031005501060a08043002e010401a8045003f27cc0ad811f090e007a022c035002e010c01885f10057002410f815b090e20143ed87c503de125c01587f7092a1ff41e8875c808707ec020c01715e9007e4028009043e125c375801e806b0264401800f15fa1fca00bc099002e1fd401a880302b60a2c24380d2806b00d402288da806b1fd400bc14102b6005c2f684870069005e00b815b006a17ac243401795fa010400b8042808b188401a4043801200ac14b87fb0f8a1fdc1de87db0ffe2c5c3c840358132034c401403193e60a2c57a402b82b61fe200fc0090fb61f140f7814a8013002401a804d0579002600482bd001e1fcc20d87ad006a1ff42a187f10a7a0bd43fd4009806a0264401800f00121ff424387f313e62bca004c0090132200c08f800f006a17cc00f87c50fea1ff43d687f3005617b4048880515fa1fc42bf87910f0a1c242ba402b8ff200d43fe85f30ffe00243fa80991006047c12b87f70c0e0ef401587f10d06127c38388e10e1e288c21d856f01b60902015c0991006003c3f987f9006a1ff42f987ff13e6107c4028591029e246c551401b82a206aa004c0090ff614f401a87fc80130504004800b05d6006c0ef8a348037102400482eb07c21d0c07c871e801300d400f80310682002457e801b012e00ac093831d13f1006e2048a94801300c400d8163154a06540048035003e104c13381b90a39006e00d840900420bcc077851a803700c42fa87f70bd2200c01a801f0bde0d04004840900361d0c05281e1012e0d4403480d703b6121c166826702a2263c01a88050be601343dd814f0f6900c60048409006a17cc00f8031151623bc05c83e107be010c00d847901fe11fc2f781db005a066c15b8266808700c4545809b00422ac40188ac5003e068a018c409006a227c1ff839706820c72004c409006a002402180450172129a004c0310bea00241898123113d00d600f81410292021c2b58035013a037c28d851d05e60bac39080b1081203cc13380ed1612122c19883de81db00d40a480870ad602740a0851d0e42007c06f851b05d602c407982670bd223742fa80cb01d903ce1a482b30ef103b620480090086227c09084e507bd02c611b838b034e060204ec0870be6027201ac5f3010e00d404ecaa3057900d6043856b0292050406f851b0a3a0bcc175855f036a05a41408237006a26ca043c5f50bde02640a0817b01be00540ad8149003e02742048349084a08b404382010252133c08e81230162051444e409d828205ec0a4801f0312086c17587f70132200c2f780df002a056c1c581a702da07440c083d3046e22742da852f063600ac166809d01e602c407680f704cd03ce4028a7301e505ee0ad85ef090e05ec5a341898aaa154a0bdc5ef100a056c3fc801f0f8a052404c8803067212540bd81410be609343d687ff11be079c1e287f482f717cc0a480991006056c0a0801f0f8a108c4d588050ffe1fec3fc87ad092a0ce40f3858f078a15243fa89010fe105260a4815b859205020a7c49514461c2a0a4c5e9100617bc29940f382621ddc35e801f07221f1429d821d12e21fd2077c37305a5038e3be87f881ab) (ReplayFast.packedGroup 6 0x2042057ca3f0336009c1788357013a01442ea80110ebe23143b088e102b6085c05740bb8336290404e8051022e150405d4117804e0c1c0c885d50022045c2f987610ebe2384462815b8a8227d443087d102a709d401d81530cb5045e10b85d5015f2d1c3af88c5015d044e04e80bb022e275408940af91b2125422680ae80df09d432d40598c5e101425c8059067a292c1c6806e82af15ac4bf415584ce15641be4153854219743088613093a0682003c0070a2d0526003817a827f001c4b74133800e128208ec00705dd045e0038a54822b001c4b34097800e025a089c00710d5010e0038042820f001c3eb4041800e010207ac0070f7d034e00387a481a3001c41440bb800e2192056c007107102a6003828e80ef236424a83bd00ee1a02053c761000300043ed40a1825e13d408b80db02520e4c4d883dc80cb1fc403287f481031b3c46283bd09461a5437d84f3064e1d3203bc003038901d63af83bd0946067444640718d9e23141de8071022619ba038c8c500ca143c34a406987620a1a032c6cf118a0ef4337869509e60bfc0e3874c80af028c3b0404b8b3e04a4109852e809317542bb8760807f0524139401d800e200a008c5410fd100261db89f6800f178c00b803f0a4e009c2c08011013a001c3f9801d089201242ea8009061101261db85930ec100fe29380270b02004400385e9100a087c3f9851b059e1fe41db88d9089225e2013c175002d00763fc8011802e1794402817500660efc2f485810c6a001c4bb851b014e055c0dd82cf0a4e280c3f987ff0fb61eb41db81e900221fd4079879115a2015422d40118f5a146c16781570946007438389ed05f225a40b4854b002205c200ec3b7119223e43878107079e26b403b826b00ad00461d887f08013280c12183e9026600744e840078022178c0048621000e02742f483b1007e11f4025802700d2076444189b70b9100462f187f107ee005c004809d0b0210fc01981a706bd00262f18009000e1eb440285e900221f6a001c003057e1aca004c5e3001211f431a80490f2a10142b6807100ca0fdc482858102be06ac27b40718f2a11f4041803f0ae609b40404065880a11f41ee887701760b1c0db831c809311f4024841d009602b41fb404b8a4e107431a847d00ca0ec427e813b0272220c0c4843f005a0e6c0cf40498bd217940048007007e0fdc2c0843f034e149c00b8a0300921f0441d87ef10da219c2ea83bd0a0e2c52024c5d50ebe23140388644807f18d423e8419007d00262f1847d000e002420e80490c6a17a403283b109fa04ec09c8883087e074c14489b7035a06d4172836b071e171402f881d02a9012600b8009009220642a2804b10bd0126004847d00ea1074056800708fa009c02487b70a8a1eba03ac5e9043e0024402841d08fa02b400385e90f56149c2f2841d08fa01d41ef80498bd2001c3d5863501a601240348883087e09a44db81ff0d5a1704462858f156d01d60fe86db0f65002623e8009083218d401fc3b105be13f407a83de801317a401f8009002d00fe31a847d0f2a101408e803f0b0218242af8976807f101423e83dd0c6a0344163832e8013087c00380d30baa1d7c46286b90fb2024c2934007802e076c00380a1083211f4310800907620862003c00706aa121400b803f028e045436f403f8bc6001c1aa8485022a09fc00b80a9027e054c01f85270ff620143c887f90fb61fd408f85d5130e0a7414d83bd0ec21d7c0fa86fb0e1e1b3c43d86810cda01d41bc8a13057e1a7412e844082a7001c1aa8485022a0fda09fc007050a03840038355090a045413f8017015218d4293811d080a17543af88c50d9e04fc3fd87f1100a1e443ed87f505360ef437d867513da07d417e8378827f2014049c66f0fe9011e2ea875f118a201408f875c800f17942f181df002e02a4003806b06ca108419287451216011c0a9848302c20f841728093027e2b1445c89f0827f201405cc8bf02dd024e2f4821e808f001c36b81de800f077c0038325121604fc0a98483008e101c1f082e5042a02e40b0809311520ff453c830d024605ca023c13f02a6077c0038325002e02a440285d50ebe2314367806d0fea163c4f689df008d04fe00381df027e077c00383251216005c054852707be0f8c195880513e214bc2c788bf00db1a543088495105d001e0ef890b000e005c0f689f0808f07843fc400783be005c054800702a60f6c1eb8013100a17543af86cf0fea0cd44f64007808e17a401981df002e02a429385d50ebe23140038805023e1912003c6cf118a01b42a3801302b60724006800702fa25a4101853105f2163c4f586111075056e0ad82e302d9011e23e81df0832089402340b9842a058405c41e1892a19120efc01703b7082c36f416f91b219bc417414780d6051a08ac35504fe162c179816f07c502a600b8243022a12140358147002e02a436f414785da051a08ac017022a0d541b2824283b309bc03e41158476005a089c1150225072617281c883af07ac1fd41d5958624320e9c42107b90746208854d165107161de8695064e13cc1828389115906f650c8674835712dc040419f876206aa040c6350c1210143ca83dd01f602044898037076225f2040c79501f6101431a83ff0992067c04041bb948e233401783ab1676170a0dcca470a5e23343c58a67062a)) (q (ReplayFast.packedGroup 6 0xec42cf80c1134e01a449c8498806b025c1df8031005600fc0014031877e00ac0068035029200da00fc3b1012e00ec2e1858f148e04e4022801f088e00c200fc0010832025c00f84f502c2123c01e8744808b000409c8419012e24c40a384f50042123c091815d007b09a44bf8804807700040358ad9142900de00083b1083204bc0bc801f152e0f7401b8161010e0284176809b070e053c0d88502806b00041d88035018203840d881af013500d6000841902f215f2006c001012e00ac1d883bf0106003401a80130baa1d8446488e10076022c2f086d5066602f42a38021069a00f4004811d0bf615ac28d82cf00830f2c3f9403d8282053c064403b812e0efc015800d0baa1d84470808300762a8c0e6811d0ffe000e402877301d617543b0875f118a19a43ed82710fea1fcc00183b501d20c9c2cb818f01e100ee00680970762167c4d388cd025204742fd856b018201a424c403580020efc04b802b0762109c12280bd033200a409c8b0d01120a4c4e180b309ea0174223830b05ce269c2978aa30b1e00c648f8804801b1064018800d0026098c0a48419076204bc050801f029e2922006c001076210640ee825b017a05f400f800d07e224c42be8ad9018100ae00083bf00560cec2f5803500fa00ec01c856b03022a8a01dc07d005617ac19d83bf01be2a8c01940398baa238c002403580360efc015833b009e01f4019c76300fa04c2015c02b007200cc015803500730274023403583da0efa015c001008602741df802b006a17543b0875f1192238446280ff0ad600e404c851b0bc20b3c49788550652257408a40398b3e269c46685c10b7e07941d681a9050500d60158033808602741df831108d617543b088e1013203fc2b581cf03ad00ae021809d077e0c8c06f81ed0baa1d843af876911c223143948031005600cc0e68aa30bfa1ffc07587db04e220143fc811f022a11841938595025900ce000859f04b6269c466817d061606cc006832d06520f82018c00101be01ac12281990e5900ae04e83bf03da17543af86cf118a1d8447080df0f4e1e3c3ce879b0f2e000c0e1825f0466012c29f865b0a1e1e82013c001048a12241b2806b02ca04fc32583e305d60212011c5770fe5007e00084190079006e0fb800080330c54042400593ba17ec229881e800712b451d4001802e280c00b8003000a0efc00080330023168c297862f0b0e04240908aa90309001600e8001000617bc3d6833b000a168c49586af029a222c09280f311aa0062002c001000618bc2f784b90f5a0cec00280111596006400084b9004e1f8c2b34011800217bc3d6833b002200663f987db09ae1e42008c001004e1f8c02c40058002000c5808032800700042f7807d0baa1d8400c801c8003201400b80970076095c00280010036029c292806f003a000c005c09f0091000e00180410056007c018803509360112001c0030072188c30680f5015a0344069810700f201542cc83030e0e23e40c381328007002400585d509461d843af870f118a1b3c37d808109e619bc193867513da000c151805110f50016000801b00de025c002800b00fe201400b8b13130e1d7c14986cf0379002e0048035015a1ecc3cb881b08a6281a002c097014e000400d806f013e201400b8b130ec21d7c46286cf000a0aac056400580ae0042000c01b004e029c292806f0002037c005804d000a008c06c80df121a2644058400581be00540024023900a005c04b8b070ec21d7c47087ad003a1fc4032827500b601c43fa4005804604e4002402382b2291c20e80b50276243444e8021161206bc0c581a307cd002e013801b014e0004005803b00460a9c03f8199045628d4175808e8047009c05380010036002c01d80ef0be6025c0ac806f148e00bc298852f075605f418a818b146a145401081b90196018c2b58a7900e603741338269100a008c02080350bfa279c33a402396261dcc3af83370159002e06f841d0046264428e800b010a06ec02f8139149d001601480df002a0e8c20e889d000a049c07b40398072188c07a81e7020d00e631180ad01a6078c083401b802e009c00080a700de006c04b87ad0baa1d8404b807b0039006e3578159080a09dc0558029097607441fe8125023223bc01c80050036058c49880d70042052407d8154800b147400285ba8157101413b86af148e00bc3bc8a490072052405580af121a161403180d6815f144c49c8531039614742e18169036a13b40aa40ab8d5e00bc49c8a470046041408540a7877e005a02bc0570fe5028e04a82a7045501ee03d87f2809301243f9407b9192028c1e0406f968e00ee00b80970baa1eb4053801c8003005c00087f8802315dc3d84001900a007400880010a4a027401d85d48003007404e8b470baa1d8400087ac80b704f432d84570bf5015e22983b70baa015c102405183e201ea01dc44d0ed21ca43af88c511ea1254308832700b627ec3a6810f015500e601c8721122d004600b88050ff2027400887f300a200743ed85d50f5a1d84470845d0bfe1d7c46287690e5227ec02d88c90cd2095c0fc87fd0be61ffc53585070b22275c3aa80af00760a8c1dc828d0382255a008c011002d00ee4fa803b00dd02be3b0875f11c223144fa81528023290404e80bb0baa1d7c4628051002202bc2f98112815f02bc08bc5410a96) (q (ReplayFast.packedGroup 5 0x1b7c00c80970012005400f823b13e2047401289a2803f27c4000806b00320ec4213800300760774013893108f6226453880370b8617240b08aa3148e13bc272801f019e239c149812a804f2a5c00040258ad600dc55140198dbe201404b8009002a08ec191800304ae27c429281bf017217543b0875f0ed21c3c46286cf0e5201b407181c706f61fe403b87f4802b000400189f1017a00461538b0c80132d1c001c0030486006c001801504620024012823b004e1fd400e833b0032174c08b804f0022168c017852f0eee0be438486810ff10066001823b001208c400c83be804f060c00040158002000c11d8025004e003c2448365021a05dc00a8167027e02a405281350a3206e2012c6df0006002411d823113e2006605e8547055a15e2004c003047600041df80030462090c004817500522be40168015003215e43bc80dd027204d4012890d004203e402e401980022be42d282b50a5e0064115402d80022be41d88427017a0b9c09c808900ba02ca004c001077e000c11880090486201404b804302ea00a4366802d002a00ac48681d50a32019c05b82db012100b600082310d9a00a400e82430daa13342a380bd018605fc2bc8089023609a410681e5052602cc08f81571659002600083bf000608c41218849032a0ad44e1808d11ca0022001c01d00060c22015c04307b2050a009c54b100d003603a881a80130004073876b02fa222c02e8a7a80070efc015810900560ec41df8097001a00c4004856b0006004c04385d50ee61d8413488e10bf600f43ff803f005a00d201fc001121a0ccc030403d812e00242b580310baa1d8447085fb023a04a2001c0090ad600c404b80030baa1d84470802f823a17ea001c00100560ec40068031077e00240df8427005e15ac04b8003121a0b9c09d8067028a1dcc13481010dea0332017c56b043e025c017811d007a17ea017c0010afa019c09d857b0ad60ac404b83bf032605140a7814b09fa16f40cb816b06ba1dca004c3bf005600dc0a48008805b238408e81cc8013000404b83bf006200242ea875f118a00340438013005600dc1d8803f0006201436a802906662be43ae8021028203342478b3101b500261df802b006e00c4006821f012e06fc0048045005317840004009800200ac21383bf037e00dc018800d0762011c36a851b0a3a0b9c01082cf02ca00bc0048029088e025c2ea876111920102014c0010276017427a802903ca170c52388e7018a02cc1038100805300b40148188805f064c0a7814b148e2cac0174047843e025c022c003023a073401ec771100a231404940039546025c2ea87610ffe238400185fa806f) (ReplayFast.packedGroup 4 0xb801d000a001c00580010eea000c12b85ef148a188c2ea8761119223840048453076e15dc1e088ff079612ac0298018800f0044009400582ea0efc01486d50042000c00a80010016021c17d8022800305d41df80290022002c2928003004a2d1c12185ef012e17543b088c911c200045228005000e003c2fd856b0a3606e4167810302220032007c0110239001600081750022000c2f780970016090c5a38029007215ac0154001801605d41df80110486000c01285ef012e17543b088e1168e00a436a80bd0a8e005401082a7018e03940078969000205444e5801b06520cac2b580bf000900461df802702e9001e014815f01060a9c04a80a30976007c1178943000e063400880e4804f037c18440258b3e022c1ab80ed0a5d00661b08018800304dc000402380c2000200fc42f0001006e07e80008033006c4f4401584f60002008c2090001003e0b280008017002c2f78002801700740058003002a025c04f81170032003c008823b0baa1d840118b468033000400a8003001600a404b802b0ad6160c5a3845f046200ca008c001001e1784035815904f60352007c001048a06943668583002206ea005c003002a2d1c00c823b001e025c005401980021b540d24015803a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458783 : (runProg 6 (evenMask 217) (s2458783,get4 s2458783 0) p2458783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h84 h96 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u20 := (R (R (R Z4035 u32 32) u84 84) u96 96)
  have good : Claims4 f s2458783 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4099 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1293 u58 58),(R Z2221 u123 123),(R Z3182 u61 61)⟩,⟨(R Z500 u3 3),Z1516,Z2369,Z3427⟩,⟨Z682,Z1754,(R u57 Z2493 57),Z3713⟩,⟨(R (R Z945 u67 67) u84 84),(R u7 Z1973 7),(R u120 Z2790 120),Z3881⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4116,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1353,Z2264,Z3264⟩,⟨Z528,Z1553,Z2393,Z3517⟩,⟨(R u71 Z726 71),(R Z1798 u67 67),(R (R Z2592 u113 113) u122 122),Z3756⟩,⟨(R u6 Z1073 6),Z2016,(R u120 Z2834 120),Z4027⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4134,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1391,(R Z2302 u61 61),Z3320⟩,⟨(R Z601 u5 5),(R u1 Z1655 1),Z2419,Z3579⟩,⟨(R (R Z790 u72 72) u96 96),Z1866,(R u52 (R u20 Z2656 20) 52),Z3806⟩,⟨(R u7 Z1124 7),(R u57 Z2080 57),(R u120 (R Z2907 u116 116) 120),Z4062⟩⟩,⟨⟨⟨Z453,Z4153,Z453,Z453⟩,(R Z1451 u61 61),Z2343,Z3376⟩,⟨(R u6 Z642 6),(R Z1718 u2 2),(R Z2461 u44 44),Z3645⟩,⟨Z876,(R u6 Z1924 6),(R Z2722 u61 61),Z3859⟩,⟨(R (R (R Z1187 u8 8) u32 32) u56 56),(R (R Z2167 u105 105) u122 122),(R (R Z3104 u116 116) u122 122),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4103,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1307,Z2252,(R Z3210 u122 122)⟩,⟨Z506,(R Z1528 u96 96),Z2376,Z3439⟩,⟨(R u7 Z694 7),Z1774,(R u57 Z2503 57),Z3719⟩,⟨(R u20 Z972 20),(R u7 Z1978 7),(R u120 Z2794 120),Z3885⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4121,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1370 u89 89) u123 123),Z2268,Z3276⟩,⟨(R Z552 u44 44),Z1573,Z2398,Z3545⟩,⟨(R u71 Z732 71),Z1826,Z2606,Z3762⟩,⟨(R u70 Z1086 70),(R u120 Z2043 120),(R u120 Z2840 120),Z4048⟩⟩,⟨⟨⟨Z421,Z4139,Z421,Z421⟩,Z1411,Z2330,Z3328⟩,⟨Z610,(R u65 Z1673 65),Z2429,Z3595⟩,⟨(R u1 Z804 1),(R Z1878 u5 5),(R u52 (R u20 Z2663 20) 52),Z3817⟩,⟨(R u71 Z1139 71),Z2124,(R u120 (R Z2911 u116 116) 120),Z4066⟩⟩,⟨⟨⟨Z460,Z4159,Z460,Z460⟩,Z1481,Z2351,Z3384⟩,⟨(R u6 Z651 6),Z1725,Z2469,Z3661⟩,⟨(R (R Z892 u66 66) u84 84),(R u70 Z1938 70),(R Z2749 u113 113),Z3863⟩,⟨(R u57 Z1223 57),Z2183,(R u125 (R u121 Z3138 121) 125),Z4084⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4107,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R (R Z1318 u89 89) u122 122),Z2256,(R (R Z3232 u59 59) u61 61)⟩,⟨Z513,(R Z1533 u96 96),Z2383,Z3446⟩,⟨(R u7 Z701 7),Z1780,Z2541,Z3735⟩,⟨Z1022,(R u71 Z1994 71),Z2817,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨⟨Z368,Z4125,Z368,Z368⟩,Z1375,Z2274,(R u120 Z3301 120)⟩,⟨Z575,(R Z1582 u96 96),Z2410,Z3566⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1846 u116 116),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3773⟩,⟨(R u70 Z1097 70),(R u120 Z2054 120),Z2850,Z4052⟩⟩,⟨⟨⟨Z433,Z4144,Z433,Z433⟩,(R Z1425 u84 84),Z2334,Z3337⟩,⟨Z619,Z1695,Z2433,Z3613⟩,⟨(R u65 Z824 65),(R Z1903 u69 69),Z2701,Z3830⟩,⟨(R u71 Z1148 71),(R Z2142 u58 58),Z3052,Z4071⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4166,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1490,Z2358,Z3390⟩,⟨(R u70 Z667 70),Z1733,Z2479,Z3675⟩,⟨(R u20 Z905 20),(R u70 Z1950 70),Z2762,Z3873⟩,⟨(R u57 Z1231 57),(R (R Z2195 u44 44) u59 59),(R u125 (R u121 Z3148 121) 125),(R (R Z4090 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4112,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1344 u59 59),Z2260,(R u125 Z3239 125)⟩,⟨(R Z522 u67 67),Z1547,Z2388,Z3475⟩,⟨(R u71 Z717 71),Z1789,Z2586,Z3743⟩,⟨(R Z1051 u69 69),(R u71 Z2003 71),Z2823,Z4023⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4130,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u20 Z1383 20),(R Z2297 u61 61),(R Z3313 u96 96)⟩,⟨Z580,Z1640,Z2414,Z3572⟩,⟨Z772,(R Z1851 u116 116),(R u52 Z2649 52),Z3799⟩,⟨(R u70 Z1103 70),(R u57 Z2072 57),(R u120 Z2893 120),Z4057⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4148,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1430,Z2339,Z3353⟩,⟨Z633,Z1707,Z2450,Z3635⟩,⟨(R u20 Z847 20),(R u6 Z1914 6),Z2710,Z3840⟩,⟨(R u71 Z1155 71),Z2158,(R (R (R Z3099 u116 116) u122 122) u123 123),Z4076⟩⟩,⟨⟨Z484,(R Z1502 u32 32),Z2362,Z3417⟩,⟨(R u70 Z674 70),Z1746,Z2485,Z3707⟩,⟨Z935,(R u7 Z1965 7),(R Z2776 u56 56),Z3877⟩,⟨Z1275,Z2214,Z3158,(R (R Z4094 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4100 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1294 u58 58),(R (R Z2222 u105 105) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨Z501,Z1517,Z2371,Z3433⟩,⟨Z686,Z1763,(R u57 Z2496 57),Z3715⟩,⟨(R (R Z947 u67 67) u84 84),(R u7 Z1974 7),(R u120 Z2791 120),Z3882⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4117,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1354,Z2265,Z3265⟩,⟨Z532,(R Z1555 u32 32),Z2394,Z3519⟩,⟨(R u71 Z727 71),Z1799,(R (R Z2593 u116 116) u122 122),Z3758⟩,⟨(R u6 Z1076 6),Z2022,(R u120 Z2837 120),Z4029⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4135,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u20 Z1395 20),(R u125 Z2305 125),Z3321⟩,⟨(R Z602 u5 5),(R u1 Z1656 1),Z2421,Z3589⟩,⟨(R (R Z791 u72 72) u96 96),Z1869,(R u52 (R u20 Z2657 20) 52),Z3811⟩,⟨(R u7 Z1126 7),(R u57 Z2081 57),(R u120 (R Z2908 u116 116) 120),Z4063⟩⟩,⟨⟨⟨Z454,Z4155,Z454,Z454⟩,(R Z1453 u61 61),Z2345,Z3378⟩,⟨(R u6 Z644 6),Z1720,Z2463,Z3651⟩,⟨Z878,(R u6 Z1925 6),(R Z2724 u61 61),Z3860⟩,⟨(R u120 Z1193 120),(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3132 121) 125),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4104,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1309,Z2253,Z3211⟩,⟨Z507,(R Z1529 u96 96),Z2378,Z3441⟩,⟨(R u7 Z695 7),Z1775,(R u57 Z2505 57),Z3722⟩,⟨Z1004,Z1979,Z2796,Z3886⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4122,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1371 u89 89) u123 123),Z2269,(R u120 Z3295 120)⟩,⟨(R Z553 u44 44),Z1578,Z2399,Z3550⟩,⟨Z735,Z1827,(R Z2620 u59 59),Z3763⟩,⟨(R u70 Z1089 70),(R u120 Z2045 120),(R u120 Z2841 120),Z4049⟩⟩,⟨⟨⟨Z424,Z4140,Z424,Z424⟩,Z1417,Z2331,Z3331⟩,⟨Z612,(R u65 Z1679 65),Z2430,Z3596⟩,⟨(R u1 Z811 1),(R Z1900 u69 69),(R u52 (R u20 Z2667 20) 52),Z3823⟩,⟨(R u71 Z1142 71),(R (R Z2138 u44 44) u58 58),(R u57 Z2926 57),Z4067⟩⟩,⟨⟨⟨Z463,Z4160,Z463,Z463⟩,Z1486,Z2352,Z3385⟩,⟨(R u6 Z653 6),Z1727,Z2472,Z3663⟩,⟨(R (R Z894 u66 66) u84 84),(R u70 Z1944 70),Z2753,Z3864⟩,⟨(R u57 Z1225 57),(R (R Z2191 u44 44) u59 59),(R u125 (R u121 Z3142 121) 125),Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4108,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R (R Z1319 u89 89) u122 122),Z2257,(R (R Z3233 u59 59) u61 61)⟩,⟨Z516,Z1534,Z2384,Z3469⟩,⟨(R u7 Z703 7),Z1783,Z2547,Z3737⟩,⟨(R Z1027 u5 5),(R u71 Z1997 71),Z2818,Z4020⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4126,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u20 Z1377 20),Z2276,Z3302⟩,⟨Z576,(R Z1583 u96 96),Z2411,Z3568⟩,⟨(R (R Z763 u8 8) u32 32),(R Z1848 u116 116),(R (R Z2643 u113 113) u116 116),Z3774⟩,⟨(R u70 Z1099 70),(R Z2059 u72 72),Z2858,Z4053⟩⟩,⟨⟨⟨Z434,Z4145,Z434,Z434⟩,(R (R Z1426 u84 84) u96 96),Z2335,Z3339⟩,⟨(R Z627 u69 69),Z1698,Z2434,Z3620⟩,⟨(R u65 Z830 65),(R Z1904 u69 69),Z2703,Z3833⟩,⟨(R u71 Z1150 71),(R (R Z2143 u44 44) u58 58),(R u52 Z3070 52),Z4072⟩⟩,⟨⟨⟨Z474,Z4167,Z474,Z474⟩,Z1491,Z2359,Z3412⟩,⟨(R u70 Z668 70),Z1736,Z2482,Z3684⟩,⟨(R u20 Z907 20),(R u70 Z1951 70),Z2770,Z3874⟩,⟨(R u57 Z1232 57),Z2201,(R u125 (R u121 Z3149 121) 125),(R (R Z4091 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4113,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1345 u59 59),Z2261,(R u125 Z3251 125)⟩,⟨(R Z525 u67 67),Z1549,Z2389,Z3477⟩,⟨(R u71 Z720 71),(R Z1794 u67 67),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3746⟩,⟨(R Z1053 u69 69),(R u71 Z2004 71),Z2824,Z4024⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4131,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u20 Z1384 20),(R Z2299 u61 61),Z3317⟩,⟨Z590,(R u1 Z1649 1),Z2415,Z3574⟩,⟨Z778,Z1852,(R u52 Z2650 52),Z3801⟩,⟨Z1105,(R u57 Z2074 57),(R u120 Z2899 120),Z4058⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4150,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1431,Z2340,Z3372⟩,⟨(R u6 Z635 6),Z1710,(R Z2456 u44 44),Z3639⟩,⟨(R u20 Z856 20),(R u6 Z1915 6),Z2712,Z3841⟩,⟨(R u71 Z1156 71),Z2161,(R (R (R Z3100 u116 116) u122 122) u123 123),(R (R Z4077 u32 32) u96 96)⟩⟩,⟨⟨Z490,Z1512,Z2366,Z3422⟩,⟨(R u70 Z676 70),Z1747,Z2486,Z3708⟩,⟨Z937,(R u7 Z1967 7),(R u120 Z2780 120),Z3878⟩,⟨Z1286,(R (R Z2217 u105 105) u123 123),(R (R Z3179 u58 58) u61 61),(R (R Z4095 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z4101 u32 32) u96 96),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R Z1295 u58 58),Z2250,(R u125 Z3192 125)⟩,⟨Z503,Z1525,Z2372,Z3434⟩,⟨(R u7 Z688 7),(R Z1769 u3 3),(R u57 Z2497 57),Z3716⟩,⟨(R (R Z949 u67 67) u84 84),(R u7 Z1976 7),(R u120 Z2792 120),Z3883⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4118,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1356,Z2266,Z3267⟩,⟨(R Z550 u44 44),Z1571,Z2395,Z3524⟩,⟨(R u71 Z729 71),Z1800,Z2594,Z3759⟩,⟨(R u6 Z1077 6),(R (R Z2034 u8 8) u56 56),(R u120 Z2838 120),Z4030⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4137,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1404,(R Z2324 u105 105),Z3323⟩,⟨Z607,(R u1 Z1659 1),Z2425,Z3591⟩,⟨(R u1 Z798 1),(R Z1874 u5 5),(R u52 Z2661 52),Z3813⟩,⟨(R u7 Z1129 7),(R u57 Z2083 57),(R u120 Z2909 120),(R (R Z4064 u32 32) u96 96)⟩⟩,⟨⟨⟨Z457,Z4156,Z457,Z457⟩,(R Z1454 u61 61),Z2346,Z3380⟩,⟨(R u6 Z647 6),Z1721,Z2464,Z3654⟩,⟨Z880,Z1926,(R Z2725 u61 61),Z3861⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),(R Z2169 u122 122),(R u125 (R u121 Z3136 121) 125),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4105,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1312,Z2254,Z3221⟩,⟨Z510,(R Z1530 u96 96),Z2379,Z3443⟩,⟨(R u7 Z697 7),Z1777,(R u57 Z2506 57),Z3724⟩,⟨Z1013,(R u71 Z1991 71),Z2797,Z4017⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4123,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1372 u89 89) u123 123),Z2270,Z3296⟩,⟨Z557,Z1579,Z2401,Z3563⟩,⟨Z746,Z1830,Z2639,Z3767⟩,⟨(R u70 Z1091 70),(R u120 Z2049 120),Z2845,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨⟨Z425,Z4141,Z425,Z425⟩,(R (R Z1422 u84 84) u96 96),Z2332,Z3333⟩,⟨Z613,(R (R Z1687 u105 105) u113 113),Z2431,Z3602⟩,⟨Z814,(R Z1901 u69 69),(R (R u52 Z2668 52) u56 56),Z3824⟩,⟨(R u71 Z1144 71),(R (R Z2140 u44 44) u58 58),(R u57 Z2928 57),Z4068⟩⟩,⟨⟨⟨Z466,Z4161,Z466,Z466⟩,Z1487,Z2356,Z3386⟩,⟨(R u70 Z661 70),Z1730,Z2475,Z3666⟩,⟨Z898,(R u70 Z1947 70),Z2758,Z3866⟩,⟨(R u57 Z1226 57),(R (R Z2193 u44 44) u59 59),(R u125 (R u121 Z3143 121) 125),Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z4110,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,(R (R Z1320 u89 89) u122 122),Z2258,(R (R Z3234 u59 59) u61 61)⟩,⟨Z519,Z1545,Z2385,Z3470⟩,⟨(R u7 Z706 7),Z1784,(R u52 Z2553 52),Z3739⟩,⟨Z1035,(R u71 Z2000 71),Z2820,Z4021⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4127,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1378,Z2281,(R u120 Z3304 120)⟩,⟨Z578,(R Z1584 u96 96),Z2412,Z3569⟩,⟨Z766,(R Z1849 u116 116),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3778⟩,⟨(R u70 Z1100 70),(R u57 Z2067 57),(R u120 Z2887 120),Z4055⟩⟩,⟨⟨⟨Z437,Z4146,Z437,Z437⟩,(R (R Z1427 u84 84) u96 96),Z2336,Z3341⟩,⟨(R Z628 u69 69),Z1701,Z2435,Z3632⟩,⟨(R (R Z840 u89 89) u113 113),(R u6 Z1909 6),Z2706,Z3835⟩,⟨(R u71 Z1152 71),Z2154,(R (R (R Z3075 u44 44) u58 58) u59 59),Z4074⟩⟩,⟨⟨Z478,Z1499,Z2360,Z3413⟩,⟨(R u70 Z670 70),(R Z1741 u66 66),Z2483,Z3690⟩,⟨Z913,Z1958,Z2771,Z3875⟩,⟨(R u57 Z1234 57),Z2203,(R u125 (R u121 Z3150 121) 125),(R (R Z4092 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4114,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1346 u59 59),Z2262,(R u125 Z3253 125)⟩,⟨(R Z526 u67 67),Z1550,Z2390,Z3483⟩,⟨(R u71 Z721 71),(R Z1795 u67 67),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3747⟩,⟨(R u6 Z1063 6),Z2005,(R Z2829 u56 56),Z4025⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4132,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u20 Z1389 20),(R Z2300 u61 61),Z3318⟩,⟨Z596,(R u1 Z1650 1),Z2416,Z3575⟩,⟨(R (R Z786 u72 72) u96 96),Z1858,(R u52 (R u20 Z2651 20) 52),Z3803⟩,⟨(R u7 Z1118 7),(R u57 Z2076 57),(R u120 Z2900 120),Z4060⟩⟩,⟨⟨⟨Z450,Z4151,Z450,Z450⟩,Z1440,Z2341,Z3373⟩,⟨(R u6 Z638 6),(R Z1716 u2 2),(R Z2458 u44 44),Z3641⟩,⟨(R u20 Z860 20),(R u6 Z1918 6),Z2713,Z3854⟩,⟨Z1158,(R (R Z2164 u105 105) u122 122),(R (R Z3101 u122 122) u123 123),Z4078⟩⟩,⟨⟨Z493,Z1513,Z2367,Z3424⟩,⟨(R u70 Z677 70),Z1748,Z2487,Z3710⟩,⟨Z939,(R u7 Z1968 7),(R u120 Z2782 120),Z3879⟩,⟨(R Z1291 u58 58),(R (R Z2219 u105 105) u123 123),(R (R Z3180 u58 58) u61 61),(R (R Z4096 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4102,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1306,Z2251,(R u125 Z3193 125)⟩,⟨Z504,Z1526,Z2374,Z3437⟩,⟨(R u7 Z691 7),(R Z1772 u3 3),(R u57 Z2499 57),Z3718⟩,⟨(R u52 (R u20 Z967 20) 52),(R u7 Z1977 7),(R u120 Z2793 120),Z3884⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4120,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1365,Z2267,Z3270⟩,⟨(R Z551 u44 44),Z1572,Z2396,Z3534⟩,⟨(R u71 Z730 71),(R Z1821 u44 44),(R u52 Z2595 52),Z3760⟩,⟨Z1079,(R (R Z2036 u8 8) u56 56),(R u120 Z2839 120),Z4031⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4138,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1405,Z2329,Z3327⟩,⟨Z609,(R u65 Z1670 65),Z2427,Z3593⟩,⟨(R u1 Z802 1),(R Z1875 u5 5),(R u52 (R u20 Z2662 20) 52),Z3816⟩,⟨(R u7 Z1130 7),Z2117,(R u120 (R Z2910 u116 116) 120),Z4065⟩⟩,⟨⟨⟨Z459,Z4157,Z459,Z459⟩,(R Z1475 u89 89),Z2348,Z3382⟩,⟨(R u6 Z650 6),Z1722,Z2466,Z3656⟩,⟨Z889,(R u70 Z1935 70),(R Z2726 u61 61),Z3862⟩,⟨(R u57 Z1220 57),Z2170,(R u125 (R u121 Z3137 121) 125),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z4106,(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R Z1317 u89 89) u122 122),Z2255,Z3231⟩,⟨Z512,(R Z1531 u96 96),Z2382,Z3445⟩,⟨(R u7 Z700 7),Z1778,Z2511,Z3733⟩,⟨Z1019,(R u71 Z1993 71),Z2806,Z4018⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4124,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R (R Z1374 u89 89) u123 123),Z2271,(R u120 Z3298 120)⟩,⟨Z574,(R Z1581 u96 96),Z2409,Z3564⟩,⟨Z752,Z1836,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3769⟩,⟨(R u70 Z1095 70),(R u120 Z2051 120),Z2849,Z4051⟩⟩,⟨⟨⟨Z431,Z4142,Z431,Z431⟩,(R (R Z1423 u84 84) u96 96),Z2333,Z3335⟩,⟨Z618,Z1693,Z2432,Z3610⟩,⟨(R u65 Z821 65),(R Z1902 u69 69),Z2700,Z3825⟩,⟨(R u71 Z1146 71),(R (R Z2141 u44 44) u58 58),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4069⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4165,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1488,Z2357,Z3388⟩,⟨(R u70 Z664 70),Z1731,Z2477,Z3670⟩,⟨(R u20 Z902 20),(R u70 Z1949 70),Z2761,Z3868⟩,⟨(R u57 Z1229 57),(R (R Z2194 u44 44) u59 59),(R u125 (R u121 Z3144 121) 125),Z4089⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4111,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1322,Z2259,(R (R Z3237 u59 59) u61 61)⟩,⟨(R Z521 u67 67),Z1546,Z2387,Z3472⟩,⟨(R u71 Z714 71),Z1786,(R Z2566 u58 58),Z3742⟩,⟨Z1043,(R u71 Z2002 71),Z2821,Z4022⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4129,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1379,Z2283,(R u120 Z3307 120)⟩,⟨Z579,(R Z1585 u96 96),Z2413,Z3570⟩,⟨Z769,(R Z1850 u116 116),(R (R Z2646 u113 113) u123 123),Z3787⟩,⟨(R u70 Z1102 70),(R u57 Z2070 57),(R u120 Z2888 120),Z4056⟩⟩,⟨⟨⟨Z440,Z4147,Z440,Z440⟩,Z1428,Z2337,Z3351⟩,⟨(R Z631 u69 69),Z1704,Z2439,Z3633⟩,⟨Z845,(R u6 Z1912 6),Z2707,Z3837⟩,⟨(R u71 Z1153 71),Z2156,Z3097,Z4075⟩⟩,⟨⟨Z481,Z1500,Z2361,Z3415⟩,⟨(R u70 Z673 70),(R Z1742 u66 66),Z2484,Z3696⟩,⟨Z916,(R u7 Z1962 7),(R Z2775 u56 56),Z3876⟩,⟨Z1269,Z2205,(R u125 Z3155 125),(R (R Z4093 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4115,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1347 u59 59),Z2263,(R Z3262 u123 123)⟩,⟨Z527,Z1552,Z2392,Z3512⟩,⟨(R u71 Z723 71),(R Z1796 u67 67),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3749⟩,⟨(R u6 Z1067 6),Z2011,(R u120 Z2833 120),Z4026⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4133,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u20 Z1390 20),(R Z2301 u61 61),Z3319⟩,⟨Z599,(R u1 Z1653 1),Z2418,Z3578⟩,⟨(R (R Z789 u72 72) u96 96),Z1860,(R u52 Z2655 52),Z3805⟩,⟨(R u7 Z1120 7),(R u57 Z2078 57),(R u120 (R Z2906 u116 116) 120),Z4061⟩⟩,⟨⟨⟨Z451,Z4152,Z451,Z451⟩,(R Z1450 u61 61),Z2342,Z3375⟩,⟨(R u6 Z641 6),(R Z1717 u2 2),(R Z2460 u44 44),Z3642⟩,⟨Z863,(R u6 Z1921 6),(R Z2721 u61 61),Z3858⟩,⟨(R u20 Z1164 20),(R (R Z2166 u105 105) u122 122),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4079⟩⟩,⟨⟨(R Z495 u3 3),Z1514,Z2368,Z3425⟩,⟨(R u70 Z679 70),Z1751,(R u57 Z2490 57),Z3712⟩,⟨Z942,(R u7 Z1971 7),(R u120 Z2783 120),Z3880⟩,⟨(R Z1292 u58 58),(R (R Z2220 u105 105) u123 123),(R (R Z3181 u58 58) u61 61),(R (R Z4097 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458783 ok2458783)
