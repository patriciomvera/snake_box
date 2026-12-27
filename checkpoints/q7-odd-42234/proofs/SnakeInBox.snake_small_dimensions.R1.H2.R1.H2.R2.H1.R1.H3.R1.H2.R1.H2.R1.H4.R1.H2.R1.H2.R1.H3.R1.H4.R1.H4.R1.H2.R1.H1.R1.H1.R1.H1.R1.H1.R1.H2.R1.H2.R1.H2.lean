import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2470580 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 68726792364093) (lf 155653) (lf 155653)) (node (lf 6644097059) (lf 12080685108) (lf 6644097059) (lf 6644097059)) (lf 4228341815) (lf 12765570287955625001034)) (node (node (lf 918828892453732484) (lf 3490073) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727649128487) (lf 12080783412) (lf 57727649128487) (lf 57727649128487)) (lf 56630151012419) (lf 123710025179345)) (node (node (lf 117110136316053) (lf 3178821) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 12214288438) (lf 11879702695) (lf 11879702695)) (lf 100344827939109294114947140) (lf 66527500755045)) (node (node (lf 1946378261) (lf 3408231) (lf 1946378261) (lf 1946378261)) (node (lf 11437260579116744491030) (lf 16107143280) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 46734814781461) (lf 1080994217999302828))) (node (node (node (lf 1597587) (lf 17249009888) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 15301910628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 175926021586976) (lf 68725987057741)) (node (node (lf 1695879) (lf 3162407) (lf 1695879) (lf 1695879)) (node (lf 128104447385737) (lf 15302008932) (lf 128104447385737) (lf 128104447385737)) (lf 7896134315035445444742) (lf 6913024067)) (node (node (lf 84023517438318590189256710) (lf 3244363) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7583703085) (lf 15301640250) (lf 7583703085) (lf 7583703085)) (lf 6375989323) (lf 66528037642281)) (node (node (lf 12684861589) (lf 3441009) (lf 12684861589) (lf 12684861589)) (lf 136901614280873) (lf 990910679573102740) (lf 16040911023))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 8412526040113556504708) (lf 11275395112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1613893) (lf 6510338139)) (node (node (lf 1812111379) (lf 3178801) (lf 1812111379) (lf 1812111379)) (node (lf 4094009387) (lf 10201284632) (lf 4094009387) (lf 4094009387)) (lf 128106595147973) (lf 13134568226422339960868)) (node (node (lf 1253401) (lf 3424599) (lf 1253401) (lf 1253401)) (node (lf 3691405331) (lf 123159530176596) (lf 3691405331) (lf 3691405331)) (lf 53331750412361) (lf 136904835899593)) (node (node (lf 10805829783) (lf 3473785) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 999917878962077846) (lf 13577312604388730732592))) (node (node (node (lf 630801) (lf 3293455) (lf 630801) (lf 630801)) (node (lf 100616656707747) (lf 15033491552) (lf 100616656707747) (lf 100616656707747)) (lf 117111747289283) (lf 123710025162911)) (node (node (lf 29139004497941) (lf 3391803) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218149) (lf 126455112319016) (lf 15906218149) (lf 15906218149)) (lf 50033081278531) (lf 13208364209916567371846)) (node (node (lf 7969714099905612644488) (lf 3375457) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 103915996881045) (lf 16107044954) (lf 103915996881045) (lf 103915996881045)) (lf 8265082710607389065360) (lf 68727060930661)) (node (node (lf 87046200935750735069642768) (lf 3473791) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723570810909) (lf 119311307448473) (lf 2039929)))) (node (node (node (node (lf 548871) (lf 1711436585126035516) (lf 548871) (lf 548871)) (node (lf 11476967587) (lf 1089594) (lf 11476967587) (lf 11476967587)) (lf 4228309023) (lf 1810525)) (node (node (lf 253959) (lf 3244315) (lf 253959) (lf 253959)) (node (lf 10920940892388331929636) (lf 1187898) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 98531217785703672605851654) (lf 141302345474265)) (node (node (lf 7822230220957683957892) (lf 3162439) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226795) (lf 12214550582) (lf 12819226795) (lf 12819226795)) (lf 14027432133) (lf 62129454243913)) (node (node (lf 4093911069) (lf 3539303) (lf 4093911069) (lf 4093911069)) (lf 104465954168998) (lf 1531270608053633044) (lf 62129856897071))) (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 16107217008) (lf 99517145063587) (lf 99517145063587)) (lf 5033730115) (lf 105180088500219139439820828)) (node (node (lf 927837191354318982) (lf 3309863) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560081976655523119240) (lf 16107315312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120453701) (lf 59930430972003)) (node (node (lf 118207768879251) (lf 3178833) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030849705) (lf 1015866) (lf 132503030849705) (lf 132503030849705)) (lf 7449862223) (lf 136904835916005)) (node (node (lf 1302559) (lf 3539313) (lf 1302559) (lf 1302559)) (lf 1116994424628740264) (lf 52232641372183) (lf 62129856946257))) (node (node (node (lf 1630343) (lf 3211529) (lf 1630343) (lf 1630343)) (node (lf 30239321546787) (lf 12214919222) (lf 30239321546787) (lf 30239321546787)) (lf 55530505150531) (lf 53332690001951)) (node (node (lf 3422740499) (lf 3391797) (lf 3422740499) (lf 3422740499)) (node (lf 7315267629) (lf 131951596797976) (lf 7315267629) (lf 7315267629)) (lf 119311039013061) (lf 130307497435301)) (node (node (lf 18143619751945) (lf 3359067) (lf 18143619751945) (lf 18143619751945)) (node (lf 33538661834789) (lf 136353669906516) (lf 33538661834789) (lf 33538661834789)) (lf 62127843418185) (lf 136905372803241)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (lf 8389107771) (lf 136903762043093) (lf 132507191877809))) (node (node (node (lf 368669) (lf 3195157) (lf 368669) (lf 368669)) (node (lf 127005875314855) (lf 15436144742) (lf 127005875314855) (lf 127005875314855)) (lf 125908377215173) (lf 122609909481630)) (node (node (lf 83417800140907063963435012) (lf 3350935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719403) (lf 100067638165556) (lf 3288719403) (lf 3288719403)) (lf 13758980291) (lf 131407277777095)) (node (node (lf 7969822190145161560200) (lf 3490145) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103366241058964) (lf 126458870415456) (lf 103366241058964) (lf 103366241058964)) (lf 5839167571) (lf 68727060930605)) (node (node (lf 123705863938201) (lf 1105925) (lf 123705863938201) (lf 123705863938201)) (lf 12685050012) (lf 136904298930329) (lf 25233924200)))) (node (node (node (node (lf 9518817198302440767492) (lf 25636487262) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29139809902627) (lf 14228168788) (lf 29139809902627) (lf 29139809902627)) (lf 4228358193) (lf 51133398294605)) (node (node (lf 647199) (lf 3178785) (lf 647199) (lf 647199)) (node (lf 97318121824421) (lf 14228267092) (lf 97318121824421) (lf 97318121824421)) (lf 127007083520195) (lf 8302034753247350751392)) (node (node (lf 47830433718291) (lf 3375433) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040583343) (lf 131953610063926) (lf 16040583343) (lf 16040583343)) (lf 15906480325) (lf 57731273269289)) (node (node (lf 6241624093) (lf 3309933) (lf 6241624093) (lf 6241624093)) (lf 104465886920854) (lf 121510599237781) (lf 7449927727))) (node (node (node (lf 1122437) (lf 3252619) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 1089660) (lf 125906229436579) (lf 125906229436579)) (lf 5570617411) (lf 123709890928797)) (node (node (lf 401425) (lf 3457321) (lf 401425) (lf 401425)) (node (lf 1400875) (lf 1187964) (lf 1400875) (lf 1400875)) (lf 44535120437257) (lf 55531981545509)) (node (node (lf 100615985488019) (lf 3375445) (lf 100615985488019) (lf 100615985488019)) (node (lf 1080961229026295952) (lf 123158724870216) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 16040730831) (lf 132506789404873)) (node (node (lf 6375612447) (lf 3473779) (lf 6375612447) (lf 6375612447)) (lf 34638710399003) (lf 1540282755446259734) (lf 62129722695729))) (node (node (node (lf 79791760533807327459983364) (lf 3244301) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540153895) (lf 13422878792) (lf 56628540153895) (lf 56628540153895)) (lf 55531042054213) (lf 6376087639)) (node (node (lf 82814444134824463330082835) (lf 3522869) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686315) (lf 100066832859176) (lf 11879686315) (lf 11879686315)) (lf 8560262142083443769540) (lf 129757741613220)) (node (node (lf 1261025489527685128) (lf 3178845) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1387141674136125476) (lf 125358687682646) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 101553901283135817486237712) (lf 9150666052579047833768)) (node (node (lf 8191210140627843104918) (lf 3441021) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723570860077) (lf 123709622509721) (lf 8892402629997261095088))) (node (node (node (lf 1286289) (lf 3211543) (lf 1286289) (lf 1286289)) (node (lf 127005875364007) (lf 16644104312) (lf 127005875364007) (lf 127005875364007)) (lf 8412670172895966150788) (lf 53332555735073)) (node (node (lf 86321931657363) (lf 3473729) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154468903) (lf 117659824472116) (lf 3154468903) (lf 3154468903)) (lf 5167996997) (lf 130857454854342)) (node (node (lf 50031738740763) (lf 3260771) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307680279) (lf 126459138850916) (lf 34638307680279) (lf 34638307680279)) (lf 6107619411) (lf 13429788193594314162220)) (node (node (lf 1008894837687255184) (lf 1187845) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4228341807) (lf 9150593986187843240088) (lf 141303956054201)))) (node (node (node (node (lf 1204359) (lf 210014103650366) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 1089626) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969645944864) (lf 68725718605853)) (node (node (lf 1433745) (lf 3178789) (lf 1433745) (lf 1433745)) (node (lf 101716705222823) (lf 1187930) (lf 101716705222823) (lf 101716705222823)) (lf 118211393151171) (lf 9445746396616225063072)) (node (node (lf 47830836371475) (lf 3490121) (lf 47830836371475) (lf 47830836371475)) (node (lf 62125695688745) (lf 14227767354) (lf 62125695688745) (lf 62125695688745)) (lf 5436465223) (lf 66527500738633)) (node (node (lf 14832345243) (lf 3309935) (lf 14832345243) (lf 14832345243)) (lf 101717107875993) (lf 990910679573102740) (lf 16175194287))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 1187975) (lf 125906229502117) (lf 125906229502117)) (lf 13356277955) (lf 121510263619740)) (node (node (lf 1450129) (lf 3195179) (lf 1450129) (lf 1450129)) (node (lf 95669055742114) (lf 10201022488) (lf 95669055742114) (lf 95669055742114)) (lf 12101532526851584983048) (lf 13134568226422340206660)) (node (node (lf 6715326495144419672198) (lf 3490133) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557187619) (lf 136352864600136) (lf 3557187619) (lf 3557187619)) (lf 14966972615) (lf 128108608430249)) (node (node (lf 4228112407) (lf 3375481) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051482) (lf 122609976533143) (lf 13577312605488510992432))) (node (node (node (lf 7379382255801213173892) (lf 3162383) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88858040197222780681601030) (lf 14362402902) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97926681115943859833552900) (lf 6376054863)) (node (node (lf 1220629) (lf 3473719) (lf 1220629) (lf 1220629)) (node (lf 11879686309) (lf 117659019165736) (lf 11879686309) (lf 11879686309)) (lf 8560262142083443769480) (lf 61029942616135)) (node (node (lf 88520954929289) (lf 3162463) (lf 88520954929289) (lf 88520954929289)) (node (lf 1387141674136010772) (lf 14362312790) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 123709085556937) (lf 1941707)) (node (node (lf 6509830175) (lf 3359103) (lf 6509830175) (lf 6509830175)) (lf 8389107765) (lf 123709622493385) (lf 811091))) (node (node (node (lf 1417349) (lf 3375385) (lf 1417349) (lf 1417349)) (node (lf 1384489) (lf 10201735192) (lf 1384489) (lf 1384489)) (lf 47834058006599) (lf 1585320401457250336)) (node (node (lf 117108525670547) (lf 3359043) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468967) (lf 126455917625396) (lf 7449468967) (lf 7449468967)) (lf 7315529805) (lf 1071984270166769830)) (node (node (lf 87421711769747) (lf 3457381) (lf 87421711769747) (lf 87421711769747)) (node (lf 1396149973036711974) (lf 131956831289446) (lf 1396149973036711974) (lf 1396149973036711974)) (lf 6107586579) (lf 15906676941)) (node (node (lf 3422855203) (lf 10201636888) (lf 3422855203) (lf 3422855203)) (lf 4228309023) (lf 52233044189267) (lf 140754200232120))))) (node (node (node (node (node (lf 286725) (lf 208915598770268) (lf 286725) (lf 286725)) (node (lf 3422904355) (lf 12214255621) (lf 3422904355) (lf 3422904355)) (lf 4228341807) (lf 12765570287955625000986)) (node (node (lf 253969) (lf 3522841) (lf 253969) (lf 253969)) (node (lf 26940786647049) (lf 12214255633) (lf 26940786647049) (lf 26940786647049)) (lf 56630687883331) (lf 141302345490649)) (node (node (lf 117110136348821) (lf 3195205) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 109963377180726) (lf 12819243183) (lf 12819243183)) (lf 14027432139) (lf 57731273498697)) (node (node (lf 4093878299) (lf 3424615) (lf 4093878299) (lf 4093878299)) (node (lf 105015777091735) (lf 16644014200) (lf 105015777091735) (lf 105015777091735)) (lf 51132995510293) (lf 1957999))) (node (node (node (lf 1597603) (lf 17248944352) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 15435874309) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 175925887369248) (lf 68725987057693)) (node (node (lf 1433759) (lf 3211559) (lf 1433759) (lf 1433759)) (node (lf 101716705222793) (lf 15435874321) (lf 101716705222793) (lf 101716705222793)) (lf 8486430125394151096454) (lf 6913024035)) (node (node (lf 84023517546404981246148614) (lf 3260747) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7583703081) (lf 15435874362) (lf 7583703081) (lf 7583703081)) (lf 7449731147) (lf 62129453998121)) (node (node (lf 14832345237) (lf 3457393) (lf 14832345237) (lf 14832345237)) (lf 136901614280857) (lf 1761367) (lf 1080995317645164718))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 8412526040113757855876) (lf 12080021511) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 46734143692867) (lf 53332690034719)) (node (node (lf 3422724115) (lf 3211569) (lf 3422724115) (lf 3422724115)) (node (lf 7315234859) (lf 123155503644696) (lf 7315234859) (lf 7315234859)) (lf 119311039013063) (lf 130307766132933)) (node (node (lf 18143619768341) (lf 3473751) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840803) (lf 125358553464916) (lf 3959840803) (lf 3959840803)) (lf 62127843434569) (lf 136904835899561)) (node (node (lf 12819112095) (lf 3506553) (lf 12819112095) (lf 12819112095)) (lf 4094124085) (lf 122060220711062) (lf 141303419363565))) (node (node (node (lf 237573) (lf 3326223) (lf 237573) (lf 237573)) (node (lf 127004935774371) (lf 15301640199) (lf 127004935774371) (lf 127004935774371)) (lf 125908377182403) (lf 123160269340878)) (node (node (lf 46731190542357) (lf 3440955) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906349229) (lf 131952670539816) (lf 15906349229) (lf 15906349229)) (lf 1486230763086635074) (lf 13208364209916567371814)) (node (node (lf 7969822190145161576596) (lf 3408225) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 103366442524836) (lf 16643981402) (lf 103366442524836) (lf 103366442524836)) (lf 8855378520966094717072) (lf 62129722662989)) (node (node (lf 88521357631641) (lf 3506559) (lf 88521357631641) (lf 88521357631641)) (lf 95509714816837451367415836) (lf 136903762026649) (lf 25233924200)))) (node (node (node (node (lf 286739) (lf 1711436585126035516) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 13422362629) (lf 11476983971) (lf 11476983971)) (lf 12819284142) (lf 53332555817045)) (node (node (lf 385031) (lf 3277083) (lf 385031) (lf 385031)) (node (lf 10920940888539839889416) (lf 13422362641) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 98531217821735768159698950) (lf 141302345474257)) (node (node (lf 7822230220957885309060) (lf 3211591) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452267) (lf 123157516910646) (lf 16040452267) (lf 16040452267)) (lf 14832771277) (lf 62129454243881)) (node (node (lf 6241394717) (lf 3178861) (lf 6241394717) (lf 6241394717)) (lf 104465954168982) (lf 12544200348022960848916) (lf 7584211023))) (node (node (node (lf 172037) (lf 3195139) (lf 172037) (lf 172037)) (node (lf 125905424130211) (lf 16643981317) (lf 125905424130211) (lf 125905424130211)) (lf 5570601027) (lf 105181121531399715726983196)) (node (node (lf 1187857) (lf 3375401) (lf 1187857) (lf 1187857)) (node (lf 8560118005452542083208) (lf 16643981329) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 40136939708425) (lf 57731139264549)) (node (node (lf 100615985504407) (lf 3211601) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833321) (lf 116561655005256) (lf 132503030833321) (lf 132503030833321)) (lf 14027448523) (lf 128108608659657)) (node (node (lf 2214846491) (lf 3359091) (lf 2214846491) (lf 2214846491)) (lf 1116994424628740248) (lf 1540282755446358086) (lf 62129856946225))) (node (node (node (lf 1122313) (lf 3227913) (lf 1122313) (lf 1122313)) (node (lf 56627600613411) (lf 475143) (lf 56627600613411) (lf 56627600613411)) (lf 55531042021443) (lf 6510338127)) (node (node (lf 5570224147) (lf 3424565) (lf 5570224147) (lf 5570224147)) (node (lf 4094009381) (lf 136349643374616) (lf 4094009381) (lf 4094009381)) (lf 128107668906181) (lf 129757943210180)) (node (node (lf 10330320810210796666888) (lf 3391835) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33538661834773) (lf 14228095060) (lf 33538661834773) (lf 33538661834773)) (lf 62128917192781) (lf 132506789159081)) (node (node (lf 12819095703) (lf 3375485) (lf 12819095703) (lf 12819095703)) (lf 33539064504365) (lf 119311441764505) (lf 141303419347153))) (node (node (node (lf 630813) (lf 3227925) (lf 630813) (lf 630813)) (node (lf 100617059360931) (lf 16107044871) (lf 100617059360931) (lf 100617059360931)) (lf 125908377247941) (lf 1843297)) (node (node (lf 83418980732527781374738436) (lf 3375425) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719399) (lf 12080070708) (lf 3288719399) (lf 3288719399)) (lf 113263389532354) (lf 131407277777063)) (node (node (lf 1269787) (lf 3514795) (lf 1269787) (lf 1269787)) (node (lf 846777897163456660) (lf 131956428636256) (lf 846777897163456660) (lf 846777897163456660)) (lf 6107603027) (lf 68726792429645)) (node (node (lf 725166411895472272) (lf 1089543) (lf 725166411895472272) (lf 725166411895472272)) (lf 12684984476) (lf 136903761928345) (lf 25233924200)))) (node (node (node (node (lf 1204357) (lf 25636487230) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 14362001413) (lf 55528088969251) (lf 55528088969251)) (lf 4228358177) (lf 68725718605909)) (node (node (lf 647215) (lf 3211553) (lf 647215) (lf 647215)) (node (lf 101716168335525) (lf 14362001425) (lf 101716168335525) (lf 101716168335525)) (lf 118211393167559) (lf 9445746397716005191840)) (node (node (lf 30238650343447) (lf 3408201) (lf 30238650343447) (lf 30238650343447)) (node (lf 8781505959783715651750) (lf 136351656640566) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906611405) (lf 66528037642341)) (node (node (lf 85837127663781805736280084) (lf 3342701) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 101717107974313) (lf 119311307415701) (lf 13503521126143398363182))) (node (node (node (lf 1220741) (lf 3260675) (lf 1220741) (lf 1220741)) (node (lf 99517413531813) (lf 139271) (lf 99517413531813) (lf 99517413531813)) (lf 6644359235) (lf 123160135106764)) (node (node (lf 663569) (lf 3506473) (lf 663569) (lf 663569)) (node (lf 1342097980676988962) (lf 92369177608216) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 12101532530700077023300) (lf 59930430971941)) (node (node (lf 118208171532435) (lf 3391829) (lf 118208171532435) (lf 118208171532435)) (node (lf 1080961228892078224) (lf 125357748158536) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 13893198023) (lf 132506789404841)) (node (node (lf 2080595991) (lf 3506547) (lf 2080595991) (lf 2080595991)) (lf 33539064487963) (lf 12617996332616565440534) (lf 62129722499121))) (node (node (node (lf 79791760605864921497911300) (lf 3260685) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628003266595) (lf 14227767303) (lf 56628003266595) (lf 56628003266595)) (lf 55531042086981) (lf 52232909938719)) (node (node (lf 10134659219) (lf 3359031) (lf 10134659219) (lf 10134659219)) (node (lf 11611234469) (lf 11274764328) (lf 11611234469) (lf 11611234469)) (lf 7969930299079227113608) (lf 1062977070777794724)) (node (node (lf 1261025489527668744) (lf 3195229) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1387141674136125460) (lf 126458199326806) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 101553901350691461298487312) (lf 9150666052578913616040)) (node (node (lf 1318945) (lf 3473789) (lf 1318945) (lf 1318945)) (lf 68723570860061) (lf 136903762043081) (lf 9445818464107209818288))) (node (node (node (lf 1417361) (lf 3227927) (lf 1417361) (lf 1417361)) (node (lf 6715398561535624495238) (lf 1015815) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1630279) (lf 1585320401457348688)) (node (node (lf 99516071190675) (lf 3506497) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228243499) (lf 12080332852) (lf 4228243499) (lf 4228243499)) (lf 7315497035) (lf 130857454854310)) (node (node (lf 50031738707987) (lf 3375461) (lf 50031738707987) (lf 50031738707987)) (node (lf 30239992635415) (lf 131956697071716) (lf 30239992635415) (lf 30239992635415)) (lf 5839151171) (lf 16175177957)) (node (node (lf 1335331) (lf 1089553) (lf 1335331) (lf 1335331)) (lf 4228341791) (lf 9150562459341049888920) (lf 136904835801273)))) (node (node (node (node (lf 1335431) (lf 210014103650366) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 15033171973) (lf 55528894308389) (lf 55528894308389)) (lf 175926021685296) (lf 53332555767885)) (node (node (lf 1695889) (lf 3195173) (lf 1695889) (lf 1695889)) (node (lf 128104447402121) (lf 15033171985) (lf 128104447402121) (lf 128104447402121)) (lf 127007486173379) (lf 6913040483)) (node (node (lf 47832446984211) (lf 3539273) (lf 47832446984211) (lf 47832446984211)) (node (lf 7583703087) (lf 14362001466) (lf 7583703087) (lf 7583703087)) (lf 6376005711) (lf 66527500738601)) (node (node (lf 10805813397) (lf 3342703) (lf 10805813397) (lf 10805813397)) (lf 136901614297257) (lf 120960776315028) (lf 132507192058063))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 6641602578041397330052) (lf 10200743943) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 13624713411) (lf 1826911)) (node (node (lf 1712273) (lf 3244331) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 109961363914776) (lf 1417261) (lf 1417261)) (lf 12101532530700077023240) (lf 13134568226422340206628)) (node (node (lf 7895918115861830975622) (lf 3539285) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3557187603) (lf 13422788680) (lf 3557187603) (lf 3557187603)) (lf 16040714439) (lf 136905372803301)) (node (node (lf 6375596055) (lf 3408249) (lf 6375596055) (lf 6375596055)) (lf 11584834534455803985946) (lf 122060287959238) (lf 111225344864161882050265136))) (node (node (node (lf 7379454313395251101828) (lf 3211535) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811084653856798556166) (lf 737287) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 112713432342723) (lf 6376054815)) (node (node (lf 29138736029715) (lf 3506487) (lf 29138736029715) (lf 29138736029715)) (node (lf 12685025453) (lf 11275026472) (lf 12685025453) (lf 12685025453)) (lf 8560262142083443753096) (lf 61029942616103)) (node (node (lf 101715631349911) (lf 3244383) (lf 101715631349911) (lf 101715631349911)) (node (lf 103916265447589) (lf 15033172058) (lf 103916265447589) (lf 103916265447589)) (lf 132505178579145) (lf 1941675)) (node (node (lf 2214830105) (lf 3383707) (lf 2214830105) (lf 2214830105)) (lf 8389107757) (lf 136904298930389) (lf 811059))) (node (node (node (lf 1417373) (lf 3408153) (lf 1417373) (lf 1417373)) (node (lf 26940786663461) (lf 11274616849) (lf 26940786663461) (lf 26940786663461)) (lf 56630151028807) (lf 1585320401323032608)) (node (node (lf 117110136283283) (lf 3391811) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449600047) (lf 131953475846196) (lf 7449600047) (lf 7449600047)) (lf 6241755205) (lf 130857387475110)) (node (node (lf 10604478619) (lf 3506533) (lf 10604478619) (lf 10604478619)) (node (lf 1396149973036711958) (lf 136354877866086) (lf 1396149973036711958) (lf 1396149973036711958)) (lf 1744981) (lf 15906676909)) (node (node (lf 6644080675) (lf 11274616837) (lf 6644080675) (lf 6644080675)) (lf 516151) (lf 52233044189211) (lf 136904768684216))))) (node (node (node (node (node (lf 155655) (lf 208915598770236) (lf 155655) (lf 155655)) (node (lf 6644129827) (lf 12214902838) (lf 6644129827) (lf 6644129827)) (lf 4228341791) (lf 12765561280206010400794)) (node (node (lf 385041) (lf 3162395) (lf 385041) (lf 385041)) (node (lf 57727649128485) (lf 12215001142) (lf 57727649128485) (lf 57727649128485)) (lf 56630687948871) (lf 141302345490641)) (node (node (lf 6641530511650192507012) (lf 3227973) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 116560447045686) (lf 16040468655) (lf 16040468655)) (lf 13758980293) (lf 57731273498665)) (node (node (lf 6241361947) (lf 3457383) (lf 6241361947) (lf 6241361947)) (lf 101717107859607) (lf 1531274456545771588) (lf 7584211047))) (node (node (node (lf 873787397950718084) (lf 141303889133792) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044227608580) (lf 15436128358) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 1597507) (lf 68725718556749)) (node (node (lf 1695903) (lf 3227943) (lf 1695903) (lf 1695903)) (node (lf 6789194545579406164104) (lf 15436226662) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8486466157489704943750) (lf 13060754226330580041762)) (node (node (lf 84023517546408279781031942) (lf 3342667) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 91882494582086001678942224) (lf 16107044922) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6375989319) (lf 66527500509225)) (node (node (lf 14832607389) (lf 3482023) (lf 14832607389) (lf 14832607389)) (lf 136901614182553) (lf 52232641470535) (lf 1974385))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 12080701492) (lf 1368103) (lf 1368103)) (lf 55530236715075) (lf 53332690001999)) (node (node (lf 5570207763) (lf 3309873) (lf 5570207763) (lf 5570207763)) (node (lf 3288703013) (lf 125354526933016) (lf 3288703013) (lf 3288703013)) (lf 128107132035271) (lf 130307766132901)) (node (node (lf 13745439023113) (lf 3490135) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959840787) (lf 126458065109076) (lf 3959840787) (lf 3959840787)) (lf 62128917192783) (lf 128108474212521)) (node (node (lf 14966595743) (lf 3539321) (lf 14966595743) (lf 14966595743)) (lf 4094124077) (lf 123709622509781) (lf 141303419363537))) (node (node (node (lf 368645) (lf 3424531) (lf 368645) (lf 368645)) (node (lf 100617059377319) (lf 15301927012) (lf 100617059377319) (lf 100617059377319)) (lf 117111747322053) (lf 123160269340830)) (node (node (lf 46732801155093) (lf 3522875) (lf 46732801155093) (lf 46732801155093)) (node (lf 8707709976289488486564) (lf 136350717116456) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1486237360290627659) (lf 13208337187768711561254)) (node (node (lf 7969822186296669536392) (lf 3440993) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 103366442524820) (lf 1015898) (lf 103366442524820) (lf 103366442524820)) (lf 8855446076609906966672) (lf 62129722662957)) (node (node (lf 123705863954589) (lf 3539327) (lf 123705863954589) (lf 123705863954589)) (lf 103915929829532) (lf 136904298930377) (lf 25233924200)))) (node (node (node (node (lf 548883) (lf 1711436585126035516) (lf 548883) (lf 548883)) (node (lf 93469629776035) (lf 13422862408) (lf 93469629776035) (lf 93469629776035)) (lf 12819284126) (lf 53332555817037)) (node (node (lf 647175) (lf 3522845) (lf 647175) (lf 647175)) (node (lf 10920940892388331929608) (lf 13422960712) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 113812943986883) (lf 141302345474209)) (node (node (lf 1237015) (lf 3227975) (lf 1237015) (lf 1237015)) (node (lf 12819226791) (lf 125356540198966) (lf 12819226791) (lf 12819226791)) (lf 15906513101) (lf 66527500755017)) (node (node (lf 4093878293) (lf 3195245) (lf 4093878293) (lf 4093878293)) (lf 101167352037526) (lf 1531274456545656852) (lf 7584210991))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 16644087928) (lf 99517413499043) (lf 99517413499043)) (lf 6644342851) (lf 105181121531399715726917660)) (node (node (lf 139273) (lf 3408169) (lf 139273) (lf 139273)) (node (lf 8560118009301034123400) (lf 16644186232) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 44535120453641) (lf 59930162520133)) (node (node (lf 118208171548823) (lf 3260753) (lf 118208171548823) (lf 118208171548823)) (node (lf 797232803100295312) (lf 117661166649416) (lf 797232803100295312) (lf 797232803100295312)) (lf 14027448519) (lf 128108608659625)) (node (node (lf 2214846487) (lf 3391859) (lf 2214846487) (lf 2214846487)) (lf 1116994424628641944) (lf 1540282755446358038) (lf 62129856913457))) (node (node (node (lf 40134926082057) (lf 3178765) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724216359) (lf 1105978) (lf 30239724216359) (lf 30239724216359)) (lf 46734412161093) (lf 6510338079)) (node (node (lf 3422773267) (lf 3473717) (lf 3422773267) (lf 3422773267)) (node (lf 7315234853) (lf 10201563160) (lf 7315234853) (lf 7315234853)) (lf 119310502109321) (lf 129757943210148)) (node (node (lf 1261025489527685140) (lf 3440987) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 29140480991253) (lf 14362034262) (lf 29140480991253) (lf 29140480991253)) (lf 62128917192777) (lf 136904835670185)) (node (node (lf 14966579351) (lf 3391869) (lf 14966579351) (lf 14966579351)) (lf 33539064504349) (lf 123709622509769) (lf 9445818464107210014928))) (node (node (node (lf 630829) (lf 3277077) (lf 630829) (lf 630829)) (node (lf 127005338427555) (lf 16107233392) (lf 127005338427555) (lf 127005338427555)) (lf 7822338331541218279556) (lf 53332690051153)) (node (node (lf 83418980840616371454885892) (lf 3408193) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4228259887) (lf 109963242962996) (lf 4228259887) (lf 4228259887)) (lf 1679437) (lf 128108608413863)) (node (node (lf 50029859676187) (lf 3539297) (lf 50029859676187) (lf 50029859676187)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (lf 5704933443) (lf 68726792429613)) (node (node (lf 1008894837821505680) (lf 1106053) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1564735) (lf 9150593986187843240136) (lf 141303956185305)))) (node (node (node (node (lf 1335429) (lf 25636356158) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 14362386518) (lf 55528894275619) (lf 55528894275619)) (lf 4228259873) (lf 51133398294557)) (node (node (lf 9961593105864873607174) (lf 3277089) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 14362484822) (lf 92919941079177) (lf 92919941079177)) (lf 127007486189767) (lf 9445746397716005126304)) (node (node (lf 47830836387863) (lf 3424585) (lf 47830836387863) (lf 47830836387863)) (node (lf 1450033) (lf 12214829110) (lf 1450033) (lf 1450033)) (lf 1695823) (lf 62129454227529)) (node (node (lf 10537361557) (lf 3162479) (lf 10537361557) (lf 10537361557)) (lf 101717107974297) (lf 121510330671253) (lf 16175194343))) (node (node (node (lf 1351813) (lf 3285391) (lf 1351813) (lf 1351813)) (node (lf 125905692598437) (lf 1187847) (lf 125905692598437) (lf 125905692598437)) (lf 6644392003) (lf 123160135106716)) (node (node (lf 1187977) (lf 3522857) (lf 1187977) (lf 1187977)) (node (lf 11611234467) (lf 98966247473176) (lf 11611234467) (lf 11611234467)) (lf 12101424440460528091144) (lf 57731139018789)) (node (node (lf 118209782145171) (lf 3424597) (lf 118209782145171) (lf 118209782145171)) (node (lf 3691421747) (lf 126457259802696) (lf 3691421747) (lf 3691421747)) (lf 14966972619) (lf 136904835915977)) (node (node (lf 4228112411) (lf 3539315) (lf 4228112411) (lf 4228112411)) (lf 34638576115739) (lf 122610110881991) (lf 62129454063665))) (node (node (node (lf 110512261243017) (lf 3293453) (lf 110512261243017) (lf 110512261243017)) (node (lf 56628540137507) (lf 14228185172) (lf 56628540137507) (lf 56628540137507)) (lf 97926090784102505085681668) (lf 6376087631)) (node (node (lf 10403094675) (lf 3408183) (lf 10403094675) (lf 10403094675)) (node (lf 12684992683) (lf 109962437656616) (lf 12684992683) (lf 12684992683)) (lf 8560226109437932765320) (lf 1892455)) (node (node (lf 101715094462613) (lf 3277149) (lf 101715094462613) (lf 101715094462613)) (node (lf 1387137825643986964) (lf 131955757547606) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 132505178595529) (lf 1958125)) (node (node (lf 2214846489) (lf 3506557) (lf 2214846489) (lf 2214846489)) (lf 4094074925) (lf 119311441666201) (lf 9445818464106941382832))) (node (node (node (lf 1679505) (lf 3277079) (lf 1679505) (lf 1679505)) (node (lf 8486285992611741450374) (lf 1106044) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 47833655337027) (lf 1585320401457348640)) (node (node (lf 117108257235091) (lf 3522881) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449468971) (lf 123157382692916) (lf 7449468971) (lf 7449468971)) (lf 5436448837) (lf 1071984270166769830)) (node (node (lf 10404224882845128286226) (lf 3391845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 34638307581975) (lf 136354743648356) (lf 34638307581975) (lf 34638307581975)) (lf 5839151123) (lf 16175177933)) (node (node (lf 2617548835) (lf 1187973) (lf 2617548835) (lf 2617548835)) (lf 516155) (lf 9150593986187843141784) (lf 140754200363224)))) (node (node (node (node (lf 1597575) (lf 141303956250849) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 15033475168) (lf 55528894341157) (lf 55528894341157)) (lf 175926021685280) (lf 68725987057749)) (node (node (lf 1302663) (lf 3227941) (lf 1302663) (lf 1302663)) (node (lf 101716705222821) (lf 15033573472) (lf 101716705222821) (lf 101716705222821)) (lf 127008023044291) (lf 6778806339)) (node (node (lf 47832447049751) (lf 3162443) (lf 47832447049751) (lf 47832447049751)) (node (lf 3288703017) (lf 737338) (lf 3288703017) (lf 3288703017)) (lf 7449747535) (lf 57731139051561)) (node (node (lf 12684894365) (lf 3375473) (lf 12684894365) (lf 12684894365)) (lf 136901614297241) (lf 118761551593620) (lf 132507192058031))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 8412490009117514285188) (lf 10201653272) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13624729795) (lf 53332690034775)) (node (node (lf 1204243) (lf 3309867) (lf 1204243) (lf 1204243)) (node (lf 3288703019) (lf 116558433779736) (lf 3288703019) (lf 3288703019)) (lf 12101532530700077006856) (lf 13134550210374361710628)) (node (node (lf 7896026205551489900678) (lf 3359063) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959873587) (lf 117661971955796) (lf 3959873587) (lf 3959873587)) (lf 16040845519) (lf 132506789388489)) (node (node (lf 6375858207) (lf 3424633) (lf 6375858207) (lf 6375858207)) (lf 11584825526706189451290) (lf 122060287959190) (lf 13577312605488510795824))) (node (node (node (lf 237585) (lf 3244303) (lf 237585) (lf 237585)) (node (lf 88859811120685952352403462) (lf 1106010) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 117111478853827) (lf 105784551419033653416149022)) (node (node (lf 46730922074131) (lf 3522871) (lf 46730922074131) (lf 46730922074131)) (node (lf 15906250925) (lf 123156577386536) (lf 15906250925) (lf 15906250925)) (lf 1663051) (lf 61029808365607)) (node (node (lf 119307817394327) (lf 3318163) (lf 119307817394327) (lf 119307817394327)) (node (lf 103916265447573) (lf 15301640282) (lf 103916265447573) (lf 103916265447573)) (lf 132506252353741) (lf 130857723052202)) (node (node (lf 6509830173) (lf 3408255) (lf 6509830173) (lf 6509830173)) (lf 8389107741) (lf 123709622493337) (lf 679987))) (node (node (node (lf 1679517) (lf 3424537) (lf 1679517) (lf 1679517)) (node (lf 22542605918217) (lf 11275477032) (lf 22542605918217) (lf 22542605918217)) (lf 56630687899719) (lf 123710025212113)) (node (node (lf 99516339658901) (lf 3457347) (lf 99516339658901) (lf 99516339658901)) (node (lf 91277957943850287122169894) (lf 136351522422836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7315497029) (lf 1908841)) (node (node (lf 1286173) (lf 3539301) (lf 1286173) (lf 1286173)) (node (lf 1396146124410372118) (lf 15436054630) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 51132995625029) (lf 132507057823949)) (node (node (lf 2886000675) (lf 11275378728) (lf 2886000675) (lf 2886000675)) (lf 516143) (lf 51133398278171) (lf 1153058409375531192))))) (node (node (node (node (node (lf 286727) (lf 208915598639164) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 475141) (lf 11208532131) (lf 11208532131)) (lf 4228309039) (lf 12765570287405265141786)) (node (node (lf 647185) (lf 3195163) (lf 647185) (lf 647185)) (node (lf 10920688686960707141640) (lf 475153) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 98530627489893313900199942) (lf 141302345490593)) (node (node (lf 7822122132367603810436) (lf 3342661) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 117659958689846) (lf 11745452199) (lf 11745452199)) (lf 14832738507) (lf 66528037642343)) (node (node (lf 2214830101) (lf 3506535) (lf 2214830101) (lf 2214830101)) (lf 105015642742935) (lf 1531274456545771540) (lf 62129856897103))) (node (node (node (lf 1089541) (lf 3162371) (lf 1089541) (lf 1089541)) (node (lf 95119098552483) (lf 16107044869) (lf 95119098552483) (lf 95119098552483)) (lf 4765294659) (lf 68725718556701)) (node (node (lf 1695919) (lf 3260711) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123428) (lf 16107044881) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1646665) (lf 1876069)) (node (node (lf 100615582834835) (lf 3457357) (lf 100615582834835) (lf 100615582834835)) (node (lf 132503030849709) (lf 16643981370) (lf 132503030849709) (lf 132503030849709)) (lf 7449731143) (lf 132506789404901)) (node (node (lf 8117414157133615939732) (lf 3506545) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 833265998702641304) (lf 47834326425623) (lf 62129856946281))) (node (node (node (lf 1368199) (lf 3178761) (lf 1368199) (lf 1368199)) (node (lf 25841275035683) (lf 12214255623) (lf 25841275035683) (lf 25841275035683)) (lf 46734412128323) (lf 6510338135)) (node (node (lf 1812127763) (lf 3375413) (lf 1812127763) (lf 1812127763)) (node (lf 4094042157) (lf 126454038577176) (lf 4094042157) (lf 4094042157)) (lf 128106595147913) (lf 128108474179749)) (node (node (lf 18143619768329) (lf 3539287) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 131955623329876) (lf 1482805) (lf 1482805)) (lf 53331750395977) (lf 136905372803273)) (node (node (lf 12819095707) (lf 3187075) (lf 12819095707) (lf 12819095707)) (lf 4094124061) (lf 119311441764553) (lf 141303419363505))) (node (node (node (lf 630789) (lf 3178773) (lf 630789) (lf 630789)) (node (lf 127005338443943) (lf 15435874311) (lf 127005338443943) (lf 127005338443943)) (lf 125907840344261) (lf 123160269275294)) (node (node (lf 46732801187861) (lf 3277117) (lf 46732801187861) (lf 46732801187861)) (node (lf 1433647) (lf 11275305000) (lf 1433647) (lf 1433647)) (lf 1486237360290619458) (lf 13208364209916567142438)) (node (node (lf 7969822190145161576584) (lf 3473761) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101167217803412) (lf 125359358771296) (lf 101167217803412) (lf 101167217803412)) (lf 8855446076609772716176) (lf 68727060930637)) (node (node (lf 123705863954585) (lf 57349) (lf 123705863954585) (lf 123705863954585)) (lf 12685050028) (lf 123709622395033) (lf 3080313)))) (node (node (node (node (lf 548899) (lf 7449862207) (lf 548899) (lf 548899)) (node (lf 1351717) (lf 14227767301) (lf 1351717) (lf 1351717)) (lf 12819218590) (lf 68725987057755)) (node (node (lf 385055) (lf 3522847) (lf 385055) (lf 385055)) (node (lf 10920940892388331913224) (lf 14227767313) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 118210990497987) (lf 9445746397716005191888)) (node (node (lf 30238247673875) (lf 3342663) (lf 30238247673875) (lf 30238247673875)) (node (lf 16040452263) (lf 126456051843126) (lf 16040452263) (lf 16040452263)) (lf 14832738501) (lf 66527500754985)) (node (node (lf 6241361941) (lf 3244397) (lf 6241361941) (lf 6241361941)) (lf 855785096552431766) (lf 121510599237829) (lf 7449927759))) (node (node (node (lf 565253) (lf 3227907) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 1015813) (lf 125905692565667) (lf 125905692565667)) (lf 5033746499) (lf 123709890928845)) (node (node (lf 270353) (lf 3424553) (lf 270353) (lf 270353)) (node (lf 8560118009301034107016) (lf 1015825) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 57729796874309) (lf 59930162520101)) (node (node (lf 118209782161559) (lf 3342673) (lf 118209782161559) (lf 118209782161559)) (node (lf 1080961229026328720) (lf 13422510152) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14966989007) (lf 136905372803303)) (node (node (lf 4228128799) (lf 3424627) (lf 4228128799) (lf 4228128799)) (lf 1116994424494424216) (lf 1540278906820018198) (lf 62129856716849))) (node (node (node (lf 79790579942186610048679940) (lf 3195149) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628003282983) (lf 13422362631) (lf 56628003282983) (lf 56628003282983)) (lf 55530505183301) (lf 52232909938767)) (node (node (lf 5570256915) (lf 3506485) (lf 5570256915) (lf 5570256915)) (node (lf 7315365933) (lf 98967321215016) (lf 7315365933) (lf 7315365933)) (lf 128106595131529) (lf 127558718357668)) (node (node (lf 1261021641035644936) (lf 3490139) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 33538661720085) (lf 123159664394326) (lf 33538661720085) (lf 33538661720085)) (lf 101553310987325458780586000) (lf 8855486620552901755048)) (node (node (lf 14966841503) (lf 3416479) (lf 14966841503) (lf 14966841503)) (lf 68723570860085) (lf 136904298930391) (lf 9445818464107210014896))) (node (node (node (lf 9887797121271134814212) (lf 3162391) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005875298467) (lf 16643981319) (lf 127005875298467) (lf 127005875298467)) (lf 8412634141899923931268) (lf 53332690051105)) (node (node (lf 83418980840616371656237060) (lf 3440961) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 7449485359) (lf 116560312827956) (lf 7449485359) (lf 7449485359)) (lf 5436448843) (lf 131407143297191)) (node (node (lf 50031738724379) (lf 3228003) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307680295) (lf 15033401440) (lf 34638307680295) (lf 34638307680295)) (lf 5704933395) (lf 13429734148748914294828)) (node (node (lf 1008894837821472912) (lf 139269) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228341815) (lf 8265118743802991411352) (lf 141303956185273)))) (node (node (node (node (lf 1597573) (lf 210014103650366) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 737285) (lf 29140078370853) (lf 29140078370853)) (lf 4094042145) (lf 68725718605901)) (node (node (lf 1302673) (lf 3326241) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 737297) (lf 128104447402149) (lf 128104447402149)) (lf 127008023060679) (lf 9445746397715736690848)) (node (node (lf 47832447000599) (lf 3457353) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288719401) (lf 13422362682) (lf 3288719401) (lf 3288719401)) (lf 5436465227) (lf 62129454227497)) (node (node (lf 12684861595) (lf 3285391) (lf 12684861595) (lf 12684861595)) (lf 136901614297269) (lf 120960776315076) (lf 16175194319))) (node (node (node (lf 1613957) (lf 3326211) (lf 1613957) (lf 1613957)) (node (lf 125906229469349) (lf 1105937) (lf 125906229469349) (lf 125906229469349)) (lf 97322144410151951708749891) (lf 123160135041180)) (node (node (lf 1319057) (lf 3162411) (lf 1319057) (lf 1319057)) (node (lf 11745452195) (lf 100065759117336) (lf 11745452195) (lf 11745452195)) (lf 99135754491495030974873608) (lf 59930162274341)) (node (node (lf 118209782210711) (lf 3473749) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959857203) (lf 131954818023496) (lf 3959857203) (lf 3959857203)) (lf 16040714443) (lf 136904835915945)) (node (node (lf 6375596059) (lf 3252619) (lf 6375596059) (lf 6375596059)) (lf 11584834534455804051498) (lf 119311441649815) (lf 13577312605488510992464))) (node (node (node (lf 6198790635083801870468) (lf 3326221) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 56628540203047) (lf 14362001415) (lf 56628540203047) (lf 56628540203047)) (lf 97926681079912863791333380) (lf 6376087583)) (node (node (lf 84672462880915) (lf 3424567) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906218155) (lf 116559507521576) (lf 15906218155) (lf 15906218155)) (lf 8560262138234951729288) (lf 61029942616163)) (node (node (lf 119307280507029) (lf 3342685) (lf 119307280507029) (lf 119307280507029)) (node (lf 11363464594523139899412) (lf 136353804124246) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 132506252353743) (lf 16040960203)) (node (node (lf 53328528793625) (lf 3539325) (lf 53328528793625) (lf 53328528793625)) (lf 4094074909) (lf 136903762043033) (lf 9445818463007429755056))) (node (node (node (lf 1286277) (lf 3326231) (lf 1286277) (lf 1286277)) (node (lf 8486322024707295297670) (lf 10200743953) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 56629748359235) (lf 12986944728738600452128)) (node (node (lf 99516339626131) (lf 3547567) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243495) (lf 125356405981236) (lf 4228243495) (lf 4228243495)) (lf 6241787981) (lf 127558852591782)) (node (node (lf 10404368998033204142098) (lf 3424613) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579116744491030) (lf 15301836900) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 6107586627) (lf 16175177901)) (node (node (lf 2885984291) (lf 10200743941) (lf 2885984291) (lf 2885984291)) (lf 4228309039) (lf 9150593986187708924056) (lf 140754200363192)))) (node (node (node (node (lf 1335443) (lf 17249009904) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 15301640197) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441185969645944864) (lf 53332555767837)) (node (node (lf 1433735) (lf 3309861) (lf 1433735) (lf 1433735)) (node (lf 97318121808009) (lf 15301640209) (lf 97318121808009) (lf 97318121808009)) (lf 127008023109831) (lf 6778806307)) (node (node (lf 84022336846697872777953286) (lf 3195211) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 62125695672361) (lf 15033172026) (lf 62125695672361) (lf 62125695672361)) (lf 5302214727) (lf 66528037642313)) (node (node (lf 14832378013) (lf 3408241) (lf 14832378013) (lf 14832378013)) (lf 101716973658265) (lf 120960574849172) (lf 16040911055))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 8412526037914533249156) (lf 11274616839) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 111063963566275) (lf 53332690034767)) (node (node (lf 1543675923) (lf 3457327) (lf 1543675923) (lf 1543675923)) (node (lf 3020251173) (lf 117657945423896) (lf 3020251173) (lf 3020251173)) (lf 114912455614661) (lf 13134568224772871192612)) (node (node (lf 7896026205551422750854) (lf 3408215) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691405347) (lf 14227816532) (lf 3691405347) (lf 3691405347)) (lf 1712209) (lf 132506789388457)) (node (node (lf 86441664369572614550798358) (lf 3449251) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 11584834533905444192282) (lf 118761685827734) (lf 13577312605488242360368))) (node (node (node (lf 368657) (lf 3260687) (lf 368657) (lf 368657)) (node (lf 96218610196643) (lf 15033171975) (lf 96218610196643) (lf 96218610196643)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 46732801122323) (lf 3359035) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992677) (lf 125355600674856) (lf 12684992677) (lf 12684992677)) (lf 50032947060803) (lf 61029808136231)) (node (node (lf 6789122479188201341064) (lf 3342687) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973625493) (lf 15435874394) (lf 101716973625493) (lf 101716973625493)) (lf 132506252353737) (lf 1941613)) (node (node (lf 6509830169) (lf 3441023) (lf 6509830169) (lf 6509830169)) (lf 68723570810925) (lf 136903762026697) (lf 203416228479026))) (node (node (node (lf 1679533) (lf 3473689) (lf 1679533) (lf 1679533)) (node (lf 26940786663433) (lf 12080021521) (lf 26940786663433) (lf 26940786663433)) (lf 47834057990211) (lf 141302345490653)) (node (node (lf 117108525703317) (lf 3490115) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 12080611380) (lf 11879702699) (lf 11879702699)) (lf 7315628109) (lf 62129454243941)) (node (node (lf 2214830107) (lf 3359079) (lf 2214830107) (lf 2214830107)) (node (lf 1396149973036613654) (lf 136355548954736) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 51132995624981) (lf 132507057823917)) (node (node (lf 3422871587) (lf 12080021509) (lf 3422871587) (lf 3422871587)) (lf 516127) (lf 52232909905947) (lf 1153058409375531192))))))
set_option maxRecDepth 524288 in
private def p2470580 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc01680290ff21fd41cd86fd0e8e1cd43a089fb144e288c50f83230d360a3c35e8d4d9a4e22b26a5c4970de131ee1348c7a9a9320446a3cc5b12c13516016802b0052054c1ac8d439a6621ea6a0c30d015134fe41e896497972f2c4ec4d3d8e5e1fd269dc3970ff134e669988ec9a6f220442089c30fcd34d628e881099db00b401486fd0e9a33b2699c9cf119134c668888109a5f15345134d2d8e1a1fa2695cc1f142d302e2e98c0a9a53244c693c9cf12e934965db88aa9a471f9c0a98d219386347e4b58880985f20545058c2f13c5317e5c6878518bd346e3fc87f50dfa1d1c39a8d1b144e288c3c288129a3b1d1c3fa4d1b805a00a44ec89df108a20f445588d705160de44fd8335074227fa68cccb1102a288c31d8d17892e170268ac4650b2d342e46989db11d5302e3fa82451816342a689c83d1379344662e8b8c9a1f2304442c9c7110934364de89bf11dd342639787491a12288a685ca230e9a342612889fa9a0f1d346334d05902a14a44094d03812a05dc42d88879392221a680c6fd005a00a4128828f14460c8c3978a2699ff00b413482371446287c67ec7610dfe300a67dccf1118d33e63f38cf798ba205267ac5ab0a4e2042679c78b102133c642289d9102933be1fa8a0699db0a2c4fd4ceb8792281a66fc02d00560f641ac88c71192337c4654ce9903a289c016802919c2338c50785db0ff61bf467289fb05160c8c673c8b1083620fc4784ce58dfa09a43a1874d1446287c5058cb108fa1a6c4f089850dc9338e017802b19a533864988933126a337e422883b107a276447689d11026106c3d5880499bb00bc016802b0052305c1cb87f90fee176c2f286fd141e282c2b48589126620ec45689130516336e25c89fb08fa09a45114cd9846e1d143664cd7938226143714cd588d60202669c5690b1133461cb838a999f20543288a16999b0f244034ccb919a0a2c664c83f1161331e2308596998b18742c64cc3893a170a660c7e9100e32fe4dd8cbd939e273265dcc5b118d32e62e487fa995f0e6c6594c15805a00ac01481df143632bc4ff833706aa232441d88ad182932be2e78c17072e0e2c1388cae996f17243fc4cb5805a00a41cb87fb0ff21bf4658828b17e72fcc4ec4cb384d20e3260fc02f0056307a658c81d10261e145134caf881e32b633085bc982b30541434cab8ba61fd2654c02d00560cd41aa8379194f2edc4634ca58c82205264dc1df1936286a651c63b0b7932864fd870f193f00b40148c2b98560a2a623cc47116132364f789e70fce26e442289d9102a204c2948c8c993b00bc01589b91376211441d89d9126616245078c9b8b8a32662de8c978c762052649cc9311a532562e285bc99272114648c9b90fcd323e42d8c8d8f220252468c84311a1322e2e78c0e9913320c4994c8786aa32164648c83907632064dd87e698ff31743f34c7d8fd226ec4e788c906a931ee1c9838c98f3210449c4c779076244c25c8c7588e616fa639c58918e325e44d2893698df24e4636c96b119d31ae4898c69939e24ca633c3a10ff531960ef8a1b0b9e1fec37983a10f0627fc517881318c70f645fe4c6197be233262fc81318bb26e462dc9db13b1316623986f698af1d8450f4c55980e26e2629c9bd18a326fc4d04c4f8c1e201a626c47b0dc1312e34d86bc9893245c623c9a51381311641488b70565310e4f7800313ce025412e885d114b26dc4524c4187860eda61fc7950de530f61db88df908a237a61dc84513721fa261cc337186f00b40158354983b125c60e4c2b985622c261ac46909b530ce61688b298631ca43fa4c2f897230b64208918985720fc4e087e89853232441d88ed0835309e2ef87f4984b12142d585290dc1308e4a089bf13bd308624b86f6921b26dc486482d812a20b442d464f8ae2193c24285aa905b20b445c82b2983f15ac2c44c1d8b8e16fa60dc7e917df2fbc4644c0d805e00a46064c198ad6283a60bc397071930560ef83231436289c609c5cf18231cbc607c81d0fe9303625c85190979302e24b87350ded302619b83cf06a1301e4ed897e980b114435e4c038d361aea600c7670ed201ba5ffc5c90b792ff619a89d913be211441e88c711d6235c1a9841d02860dea5fdc6cf0d9a14443bf808097f31b3c366851108d92fde29d831101512fd64bf8bf393b622aa5f8c97517df273c4dd4bed823a046c5d34beb9586039457a4be991b226164d2898497cf03642c34be5841e1b425f1c0d906a92f8622586b897bf20fc4bc4bdd822e0dea5edc4510b092f66128837897af2b0c5eac11701ca16b42c38bd3979624f25e8c83b11920d4a5e7c83b1266161a5e6c0df0b0d2f2e42289309793211449e85aa977b004410e8bbc978f216c5e2c06f105a213a5e1c82901be2f064138010977f00445dec06f104e271c4264bbb86f22ee64dc8bb793b6234a5dac7130d752ece42c89c712512ec62008812975f1d845d6c3d910092eae24b85ba975311445984ba784aa095c5d2c011012a20ac4e4885a9747216c04a4ba190062e7e41e89d0973b26ac4ed89b897370e640b34b99825e16fa5cbc497172b09a437b4b938e261f925c8c0fb0b392e3e1148366971b1c1c3f14b8b846e1b3a5c4caf90e0e2bea5c3cb450e0e2d1a5c2cb8516ea2dec37f8b7e970b2e145b8870716e52e16380871316f1) (ReplayFast.packedGroup 6 0x204c12282510f061bcc5114ce58c8e333a66dca0f145e0f6430e8cda99c332b46974cdd805a00ac517882307b232b4630835899b700b40158d70999f0fec40a4cb1805a00a412887110515327e3238d51193b308c2d549ef937e250248ccbd30b5520f64ed893c8003000448c883113ee043441e83a313de1fe248cc001193e1bf4086802d005220f4667881d193a289c4fd8323051e22ac48c88451416276439a8cb11445333e50d8d5113b221144b98cad1045327e41889f70746043441e87fb13df178c2f48a0f1436338c5e58d5092eb3404145483d87da0fec6688a0282470c8c1474001942620c44fb83a30bae1fe43fd810d0002279c64f8a030246334460b886f07da09144148891107922be6038972907b1bf4418806313de00b40148c9d13f60a2c45688af107620f44ba88ef195a289c41183230cd610840d681e0995b1bf4397873b1937326c5114c9f87f61bf441889f70bae04344f889e9005a00a40138c9d13f6327c513882306460a3c45588af108a20f44ec88ef1a32108402d81d302cd327e37e802d00523424397873b0516288c6c08a1e993b1bf43a187370e92287c5118823189635d46584c9b9896287a61cc2370e7e1b3241ac47d0dc120c641a8a2b0fce26ec41d88c9106230e45034831805200ac41a8a2b10621f9c4e188411102054c0ef8a1b137620ec4998ce3141e26e442289d9022e280c0a0810d13fe326c4f889e9004e0e2c1c88393048a27ec02b8c9f0e421c9438d86fd144e282c50f85d90abe30d264dc3ed199d20c608688351456284c418802d005600a43f389bb138620ec42088c911020d641aa815308261f740ef8c9d1435321e016802b066a321a646c2370e7e310e3b986cc906320d451589ff1886280c509810d005600a400089e70fce26e44dd89c3108a20ec42089d9126622040a981ad024a21cc418885d191a288c64d8d2b141d328628d8d349937077c50d8c9b0b8a0fb42de83910cbe32b2646cc8d07da0e441c58245072632824acc9c712b132be01780290e3e32ba662c02f00563312621c835021a310a65ac3750841218e4af8839812a20e44314c43805200ac51587e7138621044408153137620ec49989b9108a276450983fb1a56326c5074c2f903210843d78678981b0f3c1dc48b18a9a19e241ac10d106a045c5018115196a3034016802b1162077c50d85db141e33744ff8c2f19c522c6015802902a621fc41f88b1122e336c6764c0d9406303469d89ff005a00ac01487f90fea0e6c37e89fb18860a3c456883b119233ac1ac4c438dfa00b4015841706460d6451388cd0e5e1cec41f8a23143e25e46254919805e00a445588b3108a21044ec8919102a16a425c4c0d805200ac0a9887f107e245c4588a03005e00b43fc87f51a9e0e6c37e8a0b13f6303425c828b051e0c5c23e8c42996b280c01680291b06286c40e8a2f144e338466f89ff19a2305c1cb8cb507da09142ed8a0f19d2338c1e08417126624dc1b1883b107e22b44bc828719fe27ea66fccef19bd32d640e8a27145e00bc016802919a2305c1cb87fb07da091437e8ce513f60a2c65a88ad144620ec39489751ab53386517802b0052054c43d887d10fe20ec41e883f126623bc4588d8513fe35646704d8587b235126c1ca031b061fc40ef80290056054c43c884513b20e2c1f68d509b07077c014802b02a621fc41f88b110fa20f44778a0319c233b64ff8d4519d70f645174ce1805a00a46688c17072e0fb412287fb083a1bf41e0828b06c60a5c4fd4c7783be054a60ac933139e258a41aca13182a20d2605c7dd0b1120d60868a13106a33bc6058a0f19c2282c3fa86fd1a5600bc0148c77126530be517893907b221044678358981700b4015802917fe16fc31d87f9181620fc43f88cd02a630bc20983fb06b233aa605c7f50dfa16fc239802f005222c448b84b91416353c6768c0b140530be2398c2e9a3710e42514c2f8fea1bf4017802919c230ba675cd85140533863fa87350e9a353c51189fb1406094468d4c158b9e172450d8c15141d20d66778834914f0cd41aa4835942600bc0158029106a173c2e48a1b114e283a657c54d097920d641a8a0f182a286c40e8a2f144e34ac6758ce098cb0e5c3fd4c15805e00ac01488a783be054c43d883b126616343058a16906b284c08689f113d200ac01480030002279c5ff85bf0c7611cc29c8d831416361c0a981ad03be286c40e867f0cc2289c2cb80a908720b9c25186d518ca280c0928caf10ea27ec41a8a07114e097460a4c65805e00a440a89d9108a244425c86fd0e4627ec1338c649b0f33c443c4d85872e27fa6c1c63b005e00b40158029092e288c40a89d9108a21e44b9815303be286c40e867f145e289c2cb8469143e1a6c3b086be9b0335346254d7f8efa02026bec9c5051622d642188b49af71dcc3e84d798f1e2042656c9f113d209c46564d77937e22ba6bacc5b12e532b665680a89ae7073c186840e9ae30d646b7cd65100d35b63e586d29ad731cc6024d698c962062625c02f005a312a6b3c4690d9535965cf88ca9ac72e7c49a4d618f0a357e34d86e09abb1a6c3724d5b943e1d843604d598bb6355e6718a0e9aab1a6c3c286ff0dc5354e13486f299b700bc0168029182e0e5c12287f70dfa33b41458cdb1415337660b824519b9354632388149a9f)) (q (ReplayFast.packedGroup 6 0x45c70c83fb1c820dea344ca990ca21a22427c85d012920ee23e85ae8d133b7454c85710d1228d405589f10c121f9c4dd89bd1372273c4df89db139a252c4ef893d0c06204440a85ab0b5a0bec29381b9012a216c4e4884f156220ec40188071552060c6004edf8e4e1b2a76ec07100ea18da69fc71f1a7e397a76dc54d1db3077c33d4ed78c7a388276ac73f14f93b4e21784e29da31e0c3e94ecf9a8e19d2766ce5906f53b2e0ef86751a7f34fc3f5496992d625a2764c0971472040407d81389d8f23b420e4ec589a62a32761c6cb0dd210fa760c0b7016a0e8c2f18ea69d7f04342d84ebd8ebe1b3275dc20f1bf93ae641e89609907320c4e64ea18136025c33448458f0a204241dc0bb01723a8437e87e5137226ec422883b13b2273440888030f061d7c3e94ea1817602e47504eb797261d845d04eb5812e28e40aa80d302713ace403821b1d63275c46883509d5f1edc756c9d91d57276c4ce4ea9954a39a45464ea7820205a2752c8c9100d3a8e3f38aac9d431f5c3ea875f0f06200c46488109d3f2e843f24e9d956218ec3048e8f13b221144e58e9b900e3a661e48a889d2f1c7c3f24e958f0a34c2749cd2f10213a464e5884513b23a3e40a8e8d87ea2a22745c3d91d1319d44038e87997a258a742c8230fe93a0e05b80b5025e3a061ce816698eb043463a4e7f866a0d4273ec14f021a16fa6c1c12f1b0539ee20986749cf30ea408083ac9cef11042ce4e758436300a739c5d719b539b673687d29ce31e0c4084e6f84f61ee2736c75f0d7139ae72489609cd302ec05a8e67892e1cd42e984d89ccb174c3fd4e6381ca0d52730c2510dc5397e2a686729cbb0fec6678e5b86f239664ef8e57937e235a72ac9df1ca726fc4c14e5184360d446308c049c9f0394726cc890b0d392e6488e49908a27646674e4781b2162a722c12f02cd390e23e854d0b5624f442289610ce539064a2896b11b538fe49f89cf1359355e1288a7c9267355c4994e3d8ad211f45e9c4510b562f4c2c24e3b817602d404d8a3900ea27d4252847109a938e60ef87e70cea34fe69f89bc9c6f0fb440a4e358782201a48cc9191c1138ce10d83589c63013410d81229c5f1bf4394873b154a2aa41288e2d86460a32715c11703be16b4714c93d108a258433a4e2781ca3824712c9331076388e4b18e2183be19d270fc83d1371387639287e89c37036407283651501386608b85ac908321044a24e179262045c422893d0b59385619187b89c2715a42c24e11994e0dea707c0b9016a38361cd8da29c170e843fb4e098ad2161a6accd590d752e763ef8b9d0fd1381e13786fa9c0b09bc37b4e0383be22c2700c3f5194923d620e8843908623d26ffc64710212e7e5cf89769bfb0e5c1b14dfb8a9a1eda6fcc54d0f8137de05c80b507360aba6fac7010fc537ce304859e9be30de413d841a9bdf113c35c4ded888a11d425c4deb8ae620a26f4c1171bcf0fbc1bd4de58c1211042cf4de38ada15bc5df4de197720dea6efc28302a537760a888d391a6276c43c4ddb946a27c405580dd01c62efa628cc5110f937661fd837e9baf16bc255814e9bab076c070814c905727244154dd383be108a5e3cbc70129374623985ae9b9f045c2d74dcd85960b142114dcb866a0dea6e4c1d907f210826e3c3a1055d3716070835299a703946694dc3878610726e0c33707860d426dfc7390de136f6426806e9b771ad42c44ba1974226f26dcc5691b6f03942c34db58e3236ce22886b89b630cec4144bc198e61ae2414c829178136be23e85aa9b5b1f8c07289c318f2161a6d5c3d9100d36a607283529b4f114435c8c710b09247604a879310c225744cc481787ea205a1f4c9c712390f9e1f4807b07cd3696103838506cd368e13482ac9b43143428486ca9b3f1e7413686f29a33127c68c4d9d8a1e11b26cdc49d1b321bc42e1879d0f3604dc0544d998046127437886f70f3a09ca6cbcb670b9e2d426cacd931662173c5964d938ba617945a74d918a1e11c26c5cd8b1b222b5438b8b329b231c8c38a8ade9b17362c5b94d8f8dfa00d401b8a0d0e3a1b3c5104d8d809a054a6c5cb370e3a2b8a6c4cd89166a1c745704d898e061c1456a4d85892a1bc26c1c5cb0b7d360607f86310b4135d63ca86f09ae309141454d5b8c76333a6accbf10fc5355e41d89630ce9353e4dd87e29a6b09841c64d2f93be34ae68987e2922f269448b4d198f361bc2684c75f0d95340621c859699ff091437d4cef99be338a343c68702cd33b631e867499d711a42d04ce988023542670cc691375337e49c88418fca21044e14cdd848a1bca66dc3a30ff132a61d187f692f309141c649759006232662d89ca915f175c3fd483f915e1b92000ca2b195220c44fb800113fe336c50988c9005e00a43fb86fd0ff217ac2f48cdd1416286c4998937107620fc489897919c212f2464c02d00560e741d28a0313f60cd41aa88c9119e20ec42088ad127225d43fa8cdd8bc6355a66dc83113ee175c3fc883113ee175c00089ff005a00ac1ce83a5140627ec19a8355119220ec45687f512eb00b401486fd12e932a6515800113fe32a450d881d145e337c5134ca9800227fc41889f71952178c66d4ca9995200044ff87fb0cd63372654c00113fe20c44fb802d00560e741d287ef140627ec19a8355118e21144ec83fb1952) (ReplayFast.packedGroup 6 0x11ba120c035048108f601a823c847f00d411f423b806a08ea7d4c0331f513f9e3a187fa9ba30dfc1bd82450fba374437c48278d361a8435180110442209c4e388989fcb1f6c19f821f0d753f8e168832e9fc3077c20e4fdf893e1bea7eecead10253f6e3e785310fad3f6625487b69faf015426c49cd939a1f9a7eac05502d131661228c589fa70d44465c9bf11953f463288b3e939b27344dd4fcf8ae22cf23bbc7750eee02027e6c18f100d216642c80949efb11f47be4fcb897612f421384589f93188c7e3c3e1100d3f1617d82f906f13f0e2048fc18c9a20527dfc18f06a52156037895d10a93ef632885710b553eee3ec86b89f73183c59f4eaf8a9a3abc6ff4e41866a045c1be8e410b613ede65e893e9f6b173c3fc4f799ef21eda7d9c4971b7d20ae4158010920b26dc4824fb185da0bac1bc4faf81b20d4a7d6c7dd1c313eae49589039392240a3fec74d0bd61ff27d4c0d5032a04227d3c20904813e9623986f09f4701542f581669f43183c4014f9f8c1219d27cec11715793e6e6118e189f33015426d49cd939e27344024f978bd61fea7cac7830de13e4e12a86a30dc53e462ac86909f1f1d342e987fc97672ecc04a4f8d8c823a4a7c5c87902a13e262398f889efb3df43704f898a7e134a7c3c7430fed3e163b088049d571d847bd497f9d5625fa7c1c74d1cc93e063a687fa9eff15c459f4f7d8fb216ba7bdc7b91ef320147bbccbd133d3dd63af87c09aff1dfc6bf4909938e24227b9c6bb0d821a7422a4f7184d20e224c1c9bf13061b8a7b7c7171c293db619e840107713dae1378390881b072c0e78bfe88171034051840a9ed31c3423e87e31c3e16c278ac9d112ca188c78a88069ecf10247b2c65b10293d8e7578bb09ec31f6c78888129ebf1b9c7aec983137e277c4094f5b86460fd420d4f59829e05340ef8add009a2cc27abc4a10a5a14ec3e84f5597de0d427a9c1cf081d315638087e518aa1b927a8c36706c606840834bf997f200dc3674f4f8a1a15826d3c69b1b4d3d3619e8f4b87de0de27a4c7491c1526b64d687de9e8f12a43394f4584561b32635cc6b097134a669484b89a83011c6a04f43806600dc2ce4f4196322c5c58e8f3f8ad62f6a68ec5d31a39350e6a183529e7b0cdc19a8b009e7717242cd4f398396170a6a6cd4d051521664e3885898c331841a84f3796c6177c5974e3f8fbe38fc2d54f35806600dc2cf484d80de1e4c4268995938e2652799c095023e217c4cb88749e630cdc1a84f2f8b0a31c435e4f2d8e8e3aa2795c3230f813b1605d80b508e611f47624f29933a3c9e19187be9af702ec05c87951af53bc62ef8ef09e4b1d8422888031e47358c2c24935937e24d24bbc9bf12ed3c864ef887d937e21f2788cf1113c13c7e1fd8f1a9e3b0c8c2104f1b866a3c4c6d54f198e761fea48ac9bf12293c5e2e38baa9e2b062433a4f1393a2395c1bd4de1866a378246ec8f711b93c464c286e09ddb1c043868aa1151a171c7764f0f87b20d4a6d9c69b0ec236ca786c3fb15091a2603880750d1218e2785c21b06a93c2623e85ab0dc23c1e4c289429d5302ec05a8a390136136426d845d094930ee61d897e98bb31744084e919a5e20526abc6fd0e92355a4ecce551021220653c8ec115011a2674e80bb0d1202dc03880750c6e1a5c4408a990c1227647488f0715593a46550881d1d222aa454a87150dfe3aa2783c9d90dfa02ec3448a991562220455080b50c121c6475b8701151a2aa455284d908e6125c54a86510ae23bfc782c8031282274277fc0bb01721d7c779c7950fa1276674e80bb0d1202dc03880750c6e1a5c54c8ab1110218244ec8a951d223bfc5564e9195622a8440e8aa90ec21944748880293b33a7405d8689016e01c403a86370d2e2ac44408aa113ea28e43048ef3155a20745ff8aa90b761d84239880313a2272c4e689bf13b6273c4c189d911da35845528e69093a11bc544859d07ea0f240698813083600943c1832314fa1cdc77dc2630de53bce55886091dfd235e6668cbf0fc92206344807100ea18dc31c8ab11de63a7430488d7155a3bec5528eed11022a043f289bb1e07273c4e68daa9103182474e88809ddb1bf43868eec91033bec5528aad017602dc34b8ab11472026c2dd85bd021a207c44084a30e7a30d2440c439091e167454680d902021c3453c87e51376270c4e7896b139a2204401814f0ebe013476a86ca9df72ab405d80b70d2e2ac42dd85bd092e2a347808a811df61c9c40f4f01990636aa4dec9bf137a1f9a77dc10d15622ab477d8a7d0e4a3bfe3f289bb1dfb273c4e68e9a9df702e405a82370d9a0abc154875f072609144018a8513a2395c6ec48d7817602dc34b881d11ae2ffa77cc78310253bde1f6838891af2aa446b8a889deb1ca437948d7821a0fd466689d1139626fc4ed88d713b2204c3c18785154a1ca437987fb048a0e141bf8a849de72a6454a86511d222ac43048e9a928326fc4a085aa9de31d0461a4eef8f0a2aa2776ca8d186b02ec05a8c349dd711cc2d54ee993c21efc4d1c9a51345355e6ab86e29dcf1c7c772c7e319c21612771c4b1051d3b7639e8d668d1301c403a8edd0d122a542e2863898db08dc39686ce927324e463683529dc311042c24c0187ea204a344cedd00e201d43448aad0bb618e249ec78508fa217664e881090b7))) (q (q (ReplayFast.packedGroup 6 0x298c54f8b6716a22d743058571206631a447f89270b0a38243018601085a039406f817109e240d42d5902d0a3e40de22b8901121220a43518488a06b23ec4f18ff2a05b16ac2d6851f095219cc4b08c5b102a3fbc2018f32a04721cc4275021866e403c811856b205a2b7453d89fb147e182c8198c69124e16143589020a06727747f950319fde40be49389dca05b403c67d50278d3e1a7434d80410b0a382422880df204d40ae19b87df11a228f2814c0410a3e409e24490258022243a811d00f19f62b6a810c33718d234cc49383551e621a7434f80e701be0f2c4148dbd203f186c80ec4530b09406e271882f12414066579863d15e1405e5a08b3f0c7a2cf267dc3f519f628f280ac8871745404e3f390119372316c7f94a3d878628f2807d00f16b619445a7500f8c82191c5a6500d867a0de2805cb6d0c1e2d8a804c52f0a721362803c3ef0792106a802c54b0a8a2f1a801c1170b614006026828e9fff0c2c187820c9ffb1cc43784ffb809201142df4ff995723fbc55b4ff783be19da7fac53909493fc67f88ff387ea20527f8cccf16013fbe20088148dd3153402684ba8cc7198c29e8667014607343d186e90b7d199601a803306cd198e33280a50cc53f9622e84d29fc71c5c3908b7480b702d402d4fa7961a29645744a719582045c58449e993d229c44014d618b3a068c2cb4a75826a0e2a538c805079e2bd43078af294db254c30789ac94a3007c5284a699b56200c3b08af694cb0f3c3b08a591aca2012530c049008e1bea50cc2091431297639087e494b3086c6044a55961a0e745624a5181f629361b3836514930b7c11e49e993d2200a522c5df14831cd43fd4a3d866e086c1a84a3987de106a51bc5df14631d043fd4a1985a608ea4fac33d07de09441bc89ed9a16106a4f4cb1f13b7183c58e49cf8432300a4e4c3351fc9271e37f8d60804b28a401249b5942a26d24d9ca11136526c650289b0935f28c44d749ad943a26b24d5ca2d1355269650689a4932f28044cb498d93f226324b8ca2512e125be510896e92d727f44b5495d941225724a9ca1912a502a64fa80a8929f27d44a7494b93e6252a021c031008500e64f5803891d3009c47449bf806a3e9a4dbc2ff1fc5016e018805a80af00c402b405980620162028c0ad00a1013e056804e80a702b4029405180760142027c03b009d014e01d8052815327b4054401d803a02a200dc01b0151006600c80a8804b29b401249b594b200924d9ca55004926c65248024935f29d401249ad94c200924d5ca71004926965288024932f2914012498d947a00924b8ca69004925be532802492d72904012495d949a00924a9ca5d0049253e51c8024929728dc012409f813e009204ec09d004901260248024808f011c01240438086009201cc039004923a64f48024814302840124045808a0092037c8e900dd00464748010912f23a444b487791d221da04ac95d01291a964cb86a490a7265c4294837932e20da419c997106524b64cb892c9247265c4914865936e2192417c9b7105d22764db889c90e726dc439486b936e21aa425c9b7109525264e4898c928b27244a9491f9392247a45cc9c91171226e4e4889a90d3272443448b7938e22da450c9c7114121be4e3886e917f26fc45f40d1937e0342493c9cf135921864e7886091ff273c4a548e1939e2382447c9db111d215e4ed885691ef276c4a441bf91ee06fa0c9c8f70325239647b88e4910723dc441485f92d6217a47ec96b129d23ee4b589448a0326942804437934a10da17ec9a505f91f7e4da87de91f326cc3ef48bf935e1f7a447c9ab0fbd22364d887de8d4b25c4352486592de1a92280c9270a0110de47e843690c323ec21b485f91fe10da42bc8f9086d0bf645f82fc837f223c0df4193911a064a068c86501a10256430809490a7217c04a406f90ae01ba428c85100dd20de429806e802320dc008483390660042417c82f00213fb638386fd0e1e2b8c11b870d166e3fae23486ce9ca31c747284da78e06369a6cdc01d1b35366600e8d9897db00f45f64ba7807e2e9a7abc0491ead36ce3848db2904f00b44134c558d363152796c5df1e591ff61d287fc9f470e947d14e758e0a39d2090c03d02410c96058832483c302bc0f040eb805603aa076c02b01d9088e0168222843f00b410f4225805a0892110c02d0441049601e8124823f00f408f425b807e096a12cc03f04b1097601f825c890f0104243448b8082122a244c0410911115e017845688ab00bc22a4459805e11622a7c0b30a9d01460148050809f00a402740ef805603ba2a9c0b30aa51546059855080a700a402940e9805603a27f4c7411cc93e9e1698fa69fc702e47f14f4f81763d3a741c5d71d0535ee3938d7a9a37012468d4d9d806e3672707c7371c1d364601b8d90894b012425244a180921282251c0490945016e021805a8acf02ec2b34561817615822b2c0bb0ac9158e05d8562820b00cc08241078066041a084c03302110cb605c832c866302e4198433381720cca0f5c0b703d507be05b81ee80af010c02b41f1816e07c202cc04300b12fde0248bf68273011409c413b808a04ea09ec045027909ce0238272827f011409f446d806e11b2085c03302150cbe05c832e848700d412141ed816e07b213bc04704ed09d6023827488e300dc238446f806e) (ReplayFast.packedGroup 6 0x9bc24f90dca21711442c45109815a02c4147510788a21c742c287d91809441617782f9051144063f389bb18d24402216c42d124d440e42c8ba31b7a4314229858ca20321644278ba31b7a4314223882f21ff15bc06f8e4c888f15b42238584a0470dec7e29023024143f622086d0a1f7328433950f9950a29e47418a94a1ef114436050f58ba64102879c7410fe943c630d8c451b7943be2f59040a1db03947f08d3906a543ae2b485aca1d30f0c0ec841ca1cf045c55950e38c3e438a872c569117d438e0ee8674a1c30cdc1e690df81ce0d4a86ec01d0032011a86dc35303020ee286cc04d0519424636786cb040e424286bc77321a143563bd86d0a1a7013425e50d18e4e1b32867c7630a961eda866c21b0e36306c79850cb84361b02835c9e51086277447089df11960cdc1fa83c320d5432617a8d02a0d3030483443b595fe0ed45b750c78c22407281cc5d70fea1fe4394873b073a2da45b590391615430e394873b14ab2da43c28b6a886b13d433d43b594aa0ed421a90c32146404a862c61f0c362f121e5c337079516061aa87d90b021af2861cb4b16ca2e0c3208ff30c82182c2b589df13ca24d44218db7159a175c67d8b770fea1cec1fa83c308360c8c5c050c18bae1fd4394873b16be2d8485fc785180142f62a68f26a17715b42b78828a173186c84e50b78e3a301284cce5f159110d656d843515ca31fc700443595b62b5c305856b0c8228fc4fd83370b460fd41e1881513be27744f28e57117e238447f884307720edc3008fe102e605c41028435156620ac2eb88710ff204841ce837b15a1295652a8b6ea0df18ec0868bfe94ab295457f4fb18af220ba52ad06f076a0cdc7d88a5520ae2d7432083f5078620544ef89e51196344c421835121321f9285ac77100de264a52ad0b516ba2dd432085c91fe61fe44ef89e51196395c42183f507863f8420d8f3114aa09ec80650b599f60cdc31d864116c617243fc8bff021a0fd451e83c3118e34cc5db88ed06f63f84584839d158142ce026884f097612f4486905d884e122a7d8c33720de15ec1da8adf15b619041fa83c3102a277c4ee89e51196395c68988e110860ee41db8fe102de05cc55985cb1f622b943f287190e021bf456a909715c13ec655983c3066e1fe41ce841b1e620d4c56882c51f62085482e50b18b921fd2857caa314ce2f1a856c725166542ae02690a983be0542837d06f16dd429e2e590a5825e16f2837d06f214719045b250a18aee249a84fc24f04962e9284ac3c306a541be83783b515ce2e0c84a8b7d0e1e404284ad09f1fe6277c68987e50e4a1c8459d8b811e2e307468c9094a13f1bf4808d0110fc91836306909d8a8e19ca84dcdc121330a1420d50979e2e30746a5853d212b073433350938d9e1b2c848c2e10475423e6d08560a11b04bc1c543cb8796422e10b8350a1130a3c14681f504b941be1da85c90fea1fe439d872916ca2dbc57f8ae717022df4320906f0f0a2c54408839d13ca2b3442183c3210f0c8c6e950618a9a27844d18f26876b403c1da86a720c22d2c5b28b6f15fe29cc5178b590c160cdc7f9903b8ad2277c4f1893513de40ec45f5085982a16125e4cbc91371420e4b486729a931e146a48e5ea103110410786ce9be30cdc1ce8b091fe20fd41e189df13ca232c72b88431be23cc283fc27320fb008c1038bf8a0f73ae472f507998462042839c0e50c16161a830c3b5201e41845b28b6f15fe2d642b890730fea178c1fa83c3159a41de6a88fe120eb210c4f2506f9fde1004128906ea0e71cec394874117022df4838c93d167541be72c900ca0db0c8c20d506b86a60ee47f0841d02fe03040d5906982ee03ac4358888a0cf14ec25050658e761b32831c7290de1418680790131705417e18b905d81d6311443350538a5a15821dad00f076a414c56f8b6715ee0cdc8098b751fe6277c4f288cb1cae210c1fa83c31fc23cc420d8ac504f6178c1bc8a550ff1416e18c87bea0a7403c8295059880a100c5e35057990a28f282ac1430ce920ce075883310d9414e57f8cfb15cd41462f1904f873a1fe2826c173177d412e4158871023d41264358850a08f153425d5045818e181a821c5df20831cd43fa503f816602bc33c503d873a17ac3fc49239116248c2714a999532007400c801b12a540ee4b485ab205a19ca81cc3c3206f0c8c4fa503588ae0044483502d886614642c3858501be12a427a9036a0530cdc4934f4199c615a430586010a3e409a1dad00f076a2c7c58c8a0714962a1c5908aeb163a2c6c305856b205a31a447f8f410b0a38243018601094e112c07380df205223ec41e89e312c220544088675035e148c17d9015a02a05d2814c5ab0b5a40a40d9892702ea0ce44178888a05b2c6458f8b1d0ad6182c5438a4b127e258c4ee85ab0b5a19cc33a8815102214640d682fb1072214c487892f111640d4301894d126a3d042c2902d094e114c3c28550a06b06b4063817f02e940b658c8b1d0ad62c7c3058f410b0a129c2258488a0430e743fb43b5a01e40845778af515ee27fc5218a7f15e62bc4305856b206631a447f85850c0618042288453089605c40b9902d0b5623ec4f188151022100c1da85231746249c34f882aa05b147c81489270686406a814c69b0d3e40a2810d00f20422d0c67d8ad6a0430cdc8079021143e)) (q (ReplayFast.packedGroup 6 0x417425e5047808200ec8238a4ea36b1c3c12887e5177240327dfc3371f7d456e8ad83bca3671cac6a551b18d3e1a7427f8bbe9f7f0f347df51af877e0ee416082f5218a2e8a8d6c4ff178946ae23984baa3530f0c1dc51a784220d528d2c7e701ca26ec69990949b8b0cdc1e68dc4a22b0cdc88a51a390fa25928cac9c1130a1b9a6a2c00705650ed61da8d4515ea464e579860f23264652161c3d1100a0b0c1db505b8f1a416a8d0c54108f212ea8cfc76d139d467619e8de6a3370fd48c65199876e0eec1a28176a32f17848a74bbb8e1e09445dd87e4a32b2bcc7008af4a32740e44ee518d87923f828b6c33d223145ae5408019003a006c4cb50c9937640e665e8ccc9f7318747dc4d45876a351456e8df195b60fd48c44d45866e0ed41e78d4516b60fd46f888c711a2237c62d89d7077220542fd8daa9be30fd46f8903916820cdc1e78f3107960d4c52c820f042203645b389e91396316c4098815218642c480749e996b62a6c50d8a5f066e0f3c4f48dab0ebe13fc304861910a23cec8078b4f102a15c44ef89dd117e23841dc86cd02e61ca441786a116d140e65ad8337079e184c6d589d11396232c62d835314b220540728b672072403a6f8cb5b16da43244e889cb1a26316c3f28813102a1bf438787250f0637c480750c9879e0cdc6d587e7218326ec4dc88e118b60ee42fd88149be32cc46a58b68928311f44a04d45876a0fd486d9189142e296c54b916b0fce2d8c6a288c711a2316c4eb916d102935168c48a9714b6285c86d918d066e0f3c79883cb14b208445ae8df11582432440a89dd197a23844f48dab07720edc27f8d449be346246f889cb18b635448608b4c9be3178c8c48a9714b6285c86d916d1be21fe28c8c19f02d1463e37e86cca31b0cdc1e7918b87ea462450b8a5b152e2cfc30e8dab1396237c62d83b71026205468282f50c9a44f28c4c60f0c82461e6d5918591922052519cb450f0a2d1a008c4e3124a01bc5198010a30706cc0638176a30306e40d78150a2ff1a6c38286bca2fb06d48a34d0385e60aca352ca9b1436297c19b83cf0d4a2db48bd89d11396232c46f8c5b06a60ee440988151a0a06040609141036e340a8bdc337079e36ac40284ff187a25540c2818f077245e61a991779196238a352ca9b14360cdc1e786a522ee272c46f8c5b077206dc40a5177866e0f3c6d5880509fe30f44de895511c606141dc49558c5220dc4aa46a599060f3c8668a9b14360cdc6d58805137a238c352818f22eb32141a946a589fe0cdc1e7862912a2255c4aa888500de0f2c16188c711a20ef44e281770fca002c00680cf0e1e1a9444751738bc61fe28b8c01b12d5457e00d89aa9c232c4c8af8aca9a87436c19b83cf1b5620143108c3d1a8620544ef89dd13c6232c4708969186e3cc41dc83b7042240fc6a2c85522e1350e6d586090fc20cdc1e786471a8638446a28a831526172479d911901b22f42708c001186e38445014d458c9a0f3c4028c3d1b56188486d833722da20dc002803d148e222c1bd817711aa23841dc4d439b5619bc323863b0c120cdc1e78d4522e602b454990a71e762ffc53b80d9021a350c0a851739b5619bc323864d0c760f3c4028c3d0c42436c19b916d106e001401e803b14ae222c853817714760ee40a8887d11c5436e19b83cf21b545c68a388bd22e1321e6438a02a2e3023c1594d459a8a284c85389f6a2df1f9c53750db9f9227444e588cb11be436a864c64b0c9a0cdc1e7916d13a2272c46588df18b60d4c1dc83b71026036c864516d8c96193419b83cf1b5620143108c3d178a21545d1899122da204c4ef89dd119623848a383b8a2db0cdc1e782f50f1a0edc3b788e31196296261ec3371879412682480eaa2d70cdc1e789bb137232f469988e118b636ac7e483b9102a18843269146a13b188484e516983ee0afc15951678b6216ac065811ea2cb2e7c4025163817e15d42d651618a8219e28afc63b0c8e429c5ab515d81b23cea8adc211056545662e485e3157d455e01580291062053a8aac4690da5454e0978164a2a3328433b514f88d2165a8a6cf31079608445df514b8aea031c2d6514988c6165a8a3c33707960d4c41b80c1111605da8a2cc850795450e0d78674a07340e45615141866e0f3c3c6879105ea2dac5b483b70e5e238c47288cb13ae3cc452c8805041e3af45b3513f81be0d5a89ec337079e214c42c888b227a36ac40286250c4e36f461ec3cb058630f4463513d866e27444e588cb11be0ee419b90e106a6037c0bb4bcd8ade2f3289dc985111933d632c8cf4a273149c2d551378cb232746bc513585660ef287dc64b21f544ce2298bc6a2632bec3c28af8a25f038c0a9512d88a212e2895c7311a9544a6228911d1dc9449e07180dd1b7a111c41551258d3e1a7441551238c8e43aa890c3c307ea0cdc46388cf1a66237c62d8c7911da0ee41db8813102a107420d81b705ea14a40bf831d10b22e8c41c88911b7a221c4af81e102ee197407285751c1213ec2c4511fa18a36dc88ec56d0ade20aa338c8cf1a3e31e4466891717be03940268451220e363433884bca237418c24e8bf88417082c15c511991aa27741bd881519470434651511781ce037c6de88511052212c1258051051544561e190eca1e717ac87951138bae413a888c12f221f175424b85bea21b) (q (ReplayFast.packedGroup 6 0x3024402820f1d79451e38587851fba49326f8c66b1be2451691b89d69be30f3c6d5917b0ca22394529917914ad30f6072814e94b33efc1fa8aa7144e29ac8a283cf066e37c41e783371b5620143128627187a21545e289910ede296446388df18b60edc1dc88131a0a06dc17a8ba2a28b2a9c53583cf066e19ac8a28df193a2272c46588df18b630241e58df0a28b2d1c5538a27079e36ac8bd865122f22d5289ec151226b220c4a34fbfa46a3efa84dc7610f813efe1e78337144e2a9c1fa881513be277465e88e11b56201416183b9030a13fc42a8991119629643b7482da42a426c1fa91451f7e2aac5378a2b079e0cdc89a86550cae23944e889cb1196237c62d8c0907960edc92582111059239632b8655079e0cdc6d592230bf6185c30c83b9178a23945d189e5249544d68a28fbf16c543061e7833711be316c1dc924b1a0a06dc89e505f8ec21eda7dfc3cf066e1c8452e89bb138226e465e8d3311c2268c62d8dab100a488c8fc835124963efc3b3821120be0ee486081b7152e451a82fcfbf066e0f3c8fc880f249a36f482f88b70bf644d28a2c3cf16fe289c55390cd0fce45144dd8cbd1a6636ac4028fbf09fe47d642a91f4a4eb18246d552738c2e186482c5271939623dc300526f91ca275a90ad21515cd49b62c4926b98f223e292dc56915ad485619b925b14e62abc5c083f507864852934cd3324cf23b48ef52659e76167431792638982498621c846ea4bf49745d1510b81ca442a431c8630cb94976892888ea4b748d45c0525998de162292bc9290a9d4956330865f21b9485690a91dca4a72f7c4465251807600fc531924f84360a2a926c0b301621efa925c40324931e344095247a212086c54f524583361a62921c4730a9211342594e9da48602dc05d8e9d0d31426e84d923516fd426e1fa9011102a277c4f288cb2135490e05b80bb0d2d4906020803d0b5d48fe2a7923d80de24ba91dc53f0d312f0e5e18dbca473114c3b190caa46f210c8ef523587ea477483a8814a42b23bc47688eb1196238462d83cb1e6237c61dc8df1076d464e51e8b5ca137210c84d4bab8b9a2eaa1dac3b515ea464c90a523388fa48c637087d90b5548be39787faa45b488c9148dbd245718843b38802a453188c1e98806a3b3153472f909d0cf2188c8ec522788b22414428522592ca3c5484e8dbca4470f44910c7691009487e4f7893521d6050c7044e6f9aaa1d847378c02a0ab24d44f789691c124154875521d91361c940269001021e12e411184451055486e17782f9051948661668804a42f266c3c95215876a2bfa909c1df084146be19e837b204615bc05f80c7235e3932908c5d52149483e128900ca41b1a8c12586e2a417165c904c43b0a0a11ba7b9c903178a08647b9520787ea3f82902c72b1acd480e0ef8d8ca3a72f140ec831717453fae3a08feaa383212c428518b83be03aa87ec20f21f945f62b58584a28311d48ff512183ba063c33a4cfb81b2167a5f1c0bf024127a61078be28d4b0bb414643b5866e474c6a18a5f14362a6c56e8b6f079e0ed41fa86a5168227a440a8d05102645048be8cfb13a2272c4eb88cb11be210c87083b9083a06dc832d1c103c133ee50d8a9b079e297c6d588050c261d7c8908a3d18122d9c107906493d30f3c19b89df13ba27944658cbd11c2210c8708dab0772107430986250356451a352c3f5079e0cdc2bd89e90c761a9480785c90b7645e42398dab13a2275c4658915108628f41a98c0908362d9c06c828505061674220846909722cc24f4c3f5079e0cdc40a8cfb13be27745b388cb197a0d4c60483cb01b2083c10889e8876b208c1da517d879e0cdc6d488c711a2237c4eb83b91b5606dc309913ca2f30cdc30485fb1e760ee406c9178a2b7232c1a9513f843644fc89250698bd628c282fc855117a0f3c19b90689be334144098211036e0bd44164d439a8637c482f50db997a23526a1d05f079e0cdc6a1918a9acb35946d5506b9aca0d4a834cc0922fa456a6a1d05f079e474c19b857b20d6190432683f52406436c6a189d11396232c46f835320d20ee2901c6411a86275c421918c9e231e3c23d8f111af141ae2bd83f5231241ac40a520188d216728ffc5730b5547be3b4876123de2f128feccbd223147ee18f87690f7147e6015802d06ad47de6d58e870ce540160599004a3eb26443b751f38b6247c641e8910a3df287c3948a22a3db1724878c7290ff5417e57391d3076a417c5a5882321460fd488a8acd078628bc5578a73066e33ec40a8b7713be27744f2873b1196395c47088430796438479883b70836084418b827b21e2403481d8b1516b20e7445751eb8ad216aa8f4c54d0f0a1eda8f2c04d23c9479e39a8d4a948317ac5204e81825e175c74051e5a1a612ec221848aa3c7174c5d5505f866e15ec5b2864107ea0f0c40a89df13ba279446588e110863cc41a983cb076e0ee48e5841b042205bc0b9905ea3c323dc4b051df87ea47761e1906ca3b71a6c45f51d983ae2f1a8ebc4db0d96135c286852d0ac947562ef914ea3a720841da51d18ee61b2a8e7c4731b0547364f2884323970fd48e4c3c31fc1426e1e1909aa38f153472f818b0cf1471602684b8a387072406b51c190a622528dfc67909ee19d28dec2710df546ee086814ea373238447651b79a66446282ec04d0976) (ReplayFast.packedGroup 6 0x1e2c6b4534f8f16196440c534d8842062420d534b89ea13dc7095349a68e10740c581871c114d1e0c8818d1c114d164e189691382268c3df84150cf54d0e3c5864b10214d063c18818a67f0c6c7e287b890bb196442e533d8792201299dc63d1cbd4b7601b803525b94ce610e83d506a14cde1668bc6a66b101c7e28812a6670fec1bc532d997a4cb440153318b060d52997c79522554cb663489270d5a1612995c7e713554ca624b8a24a64f1c6c10d8d58a64b0434991c1d302bd4c863b986d0a63f1bc498ec6f70f3a09ca768c69b04a2403446a88d91a4e332448b89850d720a3425e86e30ebe0c5429f8ed0a6371a7434f88288ce3086c3388354a63301e40188035262f0aac1578301065d49662288c0506aa1f6492c53158bae4c4e1d287f8a6231bf400b801500262074012836f0ec22eb451289d10e6e4c3e956896a98c33184865530d86464c2e3c28f7aa61332f4983c3d91019454e019803122a54be697c8024a60b1f642c453038d2a1fb43485301864628e297fc5db1e854bf637892fb8dee1e8413952f986de25c297bc651199d4bd60b48165038207b2721c5691c854bce6a38e5ea5e315340ef92ef87b219ec743880ca5db27544b48e20a5d70bec5e352e98dca4b9e08a909ea5cb1d8401252e398de1612970c0e725bf114c2258bbea5bb1d7c3b086d114414b6e44789ca97ab15a45ea4f418c8e15a44f580270c16339481d89df13ba24d44f788bf11fe3d042d552d9838a07b296bc6471fe14b563b683db10194b4e2e2859aa5a31dec3bc8080a59f0e8c966c10106c94b2e1e08368a59316bc783cf070dc94b1e128811708fa1c440268dcf1286251c664888311ba0a340a8841506fd4b163a384daa587120c2428ba4a58323743ef52bf8ad641ca95ec7730f994aee2b480e51272162295cc55f09b14ade21c84a497a32f4446a52b5879240da959c7b718a61f92958c2370d994abe19187210f7d4ab61ec821b25413c4e1fd83351e262eb2952c7170ec20c8c4ee89e1197a268c95287c0a557349c4cf4f738a9e3dcc49552a987ba076c21152a786f64a2c1fc8858a54b1d8440283db07ba0f2440192a309ee024428b85190a3a146c4aa8dbd1ede15c444289a1133e27bc47f860702ea031c2d952a3900a200c1ee83db09ee48fa950c97711964a7e35d929d8fb60d4294dc68f0d3207140f5529988a215ac94bd2530d714a5611b877b0ef20d8c1b381a101013bde54e801b003226b2737c69f067222fa6d9c3d906b24a145dec215177925fe1228ef68b4b0f7c3b6880489531a7c19c892686df1d8434d86ff0f0a36cc409836f0dc226047298cbd1342201420887b886df1e146d9881312fe0fb440886ff0d361d8402084a90a4a39bc4d0899f12ee394c6898cbd18061ae46258d5510062014213824509f606441658fd9252a242c24385a506dd4a5627d824503ea344c1f68903105611542b7836f8fc622fc555836f06922a0c53f928f872e0e227ecc041251d39be3c28db3102214942548041102625fc0de86ff0d361d8492687b710b220e4494890f1cde1ae45ef89d3100613dc336854e9cdf149421384f5090e191c2a74db38f0a1bfc34d876113be27744f089771ca632f44d18c030d72312c6aa8e6f1006201492682cb03ea13ec0c88855113e2eb410f44a98f0a1bfc34d8761095220444ef89e112ee268c7ec86b8895311f43c284a91b66190454b44a98f0a1bfc3b092950f7212a4625897317be316c4e988130822201294ac0410f0a1bfc34d87611342267c4ce8977197a316c60186b91896200c40288130596113c0c8897f251f2f149474db38dfe1a6c3b0924d15362a4c4d0899f12ee32f435c8db31006110454786090b8a165a254c0410f0a1bfc34d87610f6e1ee42a484a90d7225cc5ef8c5b13a6204c401880512fe4a3c0c882c7178925fe3c286ff0ec20bdc1768d5512fe1ee2949c3cf0c264a461a98c6f0b0d4a3e292928d837a2e8a945c37b05ee0df2944c57308ea16ba943c26907360aaa942c0db06760d4a941c3d9119625dc1ac835101c2036c3ed83390d761af43b5876d088a2efa66ac59b0b3a069466a52818e361f9293fc01b003a011293ec6551af149ee32f8d1aa4f300cc01b85a0a4ef16fc29c8d1aa4d31c3c3f252378882165a90ac46b1dbd47e605980ad097a2a2a67dc44119f545ee3288b50a2f315ac301514581a60412102c3b5242a296457183f5040923968b483b6840b28fc53d83cf066e08148a288e5102945d63288ad8a28f03948ba4bef97de0d4a8a2c9dd197a36ac6a2c61315b5081651f89fb14f60f3c19b866b040a35144ee88e5a496341447289d11396232c46f83b7077206dc04a88bd22d23022102c9fb14f60f3c19b82051029239651f89fb14f6239456d420593be27744658cbd11c236ac4029223076e0ee43b38761030a21544aa889f0bfa22fc102822106a121763c5847910b944fe3898adea18307ec1104fbf8ad216b4532ce1f0fcd296690a83b5105a3efc52c83f514c937c689f8ba29a8b0f3c19b8cbd11c236ac402922311ca0ee43b3818512a9299653291451be2451c6a288eb23bd35166d586272446189442a88bd079e184c19b88df18b643041db924b1a8937c68a38a651be1451e19b9269186d299653283cf153e451c551872923be23bc47688cb197a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e149ebc32307b23dea9eac281006600d41cb8366a7a7106c40293d1997a23b29e7c037006a1b3a9e3c39306cd4dae00b8013002a00cc01a936b07820da49c68996a6d700dc01a936b278d0bae17b82eaa79b07fc0fa835085d70bac20d53c7802e004c00a93c6a7971c9c36753c9868215bc49353c7939a26ba9e2c5190aa54b2e5008033006a4b2a140c2812787280403c8077006600d41f58368a6a74d4c1b453c1817e2efa9dfc443177d4c1622893051b694ef623e8550a64300dc01a9320a777045c8754dd19cae27bc6e850ed822e0dfa7a0c44b0b0928164f989eb004e1b94371852717462f14229917f0d72084c27f911d0b0926663098806919f15ac3098586850328140198031002e00540098335119e27e41fd8f4121da0dec086816103a60a044f288431b862572140ca05050228544cc8ce5143943b650283fb066a005c00a801321da26ba7a0c013002e00545028335050228544cc8a1d119e27e49dd87e7145a178c5088f4112a54eee5028999143a0a0450a89b918b633929dcc9df19c94ede23e82510f0a3d7a9dac54d0f7d422e1ea908aa75f0f541a891af858a106a894c2670df10a064cc8a1d119e27e45028017002a004c8948a110502175c4d591af14110a0646789f913320a040968077006600c40b092d90b794e962e5859c9e3718746d54281802e005400989af140a0fec4cc807703da0f649b688071e36275c4218280a747470402751298b963d0a87fc89d04410ea629286e08503266450e8a05083a076420d85a3119e27e419a834713d600cc0188017002a009c009810d02c2057c2eb85d50b960ea44d58a0d142209e43f390ff137626e40908d33176e21c41a8837911360b140fa8281225208828f7cf0311d926660098015002e26bc1ec88cf13f226644da85d1140a0cd44f989eb006600c41fd90ed06f604340b081d3083a23bc47588cb18b60d4c4098d0526f602fc81150ed87b227cc4f5802711aa395c65e8d3311de277c5d68dab06a24eac20e88151026341416684ff03160bbc0d88bc69f8b08046f8c8a504b526669d78017002a004c46789f91f8a168c2f493a3074a25ac9d28a110ad2281419a83fb135e4ecc4098d051ece37c44cc83789be327cc4f58ba312920f6401388d51cae32f4699892711de2eb440383511be24eac3d582cd0c4a1dba4ccc017002a004c46789f90b464e8c1d2896b140a0944512824513e627ac1fd93b31a0a3d9c04a89991746204c3c183d9066a00cc01890ed02c2074c20e88ef11da232c65e90df0f262eb4379876723dd4ece1ec83fb066a277c4f293b19196395c421835106f209ec9d551878c2619448c353af802e005400988cf13f23f142d185e927460e944b58a05066a0fdc18b824d06f2395c47793ab135d4eb63288e5ca7570f6420d53a9866a0fe408e837aa1bf0f5c86f4281862a091401880350dfa0a0415489fca74f1f9c686841ca66f196423c85aa9f8b004c00a8017140a4e9450889ab0fce26ec65e8d331372316c5db8c6907f627144219349066a0dec08e89af140a0fec19a89f313d6009c1ec8813175a36ac1a88d051f8a189499b4dc387de370a876ca05066a005c00a8013021a43b41bd51b193e627ac0138e130d8246c435e53a5919e27e42ee8f42a74700cc018801302ca05a49d0c1c1027d392e39b87fa919f28147258013002e005419a88cf135626bc9c989b31e6b182479a539f806e00cc2e28598a73b112c417539b902a34144314e4b802e005400988cf1356392c50880e512a615ac7265397855627f29c9c3d9228d392e00b80150026254c9c98017002a004c46789ab1c9628129c9d393143a005c00a80130ca226d42e28f42a727005c00a8013135e005c00a8013119e26ac50287e7138a210c1ec8fe121db0fbc4ae48cf940a0fec4674dd787b2039430e9388927319148b048cf8026005400b89af07b2233c50e81df140a0cd4876841d136623bc9b08e5717ba2852467ca052726285408b8335002e005400989af07b224e42ed85e514222834072856925760d4c46388cf107a347c6eb49398026005400b89af07b228149c98a15066a00dc01993970c1224e42ce89b2a7331d241d3493981ca24e46dc539787b228149c98a15022e0cd401b80330b4228440728353118e2edc9cac3fb06f54e4e2e78f43142203945028335271e0d4c699939187f644629c7c017002a004c9c6c3d9135d4e2e07293899aca0d4a9c3c9d11b5520363b0880ca70b15ac6dc86511c2d19c60728670a5f3005c00a80130e8e1cd497c48d3829e234c1be538384a211f4720525984361c7492c5381a0d620129bfc79504e61bca9bec901108e01440728454a6f710241bd81bb10294de63b590cb26ef13ec4015375818205d2910c3df24414dce204811306f54dc63f3936f9c3e16ba9b6c017002a004c536536b8ebe1b429b4c153096215429b3c8f90fbe249c63c88d1137616241aa86b50fd1239e41b88e6a35f10044f989eb004e1f9c4dd89b911c2316c5db8d5126a2204c68291aea6cb194446d88fb1c314d8e4d993618b923d0a9afc017002a004c2e785e90bca28544c68a0d08a24aea9aec62510054d6e46e837ca6af15ac9ab51438c92450a9acc053029d4d5e0729292a6ab223c4dc53538782273266bc25119ae2972874c3f321d14d462028fc09ad3) (ReplayFast.packedGroup 6 0x4f92504ca0926c60f0c9655363802e0054009896b26c6254a9bec04d26f94d8e50492dd14421a6c9e192dd1442005c00a8013147a0cdc86688c7111e28b42b593628327076c0718192a7cb4b7451089f3004e13f49edc44b02ba36f29cbc65710294ca61f080e106b14c8e32c8d78a6330dbc0124db38c263b92332c571272d155610d92590fb63012223c3150fa10d3e222869d0d7905764f5802706760ce441440a9806600d40548a0d069e4f6a054c017002a004c6d989ab088e02a4012931912d64b7451087130fd627044d189850aaa11cc0ae89c7265226d22aac0370062135429f92af0f061e143788a2482bb05745088569002e00540098db3135602a401292dd14421c4c3f589b9107a0a0423985af021a4c8c1c540a99412005400980170cca265c1e183371b6626ac96e8a2102ba2844140834f134a155499193ef07160e244dd8d33147a0d4c4fe80e504ca02a44fc53239412005400980170cca265c1e184471b6626ac96e8a21006200d41f687e7219a27144fe8843055e4c3e18a841a8aab111c00b8015002636cc4d5815d142200dc018855509aa11cc2498495142a25c42b487e71c3e4f9a1a7c447002e00540098db31356057450892dd14420a0401880350e3211443f589bb138a349c6348d3310864c3c4fe82ab04d20abc4b883150d3636d46028215043a4d7c072834f13f24c8c9f253e7a5ba288414085af18aa25e60868978a7bb091415553978ca216b2992c1df029938c66508552888f00cc01a844727b502a609580a8888f005c00a80131b6626ac37e87eb1382245c66489bb1a6631a469392dd1442057450889eb004e38c4514932513fa1d2c3998a0d12e2114434d86b9180a0b3410a935f01be0394073939709f213fc22384bd1052211c027539793e627ac0138bc51b7a2124414804f26fb11dc25c535f9a6631a44f989eb004e16242c687dd217613fc86f8dbca64b1bf496e8a2113e627ac00b8015004e004c10d930f134a1cc44b88e7522fe114c225931106760ce4414882f222e0d641ea83d710a1445e96e8a210896114c10d89f313d6009c072937d222e0b241475311a5ba288410d89f313d6009c1aa908b01ca445a987d2dd1442086c4f989eb004e1144602910721961f643ed869f0d3a13fc2c490df21162f0a718c017002a004c6d989ab0dfa1fac4dd8d3325ba2884718896b25f328f44ae4e318f4a005c00a80131b6626ac37e87eb138226141408e3112e24c3c1c492dd25f22882987c017002600543d28e3112e227044c292dd144201e40188035279e0a9497cc2451aa938c61408079006200d49ee4db3802e005400989af1c62287400a8013002e19944cb92dd144236cc40e9311004a4c64987871712d536ce7188a1d25ba288400b8015002636cc4d285e525f21ffa6d9c15d142238c450e80150026005c332899707b24b7451089f313d6009c22887f926be17a42e787dd131a28540728589126224dc49d8935107a245c46889d1266e0d646d58bad175e169435986250c4e01bc6d9892f08ea154c259530fa5ba288400b801500260dbc3b08baf144a27449f0930ea2a718749924e31802a004c00b89af002a004c00b8665132e0574508861d1b5627444ea893513de25a471889b522a62634992cdd70fba36da718c0330062191c6dc91230cea4c944fc415d802e00540098665132e05749b093e7142a26347189397143a077c32389af26da3a2a9cbc0150026005c332899725ba28842ed89af26221fea973c66b1045468608693969c63005c009801527ce26349b08a150cca265c3fc87f70bb6177c50e8a0d03be191c8d080250a9a19e44b28e310ae2254a8d0d361142a287432381df0dfa4b7451089f313d6005c00a802700261d24397896b12e2086c0268f350cea259443e8d77122a38c40a8828b1bda468406592e69c631bf496e8a21002e00540098d7713de36bc51293e10e5e25ac718802482bb005400980170cca265c4d5815d27ea4fb49cf53f582ba005c0098015135e005c00a8013135628543f389bb197a26e441e8c5b002a004c00b8665132e4b745108dab175a1694304876b24f21764506895313e627ac013857114da186499b83fd27e70ffc5e34a6d8ca220520aec017002600544d5815d131a19944cb8a1d03be29b44d7828107b24e9c9cbc3ed071529b650e8017002600540ae898d0cca265c96e8a21050200c401a8a6d07da0e1c4d783d91fc223bc68987eb0dfa1c6c9cb4a6d8026005c00a866527de26bc4dd8cbd002a004c00b899714da36aa9f7d2dd14420a043f58df50e3628947b889fc82bb00540098017006600c49f785dd0b96287450a87e7137220f40ae815f021a254c9f8c5710c7a16b20aec28100ee05740f681c307154fbe00a8013002e19944cb927927db18243f389bb1e0626ba9f5d27927d318246d589aea7cf0a0403b8033006241442f1816902ca49e40e0868d03d9454e14085d722a54f9696e8a210e061a6c140838b071204340978245142a15a423e92c8a7c7187470953e1850200c401a92878e6e4a1a991c281006600c41f683872646107a9efc5690b5d4f761348f71279e0a929edc36714014f560d781b110294f3e181832ea6d707ac34b5321861a09d296ec0150026005c9b58a2d27aa265c4d79321004a4f3c96e86fd0e861ca44b5897127b3)) (q (ReplayFast.packedGroup 6 0x27e41ca8997073225ac10d839d13561c6c3f589bb1a6637044ae40798ca2404203bc92b006f013486993c50971009e01393c280671db4018c3db1009009e0098017002a009c4d98141135e0d1c0198a25015200c401b89d1175900de0548033144a0d1c0188017002a004c689932b25ba288400b801500264f844b592ad1b1e177c7a14031a5ba2884140875f0ec228a43ca8031006b1ccc6a940318f2a0a0403c8017075e4d843978d750de609c419687d11eae130c7a1402781ca4b745108347028200cc51280a9006e00c400b80150026009c1ea85f1119a34cc4d18cc911da26ec03b896b075e0c7437c8dd313fa28744d285e50e6a136c29f855f13e60092013d2dd1442005c00a8013006a009c49d88d125f1009e0198a2501ca00d40548347028209e41d786f9004e16224fec71d08a231cc2aa46f9a5ba288410d8017002a004c3ee856906aa26d446686f917be49645064027a5ba288401a80a9068e050413c83af0066289400b8015002611444d286f9142a36e401385e526da26ba013c0e525ba288401a821b006628940548347028209e41d780170026005422889a50e6a009c4cf88ad006e00c426d853f13e628a42af8a1d22a626ba4f9d2dd1442086c0198a2506461c5c3df828913d71e0c66e46f98e6a00dc01884970ba6135a0aec5e50fe9009e96e8a2113e6009c6348d3306aa0d643ee83d70b12114c9ed4035806628940548281002e005400989fd073626ac03b89bb1386347c01a4077802e0054009828101520e6c995403593fa039496e8a2113e600dc0188017002a009c0098c691a6605741aa90df042a00d4229845108962f144d289eb10921ce44da8053092e054c26b81df0b9a287201acc691a4e0a0413492dd144200dc0188017002a004c01a858926be1f642b486b91b6a26d437e8713134a125c15484d514521f2437c40338026005c00a8281015200cc1c98997073626ac1cc898d00ee284496e8a2104f237d44dd8c691386347c69980e50be205749c6914682bb039496e8a2113e6009c3ee858908a61144225815d108e36f402981db02a527ae4f989eb004e36f45e28829109204449ac45f187aa08741ac45a988fa0a0e2b8863d0b5501de0098017002a254c054828100660e644c68077143a0e6c4d58f350c8238e203bd2dd1442005c00a8013050202a4019839b135637d44dc883d137632f41c9899700ee4e7c93c8a150bb228344a981498ae219446d74077802e005400993e88067282450a8017002a004c4b592dd144200dc0188077143a00cc2bd856902920a0c4d58df5137627044dc89c31a4e245c41e8969222e26342f881df262226942d485ab1f1219e22d4ca09142a01dc3238a1c850700cc03b8a1d002e005400982830c3a26ba141ca09142a005c0098015050202a41ce898d00660e5c4cb80e500ee28740ef896b259621ec0a68111022a15a496e8a210e0a1a6c4c0893f184a086c4f989eb004e389c79785a90896427c3724033a5ba288400b8015002625ac38280a9050200dc01989b305060e5c4cb859f1e86086c30485df141a26bc00b8013002a0a04054839d131a0e5c4cb92dd144227cc4f5802725064e1a141c013002e00544d980771412285496e8a21135637d44dc883d12a6005c00a80131356287401b80330ae218f46d789a51e8617844c68df31c7101de05492dd1442005c00a801312a601dc4d992ff135637d44dd8cbd0506265c1d785dd27d50a0e00b8015002600dc019803506d2167c1e08609100e26ba03bd2dd1442005c00a801312d61c140548281029201dc4be8bdf11a227043f58a2d072e0e744cb898d043603949c7835882934b74510870501520a0400b8015002622b466489c10fd628b41cb839d132e263407292ca80ef4b745108a09142a15c400b8015002625ac382869b01520a0488b898d00ee086c1098a01072e26ac6fa89bb138226e44e189c518d2261441e8d1f108630948d8828318aa1b8c9b592dd14421c144f989eb004e0374961831705f60a340a4842085074b745108213043227cc4f58027049e09f45d18859140a038c8938611178901de00b8013002a445c4c692dd1442282450a857112d61c1434d86d501520a044f989eb004e45fc602844b134a0a0c51683970bca265c03b80e50a7e157c9658025127e26044cf8323184a46c414487bf213e1b7c08885ae85074b745108017002a004c4b5917f0896114c382869b222e26345048a150ae227cc4f580271bea26ec4e089b918d2261441e8c2523624f943719133050644147048ba30c2a2f129f2ca09142a4b745108df5137220f48d88571002e0054009896b0e0a1a6c4e08985184a26ec63489f313d6009c84f80dd26d7233c4d751b1822a46c20dfc17107e606fa141c0dd01c60a2c1448145050646c632990eaa22f4b745108017002a004c4b587050d3602a4140839d072a26ac4cb8df5264e086c4dd917f180a34cc88b5133863a08641444283a5ba28844f989eb004e0c7418b8283226646c29b1c6b909e61392502d2dd144215a42c4844b0e0a1a6c4f989eb004e053c0a981150222076c84f828b051a086418b8a04a6231c1423e8ff588a2471203bc077006e00c400b84db09a61fbc2528ff5014a4daa88bd2cb09fa112c88b815d26214b2e96e8a210436349c6998e7522fe0d641aa82cf07ae) (ReplayFast.packedGroup 6 0x1b2a801c16902ce034c09f4d09888234244014c5d8132025c04d8c5d186a2a344128aa511f6270c3f187190e3e2a84786cd7b155138de2b88a9898bb199454c4c35904a2a9451a80bb016a27c42538c3515421a2491b8f0d0dfa1ce439887e314fa2aa44dd89b91a4e20f471b85b10b5a317423987d90aea15cc3c584d30912110448586bd042620aa71bc825186a3c3437e87e3137220f462d89bb1a6631a4693810d154a1cc4554873914fa1bf43449237154228d405d80b7016a02ac04c809713e2026c9fa8a7902c2036471b8a85023a046c8018441223e134c23985ab0ad22044548878d0f1604045d1916b13f220aa801c0d90132025c04d90030b122a4408093f722d538de05a80b702c203640b3873914fa1bf405d8099012e026c71b839509a645ac22093f784364fea9fac10d154a1a2491b8aa1017602d408b811502222a1471b93f509a538de3768e3707214fd63988aa90dfa11044088a35015627c43c6878b1746449435c87611561400e51a80ab13e21f642b988110d7a1e343c5821317493c364128c350d1248dc5508aa5146a02ec05c80b5015627c403a84d909b611cc21c844108e21f9c4dd89b91a4e316c41e85ab0b621f642ba8573021a204440a878307da0bec0dc8f0d14f2400c542839104d229f438d86b90d7a1d7c10987d110562aa43c58ba29e1b02dc05a816101ea49fc7865237817602dc31d86470d222a7261ac825154a02ec05a872b186a136426d8a9108e611045328569017602dc2d5863b0c8e2a743488609191332242c248258b4602ec05a92371cda4fd44e089b9130a316c41e88251daa2a349ff8a910ad216ac23984d90e7a21145544ed5907a316c51a80bb017202ac4f8847d1b5e16c491887d90aea15cc3c187850f1e20543728aa903721dcc84f8ed50fa12096550882527ee182454e940315614ffe36a85a31d521cf42348aa91d8a1e1491853f58b461f8c91bc6d5017602d404d86fd0e1a4fe45464e6d812e026404d8651153120969fb8a9d0c8e2a849fb8a9d1bea26e441e89c1130a26ec6998c691a4e168c04d80970e021a6c36a80b7016a02ac04c89f10fc2502453c9407104a166c06c810122d639b4086816713f25034241847d090a3b1454684411d521af410d8a7d07324fd45f68a849cdb37d44dc883d1376349c380869b017602e42d88e931d8a1e0c3c284411cda2aa2412c69b246e1af49ff8a9d0d361b542d18215043629f4a06847d151a3aa43a58824a81b20f462d8a35015627c42d585b10dca48c42ba857305f21e3c6a8940b905e06e44275409954237d44dc883d137631a454e9407246e37d44dd8d270e021a6c04c809701361af454c8df5137220f462d89bb0e021a6c51a80ab13e215c453686651f1a249c2d582fb022a04440fc92c2a80f2a442b485ab1d8a11042c294058c3a2ac2a01c647146a02ac4f88df5137626e44e18d13197a316c4b48f15100637fc9918d510eda1dac3c89143178d5006344859aa7ff2a049fec1010b354fee35e87db06a94fde34485a3017602dc04b809b27ed4fe626c92b709b54fde3348690a7eb1c043f28c55138211f44c28a8d1aaa1d2c55453ef87922c029f6c74927d70e6c3fb53e993ca4f9e421841aa6430e34990838a9b3b068c6ce8021020d46e61f7833d147246e41db53e186ce0d8c0d093e0a7cb0d9c1b186cd0d9e068428893e185c602029edd0dd0d994f0e32388110b56149c244524985da49229cfc73718cd4e3e40188070ece0f4c6de52e9980e20f491885ab0b621e3c3ec85730aea4ba2918cc07107a48c29c6c3a10746015a9c3c6af0edd4db62e48596a6d7144c0d280809f6315dc7d8536191fe18048bc88150a4606d4060818105f6214c4278ba3111620bc89281750686249a80ac6070c0206d40c29014a6bf25dc4659359a53a1af2995c73325ff099c3794def8ed637ba97cd09d0ce619d42a08189178d4b76542801b003200744d852d19e2e30740e68138a597320c403866f8cde4e9a94ac8131a0a4f541778ba29e972ca47a58b14a51b00bc01686c0a4ff1bcc378849104de012293cc6af253933fe2008bb106f21e0c67f525994f2006c00e80191319495619a8378a41f152c30d8a14a3ff46c41bc837b04a2045c56351b196a6483c58d4bc188a22f02893c321178d447e21391fe8027004c92a5117802649fa886c01325a14376009929499ab004c66a4ffb802644327c4c01321b9027e009809e813b004c04e404580260112050c0130141011e00980469eab004c7fd404980260122530c01314c135fe0098d7e8eef004c3bb4f5180263d425fdc01317f5020600980809e8728d405589f11e6b03940ef89f90be2054c88f884900a538e6288846e9b1f19444084d658a0a13aa670c2db065d31ce4de88ee984b0b4c15c4a25802628925dec4511dc928b619a8f550fc928a628d928c944b1e0c3c28a6112e128862b4885a943b196c1ff8818942b191c3394a1188a6112c5de4a0d8f2a1bd2504c69b140a273c5048a0c940316bc29285ac939f300c4e78a00941b427c5d1828905922f12504c24f220a1b8a502c2191403084c5df49f9842a0ce41aa49f3822e05324d5c74702b91be62f29040850333842c440a981ca27f2013c39b0e921ffa00bc749181d00566b28c088027004c00b801525ba288414080a9004e))) (q (q (ReplayFast.packedGroup 6 0x44e267ac83d18b633d2a16ca3501560ff41ff8ba2a84f08c41b445f38132025c04d85f3153150861fe941f8f22204a975c7230247013409145f3816e1a2405d85a70b46026c04b86690d22194455885690be62a849758aad0bca20745468f2515514bae51a80ab13e250822f9c5a7016e1a2405d85a30136025c33486910ca215a42bd92eb155a17cc40f87e70e7a26ec63485850ee64fd2975c5a70ad22ac43f6942b1d1d169e53c8ab1017602dc04c809701362a5434492eb155a173c2d38691103a18ec5548a990c2615aca0f8aa10ad6184ca138a81285a1bf43a087290e862a345528a7d0f0a20444ef89e1126a394c4d188cf0b0a48348fd844d0886376aa16c7fb072e2a14667942b93be277449a8cbd285334242c254278c260394a12cdab2847358c467541f9562169c40e8aa91a022a947348f2515194bae9758aa1156228d40558099012e27c404d941f0c762a64309856b28431f9c72689bb137231a462d85851022112c9b0541f8d122a5455880bb016e026404b809b0d221734546871908a21fac4dd8c6915325076309917ca5d729e43448a95156228d405d80b70156026404b89f1013650742e686910c762a64309856b0fce39344dd89b901c631a465e88ff18b616144cc880322f21804408881509e24baaa0eca8d14f2025c04c809b283a2a64558856b0c261f9c72689bb138226e40728c69197a332454085851332200c220844d08860b3c36586d11bb61bf4107823714fa0134145820103fe223a975c2cf036a148c975541d8ebe2ac404c809701362a643098ba197421f9aa0dc23706c550661ed841aa82f0fec5ee54158f1a2e8a5cac72d1729504e1918422a823103c668540fa7d22052a06cd5314f9502638c845124b9500e1b380d31ea1302e8a380e5181550060eb8674a7ff182c54c53f78592106a92ec7e317e21af291ec1d508393f366998cbd07c23f341ac5237a47a1542432c76110c9400e30988029e3b26144f08dfe9e174f4420e4d5783be3b3a680c36f156131767ae8d56986b1144432c6b9104b2f7c4e988028b4f173c74e42478ae240bc53641ad816e02d404b9002828b11cc6ba4119986a2a3468086fd0fd6270c47d81191cda450208ccd010dfa31740868825154a05143968a7d0fd626e44e089171992169c3938aa9186a2a3451a80b7016a02ac04c809713e2026c08c80d9017e058453c8115009a39b420a81ad114a48dc417916b048e0384072885921122a4418f86890b4236f4220854921a506b661a8a8d104a2a9468081450e4e2aa437e8c5d021a1cb453e87eb137204647368415016a02dc06c816114f2013408a80bf1382332451a80ab109e091c0d641199a021bf43f589b91e16340437e8c5d104a2a940a2872d14fa1fac4e08cc9137634cc2d3872715521a9c61a8a8d146a026404b89f10136046491b916b1e3a20bc43285750192223a91bc8a5150a043451a89f1234e29e4088804d105e091c1919088823330d45468825154a34040a287271552105462d86fd18ba04343968a7d0fd6270466489bb1a66169c5428a35015604640d68f1d1502469c53c8115009a213c123c319048e0a328d3c0b7016a0e540b34f1d8672469a08cca3501560464427878d07fa20620d6ca3513e220ac4388c35151a20945528d01028a1c9c554841518b6169c3968a7d0dfa317451a80ab0fd627044e28cc9108606b408a804d109e1e3418c881905ee0a320d6c11f037206b478e45a7904a2a9468081450e4e2aa43968a7d0dfa317461a8a8d146a02ac4f8811d02361fac4dc8c5b176e20f42cc8f0b228210542d38ba49e171a2491b45a7880e1e3440c4599867e0924999441598b633ca0a2cd010dfa1a2491b87e31372316c6678c5d24ba169c2b985750fba1f644128aa51a021bf455087e31372316c3449237186a26ec6938a8d18d227046648917107a0514548881510220bec0dc8d330132025c04d8a85082a45ac9fb851d0f1612cc55484410e66166453e80d91e154fde51a80ab13e22e8c41582150d7a11044fc80d90b3149764128aa51a021bf455087e31372316c3449237186a26ec5468c5d107a205440882fb0f0606e46998a350156026404b89f101364cdc2d58ba3109e11cc23a925d150a105437d916b04d212a453e882f043602fc19d8354a4bb28d44f8811b06e2497220ac825154a340437e8aa10fc626e462d8689246e30d44dd8a8d18ba31a44e08cc9122e20f40a28a91102a0fb44e18d1f021a0e441c5824504d20e5453e8a792802013414680d9082a054a0a2c10d016e02d42b48451266e16142c480d9031e058453c8117022a051454284bd09ee28d405589f1102a20441f682fb07222e8c1228269178a44ce8998a7c9a0330d45468825154a31743f389b918b620f44e08917199226ec63485a301364fdc55086890e3248dc9ff8a9110221e0c3788d0109414ffe0868a35016e02d405589f10ad211442d585850b1211cc23a80d9031e458c0b08a79022e051454284bd09ee1bdc122826914fa281414553f7986a2a344128aa518ba1f9c4dc8c5b107a26ec65e8a35015627c45588689246e205440881b90f060bec9fb875f139a200c0c893ff152215a4312933717460f6c5e253ffa292168c04d93fea7ef48dc2d1809b27ee1b2c23193ff89421bc29fbca910ad23e942d553f58882) (ReplayFast.packedGroup 6 0x515c5585459862e2162a2bca850ebe510e2d38a9d012e026404d9442a41f1e0c3ca8813154a277c34d8705086309444c141ad950a169c54e80bb0172026404b809b035a2aa42188783241e2ab43a487d10ebe5136558944395324ee6307897513d14d2605c80b5055e081c156520f812e026404d85a7153a2a143f389b9218b316c617ca9913d3190466747b38b4e02ec05c88210fa910c62188aad18fe30ba218ca8507f6204c0d68aa90e922a141fd80b9016a02644ef89e31cae27bc4b493b908622a041d082af055a08a413b87b3152a483c8628a908863395c4658689017202d419a925508624d241228a91152a0aa44f48f3aa773169c54e8099012e026c3da5349817202d419a925517ba091453c83a50559483e7608a791f5a2f72862c9ef0e923b262b489c9828a16aa3d9c749150a1a9c2d38a9d1cd23b2454884311502319c2eb8ab114f2187471044319cae232c05c80b5066a495412282a9055a083c1d28e6314f106b613c8a8507f6169c54e8a35015627c40d68aad17261c4c4dd89b9138627146938c5b176e25a44218d690862077c3d9841d08420b1c18d8859109e2e8c44c88a5185e1e143d589c906f64ccc087825b224a07d46ac4c2f950a0fec4094431955a2e4c4dc8c5b1382245c38983fb08622a444098a790b4e2a741fd8d6904f228d4055878d218a2a542e58c2f151a3f0c667854d10b218ec42385bb009e46aa862c5a719ca2a72218caad172626e441e8c5b0b4e2a742bd8431152a191c2b481190b5620642f684730f061e146df8aa488632e4c4dc8c5b04f2168c2188a8d185e204a74ecf8d153130be3c187851f662a923d9c3fb0c9a076461744318b4e2a745c989b918b635a44e08917137631a469387130a9a114425e84b3009e211c42489090862317c245443188a2169c54e80ab13e21a74218834f1b6a161416690c4835b1e942d386a71d3a06b43d98a79074a175ca26882319b51ece3538e9d15222a142d38a9d0132025c04d87b30f6b190454c47b38b4e2a740ef827907f602ac4f88ccf13be278c4f289771cae25a442190e30cf21074210854b0a8a0b1c3d994430f6a21449b9889d139106b63538e9d15222a142d38a9d152a191c2b481ad14f23864809c9ef277106b63538e9d15222a542b48279150a0fec0a083a5035a17ac546871508a2404c2d38a9d0c8e316c41e88191b5e16ac3c18aa508e61cdc37850138b4e2a742a68647146a02ac4988961133a23ac48893490cf2483c25e84b303b2013c23c884728862164808c78d0f7d3a763d28a850b4e2a7474e8a8d0a9a3b2454a901114f2178c1d281aca023191c1fd81df19e23bb64b086789d931a2405c80b5013201cc03a936d0b923cec2378023087216fc75a8ec90ff6090439b827705493a762d38d018bbe1d3474245a78b4e2a4405b86890176340454685d90d223a747768aad0136025c5588ef115422074554836f154a39a43344eed8b4e2a446808a8d0bb21a2405b80bb0d22026c04b86690c76404c24b8aa51dda4042809c5a71522340454685d90d1202dc05d86910c7602d426c86fd202340445444be58ebe2f92680cd01155a2ac454483c90b4e2a4433580ab13e20fd480994591529404e2d38a91151234045568689017602dc2e286910c76404aa07c18b08393a8606c835302022a02680cab115120f2474e86890b4e2a4405d80b70bb620743488aa90c760fd47508a9526da11046808a851fde0cf44ef89e51196395c48a8843200e515c1bd841d021a051c2df847309721ed425a4d0195123a741fa80b70d1202ec2d38a910bb61a4431d881d15522ac41e48d0114fa0c8ca07545b9d8229e2680ce9d103a2aa42d38a910bb6383c1cd8aa51fce3402750c0b70d1202ec2d38a910bb63a843485459823217749d389cd0fce29e40ed89bb1372271465e8c5b10863334536841b09fe0b244aa4d019a022a82a2bc09b0132025c2d38a9114f23b048b58689152a43e479d83351f5d51561ec833506a5512e30c8617178951160268e2c9d3b169c5488e9d0b8a025c04d80bb016e1a2433486949d1f20540dc85ac8b4f2ac42d38e8f0ba2179c54a8a8d0ad2512c4dd8cbd28a631a4a279444a8a70f74a28c627100d5116a2589c51086169c74785d1152a15a455889b919ea316ca2281410cd628d405589f128a2514c41b8bc510b22254a1681e110260bbc210544ba8963a8aa29c3db146a02ac4dd89b9197a316c67a880510b21db43b483fd15422aa44098d7b0f222a92a28c5a728962ab4a228ab1028219ac05589f1112236f40f083db0fce27344e282c91086108aa27c625089a1612747c0bb016e1a24348863b1d1e512c63f8aaca8973a34a25544587fe512c556944519f1512e05b85a70bd21a2405d86910c76512c40a544d816e02d4038816902ce034c084544b93ba3a6e65e8e9aa8930e743fd4e9b9562026404b809b1532184c74d544798fe204aa22c099012e026c32b8a98a88728d405589f1224f0c6c89354418ed20c843dc543f848a4952a1ec773154150ee39487f6a8734cb422b5311a62211f4a1bd2e9122117ce3978d748b4f169c2f980bb016e1a2434a8ea18b463a822f9cab10132025c04d85f30c262a625e8c0e507b20cd45e89416a86b1e342038812a8670f6c3b489cca86303941ac542f822a196c2d651398a52)) (q (ReplayFast.packedGroup 6 0x35dc48a89a3051e434c35b8df88f67168c21a8881035a38ec3d98e0f148a0e5c9078a889c77169c54e8e6914f2077c32381ad110210d45488fb71c760e5c1da8a889f6f1e0c2d38a9d017602e4707874d154a1e145548ab10fa218743af86751e5b3a1c4014e3b9522169c54e8e6914f2077c2d181ad110210d43c186a71e5a025c552878515521d1c71d8021004604ec9904f2d8ad2169c54e86470e6a1bc423985ab13de259477fd4050ce939a60d68881086a1e0c2d38a9d073a39a45528f2d15523edc548856915623bfc30e8eef1e4a11cc54687350de13ede2d38f4390464142796c5a7153a02ec05c872f0fa21bc4558875f08e63bbc5488f058bc648ba777c6470ad218747824e8d9f6e200a734c1ad086a0e742d38a9d0c8e168c44080bb016a026c36a878515522ac47348a910c3a38f454685eb0e8e4b1495b84d89cd31b542d180b7016a026404b809b0bc63b0479687fb02d2059c8b58a8d0e92036408683d908fa29f42d8821b127e377e69983588f672a947968eee886b169c54e8aad1cd22a9438087e3138625a44dc883d18b6270466488810f061e1455487b30f221e3c0d6836d146a02ac21a8a950c8e04646ef8e8d0cf23d0c0a085f5094e1544494913310b13d0e2d38a9d086a2a543238aad1cd22a9438087e3138625a40d6836d11021e3c3c8878515521e0c3d989c1199226e441e81191bbe3a3433c8c5b1e8644ce1ff8d509e8728d4055884f107221cc49793bd22cd3a3638085a7153a28d405589f103ba077c0ec884f10b221cc6de91670dbe11f4546874b2265377e38087e3138625a44dc883d0b4e2a7451a80ab237e077c0ec8a79109e21cc8b3847d151a178454885690c362ece2298ee4886b169c54e8aad1cd22a9438087e3138625a44dd8d270d363a3453c81df285a1ae45d984fb08692ece2d38a9d155a39a455287010fc627144218e8d14f2077c4dd8d27285a300c6e689c31a3e22043c8878f0f0a28d405589f117661934407809510b2108420e88c51b7a0c940c68dde9767169c54e8aad1cd22a9438087e3138a210c7468a7903be26ec693942d180637344dc8c5b11021e443c78a35015627c45d9940d1b792ece7348aa50d36169c54e8aad0e021f8c4dd8d27285a1ae47468a79138625a468f88810f221e3c3c28a3501563d0c5d981df0cf244849b44f43955a39a455287010fc626e462d8f42a85b169c7348aa511021e145548783017602e43af88210fa550367a18858a34f0b241678422a20713fc27c867a9d1b22047348aa50f0a2ab40d6812f1d1a06b409785a7153a2ab47348aa50e021f8c4e189691376349c44087910f1e1a6c05589f10baa172c5468a91281236d488182cd101e50b487190b917893a3638087e3137634cc693869b016e02d40558099012e27c404d816102ce469c06c839922d617c453e821b264e45fc1ac84fd07ae0f6485a4e69955a169c54e81ad11021e0c73487e31372316c04c809701363a343da8814a80f0b1c192510388a2169c54e87e31372316c4dd8c691a4e28d405589f1280e4c142c685890c3e1f6440a8d05180a19341669102a80f11442d38a9d0fc626e462d89bb1a4e06b451a80b7016a02ac04c809713e2026c06c815f072a0e648b58a7d0436037c92e834f0d3e2054682882f0c9a213a8b0c64b22c13d0e2d38a9d26a22a22734c6fd0e365032440c1ad11021bf47348aad0e361c043898a7d154a2aa43ca8d529cd306b44408b97152a169c54e86470132025c04d8f431c1e29f438e8a8d1cd245ac40889dd156232f477f8bac9cd3169c54e8647072e29045228a791cd22a427a1c1ad0b4e2a744408b97152a191c37e86a700e62a9438286ff0e0629f45548a8d073637dc79693491522090468385eb14f239a655881df0c3a3b3c6ff4b978dfa1a9c0398f43172e2ab47348aa50e0a29f41cd8df726920902734cb97155a383c7348a7d0e3a2a325cbc6fd0e361c0438c8a7d154a2e5c5464f438dfa02e405a8f43155a1c6c3808a7d154a0e4c6d14f438dfa0e5c3fd85d3151a1c0c38e8aa51c1e29f2440ce8d11013aa634d86e29103169c54e945d154a1a6ca2f8aad28c22a54323881913be278c4f28977126a21f46bb88cb13de394c4b4884324661b843718473090a120c1228a8d0b4e2a54552869b153a02ec05a8f4315223cb42ef8aa91d52134c3a6844114fa1af4191821b242622027a1ca8d0b4e2a7432381ad146a02ac04c809713e2026c2bd8569224604348719407182e17ac8b58a791c4e50bc088861b14123d0aa30d45f155a5174552869b035a0db42d190f91026277c4f28e5310861b8c12285a7153a026404b8a89081e472c9478a80a8bb06b4a2e8a7d1c1e2ab4a2fcd2f1025517640989df13ba344c65e9281155a2ac477f8e999d32201277fc76115521cbc77f54578132025c039807107d6103c1b18389289b081c11e520f8b4e0ed262ec7651b7930be1fd869b0e0a09447ae86e2835b2a140d68a7d07f6169c54e80bb0172026404b809b1562515ca2687611552483c3e887d30dfa20843f6872f0fde1d1c5528a8d0d36094462e878f0f2251744ef8c2ea8bb0fec51a80b7016a02ac4f88e571ca64ccc1bf86e5067e0d04086847702ce20bc53c8113109d31763978c5d1549513604b80990136169c54e944d15093f767ee8f6ea8af) (q (ReplayFast.packedGroup 6 0x27c42c284410d9e1d043a18a8d14fa513c221914ca613026c04c809722d6169c54e80ed152218743f38e0fa61226ea6e6c3cf2701253e1e4930081db169c54e8075154237345568ef1151a03b4a398a790136026404b8dc722d61d0c3448e0f154a51bc79d8a9508fa167c23186471d6a4d244a79469021a16c4a33893ea8df373455680ed28de51ce03a8aa128e31d0c786546f81da37345568dc700e229e408280d328d23ad604d8099012e371c8b5807515421d0c1cd8a851d6a0f64a36c3fb28d72ff46675469803e169c54e809b0132025c0768dcd155a371c8b5807515421d0c70780b9016a3f9c15685c904ee2a541c583ed1aa22774a33ccbd28c22a226e3c07515421d0c05c80b51b8d373604b80990136169c54e8dcd0fcd51963258d78a8c70404a2ec39f06cd392672489ca9c1f03b403a8aa10e5a02e405a8a8928ba2ab47078a851d6a3fbc4ee8cbd28c22a046e3c2371b8d51861e78804a8bb0f244e64f0d8bc63b161d287fa81db01d45508a7d01da3b14552945d155a1c84786545d94fa03b47628aa500ea2a847788a8d0e463c32790c5a7153a01d45508ef10136178c2e48a79152a077c323945d04de3c8425086f10f0620444f2884322653c8653e807515423bc45468a79009a2a5434485a7153a025c01084630276424c2cf8cd101b20fb40a98f211aa151762e485e300ea2a84778809701361bdc25080210046118c09d8c1721253ad634485a7153a18ec3238a951e7617243fd8eb517fd43161fd92549d8b01d4550870f0e222ab47788a8c9d430b2c16382889b9b26ec65e880319f7183c54c40ed81da2ab42d38a9d0132025c04d8a990c1e3a7a076ca7d00ea2a8404c8ec50b922a5467d8aa50e52431423986f70de2517423180ed04e6081c3aa86cc81db01d455087290de21e0c37b82450b4e2a747788a8d1d4229e4026857b1c0a253c05e86471bfe277c4ee89e313ca21f46bb8cbd12d2210c0ef8bad02a619d41458dcd01d9517603a8aa114fa3b1467d8aa50e52431423986f10f061bdc2e48a951de22a342d38a9d01321b3c103827328ba3abc55450c594fa3b1467d8aa500ea2a848628f0ca8bb01d455087290d962a547508a790b4e2a7404c8097013651743c187c31bfe1fdc4ee8397197a2eb48b5545d8b4e2a740ef807515421ca4367820f1de22a3402686890de60914145859f11664d6e06c8d1f02a5431653e80751542169c54e8ef1151a3a8453c804d0a9a12ec48a945c99f7172467d8a949e334d6c4c44cfb80ea2a847788a8d1d4229e434485a7153a077c23e804d146a02ac4f8864725d221e4488815319f612e2762c075154229f486290f1154a3b1478c8aa89d8b169c54e807515423bc45468ea114f20134344854d28c2245486984bb08823b149b68a94a8c3169c54e854d28bb26847954e6984a20cd42d38a9d0a9a01346bb8e57122a0a34145837d21a612ec18c8211084e11ec73450c594fa3a842d38a9d14fa01d45508ef1151a29e40268099012e026c0ef945d15020e5c542945f218a21e2a2fc68902a6054406c81171e762a52a2eca790b4e2a745d683d913ae210c9038a889d431a2403a8aa10132025c04d8ec10bc645aca2e8aa90e762eb41ec89d111961fec1ce8a850b360cd4750545d8136026404b8ec122d601d45508ef1151a169c54e854d1e56267c65e8baca8af4f4498048e7841208f21f1c8e707c550b62d38a9d0c12187454894118202167aa06c3d9255a50164e888049f7731a46938fbaa77b09841c45369803e042294fcd271a664a7a988c41d08460bb419252b7803e081c7a84fbb9f761612907c33506f93ede228861d10c903b62d38a9d015627c43108623106e21b40764e69946a02ac4f88113021e2e926fbc69f03ea1aea5cbc3c106c922063c8881305ee3aa241fc37d1a4a0a2a3d9c33517b910d60108104835b3a9440940758b4e2a7405d80b9035a22043c184350f662a545cb80751c1e0e6c55287850d362aa455887490fa237dc3af820f0d761fec5ef85c913a62a443f6c61d100501d621a81ad0f662a5474186890d4e01c453e80751e761fb4082839728ad1fb62d38097013604d43338bfe80eb1ecc54a843511021a9c05d80b500ea2a447348aa50f0a2aa43f68a8d0ba61d1c96284d9087211c23f6c5a7153a10d44408e69154a2ac430e878515521a6c0d6836d0f6643e454a8b970f0602ec05c804d08a230d441f875f09721f4c3e884730fda169c04b809b0cce16ea734c1ad06da10d43d990f9152a2e5c44087830b4e2a748f38a8d009a114441f90d3097215342398aa90e5e1bc241fc5a7153a06b41b684350f6643e40ef8099012e246c441815302a20394086941115011ece44084350f06169c54e80bb0172191c7348a790f662a3441f8a7d1f6e38ec5488aa9241e2a9439786f10fa22ac4239875f1ddd483e38e85a7153a191c51a80ab13e24c4241fc7b3151a10d44408783035a02ec05c80b51c1e0e6c55287850d361c0c23e8aa90e9237dc3e882ad041e1d7c122883f0d753ede21a87b3151a169c54e8e6914f2191c2d181ad11021e0c51a80ab13e229f438e8e3b15523edc552847d15624ba44759133a3362a227dbc689017602e404c809701361cbc3ea86f1094210e4010813b0b2e103c3f8838a9c771c7402681df0646153433c896512ce) (ReplayFast.packedGroup 6 0x2ac4ee8075154201c45468ef11d362a42055cab101562ab403a8aa100e22a3407687e70ebe26ec05c86cb08d233ec54840b995022a140558aad0fce27144218075154201c454687450e7a29f4554894f151102ae5408a8500ea2a840388a8d1de21d0454880b9152a15a4055906914f22ac47368e17146902ae54a85a7153a0e8c53c81df00ea2a840388a8d1de22a443a080aa817301d45508071151a1d0405d85d315022a143fa85a701722ac4076875f10460fec77c87d0950301d45508071151a169c54e8a81155a35ec2348ab101da1d7c36586fd0e8a1cf43f58a7d155226ec4e28323197a210c54483c9199a374ca168a789af72ac45488a81155a320467dc5a7153a187477e4a8180ea2a840388a8d0b4e2a747788741072e2a447f49069152a29e40ef80ab8156259449a8ab1146b01d455085a7153a03b430e875f27ea384a05ac01f04623d42055c5a7153a39b477f407180ea2a842d38a9d015628d455880b5155a1cec366820f19f601c45428d7b1502371c1cb8a7d1c5e077c0268e6911de44ca734c87d1aee05444bc828a9c5f01d455080b5155a01c4055873b1af62a045588a35017202ec3e887830b4e2a7453c90f91d8237fc548861d0ad250aa6bdce6915620f6405a8aad015628d403a8aa10e761b3410789df11963cc45444071816a2ab40558a3500ea2a8439d86cd041e2ac404c8097013639a44ef88cb00e245ac552c3d91cfd01c673e8a911c5e02d45568dc714fa02ac51a8e6913be394c49a8cfb017202ec03a8aa10e761f443c18071088216146bd87d91cc22a9273ec0b5155a371c53e8e6913be21f42d38a9d1d8229e40ef804d28bd38be05a8aad1cd2279442183fb0b4e2a7455880ed1002187420e8a9103be516a67dcab10b4e2a7471780970132026c67d4e2f9cd238bc4ee4e69816a2ab40558a35017202ec03a8aa10e761f443c18c01151138be05a8aad156232f46d58a811b8e29f43888aa51af701d45508d7b015502d60558a350b4e02ec05c87e1016a1bf441087d69a57183c66640b58b4e2a743f080ab146a02ec05c8099012e026c41087d30f063a72055cab101562ab405a8aa515521e142d38a9d0132025c04d8a991512190430792f3102d02ae2d38a9d1552153455880ed0156344c74b40b58b4e208c6958075154238bc39486cd00e2118c253809901361fd43fb90b11562178c25080b514f21bdc75a8f2104e538be2d38a9d155215340388a910882169c54e8099012e026c54c86410ad6182c84286729a87351c50a4c978c82183c339468998d2384a2fac35106b20cec07545ed81b60d5208cd249202102d604d8023040e128437b407180e201d45508d2b0d9501c603a8aa10dfa01c454a80b5155a1cec3a18729155229f4552847d0b4e2a742a686470f0a48c479440b58b4e2a740388a95094e01d45508099012e026c3f080b50e5a04642f685f50d1250448b58d43151102d60388a95154a1bf42d38a9d00ea2a8432387eb138226e44c28ed480e716c46118d5080e302d45548a3500ea2a8439d8aad0e4e2a9439f8a7d0dfa02640388a810da208c413a80730f6a2a141288c97021a1fa44dc8bb706fa0cf45444c978fd227044dc898518b62edc64b8c998fb64cca64bc6e508e6356c2e147b5825e0e541c6407380ea2a8451a86d1041e2ab453c804d185609445428a79009a2ab42d38a9d0d12129c0ef87e31372270c62d8d1f02a2054c08680d90722167c1f685f7193101c605a8aa9146a01d4550873b0e4e1cfc37e87b5150a0d1c0388aad0fd2270c68f89b918b629f42538075154201cc04d86d10476008c10384a31c5e04bc1c885c307da325a717ca910b4e129c53c85f701ca013473e40718d1201d4550807300e21b442cb859f0476172c6edc01f020928d603a943c8f6b01d45508aa90e762ab437e8727154a1fa44dc8bb70e7e29f412890c4816b1bf403a8aa10b4e2a742a687b5155a1d0c3948a7d154a02d44d08a349a571d7c74c4ccb809a332c7314a35864627c63c287be816b1bf43da8aad00ea2a843a187290b461a249b689f11ca6245472b8d7710fa24d42d38a9d15222a9453e854d016a2a1487c83971d060134869844d088602dc1078231051e0a2c990831f049604346ed814e816f3d44a01801f264102d6344936d152201d4550874314fa02d453c804d1c5d02d603a8aa10e8629f43948aa504a21bf405b80b50746175c0b4816701b204341be87db0fba1b942c484ab1c5d27c672b887d15222a9453e85a3094e02dc05a8099012e01c404d916b13e20cd41288e6906fa29e408685d702c204242df8021094527c653e809b0132025c8b585a7153a43e407292028f6b1bf469585a7153a153474c80ab8b4e2a7404c809701362ac43b387690f6a169c54e89df2686259451a80ab13e23c5433c8811178a4f54a0a4e9981da2ac25d0c61d1741386e4e8905513a903b674c89d11a263a8c74c89d110fa24d42d38a9d21c203b4548861d00e601c4a218a85072e386c8a68a949c372a141cb8dc714fa01d455085a7153a01cc03885a31fd243e454681df009a054c1f58e1aa29b382406c83eb06c943865449309155a026c04c809722d603b454885a7153a18741e7880b13a224d446590e10ad62a62870c337079e0d4c06f8c09041e43842d38a9d0c3a01d45508a350156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fec2e154db817e0492a58c3c9231a52c447653c589724f1425e54d9855a0aac16c832e9c2f0e4c70b54d7810211ac2cb54d580fa066c2b186909ea33d44083807b0479534e65e8fa09a4301343f58d21029d53460268c2aa99f1bcc13880aaa99b14b425054cb8bba51e42cd54c984724f8436848a189261702178c1f505e20afc450536f8ad24dbc3f154c78c8e187464188070fce26e44e18c5b12d239ee73d8d50a98b184c30254c387b20bac20d8351275e09ec450c25b114208829e0c3fb0dba1a849e051ad87b223bc4e889df275610745d68dab05924a540c591aca98332a466d85eb0e9d52fe20d8d3906a152f61ce839b00ad52ee2e485baa9731d342ef94b787361feaa5ac39327c14f061ec83351026277c4ee89e51196395c65e884306f20dec6d58bad275e0d4c9e6818f09fe4f02a59c22b0d9d52c665e8c4ea95f0c8c90950678de6419c37b54ad8ebe37eaa25c3c907ea333499e841d0836185c30c93f7178a4a52939c9bb137232f462d924b289649cc3c58655102149ce202922324e621649c7544b9372316c92589bb197a488c40a8d050cae21645d1944b271d52ae30c8bc6a9531f6c1db4c4587de311215bc2b70035529e22085a09cf30d8c73c8368a94b11f43288b2ea9471944784491d9026341448e53f7859e4fda8d7c2cb235d5286a508adf0e1e2dc2a50c7010e362b829b5cb770e362b9a038c07126d54e36038938ca7c301c49f053e580e24f92009c07100254436038910ca1bb01c486e4cd580e233527fdc0711ff5006e038801a803301c400c401d80e200726bfc0711afd1dde03887769b3701c46cd4bfb80e22fea02bc07100ad0166038805897ef01c45fb408180e202029aac56926aa1f9aa4fc701043a300c1678350a93b1cc43cd84950de9526e5368b64a9331a6c38086b89c8b0e6472246338cfe18caa4bc19d259952561cc908ca9270b841b4515f80e200748af508b90562f1419c908aa7b701c411b93daa923301c5db943d0fb60df2a47cb0b04a22da2a46c6930d2e142c2b14c45988a1f92a45c81d1a39522663f8a6ca90f0b7c0d283eaa90b4f4499e54838ce6448491b548180e21cd426a84d10bd6015aa3fc3ef188945c6038801d22e13506038838d0dee3504379547d8b7a51ee06981389a9b35348bf454188f6150425d441184a21c1434d821b0d7a25cc4be8bb7116a23441bc828908220d42a3cc0710c5e18c40405477903251d672a8ea8a8e70fec40c546f8e263562a34c0710036006400e895ca8cf21a443842b986120ae2a2fc07108d2453c36586cf1ac2144c1708080a8b726144f094438f0a37faa1ec2510e221b92a16c533087a13aaa0ac7370de5308639c8c20a82304d41c853f584563ffa9abc0a3014e12849a4c02102754cae0cd81eaa64b1c9c37953098e561bca979c19b0d214b0e3808af8a527124c2dd48a19142226291cc3db0642106a90ec549089e12ca90ac89d044531164e2884313722edc4dd88e1197a0f2419e8ccd267a488c80683b9076e13fc0c28dbd05d607f462252038c0a18040db9374a33f0c9c3e9514d82660272899c75f0a7e1f3288dc61d0c8e38f42b489df13ba278c49a89ef197a25a47098e090b56200c4038a1508a60634242876d246d0a8e03882a300ad445e49391188703100419e8380a1f315a479250e1876a2baa724ce49100542be1b78afaa13f0b44196508583020042635c04d18d541562288864a05b3004464933ca04f098c15550118b9e16ea7dbc2710de53e9e29c80989f134cf47b9c8c91fe53ca662d88f7102a204430082fb0a462472790c7470bca134277fcaeb067a2ba277ec63d0ce53bc62b492db10053b56590821b15a53b067d38ad09d6b2c943b08b209d472ba455a8aeb1d3b0fbc8c64e9b80e2006488b4e998d361b8438286ff15c53a0e7dc8b410c262d6a73ec315054d39b609685bc9c5f077c4998db69c2f09941c44dc781ca4c920f7c1ed03de066c02a81649b0b28f469c91dc9af701c400d801d003226ba6a0c1cb17ed33fe22084d699f70c3c04b4cd7826e16f204bc071012d30964188c2498df0cf467f4c358fb240b2556c569204d2a463818aac94b309e452c4a858ad62a4231ac729150918ce319807d0c69309601e921c956302cc7b94aad8d3630d2554c7151f6d155638e85548ce31c743384a05805a2812508c02d14212a863878cd6953b01049614a91866e4a4a102c34704092a3601f909e95130cdc9ab4a85a366446a540ca23215d29f63be921494f31c5c91c4a618e4a400251ac705233d28a63ce932a92e302cc514420b860e082a104c209184920b6038801b003200744b840ed9e4a2c0a055cd8500e2006400e801b14c1026e572826916f502660388d40812f006c7c440759696448c5ac407180ea2a840388a8d01da1d0439e874514fa026c04c8097015645ac4168a8881db03b455845a7910624ea076c09b0132025c055916b00ea2a842d38a9d01da0f643af8a350d9a2a44107861d14f22a146b78e7e94f303b43af8a35152201d455086cd041e2a0453c85a7153a187404d8099012e02ac8b58aa91e022ab2554c071151a01d45508a95873a41a2540c09b0132025c055916b07b2169c54e80e506b231bc8a94a3580e22a3403a8d67154102ee234859e81730e241f68812815702ac4ef8d131d46) (ReplayFast.packedGroup 6 0x10401f86e4a8a30ff44095419863a5062473c3e128a10b4e16988e6a7e7514c9f953478c4e4d1c403566388a61dac35c5661821a0542a64c07f2991597e6008b18acbb3004575565b867a46a46f381b3018e2e9ab2ccb1120da2b42b2bc6270c4a36f2b2ac23721ba1b42093c12700891b16362877927c1594e3c28b0eaca31a843704be59a6632f4a308be51811592641c892f2c91592e0dd964aac9f0f3c19b83b6ac9b0f645f746a5849e1a92b25c1b102a1592625c84bb09ea154ab23c1db178d591640a88112c421e14b0f564396762cac30e8b30ab870cd457695c3159d590659d847d16b125d64ba8812a2bf00648af563f87b22bf2b1ecb410a9a2caab1dcad704a22c12b1cc69b106958de5718b8116e62c9457d821b002958d658b8ad5166a57ec58156339ee62c7ab18c5e327f958be585861d160958b61c98364ac5713fc402562995de086c56b562787f62c4ab12cccf1619588e2b48dae97ab2bec5aa8b472c022c445ea8ac8ab1356245734cef99de283ab10c3fb1621587e1fd8b0eac0358045a3561d841e1b0298cc09f0142027498c561b96fa2ddc5c08ae7162a58663c28c2eac2f0dbc590561584e20e22b09d5ab264158464ef8ff0ac1f081457d8af9159e2ba412887852c1b100472d8bb0ac171e14373560995f22b3c81b8ae8ac0f2dc45708a3d15f14e0e9c18afaac0b56a45a25603ab6e2d6295acb6f15ba4ad45855601970218745b555a9ab522df27b9cf73199957fe59395fd999a232460055fb84a23d32afcc807079236ac57555f787920f6457555f5a0ea3002af9d089009a0782af8c783180157be1fa8b16abdb17749fe55eb8316108aaf4c5390945579e62490d2abcb4cac34955e3964a081457d55e1985a269aaefcb29163e187458c55dd87ea2c8aabfcc012afe2c7aaedcc5b2bb33004acb8812abaf03fca6555d58c8e2c6aae9c39306c5574619191b8ab9f2f2c9f155cd876e06d40bb55cb96a638645635413957a421c56b4d03a8262b821dec3bd1a060ee2ae4cad928262d52ae3cc3713fd57164c2943cab8711f4a1e51b196362c1c1f791b0ab832c0c6d78b0eab7f2d1459e8daf165556f60728280ab7740fc54d55b9964e2b945bd8b7f256a2c4aadbcb4f0c3a2cf2aa2d54515d5087ea73821eab6b0fbc58855b38502063c77255b186462b7aad7c33d162556b612b811b15392fbe5f787e490b70cf442d5555aaaa2c02ad5c0d3008956a630e8b68ab4f2c845d88b0cab4b2c8c7f78b0ea63300646bd882d00364c62ad1c25f041956865ac8b4b15fe334c566559f844e0832acec23306c5566e586836f16215666116820d05aa0da2acbc3fb160156561e783bcab2716fc0698f549e7b39546004eff9e7a3bfaac8c4011609563e594840116294e860b48a5127420592ac6c3f51641562e1fa8b28ab13086c57f556d96522c541f7956cab0f2ca45b78aff23922b32ac2cea315e9560e5ac8aff162a1ecc566558183963a6aabfcdff163555f66d58afcaaf72d2c2b48b58aaf32c641028aeeaaef068c0d28368aaeb0decab9cb1b022e2ae266fccdf1c2555c61ca8366838f072c0e380d7013955be1e78dab24de0edaab6cb29162a2df45c191b515cd55ae6668b20aad3208c69d556790b21d9c6de555196ea2e0caa88b7aaacb4f34a615543964e550c57255638a0a10ec236556196461e14592555f96522b9c52c8afea3632c1c8d88ad8aabb2c6c1028af0aab703dc06b5559a8060e32aabd15713ed5556a9d8b1b1c322ae28d4c33723513b5676a8aea893317142de85bb1d3604d424c804889831304aa95549aa923fcaaa9c439094155461b78b7eaa9f01f403f83eaaa9b0f6457b538396f22b8c59b8b1115924e0c5aa554b90461fe2aa4d0752335551e40a88132a661e14a9a5545964e2c648a38ab8aa87296457e5541876a2ca2606c33718190a0614087e2821305940b3819b021154fe5b48b2315f24724563553d968e15a45aa548fa91e2b72a9dcb1b0ad22c62265c4cb098216eaa95d52b168554e61d0836288232ddc5be8ae7162a2bfc19a8410aa6f2d643238b6eaa5b54b45a8553596d2191c5a9553396aa191c5b5553196f211f459b552f96ae191c5b6552d8c8e2d9aa95c61d16cd54a619a8bbaaa4f1424236552589ee255298cd31912dd548e5be861316bd23e623e8569096630b447c552182d23f9c02d4c3b8e0230ec75441d783ae19d40dd81508d3314242878698aa3f384c2c2856b169954762848562aa371764a8355198de21bec3968272aa2f04cc2e155158e5a544e1158bf8aa231104636550f846e2fe2a86c5cb27f94e8e0ee81df27454e9608093a4aa171cb4379504d82de4132a84c4971ae93c8e2288f22aa0f1caca2f46e9959a2e043748b6eaa0b49bc1dc52938b8e4a4a082c59d1ac204121c7c265071d055e2cf81570b2d1a0e341867f0b2d540ea3c859b29aa0412a80c7190fd553fe24e8048a9fb53b437954fb87b21072a7cc72d0ded53de34c865f0ac546ee8dd8390a9eb04dca764fe59e2e171c2978fe4a9e70734a7654f1a35e0c74147512f83b644baa77c38d0df653b63d0879f1d3553ae3cd879d1d3553a63ea87cd05ba0cb2a73c89d10a153966bf87d0a7cf4f9c4eb54e387263dc2a70c1d5178d537e24e849f003201224dac01d0032006c4da54dd84e2)) (q (ReplayFast.packedGroup 6 0x6400e801b13495de61d28f86906739fc1a9821510655dde1e183371b5228f4559450d8a1a15927ebc5e70abe3f5abbac3f32351187e073861f0b0d5dce0738586ae4f1d9410e8c02a6c315ac9b054838056520a47cc3d911f1273e38289cea71f488c9c756c1803e5c9a9d1c0af2745534639294d0ac731c0cb1c54c58ad65312504c705141159a63b296c0a6c300ac9b05483a07e520a97cd03f25f1273e94689ce95634a3455852a381664a8a899c3fb22654f0601f93c0a52b02c494a4c35808230d2ae1c7db2b8555be19b956e9a9b1c146a644158cb2105289bc485226d4e8e01493a29a431c9469054d583465352a90d0692a4152461289490ab2b1c04440537d8e224df252cc34714b14b9600e92e4aa2b1c14b34521d804654527f2c4931fc93fee38a921c9dfb182c77e4dcd866e37326f3c3351bcd3c8619b95949b3b157c7904d6584e23fea21dc5951b390b8e21d8d6480e30b8c0385771866e187496d8daaaedf02bc0588422aedb1924bb5c1d90ce95da63c482eb0dc55d9e3c38ba2ae470ff43c88818997732ec6d455efabde2cc4b918aecaecb2cc457691cb1575572eae58b0eaec72cf455e8de916095d863eb8fdb0ac15d7e44281769f3b3e7459e575d999a4f448cd575baeb61c443848ae2aeb72cdc3858ad4ab8b2c645a28b3d157a2c14b7f8b2b15ae58ec08b847d07025a8c46c87d92b8937ae2ba8deaaeb308c49f257578bd25cf2baacc5b1df15d4e2f28d06aea308dc1d093e4ae9f17a41d187feae9b039449a88cb19a642041ac574b8bd25122b9ec3a50ffd412e1fa973c86af11f42b488cb13de22fc1ab96230b5e1a8435180df0376412aba4c23117f1144e30e8512ae8f472c83a8d50ae8b0e8c8345591874a41a28c6d59116822cf45828abd231a5d0e6858de89e7b2e04b8b8f3d138d041e2b4869b020d44ce19e9132ae830e5c3fb573f8bd23b12b9ec3c9066e23e26f4c33d1bd15cee239853f09a15ce634b868f033e5bce0e081eaa27715a40544107a276041a9eece532506357410793dcad6b2dbc5b396b516d12aa655487d91e495aaeb558b42a2b722fc8d65133a35a395c6f348f981ca22368ad91ac81ab03541b283672a9e5bca0cac2df0101041e2b4869b111a2f7c22887032c7223e435c87832265035606a8195020d5cde2eb8ec4a40f077c1fa88ef12ca277c903842121f619ec9a88c01078a0f1c1778547178d2f9e3ee8be706c95cd6afc97339ac6454ab98ce2715995cbe34d845124d5144e3238f728a17144c28587d6ae5b1c4456f572b922e12f2b94caf71ede2b3ab93c13526415c961e18bfcae47445455d5721876a2c8a935d26b0b0940ae34d902aae3f1144797571d8e8608124f6c9ed24a95c6e5f487b2acb70fbcb2d5719840a2bdab8bc78517015c563c28b72ae2708e486a5711874617a407e81e92a415c3ead58a4cae1b0b6416d8368adaf0064b6b570b841e03641b35617ac2e2c929d0c1010746178c9d057099cb20dfab51cdcf022e5a8c4a357078bd2413ab82c5e919b53b462288ed09ad711441b2836301b2083c6b55703840e011a64fc47d193d496e92d8ad89da301342008ed0ae03008409c56ffab222c62b7ecbed1ab95bee1f79114ad7f039cb5f4ef18c3a3bc2a82c33d07924cf41f79504a1cb43945ab56f9964a385456956f796f22c44afd8ae2adeb08dc9e356f385be065c04056f1960a2ba46db8ab6accf13ecb3356ef95ee1a6c57c56ed93a24cf2b75ca1f153e2dcc5908c4516195ba60e181cb02cd5b9e3b0933cadcb200c40383c91d694b9600c801b25ca25bab6fd6df16f55b8eafd8be928795b8658c963b201a2c12b6fd5fb16255b7655196dbad1e2a2ab6cc11d15395b5e00d801d12dd5b563728373111d5b465b78b1516b25b4456656d396462c6c58b953b1b5d5b460ef89f29a1f05dc6878324ad9f2df4b118b4aacff2edc1bf56439676590cb3f56cd8cea5b0aaefd33d2bbd5b2e5ac96032d93333458d56c7969e2d648c68b1aad8b04a402256c3999a2c7ab60c7631b7a27e41aa90bb0d6e1622b5fc0df14215af63ee90de9b8b37145e256bb9caa271ab5cc2df05b60a926acc69b1ab13f562f3839f01fa07a47ea56b7869a1af2b5ac36f16d518b603789570c595ace3108802ad6332fc78d50bf970242fc59456af833606741b256ad9572333456656ab968e0dbc5a556a996aa0dbc5ac40c5818a03aab53c56f01d15a962f093fcad4723741bf56a18ad22c1277bc01d1ded16066938d330b02249ab4fc01f020d5a76547845123f15a164249684ad370d3414056998786106ab4bcb1f066e2bd2b4ac0b3015e19eab49c18b26215a467f98aeaad1f02cc0568a9308fa12eab46cdef0fb2513ab45c34d0b115a261c98b129bc716342c280e71bc55a1e3b683d110095a1602784bcad0703cca2e5681999a2c8ab3fcccd162d59f64d9861d135959ee9ea8676acf327448d693f387fa4fcab3bc78f090a1b825cfc76b2cc62e7c3f65675946a2e7c0195673815e02c42105171803245c2b38c9290aa159be4e189691376349c0ef91030cf613d4a4c414d81920532176d10510260bb417b8288acdb04340a6566b8c9619345d18bc50c460f744035669849e1e44754566789fe1ae2a07c9c5108626ec65e83dd281e201a9bbccbd1a4e1dac9bb9498accb) (ReplayFast.packedGroup 6 0x634e23986f4ac7b58f45a358d19efa2cd438f8b78b19f2da45a08b312c462d3ac66cb411c122d3ac65c31508456326a5087e4b18f01541544327864e1d2c12f8227054d63161cc80550651491e53f924714f5630e02a93f8b1831c6c57158bf8ec22bfac5ec7ab31772c7c6e98ab8b1732ddc8bf8ae6a92701c4a4958b796ee357c5be54b38e8a52cac5ac72b301d62ce27d84f50ce562c6248843eb15f015c26a4c77961631dc55b42ff85fe0822c56cdeb124d62ae3ee83b8b153423c3e858a7b1421c34387877325622b529e8d22327a248e27bec7070e1a2cda3c3c47d022e373c9448f7d0fb21f742ba87870dca2f741fc8ba6acc3226c5d144ad88e612b4b3058a5b1162bfac51c22f0d996286380870d1665627e0ec912697e337d45f89498b13b0cac15782e10fa1626e1cf93dab133537c378589796ee2bfc9938ae6b12b1c7c59958938e2a2dd2c48cb810e262ddac47cb811c2a2b9ac46cf4d1615622e8d48b28b1131c6438d8ad4b10f2c2c8358af4b10b077420e5585ab0a2e02c41ce3b16ed620613494d89b0b2b9c5bb8b291b0a2bfabfcc3d92ff141ae1ec9307066a41aa0f6c1ed0336067c2cd587f8d3661cac3ec71710c961ee07a859cb0f3177c683558595922c445b58b55164a5d0c74e4f0f9e1e5612c3bc5e3262561d61bd8d0b29f561ce78c87dd258d581eb038b22af0f177cbc34c278e82309ac38c46321253c6623e8251022e3c64a1e52ff8f424bfac37c4a1307561b65fc9093047601fc236586b84d20e6c6a08f70b0d32bac58c8b0117a22ae2c33cb17164a1c8c56958658a6610f4c1d4f519ea22932c31cb25201a2c4271dcae716762dbc71d8accb0c30e8c520585fad5e07b2c2ed5b10835616e72b8dcab0b3367c00d4ea59d4a2042c2bc75f21a1615629c853d0de1614e2f490aeb0a30c1418086f28d031a0434287f486170c1c18586f2b09f2dcc5648ae301522cdac26c49f2021612e4bb86bf069a22fac24cb0b24aa2bd2c23d3b310256116c1d809917ee1bcac21d53716de2d6458a90130b55610602380490ded265e00e801b132d5f265a197c916cd27b619189ecb07f2bdc19a8b0cb07b1f64432583b8dee33ec37845378f3e02aa299c5370a661bc2c1cc6f30a761bdababc81d0e925d5ac1bd817159960d61b78c2f15c560ce3858e14b0630c8c568582f96fa2c5457f8ae72e2e0cd4c16c2511cb560ae38593d6b0530cd4817582784a260963c28e5aae5b3624599972d16e1608e40a98219192201289dcb5916962ddc59d8aff15ce44ec566581f8046424ac0ecb2116462c941b78b28b03717a4989874f0fe95a86b508b06ad535aa45a95819866a36a2c0bcac715920dbc56258158ec22a42c09c74f2e9560469ea841cb01f1b3c17086cab01b566c58757f9866a4e22857c3a51fcd26b657c8aff215e2bda4d2ca1f14c62a7c5e34997809201142e1498d936625ac4d2896f136226b44c697f9132d602e57f8b15066a2bfc7318accb01304bc1ce97d321190ca619482650559601ebff98059cb23fc2b66c61d2d9a5ab2c01cb1f30032c2cafd8adcad9b077cb6657ff96522b9cafd8b14afe72df45bb869b2fe55ff63a49736aff71f5c3e6830506595fe619a8670ae671874b9957f78fba02a2bfac1371d355fce3818c04aefb0cd41ec83fb223232f469989272efa201ab99d7331b555fc60728152afdf2af45a58c6315dd23e619a88f8afdb36ac574456589b2135c2848564a56b5be43db854d25695bdeb7b8b24afd72c34afd8adeafd30e8c45757e7878636a2bf2c74d2e6d5e4e3a183a12f2557beaf78b16afc7372c57757dfafbe305abf0cb17217a2b4abefc09919a15f7604b94d8afb70e6c7c0575baeb62de4570872316695f661cd8f86acc359842e148d381ca234abebcea52c8934d60978d34afab174cbc357d381320e32be8c045008e0e32be7c3fb1cb7396c40956058d361c0c6b547edad565ad45b88b7916fa58143b08e091ac61fb2be6c61d0c8e20545e58e08af9724d46dc5539846e54e247ac3fb1f86333c5d1966b178a275c0ee83dd11e94e7649a88bf0b0a0d0419f939caf932c345bb952d2f8a2b12be3c341105d24662b48918ad575aac5a257c58ad2187471557c380f608e45fd57c18e865d429dac70927695efe1ea9004af7b191c30e85691b56389c4e889cb13aa24d44f78c5b12d22f349209123199e5db481f8f3286370fdc18d8420af6f36e466981112f6d59462419650af77211c6de8051042e0a3abdcc44109715ede30d9034af6b1104bd9c73b23a15ec67108ab4af170cd4bc5915aaf5f0cd445f57ad960a58ec8624e878a9618843398e87260d5eae0ec8678af53010401e803f25915e9e2f597a58e9a3b12bd1ca01091156b672b89ef275249541bd95ad0b55456e19a83fb22b55e868c28bacad535aa45a8559bab362c52bcfc11d02362e92bcec74325615e6e3a18c669463179451857998f7e1d8c2a75031867a40c2bcbc61d18d232f468493e2af2b1d149ed5793846e5d64bc8c2af05560c0413b4e35a3063db25f3cc69197a249c71a8be69f2f1d1c7cb578f848a4a3a1c7c399071d5e366119622af174f0499957898e925cf2bc3c74d0fe95e163848834af0736a456250718fb241c45c04f4f8faa3d3c3e757819ac6200abbfc8c91fdd5df62bf8352aef7))) (q (q (ReplayFast.packedGroup 6 0x29c45a6527f919e16248e1cb3b08a22dda847c61312e9361e1fd8b0883c72c541fd95371b0e5b420cbc79b29d102ae055823121ad02ae39780ab0042470c40e937f032e31941cb986b0f2a418c992927f093a10e424d82710bde016c36598fb03c635fa0cbc0ab211e1cbcc019967032d3dfec958f7ea6ff02ac23197b2a63b2afc7108b4ea38702ac3978e0b2e82065c847c4392f653bbec978b5899f72ae458d953b2d4516d672b89ef1e9a2ae458d953b1b9d065e98e980281ab2c6c58c8eef165102ae39798412f8202ac05180d50b6a04c49bf40d58156029406a872f2f8635fc04086cb08ce12846ba40ab81aa1cbcc2097c12f8604cc0cb80ab1afe020436584672aa63d5c053832c832f1bccc1c879d003104cec01879b31b902ae397984100fa0354be086ef01560e5c13980a7061613ac3b9875c81571bbc07b97c10e5e5f0c1b2819701ae04ccba280ab027a0c34b0a41338942029c19687731ead035639798411a320354099983b003233ec24b98510ee61f443e7881d211d04ce3978d192f825f0c0518133065a545c0f885b52366423ca7240d58e5e610437986f70f3a537c0998c1703e216d46bf840b01a916d60bc955a83e319842e785bc81ab1cbc36584971a325fa4be097c3211e5fec06a91c3245d035609985c90fe216d4236807d03e203540e8551782661bbc1399517039e33420f1c12b03c603f40af59679e921f0c95859658f2a1fd440e87fb18ca2c2c1d198a995862d3c08b83fb0de609141bf8e5713be403c66751c3a1a23464118835f3082470cc1d8019092e1e74c2898a8a38704cc8e185bcb2c71bcc3e8985104e5657e3a48c66b2bb49dc68d80a528f55f4e1ce90a7211a04bc6c18539081a5f4ac2dd71710214e061ec9380a12b333c1fd985b13bd329e77f90950c762ffc086995f2bf2182479d80d9194e6584787cb0b0c822c22653d95d194e3c3acafc9d132be275a84ac5c9212a03642cd86093225561e5b78acd162a2bfc59499612395425677f958711de65844658ae9212a2c02ac3cff113be232c787958b2b0d3c3e77f8f0eb2c323ac62d88ef1cae3fc48379394b2bf395c421995cb2ab6554a3d595d9dfe656c9ca8ae9156e472c580595b95ea2c2c1fd8dcab2b318249b65957a0ea472293bc5c924ee2ffacaac0a5039a654e68d94bab2a3167408280d300422ffcaf485beb0f7178cc3d4c5d8ec63172ca7d29d1809653641190b08f0f394c4f78e570f0d652e3bd9478b29309a4610594784361c5c3b092a081c3363418e80e11789651623b847b1749650e2138486858b300c3dc8df7058a09ec10f594196d621145b4593f9d062d945b7860b169564ee263805a9143197c45059399a66249c2548359067620a41eb8dbcb26f4c6c3b7488d87b22232be6c7370fed33fe2398cfe9e870e7431e866b1702183c7a197a7166e05a45a38e3d16f21cdcc914169873a04042f194630ff60a5c1508389327205a27a1c6a70cd664dc7a18023003e2e04307839d0c7a2d1cbe680d906ca0d9c1e0970313320e244e583ed19e15f3670497cd12620fb441e993ab26f1a9cc9b8b810c1e0e741b681410ae218f45138a6b149a036408080f3168e5f447048425126223dc30086031c1224dc5ef8931107a2464875914b0a3e06cc08f8871123e4494b3184e2b2770e74668928f021a448c5a38101327564f639b986ab27736945265939add2617ac9bc6fd1b1617ac6325935ae161622c99ce1532633ab4600592f960e541458d56478836107418b9646921f20e4487856921d616ac799800d09111356248845f09a933b65a58b5916ca182c6765927b256649c2c3592d8fc62e0ac95c56b0ad22d32c94c9d1126a547ac93ce830c162d92c92c22904c20aaac91cf7104d235021f8c31707e2484a2f6c33b0bd9648639586cab23f11a46b0591d82060e5c632836706ca1b1c0d285a0b23751c402d949782060e8c2f1949702d113267ed86cb014e0c1426487cc9fb71b2c7ed87d70993132484753a3926e31a448b8963097a4e8c33d5919874a392ac8bc5bd025a265a3c3c7090f0d6456508858888ff096c45188a9105602542b9864508fe16aac89cff1119257e28f7c3d9064647bc20d53b187b20fec6d591ad2762275ac88c3fb282e643e72b91acb1d363a45a4590d84721b32c85c6092071642639692b0b20f06ac0bf9064b20b2ae4c0c8aeaa6bb1d9c9ae52a3a5463caac81c1e108416406191824d20ca108266eccdd06f163fe3af89ccb1fb08841ac58fb803a61bac7cc7371c150dde1f78376b0071c9c37857e3afc62c12b2bd80316d1265e00c8996a71f488cb2b938eb1e30944146528b90a236f441798f102364a2ac7bd24d19c61ee43db934b224d63d619a9354b1e709a4a8553df808200f49ef8a56b1e32164414811b140163be020803d26de295ac76c71f0e422b52c75c1df157563062288280b12b44fc5bf98c116e544fe7f1913f15c9624ec498b7f16e61c6459b5893b12a624c59c58e9967211445ba4ba996822ea45b358e7963e0fbc58558958e266252c72c33d2659638e5b4870716d563865fd82350101637e1e28bc4b1bb1ca4c1d54578792515ac6dc03d1e65636639b92feb1af2c54b178cccb143628459a871916e1635658c918d1695627e2a684791bf2627c33c588db11a2c7a894c7392251) (ReplayFast.packedGroup 6 0x403c077922f0b923c14023819702fe37cc2b0c561159937ce0238f0501de37cc33a8ff113ba32f466681df157137ce4b08deb98b63fc20bfcb071cd64c72077cdeb245e17240238197201e05fc3f0872f068e02ac0cb8047245e3c1452285c901de403c7d28b5115b24564596931d009a077c38e8df29f4b1f8439783470156065c023922f1e0a29142e480ef201e3e9433a81df159a2b042b891f113a2277c403841310293e964b2896110fa27bc62d881507da4a3c668826f021a293433280d9263d3d660ef804d0cea37ce4b2887d1cd25c2c0a940efa01e03bc0bfd63316dd03be807857b2aaa03bc583931d1a8e27a2077d00f0ae237cc52889ef0b5611cc7ac89dd13c623fc4b486010c0619d433984ef02fe077c0778ab69eb33e544084a5192ca277c33a8ce503be2ada4e4d00f1fe2277c4f18e5713de25a498e827f2aaa15c44e4427f961609fc56145619eae2c52023c1e3072e02ac2b0914b14a21cbc63285c9148a3c140cb900f1f5a3d646a0826f008e29340818d750f2a1ddc21e875d05a6082c16a83629eb30e5c9478cd104de043452680d91eb221e462d883d102216c43c18fa49eb34c7cb68860f1eb22b32b68cf5915854c7e7ac8ac09f5b3eb45a7514b83c637ae397986a8ac3065cc9f40d3949a034c7a841e3832e1cbc0f18c670ac21724c9f456183c61cbc63381970ac2178cc9f4561832e15846f58b150c1e2c227abd5371eae333a6f5c1970ac237ac566860f158137ae6f59135963640fe32390259eae33926f5cdeb1f5b2d643078b4c9bd7339472c8de88ac32c2c5618b4f0ac22c2c5618b4f022e19945ad4561928e237413fcde9163d078e3048145032e078c91783a31bd615845668ae7162a077c13f8f3b01b203ec9688b3b009a054c5b2887919e3316c4f4427f83be0feca9b8b5919e2045c6a888eb10f2277c21081511cae09fc1bf45618c1205140f18deb245e0e8c0cb860f0ac2403c5848b4d1582361c40a8f5793be395c4f78f568ac318240a281e3245e0e8c39780ab0ac137ae91783a30e5e02accb285619b323cec9b680fb1eaa4b446cf8e3908de01fc284832d1de5078e0cb81450156178c2e485df03c615846f98deb0bbe17242f1836901b244d26f5c60f0daa2c2431086230bbe17242f1857b068e0fec0778b511526295c5098ad922b22cb438e8deb0cda192c7c588ef13a2506490983172cd53e2e02681df10fa395c48a81510b3212ec869905d021e109c8124debaa922c6a077c3fb19ca191c4ef89e313ca21f472b89ef12d2210caab903f1eae2acc51d8abb0b3250648a088511b7a21ac4178deb01de0d0408d914b01a13d5e7d694169be72b345738b6f162a54dc5ac8b3b07f6077c026811719e23e2a2b0c1450b92177c3978197015637cc011931f047a126c03f82e10ac21e54cb14df3a0ce513410382d905c23d5c98f41e3828a177c2e480ab0e5e37cc3f881e306c20b7c526944d2d47008c83341e3832e05142f185c91be61fc41b380d903c6177cb51913596162b0c5a7811716b6199489a8f58ad47183c80785c90bc61f84aaacd872aa937ce0a285df032e02ac39787f706ba37ccb518e39004610e498f56a3ad4601fcb8697609be737cc0a256a3aff61424bb098510659555679b8b4d15822b6c538804d19e2077c7c544ad922a434a0a2c72f028a5fa40cb9555327e56dc0cb993f0e5e5fa4256957f9582190447acf73157112b639797e9032e64fc055975d1602077c02b84ad2afe2cfa256c3fb03be51644f48ccf1a0a204c52d8a1716ba2a5c56d84ad0cf6258c4b68cbd1086200c96a84210ed60bbc47a44ad8c762a5c50b8a5b03be14fc7338b2f009a1c742288547095a275447992d52cd60c5c21044ad9a3e30b425684b8a8b3277c4ee89e313ca24d465e896910863314a2988030cea19ecb4a842109f2469c320864b0c9a36f452d945915b556de5668b1516ca077cabfc6411d9e27a2aadc0c7204555560a2819716160fec5b780ab168264fc5ad856b2d8627444e5893518b6204c3c1912b19f72d045d485848a27077c33a896118b6144c6678b068a27077c0a0867512c2316c4b18cbd12ca24d4be48e2b148e280c5418b05162a33d480f92d527e635420a2c1971efe0514c3098d52aaa33ec55c8abf0a262b32aaac72f032e3dfc0a29861299b2c2c3ca98a899f7545c67d86471aa2277c4ee89ef197a555470c98d699f72d64adb8cfa9e472d3c2b48b40828b065c055872f028a05047919517299a297c54d8add16622c2c5b78b4116ce2ea458f83c9067a556c47188ef13be0edc1dc841d2afe341417a9906aab72c2c58f833d1536297c50d89351cae27bc45f8589311a16648ce93370d3a02fc126882f023a213aa66d5170c8e35444ef91f193de2722791cb5916a256dc59e8b2d1e465b2a0a2c1970e5e17bccb2814516b256dc55f8cfbaeba2c6a0a2c14531aa545c2dac6471aa2308c8f541978e5e322c40e97411c16065c011931f08e61fd42ed85e52e9e02ac3ca86f3048a09ccc2887cf0ebe3dfc8f885b5160e2c2458086511f1116d67bf951723e216d4b768cfaa3e32cec5668ae7162a2d2c5ac8b77238601346e7871d23e212e29f7d3ef1629065e397881d1c16322c3fa85e50be61284a6680a7032d3dfe7bf992b1679545e1fa9596a9cb4034ab9837ea6ff)) (q (ReplayFast.packedGroup 6 0x15ac34d8451003a006c00c894b11d200e43098c2f1b4e1614b97878f0ed624c449b89350682316c6038bdf19922744667943d28a6195c23b8a08820f006c00e801913664b8c4b784512dda4b74083881d1af63bdcb3e895319e315ac67841079d52041c7a4916a820f2a6400e801b00324b8c4b789b308a24d64416869b2dda4b742b5833524d6041c30589b519163bda9acc01b003a006402480970ded3aa600e801b0032254c00e801b00324b8c4b789b308a25bb496e856b1d523bdc3058cf18b0a33c44984ea98036007400c89af0036007400c89b30ad64b8c4b791710e3a11443098585126e24ec5ef88d11d5245ac10d83d926b13aa649b89171262301c00e801b00324b8c4b791710e3a26cc22896ed25ba065cba7882d24b2094475490d30f0614fca7452e3894e5ecc00d801d003226cc54c92e322d61cecb7697511af6184c2b592dd088211b428485110b0a01fc49897fb18b620744f48ef6a5c7006c00e8019153226ccb65801b003a00644d7801b003a00644d98a990ad65bb496e873b07b22fe410797b31cfe11049714c438e76310ab76ce9b012e103c1c856cd8b923d52b65c613135d4ae62f292b8ad8f007400d80192fa156de1fd8335111927b61fd83d913d94ae63a392b8ab0f1fbc34284d89dd319443c28ee910215556234873d23a137266e4831b2f7e108aa84d5870ff13b163a48ec4828b0514968c3a101dd078e0f18d9996de64fcadb41e396de555458a92d12a125b1c397922f1b32078c2cd56c78daa2b9c2d18acd07f62dbc5398a2f1702208ca5790b121ea30c447786fd1676620c2a6864b1f154b46968954b8742657caa556438e765ecca2f9276abdf11f4a2d89c6a5a34b44989c3a52626561e3fd874910454b465b792d12aa954265be8b6f2146601a903c50f1e7536665b795550b921fec90395ef074e36642ce80ab0a1e542423752078e5e0e84ac392072c67176c2b055ef8e5e078c1d0958799164b4658a8aff066a561a903cd3d2aaa20745b741e383c603ec1d341e395ce2b3406c8aaf14e628bc1d381e3032e2dbcaaa81df25a22cec026815310fa481c594557f8bc65e92aaac66b0ac315845ac4d178b9a345aa75c1a50c7126fe4df89b705493e463178f90a99b470c8be8b649e973d2c594833d162904a6096812930b20112a4ecd631b5552162dc81cd307550e6c2a983b039a16fa5e1c32304360fec66783351cba277ca5f824912ee232c45f83d507ae29e41aa869d1785504633595eea6c34d84408540581de0e5c0a253f587463a0484681c330bd4ed659f8b5b16ca64fc554531fb07a3c9297dd485200d4bb697d9062a54f015c26d510fa21e44ac09694eaa5431f741a951f1972a1274134872d307263cca0898411ed64fd4bfa514b9636539472b89df1aa1450e9fc80a52012067e3478697033e07aa841cdbd254e0fdc19a833f06fe093410f502587363f9a7d2ccbd18d215ac4cc88030b0a0b3c0c684fd1b7a20dc037886d120e264c7d2902501d20d2cc9b8926a04b003406194389f4b31a42b5858509fa11443b74521801a0304a6291790a42138a7cdd08313c53d5e19187090a9a01340ef867b12ca259c6bb8915134638b425d86df27693d1e3c287091e3a191c3ec893c9e3b3c7441a4ec98bc6525c9d293fd0a1e18da735d2a128092926831849d23661ca431a8207052661b24e4ca831406291c55b8ae9160a412cc34417f81de0e5c39795170746011c0cb817f13922924b618b1f161637ae65e916c94932924abf4d578c823dca524ca490c825d7458e4bd39bd6272a524cd571fe12726a8b900f1fe2277c4ee89e5197a210c40396ad2d8e4fbc3ca81171ba105fe07783a1072e05141d18047032e1cbc3f085c9139103be023819701561cbc91780ef02fe292480790a32fd219045608bd3163936961e398de97a702ac0778047199a275c4218197245e05fc8cd8a48972f5d7455e4a4996de5b0c4e889351682403c5ad85d30ad633ea0bfc0ef0e5e011c0cb817f14922d045a58b3d2fd22af40ef867512c632f4528cccd163129260bf872f008e065c52496330e5e065c02380ef02fe29245288c69126a258c4e896cb2fd25b32528c72f032e011c0bf8a4914a23dcc58d4a518e5e02ac0cb8047245e03bc0bf8a492fd2174c5e9858d14a203644ee8cbd172e201a5e9cbd308a22aec976964297a72b14976956a94a35fa42c680d9102a0fb47f88cd11ee24a3c53a8da51ea129265b78b592fd22b340ef867512c2316c289cff3165105fe05580ef0e5e011c0bf98610a262d2c8e18e13126220f476448f5a286168c8f593e327be3d1c1fd890e8a271cbc055804701de05fcc308d7508e63dcc28946898d1224fa289c5a316422c5c58c953b17a505fe05580ef0e5e011c0cb817f149258cc0558197008e03bc0bf85a311ea5a842898ab691eb1cbc0558197008e03bc0bf8a4914a219d40ef88f49be7527474d4a5181de02ac023896118b6258c65e88071aa20f041f683631ee24a3c668820701a529262d18acd16de2c545a581df0cea259449a89ef1c1201d48f580d9021a11cc1b3836518f63814524417f8b460db4be4817f1eae2b320bfc17f06da29448128e4919ca24d455e89dd27c615a43568be682ff168c5618f231f36333a077c72f245e065c78285c901de533491785c9032e) (q (ReplayFast.packedGroup 6 0xe0436e82551f62223a824c215001627e41a8818d20914186415911d084e1622722c055214a04bc72281c503dd2fdec7991f104d22e545fb81cb0719404e01e803f241e291a7eec81105f620527cec8b9105605cc1de4f558ad6528a7a8cd8f160d31663918cc9122e38b462c84b89def4fbca8b93e92bb13b4e3288ff09d371d0451b8469184e4e3426d868b23a938de1a385cf0bb627264e48b069ba71eac2114d43868e0f0c1a88d432eee58a26bdd19315b5350ebc18b42982b114455d4be9982a161a54cc39706c9289659f8b47160a3e743c2896a941b21145a949b58b92125c39a8f17136740242b24953982a3cfa474d0252f250a6e3b08fa0803b400487e90d280375fa42eb93f50f6a04bc14d993b0b81006600d801d003223a44a949b1a6ba2f124a9c01d0032006c012915f12a61f9a4d7c7830df52636c59858492a726e462d8815131a254a4cbc04d2c91254e4da8a6d12a5263631d89968a4b35e43c785250dcd21063ed8339067620bc546884f0f221b8a41dc70d108220ea197c2dd065d25be30284f3100525464a884ff1b7a18a4166943092bb15c432890151da616aa474c3f512b920b616882a8820f1e0c3ae4097877e3db416082b28093157c3a584d8808723ec4e18df480731ccc50640258036006400e89af1d3600e48b597df25ba0fec00d8019003a041c0128049008645c404b88e925da20b43c2870b129709444098e5b0863277c3ed843091d3025c74d803922d65f7c96e804322e20fec4c689b50036006400e8107004a1bf43948741105a4edcbbd4097808645c474d803922d65f7c96e83fb0036006400e8107004a25bc9728a251fb9010e01c916b020e007400d801900860e84bee87430e6e4c6201cc98d136a025c77b801d003600644a5804311d200e474d8d7b136626c496e83352b6e644406c9259074a17a40b249b38036006400e8107040a25724d8c39b2d8d25ae332865120f124f62b886511279025e4b5977b0036006400e8107004a2a644168785131a19ac00c801b003a041c4b5977b153220b44da8647004a0124021809710221bf437f89df0aca5b5c49a89ef0bd626cc4d892591c324b7254cc7353081025e4c689b50c8e20444ef89b11ca6025a4d8c98d1c6e26d204bc98d136a5944323896b0036006400e894b11d23a6c04b8811226e277c4ee893513de16b45f486e317da26c460b916b205225724d9ce9b012e305c8b5866b020e006c00e80190092010c3a08a950aca49642ef89b3257e2a625f4d77b0cd626344da81070036007400c8049008623a401c8e9b012e1a6c35196d70e8215942f585df24b226cc70c97b71362305c8b5496b931a26d400d8019003a041c012896b1e8e20b24b5c01b003200745f4896b0e6e61025f4c98d136a191c00d801d00320124c6e8107004a2894408801b00320074083802512de1c54830498d8036006400e80492d9a2fa42e985d70b9e350c7aa90131ba6637439b8f511319374e5f490130dfa173c77b801b0032007408380250ba65dec2a696cd136620b454c856b0c16374c4b5874312de11446d385850eca1d8c9d1501397d2173c77b85d724b2174cbbd801b003a0064b6689b3020e00949ac882d1532182c8098f5722e1404e00d801d00323d5408380432fb93d565f485cf1dee006c00c801d020e00942e9977b0a9a175c92c96cd13661fcc3f881df26b2374c54c896b0c16382c33d916b12ca24d495f4dd397d2173c77b85d724b2174cbbd801b003a0064b6689b3020e009441693ff1ead350e00d801d00325f445f485d724b2006c00e80192d9a26cc74d8097182e45ac07285cf1dee041c01285d32ef615344a588e9073645c40ef8323009a1c8c6c6887f10fa268c48b88ef12ca37e485e84bb1ba652bc33c9103059e0bec1eb8fd897d3006c00e80191ea904ce51887412b0e1fd2083cbe90036007400c8953003a006c00c8133020e5dec3a380430092177c95c8ef709b214fcb7692dd13d2278c4b48c97135d04ceb7692dd136a006c00e80190092010c083977b25723bdc4d98d430bd604cc92c4ea98c1628226a1c01b003a00644d980490086041cbbd92b91dee1d1cb7692dd09b214fc54c860b1a8627a25f4c1072ef6006c00e80190092010c95c8e9b0ba6199c2e04133822e404c8914107803a006c00c810717d25b5c7549259026651c44b54133820e006400d801d2d9a26d40248be92dae04cc416847d0e765bb496e926b2dc62572935c2510e2211f400e801b0032252c47480390fb21f6c35186a12666236446d87731992261447d86cd0dce16bc99b820f220a5e7a754c01b003a00640248be92dae04cc41681072d9a26d4b7692dd1d5245c4762d8730fb24b1a5f4d6ed25ba006400d801d020e5b344da8be924b23aa48b8987f105a1cbc0248d749d53007400d8019135e1d2408396ed25ba007400d8019129623a401c903f1dee20742ed87ff074245ac715c33532212fa635381072dda4b7400e801b0032178c7aa89b517d220746bd8ef719ca3b1400c801b003a041c2f18f552dda4b74021917127424ecc8b54be9820e178c69e882d0d36006400d801d020e178c7aa89b51a7a20b423e96ed25ba0fecc3b8cdb22e245ac128943d17d24952504c63d1c55041e00d801d003226cc083872f15324b8c4b7882d2dda4b743a49171135e) (ReplayFast.packedGroup 6 0x55acb30c3c927cd37160268323153e287c36a8bff03e216fc31d85390dda006417396610ed21d9c590958d0792106c47788eb1aee232c62d8fef2c4a422460b88a31b8a2bdab30c04d0646598460b8af727ae2eb43c589d113a6275c6bb89a310860a3c3e092a92756085c2a483ff134959861918a9f14c62c34b1283fb13be27844f293b31aee395c4d18843051e53c42cc87b90842088c3c581d52cc166b6351892703fe1b9260acc15157966ae3288ff2b3533d4c2078691014a158acd3c3f51c0241d4909523f8a2e48fa7cdcf9b1fe56676239999cb34b016498b4e438c7a390a98bc3a1046e642415782dd262d46463fd87f70b9e208a07ec0fd23214c5e11b9316936726cc2dd59a38ba61d047338497236614c42b259318e4664c2ba4c0232e91668658f8ab915a63d5c58b599f8c823522ccec78320c5666e3a18e0a8993132416c832cb33303dc04e5527897e549aa7cc47329f1126e84987f7074e43bc976986d0936554a85ec7232179665e1d185e921e166562f285cf165624f459e4ce78e460c8c1e483f519ce048acc9c647021a01cac98d9312179664639b97369cd3083c734598f84121d72256c4ad12c964e62ed8c0ea7bb1c0c9ee581f8bbe517ab81c7fb0ff21d1c41142ff8f9a1f3c2ab82e305fe1d723ccd8390dee419caa9981e8dd7008c00f97030dd61b323cbc7970f320062b34c5f106aa27e41ac833b07ae4b7a6b9c21b0e0a1a6c6938d331cea1af42f8835509fa112c3ee993880370e7484687b51ae6006a605c7e7137634cc63480e50e261d94cc7828118161f74b34598f81ca27e435b85ed06b2064496f598d838607041c8598ba4e2200acc4c5e51045661e34d869f04b526c647789d12472514c4d859858ec2277c4ee89771cae27bc65e8bdd140250bca29935d00661f6c19f8341178a4b7c5d190830d7d660e5648b1116aa660608b915e9f0b204c0d689dd0c2632f45b08f8516b965fe5798ae915e22bbc32886131c9129c65388f1316111126415844917894b0619e92c120193f7e3cf8fdeb05360a4667543187b250c2cbec0ff034a166acbdc3230e2e0a22cbcc5e3074604040b2507b893e6154a5d501b814a029c207401d86461c8c795875f0039129683d85a883df17ac02a874d02123e8c01081ef014a12942b240cd8d36112c229802f1ca615ac6aa8785138e22fcb32881103fe277447f91790c02033428f901aa8bb07fc37f869b0c221854162885125be229435e821f06925172162c6ff2e4e1d94162545d83fe087c19a976904b136c6725856b0e2a114413c87a50d4e5aa45178aaf14e62b345be87850d3665e44ef89771ca622fc35c86bd316e07e43b2876308ee517430a8c5d1b62087aa2ec4510d4e65cca2e89acb2f32044409863b07f64294acd545d92ee24d435e858b041e0364a2e5977966e2cec599836f166965d65b093b5a76a2d72bd8ce5f15da5e9cbd84f839f060162cb9c977126a22fc602834d0b1565be5a689e9165a351ccb7576d8f0a363a491d76d0ce605d428b8922b2e315ac717493381ca077c499858cb2df397c5aa4bd795ea2f5c5a7596d95e62d6c7178ac0b2d72cac59f8b41167a3dfc99d8eb91b5d65a6576962315e1659e2ed94d70b36452407cc0f901393e7619a8e62857f492c68283b9076e06dc15f8f9d174565961b795311ab9616ec2d8b7cb2c755c41b28a4d045a0faac9bcb41167e58f464b59118d960e5cbac823732224c84632813b013a16dc3ac843eb25f508c8015911872e4c8405181cb04ea4a3a64cc72304f235dc3948c990fe6175c2e48ac3009a048c716820f016e523a64cd0c30e522da439182791ca6395c3d295691616523c64c8e60a77f15ac4678585289e038c06e93be88071e442018812ab3f183c9388fa0a96750b43ae50a18d424282416c4692965089e113882d2b3d63ee24898df88ba1342affd5ff17050c4e00c826d056e1e8418958d784da3ffc37958d5893a62a62dd865f31192e462378b91013962362df94850b75535ea3c94d6b1070064c3fc6610b7a07043485869b07a617e88698418d9a1b2c11c846b010160f608186310b35601e3d091bcaff76154c1d57f58e5a4f6a79ccf3916b95dfe320977eafbb19045a057d18c822cc2be4cb670c822d72be1d28d143d5efe3cf97b78f420062bcfd6e9013117de2e185bd092e17da79cc71316c132760e78f38813f15c464e409d813a027a050c83d18b629b453885ae813f028404f8018af072b2c5b18b13164e2d5cbbdc6510ae2216abbbc8030ca25dfabb0c9bb137232f462d88032d9b526c5ac47758f2a01fc3ba87d10a065b32ba7cf4d21b64cf2b66d6cd0eb95bb63098f00adaf182440156cd841630fab34c1912cd15b2e1348733187d5abe2f48c10acfb2d243098b628f3b1e743cd8018ab0f004c2e154a38ca22d929ffccbd0e362e8c41c8bc513361dac9bb879310064ede27b8f2aa6b32afc56c8b2d167a02a45a8531996ce1c5c56e52f996ba1c5c56d52e596ee1c5c5734e8b96c22d5457d8ac916d62e0431e81df0c1e3a2a971c39521194b762cb859b08ca040c04052c7848a396a935cfdd25f14966651919c8093179c02a8048820b128c68d802102094916922929aa3275abc0f5517182064a6a8b5c20704e5457e53690fd9846199264ec651193a29b283cc33d176e))))) (q (q (q (ReplayFast.packedGroup 6 0x573ad03c1012ae125e696b849b073a2e045b9996512f22d52cb2c12f24ed25e64bc865116c125e659b8b7908fa1c0c59283f516c215c453689df13de394c2d9897932c9606e96b849b30362e042f18b7916c2658c5aa86510b2e18247b99616b2c71a0c85252d7af4e4b5a8e9c69b04a2201c4e889d712ee394c4218a351cc2357420e841b0a4e07748e9590fb21e4952b6cc69b14da091c4ef833f0682395c729837f2db23572c9dc335341d54f69708358977f180c300818108522efa96bcb81164a0f2424d814132762d54cb196f72a7a396496b596396c22e0454a85eb164a081457d8c6532762d541d186511ee618243098b470202658c2d084cf292d64ee5c08b25040a2bec1d183c90bd6126c0a097e92e0619aca9e812f0f6a0e2c450932104d63d4cbef85c132765ba2a9ecb2507ea2b8c5bc8aa714d62c44b7b833d04a2396c46a8e570f1e1e4447088ef0772641c20e4f439cb22f6224dc49b10463d0c49a8931340e2d540a0866b0bd22e04d048b472a7a33d4d059997273e684c5715a1587fe3ca2d09c93513a22dcc01994531276210c4988c5b154e29ac5138b252dca0fd41e48ff30c4a196c6de8bc510b2224c18b81e1083d682e5a389d115f60f644cc8b60b41317a4d0499eb1e8624c441e9a0716aa61841d1810100b62d84d0881649e87126c7a18afb30c20e8cd0985e91c96016cd058ea70d1a4ff2d05cf4315f66184d09999716e62e0459b9a0716aa2d1c2289a0b1c25684e411849ab42304343325a05811e02443c94f438936681c5aa8f4316e61ca4d028b4716c2208cba58b812c42461a7a1c3471e862d1cd04d9eb2bc56816cf595cf868e578a7a1da0716aa1b540a08aa714d63d0c2288b8116c20f642b48651230e26641fd83ff07fa27444e589ef19ea243a7a1da0716aa15a42c29a0b1701126ed038b5509360e74828943b34122d1c5b98b3708a22e047a18afb22e65c1c5b551738c3a52749f14f4389360e74a1d8b73340e2d5469d85e916d63d0c5b0449bb40e2a9c5358a2716220fec24d8b7322e60e941d18ae315f60cd4d0251739702681c588849b16e645cc5a39a09166e11445aa9a110bd22dacae78ce4b423681c588849b16e60fec5538a6b144e336c3ff8afb0e6e0cd45719a0f84363f4a638cc71219541f63949021093730c4bbc872921e6178c654849b20fa1e62d04c5eb0e6a1ffa759c3d9066a3acad03d9f90bae681c66d939f00b66824d06c3a30bae4ff4764868d1d4d6826d0397e90e522e042eb8a7516222d1c1fd9a093417184c5b05a09970237ae5928deb2dc935be6b78350b40f29d45888afb066a175c5538a6b144e0fecd0390f116e62e048d683d92232232c65e99ff100a2d1c93c977cb40f0e94af15a0584362e047e9d1ad07b23f4ad01c49d311968065c099ff9b5656dc304915cb3fb1cd424b8d4b29ff1bdc963c783258d29d61ce85d7214a2e64cfe8a7529fd67f62eb8b99093e42940e79808a9bb6114c1c9855070e5372a7fd4ff0b723daacfdc1cf308967e639a853cb3ef083c94352f582024bd2cfac5df2e0567ce0ee8678b3e31724caf57a187f65e828b2d1650d8167be15682ab2d460cac12059ed9616191c58359eb8bc6646229ec53d1a953ac65d683d91d6167a62f280589d730e6c7254b8f87422e3a1f2c49d0de10d860d082df06c20f9270cc6791d723862be7c7852f9d252e36a8acf22620fec4a54d45866a0db436a83fb305e396c1ec963b04a235140d659e787f6272c4eb8c5b1086333c682881308424d3432b878d20c9679619a93b0b28f2ebc1ec994713a1544e3a19512a84b3a0ca1259e381ca508a8f1d93f14fe290c4ff8ab515e62bd45778aed15fe19048f1896512c624d465e93bf07b6201acf0cb1915722c5c56980a91641677e2009188b3ab2b345a599d51675677685f8b7cb3b736145c051ef8c2647bacecc9a330652f3e8978615179e21ea985c76907b64c2acebcab5040a2ae2af8d5f115d5675657f8ae701522dda9ccc7f527321fe2ce9cacd1b6e2d2ace8cb81159a2dbc76d8b3aadf72b3458a8aff16de2d2cb7d8b28ade30f646d589d1126a232c73f96f0a9ef53dc34959cf8b0e31e445959cd81b25bd27c1c7432e6e5e4c1d08f82a0e72b1c5af8b6920e62be2ce5c263184142ce58e8b1915724afc5754d698e462774489854d1ad242cace4c72f103a173c0cb83a70ffd3c1e23e8f071b5d442e8858ab2a5830fbc96056d38af6182c79f893118b620f470096d2afbb5f7459f59c796be15ac5a259c596ba15ac5a159c395b615ac56b59c1957a15ac5604f198fba1f642b88b2f15b62b045848f1916bd66fe58399bd8ae22c22cddcad515b236bc57044ab91b2261466488d51a4e1a6c128943d0436493c255917ea0572d0c58c8ad7168a40ac5775957aa2e2c6c5a78abf15e22c1ccab8cceb37303845d14cf18c1633c2768d72d16ba2cbc56d8ac1163a2cfc5848ed116bd34e651e8d39239566de579856b15dd4d669ac8af0b36b0fd458e59b394da2bc2cd8cad30e3a2c5a06bc0d7013904c65809905163101160988044a2f72d4c3288b5e9fb745ec5ae44c99fb6132436651e39c422bd229ec5d30e6a125c8f1853d311966be5438a4b012937163a98d8b0e9e2ccc6e28b768d331a649314dc5958a2dcc1918b5d1b8a2d0c3098b212b1a) (ReplayFast.packedGroup 6 0x52eca81819b0a5a1a529ecc77301ee1d7c31d91e9abee6084871c8111fe655827bcc773221a283407b8823184e3de27bdc5c91ac21b0c3fd4f79af1a0ed4b9090e32bc5283607b87732abe03dc3b9875f141a2bec5798af922622b3c577900333b2274a506cd450ee61d7c5068a9523d23dec7bc8ac927b22d827bdcb5f27b22b1a7bcc741152a44340be87730ebe0814b418f790e162b6cac28ab30c26274407283d9126a232c1ac90810b153de63c28a95175a0f649eb89d113963dec7bc8a7b13f628fc56d8ab3126a316c30980e50b1649f440984f5304f0ffc89356838ad62c729ecc0e5325d47a63b9875f168e2d1456b8785305528363b9875f2eb628345a38b4527b22b5a506c7732eb6016c6a2910d0ebe2834b4191e9200627444f79827040a65049ec8ad2b28300845645827958e0e742f481e91d02059cd088b52ad071d7c3b9975b01ca64bc8f4cb6115b64f645af4a0db27e200c4e889d3126a268c50680e5119e47a45b04a0db27e200c4ea8969141a42628f4cb5f23d22d6a84ccabb158641e484c4a0db27e2834411904e941b00844ea89691396316c4e889ef0bae551c80798cf10220bec50690fb2f79568e56d982716bd4d967bf8b65162a560c566936516b1423e5799131211e2bba8f4d1e9165d4e164e589d518b625a433a9940a0e741cc5a24d818c264e126a2c0f70ee61d7c6c0975b1a8a545cc1795a3144e29ac5538b7915f62b8c5888251321d568ead18ae915a24f6458755a3a3de252c57c51ef975a3c4c1ec89cb021a608c62d863b10262ffcad14d45aeb623e4b41982f1a8a2c245748ad123de2c126a2cd4522621e1419a8a671546288c57096c1276135164ba96c11a8a252ab41d58f34125a0cb0f5a0987f62ba2b41c78507f660ac5684d818ee603dc8868d810ebe5a0a47cca2714d62a9c5c0802115f62b2458883fb11f22d1ab41d6832bc536062348a37184e177c1d38d8110455a0ea2d95f72a2e55e440296832a46272caedc7852bb568065878ae126022c8ac43caf515860394c435929b27e6804c945307a60e3e84579592996fa2be45a29929260d6806c9f996b3376547c4988935107a27449839968b3772df45b28b6f16b2390c59d598381b204340b2597d96de077c566559fab3e65e66d78b2eb2672bcc6e68b1cb2371d04c0f4a0996622cbc55d8b030c1e2822ae5c6090b415706ae595c10b5a36bc08b8abab22318c4cb3587b87de52c2c12c3ef29622acaadacb8116d62c9456495b529622d8297dc32325f55ffe118820cab8b2d2c59f8b19157a52c45a046958d221fc434a558595ce2b5c8018adaa56b2df45878b452a4645ec72440f781ee44343b992b5072e647436285db261b208c3fb52b58ebe545c98688233336309cc8d975b2b8a5e34aa3958513be27843c28e5713464ad4b1a578d8b9242c43618d60ab8b2de45918b5f15c22b1c5b48323334d4c362ed983ca0f32b0c3208ac081ef44343bc87730ebe5f0483c86c527c21b24be090790fee46444118a3101ee45d65c08b5916fa2d9449e8b3a81ef5f0483c87f7104628c4bad87fb0bd246447bf820f2eb25714c88932101ee04341b283c1100a27444f79785261a45d4cdd530d8cca2d4c9868b54af0b2d8456d8ac1163a339c59755c5aeb6545cae296830c265e14a915079872e545ca2d96832d8241e43098b6115b61c2cbc25079ac7641e2bc2cb6115b62c743c29932ad83548c5a25683900625d44e889d71cae210cb7b878516462c3c4a78ae0ab471e148bd485b96522c545ac885b1599516e5be97ff1cb267729d0d98316c13a5674a8b7c9a232e04b8b8d10a5af0f644e650ef904630c23cfc82321dd15963cf85649a233444409507196de54dc5be971716b22cec838945b2f09438e58b8b1f1e8e2c6a83ccb19168e5bfc5828b45067a6092799d5f71399322611595a2979315a45e487e692f315a467a49518c4a0f644e28843137634cc689967910b2469c448895103c122862b48c888a6f14dc00c464f8b9a22820cac7d9100615f435c402180422d1c96b8b37032a17a45b585d716aa126c5b0860b16f211f4141893f18d2384c22684430c7a27bc4ef896511fe246431e860b0ad645e430090e31fe6030449143738fb611f42b5893f1302588c32785af106a1b9432980c906e60be47994109825e0e7402d96c127ea04220cac02116c22d1c5c086132742126c96b8b3700422d1c5b08b810c2625e40ca8b1116f22e445aa8aa714d6289c31d86550cae16f40868b252bfa41e43c8884ea0f33334afe90791395065624d8b7925ae2cdc0108b4716c225e45c88b55170206540108b4716c2184c9d0cf7316492e46328978d14d925e61fa8b24832b18ec852402196c2008457d89791622126c5bc85e3154e29ac513819516aa15c4328964513be395cbc58b80832b2c441fd8afb066a2a9c5358a27223232f4d0040218bc604042ce92d712f204fc0108194971f525c040419582020e8c2f19463259a2e3c119809d08c265f404040218bc6007c010987b2d064ff411b850f172104fe08083a300b6525c09f95cf274211ac966819506cd573ed068e72827f65e41d185e31d4e0704c3d93a5027d25e62f189792b9e2becc0dc1010b39573e1a389790bc60e743fd90511046573cc0d49798bc60e743fd89790d8e681cae7cafb0e86)) (q (ReplayFast.packedGroup 6 0x27745728cbd046e55f23accd670eaa44343ac945f0bb211a4c5898f326123edc1da826f0a6e040ca89c04529ef04e406b542396c619445c18b2716fe2dd4a08c7611f1150162ee859b229203d29eccb7b0dfa1c8c04d86f6a703158c296865f0b754c1e23992f18c7616ea977c7090e462dec8f88ae4a56b174485252338d363c1a8dbcb6f0a9a2e0288fd2eb1db62b725dfc02b177d0b1603682c4a2370db4cb0410994ea04225e7c0e3179d40d62bd99269f470cd4c3a4f7d86de446a556cce31559048ebad81229ef7168cae040738c8e01ca255c71d09553d46011951286ef0cdc1bb4ef1b14e3df20bcc6ff2e4d03ee9689404813b03ec04e413982f2027209ac135013903c6078809c81eb03d404e40f381e6027205ec0bd0139007e00f81388277007c09d412395c22b1c59a812316f13b865c08ae702462cea745cabd158226645664e8795b6184c56b4ceb96c62d245c19423133130d65648ab323ba2ae25eac0e520d52e6e0e986908ef32e343f2870f15c5190eb8b958f102505f608f8b8316fa190c5b28b4b0ee62e04383875f0fc627044d1817d12465c5c3db417d8ee62e0408f8b8316fa1c1c3f189b918b627044d1910d02fa1d7c3bc48778c165daa3bccb810e0e2d945578a73145e5c5c688927d304e1ee2226c56b0c22113477246438ee6047c5c1864317022df438387790b8a21da3bcc643023e44343bc87730ebe35842348b3b17062e045be87072e2e207c4e48b6f23d228967568dfa939318c4969819b29ed248e2b5861109ea3b9243bcb6f0fd626e462d91e88c872d9408f8b830ee6190a324c0ff0c6233aa321cb5917022df438387e31ef226e21abc0551735047e886817d0ee61d7c07b8d45141206ec08f835715fe2df45b28b4b16b25c5c3288d8f13be27bcb118b3b0bca4094ac78b15212a4d9408681e91f450d5e3a1835700425d2ccbf92b50f0a2eb44e58c5b06e7204c1fd8f511b0d0d5e1ab85e5204a23e4cbf92b50f0a2eb44e58c5b10260fec4e443578e860d5c8128373168e2d14cca8b3e86e70dcc321994115762b1c49e8ac08c870dcc7bf864315e60f645d6974d13a1190e3098651325e50ac072913110210d5e1ab86428c8b2ff44094643968a289459e435786ae0dce5a68abf325e039457843579efe3dea0d9c6511611047e743993f023e2d2c5a28b3f16822cf4401863d13aa65ac4b495911c422af208fce87327e3dfc3a1811f2a6e200c4e889d313aa32f449a88cb134625a40d981412b22161c2c2802b08821b3c10786430c8a2d6c52f8af515362da45988aa507b20d5c38483728c8b5a54324863d0c8a2d7c52d8877165d190e5a68b531526295c5a78b2d0c8618fc43bc709289e449c6fc41b39efe161c5f590191b6e2afc80c8db70c7a2b0208fce87327e047c4018aff33762dbc5ac95912e61047e743993f1efe274449a811f15fe66ecac899d2823f27444f789351d0e64fc7bf8bd50b0e047c57a98cf01ca5644561411f9efe274449a8587005616141b689d512d2272c47b89ef0d4e19ccc598e5f0a8a047c54a8b2d15da2cd459785ab22c6447c61a959f0c065dc4491411f93a224d42c289d512d262cc33a8587139623dc4f7996d263a662c30193f122c6447c90f84e30366047c43b89249d0f00847454bd593a227bcc9f8f7f1dc23a1c0108bd49dc3633c585959117ad3a1e4ea896913a264fc3538e5f1d0e564477097b09d0f27bc49a993f16062cb4c948aed14162cd45278e87066a3bc45e6911f0d4640d27bccc5b2ed906ee5048d450e8603dc886817d0ee65cdc7bc81bb236e372641197d8837764fc5178b8114e62abc57f8b6516962dbc566856b257e24ec63488831086258ccbe99d11b8e38bc33d85d32fb606ec31f854b162a449c6e451e9a146616a770d8870e864c1c4e8893522a66704b78820f1dc21b3a8dbcd450ebe1dcc07b8a091ef21d0cb9b993f100627544b4882311f25f54c9b988728223b6c84c4f799a8a1d0c2e790250ee65cdc07b95171ef22ca4cee8aff162a5c945664f7981ee35142e790250e865cdc77f8a090ee61d7c8db802d1ef2545cafb9823100a18ec4e889d7197a16f44658e571086446408681312fc6404cb39904b156d46de3af877301ee28246a285cf204a3de477f8eb0a11f2bfc58a8b4b2b1e602c19a91b69ef368248474a099a8a1d0c07b910d0ee63de450497370b9265448129277329a18c4969995d28f61984a5d4a099a8a51c46a28f7901ee44343b9875f141218c42ed859b204a03648ba8eff270264cc8f4857115e128266a28a092fb21dcc4114a099a8a3de407b910d02fa1dcc3af8e8b24664bc45048a17152e2bcc5b28b5f14b62c24597937f15820cd42a683d903be1e1c977987511de259431083f9084624e489352f196b22bc47d68b2d25e22afa504c5710c7a57044f7896527b2282459d53d98c7a153499d86790c1e65f27a3cb6116be2cbc7a38b4ca4672bd45b78a1b15362da45858b3115862d3c5d6878713a147be3849232a3d33dec5788b0716aa0fec8f74f7b9ef619445388af29ef759144ef89ef2b813de63a1981e9a8b2834c8d87730ebe5d6c6a28b7d2e2e42fc756988e9a8b1dcc8868d45141a3de407b877b0ebe47a4c8893d91ef547a6aae91e90ca255865799503840a2c727bdc01f0bb618c49698f7b2fa6) (ReplayFast.packedGroup 6 0x6c91bcad31eb30e6ca84401b96522c7c307864116421c14b3a8bbf072e006ccfa8ab91eb22c5a5dfc27916522c7c3078b21150e292c5758ed52bee57e4a068d6f13a2272c3b587dd06760ce4465935f11ee2efc1ac51359642607459488771646329c56987052269329e2e497fd32be1d246458ca6a26b2c0443b8b231642094489a863b29762ffc239810d1aba262446e951706fd44d65918b0104a221dc2e48b21209e04342df84731aba26144f08ff0a09f2c8c58082512a2e5c247f84c8fa26a2ae243bcb19163a15ac8278ab910ee2c7c305864103be38bc33a8aeb12ca258449a8c5b0a2e438a43bc8771602413c5918b1d16322c8434d8c8f162e1c0cb118b1b0b9e48dc228856b103a2ca469d86132bf22baccb989d0991f2ae42f29237103a2ca469d86132bf2678c575487796462c748278b2116320db42b5869b140e2a1c52595c11652184c43b880328a600cc3b58851178a4e744ef927d1fe2576432b8c8eab830db455c8b190ad62c8434d8a07150e292c59286ff0f0a5764b0c89df13ba27844f28977126a394c45f93c91346210c6aa8f9328ba161c2c280e3058a4b7a827cb19163a15ac5918b210d3659cc2eb904f2c2e2c7c305864113d25704c1489df15a62bac49a96192fd23cfc5928747162d585e591869b140e2a1c525948315a65864592881d1652336c8ad8aeaa09f59cc2eb8b2316020e745949617209e3e5cbfe881d021159ce5918b19163a2c8458d9623162e59cc580839d1f2e48dab39cb2316422c6458e9623162e17ac328856b0d36333cc148aeb07462ca45908a07150e585c7be8747163e20743ff4ed78bd6174c55c8ed71635588e3288e3d2c1b184c59455c1874a567c3a495c1163257962f187faab832c84acf8b1d074a1904bfe8f972da62c5aacfd483163e2c74594860f2b822744acf55c1963a520c58f8b2313de60743a195912e6e2c5c2d48b1aab3f57e440196e5046e1d7c3a186cca9072c8c59497570bd20e947f396168a5f158c052852f2bc94a9e58e8b23164a2b4c38583230f0a4b544f089a30f7e5f8429f8741152a177c23492a6a8530cd41fd982ca5ab19048715237ac2e2ca27d5cb17163a27446899501164e27544b489350c1e3cfc58c99eb1572077c32086749dd7085465d84a89767599c5d94d9d8a520bbc42c49b38e2a1d9410c90f6925b1ed495a8265002515462e98d0700ae43d47338735092e26cc342901088af115c58e4091940e15ac3058587100e06342c2880309fa2a1c1678dbd07d2221430084290121145e2b5860b0b0a110422b8b1708a25ecc59044578cd615ac59484a7163e183c3d28a07150e05fc5918457126231a449a88f712c6274478a86010ce6201c40184f30a2e0b3c91b4457965215ac58f860f0b0a1d1c25387a5125a36744e589d511ee25a43008673316610a428b84571f5615426cecb21165215ac58f860f285124b6594856b163e183c2c288cf0af6129c3d28a07150e407c225887728a64b546de888507d2024447f896313ba49f4a4140918ad6180c300852102ea024427148779632184c2b587a513a2272c4ea893513de23dc4b488cf0b0a11042288453162e55f43018601018206046ce8b1f10ee19cc0ba85170aa224b44454d9da91636747758b1aaafb190458f948b0ca22c6aa87c661025a345aa28c62701c63932a11c7e7137632f431288a109fa200aa00d3772b2a2f1a9ecd2ef1eca2f1a5dac76507aa087494e8bb49ecb0ffc7b252ef8f1a5142963cb93197e2eba937ceb5100547de14d8b24a0cf19349ea8674a0171934a004fa598d23e944674ec3873217547224ceb8676037c1aa4cbb8fb21f742c047ada24a1aec35c821508910e064e889cb1cae316c5d889eb07011e9ea30926f2c9d07262e3945e81371bf45938b7f01362d240e48b7531262e1489f87a716ae1eb45898d5332461e0c1cc839315962bf460083c3066e32ea3d6c33d08022d8c1238a6d0d52277465e900317051e9e6a599490f5a30823acc4970b9a62a20e4c6fd0eb22dfc572870b16f61c8c59c809b2a862c9c5c18b632cfa1e9c58981c916ae32763288f728f4f2d242b58b830dfa32743c187a723665ddc5ab4c9da8562ec20e4c4970dee352c1878e050a6e1d5409b8c9d0d9a1b2c2e1838b06be117c0e480d68eb3026c5bf875916f61e145c1967d2bfd1d6637e8b270eb21bdc3788b950f5b09143c18b13067a58323acc09b164e2dfc37e875916262e0cb3e8b6314de2aac6758acb31362bf4abe95ff33be1eb4cf34ceb8eb22d8c5c18b4902825e0c5448497093a543c57e475997062d24c918399072657dc5658afd01ca33aa04dc6fd16fe1d6459c98930e121c8c5bd8ae5201647dc6a9809b27b214ec8339553087a1d5476151f7964e2c4c20091f708e62d5c04f8b62a3ef2c9c200833d0dee4b1c378500b96fe1d6459c9893164e1c8c57286fd17062d8c97785c516da402c320854d1cbe47dc4b08afd18b64f6c7f79688a5df1bf43848b7b0e462b943ad8b6317064bfca1185bf0b7a1274a6f86610392073c5b680d725de027458999df15f9508ea1194ed3131508e0529a0322991d6e11582630d9a1d6c10647598dfa1d645ab85c728be2e1460e8f1729e6352a3accb6317061bf45938b7f0b46508ca2f84690bc21764367978320161d645bd976d0e16))) (q (q (ReplayFast.packedGroup 6 0x36e228bc19b163a2c64594861313e6190428b893118d224d462d896313a2205491b867493e72c5c0cd8b190cd62c74594861300361cec4a38b2315d657e4a1289d101ca27bc55c85a9073a22bc58d494783362c6458e801b128e2c7c30589f315d63bfc6ee8b25165257dc7ff8d6e9bbb251c58f8b1703362c6458e8ddd164548de20989988123182c72f896512c624d465e88ff0121390e3058e4293e7251c58f8b1703362c645808b1d164619046ee89e9164a277c49a8516928f251ca418ad3003617a46078b2506462c045918251162e1c440a0866b03362c7458c8a07150e292ca8b8b290f0a5f3ccf3930b1ebe0d0419f945326ba36f423b8828928f2c8c5808b1703362c6458e856b0036281c5438a4b157201644a385cf181e2c9438486452f262b4c02682511c5a22b46348cbd1652184c4cc83db277e1a8c19f89268c8b006c6078b2515722c8c57586452bee2ca24a3cb0115722c5c0cd8b1900b22c8c58e856b00362c6cab9847d1d8a16bc569893f128e5e4c699888311ba2bacc8287b301ca104c4f9504faf6a384a7ffc20f18853776305999e8337006c504819b0e82359a0cdc01b209e176c6078b2516462c5c0cd8b1b127a2c720cdd35b209e176c6ee819b32ca658a0cdcb17246e2b4ca1b8aeb209e4d6c59495f707ce006c5048ddd0bb6303c5928ab932a211ac2319277270250a409b819b0d9a628c107947925d64b4c45680d91bbd066e2ed8c0f0fde1b1c198947929ae4b4c0cd86910cbe5b1c17182b71ffe1d72198c2b505ca08341808330a86f006c827935b1bba176c6078b25246e2c8c1cb8e9b323a2c5c02d8b1d127a2c6cd0694d700fe08e4a6493811bfa0d9c231927705aa165404e8137041a464c13586910cbe51a29add04f003637742ed87f5163a309c58b90510ff234ec5918c0f164a24f458d995108d6118c363927713920204a148385254f0ad41064c0f8e76303a827cddd00364d6ca1b92a70e7631942f1904ea54f2c7c91b8ddd254e006aa55c463285150de91b8ad3286e2c941918b2326b62c5c3888b1f1bba1e14bf08b29104626a4afb9051108662eaa1bd35b162e2c7c59494370bc6172455c94ab163550de59495f715d6006c39d923715a62c8c9ad8b170e222c7c6ee8a07150e292c3fd839d157201340ef943703e652ac58d995124ee1104086815110f621fc43e8d33122e46b4942854126fa0ffc1fe8ba4a957077c5918e29163950de58b923715a6013459187111bba006c5038a871496424c220846328522c6c23e8647286e12e2a14c13524ed4d6e6ee923700362a542ef84690e82015c26d84d70a5a5ecc8ebc50d1acd377691b801b16463774592942929564d6c2ef8a3708d21d049c691d6a6b72c7c5698b010e16094458b813f33422ae4304804d1d8a077c7168b1b11664d6c79d54ab9bba2c9491b8ad3160250a4591870b04a2006c2ed8e9b162e04fc55c804d1c5a576c4555429964648dc5698ddd164a2c04575914b8f0a50a26eec01b1bba11a4bd94ddda46e2b4c58094ab15d6539440e8b1f2a2e2c8c128801b162e04fc55c914b009a077c2e49643021a37741bf54e580361cec591923715a62c048588c2716362c5c09f8ec5157152ae5948b23246e2b4c580825127bb2c045038a871496545cc875237a46e52ac58d8b2927ba329c59253dda7ba0e845758b292bee48dc1d28ab91646191658095170f0a1912a55d23727ba0e8457583a516022ae45038a87149638ac59453dda46e006c3a18b23146e2c5ca558cb916364f7440e9517163e327c2b88b1ca7bb006c3a18cb9163628dc58b8b23246e2c045038a87164a4f7458f948315721e14aec878713bd4f7691b8b012b3e4f72a55cf87003548de00d9025297251c4827cab90bb62c7c2e48b1b16462c5c5948b1d03be38a6307897f8c7a38a42d448778882654200dc97f1602006c58d981d165221dc5038a871496413c58f85db103a48dc3a497570ffe2ae41d08e2b15d548dec0e904f163e207443b85db12fe2c0400d8b2916462b4c12894ab0e8e48dc3ff951713be4ecc72b8aeb07465392a55cb23164225fc580801b16361a6c58b847d287a261c47d8149163948de4bf801b163644d6a8b8a6d1639413e4bf801b164221dc91b8b1729562b4c89a8b23160209443828b1b0c8e281c5438e571ca654548278599023a046c54e8d5ca9572c0458d957f27bb40fc55c523780362c6c323897f16022c8c590869b140e2a1c381847d1e2244d44f78e530b624504b7e513580362c6c323961112ff006c58d981d16522c8c43b8b210d36281c5438a4b12fe176c2f185df163e2ae458b80590c8e1c0c23e8f1d1e221e445df89ef1ca616ac2d891411aba032c0868115048a2a3460b8ad315d61d241cd93dc977f2744019864713be48947b2885892ff006c58d981d10ee2c8c89a881d246e006c58d981d164621dc89a881d163e191c5948b210e0a59d458e8571177e0e5ccfa8b17193e25fc919513596522c845038a87149634ec82893ed0fea2bac76a8ab915a61bf43a3940d2cea2c5c3b5928313a2277c8d68dab26463d941fe8ba3178a186458e401bb03a2ca459188771642281c5438a4b0b922c7489a801b103a522c69d905127da2c5cb968aeb1daa2ae45699283281a59d44e889df235a1dac6d5927d07fe0ff4a55401b8b92) (ReplayFast.packedGroup 6 0x6c1cb80ef148a0c6411e859302064e7c87898672412351c6fe83c116523ad440489d31346553c1f596f927c20b540834d4780360e5c18c823d0b2643c4077939f15a6164455c820f0036291458b8b2506122ca497588ad197a49ba11ec01b072e29142c8805915720c64077830906ca0d9c16f823d0bb6351c39b94e3279e368a6a3cb17164a2c7c2a6820f08822b4cc3390d31236245c45a8967223d08f61cb836706ca0b7c522939f21e208f40118517240e11ba2c8c397148a67acd0392cf00b60b7ca4b954f01010c6618c85e330350c6600d8397148a2c5c0778b2506122ae418c85db0b922c7c58d85910a2e167c06c809d0cc609a45698d4719a2043402686471cbe259443e814e9a8f006c1cb80ef164a0c241f68d511a8e3b6a331c3970712305c0e593488a2f0e5c13785168b23006c1cb8a45162e03bc59285db163e15342e48b1b061216441b283c1034a2c74594863d0ce6258c65e880929ca3ad218ccab900360e5c5228b1701de2c9418486d5150e292c9cf90f115a6619c2cb859d16523ad440189d313aa32f44d189690cc602741378389182e0fb40e5813b0b46276c58f8df920160c646b449dba8f208b4953466380360e5c878859716520c240778eb5100627446bb8ab9148a2c5c9cf8ad3009a619c5928663048a38b2331cd3b18ca0e5c0778389182e072c9a4849d29761bec33f86628a2f0e2460b8457839604ea184c3091636276c22b8b190bb643f428b8b29003631943948b2118222c943b08735162e1bf475c8ad30c12281c5438a4b0b2e4ff42208ab9163a15c430c861710ba3aac7308bdf07823aec360430993b6115c58c85db21fa145c00d860926da0c2421c94bb0b7e197c33094ed237a51a2184c5db18ca1ca439a936d24124b4c1cb809d08de38e413785090712305cc3f840f061253b43ae45178036115c58c89db0bb643f475c8ad318222c943048aeb16525474ca38b1b16424db439491492a3611ac83d98a92702145cc3f98452afb35941c8551d88ae2c644ed90fd1652006c2ed8c1115d62c945038a871496651c590951d25de3d9458e86090c32185c6c787830f163bd45d1826f178a0aeccb3551d80361ca422b8b1913b6547455c85db18222c9430489e123aa54e662c8b16aa3b115c58c89db21fa006c2ed8c11164a67acba58ad30e522ca4ca38b20a1fb276c22b8b190c12006c5038a8714962c04594951721fa2bacadb80d9235a4b4c72b8b1d1636372c5369573276667ac56950fd93b6006c22b8b190bb660f487e94e58e52617a87ec01b08ae2c644ed85db273e304487e860927fa44d4c338ab926da11045808ad316522a1c5258b211d6a2c7430c861729ca277c4bb8e570d721b043ed869d140a043c9ca54e5a6da4b4c2ed8c111fe218eca3e984d2a3a61fa89ac5db1822154287ec01b08ae2c644ed85db273e2b4c5948c11164a19ac5038a87163643f42538e9b16424a9489a50fd96362c044ed801b08ae2c642ed939f027e55cc58e90fd1da5520e03e8509253550de2ed936d307a4a6c284938093b72c7c4ed8b28991f2c7c00d873733d6653464754298e463caa9ecc7350bbe3a129ebc20704753bb63208b1c934f129c3d28b1f0f163bb4c3397e1133a269c4b4878b0c96316ca398b01003610548b08b1b03be29d455c4eed963e192c2a687a500361cdccf5994d15722c6c0ef84151dd94d3e32697aaa5ab2c0400d8a07150e292c7b292ef2bb24d3c5d187831ba226c27abc76927e53b3e4d88ba298b301346648c5921024baa755c9d313c200cc9ec45a78b12169c0a74e6186463aac8b288050f1a08644e88bc513de50bc5d14ddd964a2c843228ad299e72bac322d9471651145e00d8135026e09bca7e44579652184c58e419b8cb233ca00dc19b16322c74b0684570f4a2c746ee8ab900362c7c0ef86411d9e4b5200dc4570036145c3a08b230bca1e143228c651602545caec89df1cae394c7218c6715a5390e3858bcb97b21f6c73046458036145c2f28b2308ae1e146ee8ab903362c7458c8a07150e2bac0728bcb16363fa43228b29073657dc6d58ad31d4a06b49c489d113ae1c2c19193d707fa1f6c729884325524c2c3b38fd90dc12f2e6dc8bcb2ed9377628b84570f4a006cacf8ddd2e8a2baa6eecad30a2e006c54a8b0108ae452c59144578036145c0cd8b1d1632281c5438a4b164a55f4594861308ae050454a8ff11f4a277222bc19b163a2c6459486130a2e55f42b58ab91bba2c7c717845715d5377628b8947903a26aa28bc19b163a2c64b068517164a251c58b819b163a2c6400d8b231bba2c7c7218b1b1eae567c084c5d702113d5e58c8b1d0ad62ae476d8f5712ca2b4c49a90b326b767342c34ddd83362c7458c8ddd26b650a41e08999165150a64a38ddd072e145c5928b1703362c6458e856b00362c8c6fe83652a72083c11880d915a64c84a148ab9025e24f458d5429b39e4baa9adc9cb18b627446bb8947072e145c5928b1703362c7400d8b230f0a5db44098b1b07da173c66892e3204a500c55c8ad3246f083c9754ddd8a2e2c944a3819b16322c742b58b2315d62ca4afb8dab13a2272c4eb893518b6210c6db8ab929062b4c02d832308465db40e98e811635145e4a3819b163a2c6400d873b1652184c28b8b1f103a322cba5974116362ae457589f3a93a)) (q (ReplayFast.packedGroup 6 0x8f439a85e518ca33ca11ec0e116322c5c22886a70fb2041c1848585126a27449378b2881ab04c4580801b01aa64f456940d5820e19ac34e869f0fb204c458080e116320c2400d86d5140e2a1c5258279047a2c5c2a38b1b0c8e15942c380d512ca25844f78c5b19ea448c8b18d511fba502a06ac0e116320c243ec866b0036041c0988b0104f208f458b854714962a1c36a8b1b0c8a1ab42208a150a7e520423980d48acb191c3ec893118d2316c41e8cf512c61592322c6470fb216144988c6918b620f44b190fb0acb448c6a881b91fba19d40ef890e8a8f1cd453a85d3092e479c02b8564847b041c592871702622c040708b190612006c228854d0b0a24dc634891712c6434c50a8ab914ea2c6a098cb29020e2c9400d813101c22c6439a8b170e522c8422886fd06124c7a098c01b047a14f40988b29020e08f42a3919100360db4a8b8ab9164a038458c8309140e2a1c5258b170c8a50ac66795d90f063bd431a8a49046e2b4cc338b1d0cae269a322c0e12d062c622a3cab9020e2c940708b190612006c5908eb517aa2bac2a88b1708a21c5498f423d81c22c640988ab9163655cc1b6953b020e2ca45928309140e2a1c525951725aa6614a158b20826304c45758ca907461fec2f48107104504c65948335068e0db40838b2501c22c64184801b0daa281c5438a4b02622c8475a95f7175e651c8358d6f13a2274c65e80df2d7e085472b89a3047a54ecc2586ab224a4cfc451825b27b908f619a836d0bae545c88c4131866a0d1c0708b19061257dc4038d6f13a2083c49a86cf088204c42eb8e13163504c61848a07150e292c32241078612006c5038a8714962ca4098823d0156303c57581071572151c322d0af33ca2b4a11ecb29003608f40bf8aea847b006c11e8ab90a8e2c840988b2906123accc8c8ad28a8f04c400d872f28922c0211ec131003630440834131826217ac55c85e5020d04c6594801b0e5e038458c83090daa2a1c58b8131028217a42eb8b1f163654ec2a38b21047a27444e589d5285624d44f789691aa233d432383fd11e9151e58f8b2901c22c6422893e3126a274411ecb290612006c0bf95f882632ca40708b190612006c55c8059047a065c2e78aeb163654ec6dc893b11a2151ccf095f7286267dc0984547803608f40cb8aeb06122ae40708b190b9e2c6c6dc893513a224ec4688b292bee50c4405820f30ad08f655c8107963e2ca40708b190612006c0bf973515d50386184801b140e2a1c525810715d608f455c8e3915a635a459495f71d762c7c0ef8dab13a227544eb887d12d2210cc5d8fe1062e19142ef867b0cea2c5c2a380e112e1191671c8ad3047a2ae40838aeb003635a475d8b1f165257dc1848dab13ae210cc5d83171fc227544b489d110fa077c02b8645140e2a1c52583ff0f962c5c76c91610a8e66e23e5cd3d08d248143e592c49d77176c6084d69803619146b48b1f1d7611a48ea98b528f13aee71c8ad3164a006c3228729047a2ae40838aeb16520c246d5953913a535a6592823d1c72015c569801b0c8a1ca455c83090cd635a458b8e619db631644b34e39803608f455c810715d60c2459495f71c722c7c0ef8dab13aa275c4b488431fc239842e495d50ce9398675c95169c73041c5758b29003608f455c8309140e2a1c5258e608c8b08f455c810715d60c2400d8a07150e292c3228b291c7239862ed8eb9160238acc898f1f20de2c6a71cc107165257dc3228aeb047a2ae4184801b163e36ac4eb88431fc238e4a5c95169c732ca47d58b208c8b2c740838ed5047a2b4c5758b211572006c5038a87149619141228e61116a2344421997b165238e4afb89d113960d443ee8ebb20862c5ccd892829d772c9411e8ab90612006c36a8a871496207458f8fe10c826852730c9d71c73041c57583091b562ca2322c10715d6006c3228b251bbb1cbc61f4d698e52177c23484d709b612548eb4d47848a30fa11ec107003667ac2f1823d073a3c148788ddd15d51b261078fea847b2c0400d99eb15a6041c5758b290612281c5438a4b33c9041e00d8107047a13d6cf58319b0c204fa11ec01b0632065c11e83a1271a041c59484f50e52323c3bd8107047a4e341d083190036065c59484f50e52323c36486cf08d6176cc1e80808d93176c1af82390d9232d6a3c85a0991f1b34c208239046264424d3c323134e22b44558cc9197a316c478880325de34149fb92a92acd269e026872925d638b410782450d9a3bd43af878312e913d65698b25064619ac55c8b010af60c245038a8714962c8475a87172dca27444e989d712ee35dc72b89a310865be479592a90a3a2024acb941909ea2ac45e2804d1746093471644f58a7e0c2400d854909ea2c5cc3e8e670fb655d2404c3f903aa108218cc23d07424e340838b0100360c64592817f16510c6655c8b1f03be2b4c184801b0f4a0c8c81f8b1b136a2c5cc33804d1db625944b6887d1aee210c0a88cb51c5908f600d80ef047a041c5808319191e2b4a18cc23d1572041c00d8a45162e03bc5928b010e462c7c2a6801b0daa281c5259517207e52bc4d38f8b11dd08f600d8a45162e03bc5928ab9020e0c245038a871496176c9cf90f12a2e2b4cc338323009a2ca475a897524de1e2c3c689d113a6275c6bb89a3108653c4a148421269a1524a7041078612) (q (ReplayFast.packedGroup 6 0x504cbb83f5142a0f2423d8f850f0a2dc45338a2315462d7c6d096c108a21d8434f869d13965f5c8b28c5b11be0afa496cd35125928562e785a316ee36c45b2447b87ea0f247c2878516e25b0482a415b81fe5fa42e78cdb07461cdc02d8a750e6e006c01085cf02b656c45bb8b0d200e11ec477415b82b60c8c5738ad12dce274423dce5708f5056ea8b81410b4619ac0ad83c927de0f1c5398aaf08f6395c47789df0842341492593d520c911ee8ce810d0d0d056e20d88ef11da23ac72b8cbd11c2316cb738a73155e2c5419e919d1eda4dec6008d052ab503fe07f815b1cda1cdc4d6802100363b045bb8a2f155e2cec5be99dd1e7a277c4ee847308f611dc72b8e5311c228546aa965b30193b0607f815b1cda1cdc4d685cf2bee3b04c068cd7256a197cc044ec180360cdc010836d2a2e18cc88c8761197a2a7c5318a1f16e267fcb8a8f85168539b607f93dc82b703fc2e797372e96056a319c33507f647f45d6415b8042006c77f95172abe056c99e87612e31056e4e88cbd1196446476040ff8b9e42bcab987f52e9654e4c5498d5093e158c31980ff0cfe51e42de812d1cda5b1207fc5cf0ff66354c54849f1e76056c07f80f50cc2535c736c019045e635a319d5730b9e42bcba5953931aa62a424f85630fea61b45fc822f040e0ccc77a863330fe6114189415b8b9e16f40ad86948c6718cc2de8e6d29c20c4aa9cd75b2a7155ce2e790af00b60084ab987ef0d0e04bc3949574aaff563cc1755758036557c10283c92c111a1e34385bcaae7173cb8387290dfa42bca9c5567ac8a277c72b9394aa73006c102894b95f2252c57447898f125d9aa8ecb090c262c12a70c3112b0152deb8084a2a90324ac2a952fb95b24bec5aa4da196be51a45a245639b42158aa34c613199941fe3cc907f014e028c136986f31ba10e4849507fa0fe1e629dfc613277d5126c7c974925f9502e56080e5167d4b0612892c09eb72bdc57d8761267a275c4218afb1eb62b3a9eed5e30036557cb8c8761267a006caf18205159e275c4218f5babee3d6a9c5c7371aa54cfe70a8ead1b1d4cc67ab839b04d267ba98fc63b29754b866938cbd0d72200c2209958a28720742ed87fe8faf1d1c2af85e50fae1ffc151c2a322854b563098fa4a59f0e7c97a4fc187fe3f02820d3d520814b361ee862319814a9e02a99250abe179c7eb84db087203cc0938164a527123cc6f526f8c121a42903c3390441479e32f929299af198466b511f9002161287ec6e505f21b82859c3ff302141be1ca92cc9e173c2c403455d80fa1574287929aa0d717241ce839732a13f1e30c8fc6a0830c942104db38ad611446d94387870e1bea7f5c04d21113eae2e494b7194d3d5e1cb80ee9e0b39646744eed8c5e3cea76bc49f026e616409a4e8f87323a3a759c5bf0b7604b4bfd4129893a127c0944e8f825e32ca71cc65b1d1d375e5a58e732e0a2d64a9b993f1c7935e65829003161135a62e2849f0b7535066de8c5d043a1b02679c50f08dd0ea66bc878f0751313630b880297ab35041c444f780da13fc27b87ad21965a12524c4510e321f6492e8db50436087410a90bb108e36f427f84f90b1a12f4072804e94831f8c65f88e6942b17445cc49a7866a4dea322c78f18990c261fd91ac8263195c1ff8814820f1a6c6938cbd124e33f41a4880481c30f644cc40d58d624cc2048ce090b0a2f34970401b8036024439a8107061219145948eb5100627544b48b1d01c22c7c06a8ed70ff503860708b29061219140838eb510062744465801b02622c0404888f515721cd458c85e52fb631945758ed5286103560708b19003604c4580809111ea2ae42b58645164203540838b250612281c5438a4b072e0e6c5758ed521662b4c072893b0e2e2344b348f2e91eb0e7452047cb81ca509233dd79712c51916594809102622c0454a8ab900361cd408380e116320c243228b1f0cf6174c58d97970c8e388a33dc82320811916594809102622c0454a8ab900361cd40708b19061217946328aeb2bee57e407289d1271224d446587dd047b162c8409430812304c45808107164a0c2400d8b17047a29d455c80910b9e3ae456986450e5231945948c5913a657e2322cb17020e2c94590871501c22c6422880d506122194594456587362fda048cb1f1652024458e454787da47c2048c107164a2c5c0708b190c82024211ecb17020e2c940708b190612006c58d823d163e191c72f896512c224d44f78c5b1c2647ac22884731642418c3c18dfe847b038458c8b17163604c4a9d8b01020e2c94184801b140e2a1c525885d16523c94590872928565d2cc358f6515722b4cc338c59126e274c4d3944f1eae200a06ac7db02622c040708309003603545908729047a151c58f8b1d0aca2c6c2e798d516523194afb8bf915d6083c6b74565803603545908729047a2c5c0708b1902622c042a38b1f2e962ae43ec8107164a0c243288b29285620443c190631aa611cc56985ab18b2250a2a3ceed020e2c9411e8b1701c22c645948091163908f606a8b2102622c0411e810700361ca4594854715d6208cba0454781c22c6406a8b2102622c0454a8ab9047a2c7c3ed8dd6847b0354590813116022a5455c801b0e521f6c0708b19061217946328b2915d657dc9c540d582622c040838b250036035458f993d15a6) (ReplayFast.packedGroup 6 0x365c57a8beb150a006a6cbc5cf16d637142d187611b2e36c400d95fd072e430c8c84dc58b9e17245a08db10bae174c40189d1126a37145ad856b325e33ec5f5882321865d026e2c5cf1b62200c4e989a316d6168c6ca8add0e4638526d8c5cf0b923a0a6d0c82331f134d61e08a9899ab112c35e4c9587be486494e4c858e72368a614c5c90e521d04ca84a1586ce08e466a836493b75db472a8d5489af177c26d84d70a5a475a4dfc7391aa526de3c586551d25252e185909f0fa11f0e84986cf0d96081c3e18ef48d33118c3684687990a0d6226fcacf09d22bf426f8af90e1e2ba43f289b9176e57ec57544df89d22bf455a8ae9159e29fc4ff8a4315e61a1c57f87e7137626e44e28c69197a23fc62d88430d322bc4d0485992896333c4f481311a0a503ca0c863b15ea252c086837b06fe1f741a0824d10a62e8c4458bc5105605d430b84df0c09252e53f89ff1486345c57693bf192a2bba34cc9b9107a1a3608b86648d0f13a46498afc89d32bcc1d3868715d22b3c4a58af109d2682455a868d15f648bcce48aff0b922bd47418aef03be1a62346caf10d1a2bb436a89ff14861e943c589bf0b9243c415f89b715e926fe578868d15da1b544ff8a4315de66dc4db8af50b9e43c457b8aff0c263c924dbc72313d215347c589de92972ad4574811734121bb68af8af28d1b1cd43fd85d30bca2bc481f8af48d0f0e9c55a8ae90d0e2bbc57999b70d1a252c5768fe915e228c4376494b8d1a2be455a8acf15d23b14578894b15ea173c607913109d1252e55a8ae90d0e2bbc57981df0c162bfcd048699a8b227a2346c68715e62bbc5678ae915f209441d38ab515ee1a34576804d1d8a11445788d4d04261a642e78cf115e91a663fd87f90e9e20748f1468d95f20e9c5748acf0d1a2bc42e986988d1b2be45678af70e0a5bbc34399b715e62bbc574825100ae2ad408b92c908e61a3434146ed9d522bd2346d2b915fe2bd431e97c48d0f2b3c5748af9074e1a1c34685df0d332bdc3fd87472c322bea346cae9159e0e9c3438af904a22ad45768ec515e21724ca892770ff61fe4086874f103a2bd4d048af32e1227a2343caf904a22ad453f89ff148628dc5768711009a3b1457885c932a232e493b873b021a2bec1918e2d115633245db949111e20dfc1be880907ee0d0419f994489d30e9c55a9a09159e1a1c2748afb102627844f289a3108652bc57a85cf21e22bdcc5f97288d0f68245678af915d2094477f8e5a8d072be45678afb0e16252a274d9c908f70ed400d446f96c2650495f8afa86bb016400f80a51a361ca487883a704c6089a199c23505510afe07f85cf02b60afc199867f0c5e18c45ff94bb228a49842ce433382b603fc9b692d3066610e4237807d1bb656ac93b81f129be63640ad93dc866703fc0ad92d301b24db490482bf0b9e40442df83130cbe198403e807b003251ec3c0846f0046090419987fb311a0e6c4d6955f08f62b7c5b9832306ba006a23dd5e308c30dbcca38ae0866701643f7833304ca0a944df83050eb90d7619b83c307ea30a41a942bf81fe173c15f90110b7e19841ae832f28f63bb21aec2bf2022198432f80190b9e42c43fc839b0667601c3a74313886a376cac942bf8b9e1fe4858815b01fe0d7406c83330736335c3a7932b093e1bb4a4685b907220fb400d82bf0d324db215fc60933b60c4cb1b8761057d0d762e792648667173c85880ff066610eca4192628667173c3fc90b102b603fcca88737074d0afe6e68f5a82b703fc2e7815b21621fe4a1b8d3b074218bc3a7832f24c6127437682bf0b390cbe2e790110b7e198413bd47b2e0211bc2ce415b8b9e60f407f805902b640442df865f0cc219fc341801925a651ec1cb8c6504ee1d3c138961529c21bea13bc2651c2e0c0c152823304520204230813482b7173c07f815b18ca319c13b832f0c12603400d951728b60cf481c9118865f4db4cae92d284ef173c0ad87fb31aa127c13b936d25a611bc1af809d0a12635cc4142778b9e63546338d8b0ff6319407f86090cfe18bca3c8bff08de04342ce835d06be027400d951713b60914198875f066609dc55b8acd07024cf213bc32f04ee60c2199cb811bd62c42197c277162a4fbc9e9427786fe0e0446c880319922ceca228ae682b7173c07f80590fde056c341859d0b2e51e413b8cd7065e0ccc3a7432fab3a5ae41328261093109de317942d0b9e51e43f7805928fa029405183330e9e128c119802304ee0a943d1832f136e1d72199c49d0dda0afe4ed809c82b703fc931843900fe18bc28492d3013a056c32f86610b72128cbef873706660afa189cdc515bd0afe205831282b7173cc1e8bff2de64c0a07fc5cf01fe336c1d197e902b64ff49d281010d1a19fc317952124c652ea0adc0ff2fd21bf42e78cdb074600840ad90af332e5c4402d801b057e545ca2d811f0d0e11ec11882390d8e5b1404084e9087e11cc50a87830f0a1d745708b0f07920ac4ae84a15a8b657644ef89dd13ca394c65e88431b421b9cb1d83c9035b06b44cc8e87129e2c2223dc02101fe173c0ad90af332e5c4402d801b057e545ca2d811f08f60e8c1b1447b87820fac11c90d505aa558c3ae8783035a3a1cb6090372a390afe1d1812f19a21ed480d979e82b7006c0ad80ff07465fa43a7892d301a0cf4b5586fd0042))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1efc3b187650a32153c494892b10b22f1430a816d22f1147ea29935d0a3e2a7c5ae8b7115be287cad899c50c261c2c98587bf247e1802233d6ab150a1e14ce3952315c22d7c5118aa314ce2dc43b084670a3d2096b558b611702184c277cf7300350d6e09996ab06b629ac5138aa715c62dccca08b6117022de438296750d36195c32a86130d161fb442c8dbd09de203c3d147edaa2a1e441fe8f5c8d171dac412966289df076c1ee8f0a86b718ec09996ab0cd6129c29e868b0fda548c5708b5f14462a8c5338b710e2e195c32a87610a3e27444e989cb126a268c47b8e151e561e3442c8ba31252153c22984ef298a671c1ad47ed82665aac3c2836f16ba184c3d1d5fd00351a2e2f2813316fa006c5bb8f3d08e616ea29ed6a91fb645ec328853186de2d9228fc36f0ec2548c40144f19006119ecc589cb11ee180c3b088031396316c4e88935102220547ee878b036a2e8c48f835b09e2112c271435bb0fa162c0609124862328bc5738b7717022d945be8a8523d215ac34d89df13ba27844bb89351ca622fc06688ff134662e4c5b920d0b16180c30090cf043210bc28f80c321090796b5a97c903ca1904851836f16bd0b8eb54900f0fda2114c9f8f7f13ba32f44ef89350b0e63345a58b3f05362d0a0f2cb610c822daa0d6ceff2c1d04ce3a08d0b00ae04e40d685d31956208c187853d1a8a557c3668a190266006caf195f729661e0c8e641b39192400a0d6c1390036557cabc955d040a2bcc0d3c61319390676102801a82bb2b245888de916a904f6b1093a082731d041058d0b00ae06b409c99a3003615848c6993f201e3dfca158ff082731d0410581ad027208c436698d7221a14dcabb81e5286e1d0411886cd0ebe1b3c011801b1462549c34a87550c763bd47f8824513be277472b8cbd1e963d346bc41398e82082ca8b801b1a16015c2f2830f035a28c40ae92ed0922125c24a819d034e0da409e823902d6020409c80190f420c2c77a94b3048a1d7c77781b316ca2c5419e93ac83675d3c0d98f88834f0d7cccc910d0d9904f602b830f06d208e404080d7027a070405181a704e61824345930909b61e0c22095d913be277449a8cbd199a0b8a0cecf7f07820d6ca7586cf0d9a549c3af910d033a1a5431d982310b50c3e2ac846709b50b8ea8f8b4a85733f4459e420bae82662463241ad9a1635143a086cd0d9608e411881ad08ce015c00d820b28b60ae43ae94b30a5613642f285d31d06403c7b942b98f0614ec29895fd09b2179474141ad85c6006c3d1820b0eba1e0c1878311251e516ca8b95d913be27744f283c92bfa395c65e88432d825bdc0d696e08417006c158820b05724a3ca2d83c91d0e5bdc5a38b6120722352743c3c91dee2b8474387852bf93bde19191b92ca63bda099c5d3026616ea3d1c7a3331d342eba29303152a0084a228ef5048a006caaf820507922b3c57483231472342c7a6544580421e0c00d955f07924732a1bd2ed0dee418c3aa86eaa607008454a9574a5eb384c22086732e7647aa655c74119554b668a694f6a59311a48e852b984360f646d5940d1ade27443b6833b0672232ca9e935ea4d7174cb81526592964986196807f296548de6f288b2a45f040450a52279ac24b6290cd36d1e7605560aa92768ce35fdc3384deb933237ac467520981b22a6213bc5c9297616fc0e682769a531c44694917e9a6b34d440351e38bca30428ebc92f0a9d47361fa8c01040a2794567884320d945963288ea48cd3029c0518668a27b179460750c3822a04445d2509f8b0a110425646898d1247aa84cc5df2a0d41e65968b59167a3c945a84de5809a1c8c0ef854d1a3e30b44b4815321a63b6c06c8de4a0cb0e74af2505d986638b282ad1cd1c0140e665e899898473d94611942e9f170c8c47789b110122e8a7c2c14329f53bb64eb8d771cae210c716837f028e1082760c3ff03aa53ea754c723063e1da46fc4e6d88e63ef272ad13d0cc9385e6938c69326a1af26e2c115037d365e4e989d5134625a46fc831f23b135c61d185e3292e4bd2542d71716f924065338aa314462c3cb0f993a895f173c80885bf0cc25c02256c7290d9511be23784af095a25946cb44af88de27544b48d96895b11bc5b085d3165e2b6c3918a850a9a175c560804d122a12f42208d770b9e1724cba8db110061d7c91b86d088df2a146d885c90b9e175c2e98e1708de41e45648abd1cbe25944b18935197a233c40380d907822a64ceb446f8b92174c2eb85cf1b622a1470b84ad12022b8c5a38641009a371449a8d77119e11bc06c839715320d9c1e0820f1332272c4ea8c5b12d2205433983ed095e35c49474dc592ca27444ef8dc4920317242e985d70b9e36c45428e17095a168c2a68641192e25944b18961126a245465e88ff18b6201c401829b059e1d9c72a8577338615ac408872308b21e143c589011212417272ac3c1005e180c30081830852395454792269cab153495f88cf01b22a6453f8acf00de013439189250976147c2714e17afa22cac55d8e2112ca258c49a8cbd257e233c4038aed1bd7036469a44ad9bd62af4b1e8b4715ae64dc39184ac9bd715ac2c2893118d224d462d896313a242646e2c80710060b3c80586411cbe29ac513926a9b2f2a146d885d70b9e174c84c8b611db62cba542c5cf16b6173c2eb85c91682) (ReplayFast.packedGroup 6 0x2b40578913123631a4441815314ee040454784511ded3bbe05880ad015e02cc6fe928f072e305c1e083ed039653bc23984bb1236210c20c4d0d80be01840418085010e017477689a50dfa09e405880ad1eba27046648917248e0a348848245041e3cf45538d0d1dde0da27aec05f00c2020c042808700ba3bb494089a49a1b0f046864f3d8dfa02b405987950e621bec8d58a8a9a1b2e4c686976e9e43127437d85bb29e616fa77bc5890ad62a5a777ceef01b21bf405680af01661fa44dd89c11386349c63489a31a3e054c53b8101151e4c1454587311e562a9a777c6fd0d6e1fa44e0891723f21cc45538761155d3bb6394872b15161c9c37e8aa7155602c405680b30fd227044d18cc9122e442425e820f08823dd43684ecf94b6363c52b4e8b96ca3ef45ac4d4f819e353a243d20d0496357429384869af735ec30c861710a935ee403880307ba1dac42a4d15810251e468a4c378d961b34235822b046a64440404991845608d4cb345fda01e4bd220fc0fb1b410bce6bf877f2bad06d6af38e1c819f32f4a3083cf100e13fc6bd82cd005a0bcc20f88e1066e0fd4b278c0d03ee061442a8991036a249c2fe80ce836b0b349c340cf9af632f4a3082cd079e201c27f841f005a215445e88371116238419b83bd019e05dc04781b5186d374662d935094b304d406b48bb9a663702179cd33079e3cc445d88e1197a0f3c3d29221100e518427f841f0c3200b442a88bd05e617f444f8337124e29646a248bb997a1e94a30876124420f3c40388e11af629646e881851e420bcc0fb90ff117537460168cbd28c21d841e7880709fe488420f88e1066e20dc42a87751116227c45e892704420bcc06781f72b9935ee1e78d331e6130de8b4964e85e70f3c19b83b91e420bcc8b44be59686184c5ae4ba58d362d4240bca6f14562e923bac2cd29ce3512299c74932711286c2a99fa887b238465e8337175a0fd46d5875f2c9e3034158881717ca1a9c6e8843d09422d1434d8ecf167d140e7d7859a894332f46d58bad0ebe23841fa964f0562205c5f2843d181a12843538d33066e0d1c6bd8eed2c0d128640b87490a0664e425045038e923eaa250c8170e920cdc65e8dab175a1d7c47083f52c9e0ac45f2843d181a061427f82c3083e349c1a3900f1f5a3fcc4ef89e513de394c42184a120ca52e4a9f976508fa1c0c0a4869b21fa16c47888c4b14b62b0408a8bc689433fcc4ef8e5717ca32f46d588e107ea30340c28bad09fe593c19b82c3083e34cc1e78c37181249e48098dbd03ee62b221ec72f0f2a30fc6ba875d087a52cc299807f0eea140c18087cd065a2074b658299327e329c52284a09ba334cc65e83cf066e15ec78d8da9133234cc65e83cf1af62d6cbab8e8a97cb205c3d28cbd1b5623841fa8c0d030a2eb427f83370586107c6998c3723e9205e65e8dab11c20fd46068185175a13fcb2783370586107c69983cf06a600ac06088551b7a227c45e888517ca37445d78f3103ee205c1104dd1968e36a4ca048179b5606141fa834704f2578c8ee916911d6023c3c68c5b02ee17ec40b4be5997a2eb46d584ff11c20fd46068185066e0b0c20f83cf1a66593c1a9802b10aa227c6de80d90c123cec60481f714b208846a2876114d662b45aa441f9ba22a3c5f28aab016202bc6998cbd079e0cdc1fa8dab083e18244758c5b1f5e3cec5498a6d152d2f9669983cf066e3ebc5f24eed8d363b3e2fe892697a71d845e94be5879e32f454b8c4f153634cc030805d010a021c02f808317ca26946e88a8f066e302477689270ae23b3c5494eed8d5e51825f2ccbd079e20143af8be49d9f49d49694c4998925b725f2cdd1151e34cc6048be5041e110423486cd0dfa1f94743c9c1122e47e26e8ccbd1b5635e63098a969a8b1abc8604d35ab9636aa216c725097110ae215842c98a71864660463f88e64dba2c7c5950b1e28522a2c5450c7e19ca5f9c2cb043e36f4502890902225e8c9b84bd38fc6314c3e0485b8d3e0d0c4474825906e2144445882f0852480a0c4c189031a054a188c49d0df50b8e6008bf325d505b6099816d104664fc17185d321ea39cc69d81e32d565ad40f2980d306e59141fd81df28b10b8e0b6993f104604cc807885b041640f437e8735306e5aacb5a882505c6077c06c93851a6a0c4242dc16d201e64fc099885b0e6a147cb0d485b82da403cc9f813310b65aacb5a96a92c8a603481f89df13c660dc49a89ef12d217ac97a485b82da403cc9f813330c2366428fcbd32dc905b60b6873530c2082c2a8813d0a3e1e2c3c6878302da04ccc3085510e6a082c33584a710b62b34ac78b1516b2342ecc08b6490b7216c37982451a8a342c4ef89dd13c227bc65e89a308ce1d848019585142e4be49514d4596a2284c5498a5715b22afc5a68b070ec20c8c38b83fb20063bb47c54d0b9eca3b4c464ca5b1b0e2c249bf8dd1142e2a5c767485b96962a3c5078ad7167a2cfc5a18b05254a4bda28fc16d026661842a88735041619ac253835b06e6147c5478a0f15ae2cf49528b428a3f277c4ee89e113de32f44d184670ec23dbcac244679fb62b1458693bb16a10d6e5668b1516b2045c4b58b6482db19ac09984a72d560d6c41284671022277c4ee89e11ca632f447f89a30a3e28bc5398aaf15ce2ddc5b28b7d25ca62dc1918e150fda)) (q (ReplayFast.packedGroup 6 0x270c4e2896910865dbc21083c107da41bc9718a8f15263bf454b42e18c7a2a5a056ca77027229ec05680af05c22a7cb7a80d91a450b8653b80ad015e0b8408683759a6e0542170ca77027229ec1c980ad010e02140418061015e017402f8c7b150237d44e18d1f02a603641b28df5138a210c1ba424387265e52093c13914f624b40a5812704862a7c9ed813914f61bf43968c490fc5049e09c8a7b0296049c06c892d15262a3c2b48087010a020c030805d00be179c02a845b0502110426989a50ab21d2c170455980be01840418085010e017409c8a7b0bce015426989a5254e0b8655382e1155d134e3a2830f046e52d4369445b827229ec37e92a7154e1c1cc918aa2824f2a3c09c8a7b125a2a4c04380850106018402e805f2dea269412181272ae1090e5478a8b0e321f8c2288e86824f08cc11485e700aa3f540b28081021a049c2ac845b09b6134c37e863e82970404a318233299504e6041808500be021c02e806102722a040a58aab0e1e2abc3f289c51086090a0a5c14b155d07b602d8d70838b178c8538e81038a07b20a5c7bb14fe052c5538083010a017c043805d00c204e4540870b016202b443b8d770f0a49344ce8c5b10260fb41fd8a832f1e0a3243bc14b154e020c042805f010e0174030813915021c2c05880b310ed1eee0a58aa70106021402f808700ba018409c8a810e1602c405987bb10ef26844f847bb84f222ec545814b154e020c042805f010e0174030813915021c2c6bb89150f762a0c43b88f32d1e03fc08448f382962a9c041808500be021c02e806102722a0438588bb122a2a2cb478083010a017c043805d00c204e4540814b154e1c2c6bb87bb150621dc45d88f304f2016ccb290a501fe489c74048778106021402f808700ba018409c8a8102962a9c38588bb11e6245443e8a8b068e02bc53b89a9151e47e443b96dc935303946c648f3922a21f409c80ad015e5b742eb85c914ee5fc454748bb82962a9c4798a9f0e82020c042805f010e0174030813915021c2c45d820f17a626a44218c4787b25dba5e9caa7016202cc75e87c09177052c5538083010a017c043805d00c204e4540870b221222b445d8a8691e7020c042805f010e0174030813915021c2c05880b304361d8467e92ab0f811eee041808500be021c02e806102722a0405880ad31e1052e12187bb14fe020c042805f010e01740308139150202c405688ef11e635dc4b4814b0dfa1c443828a8b153e251c11f8c4318ca083c5418251050d27ae1cb93e4829724546bb887d14fe020c042805f010e01740308139150202c405680af22120a34107824504a22a0c1cb8c1706ce043406c814b14ee3e5c3da96da8f77020c042805f010e01740308139150209e41a383d92ede23bc6bb87bb134a1c1492347bb87b25dbc4768cbd11de35dc041808500be021c02e806102722a04621820f22121c445458dab0c12251c33dd1d5327d117622e8596895f1274257437587825dba170c0b101662f4a11fca9b2b765a543238db1152504e61ba8aaf02722aac11f8a9f05c22a9c3b991d121a211041078eef0e4a2a2c9978edd15262a3c6bc88a085c302c40598721188e297410789c10d9a268c7ba423f82722aac55780b101664a0438d89c1134608fc84d8aa6847f02c409c8aab015a1c6c1ba8eed250104e611f8aaf0162021c042808300c20174059805f027205fc553867b05c231444d242e182722abc11f837502fe2a9c54d827905c22a2c02d87bb151e35c453b8e610c1e2a5a3ddc27906ea2abc11f813905c22a2c0bf8aa7153618747308a77104632a2170c17f05c22a6a33dcaaf047e0dd40bf8aa7153609e438b8723153e2a2c170d86100ae668c5499099151e187433d9694827308fc13c8197154e0b8438b8723153e2a2c09c85e51d350b8611f8197154e2abc4f58243aede0f24543423f847e29fc13c8ef6847f08fc12190d7153d090e53f8aaf06ea30fc122824307b23324478976e8487086c05880ad050d08fe53f837504f2021c042808300c2017402f8a191f56269411f8243040e01fc17087bb154e1e54a5986f48f772abc1ba80b101661d8438b86f30f061eec95689a09f5709e450c820f155e29fc1ba80b1015e0f6479e8aa7188e108c5558f8b91da3d7621e8a869e7b1dcc28291d09def081454345058f2a1d74282942d1ae9311e3908c4714b93bbe3f28c47988e44224f5c375016202b447788f11aee268c92689eb05193bb64e08cc91a8e0a32628c7610f82267c65e8c509a1b2a2c2ed969c98a34cf454343759a1a2aac3978aa700be01840418085010e017477689a50dfa09e41ba92471aee26847778aae86eb3434555872f154e017c0308083010a021c02e8eed134a1bf405880ad01660dd4122828d1aee268484d8aae86eb3434555873515161cbc55386fd015a02cc1ba88b31aee30b44d084bb08e61bec3c1924c86eb343455587350e5e2a9c02f806101060214043805d1dda269437e8279016202b4146910906ea083c62883689ddf02c4059909a86eb0f0437e87351516083c7778a830e5e2a9c05880ad015e31441b383a30fe629dc77b891b1106210c0a8837508313bde54591f9088211442ce8a8e98a32a2c1078eef016202b405780b301b23bdc8fc84bb08a21adc2398a8f0df604fc3c18a770f7631440a94ef781b2) (ReplayFast.packedGroup 6 0x5d64aac940304ca004c2de48f3801221de537803f054700f41fd8c9306fd001e01e82a313722edc0038a47233a292a044c5c72401001e0048a6f008200fc62a8a630546270c68f89c1130a332443b88e30d96290c046808b0076001c04488f3147e1c3c146828b2cca0c743ed82231132227c45b99af22d20fd41e483b691e700ec01e82372dea518c06c814f147521de68982a2908b00fc02087072c151f560048a6f007e01043838785232a2e32365ca73054626ec0678a4a854745bc004c00914c60a8c4ce8a6a85470a8c0048a63103a297c539800514ae00fc01d80410d9635744c08989197a22d446e8dab249e43146d88a3f1eb2291a365c00514ae00f437e87030e0a293c51f8e652f4e0e6c51d8a4703be0fec7d142a38012298c0028a57007e010452182a314d6207452f86cb1aba1c0c3828a4f147e174c68346cb930a27845258e0114b50a8e004899d14c500467298d5c801300440048a3f000a295c1518a6b0e76322c23d42a3807e00ec02082a2896f2fd4373401194e6002451f803f0076010400884b70c1e296a008c009147e00fc01d8041002212de52f881d14d60a8e3c2870b0dce262445a8e2c8023296c32080110e761d041518a6a802319040028a572fd228ecaa48a4a80131d0c0049751148500260028a5714e600245298a5b0c260042151cd49149d00460048a5314e61d0cb9b8a3b007a5ccc78f8a5f148e173c812400994e600f42e49025148e404c19a8f1f11aa0f643048d330a05001652d8571007a010432885b311f6270c8b7804114b615c401e86510b6624fc47f8cbd011a0024003800513ce0a8c52f8a730c1e180430184b71f42201c3b6876b0306004225bca5b0ae200f402086510b6627bc4ef82a314be2114539893f11fe32f44f388f28547010452d8571007a19442d989ef13be168c76784b710ee168c36a87830f0a29ac40e82ff14c61c0c3828a4f147e17942af97570ffe0a8c3ea42ff903a047cbd982ff188512de52d857110ee1b5401f803b007a279c020880d14de29cc32885b3127e250c65e88ff122e26146ae86e714c61e0c08f86cb08821e1453588f314be20743e6853f0abe12dc52748f380ba183c7d088070c02180c16784f3030647d2406ca5b0ae2203243bc6fd10ee298c34d97a90ae2296a43bc87714de1cec53586fd007e00f402087850dce261c47d88f2933b0dbc53948f394b615c432885b29193168c9ef48bba49e28fa43bca5b0ae21bf4406c7e91c3e49023ddc33f2f8d0ec630183b110290dc602e883d21d6046c62d8979102a3f741b8925e8cef2cf43058b4e8c7f65b459f44d396d62b74a478e2c860b406457a42e19efe184c5a68ac11846232211fd4a316b102b60568b14827329a45d78be481db55ecc2140b38d9e10e45fc40b187b22032057d93f16b254dc5a591c30d1102b60768b0c810f1d845b340858c4a4072041c9ad30f265da030c05d00524704029405f80ba00a401d8bc680bb2a5c0588aaf09a62a4c041808500be021c02e8061047e2a040568aab027229ec05780b30ae20c1454d82e11c32183c33b8a8312ca258c4bf8935197a2a2ca5c8a8f100e4afc81a83c1241229fa182c0b102822abc041808500be021c02e8061047e2a042698a93015a2aac09c8a7b0ca20c142ed85e5151e2a2c02c861308fa24f471e8919154e2a7c072881d2fb25e4c53f4305860a02b4555813914f61bf43a4863e860b02b45558aaf0106021402f808700ba018411f8a81027229ec3dd8a83073640943ff89a5103a0c123ddc0b109a62a4c2acc11707f6457a058caaf0106021402f808700ba018411f8a81015a2aac09c8a7b14ee0e940588a9b0bd25d5c553836f1fce2a7a058c4d3152602b4555823f14ee02c454b8651151e2abc3098083010a017c043805d00c22a0409c8a7b015e02cc77e897f12ca2a2c49a89ef0e9a17ac02a93e319fe47aa058ca97015a2aac09c8a7b074a02c455387492bc902c65578083010a017c043805d00c208fc54080ad15560dbc0588a9f0e12156231fc0b1154d156651b8a8a8163134c5498083010a017c043805d00c208fc54080b101663ba2269caaf027229ec0568aab09a60e8453f839b15060cd41d28a7707b2311c47788ed119632f41a98da901b22a3c79d8609100d134e0568aab027229ec26985590c7b1724a84455989a62a6c5478a970c165a544b18cbd155e333454344d389a602b45558083010a017c043805d00c208fc540813914f620742e78aaf154e3f9c1b789a489a702b45558083010a017c043805d00c204e453d8f8f1f0e32dc54589a5151e2a5c2698fb51535134e2288083010a017c043805d00c208fc5408703027202cc30593a31e7d0c161b78aa6847f04e453d80ad15561cdc11f8a7f1c164b4441180ad155604e453d823f14fe4b44553873718ce2abc0588087010a020c030805d0166017c2f485e5334a2a2c4d287610e2a3434af087c0847f04e453d80ad15561cdc2698a8307363ae413497cd047e17a42f2881d00b2383418294d8847f02b4555813914f6134c5418eb9155e08fc7ae896289a72abc0568aab015e0fec7c594fa860b0c149c5445b8b8e647a056caaf18e602b454180b1200e2a1a093c0cf190102b60568a7f0fce2714421976f07862a1a056c13914f60e4c056812715361f9c05880af0166))) (q (q (ReplayFast.packedGroup 6 0x28ec529800714ae0014533808d011641f43e98a6b103a29ccbde8a5e8fa70014533800914760e3c5218729007e1f4c52f85e92e9642bc5398a4713da28fa3e9c7a5000a299c0048a3b000e4b9c83e46cb907a448a1c7c00514ce002451d84a7007e00ec055999714d6297c14e8a3f06461c8c1468c33208d0a76394989a8013129c0a08059000e295c5298569000a299c0048a630e520a7452180ab262e29ac51f8c591286490214ec569007600f4072814f10f220f49204009800e295c5298569000a299c01d803d008211442d380e51486002451f92d114d61c5425c8911107a2322004ca5308a2001c52b800514ce00fc01d80410e3a12e4489891b18d222d47098e2d008e29aa003c00514ce00fc01d803d0082001c531800921ea293c1c78a3b053a28fc38e86cb14a6114425c891b110622d48548e2d14be304c53546cb871e28ec14e8a3f000a299c00490f5149e001c531871d007e00ec2e48d3d14d60afc716923714bd0a761c78a3b000a299c004803f007600f4c7c8737327a290c8588a47053a294a31ac0e50aa90e3e0028a67001243d4527800714c600fc01d803d14ea175c7398a4714860cd431a838f147d18d639b973c871f1c7410d883e8013002452f800714c60e3c2e485d70ba628ec5278a7314a618740028a67155229ac0bf973314850e3e539800514ce0e3c535817f1486296c0048a5f000e298c0028a67007e00ec01e860f0c8236ac84a89d113aa291c6bb896914ea3ae451d8057147e3fdc927853f0e3a399c52744b58f4a208a1c7c7a5104600260038a63000a299c01f803b008220742e78a6b14e61d841438a3f0e2e651c0048a430e6a056c5278a5308a2417425c4287800a299c01e8eb9273e291c7898a428013001c531803f007600f4ca38a4318ca291c71683fb2cfe22aa003c00514ce1ca40038009050e1fc41c78a5f19ae62a4a6e8d650de653b41c8438f800e00241cb8a43000a299c53a8a3b007600f4854887b14e60dd621e801a850f001c0048397148600145338a7514761ca401e8c312162173c5298a5f1b8e21ec634915314e500265398a5b148e0024521901311aa32f46998dab01c25154304915d14a5002600383a1147e001453380ab14d60c8c1d18a3b007e00ec01e83fb06fe236472b8cc911de277c71682872426204c391820f14be1e0c52791350c69001e52d800514ce43c42e78a5f0e5222bc51d8cb914a63fa4527803b007a001c00489371276245c44181bb187a290a0ddc00514ce00ec02080ab14d61c8c2a68a3f2a2212d2004c60b0ad6001453392bf0b0a290c22080ab18da29ac3918a3e800f001453387291972294c87885cf14be182c2b588af14763fa401f803b000e244c48d8c69116a4afc2c28a43088231b43678a3f041e0a2a003ca5f000a299c52787290076010425c90470882474453540058012001c0028a5703760dd453187030e0a293cbea8a3e86eb001452b8009000e06ec37e90b114a600fc01d803d19561fd452785d70e2228ec51f97d93336291c521829d866a234a0ddc00514ae002400386d5007e01041c7869b14c606ec1ba86e70f061e14535873b1886322c3e787f70fea0a74264438f807e00ecb328989116a0dd4531838f11760e3cb32837514c6262446e8987185a0024003800514ae1f4c7c786cb149d1f4e1cd90128d97001452b8009000e00ec02086ca871f59941ba8a63130e30b40028a570012001c01d804114860e3cbea83a1149e1b2e65b912d14a50e3e0048a432cca0dd453189811a4e2624003800514ae1b543658a47072e34ec1c78cb70ba6083c5298c05149d1b2e00488dd007e00f436543759312237445a800514ae002400386d5007e00ec01e83751486666c51f828b041e0e3c52386cb86fa193e19e801a871f39cc1cb8cb7016d0dd64c488dd130e347c1ba8a5320260024003800514ae00ec01e9113187a28ea1bac8b50012001c0028a57007e00ec858873b0e8629ac7168a3e854700ec01e81df06e90026537803f00120a8c5234009871e001452b80090fa6297c32783ed0d96525451f47d38cbe4ad2327c64f149e1c343f189b918b6329452d438f8fa6193c527870d000e00fc01d8041071e297c3f189c1122e261425d90471aba1b9c29f8a6b14c61e0c3b9873f0f990e3e3278a4f0e1a001452b8009025e174495a8cd70c7600641c787e507da33da327c00514ae002409785d5133a193c36587d5147e298c1ab81e700324ad4479863b10892676004800514ae17543658a3f07323912479c6fd0e0e1c3c53598c5147d21160038e930f061e14535855f0e7a4af23eac041007e3152004c0090fa728fc365c70f000e00fc01d80410fd227046648917130a0a344228d5d0dce0c545358a630f061dcc3e787d30e7a293c29f84ba801328ec0048a43007e00ec01e804118aa1f9c53189c11386245c4c28d1f108a053c53580e50e7e1dcc5298edd149e474438697b880131f9c4e18d1f007e00ec01e804118aa053cce68a62800f29cc0048a6f007e010462a805d0d96290c53188f3148e001c529800914de00fc01d89e7103e20843ea899d0fca26ec4e08c69197a33244c294532cca1f643b98c3914b628fc309899920060a2c75083c123ea083c1b484fd1c8d26763658a43000a295c0048a6f0dfa1c343878a4f147e173411b8393125a) (ReplayFast.packedGroup 6 0x115e1c68457071110b6a3c85d925b90e3e5b28b77169615ac8e18f2e870f51e49694383982e4a3cb83845686eb6504bbd8b60854756bc5934287964e2dec5ba8b130d3640c20c1cfdf2f6d025e390870f16f1023602e800511c20cf45d88fef0802467499a937b0a52408c04a80c7117a025a020cb610c262d1a01fc3b7077e060c8c1403d8ad6182c726403b80ba0014309856b0ec213c2004c65f0cc20062003c2390b1e1b42002c00714de324c00285b1148d0016004800714de00ec01e8041011a28fc1ba8a57007e297c2e282871476001452787251a421fac06c89c1122e39dc21640058012171466b800514ce001c53784971e2e479ca83863b0032298c138871b135e3a4a143c0090b8a335c51f800514ce360c143812f1aca1ed41c88a4329ba1c9c1028a4a807f001c537803f054628ea01fc00714de0dd452b808d147e0014533803f007601041439111149e1c9470e849f070d0dd60038a6f06ea297c532838e86eb001c537808d147e0dd4531871b10190dd60048375147616dc52785d9070516de0028a67000e29bc01f803b00821c9470e94d1093f27041078cc9122e38b42168a6b08824f2a1bac009000a299c0038a6f007e00ec02085dd06ea293c3928e1d070e27041078cc9122e38b42168a6b08821c9c6b08bfa86eb00242ee8374870f001c537803f00761c946be8e1c870700241bac0052a0e299a143c009000e29bc01f803b14c64a0438d89c1199249441458a43041e681a046c00514ce0234c798783050e28ec747800714de1f9c1ba89b8850f0a1c0038c9114dd0a1e04682870b46001453398f30f060dd662d8ece850f001c537800514ce09a439698390012295c5fb91f1070667ec2de85c50546297a046c00714de0014533800914c60234527871906ea127c52b8d8314761fac14389b91486316c63d94e307da3be41c3449f800e29bc531808d149e1c64406437594c60014533837518f6290c1438a3b073232ca143c00714de298c0468a4f0e321f944e18d1f137220f44e08917137632f401d803d00820a8c52f84b9029e110406c8287001217142d0927514e50dd60038a6f011a293c38c800514ce00ec020837514760a8c3f58a5f138226e448b883d097614fc2ea849f026e16e42db819f003228a440f45d580820a1e1438a5686eb001c5378041025e295c1ba87e2811b023452b800714de01043f38375937220f4143cfbd14b50236002994914cd00260038a6f000a299c01d803d14a6023451f837514761f9c4e089b91386245c41e8d1f27be053c14380d91486175452382692dea0e4c63d8a63026e0024527849729dd175600388768b6300fc01e8dd886eb0dd40468a3f14a60014533803f007a26e45db883d27be3a3c2d84009800e29bc01d804100110dd6003916e811b001c5378c91000e29bc046872114d61c945278a53000a299c41e932f27bd0236529800714de63bc0038a6f011a1f92143c03b007a30f2046ca4b007600fc4e08cc90516083c4dc8c5b122e00145338a53000e29bc0208e2d07ea29ac40987832256293c216845114c6600c39380b281171ce424b85d51d65002638c912c800f002452f808b107a001c1c78a568013022c5db800514ce00245278735007e00f42f28a73011a3aec535837514c61d841438a3f328e290c63285b19bb2291a1bac00514ce00245279099011b001c045883d27be294a045c8790012293c0038a57000a299c01f803d0116291c0468a5f06ea28ecc308a43066a0df446d88fb071f00f402086470b610dd601d803d215102360458a47115600145338009149e001c01f803b0cd61794539808d1486065c6838a6b147e05b47168e9b0e2e298a046c05d07f6295c47589cb007e00f44f390c5212a36ac5d68fa311b619440c593f709fe23ec9ef89548117272c0028a670012293c39a808b011a17946328eb914e6290c4a38133175a29ac3b08a62811b21e40028a670012293c01d803d14be02345219861215228ea046c08b14a621e40048a4f000a299c01e8dc711ea28ea045c879000a299c0048a4f0e6a00ec01e94b90bbe41946328a3b1486022c8548a5e811700245278a3f1396251c5358a73328e36ac531860923a900260038a5701160024253800514ce00f4020808d147667ac51f872306ea297c32391f3208d0dd60458009000a299c0468a3b33d628fc391803f007600f41ba8729332e5d2c5218a471c5a34949074375811a28ec53184a70012001453399eb147e022c5399947148606ee2c8813e811b001c52b808d0ca2296a046c00714ae022c253803d008216c44a18cc9122e0234521837514be411c38a81bb14c50dd60458009000a299c01f803b0bb64e7c1ba408d8082001c52b803d0b62250c664808b00120014533803f00763904523808d14be176c75c8375947e1c8c716408d8082001c52b803d0b6227bc4ef8943122e022c253800514ce411c38a872314c628fc73898f2811701740038a57001200145338a6b1d76297c539808d011600f44f380410c8e16c449f89ef197a25944ef909d1bfe0dd4531817f1e2a290c2d2884c86eb29cc0028a6701560dd45214009800e295c01d804114a6002451d838f14c611443658a5f1192250c48b84b90e3a1c5451f975714d51b2e529838f14c611440038a57007a29cc9f186cb12610e3e1c78a430012)) (q (ReplayFast.packedGroup 6 0x16f4a6a9144a00b40145985015965a1c445a9501396622b743918b6aa00b1c445b44ff7956e2c0c8558ad09cb327a472c93329fbf2b3c576872315f53f663fa881d03c50cce7da979285bb0b741994fd584c65a8a7e9c237273e0e84636859306cd3f46b628160942b04041ca85cb14293ed639f8fb187264f6a7d7caab08393eb67008ad29f5734643ce8fb700313e9639e91549f47076453d4f8f96b217145b74f8b832223227bed4a11d3d3bbe1c6838b048a3bba7bad5131ac93d7e452884e9ebb5b142de4f3583ba0764794d75f10993c66019945310993bf64b492f49ce340fc5b34aada07e2d6a2a2c82f109d07be3f0900f2c8a277c72b89ef1efe24d477c85ad0002043445f89e312d200840f795bf319e16ac557860b2676151457689df126a2ab44224aafb2f22d7a0f7c02103de04cc3418e710d362aba77cd00f169e2d345a98b3d16aa2bc495f860b07f6372c8a58abf32de043456c81ef874a07ba77bc3d731092e965d28b529ddf0fb4a3b4ccb9ffe332a0d6c1ad00353bb687c8b709797301c5db8bca9dd3295c72b8a7e9d9f20a442642ff8f060bfa75ec451180a1ae4166821e8ddb0fec08b8bd10dd93aae5078abd17462bba62ecc5d1aa93a1e42c884c9cef0084bad8e8707f610c63c28e7715b20944be78431102539de73b878504a23d7ca52947313be395c7298e429d0f016c5a98b5f22f6587c570832322be5914740c10d13ca059c42181d308412abe7bf8a2322f62d145578ae09cef2b6c56a8b9115ad39c65b88adf22962bda723cbe50b7116de2db8b709a1b1d241d09142930f1a6c1288f1908fa50f44c089871a4e23ec6258dcf15820fec3f68d0c9c833914720823f0ca2285c5e28af29c8b284c5ac8bc515e139061fd8e41102a42544ef8af315f227bc2b885b308fa251c5764e41822e1f8400083fb102a277c7298e41178a2bcc57c96ef156a091cbab89472b8539065be8b7716ca2bfc34d85712f5d38ae34d82469307277c3ed89829c33587c5708b5f276629b26bdcad915b62b84571893d15a92766570836f15bd14f6b5486510a7a2d823ddcb7d047e2a14b2089d9316d001600287ba86e300141b8405d80ba35ea40bc05d102d1dd602e87749bc701748fa4bf3800a01745f94825800a01744124a49800a01745244309800a017418444f7800a017427b4dd980ba54926e3c00500ba4b526dec00500ba430a6a0c05d1a813696002805d2735367602e80052571024602e80050121365e002805d1b2d1e26002805d0f11254602e800512a135f6002805d1d551eb602e80050f5935e602e80051b392efe02e8005177d35ce02e8005280134f6002805d321d34de02e80051fa53496002805d33c9348e02e800523a53486002805d1f49343602e96d899ff001402e99fe858b01741624cf7800a4182649c05d1b493176002805d28b9302e002805d1815314602e8c5c8893017400284489893017482449b180ba26c2623c00500ba35ca622c00500ba651261ec05d000a59a2619c00500ba4ffa5fbc00500ba4efa5fac00500ba4d82420c05d000a21024aec05d000a2572487c00500ba243a5f6c00500ba420a5e9c00500ba4b7a23fc00500ba11fa5e3c05d000a64525e2c00500ba56da446c00500ba22325e1c00500ba591a5d3c00500ba4ec24cbc00500ba265a5d1c05d000a38aa557c05d000a2f0a3c3c05d0f0d2aae002805d320d087e02e821e954f001402e928a954701740029900953f0174002989e953b0014c7b4a9b80ba4e3a54bc05d31b52a4e02e95ac906700144194a8f80ba42d2546c05d2f752a2e002805d22652a1e002939c95070174002915a94ff001402e978a94f7001402e912694ef001402e904a8c5b01743164a73800a017479a4a6f800a0174b3c486380ba00144314a6b800a01749f94a6780ba0014b354a6580ba0014b244a6380ba00146f14a5f80ba4f0248ec05d000a247252dc00500ba413252bc05d000a46b2529c0052635293e02e8c44949701740029272948f0174a3f4a4380ba3df251fc00500ba3ca21f1c05d07c528ee02e8005211528de002805d202928460028fb0940b017400292e893e3001494a49ed800a017450249e7800a01745084971800a25c24e7c05d000a273a4d7c00500ba4a0a4d4c05d2449267602e922c9313017454e495580ba3f6248dc00500ba4762480c05d254923f6002911c91e7001485d48dd800a449246dc00500ba4402469c05d000a4162464c05d12a922ee0029004916b001402e902290570014415482f800a20ba414c0051051220e002805d1745213e002805d109d216602e800510b120e6002805d1071214e002805d10a50256002805d012920de02e883690ab017442a406f80ba01ba428c05d10a121de02e8bc4909b01746de4845800a40ea41fc05d1519209e0028826901b01745f647f180ba2e9a3ead03f15691b6602e8005226e19443098d8f102a3f740988839124a1b6448c91eb0d1224fc22593608db30174002869b0ca2184c36c84830d16138ccc586010eda23f44ea93f28fa711f448c47178e2220d2365c05d000a284c5788ad916b2679458345d580ba00145768b3b14162b54cf28b028b7301740028af7161a60fc50f8adf27622dda2dbcaf915c224045be45b1abbe200a283d889215a2b7a278c75d0a0e52ca24fc5e7315d) (q (ReplayFast.packedGroup 6 0xabe82d8ead24950a76200847300e503de7a882af00b20a7407b979c82a32a542eb902500b6071408440d185fa285c5b284c915b605440688b610e7620745ad99b5155e02ac57987c30882318c584906514ea2cfc8b98b4c98c74ecc69e8813048a1e0c9924aaf81a22d8439d815109922b6c5b28b5f19c22abcbf488af15e60e746314ce181a22d8439d815109922b6c5b28b8f20ca318c5794aaf85fa2d940a880d116c220745ad99b5169a35444ee8cbd13be27bc807993f1efe36ac557974515e503462648adb05fa1e944118ce11b9e2d7c38580d099c30bf43d2882302a22d9450b87830f0a2d7c39499970de65d2c57982451612361c69e40d1b36a2d942648adb06460bf43d288231b9e2d7c6708e5302a233fc54a8b2f01fe2d3438b930b08fa1b9c12782450fb61f64b28920d0cd6050450b881313c227944d188430f7e38549d5841b08424d3427c854315e60f04555884d182e2a64414810d01b203426e7c15109922b6c5b28729332e5d2c5798b091b0e611a670c9df1d89054617e815119c220745b08b5f0f0a373c762cc010035390e40e991b0265373e17e84c915b62b040a8881d16c2338467f8b5f0f0a1c2c1918b65142e277c4f089e51aee394c4d18843241a60cc8fd92a90ece215444f950305fa20745b086a715e6088c1cb92eb14622cba67fcb5f0f0a2b6c3858b091b0e0944ad189839306204a670c4c915b60bf40a8881d16c20c8c5608b65142e1ca46708b3f02662cbc0268c5910fe23c44e989e1225e4d7467f8b091b0e2024a0c8d0525de3a1a67fc2fd02a220745b08ce1167e2d9439484c915b62b040998b2f18b2274c9ae804d10fe44bc4f08943142e33fc3af8bad100a2bcc1ed8c65109a173c5a68f7f1eca4cdc977885899ff0bf40a8881d16c2338459f8b650e52132456d8ac102662cbc62c89d326ba27843918a17095a1b34220820f25d622cc6bb8c2d1342471486984730a86418c3c1881323f629aa670c72905fa054440e84c916ca33843669205220133860a885db21e21ca4264875f19c261a41d34ce182a2176c87884c915b60bf440e8b6116ca0e5c5798bad13ae210c8ef801a82a3132417e882302a21dcc621c0ab21a22864860415198862b04264815108f5318e50b8b091b0e094469e415196be0bf4411873b16b6077c26481511612132456d8c631cae57ec00d4c6396ca23bc8cd801a82a32d7c56d87e1142e0e5c6328cb92eb24c8479b8b4d201e0434026871108fa0544502887898872b045ad8b650df364fc63144c989921be47a88cff15e608dc6e7805918860abe11b874307420aac1578301262e33846fe97909b9f33fc579979b046e0bf42f48c43104533fe37c8b3f0e862d9467f90af2e6e17a45a68f7f16b664fc8078dab1396316c67a8fdd2f7933fe37c8b3f16ca285c49c8ac08df31d0c5b2947115821be41cd90251f6232e42ed8af3169a2d6c655c3d9336a41da37cc4c928e201645b286f915e63f4cbc946f995822c246c38a17066a2e8c5a685c90d9347f467f44c996ca285cbd384c915e61be45848d87066a2f1469b86c928151be62648af32f4e2b045b2839b297228c459f973316b51326bd38ac10e862d941d0987914623994a0d8b5b327e403c1e081df1d1110c672989ef23dd0bf62648b5f08622b0417e8b650df22d8439d87f714762bcc1d08adb19562d345568ec5128e2cba655c6f916c21cec2188b650fea2b042e78db116b6318ebae801a94772b0450b8ba3178a2d34858940a8df32d942648b5f05fa10c456083fb0f0a204c4ef8e571ca6390c56d999b18c62bca264c43115820bf41b68729287630c42648b4d207e2d6c37c85db165e2cfc7bf8b650dda05fc1d0944916c22b6c2398c591286373a264cc310b9e2d6c39490b1167e32ac597943b08622b045b2993f2e662bcc0bf83a116c2398456d4431886243ac5af4431a1e62cbcbbc8adb05fa0fec1b68a170e2209445b28d3d15e632a4739813f0e7610c45b042fd96ca2c24bec84c905fa11bc69d956085fb2c24bec84c905fa28ec1cb8d3b28763d1c5ad97050bb602dc880c20f2f0928ee58497d92ac21326bec8a170e764084ba08ac115e613245ad901d167e24e653b801a89931cec3fa8adb0fc2285c3359733167e3cdc8588b4d201e24e45d6875f099124e61ec81df1d12188c31089d11396275446589ef18b625a494291411fba3f0449c8a3b110543ae61885d720f90bf66138132840707fc10182fca187213c4528258a1831c9c79e479ba2563c5c60e87310f365212854c1df2152536c0a94f5f9ebe422285dc74128bd414e82994e883874cac0e181c1071542d65be8b692a922b1a856c10d2ace18ecb9c509bb2aa49da133c90d109d004e83d826304ce004c00c914d17fd42567708acc86270c4c8a2957d0945073e2de8c1719a216fc0e78fa6a117176c40e8d3aa10b04d499042778a1e498c13b50839e764db406c966d24ed41861e491b8971f178c1d1922e83db3e5c0f644658746579423284cf171d40f681e84e2a0bb199cca9505984a23962826c09d0b35412e41197410ac1380e55f8e03165941261d38cb88fab2ba43ea8af0a08f2b0c5a78b0b022e656a61ac01b07ea472c61a503d923e220a81dc101073e08dc1b35039a7ee378a81ac78331e5408e04a88c5064940762ed8c0ea033) (ReplayFast.packedGroup 6 0x37ec237c78b11050b86026854d1226258c4cf84bb1bf63aa482d84730a4e4c7c48d4145864648dc80040b196ca15ec335993f01622c240688b5d00222b6c50b8d871a4a2bcc170814516be1a6c3828b9f1a460dae1e4801a85c32d942bd866b327e00440688b5d16c205b45548b2e816319ac2bd80b116ca0b8437c8ac085fb11bcab442e1802203445ae8a75073a22bc5af836f16c21d1c08440b18cd62d3480780b1165e03445ae84510af619ac5b2993f1c7a45cccba8b5f01f62bca14ec93513de3bf2058cb4d01a22d7450b80b116be2d9452199b51aa102c6335900f0af63dfc47a80b1072e64fc31f40b191ea1cd4335857b0fee403c7bf993f104603ec31f401196ca03445ae82fd16c21d8400880b1327e0a745af8737167e189c3128a1706d62bcc264939f158236c42f28b4d1efe2cbc02c8c230e2a217453d8d7d17be268c87b87b9041e1e0c3c6928705c10dae00880b1327e0a745af87372e7e0bf45b080d116ba2d9400883470ec2502cc9942fd853a2d7c39b8011016264fc5b28b3f01a24b44bab8af315820bf46d885e5169a01649988bd116110bf614e8b5f25a22bcc00880b1327e5d5c40e873716ca3ae451d8b08853b0044058993f16ca2cfc0688b5d142e0dbc5b08749103a5d5c7058ac115e6039414e8b4d1b621ffc1cd82fc853b0044058993f16ca03445ae836f16c220743a48e0b15e65d5c36a85a3053a2cbc2f287d70ffe1d7c1cd8a70853b004459f8569016264fc5b280d116ba0dbc5b09757158220743a48e0b15e6039434d8625142e11443818bc119a644dc3b68253926a29ba008c01115823c343a48b6133d62d7c068853116b900460a085fd15e60e84c3c8059053a0044968873729c6368c181988080230a7412985fd15e60e841b580b10c1203445ae8b5f0d361c0c5568b4d08fa00449e3820f0b3e110435e897312f6301c41e8c2d1aba12cc122866d1d7e305a008cb5f04a617f4579814130f201641d0836b053a2ab45a68b6508fa03445ae87030d3619ac50b8cab0e926494807809d1e3a3c443318791002132ae12985fd15e661e47a38aad81a22d745af99f116ca0dbc5b0429d8bfa2bccc3c81410162182414e8aad169a2efe9b6909b1e750a7658481410bfa2bcc1d0836b04a61cdc65c8b4d26fe2d940688b5d25a22d8438a87370ec23abc3c186f1053a006a556caad04a517f62fe8b4d04a632ac5b24011848a00445df45fd84a619ac0588609142e172479d8b6501b23d6417ecbc51611094e0a080d116ba2d6c2ed8253103a2d845b2876106de2d7c9cf8eb915e62c246c383d914e23c4c5fe811325de3692129c5db01a22d743fa87490e6e069617e8b60816303445ae8253167e069457980b12f0e61dc5978ac10bfa2d84670873716be33fc5ad85db057e1fe45a68785073658e45848d872e3533fe1298b3f016261dc5609787165e338439b8b5f0bfa2d840d280d116ba3b6c0ef896510fa33fcaf78b4c99ff1cdcc3b97870b9232dcca89083073609da670c253167e02c4c3b8ac121621fd43fb8b4d0bb60e6c5ad8aada07e2c222fec253167e02c4c3b8ac10e924fb485887f516122d342ed8aac816306945798253167e02c43a4881d16ca2d6c1ec8dab13aa275c4b488431e1a2b040ef8fe11b0e0e6c65c900f0ce902c65b28b6101a206945798253167e2d7450b87610bfa2d7ccf58ac10162275c42192e716b6176c75c8b091b0e2f147c28f128bfb2d84068836f16b90dae3f08b2f1e6e3e02150c5c926da358431b41a584a62cfc0688b5d074261e459785fd33e2056c65c8b6516c22d6c6708edb158235c49d281012c620a842878637034a0daa670c7611e5917f61298b3f0bfa34345b287c3a01e13ba2fec3a104a62cfc0688b5d16c217f42ed87c28bfb208c2fe4a9187ba21da2fec253167e61e459783a1196e5f343fc8f49169a2d7c2ed80d116ba2d6caf78b6084a72d946708b5b04a62b0467f8b610e922a445af92d115e636ac4e889d5126a27bc4b48dcf165e17ac04585fc9b9f2d9467f8b6115222d7c9688af31b56274449a8253158203445ae84512a3e16142eb8a750fb2373a548ccff16c21d245b28ce104a62b040688b5d142e1a6c70d8b2f15221c0c3b6876b1c462bccbf48b4d201e38f2711c4511b5627444bb8935180a08545314e1b99fe2d841298ac1074a3e5a2fec5fd1699373ebbe8b0899ff094c5608cff2f4e2cba67fcce10af603449da4ce184a62b04bab8b610bd20e940688b5d0f872d941b78e4b16bd1326bab8b610bd203445ae939f05fb14c45af425396ca0bf45798253165e341c2e98b4d0bca2d6c0688b5d201e13245af92d116c21d8470d880289930bf45798253165e341c2e985e5201e15ec7bf8b5b074203445ae869b17ce388a129c2fd15e603445ae8a1709922d847a492d1103a2d7c5ad869b15221c0c5cf876d04a625944b189611ca632f462d83a91e3229ac7e088130f222162129ca910eda1c0c34d8b9f03be11448058e2122c21f0c2c6858501ba038c2b6884d105221641fe879104a62abea3a88128f8724c449a8c5b13a2299c535941e899303445ae84510e2a1d847dd896309921f0c76d8b5a8f8703445ae85cf21f22d32264c2fd15e603445ae995f273e2d84c0a8b5e85fb2d94072949d0b0e1f741ec9388816303445ae80b116c1))))) (q (q (q (ReplayFast.packedGroup 6 0x7c3a18ae717020c8c3948b7d014a08c46fe83c12b164fa485f40a5814a172400f874315ce034407f8b8115fe30a42359381020a3cec0e186910c7648d45944105803e034407f8c290d8e1b0c3a1947907ce0cc2052c01f0e860e5caaf401f81a217245c08cb92162082c00f839b072e2b9c57f80a50cfe006cac583370786477447788cb0a05029665c83970b92335c07f8bff29760e14a7e906b020a11ac29680a528f202049798386814b08bcc5182d70419007e10580d101fe32e42e4826d17fe52ec00f80a50382158c34a9479301e628c1ae8595292509b68588cb90cfe197c3308bbf00320c2c13697ff19120e9a105c0d101fe42c465c80590b92082c33f865f0cc23cec8a4996700320274ac980f9094661442508313074e08d400982a8841732e45ff820b07360e5cc388134841752ec2398bff021a172458a958f041663548a695ab29be4b4c1c3830b0c5e18c433d89df1cae372c57f9493191d19ee4098783221a52ca105cb8101a22cec5be8a850e123d84766881281a31d0410585d328be082c2e9867b0e8239943538a2f169604cc13c959107360e8458a958f15fe0cd406889330ad6185430887f711d6231c9d7980b10a2227411081fb222d24ce3a0820b1cca19ec099839b07422bfc5a59591159a0394068856b0fee24c4463858b2102602a3fbd58f18b6190c4098b7d0f06352a33dc20b0e8239946458b6f0cf62a541cb8acd15fe1fdc5a597b3088264fc85189328fef082c2e990ba8cf7082c3a08c8b0ba63f64ba297a72a81082e518913d041628c405587f70cf61a9ca9b8b6f162a2bfc19a8b4b16b228bc672993f108928c63fb867b041604ccac8958f099a4d923fbd099041519ee10590990fee0e5c57f839b152a2b345ac8b4b0266251c5b795370cf51fde1058a95159a2d643a08a450fee28c45a5882316de54dc0558aff0cf764fc713420b94761d041058a310bca0e6c72187f4841728ec54a8acd16b21d045b7953732fa29c42ef8b4b1efe33b433d8e2f12ca2bfc49a904f041529c6a9b8b6f14762a545668b590e82319457f945f169619ec7134a3b96fa2c5451d97a72e8a2b9cabf8aff04a2251c19a8b6f148739645b24a3b8ac217946078a8506b519ee304867a84eb081c13a44cf899e168226bc46909ad133611b873718ce4c5c3678fd3099a03da500ca7b0845267606f80e71d9d261e99e950513a217fc45f43f1809a0fc448d90a892bf595c1d2827e92b70364a53439f8e96156c26d40fd80aa0e7c07e92ce92a32154462491b90e6213a47ac71b043631f23ebc3d906b24a7406c86bd088234d2156c2ab05b20ab22fec5fd0f0300445b187e7138a210c1ff89b918b64f5420e86f987922c722fec01116c61f9c4dd8cbd28a619ac4e288431372316c4e08917169a285c2fe865d10c6257c4ad831728420ff444b890d16be5064409842100de1e0c0f086252256200c59784f90e4a47922fec01116c60d5e3f389b918b63fcc58e42d38fce26ec65e94531e0225445d642af87b6469c4e641e98fce26e462d8f65137632f4a29856919ea344c7808a57175a0ff44a8415996ca056459f894716c6157c2f3839900aa1d2c7eb98c506ae059426d81e903ce036422080190a76124c24a989d169a3dfc5af808111420a04187870117c905664a38b63021a04bc5a68f7f02b22b6c3a58fd708e64dc20acc94716c62cfc5a68f7f021a157c2f382af16ba1f9c7df93710e7a26ec31d847318d2134426c844102b249bc2c242af9efe2d34086894716c61c6c59f8a170f4a129c0a09281137627044dc8cbd1992261462d883d14022d940198f652846514c6b98a6b10a22474409884b00a2486a008c01b00222b6c0688b5d142e2d94cda82af15e6086c19b8d36855f07b45ad80110bfa2d844a38b2f103a006c56d80d116ba5c140cb8b5f0d360b4c59f908b16120abcb718bbf08e618bc19742d38bfa2d840f68b5b032e2d7c40e97050022251c59782d301a22d742bd8ed11a760e5c2e78f7f2c0918fec3081ba8bfb004400d8adb01a22d74cda8b6506c30f2426442d380222b6c1698b0900360cf4cda83c103da2d6c0688b5d16ca0f9c2648b61103a065c4a3970516be2cbc157869b17b25b8c72b847313be356c80842d38782004406883e705a617f494782df28990b4e80d83c103da2d6c00880d107ce553c1cb85fd05a60d8416f8a4d289a008c60b84eb29c218fc40e8d3b0b9e0e0a31fc0d10f021d722fecb65336a07b45ad801115b603445ae853109922d82298c397103a065c8459705016d13263b0832327a50abe5a68b0903da2d6c0088adb01a22d740cb8947055e2d7c4c38b2e855f004456d80d116ba1c743828b2f23c62d7a0f6c66b0022006c1da82af16c202c459f866b0022132456083a303d913260688b5d055e2d945b0817f16be006c0088adb142e5524b3a87ed05c35d74325864d0c42188c74342af81622cfc335801115b603445ae87a516ca0dbc5af8823328e410c5798b2f0a9a004402d80d116ba2d941b78b5f0ec24be40588b3f0cd62b6c50b801b05c22d348078eaf055e1e2c26481bb1582365c48d899d12c2374442c44c99d523ddcb4342e18a9a03445ae876100224be456d8a170b92573c560804d05c232f44019223245218243108877055e165c22084bd1222245462d89a126a2) (ReplayFast.packedGroup 6 0x20e041801f05ae129c8ba874f0b920afc74242d781062b9c00f8b7716fa1fb45c080110dfe1a6c5428047159a28bc1898e99241a0b5c5ac96772ca236f44b5431396fa1fb45c083230dfe2a144c28e5313c226848f4927d02623dbc3df88590ec6495a16bc01f32ee177c0238acd01062b9c5c0832300222ddc5be86ff150a28bc23985bb0c7620444f089e51346210c7b787bf0eca1d8c28c801b2b16669c9a6822f8a9e01bc49740838022007c5bb8b8116fa1bfc34d8a85045e129c2ef94b901062c54ac78643066a091c4ef8b591cae394c6e58c751abd08be023801f22ea172415f8f5903c507b62ef8f80808f011c786874930ee208c00f804733d63c343a486fd2f4e03fc3dd40eda14a2e6431d84732d762042023c04720a203b40ddd55f103a5502076c0ed16fa011c1ce85e3003e0404d038011149a08b410387b5182e4a3c5ac823f021a0fb42b8949b13be27bc2d9964133ea119465a40ed808e419439a872f0376034600f93dc808f0344023801f01da04fc3a3961a81db2b9c58a8b7d04a2007c5bb8aff2afe43143a384ab1675034618c80470e5e557a058ca3d1651011e58a95e507462bfc19a85e30fea2b9c0238b81103a2dbc5b290591cb2351c5be4047803e563c6c2401f81a2007c5ac804701621ca407681ed332e5d2ca388aff0f322c5419a8245275a2d920f6c0b1008e03b42ed901d17021ca40688b3b159a07b45738c5911e208bc6328aff23be2ca2117c0b1008e03b480e8b81003e2d640688b3b159a1ca40f68ae718b22784ac7949a83db007c5ac8acd0162011c07685db21e20e6c58a958f1a1503b6ac5801f16b22d2c0588729008e08fca4d89df1cae27bc8f584730dee418c122878301da2c541ad9255332e2bfa076c0d11676007c5ac8b4b047e03b4ac5949b13be27bc8f5847313c22e040588729008e5d2c5ca8acd18b22b9a076d58b008e02c4b578197103a034400f872926ca5f643cc826f212261b422084392b42418cbaa89308163034400f8047016240748ba40b1ab16034400f8b7d16b22cec5a58b910021011e076997d003e2d640688b3b16de54dc008804712fe19d40f68b7c808f0044076997d003e15845668b5901a22cec058822f1f62412c1cb9759008e2b9c990804d021a3952117c01101da2b3416b8b6e81db02c40768b1520424194411822f01f661acaa0430ba0c624c43c18c5b1b1d08be00f957b16962d640688b3b16de54dc5be96cf193e44dc008993f127e27bc1fa83ff07fa1f4c47f89651106180c443912126e903b6058801f2a6e2dbc5ac80d116760db41fd830b15fe08bc5738f0d2af6333c0768c9f13be11cc5be8e57287e1bda185c0b116de007c5ac80d1167632a45c788232af602ac64f8b7c845f09e40588b6f003e034457f8335045e2df43cc8245148508be57f833506162dba0f6c96512c227bc62d8fbd333a363a058c01f01a21cec39490711701007e00f873b19160c4c566822f01562bfc5b781ed214602c45a5993f32e102c600f822f06261cec68c80b10b923f64c468fab093a04dc2068c431ed60e446bf80f91ee90c4e00f822f01562bfc39d8c8b16de29d458a833503da39641228795264908be0588ae7003e1cec6458b6f16fa08bcbf488af15fe0e7458a8335061741645b2422f959a007c39d8c8b32fa029400f873b19162dbc0688b3b01622b9c5be871103da08bc2e48c6505af2bfc82a8b28845f007c39d8c8b16de428c0f680b115ce034459d804d169664fc2b58e211c5e259457f89eb072e39a2058c01f0e76322c5b797fd159a02941cd8cb9169602c4c9f90a30ad63884717896515fe24d49ad40a599163f642e48d98803f034459d8b81003e029416b8729045e5cdc2b28d9885af2dbc5be993f21463522117c0a5045e175c877422f9702034459d8ae70e4602945b791b7159a013411789a3122e1ba425e84730882418c2568783295908be5c0801f014a034459d8967017b2dbcc9f90a31cbd029600f8b4b1702034459d8a2f01fe173c56680a50e5263545fc820f045e2b9c391804d06463164975887f11b223c44f088b3185a0b5c6329749162a563c97e80bd0b322024682847325de220c25c844310550b5e56680d11676173c39498d517f2083c1178ae7009a43c45a58aff30da0e9c0728cd7040e53748dd422fa04a5e6c84740a581a203fc56680590b9e007c5a58b7d002215ac0528279204a23a458a958f0c862bfc19a911917fa277c45f8d3307aa395c7318dcb021e209a052c01f169600442b580d116762e045be8709150a03fc56686a715ce01340528347179e0b5c3218813045e0e5c1f68473016e4a3c1078245096e3b8216bcae717020c8c59d8709145e277c4f08d771ca6268c84a920d311e1efc16684f9242a2142117c5cf150a4bc440840a5803e2d2c06880ff159a2bfc0728ae71676013416b810d029e21fc2e780110ad6029411742d781a2007c5a585cf01fe2b3459d80110ad62b9c0268aff01ca029454285bd0c7608bc4f08810845f034459d8b8116fa1c2407f801f19922834368820f2129082e6358588814b11042d3810d0b7a49ec2df401f8b922e040688b3b003e2dbc41187f518621d0c5428ae732622ca200fc01f0e521d0ca2d801f0e861ca406880ff014a0414a558c28820b1724c1e839729ae421423194c8814b)) (q (ReplayFast.packedGroup 6 0x1e444158c45118607541ff8325083103461cd8389054a0fb498740b99676011c5a58acd002215ac057801f23862ddc517839701723d5cc9e8b811b162b9c02680d1041e42545e788ad1a4e31a470b90f7069e162434f8c5101ba20a2068c0af017264f4573801f1eae362c5bb80471676004405e839716962b342b591c31bfa0d9caac940301b20684b4f827119a2162410583ed126211cc62d95872d9902e605783971676011c5a580110ad6007c8e18b7716fa1a6c38196051c2e24fc4b1898102922d6406880b9278e5564a0181a12d3e09141328d5d08e6561c2e18b6f327e18eccbe8674817303440088b3b008e2d2c5be80af003e2ddc3818397238615ac34d8e17127e05245ac89dd041e0e3cc9f85cf18ca657c14b8a85017103460088b3b008e2d2c5be80af003e2ddc3818397238615ac34d8e17127e05245ac88ad016e083c1c7993f0b9e34ec40e9094816320f463c866533061622057c0b101a217a42eb9537008e2d6400f8b7716762d2c008993f015e38f42398b7d0be602f605e8b8081a302c458a81450b9e03445ac4145808e3662058c0b1028a06ecc8c8ae6817b02f45a541bb8376051458a801b003e2ddc10d8b3b0e3a011c5a591c3078628f49af88c711de2edc8ef8f4d170209146ee41bb83762d920dfc31303c106ee57f8145008e03ec5c08b3b1696007c5bb81bb017b64fc4a980bc837702c457f8145008e03ec5c083a304f2016c07f958f16b20c8ca4d8e8122bd05160588b1503762b9c0df814515fd06fe0238b4b002215ac00f8b7716fa1a6c8e18b3b145e0cd404189272e5e223c4c0993f0c2225ccbab97f31702087410a89c708ee26720ddc0471696007c0588b15238609e420880470022007c5a591c30746336c3fd874f103a33c45b740b1962a007c0238b4b23862cec5bb8acd2b1e02c45be869b0e0600442b581bf068206ec02682511a9a078c5e789ed0c2216146d3893709f25caa0f1d37d08ee2444603943c8377007c0238b4b23862c5456680b103762bfc5738145b2be05120dfc01f008e2d2c8e18b3b037600442b58b7716fa1c0c34d8a2f0106249cb97888f01c62354308897326662f6412a8ebc8377011c5a580e5066a020a0a2c047169600442b5801f16ee2df434d8b15145e2e04542864313be27744f089e512ee24d472988bf2792268c4218c5d299903460088559159902c658a8acd2b1e2cec0238b4b003e470c5bb8a2f0daa02c457f80fb273e2e0457392e500222ca42b5804d179e0cf406881530376051432b813103aa044c0df89e4837719543c5854320620b8c3578f6282a71e341268e5a828b15ac4418859109e314448692990d3a237424580dd041503463288a208163007c0238b4b162a2b3419a80e5068e563c8e1801126ca15ac2c48c692231020e0238b4b003e2ddc5be869b002215ac936404781a202c404180470bbe1d1c7ec40d18162020c0238b3b028a17247ec874901622c5457380d1067a2ca2068c0b1162a03445be8251008e2cec0a28bbf0b92007c5bb869b03c64ccc31788d9065e2614239943c828b02c458a801f16ee03445be869b008e2b345ac814530e62b9a0a2c0b10106011c3a496331fb102c600f8b7701a22df434d80830f4a011c5668a2f028a2dbc40e908b13564fb457f958916763624573804d01622d64b208d29088a113c008823f0ae2281471f8f0912220ce419d878f097620aca4040b1810605145b7881d27da2b9c00f8b7701a226ac845958915fe176c0238b7d32a211048bf897d11a202c20a2c14516b2054c2e4866b01063d643a38d1d18ca06ea0a9d0a3008e2b340a28b590cd665f4068851313be278c43e89691f3e420a0a2c0d116fa007c5bb81450bbe2cec38186470d363c442d19641008e01640418acd145e054c57387490482091423242418736168c22b82ad0556090460b928f07da664a232c0d116fa007c5bb81450bbe2cec38186470d363c1c2b88b6482a7077c3818647009a28144b088ab10f224448df90ab02a637b40888115224220fc4f6828a828b19ac00f8b7701a22df404187a5008e2b34517997d1eb22b9c38287ed028a11944b08c5b2b163542232c047159a19ac7ac8ae701a22df400f8b770e0a65f432385a3145e19d433c86090a7e119459d9641009a281443c891102a6256c8e24465808e015c57380d116fa020c00f8b770e8e4b1463284412b1245fa0a2c64712e625ec62d8a0512d23d9423e846481a303440a28ae681a364f4068414581063aec5b78047159a007c5bb8145162a3d5c57f8d391651119633c91bf06bb32841ae440d94a61af21aec8592ce105161b680d181063aec39780471fb217242b04083803e020c06881450e6e6534cfc82be828b03442e48083008e007c02b8331057e05140f14331936a3c5c73387350d0105165c0801f25ca2b9c2e48047159a2ddc59d82bf16de208c0a28d3b2b110c4e429889481a32e0400f831325ca2b9c5ac8083008e2b3419880d10a2e0e5c5268a4501b2027459d8663009a091471688ab1166316c68f814f021a0e2c1f6949a86632d64ac78b15008e2b3400d83311bd10c4e18985db16b2020c0238acd273e3ae457f8b152b1e1ecc198ce5713be526a189c08306262b9c39b804710464fac2b04313aa6e020c5c08047003e2ddc13c8823208638ea16bcf052339) (ReplayFast.packedGroup 6 0x2f60588af51586286c49c40b1834202c40558178816306842bd801101622dac39d856b1d062da45988a1b017a2b0c105839703c631a465e88ff17ce513c46785851006514c4038ccd0d460374167882483c70e5c2bd801103c62b0c5b49749166221ec45689dd24fa04c4be08add26420434b68804d01ba0e5c5b48a1b04f240144f59085041e109441f828a84172dac39d8b69017a01642bd8ac3002215ac74186a71662286c5859793291e2b74802804d179e079445688d5122626044ee828d266616642928131062e0d04101cc45132d07962b58c69197a513c4018807059e378a0f1cac3169e17bc2ac8c65161502f62bd8e830022286c0a097e9017a348449f41a1868e15ec0d08b6900223a0c5b38b310e061a6c345856b0af62ea450d8cfb1b4e3cbcb978931126a1db40fc8c5b13a249f409894531e32087c3f68858834315ec07d8179819a2daa068cbc5161503360588010817b403cc6740b18af602c457a80bd0f962b0a05ec0b115ea184c2b58b3101a21e944118a1b2ef22b746928b0b073a0544a1d80cc81631e9441186130ad62cc40588e73017a3c945b4907d16cd02c63d288230c2615ac5988a1b0af62b0c7928b6701ee2b74809817916d2295405e80af102602c4c7341798ad6184c7928b67143650ec3948c59072e24dc46c89d31616166440383db17ed03467928b66819b2da405ecb31127a2d3a058c7a501622b743a1839b232102c62bd8b5b04f22b0c3d287cb05fa2bd2057c9df13c224d472989a3241a47ec5fb40a5a48a14242974083a2162b52023c5cf202216fc31d810d1d9a206a00fc083015e251c0238b4b002215ac04180af0e8e007c5bb8b6f327e428c0528b59017a2bfc05c80b100ea354408683ed19a2563a05ec3472a82011c5a580a516b22dbc851993f002215ac00f8b77010602bc3a380b9016201d46a8810d2b1e0fb41cd838a814b011c5b790a3327e2d2c008856b0106029405e8e2f2f4e2b3205ec0a5068e5502052c0830ba602bc3a38aff18ca5fa405240af8106011c5a5801f16ee2e0405780bd16de05145be91e903ca034437f8011327e277c573816d2b1225dc066917e828b208c87a40d1810602bc2e98d0715fe034458a8335017a2dbc0238b4b003e2ddc5be91e90d3600444ef856b117d034604180af0ba65f6a05ec083015e174c05e97db010602bc2e980bd1a0e2bfc0238b4b002215ac00f8b77162a563c19a80d133fa2df2068c69b205e190a05ec0af010667e4023808302da2bfc00f8b772b122e049728ae7169600442b5866b094e28bc5be8a85017a349c25498b902f229e4225899d188d02f634d8981133e27741d495151022195c42c8f6f064624a4bcc40b193c625a44ef8083008e2d2c05886750bd6487c56640b9927e27bc63489df1c26161c2258bf48163277c14e89e2815f08fc2898b591702007c4ef89e113de268c74580af0f16121428c8b7d01622b9c9728f268163020cc9e97a706b502be00f8b77008e2d2c5ac801113be24d405c957b047e02c44f78e8b08e6278c4b489e1134625dc5c08083094e28bc05788770eca0c8405e8b7d0e6a0344244890912523e547b787bd15ce153c335860b0cea208c3fe997c81a327bc745893512ee2d64023957b01062d2c00f8b77145e0034007844b0d3a034467b40af803e2ddc0238b4b16b200444ef8935017255ec11f80b113de3a2c4f089a312ee2e0404184a7121602bc3b280bd0912112c34e858901a3384c35c984b327e4b94ba98afe817b2e045179717058a276a05cc4530c22384a058c9dd11fe277c49a86150b0e060430140af92162d6400889df13de19940868e8b13ca210c4f0823f008e55ec5c08b4b003e2ddc517884d01622b340578b152b1e046c08e8a5314f640c4c1483e3083502c642689351846044453d888314a61e341fe88bf04062f4c2c48143084102be4bb80471702020c2538b4b003e2ddc1ce85eb015e2df42448eb930c2112c34e958925ca1af2057cb812e2e1bfc7774083808e2d2c00f8b77145e2cec8e180af06da00442b5808302820e7406880b915ce016c38e8145170202f42f480ff16b208fc42e80b113660684308861510ee21340dd89df13ba24d44f78e170b12458c52941bb82623f7444141a18ad6384c4988c5b107a23dc0988fdd0cca180c0638a96828b02bc06880b900b6020c59d80471696007c5bb80fb16fa375c40e8b6f327e4fd48518e3d16b1034657f80af01060e7400f8b770172016cac480d1028a175c097908d173242941c696e91f4d051600f80471696470c59d8b7716b208fc0a2993f1c7a1a245be84730be5051659d8047169602bc041839d0022007c8e185e9103a02c43ff872f2fe5034600f8b7716762b9c38e805b015e020c1ce8047169600442b591c3145e2e0405e85e901a229d45ac80b114f21af41a789b30d3e26744fe40b18ad625cc058897a81a3020c00f8b77008e2cec00880bd302602ba05cc0af0106004459d80471696007c5bb993d16fa1a6c38180b9150a02f47aa80ff16b102e60418b3b008e2d2c00f8b772eae2dbcc9f90a31c7a5ff45ac4083808e2d2c008856b015e007c8e18b3b16ee28bc566805901722bfccea80a901ca162449889371276301c5ef8843327a2df404197f30d361c0c19c833b041e08741a480d1048a35546ae86e308ee))) (q (q (ReplayFast.packedGroup 6 0x2bdc7928afa827315ecc2781391e4a274456289351b6d07c60d08183023e02bcc9e8011302e26b42b58613035b0394a4e927e8307047c05781a1007617a4b83881d004203fc0c18eb9002265dcb548613127a3bb20c1c03b023e5c1c40e80af27b9047e01d81ad103a047c01d81ad103a060c05781a10af617a4b5797892e5a16dc72380110d3615ac30983d9100e17544e8845132e506b60d0803b015e060c0d680ff0bd2006c0ce843d074a2774725853d1fe106b62bd88f9034215ec01d8011027215ac3098241197a173c0f180ac830702bc2bd8af715d2060c47c89ad0ec206b4274801b205a5d3c3c18245282906b60578af7007615ec0c188f90ec2068407f997e830700ec57480af0af620740c185e92d5e5e2457c96ef159e66dc960801a830700ec40e811fa732173c1208010819b20749cc40af830602bc066803b0b9e06b43a180110c26047c366801b2bf23bfca8b820f002a32f41464183807603342e7857b035a3f9c0d08f510e866354c54820b0dde060c8a681f0835b0684066803b0b9e303c07f80af035a0e9c87841ad819a00ec2e78c0f015e06b2066c0af0022184c2b581a10af600ec14e823d047e303c2f482930ca23dec49f89ef197a23fc4ef80cd13310a4e11f803b181e17a42bd81a1015e004414e823d15e22c1c5968ad916a62afc19a8251202a332a11fc0af00220a7411f8292853b00ecc298240847f02bc0d0857b047a08fa149c0110c261b2a11fc0110342194411f8021270508fe0d080110c2608fc149893d0ba90a4e70c8b0e847f0a7457640af8022068411f87290e7602bc1498aed15e22bec14ec93d15f10a4e01d823f0e5202bc3a1873b0022184c0d0971d0526650414e85e9073a0f6407089d11396275c49a8c5b108604c42b58587179a03640739521058a074cae4429d957e2aec49e8ac685270db40a0829c815f08fc39d8011034200ec07f80af0e76184c2b580e113a224d41498db715910a4e07089d71086274449a87430c2615ac00d8db723be2aca057c1a1047e1cec01d80ff0e861ca437e801113fe2bb45678ab515f62be489880af1d8908fe0088613007608fc2e78c8b204a0a4c5678afb0646006cafc95f707ea4f9a149c03b1916173c812819c847f00ecba5836d0022068415582930c2600ecbec881d047e06845768af1127a61ac57c42ab8022184c2b581a1053a2bb45678af1156a01343288c23179e3dcc15580dd058a24c44e58d091c250b163288c5b11ee33d40dd8603110e05d2155c6510ad61f4c48c858715f211cc185429d80220684149c6130ad603844e889cb126a27bc62d81311b6e184c2b58abf1576461c99b8665179a0ff454b423d8e5241fa105c7292a16418c14980b28343004401d85e50342303c2bd820b0c2657e401d857b0342179460781332fb6082c30997a704820a7447c82ab07f600ec2f281a1181e15ec09997a72fb6082c12087410c260a744e888cb126a15ac55b80e504790aae4e58c5b13a2232c40a88130c761e145d58b0f158e0f64c0c429db41257e44e58c5b102a204c31d8bab22610a5e498893518b626c468292ef0262220a120c24115e22ad43768ae88483090455f8ab707f6461a120c61301ca0384bfc89d12f962c1a0d0c03b128e006c14b8205052e00ec2bd82410022179410595f71332272c62d89d11196068400d83370bca2eac0458eb90c7636a47fc4297807615ec12080110bca082cafb8999197a006c7ad89ad1d720fd477f828da2322ba2120c57b00761794105801b04822bdc57d8af10ec23e243288010848315ec01d85e5041657dc00d819d2f4a090421e89dd11da00ec335828d302e2b1475c876107ea2adc92595051a0a2aaca7d428d866e29dc01792bb14250906513802114ee2b2211fcb5515f600844f98ac88417341c0b641e3866a4e420d0d7db2fca6034c0c983682f31794683948b02d905de017802b0b1502ae05584cc828b2bb40728aba81f71d7c84f40d1818206040ba40cd8762006a05ec177110e220a058c9dd197a201c4ef83b32d02476cab5403b80760044320861d09dd00ee2bd8a1b016202f401d80cd15ea04ccac88beb01a200ec05880bd0af6372409940cd807602c405e857b02da208cccd403b817a5ad405e8b6b16ce1d84058857b1d0600ec6c985eb1586033457a97811b71033605e8b6b16ce1d842bd8e83016200ec2e98d930bd6033458583970a2e200c4e88935319a036420f8a4c819b2b0c8078e8d277500ee008856b0af63a0c05e8b6b16ce02c450d80cd201e00ec56e939f1d722c2c3cf8bd6819b02f40a280b0817b02c405e85d30e8e03347ac8add1cca0e5c57a839d17d62b0ca5e87f50af60044741856b01c2274449a88cb0b1650c4220820f04364b146b68b66819b2c2c327857b01621d1c05e80cd15ea03ec7418e6507422b745b48b0b07f62f6446a8cbd2d85033605880bd16160fec50d8347178a0cd469e8beb2f4e67f4a4740bd8af63a0c3e140b181622bd405e8beb0af6509400840bd828215ec0bc85d7017a2c2c7ac8108817b02c457a8a1b07f60cd4bbe8d3d1a6e18cc52f86af16d22d9c05880cd16d62bd450d80bd028205e40a8999116162b741fd8c6282f302c40668af50af62d3c8078f2307b2286c2bd80111d0650948c38dc71d4a037c1ff83fb07fa24fc89c8a970cc9) (ReplayFast.packedGroup 6 0x316c01d8b45168602bc59585e5181e2d1c0998785204a5bfc40940af80762d0c6d589d113de2d1459f80ad181e02dc5a340ad8b9e052459e40a786424c2a01dc011015e0684058803b015a03fc2e780a70ad6184c0a289d113a6272c4eb89351aee268c62d884301a62ccc5b98ac50b0a49fca27844301ba038c091939f18ce2dc437e971524fa04c497794411349048e5b98b330c2615ac0bb8d8b15be56c402692eb1c5a07d45fb882b2616510491c88a30f1a0fec84440d3834202c4057803b0ad6184c069939f1b1605dc335812315762cdc56a876106463dbc79592a90f1a1e2ca0e84530a9e24a4495885910ee0ffc91c41238c263cfa069cbdb32ed02b605380b1015e06842bd80ad072e034c5aa8b51165a1d8438a845100223dfc801861313a225dc49a90f72e16162a069c0af015a0e5c06983ed071604340088665027624fa069c0ad002229b409d89dc816b06cc53640ad814e02d406980ac81f72d441b08ad881a700ec2f480af07461fec37e81a10af600447bf861301a62d445838b2d14260fec3b08451200625d4724886513a21e343c586570fb61a7c34e82971cae213c417858b01ef02fc1bd40d38022184c05886510a3d02b605a80a7034215ec0088f7f0c2641e4056865107f620548af89df022e24d45628c152a3d02d605880210279029e05880af007602d40919997014e588409e80b100762c44394857b0b9e0044020856b2856205431d85bd021a006c1c08ccc814f02bc0d080b502461ca42bd80b101ee5d2497680b3041e00ecccb80a70b9e00442b586130036545c069833d223231a465e80fb2005029e00880b5034202bc09187290af602c407b9749014e4bb2091c0af034215ec05880f70076004409c85e90746008407f8e7716062c3c49e8b06816b004430980b50ca213ba05ac03b034202bc05a99970162008407f80110c262d4c05bc7850f4502d60578397034215ec05880f7007619ac05a872921e24f948c8820f00223dfc09d88ad016e2d546ca8abf25d62b6205bc0af072e1ca4309813b0ca250ac49f88152342199205ac0af072e15ec05a81a1016203dc01d866b2eb602dc9908011041e04340918ae315922cdc5138b79009a04ec43d88ad122627740a79001051649f409880dd062e092c1014123802204ec057857b072e068405880f7016e083c45689dd02461e14762413b815e31a465e8dea8273068405880af0af603dc00886130ad61a9c09c8ae315922cdc513804d179e079446a96f6827315ec0088613015e068405880f7003651a41e495fd13ae1e144219a0081a72c0c55b8ce715a1029e2bd80af03425d2405880f70ad6184ca1583730f063bd413980a72aa6006ca8b84ad14da1d7c97d8b06816302bc01d881d032e00442b586130162303c39d85cf2e8250ac17f8372816302c401d80af103a5c147a481970af604e42e7813b0a620e5c13a8c170706034a09dc03b015e065c2e780110c2620747a4801b199a3dcc4e886511cae46c209cc03b015e065c008881d1a7604ec0588557003206a43fa853f0272059c4bb8cad0306400c65e89cb1cae24d4b828f490342006ca8b963522da15ac5868ab715a22c3c42d8a3517ed060e00886130ad6006c0c189dd197a2664ab598e527dd060ea8b8d052bb2006c057803b032e060c3c882ef05ea4184587418382ce00ec057881d2e0a3d240cb87a5109e20e44cd8793033e272c0c1419f9cae24d4008856b0342006cb1a97eb10b61db434d8bf7117e0cf455b41838022184c2b589992ad64fbc34d8a8682cf067c0084139815e00ec0cb8011103a5c147a481a10272059c0c189df1fba0dcc3c8917a827702c4057803b032e207469d87f500225c147a481a1027604e40b3819f93a205161b58998827704ec3308697038216f209dc0190cbe067a058c0a30f2e028c05380af0076065c40e9705034204ec2e78d3b016218ec80894b70b7902c67f880110c2615ac4ee88ff0c0602c400d413b8146029c01d80af103a5c147a4857b028a06b41cb97df0276034a0d6c1a1007602bc40e9705032e19a417380a300223d2409c8183035a14fc0cf4183807602bc0cb81a1103a3d24b9680110c265c140b389d113be26641b982cf03e21dac0c184512a3e24dc48b84b3097a514c098852700bd06b601d80af032e068440e8f492e5a0044b8287f302ce27444ef8999078206b40f8cfdb2c4906b62b581831ad61a6c5d2961f14d9060e2b58a0b166a1b6459641678022184c2b581a10af625dc49a89ef195a161c2c28467182a1ab4228876d01ba038c45f8b03067e2f4a0a2c0af0076065c0088613103a5c147a481a12e8204e43af87cf062a006ca8b9661199904e6309856b0af6400cc9789d112ee24d44f7858508ce3054225845308a203740718ad5139e2cd2095c1e70256059a08fc65f309902be0d080af030600442b58613028a047c0d68ac4823f051400886130ad604e408f803b103a4fb40c181a103e227444bb89351196020c10d820b28622aea105c21b220d07c60708010828b0044309856b0272047c01d881d27da1e940c180af034219ac4ff8af715da2ad456784510e3a01342c28937126a245c4e890d32006266427c876d278a2a444954139815e06840c1801102722cdc0a28b330ec264ba09cc0110c2615ac0f88183015e068409c86130ad6)) (q (ReplayFast.packedGroup 6 0x5458880b70035005658a803b160a0a3456885e31612280caf287f5074620745748b0b1e1e183cbf689d11396232c62d88f7002a3ffc10d8b0c802b0f646b7801506b21f7419c86030c023a940c0852302450a363a48f0c85172c0c008854d0ec219ac01d8b050c1e0a6c4e989d5134625a4a148edb26762b4455b9159262509ce3f38b82848325344e8896e847b3064508423584ae0fdc1bc4225844a185c3098a0f10ed089650b8b3f03d3189443b41ad937632f499e8b1c806300445b1803115b62cfc3138625142e64fc3af88010ed21d8411281ad10ee2d74b6088a3171a1c1c4dd89c1138a31a44c28843046a07a457982370da2110411e8b09047f293c58e423d846e0e4cb7a80d90b121f647bf86e3125a0914aac41e9971a271442189c1130a26ec6998707145a0d4494e83392ed2096437141ad844a2cfc3138a170c4a1da443b889310921d845ae875f00222d8c0188adb1f721cb49588af3035a1f9451689bb138254746998917172a07a4a18835908e62cbc0278583097106b63b08b5d0ebe1cb49588af300222d8c38f87b1165e07a45848335154a451ca5f8d3307f223b40d641e980222d8c50b994903d22d32112cb3f0c4e285c312876910a222743b08b5d0ebe00445b18031041e08943ba82210672463cb26857f173908d63d58789035f106c0d784228417189c3128d3318d216241aa835301aa07ec1ef90ff10a106862e681a084073cf43ca894a83e3271442189b918b626ec65e8a6b109a21dc4098d791126640a0d9c70f04a21f945dc837e80633ee43908a5d064627044dc89c51346332462d8843005207040f28031083648e4210880110ee38547958893125614742a793d5036500c61918a5d138a210c0f287211382268c0e08cc900523ee401891fb255e385443b88011126108c0d781e103e224ac4b8851b05ee43642a741f1864629744e288430e4207940188e9283cb0f74af540318e4229744e089a303820c8c664802907fe00c20e0c767276d00a6014802d051d00c617d8a5d137632f43c58859109a1da401841b394ba270466489bb197a0c8c39081e103660be486c41b38f521474402885907b621320d6c1e10845068624b87311c0a635409a85be833f2b2c5938b4916c62a2457e419d95822c746f48401067a4dcc6d24183830606745bd418384f2528460d8182833b059c5b48b7d032f183c008418384f20d1cb034167804e007a0a2c73d08d217642af813d09b608d402b413d8bb251e48a7413b8fce271442189b918b626ec65e8c691eca25e4709885914d620047ee88131af2106a09cc9c312d226e462d90668267171c8a741239b56272c47b881507fe3f741ec81bb109e221c508860301a24e2419d8174819b009c1ec803b1eb204cc06681230c76403c2de8bbf021a182478f8f0e8247009c0914133957a2c14bee946c819b009c066900f024702b400d40cd804e1d343fa88231eb2329a057c23522a902b61a383b5087a3d644ee8ff08083176c8128e43184d009e01385db068e02b40208b71015e16dc587801716f21d8478997a1021a18ec5ff917a815f02b40208b71004e176c05797db08c2251c5bc40af8082288c0568027068e004400d95dd087a27745368b53057e20749f696071196295a020c0ad0246010400d801107ea10f419b89dd1fe629b47ed8ad91426086c69b40418266207401380412e0e176c3fa8947015a0d1cca8855d24c616ec00d863b087a40ca020c123015a04cc4a3972d004e176c40e87f90fea0d1c0668011008202bc3049218815f0f641a38dab0baa16e44e88cbd12ee078c6568ad1043602ba020c02702660d1c0088123015a251cb968139066a0fec02086090b7238ac365413987b22c345688a0316062c1ccdf869b2cea50343f6821b0ca23c443b580af1b561864426885901620ffc4ef8d3712ee39bc19d834f105101062ed8347008200ac7204133833a048e05683d9004e176c00b81232fb65e9cc069817066a0fec5fe88130f0a289c5d186c92d51048e01385db002e02b415f853d0036438c21e89dc815b009c05680e38e86282461b40b7887a499a056c027203a0672020cbc501b2166a013c03b141e2d140568027008202dc582963b01a70fec69e40b7807601041a380b70e7655e205bc03b15ae2cfc335974b157a02dc5a38c8b128e2cf47bf82b91656308c89b814908fa1c44026894311f6278c48b972314c902de01d83470f4a55e2020c03b167e1d0c05b80410f0a034c58299952049034e01d8a0f068e0fec77488131efe5cdcbf740b78e860d1c01d881d181e5d5c9f68c8b1c6e3aac59e4027815a00ec5a28b3f07b2283c5a196ab0d3602dcbab8abd004e2c1454183fb0bf251aa013d757157a09e440e869b06da009c2f285cf16562cf47bf82b90e06308c89b847d24663c2471f82f903fe430a05bc03b2d562d0c59f80ad0c2e18645a283d9141e0d1c56b9629128e36243f69675165620dc426886d0162277c46589af0be902c6098927d10b102be34d89d1139625dc4658e5318b60d3c1a883a902622102056c03b168a2cfc1ec8a0f068e36ac4e889cb12ee27bc7298c5b026249f405786a72d5620744a38b2b0e0602b4058802715ae58a46b7834f108102c66d589d71086274472b803b141e2c14bd68a7f1e3e5fe41fd97571f0a6702057cdab1396) (q (ReplayFast.packedGroup 6 0xdf41bd814f157e508c9b889551f7d053e3f389c31a3e26ec699833501ca3e74726814f04fa082a145cb0515d22adc8d28b0081775714b7d803b0175067e5a58f01169102ee77f95f7033e55143f389bb197a033c4cc8af280e30a2c14a872b1ace01c4886945f0bbe546c0e4875f01750a2e3958d670ee611a4c588757052502ee41680f90176545c145429580e21cac6b3875531e50a4e038872b08d21b3c2488293052a1bd2145c609201e5d841399185100501c63958d670ee61caca2f85e100ae0a4c2ef84690d9e359c145823130be1d54081859f00e206641b280d70de60e141d64293aa3611a43958d6709aa62c4295850c85171cac23498b50d9e4f5c3958d670eaa1bca136c72b092e04dc09a845f30ca10fa120c22b0e5a409a0cbc07d0b8a27220adc205159d048e34d8d5d21fa430a088c6170481005658a815b02222c3c091959b103a26ac00a8ab70526065c3048bbf160e09b45688b0d0fda59d45018b09337e185c30c913718463a1a0cbc15b02222c3c091959b103a26ac5818b0d04da2b44382869b002a2adc50196751602545c7b995fd27de3334785878f13a2275c0d88977108637bc5e1415b824604445878b0d04da2b4400a8ab714062c2cb3a87ed00360b84aa44123802a0444149991b16062adc0918b07161e2c540ad8b11203a2c2c0ef8e290021056e088829332362c0c0918b07161e24f4008412382222c3c1368ad102461cec58887852bb24fbca8b832327d1048e149801504da32e41d3829302220054c8d812324ee04345df843b02b6524cc86415b8c120054136829332362adca3c8b0b1e1e077c7fb91a30ce9048e65c85c932a216741af86ce82230a4c0918729032e0a5c08882bf0515048e14b819702220a740918b050b920b14585986902b50b1614b866b05150aae62c88f0853b0a5c588826d15a2005455b8197160601340888ae9074e32e43fd8b050b9e03945858c770ce221fc62c8b0c852f044413680150e5e2c5401d817f20922c120cbc11104da005439a8e65074e065c0bf8b14832f00541368735022239942a883a68223065c00f803b160a3aec0884197962a0a5c3d28196852f09b45888b1502fe11ea088c2971606007c58881110e522c343b08015156e2c1c1368ad10e46013419186d5161266fc769933f10ba308c4ef878d1aee3d7a088c015156e2c1c00f826d15a20c8c5848ed30ca2277c4ee89e113ca35dc4f78cbd18b2210c975866522822c34954811113da1d846264297803e00ec58285db0cd62c4400a826d00ae2b4450184a70662291458383a71d362c344808ed300210a2e58a8197961609b400a8b1100ae2b4455b803b160a0a2c39484d71606065c730428b80762c145858b11161a4f64145426d802a2adc14b811f161609b4cf6829d16224b4458a8ae907b2077c0cb8e88853b2c543d2811f16160a74586828b00762c1408f8d00853b00ec58282970e6e0a74c0f8b02853b00ec58282971fa6005408f8b0b04da2c1ccf6854d15d22adc50181df07b219e4744907712c225b4310862307fe10544218a0084db09b45888b150076329c582426d823e0a5c39b87a5329a0a4a08fc297002a2adc00f803b160a176c75d939f16222ba408f8b0d175e275c4218ec104da67e414b801f00762c142ed939f15d2005455b8ebb1622047c5868baf13ae210c76089cb18b62c1c977819b1106007c14b803b160a3aec58885db273e2ba408f8b0d175e272c62d8b070336007c14b803b160a176c9cf8ae907b2005455b8ebb1622047c5868baf13a2232c9428a0311ba247c4e58c5b25de2c1c4eb884311ee27bc4bb8761053a3ac499486bf18120ce4224806d24722574584429d803e0a5c01d8b050bb64e7c57483d9002a2adc75d8b11023e2c345d789d111964a1450188dd160e085441585731dfe22fa136c01f07b2005455b8b11161a2ebc4e888cb250a272c62d89770ec200ec5828a0316060afc38a8b07135e4bbc10a8415110620ac46e84450d71047e14b801f00762c142ed939f0e6e3aec00a950700b230dc14e84af023e004c16e9479070e659c1369018853b0a5c39b801f00762c142ed939f15d2005455b8c370ebe2eb44eb88431d82272c62d89d11196541c1ec8ebb162209e45838fd525de1054441889b32961a9c2ed850332ce166c19c82bb01b263f214bc293052e2c2c00f85db002e6034bcd802715d10a5e14b819716290a5e1498015162a0a5c2e4829d052e0aac58a82931f0667c4586828b16210aae14985c9162a0054c3c829d819a2ba214bc015156e077c14b8b150cd60a4ccf68b070cea25944b189ef197a3decc3c97ec852f2c543358293002a0a7480785c9019a0a5a14ed9bd160e0a4c2e48015156e077c58a866b1d120f6414bd54b15d1005600a829d15d1005600a8293171e0a5c18c813f0e8e603214bc293171e2c340808297002a1fbc37e85e30e92392c5888b0f0d364ff42ce86090882219458a429d852e00543f782930bc60a743a1874903da392c5868b1102ce2c2c1458b14853b0a5c00a87ef0526178c14e873b21e2059c411429d95a20d1c14b8b0d162a651c588881d08f5005614985e3002a1fea14bc2930bc6336cc3b847b0526178c66d8ae930ee2b443fa801f02ce1cbc24d8729328e2c32149cb05024700ec58a4015874a2b441d18ae9162a) (ReplayFast.packedGroup 6 0x49e477588f3173a0cec5e98181ad6e0a020a3ce090be2162427d844b109a20bc19d90de811f2d941fd801116c602843f389c5108626e45db8c5b137632f42bd866b142e514c4098ccf1a0a02fc1ed808f0b463d9ca11838503e20be4876408f80222d8c050857b16c21f9c4dd8cbd1372316c4e2884307f6514c05f83db1a0a333c3358a170bfa0a5c426887712b2230c32e808f208102fe20e88050836201c9fb822513e10286050819d030227046648147017e1b540ce81ad06460284597801116c61c7c33589b9138a316c42192ef336a4d3440a8d05084206c442c884f11222294af940bf833a02845af8785030227044dc8c5b1022261405f881283032cbc0088e9716c502fe0ce8b5f0f0a06b40088b6301422cbc38f920d07fe0ff43d282790ea22cfc0c08b5d028e2c243358a171346245c9578e150a8615244b8875f10c6240c38b847d2ca21fac3ec87db105611644dd86cd107602fc8e28d33041e2b041aa834915e506b60088b63033a06045ae814716122b6c0d68af31f621cb45af99b518bd0e3e2e294d6847f1e140cd847d106a1b9c35190c2833b2d840c08b5d028e2c240ce8adb1f6a08fa0cec18116ba051c584801116c602845978b3f0e4a06b4579834915821fac4dd89c3197a347c5b2819d07ba0e2640381db031e36321a4c5dd072a48ba0cec01116c6028459787250fca26e462d89c1122e26ec65e8147161206b45798181167e19ac50b819d100e200c1e083db20de2b04026834910a201bc482892f1c623f2a1a4c72509f213f40da419d80222d8c0508b2f0e4a1f944dd8cbd028e2c2459f866b142e067440283c107b63e2c8378dd909f606d4560419d8e4a1f944e288431382332440084ff033a232431483ff234e0c74166895714c2225c0f0418183022c72149c3232196086c771942883030284597801116c61c643358a170fca2714421818105260f245b2429387ea1c643f289b918b634147f98c01138a210c4dd88e11a4e107420d81b113e20bbc42c8da5123e251444888c103c20a4c1a4884d235e4fdc15e94a90d750d2617787190fca270448b89bb197a01b422783252dce1ebc3d58ffb0c56140423a84e685271c643f289b918b634144e0891719920c8c149891c8303051c584818115e62cfc1fa80a1078e10740e981db158217741ca814b00b63a9a11fcaf3035b060458e4147828e2d920cec9bb138a067465e884327ee20120a3c01116c60fec0508b2f167e19ac50b8b1d028e060419e83c915e606b43f289bb033a32f447082c2835b00445b186fd0e320d245ae8adb31fe4ac20cec9bb281e32f4b1588c8828f00445b180a1165e2cfc3358b1d03020f246668af31982272c38c8349033a2d7481d8ada814302840a381ad034b06945ae41ad8142051c5b08b3f035a1dec09e8b3e835b04f42348b5f0da217640088b63041e08e45799201171a2d9406c89bb07b2377a057c745015d051e59f81472aaa2d720a3cb6500222d8c0508b5f0cd6285c38087e5137632f40a3880519821db43b588c9336a503a0a3c6f916c9028605081472d96051c59f8b650e62157c050807116ba2b6c3ca8d751f6e06b43af92650fa106b60088b63035a4a020a3cb3f00222d8c5b080711e722d745b287e5137632f4b738b1c81432cfc0388b5d161202843988388814300445b18b09167e01c45ae83571e2e2d3436a866b142e028456d834916ca08fc9408b61137627044dc89c50abe32f46648c5b176e210c6c38f67102600cca078d050f060e3c3af876b0fa220dc48e8315112a441490d842103c2051c5f6438f80222d8c56d8b0916ca4a046898a1706122bcc4dd8cbd0066361c6938b3f069219acbb088051f160f0427d961d1cf10e265b0823f16c902865b28b0906ae3c5c5a68a171b0e0bfc4dc8d1318b62edc184881315e61e0c0a58ac126fe505c1bf87dd048a634c05040f581ea02741d7438580222d8c5a68a173256514c105438384361f5a1c0c45d20990dce41c921686d71f3c34287d086af00445b1863b06ad0d861ec8d3d066a55921afc575124d043e8ce9373021e1fc21adc33526690a4e026847d132e1e443528812827700445b18a170276084c1498bf30d3a2f821a4c01116c61c94387871b165e2d7c0388b5c865f1dac43b419d963a2edc62d819d067a4cd2190c18b11910c66663904c8627492c42c8a9a86171a6c1d48d7281fb178407e96a4847f00445b18713142e08fa174cdf1109d0a163a2945e83030bfc4dd80cf16c902f61e1833711de23b446588e106a60edc8d482f5036e03040c080bc83570f0c19b89df13ba27944658d1311c2210c6e083530fca0edc8d4841d275e106c142818705d206ac0608d0e85ff00443f38b6285c3230419242c580222d8c38d870115b65b2c5af427d942e0b3441b886d10ee24ac42683e900222d8c35b86b30d5e15ec5b087e71382245c4dd8c69043e23cc2c282930b12249c30e8e83018604ec13e8829169a00dc597932f16be0b1424085fc858b27044c289b910ae357c29184e4827700445b189cd059a285c426813b00222d8c50b89cd059a1adc6f1429d8d4620ba14bc01116c6320c3128ccd16390a5631288a10fce13f470742938d6e447a13ec5892b6603a2105c7e7137233d4a118e86829f0cd43f389b9176e316c99a89bb1a6632f44938c9511ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x457c7b9810d0c12334418c99a88083105c02085db003603ec52287fb07ea069440988150f0618ec29e901117fe132c247970f26da51e4317822d056a4f84a5941a5803e010407d8a4500360cc45718b7316f259d43f6869b144e65041e483f50bb61fec37e841713be27744f28e53197a2384421933d2dca10740d284ff0c12075402e8381178622f40f9878f05661b841dd848114b50cc61e483f513b213241918b7108365c54afa40fb8036007c19883c901f50cc600d8417072e005419e9517271a0e8c02085db003e65045138ae316e60f240ae8331223644645bc841d283232f41f181d5267a5b943c7841989fe2f0a0aec01b003e0f2451380152a2e2d540ae88d51cae32f447088ef13be4cf4b728a39083a3d9453684ff031609f207dc417072e545c00a83a30082006c00f841f083203ea20fc01b082e0e5c00a833d271a010400f83312236253c4ec441988322acc56f8de921b65b9a20cc4c9129e5d0c562441780824f72135cacf15ee08361fa84c8840b007c01389ac8083176c00f8e9b00e2009c0208682820b105c2e7801b057e03fc102983d29ae01fc9c0800730be5c4c00a872924ee0cf45df90ad0fde163a003c5cf307a535c11c8cd7072e319487886c52326041400382b5041a1a441358008840b006c00f82052bee2b3c57699d715f63f7c026832307ea106c47788eb1aee316c7168c01048a1e0c77a9130882f006c00f85cf1d76322ca45901d103a14cc01386fd196e0fe400a906b222634ec008855d24c62ad457c96ef15ee57dc56789ff15da16ecb3a83f50c7620547b98f1113ca185c421923d17850fe640e8cb729163aec00d801f0b9e0db419e84012232055465e860907f1104600d836d082204fc1da441180360cf42e48401223232f41b68bbf0c12007c1fccccd003509de2e48cb721624c541d081550e8609dcca841558b92166c9b68155177d0fde57a80cf11a90f8ec1a801e81f303e496c41fb8ce619d42a698ea82432bbcbf18ef701863f840759467024107be00a8ccf13ca210c4ef8e5711960fec0fd8af5208e612419a8e7f03de0e94122820f08361cdc73e41fb84f2004433b80151efe333c4ef89ef1cae16b408d811d0fc200044f288431196182c57783351cfe60a486283e303f60bac23f43e38daa00441f190a113ba59121f1d00f1efe00540f7964513be24d443e8e5713de41ccaab8ef9266616b489b880c8767277c4f189ef12d24fc498e43b19f4220141ec8af4870b2bd45b3940d15b90bf617e801e86bf00ec40e8c111a76009c57743579efe56fa183c02b005a0d6217fc01b164d0b4e10d932711ea0d440c68c50858b0e3495b9320857b262419d835e852f13f454740cb819622d2092c3d71baa4a1409242819e2a46fc42640f794ce440cb59401180222c72061c0c301ed00460088b6484fb0fd44f88417110e21dc15e9198847f09bc5268cc301e50236682833d011a002c45a403187ea31fc3378ff280230fd40088b6300622d6c112c3c9259633e2104cc731d3907c6390828e83631f643588280835b1d8c3b281dd1e6a31441df81fd1051067619d882e82b31f944e28843137634cc03483d721be039c34387dd06720cec1408e4d08a2110c0c58829084622641918220817f114452495bd05023b9c06f84f70c5902864278345105d023e4dc8c5b1382261411f403180622d92030d5b301ce1adc61e40318df200445b187e7137632f44038061014215ec018880480c301844e88d1305fd01865b0808f161201845ae813b16be1dcc5b28011014215ec3358b63142e514c05f8c3915e60f646d58bad0c4a378c166819d0e1a2cbc0ac940b0d0d06765d682c907b21f944dd89c113722714699898518b6210c64a9421035e0ea416940bf80222d8c5b0806116ba04ec5af8adb0e1e1f944e288431372316c5b280a128a615ec58e99b5079202fa09dc7730f2a4c94860830704124342030cb6116ca00440478b0916c602843358a170fce26ec4e089b918d232f4664898518b6514c03085a30ad202140198f1912f23d94535819d070a20544098b5f05f235e40f882c52d962b6c86c813a833b3d946b9413b80222d8c56d871b16ca02843f389bb18d201842b480850b4632f4a2989b9107a316c4e08cc91a4e06743358a170daa1e040198979070a3f74176813b03e101860088b6316c2023c5848b6501421f9c4e089170cd6285c5a68297035a2b040308b5f03422cbc228871903621f6414080dd2d96237403b8ada836300445b1808f16122d845a6806116be06845978b6501420a5c3f389bb197a514c693819d281236d413e96cb04262b6a030cb4d035a2d940508297011e2c240088b630fce26ec65e94531a4e0674579857b06ae1a6c0d8847300c22cbca048db5041e09f41098adb0b860e4ca0140618d3600445b18701169a06b45608b6501420a5c5b087e7137632f4a2989c31a3e26e462d89c1130a285c25380331e320ea4a10806083631a6c0088b630e022d340d68ac116ca028414b8b610fce26ec65e94531386347c4dc8c5b138226140ce8a1718aa43f40d880331e320ea4030ca6b10b217f440a80612c9506c60088b630fce26ec69394091b6a07d413e41ad811e2c241ab92b4833b2d941ec8b610022023c5848b630142285c3f38f01139a26ec31386250eda349c699884d058a) (ReplayFast.packedGroup 6 0x3dcc04f876b0eda277c4ee88c913de23840c298ab1b5d036e06d839b016e001cb5a88231f0d036e05b8007169e011c0a098e704fe395c4ef9546816f001c5a780470282006c00f900f1fe6277c4ee8e57019e09fc57a8f571b4102b647789df269a10846828131037d021e0d291de808f001c561801f00762d04043804716d218fc23d4087800e2b0c00f803b1682178c9894047800e2b0c00f803b1682178c36a801b008e2354b2b839d20ca02ac57a808700b6071480780ac810f1bf40038ac30e8e41a4ca08087070902ae83285e3000e35c40809a0700b62a64a4384ce808f001c561803b1682178c00d8cbd019e2bd41d18d71171e1fec02d8b670e8e5b9cca04027819e007a00bc05b000e006c00f803b002e1cec0138b69168a2b845118cb92bba011c00a8155067a182488d8ba71d3a2be47648ac6808f00ec5a285c9000e006c0a88c6515f254fc06788ec804f007c01380170e76006c65c8007008e0ed2013c03b0b46001c00d8b4115ae2cac7dc8711199a27444ea89d710fa395c48a8969108657ec00a8109157a01342a081d707e1005e00f803b00b6001c00d801716822b5c5a28b2b16863ee466689d110fa232c72b8a3d2bf62bbc00a93f5072e0b1455e810d2155005e00f805b000e005c764802716d22b1c0ef801b23365d74477860910fa420a013c05b000e005c764801b003e02ac65c802701b623b44ee8011016e49f40718a1b15ba2b0c7f9967507920fd4098863b178652ec27692630541038e700801a81b7006c1fa8cbd00b6001c76485c92e5a006c00f81cf002204dc05b8d2b00361a6c970876b197a5a1c6938c4b002223840038add2d861fb41e4805d0c12186445e936d109a110482e86bd0a2a45a442c8171077502de5b38ac52f925522013c007004d02ae00b8007008f0e5c013c4110029005e23d8007803e00ec00d800707ea0f2401380b715de005c0bf80ab273e2d1c5a185cf008d005e00f803b168a004400b85cf0bca2cf40098b2a802f007c01d80172f365aaa05bc027003e00ec0038a0f02ce02dc55e85e9323102de00f801b087a23b446a873707920fd40a0841b083a0c5405b811f1d7267a470640b7a33a050c5e240278036007c01d800715ae009c5778167087a23b48ef8b47016e5abc55e40b7803e00ec003801b15ae009c577843d11da477c5a3894716560fd41e4841b062e10744ee893f066e059c5078ec118262cf46828d37111a213c10880db02864a244174027800e007c01d8ad700360f241fa8a0f068e009c0bc8b2b016e2af402680e3168e132419193d10e46339c20d88ef11da23c46bb8cbd134638b466681c103ea088c44f80110c322152071c007003e00ec56b802702f202dc55e85cf00360f241fa8a0f02fe303c1af8b451686005400896e1185e0944b3a8e570f1e5d3c47789df0ed604c45e140b781fe2074b82404785721d84c114027803e00ec0038ad700360f241fa8027002a011c55e80b702fe2d1c0b684c906462cac5a1841b0e520aaa05bc007003e00ec56b8027002a011c1cb8b3d00360fd41628011021a457a023c01f00762cf400d83c907ea5c1c40e8b4709920c8c5a1841b332e23ac5a28f790021009e003801f0076006c1e483f5004e5c1440e8b47099240dc5a199971689009e19e836d167a0f241fa8a0f2ec62af446a8e57197a238447789df267a33341618d051eca1062003c01b003e176c0038ebb203a207429987f50ff226ac37e802721160e8c00a951707f2010446a8e571a4e32f447789df1fe234140088fdb22f6194432b96870d362b645098b2d157e37bc1e48bc28083006c00a833d23fe467487391b0804f006c00f80071d76009c1fa8af9103a26ac5768533020a0044578801388fa027a003c5db0036007c0038041016e011c812874328e20054a8b8eff01f6446c8038315050a016407184af186e004c16e82a928f22642071c00701c6011e0038041016e0814c9e99eb0e6e0054a8b8eff01f60afc24b8d4b0f06011a07dc01f2bee006c5098af1157e391421e8a8b02863b1a05bc5db273e61e4bcd82bf2d51010600d801f0bb6001c020979b273e61e400883f514da277465e89df13de65dc04f81492a625b9c5b84041800e007c00d80b7040a64f4cf58040816f001c2ed801f00364094a388041802a545c77f801114da277c4ee8e57087a2f7455a40078036001c02095e3016e056a020c00700360fd407d80410bb6057405b81c3002a31943949531013e00420e1c375003505765c785a300360fd42ed8ab302ba319400a811722be00420aec7291af502de00d801f07920fd4191801127d229b2012ca6d0021001e00380fb0bb6006c00f95e3016e2b645678025087a078c00a40258bb62b64567816719ae1ca4c54907b1aca00943d086f2816f006c00f8041016e041457840078036007c1e483f501f601042ed815d000e319456c8b550e520c8c5a9841b034b1e14afa415d808205740828b5482bb01040ae810515b105762ed801b002a60f419e80fb003e0f249809037223653945a9400781fe176cc1e94d700fe4e0400340fb81f6010415f801b003e0fd41e4801102ba2b642648b5082bb0f241fa865114da3e244f287611086617207dc041057e176c0108b5502ba578c1cb8c650e9e145c526809d0386198c138801100360fd42ed801f0ca2)) (q (ReplayFast.packedGroup 6 0x2a54bd3902a819b2d140088047000e64fc252400180e6001c00d80db00223dfc0828337008e1f84807811f1fe6033430589df13c60ecc45f896900021a6c422931c81b7041403980470036042408f804700e6042459e86470082036a08fcb3d157a0f0c055410580e6005c0848aee81570fd483b4073810e010400380ab010e64f403940cd8036011c5a98ac72bba5d1a055c82330ed010600d8017000e0ed400f803b0036005c023804115de0fd48c4801080830104c9e804133d6007c65380aa8083007c00b80470082021c1468073002a3bfc05585c92236033475140ab802e011c003801b201e1f5407f8ff080e7001c00b801f2bee006c0238f592972172480780ab13fe2be455a8aed15e25a441fa81df193e11f44ee89e31c521f742ba8073197a23844b4811524520b0c1dc909d1e5102ae082801a810f001c00b847a8083007c0238007003664fc6ab8010802f006c00b80110156011c003801f327e00ec55e83c903be19047444017802e61e405580870082545c003801f0036005419e80470022190485a8ff11e866092020c017000e0e5ccfa4017827e010405580870b9232dc69d83a1002e05b400840418156021c00388230082047c07d8016823f006c00f83c9000e403c08f89dd197a011c0a1cc4f002104fe00d80ab008e0044700801f008e0044043801b000e403c85a89e51086278c4b489df13de183c98e85a923362aea020c087000e0e841cb80172a2e403cc02804081df07747d140ab808e001c00d80ab171e004432080ee8157011c05580110c8204fc7f889df13de011c04380110c825e9c1d18007003e542401d85d70bc60d5a09fc04700221904003801b02d203be0a1801e8157001c077813f201e001c00d801f0156050ec9f8f72827f03bc00d80070746007c8078ff113ba32f40a18f97027e64fc6664143810e001c41194c081df001c1d180871ce605744114087816e011c003801b003e00ec0778167167a403c043814307922afc5aa8e0312c625b465e88432dce421c5a88fd315b1059e0a181670e6e001c17e81670e52050c00f80470022183c320851e82cf5fa40a1816682db007c023860f002a001c00d95b5304a515c6664167803e00ec02380070036208c3fa90b11b622e5a077d86101de050c2a840ef803e00ec05b8007167a410c0a1882281b70084003801b003e208c01d907d28222d0a05bc011008e191c00d801f0c1e3dca043c59109e9011e003801b008e050405b8add010e03bc5b58167169e05b41cb801501b609fa0b6c007016e11ea0b3c0b702ce001c57a8add01de2dac00d91df004f009c4764167810e0e5c00a801f00360cf400380b715ba03bc5b583230076401c88d8b4081df021c0238007016e2b7450d801b003e00ec1e48b4101de0fd40b38b69002e0ed41cb80153236523c19e89f522362d9c72d831d083a5d3c3c781d50ed62f0a0b3c01b000e02dc00f803b168203bc1fa8087008e2b740a0872f02865a5c57a83a7019e27740b388190c76366ca5d8ed717fd059e397801f00360f243c183e502ce232c51e835318122d9c06c820f264a600c5fd826f1ee9059e397801b07ea007c01d8b410792238c4e883b7175a36ac158875f0c1214149b6414382fe007a077c007201e03bc4ef811f9fe6006a077c007169e007c00d8087008e02dc56e81411196395c13f839715ea28f46048fff16cd021e05b80470282001c00d8143010e2d3c0778b6b003e0ed401d900f02fe2d0408f90b481df001c043801b07ea03bc0add00f102903be05b80ef000e4c6456e801b06462d9c0438b4f07ea011c0a089df13ca35dc4658e57108628f413f841b15ea0f0454c8dfd041e0a241228c170cc6115cad540ef800e03bc5b48087169e050c00d801f0076403c5a0811f9fe667d44ef8941166103be00380b7003603bc0ad8b6a81df50ec00384b4810f001c077808723da047a043c007016e2b7402380ef1fd22cc4026801b16d205748028b6b14aa021c60082e315ea277c1078d77193227ac26940ef8036001c1fa8047016e2b7450d8b6701de2da438287ed02ba2dac52a83231802277c4f089e51ca6268c42189c730661efc210934d18a214640ea885882bb001c935801681df001c5b3801b07ea02dc56e80ef2d2e2bd41e1821b297e0c8c5b5872f003e32e401d8b4081df001c08f800701de208c65b4143800e050c5b487d9008e02dc56e8a1b003605745b583230e160fd452a8c0113be27844f28e531346210c37086e330661efc20d8421049e146427c8c9303aa220a0aec007003e00ec5a08143016e67d400b8b4f0ae200420a1c0b7000e006c0a1815b81de0ed20a1c007016e2b745b5801b02861ca45b3801f02ab0f241064143800e4c3206dce5711de253c00f40b7800e02dc06d80fb023f2d04084c03b003d03ee003863c81b7007c003839b016e00ec5a08ca7000e006c1d08af5019e23b446a839b002a03ec5b3804716d61d846e180db1b9903ee05b800700361d0c00f803b168217248128c67002a639cb4b8af501c7033c88c40db8286379a05bc0470282001c00d80b701b6007c01d900f168203ec0f680e300b20ccc57a81059fe603fe06789dc81f7007c05b8007169e006c1cd83a107ee257a071c00716ce007c01d8b41201e006c1e48b4f016e2da450d81ed166211f41fa98231fe6) (ReplayFast.packedGroup 6 0x35a2211c7a501e1010e3ed8042883f13ec27b40b98ae202e2014c0291519003e00784868007000c6244419980e5b52101c7730405054e2038152882f15ac5e74411a51a1eb21fcc02f18790fde309852082b3183c6ab406380c605621f8c6531b890fbe9c0856687c7625c0af43bbadd604121d9ca5f01a50ebe2ec8d14875b1cfcc7043ab8e4a43621d3c7011ab10e96015899c836b1c940da43a3893e13421d0c8311b790e760178448873700bc5e9421f805a087a1cbc00909310e460168774870b171c94943778bc219221bac72d0eb50d7e2ec8f9086af1d2cc6243338dfa3bc2198cc8702f10ca61668d44862f1decc864305b1c605fa17ed89102bd0bae677817885c74dac0af42dd995e05e216bcb87027d0b165c48120857f10e4a93412b80aa179c095826900aa0afa156c0550e720ab215fc73919660ab41948df285731c34696847d137220f491891670f1e1e4448d42ad84d2321415693cf1ee10aae3a5874513590a8e95a800904ca04bc1cc838c85431c1c371428d97023a540af4027ad8a009a07ac3030721000600080f484e70004139419f8002067a144c00131290a1e000952e84ff00041514277800217da138c001102d09ae00082868137000404d424f800257fa116c0013125088e00098e88443000489f421180025b7a106c00121c90816000962683eb0004b1f41f3800255420f7c0012ad907b600095b883c7000473c41d78002550a0e7c0011c2107160008fe2838700041d641c180020eba0d6c001103d06960008ae482ff00045b64179800228aa0b6c001075505a60008b1282cf00045bf4163800220820afc001170505760008b3882a300045ab413f80022d22090c00115f9047e0008aca823700043a8410980022dea082c00116e903ee000875281e300045c240e380022db45c180e301db190400840e380022d2430e8f7305fd036e7e08fdd10b103362b4861d100e3a244e889cb03be076449a89ef18b633d42c385ad22c6333c7ee8a9681772bfc3078af4816f138c30240ab813a4134679859c814b00045c18b2916ee415c573408780022db45c18b2729622b2a039d33d1f422c7a023c7191779010e34e869f154d01063a598c280770004c96402781e2035a010d4df2a31007e0008b8316b254dc02185aa803b1784a2f401b95d62ca478082fe802f000440f80a4802b482c3ae40018036011c00089df000f38040084001803a001c807801d0082007c5aa8001002a008400b8eff1cae4ccc122801b233a043401383c311963cc410a821d041e0fbc1a980c301b20c1c48a8047010e001c7f7995713ca2ff41d2884321d23bdc6e1841b05d62f8c45d81d3062a5e9c438815f054e2cb4224804b0dfa12f200fc021004e000400a801b0786232c798821507de395c00b8eff06a6030c9998307008e021c13c801d0c8e02ac67489dd13ca210c77b803b003e15ec41985730d3a40a201dc001002a008400d83ef008e01041e18ce913ca210c6e181d311960c1c0138f31043a395c9d480171dfe4ccc17580ab32823bdc45d8647233a04341a980d9010e007400383a502c6178c0f78f9a804f009c0008015008e0104010801b07860fbc0438279003a005c77f800716a22dcca968a1f1ce233a416b8e5d158a277c4ee89e5023a046c4f788e110860edc17581fd2f4e2ccc23f87850861009e0008015003600ec7f7802713bd00ee00e8007201d009e00080150042005c77f8e572666091446580b700360f0c1f78087003a001c7f7995713ca009c421930e803f33a44f2884307860bac4ef89ef05ae046c08e83ef023e15a400f40278e86006c1d282a7041e3cc2010c001002a005c00e8af1000e0c140438eff008e008457b96910faa39744ef94712f4e09144f78aef32d247aca7c8af88043000400a8017003a2bc4003830500822bec4ff801b07de021c77f80470faa5a4472e82d72f4e277c4ee89e113c6046c57689ef11c2268c4b4854d2bde397c38a9141238e19e457c99eb15de182c2da90b9035a2a7a00fca9308fd007600f8001002a006ca8b801d0b46005c77f8047007657dc5778a0f019e223446a88ed13ba4dec090401d803a0004020800700421b54043882304ed008601380210d4e168c008801f0036000400a83c307de005c77f8041008e033c307987b1e16235447697f91ade55bcca081d9260248e40fb82f104420ddc44c886f17c5009e010801715f217246188041000e208a010c041002e001c0108af9004e1cdcca64027802e2bdc0208afb159e007c000801500360fbc00b95f709910086000801500360fbc2e480171dfe038c00f401d802e001c00d83b5003a0104003874d329900760009517000e005c00d83b52fca02ea000c1090002010400b8047000e006c03980cd00422bbc5a28337078629d4c9e99f9157a504c56b8b2b2c7a23bc4788d77119624544d1801d1a85008606680730002010400380db2bba009c8328151073a008407d874e804f005c57c80070036009ca9f40db800e00042e48041002e011c00d993d14ea007c41195f7186209ac06788ed186903360398041002e2de4c9e95e280e7021c1cd8001002e01040238007003603ec5a38aef0f0a004482a8abd02a2175c0768b42804300040039065038a131c6c140018082005c003807301b63dfc000802102122cf480b80cd1656))) (q (q (ReplayFast.packedGroup 6 0x2bdc5778af1006625e4a118a6b29120042176cacd2b12568407283f8810744ec2838a410fc6270c68f9557137220f462d89c1199226ec65e8c690b52020c2d2808526b2086c4268e3919ea0bb442c45b58b5a16cea28833906760e6a2d6c0e526cd16a692d821b1975169e21487e28b3f213c508886284eb0c3413a87b486e315a462d8fc306e116468a38ab687571ce484b42f785ee0eaa286c50d0b11153e55a8acf1fea2bb2286cd4101be294a26ecaef0ad22bc2243c56b1f9d06063f389bb18d2153c693847d09522e7419d839b03010a76850829d124d11f63ed87e7137634cc634850d267212a434e8355874a0d540d8c6ab036110fe10e83d51cfd02de1c997f4800b15ac63485850896161c60f850d11fe249c19e80051112248406880b68853182c320856b137626e44e1813918d223fc62d8a3f12d210fc2c286011fba49f4214903c88cf1a6c38087e71372316c4e089851376349c1d48eeb08ce213c46d819d043a3352233c69b0e021f9c4dc8c5b137651947758b9d11fa220a007c00f04265022002c7dd1e82001221fc61b131906660bf813f0c1615ac0ef8467090e11f40cc80d912c6110411184dd11fe10fc398849722f238140b58a5889cf04840bf83f5076a4454273435d9a6631a473180e51b7503267e0892706ba032433c81df152d160eb5e861e8a97186c2a593448acf1e2c06d402f805e00ac01693fb13fd0cc619889fe8acb338c50945638e26349c6998bb518d24bbc7e093431dd6220c46d88fd0c3d158666a88408abb0cdc1e188e51b8115660729285178e1a1a2abd4f110ed15465a98ac706af0d5c21d454f8ad61854bb9454396862c6459e8ad70e3601e211ecc5b176e1504aec8d05026250849ca8379109e095436f86dd0db608f420c454198b62edc0989335123914f69618af68a771cac3ac453580aa3f42299d62116222b8ca948b788a5f04c493e92ef2185147e28f852f0f420022298c4970df514be28f94f51a2d147e24b91bd0a3d144e286877088431084a03841c88871ce4c91422f888608ba15ec69b143a363c2b492ef0336216442782bd1302267cb28819d111e24c446390df0a250af6441891f109e1a6c2b48d270952249c15e819d08964d8c430452d843626ec4e084a919920974cbd452b89fa13fc709452783fe0962277cb93137634cc693885905a6430c6fb84ef2799148624b91290a3f00245d544758ec61d9460584750fba36b20a3c7130fc626ec6938d33176a26e462d8c690ad21e343c58eeb1eca11bc4278859028e039c06f841085d3316c5db8d0525de04c417490c48a3b349c63489272d16301228ac4510ad2145228bca7b18a21ee228ac4152b662164289cc51153908be11787be8a1f18540c38e4c8a1b15ac863411d8cb604747df450984d21bea07dc379124e3374cc3827901f5141646e846e80c30184316450387ea0f0c19b8351297e231c18a8c5b26821f42280cc7f0971067619c819c89ef05245a744e182e25dd2240c48109c2217a27ac21524b913be1eb8c5089d311cc0914057983a3c5c24b9111026e381c6df8667026a015c7f2442fa65e2be2006c00d085e28da273ce8f023d136626c8c7f1fe113663208a1b2d2e2d9c58f8af5043e135c1e187e5137626e44e288e118b6210c1dc9699083a05cc2ff89f111ba40a226bcb670e322cc226acccf1615134e1cc93bc899f2bc43289690855b0e6415644cdb41266ca265c169023e0bfcbbd8150843f0fd458f41f983f2087a264c9bb1372270c4e288e118b6347c42195570836107440a88131a0a4f54177886303be077413e8ab8898f2afccd58ab8897729b45aa44b99b1e20443208b4e896f32945368b4e86330c6404042a584520a92181c3f522bd0a9613093bd071a0a940e58303081d0a162e38284896b1cac24b92fc880f50e42dd42a7854a0a9c3a5805884af101c3c88257155d12be384817102de05cc43b88510f123e4c41786a108ee1b82256c5d10959128e2e8800909463d72237c78d08dd06de0db88831b4a05cc2ff88dd117d12b600499168957316c4bc8f67110504a675981290b7912963b3887689471744c6a42678ae2363c7ee8e39278644e413344a18e161c1c0d2401d8e8a007224fc15f16fa34c45c04483890620a224dd2b5027a17149698cd7229216ec99584a30aae1a4224cc0190f3a46f221fc49d087d122626c853b27f10306060858a80030004b0944879c4205fa0ccc60123c219d2013d3a508c6172c9d293fd0a1e18dcabb81990462009a1b2c36506d208dc0e144859b0657a4853447f82be1874127447d9c4a161223dc63b04ed11d607290df1cc627e442686b711e61622233c56b0c162fa4710423f872a4b8c18687b5025e3d4c11f44659422214206ec0dd0735118656481df16d50ddec768ae30e4a2cda0eccb5902be2f245a541458a6a13aa077c54d116203bccf981d910b231446fc413d827a0ddc6bf8edc827b051409e877f1f4911762ec828481df153433c860d01dd11662b592db1331113e3988bd488931f8c4dd8c690a364d2c491886288871ee427c87be887b1c64c60430d8f6a0c34971443b80124ad2021c7d90085107e033841e8173194405c400f8e0a003a001c3390005080e393820281ab1f6c06a43f18ad649fa031c71f00c507560ea83f08873052c07e44318cbe) (ReplayFast.packedGroup 6 0x32f41ae8cd30b4a16ca022c7e31376349c64d87e3137632f42d28c6914823bac02587d90fb61a6c042932d008a2b1a025c7e3137632f42d28d271482598c42688f3173a0cec1cd969b24b900e65178acd2af62df45ac87010d3637d42d689bb138226e4634898518b620f4ad09677285e112c0ce9421109d003e01b87a515fe27fc29e800f0fc626ec01c8141010500e657c8aed0a7a5bbc3f189c1130a191457b940915fe2bb43f189b918b627044c29595138a210c4dd8cbd08a22fc43b582cd13fe1e9401c827914d6514c43b8d7311864f542104039956a2bfc57687e3137631a44ff8acf04262fdc008400f95ee00dc29e8af900722bfc4ff800f15d21f9412b89bb137232f49bb8c5b176e012c4cc9003059e514c058884c80972ba42d1866b3412369477f937a801f2be429e96ef15ee27fc57f800f00220a8c30987e51efa26ec4e089b90eda32f44c28c5b075204c4a298d72801f146455a836d0b9a157c57c853d2dde2bdc57f800f04f20aac5ce87e3138226144dc8c5b075256544e18d1f13764ddc693945101ba110426d84d1009611cc6ae99ad2186592c095d1811d21037692e9499059a07e2007cab52dde2bfc29e8b9d0fc627044c28af91372316c1d489c31a3e2bdc4dd93771a4e168c4ff8acf28a228d44268d7312124f54007812b01ba05341cd412b852a3b9201ccaff13fe2bc426e87e3226e26ec4e089b918d232f44c28c5b107a4d1c71c8d730eda0e9c1658804806f00e409f8121020a00dc095910f0446122c0b4833509560d3c0d244aba21e0574090810502be12ac28cc56b002112ae38e84ab043627f4295869f0d3a1462295d253216d122e0ae815f02f23a3c0d280110e3a184c6ce412b807204fc0a88569024204140af81790256122c0b48335040a223452b8a831a6e24d4737869d043a02141d24519874a1dac63880848957086c3b683df18c1122eb6581a502ba1c740af81791b3a0a563098010825700e40a8813f020a057c05cc0110256184c05c403980722d2c14a8aee881b0c2458240a98e36086c94089bb1a4e32f46998eeb0b4a239c9bc8ceb109a0e6c2064039815200dc01c910f069e141c3f489bb049a033c59080a9006e00e4887834f0a0e1fa44dd824d019e34cc693910f069e2c5c76a95f7329d09366998c691a4e2ddc59d91c31dd609321a7c7950e664bfc77d84a2849b2b9cac4855521963014883834f253a13fc16783a484171f9c4dc883d18b638e4105403980720934054441f87e20fe61848b0687e3508c4bc8a6e849b5bb40084039815200dc0a08b5916ee55ec1f88b15066a00e459d91c30e32540466f89bb1382349c6348d330952249c48b85890d3a039c06f841f074a087494e82cf0d8100e605483f1162a2ddc01b8141094e093401c847d0021093619a8b77145e0b8c57395890fd226ec4dc8d33124e33ac52988dd108e0144615824d09550fc65bb8a2f0f4a5b2c1718ae72b121fa44dd89b91a4e31a4699883d02562cec4fe8c0521ee039c93c852b059e2a3a095c795002239b47fe40a995fe27fc01b81410f4a1f9c4dd80839b8e0042021c7e70662371c4dd4039b1ea2c541cc812a806f00e401b817902be048409f811f01ca010c5e2816880874cbc0ae8121020a057cb6581a505fe02a419b83cf0fb2394201bc043006e020c5078b4b160a086617687e6810700dc021808316ee2b14c1f9392810700e499780370086020c10c89f7156e2aeca8082ed9a260c2210cc0e50fce26ec63488cf0021020e9978acd16760394a8089bb18d20fc40084037808600e433587a515fe2bdc5778ae90fce26ec4e089b91a4e31a448b8bb70f2a4cbc57687192d1a00dc3998c3f048a3d34575403795da114438c8ab513fe168c36a8acf0a9e06d401b84730a3224a449586fb1212091424594d10ada0864ad98876808700e4021808316960a563f381b19376053e0678b1881070684b6585070fd226ec041811d9642033c5bb40839a4e020c0678ed515a62ae458b8cbb0151020e5668b3b0c6a2b9a022c0831099010e01c81a10b461b5433587a515fe2bdc5778ab515da1c6422887e3137627046938c69122e5a34b658795159e153c0da803708e6146449486fb237a381c48495870916109409a4039808a00e40af8121027e047c0a88bd102d100e602280390086283c55e8b4b167a2e8c5824043807201140218a1f029e2dda021c039008a0bb419887e7137626e465e8d33176e20f447385a50086039408e83351f3a39140d89354823b1f9c4dd8cbd11ce34cc63496a10529010e55f8ab72846047402198f485db2d6458a8acd022e563c6f087e68073011455a8af109ba2ba408b93710fce11cc4dc8bb709be682401c824506fd053e5628b51161a15a408b814e81071f9c4dd8d3318d203944fc88f30b1203542da4045808a05e40af8121027e047c53b82fe808b1f9c4dd89c31a26349c65e8d331a3e555cb6581c107f2020c5a18abd16962b5cb1483d900662eb4022871b265217b41a8876b16560ce4428834f105d020e04183f8852b0f642ac40838fce26ec65e8c691a665b2c17688e70382270c68f95571a261e94022808315be2b145a88bad28620a5410b8de2808b1e543988ffd187e3edc248826f0a6e01141c583ed14ad0bb61768b7687f31f9c4e18d1f2aae26ec65e89b915fe)) (q (ReplayFast.packedGroup 6 0xde01b8b4b001e2d04577819f0083183c0084037801e00dc0208b772a563c02020c00f0fce26ec6998cbd18d200dc02080750b4a0594ae3808503721c0478d8b6880eb1f9c4dc8c5b137634cc6348a2f16fa2dbca108fc10b06119a020c00f0fce26ec6998cbd18d200dc03a85a5265e010404293552c0636aa020c7e7137631a49978565197a239c2d28d1313721f7419c833b073616142c4841f1e36010203ac6d5001e1f9c4e18d1f137634cc6348037094e28bc5b78075015202e413c808b14e62b3203acb6f0fce270c4b489bb18d226e425387a50fb61f7419a901f265e2dbc41e8c5b2a6e2d6403a8fdd12f203220dcc1f90fcd05963f389bb197a239c2d28c690fb61f7419c833b029a0e6c38095a90b0902163ec869f010902e65b787e7137220f462d89bb2a6e55ec5ac807503b23f74254892706e225e471c84330742243a042c69d010a0d52054c7e7137634ccae389c1199231a45b782e315ce562477588f506a216047318cbb19d6039c34e901f14a600a416383a480832fac88880b92c0500de57f89ff15ea2bdc5d0861d0fce04e43b689bb138226e44e18cbd130a316c4b4880721f60f74a638d73085e2bc2007c00f020a00dc084813f024201040ae822302ca04243d2866b02f2057c28c87030d361474b9782ab111e4a5c9368913130218944b9876d01be1914602821501510596381869b027e1f7428e89810c8a244c0af81790f4a05945e085890eda1dac129416586760ce43ee87030d3604fc0af81790cd6039c1a6834b2e3e4d7c31289d10b4a02a2020c037001e0414084869b027e04840af804102ca1db41ef821d06a2233446388cb17be223c4e886bf0afa202a0b2c041001e00dc082813f06ba042438281a50d3604fc090815f02f205940dc8235111a0fd417f42358ad6168c0af866b01ca15fc08f8dab06ae27444e58169040a395c62d937b046a36920dcc12102be223c4e588c703ea2014359835082cb057c084869b02f205441068569226e223c498808514dd010600780370212041409f835d0e0a069437e855f0d3604840af80410eda0f7c10e85a513a225dc46586bf06b21104072811f0bce3e62020c00f02420cd40b4833b06721f7401b8109020a04fc1ae8705034a1bf40af817902ca0e6c0fa804106ae047c0728589127624d446889d106b21acc402404182f2057c082813f02ca1f740848151226e01020b2c3390fba01ac473862701ce06e41a7404186760ce43ee81a5020a04fc0af8179073601042c4893513a229bc3128daa8083054419a81690fba157c09f815f02f20364072811f0bce015402480410732059426d8473091a043423885af09da27bc537435d821204141ae812102be0fc40af869b08ee0484222817903ea11542b7856d10a220bc7758215130227741a883a9119629ba23bc6250d15115634d8927111e22fc4c089dd12e6272c52b83a92cc629aa222c3e10c4e039c9c441b987c2189c0dc858687e31db41d3c3df043a39aa1aec121066e0bfa1a7cd6314c50aae1f0862701ce4a420dcc93b126a23444e883590d6e202a0a6cd2718d232f477589270b4a239c19d839b2d6e1622054c06f109a24bc4148553088a11dc25940838e021f8c4e089851372316c1d489bb197a169401c87dd00a6013c6b940538cb63a440dc8f68801f003c5a18037168a2bbc5a5870103621f8a025c5730aea012a027c3e11982063c5f7404b80de2134483882908aa13d201cc7010fc627044c289b918b656541d489bb197a169441e8d33173a12a471c8335067626246b985af02462a5c10d9328801f003c01c87e7023a26ea01cc7a50cd600dc00780393142014c02787e30d3662844dd8d271936012a027ca23166a11443f1804f13761f6434f869d1a4e31a465e843d2d1a16941d24053b14219ac3d28a2f1676470c5be869b009f1f8ca0489bb1382086c10a821d1a4e31a428e89170fba2924479806b108e24a453193c50322451c0274039801e00dc01c808300a602a4380871b144626f40a640a9806e003c01c808300a600dc3f289bb138226e46898d27197a261462d8c9b0b4a02a40a682a38d364ddc1d48a6e829b168c0a08ae10aa20c24587405396fa1a6c38087e5137627044dc8d271dd6261462d80530a32249a029c69b0752014c09880108107003c01c85e70abe00dc041814d0dfa528402a80490082136c2449009091a11c46c887e70a221a444e287d107b2074c42198ca83f326ec025ceeb009505363f289bb1372344c6938cbd1dd6326c2d2814d0d36012a0a6c3f116a5020e01b8b7d0d361c045ac957b0072003c6fa89bb138226e46938eeb124e261462d883d2cee38e4029c335008a09e42748048808b1a6c5178ae72b12158201cc4a7001e00dc01c808300a601143808ac714462c3c0728bc4808b129c0228053945e2b345be8b1501ca1c0434d8df5066a26ec4e185ad0b02349c6348d331dd64f2468f856d254223cc10d821d105e211c029818910a2279cb33858c8107020c02287010fce26ec06ec0cf1645020e3d28acd16fa37d44dc8c5b1382261434d870106da168c25383a90a3237d44e089850e0226ec7758d3318d2349c34d80e5145e16b45d985890676112c0ce882b131e228c48599431aba43f429393271c660b3c3b84039807201143808ac716a61f9c2b489bb18d2) (q (ReplayFast.packedGroup 6 0x220c208928507862ca2068c2e706b6006409b8b14819334cc69383d50191033662d958b14d900360068266814b00bc022800f0fce03345b781650e322cec3208b810daa26ec4dc8d3318b603440988ca510220294ac7878301ca015c5ac41658fca26e462d814d9c022ca2066cb81029a1c643548b3b01aa2d642b88651305203320a6c66b17021ccc36a87e5137627044dc89c31a66245c62d8d1f0262034405280e516b23e3c06a8b3b028e18ec2dd81290b7a11cc566810d1baa02a427e84f90965051e3f289b918b63a4c6678783006a2c52052c4ff0149035639985d90abe63ecce580d50a4103964dc85710ca228fa068c43f019b5b2c58a40a5938a210c5c080a907ae062c20e96cb2b1d00be022802f16ee0294aa689cc814b2dcc5bb8a1f0daa1d7c05286fd0a0e4cbc5a885710ca203342af954d01ca034427f84f324e236aa072cadf042e140c59040d18ca215c46f1876f1f8e18644c589cb22ca2654d028a3e819b2d44328857116ee2d9c30787e7027228fc4dc40a596ee353c590402f808a00bc96b80a481930aec10e85f128f24a7406c94a70d7d02e69978b58805f0114052802f0e361f9c4dd80cf15a500be3b5876d0fca26ec4dc8d131a4e32f469988ff019e316c7e3802f10ee213444283d914ae04c41fe88830caa3a4c2918ad3043638cc1a880d10fba181a052c0a5008902a65178a8e80c3063c0c88358808b2bfc57b80a90089017675b8761172626ec65e8805032226e462d94351382268c38989b70c2e032475b8617172626e462d9435176e27044d189bb11fe1d8438982cb058e51bc3dc87d90fb61a749bd8061109e247c46e88a509c6661c1bc837d101e4112022c01115f6033413c804515ee003cd04805d0e322bb4997948915e10176d048ae913fe2bfc36a87e5017226ec4dc8cbd18b62edc01984cd199e204c02e85c50c7622a42de810d06fe0dec17c81ff04b5035660e914d0f3903360228ae915ee27fc57f800f0af62b3c38d9281137627044dc8cbd1346316c06687611d6e02ec402819100663cac667866d1bb103360088af7159e4a044dc8c5b0e36011436a800f099a682426f80b9026210c425682e71239011657b8aff008a02a63b08b93137632f405440c9826221dc03040bb9d6e1d845c989bb197a20140c889b918b61c4c4db829b0c2e02ec05fc84d25de04c442c40bb9726270466489a31376349c38982cb063e1b043e081f109622ac2022caf715f6011438d96cb159d011657d96cb008a438205cc7e51372316c57a8fc1138625a457f80bb0c823e346528cc11fba0dcc2099150815357dc40240458fca26e400780450021024e2af87311295011662d8afb0daa04c40228aed00762bc42e2843119ae0064173891d010b0fd457540458342133a01dc83d18b615c45368d8f1c724cdc17d8372801f003c01d81f3001e00ec0b38045038a08b4144813f0242041404289d11396004446589350daa059c0af856b1cde024c08f82ad02d2081417440938c2615ac07294310d6a162a042cbaf02bd011601d810502be003c0b38761027e04840bc804511da267c4ee81f5175e39ac4e88215043a25dc49a808501234bbc8598060810b23f4042862701ce11142c5833b089620aa042c1e910ee104422980df0b150186441846f1942417a022c03b020a057c0078167027e04840bc8cbd26ba1d8440188e71a4e06546998c69029a0354286403b801e018402280a90076003c0228091010a1f9c38989bb2c023c0a01dc00f008a0bf401d89b918b626ec5b78b81145e158c048caff15ea2bec30e8eb6808b003c022806195de2d0c5a592c7168d0116022806115ed018e53588770752328429288a30d464abc12c406196ee5bb45ae4045801e19ac03080f1135a1f944dd89c11372344c693898518b6326c02292c7197a16941518b78808b03c44d687e51376349c64d89b918b627044c28eeb150a2e045be849f1876204c34d942107520fec1ff82bd10c613bc297827900890186007809300c20214144822d0e26289c1ec8063055a086458840638e262b2407289cd0d661a1a030c0930daa003c51782fd17021f944dd89b91a4e34cc7758c5b176e2ed49778061162a563c19a90c5134e341486f8859012a21344548a7904b5018600782fd17021f944dd8d271a662ed44e0891718d228bc33580610122147c59d80631b6a292423e80be81231f944dc8c5b25de27044d189bb18d228bc5ac814712f23d9428a8e93256620e422491d680c3003c17e87e51376349c5c08d33176a31a4517866b08ea1d8c56680610a3e3a3c12640618fca26ec7758d3318d228bc5ac957b03020184048409395fe003c57d8761172626ec65e933d15d500de0499249045d003e01b800f01c501d60bf815f050e03340a8403780ea2bbc5a58b43006e2cac0d8950080eb003c03a80a996ee54ac7808af680eb003c01b80750fce26ec65e80a9010a3c6c26b40a98fce270448b89bb1a6631a46938a2f1676470c5b787190b063bac524843d203e14743ed869d26720e92042c7e7137631a46998cbd0b4a0214693802f037102163ed808480eb2bfc4ff8af515da18743f38ba10e32114402389bb138226e44e181390eda1dac66087d90fba15bc2b68c69130a316c5db89692812163487d818d1ae621dc4f68af911062b3c99a96cb15d1) (ReplayFast.packedGroup 6 0x210c4dd8d2700d201ac1eb81dd26221dc473a400b8e021f944dc8c5b13822614440869b07523f044418869138a210c4dd8d331a4e15ec00583d5043a527c2f8929f0676462c8d3400b8e021f944dc8c5b13822614440869b07523f044418869137634cc693857b10ee599cb3780c5001603ac4fc40c5959a168c38087e51372316c4e0898511021a6c1d4888310d2213c5db89c3137615ec08387dd018a23d409183fb1026032c6e54123962a473c091410790ee349c49383350676067458a8411073a360c279847310bd01863d281070e021f944dd8d3307c233040ec821b00c1041e38087e5137632f434d8d27030626e462d89c1130a344c18583ff14ad020e3b586211d3d007e34d892709520cec5178b59003e38e44c440398cd6000c007857b007209e404181c501e226b43f289bb1a4e326c02581d90d361f944dd8cbd0b4a349c3b08eb7020e33f44029667042a06442328f8a838b020c01c8003038a1c043f289bb1a4e326c3d2827903b31c043f289b918b627044c2888113764ddc34d8d27197a060c4e2884303b24f541ff940f12a210820ecc7010d360ea4440830b012a0f744629693198107160418c810006037457c41b98fce063606489b883071db440282cb0d7503be38087e51372316c4e08985137602941e98c52814b32f4b4387010d360ea49bb8d7311a64e5a041c00316fa1c043f289b918b627044c289bb00221a6c38083a9110223846998aff001b04c400640518d361c045178339042a27e499c835118061af40c68296807301440778003319226ec65e85a52942349c64d89b918b627044c28d330cd6003c2bd803900960dbc440937715c6086c6d581950149012e9638b788073000cc6489bb197a52846938c9b138a210c4dc8c5b13822614067800f030600e456985c5037100e69bb869b075222043d28cbd0b4a15ec0e2821b037217747e6830b00723b0455f40398d36020c0258038838b32f42d28ad91eca36ac6b9885905c207920dccd33197a349c1c1418395c2060c6d540ef81de2baa0cac7e51372316c058884d07ba314a077c05100065bbca508af90fca27044c289b918b60ea4aca8acf1376349c51a89c51086268c4ff95f72cba0fd4859940f186501460018b7d0d3656245738aff145e5284c6483e3137627044dc8d271a66261462d917f11020ea40288b81150a3a6462f8d5515423a4c21381bd108213ba028cb7d15ce56248bf84fd15fe1e945948a2f00a20f2c54740bf866e3102028c3cd219900be7e0800c8007000c008400d812a22f4594958b0ab9000e01780450daa003c0018051017e4b1c50f8b670c1e190469f8b3307562d44280878d0f161f9c63f89bb1372292c47f883d001902fe11087e5137632f47e39221258e1f944e189691372316c4dd8125143e2d9c43b860f0c823e34a69846f0f5259ea028c003005e1e945178b7705fa2dbc5c98f8d136e19044dd89c11372270c3c1878d11fe268c62d883d12d202fc02886d5094e26fc7d98b1516b233a400640bf8f4a557a028c0ef1675003665286410ae200341414003805e1e940228051045a1f944db89bb137232f462d80031f8e48840928195143e02fa0cac02f00064b1c02241258ece185c74f4003805e1e94028822d0fca270c68f89b9176e316c4e08917137634cc69389b70cd601140078b771676000c5da92ef0262213c4418873032a2d647c7812507f6333c6518dca824b2d645178b1504d23a3c66b8acd2f7e1bec09284731ff621da0cac83d18b615c43288d8f14da16ac3c1958f08e614220c5cbb718b6100492c88148007014459d8b77005e1e9411687e51372316c4e08cc9134626ec6998d271a2626dc33580450daa003c2bd8ae72b1242540a08323176a4bbc098829332f602b4427876307f62294001825c80a300bc022800f0bb2014439c818b258e0654aa68a1f005e01145a881b18fce06ae32889bb137232f462d8fc7244220140cd84a50375062e0288739001e17640178b77172626e462d818b16b2065621884973119062e6c78a6d0f0626fcac74051805e011411087e5136e26ec4dc89c5197a316c42180511f8e488496395b114d255340d7861725de2692028c02f04421f944dc8c5b138233244dd8d33136e129c02286d5145e2ddc573958925de0c8c098884f051e2164441884b114a01442f688dd05a61f7419a852c8303545c3f3833102cb344c52b414d86122c2a05ed58f2b0501b65178b292b160cdc1e181ab18023fcc68280bd2d3242cc20e82ef1af22304192806900da4ebc8bb827c81a30fec1b0402f805e0042052c061119100be022802f014a2ddc0688b670c1e3c02068cb73001e051c5b98b510ca21f9c4dc8c5b2d965892052c7e7014a00bc02289bb1372270c6898cbd019e316c4b48b250e6603440b183b10ebe5b2c3ca87cd0a7e053499784d8829b12e425b880f192e1352068c00f01a2051e2e2873331aa1e546ba92ff1df6537c004914d0b79034669996cb01a200aca2a8a028253039401d83f881cb0c2458140d198b65b2c7f8865107f103365aa80c9907a316c2b886511b1e33d471c8fdd06e502960178045001e02943f38b81137626e44e18c5b176e347c0668b5901921c649978b3a819303240a68b6e819304c46998d270e66171421881470c76195409485bd159a04346ea80c901a2))))) (q (q (q (ReplayFast.packedGroup 6 0xbfc19b80cf079e23b44ee83e7023a0fd47f98131180204fc536888d1a6e53ec20d91af02a203641078187062a35e44268773070e0b9430b82b12add012609f815f1512047a006c011009206bc57f8b7d16761c3459487e5137626e469988e118b6100c93e800c81d72c8c3868b1680930044024814f009200bc030813d020d012601785cd00c204f439e80eb002206bc5178aff16fa2ca45a583370ad6562c1e18143083a106c8a381d3062a2b3406f870f15ce012402a8493091e0c3c00c8639034614d412f822b318d037e2b583370fca2fbc4dd89b901be40a48508c5b0d4620ac4f841af81d6182464195f883231644582414980c204f400d40eb802203ac0c881af15f22bb40a48af0835f06bc5be8b5902922cea0d7c127033f2c8c58d8b170293052470f8d2c832303ac00880610d4e1e940c889ff15fe2be45758aed0e1a0fd40cec7e511ae26ec4e2940f0c2e32f44219039267906460758011032228bc5be8b292b162cec19b870d0fca26ec4dc88e118b66294270927d08063fcc2ff8173053a213a0c8c0eb00221e940c8812701b90646afb8011005e018496980d902723bfca8b83532712231c4688c5b11be3fc42fd85f9181a1f7c5918a0707662c0209cc5c50b2e11ac8a492d30936197c68d813881bb2c8c5038b19162e34b438680dd137504e627587730f2e1d7415b959281d704e40178061027a004433580eb029f2d64ac59488827300bc030813d0abe00442e6814f15fe2bac57795f70c260fd47b981391e15053e01785cd0022018409e801b024e053a00dcb291632184c00d414f866e04f439e855f16fa562c5a583c30ad6050cb4c841d062a074c34887730f2e0daa0a1c8ef11d6344c45f8c5b0fca1b5c60041398c762e6a091c00f137504760af80cf13ba23b41e7833702f2111453b83f5180242cc20e8d050f2206fa075c7e7138a210c4dc8c5b137632f463495f7139a03ac4ff8aef15f22bac57884dd268e50841fa811c81d7033c0754107abee041c4ff8aef15f22bac57884dd07ea1f9ca0789cd1372271462d8843080604769fb820a820f19ac09380ebabee54ec5918a0716362c64a1187e7003644dc4e689bb13722714689862714de0b341648d3318b6210c1579431035e50840df40e7964649a4569404b8e1e1c3456a403d85e6501439f8f44805f00f40bf812102f2057c01786d500c21a9c025813f0c3a07d46d589d113ae232c42180d102d201d427382fe80eb01d409f404b808200f6025802f0f4a0044083864101d62bfc5a587e7007a182c4dd89b9138604e407380df11fe316c4b491791c0243ec0ba8887037503ae36a80ea820f0184017807114fa00440b187270c82041c3f389b918b627a44088b150f0663cc7db90533005041e01780110daa1e94075c0c30fcd032e65e95f9018a187404040c38c1e270c4b489b918b619044088fdd027243ec1b9406da182286486b402f805e038c03683b5163e1e9403086a7005e01b406180cb2a81030e0618b4081bb184c2b58dad1b8d01b601780e3005e1e9403640cb8fce270c4b489b918b626ec65e8c6900c21a9c3d2861d1742331409c880721f60b3cb588af928a6508442c8de310ce13f488185850b1a077cb5340c38fce271442189b918b626ec6998cbd15de2d2c5078b45033e2eb47e4946507b250847e0862110b2378c43382af059a077c2fa406d809609e43f389bb197a0314040842900da1874afc4081829e2d2a025caf516de049c58f402f805e0106090817f05fe057c06783f513ba3544025402f805e0ed459495f716462c7c569870f00823302017c7e7137632f4062802f0fce26e441e82790f4a030c0408b6f16fa59045ac828300d902063f389bb197a033cafb8143163d00be0b18061010200bc5768af91a5a26ec65e80c595ea2bfc57595f7006257e2017c06102c602040628b6f16fa2cec69689bb137234cc4708c5b28ca508401740c5824e02be58f80411e01020639f84690b8e04cc22d8d7f015e4554040839f053e142a061c0610e7e4b22048c06100160414090815f03ea059c3b08e6b042a2ebc4e58c5b13ae210c4e989a301220e9c45c82ff25de0fd415987a680d71f143484061801605e40af8105024207d43d282ff066e033c1fa88ed13ba20549d588131a6e42cc6bc82ef04360874170405182be033c17f404b9f82057c0bc8337019e30041fa8ff311aa23b429491c9111a073c06188b480731db4197400f997a36ac5d684ff019e23fc69989b9138a344c62d883d1086295c9918f652842220c42c891f128a2524448876f00d2469c166862903c217b44ae400b9902002c08e8af68017000c00589ad001e012c5be400f8006002c07880390fca26ec6938c9b138a210c4dc8c5b138226144d189ad2d6a003c34d83a911023f0442c884f114a0144b8b8b811d26433c40982a10a2e18eca9b958f07f613bc1eb90a70a4e421cc1b4051997a16947e48d728017000c0058af9190203745be400b8072000c00787010fca26ec6938c9b0e021f944dc8c5b138226144dd8cbd1a4e1a6c0058aff15ea060c7e0801fa59a0c2a005c7010fca26e462d89c1130a220434d83a9107a26ec6998d270f4a01845b78fc1110601ac0058b59003e15cc2ba8051105501ae38087e51372316c4e0898511021a6c1d48fc110b223044418949138a) (ReplayFast.packedGroup 6 0xa44098e93043e06f43f389c31a3e555c4dc8c5b137632f401b92ef01bd00de00687e71386347caab89c5108625a44dc8c5b137632f45bc846128420abc07b4029938a210c4dd8cbd001a0f645d698bd164900761b6800d028200743f389b918b6014c0148037094e0124047800d006e129cc6887e71372316c4dd8cbd1a2601845d6922102c21054175876714de2d02029c00d00d900a600687e71372316c047857b001a1f9c4e28843137220f462d89c1122e268c4dd8cbd1a26050403080290092014c0b29221012e286c5b48a5509ee0c8c9578f0103ca376204bcdff0c8e0b742b389a880531f9c4dd8cbd001604a46d5401d803a05040068023012e28bc57f8b6f16fa2e045428b4b15ce1f9c3838c5f093e26ec4e0854b07fa0ffc3258c691a66268c664888310b2160c85e8028812f025c00698d10fca032c4dd4097801a025c1629131029d025e006811b012e00343f289bb1382344c65e89a3175a036c91087670292286c52a8b41255e3a4c28d8a6e82931f944dd8cbd0292053e749863b242105260068148823700345708ae315ba2b5c38383d90c3a3302011c00b001a429c31d8023029e0a32011d0a71b0614e42428d1b0046046a0a7c00b001a04cc30481c90dfa3a4c66083d9226100760a0836d0016003413c814f00a6129c00e806d006f00343f389b918b6023c00687e71372316c03080371e0237fc30e8a32806f00dc5a041619bfe531c51940db801a2dac78d8b4680c300340b08b5480a700343f389b918b663440308053011f2bd48988dff15e1014e024800d31a21f9c4dc8c5b137632f4689922102c2066c0b2805314462da4a9a80db1351014e3f389b918b6014c977808e82cb2cc4a218b3482c31f9c4dd8cbd244226e462d8b4f14263f249778fc101a5012600698d116f254cc59b804916a9053e0068ec331a21f944dd89b918b604b40a141499e3628ca0a1c00d33ba032e65e80c5019e032c58f412d801a429c31d90e28237003408d9092825722dc1de41298c12465a08ec00d024e2c92014c029063e21da085c405272d02f63f389c31a3e270466489bb197a1c84085804d017a06241c440bd9372316c0cd804d017a047443b89b918b62704664846f1106204c92482f6823b1f9c4e18d1f0cb604aa085c769063e20141658a60817b1d9c2a48e9f09f606d2001c00d04e626e45db8c5b00062bfc58a8335017a557a075d1b301d61e0c31d8e92820f3e844018613168103ae24b872b1c0a09b42e140dfa4423f24069d343110648ac43b40bd80e230848d982450f060df4408810d08f500b64db81251d0d00ae015802d114e280a051d22126ba239c43b408194ba2e34570407d9a222df203dcb2123ee2c7a036d537051900de00687e7137631a42b28cbd11ce26e462d89c1134629545a78b6b060a3c8c910803704150186a9b8b5916fa2cec024c0530571010e0bf815f0022056417f403d997a48a49a8830a805f320465e89990079006eb178f00801b0124017801b002200340af8121027e05441029186801b0124017801b001a1b5400887a500aa010c036405596b2563ca44404382821b5403086a70f4a010c2438aef167a283c5828055066a19440698a8307f6232c667820120ea530a036c06d02be048408f813f02a236040b4406d8fce0634243815116b22bc455f8b3d0c26393a035c79d299d016eac58a6d16b100f60408aee805f0184006806d00920184006807114fa006c36a8011005e1e941d68631007a0cc402d815f0242047c0a88ba302d1016e19887e71372344c62d8bb7099a04a405e404980c20034b65806c80370184017800d0022037c075805b0e4e19845d5804900361f9c05189bb1372366c0e08d3318b601ec035875f1e662bfc5a58acd066e5f9a03dd3250f06576409b838c80d71f9c4dc8bb7014607041228f4d00f63bfc03584de80f704dc137838b038e042c03e807b08da08ec36940498242012417f40a38fce26e462d8bb701461e0caec85471025028e3798d53048a545c77f8379051501ae9f7819080b719840518727221e17440f3812d0946170490e80b300b6081c0b0932526d2068c035869281d701843938d190f3a0064c1d985923660f94514985100c21c9c075877d08da424a075c0610e4e1f4415f8ede81bf1c9c68c80710b8a635406f80a30cc2335c25685bd00b205b48a6824100d9037e3938d19003228a403640dd9906201a06cc67d0cfe467a05fd61f02ca1f9a02aca0f08190036008802f0cd61e94006805502be05e4090810905fe0cdc06783cf11aa23b44ee811d18020fd469b813f0f22106c53691af0162054446085c5064a335c1084055801a06a400880dd01d628bc57f8b7d2b160cdc02a8b3b0e1a1f944dd89b91a6623848508c5b1b8202fcc45840324fa07dc0b9854480ab03ac57f80dd07860cdcac58b7d145e0034008802f00c204f45a5856b228e03640a18acd0cc2173420d841d03ce04b406f870f15ce4ad402a840b02c23ea40e840eb81ba004401780610d4e1e94afb80eb13fe2be41fa810715da1c340ce410787ea01842af873d027a2bbc30989992bfa275c3c188430ee6111c20d40eb824e03760068011005e1e945948aeb140e052407580dd033e1f942e28d1319ae545c52b40d996b20fd4a44400d802200bc3358061001a057c0bc81210212)) (q (ReplayFast.packedGroup 6 0xcca328fc103be299c42c82808047000413a9a06801f09e400798a1001600761e4800d0021003e000827901fa002c1e48011001a003c3808b69158e5774a58400f82b22d9a006c7e5198226ec4e089b90c1e18644c28c5b16d2286c0528b66801760745918a0716421e940ec4003868e000600780230d4e000c0058151001a059c090817902be000436a8169040a2f1452b88cb1cae0d849d488ed11d632f462d8bad1b5648840cd92ef0039003e011800d0006075c00080030e5a354c3c1800e8047000c006809b0121002e001800d013600340018167024205e40af80010daa002c0b4820501220cd45e28a570d4e232c72b80d111da23ac65e8c5b175a36ac91092ef1a0a4dec00ec767031e3a1a005c091001a000c0eb80030242057c00098f323e21e0c1f682ff01fe204a001c003001a2bec57f89ff00020114005871f15da01c4577801d15e213743f389bb137250cc65e8c5b28a64bbc105401d80060004006804515f6002c38f8aed0e422b3cca491b334121e0ca23400b80061f944dc89c518b6210c0058acf0006003457d8aff2d225974afb880f20d9002e006800315f61f944dc8c5b0002011457f89ff00162ba45238aea8017000c00095f131e5000e00e802b169600340018b590fce271442189b9176e316c4dd8d331702002c58a833531ea4ea486f819b07f6505c67290c515464ea400086d503364bbc8628fc5109d002e00e87e71372316c011800a800700a4006801d1702002c000802f0e421c7c5738b3b011614ec001402f803a00a458a83fb066a00040158b4b001a2e04517800b0fca26ec4e089b9138a34cc48b8c5b176e210c86f93af134e204c862878308de09148d988770df6490c59d4029803a00345c0800100521c8438f8ae732922cea014c01d0052002a015c01d00562c5419a800d1702002c000807116761c7c3f289c5108626e45db89bb11c234cc35386d51652563c7a583c32602370417883b680570074005800d170200040388b3b0e3e00a63f289b918b6008e000800d1652557c81a8c00803b0604008801d07b200ba00ec00b000201c4011801107b200a400e871f165a282c0d840298046004400086d5001a06e45aa402387b20044017800b000201c4008800d023a00741bb871f31e647c43c183ed102603fc58b401d87b21f9466089bb1372271430c8cbd1a66316c4219221060e42cc977802c8037185c30c884d14b604aa000c001001a059c0848785001f003c4ee8c0105fd003e02881208003008c000806100a6006c335801d07b21e143838b8d014e317c0078e93198226ec4e083fb07fa18943138cbd1a66268c4c28a0310a221dc4aa8bad113a25c437092af06524a72011c00100c2014c0068a27137a012200eca23017d003e1ec8707171a029c62f8cc1137627044dc89c507f632f44c28c5b1086280c0118767175900060008b7d001a00a2000c00106da003c00689ff058a2be457d913115de1f940538c5f07fa26ec4e089b9197a268c4c28c5b26ba514c031400f8002006c007802b010226ec4e089b9138a344c65e89a318b6210c910801d14462d145708a5707b242cc9ae80a306461c84535846f19421efa00ec9bb197a48844e288431372316c4e08985134634cc1b6866b0f0a1c1c62f83d91b562eb418384ff004629aca298ca107524abc00e402b8fce003c00d89bb019e2c8c4dd8cbd2442271442189b918b627044c28d3304f20db4335870718be0f646d58bad060e13fc0118a6b28a60ea400ec3912539003e3f3800d00022d1c4dd8cbd01c20042000c00d006e00340008afb15f2021462f40018af60db400d866b0002003c1ec801d010226ec4e089b9138a32f4699898518b6210c9108dab175a0c1c27f802316a6340c0d5832080470f6485992ef0f0a1c1c0ca802b11920c8c0f2401d80161a9c0068b79144e2d540918778801f000400586a70af60db400d866b001a09e422e98d10fca26ec4e089b9138a344c65e8d33130a316c42183d91b562eb485983070c1213fc52b83ed07fa00740079221004600ac5a9841511062a0444d804f240e3f32015c1951192013c3ed833905420ea486140238f0a11bc6e98ac703b621da007c9bb1a660f641838b79001e2d5200ec4d328090006005801b001a06b42e2802b00460004c6881970fca535c4dd807f197a0fbc00e402b80361714005800d035a1174c6881970fca535c4dd89b900fe32f462d83ef025a007693a929a8037003400d816702121e140bf804108fe04fa00dc01d00a60184015801b0fce0cc41764061801a563c03e402b801a0074029802b00da01843f383311372344c0a68c5b0c8e5912015c00d003a014c2998081137626e46898cbd1a66316c910802b2c8a05347e4864d25de034a036c00d003a014c005828531a21f944dd89c11372344c65e89a318b60cc4b22814d01ca0124326854d0232037a029c00d15f2682462f8afa80930034b108a56803b00743f389b918b60124006808e8093003400e87e71372316caa38053043e018400687e71372316c32390e2803b00743f389bb1372316c0a1401d801a007401bcb7d00532e04ac58c5e803b002c00e800d00520ed400087e7138602bc5768af515f62b3c6f28ab4800304cc04481a3086a376c00040298fce26ec65e80c5001a007400582850fce26e462d98d1024e) (q (ReplayFast.packedGroup 6 0x2dacb738b6680630cf4806837b02261fc2017cad715a600ae30990c90fcd0076561860f2d59001e00e8b7d2b1634440008011003a562c5948007005e00ac5a5948916b215ac3d28b7d145e0104573870f24d200c44dc89c518b6210c93e810b0806300442c88830f0605f401b8b3b089a324c20e841b063a143c426403780021cf42af91d1062e1b343e8845f04620cb4180813501e900be0008011003a2ca45be8007005600043d28fb515ce1c3c03c926916b227044dc8a15122e316c566927d0216100c7f98e010c762dbc7c7813d0b762cec2398996805732340f7402380020d2411b82432dea1b442c98016803b0074008802314462c8c5bc8a4b0fcd008e000801d0022001c353802307920fd462f8a27007a3fb402782d68047281c592870718be049405383fd032900763d28011000e008ca8b801d16462c3c01b83c9067a00ac5a289990a82272a015c33d027a2cd400087a5191a150457089b91c39007601195170022001c015802f00020f243d286a7191a00749348ad115ae0cf44cc823d139500be000800700563234025402b8046545c003804900021a9c3b98c8d1dba00bc3f2802b1382280c50589fb199232c2024c00100462c0450395170022001c3b98c8d1dba039c569802f162e26e45dd81b31796316c3ed87dd067e0d0420c879102623112011c011000e008c5918037079201245a2804f8c260372024c0011f6a04f4017807911ae2d4c30485c519ae04e2011c0010f4a004400386a7191a012402587e7003b0fd41e489bb138a007465e884313324cf46668a0f0045012e0088a071632039c56986130ad626ec4dc8d130e1e330474f8c6918b60f6c1ee927d026250840ca8853022213f444580c102e9012600080070ee61e9400886a71dba0ccc3f289bb138226e44e18cbd122e316c68f927d0262508441c8993009200f499e806500ce1dba024c00110a621d43b98edd191a0db43d2819f15a62c5c2d18a15157201348548a65163e11cc2e28cd70b7660f409c879700120364a6b404587e648f2020cc8d000100f61fa802a806f2c8caee822516d100c65a585a716dd00be0258b350e4a2b82005ca0314962c42003c00700162df45bb87010fca26e462d805b002100a61a288288017002c5b8958d18be1f9cac68a1f164226ec4e2801d197a210c014956a8057317c3f288d71376271400e8cbd108600a699e8023a7ee007e27f8de28017002c5118b232bba0f243f393a7139a26e44e2801d0072316c42189f1083500761fa940e801b00042ec8380800f00345bb8b7d0e021a6c0038b4b165228bc3f289bb138226e4693898518b6100c1d4958b003a526422580110ad6042c42d80a1124d00765bb8b7d0e021f944dc8c5b18be100c4e28843137631a45a593f7002202c44c58512801b001c00e8b21001a2d0a00ec00700162c8c5a2800d87920a5406e400b8d361c043f289c1130a26e462d95951376349c65e818319364ddc0ca8010800f001c00594a1001a2df45948b7715ce007458a958f236900765738b29004600440008acd0b8a335c5be869b145e60f433587e5137627044dc8917130a316c44083a90216213c00e87a503d63fcc600863b0f0616ec2de877708e61b941258a11124e0d1441f8425026a007c4cb8b3a803f0ebc1af82b5296500764dc8c5b138226145be8a851abe4c1c408400d8022002ca5087e51376349c64d89c5108626e462d8cbd003a0f2400688d6803b52844dd8d27193626e462d89c1130a2c8c5698b2126ee565451a81948017001c0058b7d16ee1a6c3808b29145e19ac2d187e5137627044dc898518b62edc20183a9003a2c5419e8fef1e9a4dec49382550b3d00760008b770e021f944e089850d3626e462d83a91652100c4e288430b8a60f400782792ba60f04ac583eb2166317c20d82bb2045003e0008233045251e418c400b8002003c00385c500160044c1e801d31420ebc15d95170846007c5b88b0d005227444e58e5718b63d3436d95d88053287c666933d0c32185c6f1401f8e022c3c19e87e70a8226e200ec7e51376349c64d89b9176e316c007800b0022168c525801d161e0cf42008540803b042c077927d161a569c19e84011e9a0234850810e801f000400385c500160044c1e8cd70726003c37e80f131420ebc2af91e704660e1400c93c7064e0272007c7e51376349c64d89c5108626e462d89bb197a0f24666800da67a0fd420d841d0c32185c9fb887713e1002e13c800a800f168c003800f001a0074a5098c91376349c64d89b9176e316c4e08985003e5fac5b8401f997a5a1c00f8b69161e5694041922926a20cf499a864b1d0d007e65e9687007a600200ed4a1319226ec6938c9b1372316c4e0898516462c045698b1f164228d47e1801e801f28bc5be8b2916ee2dbc58a958f0e021a6c19e82570fca26ec4dc88e118b62edc65288131a0a4d447a6919d012a214c046810f117a222c215803f22d24972006c279000e002c1e4801d001a003a00ec001314203f40148701003900a65b38b0d04122b1200ec3c916d22b1c018975c801f00041e480072a2e168c3f288d71376182465e950d267a13fc2644007801e2df45bb8b6f0e022ca43f289b918b6001a007c00f319252844dd89c11372270c689898518b625a4011801d1a4e326c65e8b23163e2c8455c888126ee) (ReplayFast.packedGroup 6 0x4396823730be040c9a9402d8002002c0088005001a001c3af990906ee1f944dc89c518b62edc421803b2a2e018402b8e9110261da4a1a86570f56106c1e487e5138a210c503934d005900ee000800d00160014003875f32120ddc3f289c31a3e26ec65e801100760d24aab803d10020b3c02496ad009f1f944e288431372316c5258ad325de0c8c9548131005900f6000800d00160014003875f32120ddc3f289c31a3e00ec1a49557137226ec65e80110daa201c3048017019a292c014403b800200340058005000e1d7cc8483770fca270c4b489b918b626ec65e8011011e00ec1e0880120de0124b61864103f500ee4e28843137632f46278b6b043e41b2014c00d06ee1f944e18d1f2aae2c9458b8ad3157202f458d400b800a04ec0034005801a00140088007045a1f944dd8cbd007a5b9430486130032005c69389b90daa00a40458a4b00160174569400b8002001c002800d045a1f944dd8cbd1a4e1b5400889b9007a5b9430486130032005c014808b00f620141e08279001609a4a71839318f6013c22b81cb269256acb164029966e00ec5aa4019941e01f200bc0010b8a543496980170b2d001600880070daa1e9400280190fce26ec4dc8cbd00d5007630c8617109a00a400d4019801a004400280190a0e1f944e288431386347c4dd8cbd13721e9400386d5003a018c46b8c5b0216182430b804f098e555c0648b5115b20fd41e4809080c72c5c01d8b1a803b26e4061808080331e9400396cb2a2e324400386d518b62edc536808516350016008800d000a141c3f289bb197a007400c933d138a210c4dc8c5b0f4a001c36a8ccd0216184c400965f07ea3fcc20d852905de0dca00ccb17163236cc5904005803a001c3d280112d961ccc51495171a3200640d487e7137626e465e8c5b176e01b4682856b0c26266480180792ad64fbc3568004803b001c3d28011001a1b5400e95170126141c3f289b9138a316c5db884300c61714aec8ff11a0a04c431d83730b7a0be4177810d06fe4fbc20d4063aa2e1e943f289b918b63294031409380021e5439981471a3230fc77d83e502c63d3c04e829905220d9a00ec001001a001cb65823f003a023600087950b8a10c4c1e8cd70eee126424e80ab056e13c400a401d801a141c3f289c31a3e26e462d89bb197a1e9400880070daa01cc00e9157011a042c047809301865b0a049c9c5108626e462d89bb197a183c30b8801043e2d9c048cd0500662f0a047cfad15b9023658f860f0c823b2a045cc572f85017650380bb1641002e006822d0fca26e462d805d0016292c2008a6d142501765038b2100ba2c02030c0070daa0184592408580562c1a040cb4f00762cc2036c0070daa2c640158b0480c71f944dc8c5b176e001c36a8b0b00562c7a030c02b162100be00092e30f6a09bc04c80f3038d00ae19e8401266a4dec48e400d800e003403880110056121c3f389bb137232f462d806d10061d7cc90844100f100ae0008011000e00343958071092e46cc37b87a12f7e00ac01784b522d64f9437581c30ebe543c031402f800246cc3aa99088057001c006801100e20184044802b005e1c840754057a7de5962006c06100ae00343f389bb137232f462d96e500da0042006c057000e00340308497002202143f34057800201840088057010204042f0843905121f944dd8cbd2dca18242cd4081801a545c03087e71372316c25d94891426020202bc007001a545c03084970b8e3c5c60e8407021a073437e97bf07761f9429889bb1372091465e8bb706fe618cb738b00801b00440068061000e022414487e5137626e465e8c5b2dca00f428f806c801b0004003806101120a243f289bb197a5b943048011007a003413785d9137227044d181ad0daa015c0458805078241bc066808d0de61bec24a84c1098a45c42d0408d8f065efc3db998d2475022e003801100ae018404482890fca26ec65e96e50c1200f44e18d1f13721b54027955700f60332044c0010726110a03ec07d163102064dc883d14960202042c9b9176e316c4dd8cbd000e0214637800a810b2c6475a900281071ce43ac408195722c043468b1a80af307428f81372f7e015a03eca4b168d01ee5258eb480f31f9c4dd8c69197a1614528406f8abe1cc43ca8ef31aea024cc28926080c3018400387a50daa4cbc3f389bb137232f4008806b98b6032403696c880c301ac030800700de00042af873100f23bcc21682db05b2078a03cc0010bb260f43bb406f800e0184000855f0e621764c7d87951df6003404e94792e1a524c779406b80c2157c0038067040601aa036c613163266ac59e406b800e01843f389bb197a019403381a10abe1cc43ca8d751f6e004403588030ebe3bcc049926080d7184c2a14067800209a41c9844e80cb00042af87310bb263ec61f806b04de003404e951328f21ddcb868ef280c71f9c65f810680c3018c03095170fce26e462d815a80c7058c00380630fce26ec65e85b10ebe1cc43ca96cb1aea3edc3e787cd065a156c16894b280c7058c00380010e621e54b658c3f1aea3edc137849129d2027426184bf0b390186997800680a705bc30a83c70325014600189990c26200c167856b28a6393441b806f10da24941fb80e880572c940158b46809f57b4000404b99b20002024c8d7164900f6b72807b0c1e)))) (q (q (ReplayFast.packedGroup 6 0x134029944f0e22155a005c00505fe001c084801307ea30044ef89dd1cae394c65e88e1001605440028011000e01040d28211003a17140138cd70f2d004e00282ff0022001c08487731dba05741fa801f0026054200fc005000e01043b9878305fe004400e85c5001e01fc0238699004e018416a875d2966007a013c0070ee6003c023869921aa01fc2e28edd19ae04e42ca804905aa13c43ae801f828a16ea00ec08b000a05fc01386412a92047a005c005011602541e486a70f4a1dcc0208edd034a057438b87db199a4cf416183b9030a007a003c0050116025408481050d360bfc1fa8007034a1c14b3a87ed0016047c00e8151002219445368f891ee6277c4f2876b0c32394c0ea88772cee220a00ec00501160254005811f020a042400381a52cea1c1402182ff07ea0f2434d801d027e11dc00886131332093c7b989d70f1e195c4218bc2803b00140458095023e04143f6870505fe0fd41e4869b0b8a004400e824f1ee63334785878f0c76195c4e889d703b616ec44189771ca6210c01c847308361aec13d86e4803b025404587ed2cea0fd41e4869b0c12186430b8597109a214422080b113be27744f189e512ee2384421917f008a084c5e18a1109020072005c0050116001c0d280430cd60bfc0828141005600340a88029027e069c0458095000a05442b481090e0a1a6c23b87ed05fe002c1278f73199a1e3c32d89d113a6272c41c820d10b624941a2898904e21394225843680170014045809502121c1434d847702a21fb4b3a862710ee002c32d8659110500ae0458005021206943f683f5079205a41088c2f11aa395c3c788e111de3ebc7b6400b8116001404a815102121a6c7f98f891ee6277c3b6876b0c4e27bc106884d23d60d141a18482800f00140848105000e00440458005027e0bfc1e4869b08b2184c2b58999068a0d0c1278f7313a21e3c3c88657126a3d041384007812a022c002804305fe0fd41e48109020a1a6c008800702a215c4328824714da3e247b9826b0686277c4ee876d0c1200f44f788e1001600748a0815c800f001404a808b00220bfc021802b023e0fd41e48109020a1a6c2e2806b0eee001c0b4827f012e057438182570062261c32b8655110600e430c81db1e1500c6002809502120414381816905fe0fd434d8ff104d63c444ef85790aee395c0184097800a0254045827f02d20bfc1fa83c90abe1d2c1d782bb06561f443c1824f2bb2396c4ee825511c2428400e4007807a001a021c005008502560028178811700140af400f8b8a01ac1c740098e661714c6a806b0116003c1318efb1b3e089c154800928f21f1c3e4868e8127195c204881480070fdc0014001816e0002048c3650001023ea868000804f009c000408b81560002042cb8b000102061a4800080fb40ec000407bae26000203cc243000101ce2c7800080df0274000406daffe0002035d83d000101a6c84800080c75954000406183c6000202ed5990001016e63d800080af538c0004055a1ba0002028d2b10001013e636800080930da40004003800603a2023c239000100fe11b8000807b0e4c000403b872a000201ac75f00dd00b60168000805f0004d03906f290e055a016d08d061a406c7a9812f198600ba015c14b000100a6000810120de681c16f94ca801b0004186843a801700040a585d9070260f41308229075e0cac15340078002052c2e28cd7307a003c1b183eb06560a9c1308265072d00160028b29000e002c5c0800d005600a458a958f00222cec38f8d2f16761c7c3f280031a0a492c08588130f06220c6528b3b138226e44e28d131992245c5db88431e9a4674637824508e6542c5738249064602b483683c5184900ae002800b1702003459d871f165228bc0038b770fca26ec4dc88e118b62edc9258029162a563c19e8fef17623d348ce937b1a0a1e0c4298095109e222c45488bd005603ec2ff8a1103fa0efa015c33d007e07f415982c100d238d2014c0051652002c5c0800d16761c7c3f289b918b6492c4e08cc9000e1b541b68011136e042c04a88a900b638046008ff316de1e0c31d8019256a2b9c56683231fd50066000839304d231ec747831100b20a9409a400d800a2ca4003800d0e56004400c8b152b1e0cf402a849729fe46ca00cc0010022001c006800500162e0459480b715ce29744dc8c5b00b6380429d8b6e801b00140058b811652001c5bb8b931372316c5db8011001a2c54ac78bb11e9a29b43c182450a622d62006c011000a002c5c08b77172626e462d8b29000e016c700851f16dd002e003813b0f4a001459480070daa2ddcac5800b16761c643f289bb138226e44e28d2711c2332462d8bb7108630047f98783001a2d2c8e18011089a042c2b580472b6600ac48e85fb162a0be417782f5006a106c1df8ae71d421f6c0548db4801b00145948b7700162cec38c87e51372316c003800d0022016c2e2818b011a2c52006cff301da2dba005c0052b16001c0089489017100160008007001a0014014800b0fce26ec65e80110032184c401875f32120ddc024876713320b3c634856b02ee23fc0278050805300040058011000a0034003802d00760ddc3f28e9f1376182465e8073100a0f040148101284e5012014c00d005a002c003800500760ddc3f289bb197a3a7c304801100e6005c99e80288077) (ReplayFast.packedGroup 5 0x340f6875f001600fc03e804b0da2004c0458007000a0254004800b02ba047c3b38769001a05a408482050f0a204c4ef89dd1ca61e1c4708151002e00442ca809107820bfc2578f6c80270014005875f007e1b4422080510dfa012c0ae807d023e05fc00280090116077c2a687670ed200340b48109040a1e1440989df13c6279448a8969108612f476c934f22c20c6c311805e801b00240028109002604fc3c2800c8027001417f808b00120014084878500160f241fa8c0113ca210c009801b034a00f402a8014803741b40044015800e00f4011807300c5004e0048005011604243c28c0113c625a4009815d02fe153464b80108027001400481090f0a002c03c81a5000a022c004832305fe0f241fa93e91801003604580050022184c127400b800e00140f94009800e00140b34007800e04ec002808b012a002c0b48011001204fc3d28205001a054497b915f13ba045c6e3400d811600140038009027e0044309932f044645f449a89d1199a0bfa005c08b000a002409f80110c26003400582232f0245f2005c00d0022004c045800502a2001c0338731001204fc309880313a2272c4ea893513de316c4b48e130882002c2af8e6d0745002e004800a8027001400380670e62004400491110342125c08f8e05033218ec13b8d9b026900360458005001204fc0088613000e1b543d296cb01c6069401a815d04460054009800c802b00140458095020a1c7400480e30cd61dac09f80110c261e9408f804d22fa105c49b8039122e01da009c03b005900360a88e13019224c2005c08b000a04fc0bf861d02a20a1c73d80748013001c09d800501160254005811f020a15ec17f80130cd60f241fa800902d209fc00681511bd2235472b8cbd11c2277c99e8033199a3db4536876b030a2322006c005011605a41fa83c9000e17143cd9119197a238499e8ccd076e1d7c3ca860905620052004c0050116025417f83f5079200240d280130016047c08280070daa1e94032815d001a054400880c90606194404f89cb11d604547b984790066185c5e1400d800e004c032808c8013001400982ff0016047c00683f502d200240a88de91cae277c0124009800e002c06a80590011004e00282ff00160fd40438010801b5b2c003400b800a022c04a80430bba004408282ff07920fd4005816904fe00340a88651048e4bdc7b98f890d3a1a7c4ee876d11c2006a006c08b07ea023cc859118801700a40214007800a022c04a8011000e042417f800b027e15ac309824f07ea33347b987830f1e1e443b9804101c627444eb86570ca2220c0d289351aee395c42181510422003401b811f02ba)) (q (ReplayFast.packedGroup 4 0x2c17f8011002604fc9dc902d016a05fc3c181510de2020c0594013800a000c008800d00d2443402780010e5a01f423184cb25fe0dd407c8755004100360028009012a022c008810500160bfc006813f0ad6184c80189d11396316c46f801302d209fc20080152eee50d45d88fef10b6024c682846f036e22e47b683bf07a20aca009c00901160014001813f01123c940ae400d800a0bfc0088105001600340b4827f00250056004808b2efe0a6a009c08b0012025481695051f1205c40b98505130d0036001808900b6015c134803d039653bcbdf901b081e0064aa9802f26ad002e004808b000600143af876100d20412001c015003e001400480950116002c3af803f0da211043b38769021200740ae8709002604fc0068169040a1e1440989df13ba24d47298cbd11fe3e4ca29884d10a20fa4479886b0022184c5fb80030b15007600380050116003400e81ec803f00140048109001a05a40d28251094208143c289832f9d0076005804b0ebe0056004808b000a04243c2902d05fd004e003808b000a00340f68009012a001c04580050026002c03e811f002a00740ae800d02d2042410287851026277c4ee8787197a0544b6b8016803b00140ae817f000a00240848709001a08143c28a25102500563a284690109004e002808b000e) (q (ReplayFast.packedGroup 3 0x22c04a800505fe002c00081a5000605a413f840107920c8c4a78153237223bc47688eb0562395c65e88e118b616648ce93331eda34149bd810d048a05ac063831300da09c409f842500de035a001c08b000a0bfc00081a507ea0f240088003027e51a44eb88430035000e0458009000a001c001804305fe00340d683f50792004400081a502ba1c8c0058081023e013400d88ef11d635dc62d8e2d14da09140a8800f002e17140cb807b0b2a3c8466b817b00ba2962006c0050116000c00580710022147c09f8613193a0542005c08b0012001417f8105000205540d2400181160014001800d000208140b4803f0e5a) (ReplayFast.packedGroup 0 0x12))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470580 : (runProg 6 (evenMask 217) (s2470580,get4 s2470580 0) p2470580).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z871 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h44 h58 h59 h63 h64 h117 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u117 Z3136 117) 121) 125)
  have u127 := (R u125 (R u121 (R u117 Z3142 117) 121) 125)
  have u109 := (R u125 (R u121 (R u117 Z3148 117) 121) 125)
  have u93 := (R u125 (R u121 (R u117 Z3149 117) 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2470580 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3178,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z808 1),Z3908,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u63 Z1547 63),(R Z2297 u61 61)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),Z3437,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z958,Z3984,Z958,Z958⟩,Z1758,Z2466⟩,⟨⟨Z463,Z3632,Z463,Z463⟩,⟨(R u71 Z1142 71),(R Z4063 u93 93),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1926,Z2649⟩,⟨⟨(R u6 Z638 6),Z3786,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1348 u59 59),(R Z4163 u126 126),(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2126,(R Z2805 u126 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z3313 u96 96) u126 126) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3926,Z868,Z868⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2343⟩,⟨⟨(R u71 Z310 71),Z3498,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z993,Z4002,Z993,Z993⟩,Z1794,(R u57 Z2502 57)⟩,⟨⟨Z496,Z3665,Z496,Z496⟩,⟨(R u32 Z1178 32),(R Z4083 u93 93),(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u7 Z1973 7),Z2665⟩,⟨⟨(R u70 Z676 70),Z3828,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1416,(R Z2169 u122 122),(R u117 Z2845 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3337,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z896,Z3946,Z896,Z896⟩,Z1693,(R u63 Z2385 63)⟩,⟨⟨(R u1 Z373 1),Z3545,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1065 6),(R Z4023 u109 109),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1828,(R Z2567 u58 58)⟩,⟨⟨Z527,Z3719,Z527,Z527⟩,⟨(R u57 Z1232 57),Z4115,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z2016,Z2687⟩,⟨⟨(R u71 Z717 71),Z3862,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,(R Z2221 u123 123),(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3388,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z926,Z3964,Z926,Z926⟩,Z1724,Z2415⟩,⟨⟨Z433,Z3591,Z433,Z433⟩,⟨(R u70 Z1102 70),Z4042,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1863,(R Z2615 u59 59)⟩,⟨⟨Z575,Z3758,Z575,Z575⟩,⟨Z1312,(R Z4136 u109 109),Z1312,Z1312⟩,Z2059,Z2764⟩,⟨⟨Z761,Z3884,Z761,Z761⟩,Z1500,Z2264,Z3052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3182 u61 61) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z824 65),(R Z3912 u93 93),(R u65 Z824 65),(R u65 Z824 65)⟩,(R u63 Z1553 63),Z2329⟩,⟨⟨(R u7 Z292 7),Z3445,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z973 u28 28),(R Z3988 u93 93),(R Z973 u28 28),(R Z973 u28 28)⟩,Z1769,Z2473⟩,⟨⟨Z472,Z3642,Z472,Z472⟩,⟨(R u71 Z1150 71),(R Z4068 u109 109),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1944 70),Z2653⟩,⟨⟨(R u6 Z647 6),Z3792,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2141 u44 44) u58 58),Z2813⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3318,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z873,Z3932,Z873,Z873⟩,(R u1 Z1647 1),Z2351⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3505,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1000,Z4008,Z1000,Z1000⟩,Z1800,Z2542⟩,⟨⟨Z504,Z3689,Z504,Z504⟩,⟨Z1196,(R (R Z4088 u93 93) u126 126),Z1196,Z1196⟩,(R u7 Z1978 7),Z2675⟩,⟨⟨Z686,Z3832,Z686,Z686⟩,(R Z1423 u96 96),Z2188,Z2862⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z900,Z3950,Z900,Z900⟩,Z1699,Z2389⟩,⟨⟨(R u1 Z382 1),Z3564,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1073 6),Z4028,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1836,Z2586⟩,⟨⟨Z538,Z3733,Z538,Z538⟩,⟨Z1274,Z4120,Z1274,Z1274⟩,Z2023,Z2691⟩,⟨⟨(R u71 Z727 71),Z3868,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1485 32),Z2252,Z2895⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3413,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z933,Z3968,Z933,Z933⟩,Z1733,(R (R Z2434 u109 109) u127 127)⟩,⟨⟨Z442,Z3613,Z442,Z442⟩,⟨(R u7 Z1113 7),Z4048,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u117 Z1884 117),Z2626⟩,⟨⟨Z579,Z3762,Z579,Z579⟩,⟨(R (R Z1320 u89 89) u122 122),Z4141,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u57 Z2067 57),Z2768⟩,⟨⟨Z778,Z3896,Z778,Z778⟩,(R (R (R Z1530 u93 93) u96 96) u126 126),Z2268,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z847,Z3918,Z847,Z847⟩,(R u32 Z1589 32),Z2334⟩,⟨⟨(R u7 Z296 7),Z3469,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z978,Z3994,Z978,Z978⟩,Z1775,Z2483⟩,⟨⟨Z478,Z3652,Z478,Z478⟩,⟨(R u71 Z1156 71),Z4073,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1950 70),Z2657⟩,⟨⟨(R u6 Z653 6),Z3816,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1374 u89 89) u123 123),Z2156,(R u63 Z2824 63)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3322,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,(R Z3936 u126 126),Z880,Z880⟩,(R u1 Z1655 1),Z2368⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3512,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1004,(R Z4012 u126 126),Z1004,Z1004⟩,Z1812,Z2551⟩,⟨⟨Z512,Z3707,Z512,Z512⟩,⟨(R Z1214 u96 96),Z4105,(R Z1214 u96 96),(R Z1214 u96 96)⟩,(R u71 Z1994 71),Z2679⟩,⟨⟨(R u7 Z695 7),Z3839,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1431,(R (R Z2195 u44 44) u59 59),Z2872⟩⟩,⟨⟨⟨Z163,Z3375,Z163,Z163⟩,⟨Z907,Z3956,Z907,Z907⟩,Z1707,(R u63 Z2394 63)⟩,⟨⟨Z391,Z3570,Z391,Z391⟩,⟨(R u70 Z1086 70),Z4033,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1846,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3742,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R (R Z1291 u28 28) u58 58),Z4125,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,Z2034,Z2698⟩,⟨⟨Z735,Z3876,Z735,Z735⟩,Z1490,Z2256,Z2908⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3424,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z942,Z3974,Z942,Z942⟩,Z1744,Z2450⟩,⟨⟨Z448,Z3617,Z448,Z448⟩,⟨(R u7 Z1122 7),Z4053,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1912 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z596,Z3771,Z596,Z596⟩,⟨Z1334,Z4147,Z1334,Z1334⟩,(R u57 Z2076 57),(R Z2777 u53 53)⟩,⟨⟨(R Z791 u96 96),Z3900,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1536 32),Z2272,Z3097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,(R Z3922 u109 109),Z858,Z858⟩,(R u32 (R Z1608 u28 28) 32),Z2339⟩,⟨⟨(R u71 Z302 71),Z3488,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z982,(R Z3998 u109 109),Z982,Z982⟩,Z1783,Z2487⟩,⟨⟨Z487,Z3658,Z487,Z487⟩,⟨Z1170,(R Z4079 u93 93),Z1170,Z1170⟩,(R u7 Z1965 7),Z2661⟩,⟨⟨(R u70 Z668 70),Z3824,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1409,(R Z2165 u105 105),(R u117 Z2836 117)⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,⟨Z889,Z3942,Z889,Z889⟩,(R u65 Z1670 65),(R (R Z2380 u109 109) u126 126)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3519,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R (R Z1051 u69 69) u93 93),(R Z4018 u93 93),(R (R Z1051 u69 69) u93 93),(R (R Z1051 u69 69) u93 93)⟩,(R Z1823 u44 44),(R Z2562 u58 58)⟩,⟨⟨Z521,Z3713,Z521,Z521⟩,⟨(R u57 Z1225 57),Z4110,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z2002 71),Z2683⟩,⟨⟨(R u7 Z703 7),Z3858,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1451 u61 61),Z2214,(R Z2881 u64 64)⟩⟩,⟨⟨⟨Z189,Z3382,Z189,Z189⟩,⟨Z919,Z3960,Z919,Z919⟩,Z1718,(R u63 Z2399 63)⟩,⟨⟨Z421,Z3577,Z421,Z421⟩,⟨(R u70 Z1095 70),Z4038,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1850,Z2600⟩,⟨⟨Z558,Z3750,Z558,Z558⟩,⟨(R (R Z1295 u28 28) u58 58),(R Z4130 u126 126),(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2048,(R u125 (R u117 Z2734 117) 125)⟩,⟨⟨(R u32 Z749 32),Z3880,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1494 32),Z2260,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3432,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z951,Z3980,Z951,Z951⟩,Z1751,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z454,Z3621,Z454,Z454⟩,⟨(R u7 Z1129 7),Z4057,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1921 6),(R Z2645 u123 123)⟩,⟨⟨Z607,Z3780,Z607,Z607⟩,⟨(R (R Z1344 u28 28) u59 59),Z4154,(R (R Z1344 u28 28) u59 59),(R (R Z1344 u28 28) u59 59)⟩,(R u57 Z2083 57),(R u117 Z2785 117)⟩,⟨⟨(R u1 Z800 1),Z3904,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1540 32),Z2277,(R (R Z3101 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z809 1),Z3909,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u63 Z1549 63),(R Z2299 u61 61)⟩,⟨⟨(R u7 Z285 7),Z3439,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z963,Z3985,Z963,Z963⟩,Z1760,Z2467⟩,⟨⟨Z466,Z3633,Z466,Z466⟩,⟨(R u71 Z1144 71),Z4065,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1935 70),Z2650⟩,⟨⟨(R u6 Z641 6),Z3787,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1354,(R Z4165 u126 126),Z1354,Z1354⟩,Z2135,Z2806⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3314 u96 96) u126 126) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z870,Z3927,Z870,Z870⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2345⟩,⟨⟨(R u71 Z311 71),Z3500,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z994,Z4003,Z994,Z994⟩,Z1795,(R u57 Z2503 57)⟩,⟨⟨Z498,Z3666,Z498,Z498⟩,⟨(R u32 Z1181 32),(R Z4084 u93 93),(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u7 Z1974 7),Z2666⟩,⟨⟨(R u70 Z677 70),Z3829,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1417,Z2170,(R Z2857 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3339,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z3947,Z897,Z897⟩,Z1695,Z2386⟩,⟨⟨(R u1 Z376 1),Z3546,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1067 6),Z4024,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1830,Z2579⟩,⟨⟨Z528,Z3721,Z528,Z528⟩,⟨(R u57 Z1234 57),Z4116,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2017,Z2688⟩,⟨⟨(R u71 Z720 71),Z3863,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1482 32),(R (R Z2222 u105 105) u123 123),Z2887⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3390,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z928,Z3965,Z928,Z928⟩,Z1727,(R (R Z2429 u109 109) u127 127)⟩,⟨⟨Z434,Z3593,Z434,Z434⟩,⟨(R u70 Z1103 70),Z4044,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1875 u5 5) u53 53),(R Z2616 u59 59)⟩,⟨⟨Z576,Z3759,Z576,Z576⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4137 u109 109),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z2060,Z2765⟩,⟨⟨Z766,Z3885,Z766,Z766⟩,Z1506,Z2265,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3183 u58 58) u61 61),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z830 65),Z3915,(R u65 Z830 65),(R u65 Z830 65)⟩,(R (R (R Z1582 u93 93) u96 96) u127 127),Z2330⟩,⟨⟨(R u7 Z293 7),Z3446,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z975 u28 28),Z3991,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1772,Z2475⟩,⟨⟨Z473,Z3644,Z473,Z473⟩,⟨(R u71 Z1152 71),Z4069,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1946 70),Z2654⟩,⟨⟨(R u6 Z648 6),Z3810,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1371 u89 89) u123 123),(R Z2142 u58 58),(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3319,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z875,Z3933,Z875,Z875⟩,(R u1 Z1649 1),Z2352⟩,⟨⟨Z315,Z3508,Z315,Z315⟩,⟨Z1001,Z4009,Z1001,Z1001⟩,Z1803,Z2545⟩,⟨⟨Z506,Z3690,Z506,Z506⟩,⟨Z1202,Z4102,Z1202,Z1202⟩,(R u71 Z1988 71),Z2676⟩,⟨⟨(R u7 Z688 7),Z3833,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1424 u96 96),(R (R Z2191 u44 44) u59 59),Z2863⟩⟩,⟨⟨⟨Z141,Z3353,Z141,Z141⟩,⟨Z902,(R Z3951 u93 93),Z902,Z902⟩,Z1701,(R u63 Z2390 63)⟩,⟨⟨(R u1 Z383 1),Z3566,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1074 6),Z4029,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1839,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z548 u28 28),Z3735,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨Z1275,(R Z4121 u126 126),Z1275,Z1275⟩,Z2025,Z2692⟩,⟨⟨(R u71 Z729 71),Z3873,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1486,Z2253,Z2899⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3415,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z935,Z3971,Z935,Z935⟩,Z1736,Z2435⟩,⟨⟨Z443,Z3614,Z443,Z443⟩,⟨(R u7 Z1116 7),(R Z4049 u93 93),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R (R Z1900 u69 69) u109 109),Z2627⟩,⟨⟨Z580,Z3763,Z580,Z580⟩,⟨(R Z1321 u122 122),Z4143,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2070 57),Z2770⟩,⟨⟨(R Z786 u96 96),Z3897,(R Z786 u96 96),(R Z786 u96 96)⟩,(R (R (R Z1531 u93 93) u96 96) u126 126),Z2269,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z849,Z3919,Z849,Z849⟩,(R u32 Z1590 32),Z2335⟩,⟨⟨(R u7 Z297 7),Z3470,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z979,Z3995,Z979,Z979⟩,Z1777,Z2484⟩,⟨⟨Z480,Z3653,Z480,Z480⟩,⟨Z1158,Z4074,Z1158,Z1158⟩,(R u70 Z1951 70),Z2658⟩,⟨⟨Z656,Z3817,Z656,Z656⟩,Z1403,Z2158,(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3323,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z882,Z3939,Z882,Z882⟩,(R u1 Z1656 1),(R (R Z2376 u109 109) u126 126)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3514,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4015,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1820 u44 44),Z2554⟩,⟨⟨Z513,Z3708,Z513,Z513⟩,⟨(R Z1215 u96 96),Z4106,(R Z1215 u96 96),(R Z1215 u96 96)⟩,(R u71 Z1997 71),Z2680⟩,⟨⟨(R u7 Z697 7),Z3840,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1434,(R Z2196 u59 59),Z2875⟩⟩,⟨⟨⟨Z164,Z3376,Z164,Z164⟩,⟨Z911,Z3957,Z911,Z911⟩,Z1710,Z2395⟩,⟨⟨(R u65 Z396 65),Z3572,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1089 70),(R Z4034 u93 93),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1847,(R Z2593 u122 122)⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3743,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R (R Z1292 u28 28) u58 58),Z4126,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,Z2035,Z2699⟩,⟨⟨Z739,Z3877,Z739,Z739⟩,Z1491,Z2257,Z2909⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3425,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z945,(R Z3975 u126 126),Z945,Z945⟩,Z1746,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z450,Z3618,Z450,Z450⟩,⟨(R u7 Z1124 7),(R Z4054 u109 109),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1915 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z599,Z3775,Z599,Z599⟩,⟨Z1336,Z4149,Z1336,Z1336⟩,(R u57 Z2078 57),(R u117 Z2780 117)⟩,⟨⟨Z792,Z3901,Z792,Z792⟩,(R u32 Z1537 32),Z2273,Z3098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 (R (R Z3237 u59 59) u61 61) 63),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3923,Z860,Z860⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2340⟩,⟨⟨(R u71 Z303 71),Z3489,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z987,Z3999,Z987,Z987⟩,Z1784,(R u57 Z2490 57)⟩,⟨⟨Z490,Z3660,Z490,Z490⟩,⟨(R u32 Z1172 32),(R Z4080 u93 93),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u7 Z1967 7),Z2662⟩,⟨⟨(R u70 Z670 70),Z3825,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1410,(R (R Z2166 u105 105) u122 122),Z2838⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3331,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z892,Z3943,Z892,Z892⟩,(R u65 Z1673 65),Z2382⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3521,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z4020,Z1057,Z1057⟩,(R Z1824 u44 44),(R Z2563 u58 58)⟩,⟨⟨Z522,Z3715,Z522,Z522⟩,⟨(R u57 Z1226 57),(R Z4111 u126 126),(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z2003 71),Z2684⟩,⟨⟨(R u7 Z704 7),Z3859,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1452 u61 61),(R (R Z2217 u105 105) u123 123),Z2882⟩⟩,⟨⟨⟨Z190,Z3384,Z190,Z190⟩,⟨Z921,(R Z3961 u109 109),Z921,Z921⟩,Z1720,(R u63 Z2401 63)⟩,⟨⟨Z424,Z3578,Z424,Z424⟩,⟨(R u70 Z1097 70),(R Z4039 u109 109),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1851,Z2601⟩,⟨⟨Z559,Z3753,Z559,Z559⟩,⟨Z1306,(R Z4132 u109 109),Z1306,Z1306⟩,Z2049,(R u125 (R u117 Z2735 117) 125)⟩,⟨⟨(R u32 Z751 32),Z3881,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1496 32),Z2261,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3433,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z952,Z3981,Z952,Z952⟩,Z1752,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z457,Z3623,Z457,Z457⟩,⟨(R u7 Z1130 7),Z4059,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1923 6),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R (R Z630 u69 69) u93 93) u109 109),Z3782,(R (R (R Z630 u69 69) u93 93) u109 109),(R (R (R Z630 u69 69) u93 93) u109 109)⟩,⟨(R (R Z1345 u28 28) u59 59),Z4155,(R (R Z1345 u28 28) u59 59),(R (R Z1345 u28 28) u59 59)⟩,Z2117,(R u117 Z2786 117)⟩,⟨⟨(R u1 Z802 1),Z3905,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u63 (R u32 Z1541 32) 63),Z2280,(R (R Z3102 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z811 1),Z3910,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u63 Z1550 63),(R Z2301 u61 61)⟩,⟨⟨(R u7 Z286 7),Z3441,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z964,Z3986,Z964,Z964⟩,Z1763,Z2469⟩,⟨⟨Z468,Z3635,Z468,Z468⟩,⟨(R u71 Z1146 71),Z4066,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1938 70),Z2651⟩,⟨⟨(R u6 Z642 6),Z3789,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1356,(R (R Z2138 u44 44) u58 58),(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z3315 u96 96) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z871,Z3928,Z871,Z871⟩,Z1640,Z2346⟩,⟨⟨(R u71 Z312 71),Z3501,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z998,Z4004,Z998,Z998⟩,Z1798,(R Z2511 u53 53)⟩,⟨⟨Z500,Z3670,Z500,Z500⟩,⟨Z1186,(R Z4086 u93 93),Z1186,Z1186⟩,(R u7 Z1976 7),Z2667⟩,⟨⟨(R u70 Z679 70),Z3830,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1421,Z2181,Z2859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3341,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z898,Z3948,Z898,Z898⟩,Z1696,Z2387⟩,⟨⟨(R u1 Z377 1),Z3550,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1069 6),Z4025,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1831,Z2580⟩,⟨⟨Z529,Z3722,Z529,Z529⟩,⟨(R u57 Z1235 57),Z4117,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2019,Z2689⟩,⟨⟨(R u71 Z721 71),Z3864,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1483 32),Z2250,Z2893⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3405,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z929,Z3966,Z929,Z929⟩,Z1730,(R (R Z2431 u109 109) u127 127)⟩,⟨⟨Z437,Z3596,Z437,Z437⟩,⟨Z1105,Z4045,Z1105,Z1105⟩,(R (R Z1876 u5 5) u53 53),(R Z2618 u59 59)⟩,⟨⟨Z577,Z3760,Z577,Z577⟩,⟨(R (R Z1318 u89 89) u122 122),(R (R Z4138 u109 109) u126 126),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z2061,Z2766⟩,⟨⟨Z769,Z3886,Z769,Z769⟩,(R (R Z1528 u93 93) u96 96),Z2266,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3184 u58 58) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3916,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R (R Z1583 u93 93) u96 96) u127 127),Z2331⟩,⟨⟨(R u7 Z294 7),Z3458,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z976 u28 28),Z3992,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1773,Z2477⟩,⟨⟨Z474,Z3645,Z474,Z474⟩,⟨(R u71 Z1153 71),Z4070,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1947 70),Z2655⟩,⟨⟨(R u6 Z650 6),Z3811,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2143 u44 44) u58 58),(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3320,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3934,Z876,Z876⟩,(R u1 Z1650 1),Z2353⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3509,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1002,Z4010,Z1002,Z1002⟩,Z1806,Z2547⟩,⟨⟨Z507,Z3692,Z507,Z507⟩,⟨(R Z1210 u96 96),Z4103,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u71 Z1991 71),Z2677⟩,⟨⟨(R u7 Z691 7),Z3835,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1426 u96 96),(R (R Z2193 u44 44) u59 59),Z2866⟩⟩,⟨⟨⟨Z161,Z3372,Z161,Z161⟩,⟨Z903,(R Z3952 u93 93),Z903,Z903⟩,Z1704,(R u63 Z2392 63)⟩,⟨⟨(R u1 Z385 1),Z3568,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1076 6),(R Z4030 u126 126),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1840,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3737,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨Z1277,(R Z4123 u109 109),Z1277,Z1277⟩,Z2028,Z2693⟩,⟨⟨(R u71 Z730 71),Z3874,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1487,Z2254,Z2906⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3417,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z937,Z3972,Z937,Z937⟩,Z1741,Z2437⟩,⟨⟨Z446,Z3615,Z446,Z446⟩,⟨(R u7 Z1118 7),Z4051,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1905,Z2630⟩,⟨⟨Z584,Z3764,Z584,Z584⟩,⟨Z1322,Z4144,Z1322,Z1322⟩,(R u57 Z2072 57),Z2771⟩,⟨⟨(R Z789 u96 96),Z3898,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1534,Z2270,Z3095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3920,Z854,Z854⟩,(R u32 Z1595 32),Z2336⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3472,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z980,Z3996,Z980,Z980⟩,Z1778,Z2485⟩,⟨⟨Z481,Z3654,Z481,Z481⟩,⟨Z1163,(R Z4075 u126 126),Z1163,Z1163⟩,Z1958,Z2659⟩,⟨⟨(R u70 Z664 70),Z3818,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1404,Z2161,(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3324,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z884,Z3940,Z884,Z884⟩,(R u1 Z1659 1),(R (R Z2378 u109 109) u126 126)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3515,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1037 117),Z4016,(R u117 Z1037 117),(R u117 Z1037 117)⟩,(R Z1821 u44 44),Z2557⟩,⟨⟨Z516,Z3710,Z516,Z516⟩,⟨(R u57 Z1220 57),Z4107,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z1999 71),Z2681⟩,⟨⟨(R u7 Z700 7),Z3841,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1440,Z2201,Z2878⟩⟩,⟨⟨⟨Z187,Z3378,Z187,Z187⟩,⟨Z913,Z3958,Z913,Z913⟩,Z1715,(R u63 Z2396 63)⟩,⟨⟨(R u65 Z399 65),Z3574,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1091 70),Z4036,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1848,Z2594⟩,⟨⟨Z556,Z3746,Z556,Z556⟩,⟨(R (R Z1293 u28 28) u58 58),Z4128,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z2043,(R u125 (R u117 Z2728 117) 125)⟩,⟨⟨(R u32 Z745 32),Z3878,(R u32 Z745 32),(R u32 Z745 32)⟩,(R u32 Z1492 32),Z2258,Z2910⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3427,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z947,(R Z3976 u126 126),Z947,Z947⟩,Z1748,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z451,Z3619,Z451,Z451⟩,⟨(R u7 Z1126 7),Z4055,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1918 6),(R Z2643 u113 113)⟩,⟨⟨(R Z601 u5 5),Z3776,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1339,Z4150,Z1339,Z1339⟩,(R u57 Z2080 57),(R u117 Z2782 117)⟩,⟨⟨(R u1 Z795 1),Z3902,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u63 (R u32 Z1538 32) 63),Z2274,(R (R Z3099 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3307,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3924,Z863,Z863⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),Z2341⟩,⟨⟨(R u71 Z308 71),Z3491,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z988,Z4000,Z988,Z988⟩,Z1786,(R u57 Z2496 57)⟩,⟨⟨Z493,Z3661,Z493,Z493⟩,⟨(R u32 Z1174 32),(R (R Z4081 u93 93) u109 109),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1968 7),Z2663⟩,⟨⟨(R u70 Z673 70),Z3826,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1411,(R (R Z2167 u105 105) u122 122),Z2839⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3333,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z894,Z3944,Z894,Z894⟩,(R u65 Z1679 65),Z2383⟩,⟨⟨Z368,Z3524,Z368,Z368⟩,⟨(R u6 Z1060 6),Z4021,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1825 u44 44),(R Z2565 u58 58)⟩,⟨⟨Z525,Z3716,Z525,Z525⟩,⟨(R u57 Z1229 57),Z4113,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z2004 71),Z2685⟩,⟨⟨(R u7 Z706 7),Z3860,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1453 u61 61),(R (R Z2219 u105 105) u123 123),(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3385,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z924,(R Z3962 u109 109),Z924,Z924⟩,Z1721,Z2404⟩,⟨⟨Z425,Z3579,Z425,Z425⟩,⟨(R u70 Z1099 70),Z4040,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1852,Z2607⟩,⟨⟨Z560,Z3756,Z560,Z560⟩,⟨Z1307,(R Z4133 u109 109),Z1307,Z1307⟩,Z2051,(R u117 (R Z2749 u113 113) 117)⟩,⟨⟨(R u32 Z755 32),Z3882,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1497 32),Z2262,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3434,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z954,Z3982,Z954,Z954⟩,Z1754,Z2463⟩,⟨⟨Z459,Z3627,Z459,Z459⟩,⟨Z1132,Z4060,Z1132,Z1132⟩,(R u6 Z1924 6),Z2647⟩,⟨⟨Z633,Z3783,Z633,Z633⟩,⟨(R (R Z1346 u28 28) u59 59),(R Z4156 u126 126),(R (R Z1346 u28 28) u59 59),(R (R Z1346 u28 28) u59 59)⟩,Z2122,Z2791⟩,⟨⟨(R u1 Z804 1),Z3906,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u63 (R u32 Z1543 32) 63),Z2283,(R Z3103 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z821 65),(R Z3911 u93 93),(R u65 Z821 65),(R u65 Z821 65)⟩,(R u63 Z1552 63),(R Z2302 u61 61)⟩,⟨⟨(R u7 Z287 7),Z3443,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z972 u28 28),(R Z3987 u93 93),(R Z972 u28 28),(R Z972 u28 28)⟩,Z1768,Z2471⟩,⟨⟨Z469,Z3641,Z469,Z469⟩,⟨(R u71 Z1148 71),Z4067,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1940 70),Z2652⟩,⟨⟨(R u6 Z644 6),Z3791,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1365,(R (R Z2140 u44 44) u58 58),Z2812⟩⟩,⟨⟨⟨Z35,Z3317,Z35,Z35⟩,⟨Z872,Z3931,Z872,Z872⟩,(R u1 Z1644 1),Z2348⟩,⟨⟨(R u71 Z313 71),Z3503,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z999,Z4007,Z999,Z999⟩,Z1799,Z2541⟩,⟨⟨Z503,Z3675,Z503,Z503⟩,⟨Z1193,(R Z4087 u93 93),Z1193,Z1193⟩,(R u7 Z1977 7),Z2674⟩,⟨⟨Z682,Z3831,Z682,Z682⟩,(R Z1422 u96 96),Z2185,Z2860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z899,Z3949,Z899,Z899⟩,Z1698,(R u63 Z2388 63)⟩,⟨⟨(R u1 Z379 1),Z3563,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1071 6),Z4026,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1835,Z2583⟩,⟨⟨Z532,Z3724,Z532,Z532⟩,⟨Z1269,Z4119,Z1269,Z1269⟩,Z2022,Z2690⟩,⟨⟨(R u71 Z726 71),Z3866,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1484 32),Z2251,Z2894⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3412,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z931,Z3967,Z931,Z931⟩,Z1731,(R (R Z2432 u109 109) u127 127)⟩,⟨⟨Z440,Z3602,Z440,Z440⟩,⟨Z1110,(R Z4046 u126 126),Z1110,Z1110⟩,(R (R Z1878 u5 5) u53 53),(R Z2619 u59 59)⟩,⟨⟨Z578,Z3761,Z578,Z578⟩,⟨(R (R Z1319 u89 89) u122 122),Z4140,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2063,Z2767⟩,⟨⟨Z772,Z3895,Z772,Z772⟩,(R (R (R Z1529 u93 93) u96 96) u126 126),Z2267,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u63 Z3231 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z845,Z3917,Z845,Z845⟩,(R (R (R Z1584 u93 93) u96 96) u127 127),Z2332⟩,⟨⟨(R u7 Z295 7),Z3467,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z977 u28 28),Z3993,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1774,Z2482⟩,⟨⟨Z477,Z3651,Z477,Z477⟩,⟨(R u71 Z1155 71),Z4071,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1949 70),Z2656⟩,⟨⟨(R u6 Z651 6),Z3813,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1373 u123 123),Z2154,(R u63 Z2823 63)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3321,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,(R Z3935 u126 126),Z878,Z878⟩,(R u1 Z1653 1),Z2366⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3510,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1003,(R Z4011 u126 126),Z1003,Z1003⟩,Z1811,Z2548⟩,⟨⟨Z510,Z3696,Z510,Z510⟩,⟨(R Z1213 u96 96),(R Z4104 u109 109),(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u71 Z1993 71),Z2678⟩,⟨⟨(R u7 Z694 7),Z3837,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1427 u96 96),(R (R Z2194 u44 44) u59 59),Z2869⟩⟩,⟨⟨⟨Z162,Z3373,Z162,Z162⟩,⟨Z905,Z3955,Z905,Z905⟩,Z1705,Z2393⟩,⟨⟨(R u1 Z386 1),Z3569,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1077 6),Z4032,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1841,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3739,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨Z1286,Z4124,Z1286,Z1286⟩,Z2033,Z2696⟩,⟨⟨(R u71 Z732 71),Z3875,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1488,Z2255,Z2907⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3422,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z939,Z3973,Z939,Z939⟩,Z1742,Z2439⟩,⟨⟨Z447,Z3616,Z447,Z447⟩,⟨(R u7 Z1120 7),Z4052,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1909 6),Z2639⟩,⟨⟨Z590,Z3769,Z590,Z590⟩,⟨Z1333,(R Z4145 u126 126),Z1333,Z1333⟩,(R u57 Z2074 57),(R Z2776 u53 53)⟩,⟨⟨(R Z790 u96 96),Z3899,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1535 32),Z2271,Z3096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,(R Z3921 u109 109),Z856,Z856⟩,(R u32 Z1601 32),Z2337⟩,⟨⟨(R u71 Z301 71),Z3475,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z981,(R Z3997 u109 109),Z981,Z981⟩,Z1780,Z2486⟩,⟨⟨Z484,Z3656,Z484,Z484⟩,⟨(R u32 Z1168 32),(R Z4078 u93 93),(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1962 7),Z2660⟩,⟨⟨(R u70 Z667 70),Z3823,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1405,(R (R Z2164 u105 105) u122 122),(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3327,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z886,Z3941,Z886,Z886⟩,Z1661,(R (R Z2379 u109 109) u126 126)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3517,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1043 117),Z4017,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1822,Z2560⟩,⟨⟨Z519,Z3712,Z519,Z519⟩,⟨(R u57 Z1223 57),Z4109,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z2000 71),Z2682⟩,⟨⟨(R u7 Z701 7),Z3854,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1450 u61 61),Z2205,(R Z2880 u64 64)⟩⟩,⟨⟨⟨Z188,Z3380,Z188,Z188⟩,⟨Z916,Z3959,Z916,Z916⟩,Z1716,(R u63 Z2398 63)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3575,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1093 70),Z4037,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1849,Z2595⟩,⟨⟨Z557,Z3749,Z557,Z557⟩,⟨(R Z1294 u58 58),Z4129,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2045,(R u117 Z2729 117)⟩,⟨⟨Z746,Z3879,Z746,Z746⟩,(R u32 Z1493 32),Z2259,Z2911⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3430,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z950,Z3979,Z950,Z950⟩,Z1749,(R Z2459 u64 64)⟩,⟨⟨Z453,Z3620,Z453,Z453⟩,⟨(R u7 Z1127 7),Z4056,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1920 6),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z602 u5 5),Z3778,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1343 u28 28),(R Z4151 u126 126),(R Z1343 u28 28),(R Z1343 u28 28)⟩,(R u57 Z2081 57),(R u117 Z2783 117)⟩,⟨⟨(R u1 Z798 1),Z3903,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1539 32),Z2275,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3312 u96 96) u126 126) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3925,Z866,Z866⟩,(R (R u32 Z1611 32) u64 64),Z2342⟩,⟨⟨(R u71 Z309 71),Z3495,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z989,Z4001,Z989,Z989⟩,Z1789,(R u57 Z2497 57)⟩,⟨⟨Z495,Z3663,Z495,Z495⟩,⟨Z1176,(R Z4082 u93 93),Z1176,Z1176⟩,(R u7 Z1971 7),Z2664⟩,⟨⟨(R u70 Z674 70),Z3827,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1415,(R (R Z2168 u105 105) u122 122),(R u117 Z2844 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3335,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z895,Z3945,Z895,Z895⟩,(R (R Z1687 u105 105) u113 113),Z2384⟩,⟨⟨(R u1 Z370 1),Z3540,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1063 6),Z4022,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1826,(R Z2566 u58 58)⟩,⟨⟨Z526,Z3718,Z526,Z526⟩,⟨(R u57 Z1231 57),(R Z4114 u109 109),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z2011,Z2686⟩,⟨⟨Z709,Z3861,Z709,Z709⟩,(R Z1454 u61 61),(R (R Z2220 u105 105) u123 123),(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3386,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z925,Z3963,Z925,Z925⟩,Z1722,Z2413⟩,⟨⟨Z431,Z3589,Z431,Z431⟩,⟨(R u70 Z1100 70),Z4041,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1857,Z2613⟩,⟨⟨Z574,Z3757,Z574,Z574⟩,⟨Z1309,(R Z4134 u109 109),Z1309,Z1309⟩,Z2054,Z2753⟩,⟨⟨(R u32 Z758 32),Z3883,(R u32 Z758 32),(R u32 Z758 32)⟩,Z1499,Z2263,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3436,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z957,Z3983,Z957,Z957⟩,Z1757,Z2464⟩,⟨⟨Z460,Z3629,Z460,Z460⟩,⟨(R u71 Z1139 71),(R Z4061 u126 126),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1925 6),Z2648⟩,⟨⟨(R u6 Z635 6),Z3784,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1347 u28 28) u59 59),Z4162,(R (R Z1347 u28 28) u59 59),(R (R Z1347 u28 28) u59 59)⟩,Z2124,Z2792⟩,⟨⟨(R u1 Z806 1),Z3907,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u63 (R u32 Z1544 32) 63),Z2289,(R Z3104 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470580 ok2470580)
