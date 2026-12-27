import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2477709 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 14630920282) (lf 1204357) (lf 1204357)) (lf 101716973625493) (lf 12544200349672429731908) (lf 1693419988264484952)) (node (node (lf 46732801187861) (lf 125357211287616) (lf 46732801187861) (lf 46732801187861)) (lf 9150418326558640242840) (lf 9224362949183415074970) (lf 1148555359906676926)) (node (lf 2214830107) (lf 7084410014100092207262) (lf 1843297) (lf 3522871)) (node (lf 1026915284316102788) (lf 1486237360290627659) (lf 16712016101) (lf 3473785))) (node (node (node (lf 6198790635083801870468) (lf 116558433779736) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 100617327796375) (lf 14967054487) (lf 1040507)) (node (node (lf 7822230220957683957892) (lf 136354475212896) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 68723570810909) (lf 68725718556749) (lf 3219847)) (node (lf 12684861589) (lf 106115691389089) (lf 123710025212065) (lf 3195211)) (node (lf 101716705222823) (lf 13758980293) (lf 8389501029) (lf 3473791))) (node (node (node (lf 148439304486928) (lf 138549740404776) (lf 148439304486928) (lf 148439304486928)) (lf 66524279136281) (lf 16711950553) (lf 141304224768237)) (node (lf 1253401) (lf 139101174472877) (lf 139103053717661) (lf 3162383)) (node (lf 10671579287) (lf 14161584323) (lf 1876195) (lf 3375457)) (node (lf 12684992677) (lf 14966989007) (lf 909391) (lf 16644087928))) (node (node (node (lf 1187977) (lf 123157516910646) (lf 1187977) (lf 1187977)) (lf 106115288719513) (lf 52233044189259) (lf 14093884496544365527102)) (node (lf 7969714099905612644488) (lf 106115691405495) (lf 15101321435) (lf 3178785)) (node (lf 123705863954585) (lf 14295867589) (lf 1062977070778040484) (lf 3285391)) (node (lf 797232803100295312) (lf 14698586323) (lf 1007735) (lf 17046757502)))) (node (node (node (node (lf 1597587) (lf 15302008932) (lf 1597587) (lf 1597587)) (lf 846777897163571348) (lf 12544200349672429617172) (lf 1693419987324829752)) (node (node (lf 99516071190675) (lf 119860995244116) (lf 99516071190675) (lf 99516071190675)) (lf 103916399648923) (lf 53332555817037) (lf 141304358969569)) (node (lf 6241394717) (lf 9371810785588483047582) (lf 53332555800657) (lf 3277119)) (node (lf 11745435815) (lf 120410416439491) (lf 16712016041) (lf 3219847))) (node (node (node (lf 1286289) (lf 136349643374616) (lf 1286289) (lf 1286289)) (lf 828762948696850582) (lf 14899937430) (lf 16980599003)) (node (node (lf 152834129723415) (lf 138553766936676) (lf 152834129723415) (lf 152834129723415)) (lf 106115557187765) (lf 139103322218715) (lf 3482023)) (node (lf 1302559) (lf 106115557171377) (lf 141302345490641) (lf 3375445)) (node (lf 128104984289445) (lf 14832771277) (lf 7315693645) (lf 1089553))) (node (node (node (lf 1302663) (lf 105565196386356) (lf 1302663) (lf 1302663)) (lf 31339638497305) (lf 16711884953) (lf 141304224653501)) (node (lf 84628054252200188107194376) (lf 7084401006900703232156) (lf 9298167940976811278492) (lf 3293455)) (node (lf 14966579351) (lf 1017928978064244931) (lf 1603340847951945796) (lf 3514795)) (node (lf 11879702695) (lf 16040845519) (lf 17114718383) (lf 10201653272))) (node (node (node (lf 10134659219) (lf 139650191573046) (lf 10134659219) (lf 10134659219)) (lf 136901614297241) (lf 104576584825608357357961290) (lf 141304358985951)) (node (lf 7969822190145161560200) (lf 106115691372719) (lf 17114603743) (lf 3506473)) (node (lf 123708011454621) (lf 8412670172895966150788) (lf 15638225063) (lf 3457393)) (node (lf 12148170899) (lf 1728707) (lf 2056419) (lf 11275477032)))) (node (node (node (node (lf 1351813) (lf 16912621692) (lf 1351813) (lf 1351813)) (lf 1499191) (lf 121510330671253) (lf 140754200363192)) (node (node (lf 117110136283283) (lf 138552693194836) (lf 117110136283283) (lf 117110136283283)) (lf 9224227824150620029082) (lf 51133398294557) (lf 141304224751809)) (node (lf 85837127663781805736280084) (lf 35738221944865) (lf 12986944728738600517712) (lf 3408193)) (node (lf 1384489) (lf 6241755211) (lf 15638241449) (lf 3441021))) (node (node (node (lf 1417349) (lf 100066832859176) (lf 1417349) (lf 1417349)) (lf 35737953558581) (lf 53332287332377) (lf 16846119099)) (node (node (lf 10268893331) (lf 139654889193596) (lf 10268893331) (lf 10268893331)) (lf 103916399665325) (lf 139103053766861) (lf 3178761)) (node (lf 4228112411) (lf 141300197728417) (lf 123709890896033) (lf 3490133)) (node (lf 6789194545579406164104) (lf 15906611405) (lf 139104127590573) (lf 12080685108))) (node (node (node (lf 1695903) (lf 125356405981236) (lf 1695903) (lf 1695903)) (lf 66524816023593) (lf 16711885013) (lf 1153060609606910140)) (node (lf 88520954929289) (lf 1564735) (lf 53332690034767) (lf 3375385)) (node (lf 53328528793625) (lf 178127595208773) (lf 195720318328900) (lf 3424613)) (node (lf 16040452263) (lf 12396644407632502292496) (lf 7449747505) (lf 1523847))) (node (node (node (lf 12013723795) (lf 15033909344) (lf 12013723795) (lf 12013723795)) (lf 101716973658265) (lf 122610379350171) (lf 140204578824415)) (node (lf 102815008792731) (lf 140200686117023) (lf 14967070927) (lf 3391797)) (node (lf 8265006124671624773776) (lf 118761216049288) (lf 15571108006) (lf 3359091)) (node (lf 837769598330101906) (lf 1744981) (lf 1859763) (lf 12215001142)))) (node (node (node (node (lf 1368199) (lf 98966247473176) (lf 1368199) (lf 1368199)) (lf 11437512784544570728470) (lf 972894631594852500) (lf 2056315)) (node (node (lf 117110136348821) (lf 136354072559706) (lf 117110136348821) (lf 117110136348821)) (lf 1548349) (lf 68725987057749) (lf 1157564759124410560)) (node (lf 14832345243) (lf 11806208974138999439392) (lf 12986944727638820388896) (lf 3178821)) (node (lf 97318121824421) (lf 7315529805) (lf 1941613) (lf 3359103))) (node (node (node (lf 1679533) (lf 119858042454056) (lf 1679533) (lf 1679533)) (lf 35737953558569) (lf 1777877) (lf 1711436586065690716)) (node (lf 10671546515) (lf 139100906021021) (lf 123709890928797) (lf 3244301)) (node (lf 10805829787) (lf 9445602264933595480224) (lf 9445746397716005191840) (lf 3440987)) (node (lf 8560118009301034107016) (lf 6375989323) (lf 138554371571884) (lf 14228168788))) (node (node (node (lf 139273) (lf 12483739702) (lf 139273) (lf 139273)) (lf 101717107974313) (lf 15101272217) (lf 2089087)) (node (lf 119307817394325) (lf 69823216672799) (lf 69825498701855) (lf 3522841)) (node (lf 53330676293661) (lf 15369543875) (lf 125909316706469) (lf 3359083)) (node (lf 1369129474381381648) (lf 1008921229322190992) (lf 13577299093589848621104) (lf 15033491552))) (node (node (node (lf 1220629) (lf 17047175294) (lf 1220629) (lf 1220629)) (lf 136902151184553) (lf 9224371956933029675210) (lf 1153061709118554334)) (node (lf 120409073901723) (lf 140200551866543) (lf 140202699612319) (lf 3522869)) (node (lf 125905692598437) (lf 1044953874766004360) (lf 8121032805) (lf 3375481)) (node (lf 1387141674337476628) (lf 46734814781461) (lf 8121147447) (lf 12886089792))))) (node (node (node (node (node (lf 1597573) (lf 15033171985) (lf 1597573) (lf 1597573)) (lf 103915996881045) (lf 12544200349672429731860) (lf 1693419988264484920)) (node (node (lf 1243022086335823893) (lf 136352327729216) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 9150449853405433495704) (lf 9224371956382669815962) (lf 141304359002361)) (node (lf 1946378261) (lf 9371810785588751548590) (lf 53332690051161) (lf 3178813)) (node (lf 1026919682362613892) (lf 113813212455107) (lf 1908965) (lf 3506553))) (node (node (node (lf 237585) (lf 119856968712216) (lf 237585) (lf 237585)) (lf 105015642742935) (lf 14899937490) (lf 8523833435)) (node (node (lf 7822230220957885309060) (lf 138553498501216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 1423172670715232284) (lf 68725718556701) (lf 3350935)) (node (lf 14832345237) (lf 141300197744825) (lf 123710025179345) (lf 3342667)) (node (lf 97318121824393) (lf 14832738507) (lf 7315693645) (lf 3506559))) (node (node (node (lf 1302673) (lf 139649252048936) (lf 1302673) (lf 1302673)) (lf 35737953542185) (lf 15101272217) (lf 141304224768221)) (node (lf 18143619768341) (lf 139101174472861) (lf 9298167940976811344076) (lf 3211535)) (node (lf 12819095707) (lf 15235326147) (lf 15369789635) (lf 3408225)) (node (lf 15906218149) (lf 16040730831) (lf 8523735119) (lf 16912523388))) (node (node (node (lf 1319057) (lf 125356540198966) (lf 1319057) (lf 1319057)) (lf 136902151184567) (lf 51133398278219) (lf 14093884494345342271550)) (node (lf 7969822190145161576596) (lf 106115691405487) (lf 123710025195727) (lf 3408169)) (node (lf 123708011454623) (lf 15369609413) (lf 1044961022799544484) (lf 3375473)) (node (lf 864788446912544912) (lf 14295916739) (lf 974931) (lf 10200743953)))) (node (node (node (node (lf 106662426886276) (lf 16643981329) (lf 106662426886276) (lf 106662426886276)) (lf 828761849185206420) (lf 121510599237829) (lf 141303956185273)) (node (node (lf 117108257235091) (lf 123159530176596) (lf 117108257235091) (lf 117108257235091)) (lf 105015911276699) (lf 68725987057755) (lf 141304358969537)) (node (lf 4093878293) (lf 9371806279240076607646) (lf 53332555800609) (lf 3309887)) (node (lf 12282306727) (lf 113263389532354) (lf 1908905) (lf 3375485))) (node (node (node (lf 1417361) (lf 138548666662936) (lf 1417361) (lf 1417361)) (lf 855785096552431766) (lf 14899888278) (lf 16980598971)) (node (node (lf 152835740385303) (lf 139653278580836) (lf 152835740385303) (lf 152835740385303)) (lf 106115557187757) (lf 121510733455565) (lf 3514795)) (node (lf 2214846491) (lf 106115557171361) (lf 123710025113761) (lf 3391829)) (node (lf 101716168319113) (lf 15906513101) (lf 8389501005) (lf 1187973))) (node (node (node (lf 1433735) (lf 116560312827956) (lf 1433735) (lf 1433735)) (lf 66524279119913) (lf 15101272277) (lf 141304224522429)) (node (lf 88520954929301) (lf 9298023808194401632412) (lf 9298154428528259072156) (lf 3326223)) (node (lf 14966841503) (lf 1613893) (lf 195720318353509) (lf 3539297)) (node (lf 12819243183) (lf 1712209) (lf 139654017433774) (lf 11275395112))) (node (node (node (lf 10403094675) (lf 12886425664) (lf 10403094675) (lf 10403094675)) (lf 106115288703145) (lf 104576584825608357357961242) (lf 141304358887647)) (node (lf 1269787) (lf 106115691372703) (lf 15101321375) (lf 3522857)) (node (lf 123708011454617) (lf 15638077637) (lf 16040927399) (lf 3482023)) (node (lf 12550856883) (lf 1728659) (lf 2056403) (lf 12080021521)))) (node (node (node (node (lf 1613957) (lf 17046683665) (lf 1613957) (lf 1613957)) (lf 1396180759832100919) (lf 990910679573217476) (lf 140754200232120)) (node (node (lf 99516339658901) (lf 139652204838996) (lf 99516339658901) (lf 99516339658901)) (lf 1126004373065261210) (lf 68725718605901) (lf 141304224555201)) (node (lf 10805813403) (lf 11806208975238779568176) (lf 12986944728738600517664) (lf 3440961)) (node (lf 1333122668064800809) (lf 7315497035) (lf 16712016041) (lf 3473789))) (node (node (node (lf 1679493) (lf 12483625000) (lf 1679493) (lf 1679493)) (lf 31339772813353) (lf 66526426865689) (lf 1144052860663316666)) (node (lf 100615985504407) (lf 103916399665309) (lf 139103053766813) (lf 3227913)) (node (lf 4228112407) (lf 7121298999747529801888) (lf 141302345441441) (lf 3539285)) (node (lf 8560118009301034123428) (lf 5436465227) (lf 138554371768524) (lf 12214902838))) (node (node (node (lf 1695919) (lf 136351522422836) (lf 1695919) (lf 1695919)) (lf 66524816023577) (lf 14564368537) (lf 1153060609606779068)) (node (lf 101715631349911) (lf 35738356211743) (lf 69825498701915) (lf 3408153)) (node (lf 53330676293663) (lf 1459221260487196741) (lf 130307766132963) (lf 3457381)) (node (lf 16040583343) (lf 14027448525) (lf 7047094321) (lf 12886007872))) (node (node (node (lf 12013756563) (lf 15302344804) (lf 12013756563) (lf 12013756563)) (lf 136901614280873) (lf 121510733439131) (lf 140204578824383)) (node (lf 102814874558611) (lf 105015911309487) (lf 17114587355) (lf 3424565)) (node (lf 8265006124671624741008) (lf 127557309071496) (lf 15973810342) (lf 3391859)) (node (lf 1482805) (lf 48933972369477) (lf 1728691) (lf 1523729)))) (node (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (lf 105015777091751) (lf 990909030104334484) (lf 8523849851)) (node (node (lf 6641530511650192507012) (lf 138553095848026) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 35738221977629) (lf 53332555767837) (lf 1157564759124213952)) (node (lf 10805813397) (lf 106115691421881) (lf 123710025212121) (lf 3227973)) (node (lf 101716168335525) (lf 7315497029) (lf 893029) (lf 3383707))) (node (node (node (lf 918828892453732484) (lf 123156577386536) (lf 918828892453732484) (lf 918828892453732484)) (lf 35737953558553) (lf 16711885013) (lf 1711436586065690684)) (node (lf 12282159251) (lf 106115557138605) (lf 139103322218701) (lf 3260685)) (node (lf 10805829783) (lf 9445602264933327044768) (lf 9445746397716005126304) (lf 3178845)) (node (lf 11879686309) (lf 7449731147) (lf 1135037413527748780) (lf 14630821978))) (node (node (node (lf 270353) (lf 105565330604086) (lf 270353) (lf 270353)) (lf 101717107974297) (lf 136904298930329) (lf 14093884496544902529118)) (node (lf 119307280490633) (lf 1432179870104207390) (lf 69825364451407) (lf 3195163)) (node (lf 53330676293657) (lf 117111747289283) (lf 128108474179749) (lf 3391851)) (node (lf 106114751783085) (lf 1728595) (lf 1657385143260282928) (lf 15301927012))) (node (node (node (lf 29139004497941) (lf 116561118134336) (lf 29139004497941) (lf 29139004497941)) (lf 136902151184537) (lf 8191345281055680184474) (lf 1153061709118554302)) (node (lf 120409073868947) (lf 140200551866527) (lf 17114587343) (lf 3359031)) (node (lf 125906229469349) (lf 1663051) (lf 7047258153) (lf 3408249)) (node (lf 169328549208084) (lf 51133264076869) (lf 8523800631) (lf 14227767313))))) (node (node (node (node (node (lf 1204359) (lf 15033573472) (lf 1204359) (lf 1204359)) (lf 6936804533563976614036) (lf 12544182333624451366932) (lf 1693419988264353848)) (node (node (lf 1243039680132513813) (lf 138551351017536) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 9150449853405299277976) (lf 1810525) (lf 141304359002337)) (node (lf 4093878299) (lf 9371810785588751548574) (lf 53332690051153) (lf 3277117)) (node (lf 1026919682631049348) (lf 120410416455883) (lf 15638241449) (lf 3539321))) (node (node (node (lf 630801) (lf 123155503644696) (lf 630801) (lf 630801)) (lf 855785096552530086) (lf 122060287918230) (lf 1007707)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 1423205656265465884) (lf 105181121517887267174711324) (lf 3416479)) (node (lf 14832607389) (lf 106115691323553) (lf 141302345490649) (lf 3178833)) (node (lf 101716168335497) (lf 15906480331) (lf 8389501005) (lf 3539327))) (node (node (node (lf 1433745) (lf 100067638165556) (lf 1433745) (lf 1433745)) (lf 35737953542169) (lf 2040025) (lf 139105067180253)) (node (lf 84628054252200188107210772) (lf 139100905971885) (lf 8265136760400524181660) (lf 3244303)) (node (lf 14966579355) (lf 14161633475) (lf 1859779) (lf 3440993)) (node (lf 15906349229) (lf 14966972619) (lf 8523735119) (lf 17046741118))) (node (node (node (lf 1450129) (lf 136351656640566) (lf 1450129) (lf 1450129)) (lf 101717107875993) (lf 52232909905995) (lf 115457101795695841518534718)) (node (lf 7969822186296669536392) (lf 106115691405471) (lf 140202833862875) (lf 3424553)) (node (lf 106113677893785) (lf 15369674949) (lf 1062975421309026468) (lf 3408241)) (node (lf 12282405043) (lf 14295916691) (lf 1007699) (lf 10201735192)))) (node (node (node (node (lf 1122437) (lf 16644186232) (lf 1122437) (lf 1122437)) (lf 846776247694688404) (lf 121510599237781) (lf 141303956054201)) (node (node (lf 99516339626131) (lf 125358553464916) (lf 99516339626131) (lf 99516339626131)) (lf 855787295844221082) (lf 53332555816989) (lf 141304358772929)) (node (lf 6241361941) (lf 1581121) (lf 53332555735073) (lf 3350935)) (node (lf 12282355879) (lf 119860593524939) (lf 16712016101) (lf 3391869))) (node (node (node (lf 1679505) (lf 139648178307096) (lf 1679505) (lf 1679505)) (lf 855784546461073558) (lf 1777753) (lf 17114816731)) (node (node (lf 87421443301523) (lf 138555109113976) (lf 87421443301523) (lf 87421443301523)) (lf 106115557187741) (lf 139103053766869) (lf 3547567)) (node (lf 4228128799) (lf 141300197728441) (lf 141302345490593) (lf 3424597)) (node (lf 128105521160357) (lf 14832738501) (lf 68726792429645) (lf 10201636888))) (node (node (node (lf 1695879) (lf 119858847760436) (lf 1695879) (lf 1695879)) (lf 66524279119897) (lf 136904298930389) (lf 139104127525053)) (node (lf 84122774184073) (lf 9298010295745849426076) (lf 9298167940976408625308) (lf 3227925)) (node (lf 1318945) (lf 55531042086981) (lf 1603340847951945796) (lf 3375461)) (node (lf 16040468655) (lf 6510223439) (lf 7449976937) (lf 12080701492))) (node (node (node (lf 12013707411) (lf 14228602964) (lf 12013707411) (lf 12013707411)) (lf 106115288703129) (lf 122610379350227) (lf 141304358887615)) (node (lf 155033153011739) (lf 140200686117047) (lf 140202833862863) (lf 3211569)) (node (lf 7084274890716363292816) (lf 15638143173) (lf 15973810402) (lf 3506545)) (node (lf 12282388627) (lf 14698569923) (lf 2056371) (lf 12080783412)))) (node (node (node (node (lf 1122439) (lf 17046839422) (lf 1122439) (lf 1122439)) (lf 11437512784544570728470) (lf 8117540287063797563540) (lf 136904768684216)) (node (node (lf 117108525703317) (lf 123159932829786) (lf 117108525703317) (lf 117108525703317)) (lf 1126003273486450842) (lf 68725718605853) (lf 141303956119745)) (node (lf 10537361557) (lf 11806208975238779568160) (lf 12986944728738600452128) (lf 3522881)) (node (lf 1333122667527872520) (lf 5436448837) (lf 8255299693) (lf 3506557))) (node (node (node (lf 1417373) (lf 105564391079976) (lf 1417373) (lf 1417373)) (lf 31339772813337) (lf 66526963769369) (lf 2072701)) (node (lf 10671562903) (lf 139100906021045) (lf 123709890928845) (lf 3178765)) (node (lf 6375596055) (lf 9445602264933595545776) (lf 9445746397716005191888) (lf 3359067)) (node (lf 8560118005452542083208) (lf 6376005711) (lf 138554371768492) (lf 1523845))) (node (node (node (lf 927837191354318982) (lf 138550545711156) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524279021593) (lf 136903762026649) (lf 1139548160517701820)) (node (lf 101715094462601) (lf 69823350956087) (lf 53332690034719) (lf 3424537)) (node (lf 35736342732825) (lf 13758931139) (lf 128108474425541) (lf 3506533)) (node (lf 1450033) (lf 15101206735) (lf 1657385143260479568) (lf 14228185172))) (node (node (node (lf 14161240211) (lf 16644522104) (lf 14161240211) (lf 14161240211)) (lf 136901614280857) (lf 122610245001371) (lf 140204578693311)) (node (lf 120409073885339) (lf 105015911309471) (lf 14967070879) (lf 3473717)) (node (lf 8265006124671490523280) (lf 127557845942408) (lf 15973761190) (lf 3424627)) (node (lf 1387141674337476628) (lf 48933972369429) (lf 137454121795762) (lf 1523857)))) (node (node (node (node (lf 145138219352073) (lf 12483493912) (lf 145138219352073) (lf 145138219352073)) (lf 105015777091735) (lf 990910679573102740) (lf 1024123)) (node (node (lf 7822122132367603810436) (lf 139652607492186) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 68723839311925) (lf 68725987057741) (lf 1157564758855778496)) (node (lf 12684894365) (lf 106115691421857) (lf 123710025212113) (lf 3342661)) (node (lf 92919941079177) (lf 7315628109) (lf 1024109) (lf 3408255))) (node (node (node (lf 253969) (lf 125355600674856) (lf 253969) (lf 253969)) (lf 66524816023607) (lf 14564368537) (lf 1711436586065559612)) (node (lf 12282224791) (lf 106115557138589) (lf 139103322218653) (lf 3293453)) (node (lf 12819112095) (lf 9445602263833815416992) (lf 9445746397715736690848) (lf 3277151)) (node (lf 12685025453) (lf 7449862223) (lf 1957999) (lf 15033475168))) (node (node (node (lf 401425) (lf 116560447045686) (lf 401425) (lf 401425)) (lf 136901614297269) (lf 16711884953) (lf 14093884496544902529086)) (node (lf 119309428007061) (lf 11732696719620923899934) (lf 69825364451359) (lf 3277083)) (node (lf 87046200935750735069642768) (lf 125907840311491) (lf 130307497435301) (lf 3441003)) (node (lf 106114751783081) (lf 6107603027) (lf 1657385142991847472) (lf 16644104312))) (node (node (node (lf 46731190542357) (lf 119859653066816) (lf 46731190542357) (lf 46731190542357)) (lf 136901614182553) (lf 9224371956933029675162) (lf 1153061709118423230)) (node (lf 837756402579759250) (lf 140200551833775) (lf 17114587295) (lf 3408183)) (node (lf 125906229502117) (lf 6107537483) (lf 66527500738601) (lf 3424633)) (node (lf 1387141674337476628) (lf 51133264076821) (lf 2039929) (lf 14228267092))))) (node (node (node (node (node (lf 1597575) (lf 15301640209) (lf 1597575) (lf 1597575)) (lf 846777897163571364) (lf 12544200348022960848916) (lf 13872496543862660726840)) (node (node (lf 86321931657363) (lf 139650862661696) (lf 86321931657363) (lf 86321931657363)) (lf 105016045559963) (lf 53332555817045) (lf 141304359002305)) (node (lf 4093911069) (lf 9371810785588751483038) (lf 53332690051105) (lf 3309885)) (node (lf 100617059377319) (lf 120410282221763) (lf 2040041) (lf 3187075))) (node (node (node (lf 147339658625040) (lf 125354526933016) (lf 147339658625040) (lf 147339658625040)) (lf 855785096552530070) (lf 14497235094) (lf 17114833147)) (node (node (lf 30238650343447) (lf 136354743648356) (lf 30238650343447) (lf 30238650343447)) (lf 1423205656064065564) (lf 123709890978005) (lf 3449251)) (node (lf 8117414157133615939732) (lf 141300197744817) (lf 123710025179297) (lf 3342673)) (node (lf 97318121808009) (lf 14027432133) (lf 8389501029) (lf 1106053))) (node (node (node (lf 1695889) (lf 12483723316) (lf 1695889) (lf 1695889)) (lf 66524816023605) (lf 1777817) (lf 141304224653533)) (node (lf 84628054252196339615170568) (lf 139100905971869) (lf 9298167940976811344028) (lf 3260687)) (node (lf 12819095703) (lf 15235375299) (lf 1876069) (lf 3490145)) (node (lf 1062952877965025444) (lf 16040714443) (lf 17114718415) (lf 1187975))) (node (node (node (lf 1712273) (lf 138550679928886) (lf 1712273) (lf 1712273)) (lf 136901614297257) (lf 52232909840411) (lf 141304358985967)) (node (lf 7969822190145161576584) (lf 140200686117051) (lf 15101321423) (lf 3457321)) (node (lf 123705863938201) (lf 125908377247941) (lf 1062977070777794724) (lf 3441009)) (node (lf 12550840499) (lf 1794259) (lf 203417839386706) (lf 11274616849)))) (node (node (node (node (lf 1220741) (lf 16912449553) (lf 1220741) (lf 1220741)) (lf 846777897163456660) (lf 119311307415701) (lf 140754200363224)) (node (node (lf 117108525670547) (lf 136353669906516) (lf 117108525670547) (lf 117108525670547)) (lf 1126004373065261234) (lf 68725718605909) (lf 141304224751841)) (node (lf 6241624093) (lf 35738356162593) (lf 53332287299617) (lf 3375425)) (node (lf 819750800968704134) (lf 5167996997) (lf 136904835899561) (lf 3416479))) (node (node (node (lf 1286277) (lf 98967321215016) (lf 1286277) (lf 1286277)) (lf 1515577) (lf 66526963769429) (lf 17114816699)) (node (node (lf 100615582834835) (lf 139654620758136) (lf 100615582834835) (lf 100615582834835)) (lf 139101174472891) (lf 121510733455517) (lf 3383707)) (node (lf 6375612447) (lf 141300197728433) (lf 141302345474257) (lf 3473749)) (node (lf 128105521225897) (lf 15906480325) (lf 139104127590605) (lf 11275378728))) (node (node (node (lf 1433759) (lf 123157382692916) (lf 1433759) (lf 1433759)) (lf 35737953443865) (lf 123709622493337) (lf 1153060609606910172)) (node (lf 101715094462613) (lf 9298023808193998979228) (lf 1826911) (lf 3227927)) (node (lf 35736342749209) (lf 178126521466949) (lf 195720049893444) (lf 3391845)) (node (lf 12819226791) (lf 6510223437) (lf 7449976913) (lf 12214919222))) (node (node (node (lf 10403111059) (lf 14631256154) (lf 10403111059) (lf 10403111059)) (lf 136902151184565) (lf 138003676373211) (lf 141304358756543)) (node (lf 155037179559963) (lf 140200686117039) (lf 140202833862815) (lf 3375413)) (node (lf 8264866511433774596240) (lf 127557846040772) (lf 130857454813350) (lf 3539313)) (node (lf 12550824083) (lf 14698569875) (lf 1859795) (lf 12214255633)))) (node (node (node (node (lf 1237127) (lf 92369177608216) (lf 1237127) (lf 1237127)) (lf 1396180759429439510) (lf 990910679573217428) (lf 1153058409375531192)) (node (node (lf 117110136316053) (lf 125358956118106) (lf 117110136316053) (lf 117110136316053)) (lf 1126004372998078618) (lf 53332555767885) (lf 1157564759124410592)) (node (lf 12684861595) (lf 11806208975238511067168) (lf 12986944728738332016672) (lf 3547567)) (node (lf 10920940896786848227336) (lf 6241787981) (lf 1630370142700273738) (lf 3539325))) (node (node (node (lf 1679517) (lf 116559507521576) (lf 1679517) (lf 1679517)) (lf 66524279136309) (lf 15101272277) (lf 68726792364093)) (node (lf 12282175639) (lf 139100906021037) (lf 139103322218709) (lf 3195149)) (node (lf 6375858207) (lf 9445602264933595545760) (lf 8302034753247350751392) (lf 3391835)) (node (lf 8560118009301034123400) (lf 7449747535) (lf 130307430383788) (lf 12885991488))) (node (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 106115288719541) (lf 16711950553) (lf 1153060608667254972)) (node (lf 101715631349909) (lf 69823350956063) (lf 69825498701903) (lf 3490073)) (node (lf 53328528777241) (lf 14295802051) (lf 130307497681061) (lf 3539301)) (node (lf 4362477609) (lf 15101206733) (lf 1657385143260479536) (lf 14630838362))) (node (node (node (lf 7748434236364146507923) (lf 16912957564) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115288604825) (lf 138003676356763) (lf 140203773386943)) (node (lf 102815008776339) (lf 140200551866551) (lf 140202699612367) (lf 3506485)) (node (lf 99517413531813) (lf 127557846040712) (lf 1908841) (lf 3252619)) (node (lf 169328817668149) (lf 51132995625029) (lf 8523817079) (lf 12885426193)))) (node (node (node (node (lf 11342651529) (lf 105563317338136) (lf 11342651529) (lf 11342651529)) (lf 101717107859607) (lf 14564352151) (lf 8389615707)) (node (node (lf 7822230218758660702340) (lf 125359358771296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 68723839311901) (lf 68725987057693) (lf 1157563659344150720)) (node (lf 14832378013) (lf 141300197744829) (lf 141302345490653) (lf 3162443)) (node (lf 128104447402149) (lf 14027432139) (lf 893005) (lf 3441023))) (node (node (node (lf 647185) (lf 136350717116456) (lf 647185) (lf 647185)) (lf 66524279136297) (lf 1843417) (lf 1711436585126035516)) (node (lf 6715326495144419672198) (lf 139101174472885) (lf 139103053717709) (lf 3326221)) (node (lf 14966595743) (lf 13624713411) (lf 9445746396616225063072) (lf 3318163)) (node (lf 15906250925) (lf 14027448523) (lf 1040495) (lf 15301910628))) (node (node (node (lf 663569) (lf 119858981978166) (lf 663569) (lf 663569)) (lf 106115288719529) (lf 1794139) (lf 14093884496544902398014)) (node (lf 6789122479188201341064) (lf 1432213954964668446) (lf 12913288357382577569822) (lf 3440925)) (node (lf 106113677910169) (lf 125908377182403) (lf 1062977070778040516) (lf 3457387)) (node (lf 106114751766697) (lf 1745107) (lf 1657384043480219696) (lf 16912539772))) (node (node (node (lf 46732801155093) (lf 123158187999296) (lf 46732801155093) (lf 46732801155093)) (lf 7084382990303170461848) (lf 9224371956933029609626) (lf 1153061708313116862)) (node (lf 981871590655615122) (lf 140200551833759) (lf 9371954918371161129118) (lf 3424567)) (node (lf 810742502202318980) (lf 6107553867) (lf 8121032745) (lf 3449251)) (node (lf 103916265447573) (lf 48933972254741) (lf 66527500640313) (lf 14630469649))))))
set_option maxRecDepth 524288 in
private def p2477709 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x285e2c582550fd1285614e81f8942709343024a1185a20a3a507c77b141b1a943a7854a941716842a54a09887e1332503c779140b1abc3b885e694071fc4500c2ed067527fe14e863c93fb01fc0fc49fb8a9223343a849f993ea27de4a2854a93eb01fc12481fa8e3f1e1c38f49f3867e0e841b449f187c211f2038c071017d27be12f89ed831606da4a9c2c312a527ae1d583a70abd27a612f822493cb27944f3c4bb0b5e193a4f2c9770c9e194425e89528b770ec401d84bd0b75278e1d6836893bb276c2d785b113b927863df89df8a82158a4eec8f500760b0c32949db8c9e194416088f5896623d24ecc2ed0c4e19f24ebc2bf0411259621e896493ab243430049d383a206da4e8c6231381273e2f98226939b139c21449cb92921dea4e4c1c10075271e13a8612938b18e44e1c9410f1527062fd82d50cbd0b6e02082db0e131b1c3b0870893430ed44d046cb83ce0aa410346a380821a8c36549bf8e661be40fa499b87ce266a4dec25d0c2926ee07d829693730afc32946eb8d5a1baa372c77f0dc9232e4a0874c83fb07f4465863c936f135c33149b586ca157a4d9c2ed12b1232e46586f29363232c396497d85c225f24d7c18b0add26b627d890e935715042b6474192821d024d4c1cf00a9269e3538744934b267438849a389ae145c4d0c3b70cb5267e1378612933b1e3c378499b89c210924ccc78f0e9d265e06487830daf1d2436b4995896a264e1b0841293231bec3cd870e931f1a9c3be498d8efa1dfc389498b8b26251a4c4c5f90c09261e32f83bd0cb9261627d805493071e2436d49818b86196a4bfc2b5052125f60f5822692f70d9c01d497983ca097411346e78d521b9a4bbc5b1007525d62c4897384f218424b8c63d12df1dec4b6c78f0f1925ae34a860e92d310ec30a496784de18424b2c3df084d258e222860e92c318bc17388da92bf18a423e495d89a6197a4adc4cf084925660f28257044d255e1ef843709d210924aac4f508551be635686f892a70b0401d49518ef6253e3c786f103f51cc60f2825904511aae35587308e5f1d4c3b5872e929b07ec4a5c7310e921bda4a4c78f0e55251e1398614928b23fc37a49438ef225063cd8798927f1df43bf8766927b13cc215493b891618f249cc1ed001524de1318610926b095c114493384c6184a498c5810c1d24be228860e925b095c493440587ba1012495c3df0872109a494c68d087e13a429e490b92161bc2493c2bf0679249615f86509247161c22289218ae2247e2f78426923b1a2422d861292370aec01d49198c4a0f742f349158746245248bc3df08761092488c7990f3e1abc35386ef0e1e1bfc0fc83150187030c10a49098e3e1e1c38c48e58bee1972470c5a10b2d1d663cd8758844320143ec87bd0c3218943108895114a0884484891111c203ec48b84790d02239448949178c4a22543ec87bd11ed238630c891711c20a5248bc9111212088431088a50c3a228c31288950c3220143ec87bd05720adc01d891708fe0e144898680922f24444848621114a1864143868091c32384488c625112a188427988a4921318844528625112a13cc1108621114a18744518625112a186440287d9121219b448983c708fe0a1c32949098442189444a86190fb21ef448483c711ee11e2484c2210c4a225430c89110512242248ac3a50c9d0a262f9828908f9242630c82970c42229431289091129244630c828f11c3088431288950c3217cc470847c84431884452861d1146189444a8619100a1f643de84b1096600ec15b82211226245433e89110d012456238829292270bec17c80549223189444a861d1146188445287bd09622014259803b056e186433682930c4a225431088a5044224263ec880501f2172402a4221921207bc3ec87bd001617cc2f88625112a187445184ad1116121431088a50c32179427b838909060a2c33e822106920d2c47e49098c3a228c3128895096220143de84b300760adc30c829508e603ec3ec87bd00161864484490f8b8e19e2486c74f12171e3c3bd49098a8a17d2483c2fb09fa1a02482c07903f5088639586a50ef6088434188a0920703ec23e49018f02152447fc6a90ea523f620088fb885a108a47cc4f909ee015247bc3ef07da002a47ac4b1007523ce0f7800a91e3111c21348ef8d861a8601386a10d6d23b63bd88eb8d4a1bc40fb48e984261de4473c79b0df5238631088a501f603e440287d90f7a238402a84f708f223961c4800a91c3188445282f911c211d4471c5c90d01238631088a511bf13cc23c48dd8af2152a46dc1e705520a4246cc5f11185235e2d388d5853a18ea469c389069123463618040919f03ac03c8076919b18e4465c6a70f21232613280e684431a1c342887f044208bc11e825104a6091c430883b104a213c05b81e5118f062c11442218d0a1f643de8221118b0fa41f5800a84431a143138220917f02dc2134221844221842fc86030c0a15dc45f842d084619ac2b642218fb21ef411048c3831615c2110c8c3113e15e4304842d0442151400580bb084d08862fa8427084608843358574918715042fa81eb10e123062bc8602917f15e42a0889e916f22dc45a48b9848e216a45bc8b7117205ec45ec85b1177094441848b9916e08fc11e817b106922de1178207116b22cc42d8247108922ce11b823d1091) (ReplayFast.packedGroup 6 0x1002589c5830abd2c46342853c960710fc5814b0f8a8205ec2c28562937f26fc2014b0d86961002585c2990ca12c262c2855e8d8b1b140204b07919a1802582c10301d92c0e014802d087213124d3c15b0a26269c3044a6184aa29843f449d98d0e27623a4c2b505291d1e3a487468d4b1a943c68afe96030f7c2114aff8c3a28b2207c00901f6103a57ec231053a146c31f4afb814a085257cc35f069123de3e387ab11ed2bde2a0880895eb07ac17b8af38c5e0a3a578c2310a362b82569c06300c209d422a8ad295df16742eb4aed87b617d2353c6a70de607da357c6af0df6085a575c9ef0fd12ba63f2809704da03a2573c61d13fd2b963bd86a50f1a2b8e30e863895c3187431e4adf83d60a5a3b9c6a50ee6179a56ec8c115b7169c4664acd80861f1c0678069017d1e6631e851b8f2e1be40fb40c38186146c56684cf090a2b6a3b1c7990f361d8a56dc81510222b6630d859d154f18e4553878a95af079c1484ad580c60184117823704821fb43f2843d15a7025c0744ad1938618f2567c9c30cb52b360618aaf10292aee30a82630d352a3e0318061016e09a4073451b8a36011c02184ad096e13fa061c51b0186280456687f0940317e455640c3805200b427484f30992201428d84cf090a01940318aa3101a10e45678a010fe22a3c3f28a77086a09043fc8687067a0cec14c82bf05a21fb430287790ef61df435786a50d4e1bec37887450a26030c0fc4a8f8a3610e4033806300c22aea500c06300c228043fc8a77151d280603280630d0e2802566c43900ce01843e387ab12560dc405d8acc959f2b3c28d806700c210e41bb4acf8a3610e428d8aa3101a08bc2bb86030ef61a943a7806700c20dc41a58365148e2022566c35700152b2e1688212959307ac1474ac780f22ada562c59b0bbd2b0e16885d70b7a19ea560c09104192afe0f3828e957b018c030822f047a094c3f887e5016e10f40734965816e259255dc0e908220dc253bc43514ed2ae65078602956f0d2c20c4ab586960dc228dc02d0052146c27484f309892ace22487e4938f11244e34ab1885e1802557c5f7155b2a8c406451b8a36201440a87fd099e011c0228aa3101a10bc2fb8aad0b962a943cc86af0ef218042bb89aa955b205428d8805099e1ff4551880d0bee10bc404857915571804554c779154f1abc3cc8aa58c422972551c06700c22a862c3844506ed29c62228614924f10c4538451b8a36147c4938a8310192a7e16a89c1153b084c54dc79f0dff1dfc37f4a978b1a2022541c5870c1d249e40a84e11002188c3fe83dd0bee281c3fe881509c220041ee89270fda146c54187f9152e1fc411b8a938bee2a4a1ffc1fb07fe153a544c06700c22a2254cca050e512a5e2fb8485150a2a5c3f2843300fe29be5378402952f018c0308a95816e09840734a8580c60184117824d151d2a0e2fb84e11002188c28d84cf048e2a54357879914b9249e27088010ffa147c28d8a83090a07fc493492d80ca018c0228043125a0c2c19c4927902a188c2678a85124e1fc248cc6070ee31de435787711231249e49385f7099e01940318a950d5e1e644e0865f0ff20b4415f8338924f0194031822f047a249c3fc4a958ef22a4e03380611523180c544c57706ed2a162fb83dd00c6018449687f9150a1abc3bc8a8915162a3e3f28a8d816e039a545c43304a61812544c22f04b6181421987e4950b17dc31187350f3211ac32f80eb05a22a12543c0290f5602dc05d809c925b0194031892c950b07944bf87f4950700b401484cd09c2132a540c02b0f5605fa53fc7f114fb07ac3fa472b8e561a943a1851294f71f1c3d58545001529e60318061045e094c07387e494ef094c0ad86050a26269e4d3877c94eb0b4432f4a73853218f2538c15b0a2529be39586a50ef61812536c043005229ae03a80fe94d3075c2eb4a67853207da532c06500c2099c4f64a5d8b7e196a515c8cb0a95286e502874c814728ac21680a30b36297450d4a6384e6184252eca5d102a17dc2bc89d593aa152a530c06500c208bc1208a2094bb15e403280630a961d3c352877b0c0218242fc822f04a61fc43fc82ed0665295e50786088ea718a425486528d53166c2a585510afa0d2c52b440f8716120a0ffc62b0fe9028e2cd80a283eb189c32740a3888a203414c80c100f210b401487ab03fe1fb4051824d081e07d437a86a90ea6152c2be8a5794861fa20ffc299040607fc38a854b0e9e1d4435286a70ef61e4452b82bf0ff2094c52e86068e2b019403085770afa06e43f446ad8d5a1c5252fc62f0cf5297652c8a5b8af2182252cc5f90fe208bc12887e903630194030818b0361295e408861d14a129562428a538696106a528c5a10c75293e0f4800a8b47168c1a68548949b00a43d58207041e07a404e4a4b83ce1fd2524c62b051d291e2cd85790a9129160aa807b0189290e03380610b160dca477c8ef008129060a982d3062d28fe13981b8940701940318247046e280c3fc4a3d8ef61a943a78a3b8b36152a51cc487080128de2c5856c8d6b1ad40134a3580fe07ea519c06500c608bc11b8a3186660b843f84a2f8c3a2892516c59d0c7128ae22387e494531e44513c6a70de607e2512c59d119b23343be4a2385ce0ce2510c1b703161fc250fc2ed143b062c4f44a1b888a203250cc07f0805)) (q (ReplayFast.packedGroup 6 0x15c25f0c0270d6e1e2437681d897bf01e40fc4bdd855e19425edc59308ba185a5ecc06b022a02825ebc01f01bd2f5614c828e97a717c41474bd18ec6175a5e6c61f177f122c31c4bbd8d72009a5dcc4850a2516d62da801c96071e3c3c6863a9557117430a49d38b4e275237dcb9510ba1f543fe87b90b1623145558541175a29c42b8856d1096223c0c485bd046e17e44c289d31126180c3bc879b0df6085c0528427085610b45df49858bf21f543fe86030ef21e6c37d8217014a109c215842d130a2efc4494aab8f721f542c588c5172a21743fe8bb91786274c44788930bf22c0c213842b085a133c5554bab866a0cec156813f02dd2c0e5dc8bc3111e1ff43ea858b13a6224c5ca885d0bf222343dc8bcd03ba2ef44108b0304822244301877b0f021e3c3b5878d0ed216fc5d54bcd8b16231419a833b178a0aa415682ab027605bc21f8185084606cc273818900a92ee63dc87d50b1623145ca885d0ffa2ee40ee8bcd14e2223c2fc8427085610b426786010efa1dfc3cf8985154a224a4c2c66b13092f365dc81dd0b162e5442e80a51732223c2fc8bbd104209045d84bbd8faa1ff43dc8447003e02d41bb837500aa0e9c1e0836907d2108a5dcc88d0b162e5442e87d50ffa1ee45de88930bf62f144108bcd14e2223c1208bb90c061dec3c7878d17a12ee64108b9510ba17ec3fe862b055e1a4c5dc888b0be217cc21a85710ada10ac0c485bd177d2f4644988910d2e186c2d3843f0c7610a414c8bcf8a5a0cca5e6c7b90ffa1f545e28821172a217444985fb1732223c1208bcf0c061dec3c7878d17992f3e31582af16220cca5e6c8930faa224434b85a70c3610fc31d829906662c4429685eb08452f162c58447003e06dc1bb8189118a109c21180b5078201525dec88d0b162e5442e87d50ffa1ee43458687111e22442fc85a7178a208412086030ef61e3c3c68bcd177a17c42f9856d0cd610aa5e6c6871122169c5ca862f0faa2c445dd8332978b162c223801f036e062446289850cd6108a4e9c62f0cf619f45e284fb003e244c0ee89d2930b18bc4c24bcb8bd61092535c99b14d610925e4cba305252f1e1d285b8978b18bc33d867d079213f4274891303ba0cd419d82ad02dd2f0e2c98bc1888a185a4c2c907130a1a02598c4d316612efe3ea87fd099e2efc598805509ea22225dfc4cf09e22cc44444bbd8d0e2244346862f0ffa2ee45ddc29917112ee61488ba306652ede267865a976b0eac1b84bb38b2618525d8c6030d5e1de25d7c3590abd2eb60bd86ca960718ac1578337160604ec05f4bab8c36169c2eb863b03aa0a6419a4b1182760cc45884b0383de2c0a5d4c2af14912e9e2798680974b0f9c2fa4ba38272044c0b74ba186962e7e1e58370973b18c414b4b9b853218ea528c61b14a12e662c98a70972f164c30b4b9584be2e4e0f58b86972303cc1484b8f8bae18ec5c6c96d0ec92e2e1b1855e8d8308bc11b884b0d630aa419945b580821b0435845b38b6600e42da4b898c3a18ea5c3c18b04492e162cd85f70af22e0e5158aa4970315ec5344b7f806e00d42db4b7d8a8215c2182c1470296245a181c305009e0c0a5bdc7910e8a127c31e81070a252de60f585f5051e0a5417a8a6a96ef23b43024b75898212fc01d4b73897612f401d4b71865a0c7c1124b6f806e00e41644b6d8416081c090809c81670bac059822696d718b4318887896d32274317886e96cf004c2b149a9803226a25b2c00f002610625b1c3df0876105a489c055122623e627e867c8f0f23e41a2c47d08fe0d141c546c18f0e1b025b0c33f07152d7e007801308352d76340867905ce1a7a5adc7870d8201025acc4010e5e153a5abc68316392c8e30e8b2296ab186c31c4b5383ae177a100c2010ac5293e3c58afe8f8f1eac3e38a4e962f114458b4b518c7226c4200472d8efe1cb2536c1eb0be91d463bf87508e9f1d3c406844514d91b563bf86d4969f0b5459b4991862a264410a4b4d8d4a1e7259bc9ff04622cda5a5c44108452d2634d8612968f10e45804b4583d60b841474afb85a22bea59bc7910dfe085257bc09104111c0638b870094131f9405b87f08e9f29b421c8a6d085a2cdc3f885f914122bdc3bd878f0e9e15044048b438af228ea5a0c5bf167f188432e4af78c0215e457b4a098c86282431483e70bea030c32183e708562cdc53680430f8e111c0384b3d80e603f259dc7ab0f8e002a59cc5d1062d24e63d587c712712cde3218a090c520f9c061842b017629ec53e85f4941329b4014802d14112cd62a08b189667002405f842a963307942fa4b15814a085a588c0bf00e22c0e037829094db030c32186db87ce108a321c0c300ce018c0308029005a20045818b1510121b6c3fe84c5099614f45888b190d26192c3218815101a1fe42bc86230bee29b42df865d0f3e1dfc3be8a8b0c061f94117823d14f203a454387f08db7030c5818b0081db010436187890db603b2598c6230c022cbe4a1865a96432c8432f4b2d814a245a595c4d315492ca631c8b278f222c963bf87510a952c8e2d08638950b2b5454287f0962f163458b4b219286180a58fc06700c20dda536c2d1008600a416a87f10fea07ac14880ff14da01bc2124b1d8c4e19e258dc76b0ed12c66347853c962f0d94033806106f12c56581806700c2160c1bb49cb9396) (q (ReplayFast.packedGroup 6 0xf4602f83d0851317b41444b6b8c3623525b4c61b11c9238630e88e096c31634538452d8d2214b2581c26f0d952a6e1358bac951f11245474a658b1229924f1c01313c501c600b8070920f18bc48343d980ce0f6204dc00f0135027e007809e813b003c04e40a1801e02820f0c06503c105b6031816c82e7018c0b94021802a00820bac06302e905be031816e817f005c05f418f8032063a0f1c06503c505c6031817086d3004c1b44185802206120c0c0110301060e008818282ff00440bf4a6780c62e8a4f9c00f17b126ae1d08b60930b2dac5b4478d802627ca3bec58f0c291dae22086128ed3056c12283148ddb049426686b780720b3a193c01f01cd0766554860483370c9c0cd82e110ba0b9c44985fb0faa1ff417182e500aa0764117827904ee0c8444788210d6e222c2df87690efe1e7c376476987aa1da235bc5fb086a18143be877f0f3e16fc37641d98ed6223c193819b05c2217417388930bf61ff416887b903b222442df86b7109608dc54e86ed85a22cfa35bc2af0c562eb432886530d962dfc1d8817700750766447819b05c22174173889305a20c3437681d9111a2f4c35b476b864e2f0a3b1c7630cb91da63be8605085a139c29e452d8c562f72193c19b0a5a223c173889305c22174168832717a61bc62df86b78bf6084c54d8b3e864f0c9c44641d98b4e186c2bc81910ff616fc472879d0f421e3c3b5878d0ed218e40ec83970ba90c9e296819b06460c9c170885d05ce224c16886b68ddb066c1738be28d6f223c2fd87d50ffa1ee42df8b3f0f3e1dfc3be88c104822f14410452d83360c8c5cc41d98b4e18e431d810f004e1adc3c486ed03b10cbe3be877f0f3e2cfa194ca3d0c01068e02885ca833714b40cd82ab0ffa1ee4156803b0de215dc194888d06c615042b881a303322612194c19b0a5a0ca419786f10aee15e45e0888e8ebf1dac3af419b865e1bc44ba888f033623162bc888c833714b415587fd0f720ab401d86f10aee0d8c46283630a8215c40cd81a5130b159c1d58372918b231429682ab0ffa1ee4156803b0de215dc53348c5865e0cec29682ad0faa1ff43dc8bc5118a05bc5d5813b08551bce30e859d0d832c0c302452d8de215dc19786c10a5a25d44478579111a06845be452d8ffa1f544d5832f067214b4378857712ea223c3608579111a15043798b910bd62eda296c5c90a591bce445832f06721ff43788975111e2e5442e85f90af222345e486f30c5e22444c288928d831ff43788577065e25d444787b9066a0cdc0ef8579111a1b040b4803b06c6299e1eb88f3887e0dba360c7fd0faa26ac1978337066a07742968b9510ba1bc42bb8975111e15e444681df0bf2222c36086f38ffa1ee431586510ca627742d7811f09891b0644987d50ffa1ee4448898511e514b631785c700aa04fc33e432f972a217429682a9055e0cc4197884b17e2223c3608891053218742ce863b0f221dfc3798a668a5b2fc444789ab0de215dc2bc888d0a8214b42f586670c561a5c5dbcbb70b960f243c3c43f084514b65f8888f0de215e444685770faa1ff43dc87870d262e4429681df11e52e4644786f10af222342bb87d50f7215045be819b17212ede0e885708a5b2e543ea852c8f0f2fc444786f10af222344d585770faa1ff43dc878717ee15046028b9193be0d645db48f3980a15044798b9113bd30162a08c03833215c23c3c88b172a21745f8888f0de215e44468bd30a8217e42bb87d50ffa1ee413b8821086a18143be877f0f3e1e1c449869711e616bc2d8864700762a9426784d3111203d4462847c8f0f2e5442e8bf1111e1bc42bc888d17a617e413b8821086a18143bd878f0f1a15044d585770faa1ff43dc86870b8e19ac2e4889100aa2bfc242848b111203e44798787074a11fa5fbc5410666300c34b88f30b5e16c45fb803a9807171c2e4805502720a4a600c01f01d123ce2af856111e60d8c0bc803a97230d8c2dc471f8e3e0e02479c55f06b223cc5c8800a97a708bc11b8bd297ff1dfc3794bf782260a4a3adc78f0eb526ae5f8888f0de215dc4d54bf184f21bc42bb8a708d87186c5fa85c500821b0c3c486b717ee2fc24d5c57913562232581cb030ef52ff6476860297930cd419c827717912fee276867e97f313a433e4bf78b4a009a5fac49f17e70a8431e4bf18c7618e4150849d004d2c4616c86bd89b2197a299c0270e7e1af2296c3330a5a14cc0b4816b02c62c442128a6b0be60a425f7c5990ac92fb630e8beb8b3a18ea5f2c48b11112f4e5d6884a83b307642eb4bb791e6002c14880750be9261631888891227134c2458ad88df72c943b346f18f721f544628be5172a217437d822f04f2223c4c28913112617e4301877d0efe1e7c37886190c62196c44484cf09a6108c21f888a8de31bec117826b109609e44478b9510ba09dc4c28913112617e4301877b0f1e1bc4533877d0efe1e7c3dc87d50b1623145f28bd317d610fc3108bb708452f4e0d08bd297d71ff45e4833897d3186c31d4be5930a244c5f1c5bf11251c263848040922718bc3ea87fd0cf619f427d85c91225261637d8279111e2e5442e822f17c622342c88be50b221f543dc8541118a15c40c4898497cf122c57f4be58b7a26aa35cc027069e1ae438dc7770e352f8e37d822f04f2223c5ca885d0bf228f43014bd397a6) (ReplayFast.packedGroup 6 0x7c20bac17502da149c09e867c9a4304fc0b84d1f858a194c32b85ed0386081a68ec4371961346e16282c700752726328864f0ac204944e44d19856e0ae45ba803b075e193a68bc3dd090e286268ac29d03ed344e63a82969a23175449f86029a1f05ec2b04d0d83ae15fc2ee4d0b8af616fc2a48cc9970226643b24a1b943628ea0aac29f02aa0c62195c4b70c9e194c0e28cc900760eac29a853f0656342609f816c999304740908cc89a0f0e3c1a74221844221c2682c805000a1dda681c5a71455340627d85c70d0133fe3458c3e99fb1a345fc4cfb828202fa67cc13711a133de0c58267036933d614e82450d4d25ee20b8419024a25ea48dcc0b123533ce2c8801f06e933c62be860299df0d846494ced800e005a675c16b01d133a60078013083924ce226893299cf0d2c2094ce5940a1bbc0fd4ce387ba11aa670c0690135337e3bd860299bb12dc253889a87fb07e41fe860499b710cc03f8a1319b3242c0fc4cd78af220f266ac24d102d334e03f80c699a31a5449941bd866e07240de81e0999f169c2ea4ccd8f161b242344ccb931e2e8a4fec24513f9332634784b7083a14fc1b5860e998f15ec51d4cc5897a194a661c6951983115c49847258e4a0f4265fc4eb09ce311265eca471977232c5524cb99636175265bc05f00ba1772657c06300ce1d3c29d49778b5e25da061c0c3195d32d600780130f7212dc20e40c380c6019c061853e996712dc658c3df082d2a560b58443152932be03180670a7932b63ce8aa49957166c2a44ca98a8231ca653c24b0486220a652c43f096e328e1ef8c5e994315fc3014c9f8e362ef264ec24f02b60c5a64dc3e71933111c61b4c6d8b0631b2359c6b31779325e1ee8400992b0d94649c3df0872104a648c43d082d323e1f084ad082d323622e87c8991716342b04c89849227f2643c365083132164b6895a9907017c6064c818b0e15b23e6c45d0f9931fe222842298fb114462f4c7b88f205142404c798a2e0e5c2894c77831a15d263ac11500d6026a639c5830ad9273e05b89cf186d31c61ce86a098df1fb400280070e7d2f9624c8be498db15044da4c6b87be1062634c11f01d1319e1308c2e98cb10d45094c6386ca159a630c0b701c9317e1b2841298bb0d7c2094c5389ae314a62dc6290ca619442d888f492b71bf43ce82150cbe02944ad4c5988ba24c262bc0b711e131561f3842b09e231120cbc05900ba065a60ec215183a02a2629c9a10a213146217860493b718a44ed4c4f8fe2313654787e4989711145414c3f84f630fa624c44506f1269660685d48ed301fc3b489a503f1311e04081f8988b001c0028018988716a41e785d498830f144d54c3f8892184a61ec49b092e1a821fcc3f90a9d25164a281fa9297252c2044c3b80fe253450cc43114312cb62678b2c98730eec4774ac7933226742a78ac703f530de05b8424965f2cbc3014c35968e24ac2b683c9029213fa619c5630abe070c0bf4c3183ae0c4a617c0b7044d30b60eb87c298571e7432d4c298a8216042b64c278afe16fc5984af987c62be2612c5770a95308e1348612983f115460f4c2180be016c28b48019002001c002870c983f09ec3094c1d8d9e1b1260dc7730f39245648a8349075e0eb43274c19892e0d342004c17982e0944123882e982f20d41258848982b305411f824b1089305641782371061304e311886e982313ec27e8006981f0f041bb4c0d879e0f344774c0b81320af41044c09981220c412a881a9813090411f8816980f18042fb85f910d130160a280fe97ef22ac2be884297e30f141a44be3802e109a5eccbd917bb16844554bdb828a03f25ecc54911552f4e2d08548979321ac4e08858978b152439a4b6780222d9a5dbc011001e082a5d6c61b10f12eae1ab8370966715142b649e58af615fc453497f913e10d441347e18832048c20947df8176089a3eec61f10dd1f6e386848b0eed1f4e0f487d28fb300dc07e47d78022003c10747d5803215d23e9c0910fa3082c10481c103011f3e22887cd8b0e18523e5c4510f93163430a47c382b6093c18c47bb90e2122c43747ab8d2627923d3c3e91665103e318840e80171ee4005478f8f6e1e3a3c4c7b30f111dfe3e1877e8eef1ef43bb47758f821dd23b0c7c50ec11cfe3d8873e8e6f1eb439b47358f7e1cd2390c7af0e411c5e3da87168e1b1eec386479b8c5625fa02ac7ab00a90056006801480430034010401d80b2007202ac7a700a9001e0038054800b001402a400b8faa002a3c7c7d300151e263e7800a8eff1f7c00547778fb2002a3bac7dd00151d863f0800a8e7f1f3400547378f92002a39ac7db00151c863e5800a8e2f1f44005470d8fae002a025c04b00150126024800a803300640054015802a002a026c04d0015005e00b800a804f1c3401340418e7e010235fc7610d7d1aee3b086ba8d9f1ddc36746cd8eee1b32359c7770d651b7e3c487208bcf1dfc2f346d98f1e1cda364c79b0e691b1e38b86d88bcf1dd42f341118dbe0442020c6c900811afe3638040804f1afc01346bb8d76009a488c23512212a7e2fd8a9e934717dc4d14b318bee2cc2599c0071665103e1f7840e962317ec588492d857e24b2522c24514892e8e2fb8602972b18ac3294b9184fa2f6a059c261016525fe0f3897e940708bc5014b7d847a26220aec05b02b9)))) (q (q (ReplayFast.packedGroup 6 0x1c126bec7b3046e23e43e28d7d13c22e8a6bec7b3046e1de447387b5055e18ac3d988f90f8a17ec0f88a11042535ee00080030016113c65a4b6587be2d926bcc7730dfa084a675c27b19d534ee00180010016113465a4d33894218e2675c00f001a33aa698c00f001a08bc11a82370f5a1f0422d8cea91f334c447c4b6792de3142539c579156123e600080031a761dfc5b388f90f6607c40178d7b0eea17e46998d790d1a19a44f086030ef625b438b8d7d0e1a30143ed861f14e60a426bec4f316cd35e647c8d789af71a2c6bcca5f0f6934ee47c8b670d0e189c69d4b6791f22d9c3d94d778c5a11f25b3cb671a6219fa6b9c5eb0cf12d9e00080030d161dd42fc8d3313c2180c3bc88e716ce1c5c6b7c62f0d012d9e00180010d161dd42fc8aca91f3359c5e288f916cd35ae15487b496cf1ec417884fd16ce19f2151c6bb0e0a0a8a5b3c1f1001e0044105832d041923e63d980030002359c5e288f90eea17e41788051006608dc67e84fd0cfa1a1c3bf83d91ad6180c3bd896d000600cc000838b15fe1f6c1f38b669ad7004c006857706e527862bb8013002215e44f04d6989322bfa47cc2f10d1623e250dc57b1435359e2e48d5e9acb281c3014d5f8b8e0152699c1f1045e08dc5db87b09a4b0b9c33e4c438b7215925e2c62f0f692ee6154828e96cf000c000848508f21f6a4dbc1cd03c107c6000800303e23492466c3dd08051f5e2e189b6820f0c5c08383128b531a1458e41f1800600046a087750bf21f5c6b7877911ce07c41094505888e10920f8c001000607c43e288cd177217b4168867d0d0e1edc38b81e70e7e0b4c34287bd0d0216f46a087750bf21f5c6b7878116361dec4ce899916ce17c400980111abe1ee428283cd0b521efc2b185650b22166453487208a0b07c43e288cd177217b4168867d0d0a1ef46b586870f6e1a042de8003000235043ba85f90fae35bc3c187470f022c6c5b385dd178a0c3c24285050a2d16a63d48b5b0b512f163c187470f022c6c2ee830f0a3107c600180010be60b5416c878f0e2e079c39f862103e2357400541f18b7e07c22d4c7a9178a16a46b341f19aca121400180011a821dd4466821103e217e43eb8d6f0f061d1c3bc89410f022c6c3bd899d16ce17b42f887a90026004469985650ca21efc34987bd1ad6314c6218b5b1acf07ec04086b49a67000c0008d410eea17e43eb8d6f0ef626646994d65919a08440f88003000235043ba85f90fae35bc3bd89990bda1954699c599178a17c400980110f7e160c2b14bc596ce152a5dcc003000235043ba85f90fae35bc3bc8941099e2ee455287c497731f5c2f8801300222ee42cc85650b361efa3ebc211119a000c0008d410eea08bc69982370f1e1ec40f887d697732ee400180011a821dd42fc8d6f1aca1de25dccbc5000600046a087750bf235bc3c187470f022c6c2678211119a2d9c2f6867b0b7a175c2ea81d51ae61ef46b58d671ad21e3c0f88d770ca605345dc4d779aee23326b3c8cd000600046b3814d02b21e3c6bbc1f1067135ce1e484ef1ae5359e2f98003000235ac6b34bc5800600046a087750bf235bc3c18747099e23342f986870d0a1edc3de8d6b178a05646b3c513090a126c6b34bc5800600046a087750bf235bc46686870f6e1a143de8d6b0f061d1c2678d69178a14426b4cd6b000600046a087750bf235bc3c18747099e320c0a98513178b2f14279870c978b17cc0018001090a121c6b348cd8002000c3bf88cd0f7a35043ba871703ce1cfc0f587b3046e17e46b7877b12da35a457f48cd800600043bf861d0002000c38b81eb0f66079c39f8d410eea08dc46687b9000600046a087750efe1c5c0f3873f03d61ecc11b85f91ade1dec5b385f10062004c01980110b7215945e24d7589ca19f26b9c5c900a935c634986529a53061c174822a919b000c0008d410eea17cc009800f16ca106c253842d090a12dc386877f1a52262430f88cc96cf000c0008d410eea17c42bb857916cd14162f682d1099e1a042de8003000235043ba85f9090e1264282870d0efe34442cc865505121c5a6b7c003000235043ba85f10026004446087bf0ac615dc3014d298be2004c0088d289adb23a43024d33800600046a08775048e08f46994d6b800600046a087750be6004c007842d085e10640054d698be6000c00084850932359e5af800a9acb0b4447382129ac70b541094d6185e223e25e2c7bf12da266400180010b4218e45e283f70ee50fd62be83f496cf2d9c3df4d5f8be6357621c8b649ab7186c4ff43f58496152c3a6875711fe281437c878103f60fd43034d5982d60cea6abc2130f6535562be8ab89aa7052c0a282929aa3003c0068161028e037a6a7c4ef00a92646007800d01d203940a680a513213536220899f8d2a267a6a5c02f001e003469b4d498062003400881b5037207240f14d4784fa184a6a2c6e71a87075c0c94d418b0e34e269fc5770d2a1a243db87c50c3634f62d38b2711a925164a2854c9a7719ec27e84fb05de0152630c00f001a318269cc013001a11141ba4d3781d2039409d81709a6b004c00683749a671e240f287b09a630b9c3da4d2f85ce1a2c33e4d259a4a1e22696c1d70e4134ae2d387be9a5316642d385650f7d349e502878a9a4b07ac3da4d23878a1202293c1e70e2d07c600082bf055e) (ReplayFast.packedGroup 6 0x1c34311877293c305d43d68443001e003407080e5133610940a683db13c12d7e148871693c32b9c3e2800100061c3431182a50f6e1ecc16a85fb02ea1eb41188b5f0eea32d44f08602996b17ec5034b5f8006000413e872103ae2d7c18b4c4783a60c22573c1750f5a110c27486850c4e2c7433e81d3188e321406980b515ce14f2642c4430851311e0e981750f5a35446af4b0383e200bc001800105a219f438b84e516052f563448a8296bf179c3894911853a08c4353879e91d323ac37e47418536311a26fc62b0ca905d63d982a50f6e08c400180010e821dd42fc84df0f7a05d424288e90efe2d7c0058013001e10dc20ac3df082923a60008003054a1edc3d982310e821dd426f87bd02ea12142fc89110e2e18ac14c86530d0a1f144f082d511d22e8a488c5f90006000466d800b122233a20bac00100060a943db87b304621d043ba85f902ea1ee403f895115152d7e14e8cda82eb137c3de800300021d043ba87b30bf20a943db82310026003c0ba870d1b060f84253877f082a0a74488c42d11da284a0bac4df0f7a07cc4888175054a1edc3d982d50f8a000400187170c5e0b4406081f1006200bc007842d12ae32cc67d82cf052105d615287b70f66244416a87c50002000c38b82d109be1ef43a08775018207cc5af81750efe187c4ff896f16f92d7e317845f000207c40178b029223137c3de8bd512221f142748b5e92230fc426f87bd000600043a087750f6617e415287b70462188c4e0879f1222263c14e86050efe10b465a4bd589be1ef43d9800300021d043ba85f9054a1edc118800f099e2d7c3e28623086e0f7c659877f190a356a5afc4df0f7a1ecc00180010e821dd42fc80c103e60a943db81750efe187c59b80a512ad05d61f88031005e12dc65a86850c4e2d7c3298d73059205d433e853b05f20bec573c3c300a9137e00180010e821dd43d985f9054a1edc118843514261de447382130002000c26f895b80161cf61ef8d5c89bf0a943db87b30f520b4c00180010e821dd42fc895b14ee10d40ad8a130f061d1c28c83b50d7e1cf416a877b129228641ee84de92b70004001895b0efe1ecc15287b70e2e18ac16887410eea17e411881f1090a2b9c3dc8bd519b52b9e1ef8b5e92b7000c00087410eea10d43d985f9054a1edc509877b133a23e61188d148ed30a7403f8499086207e437b8bff0d561e4420185e513fd1d063d982a50f6e000400187410efe0a744ad82310d4e1e443ed8ae68e8311143d988f90d061f142fd82a50f6e1ecc118895b0f7a00040018c6b0f7233ac47c876905361a0c3e2843100fe056c67280a5014e1d046988513099e134c21283e70e1934c63d982a50f6e08c43a28bff03f51d063d480030002121c61e870d07ce10942678c0d11a2145c3a087d691f30a9406088f899d70a943db87b303e200bc001800105a20b5438b87c50c561a0c33e84f3160533964ad87bd0002000c63587b9086201fc15287b702b61ecc11881f1005e00cc06286d30da2267447381f9042a0a6416882d50e2e1f1431582910d06194c33e8471098931ae21d8b649607301414b495b88822d943dc8c6b090a01fc06087b3054a1edc11881f3000600046758ce503f2267458187bf1a621a3c344877f0f8a17ec16a861b12b534c6309860f0b1e09fa672c00300020a6414e877f0e2e1a3c5ca4b03888203040f982a50f6e000c0008bff0f222c0c3bf8ce50d121f142d38b6a960703041528b0299d711045b287b918d6030415281f3000600041f3870d091e2c0c3bf4c6b854a1edc000800318d61dfc14e844101821ecc118807f03f22ffc3c88ce50d12356c3e24ce5854a23e60f988f898d7110406082a503e62c0e34788f98c26183c2c9827e8aa719443158716854b1ecc0018001002223e43e285fb0f6a0a943e08b030e7e34e43bf82af0d22154c6988d3b0ea633ac38687370c460f7403f8ce48aa71ed400080031a721dfc157862b054a1f0434886530a5a0044581873f0f66004c0078445187e1cdc63582350b3207c401780330f72131403f83e70c1e17d42bb85530f7e27dc0fd4d398002000c15287c10c6a34e40058d7d087600bc009800f0066106467483e1099135f6009800f089a31aa69cc2a50f8235f43df858d1a71361613d8b609afb0a943e08d7d1b0a1eb2675c45b19d5361622e85871a6935f63d98001000600443da82a50f822c0c39f88f90f8a168411a807f03f6186c2fd800300021bbc5ff88e70f22085c31c80a50932123c3de870d0882266a152c7b503e2003c00882a50f620aa410642a58f6623e43e28003000235f439082a515b61efa2e2c5c516b52b6e00980110b06277a383c013002215dc4ef46378b7e14ce5088b3e85b30f745038ca0854b18dc2be82370bf6180c3bd8999133a07ec0fb8d5502160c343d482a50e0e14cc1cd854e826b17ec16c8215026a197a31bc57d0c6e186c11b8ada8c6f08dc2be8ba30ef626740fb85fb0c6e35526becd7d1b0e36126c4c5fb05b2029c10a4d878fb610fc2c58d348fb71214009800f000600043de87db09320f9c0058439082936166be88f90f8a1ecc30d82370bf62b743df86350062004c01980110b2216e42b34adb95b62e8a1fcc3f90ee535f600180011afa1dfa6c1c013001e12b41f0841a9b031dec6bfc99d14691c1615286bb8d76)) (q (ReplayFast.packedGroup 6 0x1dec4cc8adb14761efa102c003000208143de870d0ed61dfa386c2050f7a00040018b770e7e1edc56d87bf0e1a1f143a58d3f1a921cf42bd87208e971edc10287bd0e1a1f14220800100062ddc39f86170aee1cf630d8adb1a7a1efa386c6890f6a034c0f882f70c5e297c112867d03a22782102c00300022ddc39f80d30e7a1ee43db802f03e2081439b807f02b61c343a2874b0daa1ab406280a5044e0b4418b81d716ca1eba386c7b700060004102873702b6004c0068bd50e1a2f2c28b470d8002000c39e87b9090e1c341f384cf18fd2f56009800d0a322f2e1e5844506e12d7e16b88ee95c300bc56d87bf01a607c4304857d170e1eba102c0d308923182017c001000608bc10287c116ee1cfc069802f001e00340088b5f15c21edc12182450f5e1eb42c981b50446037c072813d08b605c2570cae116bf0004001822f16ee1cfc06981f1044e2f2c5af87209797034c11781f1170d2eee3488610976f1a2c4b94b5f84922d7a5bbc1f1176d2d96069800d0022162467b4205845e07c4007801116ca08143d6822f01a61ecc5bb80d2971f0bb45c34b7783e230ba102c22f03e2003c00180010022094c12682050f1d2d963db824704161ec2102c7b11ad608125afc0b70f5904be096812f0cbd2c0e111842a83c7072c0f14ae18f66034a535c261132302dc4be47db8c3a23523d9c2e10f691dae347876a8e23075c14e8b8e8e0f1f6c31c40d38f66000c00087110eea17e4383842d132218143bc88e701a6084a379ca6b0f690a962bc8a0a81a707c406982990002000c3d982a50f6e1c5c16a87c50c5e2842069c00300021c443ba87b30e0e10b406987b10e2e29ac3bf85f913221bca388c4450e0f1c1c3d985f90f82000400185fb0f8a034c3d881f1001e004410582730e4209d439b8bd50f7a083414c85e1054a1edc0eb87c30e2225b457086830efe1f6c31e4ae18f661c1c2fc8a830f8129ae0f8800f002223b615a820c8e0f034c3d881f1001e000c00080110e2e23b41068299056a1dfc3ed8ae111da034c3d8800100060a943db81f1001e004410687bd0532082c4c887910f2e263c35687070f8209cc13a8721185a1cda476c2a50f6e1ecc47682d50f8a00040018b030d0a1dfc2ce8003000229ac3ba89910e0e1dec4b680d30f6207c4007801117760832581c003000223b43d982a50f6e1c5c16a87c50c5e0b445fc4af18c3a1dca535c00100061ecc15287b70e2e0b543e2862f0d122c0a476c99111d927862768d4e9323034c3d881f1045e2eda476c0d30f620a943db81f1001e000c00080111aae1bfc38087130f0a1c1c3e0820b041a09cc14c8c310e411c1e0f8800f0022034c3d8820b054a1edc00180010c061c1c3d7827111da1cda383c57d0e0e1efa476ca8b11d92476247861f0c790ff61ee848f080505d617c828e81a705d43d6844707fa05d43d680b5001a003c070813d005e0a940698d21179604e43da81f1052d23a631187a989a6306c4e043fd87fa1f1431082a50f6e1ecc1fe87c505aa034c3de817504621ea40008003054a1edc3d983fd0f8a0b5406987bd0bf600bc0b881750f5a08c4007800d01c2029410a86ff0f3e197c26784d313211ea62fd87ad0f52000c000842d08921dd430287791282239c588898718390ff65e2800100060ff427984fb00aa00bc60281f10e2e0be414b470f8c4a179a1fec1750f5a0ff44f087b30e1e2f14069802f006623a414c8b5f123a1f0422486830ca61b6c262491d82ea1eb44f0891d0f71278621e8b64923b034c3de87b3054a1edc118842f1ad923a63d983fd0e1e2f1415280d3005e05c447482d11ace1a02474c0d302ea1eb43d982a50f6e08c4007800d000600044748215014a0384216844916ee1dd2474c7bd0f6e000c00086ff0e021c4c3c2831311d21dd4302842d085e23b65b2800a91d31edc00180010892352c13e8d2c8e1f17e43e08d6716ad0ff615280d3005e05c40ba87ad0f661edc11881f30062000c000877f059e0a745af83fd085a11243ba88ed16f90ff615287b7053a05d43d687b30462003c00680030002038405283fd0eea17e4474821487fb0a943db829d01a61ef43d98c6b0f72126457841618462146a069c031005e07cc15289e1059e1c3c3e284e902ea1eb40b08b5f08861ecc0198a6b07fa17e43e08c6b0d12359c33c862d123a132c069853896bf07c4001800105a22bcc38b4a6b82ea1eb4000800302c21c3c3e284e9006200bc0f982a513c20b3c3bf84430f6e1ecc11881f113362f2c535870d0c3e32d41688b5e82c3110c007800d02c202d407043fd8002000c38787c509d227843bf81750f5a110c1fe861f13231b6c38643fd8f660a943db82310002000c4f0877f053a05d43d6844313221c3c3e284e9196a02940698215166e1bf43808485133a1e1467485390f721a241fe8774996b0a74221800f001a000c00080e112ae266c0a687b90e1a0c542478ae78e2225b44ff470f854a1edc000800313c21dfc14e81750f5a110c3d982310f52003c00685fb05aa186c5738215014a03840a683150e1e25044c3813518392b9e14e88e893c32b9c3e2800100062784270870d0c4605d43d68d7b07ba0a943db87b305aa17ec1188d7893c305d43d6844308461ecc57387c50bf60a943db823105aa278405282150dfa000400183db07ce) (q (ReplayFast.packedGroup 6 0x347e3bd8999168527ee2d389fa8ed71dac3bd4b518b3a2d4268dc48f0c71346627f842499f333dc033806106e133de1a1836899eb03ec24046a58d4a1d92676cd150ff1288e0328063144533ae2db864e995f13a465742cd86760b9c1664ce98b6e1952672cc830ba9336e0328061031609940db4cbf8ef618843b94cb980ae23ba65ac24b03f531ae0348b3a98c3025c20b46b180ca018c3584c5b85c2315408a828c98ab095c1044abf856a2afa622c59b0b2d306e004809c97c7082c103812117c530160f3820717fb0ac4159803a97c7071401d4bd58af2301a5e5c27304ea00820d1c1d303460c2a5e2c3df0876104a5e0c3b1024a00ea1ddc1e715b5040e034841681db1b64311846919c6197c1dd8131020603b25cfc2b70ca12e6e32986570bd617b420d855d04192e4e3138687135a2dd46b08b6c96ef0bc433e4b758d0e189c5b9c5c905de19ea5b6c7f1000a001c3c44b65968e24ac0a480be95c3261c09788d095b7025c1044a73918224345234a4987c2348c4f847378fca001c0028736947b08c410949e182b2126c28949dd805600b42db40018002346248dc0011235276e0008d1a9393000465f497b800233b24bbc00112ed25ce00089c892b700044bd432b80020caa4a9c00118b5253e00089da926b0004622493380023152025c001009501260008048802f000400b404d8002013200cc001003123d60008be28fab00043ea47c580022dd23e0c00116e51efe0008b6c8b7700042dd47bd800227723d5c0010f551ee600089528f67000447a403b800200ea3d7c12502320a4a31bccb90f01154e00080171255149e00085f1003215dc2b84321822e03f20fac677085506a638b800103ea06a434387610d221dd42fb86930eee0afc59d81e70c561b2c10485270f3e263c2a98655052a04544bb83208aa7000431581e70092048c2a980ff0529154e0008b3b11ea12b40be800b14e61cd2293c1e70bee18ac31b41f583520afc191871703ce29220d4c001057e012c0fa81a904d607840df8552835300040fa82bf00962cec29381a90bda19440df83b103c200ec2db812302f6083a0d4c0010096005459d8207041206ec09181e116ea00ec0d4817b13c60ea41b94527800207d415f804b0cae194c68f85ed0c4e07841038761035225cc0bd87750643149c39a41f580020afc0248019002e012c3d981f50ca617b449a87ae83eb000400c801703ea0c840f282288643000415f81f5067a2cec19087b30092012c3d7865112ee0ec42db81c3040e083c2f987b901b22f8a3dcc16f096e02720fac001057e1ecc024804b04de095c3ba87af03e90c8600087b3057e01240258321067a09bc12b87750f5e26e40fac65103ea1d8417387168f5f189c3d74321857e0c8408f811b0ca61ede2f682088f670afc19a833904de09b43ba87b302261e6c38b47b380020afc0248b3b02de1ecc4bb87350a4e1d8431389b90a4219f23d9c001002e195c32885210f6317ac21547af8c560c2a3d6c11f02dd1cfe08c80fe8c7f08dc2fc8bfc8a670ed467c45278b7e17dc2cc85470af216cc293863f000218842df88e505a217dc00c8017045e08ac3c482d5046e1c5c3c7873f03ce0abc31585328a4f15e400a879f0f421d444c78b1b0a9218042ea834b085a2e7a0fac527000219341d88599167607d44bb803b0e6a070c2bc8207045e18fe5078ba283eb19143268119052a1c5a069c209041a09cc0c040338d0a07d2009c29d0c7d004612f82e11725003e22b8a82801b02f411340038d2a24ca000c011085a034c009800f001a000c00080331a821dd4219842f0f5a1ef405b80e1085214ac1b8470789d22d1a019c0010006256a017c3f9129d0046000800315b61efc069801100661eb4132872104d21dd4017857d0de728f430440338e0e1ec437980330e0e1ec400080030022034c017825d0eea2b6c3df82590e4215f452b40338002000c019877e8e0f0004001870712b51c262bd8b248e0b0e6c382470795b61efc008802f01a6000c000807f0e0e1e3c131825f0eea1c842be89510c111c1e383830d002207cc06081911a820a12383c02f0f5e3604001800101a600441338775005e2b6c52d87be85bf33d43c842058e120b7a0f8c78116362e0202ac3dd0ee500ce56d8d2a806302f41164011840a034c0f8800300021ecc00887c505da089c3dc877515c21dec4b6803100662f1433d867d0292359a019c0d305da2b6c3df868d0b4e1c1c69a8013001a00cc21086810b8e0f641b94031840a034c00887c505da000c00087b30f721dd4570877b12da07c4113822515b61efc018868d0b4e06342b587070d02052468080548e0f18643834031840a034c00887c505da000c00087b30f6e1ee43ba8ae10ef625b406981f105da089456d87bf0062169c0c6856b03c219ec19a861917351ee62c3868b17811ede0f8820501a600445c787c480231edc2c580108f6f1edc6a087c08f6f000c000872115b61efc3d985a7005e17dc6aa47b3800600043d9877e8023034c0068011031606d23dac2e117511ece10280d30f661ed40f88ba88ed726642a7470d8d2e0cda102c7b70006000410287750e1a3524390802f15b61efc2bc86090f022c6c0eb8adb0f7e15e4009800d06e60f2c562474b89c211e239ec15b01891c360178003000208143ba85770c12) (ReplayFast.packedGroup 6 0x10c02386190c461fd44008a8987ce29b253cc6030c0210b45044a17818620140228043008e18c440089f389162c8a4e8c25119e103b63f885fb01da1fa411c8aa3101a274467849e191ee17d23b1c5bf0ec62e024e8c77911ce06c24a3c4d313a1245e05180de8fdb1bfc51e40ed8fe203b42fd880d047a23043bc88e7047a06c62fd8d6281db03b40d885cd8fca09f4224898b014106c607687fd0fe20b54061880500ae10c40ad823b0362135c26c87ed0e261d1418a88d1187a1464606829b0b991fb63f8823b17fe28d42e6c593088a251c3f641b18476030c402815b086206c43cf87a30dfe1d1c4f08517079e0f346c48cb8836317ec16a8a430cc616f42c4856c81db1d3c18686590186290c0218029008e11444c585930c1e185434d827d07be2d8c566809b122e01b427f86290be9030e55680c30ffa01840768abd15aa1fe43f88a950fca285c53040ed81861ff422580ed00ce173440a83df18be20240d8881100c20dc41bb834b0aee2e8c3bd899917a5190e03c81f9012e1fb22e6c0c30ffa10dc6a840ed81861ff425386428187030c076806700c60114021804707ba1d3c400844318d5030e0768443018503a617086b0818729e454889f30ff2355c40a80ed03622044033806300c20114021804701861a54406874f152a14dc67c87f1099e200424785cd080601e4074827718721ca62bf87e88b9b17dc30d872912921cb44a0877b0f22196c30085cd16a929e654889f30ff206c44088d57102a186c076806700c601840228043008e10b40618695101a17dc3a7853719f22a54267880115121fc424783dd18722ad4394872d12821e4432d8a790b7a32a44044c398bee186c02b80450086011c117826d174631bc3bd877912da1b644a088e7026a18f4234865b054230e255ac06700c601840748079156a101a548c9f30ff206c44088d57102a186c033806309422a4431c87910f161cb44a086c91abe10b40618695101a17dc3a78537099e2a926afc1b1102212846ab88150c3603b40338063008a010c023874f088614dc26784e110020f74234838f08012a460d885a5102127ce076844313e52a3e14f8a87894618f24f9cd57102a2a3c40685f703622044186861b01da0fc4033806300c20114021802b0052011c3a78cf90a6e2004267848f07ba2a1c54889c10cbe1fc416880b704b61fd407082cf03d627cc1464a91951e20343cf898f15212a1e26783f100ce018c03080e901ce01e454387f113821e7c1b8872d0696101a547cd57102a03b46af82d5151e1fc26afcd57102a03b40608d5f0bf6313a6afc06301da116c0d888111aae20543a780670a6e133c30d865f0f3a25b4076845b00c61d3c0338537036220440228043008e138469088008143018c030802901d2039c03480a09abb09a430a4a919aae20542fb80ed00ce01842218a091521355e07684431aa3019c031874f09d214da6a7c77b1a9316845064d1b80ca01842bb857f15d532be1f780fb0c6211f2583c5a70af22c1a4d8c34b0abd03b60768aac851326c41fe40ed8fca10cc144880901da094c3fc8caf102a17dc68d877b0c0215dc5304caf8d1a32ba68dc96d14f306c4408861b0e9e01140218047087e33e440085a71a3503b621981b11022015c0228043008e29e46a484cf09d2138440a88010bee123c1ee860514de1dec3bc894101da196a6a4c74f00ce018c6a74a798e9e06c4408806700c6011402180470c3e357a144c1b1102218743f283f105122934219874f03622044033806300ae01140218047087e14dc26784e909c2205440085f7091e0f743028a6f0ef61de403e89490db225042008ce308d2196c32f838f026230e2144cd491aa21f9421983f11aae0a246ae8a789abf20042708d4e9abb06c42ce881094f30a640d88811148600ac01486c10c7617dc3c88815131e1a3430482cf0aee15fc53c42898e9e06c44088a43008a010c02386190c3e20043fa84e107ce0a242fa4d578fca08bc126825504a609043f687e90ff21fc40bd831f03ca1f7c3df4d51805600b40d885b8970b17cc1f5809d041929363f2822f049a09543f687e902f629321dac3b5077a17520d8cd490d1e20343428063170a019c0d884cf1a9f10fc29b4d4b8b0a230a561cac30625352621f80c294f3343c3f441b18d261fe440a85f703620b4416a87f10fea29e45524cf980ce018c635c4e10a6d2e16254864294f31e7c4c7862b102a17dc02280470b9629e455f87ec94f715fc5344a799486091c3018ca10aee26be4d787e8836320545c288090d261fe453c87e515261e7c4c78a7b045e08f412882470fe21fa43f6817b03612a4e2fb8aa494f7110c5494a798d261fe42fb806700c6011402180470e9e10fc29b84e11002188c32f879f131e2a2c65287fc941308f453c82531411290e521802d0a8231ac67c4a4394861f9453d85ef11e129ee0588a7a9a8302dc06f4a43885a00b42a08c6b19ee2024551880d14861fa412a8d1f14b51aa63bd89990d5134fe10580690f7d05460a885129a7b1a143294c6b8bde1d3c21c84171a7a0d0c635892a8ed71dac3004d3d8a821d3c40485ef0836028c2094d3b895a190a69cc06700c20d941b94d358c42196a698c0fb052934b60bd8591037134ae2bc880c9a4717c412f8226997b17dc65e4d21891e2bfa194c5790651))))) (q (q (q (ReplayFast.packedGroup 6 0x204406188050ffa126437a868b0ff2166c35c87e5008a010c0238c6f0142004c13e87910d631c243f44643808e011402186b118de2b54408859b0d521d3c35c87e50dea245c60f860f0c2632c43fc8577045e0a744fb8642922f2b5440886a90dea011c02280430d6231bc2cd86b90fca030c40287fd0142126413d827d0ff21fa4009857b164d1bd635486b915651ac635486b9138e1f920c2ca4b0bda0614354874f00f6205434189dd0c9d0616354807b102a2044358868b0ff2169c0c246b190221aa435c87e500f620542d081850ff209ec1664185808e01140218c6f14fa1fc42a3802b04620a740c286b10fd207dc37a88ff0af6152a358c6a90d721f94032806104fa16240dc46a98d721f9440686a90bf21fc4504807b102a280c35886870ff234ac48b822f04ca18243f48d450f01245e35c87e5101a1aa42fc87f1016e018c030891701cd296e15a86548d771aec15346a980f6205450186b10d0e1fe44068d2b0d5229e2358ca03101a1ae43f280c31022169c34f86b1045e09dc13087e90fe217e46aa46b19406030c34f88110b4e34ac40686b90fca1fd452d8a0f0d61296e2fc89910fe11ac6023804500861ac46378d2b101a030c402860111822ac457446b19406030c34f86b90fca01ec40a826d0fea0b9c3584a03901a15e4406807b102a2b544088a03150a296c3fa4a858d721f9461c87f9150a1fa41288aea9873030c402842d085e1d3c3fe8097196124f61f3893c950b1ae43f28271150a08f43f881e50d721f940c580b704512a1635c87e5150a2bae6a78608940720442d0807b102a0114021804718de280c57587f9181b2c943c8854b11aa23fc2f087810c052bae03d8815008e01140218c6f1406204435c87e5059a09843f88d490bf2337a166c06500c600ac01482cd06792b5603d88150c4e151c3a7802b005a33aa566c27108a6025c6004a8584e2030c4028063085a10bc60080970ff929860618805008a010c023849909162b543fe4a5b8552288a519c2e70cf528c6313868713711ae606188051546203435c858b0fd20954051877b13322d0c406476b87d60fa459d47158696291a35ccaa3101a030c4028a610d711c160f2825d0fa11ae668f80a287f30bb44f440a3886a296a03dc0450086011c551880d0bee028c6378aeb0ef61de44ce88e700f615dc56687150fe21f945308a350ffa03b610b80a5125501ee575877b133a011c0228043014631bc551880d0bee030c402805707f21f9421a824d01da1fa46aa876b03f628d41cd807b0d7103b6551880d018620145758779128217dc3fa87051022186c076863f89ae2602076c3f90fca1c14551880d008e011402180a318de030c4028435049a2bac3bd896d1022186c5fa877911ce17dc07687f900ae169c58386c1093a0a64350863f0fe23624468470581da1fe42a3802b005a1d3c157862b19d118fe032806304be0b8419943f981da1fe4032806307f2186c40887f5055e1c143f482770c7e28c2382c047008a010c0518c6f154620341fc87f501da1fe430d8811055e28cc6068a850ffa2bac3bd899d0bee015c6aa81f703f61dac040870487f3011c0228043014631bc54287fd15d61dec4ce8999154620342fb8c390fe208dc1fc81fa8c7f2a8c4068047008a010c0518c6f046e03b43fc8aeb0ef2239c3bd899d0bee18fa61cc0ed0ff2098405b897d0fe92a1621e8a848c7f019403180610c7e07ec14c807906662bec06f4a8595d61dec4ce8047008a010c0518c6f154620343a78a84981b2bac3bd899d008e011402180a318de2a8c40680c3100a10b4217874f0ffa2a161ef8a8503f601e420b4aeb808e011402180a318de2a8c40685f70186201463287e50e2a1804558860315d310b454287fc8e2b028c551880d01da1fe42a3802b0afa1fa413b81850e2903a63f8825701d21fd2566caa3101a03b43fc806500c215dc2be8aea81472a8c4068579014620442d08acd0ffa03b43fc8aa3101a2ba42fb89d495d3030c402806300c210b421a8ae8959b2a8c40680c3100a10bc051881109322a8c40685f70c362c1a051caa3101a030c40280a30ffa10bc2fb8328814703b43fc82bf0e9e30344ee8655159a17ac1a580a3083527762a389dc981b03b43fc82bf0e9e196452183df08260d2c1ab87c7159a17d4496c62b0c8224b2566c74f01862014551880d008a010c02386550c5220042698cbc8137002404d4ab58492313a557cad10cb9285e24c8b5481db03b450b85bd148632021cec39d07321462504c0c3100a10bc21a87fd12ca1f924d7c4cf168d03b64068aaf1412285c2fb80ed0b7a26bc53c87810dce290c2b6858b1a861fa2557c80d0bee03b450b85bd135e29e43c086e7148615b4223858b0fca1fa41298d42935f290c2bb857d135d285e0768a17155a15dc521857d1523230c3f44a17955e03b43fa8a17101a29e43bc894115221dec4b68acc942f1fd450b80ed03d6084452185f5181a1e8c3a38ab4981b07ac52185f51523030c40280450086011c54883e718192ad60618805189e056c55a4769848a1da250bc0c3100a011402180470c3218ac31888111002285c2698ace981b2004269865a95ab0f844004acd94862af45368a1710212af63158a6c956b030c40280450086011c1f383df10021ff42698431090e144a548ca43008a) (ReplayFast.packedGroup 6 0x1ec404825701761f7c4d982d1102a32a421585bd0c12133c4a1866083ff04cc3fc802d1a3607fa016c02b005a16e4313892c83ff01ec4048a43008a343c504413393de01ec40481ff0f3e1e744c786b10f8e17b4551880d0c121ca41a583650ffa18140998a5910211f1e4f781ff0f3e263c358807b1012290c3e3880d0ed6019c0308c488f8f27bc0ff879f131e1ac403d880914861824394876b86b21f1c526472980f62024521856302f61ca2358c07b101215dc2c68609101907fe03d88090b06019c030837312721fc4358880d0bf2278440881ff13de01ec404834b06ca0d643fe87c70c0a1dec4a489ef0186201452180450086011c2fa8a4b07b628e440046b180f620242c689390fe2030c4028a4300ce01840228043008e1114307837906b21f1c3588a4b0d0620044a388148d6301ec404858d00ce0184222837906b21f1c307830d0186290c3b585f50d621a6a4f7c07b1012030c40289ef101a2c5c3fe84310fca28fe13a8b60927301ec4048939085a27bc406825d0f9127be0618805086a30e43f249399272271e4f7807b10120d9469d8c92927324e44f741338186201424c80450086011c4a4840107ba04ca49cc07b1012160c49c880d0ffa030c40281e51486019c03080450086011c51f8a4b1002121c52c86050ef625244e34a59948617dc40a8627149b1dac2fa4a4b8c522e9251fca43008a010c02383db07ba2c643148800944708c40fb4a09831e15c2501c3df0be927de22482750c2927be40889e18b3a015a4eec1eb05ee08924c4c1e5016e096c114490582fe159237ac3df120a106a31fc5f70c7d173634382af14450b363c88ae2814312645aa85f716cd015e16680a100f6202402b880d0b1f09bc5b04057859a02842e680570ffa030c402849900f62024521806700c210bc2c787910e5a263c37a898900f2100c20485e3069618042bb83790ac6111c1018a4c931308bc03d880900c60184105817b0fd2095411f87e51a821fc237ac0c3100a10bc30489891a361fc2166c0570ffa030c402849900ce0184166858f0f221cb44c786f5101a10bc62886090bc615dc4e3c40106960dca37ac0a10dea1fc449cc25d122f01ec5b088088deb030c40285cd0ff2163c3c589411486011402180470ed617d43588815128e04ca2c7c0c3100a173402b87fd0932290c0228043008e163a166c0c3100a02842e680570ffa126452180450086011c166858f8c722f3430c89e110010b3611787f900f6202403280610f22263c166880d04a21fa40bd8a59037215dc53c42cd8ff2163c3f4824f0472313a050c2cd014208bc0238045008631bc02b89170fe208d437a87e4922f011c022804318de08445328ab50fd102861178047008a010c6378057101a09343f2844701411c2603d880900ca01842c289ee859b245c40687f5059a011c022804318de015c3fe80c3100a12644e3842d08621f94050893904f61e4400987f8859b011c022804318de015c3fe80c3100a126431a87330e5a1be43c8801316aa1fe440a87090d161fa451182cd053209ec64487e4938f245c4068047008a010c63785cd00ae1ff40618805093218d452189c70f22004c3fc89dd16aa205434585f5059a0f6c13d8a190fc9277602b87fd0186201424c86190c71271e3fa8047008a010c63785cd00ae1ff406188050932290c49c807f14320ff41ed88010c6217d249ccbff122e20340238045008631bc02b89390fc926963f2806300c210b40708b15189d245e02b87fd018620142178047008a010c637849900f62024521861d0c721e44396898f1312181430487f10bc615dc50c84010fca0d2c66d8c328b9b015c3fe80c3100a12640228043008e1734406842f149631bc3fa81eb0fe208dc572898883f301fc11a81f88b9b292c2e680c3100a015c3fe849900f6202452180450086011c6378a81134a1f94218807f138e158c1a5894b134a1f9402b87fd008e0114021891718dd271e03d8a96934b011c022804318de015c3fe80c3100a12644e387f900261e445ff89a4938f09ec37a49a580ae17340238045008631bc3f48a7d0fe208cc49cc6f504f633b22e6c0570ffa030c4028499008a010c023858f18de187431c879117fe173448bca35046a29fa384c58f0d1609e416646f588920282358c62f0fe9163e03d88090b1e019403086b08d73025c138820a8d6305ec51f46a984fa185202bc05700f620242c28d388c8718bc2fa405780f6202402b85771a71061616a8a3c82671fd4318880080af061403d88090c6a290c015802d00ae0f7c099893903ca0d7c0bf8c428267203452185f50fea030c40280450086011c3178631102a20042fb848b16aa1e444c78a090c01015e0c2880d0fd21fc42fc823f0c061dec4b68ae3030a20343f487f1047e17e4301877911ce015c10b81330425015e06188050fd2061440687f1047e17e430187811636015c24f89a5093a1a842e088d0830b01ec58b880880f7166c03d87910d6201ec3c887510d521bd42cd86b90fca09f4612861480f7011c02280430d721f94354870915a631bc03d88150c861a2c3fc86831022166c0c28a4311aa004c30c8a610be91c26354807b102a190c3418811018620143fe84990e121d3e47f879316451c2635487090dea1ae43f282750c2a15dc51d470980f6205435486430d06)) (q (ReplayFast.packedGroup 6 0xaf415d803a95c32d8c5e28121075e00ea084c29d0c361c4c3c8879f062a2dac4ff8ae1021231c267dc26904ce008267cc43b160133b625b86271a7933ae3138ce98d0a2fe266fc59308a2099c30a4cdb84b207945f14cb99972207c11e881a9973094c120885a996714fc6848534991b18944374c898c5617d2635c2fd031a238c2f68224989f15fc6884c4d9482320a624c1d71939310e2e4867a987b0a540a180fe855b0ab4155803a98730ae415b803a984b194c32782b912ed30461708224980b08e40d84bfd845e082c60a493b88be1f7449d4bc19142121c44c402980522f025e5c02917952f8e0148be297cb00a46024001805200024edc02913b5272601489c892f700a44bd4977805225da4b9c02912e5256e014895a865700a419549538052254a4a7c029129d24ce0148932800b00a400240078052001a5ebc02918211f1601487c48f8300a43e045bb805216ea3dec0290f791eae01487aa8f7300a43dc47b380521eca010c029004100ee014803a8e7f0a5414781430e7d2e960fb81fb0a9e042c1cd8bbc971b1c242b94a8d84ca2a325c2c029095e12ac01d4b79887a1062566c3e307ca005a0b3c02908b217b42f58271159a025c20c81670416105c1d681770075246e04b891a96cf189c314889c96a309946174b3b8052276c3288b1f8386083258bc029000e1dd257dc02915f613f427d800495f700a4608877495f319ec3b5822c95d700a43e285b895d300a40bd8d0f0ac60ebc5f14ad587d602fa569c02917f9246e0148adb0416246c567c1c1024a0b2a55fc4230856111c05f47218052001c3904ab9971a175255ac3c715670f9c241893d08f22ab608c880c954701a405f4a978c5e05d2548c5f10ae22ccc542c1d1031d12d601484b5097200ea540c2d50cc529fe53e88b10c3e227253ec61b0c46226a53cc579157129960148005000e1c5a530c02906ca317c2af85630fc20ec40e1803a94b3162c2b84a4d817608b2406c1411019290e2478b54947309044224a218c4a1dca500c16b0a7927be30e805493d30bc41778c6e93c302e402440ad815a01224e3cb1b0bad26a630d8b550bf62b3a4d3c18713d119963b9879d0cc9269630e8acf1645252e3c889398ea2282a49ac5bf10ad24b61738846922f31bc17d884691ef349c31c4815806a1332408c5a710e5203603780fc901300a4002897a900b2f94445848f11291ff61d1838a8ff30efc241847902320ea426643bf877e0e7c1ec47f58f1a120c23c8119075a13323f8c0b508491fa6218815b0e5628623f2c187044905ce03f82450e7905c60b881730236007c07247df82921daa3bfc029000e00143bf47c786ea0ddc1d3836882c305844ff478f85f221620dcc01f03711dae0e887088e5302f42124709805224d237bc02909fa30440028b6d0032005c11646f597ca18e2377c59b1a151b1e1ef8b848a6710d429946b183da1f7a263c029022a00ea261c4c3006e131a2e6c61d16a1163e1258d548a67094c4d344078bee196a0ffc05f0a6504ce3158abe8187097c694407b886e32ca031c54315f1015e0378cfa808f00a400280070f1d01162e3802b0ae1010e0148005000e1f52016c18b107d00ae4d4802980f620242c1802b008e0114021802d18de04cc0148247048a31344064029955a018c0618805085e011c0228043005a31bc0998a43005207dc4ce877b0c1215fc548402982661fd40f58a4300ae204431585f5053200a447b8b7882672c7c0ff87fd088e04ca0ffc02b008e0114021802d18de1fc41188aa3101a280458f842d0c0a1dec4ce8057102201ec40483651a761bd2099c02b005a2a8c3f28047008a010c63787f1046220345008b1f085a360430240618d8e1cca02bc02b008e0114021802d18de01ec40480c3100a290c02b829d0b32163c2af87fd0696126403081330fe228041188a230dde1bdc4ce8bff11ce1aac3bd879118a218f440685e5080e100403c89a48267015c2cc858f0ffa01843f286b119b61fa2074c269191901860158047008a010c0168c6f01861da4402402b80c220340998047008a010c0168c6f00f62024030880d162e1ff42c687f901862014521802b04f61f94218807f01d2204402b84990b32157c1a5894b146901961578b948057019403d880900c220342c687f900562eec408402b805a01ec404858d148600ac02b85990b99019603d880900c220343fc827916c101860308063938e1ff2030c07b101207fc3f48591008e0114021802d18de01940308063045e08dc51040638ff207fc3f487090186201421785f90c0a1dec3bc88e7133a011c0228043005a31bc03280630e5207ec0fb87e500f20a6413b8bd715f60cca384c7090fe107fe0ff80e90d622042394c99d008e0114021802d146a31ba358c0570b3200b40c8807b1012290c01585cd82fe15822c7c07b1012290c4da40e98fea1fe42e6807b1012011c02285cb195100b6016858f101a1ac43f480e904a21fe2074c58f101a00b407486b1805a08bc03d880900ca018469640e98fd208fc074458f805a04ce1178916805b01ec40481330ff2163c01681ff80f6160c404406784ae0bb4112402d901a01ec4048a43005a1dac033806106e500b603d8809148604cc3fc802d0abe0d6459d8d0f0bda17ac30c804503fe1ac40c78a430ae11ac609987f913de) (q (ReplayFast.packedGroup 6 0x1b643a3846b0a261444080812b1905361e17e82ff000d360e24284129aff162c46c4d5f89da16a26a5c6270be92fde01886730ae91cae6c484fd0e552eae0fa821a9217171c2b941f58b16062c52c88d90ae617bc01881f50fa702f469c472b9b1213ec0024031806208b45268d391acd00c617f8030843717dc6af81f10bee215c10d8887048e242c5d580b7017a02ec416872b031a062c38480210ec2108c27387d311491cae5d585f70176358c05b890b043607c42fe8a59084615d41428d870e5608925d5c427121707c42fb88570436221c48580a5016e1084416842d048e17dc5a3843f112622940b98d7f0da5242e21681f10bee215c10d8887048e10ac5d58447125620b44498d4b10862fdc4fa890b0c11352e2c5818b0ae623646c3822c9757315c5d54c3b8ed615c25d5c5f716b2210c21681f110ae086c4438247105a15fc304877b133a24ac51a889296b315046a545698ad2224a10dc21b16b202ec4954ac7958e1dea5acc21b125617dc10d8965017a1d845ac818d03161c24398c0210e612d666b1896516b200845a3843906ae1cc45d58349077e0e7c270838c96b3358c52c421b8bee224c61d821b0e5717dc395421b8bee086c05b8d63105a2d644218d2d831629625acc57f16b1086e2fb8a4b108615fc5ac821b10592d660f885f710ae092c5ac4c3b8bee07c442b80bb03da292c421824b0afe315c4168b59886636043044a4b84be231a4e5c92b126702ec6b14731968e10e41e08baa8e5707ac43c4569890e30ea10fc3a30719086e685887883e317dc3988d5f043e133c696882d03ca178c10d87b103e21d8405d8a4d084e25640c689c9085a221c452815b1256224c2b48005028a13d403b889d00f2121c39584028ad3133c27883c9113a32a42438bf70a6507c610f8569029217dc39885451abe086c3d8884303ca17840f884e7000e063411285750ae2095c2de8583110e22ac2cd8b810ece1d943a888cf8eb6291c622834b06f60d220f8c21f0bee1cc42b4842102921514696882d1abe086c3d8884304aa00840f288a5086a1f4c00384ff031a15c42c18a4b03e11f4e21a85f70a8a178c1e084f107922fc45d5889d19520d2c44988ab090e272c05145698bee1cc42a28d5f04361ec410f84cf1a5a20b40f285e30bc208b42138959031a10b444389c9114a056c2b48b330792001c27a889d1256224c24385330a262fdc3a183590db20d241bd84688ad320b445284cf0aee15ac299854512560db44498bf1090e010c27a889c843717dc6968731105a087c0a58d830056139c452843504460634499889d031600841e0821b1b0e07942f184270ad22ccc2b687610a821f4c4558bf71126121c1b9834b16b115a62fb882d09ce229421a884304aa133c2f185e10aee15a4304877b12921b64495836d11262fc424387610806233c2354d838bee1cc410f8d8705a234b441681e50aea17bc2a28761017635ec213822904ae360c4434d8782960f240e98715800a001c3b0421f843e17dc3988d2d105a36246c3888704a61d842a283e90856108c0a38223085a15d42b881d30aee160c404860911560f1c3bd834913321c526c1c84304a626346c14d8981760fac2154d878e6217dc10f82e110f1360e21f88a498e70bac01581e504ae0ba44048228843f17dc39881e5043e360c05d8d6318e617d20f8c8b10f622fdc455884303ca08942ba82570b7a221c2ce81f10c1131ce05d8c729b0710ac6afc3eb18e70fa43b0421f8bee34b439885e90bd6360c63985bd105a1ec442182550856108c05d842d0afe18243c08b1b1abe095c10f88870ae2075c2eb859b0b0622aa6afc82d0f62210c12a857f0c121dec4cc81e5044a1dac02683c706920d2c5238359115531ce69685e90aea17ac2f487b103ca10ac10f80bb084631cc65487d098e710e46398d5f1a7d360e2f580bd08551cc63988d6189fa02f40278d3b08560fac02447b183ca09645c347318e621ec417e82f71ac213a469d842b07d61c5a6bec299041135ee0f28259118d1cc63d882fd1ac21cc4336866f136634ec21583eb009926ce02185ef08551cc66b089b30f620bf41688d2d03ca35ec1148731045e35f46bc85c71a76341400280470e42263439b4d7d8f620bf417b84fb14c935ee01585c709f635e66b9842a97f7063438485c717f5271e3c0859d138d1ec60f28d61045a1ec40c68d6f89f61c223d8c1e51ac208b40c687090b8e1ec43404c498d3e19f25d3c62d174d263621a857f131a31226b6c123013935ae0f282590fc9358605d8d391ac2359e2ba8d638a8a005a6b0cd39017634b40f2821f031a062c4bd84fb19521f445a387bf8f7e357e04e80350301355e4b68bcc9aab06ec0f04d518b1615ca6a2c5e90ae9350622784b5082d34b605b8d2c9a7b063417e82249a73171c2e488089a5b34e4696825b03ca08a40c680191a772f5c1f4842a931b26343044d399a5a02bc0f2825b0452089c17f802b07d613ec2154d2d9a5a17dc43c4d2d8bee34b469c876107d2315a69cc3eb18ad34b612d81e505ee30ba695c84310ae2c3c4554d2985ee35ba693c1c903c1346e32286911a360ce419a811f04f60a4c1478a67027207bc25480fe9a370ec432281bf0f5e00ea685c26112f93426049820898e311640f28989016e30bc05989cd00552dae2198a12857b) (ReplayFast.packedGroup 6 0x74c6a24cab995622a25eccbd9116136e601b8039059536de440829d10a136d60a58143135611ea6d9c1d7110136c62ce859b115136be02085fb10c936b665c86029b570104455888710d208f45394d93808222c44558d931b551bbe453883f0dde220a6d2c61d1b4936ae42189d1110d36a660a86029b4f2eb46d2c62111612e4e5c988929b471d3447f89410f02197c30188ae88ff052c0a1847b88f617ac23f4da1822a03f26cfca47115115362a688729b3b0af46cdc257040d36661b684229adf35bc4464d97914e2f4c4564d9584da2b6a6c9c90d17b1360e60b86088b1f01042c74d7984e6081a465c65f119615226bbc6550c9e0abc34e4d6f8932227a684c8b1115a32f44544cd5911a224c65e888e9993331c41b4cc58c6211fc143865498df010459f4c51839e0c225e3c1ef052d2eae0208c50972710bc27088a492070fbc4814a0f82f609ac10747ab8d2633143d549d389d6139c38a497b8082274a476c1dd05d20cea2fcc1e711d907c61f08a4913561202020c1f10bf20102467c35506e60e7c1a4478f80760af468446f3875a0af22fbc44b0ce1028e1a58d82808317dc43480410de6028c5a3885c8de713ec27e8b6c8147028c20fc42308520fa41f58016814717dc43480a31726219c2f086f310c615e42d38447083e24f442f870b891e2ca220fc41f0bee21a40518b9310ce1bcc43185a70af2178402b870b16511e262f8820a8e1712142478d7710bd1bce2fb88690146010437987890e7201042fb88691726219c3c482f1083e150421685e30bc2005c33985bd0b3a1c2c2c2878f19fa218424c835915fe0d243c9837b0ebe165a3c7c8670c5a217c24785cd0696158c2af834902f22f1a385c0410e1519ce2a086728f13150469c86728de717dc4348041085634ec1f5878881471bcc051843f10c11bce379842308520fa400b46f383e217dc2fc88690146218427483eb0f0d028e2fc81f1008217dc43486f30b161e3c4678573195215b44fa88630bde25ec2bc842b0162206c65c8a0f0145233e0f885f9008217dc43485c716da13f439c897b03e217e402085f710d2171c5b684fd0e7216f4379885b0bc21e241f48d3b016a206c65c8bab10c6028c3bd8999119d2eae2fb85f903e221a40208d3b014a0fa43c789b310ba10bc2f08359161e0d24422837b02e6165c3ac86d08f1f162c2cc859b10c615046548a590b8e1dac2af89f506b21e2439cc3eb017210aa379c5f903e217dc43480411366217442d88310e16218c2bf842f04a21bca385c5410b062822339c5750ada16140c7450987be0ed621e8c6085bb0f7c21e8b79012e105c1d687c513b6087e0bb820e808317e40f885f710d21724020820583123542080c67f0d02189c34f40418bee17e40f88869040a216c5c988670b3a07c42fc85f710d217243c78ba710be087c430820510b62e4c4338101106215fc3f78bcd0f261e2c58d86c905ba04dc1da804085bb07c42fc85f710d217243c78ba710be087c430820510b62e4c433848b02021fbc2f185e108d211ac1bf81310083010438582dc840b17e40f8878f0bee21a42e48cc9061a087c2fe869f0bee17e40f888690b9208146548862840b17dc2fc81f110d217243c786270d02133c41882510afe166c33987390ece2d4c52b85f903e2087c43083cd020217dc43485c90f1e2e9c42f87ef0bc61784284846b02620812339c751198d087e2fc81f10f1e17dc43485c90ce504063c785f70bf207c443485c90202216c10f84e90d1a19fa10fc5f903e217dc434810110b617243c78ba710be218465485f903e217dc4348b9310ce20c42bf88630b4e2c9c5e641018bf207c441885f710d217243c78ba710be335463786270d0a1a0443084cf10b2087c42e842f090e04040998844843f014c1ef8bab12f61e241ab8c93043e0d22637cc6f19ab17e40f8878f0bee21a42e48cc994be2162637c5f903e20c343c785f710d217242fe869f0ce713a4339478f8bee17e40f8878f10d12fde2a085850add2de61ef809716f12eae128898d103602c44784ba5839e063a56fc78d06e527d627e8d6e93672d1c49584fd09f620224bdc5450f111c862ba8d63127919ce340862f10b119c62a0858314c119a6663859b1991086e0a28ade83e32eac10d81f10bf2149c2f485eb0bda19a433886750ce635e41118bf68ceb19fc3e9842a8ce317a427e84fb0cea19c401880428def15fc41d46698bf207c410d8bab0a4e199c334862f0bd617a421584230ada02dc4238bab0dee092c66a46f7843617e40f88bab0a4e18bc419821b0bf207c45d585270aee10b4304877b133a1e043738999043618bc2c1819710e6153c2a5839b174a1c6c40e89f5069d149e4bd84fd09f6149c337866b00621bdc2f880428063063401885f10ae900c60c680308a4f25ec27d84fd0a4e02ec0f6800505fa2be2293c97b09f613f429386778cf60bdc17e8a648a4f25ec27d84fd0b9219dc3b58bd70dee31bc39085f10be6149c125857111ea10b4304877b1332331c2c1873492f736246c9897b0d02238c3e9842b1a7617cc00c822c92f70bf417f866d12f601342a28d3b044615d24bdc97b1365364e4d6867d1b230bdc17e82ff14c9363e03c8d1c990b02dc6424d8d85360c626c5c62f052d04ae05b8261045504062bf824b0bc61784304877b0f06)))) (q (q (ReplayFast.packedGroup 6 0x1e345608479099e13cc3b04e13998e20c2021c04b009a01240214e118b7e22c2707c29d17d538363bd896d17d9382e0f382a91b29381e1b383a08eeb079c70347618eea1cd465e876081bb083406e82069c1312644504d939b2622ba703cad3051d3816439883310d6380e2df8668967b17b459e4e01831a0892143c587050d37fe1f08de503e226ac6d0c0511b413756106820704ea027259ec5f3090231ec59e4d758c5a1a246ba4d5b90f2211c6ad886a9b673754423474b87ce1d2a6d1c3e71b4525561f389548e1b21dc6d9887088f705240a0847a835f1c340d783389bfb076c0e34dfb90ae091c4434df983ca09641034df784a220ca6eac29d10d50a1e2c18286984330844014db3893221b2533c335067209dc5334cd99b6620f2143c3e7050d293666c86028ad70a0c3e842878ad637543148287149937d64318cbd10c929362b58dd50c5229326f9c26b041537c611b824d103515ae1f3856a949b0da43c6803706da29326f5c4f31bd51536300877b133215326f7c5c9031215d26f6c06f002d37ae3408bfd08f115ae2c5856a850f0db41434de982ee081a6efc069002d368e2708d988ad736f4070834b0aee0db46d1856b1bbe0a1c242887713f621ca143c28703e2378c20b4ddf8ad60db46cc846f11ea105a5fec3c7135515ae1b689e306d21e3401b856b149b120440684268ad717b45fe856b06da0d2c2bb8427002e2934058847f1bbd301e4578b93180d2cbe0208b2e97fb0da401c81810bda0db41a585771bd2109c05d847f10ea378447a8bfc9bd317a43ea4de790d60b5442c47ad86720cd413687ac91eb109c03488f49bcb11e42408de3828a36826f0cddb0c05377e43a8ddb1812180a5ecc8a1105210c4447474f915622c43a78bd89bbb282c4394c07915e301c5ec4ddb8ef626644398bd310ed375625689e2850f11e414380511355374e591887281c3161c070455b83ce060a2aac4e3000d0386070836d0686156c2aa40e19ba60d94070477783de23d2070c0e11ba6368c24284ad069615dc1688b47099e36943bb46db89e61b6a1d0c1e70741374e070858313c5373e0f385f49b9b051c4044dcb81ae14f26e3cad305291ef634887bc9b7707a447a4db582460494106430b80a20c2a6cec2591bb933d605d8016998b0af45074c3f83ca36724c6c253131928063468a009513096c6ee477f83ca37523bbcdb11a1218e43c8878b0ea225045ec865f00821c52185c05306151c5645389fb115919be3488c3e8ab7052c6e381cf03a615d22aac3ed08450e86569820c860708f4301428787c2372c23e410390c6090441340e18206156c6da80e10c620a1c2aa864f0caa0adc15c82af00760e84662866f06051556081836502061634081855b01c20a1c6da855505a215dc3bf8a8905c211fc6d283e71916133c27084f10e2a001c002865f0eea002c3bb879f131e2ac2645c6311206373c23c4a898aaa1dfc6da830395120c22143c63100a6072c6dd89ab15821204025828701ea0d741814a898aaa2a22560c63107de33d2544c63115111dfe279877e91bf11fc4578dd90c051c5e0f48ac088ef01bc21540e188ee03840818db50616073c0e985550ae911fe0208daf115d03860708db51ba611fa021c5cb008511de08185550e2e11da465c2bd04191c5e1f683ef0e2d11de31684f308ed1f6660b86028607071c01d40e181c236d41838dbb0606040c1b683591b9a109a142c1e51a7e08a2070c4f30c5a038414283ed07de36ec0248300850b11f423c8143135603f6029830081c318b4081855b0aaa0bfc23b85f307da0fbc00c8015002e373c114847b1b4203f408b8113191608341b6859101c20a123bfc62d07ce11de2fa847d08f201cc6e7410385a20d2c2bb847707c236d4081863103e203ec14386551b9e11e43ec82e305c20b9c6d284cf09e21c54003877f16da1cd42fd88ca8fb311dc1f081030c6207c407d8dcf08f20a1c32a828b1b6a15dc3ec88df06120d5c02548df87c218c446f47d98c620bcc17b83e10fb217d41a1843b11e91f661a584cf05a213c40158809162e08a402087d89b9f26ac19f804c820711dc6d18dcf06da36d46ed830b07c20d5c02581031255301e4868c069bb7376c6da8dd29bbb07941054ddb86da2c026ebc3e11bae11ea6ecc869046e215a3ecc22f0fb1375e6d08416919716844654dd584ae1f426e9c2e909e229926e8c007000a23d26e7cda308ee36d4183830306ae24ac6e6c0bb009536d60288db49b9736841b684169b9308bc6cb4da389e611fa6cbc87314e621d26a2c271041111fe1b686da88ef351423b85871b2e1e3423f834b1b46133c2788715000e001458b8cbd0e69368e31883e708f1365e318878d08fe372c45cc809127922ce45988650462220a459c8b311711f666d28da317b2197c3cf898f0c06365a23bcd4508ee1f626e2c1e513ad1f663c6847f1b8a1f646e484f108f137163c68dc49b9713dc23c8dc987da0fbc0264dc587ce120223bcdc506da17ac23b8422814321b405088708fb3001c00287d906d137166a2878d1b8a11ea6e3c4f1000d37160a585eb09e2001c002836d11e9370e19086549b83188443c4dbf9156291c4574d458f1a35146dd848106da36ec0e781d31b7d36860358da09b7f109c0378d669b7b187443b4dbb87da0fbc0254d45839e) (ReplayFast.packedGroup 6 0x1ee272fc2451469397611a8a3496bf186c5af4c0d8afa30323b1c6210ec535de3158d7696bb18bc5ae4e5b80823592688c0411a210fd602083f48657113419547d980821f6272cc61d1c1d36b6171828e9b5301046d64d1b808236a2526c041149900c62e48030989f01046274a79808229e2326c64d1a352cee01c8b3a93ab01044ea46c180821b02537c04114dd395e17181ac822718c4089477580721dd26ffc4111bfd0c0e020830292bb188c4ae4c7184b631c272ac57912f505ce2188172956713cc5594a818bf62a02194c041065129ce0208a72960f01045834ca18082328256ec04115b929de0208a769c8b17cc21146f387be1bca6f0c0411bc12db62778b6c8ab717bc2ad4ae1838a2b825b5c04116d523b612f88ec990b13a46424aeb87622baa62dc1e518b533c60208cf093a301044e840018c560002632c04118c92ac60208ab0951701045454a138082284a303c0410c0d181602086048c070104301460180821802460c04111811dbe186876e9c5f13847224cd58c5238ba1c7c38f19a9240e31889028f7b18a43de48b383e622ca6e2c2571b89274e27489d294b718ac52d4e53871e0e02014c1c5005106e613b81b89ca3016c02e83189c9f054c2894e4d8032005c1144e4b874a16da724c27d155537e60bd8df89abb116c6ae476f9c8608ec40c46eb8dd61dba723c0fd0d0139161f38b4a9c8708c411a881e944f289c0844e4180d6045404e4e3f96de38f60e285b69c77166c4284e3990a220bc5c088489c6f18a425887b313b6070c3284e3587c2129c22684129c67377c3e84ab9957218e239ac0050e69308e22d8c229c631e445f44e2f8b5e12c43274e2d8466214a556c479155a120a178c2ef05e21dda715c17b1b3903f602880fc9c5305dc6fc4e27806a05fa5bbc3c7069201325b6c68d16ed2ad63168ab4808f01045b68303008d389640886389c47077c1994e218746120a70fc2f114c91cd60038734997b32f43bd4dd38e1a374a70ec2770675386e05880169beb12b41f086291be9386663a84169c2f10d4219888a9c2b213c21a88189c13211c126881c9bfb066c43647538d261d4a6fac4391926105c32982b51bfd37ae217897a9b77228c21a882a8de7111c5bc86f306ae36ea379cb79076a1bcc6ca44078c42101a6f0c237042937762d58ddb893a2d5208ec2471031046e08d811d041134160038d04805f26640174dc980be016c28c45ad893a16b45aa4dc7856205dc0f382069b8709dc0b5833c9b730aac05884249b4701f40624515825e14526ccc2f505e61dda6c9ca6b108d34c64ed86549a1330843fd842f1005336e30d84d709b22344350849f053e18f2543c2a1150d2d7e5478b5e99ab0ee41c04cbd9332377265dcc73044d301e66d8db91bf12f6e1288253102d2f460be87b30ca92f3e2eb883303ae21aa5dcc75f0f412c5e057801694cf092c12a8818938b20cc11f885893771d6c2cb49b783ce0a524a7cdeb115d24465c289f0920707bc6984815938a1972237c1e708dd0cc629a83310a6d1e3e136878e8eef001458b446f81f611bc481455b9b12156a3a7c1ef13751c561c4804c8ddf00e440a455b86da10aa237c4830746371a1b6c543002d044e1f6800701f2120a070c36d0b06044c1d6836907da03846cc446d91060a74429428186720cd40b5828088170ab4147436d87c20384089840b08450aae00b842881c3161c0704287855a0a4a0e3ce0510f1060e348894e81c313cc089836d0f6603842ad84a909660a1c004846d099e0eb41a5857706b2162c23788af0dde0aac3dc81db08fe071c62b8183013a1dfa237c4cf19aa010423784718ef61de44cc8941154a36fa237c4cf0c022ac45c98cbd113d0db60708113099e12141a5857709e636941ac8db10e2a34243a78041154d0a1e1ab80e182260384143847106da11bc2368777052d1d8622a8c608ab713c427a80068aab0f242e541138b0e044a19fc86109322172190c5bf135106b60f38bb882271d841f68d990ec20cfc1f68009035a044c314848118f6370a089c1ad099e1d84070834b0aee044c30c85ed0c5a0d6468484e106ae335427884f5000e162c19080411c121c52190c4cf19aa15541908c068aab37247004321855637d46f08ddb047e2ac441d41af847e2172089c4f30ec20cfc1f68481035a00245ed811318f6133c070834b0aee0d640d7869906da0dac1ab853f19aa162c6d88d9306420104377432185560c842a6c42f10e10c862a682aa835f00245ed8113006a0c841a181af1b461a5c19c89b71a4e15d20d7c4e10d2e06ba0d6c76106aa1d84318833f07da120407a81ad00760adc32a42ab914e166c2aa41ad89e61d8419f863107da120407a8c7b06ae06b41aa857706960d64318834301c200ec2c58d930eea0aaa0d6cbd101ea0d64278800701c206b41aa803a835b18c40d68dfd0ab60a3a155c63107da060c53682aa8aab229c271ccbb0a9106b60ef855509c6001c6fe81ad179e0cd22aac69714cd0aae23f84cf1c2a214c456888f10ca167455285bf122226a44418499055637f42aa88a09c2b11fc2678aa91b5137ae43282d511052f461aa82ac917b22f43c6c23d047e20d23b0c5870b060f9c143863101c21e340f880fb1bd61d82560caa50b7e2f423b0c34b1916133c3b0478d8b060f9c14386310696)) (q (ReplayFast.packedGroup 6 0x385c410842f10490d1605a8504802f13cc79983e7002e35841f384f31e2a18b479980170c6e0d143fc8ba7081e1b6c2a08ab312aa2ff40a0847d0b061bbc74b857106e63c6c2b346db881e13cc36d8f3307ce005c31b83451e2a18b46248dbd174e16f439c8ab312aa3acc1bd813b016a0504406847d070e12142668ee7024a048c3bd86051e3208bc604820f0666368e0cc8a58917321cc43b870d160d18de0a3893c868b2e9c1a287d312790d16279862d081e0f9c79a88b91e662e9c279862d0cfa1a1c2de840f0db60f9c00b8129156625545fe8387014a02d40a0834519723bc43d98e9f0f061b5c438886b103a21cc0ad85791b4618da45cc40f1e55005e0028016881f0f9c79984f3081e3cfc726811389e63ccc1f3840f1e7e18b462488b901f2044c23e4f3f85f6005a726c4f31e6622e407c862d0cfa0f9c3254d8785fe361c0028e4c95e301045784eff8d0e3bfa70fc17b04e2081a397c67d121e0b9c70f45a398321cbc2d14f3d83162fda79dc23d10b118de641863699af279466b883e8c9711f432582929d6b13cc75a4f3980122afa2a6c54d10d93cde4b78d688db710b436d4f3387ce3ccc02984f30c5a238c2e481cf1e5e3cd6406893c9e6713cc3168ed49e6308f444048bb847a22ea56fc3bf15bd3cbe2a285749df3091c77c89fe9e5b263c3004f2b9e2a21b2794c57910e53c9e19488729e4b0ca44464f23913e331c41d4e3f8ca638fc3274f218ef2239c10a88589217062c4854f1f8b4e210258fc029163d3c7645988b510a528e66f88a3910313c6e0ce818e9d3f160c2a08e9e9dcf36c44b6875b0c723b9a78cc6010c0a37c4783432784ee0c9a78bc485192525462bb89510c053c562798b469e2715043214f1183aa2bba683c2f90265242668389091ca53c3e30e8b069e1b34c44ed8b1e9e1715e4784c90111813c1e2bc88509e0b00841b94f038a8a012a780cbed10a93bfe3168d249dfb25bc72c4efb92ee00ec32a81c10ac13be63c88ef7931e181277ac27115d1000600086528d8318743604ef38a823aa44d5855f1ce63a82778ccb90c093bbe2bc88a89ddb15140244eeb908229a44424ee9865222a2773cc4511513b964b786009dc7331c42046378b3618dc30048d38a8a234c0034c4f8b3a313a770c29d14992ab60c48bf6901b2ab41c587fd006e203276fc15906293a9e0f38ea69dbb171c7234a29853a28a276dc231053a146c72c4a299452004a761c57b13f53b061ec836e9d0f11444c54d158f222ffc68a88469a8f11546a34e2f88a23a1a27bc62d09ee243a6bac58d125d34be0f485f499171a3c30747bf9d523aaa27cc7bf0fa10e163188ec7070a13e417d8e671a5e35d434180f905f613e40288631052e079c7618292870b3b1c279838496af09d43e643859c5e0e142c38c8a870b18c47638ed507de03ec65780050906171c1c28b571d813b5617c88e2991738bc7638ed50bde15142a08015009a322c4f1837307520f6276aceab0b8e15b2763c6311d6a3b1c2a28ed501f2052c5e34ed98a8217bc2228e83084e185406a80209dab161c76a46ed8f661bb276bc309052d3b5676385451d6a13c476a802b1d7a15ca76aced71daa2e3276bc5551dab2b840254bc7978e0122568c61b15a2196a769c387050d3b4644282d510cd3b3e7558ecd879215b2763c5871d8d3b2e31e85a71b6d3b1e7638eae9d93148c294860e9d8f13c475a4e859d0a22a25c0c843170222aa762c5bf1155103e31880fb081e32ba761c6ed068a1ade01b86b6947b21fc4308a3d109d3b0626681251205388613d87cc881f38842074c31910e30c44214ebf87da0fbc75d4ebd83a6172a5dcc5bf0c42166c2cb8bb9167d3aee00c85709d731a444ba4eb78d22019200bc007002d3ad61f38c7e9d67151400b4eb18cd222aa757c5710ada07442e54c3b8b1206242b847d598761f52756c5bf1149322e3188caf08f2322c00a83bf06e53aae2b8876b0ad93aa61e3856c8517120c07d828b1d4a17d2753c2b105293a962a1804c9d47390414a4be98c36197c4e18be8955f186c5574ac18b3a2b02750ce9f0abe0e9401d48158c36205274fc5630386157a74ec23103f93a6e720820c9d33201c4774e97876216e200bc01708553a5613c8b98822718c4028804f01f2012408983a3050d14b6348852c9d2702f44044e91817e109a747c43102b6145c2e983169d1b0ddc1ba83a707b13a2e2228e8984ce2eca3fec4830ffa11f2743c5930c1d3a16442866910813a0e1ba83430f8d1f960f582f30fc93a062cd8b8094771e7c3a88a3a9cff08c411c882e9cfb192c14a4e7b82f2158254eca9d0cb939e6173868b0a5b14b40324d7982f635e2733c6311ccd39de5c08e759a921d92739c037006a16e2738c2091cdf39044db4e6d8b3a285a735c1e715a62f94104817d012600ea2dac0590b6906c637f81b09cd30a744fe4e6789f20bec33e4cd5846206c24a9c95319aa30e20abc1570a25363664181591b19397e5ff8e5e9ccb1174354c5930d51398e22b87c89cc3081c0be878e972f09e45cb4c5b95322862606c3ab07b106e60ef817903711d8e1218c0c8c9b166c3b1432b8d1e0caa018c2fd0061086e0a5821a8a5b19342964ae18c621d3a4aec04112b90b7613882dc956718b455949e780522b82159c2b318b51eae34987ab13ce) (q (ReplayFast.packedGroup 6 0x79c15a8275077608241c280930112198a61ec04d0096012400a466383ce0ad43158c3c8bc3198c2f08660987b30f40994f3380423cae21d8587168e3c866078e8c8fab09743e74777856a18ac328865312ee04644db428b89d20a2a39ac2c50ca1001e2cd888c800b1ddc39a8007000a15042c187d49ba315f450545a5894216945aa4cb580fe32d2532c685006629943284d058ef62e860208a2095e30f745784a278a82280a3bbc047002a0ca43bb49d3940e1812490c62116212026302877912821cde0208b2a8e13134c52e43ff95722e844fd42ab85aa08c451340e783261b8c4cc899d07fd011e005801590121c24491400b924210b40038005002a20243848777008237442f982ab07be0f9c267800b100210bc2198d050e6e274c2df86230cb62cbc3cf822f131e039c114816b008d33b667684b7038a00ca78dc4b7082d37462168dd0924315dc21688090e12248278cc44b096e317a583c42f160d3c562c38a709dff10641d68b629ddb1514773cddf12553b7621f84289d6b113c62e428d852617b41464e838f8e3a0c1a08b330ae21e1c0e889c89d6708f45d54ea5912612644584e9d83ca2ba274bc1491d5539f67668eab0292109a733c4d30fd139366aa83329ab707946ad80709c9309cc5cc4c81954232041e18eae9b6b15046148a85950a15c229ec3ad041a36d420884c4823f14d429e811f02d92e5e34a8457172d25c64b886029c630f8c1af841b005215926e3c26b1b8d388e3ff80171025387630f8869002e217a692c62f1a492c965928e309c2f00d42644b8d9dda3c0c0268b8c89f31f4403484f8867f0cfc4334dff852a0a3c0a18c469bcf379c43c4bdd97ba22c26f8c8970b42226a6f4c85f05aa21f26f0c885091e21ea030c0610191359e1d6803a87f3061c1fc40018c5612dc000439395a60d845bc41058c362d5431e8393020a0a8a4f8c63113e1356e0a48422817310ec71786830d1e164c30a8e4904ce02e2647cde70cb92d966f4803a81732d944958b4700d202e464784ff181e0f240d28d50927b24f444e4d3382fa00ea5efc36508a22f7c20e49398af624e2662cbff13fa224a0abc48d02ad32be2168c4987be104a5e0cbc1111d2ff6402889b1146121c4484ba78c56194432782b70f81289e14e8a268e9318ac3a44b8b9d520e2a589c35906e5247e01d897717150dde2f885f3069106a604481a88033111c1bb8b13003e09dc1bb80e50112247c00c8a5896270fa421343a7876213121bbc44704ee007c2c58b93074e2024589837706ea025c6ef83c306b23a0c2b643a78b1609dc00f8447028e057c600809306ee0dd41d382bd1c4600ea5c9c18903ba06da1e9c3d306e52d766628363161d2c4e13b801f18020ddc1ba8165074e087e15e821f0075230e2f488c295c315045894abf8c9e0eac29f4ab587860f2429e4ab387ba2272532c4bb13b528ee0588d668ad315a449ecec710f115a613988571126099c434827d105a01fc13c8887045e22742b488a5191622c453f829d091e3a722b4c89307ba215c2b4882c9277079c1048be50132240e0e1803a8d4f2f244e18d5a82130a7416a86a70211234e14e830d03e624ec6ad801710dd20363148dfe8ff3134c438432f8a8217d2181c2d5065e0c0a390c7210a82160c39cc0170e711d3e2de8ca88e57090430247218e42005c45788a708fe133c406857719ae13d427887771d5608147818ebd15c221d2390c4cf002e11fc39088b111523bbc406472189c21fe4267801708fe1c842bb8cd70af222ac431889f111a2a94217879f131e18141208827003e13c42238e8c8e43133c00b847f0e421cac44f888d0e9e2a92406ca3b15491c8600b872111551ff677b879e8ff312b41f084391926323c1ab88f48feb166c53c474f92862ac239cc4f11d5d1cae00b847f099e166c5c180170e432e4c19447158c422a7a377c621165d1bb62df8b2e89c7166c27146db847620a2368c1bf038a0ce2325c17d0ac118b62c28d0e89ef1e4c58d857714d2162c41f44f396da2992272c2f70cf9133641a8255103d11be2d58d32881f01043b9428b97f2074c33c401787ce005c27287868227057c70e40179d6a005c0898874842b01fc0fe411389e6044c69485c7081d044e10a83e709e618b45ae811300a20f1c1454215802e228479984f304290a2e24180fb157d085649e828b0eee029477f888310ca3c5444783e70c5a340431b82d11052015c11d847d090a1ecc753885302e61b4c368894911ce28642f1821485170f9c31682fb01f2192c73340fd81f21ff200bcf33002e0a2c07e86db156503f6279828b01fa005c55a8f330ce50e266f0886681fb005c14584f30c5a2ad433c80fd07ce108c216893d014a2e9c18f832305a213dc028844700ae2a8c038847d090a08240208f190ef63c844b68df115fe2152145c6ed1e2a13dc00b83e709e618b414582e7174e1d3c1e38ea508f2120c07a84cd075a2dda145c4f30dda13dc00b862d18920f9c279862d05160e2423746ed8c5a3c541f384f709e61fd400b80511e66340446982e708df13cc78a862d009a32bc377846f0dda240a36dc72b0e2903f655a80fd174d13de00b8f330c5a34042e3893d09ee1cac111872089ef13cc00b893d09ee1a1c31680511dba18dc05f805700e239f4657463787ce159e22384228a0b) (ReplayFast.packedGroup 6 0x2ec0f4816d099e01a44538829111e22644328431114206ac19083691c660afc1414321915e22b42d3848f06410da632b8e330d260a0a0d5c9e30a3a0dc2034c19d0b1610b421380bb181215dc004802900de07a4301877b0ef225b44a081ab084e02ec604847f0042108c0a4800900d207a40b684cf1c6608341418181007206ec1b4837107820f64294852b0a3a0ce432b82d114fe197c455831b9b6229e20d5c47f0846109c0a4816d099e0a6418d86191c660a0c15f81aa8637133c14c847f1c660a0c18d88db057e37040d5caa517d622c20cec42d0846109c0a4800900d201bc05d81e902da133c76787c70bd200844b381ab033a08246a88299079234e475e847f09fe0a5c43a84f9057a276c6f38db11196192227cc8751b820a641eb88f3069613e44eb8db11baa1e7c3ce875112da2fac6cf44f9997213e24b3c009085a108c213814902da1f1c0108ecf0bd201a403780bb03d2133c69f820d1be608bc0d282991aa216f41e48d391d7a11fc27f82971bce13e44ed8db10c92232c4568d1915a1232e219886c8c9320b45f4882a89f311fc1eb88f30696365a014c42d084e108c0a4802902db15042c18ece805310b401481c3187a162c2db83af07560dba014c8cb085a109c03481e90012108c0a484f90b162dfc2d98ecf0f8e05b42f48789041a0694324802913b6354455f83c91a7213fa27cc0bb03d20a0c27c48cb801210b421384230292259c01089b90b0630f446583af1769232e03481e9119526e676785410f8d259e0f4826b008616cc466c58512cd154e6ad85528c8315e444b456f8c7222c20d9c4d3111506a6172828e833f15b40cf857483470b9400240438032010a09ec03b098a077c6e1409d8be215140d489d680870afc1358043013a07a44eb8207011a01a40e1803b14960ec451889b900ca17a42c581a3027a300c19a413d827a0c2c75541a3867a0cdc0cc81a30add027602182bf04d6027450787b713720ec45bf821e813b010c0d9809d1ada19042c28b7e8c830afc13589b90bd217b43db8ae91e81010e2c580428aa717cc21343ed87da0122081c85f090e2182021c687036635e408185f103ca010c75780511d9a1e9a081c2bf04d6190432386930d0e154c0d9859913ae081c2fa832f00f239040e18545136e392c6ef8de5149610ac2678dd50f3e1d44396898f020622844148bc11132223c21888cc820723744bf81029bab11fc4398aa5115e20b4434824114f135e613585ef0be60fac5748f4113ad2d965ea8103820618124b3c54115d1010e2f881e90085154e2c48966836706cc23883af074a0ec45b285530091259e34889669a930ca444b4b6581220f9420d404b98e61ec2024c0490095154e2a283e3069111c61358c0b057a2d920d9c58b03d217c475d85f304d60d5c58784710b6e070c0d94471874a154a0d9c5b703be06cc0c483490ada3aa42e580170719013623f84708097013402580048aa707a42f985f10692154a68cc88f091e22623ddc7bb15fd339e245887099131a4c3dc833695a322b456888ae926f1a2c49b4c5f912e15ec41c4b738d1a2dca546c4fb09fa081400247f18bd61fc22d0c25b185d059e2f5816710d618ac318888510fa16742d08aff179a2a342428de110fe22042258ce714e51686435863110fa18bc44385eb00821e2c4a08aa5099e134c2d04a8d910a167457f8bcd090a378443f8a218896317a4feca210f3924ee2de8a9c82cf059c318886a916b025c3c6c44f1e35059e0b3893b110916863c3887e82cf17a445a885b0f1a32e42978881151a1e34117863510fa186402085a11a921dec300842d02ce21ec6f088f787ba23da0b3c5ed02ce27f456d4a8d90b61e3445a8cb90bda17a42bb8ef50af222024fec0970bd6318420c83ad12e70494264493b8c5621aa485c2fd05fe242c002452f8b2205ec77a817193be07a41ac8eba827f007c61b80b7151a04fc0b8441d896e194a1bcc62b174e25dc25e82b90ca508062c687cb06ca35d45e583790a5e31f420e85ef04011e6e344860e8e930eb44b9473f8fc61f9c5c8880a8e2f110464541f993fa07e442d4557875e104a069c55701a5183602983088aaf3cd415a81e71af2008438b879b0aae3cfc34783eb19121c14079806b12ee08242fc8a5b0c1618342ac84c507520de2382c1e70e910c16315829481a7079c79a82b50c560c14751879b1e7e1a3c0f382b50c56034c01c8035098a3c32182c73f0aae0fac3cd8f3f0d061a4434781e7056a18ac048843b01720c143828309052a014c0378d188e2f155c79f81e7056a0f940488717041205f430687c5082d1e6e79f86831d8d1cfe2ab81e7056a18ac3cd806b0eea034a2abcf3503ce0ad439f8a5b1276155c6ea82091e832dfc04e4dd58aae24ec39f8a5b03ce0ad41398c3d16fe375261ec1c30301155e2ab82b503ce24ec79a862b1d45155e0f3873f14b618ac2fc8557187a0fa42fa493b9e7e3d0439f8a5b056a18ac7a1893b075e2f127a1c1e7052a18341ef8413082e0ebc2634f418e7e296c79f86830d22079c15a862b007200d449d8133052a198c12e80f907c20c247818c888e7f3cfc34181e7056a18ac763873e9e7f3d0479f80171d8d3d0615a862b0ca2194c1d8877703ce3d0401d89b700d62cea7a0c0350246034a79fc2b50c56194c0f3873e9e6b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e1435687811636075c5a983170796053429b4d9f89d21a7a6bcc4871c9d28860ce8a209193007c4644b8b913a21a44498887091e2e2a6b1c0e9105a22c4449848f1ac6221c31c829d198a1e426b1c26316c134de76888b08c97192c4224afd909a226c42f8afd10f92f5e5eb84229a5f228c442815b1055072e19e81cb066d349e75288a49a171ac4024408d811a08224e6c43f139906660cc82bb044a1ec46934199844a0cd40e482070332355261dc2bf008619425eec17d123d072e0e58d54971b01045034aab84f62aaa544c09715111416245850497170a740b04b8583ce0e4e1c98ada96df161c4788387016302c46b144ef89de251a5a4c5871896342c2b6493b8b0e24ec2b64b3d817e112445f4af782963aaa4f1c58712eb3b644afc0bf070d248e05c87bc898f0f845c28413082e07c41b084c691ab025c69b480d88a22d22035c06b00911ef621d892f0c2a09e434d47a78be22bdc5c646b38d66206c422824510b5192e42482d510ad11de443885717ba235207ec63101f90fbe22a86a887db39940e343879af215b20e3ce95038e0fbc1c3838b89c21e1a1c3c06f002e0b2634d8c4a838f005c0248b8d0b122ccc61d857103161e9a037cc2900dd01ce0108c2280df071c03784a900e60b24258858907ce28d463f844513c613c476041c797161a4462541838b02192a037c06f00e73994164858707ce31fc76c873880df01bc7248629038e01bc1f78d2f0592161c76c406f98961a3c0e383ef0c52060c240847900e601bc2fa82c909e2161c78a8ed9124611140d28e8c8307060c00b8ec7038e0fbc0048629070e0e2c1e2847712bd0e1e1d28b6f0ca9060e31481830d2225d432980210f720eac55041c7802e3b1c3148387171a071c3de818316fe2cf41f685f4838f071c1c38581171a18a475f8c7b1d9e11e20e3c3870c52071c5bf8655022e0fb424041c7802e3b1c5c68387101a071a5c6c545009120362c480171d8e2cf43148d9e870f005c5c6838710192e365c685810b12060c5c54b8d8c52005c1d2880d0b1216042db81c50ca61a445c5c0171d8e071a406c80d16662e345c5480d878e172c0278f030f7d0b26256880d1789080e09081c104060b22406cf35095a20345b14f358c5212b41f0843b082607c407d835700913af675e80171d8e37024a2c57b12893bd631088569d7b323475d8ea91d2318747484b9f984a1f142d88b9e9d771884312889c93ff1a3c1bc4109848617ec084493991ae24e43c84289900a0a244ff4e918c4a226a721c59b113d26e64dc8892946b0fa40048b99088a099c211842702923a423b7ca35109d1ace3b78e4310910076359801c984b18ac61245538aa61a0c4d44ea98c561a0c33047a79d2e172c02887a69853150461480bf1af13a8e437886d103a345c4234e9793ea1552195c44d0656184a719c4bb0f71253603f894c836706cc44447a990b21ea443683dd10dd37ce42683dd10951ea642385fb0f5221fc43d887d15332a6468b47a98bf621c43d4886e80ef01dc0244de58cf6052c58e4ab39566224a6eac2950615367e75f85f48e931d243274d79888a161c63f83c907d5342e335861508521f4c69c80b504fd28ce317868b1465198e0f382b50c5617e414a806b022a198a5bbc049000a32a41ac8b76902f0aa44194387870e0122059c82f049a205c60b8c15045e35e46cf8832815f07ac1998dd5006a0a3414786310166342c05780fe9bab07ac69382249b3f07ac6174d7985c220ca6b6c16b08b214fa542ca850ad932b636c8cac9ab702fc55e4ccd857e31de3498656874f194c1d386508f8f0b1c3e34c6984f62eea621c941168130f60498c6895ab3c8474684230852014456a4c23888a16345508ca907863a320f4c1e90091300e61182c5058e25dc6014c238c4e1a145f44beb81262faa601c7c100652fae12d82088a7b14f432a4be98ca2194c2d887c0811b0234024464b8b62192a277c1b10f3d13b627684ee97b3189c3d54bc39a66081a5e0cb1307b20f0c6144bb5866e0cf40e581e09617163448f44ef89de00120f7c1ef009103262ac841a810b02140644ae98d1e308a568c0bf065d2abe666863894a31974557879d091e25b452888968c1b01443064a4b8f22263c3014a0f882e0eb420c419383ae15ec0c9430780a2014c18349b9890e22724d4c9a90172224a4d4c59307e2259e5cc84450ad1258e069887891b3236446348eb8d06154a46dce4910990c26139869b1785050e14a828f02860c22465ca0d0b322c2c47547c796fe1942330c9ad0cc21c3e17d82f9000919864d6867d1886192627e80048aa7164c4b1453587ba1c3a282c4d31351023e047804888cf119c330813105b513e60f384f780ae0a520b7c54113be15841d78be28237046c0b7413b8276049a25cc545080f108c27383eb884e3a5c2114091812201221f2c029085a0da60ce86708643026425c84168357154c197419d87ca0f8c0244029805202fe1f483eb009102ee3e085350c9e0eac2db402980d210b42138423099e05240b684e109ce13a401480051ac602fc2a98ecf18ee15dc2de8ebd1c0208bc12b80bb114e223c45788991106166c27b8875148604cc45640bb8c061de44a080bb0866101c44940bb905a208c3118b2e80d314145ec4029833a162c010842d0846109c0a480090052) (ReplayFast.packedGroup 6 0x1a9c5968b4e836308040aa83ff10ee0e5442381b110d6000c43888d319be1aca1ffc0b9072b20cc43983950eae331a1cac155108e06c440e820110d6091437c839510ee36cc0fb43958362161c2288c8b0fad080664682010b020e541dbc27912d10e5610081b104df00842c0845106ca0dd2119c44d12d50806100827908762eca100c873106615ec43b85a71b7a000c59441b1967a0fbc4198155108e000c42c82331c420804710886b18fa1a3c3418871036221e2100c8771b7a2faa0d8c85907de20cc0aa8847046601bc4378c1309a62a7a0aacb5702aa06c422687cf04de21ac139883316be1a3c43c89311c0621ca0aac1b1089a1f3c1378273045e1f5443b8201106621ac0eb8505103a216400187f310e620442bd8e250f261e5c58d86ad179e2d4c0aa83b707fe23bc00183951d850ffe169814f062d06c63e78bcb1e5506ae2a2809080071c3443681b1089a06ac00185871379000e386886d036211340d58e891066000c4358505108e0ffc43b893910e619361ef85f687ff211c1ff870d10da06c422681ab1d12000c5af868f10f224c470243ff8e1a21b40d881ab000621ac28283ef1aba2ba4419858110ee24e443941ab83621c3443684850fe621644a2868f0d121a5443b887910d606ac4238d8f055506ae0d889450d121a3c386886d089a12141ef8c610c9a16040d58ef307fe18ca326c70d10da06c4226898b10b2251434a886b10661a2443c85fb1bce19344394945801e06c6438894510f2279c0d8849d091231aa4f3c49f091a31aa4a2c8710e1a21b4242801710de122c43b86270d06193c4f3865283631c3443681b110d6251443b8c8d8d2231f62288a82928b32340d8886b10e21c34436848b10de0f84419870d10da121422887cf18fa105c209822f04de21cc4088079069625144234c8d8e1a323443641b18cb221c4386886d0b0e06c43eb892310651f5e0c88f3283631c3443687cf045e0c3432c83ef04d220cc42c8de703ae17ec0d88ced079a170c3eb87a1163617742ed857b0b3231b44394ced8fe623ba0d8ca4103621c4a646c6590b12248a386c3f1191a14042438b4b0e193236438858708ae322c43b848f186e21ba635cb4b10ed31764238bff1cd130de1f384e108452fae6d9879897af11341004bc78a8602425afc6890c4e0caa5a5c06f10dd2c7622a8614921f1dcc3bd88c089e705ac130833a808f189c02386850515011e02386270d0a13b448784f2808f2d2c43a8b1d0d0a189c02384b7194a38fa023cb4b10ea21ac58e8847048e011c3bd801710de21b4364c3dd00821b2258ec68509d22c742de843f002e21bc3138c031c8a02ec4398ced0e6a0b1459d85790b3621b40e18653040e01e41ee8485045e29bc68884330796372c40e4b4b8d0a003a578c18b1afe08b21dec3bd16b527260f4820c808f011c3024187817e26245bb818713912a76222898b0042312c5508587137a0dd456a8e830a520f7c5a5499b95e221d2023c54d008e1c9e05f8786808f21b4219881d008e1bb605f88f0808f153427084e910f2304c4368433103a17140b6887309ce011c26780b710b21bb42de8579165e0c0c11b89c510d6006442346ed816e081441989c50afa1bb22e2c4eb016a3b7203ec07d14dd169654785a50d6a2d7c2e288e48a27091c460896f11ad04be26c812f0a25054626c81508e37360450946c98ee6141664680171b81138e1328447027d11ee2bc886288cf15146ef43ff886e266c27084a708f6375a1e8c43914c10dfe2f585e9087e101a1bec17d06c61e3a098cf1b096e03cc04540a3826221d41bf8439014604c443a862b115a167431788af0b7e17ac2f4861906fa229c6968c5700420ffc2428413082e0d5c25c437d8bd619c2051c13110ea18bc457862b0bd636bc21c837d06fe19c445680a3114d0dfe21c85eb0bd215dc530850486fb26bc09840a38b7e17ac27180a3134904c643a8631113218ac4568619111e346457f83dd0f222a742f388750c62226431788af0bd604c426784d30f0e2282098c8750c62226431788af0b7e18ac456859d0c32346457f87930ebe165c1bf837d08fe17ec2a3878b12821b2458d87910e5a223c1ee880b0bd6338c2f0813108ce2d6436286a3107e1c6c39381d706a2176c62b840107a214040344b77888630da54ec8750c6218ac4568d1915fe1e443a8859d114e152c282c62f0c5622b42ce88af0b7e18c444c85eb0bd215dc66b8eaf1a5a3b3443287870a0a2282528c6830c4e19ea030c061080524ee30d8a508d4f2eb435348f58bf624ea359c6b31a2922e631a8dd2855717ec15546b18a9a22e2181c041060516862fd8a9c8a4f0844293455b87d22f5a27ec3e91e7103de07b8bc6897302fc47a442183ca2faa1dfc3e9097107b60f285a081e70f8c62e404981e6012207bc0f70091021e04380488117022c02440898112012207dc0fb009101b6036804880eb01d4024409f83da0122004c009013d03fe00480fe86db27d40f280bf0ab613a427e84fb00562ddc11386b100421084024836d06b20dc41df83488ab7156c69f81e5044e02f463580049a7f0bfc0154b7783ca05ec0c38d3f1b0e089a2adc0bf00a2014c2ad8d8916ed3a3641c848f106d393e247886c93eb079405f85a1016e262417e89f5085528a62238428847708ec03f8a28829b)) (q (ReplayFast.packedGroup 6 0x11cc338889301c235d42c687c30d350386239889308aa19c445888a51d7a22ac2d989f31646227424283e10ec2104c23b80e104f61852338c8930b0e0cac35589231086067444384510ce23ac2355c691125d11ce2398587127a2c74337c32b07e22acc45289b90cde22ac2a089a900e611743e68ca91846035475783c9085119be45289a91086258c42b8cc70cd21d5444386ab0cde28644164b1d914a35a4458493d88e622946b4893c88e711cc14488b093ff27fc43c44738b3a3af423986389217242c1338d7f170d25a648587b0927b005c03788b0900b16745df47c384f62c72195c58706563c54131827b040115a64b4856d17323b62195c58714e202fc19585bd0ad22a3463f45698f860cac1ca8587004211147908c7e865720142c385bd05920cac497856d12562d1c233851f1a390cae2c385bf100a0b2422085bd0ad20caa402c7c30b7e161c2de87170aa615b47998ed88f8716f43e147b38d06183a309ca8d168d0cae76c856c81af000c000c44d0d1e184c25b862b00021074195841501ae30e2175c2eb02351d2e069800288eb18bc6e74473891e24f21d2c5811b69053621d84410fae201206ec01701ba2c2c42b40dd802e0fc418685fd053221e422f898503ce037425487b309621a7439a8b3b1c6e2f8c14a84731c82033c47840dd802e0c342fe829908be2614329869d0e96151c14c845f130a195400b830d0bfa194c34e83f10b3615e443c83a51c96070c585885717ca17e40f389b7026608bc72080dd08ea0b444608271029a210a585c59b048e29e2577c6210b7e31124f6c5f30825256e2c589ec8a7b0afc0e5c1cb040d082e105817d12b61064104835f03d1082e105853d041d241631185c309b62cba3e1c5870ada17bc5b7470183de3c4a29ec5f11c6207a2162c7c5058a13043e2897702fa14f410685f103d219361af85648a7b1f140be84c112ee104432640c98c562e7c0f380c90f8a12b4323817d0a7a0834326cbc70ac903260f3862b173e067452d89770b5e1a7404c83a10192352a246c0390b5e2412169c5410b062a1211dc8f1088e02d40b6842282af2114424882f0e022d2c423884910322cb44298b0b02ae2154417864d091a1e0458d877b12da18bc76a882f05a6241c002818f04750b4e2de82d28477171c2ba85ef0a8221444f98b23109e123c11d884a891b133c274884f091629da169c1d70afe2bba0abc6351616117c5968853103221144248e7f105e1fac0eb857f169e245c4278e1502b626346c182d30f021e0c3c28b1b0e8e1ab43e18b5f021612340ab84cf168e212c6f98a6e96bf1aec641839d16a5245e313868519d626b41458916969f21244178701108a2d2e60288568e032cb442987010f0a19344174b0b965a214c417884d002e215c585884d002e24d2596c27f1e292c2e32c864b161623943cf898f0c9b20644248a8b109627444288ef10c9a3852585c6591de92ba6024829495b7150c67a4abb9162221c455893910852a7e16a8b4095070a64147800293ef39e400149e783a6373233bc62f14be19e417c84ec8577189c6af8de50ced035e06b8abe83c3058c19b833b057607824dec82300fe22220f8c63103e1235613888d48d7b0b5c35e413f888e02fc09f472989d61ca24cdc25b15b525ae0708e348c9313ec324494d892a2fca4a2c48512e124de2738b46926333d41118f2e91eb02fc21548d389ea13c400247f380fe01823ebc38500051f5605f8426816302fc2138423016a02c476747a9816e1bb23cbc2e905d60012386c1e519751ace63981ec8d4f0bb40f6468989da19fa224c7910f16263c4a086050cbe226426988a087ff0aa4159825705c225f414681419bda050407f423b886e108a0d8c2370269060e43680031335058626e82d70cbd05565c6860481d3353c30140038b0e08ec437818302aa06c443b80031b7a03a440886390f222ffc0b08859167a20742c3886d08ae003c34a89bd10d639a4423423b82aa06c443b80031b7a03a440886390f22058442c8b3d103a161c43680170476115c0078695137a3174435423b8362058411d885883630a240d88b4a85131a3c00741b18b0e060e4388a7102aa21b40b08859167a207422f822f04ba211c4a68ea281d3058442c815510da000c2a080e9103a06c462586830d1e1a4443c8871030621ac423828910de0f74733428980de06c60d8887905120e56344800e8513161c0b08859036221e449b886b002e21bc6de887701d220740aa886d10e210c422289bd108e01fc14441b182c2216432c81b10477111410ac58715762a0a0d8cdbd10ee058442c80e9103a161c0aa886d0006115c73189bd19a208bc4238db30429060e07485810306079412e8e9d1616008401b82c7178202320b0c587036205841088201888a312c34a8ad5004209e45d941c796c2308c13c80208363058443581b110ee071c2a0895e838f20740aa886d0006204411d8a9d108d06c65388161103a08440aa8717088a312c3418ad510f22f2c0108505038e1ea20b0c16113ee211a0b0c16110ee31a4435823102c221dc108815508923994307868310f2379c5b78ed907ce304c47a416183e6000c31a8dbd155621ac6d9816082ab05542a0858108a206745304155840221ac0aa884700060e542c483ff10ee36f40d8844d0f363a2443c88590bf6) (q (ReplayFast.packedGroup 6 0x1f9c3f987eb048e1fdc0b5895f0c021e0458d8cb70b7a16fc409868d05da23b4344495f832a1f9c2bc8b59100d1fce0ca81870fcd1bee04b86b902ee3502005c1950fce002c3fb8253047a091c3f187ef030e1faa005c1950fce002c3f7823704821fac375c0190fc5002e0ca87e700161bac3f1801f15291bae21681950fce093421987eb0ff6270c1f4c3df1329002e21685fd032a1f9c1f48729117e108c3f184e7049a002c3cb8d6b0fd51ba604f835713d91b960f58c108bbf079415f8d9a80cf079403345d980b2016c3fd83dd090e10c43f9424f853a39420cbc3570825065601f8025004600f402e805f032a3a640cb880b0afa166c46e89990eca177a0cbc025007a00fc01181951d32093c2bd805d00be065c37287670656166c2ec424f807e0094011803d032a3a6402e805f049e15dc195859b0df61762127c22f004a00f401f8023032a3a643088615049e10b440186eb0dc61ba44cc8747184215ec505880f00de1a0c3ff84d310251bae012803d007e008c0ca8e990af62aea127c24f0d2a1fda0cac5830a8206544af880a832b160c2a0857f00ba01642b685bd032a1bac65b4abb80ba01640ca4ab38b3a0d4a49fc05d00be24fa548c42f086a1fec37987e2849f08bc127861508b61f8a525c3570831281e796874493ff079462a49c383d211c24dcc8a5085e224a365c26b0d9526a60ef803a932700ec25a8992933f10cc03f8a6e92cf110c3f849638cf619e417784ec92a73b3457b477d84f21df249fc5a706a5132e01c8035099524f6525863892370d5c04d841887170f9c1c548af83de0a52076c00f01d91f2600788ae8f8716140dc466f879a134428842cd83ca366a076c8af114a22c416685790b4e03b444985b9885e2752076c8b1059a037445780ed1caa22bc45284350de620b2076c0dd059a16e43bc88e71162169c45788a510ae19bc076858f108519be45885a711c103b643c88af008210d44168277132221a46ec80ec8b7322bc2bc88a50c022ac421a8893105a1bcc4b288de859b22c42ce82cc8adf067421c8b7919261f84010866f00750b3645588a5059a15bc2dc8893116222bc5728ab1175615fc4218b0f16b237622dcc8ab059a16e43e1842d07be324c3f084c90f9231b23e1c8a5115e22c42dc889d179a1e444c788ab059a1814300857f18da3a7c69587c90076067412687c30fc11f261d88c928f87114c41645b991560b3463685b90956324a2dcc2cd1d3e16e22b7cd2711560b3478b43538c0224fc2ef42cd859a0d9469342cd9162037445782cd06960d944c7872d114a224c217840915622eac03c857f108615045ae8d2d1bb1037645788a5110e03743e187c9123622ac1a9893d06ca224c693856f0f221cb44c78401175618045be83db04a215dc434884311862cd46fd456f916218742b7493d916222bc49e877b12da2b8c2428c931a4d0d4e3e48887114a22c4457834b127a1dec4b6881315c6126424f849d193e0d4a49ec605048e0944695491b81ba1f0c3e488e1915e15e44ea47c9916222bc452842d086a10bc416889307be0da445587c906960d841ab88e103d20ed4785822f170a246a470c5791bf63c223e4c579110e2de442b8dfb11821dec770896d00f2004c24284148f8703742ce88b08ec3150c04447558cae2e6c3a5c09912ed1c4626a8d7881bb21e4452869d0c5622bc02080dd1156254c5cf87771d76224c5598dfb140e2eaa06ec62b110e151c2bc8b0b10ae079c15a87c70ca2194c1d8803b03862c7c5f2866302660a541178df505a2180c720878501ba09c43568c3081bb18ac14c80dd112612b432946ab81161062354c38116ae2a722c6ca7f070a369a1c0c0d7070101ce06b80730b1a1c5a1c3c58707be0e1a338c1e5152207a2337c3a906e1071e0e38bac8417025c10545f783920cca2eac35f012111de574803a88e7226c43e88390b4e1c42137c28f05ea0bcc00241c7870a29fa06ac58d0a820352070c5fb05aa39644e18b3e81af11742c685410f9203566408eaf01aa3b34514400f81ae1e443a8800f00de26a44218cc71156163438b80e0801f071c23980d70f222ffc75e826f001e215c45883df0882221c14e84771d12288c43444778bee2aea137c1c711621674239885701ae1e443a88ebd0fae227413784771156358c6c28b8a88ef110466386a9108509be458859d10ae1d44416826f1156331c4218b97110e0a74662426f90ae33047318d6304de1a5413f41c7838e210c2c98923038e210c452847310ae035c3c8872d11260fb444e8d171cca20b2137c59312cd071e239885701ae1e443a88cc7115609bc44988a51162071c443869b0ed2316441641c79b0a071a137cd7504de361434d447381ae1e443a88e49108611cc455857b0e96282c45844739c9228fc1c0c0210b1a150464040e18cde19c206bc47708e6224c070844d133e3a1c06b88b1110e0e04455859b0656210c5c0857b1ce911de06b88b101c2215c72c8887001f1a5400740d788e6224c06b80e0870303844ff80e111620e0442b8e591986221a1c0c47311262f5c070c473112619c4070838104df35d43e5869b04f209ba1c0c4730ce222c42ce88a51126204c19588ab13e62c8c44e8485093e12741f083ed108615ec2288413069615243a689990eb21d9447085d5004e0f34391838081c3) (ReplayFast.packedGroup 6 0x72c4eb8d9500f2217429b837310c114de1ee8487085e29ba06dc0db0397079c42c40db857e1d4c4308d950ece10bc42e405d81b608fc02e873f003214e43a7853710be218400b8d9510ba10bc13685fd0ece1a5c0e5476784da275c10380930f1e1d9a29bc73f1b2a036c11f885d07ba01744308487085e1cfc13680410a6e1dec4a489ef0806219c03c89d68e9f036c11f805d10c21cfc29c8d9510ba10bc136874f10ce081c0b2876c8f1f18a44bb8bd08edb1db4136809d17ba1d9a3b6c5830ecf0ca4431474f8a72036c11f873f1b2a017443085370ef625b46b4885c8a6f036c11f805d10c214dc42e4539803214e229bc57f1561132e22c8c3680bb0174393417d88b205ac1368207041205f4044878f017e150c1aa83d706920e8c29b405d81b608fc39f845906e6219c26588690c36010426786f310ba138442f83dd091e1d3c4318767057a0d8c02e476784da081c104817d0f1e02fc04483630a860d241bd859d155d1d3e247861b0b4e2a9a29cc2a91389132e39f845906e605ac00c826d002e1a342748a010a720f5c15e8d9509951cfe00c81e7138915a60f485f308a615a206dc01901b6079c41946eb8aee19c2352c651067b0cf40df8bb48bff07a42f98569812e292a265c4cb1769036e00c8569106e036c216842f107630dc00c80db085a15a441b842f107605ac35286eb10860dcc42085ff04da20e4746861f0e7e14dc1e583d7057a1d3c730883c8e9f210478f85bf15711cfe00c8817008200642b480db085a20dc217883b06e621040b586a50dd6210c41c8e8d099e1cfc2ff826d06660754560473f8c3e0b445a6865e8dd71a3427485388d4b036c00c8569106e10bc41d837302d609b43528843002e24a434684cb07ae0af45da46a58032036c2b48837085e20ec1b98841090a293c00c8569106e036c217883b06e6210440b84850bfe2504352801906e6210430d826d02d616fc47282d11e220cca355c4e709d600121b9c16b003209b4349853c81b7006406d83291079036e308826d040e08240be80890f1e0d642a1858313d60dbc06d83728c23006440b45d988ce1f422b4c0191c1620ca046c1e901190f0e2c5825f1a5a24cc46c43698a8232a42c185c71ac23aaa139c4e90f0d093e2c58447016108562c38e21042a08020cac62f0552079c6928dad0c91050e63181790f89017e2a186aa80bb160c2a0856d06de0f0c05f83ea80b707940c582591af615c4233820880b321b443b891d10dd00fe027805104de050a01ececb16a900963248422803b002c00e402391de002e01181950fce002c5cc880a8047008c0ca87e70016202c02e805b045e09cc13c82670fd61fdc3f782d50bf61bac18b4023832a1f9c005880b0b12204c71183951006008c40786831722298c30887e30fd608bc49785d88047008c3fb88130016202c1ca88031c46187c24580250016202c0ca87e7045e09cc3f58ae7049d0096711800b1016204c1ca8803091606543f385890ad2002c4058395100606543f3805d00be16f42ce85db0eda1d1c6e4842d1765008e409800b10161a2c005880b032a1f9c2c48a630fd6204c1ca88031c46242c717873f0fde08d42ec400b804a00f401f802300b23a642bc800b004a00f401f802300b23a6430187811636017402f8ac480b306543f3854106d218b43f5800b00b2016c63687fb0df61f8c2198a1300fe265a1b4c00b00ba017c2cc83690c0a1e0458d874f0bb50da61b487e30df702fc11d4369885a10cc1b487fa8dd71fb438943f988720d940ce87e08263113c0984353858a106c1b3835f13b62722192c6270d0a1d2457041718a8229620b7c5790b36344209fc59102f6081c2f8817082473bdc38941138d0a2e9a061c19d0df5002e06187f7047a1fbc12987e3001608bc0ca813f0fcd030e091880f01861a1c409816f02261fbc11b82410fd60fe43f1411392be044c3c0860085d705ec2ef416f8016200c2168435152210bc3f187eb0ff60f7c11b88bf0fdd048e09187eb049a08dc3f187ef12be0bac21680bf117d048e0ca87e7024607943754123832a1f9c00588031522048c403817b045e0bac2bb816e85d7017402f8ab2824715e449f40c38016200c117812301861fac54882bf05d6081a061c1230186002c40181950fce093411b87e30fde1d9c4af8353085a02dc5a883251191048e2f885f30bda048c15f87b90fd608dc3f987ee86a7016c02f8a070a2d048e2f681950fce030c0ef800b1006017402f86510ca616641d887c500761fec091842f06a615e44af88070fde2d7411b87ea8187002c401822f032a1f9c06187ef046e1fac54882bf05d6081c2f68c3a85d706543f3803f007a0094011817b06523a62061c00b045e030c3f1824d0fd60afc0f2833505d60cf2089cb1b0b7e32da061c0bf193206543f3800b0226204c4018767045e030c61785ed11d9030e0ca87e7016e030c46987ff10060b444ae87a312ca1d1c68448ed816e02fc19a8c2f1a461ee43f9c915013d044e176862713b219ec08983c90ed604aa3b3c4cf13b2204c2698c9b0ffd1bae3f782410dd5002e00587ef046e090411e87eb0fc61fdc1fcc19500321f9a005c00b00ba017c3f987e3049a094c3f587f707f2257c2ee8f2d0ecd0fe60ca87e703ca16f41fc85bf10250fe634682ed07f21a223f9c00b032a)))) (q (q (ReplayFast.packedGroup 6 0x1e445ff88891cd2208a0a8c1511d0e21320a8c013090a02e421d8b63113601e45d9822f04f221f450a8bff0f223962009c0131112054405c889a82a3004c444858902a20edc43e4151802622240a88c29112e169c31a830d19be2bf20a8c0131d0e2222009c0131cca208a009c8db00fe004c2168431112a164c1ca8b970e2e003c43e889b05563a2442f40138b26004c44d815104f22eea0a8c0131136178c39989490d5a1d0c43e82450b261c5c2a98b99112a0544133815b1bd214641de8c828bc721f412280131136164c03f84030bca178c38b8553173222541338e5f02b637a438987450f3e146459c865c8027164c03f8013080617945cc822f04f207f414e887c80271cb43c88c29112e169c5aa8013001e2edc43e46f397fa1e62375c44d033a16042a08a6087a30f7c1e846c58bfa27dc44c46c3989622621bbc37703dd0bc6313868716ea26b457d82f10cf91afe3dc8c768d770d5438c45918b3622021fccd5309fd050e2c88c9507f225dc0a144fb89f62d1a35ac3df19211abe01c8e168d4b07944cd420b833a082a351c05314111a8615f8d7081cb025c1388453003e0ed456680e48ccb15141a44637857e010c61d86570bda12fc23846118dbe0e7a2ffc54115d626d22fbc6cd061517666998c3e882b0d543924203840615921c4c14900e10d1e229841485cb296c4374287875e157461f421b909a03f6099886e81530dbc10b86cf015103e631880f901fa079c14b814b1d4e244207ec0f90c6203f431a84ad00de27c410d872081fb013c07e88d319f103f614380f907c218c402788d313e2121407e8483068e29b402788d3002e36944aa8b01014a02d421682e51de21dec3bc896d11ce28b442a8d3707110b9623f8865115a220c429894f166d0a1e17280fd01f20f8431882871da631ea143c63105ca03e4255828681fb07bc07c805107c203f40a58b9c8b4b305441f8e2d10c905f60be8416877b0a6c76f433d8d2a09ec0b58dc30679002e00583bc85b7002c16d4109801604222b3c00b0b490aae00582aa8997002c5f044c38016336a151c00b054512d600586ba8853002c60e439f801623421b7c00b0d890d560058b5a868b002c351433180161afa013c00b004d0c2e0058bbc841f002c35041db80161ad20e5c00b0d8505f620983570121038e25a8d1c81b7133c33240cd91c222aa065cc1b1bbd024e135813e80bb111c04985c500b213a434684231dba34e46b940598126111c61b85c504da072c379805d003229fc0668299057a0aa41eb8059066212141d6836f0aee032a02ccc3709ce05b405f842700b217c42ec405987d615dc02c40cd8126111c61b81cb14fe171437980db00ba0064020809d099e139c0b6800502fa02fc21380a5019a19c42bb8bb0819b111c213826d00320174049816b04120334233837f0aee2cbc2de8575174a17da066c20908ce17d204ec447083d024e379805d013a0c2c0498299055236f406680930afe1842066cbfd019725c443b405980b2180a049c26d03b6083c05f8093088e032c21380cd01c60d541b8839f06ee081a0edc0930072006437d818081a307a42654093817e0c2c22384290126159c0ed815f09fe303c068842683b7111c2138567061610a4049809d0de6130c223801904da02d427f8c0f078203341b7820f03b600ec0c0812706b237b20edc26d0f6e083c18580db00ba006401a81bb02820ccc3528dd481270d140498447084e034479040938c920bbc27d8447003209b419981db07b200ec049820f06de06041ac80e2868b111c1a284fd1b7110a606d805d0aee180c3bc88e7088e010458a84268197083c065842681c7022470d80e2861718dc04e86f3085218c4185442991a602743798e570617005c1f38da704761ac204ec09d0bfa18dc31a8720813b006406d805d0d4a0c2c00c826d13ae032c21480531452063c1e4809d0ae910a6185826d13ae032c0af80190de617fc22384ff08510c2e00c86f30bfe0afc223826d0dd61abc2f6862b0f6e081c1858735009e1fc46aa814b06651cd627f84fd01110c2e029830b1c991bae13680190de617fc15f84470dd617c42f981e703d2391421380b509fe2fc418583af06b20ccc0df85b68dd7006413682bf13ae081c04981c312ee0602357c0190de60afc06d805d04da195435289d7040e024c2628039075a0e8c35780890a860602357c0bf06920222352c447008217cc3758603084e1de405286ae8a7b0afc29e8bb5067a17b439a45ff857e09b43138687074e19440b2833c89970224104446b8552079c1738af280b301643bd44698fba18f202cc96d00b10dce2fe8cd70c0d0cfe054821683971a4c1b9417d94fe227445888931156123c56e41058afe20da06dc33f01b6138408240db90be036c082c1cb02f9036e005833f08b2036c433861b0d4a01742658971053214e442e83dd0c061dec36c896d03e60c3426784e908d211ac082886882fb0cfc06d88670c361a9402e84cb12e20a6456e817d10c514e62ff8d948997036c43384cb10be123c379885c8997132c19fc0db10ce218429c848509160cfc1da83e110bd14e606d88670c36017435289710532072c29c461b8c363872352c0190afe20c229cc86101b6219c02e8d9510ba3cdc5d54373857e0064136816b06e617b435240db857e017413680db10be) (ReplayFast.packedGroup 6 0x10c40098899086a094c43e8a9b1caa225a218c84d002622641268823046e217c123887d045e264443743d182f610c4297420b88a6082a16fc4ed0d3d0ae6638805c855b004c44c842d085e10d44448539104509f6315828f052e0ae40a0427b912a004c44c843503e2208a13ac223111108ce00b81b98cb2261443782e719f9051e0f782ad037211da06fc277010e037a022c5410b06254c6548045028e23d2111c583038f15041e8419383ca30ca081c2230ae103ce2c18541017e02f467a83590f7e0d22047c19d0826105c1b0808f0075035e0f7828e81ab035408180d70b0e29c413f80f30b69040e06a8587040103ce03080db10ba03542f980d781ae11cc43440d78cb2035c2c4892310ba036c43380f31d72216a079c65901ae1624491885d01b6219c079884501a62162079c0d70b12248c42e80d710c2035440d84451cbe02fc2118745099e216449383850205035e2c4806101b6217422682331316216c42280d700c2035440d861b10c60b7c46b40d780c2036c375885c81ab0354710885a81ab064c06a860b1732064c06a860b01ae1f2c07940d581ae115406a861481e703cc418419381ae307c6a3885b10623164079c1c710c5035e3e6885d01b6219c06b868301e6316443140f390ba036c433827d106209d442280d70c4e1a0c13d885b045e15ec0c988cb0dc5035e13e827b10b620c442e80db10ce01cc27140d584fa20c413d885b04ea211422a860f01aa219c06b80170d36186c49c886301e6000a06bc0d510ce186c22a827d106209ec42d8275108a24e443185030f36035a281c27d106209d4422827b10b60354433861b1272218c42f829d045e2184245863d0f222ffc5ef86af0bfd035606a827b10b609f441884550f66138e4348e0310c5035622a87b301a9133645688670e5620aa22ec22f19723a7418ccbdb09990c4e3bd896d171104b6189812d0631115e0b5825b05520b8405744318ec21e22091c23d05aa10c44e085070a06048c18a44318f3e1e944c786ad0c0a142c18a42158a1a0c640878c4c83f317b44b141f1817e138a097c7830e8e1de44a0812e81e711342538e3503e203cc07d414d8a8a02243e8411f800a139c08f40db87e208542478aff01b60e54007863507e216340a68457070210c4744845d091e399429483dd0f221e2c5ff8a050bf6216c40d829d03f114a6422864b0bf62bfc3c589410cbe13562678726829b000c31a83f101b605342c98b9709aa115c625824f0faa1c9c74483bf06fe02fc02b852903de17d44798cf70d6e0a5226ac457072a11764c586a881b7036c239845c82b3056401144739896111405f84230cd62a3222ec47308ba00842c3844515a9117606d83f116ae161c22e8cff049e178a239c0db08e600c6018864888e7036c2398d29000511ce3e988f4871726c420043518d760d4206dc63501b50b2662d881e827f04fc58783630579036e22280da851328cc345826309ca1b944be83c90fbd08563eb801280c30a24000c061088a000406dc2150591000622284731d1211cc5cb84d5112201841c5800107ba163445888671a6e17ec393832b01b511ce26a89e282bb11cc0ae44d580c210ec26a85890f7a24bc1df8b47070e24ac6ef851f074d135626a85f380423cac5a38aa10b0e3b2226ac3df16dd10c63be838080c301845ab8c4b0d16399421884d480c3161c1ca80610b6b2a745388bcb18450186625868b072a34bc41588850b0e215422285b500c2178e76c8b488b6b0e5467c89b31e5619ac102802089ab0cac74244318a82361422e8b4880c309140c883951146005c0098bfd112210c41ee87e900fe134426a85b500c1170e31782fb052d154e08b814089cb18bc272447386aa1b8222dcc1310f10ef639c8b4687670afc0218654874f17bc20b422984ca2c5c114433d88260d5c04542ab803e09c461e88d4837726646e841b7958e180a0dac1b5037606da0cac66310dd004e6148897002620e40ca81c710f9065600081950d8a226a133c65116fe0e9a0cacc29112e169c133801310720cac0ca8e7710f9065600082ab109a000c345819485570cac75e8c29112e169c00083950c6a099c44a8659002620e40f98cc708e623fc34587930f762fb437a8a2d130a0b9c14c8a8308a2307c242828d0be63862133cc290026317a000c001000505460f38209136e00fc720811501fe0222000c151112a099c42680011a9a21f2000cc29112e00046f8889b002620e41958c5f1ced099e61488970002226c00780131072317c2df8cc70e9a23fc4cc87590f261d945778aff17da333c1c882a107661c7c0ed400182a2225400988391852225c34780d300022e9c4268889198e1d5c37c826710fa3adc157852d0f820b840df885f067a069672e882282a305444448501034a0aac1dbc69b18f90aae0d2815111121404228821484f3170c1cf41a5834a21f4133c013107230a444b81c7865619a20d2c5fd0d221b0a0a8c013029b0fc44f140139d16004c732814d0b1211145cc87d5017e2b542118149034a13fc1e48d50802723ac009414d8b121c5c009c1510026226c5fe8589038e09e434a814d0c2d071e44d8013038e21340a6898a838f21f40a8801317fa0e54007889b111230a414e81c708b63a2442f8de9065617ec49d41c79852225c44d815100262ff41ca81c711ae)) (q (ReplayFast.packedGroup 6 0x6940098899039a21340208aa50dde1e7c11b898f04fa217a19fcb750c91076619c889d05ce0694009889900820cfc0ec439385c207ac5d441a5899e069419fc1cd109a004c44c8237049a217c411833b816e23d20d2c4cf168e133c1738339113a3aec19d8897034a217c437862b03d62b420d2c0131132133c17386050ef2239c3bd8033112a135c26c836f0d9e2674019889509b2004c44c8041034a030419f41a5911207340d2884c867722240098899039a2134302877b133a0cec41c81fb049e26f219dc0410afa00ba19cc6270d0e2dd439742e7806622540098899085e2d1c44442ad8552079c106820904d60602152ca0b113507361528033112a004c44c81f30082073419c82bf055a0b9c0e68339113a2d9c32486870e5d0ce6019801311320e4c10881f3061a226c74880d10b3a0e5c49e889d090a2ff4324850907be10ac02b896110dd07360198895002622640f9830d039a226c74880d10b3a0b0449e877b093e12744b682a317d907360198895002622640f98041057e0ab40e682e785ce1de44a08b4105a2086a0e6c04f006622745b382ef03990b9e00986011131073634382e7039a19ea173c2bf14621a1c3d642c18026226406886028577079412b81ed12b20ccc05e811a8503095c0f2822484fb004c44c8033112a2ac4632888912ca208a137c0131132034430241a1802622640d08600828b05142e141d597a6225a0e9c19d1e2506e601881b8839f15fc6a141b990de34a43178ed50b8e065e6b08004829f02fc01240c58c061de447380410309029e0a780a7018900ce0198726832b0ad4282416982d2226a047c19d032e023a0bec361189105a6009889901a203a204dc19d02f900ce26780131132010435584e9113a00cc44d8aa901a2004c44c8ba3194205a404d416383d609bc2a98296806721bc35581630066217c0f5818d04fa08b2019c03310fa004c44c84e9113a133c11e871482c7133c019887d0026226435581cf032a227404d816310be08f40dc8ccb0f3d06e62df8a80832b1aac17c886e82e3004c44c804114fa2c820b1c2f310dd00ce00988990082065442680330b7a1c9c26781b9113a052c0b186930a4a147c44d8a7d01a2196c597879f0afe19044c78839194622245b5824f1045058e0b18013113206e444e8727099e00cc2de86ab03a2073404d833b067208bc597845b055e29fa0b1c013113206e444e80330e4e0f2426785bd032a21340b581630a42208c3b5824d01362cbc22d806514fd026e00988990afe19040b8883880db067401b83670836026c63a806d0521062605284248297074c0a583c9000904f6017877a8067004c44c8189113621bc31587ab112e166c53c818911361a4c0198195109a004c44c824b049a20e4411813d1ad906861118640806700cc44d8189831222740d080d1088906860c4889d00262264020877912821354552418985821a3452f886e82d3062441c403385821a4c0b48bd90c4e19fc28e85230a5600cc6b88abf1c7905a60ca884d0576217c0098899046e0b0444e81a105ce004c44c869307960ffc19c81690a6200ec32b85b10b7e05bc44b41a187960aec009889905020654426885f046e1a4c160833707fe075421881a117ed0cde1eb87b88503065442680131132217c11b8693058221bc31582af0f56075414042bb8d26004c44c8195109a0cdc411824d08ae20e42bf82bb113a2e8c437877b0c5626643d58cc7112d115e160825f07ae10c634987b919120cd40b489a8866f1a4c160826102d60cdc173c2af10dd0b060ca843105cd04f634984b7097a1f0425d82c102791116009845711310b9e173889d05a2004c44c84450ef2115e5d18ca90c81111600988990082310a1ffc4bb0756195a0d1c2e3034507560ea8013113219045d18781163616fc2ee42e785ce21ba1c9c39310bd08ce00988990afa088c44b404980920a320cac19503e60c34119889d054a0e5e009889901a22e8c3bd896d0b7e16745f68aff1a22043c1cb82a2854b004c44c82a50c810aae3468b7316da0aac4b141f98d1a17b40fc8b7316da0aae2e38004854b004c44c857f107204fe135813e841723043bd89990549065644d819511360ffc44b8693057e004c44c820b0cae337444482ab0651082e1ff84450bd6225c00988990c8a070c2db8329075e10b410584131111111634989250d42070c2dd43ff8d261ddc437439387fe21ba155c013113210bc1058894847f0f5c6b6420b8026226421982b910450346437843101a2082c0098899047e208c129824110fa004442f423f886203441058393086203440c3820b8026226441c825504a208fc411887d08ae217a068c0d1112e10c41558013113220e412a8251047e217c1058889112a15f46f5420b90fa208c04b877e81a3004c44c82ab1072094443e825510462254218822f01a20a641548469088a082c4444445885e126422244699072004c2bf889881a310c40098899055620e411f885f03ca094443e8255104608bc10484210ec21764068845586ba02dc35980bf17e210aa155c43105560e4e1c9885e888b3b9423442ab85562d6444b42ab802622642a3864105550e4e0098899047a090443e801910450aae0098899112a0aac6f58888855722541c9886e81cb006422982ab01c90e4e218822f03ce11141c98822888b) (q (ReplayFast.packedGroup 6 0x79c091c1ab140502ae20d834b010a02ac07eca5b0a0902ae44b8013113216640d086411201021620d835306ce1574698401d8c3a002e005884d0156226c0b6816910fa0a740098899003a00cc44a80fd010a12140918c9510be225c6f8827b0ec620e2042c033112a004c44c84351046002c42680ab113605b40b4887d053a091c042897081fb091c0208ef90c0a127c24e87791282083c35e81a4815705a400e812f1bd202ac3d48822815700740b4887d025e0b5407e8013113200cc44a80410016213405a877912821af43c187470dae056c4d1836f0d9e06140558172830b05a443e800b109a004c44c80b50f061b5c0198895008200743bc89410d7a03f409782d50e8e056c4d1836f0d9e06141aa873b1bd221bc3158635111206740b884cf14ee31e42524185815629120b8ca6d0a8a33d4215412f80262264020801d0016213405a877912821e0c36b865f099e04bc42f833b10462d1c0b4887d00662254444817302a3029447a412f803a004c44c804102d221f4005884d016a1de4473818481fb002c42680b50ef2250400e8013113200cc44a8169008210bc21a8889104606741738c57099e37a432f40b5802622640b4887d048e00cc44a8bab18ca180c4448823010b08cc12788388017004c44c8033112a05a443e8085104610d4129800b0ef21812005c16910fa00cc44a80851046056c009889904a610d400e804112821af4005889b0c0a1dec3c1898f12da1d1c4d18355016a2dec63c81da8017250400580d185a203f2005c013113200cc44a816910fa010400e86bd010a208c32f88e501a2002c44d40d182d221f4019889502b6004c44c8253086a0074020860508921e0c3a380b589860e746ed400b82d221f4019889502b6004c44c8253086a07cc31a86050f061e143a386ad062e0c540058703054e043c2e88518810b21bc0f381f3003a196401981690182021442f8de9016a18ac15a80d1033a086c6ff803f0c1a31441fc843d14761092068c013113205a443e823d003a00cc44a804111123acc3bc894111ce1af44c38428816b004c44c816910fa021442f823d003a37a401988950082226c05a888917fa10bc7598449025e1de44a089870acd02d60098899006622540b4887d003a02146f4889b10be08f443781e70a122de41d68ad303aa20e411982c102e21dec4b68ddd0985021643781e7002622640b4887d04b6021441c8251016a39ac068889b02a206744cd809704660d9c14c894508350546009889901a2226c0b4887d010a20e4128801d00662254020888917fa10bc5d5812f0ef61de43c1896d12821d1c629856681a321bc05a81690026007432c80330d3a1dda05ac25b10de079c00e865902d202d431582b51336054205ac085107205a443e80131132225c4e8877b133215f41524085806605a40f8408384b607944ed84211785007644e81b9016a213443781e7003a0b944c28a02803b0b94042889b01a2004c44c80b5109a007444b8033112a05a443e888917fa10bc5d5877b129225b4547863d0c7221bc4c2829903ce0be403c8209041a05ec14180c115da10041cd808285f3226c009889901a200cc44a842f15da29ba172c01d0a82225a13ecbc70ab2381a053c439190d0216437889d037202d4426801d112e004c0198169056a032444481e710fa225444c885f116e3acc3c086e7010a208c70f81cf107102160098899006605a400e8897016a213415a80c9111221f444a885f03ce22dc5b38635010a05a443e8033112a056c06080131132222442f8eb30f0a1ab40f388b7062a30b4168883915ae05ec74d4085810a3acc0ad87830e8e1b5c3bd8949085e14641e683cf096a042c20480a706a1056615a886e803b151c00988990c82166c00e8013113200cc44a85b91111054e0a98158846f12141724085892e126c25a40838bee020a00ec0131132067411b889b01a2007441c8cf10afa1dec4cc896d010a21ba0eac0971a8900760ce8237113602d400e4085913a067411b889b016a21342a381e70c8628b40ea81ab14a900760c880d1109a0fc40098899006622540b4887d01ca208c21a815b0c0a1dec3c1896d0dae28b424f849d061600743668084846f004c44c8547016a2134320816910fa00cc11b823d04a2094c42f8839104609ec13e890d034109f6544809702ee153c3e28a5284eb0ad457a426f82d221f401988950026226403c8097104610d439e42378b36004c53c8898816b004c44c816910fa091c3fa80b483b3195432887af05f219b433940b5912e22746548013113205a443e824703b21e0c36b877b0066225402085c70b92001411188890ee60f6c324842b014a02d40b9882283b300cc44a801311322eac13a41cd8a8619320b6c63500262264019889502d221f44448bfd085e3be20b4c033112a004c44c816d113603440b482e70c0a1dec4b6861d0b3a1bd41118d48834b08dc26b839e82d305a40ec889c82d300cc0b68a7d02d2052409484cf0026226c0e6884d112a22640208237034a09ba11bc77b0ef225b44a081cb0cb505a60098899046e225c320816d02d108de01981d909fe0f2465441d98c9217246548897002605b444d80d11132190407441a5885a1f520b6c1d9034a05b4437862b055e354a0b6c16d03b1069644b81d9067e22742df8013113215e40ec833f113a) (ReplayFast.packedGroup 6 0x406440a38002028a026c001009900a60008028843b00041f24069800201a210dc00119ad08560008d98840300044a741d9800211b20eac0011b5d073e000847e8373000446f41b3800222ca0d2c0011b7d06860008d96820300040804195800235da016c001005906460008ca6831300044f2418580020a0a0bac0010d3105b6000883e82d3000445041638002220a0aec0010d3905660008864829b000434b4145800222b20a0c0010d3d04c6000888e825f00044294125800220a208dc001114d045642a848b109d042632480bf16061a02083c253086a181204ac0950a1103f60008cb910ca1b6c44140f98002036c43a4017809e014c17b81eb0c5e005c0b18af881e3000404388ad114e22844a5880481b72bd406d82f70c5e3584680800103d60bdc113822d0c5e1dac57c8d29065a367a06dc2f703d618bc06d40e180fe14da06dc297002e03c2043ce91002e369203bc08700ed03660008a5f05be1a0206ac2531059029e00083df08320824106834302ee386c67a8282812b2de41d681d50d720b745698ace80bf0004416843d116218ac1ef87c912ca035442b8dd901a622ac06c80dd055e029c03c809512ee1954208805f12a2157a06cc3df026103560008e0b116a0372069c7f50f910346162875480070cfc19c40018002000a009c017002502e67228389125501ce2118389084d01862f8814c802b1c4c3cf8107062e261c0b0815c801f036408d400180e60054000800f00c217bc3e780f916de09fa039c387000101be2698d57185501860008b5704462a72007c58900020fbc007892f070e2d1c4958a350bd217c41f684671bda01bc5b182950a3e25ca007c0b90003038406d80011d52038406d80010c5601841c2801501a2003c2968691055e068c13385410b021a8a007c0d1002a035400785fb01c2036c000838500160f7475e80d3106a286c039888081a7038400a80d5001e17ec195838500160f7475e82d50cba1e7c47480e101b601843a880d1002a0e9479140d1801e038406d80011d72005406a85fb01a601841c2800b07ba3af407e884910fe034473282c881fb038406d80011d72005406a85fb0656034c0308ebd05aa19743cf86ff147a0e1400a80d50bf6002c1ee88e881c30e14005801501aa03f443d80e100020184069888b109608c408484ef001d04260708ea90001038607e887b070a002c75e810901c20e54445832b0b3a20143c98b1b14d211cc41b40e18c6a0e1400a80d5001e17ec0708bfd03662b62070c00f0882005406a80fd10f60b542fd810906562cfc2ce80e10f42212c58d898b14d220da084c01501aa042442580fd1db621ea06bc62f008a0d6406b4109821220dc31a80fd131611042398308821315dc0c88109109615ec4468381147e0e542da410981fa21ec14e801501aa08e431a83851d7a17f408487c9072a1bca07ec01501f3161c555820081a321ec243887e816b0ec42ab406f833a10ec77f401580de097413480b508a203441f08631098e00d448d8cfb03d603e407d8587052e0bcc10e801500ee2924208837480df034403781eb0c6202d400b87cb08a2185426380390b6625ac40682e1081503c60a0811715e9034607882f70c5e02d40f580fd022a294406887c50792051415b81750029045607e80f105ee0a241ca81eb0d5e2bd4092811512f205046c54115824a0b3a07ec0f10c5e02d40f58a0301fa33d41a18bc481fb03c431780b503d60bdc4bc822704d2344c5b140f181e2000431580b503d6280c2a2819d087633d421340f1816a03c413187ce81e318d407883b7016903c605a844d1d122cf42f940d18d06139205ac5871d1625d2055c00310e900ce5e38084803b1f14047400b80163aec009c01d112e02ac42680b50ef626640098b4311310076437801d1136002c30c81b910be00cc41c80d10b5e25dc61c804501fa171c2e4880101e20a4a07ecaad0ce503460b4887d00262264055884d10de007444d81b910be00cc41c85850a8202d43bd899d048e002c30c855f0ac205e40fb829903b2359c32a40338156213405a87850d5a1e0458d8013113205a443e8247001600cc44a857f03ae290406885951b1a2d4a068c16910fa075c00988990afe02ac42680b50f0a1ab43c08b1b0ef62524123800b0bca00cc44a8d0d14d208542cc822315c222241a5842f080102ae0b4887d00662254009889901562224068883904a22eac3c086e7039d034607e801d113603440f2825902b20822068c115003a034444d4115803a226c005819510be21bc0098899015622240b4887d0066225475987850d5a1dec4a4823d01fa10bc00e889b03e6002c2f281e70bf235140bd8823112e056c60c8315096a042c0878a6e81fb002c75d80790026226401988950156222400e889b001605a443e812f090a06e442f8eb30ef6266407e8897022a166446e411580f2007444d8237025d03f607e861912ee0b1c08a89b70a0904be0098899006622540558889085e002c2f2816910fa29bc11e81b910bd02ae0098899006622540b4887d033a02ac242812f012e1034411843504a629dc30284cf0f061b5c0c4826e825f002c75d801d113602ac16288970f8a002c009889902d214142cd85f904ea05dc45e8a788157067400e889b001618640098899006622542848823086a02ac00586190a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x247c16180490155114672e8124857b0e14612865107a230e2046c36306b20af404685d8889b16740a2444982ae088c08d444592ca073a220c5410b0a39ea218c38914d90b1e1f182c687a70f7c21c836519261f84162856f0072102a192c395065d0c562cf81da839b073404842fd86f60fba177c4cf08550b1e1e8803a84ff00ec07d8ea682e705a4092842b014a05ca133c3bd072e001212ec3c302d90926124812483eb0fbc6f1800a83a731044d58da107d9065e21e86b508260d6c0454183939629b20abc5470229051e1ee8ba0821310e465840f781ee17ac3138031062a199c6548db0806336442e38031126223d207bc04501b236442e380f7126235ea07bc59b008a03dc06c815705da36442e38d5f05a2051c440883d113e263441380610211051e06c8d910b8e051a0abcd910b8e166c08d81478a82042208ac59b0235042617e81090ae903de2ce80db10ed01862a281e504b62c5c463806081b300c468088e3032d02c60c1877a808b036400b812f105e15fc0e987d90ef625b442a8045182e02c442780130c4a167449e848f10963c040ab8db2808b036400b80450162213c2de85c90b8e13b407b86270d0a19f44f38d3a81ef212441781d7025e15fc42a89c70fb1036600b80450a8a162c2b8818b046e04bc06c884501ee1724302842d0ab503de00986250162213c09780410ef61de44738217014a051c3b940d9808a1514058884f002e04bc02085750ada37bc0c5857709da08dc42285a90c061de447388470c5e2b2c06c404581ee214408a81d310aa005c424812f0026088c022884b15fe1e444c78a8b049e20620e9c0b1122e213a08ac1150b3203dc42880b1109e074c2c185410649074e2ce8854822b005c417812f182e32844b780f710a2005c424882f03ae04bc2bf8c170162213c0098ca1022a021c42a86390c76123c6d9884b03de074a08ac7850d5a1e0458d86270d0a2fa414c8ac281ef03dc08a8a79025d055e2748937120e0a4c00241158a8e38ea058c0b10026099c4288017025e14040f885770c061dec4b689f310aa189c3bc88e70b160104293884502ae2c5437640b1802e04bc28081f10082004c08a84cf168e212c3b880b0822b045400b812f0a0207c402080130c4a02c43bd877307b60f7442589b30b920814599825d02ad02c60978605085a02c413f4115802e04bc280884900260b1c08a862703ea149a163c12f14ee1ea440c4267802604bc00b8223109614040f88bab03bb0f7468241478882004a07bc01704ce04ba022c855090a123c08a8a211095005e0978017109e0774163804504fe10bc425824f0446086c68d4045802e077409782c70c0215dc152843b147208cc00f8147045e2e4c02288470c5e03da0a3c54104520b944f583d881ef007c0a380f706c60f4c00242c78ef625b400b8013000611120eec449002f077434682c709da005c42342c783ba1a34272884683bb0bbc346812f089a10c451c81dd08862fe40b582c70d122ad4002444d8aee0dfc15542ef825e27a41778a3908620a942e38ca885df0bbc27689e907aa1164500444187ba255c42544318882180c09741dd84661a3417781dd08611126097884f06d20a94428844d0c022ac4224444d80261dec001896d13e62152224c84b12ca09fa222c855022a2bfa220c92d19d61dec4b6801310aa13a457f848f109610dc580443b8c0a04ba218c22f1ab228e2214c1f3050508e645d8159047205b2030c54100c10e662eb83990bb9109e21f86ab083d066612b8198815f0b840574421851232aa05cc4390171103601c8f0c8677021c19d4085833a0212114c5c704510c2655683088817117c264440988be18ca1ffc45f09fd0fe622f84c481ff117c07f438d88be0e32005c48100150fbe23c800a87db11f400540fb81f6002a1f3c4ab00150f96257800a87c712cc00540f581ea002a1f0c4ad00150f46258800a877b13d400543b789c2002a1d2c4a900150e76253800a872f13c4005439587ce002a1c4c3e100150e1e314800a870b18c400543818c6a021c5fa436f8c6a021c56e43538a8a2a120ccc1e50331078602781e0815f098405740b98ad202e2037c61f00dd0d461de8c3486870f8c48d433f83aa323a19dc6b101550ce67748144865b0754552432b9b561f2218ac0310ce901de05f80768617112c4c94085858a0212114c0530ce506a604f8228807f06a401f41618c460582064c2b501910c2679e867285d30ba44d342f98b1625a2178c2570e190b9e0e88e96843f09ac10f42e58b062c4a16fc3e31d69052e132814a85bb36ec0a242cf84e20f42164c4bf19dd0b1e2758966858311ec0ac42b7918a04c2153c5410c590a96783812e853b153405542938c5e3b52144ceef02890a0e70480aa84ff3854097427b938a02aa137c6f702d109a64bf811a82cf059c0b140b3816605b2131c35919e508ae1178237182e2124126881f029702dc05f814a836b007c2c581b483e3098c123824d03e2207a0a5c18b118e08ac2f88575029610aa0f1c483001506d60c58d7f12b606d40f18b8684cf21241298819182e08dc1178263017e2ddc35587e5108d098e4248253103207c660b81f1046d097670d88f080ef386c03b40018002133211bc0011e3908ce00085a484630004178422d800215aa06ec00101b9033600080cc8193) (ReplayFast.packedGroup 6 0x74c0b4803302c618ac08484d3032e1e7c37f8183025e058c66a8158832f18844e0818302b1042621c862b00660f840cb810883a718ac019808b03e20b2461c81d30f3e263c301857706a2272c1a8892b0a8a17c470d84f683a709940e984d312ba0b441648c390c562b2419641d384ca00cc04581f10082227c5a381d30f3e263c46041d3899e0b2461c86230c56022c32f81d304550996315808b00660f840cb84390213324c0848416832f18ac0cb8c390935014e02983fe845721fc4e0886083a707ac508408b83a60f7c21b88bf07be3c64019843707be022c25b8413015600cc1a584a7023b08ac129811c81170f7c04541b584ca06d2181c8511c760a942a4408b896e112c20983571e36022c090c41306ae0d8463a812085f31504536424781ea25da106c2470455074e383819d03a6113c25b833d0f19074e01984b700f631d40198c9519260d5c1a582c9039e08cc0d081218c5630e44574117806a0072084cc75001503261c48121022e029e005841a81370be410d403380660b244ed40918712074c20b40338136189c01980910ad203243e280a7140503262b48097068e195420685b68123026c31380310122026c019862701921f1405c820c8193067432a841b06c20d5c2db81e90419024604d80c9097e067404881e50356352a048c627002606ac6a5809103ce0bc41c683c5078e391a04dc09b012e114c0ce841906ae386c49540d180be21e204dc3030136034408487c5033a10e420c835703d2083467a892a82130424181c09b0192104421c83df06e206ac2c5845e81a3057406841f58c56126a04dc4b70135074e1c3838903ea074c209422d86062182106c20d02ee08b2253c0410341129619488aa810b1d2c0424347812e0d1a24fc6270061026e225809a893b133c215813b80ae04ec03840a78872029c4954203952e26ca064c4390135029e0d580a680670b140ce86271806021401980c9013225dc698865506ce080a24dc15d0ca5125e0f28b87118e06ac2c581028907094c40e4481910e0944421434786c20d1a01fc9b7007e03fa23fcf3b10d50eee15a83ba847308e445e816280eb01d414b447d8c46134c597447b8c4e2992239c5b708e511e65a389b308ef1724546447380761f1420b81210ca90bc61ab866483a3175458740378a863a8401b838c831f1f242a085830ae232a40e885bd02d200e431082f1028a11a43cf846d039e063c32d8b3f02f202ac26982d10402247c15780f5051911b605f8541022911a62a085830ae21bec09280bf195207445ff846901e6155421542f18a82160c2b886fb024a02fc65481d102d2126450b87910f2a1cb45ff874708d203cc21584cf1d9a099c06c82f11a2e04ba234c159031e39740bd812e88bf39f42114457891e23da19bc69303be38cc19b8d6c8883150458443c18cb607fc32e43ab962209e432d41df8d26370c32b81df0f81002e1f68c4100150c9e34983a50cad08d605a87b881bf05ac2d98693046a16dc1d583c0815b1e7c3a888dc803f161400f84591726303400282e5015a037a131cc01064e098c6ef43d983460cd211ac1df038a370a119c44104660f640978235049e0492226c4cf0659112631382aa88830f640ac42c38586247a1f7c48507dd0f66119824f14710f0634987c10a7d0ea607a800a86e310e46498b79168e00841b883a907820f62205c779128201041b1c9af1549092e0f9824b0165089e78c85eb0f55045655e80aa822738041134039822604542ce8039087e05143ea8adb1ab602aa113ce93044d0d7e6c88cea851f0e1414743058db2338c05580eb06090d7614a835901f50cbe2a280bf069108de1bc80aa83830b84055417f852e02aa0abc28d01fe37b2035c0ff00d5044e01c80ab02260e140ab81150f5611320abc15902ae08dc089801304021bc43e441578b3200e40558113089a0e9452d41138156112409880390b3216740a2815702261f240e7820116820f744fe4157815616740a2862b00721eac08a411991f2056206cc169124e058a03bcb7906be07a41ef843d16f231841d6840b023201da06bc209041a05ec0c240398882055c08d832f0f9216642ce814501ae00e406c81eb015503662a085990aca2d64313801301b212340bf803503820fe432a40d98c4e289a01cc583007100c601880d880732d6431385410026158401c809f06be0d741b1817e8073189c2a080130bea05fc0ce803906c700d41fc8efa81af0cbc3e4859d028a055c08d859908ae02ac2c285410abe0d8c61c80d688af056419787c90b3a05143138441025e055c08d8541002605a42cc82230b062b84098835306961d241ee848708021a1c39981630df2288c14c84570ca9110622081e70155110619787c902ae046c2ce81450c4e2b42197c32f01550d4e37d8068865f0cbc09781e702ae046c2ce81450c562b42197c441089219640ab811b0b3202ac2ce8145032a117c3158541072a2af419781ef0b060d4a22fc1f30a82160c22bc5610abe0eb471383f8888319640ab811b08822d640e7444182ae046c2c285410b3216742af834b0882051432c84490262115c5a0879f0e5a02ac3158195090a0eb405f803b0f5e0f8c4a983dd11f9037e0b280de88b70e541f74457823611042a085850abe196416880ab0c5606543d78d6680930b442c2854106b2)) (q (ReplayFast.packedGroup 6 0x33c31381e715a1034e067803301a608b4009886d02661b243bd422d84ea033a069c22d0082033c00980330652220444f888d0ee2034a116c0cf0c4e1a143e3806b008d04ce04d860080d711ec342862700260ad40f386530f822c7c09989b705f601aa10cc207047a041a103c85d085e21820fac60508221dea0a9c3dd1292054a0f6c5f1175e07ba0adc7a90249054e36c8403160a338a0a8c18b1aa1034e5588eb30581033e06780dd01a616fc01c816302a607d43d08b1b014605445ac816d03ae07b42ed415183ea1e9435687a11636033c06e80d30b7e00e4019816902c608040a88069049e05b411c81d7062e143c2ed415181a60804067816901ba16fc0a981f50f3e1bfc3d08b1b02a215dc3d286ad0e5a150401c80330262058c0ad816d0472075c64e83170bb6049428684690476158c1ed8b0c82b7034c06780dd02d2054c2a085bf03ea1e7c37f87a1163605442bb80a30f4a1ab43d18747006604c4654824f1d5e02fc1e3815a82a3150401c816314d205b45ac8a59049e32a40e7820102b20b9c07e8151043107d60a980cf01ba034c2df846d021107b61e587a915a20084172809e82a7033c06e80d30c4216fc01c8033026205a40b1811b02a61e7c3ce87a10f461e943a8875b16361d1c35685971d020dec0b6854b0146093c05f812500d2397c097815b1a5a24cc6bd415b82c604940ad80fd04020c5c74785d3099e134c1f7851882a7034c05580d3019e03742df81090236058c315822b0b1602fc696818b0a8a15cc0b88cf50aaa0bcc5784109839e080459f410790f610bc43f40ef8eb626640848a4681a703bc43580d30a82033c06e803302a6041c54581ed17562ac40f885770df611720f6cead104a093c3d4826f0459041e44585bf020e208411d824f0f520e5441b823902bb15fc23e415381a603bc2828041019e0374019877b0f021de44ce8b1b128221c435e863f06aa21b42df8aa5067e134c5ac8387072a20cc59a825114f6211c3a0831481a703bc067803310da21ac069879f131e2a2c4388ab11d66086c2bc82c10296209a069c033019e03bc06e886d10d61414438842f02a61dec0694153819e037443588710eb6141431f80410b7e2d040a9833f05a207c412981ed1039034e3008a8b043616fc06941538a0a1af41cf86df154a134c43981a10213394c57740ef819e057431580ef184a15043bb81090ca230e41d681d28213033c0ae80ef0eee07c4612848501ba00cc2cc897707c604240fa842f00d221fc127815304de1f620fac0dd0c4607c402086050ef225040fa870910fd07d60f886050ef2250406e80411656054e3bc89410f022c6c0208ead168229ec16a883b16b22182088cb2b109d042644585bf10f6134c23e8a770afe2084127883681df18ac02080cf02ba037401981f5081a07c408482071c86164471d8bab0ef2263c4a082a5090a166c3108aa50b3e1af431f84d30662054c74c86dd053602040778110854b033c0ca81f58c56033c019859916fe081c15a81e703ea0ec41fc803b072a2c7c2fa8e6f0a8a0222103c0dd040e0424152824f00d10a960f8804101ba18143bc8941054a227c0458aa5099e134c1ca8170854b07c406e82a5008215e41214411808200ba121c2430ef508863bd8221005d0a9615289d4881b18ac15a8650857b309415e83e312ed07d606782b503e90ffe26786ee87af15f409e8cf086c30a6c0fb434d887e160c1df809f0b060dfc56840cf819e0d1e21f85830a8202fc203433d9bee21aa16bc395076e108a0d9c163048a06cc0c88125036a05b2067c033019e061c05542978a8a33d43ea4265872a1e1a0c3c879030e21cc2bc886b10da16fc28082650f3e263c3ec88c1049e0472132c59b0082211c5a0820d05ae0a5a102c205084d061e439857910d61414280886d0b3602b42cd85bf00820cfc5a082d105ae07b4241829681a70cfc0da881c819f18ac06787c91156166c06988570b1e060442140d3819e221c3e480d30902094c11e882d030e21a2069c0d31155033e3158033019e0992182c3dd197d0a5e3108d1114e626841a6841484cb14040c0821b040e00e42c880410fb21e043bc8b1b128218842df859b0b3e2d0466c82d70bba268420a42438c4200ba103c21b040e058c08d822b9c0605b2103c0410fb2305c084877b0f022c6c31085bf1c72175c0178cd8830310fc393858b09d61aac1df87d5040a07bc6f68cf5188e0a5a067c033056a079c31581810bf2081c73780cf0dd906061158b7f038600ec1eb83af11e6162c0c0422b94b62e9c28f872684070c143ce403f856a079c31587c1074a2c7c01f80891cdd074e220848c80fb124403e41b7870e0c920cbc387076e0e9422d4109800e2234425820d14f1022e44088ab153e218a02fc70f0b8e19da019c223021202ac019808b0212017c43983df03e20114194842d0af206da0c1c041121d042602f82c9187213ec009838d040607bc1ab8376817b01141178233048600b44ee405f80be21e40ce805f0156017c43580330116017c0f88871017a1e7c4c7810710e62074678824f106502f6045805f02121fe431180410cb62f242de892b168e315c4e580bd146e0ffc3988cf4821310e402f83e10121017e0ce808b0c6a04243e48887114a017c0c18485135e29da0c1c08b059230e40fa41098116) (q (ReplayFast.packedGroup 6 0x2b7c00d8aef19a6209a047c041113e213c2bc8220808f01a411986050ef225040208b2b00d208cc302877b133a222c119876f1049010e00382bf0c56079c73789d6806b00cc01a842d04d2033c11988c10ef2250402383e100860242023c033011e001c16487b90c56010c260834303de188c0208046806b00d405a83e10872024205ac0b5019f001c16480b908e102d601a8033046618143bc80b39282023e3fc832c806b001c01a8dc70f8a10e40474035806a01561f08042806b188c11986050ef2250400382af0c56010421c83df059211cc01a834303de011e4958b4700ae133c53a829080870f7c21c8121196100de1f0806a8067001c01b803300861eac65285eb112610cc11d882c808700cc01b842d008e224c219882d00aa210c00382b910ae22ac2cd83f50c4a010c2824055816a001a023c033000e1a4c25b806510f100ce1a38033000e1a4c026804702d6098405b89cd0f2e13cc0de812a808f00dc0238033009a001c0148393007e0152026c3c3000d011e0238032807f299c0594033807e086c01b8033009a08cc02a823317461dec4cc842d000e010416b83050133034c446404d800e1a4c014826d02d614f2019c037085a001c34984b707be0194209834b0065010e00382af02d61a4c1d28327047e35b42db83d503461b4201fc037008600fc119804d00a901d6127882680ab010443981a110da23041f98cbe809b10b40208007055e066c21982d707ba01344138cbf1181013600380df03bd010e01b803f046610b425b83df08260d2c02180cf174626bc0264043896e001c349841d046a193a01fc0070d260afc31b8043005100de1a3803f00f600da01fc037000e00fc1e1821a807f00dc00380410c021de44a08aa500ea136c0208aa5168204dc108830d05b500de02a88ab0b3615e401b803f0466295a01fc03f10f1015601b8041013208cc302877b06522234439862100aa001c1578693074a2e52069c19b1991026601b803f10e600dc01f809917aa1dec43683dd0132188c20740438086077a067c57706fd00fe0038693007e019205ac0df066d02660038387074a1a8203dc007072621e203ac3a5000e1a4c7938065000d01ae5528aef099e0bf201fc4bd000e1a4c01f840c806f001c1138037000e1a4c25b80650a0a01041ef807b086e1ca4209834b00d61ba416489370f721afc2db8797000a2dfc0df8c6705d20cd4670822f084a0dcc267877b0ef226644a08a5d034901ae21b807b07be12dc0038ccd0bbe026405a8902808f10dc1ef872900f612dc00389370f2e00140c6828102560b2449586bf16fe338201bc007044e12dc1ef843708260d2c003869300ca00ce0198233094d00ce25b83df086e104c1a580070d26019428486a1199a17b405a84711812129a003c0370066001c023829c800f00dc019806b00d21bec003406b800e033c3428378806f00dc05580cf01a6189c00382f703d60be4035834100e901ae003806b0a822d642c18c3281a700dc0558037019e01ac0228013006604c41ee823301a6121c00380d9137e01fc073c6fb0249036601980cf002601ac0228007006e058c098823301a6121c06c87430eca1c440b18013090e19bc01c83dd020e1404114870f00460f3c28c85110622133c2ed85bd020103660038541006e033c0358013006604c41ee8627129210041a58ad103de08a4197838d0b5e074a069c037019e05a43428237000d00de067801300d6011410686050ef6051c01b40bb87ba274a01bc0cf0c4e00c4019887b008e01ac0678045041a18143bd899d000e189c1b0804510ba21ec1068541002621b405d83db15da1c04114870f006e034c09485831d5500de2bb8359006e0dda069c013111618143c187470ef2239c3c08b1b0082034c26883cd0b82145c2ee830f0425034e44586050ef61d6c00980d301b214cc37d882081b3122401140d38026189426784650d020d542de83150b2d02ee1068d050c09001e067806b0066011c00380bb026201a4022811b02c606cc127816d0436075c07340bd8072283205dc0cf000e058c03580bb017a02aa05dc0cf008e001c019806b008a04c405d86d30e86004c0b48131090e0f740b1810701a6086c12780bf024a05cc26780d8820f020414d89be81a705a40098131090e19bc388811b07ba168c01140bb802605a44a48d17024a046c4cc80390a96093c10d409d8c4a1042003c06b008e07c40678013013a18940c18047006601a412780cf00d601144468837000e163a04ec0cf002618940678013017601ac02383dd013902ee0198f24813b07c40aa405f89d2107a023c0cf008e189c342805f19d101ae03580bb00d602ac067862700660ad40698107013a341c324410783ce061473840d3849e02fc27c842b08ee192205dc22d015501ae067803301a601ac05d89f500d102ee21680cf0c4e1a146758c8506be0a2c17f83d5023d01ae06980cf0c4e00cc0358c0300d20b3c2c1867115a101ae069842d00d600cc103803301a6041c11e80cf0026189405d818387ba10bc0c1889e817700cc0698107047a22340038a7880d7033c313868508f613a4675828b0f8e02ec211806b038a070c18085c50d8d077612c817b06da262414240d381a6127c067413383ca096446640d381a604cc3028ef1059e08e2099c0cf00260774069803310da) (ReplayFast.packedGroup 6 0x194055401b800e0f0c004801b087e093c39382050b161f5427384eb06fe015c03889e702fd006e00480070462007c00d402194d602aa00fc0090065006e00d8233003e002409881590f9218842df80070b0a15040c785a10ac615842d88048803700243e480070042002400d8033808e02aa00dc009003e04bc11980090262046c3e4862102d2093c2c58125017e01fc01983870036099c1de8ecf0be202ac00382e31751006e034842b014a015c0f1837b15be2bbc00d875d0daa031a019c3dd153100861e181d4803f0024003801f0f520704048401f849e00241ef800708720b242c5892b00e61ee41a880570bd20a5405540098012002e00180068013002400f800b0a8202fc04c8878803f00cc004801f1372129200fc009000e002c010882d04da007a010c009006600d4452401f877621e2005c00b001201ea005c0210012215c00382330106024c1c3800b108621e465082af0ef626742c181fb00f2007c57081ed06b9007e15e8007055e25dc323816501ea049a005c009000e020c13b8093070e00842a085850f86247c16182c702ca19541ca8263003e21e41c383a9078a002a049c0830182002411980330c6a03443128041112626e405d4083806600244528857105a31943bd899d10d2020c72e88928107088c010c009006622ac01089b90125008604189650041024e2cd80cc810700cc00488a5105a00d621a84a48043002445585791a3e06e2004c007006a002401080930a82371404184550111024e004802100b2001a02ac00704da39ac2d783d1032900860108009006a0e5411d402180aa00cc0108093008e0a7405a409380aa00841198093101210bc2df815d106d024e119805500660104010862311160b6441d4021849e00260048035012600842a08583036e027c1ac8192804300cc0108069012602b405ac871184e20ca056c0470011024e0048b590069008600480350066001c01082eb010a0f4c1c3404d8f2e044a010c035012600d402080ad009a008401f8365165610e43cf8375131e15dc30140ad801200d401983df10e218ac17c40a9870e001c15f87770086079c191829101ea1dd44bb82c70329002600482d3006902161628007057e021432a40998c56373a049c3e1192901561118034801300d40038009057e024a005c007055e0e1c1f6824709bd002602a82330066013403486050ef2250439b804d046600cc03486050ef2250401a8585000e06dc1ca800b02f20b1c04c8847055e06540f78a9312ee002424e4099806600d403486050ef225040db8395070e1dec4ce81f703f60a6403c865512ee04ec04c400b872a0e1c2a0856113be16c4163800b00ae0266226842a80ab00cc427882504660134034871b111501360a18035806a1ea401a800700aa095c2ef81e5057e00cc020804d043602641348827107a0954304877912822d0416882bb044a07246aa4099806600d402a81e5011e207443884350651023e3da800680ab00d4003808f00aa29ac4394055800e00d40478261008216fc02a85050b3602b432d88e5099e0b4422389ce811f00d410880330082001c18680a90132227c4138851111a2dac3bc89410c422a945a0863f011d02a60198041013209a44138851142602763bc894106c50266026803f0fe9013602680348123001c12f84391a16045c1a1408f89b20b6a02ac035008f0e4c0034035808e21cc01a800700b2011c01a8033046623043bc894110e20cb4269805510da10bc793405587c210f40484047800e00d402c804710c600cc44f8ec5006a0304020823300aa086c68d86ef0ef2136426b88e7015101560608074808f00d40198007008e01642bc80070466346c3bd89991e46015404c808f0c42034c709408f8ef225043bd82330af2010404e811080ab15e41198d1b0ef626641f88cc700a9011e01a800700b215e40038033008208cc460877b0ef21d6c4a080b5008e066c04782431089023e01988c10ef6266404780b50c42034e460877b0ef2250431f8b1101a5011e3158041008d02d6460877b13321de44a08737011d00de020842f0ef225043bd84d3016900d601b8873006600dc01a8c0911821de44a08871065a136426985050c7e1dec069c3450e4603ba05ac623090e2c441d5898302a500de01b862b006a302410d80330082001c0698ec504d218243bc8941016a2cfa069c037000e18ac01a8c09008223043bc894101972d0405ac2d10359023e72188dc80ab23043bc89410ef61d6c020883b0c422a945778a730c7e134c4844037806a086c68d877b133226746048007006e026402a882710a232d441e4055843601041218e3b14f100de01a821b1a361dec4cc877912821d6c01b404787c20e24035403780663c8c10d80371d8a09a45988054806f0f7c0198f230c56010439b8036806b023c019803500d22d943bc8941065a21c426984cf008e0e541c38007076610ac1f183d10196087a047c007008e09ac01a8042808f00cc01a8069046618143bd87790f061d6c4a086d7008e0cb44388847099e134c1c380b510d9011e3108033046600d40348605000e066c047877b0ef2250454984d7008e0104069893510a205bc07786df0781034e019803500d208cc302877b0ef225043c1800703362a4c26780470c561b5c3ad80b5872a08cc034858b0856029402b81e306f6)))) (q (q (ReplayFast.packedGroup 6 0x2401e8013010622a4038889f091601142ce8a2d127a1e444c78c65012501ce0018db080e300f4383801a807b00f44558003041622c201ec01b00e601ec01e80410b1626bc495843906a22b642338070807b00f400e408380060c6a03dc21b0c06102c00d40498ef61de44cc875b1282000c454842115de2a945a083b9071e04dc308403d808e010401e807b01060124489889e8093002402085130af20dbc4608075091612543c0877910fe2c6c4a088e710e2083c008804910c1020e004821b0c061dec4b6894d0416002430187830e8e1de44a0877b00ea010444f820f0916134c23e8d5704f2173c28a407b800600f414488a31c2211f203ac0090b56124c49e403d803601cc03a803c80ab0f7c02a40758b16112c02083df168e0efc2678407097201c456c40738006006c02088a9013a230202ac93707d500f600480470436180c482877b0f0a25b43568073129a03a402a8cd9007a22046db812d09263a6202ac603120a0c340018779128201046d88aa51682015426e82da80e7000c454821b0c061dec4cc8ee280e312141d340558006002445480410ef61de44b6894111ce253431c81b109263a6426d8980808f000c42a820b10a100ce24984950545007e004836f0b4e23043bd896d0c76043c3bc89410af2010448284930546076c0b083548037000c004801b0262051408d801f02d204bc01981630ed224e4092824f02d900ce00180090036046c0a285a7003e04c40b484990c721e445ff812f0066086c1e18159049e1142019c0090006006c0a2811b0b4e007c098816909322ca200fc01f046608bc00d812f0066086c0c581b30dca02aa019c003003e08cc00d80f90066006c0d9812e8067006c3e48233023600cc098402d855618bc055401f8006002400d811b028a169c098812f003e004c24786390f222ffc016821b01460aac0b18e69024a06d408c402d8006002400d811b028a169c098801f0e16004a00fc01b008e086c0c4801f039e00b452c843f052d007e00d87c90262046c00f87910a6a007200fc003028a169c00f40478006006c3e4811b028a169c02381d91649011e00d811b0262011c37e87650f3a0152024c1350091015600180090f9205142d3812f0066073c0ac813500e20124593800908de083a024c009073e09e44d08cce8067000c0a285a7009201543c88751006501560018009028a169c31d80ab0532002a024cb271485011e00d80bd023500ce0018a0b0289006e00480030092000c004801b006622a46b7889f10a210bc77c8881008e000c00480728067000c00d8055006607c4023c2330496004419d4033803601540198579008d0156001800910aa213c24c8b068037000c004801b0093212c44688910a26169c43d858f1bfa20da00dc05500922144106807b0436006c5b5807480f7180c00dc01b0ef5012602a807b00920024001820d0a260dbc6f0801c8093000c004805500f608340208289009101ee02a807b010308cc08e814b182d01ee001885506de23043bd899900f501560018009008202040098055115236c422b405f88b2017a02ac081008a07e402a822f04662e3c12540558102004c042800305120152040c0030102021c04188a91156023c431807101222e8c5b5809380ea086a048c003001222a4020877b0ef225b44a088e708de06c41078e9904f2196c26d801c811f023c21987a9104d023e00188a90c0a1dec4b6801d1b62290a043c23304960044696818b0a8a06a42144083803a0f740418085891e0dba041c009000601041448d64810321440408233065210cc6c988188103000c428885506de123c00e407b86520fec1814073915235bc44f8a25175500ce034842f049e00cc41d407180120a84251808103f9019600482a112e2043452640558012004c1ee8e5a803725b400d4049827a180a023c00903e9010e00487728067002402083d6805f000c43b401f948600761db82648037000c00488811c1e22a2005c1eb05c20a3a004c0870007002402080030016073c0f2808f0155000e00580030012073c2a08ca90b063abc1e4800781e623d2001c007000600240e7804102b60024020801b0262002c1ef81cf1396045200dc009008204bc00d816d0236086c01c89f88013001c00e80090d260de40214009800e007434980090066002408d8131000e007400f84490f91007e004801b02da331c3a68759003a1884577837b003e0f740cb401f8036286c0b6401d803e007401780850c56010e00480aa805f007c0058007003600bc1c38009043600e408d87c9008602aa017c009023600e40b4801b0f92134c10d8b82803b00240558009005e04c40b4801f003a1f2438280eb008e015405440478c42121c2698cad19c500be004801d001200e408d801f0f9200bc1c380ab0036086c00380439456032a017c0090c4204c40b48007003e0afc24384d301562a940f38202803f002400e802f0446007a017c0090036046c3e4801f0072086c5158362803f007c017801b05a500be0048131005e004c1ee80130012046c00d816d0c4a286a017c009026204bc00f8159003608cc3e48621007205b408d8169043616fc6638a2b005e2c443ab87650df207ec0408ce4806b188c05d401d8462001a00dc00700360afc01a80cf087238a400e40358012001c00d826b0032010c0554033896e) (ReplayFast.packedGroup 6 0x19a052c0010d1a095c1768199066a0a6403f4081892a011203fce0d0c0501ee517860480e30f741c5406d8082246404f406593ea0002031c59d19ce049a023c77b12da00c2022c009054500ae4e6802a807f15dc0e3403d98e2000201cc3d3000100de58c8000805b0f9c6774021997a180a004c1f300030004004812f02c6008411981910285008600480bd000200e2004c001010200240008045008e0084111884b0afe20bc2a08857109202d46968ca9049e192c2de881916d2250c54540218012180c3c08b1b004220bc00480011092011405a859d126a29ea010c0090002011402388570c061de44a080b516b2192c5b485bd061100260048021013e0004106803d005a024c00980370afe021412783470152038404c40378012008404f802d0126004c1ee8001041a0342016c02d00120004106803d0cb200dc2bf8085049e0d1c0524037801200b4063800101760834062402d8012008404f8001041a00f42a08041006e180c01680930ee2004a01bc57f1a5a0212016c001041a00fa004c0090002083401e85410b063bf4302842d017e117a010c001041a088c01e40098002083401e80090afe20d4111887b004204f4127881e8043000400988870042216c106803d0012088c43d857f106a0104127801d103e21fc0968b6a80430004106803d001215fc5ac88348013000410686030ef625b40108037000200b442d820d0c061dec4b6802110f603bc3bc88e712821e0458d80650082004c443812100120432016c001041a180c3bd896d004200b401bc11515fd00b6000820d10d60e140f5832500790086000820d0c061dec435896d007a00b4010885b006e221c000816707be1c04114806317ce2bfc5f6870f071a21fc242829905be01b2010c001041a0084435402d8002083401e86030ef621ac4b6877911ce25040098147110e216c09080e9002e21fa010c001007a036c0a38887003716fc2ce80708003006c11980010042051412e4021803608cc00080208037000400d802d0036004c000812f017a05a4078848b0b3a2f343c8872d00f604c41ee8a1901cd01ee11180f0803701fc03d81cf069a01ec0e7807f00021f2405e801b0236111449b85a70f2e02ac008821b0a962c9447f82990f262d54242813680ef01dc098407b80fe00043e480bd01a616fc03d879d09aa34d2069c01d00ff00040b480bd022604c409a87c9025e1bec092806900fe16740698a168227088c09a40d382761e4203ac2ab0bd609ca01fc1530079000603a822f046600fc0008b590316006c49b8797022617c452c4075807a0d1c00040378c0601943bc80231282239c0694017876e2d1a000c037002601d4119803d002e02d404c814d025202a4000877b129205620a6c075029900de00b8075006e029609480010ef2239c4a080ed046600f40638041014900de03a8233002e031c076803d0132088c11d824f013e0e540428037194101d600b8099016a01d4054824d18ca00f43bd894902aa004c0accd170446027a0aac017016a01d405480ed049a00f45ac80850afe054e65480070b7a0ffa03ac01714d600ba00bc01702a601d4119803d0026088c03486050ef625b42ce8031979a2b8c247888a802f01d41768017006217b450e824b06d200f20a9c7a9029b08cc0a64147870a1504218407580ea051c01f8232828f00f40a38779128200f4020807501da32a42de8d35099e001c169414d8df600f2004c2790012313a03ac075046600440a5828280eb00f40768075028f1814111835280eb00f402087791282239c052807481d30e04074839f1bba083a052cca90b7a02fc10b8d35014a0bba03ac77b12da2d644308859044639b40cd4023920a01d4011410d81de043413c8146827b0f7409e40ef821a03bc1074147841e132c00485dc828b299c124812e828709140b6814b024900fe1258d93007d0506245888a827b123c4cf413b97fe263c0fd843a801b0bd4006412d8ef61de44b689410702377409681da826f0a3463a8d1c81e304d400d80f108f2086a078c03d026a03c40094135807a04d405e803983b2058c09780390a361f6a09ac03d0f92046c05e801b07be04d42bb821b06a224ac5a3824f078610e42a285bf13c22a8c26781cf082e12144d24135807a02f408d85a70f9205a4097801b015604d40b68b2505320a8407885bf198e28ac1c28999168a1d940ac892119c904d608d80ab017a1f2400881cf1a060d8a096c921039634d426b8354801300241e040778012115a001c00300ed04ae00184088253000c16e40f1800603c206dc00301b5005600480148003000c0004127801224f2076c00301d9048600481b0823f000c567411d8006384208cc0031a6d045e0048970822b000c6f0411180120cfa086c00908dd041e001833a8203000c19c40f980063baa07ac003051103ce0018e7281df002454340eb8006301a074c0090c7d037e0048c4481b300244fd40d3801204d2068c0091cb5033e00485e6819b000c0ba40cb80060532063c00310cd02f600181448177000c44240b580062152056c003028102a6001882a813f000c44840998006228a049c0031161024600182ca811f000c4544087800616ca042c0031081020e00188a9179a227a03dc0090b3a25b43ad8a2d0b2e118c3b9407180122e8c597893d0ef611844dd403d8006)) (q (ReplayFast.packedGroup 6 0xe37d8003005e005c3d4807301b900be0038063070a0c94017403d807a044a017c7a900e600bc06ec24f0073006445e80ee805f000c6b78579090a006400980dd000e0e143d48041072a093c45e8ba30ef61de43ad894100d5000e0178003007100be01c87a9003200bc45e821b0c061dec4cc896d00e6237404140398072001a00fc063070a0e242fa40098012007a000c4f90001048e0918000825f39bc000412d86e20002095cdf9000104960e8800081af035c000400380060002007c00f0001048613e8000823f0ab4000411588ba0002089c8cd000104464ff80008187030c000410f8d960002086c2cd0001041e5e3800082071a9400040f788ea0002079c1e9000103c63d3800081d70c84000402980520002073c2a70001039610e800081c311c400040d59b8e0002069ce2b0001034675380008173382c00040b78742000205acd7b000102be3d88000814b2b4c00040a18566000204dcbe50001025e6878000812b302c000408995360002043cb0f000101c612b800080d3025c000406783ca0002032c2090001018e0f3800080bf0ac4000405b8552000202cc17b00010136135800080970964000403d84e20002015c0070002096c0f38989185e02dc006802a807300041c280970712114c1da841907ca0f9c1ab827e805f000400c800703ce021a005c0010552002a00cc00700320096235800080430024449888d0096007a00cc0010032001c02c800104da0aa417082b3015e057c5a2828d070a1edc07f8088800f0004003802f004200e418c80fd004a05ec71580eb03ba07340004025809a001c0108039012200942bc85a7012a00f2012c001004a00840038039012200bc07e809b00e62752026c0390042001c05d8253015100f601780131dca039a012c42d000e008401c80fd063200bc000819d09f636446b580248073001c010803d00020b3c0038021007200f60178065117900e60038021007202c4017806710e6169c02f8001000e0084058802f0026039410c8046807301940174021805e001c01e805b1812008401c8001000e08bc017803d00b6302405a804c80730004003805b007a08bc6048039009b00bc01e800700b630240108007007a016c038802f181202cc009822f00c6122c787806909f6013202dc007007a016c13d403d814200f2023c0470c010286000802f03ca287a02dc0010d4e00be02d802f0141016e0008007005e016c05c80fc80cf0b042bc8f3080b700bc0a580a4805f00bc02d806680eb20dc12a882080cf001c03a881c80b700bc00387a904f5012e0d788368073079460585d9007200b2017c02f007b0064033402f800200bc068803d005200043d882d102660794174804b0316010402d858b07aa01cc5b8831d0ae616f42aa853b0202121440a8f0f115500f601e802e81a300040258937005d03261898600805f000409f83c3020e00042c580bf087200bc1a881ab141e11c2062c0c7048202a200cc019000102e63d88d7b02a20c1c4f3404d8002079402640b3810a095405440b1817608f406340a588fe001a050c33d000d0256241887b0866207a048c82704a62202046c0d5110d021e04a800080eb09544194071907a09544134067800e2074120885880c720ec12a8824805f02e40004007800e00ba02ec00104d62332010c1f9143e0082028c00108f2093c014402382c2008a010c0010d1a0082019c59900e1008612b82ed00ce07845fd4017891e0502003c0010042001c00982230df608740588604800f000401085830a8232a475780510792001c27e81e9002e04ac56840178042005c2a085831d5e32a41e480070b7a00741ca80ed11f61ff4088402180660174010821b0002093c014808680bb00cc009870708f2086c03140338066005c03a805d030e22e407680b30f1501760008075025600cc00b843901720f7c02e8123156e0caa03ac59d003a03b4050805d80662d1c267832d0f3e263c79486028067005c019805d0b3a018410d8e4f024d018600081e504b2162c0da8b871af600a408184671afa1b0202ec0010066005c0c383951172315c3c880291ded00ce019812b01d100ce00b80330436180c2058878806700040f282590b16125c4618d9d041205dc08f80c90121005e01980170446031407080008067005c03080330002017401480130b3a01d40694087802602fc2ce827301a500ce004801700260c34043821b0c061dec4b6807f00662bfa043c479002d01860048001002603dc04d806500c2029401480d280c300040f282571a7a26ca00bc001002e021c09f82d30002021c09f85830a8203cc14385d913d61ea478240178002018400b80290c0a1dec4b6808d1a4221b2046c001002e018404680d101c304fc16940d1800200a400e80d0811b000412b808d0002005c03080290c0a1dec4b68bed0532038402dc58b00b5005e2ce8017025603a40008223087202e41ef81231962106424283ad024e11c410d40e9800207944e58a02802f088c18680171e5203a2077c21b024d0156225805481d3180c3bd896d01da20440938b89021e21c443985ad008902360468ae080c3000402c81e500c203a4000858315c20df42b040e98002006410d860301c21dea073ce4f15c5038641981bb10e5034e023860481a318143bd896d1171016e02d8000818b000412b80b586da) (q (ReplayFast.packedGroup 6 0x2200dc003023608ac3e44017816a02bc00d893107922d1a006c0030012005c09883850016058c1ca800d02da006c1cb8170801b001c001811b0f9216fc740876512da00746b4816880170024006800a8037000c10a80ae8017000c00580aa803316740034001870a00044954017870a007c01b854507ce0f9407d80d100750056001800700c604c424c8a11102900463cf8463019d003e02587e5084d002600180aa800f02f4001c007000600242bb800f01ea15fc0728541010a025c0448059010e00541d78115016e0d2c04f80a500f218143bd812f129210141c2400f801215dc0018011003203942a08025001e0c64302877b129225b400d848f00662b8a007c00300220064007804918120c3401280e50c0a1dec4a4896d0036123c48e801707f900960078011020a002200dc02f0031003e00780198022086c00440118006001c008862f003601640738087002a0ebc00c401b8022004c0048003004a00a415b848f0072006c03d402588f200460088015000e01640738087075e02dc00180e501122d64778877b12da02942cc812f070a0d1c0184015800e01640738087075e049405b40118012000c020859d002a00a4008801b00c218143bc89410af2022a00dc009000615e404840118012005415b80030052001c026801116ca1dec4b68aff091e0e1400d4015802a00b401280090aee000c003806307be10e44958b4708be015c0a485e91dae06040294025801215dc46180e8802b00242bb800700c6016c06a804d021e038404a8015033a03c41858ee701960bc44678383034e0f6200bcae3192e042c00b401b800e016c0018063025e019200cc0a5025e02da007c03f0013000c00480a9008e027c2198007001e036c062806d00250026003800f0c5e006400d80db000636a43bd896d17da0a640048063025e035a010c0bf01ed0066003800f01b6006c00180fd000e003c317800900c6280c1ef8121020e106c06b84850031006e0038025001f006c023800f0012000c06280a9013e10cc0498041006a00ba007c003003602a4023809f0866024c004800700c601045ac8049010a02cc05d86070f021de458d894103ae04745a08aa51a1a0e640ff820f001e00aa00dc0090006001c031801b045e00840898c0900920c62010c01b045e0024001800700c600840898c09008a0c62010c009004208bc0048003000e0c6407e805901a604ac04d810705320d9c1f38caf17de0322010c007070a000c02d8089168a302200dc6030ef625b40108047003634844494049800e016c00182e102223904146404784460022022c06300ba016c03882e101420444086897d1c0235546ef8333051a04e407f4021805e002200cc299022d005e1cd8044801f0f74219807c8013000c00480a9001e027c2198100801f001c00780190e0e02b400b40198012023c00180a9001e02ec12988c10ef225043c08b1b0082024c039811d1682006407c400f800e009400480030082024c0078021010a02cc04e8ca08043023c0038023085a0ca2007c0090126008408e800e8047018c1f480e08043002400180070082004c04980230042021405980491941008e00480130126000c020812900921802010c39d00c603840be842d0201006616880af0231003e004800302522cc404c40098b3a000c00780290012001c3178013008e0aac06d80fd024e123c792400f8012001c2ce80db0006003c07e8127090a18bc03180190246347200cc0090026001c2ce80db0006003c00c8da8801f001c01280098006003c01486010ef625b40108aff0046123c00440238006003c01486010ef625b457f877912821d6c003838500820e5400e848501da01ac6b7400980ea224c004888c8043000c00780290c021de44a080410042008c0458003001e00a44bd40238006003c01486010ef625b4003830d0336008c5f640218006003c01486010ef225040038011016a02bc16889310b3a16f4637808d00c1003e007802d0b3a000c0038021061a00346048127007a01fa010c3df001e00b42ce8003019a0c64093807f090a12542498045004210dc68e841301d632cc776836b00a9008601080ec801b018c02d80a100e20b844be800d02ad003e016859d0006001c02083df00be003c07e8da9024e1dec3bc8485091626644a0808b0a920d2c209804f086e2292027c0031b521de44a089af0659003e1ef806300b60134070810f01e20194773835b0692368c0cf83830746068c2e5817d0666013c21b800e80bf00b42ce800700c6010402580b5015e1f9400682d1000a24dc49880ed0b7a01bc5b48d03113d00b60038385000603a4495802d014a000201bc389070a00dc776854501f6029a01ec493010100e6012800680472bfc25184a1008900663bd899912da152c041401581aa047a001c00700c6000c00a80f50afe00f404240158072008c00180190f5202c405d80c1000e018c02086030ef2263c4a0803d010a075c00a862f15a100e6011802f800e018c015c3850649005606380bb012604644a38014804701cc00c80030f5202c4301877b141a023a001c6fb0005008630187791282010401140038006110c003802f00be00ac039824f0072123c01084e90526053a015c02b0005017e001844305ad00be001800700c601a406186b501c6121402f810300e600e200bc62f0cc1) (ReplayFast.packedGroup 4 0x8003001215040104003800600040058007001e046c00680a3043602fc009847900a2171c2e481310c9200141ee848f08562bfc2e689e10f260d2c332875f06f6037a006c0070006002c08d800d002204c2006c00113661724006400f800616f400780a30027000410d8577017e2ccc1028a8d085603cc6ef86790d0202b418f832300c9003e00180070016003c098811b0023123c4a58afe801f00042de800f0b7a00360008003000e002c08d800d0e0e0d2c0b4848b01b1003e309821a801b000438386130259002e00980018006006400380010016073c03b82230006006400380010016073c3e485bf023600341008109102a00445dc400d8006001c00c80ab0236002c0e787c90b7e000403781690896008c10d894b000e000c000830d02362c8c01e8bec800300241c2800100c60c92000c003000e006400581cf0f9216fc08d800102c60804084881517721e7c3ce83910ea225b45f6829f004e1c74021855107ee0d3a000c003003202ac02d87c90016073c1c285bf0002005400e81688003000c055805b001602e4000400b8006019c00580a315a1002e00c8007000600243e485bf0016058c006801b015e0b4400b813114861e2c4a085e109a6003c0b440178006002c0b1801b002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477709 : (runProg 6 (evenMask 217) (s2477709,get4 s2477709 0) p2477709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h17 h21 h53 h56 h58 h64 h100 h107 h115 h120 h122 h123
  have u17 := posOk (f:=f) (i:=17) ((cell (p:=z) (x:=16) (s:=0) (by decide) (by decide)).mpr h17)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u17 (R u1 Z6 1) 17)
  have u3 := (R u17 (R u1 Z10 1) 17)
  have u9 := (R u17 (R u1 Z15 1) 17)
  have u33 := (R u17 (R u1 Z17 1) 17)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u81 := (R u17 Z792 17)
  have u18 := (R u21 (R u17 (R u1 Z798 1) 17) 21)
  have u19 := (R u21 (R u17 (R u1 Z804 1) 17) 21)
  have u25 := (R u21 (R u17 (R u1 Z809 1) 17) 21)
  have u49 := (R u21 (R u17 (R u1 Z811 1) 17) 21)
  have u85 := (R u21 Z1004 21)
  have u22 := (R u53 (R u21 (R u17 Z1011 17) 21) 53)
  have u23 := (R u53 (R u21 (R u17 Z1017 17) 21) 53)
  have u29 := (R u53 (R u21 (R u17 Z1022 17) 21) 53)
  have u99 := (R u115 (R u107 (R u100 Z1780 100) 107) 115)
  have u36 := (R u100 Z1799 100)
  have u43 := (R u107 Z2170 107)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477709 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3998,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1309,(R Z2138 u58 58),(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z440,Z4095,Z440,Z440⟩,Z1425,Z2327,(R Z3263 u123 123)⟩,⟨(R u6 Z635 6),Z1581,Z2435,Z3579⟩,⟨(R Z894 u81 81),(R (R Z1874 u5 5) u33 33),(R u115 Z2675 115),Z3862⟩⟩,⟨⟨⟨Z188,Z4021,Z188,Z188⟩,Z1362,(R u107 Z2203 107),(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z472,Z4144,Z472,Z472⟩,Z1500,Z2346,Z3320⟩,⟨(R u70 Z676 70),Z1619,Z2465,Z3663⟩,⟨Z982,(R u70 Z1938 70),(R u53 Z2758 53),Z3884⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),Z4046,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u23 23)⟩,Z1385,(R u107 Z2255 107),Z3186⟩,⟨Z527,Z1522,Z2374,Z3382⟩,⟨(R u71 Z723 71),(R u65 Z1675 65),(R u121 (R u115 Z2516 115) 121),Z3758⟩,⟨(R u70 Z1100 70),(R u71 Z1993 71),(R u56 (R u53 Z2809 53) 56),Z3934⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4069,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1407,Z2278,(R Z3235 u64 64)⟩,⟨Z575,Z1561,(R u107 Z2409 107),Z3469⟩,⟨Z772,(R u100 Z1730 100),(R Z2589 u122 122),Z3823⟩,⟨(R Z1212 u120 120),(R u121 Z2096 121),(R u57 Z2919 57),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4002,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1318 u122 122),(R Z2143 u58 58),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨Z450,Z4114,Z450,Z450⟩,Z1460,Z2331,Z3296⟩,⟨(R u6 Z648 6),Z1585,Z2446,Z3610⟩,⟨(R u115 Z931 115),Z1889,(R u115 Z2682 115),Z3868⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4029,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1372 u123 123),(R (R u107 (R Z2221 u99 99) 107) u123 123),(R u121 Z3137 121)⟩,⟨⟨(R (R (R Z496 u3 3) u9 9) u43 43),Z4151,(R (R (R Z496 u3 3) u9 9) u43 43),(R (R (R Z496 u3 3) u9 9) u43 43)⟩,Z1508,Z2358,Z3335⟩,⟨Z686,Z1624,Z2469,Z3707⟩,⟨Z990,(R u70 Z1946 70),(R u56 Z2765 56),Z3901⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4050,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1389,(R u107 Z2259 107),Z3199⟩,⟨Z553,Z1528,Z2379,Z3388⟩,⟨(R u71 Z730 71),(R Z1687 u99 99),(R (R Z2562 u49 49) u58 58),Z3763⟩,⟨(R u71 Z1142 71),(R u71 Z2004 71),(R u115 Z2850 115),Z3944⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4076,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1411,Z2297,Z3240⟩,⟨Z579,Z1565,(R u107 Z2414 107),Z3514⟩,⟨Z781,Z1744,(R u115 Z2624 115),Z3829⟩,⟨(R u121 Z1252 121),(R u121 (R u107 Z2104 107) 121),(R u121 Z2939 121),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4012,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1322,Z2161,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z457,Z4121,Z457,Z457⟩,Z1477,Z2336,Z3303⟩,⟨Z656,Z1601,(R Z2456 u64 64),Z3615⟩,⟨Z951,(R u6 Z1914 6),(R u100 Z2689 100),Z3876⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4033,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1376,Z2236,(R u121 Z3150 121)⟩,⟨⟨(R u107 Z504 107),Z4167,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1512,Z2363,Z3351⟩,⟨(R u7 Z700 7),Z1629,Z2476,Z3713⟩,⟨Z998,(R u70 Z1951 70),Z2797,Z3908⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4056,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1393,(R u100 Z2263 100),(R Z3206 u122 122)⟩,⟨Z558,Z1534,Z2384,Z3432⟩,⟨Z746,(R (R (R Z1716 u2 2) u33 33) u36 36),(R (R (R Z2566 u18 18) u49 49) u58 58),Z3778⟩,⟨(R u71 Z1155 71),(R Z2033 u36 36),(R u56 Z2869 56),(R Z3952 u29 29)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z4082 u29 29),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1415,Z2306,Z3251⟩,⟨Z609,Z1570,(R u107 Z2419 107),Z3564⟩,⟨Z789,(R u100 (R Z1847 u99 99) 100),(R (R u115 (R Z2644 u99 99) 115) u123 123),Z3833⟩,⟨(R Z1263 u81 81),Z2117,(R u121 Z2943 121),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4016,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1347 u19 19),(R Z2167 u122 122),Z3105⟩,⟨⟨Z466,Z4137,Z466,Z466⟩,Z1481,Z2341,(R Z3312 u120 120)⟩,⟨(R u70 Z668 70),(R Z1613 u64 64),(R Z2461 u64 64),Z3632⟩,⟨Z978,(R u6 Z1921 6),Z2753,Z3880⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4039,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1380,(R u107 (R u100 Z2251 100) 107),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u107 Z513 107),Z1517,Z2368,Z3375⟩,⟨(R u71 Z714 71),Z1637,Z2484,Z3737⟩,⟨Z1003,(R u7 Z1973 7),(R (R Z2803 u117 117) u120 120),Z3918⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4063 u29 29),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1403,(R u100 Z2267 100),Z3211⟩,⟨Z566,Z1553,Z2392,Z3439⟩,⟨Z755,(R u100 Z1722 100),Z2577,Z3801⟩,⟨(R (R Z1184 u22 22) u23 23),(R Z2061 u120 120),(R u56 Z2882 56),Z3964⟩⟩,⟨⟨⟨Z421,(R Z4089 u29 29),Z421,Z421⟩,Z1419,Z2323,(R Z3258 u123 123)⟩,⟨Z622,Z1575,Z2424,Z3570⟩,⟨Z884,(R u100 Z1851 100),(R u56 Z2658 56),Z3858⟩,⟨(R (R Z1292 u25 25) u58 58),Z2126,(R u57 Z3003 57),Z3990⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3999,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1312,(R Z2140 u58 58),(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R (R Z442 u2 2) u9 9),Z4099,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,Z1426,Z2328,Z3291⟩,⟨(R u6 Z638 6),Z1582,Z2436,Z3598⟩,⟨(R Z895 u81 81),Z1879,(R u115 (R u100 Z2676 100) 115),Z3863⟩⟩,⟨⟨⟨(R u6 Z255 6),Z4023,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1365,(R (R u107 (R Z2217 u99 99) 107) u123 123),(R u57 Z3117 57)⟩,⟨⟨Z473,Z4145,Z473,Z473⟩,(R (R Z1502 u22 22) u29 29),Z2348,Z3328⟩,⟨(R u70 Z677 70),Z1620,Z2466,Z3670⟩,⟨Z983,(R u70 Z1940 70),(R u53 Z2759 53),Z3885⟩⟩,⟨⟨⟨(R u71 Z301 71),Z4047,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1386,(R u107 Z2256 107),Z3187⟩,⟨Z528,Z1523,Z2376,Z3384⟩,⟨(R u71 Z726 71),(R u65 Z1676 65),(R u121 Z2522 121),Z3759⟩,⟨(R u70 Z1102 70),(R u71 Z1994 71),(R u56 Z2814 56),Z3936⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4070,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1408,Z2281,(R Z3236 u64 64)⟩,⟨Z576,Z1562,Z2410,Z3509⟩,⟨Z775,(R u100 Z1731 100),(R Z2591 u122 122),Z3826⟩,⟨(R Z1213 u120 120),(R u121 Z2098 121),(R u57 Z2921 57),Z3979⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4009,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1319 u122 122),Z2154,Z3096⟩,⟨⟨Z451,Z4115,Z451,Z451⟩,Z1466,Z2332,Z3297⟩,⟨(R u6 Z650 6),Z1586,Z2448,Z3611⟩,⟨(R u115 Z933 115),(R (R Z1901 u69 69) u117 117),(R u115 (R u100 Z2683 100) 115),Z3873⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4030,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1373 u123 123),(R (R u107 (R Z2222 u99 99) 107) u123 123),(R u121 Z3138 121)⟩,⟨⟨(R (R (R Z500 u3 3) u9 9) u43 43),Z4152,(R (R (R Z500 u3 3) u9 9) u43 43),(R (R (R Z500 u3 3) u9 9) u43 43)⟩,Z1509,Z2360,Z3337⟩,⟨(R u7 Z688 7),Z1625,Z2470,Z3708⟩,⟨Z991,(R u70 Z1947 70),(R u56 Z2767 56),Z3902⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4052,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1390,(R u100 Z2260 100),Z3200⟩,⟨Z554,Z1531,Z2380,Z3390⟩,⟨(R u71 Z732 71),Z1693,(R (R (R Z2563 u18 18) u49 49) u58 58),Z3764⟩,⟨(R u71 Z1144 71),Z2011,(R (R Z2856 u117 117) u120 120),Z3946⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z4077 u29 29),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1412,Z2299,Z3245⟩,⟨Z580,Z1566,(R u107 Z2415 107),Z3515⟩,⟨Z784,(R u100 Z1837 100),(R u115 Z2627 115),Z3830⟩,⟨(R u121 Z1255 121),(R u121 (R u107 Z2106 107) 121),(R u121 Z2940 121),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4013,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1344 u19 19) u25 25),(R Z2164 u122 122),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z459,Z4122,Z459,Z459⟩,(R Z1478 u85 85),Z2337,Z3306⟩,⟨(R u70 Z661 70),(R Z1609 u64 64),(R Z2458 u64 64),Z3616⟩,⟨(R (R Z973 u18 18) u19 19),(R u6 Z1915 6),(R u100 Z2693 100),Z3877⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z4034 u29 29),(R u70 Z276 70),(R u70 Z276 70)⟩,Z1377,Z2239,(R Z3155 u117 117)⟩,⟨Z506,Z1513,Z2365,Z3353⟩,⟨(R u7 Z703 7),Z1634,Z2480,Z3715⟩,⟨Z999,(R u7 Z1962 7),(R (R Z2800 u117 117) u120 120),Z3910⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4060,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1394,(R u100 Z2264 100),(R Z3207 u122 122)⟩,⟨Z559,Z1540,Z2385,Z3433⟩,⟨Z749,(R (R Z1719 u2 2) u36 36),Z2568,Z3780⟩,⟨(R u71 Z1156 71),(R u100 Z2038 100),(R u56 Z2878 56),Z3954⟩⟩,⟨⟨⟨(R u65 Z411 65),(R Z4083 u29 29),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1416,Z2309,Z3252⟩,⟨Z612,Z1571,(R u107 Z2420 107),Z3566⟩,⟨Z790,(R u100 (R Z1848 u99 99) 100),(R (R u115 (R Z2645 u99 99) 115) u123 123),Z3835⟩,⟨Z1269,Z2119,(R u121 Z2944 121),(R Z3987 u29 29)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4017,Z141,Z141⟩,Z1353,(R Z2168 u122 122),(R u57 Z3106 57)⟩,⟨⟨Z468,Z4138,Z468,Z468⟩,Z1493,Z2342,(R Z3314 u120 120)⟩,⟨(R u70 Z670 70),Z1614,Z2462,Z3635⟩,⟨Z979,(R u6 Z1924 6),(R u56 (R u53 Z2754 53) 56),Z3881⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4040,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1381,(R u107 Z2252 107),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u107 Z516 107),Z1518,Z2369,Z3376⟩,⟨(R u71 Z717 71),Z1638,Z2485,Z3742⟩,⟨(R u70 Z1095 70),(R u7 Z1974 7),(R Z2804 u117 117),Z3922⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4064,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1404,Z2268,(R Z3232 u64 64)⟩,⟨Z568,(R (R Z1555 u23 23) u29 29),Z2396,Z3443⟩,⟨Z758,Z1724,Z2583,Z3803⟩,⟨Z1191,Z2064,(R (R u56 Z2883 56) u64 64),Z3966⟩⟩,⟨⟨⟨Z433,Z4091,Z433,Z433⟩,Z1420,Z2324,(R Z3259 u123 123)⟩,⟨Z625,Z1576,(R u107 Z2425 107),Z3572⟩,⟨Z886,Z1852,(R u56 Z2660 56),Z3859⟩,⟨(R (R (R Z1293 u18 18) u25 25) u58 58),Z2128,(R u57 Z3012 57),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4000,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1316,(R Z2141 u58 58),(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R (R Z446 u2 2) u9 9),Z4100,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,Z1427,Z2329,Z3293⟩,⟨(R u6 Z641 6),Z1583,Z2437,Z3602⟩,⟨(R Z896 u81 81),Z1880,(R u115 Z2677 115),Z3864⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4024,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1370 u123 123),(R (R u107 Z2219 107) u123 123),(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z474,Z4146,Z474,Z474⟩,(R (R Z1505 u22 22) u29 29),Z2354,Z3331⟩,⟨(R u70 Z679 70),Z1621,Z2467,Z3689⟩,⟨Z985,(R u70 Z1941 70),(R u53 Z2761 53),Z3886⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4048,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1387,(R u107 (R u100 Z2257 100) 107),Z3192⟩,⟨Z550,Z1525,Z2377,Z3385⟩,⟨(R u71 Z727 71),(R u65 Z1684 65),(R u121 (R u115 Z2528 115) 121),Z3760⟩,⟨(R u70 Z1103 70),(R u71 Z1999 71),(R u53 Z2820 53),Z3938⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4074,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1409,Z2287,Z3237⟩,⟨Z577,Z1563,Z2411,Z3510⟩,⟨Z777,(R u100 Z1733 100),(R Z2592 u122 122),Z3827⟩,⟨(R u121 Z1246 121),(R u121 Z2100 121),(R u57 Z2924 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4010,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1320 u122 122),Z2156,Z3097⟩,⟨⟨Z453,Z4116,Z453,Z453⟩,(R Z1475 u85 85),Z2333,Z3300⟩,⟨(R u6 Z651 6),Z1587,Z2450,Z3613⟩,⟨(R u115 Z942 115),(R (R Z1902 u69 69) u117 117),(R u100 Z2687 100),Z3874⟩⟩,⟨⟨⟨(R u70 Z273 70),Z4031,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1374 u123 123),Z2223,(R u121 Z3143 121)⟩,⟨⟨Z501,Z4165,Z501,Z501⟩,Z1510,Z2361,Z3339⟩,⟨(R u7 Z694 7),Z1626,Z2471,Z3710⟩,⟨Z992,(R u70 Z1949 70),Z2770,Z3904⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4054,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1391,Z2261,Z3204⟩,⟨Z555,Z1532,Z2381,Z3415⟩,⟨Z739,Z1710,(R (R Z2564 u18 18) u49 49),Z3775⟩,⟨(R u71 Z1146 71),(R u56 Z2019 56),(R u56 Z2860 56),Z3948⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z4079 u29 29),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1413,Z2303,Z3246⟩,⟨(R (R (R Z601 u5 5) u9 9) u29 29),Z1567,Z2416,Z3546⟩,⟨Z786,(R u100 Z1839 100),(R (R u115 (R Z2641 u99 99) 115) u123 123),Z3831⟩,⟨(R u121 Z1258 121),(R u121 Z2107 121),(R u121 Z2941 121),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4014,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1345 u25 25),Z2165,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z460,Z4132,Z460,Z460⟩,(R Z1479 u85 85),Z2339,Z3309⟩,⟨(R u70 Z664 70),(R Z1610 u64 64),(R Z2459 u64 64),Z3619⟩,⟨(R (R Z974 u18 18) u19 19),(R u6 Z1918 6),(R u53 Z2702 53),Z3878⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4035,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1378,Z2242,Z3158⟩,⟨(R u107 Z507 107),Z1514,Z2366,Z3372⟩,⟨(R u7 Z704 7),Z1635,Z2482,Z3733⟩,⟨Z1001,(R u7 Z1967 7),(R (R Z2801 u117 117) u120 120),(R Z3912 u29 29)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4061,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1395,Z2265,(R Z3209 u122 122)⟩,⟨Z561,Z1541,Z2386,Z3434⟩,⟨Z751,(R u100 Z1720 100),Z2570,Z3782⟩,⟨Z1163,(R u100 Z2042 100),(R (R u56 Z2880 56) u64 64),Z3958⟩⟩,⟨⟨⟨(R u65 Z412 65),(R Z4087 u29 29),(R u65 Z412 65),(R u65 Z412 65)⟩,Z1417,Z2317,Z3253⟩,⟨Z616,Z1572,(R u107 Z2421 107),Z3568⟩,⟨Z791,(R u100 (R Z1849 u99 99) 100),(R (R u115 (R Z2646 u99 99) 115) u123 123),Z3837⟩,⟨(R (R Z1290 u18 18) u25 25),Z2121,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3988 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u36 36),(R Z4018 u29 29),(R (R (R Z164 u2 2) u3 3) u36 36),(R (R (R Z164 u2 2) u3 3) u36 36)⟩,Z1354,(R Z2169 u122 122),(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z469,Z4139,Z469,Z469⟩,Z1494,Z2343,(R Z3315 u120 120)⟩,⟨(R u70 Z673 70),Z1616,Z2463,Z3641⟩,⟨Z980,(R u6 Z1925 6),(R u56 (R u53 Z2755 53) 56),Z3882⟩⟩,⟨⟨⟨(R u7 Z285 7),Z4041,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1382,(R u107 Z2253 107),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u107 Z519 107),Z1519,Z2371,Z3378⟩,⟨(R u71 Z720 71),Z1639,Z2486,Z3754⟩,⟨(R u70 Z1097 70),(R u7 Z1978 7),Z2806,Z3924⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4066,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1405,(R u100 Z2269 100),(R Z3233 u64 64)⟩,⟨Z569,(R Z1559 u23 23),Z2398,Z3446⟩,⟨Z761,Z1725,Z2586,Z3805⟩,⟨Z1194,(R u57 Z2070 57),(R (R u56 Z2884 56) u64 64),Z3974⟩⟩,⟨⟨⟨Z434,Z4093,Z434,Z434⟩,Z1421,Z2325,(R Z3260 u123 123)⟩,⟨(R Z627 u69 69),Z1578,(R u107 Z2427 107),Z3574⟩,⟨Z889,(R u53 Z1860 53),Z2662,Z3860⟩,⟨(R (R Z1295 u18 18) u58 58),Z2130,Z3052,Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4001,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1317 u122 122),(R Z2142 u58 58),(R Z3076 u58 58)⟩,⟨⟨Z448,Z4101,Z448,Z448⟩,Z1457,Z2330,Z3294⟩,⟨(R u6 Z647 6),Z1584,Z2439,Z3603⟩,⟨Z929,Z1883,(R u115 (R u100 Z2681 100) 115),Z3866⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),Z4025,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u22 22)⟩,(R Z1371 u123 123),(R (R u107 (R Z2220 u99 99) 107) u123 123),(R u121 Z3132 121)⟩,⟨⟨Z480,Z4150,Z480,Z480⟩,(R (R Z1506 u22 22) u29 29),Z2356,Z3333⟩,⟨Z682,Z1622,Z2468,Z3696⟩,⟨Z989,(R u70 Z1944 70),(R u56 Z2764 56),Z3898⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4049 u29 29),(R u71 Z303 71),(R u71 Z303 71)⟩,Z1388,(R u107 (R u100 Z2258 100) 107),Z3198⟩,⟨Z551,Z1526,Z2378,Z3386⟩,⟨(R u71 Z729 71),(R u65 Z1685 65),Z2541,Z3762⟩,⟨(R Z1105 u85 85),(R u71 Z2000 71),(R u115 Z2849 115),Z3942⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4075,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1410,Z2291,Z3239⟩,⟨Z578,Z1564,(R u107 Z2413 107),Z3512⟩,⟨Z778,Z1736,(R Z2593 u122 122),Z3828⟩,⟨(R u121 Z1249 121),(R u121 (R u107 Z2102 107) 121),(R (R u57 (R (R Z2929 u25 25) u49 49) 57) u58 58),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4011,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1321 u122 122),Z2158,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z454,Z4120,Z454,Z454⟩,(R Z1476 u85 85),Z2335,Z3302⟩,⟨(R u6 Z653 6),Z1595,Z2453,Z3614⟩,⟨(R Z945 u81 81),(R u6 Z1912 6),Z2688,Z3875⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4032,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1375,Z2235,(R u121 Z3144 121)⟩,⟨⟨Z503,Z4166,Z503,Z503⟩,Z1511,Z2362,Z3341⟩,⟨(R u7 Z695 7),Z1628,Z2475,Z3712⟩,⟨Z995,(R u70 Z1950 70),Z2796,Z3906⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4055,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1392,Z2262,(R Z3205 u122 122)⟩,⟨Z556,Z1533,Z2382,Z3425⟩,⟨Z745,(R (R (R Z1715 u2 2) u33 33) u36 36),(R (R (R Z2565 u18 18) u49 49) u58 58),Z3776⟩,⟨(R u71 Z1153 71),(R u56 Z2025 56),(R u56 Z2862 56),Z3950⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z4081 u29 29),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1414,Z2305,Z3247⟩,⟨(R (R (R Z606 u5 5) u9 9) u29 29),Z1569,Z2418,Z3563⟩,⟨Z787,(R u100 (R Z1846 u99 99) 100),(R (R u115 Z2642 115) u123 123),Z3832⟩,⟨(R u121 Z1261 121),(R u121 Z2109 121),(R u121 Z2942 121),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4015,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1346 u19 19) u25 25),(R Z2166 u122 122),(R Z3103 u123 123)⟩,⟨⟨Z463,Z4133,Z463,Z463⟩,(R Z1480 u85 85),Z2340,(R Z3311 u120 120)⟩,⟨(R u70 Z667 70),(R Z1612 u64 64),(R Z2460 u64 64),Z3620⟩,⟨(R Z977 u18 18),(R u6 Z1920 6),(R u53 (R Z2721 u49 49) 53),Z3879⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4037,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1379,(R u107 Z2250 107),Z3178⟩,⟨(R u107 Z510 107),Z1516,Z2367,Z3373⟩,⟨(R u7 Z706 7),Z1636,Z2483,Z3735⟩,⟨Z1002,(R u7 Z1968 7),(R (R Z2802 u117 117) u120 120),Z3914⟩⟩,⟨⟨⟨Z315,Z4062,Z315,Z315⟩,Z1402,(R u100 Z2266 100),(R Z3210 u122 122)⟩,⟨Z565,Z1544,Z2390,Z3437⟩,⟨Z752,(R u100 Z1721 100),Z2574,Z3783⟩,⟨(R u56 Z1181 56),(R u100 Z2048 100),(R (R u56 Z2881 56) u64 64),Z3962⟩⟩,⟨⟨⟨Z417,(R Z4088 u29 29),Z417,Z417⟩,Z1418,Z2318,Z3257⟩,⟨Z618,Z1573,Z2422,Z3569⟩,⟨Z882,(R u100 (R Z1850 u99 99) 100),Z2647,Z3854⟩,⟨(R (R (R Z1291 u18 18) u25 25) u58 58),Z2122,(R u57 Z3000 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z4019,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1356,(R u107 Z2200 107),(R u57 Z3111 57)⟩,⟨⟨Z471,Z4140,Z471,Z471⟩,Z1497,Z2345,(R Z3316 u120 120)⟩,⟨(R u70 Z674 70),Z1617,Z2464,Z3661⟩,⟨Z981,(R u70 Z1935 70),(R u56 (R u53 Z2756 53) 56),Z3883⟩⟩,⟨⟨⟨(R u7 Z287 7),Z4045,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1384,(R u107 (R u100 Z2254 100) 107),(R (R Z3184 u58 58) u64 64)⟩,⟨Z521,Z1520,Z2372,Z3380⟩,⟨(R u71 Z721 71),(R u65 Z1673 65),Z2487,Z3756⟩,⟨(R u70 Z1099 70),(R u71 Z1988 71),(R u56 (R u53 Z2808 53) 56),Z3926⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4068,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1406,Z2276,(R Z3234 u64 64)⟩,⟨Z574,(R (R Z1560 u23 23) u29 29),(R Z2408 u43 43),Z3454⟩,⟨Z771,Z1727,(R Z2588 u122 122),Z3806⟩,⟨Z1200,(R u121 (R u107 Z2093 107) 121),(R (R u56 Z2885 56) u64 64),Z3976⟩⟩,⟨⟨⟨Z437,Z4094,Z437,Z437⟩,Z1422,Z2326,(R Z3262 u123 123)⟩,⟨(R Z628 u69 69),Z1579,Z2432,Z3575⟩,⟨(R Z892 u81 81),(R u53 Z1866 53),(R u56 Z2665 56),Z3861⟩,⟨Z1307,Z2132,Z3072,Z3997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477709 ok2477709)
