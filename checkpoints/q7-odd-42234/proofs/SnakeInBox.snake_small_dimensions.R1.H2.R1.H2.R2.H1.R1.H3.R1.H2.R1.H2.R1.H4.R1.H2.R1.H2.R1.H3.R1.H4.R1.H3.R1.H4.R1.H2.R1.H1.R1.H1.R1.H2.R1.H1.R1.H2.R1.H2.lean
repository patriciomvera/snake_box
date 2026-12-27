import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2268766 : Store4 := (node (node (node (node (node (lf 286739) (lf 1564843) (lf 121510733455517) (lf 3260675)) (node (lf 1270031589472165906) (lf 55530505183301) (lf 127558718357668) (lf 3178821)) (node (lf 6778298403) (lf 129207314800843) (lf 68726792478765) (lf 3473779)) (node (lf 1433647) (lf 1531274456545771540) (lf 1153052362061512880) (lf 125357211287616))) (node (node (lf 385055) (lf 16980123837) (lf 8523604047) (lf 3260685)) (node (lf 12684861595) (lf 1026937276964864197) (lf 57731273498665) (lf 3211601)) (node (lf 15436415143) (lf 14832771277) (lf 15906676909) (lf 3441021)) (node (lf 16040452267) (lf 122060287959238) (lf 140754200232120) (lf 125358553464916))) (node (node (lf 5704458261) (lf 17114325151) (lf 1144036915530088606) (lf 3195163)) (node (lf 10805829787) (lf 15503909063) (lf 136904835915977) (lf 3375457)) (node (lf 8560081976655523119240) (lf 14027448523) (lf 17114718443) (lf 119856968712216)) (node (lf 12953460905) (lf 1117012018962432152) (lf 139104060407996) (lf 139652607492186))) (node (node (lf 10330320810210796666888) (lf 141300197728433) (lf 1876069) (lf 3326251)) (node (lf 4362346525) (lf 128107132035269) (lf 59930565173323) (lf 3178857)) (node (lf 4094042157) (lf 14027448521) (lf 17248936173) (lf 138549740404776)) (node (lf 66524816023593) (lf 6241869901) (lf 140203706269886) (lf 66524816023593)))) (node (node (node (lf 145138219417609) (lf 104466222497946) (lf 139103053717661) (lf 3416479)) (node (lf 14698143899) (lf 1459221259950293061) (lf 13208364209916567371814) (lf 3162439)) (node (lf 6778363941) (lf 6241755211) (lf 13429788191944845393964) (lf 3375481)) (node (lf 3154468903) (lf 121510599237781) (lf 2039929) (lf 138551351017536))) (node (node (lf 1695903) (lf 139101174472861) (lf 69825364451359) (lf 3211535)) (node (lf 12684861589) (lf 56630687899719) (lf 66527500738633) (lf 3391829)) (node (lf 89464347826474012186542088) (lf 15906611405) (lf 139104127590573) (lf 3359103)) (node (lf 8781505959783715651750) (lf 119311441764553) (lf 2072701) (lf 138552693194836))) (node (node (lf 10470228117) (lf 35738356260897) (lf 6241787937) (lf 3293473)) (node (lf 10671579287) (lf 44535120453701) (lf 15638241481) (lf 3514795)) (node (lf 1400875) (lf 13893198023) (lf 16040911055) (lf 136349643374616)) (node (lf 1387141674337337364) (lf 12765570287955625000986) (lf 210015244632158) (lf 138553766936676))) (node (node (lf 10330428900450345582600) (lf 7121298999747529801888) (lf 55531981545509) (lf 3391797)) (node (lf 106113677910169) (lf 8560226109437932765320) (lf 13355929156955920744490) (lf 3457387)) (node (lf 7315365933) (lf 6107603027) (lf 17248936145) (lf 1736788)) (node (lf 136902151184553) (lf 51133398294557) (lf 141304358969537) (lf 136902151184553)))) (node (node (node (lf 11275534473) (lf 8389140541) (lf 1135028616360984732) (lf 3547567)) (node (lf 2214830101) (lf 15369576645) (lf 130857454854342) (lf 3375433)) (node (lf 15302230181) (lf 7315529805) (lf 15906726061) (lf 3473785)) (node (lf 7449468967) (lf 118761551593620) (lf 206716307046456) (lf 125357748158536))) (node (node (lf 1812111379) (lf 69823350956063) (lf 140202699612375) (lf 3326223)) (node (lf 1302559) (lf 13893181639) (lf 13282196222757367775272) (lf 3359063)) (node (lf 92919941079177) (lf 6376005711) (lf 61030076833839) (lf 3473791)) (node (lf 106114751783085) (lf 119311441666201) (lf 208915598639164) (lf 126458199326806))) (node (node (lf 1252017190694215698) (lf 11806208975238779568160) (lf 193520355377184) (lf 3211559)) (node (lf 14966579351) (lf 12101532526851584983048) (lf 128108474212521) (lf 3457381)) (node (lf 15772000427) (lf 16040714439) (lf 140203773485287) (lf 105564391079976)) (node (lf 1515577) (lf 121510733373595) (lf 1720444884026638398) (lf 138553901154406))) (node (node (lf 119307817394325) (lf 9445602264933327044768) (lf 13134550210374361710628) (lf 3522869)) (node (lf 105563922071704) (lf 1486237360290627659) (lf 1071986469458493610) (lf 3342701)) (node (lf 15906218155) (lf 6107586579) (lf 17248919729) (lf 1884262)) (node (lf 136352328261800) (lf 6241820701) (lf 17249050817) (lf 136352328261800)))) (node (node (node (lf 1417373) (lf 8389107741) (lf 8523604059) (lf 3227913)) (node (lf 6241361941) (lf 117111747322053) (lf 130857387475110) (lf 3162443)) (node (lf 1324083581899038754) (lf 14027432139) (lf 139104127639757) (lf 3219847)) (node (lf 12819243183) (lf 1540282755446358086) (lf 141303956054201) (lf 138551887888456))) (node (node (lf 1220629) (lf 17114341567) (lf 140202699579599) (lf 3375385)) (node (lf 6375612447) (lf 127007486189767) (lf 128108608659625) (lf 3359067)) (node (lf 128104447402121) (lf 7449731147) (lf 69826438291503) (lf 1245208)) (node (lf 12953460911) (lf 136903762026649) (lf 139104127525053) (lf 139652339056726))) (node (node (lf 14362542231) (lf 106115691389105) (lf 6778806307) (lf 3522857)) (node (lf 2214846489) (lf 114912455614601) (lf 136904835670185) (lf 3408231)) (node (lf 3288703019) (lf 5436465229) (lf 140203773452495) (lf 125355600674856)) (node (lf 3825541145) (lf 120960977551514) (lf 140754603065534) (lf 139653681234026))) (node (node (lf 7969714099905612644488) (lf 1663175) (lf 130307497435301) (lf 3309887)) (node (lf 10699552938607316860963) (lf 15772262603) (lf 68726792478821) (lf 3482023)) (node (lf 12684992677) (lf 51132995624981) (lf 1153052362330144976) (lf 2080894)) (node (lf 12819341467) (lf 68725718556701) (lf 3187075) (lf 12819341467))))) (node (node (node (node (lf 17314365458) (lf 1564827) (lf 139103053766861) (lf 3293443)) (node (lf 10671595675) (lf 55531042054213) (lf 129757741613220) (lf 3195205)) (node (lf 3020234789) (lf 15772377291) (lf 68726792429645) (lf 3506547)) (node (lf 3288719399) (lf 1531270608053633044) (lf 1153051262549885104) (lf 126456722931776))) (node (node (lf 647199) (lf 16980091053) (lf 8523603999) (lf 3293453)) (node (lf 14832345243) (lf 1630279) (lf 66527500755017) (lf 3342673)) (node (lf 15436464295) (lf 15906513101) (lf 16980484301) (lf 3473789)) (node (lf 12819226791) (lf 122060287959190) (lf 136904768684216) (lf 126458065109076))) (node (node (lf 5704491029) (lf 1144019871287591070) (lf 1144036915261587614) (lf 3277083)) (node (lf 10805829783) (lf 127008023109831) (lf 136904835915945) (lf 3408225)) (node (lf 8560118005452542083208) (lf 14027448519) (lf 16040943823) (lf 125354526933016)) (node (lf 864788446912544936) (lf 1117012018828214424) (lf 1153060608667254972) (lf 126459138850916))) (node (node (lf 10330428900450345598996) (lf 141300197728417) (lf 59930430972003) (lf 3178801)) (node (lf 4362346521) (lf 128107668906181) (lf 13355938164705535475786) (lf 3359083)) (node (lf 7315267629) (lf 14027432137) (lf 16040960209) (lf 139649252048936)) (node (lf 66524816023577) (lf 8389369947) (lf 141304359002361) (lf 66524816023577)))) (node (node (node (lf 145140366901257) (lf 1548349) (lf 1135028616763703500) (lf 3449251)) (node (lf 1286173) (lf 1459221260487196741) (lf 13208337187768711561254) (lf 3211591)) (node (lf 125905692598437) (lf 7315497035) (lf 15906726117) (lf 3408249)) (node (lf 4228243499) (lf 121510330671253) (lf 25233924200) (lf 139650862661696))) (node (node (lf 1695919) (lf 1135012671898615964) (lf 69825364418639) (lf 3244303)) (node (lf 14832345237) (lf 56630687948871) (lf 66527500738601) (lf 3424597)) (node (lf 89464347826477860678582280) (lf 8707854109071898132676) (lf 1957999) (lf 3383707)) (node (lf 1369121227842879528) (lf 136903762043093) (lf 68726792364093) (lf 139652204838996))) (node (node (lf 14228357269) (lf 35738356228129) (lf 193520355475536) (lf 3359011)) (node (lf 12819095707) (lf 44535120453641) (lf 15638241449) (lf 3375461)) (node (lf 1342097980676988962) (lf 14966972619) (lf 16040911023) (lf 138548666662936)) (node (lf 169328817668132) (lf 12765570287955624935450) (lf 210015244632126) (lf 139653278580836))) (node (node (lf 101715094462613) (lf 9445602264933595545776) (lf 59930162274341) (lf 3424565)) (node (lf 106113677893785) (lf 8560262142083443753096) (lf 13355938164155175485482) (lf 3178861)) (node (lf 11879686315) (lf 5704933395) (lf 17248919785) (lf 1753174)) (node (lf 136902151184537) (lf 68725718605853) (lf 17249067201) (lf 136902151184537)))) (node (node (node (lf 13423018121) (lf 68723839311917) (lf 1826911) (lf 3383707)) (node (lf 4093911069) (lf 14295867589) (lf 130857454854310) (lf 3408201)) (node (lf 1368103) (lf 6241755205) (lf 139104127639781) (lf 3506553)) (node (lf 7449600047) (lf 120960574849172) (lf 206716307046456) (lf 126457259802696))) (node (node (lf 5570207763) (lf 1432179870104141854) (lf 122610245099679) (lf 3227925)) (node (lf 2214846491) (lf 14430052551) (lf 15638257893) (lf 3408215)) (node (lf 128104447402149) (lf 7449747535) (lf 69826438324303) (lf 3506559)) (node (lf 11879702701) (lf 136903762043033) (lf 1711436585126035516) (lf 128657222615126))) (node (node (lf 1252047977422446610) (lf 11806208975238511067168) (lf 193520221159456) (lf 3227943)) (node (lf 14966841503) (lf 12101532530700077023240) (lf 16712016073) (lf 3506533)) (node (lf 15772016811) (lf 16040845519) (lf 131407411994799) (lf 109962437656616)) (node (lf 4362543145) (lf 122610245001371) (lf 141304358887647) (lf 139653412798566))) (node (node (lf 119309428007061) (lf 9445602263833815416992) (lf 13134568224772871192612) (lf 3277117)) (node (lf 2617548835) (lf 1486246156383649867) (lf 129758144315562) (lf 3162479)) (node (lf 11879686309) (lf 12470404365078758055954) (lf 17248886993) (lf 1917034)) (node (lf 136352328261784) (lf 8389369933) (lf 17249018049) (lf 136352328261784)))) (node (node (node (lf 1679517) (lf 11658900736126696652828) (lf 6376054863) (lf 3178765)) (node (lf 6241624093) (lf 125907840344261) (lf 1908841) (lf 3195211)) (node (lf 1324114368627269666) (lf 14832738507) (lf 139104127639725) (lf 3375485)) (node (lf 16040468655) (lf 1540282755446358038) (lf 136904835801273) (lf 139651399532616))) (node (node (lf 1677893651) (lf 140200686117039) (lf 140202699579551) (lf 3424537)) (node (lf 4228112411) (lf 127008023060679) (lf 16712016103) (lf 3391835)) (node (lf 101716705222821) (lf 6375989319) (lf 13503516619794991923246) (lf 105563317338136)) (node (lf 106114751766697) (lf 136903761928345) (lf 140754468831452) (lf 126458467762266))) (node (node (lf 14362591383) (lf 141300197744801) (lf 7181492323) (lf 3162411)) (node (lf 4362346527) (lf 128107668906183) (lf 9150634525732254580904) (lf 3424615)) (node (lf 3020251173) (lf 5436465225) (lf 140203773452463) (lf 126455112319016)) (node (lf 8120639529) (lf 122060489179290) (lf 140754602934462) (lf 138555109113976))) (node (node (lf 7969822190145161576596) (lf 13557612740) (lf 129757943210180) (lf 3350935)) (node (lf 1351717) (lf 129207314784459) (lf 59930565189709) (lf 3359091)) (node (lf 15906218149) (lf 46734814781461) (lf 1153052362330144944) (lf 109964048269376)) (node (lf 1548459) (lf 105181121517887267174711324) (lf 3195139) (lf 1548459))))) (node (node (node (node (lf 1122313) (lf 12819194011) (lf 139103053766813) (lf 3326211)) (node (lf 120407194837147) (lf 55531042086981) (lf 1892455) (lf 3227973)) (node (lf 55528357437477) (lf 1679437) (lf 68726792429613) (lf 3539315)) (node (lf 4228259887) (lf 1531274456545656852) (lf 811091) (lf 128655746220096))) (node (node (lf 148439304618014) (lf 16980091037) (lf 69825364451415) (lf 3326221)) (node (lf 10805813397) (lf 47834058006599) (lf 66527500754985) (lf 3277139)) (node (lf 1384489) (lf 14832738501) (lf 16980484269) (lf 3506557)) (node (lf 16040452263) (lf 118761685827734) (lf 1153058409375531192) (lf 128657088397396))) (node (node (lf 10182981046451145187346) (lf 1581121) (lf 6376103969) (lf 3211553)) (node (lf 12819112095) (lf 1035945575865450695) (lf 128108608430249) (lf 3440993)) (node (lf 8560118009301034123400) (lf 14966989007) (lf 16040943791) (lf 126454038577176)) (node (lf 4094107685) (lf 1794139) (lf 2089087) (lf 128658162139236))) (node (node (lf 10330428896601853558792) (lf 106115288670369) (lf 57731139264549) (lf 3211569)) (node (lf 10625612834976808796184) (lf 128106595131529) (lf 13355938164705535475754) (lf 3391851)) (node (lf 4094009381) (lf 114912791199944) (lf 16040960177) (lf 1572928)) (node (lf 66524279021593) (lf 6241869853) (lf 17249067261) (lf 66524279021593)))) (node (node (node (lf 145140367032329) (lf 4362575917) (lf 995415378645057692) (lf 3482023)) (node (lf 1946378261) (lf 13758963909) (lf 128108608413863) (lf 3227975)) (node (lf 11544101029) (lf 5436448837) (lf 16980484331) (lf 3424633)) (node (lf 7449468971) (lf 120960776315076) (lf 206716307046456) (lf 116561655005256))) (node (node (lf 13825851550) (lf 1564735) (lf 69825364418591) (lf 3260687)) (node (lf 14832607389) (lf 1468220762757857351) (lf 57731139051561) (lf 3473749)) (node (lf 89464347826477860678565896) (lf 1695823) (lf 69826438324327) (lf 3408255)) (node (lf 1369129474381430828) (lf 119311441764505) (lf 208915598770268) (lf 119861129461846))) (node (node (lf 1237015) (lf 35738222010401) (lf 193520355475488) (lf 3424547)) (node (lf 14966579355) (lf 57729796874249) (lf 136904835899593) (lf 3391845)) (node (lf 1342130966160048171) (lf 16040714443) (lf 17114718415) (lf 139648178307096)) (node (lf 169328817668116) (lf 122610379350219) (lf 210015244501054) (lf 128658296356966))) (node (node (lf 119307817394327) (lf 9445602264933595545760) (lf 13134568226422340206660) (lf 3473717)) (node (lf 88521290514584) (lf 1663051) (lf 130857723322570) (lf 3244397)) (node (lf 11611234469) (lf 6107619411) (lf 15906709681) (lf 1785946)) (node (lf 136901614182553) (lf 6241820749) (lf 17249050873) (lf 136901614182553)))) (node (node (node (lf 13423149193) (lf 68723839311901) (lf 6376087639) (lf 3178761)) (node (lf 6241394717) (lf 15369609413) (lf 1071984270166769830) (lf 3457353)) (node (lf 56627600613411) (lf 7315497029) (lf 130307900350669) (lf 3539321)) (node (lf 11879702699) (lf 1761367) (lf 206716307046456) (lf 128656283091016))) (node (node (lf 1812127763) (lf 12953575599) (lf 140202699612367) (lf 3227927)) (node (lf 2214846487) (lf 15503794375) (lf 136904835916005) (lf 3424599)) (node (lf 101716705222823) (lf 5302214727) (lf 69826438324271) (lf 3539327)) (node (lf 106114751783081) (lf 136903762026697) (lf 141304224653533) (lf 136353804124246))) (node (node (lf 118208171548823) (lf 11806208974138999439392) (lf 6913040483) (lf 3309863)) (node (lf 8191210140627843104918) (lf 12101532530700077006856) (lf 16712016041) (lf 3539301)) (node (lf 128654538801323) (lf 8781650092566125297862) (lf 140203773485263) (lf 116559507521576)) (node (lf 4362543129) (lf 122060556427466) (lf 141304358756543) (lf 136355146301546))) (node (node (lf 119309428072601) (lf 1630405) (lf 13134568226422339960868) (lf 3162431)) (node (lf 2885984291) (lf 120410416455883) (lf 130857655943338) (lf 3285391)) (node (lf 12685025453) (lf 1744981) (lf 17248886961) (lf 2031736)) (node (lf 136351858360472) (lf 8389369885) (lf 1157564759124410560) (lf 136351858360472)))) (node (node (node (lf 1679533) (lf 12953559213) (lf 8523604055) (lf 3195149)) (node (lf 10805813403) (lf 125908377215173) (lf 66527500755045) (lf 3342667)) (node (lf 127005338443943) (lf 15906480331) (lf 16980484325) (lf 3391869)) (node (lf 11745452199) (lf 1540282755446259734) (lf 140754200363224) (lf 117661971955796))) (node (node (lf 5704425491) (lf 140200686117023) (lf 1144036915530088654) (lf 3490073)) (node (lf 4228112407) (lf 14430101703) (lf 15638257865) (lf 3178845)) (node (lf 128105521160357) (lf 7449731143) (lf 13503584176538449985582) (lf 109961363914776)) (node (lf 11879686313) (lf 1117012018962530504) (lf 140754468831420) (lf 136354072559706))) (node (node (lf 1253401) (lf 106115557171377) (lf 6913024035) (lf 3195179)) (node (lf 35736342732825) (lf 119310502125705) (lf 1925227) (lf 3457383)) (node (lf 7315234859) (lf 5436448841) (lf 9372022478413690945710) (lf 128654135607336)) (node (lf 8120639513) (lf 1810525) (lf 1153061708313116862) (lf 139654620758136))) (node (node (lf 7969822190145161576584) (lf 1613893) (lf 129757943210148) (lf 3440961)) (node (lf 2751766563) (lf 14698537163) (lf 59930565189677) (lf 3391859)) (node (lf 15906349229) (lf 51132995510293) (lf 1071986469257216176) (lf 116561118134336)) (node (lf 1548443) (lf 121510733455565) (lf 3219847) (lf 1548443))))) (node (node (node (node (lf 40134926082057) (lf 1400987) (lf 139103053717709) (lf 3350935)) (node (lf 14698127515) (lf 1459212463857270853) (lf 13208364209916567371846) (lf 3342661)) (node (lf 6778331173) (lf 5167996997) (lf 13429720636300764741676) (lf 3252619)) (node (lf 7449485359) (lf 121510599237829) (lf 24831082578) (lf 136352327729216))) (node (node (lf 1433759) (lf 139101174472877) (lf 69825364451407) (lf 3162383)) (node (lf 14832378013) (lf 56630151028807) (lf 57731273269289) (lf 3375445)) (node (lf 89464347826477860678582308) (lf 15906480325) (lf 139104127590605) (lf 3539325)) (node (lf 16040583343) (lf 122060220711062) (lf 1153058409375531192) (lf 136353669906516))) (node (node (lf 117108525703317) (lf 35738356260921) (lf 6376005665) (lf 3277089)) (node (lf 14966595743) (lf 1646665) (lf 16712016101) (lf 3490145)) (node (lf 8560118009301034107016) (lf 16040730831) (lf 17114718439) (lf 128653061865496)) (node (lf 4093943829) (lf 12765570287955625001034) (lf 69826438225983) (lf 136354743648356))) (node (node (lf 10330428900450345598984) (lf 141300197695649) (lf 59930162520133) (lf 3309873)) (node (lf 106113677910173) (lf 8560262142083443769540) (lf 13355938164705535279146) (lf 3441003)) (node (lf 7315234853) (lf 5839167571) (lf 17248936169) (lf 1638472)) (node (lf 106115288604825) (lf 68725718605909) (lf 17249067257) (lf 106115288604825)))) (node (node (node (lf 110512261243017) (lf 4362575901) (lf 1135028616763703452) (lf 3514795)) (node (lf 4093878299) (lf 14295834821) (lf 131407143297191) (lf 3342663)) (node (lf 15302197413) (lf 6241787981) (lf 15906726093) (lf 3449251)) (node (lf 4228243495) (lf 120960776315028) (lf 25233924152) (lf 117661166649416))) (node (node (lf 1543675923) (lf 69823350956079) (lf 122610245099727) (lf 3293455)) (node (lf 8117414157133615939732) (lf 1468229558850879559) (lf 66527500509225) (lf 3490133)) (node (lf 101716168335525) (lf 5436465223) (lf 61030076833871) (lf 3441023)) (node (lf 97318524526761) (lf 136903762043081) (lf 208915598770236) (lf 125358687682646))) (node (node (lf 47830836387863) (lf 11806208975238779568176) (lf 1585318752055590944) (lf 3162407)) (node (lf 12819095703) (lf 12101532530700077023300) (lf 136904835899561) (lf 3424613)) (node (lf 11745468587) (lf 14966972615) (lf 17114718383) (lf 1376296)) (node (lf 169328549068820) (lf 122610379350171) (lf 1720444884026638398) (lf 136354877866086))) (node (node (lf 119309428007063) (lf 9445602264933595480224) (lf 13134568226422340206628) (lf 3506485)) (node (lf 105563922088092) (lf 58829979639883) (lf 130857723322538) (lf 3309933)) (node (lf 12684992683) (lf 5839151123) (lf 17248919761) (lf 1867876)) (node (lf 105565532782744) (lf 8389369941) (lf 141304224751809) (lf 105565532782744)))) (node (node (node (lf 147339658756124) (lf 8389107757) (lf 6376087631) (lf 3211529)) (node (lf 4093878293) (lf 15369674949) (lf 127558852591782) (lf 3490121)) (node (lf 56628003282983) (lf 7315628109) (lf 130307900350637) (lf 3187075)) (node (lf 11879702695) (lf 52232641470535) (lf 141303956185305) (lf 136352864600136))) (node (node (lf 5570224147) (lf 12953575583) (lf 140202699612319) (lf 3277079)) (node (lf 4228128799) (lf 118211393167559) (lf 128108608659657) (lf 3473751)) (node (lf 128105521160359) (lf 6375989323) (lf 69826438291535) (lf 92369177608216)) (node (lf 11879702697) (lf 119311307448473) (lf 141304224522429) (lf 138552827412566))) (node (node (lf 10604445847) (lf 106115691421857) (lf 7181475939) (lf 3457321)) (node (lf 1318945) (lf 119311039013063) (lf 15638012073) (lf 3359079)) (node (lf 1417261) (lf 1712209) (lf 140203773485231) (lf 117659019165736)) (node (lf 8120705081) (lf 122060556427418) (lf 140754603065566) (lf 138554169589866))) (node (node (lf 6789122479188201341064) (lf 1663173) (lf 128108474179749) (lf 3277119)) (node (lf 2886000675) (lf 14698520779) (lf 1941613) (lf 3309935)) (node (lf 15906250925) (lf 51132995625029) (lf 15638077617) (lf 2064508)) (node (lf 1564861) (lf 68725718556749) (lf 3162371) (lf 1564861)))) (node (node (node (lf 13691617436) (lf 12953559197) (lf 6376054815) (lf 3244301)) (node (lf 10537361557) (lf 125908377247941) (lf 57731273498697) (lf 3178833)) (node (lf 11678318759) (lf 14027432133) (lf 15906676941) (lf 3416479)) (node (lf 12819226795) (lf 122609976533143) (lf 140754200363192) (lf 119860995244116))) (node (node (lf 1946361877) (lf 17114325167) (lf 1004422578034032798) (lf 3162395)) (node (lf 6375858207) (lf 15503843527) (lf 15638257833) (lf 3318163)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 16040943847) (lf 117657945423896)) (node (lf 12953460909) (lf 977398781112287384) (lf 140754468700348) (lf 138553095848026))) (node (node (lf 18143619768341) (lf 106115557105825) (lf 7181459491) (lf 3309867)) (node (lf 2214830105) (lf 119311039013061) (lf 61030211084363) (lf 3506535)) (node (lf 3288703013) (lf 1513254010252525640) (lf 16040960233) (lf 136350717116456)) (node (lf 35737953443865) (lf 6241869909) (lf 1153061708313116862) (lf 139654889193596))) (node (node (lf 7969822190145161560200) (lf 46734412161093) (lf 1062977070777794724) (lf 3522881)) (node (lf 55528088969251) (lf 15772278987) (lf 68726792478797) (lf 3424627)) (node (lf 8707709976289488486564) (lf 1531274456545771588) (lf 1153052362329948336) (lf 117660629778496)) (node (lf 12684976283) (lf 139103053766869) (lf 3227907) (lf 12684976283))))))
set_option maxRecDepth 524288 in
private def p2268766 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x260601280510c5a1bd431b497f86fe1ab4238497d84060f6a4bdc5e30bad25e62f3859c92ef13e42d649758a7e1242355c70f0d551b3e38786ce8c771c3c31d496f92de1cc24b9c1ef0b4525c61d487f292df1b74243496d83ce09a24b5c107039d21160c9884490b7179442d496985521b5e1cc84870dba1ada2c9c5930dad259e42885c892cb231c2e44963924617224b0c8690b19257e2c5895d917e0dfa4adc4c91141256613e837e92af1c2c2c8495588ae11ba315c62b00492136426858a8103023404047e5896611ea2c9c7e50b25254e11c85da92a31474483494f895e16524a6c22d04d1252e448844c8d93114c363c6c90d8d251e1088946904f209c27249498606200410383da928f24842d84945889a1824361471d8e161826304871d11d1250e49085ac9283126c2c5492192421c7249fc6090dfa161a49ec5ad0a5613dc2bf47298e4e19c40e546138e52184c38d88e8927722dc2d84939916e172249bc44d0b6224d643386c29267116c243491185462442498c52b0bb124be124844c925b041c41a492b84721762494c4f708d9249e071844c924b01040e749238e5e1b6e38786da90a7041c0e58853106d1aa61c086a91243182448fc70b0b1d23ae02088eb0b21247628e847c92371acc38f86fc90170d9c15482830732202c1bf470d83c6038c305c58f089a182c38648b39166243248cc6b10e11245e295857c922b0d9c1bf4913882a112a488c52b090d243e29585d68df7184c37d8586921b0d9c1c0490b919211ba484c81708dd1f9e2c387e70b21241e2f285bc8cff17942dd46118c2219fa482c52d090d240e20e85c880c7038c03147e98fd21b3a480c49d0b1523fe296848885030a0423648fd89f216ba406c36b0ff9194622b84fb050a11b206ec5ed0b7500fe06e803f00c517ee00186510e3217ea2fec5fd101920160708661900a0092303c66105e2181c34e48fb844216f247cc4eb09ca0c2c17848f789f21fd232bc0410cad23d61ef837e91e71314248461b8c36005a478c36711df01041c045f989520a0c23645f78bf217da476c2a9073123ae389860f070123a610885b08fd71fac36748e7850611b4356837e91cb009429d862f0d7e1bda34cc7170d31238e2f888e110ae21b6291886c91c316fc2de84091111215e1148856918b0c8c18f847a85870b0c46248df8582237624884970a96047a46dc54b0b01235e3cd84ad0f95234e46985270a52235a46cc8d30a4a148c46bc809003e235611485be91a716ec2de8227101123460ec800700d1233e24f84a10ea5233606180cf04dd202620288088bbf08ec2a785de905f152c41748cb838209aa464c8170b15231e39788810b151a5637c8694918b152424848c389ee11ea357c6af0b19230625f857c917f215438548bd82f2007a34bc697090d22ee1d985a2917316b445bc84f0e3522d62a08822908f084442346b58e1e1ad2459c80b07311ac639586b0916320e43654677804a08cc31686f50ced222e154848686630cc44454631804a181c31848af8dae1cac34848ad8d521c7c36148ab844216fa454c5370b91229e28f801e8cb3184432c48a58dbe16c2451c2bb0749228614e847a913f148c2c148898a46222236fc7e90cd51a5e34b86de913b1fa4355489b88aa122a44cc41d0b99225e21c88958ab2175a449c2bb0921224642786c0911f068c016460b8c161b12446c4bb0b39222e19985c88cd31c7c33446cd8e3e1b32444c525003d221e389863d8d9218f2442c4d30b39220e14c838c9103182c386463f8e2e18fa43fc0d3048521f62e6833f0b95190638c864090f70e6419e85c890f30704138465786ce0e0a306c60d0cad21de18083da90eb14a400f48738bd221c626181e90b3d21be2a385d890db101c2dd486b8b6221a638588678e3e1c72432c3ab0b39218e20c85cc90c310cc1d3485f8a56124a42ec30307b519c6308867090b7151c2eb48598a9e00b242bc227003d1b46428858e8d5f1c2c38f8669039d183e30786ae8d5b1b4437c86ac90ab1c7c3544853902219b2428c709109f1cac394484d890e212e41c87089093205c2c8484787c616c2329c7070ca520ee15d883a908b009431485fd0c820202421c4b50b392106389869785a2183c34b483f85560e6419f8486907b0e642e886b50e1e1cba346c7070d1920ee1d483a4902b205433448398e561b5a41bc28308e120d622a846e863b0c6c18e483387560e8a412c6990e2e1a02193c48108fa0c9c290801e86a30d4441248318ab60d44016482f8a9200b2416c53f09e920ae22b84f909c520a622b84f90fea138c413c71b0dc71cac3714825834e00b2411c5e70bad208622b84ea863b0c742dd481f83fa0f5a40ec14f0411206e120823f005920662a685e50bad205e36688158e3e1c2a36ec6f90db91fbe3f78002902707ec2e048118c1a1b42407c28306fd202e40586b0901b17ec001480b8c261a9a3fdc00302121fea404c403003d201e1128518900b18a4401c0170bfa18722fbc5f70005200618184f28fff010c3fec0030ff7005c2fb87170c351fe62f185d88a371ac430987090b15146628d8519003d1fde21a83d48feb08442d747f385760e823f8c2fd04f51fbe01285fb0e3218a23f6c62900491fae2d687e98c161c823f3c6fb0fcb1cac38447e384ee13b23f0c1d70ec9) (ReplayFast.packedGroup 6 0x16141cc4ab18976168a557c6c5134628e430d4aad926a16b2555c5010b5d2aa622e81150911186630c861e954f038404c844c954b00e41c94aa387520e32550c3ad071d1afe1dd86be953f1b7c0e6496f8a6e0a9c4b788a8953b0db449f4a9b86ce0e623f9c3af0fe52a4e54983d49533142c23d4a978d7213ca48ec4b312392a563ea84570f8d0b4600382d0952703341ec464781ca1884323430f88a20c3c2264a91813e0122547c5f10ec92a3618b8802854b0d6c15282d29517141433d4a8986320d923cfc3ef0f3d2a1e05e80b700cd2a1622a84a108e1289e513804494730fcc51c4051873a0e6401b8050805f00bc1b7839a8663200c19887ec95070d6c22843318842299c19883f3143e1142540c29d071929fe07e87fc806b0dbc01a839a86e700041b94a7d816e113253dc36b007a0e0253cc45510a521ee215887a94ef0cf41cc4a678842299a294c5bf0b7a14a44044a75897a224a539c41d14b529be52788ef0cdf0dac2fe466d8cde18f4307866d0d2a20440208007050629bc468844905a929c61b387b891470ec44514a6f850612b41bf8585106d29b60c38191024d29ae31587ed149e17fc534c36b007a1aa2533c33108950b26164845094cb0a0c23a4a63875e2892530c4570f65297e0f5873893a307ac4e84a5d8776289252dc367073529661b3862e94af010c0e64a55818e09ba529c50b096611f2515c4570a6a28aa528c10708e90c762df85bb063a0f5a527c3f107da200a1bdc1cf0b0a0dec2384a4d81fa040c4064a4b86d617da524c3ed14710dc61b885fe948f142400b86f0948b12bc3c84a438592112a520c117022a1fba340c0d90c4e1a0251fc3ad071928f64b3858c94770f8451cc35d089528de240847b02f60432462c8c506c904ae096812b01e6046a51ac6990c351cd644c8a030c221cd22d3c1eb0b4d28ce22d852d127e1cb42e44a31896a1242517c29704f528b61a18364945711bc3f684fb100528a625d859e94470ee45114a278c66187a512c4c10b392886197838106fe00f4164830d1441288e0f585a094430a2434086890bee11741574a1f81ca18143234003866a0abc001868e943b0fb450dc28506fd286622a893e942f075c0ed8750942b076c3a747c18f82106420e87ac8f831ee420a87c0942709d41d24a1190d223f2507c77309f21dba506c1e5000e04b2505c0c701d928264f684ec940f12f424848ff88b623fa38fc71f0e571f6427c87ca8e3f1f6422087ca8e33262438bc4f908d9110622b846c887b1104014843c8e1f159c2b584ec8e0f034402d41df8e9e077c39c4705872202ac1c6470382d613ba380c3b50982168a37fc1d30deb041c0e546bf899a168a35dc4ed02e213d235cc16d021919ee0828834802f19ec00b40038cf6000a012c6bf0049180e35f86028c931afc32446218dea1882302c6f50c09180637a86008bff1c1c2ff46358e0e18d2319c7070c65186638386188d371c6434d465d8e32197233ac7170ce9196e38b865a8c9f1c5c327462f8e1e18ba07cc70f01f11a9638f86ba8c4b1cac312464d8e561ae22c3c7050b0d192e38185868c5f1bfc2c3462d8e02161a1b9c6a506e503e632680f88c4b192c07c40258c5e0092310c62d0049005e31280168c3f187c00b46058c42005a001c6050005180e30180028c03180400145ff8bfe000a429c4ad10a522c622a88b091cf127c47348eb83ba23aa46cc5f111b1266e22a899a807f075401f492d894224b22efc5eb0bbd28162f788fa9407038c0ea8250845702b4208801d04552666007807c8dfb1c7c37e8998940314342de49ff81d609ca4fec353068a16024fdc57b068e160a15bc2b7074122460a884f28df3240c44884508dd31be4374413182620ba24fcc9210b5d27de368890293eb1a6417849f3839619ae387866a8dcb1c7c37249dd902a163a314c3230b020d941a184908c3b278429980250c521c6430e89dd0a0213fc00b49f1852209ea4f7c36d0f3927b62878511003d27ae28c85bc8c4f189c0124933855224ca4f4c35708a1279e29584130bb927960b381ca93c70a2c16a49e187ea277e10c85b093bb16bc2d68219042e0fcc00b49b38846173223fc9b308fd188e00b86bf0c45276e212836d073127662c2846c8f3f0f8c3cf43238af60c8c2c049d7818e09c24eac8670d65274e0f485f309aa167a4e8c3b30b41273e26785a2939b005c143861f0d0b1c1c34246838d421c6434149cb813e012a4e4c3e30b59271e1ee844c938b03ec089813e93870ad424849c18776168a4dfc5510bc126f60aa8208937714b42e449b9883225924dbc16d022126d615983a4936703ec0e540c1852211ea04ec0c1013a03b24d8c08901a926be267859e935b13642d249ab86da1e7a4d4c29b08f5269e27b84ee914f148445346898e2e1a224d2c28708e90c761ea817d01420c7400f491989460aa42c589190739268e39086c507ea16c4049844c934310b42e6499f8b1e20540e5499d8812101c00f499b893a1634425848a9333116c2c3499786460d92473c45511cd26464c885e7131626562a78993847e17624c8c4391031203e1b4880e931f0ebc442498d864215fa4c5c02d103610ec2ed498988aa115c3e646278e2e189a458c487116211b24c3c0a91111246e2c3891b07311bce38b86f2930b040c4c1c20d0395)) (q (ReplayFast.packedGroup 6 0x130417482e7077600421adc51909dd0b4e4f1868108a10a9e153835b05a52ff61fe83d895030a74540847b09021c14194817b003d16960f485f30b490bfe17f815497f7156c2f04bf987ce16b2167c4a905060b3a5fbc45711fa13e44bb853508de0a0404d81651006108c3f64bf582a213ba5eec4d717b92fce2a685d6955b06cc2bf4a898b0215ec1ab84f7155a112a1a0c34115112fc60b581c28ba324fc39685d0927324e44bb4bef8c36196c0a548b1855214b44584bed909e19342e685c9078e064c19c88e48e2f115c38b48e786ce239a5f5c36717d32b9c2d641d383a61d3a5f3c01908212f9608087fe97c709dc1ed83d501460c942084af181c62bc44774063808207540314be195f61cda5efc00f028d2f76007814497b706940164b838f3e16b25b7c74515f61e0a510c58514411fae1088b6e8e33127c3f5466d893e2e0a0ecc1d90cd9145e26e8718881f13f428b440b8816006c2074b6f84322dba3f5c4550fd519b6256866c9607076c581498583a62612563c51f158d19ee250867a941b12bc506490588b62412545c4a115152f6629685ca96eb152c5ba4bd790d616525eac10d09052f4e55281ce97a3048c0a2480581b620125e7c5b1089a05a45e6c0b916d92f2e20c83e3089500ee01d81ce933f075c108899e97931ae4277494387de250a5e3c42111511ca61088728978b0ee45e1c1ed0b452f0629a861c8b4f17cc2d34b8388aa2e0a5dfc21115be2ef639085ae93b3215436689d88357094412a818503552eee2a085eb125527664ec837e977314ac4954bb78442170a109c2130b5d17ee2fd8118943328643854bb58a722ece2e5818f17512d862f98b6097630fbc2d64baf87722ac25d6c16302d209525d5c16103552a0e2108a82975311542444afb83aa2bea5d3c4190b912b2e0f08aca9027204c2774ba58222051a5d1c50d0b752e8643387f4973f17341cdc0bd07352e761b3895e973708545ccc3f90b6109fe1fb827f06fd29de1548aeb0d210cfe19f8a7690f71ac4427887a972f1cbc39686ab10ce2e041bf4b95913a2cd25c9c30307a92e462548283171d036606c844c849f058c1274b8f8b16205c2384b8d89f211ba5c5c219133d2e261e384df0b912ad655a835e970f1b74398890292d30d9c4b44b85841607225c1c3ef0fd70a0c3f5846c970309f446185ac96ff07042bd4b7d883a17241cc833d055d2bae41c86b115660e641ce85370b0a0dbc5754ab390721ac45594b7b843e021c0574a5f91e2297a5bcc3ab0719211619480ad003d023635283c71586173419c80bb006202344224b778b7e16ec112888896eb12fc5b9c11d09250a06281828096e328a43b840e78be62dc413680e7003d2dc62f981bf04d52dbe10b82330cea186a5b6ca39089611341ad80930cc12dae11e85da96d308ec2ec4b678be207042c141878b9621f405c81870fd92d9600b86f10a0d2b9657283d6915b010c5a888ad12192d4607083f1089929be0848b5080d301040718b17169e01a4537861700192d8e05680a304112d86511804896bf219c2d689e107e60fbc4e64b5d815201225adc4250b912d661c68393076e01225aacb1b0b150296052826e81db029c07645b3842216ca3fdc2850ff522fe22a8b55117e2d5c5ac48bf906a19ec45f4b5994821fb4093816310052d5e08b8a6d09112d5608288bf81fe1ff21c1c8bf0705169626a85a496a7154c5884b51842e267a5a7c20d02120722215c42b11512d36136857504d12d2e0898142969308c43304b47884a17325a2c5e50bb52d0e1f7891496830f5459fc35309d902e605b80b90b992cf62f085670bb52cee05f867696730dac49f4b3787ce16c259ac36907ce0e020afc15f049d2cce30c800896630cec2434b2f82a613d2596c211049d29fe0818a7e94af083c52b4b2b8986168a57dc21100822bea594c4d503dd19b6020866c964f17cc26985a4964b2a7c2d74b23823e1262590c5330c4d2c7e2818a510ce70c4c2d6421b8436181433942b985720ba2465c5f111952c7620f8a7c96371bec3844b19875a015a58bc101039d2c56080866e962707ec27749838212260a588c15309dd119e43384670b5924262558908961f143447d4b0d838e0e12585c53f14e9119e42a893f08ce0dfa584c1cf08d60e12583c35f01be114a484c1db020e115c4844b05833a048a581c4ab020e2426484858c9603034c066820895ff11642fb466d820e19b40e74afd83da168257dc1cd0cd61c8457cc3ef11d12bde29f84ef09262bd60ce811e95e7038c4788af1915a1132577c283020e25fa49ac21108a624d42d94aed847217a42ed4aeb8916013e0278a4095d30a143fe4ae78df61c6a572c34b07b1255606380ee8a2f04244aa45158a2e145400f48af915e0b4a571c2ab0fdd22f62de85bb08fa02b445e4ae1810e0f620c4c18901ee052a56fc21103a6041c4f94add88b218ba3fdc1010ff52b6e10b85050b5d2b6622c893e95af0eac1d04ad590062b42569c0c900ad2b4619d80bf0fd92b3e01d81cc959b08440ea89f2959712ac2c64427884e22a2564c53f09252b1e14f87e4958b109c2e4412b835a04aa561c36907912b060df857e957f06b40934815902a073255ec03d0bfd2aee38d864d078d2ae6307864a90eb149c43a4ab7825a04a40c181ac956b005c3514ab3890e) (q (ReplayFast.packedGroup 6 0x2d0c3d14cc38fae1ecc5a187a498af29c462b4c5598aa1f72538ca710f552d061808b40836306c40bf4b3f86022cfa660c1d70f1532fe3be878916861dfa600cc010fd932ee0f88076996f1d9c4768770814b02a40524cad87de1e7264ec26b04de079c04e4099870602644af4815902a163264cc4ed034213ca643c1dd0e71313e13b84db0a7e13b2623c7b70fa223b43cc471f8f961f643ef871f0fd225da4cfc76f0ee6283c2204347837215fa121c09d04dd081636788810a2e07de2c587d483cb1f243cc87d10fb61edc15481e31335067e0cf84c7033e13540878c99040a30340cf8ca704ee09d41a381e5048606fc0fb41e589aa06640f24347847e32ec2bb8823068e00b2102c19f19320c9426982a083f332dc56b41e5821e07da0cfcca703f211dc64c81e51012088c0cf88d9120e090a0cfc19f033205fa0f2c1f909663264192827704ea08146538297133e132c148822d0936104404383db082607943bc82350b9a00b4397842f110230c464e499f847e32ec0168345112b0f6c0518410840b09dc2798c750fc608141ed80d3189d15de11f8435005907e613b8c99190e30344488c87193230341ff827504ee08b413e849b194e07e438b897c83cb17d40f2824283f3126c11f8239197600b42bb8573068a22541ed8c59040a07e40bf80fb188e32b45c7899f0f01321e13b8c99190e20244488c871932202419282a1097a320413a827704fa329c46c82231976126c121819f033205fc07d877518b22e3c3b74c8784ee321c4be4cbd86aa00b2643c27704ea320465d827d01a6321c63a87e30a8600b2643c22d0936321a65dc23f048200b421a854d06a932e620e87b2996f10bc0164ca781a6329a530ca610f5d07960158c9303c932d60a88c9098db1b346364cb382a215042774cb188620e82100c809044614a20fbc20103ee05fa469c5ef11a532be3d483670f6d32b65c787c89957285c0ef878683cb069c0f24ca989323162653c0cb04ee0f6a652c7a1173a1f1a651c6d31022183c38889158b161e9c48a87b4989f0d4c0164c478f8e11c43668c4e8d2f1f543cb87cf0ebe1ed43a4845b0a5a0aa4003869690831f743cd87630fa61ee43a682a9188e001c4204c9f8f2a1d743e687b3193e1d1a650c3a707420ecc5694c9f85520b4264ec7dd0faa1e5c3da87cf17b20aa4491890499371e145ec87829933080c61f4717882609f438b48b18f8e1f543ed87970f6a1f3c27c88b08e2f319c2e6872f0d9e22042c58716992f1f5c64ac52d0fa1324e170831f06c93246087817e991f213c2e64c8d8f961f6422b8bfe9917205c28b4c898fc21dd2643c41318ce1734397872d1102219c2c587a70f8e1f544f187da990b17c42bf4c838f961eac3cd87df0fa61cac336471f8e3e1f7a640c2e1063e0a8263fc31f0afd31f62d78c7b84221e0263cc21113f131de3978881186131d60d3819f09dd0e0e1c1858a98e7116c2444c7187de1e82637c6cf0db631ac636cc5918d131ae3e287af0f861e44154890498d311c428b81070eb91c5e3ea87c70e2e1f6a633c7dd0fbe162c40b871e98cb1f1429687c28b2b285c2ca4c578fba1f7c62b87aa98c7162c3e74247848e1f42630cc610fbd2ffe3ee87630f96041c5c742478f9e1e8c3d8824717fd31863ee87630f961cac5814c5f8fbe10743db4c5d883a1eba62dc41d0f6131664c487c508b61f0a62bc3ef12bd315620e87b498a7231c2e64c5188ae2e3a627c70b0b161dd2626c7f50b5a0fbc3be4c4b803e312617d8a088193032402d4593893a164c5d44c4783ba128c2c84c45822e14c42444abf822a2afa621c1c1097e0512620c2830d9a21543288be5906e29ec5f28384987f09dc1ec4c3d872600e44eec9dd039930ee1ec8277072530e62a18545005930de2bf8579032a05ac26581c296332c641d04c35887210ee21d802c9867126424884b9023d2cce07080e3166530c650a8594985f12e42494b2d87be23ba15bc3a9056d1c161c8870500912c8618184ec951b0b0424c4a0b837e282c137488790ae170a0f2c1990afd05de2c0857902ee070a032c1e5000e1654443806492970ca42f7894b04de09ac05381eb003e05c404e820892970ca40bb801f16c606542868154925f14d4590424d897e2d9a123c41d07de2a342d882470b1e1c24389884f0d8e24bc44c4247883a091c126894b11312a361f7841d0e421c6c3928881109e1b1c2c78899049611320c3c5750ad605fa0b1c3d707aa021c17d801e812b084433e87210e5e2cb412887f511d2058c0c380951519263e2f9898e83c71ce40f18764985b0ed42698978985714b44b188fe8ab7156c2ec4c29843e087400f4c27844a088c00f4c258b7e16ec11288749847307c4708c218446267260fc5e516ed209e22b88fd09f2209a60ec2a91235093e0b4824e82bf05940af4c1b98361d6425287c298371274255875a98331f242558760982f0d9c60acb1b0b1d304e0e581cf08e2025c18a861e906b1274084883502d2072a608c455093a11b2607c50d09e1303620083fd003d302e1b6841511d930261d68390971b115c5c64c0782f20442567c1d5159d301621a8c03886e00b2600c98510052ffe2c587130d8e1c24427870b10ce10741b383ef1206278422688eb14ce173405c81930c8d2a9e2258aa71569278e1f789768d03) (ReplayFast.packedGroup 6 0x22c4666886b0b15245649c87c6825701e41ff8c0d064a110c0958175185217d4688412b80f20ffc0cf83cf181a100414782970fc60c9424d820902d631846888485097e04aa3f1c079079a09f424d87e310022cfc64c852b16c200b4645843708260f740a8880918ae172439786ab11022452648cccb0fb5322e03c8c7f900231be0a88c0c988f17243ee407984ee01e41ea4b61885e10cc01649f58f321ea43b087c903b21d2a391c3ef0ed1165e2208a510eb9037621a843710b2176203cc07901ba01e4263859704ee2d0425d84d504fa1da424d876f18b21ddc634881107de1c8c429c9770ee5165e03c827715262b041ec8087168209f4149801f13ea0eac2cb8779088634440df885293eb09dc1ec80870526007c03c8a9315822d0426a84c704ea09f41c789f516c2214c3bc4ac1886a33fc01649f583f206cc0a781fd1921214e25d84d509a6131c209849b0dc71dbc3bb8c6f0e5e17243b98ce31929193e63f85c880f309dc03c83d48b57115c3eb432d8faa331c3e742e184ea10bc2198c93158200b2146c26f037200b20e3c1070ea901e613b83d903fa01e20d7cce10f2901e62e08078826728f4064c52d0ee101e613b83d9010e2d040998431152610d40168c93038e09d40cf827d09360d1c2a78955035e12f425f8499033a032414683bd19ae0054025807919560b843ed87d50f2e1e9c3af878708ae084442942e18b1633a4661428d897e21bc13b83d9010e0a4c00f81fd040b043c0c341af838e104c13e849b18b206bc66c80fb040a0a3417087db0f6e1ea42c583670e121ac462342e199ae0b843ea87cf0f2e16ac3d342e18b16322c28d42059a0a007a0d7c1c70a9e0a3c14984db035e007a0e3c295003e053c23b8d028363053c0d841af835e07f4646413384ee2d0454983d90266071c25f84b3093609f43ba8c310e161b34102877308ae11046738470840b33a43e2412b821e104c13e83c5003e055c0bf8149029e00b4196842f0e2e319c2fa824502561f6c3ea87c70f2e1d7c27c845714a21b2c36986cf0dc61b1c55784e9147227d2095c58b0e161c2444086cd109e17240c9812b18a21f5c3ca853b0de62aba095c58b0e12213c2e481930e261b1c35887110c1a1c2c43388810eb21f143e487910f5e33940ed8a3913462abc05b80bd1006193c228839d0cca0b2c09541c7810e07f417085750ace067c13e849b040a135c630802d191a007c14981c718cd338e29687d104221e0a28dc7950a36338264accdb192933863d287cd0f66337e1b388ec838f104c3b481c70fb61f543cb87cf0f8e16ae27c866c838f316466f81c70ede07145c88766838f31642c68a3d0e163194366885508e211b40e38c970b560e1266fc7730eee336c3b74c8d829e33840bf4c6198b2104c13e849b085e319c45887170b16212c3858711199a1b3436e8cf918d60404238420585c23164209827d0936136c0878c61051a0a3c00f8187029e00b4217820485c309f424d847705220a5c14a8cf1003e00b40a78186827b337c3bb4133826609dc54983d9010e2d0468384bf03fa043c13a813d003e0c7c1708ac18a9615fc0cb8498827b0b840d9813d02fd0b86016811f19c504ce13b83d915262d046838087082609f424d813305c20a3426b801f191a343c0878ac1005a053c0d9817e9583104c1a98ac119ea1dd2099c27707b22a4c5a08d07010e104c13e849b09b6319c099820b19e634240168c93036e15fc29589649a1309f46788d11052606f400f4133893609f46838c6709b6021c209819f0266007c18f829319e200b40db857f0a5632746844133882606f4688802d029e04cc0bf4d11868a0d4c2bf4d0f841630a467a8cf299ef33dc6798c891a1b28f4685c77118ff14b43b9413d829e068463f801e8267126c099813d035209ac2958d098eea322451e4d07810e09f424d847705220a5c2598295003e33c40168d05829e340e0d981fd02fd3406397845b0db6222a5a0ca93168232640164cff8bce265267ec62713c2186a67dc78303ae08c431386610cc603840d54cd58b2a1c2c3668c5919da335423881070eb614b43ae4ccd98b2162c38587110e121c4c36686dd109e1b1c63585c908da145c0c985050b561ecc666879499f333dc425858b0e161c44384888110ce1b7435885af18d613e428287cd0f661e5448c88ed155e00dc2fb4cf78f961f6466d87de840b336466b8cc5193e08142c587210faa278c3d34cf58b2a1c2c3668c5919aa31a464f8470868f153c2f5834699e71f543ed8cdb0f8d33c6209842f18c7318c62b4cef810e007a676ca171479313e25e84bf189d33ae10384f299d3162c38586cd0ede3146628844119cf13e464f4ce58a6a18743e44ce3869e0d4c24c4ce1826606a264fc1070ec129de3ca87cd0e8e1d7453b8c9e99bf162c38586cd133d212e3ed87df0fa21edc3eb87990b16116c4254cdd87de1e92661c70b10aa330a66dc5170fd223f266ac7c70eb21e046328cd499b3335c2388b8f19461e9c1f787da99af1f243d78c71194933560f08a3c99a715046254cd1999e1e8a656ccad0f6d333e1f787d0999b2c745b64b9d8efa2e743bf4ccb8f522e743db4cc99482122a425c52d1096222a631ccc518c6162c3ea8cc78f2e1e9c3da89698a5a116c4b44cc58e161c2442a884f0b92330c29687d10f62)))) (q (q (ReplayFast.packedGroup 6 0x1b1c30e85cd054202f41c68393075a00e4032874485a7091c23083750b161c2c38887090e2622044338695109e18f436385c90b9a22a40c9852d0fae1e543ae89a314720a841c68393075a00e43a38065000e234405e82d30fda11244018603842e16c2150c5cd0b92064c1ee8c0d0b6211340ab8bcc848f091c3e787a70ebe1e5c3ed87d507de14b461585c9022a1cbc39687330d56219c3638a7b1762278452485010ff9091e2c5870b0e121c4c433884f0d8e17242e68193048e14b43e887a30c3a333c53e42478b9a17240c987d70f2a1e941f78bcf176101b63bc806d0992132c03c824709360a843e787970faa1ed4170c52d1a02240a150c49b1096162c38587090e26219c42786c705421d6c3e68c5b0f62076c64785c9045a14d430e8b1d04620f743c1838d072630f41e08073041601c45a642a18b161c24358884f0e221b7417083d505da0a843ca87b30eba226420e82a908560ef648c88ed017a16141b78cc88543162c38586e508b614b4271850105410b862c587130d8e1c24427870b10ce22041ee8c0d0b5a055c15087950f66226420e8903163a10ac55785390c4d0a862c58709109e1c4436e870b10ce14b448288ff17b213fc2e4818f13c22b52123c77500da132c03c849b0ee2162c3b98709109e1c4436e890517b20a8c11684830d72091c15083ad0741091e1eb820902f23032036c4c90996126c0368779048e0b842c587090d620ef43d9841d035d0ef62c58709109e1c4436e870b10aa14b448288ff1206172419d8cad0eae1e742118a7b148106c607e81150c4901b60d884c9099601e41de83d507ae09e4101881f07420e9c1e1806d00de2d3223bc2fd00590ef65ea82e3803a2f9a170c7a70f2e1f543da8c5512d106c6265849b03620f54176877902bb1dd450b859503ca1c2c38887710dca1b7468685c70ee6116c47f84eb09c61da40c780f702ba052c32f8b390c0506c6265807909360f740d887dd0fbe1e2c38e858a83cb285c2ca87091102213c0f241b18eea0f742ca870b0e22219c36e877703ee06c41518483021a09ec17b8be685432b4c1d3420590f619820f2cc9b03ca2f6404a87d083cb02543eb41b1920a1dc20cfc1790411061e3e789050fa901e60b784bb00f10376016808907b501e603c80dd07fe05bc1928187097a0a8206ec27705c203741ed808902de01e4192818704ea067c60683dd04fa126c62784bf021e079461481bf036200b42a4835506ae15cc13780d7040a1d7c3e387db0faa041c2298b8d0d9e1b12102c58b0d921c4a0f2c7750b161c2c36688670ede31440fb87d6830f12cc0b7c16f030e09dc03c832501ba0b8c1ed80891012088c1508c8104ea135c2de856703ca08121a3cca50f5d0b9600a8cba830f11dc06e8079064a09dc13a83db0146022400f82e3044614a42b9856703ca061a171c16f05c301e4192827701ba22520b7c0dd02de067c59e416f82de037403c8325098e09d456b84d309aa09dc1ff8c0d033e09f424d83db19160b843bc876b083a1b8a170c5f3037e30a4137826b03d602720fcc455111505be0cf816f01ba2cf20b7c079070e03740b78275074107960a78cbc82df01e41ff8297181a0f7413e849b02de0a3c0f2871f109622c42c5870b0e22219c36e85ad18d613e40fbc8e90f09079613b889082df01e41ff8297181a03741ee819f04fa126c13b828f07b6136c0b7871f109622c42c5870b0e221c2443386dd109e16b463584f90f66107459f889882df06fc400870f02de327209ec151021e06fc614817e827330a4104412b82aa2d8a06ec04b00f20f3c1e68325033e09f424d84c709a612ec13a82a1181a0ffc06e812b086607e464c814f0eee0824105876f19b61dca06ec5e701b904ae03c804b098e0c9426982a107fe303420084d50976067c13e849b0256104c1ee871f0dc617cc6148a23141504ae03c804b098e0c942698c7f054102ae0a888008097067c03c83cf015620240258b6104462072025c13900f202ac202812b0fc60c94025413980f202ac4048435086e1794649802d0a9e2ab2025c41304fa126c02582a1097a135c62c8bff11b233543ba404b882609f424d8291099612cc46c83bd12aa005402581f100fe21046558697026629dc3d940ab80f20c940958411014e02ac3f1827508260f7413e849b027210c4219813d05421c7c17182e5097a135c1ee83a500ae1ddc03f81d103ca1f543e787c70a5a24e20f2cc31147a1c2c6368c64827b04e42178c930fc62d8403c83250256104405680a7079e067c24d84b3086208240ca81a10afe17d413481d10eea104c6868778827301e4192812b0fc6104c1ee8139086a10dc649802d068e09f424d8c910eea162c38e8b9c827309f424d8c57192204e41508cd7194612f428b8cc503ed04e613e849b052212cc631412b833e01e41e78c0d064a0ffc1c382970fc609d4209827d093604ac6588b61029e08241058c2919ee17d4170412b833e01e41e78c0d07fe0a5c1c58401070e0a3c3f183dd04fa126c0958435180a324c2a783470366053c4aa81a90412044c105813d097e04dc09c8cf300fe162c43581e4827b1dcc67487db0f8e1e1c3af88fd15be1c82095c07907fe0a3c14b87e304ea104c1ee827d0936319c38b812b004e2cfc25f811f093214ac3b9813d122a1f6a59fcc671096) (q (ReplayFast.packedGroup 6 0x219c339884081ff079420980ab1162019426d82c70936258c3ad87a30fa2282c38587110e121c4c42a88670c1a213c3638ccf1762108421185b10a0614144ea80ff03b6061653685cb030a063c09340ff81fe11ac1c2895f012e20324eac62713aa1982505c1db0b19258e458806509b60b1c24d89630eaa1d8421084230b160fbc38587110e121c4c43386730dba213c3638bb1176a14143f68627042a282c401869f160d084e282821292c7126c2c588b100ca258c26d4a0b8842108c1f78627066216c44eac69f012625a61af845292c71ddc38586cd151619cc24d87110dba045c38986c710ce0b1c21084230fda189c401869f07ea0d7c2d8809308a5085621084230fda200c1fa82150b6124a62d683dd02c5045e08b8539175124563d482851922234618b846c8ce7219c36685030ce63042345c4550e161b344108a8b0e221b7443388951006186c34581151173292c49f48b180ca1dba055c50d015620240b1489584322e62351c01710061a8c3f6835f01721142435c49b04fa24a40b7484b90060d7c1fa80e1089d21065cd8b48822b0454156848a90430a14281846c903f172439686e510ce1cbc3678939171a145c47e882b0626059404d83350e2f28d417846078e161c4438486cd10ce1b744278b8d0a2e25dc47e8905176a2f640b2831301362b521cbc33b072e0ab20f2c06518b2126c0f285a90c0e1f143e6875d1606041c0ed84f70b1a01e438586cd0cd211c438b83150f4a18743c285f1103a055c4048bb6903b076c28486ef0c46010c0e7461d820e076c2c6870b0d9a11c458183150e221b743068b570e2a1844334861d0a6e1f8c118824f0a121bbc52b86228fc7076c31386eb106a142230ec10703b6163438586cd0e221b743348b03155226146098abd039d181e03281e518b2126c303875b0f862c0c08381db09ee13f427d858d00f21c2c33487170f4623643ad81db0f86041c30e471787fe0e4c2e08039170918763c1858d0e12213c38586690d9a1c5c299861d0b9a08c45158043041e072230ec5330a6a163438586690846187238bc7830b1a1c24427870b0cd228f42e580bf045e108430eca570cc1181e0f288d90a5a079403284db093633b4209860707fe0c741eb856b00f20e341c983b71521181e2ca87110dba23fc384884f17b214b467689050e161b9433486cd142e31641e2876f031e02fc19d840f0c0e1d5431380250ca2186c32a8043162e0462303c40f031e0cec3038b028b27062427541e580ca126c0f282450c3a1f443e487d70ec2325c0ed858d147a164c3888709022e1b74427871712091876032849b0c3a1dca398c4f90d9a103c5af8c688e2f2f6419d8b3a8c3b30c438586cd0c3a1d6c3e186e9820e2e3230ecc310e1628542968a3d0826174c3b7460795a213ec32e869b03120bc441045d38dca219c4bb861d10550796032849b078a07922b6c78311ee1f0a0f2c5950e12213c38886dd0e161b9443386cd03ca31643b787170ee61dc43bb8c69176a2e342e384f911fe24144bb88fd06260594079882b09ca0cec303814a848f2b8c243415d8dd21cc2032c15d0a3a01920fac30307b1057603284f70936142c26584c90a42147c453856b0ada05742e98c29010e07d40698235048e3034572802c8ba730a404383d707ba029c13981d10ba616343ba45d38e16219c2d6877683eb09ac13780eb03e9057624d815d082613dc3ba8a170b1a1c5c38587df17421e2a123c4130936091c3bc4449981a0f5a0aec4f7010e126c1eb808708020f6c176815d0fba1f7c3c58cc118f105ce0b9879885fb2754474417387de1e32099c079090604cc265810d099601940b982fd10362cf43f185d308911fde120802c85fb0bf43fb47e3833e2cf40668d110e3f2654016471d886a2fca099c06500f2120c38e84cb0266175411f8241040700b410182fd07b51c7603c848309960434265806502e60b8c099823f048200b42a682fd0afe0d0c5174133833e0f3c59e406580f2019409984830402132c2b38bc8840308042dd4717942e3432099c77902661dd2387c84f191e316c5ec8cb88267132c03288d9142e126c09984131a1904ce03c806509062364265849b021a05e429485730ace165438886dd142e04cc224822d0b2a1c244278d0b0b95112608681730d72067c044844882670bf41aa82a3057a1c3c3e68c5b02651c3e48287728dc722e42e546c9856609ea34bc3d707aa021c17b801e8c3b0f7417683d4889304840d4802c833f1ae40cf810c877b00b4196c08910b9019603284cb00f2120c35c880085a7151458841af84f20e9a036c3010a8613b2032c77900ca01b420984c90996126c0d787cf0f2e1f543da852d12c624ca0d7c0790936104c0d7884b0b160b4c38587090e261e4c3e68867109e1b1c2e485cd032608b430e82a1016208c41c6839308861e0c1e08073068a0d2c038832b18522d32169c58b0e221c2436e884f0d6217242e688a90a5a1e543d9875d05520ef20d7c32d0b161c2c384885510ce213c35882d30b9217340d787d10f261e8c3d881930a660d9c52d827f017a11241fc86610c4b085c5554449921a16c402182170cc10b4e42786b10b9214b40d7406580da104c26484cb00f2126c21784330eea091c16987d10eb61e4c3e6802d03b606042c88a3d0e161c243898867109e) (ReplayFast.packedGroup 6 0x15cc64e4105981a1444082416f82de09dc57089ec84ff03fc26b8766830f026403280ff09ae126c0c387cf0f8e1e5c3ed87a704fe1cb42e4852b0f4e1f6c3cb866d09ee2c8213fc4550d9a219c41b882115b6225408088b90c35061e26e809900ca03fc26b849b030e1e4c3e187a30fa2162c38587110e121b3442a88670d2a213c56d88950b9217340c9827f0c361bcc29d833d06660b3a13fc2810b0a09fa0c3c76f09ba135c092849b08aa061c3cc87a90c0e0a0c5c8810902020dac18b85090dd61bbc52586ec830f115426b849b0b161c2c38887090e261b3436e884f0d8e2ed445481870ed219cc43386cd08aa2e442fc81670509061e0c3878c850b2254080861b14961bea0c3c1730509026603280ff09ae126c04c87c70fb61f8c3ea87e90f9e14b422a87970b261b64396818711fe172c19d818f017e0094313865f0dcd1fa620787e915b51b9e27c8189104e139410c86e70c361b3c14047e38fc6104c0b18511129120361f985030b591f8e04c87a70fb603fc26b879700ca1f1c3e7849b08d70a0c22a8421084607241f7866d08d6141439086cf0d562f92235c45515b6225430d86270a7203dc36c872d176503de14186cd10aa2f9204cc06501fe049424d83c50fc6316404c87c318ca1f142c5870b0e221c2437286dd109e23fc4828bd9031e0cec56880bf0c561a6c32988f901ee046204cc7e300ca316424d83c501321f443eb8c970b16056e38587110e121b3437286dd109e23fc4828bd9031e0cec568865d0d3623e40c484fd02b611ba04cc0990fc603fc24d858b09ae126c209846b181a1a5a235c70b08d6164e43386cd0826174c296853317ee1e4a235c1570e12213c38886dd0e16219c3e68673176a11aa04cc7e300ca316424d83c501321f0c63287c50f921e842c5870b0e221c2443386e50dba213c47f890517b2063c19d8ad10cba1a6c5d8850109fe0bc42c946079192203204cc7e300ca316407f84d70936250438587110e12181c36686dd109e1f443eb87990f52203447f890517b22e44141865109fa0262303c70b0c0e0fbc42546078f46181c3d24099831e03cc56a8ad10cde0262425c6cd10aa219c4bb85b10f2a1e9441b828316191bb604c86228d170c0c13d891114110dae3e887990f5211541418b910b16257c080870b0e220dac2ff8a4b10aa276434a86ed0c2a0e1428480410d15207e00482d48fc7104c03280ff09ae126c3f184f70a22058c2c5870b0d9a219c40f8841901a1f2240fc4f7125120363e887990f520a0c60847e388262522351c08707b51a2e004831105a9113e5a8844b10060cbc222c6a103c90e5e1be8aa6844b1f3c3ea852d103e1724491818681ff03fc3ba42158e4202541178840827b2a2c282813c83cb1fb41af80db089d07262818821027b1fa45d840ff83ca03fc0fa806509b6079407f868b027a0ffc0e4413d80ca0e5c3ac81e50936076c2c68709109e1a8c03281e501fe136c345813d00ca126c1cb875903b6163438a86110e12213c38588670f921e0411287f511d208bc22283f3175a0852364c3030d910e5e03284db03ca03fc1cb83ff0a1a01e42e0838d07260edc5ae439783ca03fc1cb81f58a2227b4606808703e90e5e24d81e5072e30c4384884f0d4717242958b20872f019426d81e501fe1a2c1cb87708d17143c17d836305320ff4195439783ca03fc20983970a22058e6068162872f01940f280ff09360e5c3b0813d0ea2165438587110e12219c33986dd109e084c5da8214872f126c63b806503ca03fc1cb8acb0eca04f66148413027a058c0df8cb4827b04f4606446b8842108c67e439789361c4436e811708aa1c2403284db058e08942e380bf090e0cec315868d072e1bea112c1e501fe104c2e5852b172604165fa8c0c81ff1dc407f806503ca136c23581050edd0726613850d0b810416286807903920b1c24d81050eaa162c38587090e261b3442786c708aa17244548539050a0f741f683f10d46055c00f82250b8104162868079093604120f0c45516060784565870b0d9a19a40e58985150a083c18a8a468c3b0cbc24341058ed20724163858b0e12213c2e485390b161c2c38986cd0cd21b1c08241c98a1a0bec1b184030655041645484550a1a0a141ee83ed07e21a8c33d810502d22a141be81c90be2221a0e4ca1703910a16226844b0172189c34f835f050a0c44236446b81fe019426d82c7093611ac3d087c918e2162c38587090e2622044d18867109e1b1c5d885b10b9222a422581690a720c44351446b81fe019426d82c7093611ac3aa87610b161c2c38887090e2622044d188670ce61b7442786c717622ed445485050d4511ae3b481db08aa03fc03281e509b6126c2c68a3d0a5614dc60b846b0e161b34163849b0d161edc2178433005a24b40a989a688d7126c07f8a3d0a560794235801b189111ae24d806509b60b1c07f846b0c3a11542c687090e161b3451e85390a6e213c2e68c170e261b1c33481e509ba1a2c64f892d150a13dc18a813d0fc6058c05b89c68c3b11542c68a3d0a6e305c345878888d703fc03281e509b60b1c24d8acb0e161c44384871310ce1b7442786c7022e11ac3d482130ce622a42e682310fda189c34f884a88d72b2c22a870b0d9a13742358a8b0c3911ae38886dd022e11543858709109e137445485cd0c3a))) (q (ReplayFast.packedGroup 6 0x135c0c680a106f60a022b3c065031a159c21b84350e3d159e24d818d014203d62c5837b0ee61ddc38886dd0e16219c032818d06d60dec62c849b0ada03d43c887af121e222a07ac70b10ce1b3424d89770a2e0c4c07a439789fa19ea0c8c5930f21063603281910862104c2f2837b18b2126c0c6858b0e161c4438487130d9a19a436e86b10d8e142416384d7142e146c19d87d10f921e243d487b7122a1d84628836712d6103c41f83968677162c38588670d9a0cec2c5870b18e21ab228dc7d70f0a14c430445098b161c24358870b10ce146c34b8173195a164c28484f91899063603281910baa10dc21a85e50ad615d42b3857306f6126c1ba89410e16063416384d70ede14f615387770657316439842a7942e1b3462c87c50f9a1f5c3c2875d18d22a2c5df8107044b140c112418d98b21dcc3b7849b0eee3224385886700f219b415383dd05da0cac1ec8cef09b623f41058c8d005903d6433897707ba23f4366849b171a059404d84f90dca174c1ea82ed09d203d40c68bee8323064426b80650bca0dec24d828086772e344f181c685031dcc3b7833b0eee0f741ea82ed0b2a1c2c37288670d9a3164140433b8b2a1c2c433861d0cb9064634580650bca0dec62c849b1912163438581910d2e14c41ea82ed054e0cea298ccdd0fad064603285e509363224345837b18b20f5c1ea808905da09e437381910ede0a9e2c6866d0e161b9443386cd0eee0a06207856d0a2e23f427c882b171a0c4c10c84e90a6204045f7419189b604942f28c590b8a126c3e287cd0fae1e143ca821103ae162c38587110e2a1b3434a86dd0c220a0453786170f660fd40fc82a90c36200c24586f30cca06440d5853d16660a9a373cb19035d1aee4bb87a90f320a0c648469798b21ab434b87d70c121e12356c7c90c121e0234bc8670d9a25dc3d48799108213f4620468b87ba01941bd89410c2f1c2c43386168cdb1c2c30ec8670c39185e2f286168cbb181c3e4461d92ee1dda30bc7730eee25dc303c8e90f01164e3e187a119be1eba297c8090a4a14ba1b5c43106d61c7459e854f005a10c4065c0cf019606bc1ed427183ce09c21bdc06506f615ac4ca8541180a175a297c809080606f41b2857e8a131f4466f87a8875b0c0c5a0437b86f60194669808700ca15041d68435086e13bc0a9802c875b019459e887710350dee659806486d710c42eb433b98e21f2218ec33b063a16ea19ec4550c5d0cee28c8405100e16fa199ca91187d0c762018c270b790b3e1db838c8543100c2dd428588aa242a13fc5190b81011635d8162806700cc0224225971627320fac70d01c60fcc1fa845110061a841af83330c3907962f885c304e603ac444406580ca1de20c4c61b1006189c35080db12d1045622a861b100622fc34485f70d42079420f811482df14bc243833b089d059e0ca857e82b7034c52a41058d5a24b2050c3ff11c216ec4448987014230ea07fc3670ed102ae614823504dd01c6366866906f624fa032c77500ca02ac03880ff09360414209816f0826135c092849b02b60ffc4718b770ad601e42e0820b184e0c142c5870b0e121c54366884f0c22059c3e68783081e17342e4822f0a6633ea0b3c58b0e12213c4dd878503ae30f20adcc590b16104c38587090e261b3442786c70312056c3e681670f45056e2098709109e062438986c70e161b342d489bb0f4a056c5c841898f2626ec3ca41678ca217e42e485cd09ee13f429585350a6603dc1f88661017208c4228878306ae07d2082c0710936019407f84d70156041418e856b0b82088c34b415b8bf2059c524850901ee1bbc1f88622820b04941e283dd10120ffc0ab858b0e12213c38886dd0e161b9462c81050f8631943e285cb18e6121c4dd8421031e2b4432e869b031223e2082c7130d8e1c24427870b02b604144dd87950f4a292407b415b8d9a1e4c3e687a30ca203da082c7110dba1c244278225020a056c3d241058e221c2c34a810482b714b40ad410590aa0a0c1c280f7008204141ae8617103d08963ca8bd9120a23fc20e84210846063c318868f0559061e61385c0815701c40c380aa83eb07046424187830e07d42b38ba283eb143440941878a1a20241e68890815702ac03841058d9a24fc58a847081330e341c983ad152101c6032849b078a026403881050f8e08943ed410580e2026407f84d700ca126c082816f98ca2592082c49b00ca041462c83c5030e1e4c3e684f91216162c385870911021b3443386e5109e0a040b785c9155e14d429981010cb61a640a582f109d1061e24d88c70c9d05be282890b02ca16ba082cc9712c901c6032818700e2041424d87cf0f8e115439786db0d9e21ac13f4105830e02642e4852b03ea2c82038c065020a1f2404c849b01fe135c3c881870b161c2442785cd045a1f0c2e485390a561c2c43387130d8e0a844548669110205bc16780710f020dac10881d713ca1fd2082c49b118e041424d858b030e1f4422a870b0d9a21ac38886dd04ff0c0c345808708020f62082c27f030e026407f849b0b921734295822d0b161c2c440810502de0cf403887710b921734433819311522b6c1b5407189ae0704142838d0782079c614826900e20e4a1b5caaf0c4e08c405e89190efd0cf62e4852b020a0b3e1818b93165e2d82142c50f05f62ff419584f103fe) (q (ReplayFast.packedGroup 6 0xfbc57d8b4314f61cdc13e84c719fe179c5548a990e3a1d1c016845b0ae602c412347318e620cac3b4874d09b61ddc26786db0d560fbc5a1827d06ee2a64474871b109e240c3cd89330fb11d363b487310656136c3bb83ef15f61afc3a647318ed20cac11285288ddf10dc376c2410bb514a629485e70c2d14a63bb84cf0d560d9c57d8b4304fa2a641bd8746844b178c2948225184d1bae2858b2081bf037c22646bf91d222dc4814557877613645e1451b8aae11160a9830309e90cae195836b8bda2ddc2018405184e22242de432b8eee1dac3b486a30d7e0d9c195878118ba31c457888e90e861c8439286ab0d6a1b1c5a181910732112c13e84d307760daa195c36706561e0c66888e90e421c6c3558add109e21ec5a18a7b11320a0c117844486571d9420e83ef06ce23a4390871b0e4a1aac35a8add109e1b1c53d851b08960cac22646bf8fa61e2c3e584550d7d1b9e26989c08d7f1eac1f78a710d772b9c47446a38bce1c7435d84371581045618086a3022917f63d58a710fbe1cac1f78be8888b10741f7836711d21c8439286ab0d8e28742fe84448d77179c67f87f70bb518761f7885510ce2e045a142018bd61aec38e8c050402187235dc5eb0bb61c7410046ad87761d0a350c1e913591a5e2f981e9038227f422180d313ad1a2e2c0867b932e15ea336c1eb07762c9a32ec8f10e9918762a785d88c2f07b44d744db8bda131c26d437d8bda13541be460989a60eec4bc45dd8376042c22345d386c6227a2e7c04307e20e022dcc043070102361b4808c8b2b1654502406983aa01a22cac5b91295164e24e8bb48aef0fc4456457388b631122b3c3df122506c622e81b08abf034c2bb453d86d22cb2297c49d0b210bfe01582fe8a4f0c1c178452182fa2112223c1e717bd0cae06d84470655107e20f80db0899146e11785390b9d145e20e89ba80db142c03641758806101440488890b7a05d4284c58313f60d9226dc2250a3a22f2065c5d70bb61c742a780ca88d70dbc2fb444f8bd2167a16fc5f30b4a070416f8582872f142c23d847d04ee2a5a1bec1ed0b3d0dee22d862e86ef07b435f436b85460d5c17343478db62b3444d80fb16950cee3c983bb0e89032e065802c86572b8c1cc42a78ef21d9c3b582a70edd0b3e19483210b05072655c837e83471e6c3b18a7115dd04f6141897e82470f5c1ea82791941045e0d1812281eb03d43a540f7915e121a05bc13d08aa072423580f7106e25bc36186d90e5a1b3c22681170b9a268c0ec80b70c8d0a9e20e880a85431e9429687aa844b149c1504201847608f401641f987de2faa0f0ca590f6906263b488ef0e7105ce18988d082670314067807c81eb1ea447887b680cb03d4032817303c210d421b81890266157c0fac99300590626032818902e714740b941e181ea01940c481330abe175a0c4c56b026505ce2f2820082df1484453808708910116180804481eb03d43ba411593da01b207ac06509360dec07a85eb06d605bc08a87c30f421ebc3e283670b161bf4385411581ea236407a806502de126c2f5858b0e121ac438886dd0e16219c366836b06f631643b981150eee2e3428b8977038e0ddc37d4115822a08e42f5849b09ae1da435d8ccf02e6337c4f3893282df1dbc24d818902de1c2c618416f81ea01940b785eb01421ddc03282390bd607d421a843703c200b20fac5d30a5617720f0c0650bd606362a78b68831305bc03280f50bd602841b5837b18b2126c26b81c10b161c2c38886cd10ce1b74435823903121f443cc87b7126224ca0c4c97711fa0f74105826b071a079c1e0416f86f6019407a85eb01421f5c3e2837518b2126c0b784db058e1f342c5870b0d9a1d745458c6903b6041c1128b0282df019407a85eb06f61f1424d836b0f66162c38886dd0f9a135c3ca8bb903f104563ce89e30f6d03d6032818d06d60dec62c849b03ea03d4209858b0e161c4438487130cd21b7435886c7054e0b1c26b81e1022a05bc3e187590f421e043d78c4506ce296c41f81890f422d441a3844d089602d41868c0082df316420981e1022a10dc21a816f03130f7460f416f8b161c4c36387090d621c4436e870b0d9a05bc0c487a30f0600b4207865106ce060422783988313162c38986c70e121ac438886dd0e16215436681890ca20d9c486883f089a112c048835f0d42103c40141898efa071c3aa844d0896103c54280e1061a27320b7c7b10f3a1dfc3ab865116a231141cb816f031107862c5870b0f8a1f343c2875d0a36041c2d481e0854f126c032818d03ea03d421b843508260dac1bd84db0a1221642978c1e81eb063407a84d7059e0b1c0fa806506d60dec62c849b054e045619d81150f910b3e1408064822b165438986c70e121ac438886dd0c1a1c2c33486cd142e0cec62887d10f121ea43db8761122a0d9c2078c4512d620fc01e837d00860452153c49b0b2a1c2c334885506d631643e287a50eba1ecc28d810706ce2c0c2d48c1f143a20240ab881c81eb019407a8281983e20242928223120d03d624d80f483eb126c2b384d70b2a1c2c163818d01420dd41bd81f50a7a1f220fac49b06f60634050856709ae0dd42ca870b058e0a0420982a70e261b1c38886dd10ce31642b6832b0f0223a43fa83dd09ee140403c81f5059e1d0a195c59506561c2a140c49b0ace) (ReplayFast.packedGroup 6 0xee457e42e396ba0822052c0a5009104562a98b7281ff01b407f837b086e09043778aed137e178c0448241086e009c1eb811505c626f21bdc0ff0bce33fc38e802c851b08fc5fd42438ab20a32115c5210af905760ae84ea81ff01b41158243004e03fc21984bb0d2e17cc25d811f092e0ad444682df85be167a121c06d0976090a123c93b0b91090e2b080fe845701b407f84bb0b060dac209822b12ea0a8c1218433048e1acc3b5809d0731090e222802c845701b41b580ff0b2a009c121827915260b8c11581551601090e03680ff0b2a009c04480d308660dac25d85830826124424b82430a56047c1ec827706f614542e4872d048f219c1234595897615862b08583869e0d4c248456188860b040d044458aa611120cdc19b032e124a2a2c283020e1d4a247c7ab0cba1ee214ac1510a2213ba0efcb8d03bd06be247857c822b08ac1eb40ff80da12ec14a836b035e01b425d82bd046e033c0448115045a329c1ed83d705da0f7413c849111ba125c430852b0ed20dec07f85158fb21f2c22b85fc81ff172c07f876f0e5e1cb41b3862f08ce16aa1bdc4bb090211ec09785610b3d045603684bb022a01b419682bc848f091c3b242bd8342223c1a88492835f01b425d81af052b1524146c2bf092106be14a85f306d601b425d81af051a0b8c2c181a1005a0ad40dc854b0d150a8602c80f101a90a561b5806d097606bc146824304f203741ed854b010e124c208819706520c842be428d87aa0f5c0448279034106be0d7837b13d9090e1b582e300da12ec24b84910a962f6c0aa808904560822101c2bf0fe1077e5328794835f0cb45a9802c8347115c0d141a1892e2f6c24841758b9a22dc2d7412382f6044207fc7b30efe1ebc41487b68197054428a84f2813b03fc3b5407f890205ec23d406d80da01fc21885e7019501fe036809d131e01fa090c2a10f450276036807f0b2a181c0ef8123082617cc4e88433013a015c217877702422d8411a81b902ea06a434581a101da02ac194898c834308d40fd820704d60f642cd8279074905d611a852b034205d41058243041105d664181750b910276036807f0b2a048c2f989d1085e131c5b08235037228dc4628581052a0684055809d0271048e03f860700da048c17181df0be627440d78237046a080a0d7c5f30b0603b402b81af074e0f6c15e81fd0519077e303806d03be151428789488a8b01b42a281228c0f236403f459593a601fa2c1c029004e022406e8155063604e22a2c41106f7021c42e432b8bde165445542b389aa1afa0ecc78512ee1e020bac8b7103d01fe03f806d06d605d40ec82d30eee1de415984130fc61cb44338769063b0fbc30342b3875e0acc1d042d389a60caa0ecc06d00fe0dac0ec81df86062d842a28b2e83b32f8c36440b78b0615e40cd81c280ff1de41b5881d0eca1da41b580b70eee0fbc03f84130c261f8a03fc17506d601b43bb83b3002a048c1d083a305c609e402a83db010e272c077801f00fe0ca419281d10dd6131c23d40b782ea02dc3b4806d0f1a0c744fa81df0ef61cec3a881d90f01077e0ef87f715f608441bd874514f21cf205bc31d00da1e340ba8777104e10bc21982d303a202dc3b442d38766168c2d0802d0ad60b4a05bc3ef0dd61e0c3bd87510f02233c08380b68dd70fbc3b7874f0dd6041c394482780da0ecc09183a107460b8c13c805518720f6c0438c4a863b17b418e417580da13540ba83af0d7e0e5c21980571369207e2d885af0a6213e4638481d903a1da2303c1f713c6181a0bac76900da135435f8175103b1ddc409c7470ec91fde57d874282eb17b40ba47e38c9e1dc23c6c74d0a1609dc1698ceb16c20f6a3a3cafb0e711cc6453847a8dd723a43bb46bf83da22ea26dc76500c61ce223ec47b0b820a54613441f821611f21cbc3a1074609e456983da86f72f843a8406d80da1daa195c291146d040e54f85b080eb2ae4477406d8d461dc43b4806d00ea23643bb876f0be6040c269859f06ce11541f78ab914bd040e1f782a680db1a8c03a88d300da040c3b442df83d60efa081c4c702061de2036c4c700da1d3428583970be6131c0e082df118a160a112c3671165040e1b387770ee61dc41f78b970a2d01d63b5832b0ed2040c1bd82250fa22dbc263897919fe179c2cf871d00de01d40168437048226c21bdc78306ce1f4c1bd84db0fa23344474871b109e21ec44c8193083d0dee3e984db0fa2334435f41038656040c1bd86a30a561e2c29686eb0f090dee081837b0a5633fc2f388230e3a300a1bdc76902060dec3bc85370a72107e20e83ef11d22bcc39087250d561ad43638a7b14e6107c4c0437b8656040c26d852b0fbe1bac64b410382061cbc1bd89030d461e2a1bdc32b06f608940818721048f091c3b4452983de167a1bdc1030e5e1cc2123caf90eed05d60ba8b7682071da41b3832b0d56091c26d8cbf04fa1d341bd87848017185430d800b020604b2123c2470e8e1da2123c2470ed20cac11285290f1a126c3b085e7094e167c3cc860903dd1e363558b4304fa126c51b42478ed2091c3a3c32b0e8e136c3bb474787de1d1a3a6c4c715311d1e10885b10e36213c398c9030ef1091e19582250e621b6c3b482470e8e131c30483970f3224cc3eb47478d562d0c13e84c7146d091e19587310ed208943bb86db0d56))))) (q (q (q (ReplayFast.packedGroup 6 0xb9e34582e702ed0a86150819b0a9619ea1cfc39f01a2068220dc583034203441d2408d811a17221aac8a314ea015441741af90ce21541b48b370b5a0dfc0b48097062a186c00b86f110aa0dfc18a8a7b035e17da1a4c41d082a1de4197c0450ed90c9e42b85bc85d72e1c44542e993e62ef2173c365003a070a171c27511b90b762128a9a856329c402281b5856206d43ce42d9941e1dda15bc72b0fbd0ac60da89aa855f1cfc493877e8543066c46d429b88321db2148c2750e090a361d5828c85030a041d58a12851b1c14509828180ae034413a8ad684e314744ad42438be6221206fc3e501bd08fe3cf87bf07be1ea20d7cad90a0e05e622f893e82db130c2cf411d8c621a3c1b382af0731037615a829105d101de00f88751351006e00781e7023a07046218447005a03a400d817b02da05e411b80dc8037003c0e081e71886111c00d80e9023a007c08882b505220ba40d7819d04e6033c0548076835f15a4619401b803600741b181110536229c0d782e88403079c0078bd083e710fc0228442836b0da41b387ac823b04740da81448077077401d41d9896e11ea0dbc1ed165506ce28887030af506760748270808b011407f819c835312cc248419d84021dd402282810eee1d9439180a482df0aac20d8a9a822b0a0c1c140ef864e042c00f40ed8986045202fc3ef0e161c24389888110aa1ac436389a3121a2a6c52d844b089a0cbc02f40b5985209aa02fc0b500be191a052c1d7128d0286121879309521f0a03ec7e10b1d016e2628494808b011402d407981da09ba02dc079051e016a03dc27907b5016e03e807b0692016a03dc6a300f2027c0b788a080b706a403e805b014a10040d9807b0a9a0a84016407b8d4601e403e80a500b606a403d81f3181a027c016836101de028438240ef80220ac417440a186c2078c16e847706a9016e03e86a300f2027c1db805b0112090403d83db0bb609e42b482e680b701f403c86a3013e06a40db840107ba028402d407b8482178202dc3b701de00b41b082eb001e067415b81f10072016c03d419d83b2067211dc70b10ce081e3b788530eed06de14683d4836701e41d48396835301f4103419d8fb6178c3c38c890889029603e851a813f12f4032407d80f20a3c602807900fa1324540848100fe0edc606839316ba04340db809f0bd608ec052409f981a0e4c0db8a9100721a8c03c823f041207cc0ce84370ee901f62a7807d0bd62da203ec09f0802255404f8c0d03660f341e783dd0a9e10c405080790d4608fc0a78707041206a4115827b041614840898065054615f416b82d90e0a0e4403e803903a213e417187db0bc62c9227cc1030f910b8e4cd87cd0fa213e44fc87d0813f01e45ac8393013e0f6413c83d905da01e41c683b70a9e1a8c050823f05c617640a4819d0bd632a43ba812f0e161b943b787770ee613e4274451b891601e224cc4b700fd12360f3899889170f5c0438b58886f04bc38586690fc2134409f80fb039d0b8e1c68393076e2a44171443586260c3422543d38fae115c3e4422b856a09ea03cc0790456150414a8162845701e428d8c0480f301e4351877481e70d5c48b407981e60d24115807907fe0f7414b81d880f308ac1ff8c0d07ba01e4351806500fe07663f0858f0e16219c3bb81d90fc2251a1a4c5eb12a508ae07983d504560a361eb808908ed090e24e84a30f2108ae07982078a9e08fc2f040f380f21a8c03280f3180a10d42a7823f045503ce0508437086a10c420980790d460194103802d03020a3407986a300f201942188297048503ce3da80f30f2d0a362a785eb03721a2a079c7870f9e1f1c24f85e305521f5422d87db0fea1c8436786b50db62b7c5c688ed091603cc1b785fa840f10dc21a82070bd61c7a103c207187e0a5c043827d00f21a8c03280a1086e10d43f0858f0e161b3443388590eee0a4c1b2801f180a06cc2be84f7051a304463e428d8ada1f32103c0790d460194218820704870e4c1c683c1008e1cc2103c0a10eee1f84101c58f0e16219c3b2877311ee1dba0f1c1bd028e05ec2be41bb8f922c0c3b0412f83c6163a06ec1bb04d204bc0bf40a18bca028203cc0450a8e01e406e8b3d04820a3425f802d04060d24591420380f203744be8b3c83eb080c016407981ba07d460683cd0a8e157c602886f029e06cc2b581a900f2123413d41f5983e037425f84b30a8e1a8c2af8c0510de17ac2ba856b00f20e4c01c81f507a609e424c819d0b6608242f1820b142a30f20fac27b07b2123410381a881bb07d4121828d04ee0372121c55303eb07d414685470bc20904121802c877b1e5c3ea87c70fb61d7c2f1845712ee12b41de87208ab303a44b641f58d4610d421b85590a8e07d401685eb0bca1754115839300722dd42d985e30fc21dbc2b0878509f21e222f1c7d50f8e13e43ed45b38b661e1c3c0878512121d422d9c7750fc21dbc2b0c5610b5712a425587528ac330c438586690ac2165664f81ce8ac3084440a422b981a0ff41e7814f03660d9411582088ab310dc21a807f090206840868c051062155608e8c2e877b1b3c083846e808b146c0228c050779037612180dc8aa710d421b82750341125608e84948a2b179c51444eb8a8e208a150c24101120a82222c211088913361da84cd1501011621a85550089111654f85b286f7) (ReplayFast.packedGroup 6 0x183e2f98a228c0f213c3f141af87ce06ba2ffc23113650d4e29c83528bf3179c67f85ef8322262a2f6ca9d0e150fae1f589de8bc70db43f3455d877222321ccc3e301490bf61b683e305fa0e621d2c57b13f615720d0c3a5074201540d045d186420d922d9c82f0af9153e2168b9e8a9717ac2a3892a832f065c08f4385889611341888804862f22a429b8b3080130a0c2548585171e17e408381090202292c30a861b062e0c441c282d500820022294c4b900c914862c588691129123e25f81c1068215f221cc851168d10a621482310b990dae020819a86970d2c2f7404f876a289201bc6b50db60e641ce889b006e013a109c721042610743978aaf06d6189a215c41d0e421cbc4f0842b06d6157c330440782020cac56c428985121a0c1af43bf895215a440b8440856f163c385886707ee0adc18a85ac877719cc2c9866086d708c44d04353845e172a072c0b901c90d4621180b90899036621180d8812f025c1c241af90aa06bc59a433b807a073a195c58500e10ca61d48a80859f154427640b7816e1e8a09ec89d02790af61b3887a856f0d9c4ae858e80bf1c2402f884f0abd09561dc85a28047008c1118807133a16ea011c5bf081227aa010c021004614ea120c3b90b4107562608240836f22940e5417581a60af20acc6df0dfd050626a81e90b4a17cc0e083b50b6600ac345413b803a0322070c0e108a104464dd890508260a8c56b401d93a603fc0db80cd076a004c261815902ea166400e8013028206f46068493092e20bc13c8a92803b04ec0918111003a14220bac4c30285056606680ff036e044c022805707560ed415b80f9828a1ddc3bc82d90ee61ce43b787670eca096422b85350a66038c3fa82110e421c9439381750cd61b1c3088231159e28e42268255125e18ac1fa861b0bfe04240ac80f8828b1ce40ea8764828705140a181bd02210ade02b804507561ddc16c876504b20ca43fa425986921daa066c2590a5603fc59581e9036e015c3bb882f008a0b3c20980cd06520adc1ee82a686531c6c42785c90ef10ade2d685b103ee0adc49c8c7a859f022415fc3db04ee1c12153cc3f0719096607f84c3036e0a4424841b7877206da120c3531125068e160849082db07b40b6419b8f3e2e5447441998b3a2ca42d0419188722fca09ec77d11de1cea082c419137502de3a28b2d0f7502ae3b5836d0ed9015e2a5876f00ae12ec3b8805709a61d9c02b84d50e9e041c1b5876d08aa126c2f68b7701560f743b48369027902ae2f6832911c1015e2f6805716ed028e01480270ab9015e05b85250bda267402b8565014617642cf8259033209040e140a3816e14944ce82410a9602dc28685251012028c4ce84f70bda02ac1ee859d0ed631643e081b5127e1acc08287a1032201d435641058c5a204408281c70c0d0416325860f0c5a204447881c905060414496833a820b1cdc1dd8752815702dc29280570bda28a4055819b0385028e02b85ed0b3e028c055c2590655028e05b8525133a09042f6859d076614a202bc0b70a4a267412085ed0b3e02dc02b8991014602ac3048105005a07cc2a78822820b2224053852103de08f413740ab8bda015c05180b70a4a1434444868b0a9e00b42f686ed01a604aa051c9fd1031015e05b854b014617b42ce8525133a2224053852107ba148c082805707661da4153877080af167c0f7859d077e09bc05585d5005a27f402b83a706860d442c041058a1a152c62c85ed0b3a167c292899d1112029c404852107ba148c27b83af077606d43e0810503de09bc05585d5045a00b41b085810a561742082c7630f961f4c082848e814717b42cf859d016e222405380a30a4a2674404854b0a1a14841ee81a303de09bc16783af057e0b0c34542cf877e0afc2c082d7140d0afe11b882e834716742cf83b314ba01bc0da88dd05460afc345852b0a8e20bc3e0843d01aa08b40d185d1107a29820d1c7630f961eac3ec88d70345097637a874e816f17b42dd85bd184e17b42cf801d059e101c190825d048202da2a5c51d098e17b42a54197834a065c2bd4353875e130415d87f306a6178a309c5e9125517be06981f289e7047c27945db86a607ca1a3c49f068d156e14b8a3689e7125c205c275146d0b7e25a82df10850d36277834d09e50df61cc84150ed90ca661385ed10d9090607f840b0bda1da407f83dd065209042ad80ff06fa102a2adc7650eda1ce41b48af08877225c40d88970bb6156c21d4241882603fc20585ef0bae176c0d38241103200b22f7c77901fe0a6a194c0ff081607a41108a050bde0ca420680a7038209ca303c7550f421e8c22a84a108dd17f65ca8bf88bf70f8c55d89c88bc70e941cf83a08343160c0d045e1846e00b21d1c3a707460aec1e143198a7e143c2be831909d91756614823704dd16ce26a83b900262f422b6c709109e1c2c3528b888ad70da45f440018202000458b81cb012e289a2b4c4a90b15138627083c68ac30064024455f8b92064c2e6455383ce21e2267c4cf089d153654387ea8a27144c2a5c5bb08f60c9445e451b87ee144627f85ac8437073c0e5809702d2086a283c43506fd13e629585ca892b299c323844c88ef12e424b4447877e1672222c4bb11b9090e1da8242888728642c6443f8a3a19fa1adc01902a20d6a21bc5f1140110c63d583ef0fbd)) (q (ReplayFast.packedGroup 6 0x224013806716c20f5c03d83dd10c201543ba823b025d01ce1968303152630340a8889102fa2c02033c045002a012c3ba8c89011202c4033841318be0f5c1ee806f924202a2033c777141e1dd464486d100ce31e43c54067991217243b9858f0e16219c5e0404b802a02240228237019e012c1eb844907b601ec1ee83ff07fa08741768139029205c40b589b700de035c07480c3057e0e9c03f826b0be60f04039809f0c8604fc58284910a56321c33f806680ff035c0e8826700e60ed42cd850880e701cc05487210e4a2204363858f0cfe1132039c7db18be182a037c237002a022402583d707fa04e4224816b019e0ffc1ed8277043a0f7406a85d504d2074403582bf0b321ddc05487211102163c3ba406b80de01ac1c8404b819e08dc04480c700962a4c61f82f707260e340628c29027200640b5804900e609a2025c0450866033c0638413046e0224013801500520f741ff8c0d08020ff41e6821d027205c40b585d504d2074403f804b023e04dc0f48559082e0d942be852b01a202a4390871b1102213c2c78c4681a31f6c3ef89670b1d01fe1ee83870b3209ec03f822b05b60b5c051857c80ff074412283c103ce0ef42c7870b10ce19a405487d707a61f240dd8c9f00cb13ec10d404b818e09a40e8804501a2104c03285f300fe012c25e835907220ef401c858f0e16219c33480a90b2a1f2203fc1d1092e124c15a82750a560e4402481e7077a163c2d5870b147a1b3403f406583a200a402280a30be601942be8365082e12343bb8a0f0eea306c25640cf846e02241818a9317fa30340a881388153283c2d6407f8fb21f2c3b186e90fbd019e3ee87d5152a05742e44015802a142c4008c6f0759005614b80a9002a022403380c50891019e03f852900cd03160138c0d02aa2a4c1c98b0105ee0d1a054c089004e0314606844915260a5c1c982f70606007c0aa80a91601031614b80c480cf067c241817d00cd0316263807e802b02240698449052e01fc03280d30112112400a829700fe14a41c8823707ae033c06283e109320b941c3849907810056044823701a60f5c2248389071601fc03284b70d1e14a400a81f102651a3e04483d708020122341c50109fe186a33fc7b518aa105402287bc8c8728543ba44958d8a1252300c6010c85185630a87b08cf7283c2d6876b0e36213c20e87e28b5716ac52287588bbf015c3bb41918bd606442ef44958abe268c24a461986d20f7c35445df8bbe00b2233c4b305dd0ec62f88ac70966215c28485c3037e26720d0c4c505760ec40d042cf87c627242d883c7079205a4185808f16c90b360a8808305f2007a11fc5f111f506d626b8b7e81eb08fc0da80f50ed2119c3b7429b853607b428a429b8986154414d8777008a1db416684c310e6186402280ab04b21d941f180e3089a1b0c43386a5078e0bb44e484f7059d0b36261855110e6124415186190536011439d873f0e821d2c20a82fc8537124414d82cc8c3315440d143f787ee286a006c619001910de11084368cbb26742e046598382079c5ee464b89521642147c28f0719191e508858a8c77219c4e441438a16050a318c857086d18b601c82970725185622a87ae8c1f132c5bf4583853e14220bac58302e916260f489ce896312fc5bf44ad92c216b220bc28f00920e421f0c2c110c10e5e1ba80fe86b312fc032434f90ce22521a3c0a9003d030628580c085df0a5c23d42cd92f605d43fc429b869e25ea0d5c4b508f5060e41282f2828714fc2774141894a1bf44ab412d8852189c4978ac482530a5c241411387c6180a088c41707c20d6422540f98966237a033c1710411013e3e28a0f11cd004e1208a0f0ede1dcc00985f30e72019c25d88711452013c432874f03a21d9c3b58259000e12b408386e90d961b4c36a884f0c7a1b1c32c8129025a060c2a5877905d2226451c854c80cf17cc3b88067093e12843b3874f076a1a82033c7710be6115c033874f09aa16940f4814110ca0ed4227852b0ed61d9c175877880cf1dc4033876702221acc08980f90ef1044e022876d181617e43b541118ee21b344964067985a1de407c86cd0dd1004e120801300ce07ba07cc72d0db2044428b876a80cf004c0e880670eca090439c87730ede283c092821101c61fa43fa87210e4e19ac4f98611159e04040d585f70cc5004e3b2876f04821ce4507860f09aa03e43b885a307560ed43b5876700260aa43fa83470e4103e650782410ede183c26a87650b522ac428a8701003a0eac3bc80130eda1f040a1821107c6044c07c824680cf1dbc033829b0e9e12b425087670e021dc214dc06709360a6c1da85a28537019c24d87730ede09042d487670026127c5b887710b46179c00e83ab0ef21db40a1825907c6044c07c893880cf1d943b782410e72283c0e881ef05361d9c24f8771003a1db407183e3139224d43908725059a18ec3638067089a0134209883304b10a6e12081ef185a0ed43bc8a0f0eca1fd439386110e36213c16382110e721dcc50182ef0a2e26ec3b58413072e0a6a177c22f046204943b9876f0b121dc425880cd0dc21db4497862705de20a2120ca0f0ede090433687650dce07b430a42418ede283c12081eb03da183e30a876484831d9c3b7877308ae283c5d78771093e183c3b282410bce1de429682eb0ed60acc30acbbf0e9d) (q (ReplayFast.packedGroup 6 0x234605880b0d661e0437e8bbb009d02361b483ef0f861e0c14181c917762622041c7670cda1d92036c03d0022000c022876d06d20fbc0418259000601143b6836907de23a410881db05fa1c8438d8725126e1aac32686c701b62d0c1e383c90ace290c21a833506be01b434f40838c2a1aea01ec76b006a09640418011000601143b683ef06ea179c30484c70c2e1e4c046859f0eb61e0c0e8819b042215dc0d7803d036e1b0c51c8a7e810700d412c8003008a1db40418461000601143b6836907de1824263808d0ef623a40d787210d661b0c35580b68107302c0d786b2806b1ce40088259000601143b6836907de010429e86a70d5620e4358864d0e421dc41e383c911d20bb43b285e903d2184c4a9852b0bb602c4047816f006a1d3c52080830ede12845d4408f80ea116c2a087b2810701143b68369044a32dc15189f08023000c022876d06ea020c008876506d61ce2008c0030bd2030400884bb000605dc50780b301060dd40478259008a1db41b483ef17061c8439286ab0d6a1b1c1bf844b04fa0d5c34082a306fa14f439f40c18976023c0418375088d004604780c106ea000c2f482df096a020c059801104b201143b683ef01862154361844b06ae0372061c46106d20fbc1bf853d04fa1cfc0ec861d09ee1acc361805903f103060598083000607bc28a40b381060dd40478259000601143b6836907de02cc23080cd0eca0dac474873f0e421c9435586b50d8e02de02c862e8167000c14d808306ea01143b6836907de02a439086ab0311023e001808f0bd210ea047c003026a179c531408d83d6113a041c0030bce05b452e8003097625e451483b303d6030a036c63f0101016654d8a210acd000e1ba806d00b21cbc355872d06d2000c1f7837f098e0fbc4338b8080b31de420c836900060fbc02c808306fe09f43a687e28107000c02c836907de020c27b89590355020e3bc84190abe17242e6836907de27242fd871b067219341e480bb0fda19041c080818062020202cc77908320da41f786a70d56193439085ad0b6205a41e4808f078e0c2c2e685c90abe02ec19c86608007000c3bc83ef072e1db41b4841900b21d9c3b78771011a115438c849f0d4e1aac4d1896f0a061414427864d100617342af83c901761fb202cc3970eda016400183ef01061c84355808d8ece203c3b740838be612ec2d680a909ee274c0cb8ac880b3000c1ba805900db03fc3b6405980b21de41f7836908321dbc3b3880f0d4e2154355864d0d861c841e4844d0b5a16c405981690abe2db202cc3970eda0fbc3bc872d10ce02a426e85b10b5a05a4352872f0d560da420c83c707920c2c0478b65101e08443bd4003811a000c1ba806d0eda0da402c87210ede0cf43b8405980b2000c1ba806d0eda03d459b4059811a0dd4001806d018210f426987790eda10641f785f30cda04f42e485cd0a5608b454481bf0372020c2d68b3709ee082c2bc805906c60d8413280e70059020e1ba83690e421aac05b833d0edd01662d684f70af20d8c1b0801f005a020c02c80d4827b06bc39640c18006134c3bc837500da1db420c83af027a11840be81f101821f8a0f8c41906d21cb443386a5166e08443c18a33059d07564748764827b1dbc0018771000604f422a800306ea01b43b6898f03e504f61ba806d0eda19b43b8876f08aa0da407a8ae7166d03d61088764811b03d4169400381ea0b4c0ea84c1058e0964242877906ea0fbc3b5876f06ce03fc3b6808d05ba0a8c4ba8a0f015217ec2fe8721007a2b7400140f5840e04f43bc837501fe1db420c81f109b216a41f781c10be619b4544852b0b921cbc39686ab01e9081e2ab8812827b04f41ba80ff0eda07c41d785a50ede1dc422a82b303e70da41f7874700ea1cea09ec37501fe1db41b481f107de0684585874713a604f418e41f186ee07a64e9881283b70dd40cd876c811b1acc35a88550e5e02341c0402f805e2bfa0cec4290abe1fb20c1c28708e105f62c482d282ef15444e140d387a624fa061c54709d6034c06141358bce12ec2a385150586124c150868b026a0b9a0b8c27708f505ae01e87fe82bb070425f862882ab08f40ce4149853e30f209dc1db027504fe31a862a827712ac08386ae826f08444f9842a826713545e2411f85022de2078c5d9069613b2069c02b004e07ca067c271019d034653a8971107612f42a4839e819f14741d840cd83d2133a025c3070306012a063c68d0c55031600b86868187179c41182e7068a05da057c4c70ab501ce03982f2813f16f461085ba80ff05444ce407b8b8205fc4ce40738d361fb2035c29d146d019e02380ae80970c1c145401580e6022400a83ff15260f5c61f82f7018a309c29285c0802b01cc00a8089004e019c025841300d601ec3968867054e0f74103407b808a1de43b987e30b9204ec03d406b80e60224013804b008a019c03f84130ef2005401483b507721ddc0358a9307ba0e1c054827b0e360b14427801d0b9201ee08f84bb10bd01ae03983cd04ee0e4c2b080c48097009c044807300ce01fc0228779009600541eb83db00f60f74200827700d61ddc50780a90e36027c1dc80f101aa08b4371870f0a5612ec248409f81521c6c4278259008a1de43f180cd088901ae3bc8059077201ac558867b0eed01fe5b0807b15ad019e039804b002a) (ReplayFast.packedGroup 6 0x32e00c80ca847b0f14206423b87b21db2118c3d50ed908ae1eb876c844b0ff43b6421d88021db210dc4050ed9084e1e8876c810b02143b6420f879e1db2043c0870ed90226044876c841b0ffc3b6420788061db20fdc4330ed907e6180876c83eb10bc3b641f385ea1db20f8c3030ed907be17d876c80b30f7c02c41bb80560a820d5c1bb035503be26580ee83db0c3414441eb893a0a1200dc4c5003507a626885dc83c301143bc41db983206aa09fc3db0ed9014625180af05521c243588ab300a214dc29c813e81071ddc39185ac8007000c04141d98006190a0ebc0030cfd075600183a283a7000c54a41bf800607820dec003191106e600187d4836f000c2fa41ab80061f6a0d4c0030781067600187b48337000c1e1419980061e9a0cbc0030e91062600187ce818317fc2af8626808b000c0c680c1031209146448777123e01143b68867108d06463b789010ee10636001877483132eec3b2417f941e272206dc4ef01b613b20bec3df0ef905de213819c82e72674147416f83ae260a0a4c1bd02fd038622580e102e6186a055c9510156132c105847e826b17041058149184d025610881d7014a163c4fc83f507e61c244408501109e025440185ff045e04d20b6c50b09de256c2768341186d03b60768ae282c72bac028415983ae20d2029c35f089603841fd403f841e00fc567805280c7018c5278053041a2b3a0a2c58508d20e0a09ec435050d03c61ad84ef03f61972061c85b018603c203fc5e51845008e01185b500fd04de2e0807f80fe13ba060c5e5018104d609984210fd9008621180210b9104ce385870910ce213c5e085c8826312fc0d1411f8be2088411c8b450bb2176c0ad856511f504260c7867681ff0fcc27f84ac81eb17ac07a818d186903d62f58b6b032103660c980d881e3179443740ed86de24fa073c4a50ae6116c18b8bd9167626ea06cc18b01b1037610f88a681b7054c0a882cd05fe00b206cc4e706120cdc38b40cd846a1782057c4a30b1502ae2f2851d120e2ddc1928c2681071ea43d380a50ef9015e15a8057096e0a7424088a1035211dc2b1813080c3104c3e08c0d0915015e25b806a809714fc2be403d8e261b1c0588a670ced00de11986770cf22a0c32480e4806b22040588494804f13dc45385ad1392011c07583dd16f61db200ec5e50069005638586a510ce0f8c4e484e10bd9004e1f181d48007000c3b880db003a1dbc22a80150ef2011400983ab076a1dac12c80ab183a1d9a009c0570eee007400a877901b6009c5dd8012804f00543bc803d0bce066200ac5df01b6005401e80270ece0ed4269824312e5009e00e80db00061dc43b780150e9e00f439c8027051a1daa013c00709421154154834905d62bac4b785390d961b0431c869115160b4401b827d0e5e2abc44c862701b202e405e83dd154a018200ec0db00061dc400a874f007a1ce400e8779099a1d9c25380270ed60aa412c8aeb0d220b4413e874d05c21dca013c0db007a0a3200ec0db003a13343b3401d80ae1ddc022876d07c6118406d837500061dc400a874f007a1ce400384a7098e179c432876b015609641548c0b0d661adc3528695078e0a94168804b094e0aa460586b310ce116c36b84df1391000e00e8027002a12ec27980570eee005400180830ed1007600a8057105e1ddc0018769003a020e00984bb15922bd44ba82791059007625d8015081628c200ac03d0e72020c066825900ae274c3bb8765000608440718769126e0f8c3b68015105e02bc00e82970aaa07d2057c4c301da25d413a81f48107274c06d803d015e0ed402b80830eed02be02b80cd0ed6096405783dd01b61ddc1f183f307ea1db43b387710eee01143bc803d0e721d940718145042203743b780e70cfa1c842158bad0fe9039e335862d039903761088735046208bc22a849f12de1fb4109880302122b32066c0af07ba036c01e811e815f274c02b877701b600f405782590756020a057c03d0e721d940718057128a1dda01ec03d0eca17cc066403d815e135405784c703a61d3c05780cd01b61dbc02b81070eee2efc27b85050a060b642f384bb0ef200f43b840af81b60ee405785a2819b036c1dc859d019a134c3b340cd8bbe036c1dc859d098e03743b880db14461d9412080cd0ef2011445a876d082600d43b582a905f903363b780db0772288c3b2837b0e9e2efc281850509ee037412081070ee216840e8803d826e1dac01e80cd0ed900f61f1803c81bb157406dc7690006177a057c0db03da02ba06dc76f00ae1ddc00187690772169c3b2825504220744099874f020e036c3b683e3036d036e02b877700061da41dc89790ef209540e885a70eca0844099874f020e0ba4281850509ee11840098af70ee204dc3b580cd9002054c0a88b6102c5030e2598174818300d4286854101e2175a05bc3690df902ce0f389fe81631c4c3638709109e0d42047c2690ae209b2046c49d049e057c142408380061da4041841304b20a441d0408380061d9410887690e72038c49b83dd07c60e3c1c6806d86661db2027c3f30a2100f610888e90ede05643a7401189de2fc42bf4003800617e40084035932a17ba008c03d006a004400180450eda0da41f7806d009e1ebc30a877f0df619b4353880f0f1d013e0368035007a004412c8003008a1db41b483ef0106)))) (q (q (ReplayFast.packedGroup 6 0x9e11480b2800b06f40ec81d1031a321c00281c10996009c3bc85eb02aa00d428f8239016900d62f581c116fe27ec42c402783b2001426581bd0382023c01380350a5615f402a8771006e231202ac08f004e076400284cb037a070401a852b0afa0d0429684ed0ee500de01381d9000a132c0de81c1006a14ac0414035804e023c3b3818d006a076400284cb037a070464381d1006e015411685cb0e5e22040578771019a08dc41780838afa0d0c1204037804e023c3b3818d03b2001426581bd0382321c06b80e9006e172c397873311021b1c0578771105e0354161857d04b227a201bc18d190e06f407480d7011e1d9c01a877703ba09140ec8083005a060406a8771015e1c2c384871310ce213c36389e1006e108c2e440d596ea00b2041c02703b2001426581bd0382020c3b88549058615f43b5825906ae1be2041c027011e1d9c0c680350eee07740de8245094602bc4dc870b0e221c2438988670dba213c36389e10b9202fc01b818f11fe1dcc2a1811680ab06343bb84cb038209a410580830826096420c805505861dc4057870b10ce16c41ee8c2903e608c2041c20b031a1724123872f0e4622040578771158e30a202ac20b031a1ddc2098259083201543b880af0e16219c2d883dd0e4630a414f8a3e80ab2dd4016805501120352013c005031a00d40478767037a321c0138721110202bc3b881d90996020c3b582c3114e03ac0e081d101b203341344083837a06346438005006a009c38d884f114e03ac0ec81c103a2226406c894c804f13dc3bb8027010503660de80dd000900d60ec8005099606f40e0808f031a321c1228a8f0a3a06741374005800a07640de81d1038200d43bc85eb047209aa01ac08f0ece063464381d1000a06f40ec81c10ede07741228569024607943bb8035026209a407b82370e4603640728067810e019a098c1bd048a06340ee8c8703a200140ec81c1011e1d9c3b78569024607943bb80350e16219c07480eb01ca30e406c80a8806b1c24427841907c600d2072c76f031a023c3b38c8703a200140de81d9038215a4385812303ca1ddc366886701ca023c3b3818d095213dc4f685af0ee607145c640d9831a321c0e88005037a07640e0812303ca1ddc1f1876f011e1d9c2b4870b10ce203456d89e10c3619d4384884f0dca09142958c390b9617243b982d9017e036411940e58ede06340478767190e074400281bd03b207042b4870b024607943bb87130d8e1c2442781dd10ce2784122880d15b6200c32280e51506186c33a87110dba12a4098845118a6157c1ab82330afa02f425f8771137624643b9876b09de05440a9801f04ca07bc1184131831a104c21182310776123c3b841238ede06340478767190e074400281bd03b207042b487130d8e1c2442787110dba1c2c43383dd01ee035c0748a83089a114c21183570246232c3bb8adb0b5a278405484f7077630e44608770824706f40c68c8701d60f740ec81c1045a096c091888909f23212091c777127a172a07bc76f031a023c3b381d1000a06f40ec81c10ad21c2442787110dba1c2c433826904e608b42f88777113221f405885cb15b627843b5852b077604c43b840058ede076400284bf0ee206f411081e2800b1dbc091877108aa023c3b3818d0952321c0de824503b207440e081e3151e09bc42b822706ae0c7c1908323174a14ac00280f705521dac51f876905060b5434986910d9a20e441b89c50911078e3bb820b011e1d9c0c684a9037a2404323870b0ee6219c2d885af07ba0f8c27b8c2903de08ec04481ff187213c2091c18d190e06f40e8812301d2098c12b825f105e0c8c05a41238ede063464381d9037a048c2a9822d03b206f40e0820b011e1d9c0c685690e161c24433884f03c6142442b84f70b5e1dda0f1c1d9037a0704191852b0a8e172c3bc4123837a0984105808f0ece063425485f10eee191c3b98319185101de1148076822f07e4276408f831a321c0ec800f037a07440e084d70cb2051c09181e3114e11e407581e9011e02cc08b856f0572006a0f4c18d190e076409181d1037a03740f1c1e9034a135c32c81c10afa0d841b1801b003e045c075821f04d1048e0de81d9031a321c0d281d109ae003c0e081470ede2e9460389b70246078a0d2c65909ae07040d282010a92006a0f1c279001e070426b814701f6078c1b0801b0ee206343bb81eb09de283a015c4d7038200ac1b085b3040109e632c81c1048a2a3c4658273036a045c074882e84df17c40e08b670a46222442b80b283db021c11d40c786da2d6c2af854f16fa0cfc063412d8abe04b20ebc45f02d506fe066826e833b27ec462417192b6132c0e0858308f5053e0cc83df06d206240ce81d7037e0724362891b0ace0aa415581ec829312cc171847a821709e4265827b04ca083c0b8821b040e16dc00f810b029e05220b8c1710475083e107847c84f7132c13d808702e211ec0778325046109ee2658171027d09e661285bd040e309a13ac4b9083d09c627b846684db086c13642678b9614d4133426d840e007a133c5ff10fa1fb2127c5f1176d09362f88221049e09342e185490ba109960fd81f5005909562de85bb040e215a127c5f10961090e1db8882802b0db400a41158952045202cc41500b1017e20e805e8257006409542418aaa30ca08fc0f5023d) (q (ReplayFast.packedGroup 6 0x104c03d406d8a7e00a2033c3ed0a0d00fe01f818c80c30f7c20c886302ee10a4320804d0d861c2c226824b0b1d01361b48855009900fe3b9807d0e162154030801900ce1eac1b4803f0dfa1f4a033c06100fa1c24427870b10aa00643b4803f08321f8a01fc369007e14743f2827d11e90186030877280c71dfc28b878280c31de43b28061037a163c384884f0fc6108c21087110dba1c2c334803f00da018c28e87710a5a0d4c085874f094a2aa44c28a6a80c7096403387e280c301b401f851d123a12cc3f280fb04fa06f42c7870b0e12213c358806104ee018c0fd826502ea20bc2aa820f033d018e28e82310436081c077814880c31d943348855037a17fc12c85c90abe1dac2998a730cae0cec4c0403f831a00fc3bc404d8d4a0e040408ac2807f013401f81910c0e1c22026c7650ede01b401f804d00c215a409783550ecd01863b987130d8e2d44384884f0e221a5438588550d9a01341ca84570b92157c2ff85330c421fb431b80610e720d543b384a900122d52030c7130d8e18f4385866900c6249a026c01900fa1dcc3858457013a24fa01fc421084600fc02687850f021e0c296849d12021c4438486dd109e31cc0848c9a809b00fc00c81bd0ed21dbc2c78709109e1c2c0268771093a022a026c58f0e2a184438580c90f9a127403f403f8eca1dbc12c84230842104c00c803f00da1dcc0de858f0e12213c2e5822f0c4e06f42c787130c7a1c2c33486cd14ae01341aa876709521944030404d89b601340ea406d80321da201fc259003206f43b487730b1e1c2442785c70846108429a892f04ce198c22b858f0e2a184438986c70e162154366806d095212ac01f80e30ece0d5439c406d8d3e19440468a4f0c3601b4402835f04a20a0c04b408d89fa057c237408b88aa213433488550d9a101c2e5835315a219bc0ac85cf143a2b5203fc5390a6e108c2e38407011a29aa03dc1f1027d01b64028a4f08a5019e397888100f90186207861a80a70da41f485b8809313dc444846f08da022c3fd40478f4a115c3d0403f84a62eac12840258872163a011c02d011208aa00cc18d00fe1de400c81bd007e011c384884f0a3a10642e480250a562c4c01140478a3a163424d82ee804b009401f81050ee500960128770807f006428e81bd041a04d2012c01909661474177401980fe00643bc40238b9214ac09b4019831a06f43688047083200fc01283a90b9214ac02480230031012606887e2804b011c0de858f0e12213c4318ba70326171c358870b007e0b1c3b7876b06da276c05f8ad910f6009437b805309ba012429d40538c9e031a024c45501d9011e01f820d008e01241d48aa300da0e3a024c03f00c201240294047876e090c1c78c27008e0392029c1bd0b1e1c4c3638709109e00fc16385c90ee614cc3b2820d06ea16a4060869f0d7a014c182830f184e035c07180e500ce1ce2030c20d00bb14342e08147184d012610684130456021c0728223184e0a64030403f8ef206340de803f0a1a163c384884f0122172429580f0807f06340de86d1007e02442e4852b0abe01240de809300ba0dd43b987e30ede1d9c2998457095215a438587130d9a19a4363840f1476000403d8aa118120f7413e80b108da18ac1b8856c80f700e40238889151a068c04f8575097e07340878af5041601ea049c091007e06f42c787130e12213c363870b0d9a1dcc3b78767095228ec2078765025a1ce406f861a8123106401fc7790092083404c81fb04ca024401f818c812308340a980db0a1a07bc0c3403f841a00fc1c9827701d207b40fe80e4807f0124106803f147e011c0728293184d00fe1068099082609940c083950ede1dcc3b381bd0b1e1c2442785c90a66115c389863d0d8e1c2c33486cd06ea16a4254840f0eca12a42ff80c10c561ce435e80e10c6a1c341ae803f07f5012607980490ef2063410681bd0da22e9c295802280931de40c680f3041a26740ab83dd0092037402e81bd0da2218c5d385c70326163c38986c70ee61d9c0498533016228ec22687ed0122200a06ec1bd0da2218c5d385c70326163c38986c70e121ac438586a5035203741c8836d067e02fc13e83c90fda19040408130809303cc10683dd133a055c204803900920174049c1bd0da2218c5d385c70b1e1c4c363876713ba02c451d844d0492024c50f40f3824614342e08c27031a051c0de858f0e121ac407b879b0f72302c3e9853f01e503de0de858f0e12213c0a380f7174d051e0f780850475048e0c68123037a1dcc3b784570ece12a42f1876a826306f42c787130e12213c4318ba70b8e064c363870b0cd21dbc3b28773169e04b43b38a3b0a660efc30d83e50709048e08b80e502460e4c0fe80e88247045c072820b007206f44ee4117810e03a41c9838d008e06a200cc019044605ca00cc27f003205ca07bc52b01e70be427640eb909211d2074c2770475039644485c081bb0abc20a84190f71036e61c8c0e817f02fc1cd40d9883228f204cc22b046209dc04c40d588360e8205ac4e909ca14cc17840b387ce15aa025c975063228b402540af869a023e0a88891019a084c09c402b83f20332014c1f109d9006e00d8029005502160448c3901b5020e0d281b480ab1724079844a804f070444485f1004d003e00784d7174a05ec0a34037810a08aa01ac1f90461) (ReplayFast.packedGroup 6 0x41c0c281ad024e046c0008459141a060a007c4f700da283a004c0090319002e007801a80131da4002876f00160024197804506d2007401e8043004a151c2f5815c803b00643cc83d31636192a004c0190016163c38587110e121b3442a86950dba213c0218041003a028401387df0fa211545da893f001201fc1f880b08087163c38588670086009c25483ef11d21dea021c0190b1e1c4434a870b0cd2215436687990f1212a452b84070012045450e816f02d50106005858f0e16219c040802709520fbc4f1879b015216b40268070804f163c38588550cd229bc0218048801700143b4876f0032163c385886700160cbc022836902fe034a005c0270b1e1c2c334886710aa002c0208a6f0086012424e8af90f05010600c858f0e12213c3ef87d10f120d4c2ff807e80170064013858f0e1619a44338855001631345378a0f1616010c60b877f195a23a2005c019090a009c2c787130c7a1c2c3348855058e1e240058067024a0684034874a804f0b1c013801d80820cbc0228c5900ea00641b487d10fae127429783df0e161b3442a8ad9081e014c00e837e80830064122858f0e161c24389885510ce19a442786c700f229bc44a80430092127466787d3128620340588a6716122ad40208a1f08a501262c7870b080e012203cc0190b1e1c4c3638709109e1c4436e870b0cd21b343ef87d1093a11542038bb500fe24fc41a8423017202c4525830f07e2186a013c0190b1e1c2c42a88670cd2020403c8a6f008624fc0418b0b015214c41bc80268087161422c8042810700644338c17127e32b41b485ad015201c627b806c80cf00643ef858f0e121ac44278c5f195e1edc2af82bd0a9e0472021c3f700cd002e00c858f0e1619a4388860d10aa076c3b08c9f080e04ec0e58071124a0cac19d8043143a2bfc005816102d5020600c8776801f07040f3800e80f308641fc8043020501de2168c53017a246203aca0f0165017604389ed0109016e22a8317077501262c5870b10ce2b6c36685211042186c5258b54808f1dac15b82bd042a1d9201fc58f035e1c2a01eca0f0b56164438586cd03be15142cb402790ce19a459c851b162e1ff200eca7b15d100660c680190be2007428e803c803b0064471801d004d00c621085331479007600c811f0ef200642f88b0f000a163c00e80610f490076002858f0e1619a400e8019048a16a401887a10eaa011c0e38065160500c620c858f0e12213c2e485330abe1c2c35283df06d2186456180b102f200c43f7403d91f6006200ec019003a14742658b670be2070403a85d3064d009662c80a10fcd007600e8019023e1de200ec049031a007400c8245000a009c471803f0ed200942c78a611635009621283df0b1e0094368855f0079012600c88e3011e143426e818d038217c402e8769049e016c26b85d313f608f40538090804f00642f88096803b00642f881c1003a009c28e84cb0a262d9c03a8083009201e203ac0190be214740ce4049804e132c28e801916ce17c40e089fb0c1e033c4178275118a01dc04e40278032238c00c8049004e08fc00c405b814200140308590809300743bc801d00b6012404080790a4a00640e084d70be2174c42b807504da16fa03cc0190382135c2f885d310ae06d41d285c30146069c03c40758092020402d801d011601d43d087a3024212744dc407580b63164049809900ea1d0a04cc49d0ee1024e002836918b21f9a045c0490132020600c81c109ae17c42e986308093024c040818d0ed21dbc02d80a1000a164438586cd18b200642f8825516720122040c05b031a1da405080050b221c2c1b4893f011611540404093886e006202dc01911c612fc00c81c10be2024c0d082bb0ba6215c04e882f0b02016c1b0802c813b23340ad81d4813306640e98075032d024e00c8093004e0932049c19b0125025e12a8525111209b446a4093897e0b0406a4091803208840df408f803217c429f850d09610236043813880eb0da41ef807481031e84040874281171e8c3a2808187be23aa039c08f03f2032a01ac5ed0b1d008e13280350045017602e80190436081c28c801f02a202ba02cc2b511e500fe1b489ee80330164230803f065e006403980450372030c00e818908b6053a039c059007e0cbc00c81bd00e601144a8843f0a3a082c1ee80810efa1e0c3c2836908b605040e485870ea209f433884cb08fd020602c803f12a210fc05683dd041614740228073037a0cbc2e28019047a163c182870b003a19a4158876914ae29a43b886fd039602ac53f875c80e70164061803e80b3063401f804500b1019e0b581cf08ca051202cc059003a00fa02cc019007e0cbc0de85c50562019c0398a61037a163c38587090e26215435886c700b2115c3b94073803200fc2e282b1037a3052033c7a50f42115c60a406187be013620c83690e161c2438980b110aa1a944278bed0d8e019c1e3855f084e01ca01fc18d0ef20014040803f09ba0064030877d02fa0da420c8a690b1e1c2c38480b1127e01345f6845d0c01018601f808109ba0064002858f0e12213c3b4842906d210641ef806117d9020601f850d011600fc2868085011a020463a887e8103309c104815101021702046c50d010a01ea045c207028d020610d801e80ff115424e858f0e12213c3858bc7080e2d5433787ec80fb))) (q (ReplayFast.packedGroup 6 0x213c3f187730ece1dc43858867009e1c2442787110dba116c2968bd90946121c63989e10c4a063c56a400982da14ac01585c8800f1de4003858f0e12213c0198001004a002400740258066001c0208001048a163c384884f00121c3c2c787090e221b74012870b10ce278438986c70e121ac442787110c1a316c3c987b10f9a1d6c2af8a390c4a04cc257861b100600e405c80bd08d61994228839d01fa0b2c55b4025909e007c25280e70f2a1ecc1548077083a2bac028401f8eba145c3ab40098a1600f4004802500e6087400f4041800200cc264806a800f1de4019858f048a001c38887090dba213c3b8877301ce1d3a003c00700021b4401ec4190a1617242958295021a04a2011c4c90651008627b82ee801f003c01189bb004100ee0318784806702040008297006500d6043821d01d100ce00084cb0063163c385866910ce000423d848109ee03ec2d683dd17a500be312861a8057104c20c801980ba01ea000c0010319000e00c8002804f006421840238032317a010c0190fad005e00c81b6802300643d4400f80321f42006c0190fbd002e00c8410800f001c02e80cd03ea0042004c05d000e00ac11d4007804a017409c8151003e07c410e823a80031dbc00c8001000e0cbc00487d107c601140374009800e011424e832f0b1a1c2c040886702fd001e040800f0ef212742c6870b08aa1b3443380070e261b1c384884f0e221b74352866900120dd433983170b26278402d861f0c46005c302861b084602e431986530d1a197c34e85cd1376053405e80bb00460e540058021004e0dcc0068119141e266c60882c90559009e1f182f30795003624e805d0019008609d802100650096112850f028d008e38986c708a22ad448c876a8043041c0d8803b0bed00460fc813e801f00043b8400d947a14ac0f884f5027e054c132400b893a110a003c5050b5e0594237400181020004490832f008a05fa000c7790ede006400580070002002425f8081036e003c101853f002213dc4f6821d001a06ec011400d8b1e1c2c3b388670019004601a8578801f0dd416380d1004e163c385886715b61c4c36386cd141e02a44fc87f504321dfc3c28043101a115c22084730096186a005c76f0032001c004848506ea06dc040800b001e03442d5858d095a1c2c38887090e2627e41f983f50d9a19a4306884f0d8e084410b87510c36041c374818516061bcc57f802100760cc2007c58f0e16219c024800d8fea16b43bf83f3005d002e27b8a0f0a7e13bc276800b097a0d040b38010801713bc0d9857b032a070a003c76f000e00040408009097e070400580d1004a163c00480d10e16219c2d683dd13c2203456d86e50d9a1d9c30d80410952196c34c8773133e115c5c680310a4e138c08080b50a6a052a005c58f0e16219c56d800f101a002c3b5802f0ecd002e2c7870b10ce003c2d782190e2618f4384884f024a0b1c005800d04b21ce42e6855f0a99001e003876e80731ac4427854f0409001e00080070072002406885ab0012163c3858867001e16b41ee86e50cd21b344fc8219042e203431180170cbe1a7401e80eb04fa2f4a01ec107020200f4020c06d0046143c4f6823502a6023201ec5970eba11a401880b505e2052c29a882a80730064004800103b61d8464f858d0e161b3401e81ab14a20f4c13e813b00da00e44f6821d072500f600c858d0e1619a412284f700da00f2003c2450002121400483750b1e1c2c38887090e261b34433860d109e1b1c0208adb001e16b42d7809b009212a4406861b0c4600bc37986670eae041c3748ab7030a00840038330805f12a42c7870b10ce16bc2d6809b15b61c24358884f0cd21b3430d841d009a11bc01781ce809b27dc44c8193020211ac2a787ea8093163c38588670b5e16b404d8adb0e261b1c38486b1109e1b3402484ab0eae010c406861b0d12012c239858516f9012e080846508d624fa024c58f0e16219c2d785ad01362b6c36680490eae041c58f80c5134901262c7870b10ce16bc2d68adb0e261b1c38486b1109e1b34021846d0b0a203444c89f70a9e064c3f5404381360c4c30f841d0d0a04f2020c0190b1e1c24358884f0e1619a40008485193e1edc62f85c90abe01040d5858508ae153c43d88e480830064295824509ee00a401ec0650fad000600c80010fbe0784507801900361f7a013c53f00b100062c7801901020004385871310ce1b1c01384bf036e27240bf84f70a7e15e41ab8bca806b0d042764027810200040e084bf0039009627b804b141d0076384884f174e218c2e387130d8e1c24427870b10ce27241f184f700a9000600087cb003a006400d87c8803b00643e48485141e137400e85ab161600643d7842506da1f241f1858f01622fb4384401d80321f2450784f70a7e13b4176858d0e16219c1f587130d8e1c2442786a509ba12141f1841901b2044c43183cb0abe2d9405d811111c900063bc80010102006e49089c8800300241ba801b01020004255874e800312142c6870b0cd20004108825c80031414281858d0e16219c1f5861f0d0a188c33386550e12213c388860d0cd21b340008750803712140048375048a006c040874f0a0a1634385886707d6140c31186670c3e1a1432a8709109e1c4430686690d9a000200dc01903b612ac2d58463141e2c2c01a87568003) (q (ReplayFast.packedGroup 5 0x1c00584f70035002e2f58170800f001c3ad87930f62002c4a74007800e164422d85ed0ed5002600080030b1e1324197870b10ce0022007c7b307c610541b6858f0e16220443386a50c76268c08983c706162d92006c0f50005002e20a8014800f12942518752800706340058007000600341cc878a80070204001800b090a005c2c7400b81021de40008003001e002c0038773012a1d92007c0070022003c00180070022020400084b30032163c385886711021c243b483ef0c06011a00cc2c316ea0994016808904560f740528764802300040018ac701de087402b811700022b1c077821d09660042003c007010100461618b7504ca00dc01640078002000c003800b002212cc2c7870b10ce237c00c87ab004e1f6415886a90b6216b427f816903ae24fa00cc2450b1e007439180b1003100763d2805f0f65006612c81328023001c00080030b1e1c2c433801104e2272200bc3e30e261b1c384884f083217242af80b114ce04cc472401180ae03e423388a7043a045a005c1430d72294a003c003000e1de4000858f0e261b1c384884f03820914259801d00221da41f7894300be13dc5ba805508261dac16180cd005a022409f822b02560c6c00540118a7e142c01440078002000c2598ac701de163c3858867000e002601089c8800f12cc01a80308007063400380090006003e0068027014a1e2a001c00108c2001c00180098012001c0008461048a003c3e987ab001a009c3b1858f094a148438587110e2612b45eb88550c1a1b74363816900221f6407f86fd0ae61a0c4018a4b149a199455f400f8102001c3b4858f0002250c385886707de16c40b488550e261b1c23089e100221dc43858245001e02dc3b94009831a00243bc401189ba2d94188831508960dfc2098369003100260008007002e1184001c0030102163c000846112861c2c43383ef0b6205a4384884f0e261b1c53380b10dca2be41a78783002207dc64d845b0a5a041400440118e261b1c26e806116ca0174188807d0895000e2c7870b0cd2219c008877d000631344f08211012a0fcc4f28b64802f001c3b480010996163c04087130d8e1c24427870b10ce0704122801d17620fbc27b805508260064007c70b10ce0fbc384884f0e261b1c53380b10dca1dc43b9845b0a5a2f64004c0090cee1a640c588f8800f001c0c6400993c2013c01740078ef2001c01980010046163c385870910ce213c004803b001e17fc012801f178e0d4c25286210c6e005c04a86b10f2a1ecc154841d02c5005e14e84c9002d009604a87cc802f230c3fa4009802e0022011c0070002163c00b8709109e002401180810e12) (ReplayFast.packedGroup 1 0x5031a02040008003065e163c3858867002500060c680810002000c197803f0ed1000604080030a9600042308003065e0114006800f0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2268766 : (runProg 6 (evenMask 217) (s2268766,get4 s2268766 0) p2268766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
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
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h26 h27 h44 h48 h56 h58 h59 h61 h64 h89 h93 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u25 := (R u89 Z1216 89)
  have u90 := (R u26 Z1269 26)
  have u29 := (R u93 Z1428 93)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u89 Z2934 89) 121)
  have u123 := (R u121 (R u89 Z2938 89) 121)
  have u125 := (R u121 (R u89 Z2941 89) 121)
  have u113 := (R u121 (R u89 Z2943 89) 121)
  have u105 := (R u121 (R u89 Z2944 89) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u91 := (R u121 (R u93 (R u89 Z1255 89) 93) 121)
  have u81 := (R u121 (R u93 (R u89 Z1260 89) 93) 121)
  have u73 := (R u121 (R u93 (R u89 Z1261 89) 93) 121)
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u97 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u81 81)
  have u33 := (R u97 Z1640 97)
  have good : Claims4 f s2268766 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u93 (R u89 Z1465 89) 93),Z2362,Z3323⟩,⟨(R (R Z601 u5 5) u29 29),Z1705,(R (R Z2591 u113 113) u122 122),Z3632⟩,⟨(R u26 Z854 26),Z1892,Z2762,Z3839⟩,⟨Z1110,(R (R Z2140 u44 44) u58 58),(R u120 Z2910 120),Z4095⟩⟩,⟨⟨(R u7 Z295 7),(R u93 Z1511 93),(R u48 Z2390 48),Z3376⟩,⟨(R u70 Z667 70),(R Z1745 u66 66),Z2651,Z3690⟩,⟨(R (R (R Z948 u67 67) u81 81) u91 91),(R u70 Z1946 70),(R u120 Z2792 120),Z3876⟩,⟨(R u71 Z1152 71),(R (R Z2217 u105 105) u123 123),(R (R Z3101 u122 122) u123 123),Z4116⟩⟩,⟨⟨(R u26 Z437 26),(R u93 Z1576 93),(R Z2431 u112 112),Z3443⟩,⟨(R u71 Z714 71),(R u97 Z1786 97),Z2681,Z3758⟩,⟨Z1000,(R u71 Z1988 71),(R u120 Z2834 120),Z4023⟩,⟨(R u120 Z1207 120),(R Z2274 u112 112),(R (R Z3209 u122 122) u125 125),Z4139⟩⟩,⟨⟨(R Z549 u44 44),Z1628,Z2541,Z3525⟩,⟨(R u48 Z755 48),Z1837,Z2706,Z3793⟩,⟨(R u6 Z1071 6),(R u120 Z2043 120),(R u120 Z2887 120),Z4046⟩,⟨Z1393,(R u48 Z2331 48),(R (R Z3263 u123 123) u125 125),Z1393⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R (R u93 Z1478 93) u125 125),Z2374,Z3331⟩,⟨(R u93 Z622 93),(R (R Z1716 u2 2) u33 33),(R Z2616 u59 59),Z3642⟩,⟨(R u26 Z863 26),(R u6 Z1914 6),(R Z2777 u56 56),Z3858⟩,⟨(R u7 Z1122 7),Z2156,Z3052,Z4100⟩⟩,⟨⟨(R u71 Z312 71),Z1523,Z2398,Z3384⟩,⟨(R u70 Z676 70),Z1754,Z2661,Z3708⟩,⟨Z975,(R u70 Z1951 70),Z2797,Z3880⟩,⟨Z1158,Z2251,Z3158,Z4121⟩⟩,⟨⟨(R (R (R Z468 u66 66) u73 73) u90 90),Z1590,(R u48 Z2450 48),Z3473⟩,⟨(R u71 Z723 71),Z1800,(R u120 Z2685 120),Z3763⟩,⟨Z1004,(R u71 Z1997 71),(R u120 Z2838 120),Z4029⟩,⟨(R u26 (R Z1290 u25 25) 26),(R Z2299 u61 61),(R (R (R Z3232 u59 59) u61 61) u64 64),Z4151⟩⟩,⟨⟨(R Z553 u44 44),Z1634,Z2551,Z3564⟩,⟨Z771,Z1848,(R Z2725 u61 61),Z3806⟩,⟨(R u6 Z1077 6),(R u57 Z2070 57),(R u120 Z2893 120),(R (R Z4066 u27 27) u91 91)⟩,⟨Z1419,Z2336,Z3297,Z1419⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u26 Z1494 26),(R Z2381 u112 112),Z3339⟩,⟨(R u6 Z644 6),(R u97 Z1722 97),(R (R Z2641 u113 113) u123 123),Z3652⟩,⟨(R (R (R Z896 u66 66) u81 81) u90 90),(R u6 Z1921 6),(R u120 Z2783 120),Z3862⟩,⟨(R u7 Z1129 7),(R (R Z2167 u105 105) u122 122),(R (R (R Z3076 u44 44) u58 58) u59 59),Z4106⟩⟩,⟨⟨(R u1 Z373 1),Z1544,Z2420,Z3390⟩,⟨Z686,(R u97 Z1773 97),(R Z2672 u56 56),Z3716⟩,⟨Z980,(R u7 Z1967 7),Z2819,Z3884⟩,⟨Z1191,Z2258,(R (R (R Z3181 u58 58) u61 61) u64 64),Z4126⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R Z1610 u64 64),(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3500⟩,⟨(R u71 Z730 71),(R Z1823 u44 44),Z2689,Z3780⟩,⟨(R u93 Z1039 93),(R u71 Z2003 71),Z2843,Z4035⟩,⟨Z1375,Z2311,(R (R Z3237 u59 59) u61 61),Z4156⟩⟩,⟨⟨Z566,Z1638,(R Z2565 u58 58),Z3570⟩,⟨(R (R Z791 u72 72) u112 112),(R (R Z1874 u5 5) u33 33),(R Z2750 u125 125),Z3817⟩,⟨(R u70 Z1093 70),(R u57 Z2083 57),(R u120 Z2900 120),(R (R Z4071 u27 27) u91 91)⟩,⟨(R (R Z1423 u90 90) u91 91),(R u48 Z2342 48),(R u120 Z3305 120),(R (R Z1423 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u26 Z1500 26),(R u48 Z2385 48),Z3353⟩,⟨(R u6 Z651 6),Z1730,(R (R Z2646 u113 113) u123 123),Z3661⟩,⟨(R (R Z919 u3 3) u27 27),(R u70 Z1935 70),Z2787,Z3868⟩,⟨(R u71 Z1144 71),(R (R Z2191 u44 44) u59 59),Z3097,Z4111⟩⟩,⟨⟨Z421,(R u93 Z1564 93),Z2425,Z3432⟩,⟨(R u7 Z695 7),Z1778,Z2677,Z3733⟩,⟨Z987,(R u7 Z1974 7),Z2824,(R (R Z4017 u27 27) u91 91)⟩,⟨(R u120 Z1198 120),Z2265,Z3204,Z4131⟩⟩,⟨⟨(R (R (R Z524 u67 67) u73 73) u91 91),Z1618,(R u57 Z2497 57),Z3515⟩,⟨(R u48 Z746 48),Z1832,Z2693,Z3786⟩,⟨(R u6 Z1060 6),(R u48 Z2013 48),Z2849,Z4041⟩,⟨(R u26 Z1389 26),(R (R Z2327 u105 105) u125 125),(R (R Z3259 u123 123) u125 125),Z4161⟩⟩,⟨⟨Z575,(R u97 (R u65 Z1679 65) 97),Z2586,Z3611⟩,⟨(R Z814 u25 25),(R u97 Z1884 97),Z2758,Z3830⟩,⟨(R u70 Z1100 70),Z2124,(R u120 Z2906 120),(R (R Z4076 u27 27) u91 91)⟩,⟨(R u93 Z1457 93),Z2348,Z3318,(R u93 Z1457 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R u93 (R u89 Z1466 89) 93),Z2363,Z3325⟩,⟨(R u93 Z609 93),Z1707,(R (R Z2592 u113 113) u122 122),Z3633⟩,⟨(R u26 Z856 26),(R u97 Z1895 97),Z2770,Z3840⟩,⟨(R u7 Z1116 7),(R (R Z2141 u44 44) u58 58),(R u120 Z2911 120),Z4096⟩⟩,⟨⟨(R u7 Z296 7),(R u93 Z1516 93),(R u48 Z2392 48),Z3378⟩,⟨(R u70 Z668 70),Z1746,Z2655,Z3696⟩,⟨(R (R (R Z950 u67 67) u81 81) u91 91),(R u70 Z1947 70),(R u120 Z2793 120),Z3877⟩,⟨(R u71 Z1153 71),(R (R Z2219 u105 105) u123 123),(R (R Z3102 u122 122) u123 123),Z4117⟩⟩,⟨⟨(R u26 Z440 26),(R Z1585 u91 91),(R Z2433 u112 112),Z3446⟩,⟨(R u71 Z717 71),Z1789,Z2682,Z3759⟩,⟨Z1001,(R u71 Z1991 71),(R u120 Z2835 120),Z4025⟩,⟨(R Z1210 u72 72),(R Z2275 u112 112),(R Z3210 u122 122),Z4147⟩⟩,⟨⟨(R Z550 u44 44),Z1629,Z2542,Z3545⟩,⟨(R u48 Z758 48),Z1839,(R Z2721 u61 61),Z3801⟩,⟨(R u6 Z1073 6),(R u120 Z2049 120),(R u120 Z2888 120),Z4047⟩,⟨Z1394,(R u48 Z2332 48),Z3291,Z1394⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z1481,(R Z2376 u112 112),Z3333⟩,⟨Z633,(R (R Z1718 u2 2) u33 33),(R Z2618 u59 59),Z3644⟩,⟨Z884,(R u6 Z1915 6),(R u120 Z2780 120),Z3859⟩,⟨(R u7 Z1124 7),Z2161,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4101⟩⟩,⟨⟨(R u71 Z313 71),(R Z1533 u90 90),Z2399,Z3385⟩,⟨(R u70 Z677 70),Z1763,Z2662,Z3710⟩,⟨Z976,Z1952,Z2806,Z3881⟩,⟨(R (R Z1186 u8 8) u56 56),Z2252,Z3178,Z4122⟩⟩,⟨⟨(R (R (R Z472 u66 66) u73 73) u90 90),Z1593,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3477⟩,⟨(R u71 Z726 71),Z1806,(R u120 Z2686 120),Z3775⟩,⟨(R (R Z1025 u5 5) u29 29),(R u71 Z1999 71),(R u120 Z2839 120),Z4030⟩,⟨(R (R u26 (R Z1291 u25 25) 26) u58 58),(R Z2300 u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4152⟩⟩,⟨⟨Z556,Z1635,Z2560,Z3566⟩,⟨Z777,Z1851,(R Z2726 u61 61),Z3810⟩,⟨(R u70 Z1086 70),(R u57 Z2074 57),(R u120 Z2896 120),(R (R Z4067 u27 27) u91 91)⟩,⟨Z1420,Z2339,(R u120 Z3299 120),Z1420⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1496,Z2382,Z3341⟩,⟨(R u6 Z647 6),(R u97 Z1724 97),(R (R Z2642 u113 113) u123 123),Z3653⟩,⟨Z898,(R u6 Z1923 6),Z2784,Z3863⟩,⟨(R u7 Z1130 7),(R (R Z2168 u105 105) u122 122),(R (R (R Z3077 u44 44) u59 59) u64 64),Z4107⟩⟩,⟨⟨(R u1 Z377 1),(R (R Z1555 u27 27) u29 29),Z2421,Z3415⟩,⟨(R u7 Z688 7),(R u97 Z1774 97),(R u120 Z2674 120),Z3718⟩,⟨Z981,(R u7 Z1968 7),Z2820,Z3885⟩,⟨(R u120 Z1193 120),Z2259,(R (R Z3184 u58 58) u64 64),Z4127⟩⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R Z1612 u64 64),(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3501⟩,⟨(R u71 Z732 71),(R Z1824 u44 44),(R u120 Z2690 120),Z3782⟩,⟨(R u93 Z1045 93),(R u71 Z2004 71),Z2845,Z4036⟩,⟨(R u26 Z1386 26),Z2317,Z3245,Z4157⟩⟩,⟨⟨Z569,Z1639,(R Z2566 u58 58),Z3602⟩,⟨(R u1 Z795 1),(R (R Z1875 u5 5) u33 33),(R (R Z2751 u113 113) u125 125),Z3818⟩,⟨(R u70 Z1095 70),(R Z2086 u33 33),(R u120 Z2902 120),(R (R Z4072 u27 27) u91 91)⟩,⟨(R (R Z1424 u90 90) u91 91),(R u48 Z2343 48),(R u120 Z3308 120),(R (R Z1424 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z1505 u29 29),(R u48 Z2387 48),Z3372⟩,⟨(R u6 Z653 6),Z1731,Z2647,Z3663⟩,⟨(R (R Z924 u3 3) u27 27),(R u70 Z1940 70),Z2788,Z3873⟩,⟨(R u71 Z1146 71),(R (R Z2193 u44 44) u59 59),Z3098,Z4112⟩⟩,⟨⟨(R u26 Z424 26),Z1569,Z2427,Z3434⟩,⟨(R u7 Z700 7),Z1780,(R u120 Z2678 120),Z3735⟩,⟨Z988,(R u7 Z1976 7),(R Z2829 u56 56),Z4019⟩,⟨Z1200,Z2269,(R (R Z3205 u122 122) u125 125),Z4134⟩⟩,⟨⟨(R (R (R Z526 u67 67) u73 73) u91 91),Z1623,(R u57 Z2499 57),Z3517⟩,⟨(R u48 Z749 48),Z1833,Z2697,Z3787⟩,⟨(R u6 Z1063 6),(R u48 Z2016 48),Z2850,Z4042⟩,⟨(R u26 Z1390 26),(R (R Z2328 u105 105) u125 125),(R (R Z3260 u123 123) u125 125),Z4165⟩⟩,⟨⟨Z576,(R (R (R u97 Z1687 97) u105 105) u113 113),(R (R Z2588 u113 113) u122 122),Z3613⟩,⟨Z845,Z1886,Z2759,Z3833⟩,⟨(R u70 Z1102 70),Z2126,(R u120 Z2907 120),Z4090⟩,⟨(R u93 (R u89 Z1459 89) 93),Z2354,Z3319,(R u93 (R u89 Z1459 89) 93)⟩⟩⟩⟩,⟨⟨⟨⟨Z141,(R u93 Z1468 93),Z2365,Z3327⟩,⟨Z610,Z1710,Z2594,Z3635⟩,⟨Z858,Z1905,Z2771,Z3841⟩,⟨(R u7 Z1118 7),(R (R Z2143 u44 44) u58 58),(R u57 Z2926 57),Z4097⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u93 Z1517 93),Z2394,Z3380⟩,⟨(R u70 Z670 70),Z1751,Z2656,Z3703⟩,⟨Z951,(R u70 Z1949 70),(R u120 Z2794 120),Z3878⟩,⟨(R u71 Z1155 71),(R (R Z2220 u105 105) u123 123),(R Z3103 u123 123),Z4118⟩⟩,⟨⟨(R Z443 u2 2),Z1587,(R u48 Z2439 48),Z3470⟩,⟨(R u71 Z720 71),(R Z1797 u67 67),Z2683,Z3760⟩,⟨Z1002,(R u71 Z1993 71),(R u120 Z2836 120),Z4026⟩,⟨(R u26 Z1280 26),Z2276,Z3211,Z4148⟩⟩,⟨⟨(R Z551 u44 44),Z1630,Z2545,Z3546⟩,⟨(R Z760 u8 8),Z1841,(R Z2722 u61 61),Z3803⟩,⟨(R u6 Z1074 6),(R (R Z2059 u72 72) u112 112),(R u120 Z2889 120),(R (R Z4064 u27 27) u91 91)⟩,⟨Z1395,(R u48 Z2333 48),(R u120 Z3292 120),Z1395⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R u26 Z1492 26),(R Z2377 u112 112),Z3335⟩,⟨(R u6 Z638 6),(R u97 Z1720 97),Z2630,Z3645⟩,⟨(R (R (R Z892 u66 66) u81 81) u90 90),(R u6 Z1918 6),(R u120 Z2781 120),Z3860⟩,⟨(R u7 Z1126 7),(R (R Z2164 u105 105) u122 122),(R (R (R Z3074 u58 58) u59 59) u64 64),Z4102⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1534,Z2401,Z3386⟩,⟨(R u70 Z679 70),(R (R Z1768 u3 3) u33 33),Z2663,Z3712⟩,⟨Z977,Z1958,Z2817,Z3882⟩,⟨(R (R Z1187 u8 8) u56 56),Z2253,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4123⟩⟩,⟨⟨Z474,Z1599,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3481⟩,⟨(R u71 Z727 71),Z1818,Z2687,Z3776⟩,⟨(R (R Z1028 u5 5) u29 29),(R u71 Z2000 71),(R u120 Z2840 120),Z4031⟩,⟨(R (R u26 (R Z1292 u25 25) 26) u58 58),Z2304,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4153⟩⟩,⟨⟨Z560,Z1636,(R Z2562 u58 58),Z3568⟩,⟨(R (R Z787 u72 72) u112 112),Z1852,(R (R Z2747 u113 113) u125 125),Z3813⟩,⟨(R u70 Z1089 70),(R u57 Z2076 57),(R u120 Z2898 120),(R (R Z4068 u27 27) u91 91)⟩,⟨Z1421,(R u48 Z2340 48),(R u120 Z3301 120),Z1421⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1497,(R u48 Z2383 48),Z3351⟩,⟨(R u6 Z648 6),(R u97 Z1725 97),(R Z2643 u113 113),Z3656⟩,⟨Z902,(R u6 Z1924 6),Z2785,Z3864⟩,⟨(R u71 Z1139 71),Z2170,(R (R (R Z3078 u44 44) u58 58) u64 64),Z4108⟩⟩,⟨⟨(R u1 Z379 1),(R u93 Z1562 93),Z2422,Z3425⟩,⟨(R u7 Z691 7),(R u97 Z1775 97),Z2675,Z3719⟩,⟨Z982,(R u7 Z1971 7),Z2821,Z3886⟩,⟨Z1194,Z2263,Z3198,Z4129⟩⟩,⟨⟨Z507,(R Z1613 u64 64),(R u57 Z2490 57),Z3505⟩,⟨Z735,(R Z1825 u44 44),(R u120 Z2691 120),Z3783⟩,⟨(R (R Z1053 u69 69) u81 81),Z2005,Z2846,Z4037⟩,⟨(R u26 Z1387 26),(R (R Z2323 u105 105) u125 125),Z3247,Z4159⟩⟩,⟨⟨Z572,(R u97 (R u65 Z1670 65) 97),(R Z2567 u58 58),Z3606⟩,⟨(R u1 Z798 1),Z1880,(R (R Z2752 u113 113) u125 125),Z3823⟩,⟨(R u70 Z1097 70),Z2117,(R u120 Z2903 120),(R (R Z4074 u27 27) u91 91)⟩,⟨(R (R Z1425 u90 90) u91 91),(R u48 Z2345 48),(R Z3313 u112 112),(R (R Z1425 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u93 Z1509 93),(R u48 Z2388 48),Z3373⟩,⟨(R u70 Z661 70),Z1733,Z2649,Z3670⟩,⟨Z931,(R u70 Z1941 70),(R u120 Z2790 120),Z3874⟩,⟨(R u71 Z1148 71),(R (R Z2195 u44 44) u59 59),(R (R Z3099 u122 122) u123 123),Z4113⟩⟩,⟨⟨(R u26 Z431 26),Z1570,(R Z2429 u112 112),Z3437⟩,⟨(R u7 Z703 7),(R u97 Z1783 97),(R u120 Z2679 120),Z3742⟩,⟨Z992,(R u7 Z1977 7),(R Z2830 u56 56),Z4020⟩,⟨(R u120 Z1202 120),(R Z2270 u112 112),(R (R Z3206 u122 122) u125 125),Z4137⟩⟩,⟨⟨Z527,Z1624,(R u57 Z2503 57),Z3519⟩,⟨Z751,Z1834,Z2700,Z3789⟩,⟨(R u6 Z1067 6),(R u48 Z2022 48),Z2858,Z4043⟩,⟨(R u26 Z1391 26),Z2329,(R Z3261 u125 125),Z4166⟩⟩,⟨⟨Z578,Z1693,(R (R Z2589 u113 113) u122 122),Z3616⟩,⟨(R u26 Z847 26),(R u97 Z1889 97),Z2760,Z3835⟩,⟨(R u70 Z1103 70),Z2135,(R u120 Z2908 120),Z4091⟩,⟨(R u93 (R u89 Z1460 89) 93),Z2360,Z3320,(R u93 (R u89 Z1460 89) 93)⟩⟩⟩⟩,⟨⟨⟨⟨Z161,(R u93 (R u89 Z1471 89) 93),Z2372,Z3328⟩,⟨(R u93 Z616 93),(R (R Z1715 u2 2) u33 33),(R Z2615 u59 59),Z3641⟩,⟨(R u26 Z860 26),(R u6 Z1912 6),(R Z2776 u56 56),Z3854⟩,⟨(R u7 Z1120 7),Z2154,(R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61),Z4099⟩⟩,⟨⟨(R u71 Z311 71),Z1522,Z2396,Z3382⟩,⟨(R u70 Z674 70),Z1752,Z2657,Z3707⟩,⟨Z973,(R u70 Z1950 70),Z2796,Z3879⟩,⟨(R u71 Z1156 71),(R (R Z2222 u105 105) u123 123),(R Z3104 u122 122),Z4120⟩⟩,⟨⟨Z460,Z1588,(R u48 Z2444 48),Z3472⟩,⟨(R u71 Z721 71),Z1799,(R u120 Z2684 120),Z3762⟩,⟨Z1003,(R u71 Z1994 71),(R u120 Z2837 120),Z4027⟩,⟨(R u26 Z1286 26),(R Z2297 u61 61),Z3231,Z4150⟩⟩,⟨⟨(R Z552 u44 44),Z1632,Z2547,Z3550⟩,⟨Z768,Z1846,(R Z2724 u61 61),Z3805⟩,⟨(R u6 Z1076 6),(R u57 Z2067 57),(R u120 Z2890 120),(R (R Z4065 u27 27) u91 91)⟩,⟨Z1418,Z2335,(R u120 Z3295 120),Z1418⟩⟩⟩,⟨⟨⟨Z187,(R u26 Z1493 26),(R Z2378 u112 112),Z3337⟩,⟨(R u6 Z641 6),(R u97 Z1721 97),Z2639,Z3651⟩,⟨(R (R (R Z895 u66 66) u81 81) u90 90),(R u6 Z1920 6),(R u120 Z2782 120),Z3861⟩,⟨(R u7 Z1127 7),(R (R Z2166 u105 105) u122 122),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4103⟩⟩,⟨⟨(R u1 Z370 1),Z1543,Z2419,Z3388⟩,⟨Z682,(R (R Z1769 u3 3) u33 33),Z2667,Z3713⟩,⟨Z979,(R u7 Z1965 7),Z2818,Z3883⟩,⟨Z1190,Z2257,(R (R (R Z3180 u58 58) u61 61) u64 64),Z4125⟩⟩,⟨⟨Z481,(R Z1609 u64 64),(R (R u48 Z2459 48) u64 64),Z3498⟩,⟨(R u71 Z729 71),(R Z1820 u44 44),Z2688,Z3778⟩,⟨(R u93 Z1032 93),(R u71 Z2002 71),(R u120 Z2841 120),(R (R Z4033 u27 27) u91 91)⟩,⟨(R (R u26 (R Z1293 u25 25) 26) u58 58),Z2306,(R (R Z3236 u59 59) u64 64),Z4155⟩⟩,⟨⟨Z563,Z1637,(R Z2563 u58 58),Z3569⟩,⟨(R (R Z789 u72 72) u112 112),Z1866,(R (R Z2748 u113 113) u125 125),Z3816⟩,⟨(R u70 Z1091 70),(R u57 Z2080 57),(R u120 Z2899 120),(R (R Z4070 u27 27) u91 91)⟩,⟨(R (R Z1422 u90 90) u91 91),(R u48 Z2341 48),Z3303,(R (R Z1422 u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u26 Z1499 26),(R u48 Z2384 48),Z3352⟩,⟨(R u6 Z650 6),(R u97 Z1727 97),(R (R Z2644 u113 113) u123 123),Z3658⟩,⟨Z905,(R u6 Z1925 6),Z2786,Z3866⟩,⟨(R u71 Z1142 71),Z2181,Z3095,Z4110⟩⟩,⟨⟨(R u1 Z383 1),(R u93 Z1563 93),Z2424,Z3427⟩,⟨(R u7 Z694 7),Z1777,Z2676,Z3721⟩,⟨Z986,(R u7 Z1973 7),Z2823,Z4015⟩,⟨(R u120 Z1196 120),Z2264,Z3200,Z4130⟩⟩,⟨⟨(R (R (R Z521 u67 67) u73 73) u91 91),Z1616,(R u57 Z2493 57),Z3512⟩,⟨Z739,Z1830,(R u120 Z2692 120),Z3784⟩,⟨Z1057,Z2011,Z2847,Z4038⟩,⟨(R u26 Z1388 26),(R (R Z2325 u105 105) u125 125),(R (R Z3258 u123 123) u125 125),Z4160⟩⟩,⟨⟨Z574,(R u97 (R u65 Z1673 65) 97),Z2583,Z3610⟩,⟨(R u1 Z804 1),(R u97 Z1883 97),Z2753,Z3824⟩,⟨(R u70 Z1099 70),Z2122,(R u120 Z2904 120),(R (R Z4075 u27 27) u91 91)⟩,⟨(R u93 (R u89 Z1455 89) 93),Z2346,Z3317,(R u93 (R u89 Z1455 89) 93)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u93 Z1510 93),(R u48 Z2389 48),Z3375⟩,⟨(R u70 Z664 70),Z1736,Z2650,Z3689⟩,⟨(R (R (R Z945 u67 67) u81 81) u91 91),(R u70 Z1944 70),(R u120 Z2791 120),Z3875⟩,⟨(R u71 Z1150 71),Z2214,(R (R Z3100 u122 122) u123 123),Z4114⟩⟩,⟨⟨(R u26 Z433 26),(R u93 Z1575 93),(R Z2430 u112 112),Z3441⟩,⟨(R u7 Z706 7),(R u97 Z1784 97),(R u120 Z2680 120),Z3756⟩,⟨Z999,(R u7 Z1978 7),(R u120 Z2833 120),Z4022⟩,⟨(R u120 Z1204 120),(R Z2271 u112 112),(R (R Z3207 u122 122) u125 125),Z4138⟩⟩,⟨⟨Z528,Z1627,(R u57 Z2506 57),Z3524⟩,⟨(R u48 Z752 48),Z1836,Z2703,Z3791⟩,⟨(R u6 Z1069 6),(R (R Z2034 u8 8) u56 56),(R u120 Z2886 120),Z4045⟩,⟨Z1392,(R u48 Z2330 48),(R Z3262 u123 123),Z4167⟩⟩,⟨⟨Z579,Z1704,(R Z2590 u113 113),Z3619⟩,⟨Z849,(R u97 Z1890 97),Z2761,Z3837⟩,⟨Z1105,(R (R Z2138 u44 44) u58 58),(R u120 Z2909 120),Z4092⟩,⟨(R u93 Z1462 93),Z2361,Z3321,(R u93 Z1462 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2268766 ok2268766)
