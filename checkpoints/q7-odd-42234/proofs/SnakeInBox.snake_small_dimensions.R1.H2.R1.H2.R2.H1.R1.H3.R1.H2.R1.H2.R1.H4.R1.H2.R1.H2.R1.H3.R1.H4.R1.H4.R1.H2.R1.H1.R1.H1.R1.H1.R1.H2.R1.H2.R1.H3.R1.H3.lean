import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3440961) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 128105521160359) (lf 126458870415456) (lf 128105521160359) (lf 128105521160359)) (lf 112163408068740) (lf 127558852591782)) (node (node (lf 1695903) (lf 3482023) (lf 1695903) (lf 1695903)) (lf 106114751783081) (lf 981897982156300482) (lf 69826572574823)) (node (node (lf 7969714099905612644488) (lf 14630838362) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703145) (lf 188022797295638) (lf 141303956185305)) (node (node (lf 123705863954585) (lf 136350717116456) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405495) (lf 53332690001999) (lf 3416479))) (node (node (node (lf 1122437) (lf 3457353) (lf 1122437) (lf 1122437)) (lf 11611234467) (lf 127007486189767) (lf 7584161833)) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608667668) (lf 15906480325) (lf 17114718439)) (node (node (lf 120409073901723) (lf 11275477032) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637226) (lf 119311441666201) (lf 17249050861)) (node (node (lf 93469629776035) (lf 105565330604086) (lf 93469629776035) (lf 93469629776035)) (lf 7084410014100092207262) (lf 140202699612375) (lf 3244303))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11611234469) (lf 12101532530700077023240) (lf 132506789159081)) (node (node (lf 47832447000599) (lf 12885991488) (lf 47832447000599) (lf 47832447000599)) (lf 104465886920854) (lf 16040714439) (lf 13577312604388730732592)) (node (node (lf 10805813397) (lf 15033573472) (lf 10805813397) (lf 10805813397)) (lf 68723570810909) (lf 122060556427466) (lf 1153061708313116862)) (node (node (lf 56628003282983) (lf 131953878499386) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389089) (lf 123710025212121) (lf 3391779))) (node (node (node (lf 1417373) (lf 3424613) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 7969930299079227113608) (lf 1941613)) (node (node (lf 7895918115861830975622) (lf 10201653272) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279119913) (lf 132506252353741) (lf 2072825)) (node (node (lf 12819112095) (lf 117657945423896) (lf 12819112095) (lf 12819112095)) (lf 9298010295745849426076) (lf 139103322218715) (lf 141304224686273)) (node (node (lf 127005875364007) (lf 136352864600136) (lf 127005875364007) (lf 127005875364007)) (lf 1597507) (lf 195720318353444) (lf 3522869)))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 1204359) (lf 1204359)) (node (lf 128104984289417) (lf 139653010145376) (lf 128104984289417) (lf 128104984289417)) (lf 56629748359235) (lf 7584161895)) (node (node (lf 139273) (lf 3187075) (lf 139273) (lf 139273)) (lf 132503030833321) (lf 6241755205) (lf 69826438291535)) (node (node (lf 7969822190145161560200) (lf 15436144742) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 122610110881991) (lf 1153058409375531192)) (node (node (lf 123708011454617) (lf 102266661453876) (lf 123708011454617) (lf 123708011454617)) (lf 106115691372719) (lf 69825498701855) (lf 3547567))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (lf 12550791339) (lf 127008023044291) (lf 66528037642313)) (node (node (lf 3556941843) (lf 1089543) (lf 3556941843) (lf 3556941843)) (lf 1499191) (lf 5436465223) (lf 17114718383)) (node (node (lf 981886983952629915) (lf 12215001142) (lf 981886983952629915) (lf 981886983952629915)) (lf 104466155389082) (lf 136904298930329) (lf 1153060608667254972)) (node (node (lf 3557105701) (lf 123157516910646) (lf 3557105701) (lf 3557105701)) (lf 35738356260913) (lf 140202699579599) (lf 3391763))) (node (node (node (lf 7379454313395251101828) (lf 3359067) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906250925) (lf 110514274869385) (lf 1080992019110232232)) (node (node (lf 84022336846697872777953286) (lf 15033475168) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 31339772813337) (lf 62128917192783) (lf 132507192074449)) (node (node (lf 14832345237) (lf 16107315312) (lf 14832345237) (lf 14832345237)) (lf 106115557187741) (lf 122060489179290) (lf 141304359002337)) (node (node (lf 56628540137507) (lf 109964048269376) (lf 56628540137507) (lf 56628540137507)) (lf 141300197744801) (lf 141302345474265) (lf 3408169))) (node (node (node (lf 253969) (lf 3359079) (lf 253969) (lf 253969)) (lf 12819226795) (lf 8560262142083443753096) (lf 68727060930605)) (node (node (lf 18143619768341) (lf 12080701492) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023577) (lf 8855446076609906966672) (lf 2039929)) (node (node (lf 14966579355) (lf 131951596797976) (lf 14966579355) (lf 14966579355)) (lf 35738356244527) (lf 139103322218701) (lf 141303956119745)) (node (node (lf 8486322024707295297670) (lf 123159664394326) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624713411) (lf 1892455) (lf 3473719)))) (node (node (node (node (lf 1597587) (lf 3457347) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123400) (lf 139653412798566) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 47834057990211) (lf 66528037642343)) (node (node (lf 1187977) (lf 3391869) (lf 1187977) (lf 1187977)) (lf 8855234388183685070992) (lf 14027432139) (lf 17114734831)) (node (node (lf 10404369013426501156891) (lf 16644104312) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 7084382990303170461848) (lf 122060287959190) (lf 1040475)) (node (node (lf 8265006124671624741008) (lf 119858847760436) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200686117023) (lf 123710025195735) (lf 3227913))) (node (node (node (lf 1122439) (lf 3375445) (lf 1122439) (lf 1122439)) (lf 3020251173) (lf 8486466154191170060422) (lf 136905372803303)) (node (node (lf 86321931657363) (lf 1187973) (lf 86321931657363) (lf 86321931657363)) (lf 1396146674501730326) (lf 14027448523) (lf 1974385)) (node (node (lf 6241394717) (lf 12886089792) (lf 6241394717) (lf 6241394717)) (lf 68723839311931) (lf 1117015867454570648) (lf 141304358887647)) (node (node (lf 99517413531813) (lf 138550679928886) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779568176) (lf 1843297) (lf 3375385))) (node (node (node (lf 630813) (lf 3375457) (lf 630813) (lf 630813)) (lf 8707709976289488486564) (lf 128107668906183) (lf 16040960171)) (node (node (lf 100615985504407) (lf 16643981317) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023607) (lf 101553310987325458780586000) (lf 141303419314385)) (node (node (lf 2214846487) (lf 16912621692) (lf 2214846487) (lf 2214846487)) (lf 139100906021045) (lf 6241869901) (lf 141304358969537)) (node (node (lf 100616656707747) (lf 126456722931776) (lf 100616656707747) (lf 100616656707747)) (lf 141300197728417) (lf 8302034753247350751392) (lf 3522857))) (node (node (node (lf 9961593105864873607174) (lf 3506535) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 120410416455883) (lf 16175177933)) (node (node (lf 10330428900450345582600) (lf 12483354682) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101717107974297) (lf 22817767444) (lf 8121024568)) (node (node (lf 1318945) (lf 98967321215016) (lf 1318945) (lf 1318945)) (lf 35738356211743) (lf 1135030266232520860) (lf 9482770504547611443392)) (node (node (lf 89464347826477860678582308) (lf 138552827412566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5167947843) (lf 1612345848116068390) (lf 3391803)))) (node (node (node (node (lf 73733) (lf 3227975) (lf 73733) (lf 73733)) (node (lf 1342104577880981547) (lf 138555109113976) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 113812943986883) (lf 66527500754985)) (node (node (lf 1204243) (lf 3506557) (lf 1204243) (lf 1204243)) (lf 1387141674337476644) (lf 14027432133) (lf 132507192058063)) (node (node (lf 120407060603027) (lf 17046757502) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 123709622509769) (lf 2072701)) (node (node (lf 1306066984232058915) (lf 136351522422836) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 140200551866543) (lf 140202833862871) (lf 3260685))) (node (node (node (lf 1122313) (lf 3490133) (lf 1122313) (lf 1122313)) (lf 4094009381) (lf 40136939708425) (lf 136904835915945)) (node (node (lf 810733705035423876) (lf 12080685108) (lf 810733705035423876) (lf 810733705035423876)) (lf 104465954168998) (lf 13893198023) (lf 13577312605488510992464)) (node (node (lf 10805813403) (lf 14362484822) (lf 10805813403) (lf 10805813403)) (lf 35738221977629) (lf 122610379350219) (lf 140754603065566)) (node (node (lf 810742502202318980) (lf 117660227125306) (lf 810742502202318980) (lf 810742502202318980)) (lf 106115691421873) (lf 1585320401457348688) (lf 3522841))) (node (node (node (lf 1417361) (lf 3490145) (lf 1417361) (lf 1417361)) (lf 4228243495) (lf 128107668906181) (lf 15973843114)) (node (node (lf 118208171532435) (lf 17046683653) (lf 118208171532435) (lf 118208171532435)) (lf 35737953542185) (lf 132505178595529) (lf 8892402629997261095088)) (node (node (lf 6375596055) (lf 98966247473176) (lf 6375596055) (lf 6375596055)) (lf 106115557138589) (lf 8389402717) (lf 141304224751857)) (node (node (lf 127005875314855) (lf 139650862661696) (lf 127005875314855) (lf 127005875314855)) (lf 9445602264933595545760) (lf 9445746396616225063072) (lf 3391797))) (node (node (node (lf 1302663) (lf 3342703) (lf 1302663) (lf 1302663)) (lf 62126769446957) (lf 120410416439491) (lf 139104396091597)) (node (node (lf 119307817394325) (lf 13422878792) (lf 119307817394325) (lf 119307817394325)) (lf 136902151184567) (lf 1761367) (lf 17249018041)) (node (node (lf 53330676293661) (lf 109962437656616) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705591) (lf 53332690034775) (lf 3195139)) (node (node (lf 89464347826477860678565896) (lf 131956025983066) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 630853) (lf 131407143297191) (lf 3277119))))) (node (node (node (node (node (lf 1204357) (lf 3473729) (lf 1204357) (lf 1204357)) (node (lf 101716168319113) (lf 131956428636256) (lf 101716168319113) (lf 101716168319113)) (lf 112163609419908) (lf 1071984270166769830)) (node (node (lf 1695919) (lf 3506545) (lf 1695919) (lf 1695919)) (lf 132503030849705) (lf 5436448837) (lf 62129856897103)) (node (node (lf 7969822190145161576596) (lf 15033171975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703129) (lf 188022327394326) (lf 141303956185273)) (node (node (lf 123708011454623) (lf 138549740404776) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405487) (lf 69825498701911) (lf 3449251))) (node (node (node (lf 1220741) (lf 3490121) (lf 1220741) (lf 1220741)) (lf 12550774955) (lf 127008023060679) (lf 8121032777)) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (lf 103915996881045) (lf 15906611405) (lf 16040911055)) (node (node (lf 120409073868947) (lf 12080021521) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637210) (lf 136903762043033) (lf 17249050845)) (node (node (lf 1351717) (lf 109963377180726) (lf 1351717) (lf 1351717)) (lf 9371810785588483047582) (lf 122610245099679) (lf 3260687))) (node (node (node (lf 110512261243017) (lf 3473751) (lf 110512261243017) (lf 110512261243017)) (lf 12684992683) (lf 12101532530700077006856) (lf 136904835670185)) (node (node (lf 47830836371475) (lf 13422862408) (lf 47830836371475) (lf 47830836371475)) (lf 1515577) (lf 16040845519) (lf 141303419363565)) (node (node (lf 12684894365) (lf 15435874321) (lf 12684894365) (lf 12684894365)) (lf 95509714830349899919622172) (lf 122060556427418) (lf 140203706269886)) (node (node (lf 56628540153895) (lf 136351925076026) (lf 56628540153895) (lf 56628540153895)) (lf 141300197744825) (lf 141302345490653) (lf 3227943))) (node (node (node (lf 1679517) (lf 3457381) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 8560226109437932765320) (lf 8389533805)) (node (node (lf 7896026205551489900678) (lf 11274616839) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279119897) (lf 132506252353737) (lf 2039989)) (node (node (lf 14966595743) (lf 119856968712216) (lf 14966595743) (lf 14966595743)) (lf 9298023808193998979228) (lf 123709890977949) (lf 141304224555201)) (node (node (lf 6715398561535624495238) (lf 138551887888456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5033746499) (lf 195720049623076) (lf 3359031)))) (node (node (node (node (lf 1335431) (lf 3359043) (lf 1335431) (lf 1335431)) (node (lf 6789194545579406164104) (lf 131956831289446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 47834058006599) (lf 8121032807)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (lf 132504104607917) (lf 7315497029) (lf 69826438291503)) (node (node (lf 1269787) (lf 16107044871) (lf 1269787) (lf 1269787)) (lf 136902151184553) (lf 122610110881943) (lf 1040509)) (node (node (lf 7084274890716363292816) (lf 105565196386356) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691372703) (lf 69825364451415) (lf 3383707))) (node (node (node (lf 188423) (lf 3440973) (lf 188423) (lf 188423)) (lf 12550758563) (lf 127008023109831) (lf 66528037642281)) (node (node (lf 29139004497941) (lf 1106053) (lf 29139004497941) (lf 29139004497941)) (lf 34638441930775) (lf 6375989319) (lf 140203773452495)) (node (node (lf 1286173) (lf 12482723857) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 136903761928345) (lf 2089087)) (node (node (lf 3557138469) (lf 126456051843126) (lf 3557138469) (lf 3557138469)) (lf 35738356228145) (lf 140202699579551) (lf 3522835))) (node (node (node (lf 237585) (lf 3440987) (lf 237585) (lf 237585)) (lf 12684992677) (lf 119311039013063) (lf 1117020816129196200)) (node (node (lf 87421443301523) (lf 15435874309) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136309) (lf 53331750395977) (lf 132507192074417)) (node (node (lf 14832607389) (lf 16643981329) (lf 14832607389) (lf 14832607389)) (lf 139101174472891) (lf 1810525) (lf 141304359002305)) (node (node (lf 56628540203047) (lf 117660629778496) (lf 56628540203047) (lf 56628540203047)) (lf 106115557171377) (lf 141302345474209) (lf 3424553))) (node (node (node (lf 385041) (lf 3408231) (lf 385041) (lf 385041)) (lf 16040452267) (lf 1663051) (lf 8389500973)) (node (node (lf 10330428900450345598996) (lf 12214255623) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279021593) (lf 8855446076609906933904) (lf 991336)) (node (node (lf 12819095703) (lf 136349643374616) (lf 12819095703) (lf 12819095703)) (lf 35738356244511) (lf 139103322218653) (lf 141303419248833)) (node (node (lf 1384489) (lf 126458199326806) (lf 1384489) (lf 1384489)) (lf 13624729795) (lf 1612349146718330950) (lf 3506487)))) (node (node (node (node (lf 1597603) (lf 3490115) (lf 1597603) (lf 1597603)) (node (lf 8560118009301034107016) (lf 136355548954736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 56630687883331) (lf 62129454243913)) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (lf 8855301943827497320592) (lf 13758980293) (lf 16175194319)) (node (node (lf 102815008792731) (lf 16912449543) (lf 102815008792731) (lf 102815008792731)) (lf 9150449853405299277976) (lf 118761685827734) (lf 1040443)) (node (node (lf 1335331) (lf 123157382692916) (lf 1335331) (lf 1335331)) (lf 105015911309487) (lf 123710025195727) (lf 3178765))) (node (node (node (lf 1237127) (lf 3391829) (lf 1237127) (lf 1237127)) (lf 3288703013) (lf 8486466157489772093574) (lf 132506789404873)) (node (node (lf 99516071190675) (lf 10201636888) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973036613654) (lf 14027448519) (lf 62129856946257)) (node (node (lf 4093878293) (lf 13422362641) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 1117015867454455960) (lf 141304358887615)) (node (node (lf 6641602578041397330052) (lf 139650191573046) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 11806208975238779568160) (lf 53332690051153) (lf 3408153))) (node (node (node (lf 630829) (lf 3408225) (lf 630829) (lf 630829)) (lf 1433647) (lf 128106595147913) (lf 15906463915)) (node (node (lf 118208171548823) (lf 16644087928) (lf 118208171548823) (lf 118208171548823)) (lf 31339772715033) (lf 101553901283135817486237712) (lf 132506789224625)) (node (node (lf 2080595991) (lf 17046683665) (lf 2080595991) (lf 2080595991)) (lf 139100906021037) (lf 8389369947) (lf 141304358904033)) (node (node (lf 127004935774371) (lf 131954281152576) (lf 127004935774371) (lf 127004935774371)) (lf 141300197630113) (lf 9445746397716005191840) (lf 3162411))) (node (node (node (lf 1302673) (lf 3539303) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 13893214411) (lf 16175177901)) (node (node (lf 88520954929301) (lf 12885426183) (lf 88520954929301) (lf 88520954929301)) (lf 136901614297269) (lf 22817570836) (lf 8121024568)) (node (node (lf 53328528793625) (lf 100066832859176) (lf 53328528793625) (lf 53328528793625)) (lf 69823350956087) (lf 1135028616763637916) (lf 9482761497348356702400)) (node (node (lf 89464347790445215167578120) (lf 139652339056726) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 565315) (lf 13208364209916567142438) (lf 3473723)))) (node (node (node (node (lf 172037) (lf 3375433) (lf 172037) (lf 172037)) (node (lf 102816082665643) (lf 139654620758136) (lf 102816082665643) (lf 102816082665643)) (lf 118210990497987) (lf 57731273269289)) (node (node (lf 1812127763) (lf 3539325) (lf 1812127763) (lf 1812127763)) (lf 1387141674337476628) (lf 14832771277) (lf 132507192058031)) (node (node (lf 120409073885339) (lf 10200743953) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 136904298930391) (lf 8389501021)) (node (node (lf 11208532131) (lf 138550545711156) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 140202833862863) (lf 3326221))) (node (node (node (lf 40134926082057) (lf 3539285) (lf 40134926082057) (lf 40134926082057)) (lf 7315234853) (lf 12101532530700077023300) (lf 128108608430249)) (node (node (lf 1237015) (lf 12214902838) (lf 1237015) (lf 1237015)) (lf 104465954168982) (lf 14966972619) (lf 13577312605488510992432)) (node (node (lf 10537361557) (lf 14630469649) (lf 10537361557) (lf 10537361557)) (lf 68723839311925) (lf 122610379350171) (lf 140754603065534)) (node (node (lf 1368103) (lf 119859250413626) (lf 1368103) (lf 1368103)) (lf 106115691421857) (lf 1585320401457348640) (lf 3162395))) (node (node (node (lf 1679505) (lf 3514795) (lf 1679505) (lf 1679505)) (lf 7449468967) (lf 128106595131529) (lf 130857723052202)) (node (node (lf 118209782145171) (lf 17046741118) (lf 118209782145171) (lf 118209782145171)) (lf 35737953542169) (lf 132506252353743) (lf 9445818464107209818288)) (node (node (lf 6375858207) (lf 100065759117336) (lf 6375858207) (lf 6375858207)) (lf 139101174472885) (lf 6510321693) (lf 141304224751841)) (node (node (lf 100617059360931) (lf 119860189937736) (lf 100617059360931) (lf 100617059360931)) (lf 9445602264933595480224) (lf 7315726405) (lf 3424565))) (node (node (node (lf 1433735) (lf 3408241) (lf 1433735) (lf 1433735)) (lf 62126769446953) (lf 13893198019) (lf 139104396091565)) (node (node (lf 119307280490633) (lf 14362001415) (lf 119307280490633) (lf 119307280490633)) (lf 101717107875993) (lf 52232641372183) (lf 16712016089)) (node (node (lf 53330676293657) (lf 119858042454056) (lf 53330676293657) (lf 53330676293657)) (lf 69823216672815) (lf 53332690034767) (lf 3219847)) (node (node (lf 97318121824421) (lf 136354072559706) (lf 97318121824421) (lf 97318121824421)) (lf 112713432342723) (lf 130857454854342) (lf 3350935))))) (node (node (node (node (node (lf 1335429) (lf 3506497) (lf 1335429) (lf 1335429)) (node (lf 128105521160357) (lf 136354475212896) (lf 128105521160357) (lf 128105521160357)) (lf 1630279) (lf 130857387475110)) (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (lf 132504104607919) (lf 6241787981) (lf 62129856897071)) (node (node (lf 7969822186296669536392) (lf 15033491552) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184565) (lf 1540282755446259734) (lf 141303956054201)) (node (node (lf 106113677893785) (lf 139649252048936) (lf 106113677893785) (lf 106113677893785)) (lf 106115691405471) (lf 53332690001951) (lf 3482023))) (node (node (node (lf 1351813) (lf 3539273) (lf 1351813) (lf 1351813)) (lf 102816082649251) (lf 118211393151171) (lf 8121032745)) (node (node (lf 84672462880915) (lf 3506559) (lf 84672462880915) (lf 84672462880915)) (lf 12148056213) (lf 8707854109071898132676) (lf 16040911023)) (node (node (lf 837756402579759250) (lf 12080783412) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 136904298930377) (lf 141304224653533)) (node (node (lf 3557072931) (lf 117659958689846) (lf 3557072931) (lf 3557072931)) (lf 9371806279240076607646) (lf 140202699612367) (lf 3293455))) (node (node (node (lf 6198790635083801870468) (lf 3490135) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218155) (lf 119310502125765) (lf 1117024664621465800)) (node (node (lf 47832446984211) (lf 14362386518) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558581) (lf 8781650092566125297862) (lf 132507192107217)) (node (node (lf 14832378013) (lf 15436226662) (lf 14832378013) (lf 14832378013)) (lf 106115557187765) (lf 999920078253801626) (lf 141304359002361)) (node (node (lf 30239724199971) (lf 138550948364346) (lf 30239724199971) (lf 30239724199971)) (lf 106115691323553) (lf 123710025212065) (lf 3309863))) (node (node (node (lf 1679533) (lf 3506533) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 8560262138234951729288) (lf 7584194637)) (node (node (lf 7896026205551422750854) (lf 11275395112) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953443865) (lf 8265082710607389065360) (lf 2072757)) (node (node (lf 10671579287) (lf 123155503644696) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 139103053766861) (lf 141303956250849)) (node (node (lf 8486285992611741450374) (lf 139651399532616) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1450199766641705027) (lf 195720318058532) (lf 3408183)))) (node (node (node (node (lf 1597575) (lf 3391811) (lf 1597575) (lf 1597575)) (node (lf 8560118009301034123428) (lf 136354877866086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630151028807) (lf 7047274569)) (node (node (lf 401425) (lf 3277179) (lf 401425) (lf 401425)) (lf 132504104607913) (lf 7315628109) (lf 13503584176538181550126)) (node (node (lf 10404224882845128286226) (lf 16107233392) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184537) (lf 122609976533143) (lf 1024091)) (node (node (lf 8264866511433774596240) (lf 109963242962996) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117047) (lf 69825364418639) (lf 3178761))) (node (node (node (lf 319495) (lf 3178833) (lf 319495) (lf 319495)) (lf 837765199746654370) (lf 7896134315035445444742) (lf 62129453998121)) (node (node (lf 3556974613) (lf 1187845) (lf 3556974613) (lf 3556974613)) (lf 1396149973103861798) (lf 7449731143) (lf 140203773452463)) (node (node (lf 2214830101) (lf 12483436602) (lf 2214830101) (lf 2214830101)) (lf 35738222026805) (lf 1117015867454570696) (lf 8523604031)) (node (node (lf 95119098552483) (lf 131953610063926) (lf 95119098552483) (lf 95119098552483)) (lf 35738356162593) (lf 8265145767599913156766) (lf 3162391))) (node (node (node (lf 368657) (lf 3342685) (lf 368657) (lf 368657)) (lf 15906218149) (lf 128107132035271) (lf 1117024664621220008)) (node (node (lf 100615582834835) (lf 15436128358) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558569) (lf 62128917192781) (lf 141303419347177)) (node (node (lf 8117414157133615939732) (lf 16644186232) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399665325) (lf 6510321755) (lf 141304358969585)) (node (node (lf 88858040197222780681601030) (lf 119859653066816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115557105825) (lf 123709622460577) (lf 3457321))) (node (node (node (lf 647185) (lf 3424615) (lf 647185) (lf 647185)) (lf 12819226791) (lf 1486230763086635074) (lf 13429788193594314162220)) (node (node (lf 10330428896601853558792) (lf 12214919222) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115288719541) (lf 6241689621) (lf 8121024568)) (node (node (lf 14966579351) (lf 138548666662936) (lf 14966579351) (lf 14966579351)) (lf 69823350956091) (lf 1135030266232520908) (lf 9482770506747171700960)) (node (node (lf 26940786663461) (lf 131955757547606) (lf 26940786663461) (lf 26940786663461)) (lf 111063963566275) (lf 1612349146718330918) (lf 3522871)))) (node (node (node (node (lf 873787397950718084) (lf 3162439) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1400875) (lf 138554572243056) (lf 1400875) (lf 1400875)) (lf 56630687948871) (lf 62129454243881)) (node (node (lf 1450129) (lf 3441021) (lf 1450129) (lf 1450129)) (lf 1482805) (lf 14832738507) (lf 16175194287)) (node (node (lf 120407194837147) (lf 16912539772) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 999917878962077846) (lf 745531)) (node (node (lf 2617548835) (lf 126455917625396) (lf 2617548835) (lf 2617548835)) (lf 105015911309471) (lf 140202833862875) (lf 3195149))) (node (node (node (lf 1368199) (lf 3424597) (lf 1368199) (lf 1368199)) (lf 4094042157) (lf 8486466157489704943750) (lf 132506789404841)) (node (node (lf 99516339658901) (lf 11275378728) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091735) (lf 14966989007) (lf 62129856946225)) (node (node (lf 6241361941) (lf 13422960712) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 1794139) (lf 141304358756543)) (node (node (lf 810740302977712260) (lf 105565599039546) (lf 810740302977712260) (lf 810740302977712260)) (lf 11806208975238511067168) (lf 53332689952801) (lf 3424537))) (node (node (node (lf 9887797121271134814212) (lf 3440993) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288719399) (lf 119311039013061) (lf 16040681643)) (node (node (lf 118209782161559) (lf 16912449541) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136297) (lf 114912858317001) (lf 9445818464107210014928)) (node (node (lf 4228112411) (lf 17046839422) (lf 4228112411) (lf 4228112411)) (lf 139100906021021) (lf 6241869853) (lf 141304358904001)) (node (node (lf 100617059377319) (lf 136352327729216) (lf 100617059377319) (lf 100617059377319)) (lf 7121298999747529801888) (lf 9445746397716005126304) (lf 3211569))) (node (node (node (lf 1433745) (lf 3342701) (lf 1433745) (lf 1433745)) (lf 62126769446959) (lf 13758980291) (lf 16980484301)) (node (node (lf 119307280507029) (lf 12886007872) (lf 119307280507029) (lf 119307280507029)) (lf 106115288719529) (lf 186923151294484) (lf 17249018089)) (node (node (lf 53330676293663) (lf 102265856147496) (lf 53330676293663) (lf 53330676293663)) (lf 69823350956079) (lf 1135030266232406172) (lf 3162371)) (node (node (lf 89464347826474012186542088) (lf 123159932829786) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 5167980613) (lf 1612349146650951718) (lf 3178813)))) (node (node (node (node (lf 303109) (lf 3408201) (lf 303109) (lf 303109)) (node (lf 11745468587) (lf 139654889193596) (lf 11745468587) (lf 11745468587)) (lf 127007083520195) (lf 8121098345)) (node (node (lf 1234000593027235859) (lf 3383707) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1387139475112755220) (lf 15906513101) (lf 140203907735759)) (node (node (lf 102815008776339) (lf 10201735192) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 123709622509721) (lf 8389500989)) (node (node (lf 11476967587) (lf 139650057355316) (lf 11476967587) (lf 11476967587)) (lf 140200551833775) (lf 140202833862815) (lf 3162383))) (node (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315365933) (lf 99135754491495030974873608) (lf 136905372803273)) (node (node (lf 47830433718291) (lf 12482723845) (lf 47830433718291) (lf 47830433718291)) (lf 101167352037526) (lf 16040714443) (lf 111225344864161882050265136)) (node (node (lf 12684861595) (lf 14630920282) (lf 12684861595) (lf 12684861595)) (lf 68723839311917) (lf 121510733373595) (lf 140754602934462)) (node (node (lf 30239321546787) (lf 123157785346106) (lf 30239321546787) (lf 30239321546787)) (lf 141300197744829) (lf 1585320401457250336) (lf 3277083))) (node (node (node (lf 1286277) (lf 3375461) (lf 1286277) (lf 1286277)) (lf 7449600047) (lf 128107668971721) (lf 15839346858)) (node (node (lf 118209782210711) (lf 1187975) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023605) (lf 123709085556937) (lf 9445818464106941382832)) (node (node (lf 10805829787) (lf 102264782405656) (lf 10805829787) (lf 10805829787)) (lf 139101174472877) (lf 105181121531399715726917660) (lf 141304224751809)) (node (node (lf 127005338427555) (lf 126457259802696) (lf 127005338427555) (lf 127005338427555)) (lf 9445602264933327044768) (lf 7315431461) (lf 3473717))) (node (node (node (lf 1695879) (lf 3441009) (lf 1695879) (lf 1695879)) (lf 91880723694654925561987088) (lf 14698537163) (lf 1135039063399170220)) (node (node (lf 101715631349897) (lf 14362402902) (lf 101715631349897) (lf 101715631349897)) (lf 136901614297257) (lf 188022797295686) (lf 16712016057)) (node (node (lf 87045020344130017658339344) (lf 126455112319016) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823216672799) (lf 69825498701915) (lf 3227907)) (node (node (lf 101716168335525) (lf 138553095848026) (lf 101716168335525) (lf 101716168335525)) (lf 918844288368394372) (lf 130857454854310) (lf 3375425))))) (node (node (node (node (node (lf 1597573) (lf 3522881) (lf 1597573) (lf 1597573)) (node (lf 101716705222793) (lf 138553498501216) (lf 101716705222793) (lf 101716705222793)) (lf 47833655337027) (lf 1908841)) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 7315529805) (lf 69826572574767)) (node (node (lf 7969822190145161576584) (lf 15435874311) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101716973658265) (lf 1540282755446259734) (lf 136904835801273)) (node (node (lf 123708011454621) (lf 100067638165556) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117051) (lf 69825498701903) (lf 3514795))) (node (node (node (lf 1613957) (lf 3162443) (lf 1613957) (lf 1613957)) (lf 11745452195) (lf 127007486173379) (lf 7047028777)) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 1695823) (lf 17114718415)) (node (node (lf 981871590655615122) (lf 12214255633) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366643761306) (lf 123709622395033) (lf 16980484317)) (node (node (lf 29140078370853) (lf 119858981978166) (lf 29140078370853) (lf 29140078370853)) (lf 1581121) (lf 140202699612319) (lf 3326223))) (node (node (node (lf 7379382255801213173892) (lf 3539287) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686309) (lf 128106595147973) (lf 1117024664621465768)) (node (node (lf 47832447049751) (lf 14630821978) (lf 47832447049751) (lf 47832447049751)) (lf 31339772813353) (lf 1712209) (lf 141303419363561)) (node (node (lf 12684861589) (lf 16107044881) (lf 12684861589) (lf 12684861589)) (lf 106115557187757) (lf 120960977551514) (lf 141304359002353)) (node (node (lf 56628003266595) (lf 139650460008506) (lf 56628003266595) (lf 56628003266595)) (lf 141300197744817) (lf 123710025113761) (lf 3375401))) (node (node (node (lf 918828892453732484) (lf 3539301) (lf 918828892453732484) (lf 918828892453732484)) (lf 11745452199) (lf 8560262142083443769480) (lf 7584194605)) (node (node (lf 1253401) (lf 12080021511) (lf 1253401) (lf 1253401)) (lf 66524816023593) (lf 8855378520966094717072) (lf 16913465524)) (node (node (lf 12819095707) (lf 126454038577176) (lf 12819095707) (lf 12819095707)) (lf 35738356244535) (lf 139103053766813) (lf 141303956250817)) (node (node (lf 8486322024707362447494) (lf 119861129461846) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 13356277955) (lf 1603340847951675428) (lf 3424567)))) (node (node (node (node (lf 1335443) (lf 3424579) (lf 1335443) (lf 1335443)) (node (lf 8560118005452542083208) (lf 138553901154406) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687899719) (lf 7047274537)) (node (node (lf 663569) (lf 3375485) (lf 663569) (lf 663569)) (lf 7084346957107568115856) (lf 100344827939109294114947140) (lf 16175194343)) (node (node (lf 10404368998033204142098) (lf 16643981319) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 136901614182553) (lf 122060287959238) (lf 1024059)) (node (node (lf 8265006124671624773776) (lf 117659824472116) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200686117039) (lf 69825364418591) (lf 3211529))) (node (node (node (lf 581639) (lf 3342673) (lf 581639) (lf 581639)) (lf 1417261) (lf 8486430125394151096454) (lf 66527500509225)) (node (node (lf 3557007381) (lf 1089553) (lf 3557007381) (lf 3557007381)) (lf 1396149973103861782) (lf 7449862223) (lf 9372026984762097385646)) (node (node (lf 4093911069) (lf 12885426193) (lf 4093911069) (lf 4093911069)) (lf 35738222026797) (lf 1008925627905540248) (lf 1720444884026638398)) (node (node (lf 99517145063587) (lf 136351656640566) (lf 99517145063587) (lf 99517145063587)) (lf 96716463925156082222497824) (lf 9371954918370892693662) (lf 3211543))) (node (node (node (lf 630801) (lf 3318163) (lf 630801) (lf 630801)) (lf 15906349229) (lf 114912455614601) (lf 16040960203)) (node (node (lf 118207768879251) (lf 16107217008) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558553) (lf 62128917192777) (lf 132507057660081)) (node (node (lf 1302559) (lf 16912449553) (lf 1302559) (lf 1302559)) (lf 103916399665309) (lf 68725987057755) (lf 141304358969569)) (node (node (lf 96218610196643) (lf 123158187999296) (lf 96218610196643) (lf 96218610196643)) (lf 141300197728433) (lf 9445746397716005191888) (lf 3506473))) (node (node (node (lf 647215) (lf 3457383) (lf 647215) (lf 647215)) (lf 16040452263) (lf 1486237360290627659) (lf 16980517101)) (node (node (lf 10330428900450345598984) (lf 12482723847) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101717107974313) (lf 22817767492) (lf 991288)) (node (node (lf 14966841503) (lf 139648178307096) (lf 14966841503) (lf 14966841503)) (lf 35738356211759) (lf 1008927827197264028) (lf 9482770506746634698944)) (node (node (lf 89462576903014139050622984) (lf 136353804124246) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1613893) (lf 13208364209916567142438) (lf 3359035)))) (node (node (node (node (lf 1089541) (lf 3211591) (lf 1089541) (lf 1089541)) (node (lf 1342097980676988962) (lf 139654083887216) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 98531217785703672605851654) (lf 66527500755017)) (node (node (lf 1712273) (lf 3473789) (lf 1712273) (lf 1712273)) (lf 31339638464533) (lf 15906480331) (lf 140203907735783)) (node (node (lf 102814874558611) (lf 17046683655) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455803985946) (lf 122060220711062) (lf 1702429936700833850)) (node (node (lf 2885984291) (lf 131953475846196) (lf 2885984291) (lf 2885984291)) (lf 140200551866551) (lf 123710025195679) (lf 3244301))) (node (node (node (lf 1630343) (lf 3473749) (lf 1630343) (lf 1630343)) (lf 7315267629) (lf 1646665) (lf 136904835915977)) (node (node (lf 810733704834072708) (lf 12080021509) (lf 810733704834072708) (lf 810733704834072708)) (lf 105015642742935) (lf 16040730831) (lf 62129722499121)) (node (node (lf 6241624093) (lf 14362001425) (lf 6241624093) (lf 6241624093)) (lf 35738221977645) (lf 12765570287955624935450) (lf 140203773386943)) (node (node (lf 810742502000967812) (lf 109963645616186) (lf 810742502000967812) (lf 810742502000967812)) (lf 11806208974138999439392) (lf 53332555735073) (lf 3490073))) (node (node (node (lf 1286289) (lf 3473761) (lf 1286289) (lf 1286289)) (lf 7449485359) (lf 128107132035269) (lf 15973843146)) (node (node (lf 100615985488019) (lf 16912523388) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136281) (lf 123709085573321) (lf 9445818464107210014896)) (node (node (lf 4228112407) (lf 92369177608216) (lf 4228112407) (lf 4228112407)) (lf 106115557138605) (lf 6510321741) (lf 141304358772929)) (node (node (lf 127005338443943) (lf 138551351017536) (lf 127005338443943) (lf 127005338443943)) (lf 9445602264933595545776) (lf 9445746397715736690848) (lf 3375413))) (node (node (node (lf 1695889) (lf 3285391) (lf 1695889) (lf 1695889)) (lf 62125695672361) (lf 14698520779) (lf 16980484269)) (node (node (lf 119307817394327) (lf 13422362631) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719513) (lf 186923151294484) (lf 17249018073)) (node (node (lf 35736342732825) (lf 105564391079976) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956063) (lf 1826911) (lf 3187075)) (node (node (lf 89464347826477860678582280) (lf 126458467762266) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 598085) (lf 131407277777095) (lf 3277117)))) (node (node (node (node (lf 565253) (lf 3424585) (lf 565253) (lf 565253)) (lf 102815948431523) (lf 118211393167559) (lf 7584161865)) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (lf 1387141674136010772) (lf 14832738501) (lf 140203907735727)) (node (node (lf 120407194820755) (lf 11274616849) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 136903762043081) (lf 1711436585126035516)) (node (node (lf 11476983971) (lf 102266795671606) (lf 11476983971) (lf 11476983971)) (lf 140200551833759) (lf 122610245099727) (lf 3211535))) (node (node (node (lf 79791760533807327459983364) (lf 3408215) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686315) (lf 12101532526851584983048) (lf 136905372803241)) (node (node (lf 47830836387863) (lf 12483338298) (lf 47830836387863) (lf 47830836387863)) (lf 855785096552431766) (lf 14966972615) (lf 13577312605488242360368)) (node (node (lf 14832345243) (lf 15033171985) (lf 14832345243) (lf 14832345243)) (lf 68723570810925) (lf 122610245001371) (lf 1153061708313116862)) (node (node (lf 56627600613411) (lf 126456320278586) (lf 56627600613411) (lf 56627600613411)) (lf 106115691389105) (lf 1585320401323032608) (lf 3277089))) (node (node (node (lf 1417349) (lf 3391845) (lf 1417349) (lf 1417349)) (lf 11879702699) (lf 8560262142083443769540) (lf 15973564586)) (node (node (lf 6715326495144419672198) (lf 10200743943) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339638497305) (lf 132505178579145) (lf 9445818463007429755056)) (node (node (lf 10805829783) (lf 105563317338136) (lf 10805829783) (lf 10805829783)) (lf 139101174472861) (lf 123709890977997) (lf 141304224686305)) (node (node (lf 127005875298467) (lf 131954818023496) (lf 127005875298467) (lf 127005875298467)) (lf 9445602263833815416992) (lf 195720318353476) (lf 3506485))) (node (node (node (lf 1433759) (lf 3457393) (lf 1433759) (lf 1433759)) (lf 106114751783085) (lf 14698504387) (lf 1957999)) (node (node (lf 6789122479188201341064) (lf 14630469639) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 1540282755446259734) (lf 16711884985)) (node (node (lf 106113677910169) (lf 131952670539816) (lf 106113677910169) (lf 106113677910169)) (lf 96114251527134608856825886) (lf 53332690034719) (lf 3350935)) (node (node (lf 128104984289447) (lf 139652607492186) (lf 128104984289447) (lf 128104984289447)) (lf 109964384813188) (lf 1071984270166769830) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f6a588ca3d10692c3e34085ea961b1a0430485ec96170e0415d4b0983b217f2583c39706452c162d48b038d561ce2580c4230bf52bfe0ec8aba95fb06ec1604afb84da021257cc8350b7e1e0e3c1885495ef1f643ff47f58fea0d0a3ecc8930fb12bd62c8851090bf224c42f467b8cf6019a579ca550f8d2bc616b86ee8f6f216c3db4aef8b321cf2576c32b06452bae3f1889d0ff91eee44487ba95d305bc1d14ae78b42150a572c6630c121782571c28d07b90d461a8832295c3007c00d84f295bf166c56d4add8b361d2456dc6a70e712b6631586f08f9b1e143e64ad78b3e2b5623e854895a70d2c1914ad18d2e1cea448c89311212b3e0ec82bc959b29543eb4acb85da0aea564c6190de12b1e14683de958b1a4439c4ac385fa0af2560c47f0a911f863c487e0957f0a341084abd86ba019a55dc2ef05792ae63c38838956f13cc55ac863110220da559c29d156320e4557c85b0fbd2ab640e8aab912620ca554ca870fb92a9e2d085168f8722143e14aa58d1e17f23f7c78b0fdd208e3c38822895f105427e84af0bd52a8e420888711412066442881895430bb454e4a9f8d2e1b7254ec35b07bd2a6e3eb8a99913a21a254bc3f70bc52a462608a90952b08ac32f4a938d1e197a548c27101092a3e3a6873894fb125c2a34a61858a182413d81c3035217b40f88869113a1f1a52fc69d14bb1d1c39c4a49818e03145214a318fd221be440886e863328c418c8a08946329f45038a5f14ba08a4115822312822414464871114c227d423f847d08ee005404280670246159c54643199282297452f8223119229f45038a4906aa019c24a834b139e28c418c4a4994fa281c52e8a5f0ca6292453e8a0714ba297c32a82291282241454783870736273c04284bb0e7228c63a28a3114092a3e52e8a5f04462504464849500ce04fc1914a7d94be2974114822b0446250448288c90e161c3450489f508fe11f423b8015010a019c53e81230736052c1914a8d864605bc2a14a7d94be2974114822b12822414464870b0e1a28244fa847f14fa0054545c1230a852a261c283228633297452f86550ca608a45448a070e520c64530873b14112a264a089050e161c3450489f514fa1ce2543c78510c52a1606082ae9507070c1564a73815a29c628084f114d729cc41e4a5f94ba08a41118941120a23245358a5f14121c2c3888a0713ea048408d808514a2019c32b85650986150252fca6b14ba08a41118941120a23245388a070e1a27d4090811b14fa297c033854114ff128c32b4a7194ba29ac18f8a7114fe1cea538ca8314ba29c43288a4994921ca2541ca5d14d60c7c4a089051506297c0b48a4495072504464813f14a2195a540c7230e7129ae482894114e229ac2a489f50e2228243868a0706460e6c52f873914ff1c8432b4a6b94e22974114822314d627d4388870d1412281c53d86570cde280c53f8397070e26a44e786e50dc2264c50282c5146529fe538832294f71cdc1914a6b92822414464854714fa28243858a0714d6159c0334a7194ba08a44a08905063a29c45048a7b140e1c344fa854914fb169c2d2808494f729c45048a5d06320d2c1a889cf132629dc50186e1140a187416e86ec94f31e043ec829a94ef1d1c53ac6910e7529ce3c5883094af00040d58a5694e3297418e8223128223243858711140e27d41aa806714d715942a34a658aca019a52eca5d064e24144a08a65141229ac52f865f0cb229744648a69140e1c344fa847d010a29b61cc832894d729945048a5d07360ca2534c35514a1299652e894111921c2c5038a65064e29863858a0706aa2982532c65d14a20d541934a5d928224144648a65027a29740908a6314be28243858a61140e294432e4a638cb2197c127849700cd2976532813d128223244fa8a630e1a2972532c941119229a4091811713ea0c843868a65140e294432c4a69928224144648a6b0242046c1908a650cb2197c528847d140e02143858a6894d729ac50289f50e221c345048a07064229941cb83870cb226a44e7866f05a228cc5014a6b919224144a0832102ce299432c865f092e29ac00a8a6d023611f40338085049a29be13681a094db27d438686e1140d29ae4a0890508fe11ec4fa80850e2229a61cc8a0894cb059c4a08905119209c404286a7097a282432e870b0e22281c4fa811b14a1298e4fa870d140e1c44504865d1282232418d813d06960d4c1a889cf00ce264c2398a6302d2196434886a1140628045328a0514cf1d1439e4a6585ba28d2531c9f50e2228244a08905010a1aa432c4a61928223243858711140e27d41a9847700cd297e35486a701091e7e3cf879580aa1dee3bd879494bb294450347758eea000252dc47f0cb929660008a5780aa1dd4444879294ab22743f14a538f16103c43485ea94a319dc33a8066949f11f4526c5a50a81292e1a2832294931b944c986e1140a1d2c37782dd139d291e23c83ec948b1c8c39e4a438392072c520c00100e21de4445879e947f1e7c0384a3d8f06225251dc3e90cad28e637586ef0c220b444e94a3781aa144a51ac6110dd928ce30e86ec94631bbc16e86e5132528be16886ee945b18443754a2b932a18444cb4a2985ba2682513c9a1144b0b9c4b94a239442268416e898694430b2c168898a943f287c50686091425287e305861d1415) (ReplayFast.packedGroup 6 0x25345b9893097fb1d1c34b873897f7103c5fcc4fd0bd62fde437884297eb025c04a86610d1e1b625dcc0970122181c3088bb908cd2dce04a80910dd61bbc30386110c560b0c168894516e624825f9c88110fd2fc63ad85d697df103c557c4cf087520e641c8aaf05352a7602b805b153a2534370857297d703041678b9d06e62dee41982ae96c70abc52482ac8f431e840384aa18d221cfa54eca9d12aa1c4449e4a9f85d20b5c171893112522a844924a9d97d6015c02d86ef153a15ca41ec83d12612a762e482c316f6249454e892916c624c4174891d0a4e24d454f86ea97db1a8439c4beb80ae016c2b74be98e8e2b125f3c6070dd52e1e1758b8712412a7e30386170c52251454f894897cb1d2c5a0485990b621625f1c22b06512f8633185de97bf152432a832897bb1a443b94bdb8ea20254049838d05f20f725ecc92116b225125e9c097012a2f4a5ebc3970e752146593885097ab198434886da97a71a4436e4bd18d5e195a5e7c63912412d8e04a80930e962d8a5e6c6290dd52f2635d867f0e752f060d485e08b8317045e08bc912912f2e0d485e297931d6430386e1178b1bac4a647598cde025c04a8bc50d1e1b7c4a28759178f2c5c4a64bc5812e025436e87250db12f0e31886dc978317043708bbf929a2ef630e86ea97772a644184bb9884625125dbc0970122108c31b851f08cd2ed6056829c9767133c2dc47e7910e1f9a5d8c8a110db221c4364baf83520a645548a96975b0b2c3774bab8cfe195a54ec09501260b0c1688a9d12612e8e06a8106954302540498aa08b83170402d80570aea16442b945c180ee01cc5d185c10b5d2e8e02d8057173615d42ca857297371b843918727129a2d965b286ea9067211442d87ea8f031e04419478b881e0fdc2e1c4fd14d613ba2e0c5c10b862e8c3c5894d175624c23c5c939174625342e185770a961e2c48e8b678dd61bbc30382eb12422e1c58b8944907b025404982c305ae2d9a3c5c09701260244083810106120b0c053892109e220c43c5883d09fa1bc420286070c5e2e6a5d5c09301222c4c48e8b7d020d2e8e02d80570dc225442ba85730b2a2e86385895496532ca42784b2583522c925cfc6e3124929ce41e878b10a216ea3c3c17b0b75170e2bb854b00b6015c2e185750f0e29c6370894c8f0f24e405d8097012602445388501014e20f45d0878b124a20c405684ef166624741f7893102120c241618ba28b8702ec49c85770a96024c0488b9f124a170c4a68a71014e02b448e8b7d0211170e2a585770b862e7c49280bb12721e1c539891c8f0f024c048805711621e1c06682ff016e04223c3c0bb1272024c048807311ba24a4072809f02120b0c187830d124224c45d587eb0f0e21142804bab85620abc0e1836506e625144aa8ba98d421cea5cfcb9f17422e96371894c974302ec49c80970126024403988dd0a0220f43c5883109de0fbc5d080e302120b0c1838ba297430fbc5d08011019a24745d28ba787ee24d25d2c097012201dc46e846908c2181c21a8b6f0de12e8e37889210c0e18bc23489349743024c048807311ba038407282f102112e7e05d8939014e29c25cec0c10a012e6e233893497332e2c14d4b9784f61aea5cac09701261d3c29285d5126a152c5c9c3f709dd2e462ca85d4971f19fc2f54b8d812a024417e8b5697172c9c3eb4b898cfe1ce20b9c1730b792e1e04a809105860b5c5b94b858c161bc25c1c1df0c09201e04a80910c0e189410989208f131e244034b81899e1b025bfc2ed07bd2df616186ee911703043f1c367055d05de3f1889d0f6102ae0bb80ab01d51de644587788f3f1e7c0384239847208cc1db486990d210ea5bdc09501260b741658b6712612de605684f296ef0cb41d94a9f812e02543a38a9e8f271e4c02a4b65812e0254303861d16c92dd61c383da96e708440ec892896e302b42784b6f8c760bac4904b6d8c462dae1fb85de8eef2adc2ef47758eee1dd25b4c40f09f92d9e5b1892896cb1b7c4a44b63871a0f725b0c0ad05352d7e1fb85df16bb2ad427748279112209a5adc3e9092610025acc2f516af07641084abd86be2af25aac69b03ba17f25a9c2f505712d4639c873d07222a425a7c49f08012d3634d86dc9697024c04b89391282146c2eb4b4985be00ec0784b478a22112c28b4b4582be05ac1ed4a658ace29923a0c38f0d3e1d025a1c69d09b21b725a0c38d0e792cfe1848189020d2cf629385d6967710842fd4b398d1e17ea59bc6330bf92cd614683d696670b7437747818f02214c2dd4b31835e2cbe0e7820e904322044104863883e14523c2c1bb0c091c7620286048e3706ec15645e584ae0ed227ac1bb0bf9006e468801f003a006c37188b70dc213d446a829f09e61c7441c85e50f0e219227ac7df0f0e20e43ee878510c6007c00e801b0dc223542f2871b09e92cb63488a8e9657138c34786d495472a8c27e4841910e2102594ca6b09f92c9e44e883c964b09ec0fc47f9953221723d1c7a310ee1fe2591c40f0bd52c8617186ee958f0c0457147a786022b1a3bfc0710efe1e9a434c869113a206a58fc781106613ca57ccaf909ed2c76419889310a51e0e3c1881e96370f9c2174b1982460ca23e8c7890fa11f2e44387ca962f182c37546798cf21b7a33dc6790cf52c561c68aca96270ba43774a3d947a)) (q (ReplayFast.packedGroup 6 0x234c427484991b62122422c8c3108920ae45c882a902722cc4094811919a2042407c8b5101d203645f880c9017231c405489387022b4a042c8b101091fee45887fa80630084018488d804a3132444c25f191501260108048808b008402240478042011a01fc089007d00f6044803c80830224020403f805200fa01ec029007901060148040810b22ac042400d801a0212005c00b010900260048084802b243400a488791fa0052442c8f500292206476801490ef245400a485b920a0052427c9110029212648c8014908b23e400a482b91d20052409c8e1002920464848014901f239400a480d91e20052405c90100291fee46e801480f701ec00a407980f2005201bc037002900d601a8014806300c400a407d80fa0052019c033002901563fd805480e3213c038477d90ee1df2000c88500011e4644287908fa722243e947ad91121eb23d4c8870f511eae44987aa8333224c0cc409d912602723f8c8930fe11e6e44e879a90132274424479990121e623dcc8090f711e9642d87a48f83216c42243e591020f9238bc88d0e2d123e415848e87cb20441f247ab901a0f923d4c80f07c91e9640983e48f37202c1f241998f82066204ec7a901391e663d5809c80e31e9403840558f3601523cbc79700a91df63cc805480031df4000437f8d020dfa5d7c627175d324e3068b5e949300ac5244a43805a290a5b5c61316d5324617186f096a300dc5a840ab85b602aa628c30f18a131161878c44991f0bdc6114bc18c1e2f023a0c7550e8105f6045817c819300ac06441cd805a073220bc02f082d134604784d0807f006401f403d803200f2269c08f09a5010600c8040989b09046264c8b812a322a610c09718412c6e01b8b1a971b18e45c64b4f804e2d3a275c09709d510d601b8434885b00dc2164431806e10c2219c037086510be01b842e87ff009c1ff404980620122272c09709c913a604b84e889cf025c27340b7804602da148c09505210a3e04a828e8317024c0c5419181260642022c0310089011e0188046831b024c0c64a91806e2a4206fc03301bd038601980e081c700cc07141e7806a079a0f1c03503c5039601980e48173008c05c4293812a0a4a0dcc0250371063e049818e83d300d40f441e5806a0792200c02708010ff601383fc8807009c20141b7804a06da0dac025036906ce01281b29863024c6184c4f8046313a5adc02716b5323628d850e991708fc1494c8982f60b6c1d94c87829615d40328362990b010c0834c8389aa1182640c47d0cad31fe0c283de98fb130c25a86dc98f71b5c25b86de98f3188c3754c7788fa150263ac47d0d46195a639c04308cd31c623e84c498df0b245424c6d80860422635c6530a8d1f6e44387da98d304e41ec4c6782d20c8a632c6710ce6019a631c22306411e763ce807098c3165439e4c5f8aee1cf262ec577098e16f262dc25d04b60ab22e6c5cd0dbd316636b849d0db921fe43f888110ad1f560b183dc8ef7224441f47798ef2000213ec27d00aa1dec3ea4c5784520c8262ac32b0641314e0c283d898a3190c2958708989f028409d80b6989b06740db4c4b808603fa624c6a10bf9311e0cf8320988b010c295810698870ac40d181bb0419310621086a30bf530fe3508742987b19fc3a14c3b84ce0ca23d1c1c90bd90dfe341868500e21e8c1bf4c398c86147c3844c3784560c8261ac3ef0bc530ce2d08742985f10146174c3182ba04e40c64c2f898e1182616c6430e1130ae3b584e30db930a61948321027a298a40ac8891029309e0ec82b8984b18845cb456b83be0b02102c5690ad6019a101c205040611a2254c5810b7a12a427e4c238716034415d4c21893a139260fc2cd183b0d9c1564afb806a2bea60dc69f07321cea60cc2830d3e1b7260bc39f0e7930561cf85ab0e79304e0d48c0f1781304648880848f3b22243ce4c0f95520a623fcc5eb0ff2177a606c57917f1302634b894897372e6c6044c0b8e861ce41c38772973725146058955173615cc4a68097012a015c02d86070c3a252434b86dd0ea615d2605cb9b180130262b98bc4980f13bc55a85e2980b0e5c1604c0397ee13f25ffc60907ee10ec55684ee972b1d1439c4a5384f61b022e4c6090bbd15ce2e48573128a170402b805b0dc225442ba8ba1012e024c3a785d70e7214945ca867f0d2224d441889490c3e294a2b9c05700b615cc37085748ae717042b98bff12aa1584600c70b12a120d6443883497ff1d3c5f64bcb8e8a2fb25a5cab50bbd218644388608b9317244a686e116951ed644387b4969725442e4894d0b822ffc2d88b4b153b1d3c5d0481f8c1e2f2a3acc887103d172649c805700b61d6460086eb0aea181c2e08097012a024c04885c90bae146428e8935123a185c3178b13128a24845ac89308b932a744a485c10b921dac288893101aa2c4c48e4c018dde300449485c1012e024c02b805b05ae15d448e851d0bad300649486ef153a252402b805b05a215d43b589308fdb20243f6475992722a744a486eb0c0e1d625ffc05700b615d254eca9d180214845ff4c0198021c8c600891d153e1bba600ca9d00ae016c2ba851917ff2f3449a4b6b8cc62daa5c7cb8f0cad2fc61fb84f697730c241ea4b7381460c8a54ec6eb0c522ee449a45738b82025c049805700b62a742b785730bae1d7c5f887631292) (ReplayFast.packedGroup 6 0x1400187551ba32ef400a4bdf82422f7a6e6c8bb1b9a37226e7c1210a85373600380050006153c6e5cbad109d153e1c88007000a000c3a8873d0aee16742d385ab02da058c4628dcb10261b8437188771056153c5354dcb8046008418680fe9b931aa46c94dc786960c82132c265052133ae1b58cea890b1d2c5a8412f876a04bc1d841378e921ce2098c483090a13ba096c137076604c409684f0826f04dc09984f09b8b14842884dc38af22eca6e0c6ad010936fe0ea8389057d36f611486589b7709a432f4db986e60ab26dbc6ef109d36c601080251b6136d62cd8a5e9b6716740424d7f9afa35fc0c74db1851a084a6d7c69f0d3a02126d6c05d00460084084810501a6063a67dc1a919f60a726d5c05f00420094107821304c20a4a6d4c007000a000c318863f1022207c4074da78e16236a687c0230042343a6d2c5910a86355457a4da3838617c25ccc0ad17322e726d0c1a90c4209ec6af88010761367e084810502be063a6cec66f0cad366e0bd878116e136661fb81a9180d365e31b842c9b2b09c41cd8d938d4e02126c8c3871b1f1d4439e4d8d9766215442084fc9b17198c00a4d8987f20fcc52c4a6b973a29ac5b84d878976151a6c2c023004205fc06880fe9b07059c1d04d818d521cea6bfc1610e7935f60b1818e8cd719ac19e871e9af7140c6bccbf70be135de31e84689aeb104c20a8a409ae715345b84d71815a20e42794d6f87ce10d26b6c4e30bb135ae1578a7994f21f926b4c32304860ca21bfc609178222ac0e1885d06762a6452a85ed05620ab40ab837e9acf0cc44634d658352357a6b1cc251ac3217c43d4d5f90c217826aec3970641356e3878319137935664a0800b0012216a6abc5430a92052c24a806694af069452b415b805e1e540ad4d5582ca037a0adc4ab02b628fa6a9c2af04b20ac26a8c1d905fa083a6a7c00b001a00ca6a6c1890211352e14586da9a9319bc394409b8f76026a5b0c2db16c10ff622383e707f9351e5de897e9a8b1ad40f84d43805200b40d481f49a83023c04686be84b706a412d45c19a82024c04b85c10bb1350604980970bad34fe017802b0a0534f63ce878d007d34ee2b085910ba534e602a882e8aa315442774d3785c20b644ea4d35865a3342074c841106a140407484f09a671bac4cc4d318cca1b02697c2e502f60ed2696c6ef133134ae33386ba9a531e443cb4d239a4610ea245c4cd09161ae2693c179026a16ea692c8910fc928f651e829a994b023c6524d23964e206a67bc2db19ed348631b8b009a3f1f74437889c9a3b195c3928540998f0cb46634d1b9a3615023dfc4cd0b7105f6658898282a316ec2dc815102fa13343df4d1b82d2151a68cc5bd090a16ea68bc1db0571345666e8a3e997f0c5448c8cbe82a71244272410f924a0024006800b1055026e0a9809b021d344e30785e28463002c40742178016213a0cbc1970462085a688c28b0dbd343e06a81049a1b026c2804d0b8a463352684c0a909e1341e29586370e1133d631e8708997f33d465f4d058c662c02681c4230c0934062c1850099eb33d467fc713143933f666e8b7099f71f7c3db8ab90fba2084056803b07ee2e4c5a485b7088533e60cf822c99eb1c4c67a87131962261267bc32d191133d63708a1a99e727641b389b299e320e4278425b811202340fc425784ae096c0f84cef8f3a28fc3c98cdd07f213da1f8c3f109dd179e1fb85e6991302b46448af7053533b6110865899d70cb40ba83b286670ccc674c0af0535339e0b183da99cb0034004803499c700ec2214ce18cca133435c4cdf8352179a65fc97113361b8465f4cdd8ab6155c3ca4acd959a239266dc6e113f52ace0568ab316e1334e2ab8cd299b30b9c37648758c4a1bb2336c66d00aa21d266bc943120e1e7a66ac0d50a2106fe0e081bf1481334e26585b899a309ec1d84ccf81aa0aea666c1a70531332e58e84ee99930b341564cc784f60b641d84cc586f20aba661c4c108593306047808b0b7924f649e800d0012002c4054cbf99722662463c27b118d1efe3be87be997b1b844fe4cbb8aae0fe42774cb98c4a1baa65bc6ef196b32d417382dd12e132d64bb82e1131532ce65982d505c2261a659c971059625ca658c2e10ddd239619688e493771c4c38889ba995f32bc65889f50b1627a2658c57d0b06279a657ca0913e615e44ff4cad843a196a655c5a90b560032654c4b5097e119a653c22b1851329626684c90f3d27ae58b89ea88ab115422c86d89947328c4b982eb12b5328e16b82d512ad32863128984993f09ac13781a0993b07743024c9b98ca195a64cc0830976197c46e822c992f12fc25d83ec992b00dc0198512991712fc21a4c4d82d20492609c4c30d5e2c3e03f85ae95d701f403c85ae95a71b1c366865692331c3c48ac70b138d24460b680e0921b1404484c833056124160b680e480930244024490192c603044d348fd81b60aea47cc70d0e1e26ea47ac291049208fe11f86588a9f202c2a7885a91e3018c09248ed806e00d430248e98cae237433e41b3833a06ca472c2d903520a62470c47f07d9237632b82450cbd235e0bd82e5076d06ce12081b2918f0d9c16681c3055a22c657583b09157183c609489d8c122c3a00ac8cf0029221e4628886910b230444248819176220243bc8d710ed216e464885a909f))) (q (q (ReplayFast.packedGroup 6 0x21da382c6b7076d0ef61de8704880f166c6d943bd880e22e41de88c111760b446ed4705880e22e43778dda8bcb154c2784407877a230445d870511b60dcc20385e50fee229c3c48db68fef101c6b888b30042008c45d87f7118a0ef446082c50e0a236c1b985e5055e02ec080817106e237bc6ca88c90b0622bc4548007000a005c001872f18b636dc40088050fb6210442c8b3311a612a42dd830f147e203c6668cdc8bcb101c6bf87f7118a3654464870511b6160c1de88c111760dcc6b888b300ba008c01087eb0fce1f0440085010176364c08044078fee23146ca88c90e0a236c2c183bd118222ec1b98d7111660b1445788a90046008400b8d7d1666234c29588c3080e1f943f587e715561f643e088591002228409685010816334c119872f0176031c3ca80ff147e05c42f24407917636546b888b3077a23046be870511b635fc1b982c500ba008c01082af017603fc0b8818f02ba101c453878916ed101e1de8d9500ba35f40118d711166008445d87f7118a2304162870511b60dcc15780bb01fe063c0ae8171018a0ab41b888c91666234c29588c31afe160c45788a9000e001400b80030e261cbc4068c5b06462ddc19588010fb6210414c840b09fa06542034d9382e2364c0c74d7f9b9605846b888b30042008c0b58d7e9b970ef46ca87f71ae222cc02e80230042000c0c780e51aff040407f8d7d8dfe37c2382c7f71b2a35c44598295077a008c0108007000a000c6be880d1be235fc382839b01ca37d251ac27b120b133c35f4705877a0a546ca8003000e00146be880d1be235fc6b888b3004600846fa87050006001c0028d7d101a1fdc1de88c111760b1414a890502ca1cf451a87428e0b37cc3f587c1077a0a546ca8003000e00146be880d1be235fc3fb88c51ae222cc011802101ca040407f852b0e0a230c39d873d1b8215dc6e54df3877a0a546ca8003000e00146be880d1be235fc6b888b3004600846f98df582021bfc07f4df39be2000c3fb88c5052a0ef402f805d01ca24140b58df51bf21cf26bfc05f00ba063c0b0815d1c0a35fa6dbc8bb1b2a35c445983bd11820b1402e802300420abc05d8db70201333619b8ccc84670cdc14c82330761180e0eb86028f3302a43cc4db782e2063c0b08d9382ba2dda6bec3bd11822ccc4698007000a000c370870f10ed1fde6b888b3077a230445d82c5000e00140018d93077a35c44598d950fee034c02e8023004235f251ac05f00ba001c002800306460d8c34886a10e8a005451a881096ef0ef446088bb058a001c002800307662ddc1958df29afb04046be85108fef0ef446088bb058a001c00280031b6e1fdc46d8e07800e00140018dfb8dc237ea668c6350bf91fde6688003000e00142d0880b0fee234c370870d10ed38161918df98e8a0d8a51aca35109d37b628684609b5b34a401e4cd19bf233426c9c5231b6d33461de8d9500ba063c6b888b31176230414a805f000e0014001887706c6364c66885231bd933461de88c11b2a35c445988bb058a008c0108007000a000c6d68101017636dc1de88c1067635c445988bb058a001c0028003061e203c15787e7165a200466880149b831aac6e04d93877a230445d8007000a000c1b28367101a0c846c987429c071b846db4e0184ce19626ffc2290cbd37f613883a29b2b37c43708d9494db08a45364d959be237f446d874f000e001400188770e1e1c34406880b0b2a1ce46ca873c9bfb001c00280031bf237ee38588769bf31b846f84371858a0dc406382ae99d30ce46744df78b361d4c39c440b8b1a102c27e4b77858a0d9c5bb4d9384d6364a6fac8bb09f20ef446082c5000e001400180bb01ca0594157816b06ce37ce191880c9be3001c00280030fee213a6f7c0230042000c082810902be03926b8c003000a001c1de88c11ae22c4c4274ded945e213a6f5c229065135c645d83bd11820b140038005000635c46f4c8c91bcf1b8443b8da5867602b42ac8cf0907302b441c8b709ae322ec6d288c501820ef446082c5000e001400186e110ee0cec0568d7117320a6c2bb87d70fbe295455c87b7055e2dc407583730a9605c446d874f0ba536960738007000a000c28d8de70a961b8443b85531b4a202a6f3c3bd1182000c00280070dc221dc19d88bb058a02b414d87df0fb62ae444a8007000a000c5f888451ba6233c28cc63d0a31374e331871e877b001c00280031ba6234c1de8ddc99f702b467d4de581da05dc15843bd877a369a6a6c5291a9933d63b38cf49bc706a43138a969b6318fc6d84dd39ba6008c0038005000600943fb88b9068a0a9c16183011bc321d44074ddf83c617f228cc0270042138c28c84688fef2eb445d434386861df43fb4b358ec22cd2203c4071481377637088769a9b0c346a64d71800e001400185290a4a204c46183f71ae1376e37188d29bb331e44614dd7818202b46b54d4d804600846a64dd3877a236c2a7c713117d0ef62a783bd1ba60e1c1c78391010a001464c4dd380060014003854f0e761d443aa8dd19ba2213a1dec54f077a22ea6e6c3c10ba5372e5b488109b930c8432c832b0cc21c7a1dec0050006001c1de882b0e721d446e543bd804600943a18739077a0f0c153454f917637246e688b9000e0014001854f109e0e446e9873d0b4e05a44058a4b1bab1c5445f4dd3800e) (ReplayFast.packedGroup 6 0x17c6d787428ebb22fc0ff860f0a9e230447286f311a6001c00180050eba2ebc422851f00461f7443787f70e26236a3fbc3bd0b42143c2888405056a30f42f5475d865a1d7445c405d800e0014001880b00ba37523aec007000a000c19887f68bcb0cb4455405d8006001c002880f03fe0ef402e839711b621d46fd405d800601742f4805f024e001c002880b101e183c01181ff077a2bb4415875d0fbe2ae437988d305fe204c05685e51bb92bb60018007000a008c1de880585e609923aec007000a000c407802303fe0ef414a81a90eba0bfc40980ad15da0a823aec54f0bd200144028c3b03c9153e01183bd000e001400182f904cb2c5c427405f877a001403f80dd16ed009606e82c08047008c1de8007000a000c012805f11b60e342a78d7b000a0ef41c682b90ea2099431b81e504de1cea132c751077a0e3415d800304ca1c2428f8e0a8a9f0ef4011805f11b60e3415d8025000637e4469864319a6314461c8e0a80bf1c2c0ff8007000a000c7018876804b07fc003800500060094303805f0de6213a27bc22d0cb1017e01288c30046017c46480050006001c371882b0c0e0fdc27b880f1bc6219455c875d09dd13de46480050006001c6a88db1102200542678e0507ee001400180070dc620ac4328ab9104610ec20788870a9e204c05684f70ebb15646ee405f800a000c00386e31056230c6a6881307ee02b455b800700060014371882b07ee36a400a8de3116a35447028810804b230c01181ff000e00140018dd911a61b8c4158025101e189c02f83f7179223246a68813015a13cc555875c9793008c1fb8003000a001c37088770dc620ac012880f0352189c2ac8c068ebb1f2440e8837150e35fa02fc003000a001c01186e110ee00941de805f0eba2334387880d07022c2c15c81e105222f243a88da697930174001870907ba057c6be475d800e001400183bd0bd21d7437088770e1e1c2c40688db07021cec6b882b8804b0ef40108007000a000c0128d511b62084c408801504e618343ae86e110ee198c3858b6b11b6217c1c6887b179135fe0d48cdf1a261984466868f167217f420281bb087607c426382730db135ee6c7884e810b0ef41ca839301092f5e1de8007000a000c05d80d51afe204a203c17b01d5008e0038003000a343c00380050006377401188c91b4e1d3c203870f117d101e1de83970e760ae439e826f080d008e0028003000e1b8c41583bd1182008c01085b11c0e236c6f388b31b3e14ac6bd88c301fe0fdc06886e110ee0cec2ac84ef106a22546e9870f119e20343a68daf17ad379e0028003000e1b8c41588c103fe379a705c9110e7938261de8365072e33dc45f4d9f80ba008c0108d9e9a1f343c4274e018e8e1cf26c7c1ff077a1bcc58b8625119a309c45a4d858af214026bdc3bd00ba03dc0c781610575343e0ff86ee8ebb001c00280030eba1d446d388768a9f343c1de41ff85860ef400380050006380446986e31056361443581ff11b6153c40982df05b622d44428d511b62204400a8b0d03760ae438983811019153e0ff88db1b0a21ac41f8e0111a60ef46bd854f1b1d343e2918d0e8a9f0e042a74d8f800a000c00382c30dc620ac1de805d0046008446082d9116a38547044d7b800a000c00382c30dc620ac1de82bb057202ec06a81bb118a34044648d4d11820b6445a8d5110223834586863f119d07fe6c2883f000a000c00382c31c02234c371882b03fe230416c82db116a22cc6a888111c16363c6bd86431089382e1de805d004600841cf8e09056e03fc70981049c13017c01080250416083c31f8db69af718341de82bb057202ec06a81bb118a103c6bd41ff9b0a20fc1618e0111a60ef41c68751057602ec0ff80d51c1623120ffc3bd05860e3415c82bb0ea2001400180070dc620ac02e881305be22d40ea8d8f03fe0f740af80e1031a02142d48c8d09821cfa6c2c0050006001c1618e0111a61b8c41583bd1c22236c7048885071a1d4415d8d8510260b7c45a8e1902da1cf26c2c3bd0586001400380031c1222141c682b90ea2361470c873b1b8300146e08d7084cb0ef46c2838d05761d4402f870901ee1cec1ee8daf04c938661de82c3000a001c0018e09110a0e3415c875103aa1cf439d84c30109382655580050006001c16186e310560b6416d88b511663824669870918a21b8429488c310ee23241fb8e178ab213ba70ac2b701fe04140b08e138a52063a6fdcdfb11a538467008e0711a5383e23e86930cad38360138021000e00140018d010a062324202840f108a14942324d8f85860ef415d80bb1b1e23147058cd38e9a334a6c7c3bd05860ae40ea82bb000a000c00386e31056035406e8813010a0b6c2d48d8f1109382e62f85009c13001c00180051aa2204442f863f0c8600544618e0596d637726a8c3bd0042009431c8d509c030b0c6fcc3bd0042009458b88cd197222d40ec8be7041d37d62a08df38986195a6e4c6a904ce37226f8c0851bdf1a9c2d287429bb710146e5c6a10c0936de13182929b6707941378e008d8f1d0c363873c8a3b035428e8af49b570e5c3a14d9587621e2441d4d9384da07926bfc17b015a03aa6bec0f701c2146c0c64d7184de0792669c7511b552dde0f282c0900b0ef415c82c101aa0c4a12cc259100922ee0ca8298900b09541d847f78dca)) (q (ReplayFast.packedGroup 6 0x2e8202bc0930122015c0848107013e02da2e0c275119915ce2e0874f129a1d5c4988753129215cc37586070c2218ac4a28921145e317c49445c18ae617042948527129a24d43628bcd12911b162b985c10a5225345f38bd28b1f025c04a8697178515ce5ec89550b1e24742b9894d162620f4377457397b225542c7875b12a201d403980770ae61b14386893c9aaf0b3c056833b14f2355a5ecc75b18012a763e581f88b1f1d6c4a8858f153a25322c7c91d0dde0ba416b893112521dac4a48bd90dd502fe05f858f0a01353e17a8c2697b3025404886070c2218ac5ec4a9f8cc2195a3adca9f0eb625343af8d4e9aaf0dcc5424b6588fe150254fc5c116ca1b844a68d57153e24742938935179a19bc4a44d578dc225345b2866f1aa328cc4a44b6596ca29c26a7cbbd129135360d4810e8e0b1c142de4d39846e0ec2100c2c104020aea687c123064d33f6331894899cb34e42694cd38246151a653c4cf07ee1ae46b085de993715646494bd5812e02545ea4b75812a024c5ba4c95858e22aa632c85f107d317e04a809103b20bec108468786f61a1c3974c5d8212041c04f80e4987b119c6b7846898770a3436b4c2986be1fda43cc2bd1b260aea1a7c22b0cb90d361a6834f00cd1dfe3bf887894df193c1268a6f116530961cc8bd78d521d0a5e4c34902360532297c52f008a118a5c8c4a30296019a5bbc6351693075c2fe4afd883a1802576c5ab15d70e4439e4abd8e962ade356838f0e7529a6494800b001200344404a658ec20a3436f4a6393ae271460e89b08f0b19fc3c24a579b0e150a528c0af11a62c7427848ed923a002c00680091025236e16282ac877b13342ab83bc91a705e42ad85ba919f25c44ca8987132e262c4638988919b09e43cf40038006355a464c0031a9d23160018ce49187000c653407b800601ea460c00315d522fe0018c9a80f3000c03c4033800600ca03ec00300f900d600180349173000c64a4037800600da45ac00311d9081600182049167000c61448af8006319233dc0030cf522a60018abc9017000c53240678006019a402c00314c51fde0018a508ebb000c5344707815a05ec02f80f119fa1e3c02046c5812e024c5c8454f829604fc192437f858e0dfa28ec2430cb9146633185e089f7090411644f582820f6a255c58f06ee1cba1dec5830b710ece19d871e86270fe41f98a5684af140c25585008383070412b85ec85e706a414e41ff85ea0e046134023834a0a72010c2f5057d005e0568020800f18fc38440058d4a36f2001c003000e00141de8023002e22cc17d880f05fe213c0ff8874856b1d1c39d401783fe001c002800300460ef400b88b905e6213c1778de08543059407042658d8a1752042c6211ac9009e31a8b08802f008c0ff83bd000e00140018017110a0be417a8de1109d005e1d380ad052a039c01181ff000e0014001808503d606a4189801710761f84150833b1bb9005e056801709e500861fb8ab71bc5005e04283a700460a5407381eb06261bfc05681ff010a06a400b88cd074e008c14a80e703d60c4c0038003000a0fdc4228637076621ec3e48027004211a42638265119e138c6f442658352005c46681ff04f6188435f81f10cfe13d2042c8b5000e001400183bd00460bf4687401780460ef400380050006005c17e826480bf0cdc0d582a080bb10bc28b4017800e0014001826500ba231402f88c9000e0014001880f0a9e230401181ff077a0bcc17f882b102602b40bd87f70f6620fc4298b49108a005c04285590b0621dc46d8e090e8a317a042c023004e008427e85bd080a131c230870708c5005e02e88c5000e000c00283bd00460bfc40982f3105602b40ff805f1192153c460817b101e1fdc3d980eb017a02fc307886b107e12bc0d488af1152005c6cd8c0709f60fcc0df85f080bf001c0028003101e183c2a788c1004607fc1de86f311a60bcc17f882b102602b40d4860f004e0084003800500061b8437f887706760a843ee8a8717822a5c3318845119e138c6bb405d800e00140018023077a07fc2a7805d00be236c04288c90b221474402800700060014409880f10560c4c28d85110a1e02b405d84050fee1ecc43580ed113a00ec46785191089021602f88db077a001c0028003101e153c460802303fe009c01080850d02233c576882b162e234c17f881302f602b43fb87b310a62f5c5a488450a3e144462e8d76810b008c1de8007000a000c402875d00ba0ad42cf80850a9e001c0028003004607fc1de880b05fe099215ac75d077a001c0028003101e183c01181ff117e021415a8517083e230c37988d305e60bfc4158cfb102522fe1de8007000a000c2a785e9004607fc45f808303ca0b0406a8afc917f17a41de8007000a000c2a7802303fe22fc57ec805101522fe1de800701aa335428b8521085d202e0028003000e20ac1de880f0c1e230440980ad0fee1ecc4358bd715fa17b23fbc1a907671f6414e405f80ba1d741de8007000a000c407860f0a9e23042f481ff072e168402f873d0e8619fc6d78dc1002a0b0406a88130fee232440583b3065635741358df0901707fc00380050006200c5f986f3184a234c331874510ed1fde003800500061d3c132475d80ba0ef400380050006203c011875d100a22e21d9c007000a000c407817b11ae0ecc13d8365119e) (ReplayFast.packedGroup 6 0x1d3c39c493180ae0e7c1ce837f0016003400488b911921bfc15e492d8b521cf43a186f70982143a494c043042524960218210924309bc12e48cb9196144406e80d3130e26a44d08d7112b5232e4d2898f13d2272c15d80d11ae2258212ec05704b922b616f88ca8ae30a54456456d8ada018c2b841519982054248ec61f194d233616c8da09197189c67d4313803a0c4a462c02f1ae922b63958cbe837f00b40df489785922e62442c8cb19ad179616c85e4907b0b646664811898632623fdc69b16ed1d6e17a8dbe8de7099c67c44fb897223320cec19d09f51bc60518d548d8b119425984688d1b015c0058009001a2042326c0570016002400688848b1f2cec2b942a181460a822b9c0570012003400588b48a3326c437089ae87eb26040ec8a0c86ff015c57d425d8016231204aca1d1a0227c2049c7b91075021619d8077858a0a6203ac397057101ce06a82f10579016e3428d1480b30dcc46d405780b61b8c3ad895500b602543a28951012625042ac874d129214643a8893104ba016448e807500e601dc087805707660c3c44a8085124102563ad895500b60fd42b9894506fe025431e893512a209740498c9b12810fd61bf89511292016c28c807700ea01cc1fa810f04ba016448e80931282015c2ac830d061e24c449083b3035218846af88948a33097402d8059123a024c4a0852b126a156430f8b5e87eb1b8c02d437f8dc2016a12ec05b06fe0974362437f80b61d6c4aa87450e9a33f44a8405b80b62f12175c22b0cb1016e02d894d00b224743ad89550c0e182c30e8625128a25244908c5f0eaa24a4517893080b725345e286070c3a016a172caab09dd07b60e882b8810f003c05b405b812a252202cc087065607b402d89510eb6255402c8945162e2534387892d16ea24c419d8b9e810f07b402d895104ba024c4a08087150e225c2ac871e84bb1d6c4aa866317aa25220fbc66306fd07b602c875b12aa07b43a38745143e2f120f6c059128a1d6c4aa8093128201d4039807712a22c5c4a6875112621b8c6b8810e82b714fc19140978d221d54048c3870e75021e04389490eb62554048874d17aa0254303863d174e177a04ac75b17a62552048c059178e2512043c05b12a201644a286090a32068c331809312820254048807500e601dc64d8935012e2efc37186ff010e043c1098bc11241025e049894100b6254402c89450c12198c64d89350bbe0fbc28c8097012211a40438a2d1299021e03a807300ee190c3718d4d1241016e5b38a7080b3056c4a68059126a016c31d892105d6021a02dc15b00b224d43ad895501ce1a8402d415b973e016449a81ed0eb62554350815b129a2edc31b89390bf607dc4908b8d1252249406082b110662e820fbc75b12aa1a8402c893502b6253431b85fb080a2edc49c82df035202b40498941053a2acc3eb8559164e254427e85771729056e3ad89550d42016449a80e70dd20b8c02d80878c66354202dc093012e024402d85fb16021074298840108d101660f685e917361d6c4aa805900b610dc2c7868d129219344a686f31262021c49086390de219f403a805900ee016c35086590cae17f42fd83eb03a633e421687fb0902048c5734087812625040bd84cf010e22b4172803b04f635ec0fb87cf0f9a1f2c3db8823100621f40788ce30882235c69786c10d7e04cc1fa823d04ba056a379c64d129a1bcc3ad89550ea22ea2379c75b12aa0e1c49686f10e1e2542378ca710c9b163c37886e9086e1a34379864d0eb625543bf8929124a1bba3bfc38d1a9d1bce2c78b870de51a362c7875b12aa15cc4a6868d0eaa1bc649882e90de51a363ad89550ae6253434b858f012e025436e863512420bac378458f8eb62554311861f129a25242b9c74d0b1d07b63ad8955037615cc49a81ed0c0e187c60485fc83db20f4494892503762cdc2fe81ed0c621bc44a641ed929220f4494892503da2e922f3c77f0d1907b64a48a3310fa024c4a08573126a133c0dd8b370c0a10142fe8639124200ec220881d10be07b45fa86c483db06ec2fe86391242024c4a08935099e1b040f685e69467024c4a08573126a133c0dd8b370c0a10142fe883d125224943ac8441146600ec5e7894c966f1d6c3508954907b1d6c4aa86a10ae624d441e894d171a248401d86270eb625545ed8931012625040dd86050bfa10143188949099e35ec22085770eb22e5443e89510cc6294a41ec75b12aa1bbc16182eb05d22484498838d184d15ce0dd8b37129a15cc41e4ba5946625325d0c4050846140c49c492585920b5c5d28924966f1d6c59b8954907b1d6c4aa883d129a2cde31b8c48907b1d6c4aa8d51100f1a5c59b475b80ee01d40398c01021e1d6c4a68b21123a1bac600875b129a20f449880590c0e189449083091742201a600c6e518012bce1588af303e92ec65d8872e9af7189c01d82e502f609ec26785bd10aa215c3e5875917e607e467185dd170120f641e8d7b0c0e1d6c4a686250c161874490894512921a3c5844ba1974206da6bdc75b178935c616d8da497eb198c4a4863117e935be173887497b3199c3c94bc3859a183c0e185ed10e61fb46dc4ba1812a0244109819b04212dbe1098211033606da466c3eb085d20f6494875b145e25323adc70b0d8b1b844a8462b99ba1e3a2b9cb6f170d024e3ad89510ae6)))) (q (q (q (ReplayFast.packedGroup 6 0x20c441b8aab164e2a1c4298d850b7616e405d8171098e311422f898307de207a179cd9b12da29444a7891309de34241f7831308ca117c01c8043098e260c2dc827b05b22a7442a40998a9a18244a78913080a02644d882f313e215e45288bf909fa20fc420885f155621542778d090b720c4c35985e085e715342888cd501760bca04cc4050a9a182448988d5058a02643a183650e0a1cc42bc857f13e2144405d8715055e27143f287e90fce0e643ec886f1002253467485eb046627a43428ca517fe278a398c70506ca0b142a6894f1226235439889f10a2202ec38a82af138a1fac1cc8859129a2ecc4f489e28e6315343048bf909fa1a0c41f884715561fb427783f316c51c161cd8954813310142a6867f09821aa42f5894d10d621c455587c116e225b404c857913e2034c28840998132144427e89f0813302ec069850713e1008e370874d0ea21bdc37c86f50e6a1cc401185a90b4216ac4a6809913f90bce4b68b710126101a04cc71512c22712011c5770dc2285430489d7140e1b8c4cd89f115ce278c3cc80bb02da140441f8843108e210442f8aab0fb21f343dc878910aa234c203896d05e6008c04c8171031e050c2dd8139064613b44e285df065a1c12179c2c505b226c44c182b900860754654894c8133008c0538c6d0212260c01c8b24804705b44a7891311aa13c4279802300be15342ab83f313fa0bcc3c985a513061dd44a6809901ca29860ea82b8880f02b416d84068323063c0c88141008604123ccc6e10dc6266c50389d7142a15dc37482bb0a322b9c4f182ab0f3225344b089c5065a0d9c67b88c712da260c6228043031e0504082496180ae08a4459479980ae15dc4eb899b02c6169c0b489fd0f321c544b689c5020622cc19182231293051c1b142ab897e12d425d845f11d2128432b40eb8dc2254450782ab01d629d2412c2fd0652067c0f240eb8dc2281c371899b0dd2252428c896116be03ac4eb8387071e2092075cb5f06ca0e9c19689c50732253434e87390aee16a42d284bb13e227f4075854d12da1e2c4f188dd0c7a31441478c7c92c31ba43708a0712921464371899b165a1a440b78a61129a306c1c7896113ad29862bb86e30dc2266c57d85a5097627c44fe86570a9a19843c58a8492c32714596816f0aee1a441d382c50742020c13486590cc222ac4c1863f1832308453c896113e12526370839f073a0e5c412c94d138a1a7439c85a510d10aae3708951140e1b8c4cd8a0f142a0aac4d88a7114c220941c68397167520963708a0f12a2281c50a82ab136229c4530832b125a2094371899b0e761cf433f86a7129225340f2816d188e0aec4e282f9166d29c617e8a710e761cf415c82bb0d4e05b44904a71925a1b8441289f10dc6266c1b2839f071a0e5c4a689d7138a1a9c39c8cf70aee25b45738a7094c31b845078951140e285415589b10dc6266c4c18a6106ca0e341cb89d7138a0b645b3c8e515ee34d2530c6e10dc6266c4c181a9141e25445038a15055626c449688250c121cec39e867f0d4e25244a681bb02da17b415d886b05861f6414c492d873a3602412cafb12621cec354892c85571b8430486e313360aac4f88a61104a260c0e182c7035222ac14c87dd0f9a21bc0f886b50bd9298657d86e30dc2266c530892d129a2d7e1c8839b1677275c19689c494c31aa4530873b138a0e3c59bc32d13ad209637086e313360aac4f88afb166e1aa4530873b138a0e3c41289d6966f1b8c370899b125a25341c8839b13ae20944e24afb8b522b6a496c6e10e7a24b42d5894c94c30e646c04825858a0d9c67b896d0a4631444f183f7099e2094202850f12c31684434c71513f92096304843b103a206c412885f15321e242ef85eb0d6a0ec2155c60905561cf439c83650cfe09c4353894d07220e6c4eb89c501d60cb44b688c7130631444f1840f07ee133c43485ea855718242bb8ae713c62bec20a8413166e1f743f4884312c22e742808365055625b439d8c510cfe1aa43538983129a06a453081630532275c195830d07b12cde2bb8ae713c618244a788d5150e1f344378b37173a14044b68a4918a217b44c182c7035235145e04b37929e235441f884715561fb44b083650e7619fc35486a70bda25340a785a7148627f42a68d0892c3253c48988d516c631bc163896095f72fe427e867f1086211c39d886f0fda0d946d18c6f12c325844c14ae78c12103c1fb84cf1a462da2542c9e314f3225c4b68c51192a260a4f4c5a902ef107c28740eb858a0304056817b150a05dc075496198a225b24a8c6e1141e1d3c4a889610e7209c44f486a7129929c662889e293d31d3c4b087390cfe0d94370859913e21b8c4cd86e907220e7c0b581610736275c28c89c5058a0cb44f48dd712d928ce53c8a8493d314a42e985d70a9627a44f1840f0c1a0fdc2f58bbb09dd27a62718c45142a29844c149618dc2166c0b78595129a27f41cc89558e2a27124a8c6e10e9e1cec39e859b0b3a1aa44a6c0570016003400488768f330b144a78913018202b444b8715173a0cac19c89c5107e211c1918aab0fb2042c2798bb50f320c4a4a4c0570aee1b844f88a0f05720b0417e86ff0dfa0bfc4c180451222183c5fd801113c6251621a894188ca119c24c84008b331d3c57780570a36166428887390a1e24e60b58a90926b) (ReplayFast.packedGroup 6 0x1d345d085770106169463e8955051e225444c8c5110b2256407485ba877f015c31e816f0e9a2e3c3718387071e043c25f84b518fa20441df828d00261c24200852b0a5d22de0b786e30cae196425d8269021d19ae37180eb0e9a1cec335899502de2e842bb878b131e16a408782690cb21984649466b8c622e7a075c6e3171e264c5d08577132e03ac4c6865187ee332c5d940eb8dc61b844cd80eb02de19442d28a9e8ca31b8c370899b021e0e6439942ab8dc61b84155899a81d71b8c370899b171e1cec3a886f50dee262c32880eb0557168454f40eb8dc6265c4ca86090dc20aac4c98ba10aee266c45b88e7131e03ac32b88e9093a128422f840517f213f4342883f1082224442a866b0b7216ec46981751949194637086e30e761bd437b82ab0ea22e842bb899b1a4217f42fd898f080a13f441f88910e1e19444c485a71b92043a5dbc51f09f52eae0e9820e974f036408f80a4974b07842fe4ba18dc61b844cd8559171e264a5cfc16f0bfa17ec25f837e9737015c23f84770236048c0338a6f00f52e663898988971f1b8c370899b171e26742ca8a9e971f1b8c370870b13352e36385899c970f1a3c4cb4b7788fe10b25bac0570c7a138c2928cf50b9e0c34185804516bf35dc23383e7169d2cee1fb840f0c1a1fe259bc63d166d2c961c88b24966f149422f4b258d4e043a58dc3970e652a7e386899092f315e42dc47e3858a1f8a4b9c9c112ea26fc495899f11de07da498c2c505b225ca467c98b13120cc446746b382d60e82077c5490a8204fc09240eb96b61c1422f83eb0869026637086e30a1e14440df86f501320bcc3cc80eb097213ec1f5846901de1d0c0b5837f1262153c13482630d66033c02188b9034206e412689788d67015c28783eb097214440df86f90dea1b8437186b3008a1bc4007820d0a8606dc24a8a9d80c215d2399c70f131103be02b86e10a1e14440df809905e61bd43cc80eb09f611a401c84b90df21d4405d840509f2008c371867f0e662a7403f80dd01a60594022854308ee19542a585750652018414980ef12a31c3c465c663138103be07788950e1e26241d989b481df1ed443689511196262c4c3895902f60b3c07748cb91962a7c557c70f13692a7e3f387db06760b146218076953b1aa42a74a59814604920dfc0570e7a24e439c40998046207c28784050dc21b8c3a88651112a296404c8a9f098206fa52cc5110a1e12e41f5848100c6019424b836312f21ccc32a832111f125e63a1865902d609a42a7465192aa198c224c70d13f106fe28881bf0a9e034c33084488133008c075881f0a221be437a8751080a1b8c4aa889510c21d644368099037e19442a784c113d2197c446888914b225e45008a0b13ba2a1630f83f7155d25e65e0897914e3183430489de92f3177c2f881bb041a0fdc4bc4a59932e26545b5898c8ca314440b581650e86194419488f88a9f015c00488c8837f1aa46dd8742813306fc37180230ea203ac40f8955112a1bd42028099083e106c27484010a9e11a24aac70d13220ecc4e6454f8dc6008c3a8881f01321f6c436844919aa010c2a7899513a226ac4be833b035201da2a7cbab12a9112643680230ea21b8c5388a790c122e3a0dfc02301d61b842b685110ea21b8c031806506c606fc2a7841b089229640b58165064623e252cc05700c61b8c3a885110df2063c3cd86b314b2002253cc995140227446b8896694e3265c50189d31ae225a252ccbd70e66195a4aac5eb0c1e18244bf49519402280c30485ea903f15642a989f48d67015c46488b90d66037a3cdc0cf016e0422224c449089e1292359c9311a2d153e2758b1b094906fe4f484b3084a0ffc25240eb80ae144437a87510dc21b8c17987990a9215040b280a3027e152c6438575024a128c07581bf08d2107c20d881f119106fe3a8840500461b8c04cc0991416280c64d89de81d7015c54f834f184a130400688b88133198c04c8995140227444ee83b3099e187c1fb88950eb210ea04cc6630c1202643318c9b1ab502664c689c9076622544368b8e80471b843718a0f13362354489894f12a2281c07587510e9a1bd437b89d7142a1824011809913fa06fc4f183f7099e1acc4f8850f080a13ec21d8541103a152c17241bf8dc22544075874d141e008c50386f50dee1d444eb8a15013227f43cc82f30dc6117c23481bf09720fac21a85110a9e150c0b280a3129a00c44aa806300ca04941b1879a92ab05944a680a30d521d0c4aa83990cfa0184092454f8dee1444370875113ae1d3450386e313361ba424a857500c219f44aa87330d5219542a7894d138a0374069832d0a3225b41628367191125563a1865902d609a44a641bf93ae281c4cd85490a82152c643813f0aea128c0df84c10cad06fe0df851108360594051894d024a207e018879b8732089419041bf880a283c30489f1086a0f840df883115322e3a0dfc0390c12253c48988d516e213c42778d0912da02bc1898043130609ec16c81f90f8e2a6459385f109fa12bc2c281be8f331c142a48541027e1cc624d85748e0b12c424884e88d67182420783f7099e10ec5ff881d1036152c2ad855710be2aac2a085e309e611ac0d281ab01521e6c52c42f396b615242a0813f093e15d204cc6e10c121b8c4cd854d0132143c4f885790f16366c4f1896d05e6)) (q (ReplayFast.packedGroup 6 0x37660b280a301c907d60d482d903e9212600588489baf0a041c483dc9bab0a3431a82109b93202c1ae85670ac2224c1c0812107ae0f6c17b818c9b831a4c34a854e9b7f0fec2318dbd89220fb25d5c1af17552cf62718b3c9b6306c41534dad82f205ec6d64daf84da078a6d4cb5b08c52e160f082c1170a143464e4da7856e18126d2c2f7057d0ad634f82b49b470e741cf800c9b43075415f4d9f8502082a64ac6ab1929334634b8cd09b2711fc32b4d7f885200da5c2c02505822e146968d7f006500961cf80249b1f0bec02481009b0f24843004d7f885218126bec381064535de45487289093002400688489aeb130c0b782710015357e1c5837f05da0e242a782bc9aab1a6434d854e9aa31b7436a8249051d35362d580dd0bf2145a177c2ef184d3526214842b1a8b002401b4887801a002400588869a6716a46994d398f3a1e340204d358422083c12382929a671a9c3a14d2f85de2982696c6ab0d5a153a655ccab0a2d2e1e2cb8b86868729ac0608bb5112e15642ad8557080e06ac1a14d2b85ee2c2a1accc1b0e761a742a7435786b20d5c0334d278a86150408d847700cd2bde1d88af70531318e1a98c6295df1d245774d239a46257c168895a9a470ba416b89a0999715341fb8ccb12f1348613d8d2e998717f46618600844f089c0054d158c7610b267ec6d10ba533ee1a4834700cd33e61aa835300cd08f611e8d3899cb0c7c5d0497d8c1618944be4cd78c4a260a614ca050a9a27ea02bc057185129be02b8a6e9723015c5c8448580ae1212001c0570005232602b88c89187015c46148bf80ae22fa005c0570015002602b8008801b015c0064cab80ae32aa102c057040922ce02b88b2915f015c457467b80ae19ea5a8c05716a122a602b88a89017015c405404580ae0112023c057008d2a4602b8a9080cf015c033480580ae20123fbc0570fed1d7602b875c999b015c19083230446046c0334ca780ae1d2c1c3873b0e520c84191873d04d6130c0ab853b0012049a64cc6330d32325621085fe98cf015c12e8009001a002c01b85fe97470bec5d14c5f849606da10bc057001a085a608c0570b4a169c6084c49907a1e52623c73b12420b02621ca1706e6274a612c2d10dd930262e985d70936139a1a6c05706993006127824d054d2fd62dc8d2719c92f6e02b863708c6117c29580448d87015c3fb865884cb1b0c132423180ae0034118493980ae0af430089390bf91fd63748a9e895b12f411ac549154e15040e0c13f14b1055e0b78c6682670b1c0e1860f0352178c42e8867153229543e887e10bda17c415682b1038207c414c829d095a055c11a83a902661e743fa4bd58022003c2008065036d2ec63408bb116192f4e1b9872e979f2f3c50e870d13fd2f3e385871113f92f1e50a870b142d2f164fd871114352efe32e865704d608b25ddc2791a55203602b800b001200344064ba184d208b25ccc8710f82160c5b4461b8386186c2f8400786161d9c0034b8f89720fac2404b8780ae11dc0338563022a150a5c2c0db05812d8e356874294b3059452c4b5384e209a432c4b2582360c9a492c6411249297e16b89868c5303a44cc86eb0c522c9430e8b8713291cde0b781670a8518a652f80e913321bac39b86290cde266a314c62917192c960748b1b962e266252fc0e913321bac37787370c0e297c45b80e9133217f42fd826d0966043c58d838b161232d258dc629133a03a44cc898714420e145cc4a5f81d2266437786eb0c0e1b5436c83c7144232d44c38b09116f2c5c4ca473781d2266430e89968c5303a44cc86290e6e22dc5f38b9e916f18a445b84bb0e6e195c52f8987072e26243878b1b1335297e31488b70b4a2644074899914be28841c3871513112c6e07489990cde2a7e50f86ea94bf03a469648b78c521cdc0748999153e1b3c4c38a21116e1bb24c7c4af16c518a631486cf0c522a7c4c380e9133228840748999131e2e144ca462981d226644c789950c52297c5168996953f0e7c1ce810e931f18a45fe89970c5f03a45de89988c5318a41cf839d021e2a7c355862f131d2a7e54f80e9133228ae51586ea8c53261c59280e913322a7c4cb8b53132a2c6c074899907220e3c08786eb0c0e18a42fd842113192d4e0748a2d13312c961388b2516a52dee0c485d696a703a44cc8b1b945e262a54fc69113362c6c07489990e721d544c38a210ddd18be30380e9133217ec584842112e218bc4c6498f81d234ca4aac69d0e7122de07489990c0e182c5cf89948d9f0e441c7810e8b8b22dc3678d4900ae08142e2828b07bd1b3e45b86cf0e52158438889908d9f015c33d8727030e175436783de916f0d2c5cc452f82d60292074c6e30dc2266c074852f132e2cb45c64899861e31b20a9c4b102a50de61bc8b7a8a5f1ac437186e113361c3c385870d131226744c8852f07360e6408786a7149e11f432b84a311d114be37186e113361c344c8870b133a1c3c4c480e90e862f7c6f7852f021d1cce06580788cd70be41df40e98dc61b844cd80e90a5e130c087870b133a169c54f452f8d522e321dfc16d02de0aea155c0570b8e061c45786da81d31b8c370899b01d22e32075c1d516a503a637186e1133603ac3a6873b02de19ac4c688b70cc219cc33882ab131e0efc074810f18361cca074c6e3171e264c370899b0c7a) (ReplayFast.packedGroup 6 0x181c51d8a5b0d96090c76481009db32d6c0ad84571caa202a5f5c90f129628345f5898088af116c4788ed908ae31841794ed98c0e3b5476bc6eb1cc9115e0ad849f0802116c179856316b61524008840308b2115c76a8125010205742eb8ad31d553b560ad849f08b60bcc2b180671da72d6c72a4ed18e1e270a767c12501023aaa766c03700661452764c6eb1d1906d667d8223186e06d41458cfb04a1230631b840288b7116c0ad85391d9223042d0859f1d9a18dc7554ecd82b63b2e24f8402961f33ec19248c1961e169c2d2815b0a72127c4608400961f3b2422d815b093e3b2c58784030c6e392a765c15b0a722d3c73f8ebe9d93056c22d849f1d8b18f42014beb826626ba22dcec502b614e43038a5b1be639fc00685a71d923912080cbbf00c2181c569868f0dca0f6c20180b708b2116c320810103ca0b045f54ec98b4e088c4058e079c0e1c2c763c6eb14313b165a7815a9d87167c2d1800c9d7f164c2cb800c9d7b0c8412f83d699fb33f42e8415b82b60fa46264eb3935e0dcc4ea497785a20b544bb4c4d9a3637d4460ce7f001921de3a68c1a87ff22e4460415b82b631345ad8ea882b73acc62688f10dc2056c75f854082b70ffc4788c4d186e3acc1f7860702b6318475e887682b723c46268c3702b6334c75243ff9d6618f41ff4a758e9a29d2760c34f0a7e2f8a75fc49319993aa675485469d7b169c0918a6d1c793aee019803505860b2c15f88809d7304841944eb7897e130c3024e41844a07740054c439c82260a5a5cc43135921de00a887710b6198c5a58e169d6b002c0ed82249d6731345ad8cd30c0e0d3c758c6eb109d3abe09085970a890896112800a9d5b0d3c03e8eab8cae39fc3574ea9863a1972753c6f30cb1038674580e0961f020c5874ea580f601f403c8e729d47283c50a898313ae26c4750c6811785359e6b38a1c9d3f078415c45e5930a26742f289d897a339fc6fa8bd09acf271c5088a17130a27646b389b292e725cc4c445e58cc61792556c9b7138a26f44df89c1155a26e2463c8c713ad3a067408a0e98c31d3c6304c1f8386307a5f7ca0f13e228545038bef13c53a76068854e8da71b4c1ee4e9b84ba153c15f4e99938215c44cb4e97814600ca74ac823110533ce67989c69d2727142ac89bc9d2326fc1b689d09d1705b47454e8f86e626d2746cdf914353a2e0b285449d131c2c4e24df588fa37d2010c033006a0082736c0811cda168c2a14e879d0a165c73685429d0b11f42c985409c8719644908e430d5d39ee18b87ef103508de35f82370d712ab6267840f1c2e2ab421d4c698012046473d413d827a31a227ac14709e93a0e1eb83db061230c2710c573193a22d25f5ce21143627bc4d789d517d625aa04fc09f006531365a78b5b189a1502740c559140139fe32b826b0cb939f616582e312b539ee73480669cf339d43408e778e26270273ac713137d39ce4a6870b109139c610e8e7100f531365a7840116b6018c0328c4c995b1aa46564e71839e06825bcc99b16f225b2737c1ad034139b603f86af1cb925464a8871e9cd71c3c4e04e698d52087432c4e67823e01e2732c9c31c531c3c50c48c99192075415c82c105f638a2731c6ad03ae18123f8c7f1062d39864da8373133d089e1138658989b151c626800f177d397608a811f1cba019a72fccb50dd902862a080a10a8d397667680789cb727c45078b6913c5396615d82b90066076c2a740a182d20282464c009119209741604e57893e1502720c1a913353876004812491e3387447883e90cba2d4c51d831f0a9205bc7204e55844619725f0ca1717c22872729c5a11ca62a4439c4e538b42143a478cb4f11e139465a982231c9f196432e847d0d5d393618f85489c9714e432b84c30d5d233e467899a95ab2b540044ac985aa2b2270ac01108fe3852724ca09133a27646cd896e9c8f158c0334e458dd638e21e0c3c10786175a721c1a100f52dee3ab8b7a9c83130c0064e1d91e2390429c8e1d02de2d3c00988110019390672088f0918f0cb44634e4196b62d3c0088e14918f27144d889d7141e285446389829c2b152409f8167024937ee6fd8a1691e323c45ad865d063e151a63bcc77001123c670a88f09c7f286c70dc70b143123c65ad8e1b1c3a23c4408854091e32d6c47885469c7b002425d8cd29c77145c28785230de138e64e18e378e26286a6e6c3c31b9938d667f89c49c67020c1d04e3193660b2c4ce4e2f881e1fe2716c59f001a002445c4e2b884a00da714c0a301c1389e19d88cc86370c6c3944a2980120052510ca21135e0b144ea4a21944228a2478c00d001223c42004e0d8ec21b6a050c0a11c19115e22b84990805385670a873716a6002a712c26d044b08940d04e2387320e6c0054e219a461bb218dc31b0a8d35be4c28d6f13b1387e48c87131389387613886569c3705bc0b385449c330e7c1ce800a9c2b11f432b8d750a8138467088e13997e2712708ccbf1229383609d81249be712ec6f94141820a041c0a080b69c1727044e98997140633dc4b44e098b4a1512703c6eb14353816489894f141e260c4d881331335380e50e89f10b06281a6fdc953122e2614508899d03ee26ca6fcc9ef0b0628126f8c28704a137a61aa80669487290c1564de780ce11dc45f4de18cb219c4457834d164937760b581650651))) (q (q (ReplayFast.packedGroup 6 0x6d450986811e4626644a5890f11a2191c3228f1b1e5a315c50286070a6a04ec6fc89ef1bda198433a87f70256159c0c28bf90e26104c20a89c302362f2477080a7135e1ddc04e883f10d614045248b0c813b0fe4389885f0bc206ac189877d018a02743de8d01022221040aa88a10e5d37b60da86470c8a3c6c62b80430c0e04046f6845d0e26270c1a58f0f1de239b4666847d1e113c3e1a5880b050e3b1c7874ded93de37e45068a130d0237b45fc840508c21c145fa8e6d99a60d3c763884e9bdb27bc6fc8a130d0215944058bf9080a118438284e9096e196c3898223138504ee0da86470c8a3c6c7968c570612010c290813b036a19142908be70c8e3c6c7968309008604046f68f35036a191c3228f1b1e5a2f9c0808ded1e0a2f446fa84771cda3caa6f6cf050aca202c45482871e1e2fd209dc6750fee159c0c28109020e04ec6f64f35869622a41af84770a8e028452c810489ef06dc1058281078e1abc6f484f69bdb2b5c27485470a862d6c6f64d3b894a13547554c578612010c2b087630312149c59f8c571a76164c2cb8c5d1bae153a796cf1b036a19145f38f2d17ea1d74799c10119f2159423b8dc91de2334c22683ed109d3cb60da8be71e363cb43b88f250fee159c798cc6b17e93c960da8f1b0e523c945fa4f2d9e36158479687f70cee2fd408d8d270b26165c10b8f2f84520c9a796cf1b0ac206d432281011e423b1c7428e871e57085c5338bf49e53160c5e94c6b823631ac5924c2f8d02178442e885f153221ec2f58c2f0d713c9e4e882dd13293c9640586770aca39446f44f238dca3c6a790c4dd1de1367e66a8073199e167c2d1837e986330c4191484d839e367a2aec055109a157278fc88d04153c761258a669e372f9c71f4f198cc2394278bc55f09ba173a78ac70b13e13c461a583831d073a0c1914ec98cc223c2754c6711b9106d60da8e1b97ce286a6c9c223064d35de2f18aa900ed339e0b78ce69ab32c9408d826906451b463378e0f0da21ca42a38d1b1d5239fc1af8e1c8da319bc23b8d768d9300346ac43db99f60e0c1ed431b860206c410541b59c362f9c0da8bf50cde040478a8ec908ee3bc466986d10d920c6c6c94ec98cde33e46668e0f1d9106d60da8be71c362fd47888ef49e2b202c29c8e549e2733e43944f11851219bc5e183531e1f088c68781ad109d0886707800b0d2a089a0d6c1ad0442094277ec30903120f7a77bc47f11b93bce38789be9c9b1c3c4db4dc988ee0d3a676c4770292019a638c55910b514be722852f00112f0e23f8e0f11e2115a325c11b0a9106d60da866f1c3515c6405828b1b9106d63258e1b02023bf45f38bc30ec222a437287291c1e2664405857103692f0e5f38bc317eb1c4c4e14beb8dca26625e1c64b17ce386c63881011dfa1c6421b86b1062a1b944cc8beb17ea28145e18de902de0e4c707821697eb165c2c98f0e97d72f9c70d864b02023bf43728999062a31c438c84370d623bcc5028bc31c9a37a25e1c9811a6e06a44ea8a0d129623444d78eb317d6070c5e188db07f21a243f287eb0fb2216414e883d09da2fd2638c5771de63a3463881011dfa33b43b088a90dca1ca465f880b036b06d44e14ced8aee3bcc74681011e0a33b477b89c299db3bd41a982231a1e213c61b8ced1c9a0c9c0908dfc9b27230c6c9884e9c9b0e541c9821708fa1a4c726865a9e1f23c410b4f0d8246391456b83290b4608a40044f0b869e30dc23b8cfa836b3c240da417380aa1e54417817289a71a2420a85ea82e728fc26981729c372f9c70d4f0987060e1410b4c718d26136420f8c709e0f0e541c982169e0b11fc7234f03807e07e2780ccfb19993bfe045808d076908c600482309dfb19bc23b84df0aca12926f4cccd18c637a2155c695050a0e0c15583da9df7318c405448d891a177a77cc02f005a17c277bc6e5197d3bd64058d269de719bc2b0875f09c61ca462b85cf0286149c2a1854102ba11dc454818a9de311dc2524eef99ba05e42df4eed86961ca2775c0db1dc7106c01b40bd817a2312727c0cd0065076e6d98ee303b6393a774c51708a21442773c13f0a91268e4c682cb13453b9608c85429dc7067c6d94a9b95360a6a770ccfb1af93b7e32983269dbb2f1c3858a0f1362275c3408bd2848b0d1c12283209db71db41ef4eb39d66286a71ece3d15153b662d289549dab278c20789f09da71a7436d4ecf872a0e4c0054ec996a605bc10b4ec788fe0fb432b84c11d553b161a7822b034211f432c826f0d5d391e20d83ec9c8b048c5458d690646152451d814b092a15d26d2cd6900060c8a62bc5d508ba174a10bc009042d2a7651d8d2694cf2d4c62b4a3b8abe391a478cb530d95230627d85168d971a544b0405d801a153c02e445b870236921fec4790019087e0328a9c8437092c1b1415b8a92048c10f821b006e109422b410182020ff40ad849f11810ff6080845b11e230fc1fe4457801a04842a443fd87fa181c72243fd82b60ff4769880a87fb3b5430389191d8d040622d88f108ae040453384570202116c0ad849f08023b145ad85490ace004476c8ece8203056c22d845711e229145ad815b093e100422d84570a92159c0088ed9024a02047558b5b02b6127c200845b08ae152400885671db204940ae807f0ac20ff420184590a1e2964405801311e2) (ReplayFast.packedGroup 6 0x386e3b483d69c2323544a78a1513c628744f88681045d37b670e896c9b2b128c33e4d6b9232016a617ca1d188630ba67ec7f31c210a4614883dc97df002c514423b8c8e1c0439e87391bda2bec138805c845f0fdc5918e2f10d6199c332822e80b7281c4f88a15129e244c46a89e307ee103c2678ae717de2ffc2c08585103a206c42f8a99152e177c591823b00b531a63a8873d0e721a9c78d4c478ea21cf439c838f07221a9c4064b418ea22d023fcc09b165a1fe45aec91914392bbe57786d38eca18f431f8049061a062429481070bae31740b586d295df0be431e863f009206242948107021233f40668563016d29160cd8034931f357c72c48c5965a2462323c6470a211fe604d8b2d1c3d1fce371809a845f2aac277822f09e51fbe28d8af50c8f143c27d819687cb157c238854086673ce410086a71e8508be09a855c83830b1c4cc41978a8207042a4409b8136065c5f3805f0d4e1aa410b83911c3608063a5873c8137386c372809b1c362f9c0cb805f0d521a9c10b89d5141a1b1c32389c3142626643f789ef07ca27544cc832d0d521a9c10b814f0cfe252c48788d10c0e150c2a08737023e04540b284770326080403389af144208bc1b3898f06e223143fc85eb07e60fe443580010fb20ccc3cb43e593de270c4ea8999065a252c48788d10c0e152c3f989af14420d9c1f2409b9c361b9404d411f96ca399c2a1409b9c362f9c0cb805f0d521a9c10b89d5141a1b1c3238a1313321fbc4f789c313aa266419686650cce1aa43538217029e19fc4a5890f11a2181c04d8b650a86150439b811f02ca11ac4278193040226bc510836706e2263c46285eb10d61f6403b83330bba1e5c3d58000931f09d40e583b10bda2a643fe409b93de270c4ea8999065a1994333894b121e234430385350a961fcc4d78a2106ce0dc47a2809b0bba09d46ca84ee8fe71aa43538217073e29123f7c1970d8e19145f389c300be3c9477480d315de03744b58a05135e1f8e1b38cf68ebb13c435ac0af0369065e02f8e1b1e72065a1b8c0c5015235aa0cbce1b17ce017c3f18b65149e150c2a084770dca1ad45f3805f0fc6293c70d85430fee045410b82530cc227544e186c7026e1fbc4d783670a8211ac0858b65140a28343228a131296243c46886070a6a2664510832d19ee25ac1b889ef065a0d9c1f2875d0eee35dc05481ab032d1d761f984ed05361f744c787d687cb33c405483e48d6b3974634821686e3181c79e8ee90eba089c05d8a590cc20abc09587e510be1f642ef85e1036a0a6a0cbc367032e0f942ad85570f26315c42e8a9914aa2c9c25783710f390f966788f45015e0c4c18bcb5d18ad065e1b386650136156c3cb87930fa61ad46bb81a5032e000418b841307ca1fca35ac4ed07e60c4c14d800115ee1f740e486b510de17b204dc36719e23d1405783130f26026c3e981968fdf3cec62347e39c362a0402f409b865a0d9c5ae84ef0bbe20c43328a550fde1e4c3f1809b062d3d1603b8c070fba1f5c1f9898f90de2954593898e9e870e3c1c88216988f311c3a14f41816601e2719c0811c653cfe1ce87429e7b37b46194f3b873e1d0a092c081002211e409285489e731d2c39c448d8912123279bc4c1097a0fb403e4f358eae2d02575c75715d53cce7968a3b0a8132063538c809e6328ec5c38540895b13042564c69844e31a403d4f2d88fa23726fac73d04e237d2795c47d11d13c961388ded1dd22a44256854e9e473a6c06882009e4305840b581069b1700240058d8a86030c040d782a694ff11dc53f4f1b871e0e444a64f0f850e0f52784c15f05753bc625185409c3b2dc44cd415d8736391403c413982ba04e470e4ee182c20e82736c53b1ad11b1e7368be700be1b1c60888f1115e046c53646c780be1b1c5f3805f1cda0e641cd82171dc23b62773c47d1c9a3b9c5274ee180be2f9c73683990736085c3668e0e9cdb2f9c02f8e1b1cda2fa415a8c109cdb2f9c02f8e1b1cda3044743c66f16a539b65f4805e9cbf1a7c39d4e4d915e383a70dcbe71cc9311e1ce821686b30e5c1ac8c469bf30e7439d4df5873e25326f6c5a102d6059c2a48ee9118137a61cc88c300f5313623f8c4c99cb181c72f4c919c9a278a635c71f0e1e3a4a5e4c5a10e711cd639a8ce50a911d762d085211d9a033c774425590de2fcc34285ed04aa1aea02fc05f1c35117622e810889ef0a742ee84f2836b02a4189409d95562dc202fcbc91e36017c5fa87f70ace1d7202fcbc9036a191c78d8f230202017c04e84f717e9315e2f083130bbd13de736847f1cda11dc27b409d9792017c08081b51e360274323405f80be06d45e48f1b0c8a1dc47928f3317e902767878bf480bf2f2450681b514263c8c4cc809d1e36315c33b8c6b13de1fdc09586610ac216c44b5894b121e234438c86070a6a017c4ea835f1e61017e056877707f21a0402f883f10d621ec05f8b0d0d76095413c879309a61e7202fc2db015a2aac3ec8b7100be1572635c5911dea2fd262bcf1b0ac22f240da864502023c847638df51d0e085c5a98de917e92f263038f23162e265404e8bc88ebb1d746354bc99922259a27bcdf5115233341c288a90e52333453383c306fe39440058e3d006213da3dec70509d212dc32b41558446343a09dc997164225a2088c267033e07a204ecbe7141a)) (q (ReplayFast.packedGroup 6 0x1a843a787390b2a166c39d816f18ef0dfc302857304d2197c5a98497171d290e15780c7018a290a383c2db0e0d05ce660817286870b241a1422f8c3e08ba2e6c76b0b9914be091852e98d70b6c6444647858a191a5cdc71918d5263e1408f10860f0c1c79145c58dca1712176c2ed131d095630482548da71b4c59e4b9187063af25c2c0191b592dd63568b848ca7194c5cd45998ece2dd204cc599013129be1158a6e94a3156c5284b37801a362a58dc5a51dcd2bae6c7810292f315344bc42358b4208d255cc34b194d2a061788d9e8da31d843684a2b8d5237a2510c59d15d50c6e143831a925338545b2484f85ea375a413c4e3166d1c0e2c88702826f165409b47a9852a28823d2c24f17210cce38983331435071e3ca8793147e071c3ba44af8e262fa450d43b7861224a21b4c4c90b710496045808d076d016e58d8a2b0316016c468890f129628144f7899913aa38dc509832d06d225ac09284af027302bc2ad8cf0824b26641618d371442260402187a5024a033415d82bd073e0e741bf8c770d4e2a02092c84f16ca11fc2b3880b0a92065c3fb80b7024a39a409c8c4a8f4b07b40e8839d1a6917c62c285dd82ea16ea0e3c685038e17b2257c53508df284c19689ef141a252c48788d1143e06d4054829b0fba1f5c3ef87d9150e21bc5938ab90ffe12bc2798ceb08de1784333831719dd11be0d585dd04aa33ba0dac32d036a1f743eb87df0fb22a1c4378b2715721ffc62b84af197633ac33387930f3a0c5e34282590bd906d6196829b053206ac0d281b508de19942ab831688df0cb43c98795104e1dd420987a9100233ac23788710be217ac12c86838d0628fa237c7c10f4a13f42c0846e8f53104c420886d0f5212bc2374a2b831637d40c58e291456274451689d294572ccc5154b1b83162c6c6fa468b86ea1a2c3974b1b83162c6c5f48e37116f373459988b69637062c58d8df5938626d459989889637062c58d89d51b9b2c5c4e84b1b9b9a2c6c4ca4dcd966638a20c5c6e103150db61b689c0976f14445db85169a7b147c2888eeb0a1d317e62f8a1686db274c1b68e0a926b24d450b4d1792de267467b89d898bf27cc5088a0915ee2792623c6df18f613925bcc7390e7a3b6434f88c096bf24841084b5196f212242ae4a33815a0b2451948998a562262254c52906d70c3c3844369865a05ec05682db19ee2d84678836b06d21f5c3ef87d9164e21643ff84a9076e28fc13c8cdc92e739fc69e48c59c661d0a0afc76509c6057c384418b8316231471a49158dc6266a462c0230317311c0c58c8d0a36144438788c48e07146c28887031919231648a87038e9e06fa0c5cc4703161da4462805b0e1e26fc465891513721ce44b9867f0e052cf63b48529061a1c224b9c7690a4a1c24186830b008a31845a88aeb071e37341e0846509ae00345a7418b918a311c02d870f137e232c48a89b9136a31843a787390cfe09c459d89b70a4a062c77089150e9e1c242e982c30dc603a42a58973067620e4187895c91170b3c445418b918a311c02d87090dc60bf42f28c6106ca345a0afcb3d0bae173c0a2815f03152cf63b284e3167a173c07e8b5e8b9b0a3410882130336317c0db83df049a1732634c70b1421311e74c8df518d23a646fa870f188d37d66fa80231d3137d63718d5b1de637d402d870f1382232c74989b5131218241d98c9b1ae222544db895d1aca1e644ba48c18a3e01740b3816b118215226facb2d1d311e66295804305e61e642344d6b940e1c2c5044d3d833a197267eca1d13b225bc6b8899c97ff380c4eb8d9b12d92e2674489c696972d2c0a5814507bd2d2e457857509361b7a5a0ce031cb52bde20784cf17fd026e06d887880b7026c370805a959b2d2c7054aad9d423972531c99d13ca2614456896e926b26744f289d9141225bc1fb84cf015a05ec57c48d7997e26fa467c99d13ca36644c248c787ee301a458c9e5123a28223fcc27b15ed016e02d87f3937e1c3c50747ef858e0b7c4ad46479162236a11dc54f0012050202dc7f30ff2026c3f7864700b608ec3218ee90a3e143c0df8751119e235c46389c4847708ec04d405b8fe6191c3f787f90136016c3218935138a260c4d8899b058e070c63489d7159a298a49ac09b0c86235e387897280b71fbc04d87f90c0e14d446b88d5129e28544f189f100b616c43a78b89045d235e3f7809b0ff2181c73586630e1e26e44db83f7155a38bc33f89348c8f1fbc04d87f30ff2181c29a8b410c8e235c2d88c610e9e0d9439c8cfd0c86345c3538df49a2f39ac331870f12ea26d4713898899fb19fc70e867f1cd6198c38789b90e072cec4db46478136191c774851f01b60374287841f083606fc2a78ecd0e060e7468b46478136191c380873d125a2bec1cf805c91af181c67e84370c8635ac4e28913129e28544c18a0713e2266c62189d711ca0b6413d832d0fba1f5c3ec8af70f9a21bc59387ff06d60da40fc84af11ae34f26b5c6430c0e39ac331870f1d2625d44da89891aca22541d94cfd8c0e016c73586630e1e26f464d89b68fdf026c67e86430ff2181c29a8d6b0b621fbc48c8e109ad7026c67e86430ff2181c6b586fb0c8d3a6648c8e349ccf150c2a084fb1c75179672e8e35122a1c2c2f24e5d9d32285a70fca150d02287270ec8d5129e28544f1822f13e1) (ReplayFast.packedGroup 6 0x2fe406080c710d621c4439886f082a2aac42c87d111462bdc1de86870f3a069c13b87929bc308ac6fa8de10d26002c09083271d520d32705c1230746002471e83230f4a383a6fac695045237820aeca2b0016388c0ae4de99d4628726ebca7f00cd29f633e8d9514f936b623f8bd10cfa36542508b651a36325c2d74bd188fe2f447638e7f1c960bca0acc6e302b136865158def02ba221a482c6131209367e5158def02ba1a32602c25d0a9e301453447358e6a197a6c7c3390f29358e1b78275076934e626785c10d7d1e3620985ea834f1e343c9803f034e07e2697c96910ee1d3476c8c0711d9346608d83289903265c43b874d1db2043c603c5a717c30e6c39e4a9790aa21f435f8275075a16242c38a3f1dde17021d6c8a110fa21541d685bc948705d42de43ad8e5e0eb435f45b390be2aac54b409d85b6182435c86bb0b6609d404e417382f634640b948cb9ac62f0214bc373058a290a0acc6e1052d02760bd80ad013a16ec3d9840701e2056469c4707906a1ed43ed8706852f232c3748cdd052e266c385899d1456226c536810e9777226c515894d14db0e6c0ae4a2b9456048c536415d82422f8c03f85a71492057259bc39907361932524c47f08ad28ae3548229145611fc32f489b8b4a37bc23e86a7149a152410f8d95063e196a14bc8cb0dd20a5c4f88a07141e275c46a8913129e008c70f8a15143a380c3048a5117f21054209875d0fb621044368095161a02ec0dd8a490a320af416182ff05fa25b46218bb48ebb18245fc841510aa21f445083bd0d1612ac3ce8bbb0f250a5e46582970e1635ac508891712a6276450b85590676198c304871f112a218441a8be10eba2b9214bc8cb1902232c3748cdd1ab6301c59b889b052e3604443489b9b02193214bcc070ab20cec6b8889b052e225259bcd810d19226e38f8d81166d0a5e19d855910c220d43ed88411c2e2bdc2788d091a7e0a5c4b48d8f1b020e5c17f8d2f05750a5e19d86630c12374c5728c5711360a5c3c481249b1f26b44a386b500ed32065278c811b17087c6ca4d8187321aa44b04d2f8a9e301e2d38c8a9293055c6b489490149209615d882505812ffe35a829891971b8407488cb1b0234bc25a84bf1b1612ec3748cdd1c9a383c08d86610a8e152c3858a07141e2ffc64989e30c7a14ac246845f1306310c1f78c069b1715dc50889f3141228742ac878b1c922794295863d091a117c4c283ef0352301e3078c069b0334bc3748cdd0c9711f43258e4c9a5f232c37086e919ba34bc2d7815702d205b40b78c87065235a42a38363028e02946384d2f8dc2232c3748cdd191634bc6458d6d109134be6978d6d91e219cc4578d27190e3562697c70b1299063e0c781431ab122ae4ec89b3058a0cec50889851d9222aa645c07f0242150c2a48495190e15d419381490a5e31c623f822b00f1232e07486e10dd2337443b874d00463b6459685770b4e0024346800d0016221c01888cb191631c43c583330c7a14ac4a04cff8e1626c2677c52918b933ae109820f04c207a2656c53910161c946564cdd80b633744e189990dca38a266ec05b01d11b3e2d285a70ea21b3c6c0810e9983198436b446f873a12ba02dc0ab00b611bc2ca8e3888df02ac4e1805b08de38dc2d28c111e8638a43a58d80985b0bec6d0446f815628144e189d500b614d471b870f143230b42bb8a51182211bc16182d90f5226041ce8a60985b08bc6084b89861630b23dbc63f06d502ae02d80ab0b2a2e2437087b6994f14946b647b780b602ac2ca87b69843011461e44f58ed22cf40c4830d0a521f7431f804918ba042408380cd0a9e02dc142838909e9173618585cd000d1f563b3830b051a31f42d7816f0fa92fd636e8c210dad232e32686c911da35c44a640ab815626fc46587131421232e46589be8157016c0558bf5194e2e263708b88994f2fd437087b697eb1d442d385a511962e2e3ef880c91971c3c01147df871e36023eec30d0a5633d23dbc70f19fd174e1c784af8e9a397a246c52b0086190c65485af02da058c6224333801200340058844862f2e2c27e40ab80b602ac18b86e113890c5e02d80ab062e1b8467f431780b602ac011422f9d0e0ad2055c5770e3202ac38789bd136a3a4c528833b138224ac47788cb12a2182444a8861106a02f66848c5681571c6438789b9136a3a4c5c489bd0aee366c4ae833b0b4a169c3a6880d0d3e1cec131839d133e0b143c589b70c7a314436b89750cc222aa02dc05b03160ccc4e1405b80b6329c2b087190316270c4ea832d0b6227bc506894b11a214d42578a13143e2fd450d81370e9219fc35486a7045e085c4f0814f023e064c2e9896b015a2d8416d87dd0fbe1f646788a8710de1edc3ff848d015217ac18b855d017a02aa2e9c5270302174a639c52709c631ca653c18b1cc9016e0c589c30666016a33cc4df0cf12bde057855b09e10cce387833314312a5e65d80a90f2a33740dac0af09e102a633381ab0bc1016e0c589c30e1e062c50689ef13860a5402d89e1081e14d44ea8a05121e252c4688a19194e284c30983f7150a2bdc40e885f15562a5c27980a9026a0a5c0da4ca7831612bc4e143079a5e0c1a2e2c7630b89026e007809a98ef168c7164b8581162e125bac39d16e92c8e3068b22960b1a845e48ba9160a1ce42d58c769913))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf41a1836d06c50eb63258c8b00b90db617e83430779036e287851109f6036a157c70b140d073e133826d06410566385896c813b119c232849909d1026e0ac809b013a073c0ac809b013a1b8c3438cbf11ae25d4556899e839f1b846b34159813602740c58577012a056428f86e308a62b342f2850b11421ed43ed87e710da174c0e782c306da30e20e7c3ad113a101428980bb039e0abc6628e8e8bcb271c6798d171411174e4de89cf12ca264c1968b608a1739e43898e610e5d114e628836d8dc21dba0acc09d0dc22d743708095013a062c2bb809b02b235ac0f58c910dc62b341d6861f06d905663b781eb01ce148c18787091ad6181c0ac8b5c875b174c4e8436d88a61c4c34089b7133e0fdc2678bd3075a247445287590cca199c42c836d088505660ac84538e2626d20acce751cee1c4c0ac436d970a16f20acc681117a23bc4958159136d026e04e80950dc21dbc285836d0dc6384c04d85e514f1026e28f80d505fe026c28984530e110db604a86c90a46142c04e818b0aee1b8c1b646c98a16012404e818b0aee0254371809b06d9142e370876f012a02740c585a30b3e0bf42858e7303aa0af406a8047057209a4131827116a6197c105824d0a7e29f204dca8101aa0bfc04d81408d0f32fc4da436d86da298c504436d86da32fc4de89b5136e25d46bd895c8ba73a444b3899519ee26fa285c2fd18710ef62cf85a30a16097456143638b3e168c0058c7686870e4c5304341858a0b344b841cf930e26844d4840712b5063e287851107d6036e3788548813b1b8c04e40c787260e54739409d818e027438c8315012a036c28f8341039e3a940c78202847b3b14533824b0371063e04a851f047a362c2e9851102ee15042a180dd0ca6153a06dc0c7013a1c6404a818f06c6036c75286ff0686167c2d183bd1d9e39621a1c0950c563b141a181b9043e399a315cd8b0a861504090847d0ca601721a1c22b03b60d3c32c82b908fa09c435740db812a02740c780c70e320c54786812315ae1bfc06d8202831f031c04e8719012a073c1a1818f1b160ef427b85d38b3e168c75a8587849a06e227bc50f09f615021dec31504071c2c6fd41cf813a0d8c04a40c7813a1c643b78095018e147c6288c3905fa0d8c1a088b904560ef42cf85a30016073c73781a109ee19f424e84a1040513de5a98ec0877b14440bb8c8b01bd0d06786812315ae0ef42d1834100110ef60918ad70a222a2c6458c871b16299c2a740c7813a1c646b58559018e1c2c49a40db81b60e4c1ca825d05790d8e38c847f17a2362c5b285471d86046c114865f04e20c841a3c24f06c50d0e7528f0d02462b5c217850f0a26168c2a7834184522d4c6878103849e29f2063c09d0e3235ac04a8523061e040c063818f0cc21c2c5088c9b13c9063e115834f0cb211f427d86af04e23b04287410388fe2f446c58b650a8e346c7618c4f031e040c28688e102bb128420140c7818e3a9204ec095013a1b846b589d7141e266c46a8a1d129e244c50a8de91306182470f82d9119619840ae896d015a0d044f1823d812a2f4411e822b1d8a0d3c32c81b908fa3c74357423d8a3e3a9469e8c7707263c320aecd0b01aa0bfc667859f1d9e21e204ec0950dd207ac0ae86e11ad61dbc4eb8a0f1336235450e894f122628544b686091c3e02b416d817b0682278c3838c391002215443e88a105fa338476e85190b12161c1b98d63147e0274635823d1b1d0d06267891d0cca199c54b88350fb613da12ac37f057906360198035057905760f580e7061e1b843b789d7141e235450e894f1226285461c86091c3e278c6b5815987ee133c48e86650cce2a5c41a8759088600f431584ee818f033c091851315ae10ba04ac6e919ba056404a80c7070e1b846d040c7812a27cc3708f14812b1b8c0ac80950dc21d9c35886e919ba031c1c385d31db21cf46408c070d1a25342bb8c050d9215643c58a6b06661f7469740c78dd2337418c86e919ba056404a86e102ba0d040c680e9062a031c2ac870b04a906363708767051a18fc18587d51696192c693854300ca01843398347024223c436f83df04ba1394492818c8683284419fc70b141d09564c289b30352183c16388cf15661f744b740c78ece266c46a8e03018e1f744f18b4107ee183441f8e0517f6217c146863f0cfe33042ef415d82b21ba466e838105f20ae415d8f0100c601943388dc91bce36cc6e0863f0faa2f7a04ac6e30129031e4a789b104ee25b204ac1590dd2337437080950ea20e1c39e889b14562eec6038d9f0aee1b3c0ae800d0d92153c602855900121e2c5358031066623b4186852b0281025637086e919ba0c546b580950ab203a43858a1111b2245c4a98a1718be182433180c71bf626cc1a18254818f285c3318a1102b21b846b585590dd233741c082f916160ae478080bb00ca11dc6d680c7130a076c5e08d9510ba150459385770a0109564b780ad059229ac5b8877719e216042c2883707f20d0419f82550f3d031e585838103da00840668b7312de0cac5b88b110e3d02566b581590dd2337418a8a0f1336235450e8e03129e244c50a8e1f15ce278c04a8cff04ee25b406389830687190c246879884ef2e7441f88470fb21ee41a14095943a0e0417c8b0b057202ec0dd809517ee2c32063c2c70386185448685ed17f6) (ReplayFast.packedGroup 6 0x260a1b9c9d706e619b23b7ca0f142a37b438fcab50b9102662cb80988dff391404183bd00f6089611286f18366346410d46df8b2e06e201dc8ed110e0ccc346810f14d208c406080ad059200ec0e18de48da71b4c2cb85e48b9b1d9431f85cd0952011a1a0c9e513b226cc4ce898506760d045d746cf8b261b262cb8e728d1323b41188333002e043a343c24d036d19b64f8899b146625b2324c2630db918ae4f989b3133a225c4b7460d8c9a2534443884914d223b46ab810e84ff09fc1ed42098c9208241ee45e5861a062467745d3942227cc4f28a1716d231945b5455b85fa2b0c1bf82ba89d314d42d8823d0abe28ec67d8479070a0e0c73983639ca20d8c79544799476055461b836c88a72a2c5b28ea5045614d404a85b1047a3c2c45983638cc219fc3858362884b2a2c2a08e851a4e0db40058a6f14ce092c76243bd88fe2d9451d87a51ca90eb63318c9286db3a9423f8b650abe100c47488e11e6e10ca1b1ca1113e62cec4f2434385fe0a82157ce5104461e94193423d941e29c411e424599fe26ca11ece11141d06e607081211c8a2f8c03c40e180fe02045244099824201fc1ca8825065235a472280d1147631c40704095812a000c2d0818b1b221b84371809903721d345bc8e530e79063e1c3873c813316843708099047a1bdc5e4873d07320e5c548818f118108f60408a6c83730204645418f897a114a003c7670616001c146863f0a462fd40238b5e80071b840018e98813700dc019851680071b84157809b012a000c28f81b90fba063c2cf85a3075a0d0c1b188b8831f14440bb818f0de20db46d2800f070a037a0dcc0950006147c37083bd013608f42cf85a306861b8c739838304522584780892100ca11dc0dc865d044a128478283fe847b147c2878511083e106c1b6822b1bba1b8c7398383047a258412281b9193d0db6766809f1e1a0e0c29740038dc20ef4157809b012a0db4001859f0b460eb41a186e303ce0d8e00583830d95079e1ff852303cd0d0e2d1859f1e1a0e0c00441e7901e211442d8813115a20aa001c0951cce087c1b18343002608ac6f0864b037210bc0d08e3b03ce000c7974343812a0d0c23b867108a62f0c01b436d8dc2026c04a84250dc20db21a1c0950686399a1dec6e3012a0ef42d1859f01361b8418582af08f2147c3218c3919ea35ac7398383050208a44b083211e020ca4490832b07a211dc627820d11323aac0d186f10cc2144c20284e90ab21c7c44a886118d21c2c5728a1689d3283c50e8a151a3e13a223cc095077a168c2cf809b0dc20c2c2128007051a18fc1d68523008e0844109837f1e1a2912212c5a30b3e35ac7398479070625842128ec0877b0ef404a809b0dc20c2c157851f0c8605dc67a85110f321bc46d283850a170e0c73943bd812a026c370830b055e399c1de836d813602541b6862b04560d3c785865908fa0e0c35744e9933626c44b684cb85922ed223ccd6b1ce60e0c1148f0d1d4a11fc52d865f084b198433f84250e1622c450b4425942a24744f143bd8ece0a3431f8b4a86db025417982af0136399c6c58ec71d4a0d8e7868123070a0e0c56b805c868715d408d8549176e11fc01942af81360e0404a82f91616037415c82af0b3e3a6c4908960855f026c1c082af05f20ae4780806508ee349c251834f1b650abe04a809b05f22c2c06e838111fa0ae41b6834303da09740108479084a15242a0811b0dc215d424f88e08137026c3708e98831b035417f818c85070a0c12ac1d50421063612a8cce81b327144eb8983183e26c204dc09b012a036437080e90dc60d8c0c6859f0b460abc19fc33f14390abe18a86b10e16275c49882ae831b1b843718095031a147c1de809a86c71b84371809b031a025428f823b06c60ef21d6c47f1d861a546ff42af941e23544cd89d71306253c4d88e0503860fe46dc87e510be1f645e08ce9107a19b20c6c0d90136025437080e90dc6063418a8221075a167c2d182af067f22ac42442af862a1c2c110418d81361b8c3708095075a167c2d1823b06c63b0c00580090dfe063211dc3930d9508864f183f71c09036606c8a09012a026c19f86e30dc208ec67e40d9812a026c19f851f0dc610dc0f586e101d205cc11d82af077a168c385896d13ae26c406c83730456088463588af06562c921decd6d02ee1444645854e84771b8428f86e3061e010c1de8d6d02ee322c11d43bd8086167c2d1823b0d960a0c1bf892482e7147c17e836d077a0d0c0bb80dd0a9d03663588a0f11aa25b44cd89d71362253c48983730e0e31ac42a88a106560cdc19c80d90aee1a2c397868902e50366288818f1d9a03647868e0b04d2343a19fc6e301361b8419f8a1d141228444f28c9b0cc202541d688f11c1e168c424433f8dc60cfa229ce3b0a910cfe229809b0c7e1b8404a80e9075a167c2d1833f09d20c3c157870b099513a638589d71362278c4a6860d07ee1b2c114828311e20dfc457820d164a068c1958d76875b35b41d644cb8d6223544b6899b13ae26c44f1894f099602b41b9860d07ee155c2ad8c6b066e19b43bb44cb91aa25b44cd89d71362278c4a780ad07ee05ec1b9860d17e22be4635883709960cdc19c8a870cda177a229c09b012a0bf41a186e10dc60db41d643bd86da0bf45618517176e0aec0e88549072a0dfc0918e2a86db)) (q (ReplayFast.packedGroup 6 0x31d401d815902e6057c6c581b39c8a06e4002818b801a002c04d41738076056477d815f951615042a1815f085605cc25e8e3b1706026a0afc6e30dc2150c08d81210a822a2c5b284770136333410d8e4082b3056401d815f18ea3bec6c5415f82b2057c01d4173810602041fe854082bf2a2c3518b6502b7230c03e415980761b840ad863702b2362c084415b8dc2056c0acc6e102b1042672281b9000a003400580370211056e6c58e45007606e4002800d01f90566722803b03722d9407e8637021200dc0a0c8c30d4a002a084cd871c4103f62168e2101b71a9473940c78bfa07740cf8eb918cd02ae2c18aa31e51026630089210bf50256351858e80bb12f425c85fa808b17f426086008077025401d8595165a00ec37186e1012a16540c58c610e9e1ce46c8870301321494353839b0732153c00480450282017204cc03b0dc202542ca874f0e7219fc0c58c610e061a9c1cd83990666388c00680090d1a253444380150cc62cea02ec39b07320d940878b37180a2534443878b11d901161cd839906ca043c7118b37180a0034004868d129a08c432380148077025437480e9007602ac2c8818a8077025401d85910a36323428880c7008a1da402e81770a9e0e0c103405d8b22144406384f709f6157c51d8cfb02b60c841c0838301b601740c484b30bad011604a803b0b22146c2888045013218f40af40998076025428d8591008a05dc28880c70a9e026437186e101fa37f40ed8a9d1ca223a40308347068503f62c88224818f04840b58da481331b8c3708d3d02e603747678eb503661bc41904045812a00ec2c88c8d09f61524090851b09ee28ec0ad85630a2218ac04a803b0b22323427d85490242146c27b8a3b008a2a4446e40458dc21644371822480771b8c07486e1012a14d404c8769018e00ec2bb85930b2e011429282451ce6080c13f86fd17220cac67d855f0bb206240ac40458dc2142c37186e1008a173427a86cb0d1101162d8836d047900ee04c80c7012a1da418a86e30dc200ec2928b890b32081c1c283831ce6135c1e085cf0bae1c2451d8189008900ee04c80c70dc6025407e804902121b4c3258a9d0ce6081c47883850075081e0ed8f0082130264370809509d204241c2845281fb026437186e1012a173407e8385021313a421240fd812a02641858da50236076c67d8067050e386a063c0950ed20e0417c8b0b057203f406385930b2e3a6a063c2f9070202543b482bd018e06242938f1719f60f6207ec26704c20ca41ee81890541031e17c8381012a1da43718da5057a313c59e81890a522bbc104810881331b8c3708095018e1d9404c85930b2e08ec11085250c7a138c3848c3d0c92081c18880fd194e39b451d42218476025404c85970b26031c18a86e301d21b8415782210e160cfa157c23b012a02642cb8593018e1b8c37085b106c6183429a82af0d9508ee04a8099018e1b8411d86ce857b369415082ba8133031c18a86e30dc2025432581db01322a7411186731caa296c4788b5b086a209c15e836304421c2c1a043638eca18fc25442bd8c9618342d8853503720abe1b283730e161e6204cc6e30dc2025411d8099001a153c12e84350802156c15e882705fe1a22063c095018e165c37085931ce61b8c1b18229055e20ac3cf8dfd07790abe1908329023614ec29f83471025031e37186e1012a031c0ed8225055e1e7c13883bd8cfa093c47483438ca63cba112c1db1b4a391408d8ccd077a0d1c10d8ec51d49076e032855f1a4d0506021830f0281031e04a82250a4a1b84074809903b60d0c06384d71d0a11f42a5855f147623a4728867f15221984201870b1422285c3bb89d88807190c23380430e1627644b7833b05b620e21a1c0950dc2026411286e31b4a046c627840306863a1423e855f147633341a38e54868739cc11489610642248437f41db812a1b8404c82250a4a1b8c5078e1f03b6031c26b8e8508fa152c2af8a3b11d2394454886610cda190c22f846707de010c3b741db8dc2283c70f8095013208943718da5189e100c336866103b60b041a182b88807149432182fd11921c2415d8e850b96226415042258dc202542d88535047a08942bb836d8e16174a1b1c39312c208a44908b1905820ae417f8910844b14d404a85b10dc208f43718479044a10c4219836316c9089641e822510560abc3cf8403045219f4126824f11c238946878ea4844b391436f836d084a30dc46183631242089241ec83d10560abc3cf8403045219f4126824f11c2343c738483d9c8a1b7c1b684250456230c51d8363124239ba23cc535012a16c4370823d0dc6026421285631476088c1b180c708f239141a3821b077a390a1b1ca3b0446158c2af836308fa11e41a3865c8c573704457865a808b181c78c804484ff1da42928b89167a3082101c4dd0b8e33ec13f8d5900cd05663158f15112e0562022c0450406283c50a8e0507de30ba324cdfd0c920e8a103c63d18a2081c30686950db920ae2af84771d5e37f46dd83a29027334c6268eac8f7318545cb42af8746165c0908dcf055e3cc23cfcb531ca20e8c51d85971a4d191e19d827b0386191a3ccc9f313b226cc4ce896f0f170cec519437393e2235450e894f13ae26c44cd896d06e631bc19c83370fca2aac5a88dec8eef232c4c2466d941e28544eb899b1196) (ReplayFast.packedGroup 6 0x9ae1448213049a1b620bec17d133509461c88572818f1a84063847f085a372c1bf826717521b3432c40c7818e2b4c1348ba8848b348c377423d8c3a28520fec28707aa07f4128423b8d5a2d8c112c739071e1dca110c755156d086e0bf8bb884131aac46242038d2e2a3a0f3c1d91a69076e4eb8983138a2d9c4cd41b38b4a169c006417386760ecc1628a3c82bf169458141598d4a2d220a0c6a31e5504260ec82fd1272309a06dc47f01dd031e352865e800f00ec00380c70b4e0e6c61f40c7800e00ec06d85a10b4a031c31b8155021205020aac013001610b43568c9c8283001c06d803b0b4a28ac006810384ba00dc6e540c7800e036c2d2803b018e040c084ca2b0011031e0058e230d5a031a081c00701b6169401d8a2b001a057a06dc007007603840a080db020600ec00380e102121a842b94109800e00ec355807d02e62e5417941038076001c070812315a903861cc8b6281bf1aac21385fa81b7001c05ccc890075001e06d80070b2e00ec05c863101be168c3ea816f024201fc335868f17c6377a003c03b01b602e43188101000e2d54005400781be00ec05c86310ece036c080809901c216bc21180070852056c37181db0442079a070c10101c2002c08440e18d360a145a68c590b8e0f6a05cc0db01c205bc090803b01be058c03f80b90c7235a437a86fd052102e606d80e10b461b842cb80810aee02e40818405085a0fac68d854b02a9040e06d80e10b2e02e40b7812117c600ec370816d0aee17ec08180791632029432a80a71a36152c0d9870b1412285c0ac89e4836728544f18a0702b313c458e8bb2820711fc1f68ecb1a3502e606d80e10b46037c0b7812117c600ec3708a4b0b2e05b42bb810300f202940ab8f01014e051c23b80b91a3612342a58b4f09362f6c20281590e162ca44f94159965227c20aac1550e1628544f18a07150a1e0c5d9415593e6282450b8d8d13c9040e23f80db01c200ec06f816f1a3610741f6849f1e01038637080db0076040c0708141840e002a070c03b01b6037c37080e10282040c73986e1020618e475b84bb098631d479681e30cbe23d453e838105f20c7410141418202056c04c85af0852142478681b31171038601d86e30dc216442c980e10c7218dc081804904ba153c344845b0bc903862c9815b013205042c9815881bf036c01d80df0c6204040708b550412002a070c03b01b6037c31881010dc21b8c3478b3901c2379c08d81550b2e086a0aac15b02aa319a110c0fd1631040625f84c30bf5037e370803b01b6037c08081b3041304840b78be28367040c005410180761b8c06f80db036608840818e730242082403c847f1a36362c32b81010bee2382110c03b01be036c3648103800a1a94114865f0a7e040c79741b38366037c06d803b044216bc04c815b1e1a35fa110c1b300761b8c06d8121043705bc104815f08fe346c6438322841305b40b7894883b716bc6a48098836700ec06f80db0b2e02640ad81598212055635282290cbe2c6423f80368213165c75f800902bd03f6133826b0bf9037e370803b040e00ec06d84bf098617ec25d85930106020437d8c7511d2362c2508e3d02e60ffa06dc03b01be036c23e86a31e65036e06f803b01b61a3c54e80e1844619cc32c40db81be00ec06d80e10c6e1b8407e8a9d0dea1bec604816100163904126800481fb06e40a040e181b608ac06f86e100761ba454e86e301d203841b2815b072a0e1409083270656092c0d081d3036503860dc8109049a390206dc03b01fa18dc06f86e103b62a7427380e101b62a2c0aa80090f4a001206dc0db116a11fc47440e1953a018437186e100fe038436f80790a5e058405c86f50a52175a07ec0df0dc200ec0ed8a9d0dc601840ac807f01c21b7c03c852f02d60e1405c80fd0a462bd20acc15b1c8a057c23f800d0d4a23a207ec03b01be1b840ed86e3153a018407e86e900fe038436f80790e6e14bc1b2816b02c205542a580a701720cac07481590c0210b462281b383661c2c50b89d9130a198c46641b3942a14644c189d718860b143fc415981d21ba40dd81590e16285c4ec89b30cc6236c69283b282b314644eb82c519e103f607e815b02120d1c66640fd872a1b7a06fc15901fa1b8401d863101be1a3c10385fd02b6074c1c281b282b303f406f86e1007618c4325803b02b60e140ac420788fa1a8c54a40fd81fa1b8401d8c7508fa362c2a040fd81be03f410383850706002a103c03b040e18e407e86e1036700ec37181b3001639042c38004840f037c370803b02b60e140d9c6e3191503f606f803b03660e1407e815a836706cc07ec03b0c6e1b8406f82070242048c18f80fd16ca362c52d4207807618dc37080df0a92150c24a847f1b1615d45a981490a5e01e407ec09b01f906ce37080df0076056c0acc12102b1056e04c837f152217f20acc03b0dc6150c2a48c87092a11fc2ba815f02923cbc29740df81be1b84722803b0c62056434c85fb084e056a0acc03b0c62056434780c682b31b8401d863102b1057e01a80370c01056672281090d1e22bc45a811b1581037e01d815f0dc239140ac81b3010210ac28785170a46037c17c82b90df6077c1798f370bf506ce37081591c8a00ec0d98d8b0a822d9432788c30135080e37a83d682e7109c523415f807605640af81731b16))) (q (q (ReplayFast.packedGroup 6 0x109459c85fd085a06cc55789d6836710a43778245058606cc0e98f41189510a651186ee884b1a8431986350d9a10b432c8dcb0807067c0f143b1867a1a9c050847d1a3a1ce219ec33d0142031c1fe83b087ff1fdc32e43fd987e1a841cf8572867b0cf435080a107632fa454f433d867a028479c80c705e60e841b9c73906d31c8c39b43478dca262219ec0a10e850bce06380a1040e0bcc1b982ae85e70cf410b839b17be0bca103c0c701420d1c1b4820686e71a9c23e8a4d0a92087c08d8dd686d30aa41cb8def03723012103c3470142081c3538b1b1815081e103839b070e031c5348a2f166d0d8653f8574840f0d1c0508e450372031c1038d9f1bde1d0c006800b0d2228b400a433d8d4e0cf439c434781422fa40638207153d0cf623e8a4d1dea1c94111865a840f30fc350839b0e7215cc23e82071e5a1cd2198c3b7033607a211dc9ad0596265a000c7970f26000411d80c51aa50cbe4e8868d16260e7c134896685fb2c5c50041319a822b8435d86b902621702179c39b0e850b360e585ec85130e7c70c8da3145109a6068828884af00bc015850311f508ee3ce8775018a095a118cb85088508be1178347142508be310861d130108960778a130443188c4ef40ef8c3a187c4f040db87ee2782063c0a1018e00ec0038b630d5a09a45478b950e72036c1b98b530cbe1c046c584970cfa14442a1806114b1036e050807f018e00ec356800716c609b4077808306e6365c6e540c78142031c1c78bd6818f036c0638a19014208841cc8ed084431cf43a1869f0ee507864b58cf717d5031e06d80a1018e27bc35481e11865040e2028a8481b7036c35480c701423cfc3a0833118661ce418b83730d9a2d4a06dc0a10d5208940508a2b0d521ce406d807f01061c8411340db81b61aa43a1873904d2040c5a940db80fe036c03d41e18e7209a41b040e1950a2722063c4f9018e03845158cdc81c3031c05080e10d3e1d0479f831681c3038405086a90449031e07084f9014208ec5b1826d00fe020c1b98807018d06ce1688a2481c313e40708a2b19ba028454f869f14b906863828da882ab1aa479f40e181422ff455e80e113aa2ef44e940e18d5a02845b1826d00fe038407782690e722ff40f08221045e270c50981b30b021614129890f12961e843c88a3f010613e4356826d073a26bc468826906ca01fc03d815b02aa181c21b82f3130209ec16681a10ffe21ec1da812f0b6a34c411841a1859a09ec48788d1155632ec17e88010f961f9c0d0888b03463c0a17ec12d04633bfc2e08795065e0ec2117c08300fe2f9c0ad40ef802203bc302422183c202845b1839d04da2ff41108ddb16c60e744d780e113862ff450984fd1086211c4108789084a100c4c04221945e2ef44d641e181422d8c1ce8a05145e26a20d9c65902071b0c3928ee481df0fac07740a18b4a169c05081b304ba002400580370206372c01d41038b4e16940508c110206076e58b868c8287043c55d8230820702842d285a7001606cc0048102814302840ed803b02862ea435481e10dea17f20edc1db0aee16842d285a704a628ac050803b028612bc5d487510e8a1c3c4de88ef125627044da89b91d26088420284fd107e2104555889110aa0da417e42219382026431b8651136d076e050803b03ba050c5d487450ea228ac4eb89c51362260c1b382cd028612bc01d8ba90e8a28540ee875114561b8c0ed41dd8c7205620a1c03b0d52169c2d285a104da09a40ad8dcb0cbe18dc5bb40a1945616840ee8cdd014208bc1c786a9153e1d5414286c718b21b5c5be814283bb028411781dd143228ac76841dd8d5207740f08be70bf907760508221045e1aa42d385a50dd61bbc30382c30132056407e85fd1966328c32c865f03ba11fc29f80370166300453e422f8e961f7a050c5a1014208bc5158cdd162e1fca198c9cb145e269218bcdcd162e28bc4d542fd95c226f44e089c51d26234c70b85f10b720bf4652833d0cd22e6a117c22f0142287c51585a101421bac66e40a1945602841178e650ff61aa437586ef0c0e25dc2fe81e1144d02862d08a2b0b4e16942bb80a10ee62ea4136815b16a6372c3038661080a1bac4f789d51386286427e83310ef62e6a050c3fd0b4227bc5098a2b1386275450286a90aee0ffc49681e10c0a32b420280a113021b944cc831711c902860f086a90c0a10142fe839d1456270c2d089ef140a16942bb82ef084a18ec4cc881d1036208429689e1085a0cb43ec8b2710ae133c23f8b6109fe16f4050896b017605c457543ff8b4228ac4e18577135e0ffc3fe881b085226047318405084910a65158403138510960ac863b150a2782201c367198e2faa1ffcb2714aa27bc4d784fd06ce10146e58e63037633244c043fd8dd6181c0ac86e5196d0d86390865882870f5c1ee8cfb06ae093c0a18360867b156446985f10f3a0cf43c943db8c16188c4ee43c193ae0b444d843bd8c76180a1b9c07f0106056c61f436d85f6010c141425b9246096c48f43478c4a25fa1a1c5eb141d0d06040847d01dd08961128742867f1ea45118998866739f452f8958863b28b434643118612321217ec489090616e2179c63b16910bc620e83ec857b0e3c354873e855f29b410b42a198661ce41c8877285232d942a1842f02ca2a9a144c2f1057509fe14481b10425) (ReplayFast.packedGroup 6 0xa9c103854f019605ac03c83d5083a0a6e0fd860084d31084051c4d508c5011607a81bf03a218ec1848043175603dc29085270a560fec22284a1093e00cc06e80cd01461b9413482a7040e153c02285fb03f61a6476d426996b618ec195834504d208440eb83a507ba1db46aa845484d302ec146854703c107460df863b01ea0c240e882a7076e0ee41e78ba883c3078411fca15177a28620e8c1bf0c760c240218bab047e0a040fd81d0847f18ec10881d7047e0e440b68c3e83c3078444a884104d22ef44fd89ef1b0a2812134c9f9140636144f6423f9a5a163a0e8cc950a9e032c57e8078837f0744184852b0a4e03d429080f7047e06fc3a58269143e0a9c0d1802501760a443758a1313f628344f78a0515ca31946c24291941e0a2658b8a18837f0a9c0d88301004a0f7c1ec8281070e0e441c6854f1bb21b942b6814d00ce135440886a708e606fc26242698eaa1e9a11fc1d1004a0c2407b852b06b608fc122828d0eaa2d0c4928ac707220dfa122ca1f046908fe0128607046b1bac4fd870d1431078640f895083a314ac0e880f70612010c1468641124a0edc0cd820906ae06bc295823500661b941fd815f0086190426f81e108c508d6295830900860334372815f0c82137c0f081af08c61284372815f051a1b64108826f03d1087e40f854d13f90826103821107aa0adc0f44207810601fc140821106fe0f52101c309008631b42338465030a1264100c3571b62019a0f0c30900860784067841f0836034c0198b310a9d0786184804303c208441db819b026e323c06681d50a9e10640aa413783d2020c03f813683c31b8c14681d18dca057e50f8e0682ab00cc0728141835e0744107410b96b6042a09bc43500220392085c4a1177d0376065817f1895031e61381d9127102e63708a1c804b009405c80250b2a031c353813707ca055439c40c7818e037401285950e721cf435482170736057c73240dd818e00943a48a191da2031c51582ae818f00942ca80dd15b6037408580250b2a031c56280250b2a0af4510818a818f03740858141004a165449680c70e721a440c54141804a16545f68ac5028106ce339823f0dad05065058a391359042e06e80250b2a2fb40d9810b02821f7c510831c821724b408541b3874e00942ca8bed028224b4063831c82bf00942b0873681bb037401285950d4e0f943a481558ea63caa06ec0250eae1d4c2ca80dd02aa057c4e9828903161bbc16e82e9132e09a44b4418b801a2fba0afc02501ba1d5c516815e8287153c12e814282bf00942ca815502be1bbc1978f2682bf30fc1ce83fc8283050451689aa828328bc51689d081bb00943a98757177a037209ccbcd1391047e51789d6821700942ca8f35018e193206ec9d3145e26b2063c5a7182d028634f8df8804b0094050803b0d421ce43a88c3f0406037400380c7023e360c359810b0a86144409c87010bf9042e0128007018e028401d8c3f0d421ce43a880dd0406047c6c1810b0c6e17f42a18139843e362c753411f87fa11f463a8ef10281042e01280a100761a8439c8007187e24a4085842d0dea17ea085c0070076057c3a8820881bb009401d80a11795009609c802514320bcc768402582720bcc4e18a05023e02845f48a13004a37bc353847d15f62b5c52786e506ca3ce411a810b0e4a26644ea8405083e196c19689e1042a39ec542402585e604e4502811f018e028410b818b07fa0e7c619867f01ba2a9c2028a0d17ca27545f489c3143e06cc128896b0dca009415d899903760b0c19680ad153617ba0d9c39f0365062e10b89c3135e062c55380d302d625ac10086e513aa1f8c4cc418b935e270c24289d506ce10140c58a0d042e2fa45098a1f040e19fc2f5887110462a144f0825103c1081e10b83731865062e0c5821682c335340124139814204e408f8207095a0ec456b8a4f068204641b04139823e031c0508139067a05841cf80dd062e2c543734161823e0284063813902c209141c88424848b058405080c7023e04e419e8a6d062e24a40b58aa7085e094412241618142031c08f8139067a30fc350816b02c2059c1508d05154e14442a485430a6611dc2ba8149174e35fc148804916fa03fa148c1d319a106ce0d9873c84a3034c6e241b38e460a420c5cc3f06d22c12070c9cf01c2274a09cc0090315047e05082f30366281466e8c3f0d421ce408f847d18ea3cb4218865f1de2284c3798605080a10844f0867d08fa197c10a836513863ce4372872513aa2a144cc8e09103a0cb408587f0823f0bcc05081b319ba270c50280c71c5209441fe8c3f042e059c49483650d42270c5f48549142611ac3728999135e27544f787a9065a04e42298371065a1f6414c829b1556252c48788d1197623944c084330356069435a854b0f26047c3ba81d30e3a1eaa229c7e50ffe307466381bb130217f468a860488672aac3ec8bff09dd10c623e8a931e5a2b4c37985fc8367028417981b30d4e37bc23e8f2d0cbe2e8400783408853029c6254251987e1a8412841db945e26c20d9c0c7014206cc1fe81db071a10920edc0a1018e06cc1fe83b1062e0e7c0ed43178e862f7439e41b3818e06cc18b84290722076a214c1b3062e0284212c425153d0b3634282cc884b1d5455041b387620bcc06380a1187e1a842b98739072224a435981610ee6)) (q (ReplayFast.packedGroup 6 0xa340798b150eaa306404e40f381e627ac4f740f381e628645028e8d0ab22ca2079c6eb05fa03cc41f8aab09e2182c74040f389fa2c5c2c18a108137000c08580f9016602d40d8809b01061484293852b00420c2402180f301ee084404e83b703362c5415180370eda2dfa085c0b50362026c04180030a42149c29580210612010c10080f301ee019426a8211013a0edc2318d2b0336042a05ac021061202d40c28c4a83630084021830902fe03fc03f80030a42149c29580f301ee0edc04e82a30716086a07bc28d019f033c50f80f5804a381a04ec30900860cc4108409b80061484293852b0612010c04d80b300120804140809d01e7190402f80ce813b002402282111242099c04e84df0db21284231409d819e0684778865a8137000c295809b013a009402f8e73013f0084021830901fe0a0410382a3076d027600185210a4e14ac04e8641019d02760218309013e000c29085270a56033c01bc309008609fc01b80668137010c184809f00061484293852b01f2080404d80cf0c8200da04dc5270a4201142958043004a017c01b81a11d4a0fec2a0849b08c500de1848043051a137c492846307f600d2001c0210612010c0828b3f01e60c4405380b302e205fc372809b01ee027c0df8037036203d4012800300be02720d8c03701ee0084188817f00860c2431d81d7001a250207ac0f5013b30f4232809d093209fc03340f58c82190c06740378042010c18481050166026c188817f01ee027c0df86e502e2029c0798b3f006e10741f581d10362190c07a41b180420c440218309020a02cc079809b01ee05fc04f81bf006e10741f5800d0eb60a0461e8ceb042206c4490826700ce127432d41d1804a000c02f85410e6230f20dfc51508363b3207bc09b0042218c0df809b008600840798b3f01ee0094001805f03a20a1c03384d508e2395c23441d1837e00840218b3f06120414012800300be02cc0798211076e066c01a81b1083236fc03341bf81e6010c31d842108ce1354033817783620a1c1db40f7852a03a43728021062205c40218309020a02cc0538b3f01ea033c1848043051a136410883b708ce066c20c8034819f055450f80ce81eb181c3208155019f1bac4fd89ef185207842bc878081371b94021809b1952181c31d86430197017c11a409b80420c440bf8043061204140598b3f008a027c771804300420c440bf8b3f0135027e0d7884d0015026e28980458b5a00942d740218dca027c01080d3019e032c04d864300be0114079812701aa0c2402180f501ee0a04136820b063606bc033803307f611d472340f78a9e0e9420f8345064e088c115806700660fec64140f5871e27a42a740f3861202d40c28c6c813f008406980cf008a0c24021809f01ee106c2308dbd008a0c240798c6d030a0802079c309016a03cc07a40f7806606bc426854f083e118425a8176813f008406980cf0136190c30380450612010c04f80f3030a03dc2a7820107f600cc0d7884c81ef27a4703409f8042026c32180d30c0e0114184804318da02d407a83fb013e06bc426854f1a66381a010c30901ee03440df80b501e61b9401081d109ae13742a7838901e90746022809b01ee1b9401086430c0e381c5bd838d0b360c1a010c1bf01e602d407b80cd0196026c321805f0c82181c02280bb0612010c70381d1071a131c0f68021060e03d41fd841908c106fe065809b0c86017c3208607008a02ec18481bf18d903de065809b0c86017c3208607008a02ec184804301ee31740dfc1710312055437589fb13de30a42bc8a731b09017e012805e81ef026c3218dd90c82181c06580450612010c040807f02d605fc0b68c6d014e02d407a806501ee1014223844d086a0fac00981bf094607a41028b7b1c0d07a60098bbf08ae0d442b641bf82d603d4032816d00fe376430385d11d1612943fb8155149608b432f867f03c220c454c88f9068503de0b580f50c86190430380bb01ee027c1fd8461098e13740f440f782d603d40b686430c82181c05d801301ee06fc23084c703d31c1424d8e8b03a3055437581d083c3087c27841d193f627bc6c2885112f106fe372801302d6376405d8b5b169e3a2c0df832b068a07820dfc6070dca0c8c76b4155940a2ef450140f789ba11845a785d08137032c02280430136020406980f70026251207bc09b008a0c240bf8c6d0086032c06882a519d5026e06580450612010c07b8c6d04061b8c04d854f083e32a420c84c102aa003c06686e503d2084414683d3078a04de39f815e8137011410180cb0612010c14083b7042206bc0ea8137019e106c286809a81ef032c0228309008602cc05a80f3037e027c07b84650832106c2a780e5050209520dfc013035e2cbc0058155083e250207bc09f07f60d5c03382870411032e0228309008618ec0eb80cb0a9e10841018467016612dc5848b0101c9032e31d830900862eac02280cb02d605fc03c8c6d083a02d42338465093203d61ab8f0f00cd01161848043037e18ec5d5804501020a841578356808b010c18481bf0c76075c0e880f501ee1484293852b0a9e10840228357056e0a6c15342b786ae18ec0eb854f08422d6407280110dca10041ef846309b21db2022c1bf0c76010c022826883af075c1408210855f032c03c841d1b7d0a8607a81bf0c760c240218bab01ee) (ReplayFast.packedGroup 6 0x7d421c8d12856b0a2c62340a19b6a0ad405081be814b029403c42b5856a0abc70040d78e7605bc39c403381ae00ca15cc751012107960c4876b07bd077e142838f07b90336180897b019a1c544ba40cd860225ec65a8cb3070203346e3870d130503366598cb507020b0c4b882e312ae351c06681e51d3e323c15c80090406077c75d842717ce17ea0f2c229045632cc18082c312f6079403a82f2860325c41718957196a32cc1618025197e25d41c080cd004a32cc65a8971197e25d41c08d47060a0c1c6be811b115e0c02183c025130a32d465f897506961c2c4c14305996a009465f89751966351c18286e90dcd0c163b08570860330dc6268eba819b033415d42f1804a0bc217ec70d12f50bce388898485e31c2c4c242ef8312149c2ec42ed95f624b460a800885a70304169837917390b560b78044855f166c15742bd8c5a28d215bc4c300890abe2ce8008854f004c661421f843e2842152c6930d2a0022151cb871a3506de04081b68543196425e865c8537196432f8497090109fe39c873b183605bc004426d89fa140c2bc890084d30e4c6f54167864e0c840b383a2817b217c55580bc84bb0e6c1cc8008833b133c0ce425584560c9a126c391071e002204cc1010131064635081911b9508d624b8b8f0469092e35186a5001109261c28008848b20d409b407d80fa1baa120c5170a22108c29942218c3a27e203dcd5f05dd01e603c807a80fb03bc110407b80fa01ec00442358c9e17ea10fc2091366286c10f8c79048208d44f2421f8412087a120c6ef143508d616b8e31000625ba08ac1150a8d087e50d89b3145e2762104c1d90c6a2a92101c69b0d320022100cb17141d07f6310897a83f7276401289cc83231bcc32f40d58086335406a8ba302c606420f6c5ab0b5200220f4c30915c5078656f800883a30c140e7c7690e1106fe1cf8008836f020c1d141b1899e332a0d7c7510fbe2bec576800a833b05ec2df418b84920a4a0a1c54d156500561468641185500260058009042d002e0058014821f300c2f94031835207c200ac6e11ce5002e012893d0dc21c344a640098dde00240a1864c80131bac30382c3001a002c004803104ba00543468a2d0c32062c55f880e802b0b0c006800b001200c412e810f101e375430e8014821f0034005800919620b5408782ed1101050e006800b00121bbc51782e705ba050c440419b88da14da0bbc06104461b0a0afc40f173222720aac88d1112082a09bc0f109dd04a628f84230c6e143c080809902da144a085c7690a4a2e22084c7a50296127c1f4851d00cd03e649d802512a503de2c18579136600944d340f59932153a079c90113cd03c61fb89e281bb024c07840cf8cca2f62065c409081a290205ac81f13fa153450340a38c72042204dc16d00890086021830903ae026c29085270041026e2338f21083a3512010c09b00860c240eb8003006a09740bf8021050e0edc12583de8043000c0db83b70772010c18481d7006a09741c2822d02d605fc07f80a702ce05bc1c8809b18a2076401b80b50042052420e85fb0342118c33f854507de32bc1b28b1f014502d6053816702de0d9403380b7002202d436186e6816b19fc2fc81a108c612845a787290a8a055465780a31556078201ac211041e0a1c0db402184ba008401a40a3913e1cbc50d8e310ddd026e01b80430612075c00183c7079208441db825d1e4205ac1c283910a56149c07f819d0eda06dc03080b717aa118c2fc86c2806f010c18481d7051a37541db825d02fe00dc1268241049607f47908b390bf2112c13540378086000c14683091baa0edc0e981b680430c2405880dc80070c240218021016a026c31d81d71756028c0338003051a37541db80cb04ba05fc07f80b3006e107452240cb89be09a434c84a10db1000e021809b0c760c240eb8003016603746208008800702d4051806701360c24021863b1756000c29580cf019610746e840cf87f63742065c09b0612010c31d8bab000614ac6e880030086026c31d852703420bc2051c09b0c7605da04dc6e50135027e3a5839107b1026e001852b016a0084184809b014e312c0bf809f0146032c1468925019e03cc052829101ea04a458581cf013903d609189188197000c2958a1f01ea000c2958244813f000c295809f0147181c065409f80420c2404d80a7189605fc05a82010086000c295809f035e03dc108828d0502287c75883fb0146003207bc0210612026c0538c4b02fe02d41008043006a0fec07b837f0147106405140f7800614ac29380210612026c0538c4b02fe027c0fd80cf01e602d41008acb07ae02743b6826f09be19c436c40f3800614842938021162a0274041826f04da01143a140cf8136029c04f81fb00420c24625817f016a0804001852b0a42149c1dd83d115960274041826f008a316409b409f80420c2462582a7079a0eda04dc02100860c2404d817101fe02cc001852b019e101404f815f016a0c241468641124a00dc1db80131489027e04d8171000614ac0108025162a09141468641013d033e04d8171000614ac29085270042033c0128b1501ee027c1468a1f02aa0a44375855913f603cc4f740f78c0e19040aa86eb13f627bc61480f38af22ca204fc09f0139033e29085270a5603ca04dc0030a42149c295802101361014228844b019e)))) (q (q (q (ReplayFast.packedGroup 6 0x182c44241258d3201ea00ac007123e0a3400a8933008e1bac303861716b2250a07ec0fd020b2ef44a340898cfe001c48f8089011e1a044a181d90c0a2c24202863b088224ca07ec2c301fa248c16e892f000e247c146876b03d20ee45f3826481fb003c3758007123e181c082861d128d003e63c8932800f003c4a5806900d60134036804b009e001c44286190dd5003e007808d8dc2253a007c0e9001e251c034806b009a01b4025804f000e221430a808d011e06a43318ae51ac21b02007c0070112022c007892f01d200ec49d855301fa24cc3ee891b05be02b406e40fd80d201ac026806d0096013c00388850c1e3662007c0e900d201ac026806d0096013c003888503d60a5416c833b024a20043e5860f04b5001e003800f0dc61bac4a5400f8c4a252c371800784be253c046808f000e251c33186210d82097c4a78923000e251c31086631aca21f2003c23503e6248c12f894f060607ac55280fd0376067c0f181ef000e24bc19d8242800f097c4a7870f12560e046be8cb11296001c17c8767161604f400742438f9a200c16c8124846b07cc491824306062a94379825f129e32c44a580070e1a24ea0f9c68f1246097c4a7830303e608d41a381ee846b0cac046808b0f9a1c3c401892b116620141b28349125e0b641d741f386061a3c12f894f0e1e24ac1938a930cb222bc08d823483df06a4046808903de07cc16c82e105be189c497894b12361f74499425f84be0a3e370894a84bf097c17086e51245097e12f8ad9128d097e18181eb0dc2252c31281b30ec2336449741b38d1e19bc32c86570dae1b540d9825f0962124414780091152019c394813f15120e92181c30317ce252a181c607011a022404780e90c6218dc37081a9128e24cc4a7866307ee337c432886710be208c3e8887b087a07cc35e84050f09079618181e4888b02e4222445188fe313472a8a3a843f02e450d8445043e1baa132c18903ca136c63d86dd18fa1e9413243d18ea6288415287df07a1113e31a8c3a889b009447f444b82422a22224c63500bd111e264857b0b71111650b8bbd14350fae23b8f0086d327641f58a1a828f15fc1b441158296051c08a847f0149087634a8659043a379a21cc70b13f9074629281d0817302e421ac719073d10c64028254873f0e7c48c442f8dc2109e1cf8e9887270c841ca83930011109673f8008873f001c5e74379881e2e942c786f9073e0efc3a14213972a084c1bc441b8166029220cc751081f1cec5cf8738881b12fc5ca415b8bf610ac288874302d6056a204c83509e1100600383fd8e1e078210fc6e91942182c10f43eb874e1bac58b8a2f1ade187450889b30412285a198c33102422a321f4c63b16ad07ee2bc858303f50e6639c873b073207b21f2c6850d050d161a28025191223e401143df8e761ce41cc82ae865f18e458441418d3a0cbc39e410580860504271852718e611a41f380b31c9e04121e8c2af0e710ef631a81d90bfd080e0ec8c990c66309c567816b0012080c1318283077a113c36c43c58eaa3b4a1ddc5a30b3e002204cc5130a1e034c04c43b987120e2c0044127855e1cfa048c7550d2e0242007c12702ca003a093ce9702ca049a126c7550d221cec39c8657097609321d2c68f154a06cc37943a18c6a0a3461d86d90ed6054a0f4c1890ed607a21bfc24d03da1cf20e7c2f9039d0b5625d82d4868f06ec55242e58b12290a049c4f3012603b2151c0bb0a0d0786370818681af035c0c3c9c5074a3a6206bc6e11386035c4da86e513120b7417286ec81af035c3b18187138e26ec2b08e850e5222a41ae8477054639fc40641878ec60dfa06bc6e50dc226244e180d7175a267a06bc0d70dc2270c33b82050ec61b944c487f7030e07844e389bb1d0a0a8c658880d109e25d206bc3b9136a2ccc1a340a181421a443378a7716a6035c1d042e58c0e18743058623138226fc4db875f0cde2caa13cc61f07ee199c13c82e510f62e021dcc6e113850ede05380a487630e3439d866b056d0e9601288f8843308640cc438f833e196206ac2fb0a4203520f3c04305f6056631d815903cd07863a481e1125a0abc39e437f94422b745c543798e8a1cea06ec0dd09e10dce50384cf1429071e77c81c685e718242d942cd8c4e0bca03ec6e900f9064635081908153182405441238d1e22fa08bc609059901e608b8078823b047403c40b1816201e2059c0b300f102de09180788023004405b41278022049a007c00f024d039600780e486e3258c386896c86d315342ee436793fa281c2bc89f086a327346b8896280171d443ef87390e7a1a9c1c8800a83c324b41cf81e0868b1d3c1a2839b073207821a2c74f0e7a1cec35482ae8687056404a434181d22662151ca3b0545046608c8078867b2eb44d8433194ae0bfe797800885272f8c6ba8a94812b0254004419191ba0642130ca150e1a2f1c01289f883431b8450a81a1004a11220c6c2ff0a46335451b818d11fa09820c6c523146e10ac66a816f031909866bf850d0ad5084e0b7815a83431b845e3418b8426083c44482610526062c032865d171e0682153c2a7006903de4d480f713490cbe1cd8008863b0a2c1218ce6863716a44aa43178d4e1aa4004419d963a0672183c40f1af22da2182c56911510c06611800885e71fa443787cd0fca217c0e1861b0352) (ReplayFast.packedGroup 6 0x32e400186e513060bc400182fc805300a4487802f11be00b458988f2805b00b44858029177a243a016c029121e00bc46f802d11c600ec4838b210dde31e447382d711ee23ac0ec8c9900f500be014890f005e2ef4485402f8052243c06f803b120e00b447186350052243c02186ef005e23cc001828d11ce2d6404a402f8076241c31a8029121e0b7416888e711d6076457f836d19323a72016c02d00521894487402d80520302015c63b0846148404c402980f200a45938256805300ec483804711ee18dc014802b0f6200b4479802f021607442928b3d11c6239c0e788df0fde02b4076402f805a23cc418803b120e011c47b8903085e0094371875111fe239c6b988df061a341a016c07911f600b4015806d11d6022448186e311ce0b1415887eb0f8200ac01785051b0a160c045408980da23ac03c8345122e03a401680590fd61f0412b406d81120d140364089920603a43e3888f106200ec483802d0052028c37088e3122607d42ac8e170bb60eca023c07911f600a4017804711be0fdc04489031a7e210c410843f0c4e187c4718363121502261fb807911f600ac01786e11226385c4188b2709fe3404044808b889a245a023c08b058610dc073804700f200ec48386e311ce0b6c16f82c911e6238c475863903b20a9a045c02900560fdc04980ad011501e601d890700ba238c01d8907025223dc313807911be1b8c47382df1a861f2442f8de280f300ec483808f025223dc01680290056063429186e311d6239c04688e3058e01e2046c63906d501e631381a915e500ee03c85e9007623fc370808c81c31cec39c8b5303d9037e63c88f681831bac4874095859623aa047c08f00db01b448b408f804a1d1447f808d8e1a244a045c6e311cd02262c5857901720d144814079962e243a036c70b0dc2244a034c1190149017e47c886880b70e6c19083230092055c02d839b02261fdc32b8691187e1fd202dc39b06460c840248c37023a044c3fb865702ae1cf43a487450d2219fc111806702ca30fc012807f0102284c4fd8a0d140a1c8c50f805b07ce0fec65589e1036227ba02dca05094a0fb42758b47080a30344f740498456088c08e811308ea019a00bc7610cde1b843728999002e017c03687290092195c32e82a50112202c03c844b063a016c0cb8b4680931b84337824d178a1d8433786e10dca266400b805f00da1ca440585671c9a087403c8539051600245a2844b168e016a00bc7610cde01a4347865700921ca424a801718ea202c2b084e51a95005e337868f0cae1d840248729092a1b8403483a1130219644f086e513322e3c3028017033e099c4b581e3191e085c23d84b11c9e352c69586f2809301a4347866f0cae0e8402486e1130219644f087610dca26641a588a906ba0d7c379847508e6124436d8605050a0f2c1e68017085a08b4004896b010e034c07f405f8dc21d84337806d0e52022402f85651016158415a40898dc219bc1268bc480f31d84370805f1a22202a034c68f00d101b637088a90696270c036871519b501b62b286d080d7190461d40698ec218cc3378c3b03650176217804b83ba18e401283450d4210642fd85fd080a074c034806d00d60c3c03c805d0dc60224025888d0d0e1962044c025068a23e405a89f106ce03c42e1405d80d618e4350830f00f2068403681dd08320cbc2fe81d300d20d1401280e90dc6103c37b808900ba278c4f88a0713fa0dcc665405d804a017438689e680bb009405a86a10bfa06ec2fd8405011615dc07b8c3f0cc60d941cd800900ba037c32f831f011a029c05280bb0a0620cc159408d82e607ec18c408b89fa20fc42188911042038419d8dd28113010c04a804b1e42223445940798e9a103a039c6e3132101ae1a286390d42106419785fb080a17f40dd81dd00d201b4012837100e61c3403589cd059e269a039c9f113ae0d9c4d880c1059e2432036c5fb081a084a035c70d1ab6279c07989a7121209b2034c6a103da2c1437b815a8097010c0c54041800e00646948040800f012c003870b129d001e003828e8097001c4a5804b0119013e3a6804d8d2e103a025c70d01f1005614683091249003e03c8066800f1bbc00a8947001e24bc168892700da01ac034804f0096013407e80070412247a00ac00f125e0b7449182d1124e0ba448d8007123e01b40358069009e012c026801500e624da00ac105001e24bc1688927002a24fc045808f0b0616f442b861d01110416007892f05a2249c16e8923002a24fc003891f00da01ac034804f0116012c047804d01f2049449b85790b7a21544208d8501762bfc0824125801e24bc16e892305a2249c174891b000e247c036806b00d2013c025804d00e701cc0ec8105945a2212044cbf310420222007c00f020902260448d40801f003c49182e312360b2c4938007123e0a34161806d00d601a4027804b009a31e4499804307d203f658b8884801f001c48f828d0586003c48d82d7124e2c5c4a181d900f618d45ab8c99008d003e003891f0006003a00ac2c3000e247c00a892705960b5c1688923123624bc0c480fd051a07a40f2835706b6253c092870b12a50496270876b03be0e4415780090baa128c1e240fd800e247c0018933179a251a00ac0fd12360b8c1748923125e0414003891f00da01ac034804f0096013400a86eb024a)) (q (ReplayFast.packedGroup 6 0x335c37540038016287403f89b1179e286474c808301f611f42a48593140e02044f88a571c9a383c53f814b0cc2333408a8ae90176038c68086ef107e0b2c42f899b16da000c4f1411580162f3c52b8e4d028a05240a58e0f00fe26c4224808308fa152474c8a19199a02945748c97051a057463e86ef07860b5c625896c80ff082403f8a0e81f70eec325407f80160a22023c00b0412283c50c807f072a04840dc832317c635a42bb859702da0eec0d3811513e2346c4578067093e126c02386ef09fa0b0c42182bf10de06ec32b867f0be9011e0058449080a3b54470804708c6029407d853082cf009401440b582f206c2042c0b50109058618b8dfc82b707844e140b98172286a09bca670cba19640b384bd072500a601481371321050618b8656805300a44fd8141166627320a0c16113ee00a44fd81371322063c0a082e112f607643758d4f0772088464c815a831f00a44fd813713222eb44d3416986961d2c1c3818f0e760adc0b48a7a83371d2c04acafb0fbe0dfa01ec03d012a1e3a0c6c27102de130c0044127801e195a024c76b0e7e0aac093400f8452088c024800908e611ec00741818706092209bc1370dca27f209bc02913f604dc377415b98f2276a09bc02913f604dc65c897a826f060401489fb026e188c11089db031a056c4d3418d805227ec16882d7139a000c4b14181932200a44fd82cb134e0b844bd82dd139a05844fb877f0e1627fa0b0c029162e27ea0adc02913f61894305897b041227da0a0c0290dde27ea09bc0290dd627ea08ec19b0e2d041e114800881f328644d88af112d9028e5fe869715a20ef425f81be803b072c1b782ac8033006400e81f88017028c00540f1861231fa074c18101a2041a06cc1a9099502d65ba81ec810b02d40428742816b1aac3568161001102160df842b1b4e145a027c54d033a2e4a005c6e100150136169815a80970474191400b8016109a011c4d100aa20ba005c0230096002c02686a106f2009435085fd0bf6108420e829b04ce100a026c00b0c6e008a005c04d0016013c011404d868a278c02689f1004a0d9c005874d0c0e18fc3188983141e3b541838bf9038619fc4d88a8f03a600ba026c00b0d22002c0d7804d141e275c3a689e3068a2a3c18d873b073207b40df826313622fd431f898301b20b3448a404d8e9a18c4026400b8282283c50a89e30016187c1a2896d06e6009405a813701e220dc4108ce301f1002e50a89e3068a281c01280e913ae1d4405a8141141e04dc41b8821150a101400586a117520ae40428f1a828317a401140e9804603a407cc04b130503a64f18345140e009405a8a1506e600a40f5862d01d2370c2dc89f10aee063409b80f1106e2fcc4108a53057a10ec330867f080a372c61f838f1b5d03a61228854814710043868028811b274c16889ac80e73a54221405d841e091c1084029997a03a41fe80f900ba002c3a8807313f200a44bd831505721a844fb81cf0146269a042c4bb0321017607c83450e3202d402e89cd00e627e43318895076603a202ec07313f2198c02e802912f635940744073805225ec371899100e6273416c81a90dc227f407c874d0d222cb439d870f03c2306c13f8397096a269c6a880850c621f5c4fb8a55038101ce37089fd01f2025c1fe405d805207f44fc80f912f61d34303860f009a27da014c6e10052079405a402980e602344e681ef0172077c4b1805d18a2276c1fb81dd13fa05044f384ef10622c9c38781e10052063a0a0c08d139a07bc0f4408d83be258c02e8c5113b607744fe81410a461edc04681e2828307744fe833b03de02e40ef896300ba31444ed83f713ce13bc4188835164e22546e9870f13f20504014c04b0aee00a20f7c1dd0871017602e89f90e9a03e60ee8bce80bb07744fe866300ba27dc38580b90ea2273407483b3112a218441a8ae50b9203e427841e5868a07920efc1df01d107a60d780b883c727e41d689f683bf039c37089fd03be078c195833503c207a41a2839e83d30c2c0f28751070e30c41ec41e5886a27f20f1c6e113fa077c18588390592269c3708bcf005e0d143a882b91b220bb41df82b683bf039c38580b9068a0d444fa41dd8dd2336a0a0c1e110ee050439c41d3872e1cec261846f06b205b40b4882483a31cec16a8656839f06bc1a283b0811f023c3e181cc838f22a46f841c183862a0c6dc836514ea02e20c5cc5b031506fe1ce81be836305d407e41a782420c8c6b4847717c6045403341a1816e151a0cfca0513de3a342bc802513f5065e6598981038226ba014c9f716d2276a003c029000e0f92067c007019d02f601480070179032e01480070195062e00380290bcd062601480071b11061e00382f2800300a4003800082e7001c0148432826300a4098415b800e09da09ec029000e34e2099c007038d04a6003827c824b00a4003875c8233001c0d3410b800e0a5a082c0070e0d03f601480070b8103e600380290d6903de003855c81e7001c0148c5681db001c014813281bf001c62440c18052001c18940a38052001c0fb40998052329204ac0290ef1024e0148007147d023e01480070f41022e00380290f3901c6014800700e10226003877c80ab001c02a407b800e1e5a03cc0070f2901b6003879280bf0a9445f40478c82117a01dc63b068500be02f8186805b) (ReplayFast.packedGroup 6 0x10a2008c1df0586002c008816700061d2c3fb8057030a0f641c381e98e2a056a008c00b03be047c00887130e22056c3fb8057029b06140cb80b1823609540a680b102c600a20e0c1c1001107961af80f083c7058408a4015802a049c63c806883c31e6c188409d8a420c440698043040e027400482870d8a107c033849908cd0056034801503bf2ef411d403782da195a00ac00b01fe01a4199801505861904021828d03be2dba00ac0150c820a34137809d0d3200da0efc0430c8209ac26c803713562c5c03441dd823600a20edc29505c203320ecccf90645074e0b7811483a302dc0ce416582ca0b0209ac13501ed073e164802e838f020c3c380808383048419141bf8ec23bb2071c083005e038c05d8406831306240b580088373104c1f985c2836f18bc006899683631aec24386be835f05e40d3c16d02290686293804308c2137426b815519f20e4a08cc58302310096175802481471d1c051419f8a6a15ba014c547005106762a18028816f02dc01441978ace00a20c7c53d0051046e08d802882430484014418d8aca00a20c4c5a3005105f62cb802882f3164c01441738b2200a20b7c561005105b623e802882d7167c014416388fe00a20b0c47700510496358801282331a04092404d8b06013200cc019023105760b98cf082b3189c6cc40218c7600820a5c2f70601051603281c6806f18ec01b401f803e0622075c38901d504e62a68b92801f08ac007408d811a017a093c9a3008d047e71880b8819b0334048405d8086149c07481d90086017207accb500160b0c07a82dd05c6257c58b89d1023e274c09c804302b1047e0058cb501ea0b7458b811e822b150401440f5996a002c161898b05d225640a2812718f22634021811500bb18ec567805d050603d20a2ccb50016076408a4127822a002c16e82e912b2034465a82c3159d047e10489d0822b2c5c793405d83b20fa402e8db7184d042602f8083005a241402341018e26056a005c00b067d03fe005819681f7002c11740f98016067a077c00b06d1038e005824081c3002c11240db8016036a059c00b01dd02ae0058f06814f002c75940a580161ea2050c00b1c71026e00583f4812f002c69b409180162602041c00b1409020600589d480ff002c3b84069801626ba02fc00b142501260058a18808f002c4f04033801627ba017c00b12d500b60058a0c804f002c32240138016287a006c0030cde1d1c006869114ba03840e8400d8d221d4c39d83d10ea6003412e80a1000500363488df68007002c00180290e1a2f3c00686a1052100360058003179e00a43868a19005e00343758b17002631e466b823d141e0b0c4f1809704060f02012c1270cb1004e00580290e1a017a006c00b001a000c014870d047d00360058671000600a43868a19005e2f3c00683970e761b34100800b00062f3c0178dab055200a43868a19174a009c080817d180a0d340ab400d8016000c014870d143200bc5e789b1001a024408f400d8016000c014870d1432283c30589b1115e00bc5e78ac9130600343aa838706920a340248e82801b30944eb4003804a3a640018121001a02dc11580130cbe22cc175865308fa060476783a28027009474c800302420a941308bbd0023002c71f400d804a087c385802d0007009400180470021000e0128e9900260034191832704aa088c19880690066000a034c16f02d6152467680a480670094023400d804a011c0058013004a3a6450c800d13ae01a417482dd05a225b44cd89b100fe00cc20d400d8026009474c8cfb08ee2a540064033804a3a64009807f04d200cc004800314ad01fe54a8be308fa3b3a034c00b00bf1bbc50c4013804a3a6400984770caa0c9c1a6800b0dcd004e2a480251d32004c2618293034228ec0c6832904520eec04d80a50106011e385821e8027088c193824f0cb9004623f80110a8d000e00880251d32000c05b853d1529000e00580251d32004450c801300c6052c0a48f2f199a09540348003001206dc4eb8e4f162625b2009c0251d32004c11584308027002c0128011143200344eb8b1312da020c0528e4f03b500460128e9908fe0044005805f13e211fc009854b004a3a6450e8a19001a2b044eb857700fe05bc2cb816302da281c589832312da1e94084865707da19fc2028b290dde02ac05382c305ce26c407f8983008e010c03e407f9582004c0128e9900fe3bdc51d80b3008901fe15b8a3b1d7e1144111824f04e20c9202fc47f0026009474c802d001a2b042d183bb045209a473f865f0f4a0584192402d88fe009474c80118236048402f800b047d00360128e990022000c52b854703020faa001c00b004a3a6450c800d00fe06041c0838515ae000c4d880e3142a1bbc1658bcd133600b44f1407f8016009474c8a191496266c590896d1c9e0cf2006c0251d3211fc56080b302da060407c800c80230204008807e81f308a473f84a3161d01fe0058081004a3a6450c80a50166060452586ef00fe1baa059cac1004a000c2c98d8b1be500460128e990292020c5608011149606040c6859306c1020e0058a191d321bbc375807f016625b407c82e913ae0e04525407f80163a6450c899b05ba32c416589d7019a26c40ff807f141e184450a40818016009474c8a190a8e11dc1988cfb069a275c599899a8007002c50c86930006))) (q (q (ReplayFast.packedGroup 6 0x21ac2f58b0d080a06ec0d08b5b03a607740bc87f71d550146255871110be1f64028407182de094c047868a80a302a416282c300e2022c08a87c5105a014419c80af09a20a7c0d181a5039a2c34436887d0d7e09cc1d5820b0e5e0754047c577034e0022029c71100e600b4029858d082a2fe2029c01b0e2201cc01684370b621c6407b87e50ffe21ac43d8b0d0f1a042c029837504ea096409783370045014e2558711086e16c404580530e5e0d94631809d10ce1f8467480cf0f721aec088808e813b022c416816f086e16c4054811500a204ac26887f700ce1afc26e8161094a09ec1f7808f032a178a029c08b0e5a045c04e80e500a620dc5438114822f33a4558812c81ef12ac388885f15561f640548ce9022a09d4011887d10da1e3407b83f90cca177a07bc0f71a1204ca011c1b100450456049808b00f2033c1fc85c881eb023402f868101ae00b2046c6e501ea1bba02ec6ef13a60b0c04682e900ba25a2088c3a911750276416809c81e303c403e80b781721c44389815b022201960b7806500ea05cc0ce81a702c60d4c1118121001202dc1908271044d044633b871100e903fe38880b881e301f4023803301b6017c05c801b0b621c64078802d0d021c445918b3b10d6199c3328aab09de04d427940f180fa02e405880d78e2201ce0b7807281371eb4045836f019101ce06b817700e6021c0be809a81af1a9435180d70195039e07e80cf0d750396067813081af05f4004402380461afa039c16f019605dc03940cb8d4a1a8c05fc00902420672058c71301ad0276067809c813f0fe42a8409d89a203f4360409b82f20d5408d82fe810f1fdc0f2407582e601ce0b781d302c2058c67c806703a2046c12a406582e6074a024c0bf005d007608b8a310039002e0db81670586002c16c809b00e900f623a8656807305840ef8028804f068c61a40218e2a035a008c67f00be1a040f7802c8017049c00580110e1a005c02440158016004409380170005004600181cf01fe005402181270022002c161803d11520084394874b023e1c44013809d014202c40338f0f04460a840c04021807a002c07f81cf0022005416180390042047a01cc8a90072059c3a5819f01e201840c281490502027c1ec8c6d189600241c3852101ca08b415040218e22002c07f803d032e019c143872b1152073c00880150072010c09382c3035a008405080e700c70a8401a4021808618ec0eb80370f7a0024010821a807b073c00a80ff00c6002c008863b00e61d2c08f804305861c44032800502c200f2031c0cb001601cc3a5811f024e03fc0e78011002a00e404180630aee15f40f14063824e032c00580730e96047c0e780ff002a010c00882c3010e1c44088806307f6124c22c809d18ba0c44050834f0e6504463a581611a750276005874b024e03fc16183c907a6039c6e380a080c7018c021809d07920f4c0738dc70201039e0888f1e813b148402181e0810f021c00580730e96047c093805f005a1a04032806301fe073c00a8043058604945b783c7079e0f4c04e803317f202842028323186e36fc05b4087801601cc3a5808681971c8c039c073031a018c09381e90016004455c80878e22047a039c00b00221ca41a5806500c603fc0e7801500860b0c065849300e625cc32e8bbf0222021c107820b08b20f34636407381fe073c00880728197004406584a5024e002c394834b02b61c540b040cb801603fc0e78011002a00e438284d5019605fc21240cb802a002c07f81cf002200e438280650586032c394834b00ca018c02189730cba2efc088808708ba083a065c00b01fe073c008801500721c14394834b00e7010c161863b007b25cc32e86f3041d00e63b181ed060a0bbc26e88a8802b072c08f8711002900d61118e550302063c5874015824e00540e5811f000600440058027820200161a581ef000a1a8c0c081c0802b072c08f8003024e011c02f8341003600440e780e7002a03fc0f5800b058600b4013876301061c4c0ad834b007a057c0198a67006a15340c48115033a05b43578024806b133c34083a7007200d4482885504e62ecc2df85770afa05c408a83d502da060201ec613024e0d0400d8011039e039c00a80ff03d6002c1d3854b006a21545d9857d032e06340338223028a068c46340358d02184c2678039046e241441a875910da102468487a3015e00d424583f1007a110a01cc6810c2621f4441883510da21646848bb30b12032a01ac1170251009e09381cb023e000c005802706960402013c1cb023e049c080812700be011c00580ff039e004400181ed0106133c394854b0396047c01686810c260b0c01380db03e60604150811104562234106803504e600e4039810883e7017c0238083099e0f641eb817104e616fc43f81088397000c00881cf00160b0c3a581cb070e2ae41a58c528397059c09381e881971e8c2f685eb0396032a0f7c00505d6195c0b6816302c206040048cfb009500de351803683cb079432b41ed8ec63bf43948287040907960b0806683bf04841528024824f077c07f80150596002c1618127000618a459a4127802a0b2c00581e5133622a45f3800b0ec203fc1468679024d079600a82cb036e2e32093cc79024d00460e7800b01fe0044001828d0cf61d840f241cf802a0ccc0e7834080af153428084f10176) (ReplayFast.packedGroup 6 0x2ec266839705760b0407e82fb037600c4048401d8002059c37281b7011a020402c80830016017c00980190a9a2aac3ec80651a1213bc05e80c10cc20a64195832d02b62c1c6ae805b001e050200cc02d0a9a006c0348015003a01bc00c8853028e111c045802b00da045455a809e805702a4554805c803301bc00e801b10be2aac0ae80bd01523424277832d019e007c06087d303920862005c001011a016404180810dca06dc2f480190016005404b82db019a00bc05181e7008900660008059011a1b940db800d02ce020c2a6808100be00ec3d987c90fca1ffc41f885310f600ac042803301f229446e18d9b0032011c01781e701f50066041805f0a9a111c0408147003600cc07c8dc31b3625e42dd8047005e133405a81e7012206a40fc801903e200fc04582590f1e0cdc03c402b80be17a40b380830a9a0204037804b0c0e02cc07d861f008600ac01780e30aee071a021c0830a9a01a40378447028e006c01980f9173a25e46c284fd005e131c26680c5080a010c23183ef09de20c441d88090fc2017403d806d10321eec20b871507c6043429b406f815e0ce4678404b80d2020c02f81670a9a111c0a3806f009501c61fb8159099e09e4118406f8bd2006c39586a10316338409e80e7008e022c681836f0e35012e034808300be059c2a68447028e17a400d872b006603e45ce89791b0a13f426680c5080a372c0c581bb01ce026c46d403b80be17a40b380830a9a020400d8aab0fb2019404f8d7302723424277802f008e03041f9803b0552079c04880fb04f6037c3c787af102e021401f803301f207e43e387cf164e21640a384470192105c27f403b81821f6442f806900ba01dc00f832b065a064c0ad806f0bc2181c07d86a1007617ec1cd841d009501be33086a10cb208540cc81bb037a17f431d809080b30004010c16700b2008202ec1ab066e01da02cc7491b020f7c1578be1062d0116006805f02ce153402380db01c204e42678279106e2aac41a882110a62a1422185bf080a2e140c8866508d6123a01cc8351082015a014c15700890006000808d01fd009601281d88003000404680b9007200a40804039811a02e408080010cde00e4000866f03be01640ec8b5315d1016633781df19f2364c01140298cde077c0148039831a00e2014c26919f20c8c193839504460024033816d032e0772011c053033a065c033400181de1c44014808d01420004011807f00e6016467c8071032e0774327872880b319d40b0805302d63aaa029c18d03c500a60468001005a004c03a805f0046020c040801b00fe03bc01980f917f21b94209841506822944389811902b62184054805d182600a445188a5114e2fcc42c878900a60ddc1ba811480a7017c00d8081023221b458681bb1082340405d83410fce042c034815f008e1c44029802f00b20b0c04b82bf012202ac021816d034e05540cb83fe80b304644208d01106a32ec43080a910da01640ba82e501860ed435b80f280b303f409983b50d7e16dc68440539a420412014c4ab0d160452000c08d00be008c041808100fe03bc37280a5068222843da87590e220174352824b018e008c077808d00360204041805f00ea0294450884111462fcc03f805d0496053c01988a510b2023c46988351976034c388871302b6340405d809d014e1f6c45387890dca0d0400a823300a6205403480c50fce016427e81210bd2000403781c504b2105c00f832b07c213cc12a83b68003008c047808d0102020c02f80a5114a216400d80ef0e221c4c0ad807f00ba22844208033013a029c3ed88a70f121b941a080150466014c3f3806900b213f441a8cbb11a6092c090814f0d4a026404585b90822152c00080cb005222ec574865518a9034e30f840b0279031e0c480c701c5027612586a3024202ac04e40c781a6094428b8103008d02960468075004601fc077808f0e5e1c4c1b2815b0e22017435286a30012048404ec323065233e432a818d0051023e0468023010601fc07785770afa1c4c02e815b0196065c0c680718fee33e4038806680eb008c077807f011a19fc02ec7110e26056c0bb805c80e705dc043819706aa046c0ce8f2f03110176043819706aa046c0ee8edf0e51014e469806d0aae1efa011c05d017202c4011805d00a602e2038c223026d017602e86e5116d0176011805d0dca1d7c1048ce5036501962aa81b480bb008c02880b90162014e388866f0ebe05bc01c8f1280a31b94013c0150ddd008e01380b90162009c05c80230e2201d433b80648047111401180b0809318ec063402781e21fd437580fb0c3a0172011c0f1011a006c040805f006603d4372834100a2228445188a710c21f9c4368bf30f12035c009802d0bd62c343c684d3080a06ec085806900460d0404082c305b6025c0178091008606840aa83ef16b6177c330865c8047006c019886d005a1e3404083410fce134c085806900be2c340dd85eb080a218405488410fb610dc2d8805319d20454011827304f6024402482fb00860684013820a80930124019405386ea09d409786bb0cce008a028c34100be020400d80f10e2201cc009802d00a60b0c16d80a5012e00bc0488527008603a402884a70b1a134c20a80ab001221c461687c105450146078871105860294293804301d201c404b8073002605bc21b85b100a2)) (q (ReplayFast.packedGroup 5 0x1c65f898903b61bba00ec001002e00260058007012200743728341035200045f2874b071a1cec26181670106001c048892d029600bc2a682df1565001e00380510045001e003800105ea0a343b08009054a0e2c78483dc801300243378001051a1d8436d806b02a63672011c001002e001e00580230002001c05c8167004200a60b481e8800f1cac00580290e22001c05040298e22004c00c80b08047008c014802b0002005c1ed86ea8057000414686410ec219e4454866f00d629941528b4519ce2d1a004c0010cde0a343b082f501d600ac152800909b63832015c18307160f72014c02300021d84347866f089d008e372800b0046008405b40238002066c00ac015003b002c011401580160d040148091035202e4041805f003600041d38719002a01a465f801d005a070c0768b0d10d621c4439885f0fb221643f680a901b20a7454182b1015e13b43968150803b002c05c80a10e220072011c0b90e22008c0804029801602e438880070201002e3728bbd132e002c4bf81db10e9002e000805100521fd417b800a80531b945de813a804b00041c08dc6804700041c0889318c6371c114800f0242046c00487f700ce195c2618052800b1fdc0028000803f00041a5814c800f00041a5801f000e299c012818902ae0adc0118177010d00960d380be804700041a5806102360774011816d0051001e00f80010e421fdc4c7800703ba05b4004401f8002065c0c687f700ce088c031401d800200740cb818d0e4e019c01b8034803b00040028721000e092c039401980021d8c0c08c631b8e08140038106802705bc0d7400b809201f2003c00106960e14394832302261fda000c001001a0234005802d0002059c02c80830a9a020437281b70e561c6402f80130032010400382c3012e0b6c066802f003a207441f885310d6007c06a8047099e01c42df401f810615342238147005a010400d803301f22da40dc8a510b76011c0b88057007220dc4258a870152015404481331052343438a811c803b023400086e5036e020400382db005e0b0c0b380590106002c02f8013003200b42a6885f155602a40328d0909de02f400f866103261c540ad8397057603447278317007a0092003c00102ce1b940db808d01020164041800b00be004c00c854d003a1f243ff883f10a621ec015806f0106017c0b3854d088e02040a3802d0082006c07e803b006201ec03c802f0f22001c09e8109007e035404881a903f1010633283f90e3e027a01dc0a903560cdc60740318a9a05ec0568143009e037411c81a9008100ae04181670a9a111c0a3801b006603e438a8d9b14a236144bc815b005e) (ReplayFast.packedGroup 3 0xc3728001000e0014009800b0032008405880b8800f0014000800b004203fa000c001000a1d8c1e88017001200340008017000e181c0d9897c8013001c0ed80091339003600086ed002d002600380010586076c2e240058dca0034000800502ce1d2c04a8028800b00341a08083000e024400480690036000405c8017002a017c07d803301f20284026802f0e22007c3fb8005002200b40e18bb1161a043c1bd837d10d610540c38092801b009c004c6e5003a00040048007001a19bc011834b0702224c01281bf186e003c09f8d9d02460a946d981648047))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h42 h44 h50 h58 h59 h61 h64 h117 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u114 := (R u50 Z2541 50)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3616,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z986,Z4141,Z986,Z986⟩,(R (R Z1744 u106 106) u114 114),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 Z312 71),Z3830,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1194,(R Z1900 u69 69),Z2811⟩,⟨⟨Z575,Z3962,Z575,Z575⟩,Z1412,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3095⟩,⟨⟨Z772,Z4045,Z772,Z772⟩,Z1561,Z2387,Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3656,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u117 Z1037 117),Z1778,(R u50 Z2660 50)⟩,⟨⟨(R u65 Z399 65),Z3883,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1295 u58 58),(R u70 Z1950 70),(R u117 Z2843 117)⟩,⟨⟨Z622,Z3982,Z622,Z622⟩,(R (R Z1476 u89 89) u125 125),Z2258,(R u122 Z3195 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4064,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1581,Z2420,Z3385⟩⟩,⟨⟨⟨Z164,Z3719,Z164,Z164⟩,(R u70 Z1089 70),(R Z1824 u44 44),Z2692⟩,⟨⟨Z484,Z3914,Z484,Z484⟩,(R (R Z1374 u89 89) u123 123),(R u71 Z2003 71),(R Z2885 u64 64)⟩,⟨⟨(R u70 Z670 70),Z4000,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1500,(R (R Z2323 u105 105) u125 125),(R Z3262 u123 123)⟩,⟨⟨Z905,Z4086,Z905,Z905⟩,Z1619,Z2462,Z3479⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3778,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),Z1847,Z2753⟩,⟨⟨Z522,Z3944,Z522,Z522⟩,Z1390,Z2051,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z720 71),Z4022,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1532,Z2358,Z3305⟩,⟨⟨Z942,Z4110,Z942,Z942⟩,Z1640,(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z996,Z4146,Z996,Z996⟩,Z1749,(R u50 Z2648 50)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3866,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1202,(R u6 Z1923 6),Z2823⟩,⟨⟨Z579,Z3968,Z579,Z579⟩,Z1418,Z2201,(R Z3103 u123 123)⟩,⟨⟨Z784,Z4049,Z784,Z784⟩,Z1565,Z2392,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u117 Z1045 117),Z1786,Z2664⟩,⟨⟨(R u42 Z431 42),Z3897,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1322,(R u7 Z1965 7),(R u117 Z2847 117)⟩,⟨⟨(R Z630 u69 69),Z3986,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1480 u89 89) u125 125),Z2268,(R Z3208 u125 125)⟩,⟨⟨(R u50 Z860 50),Z4069,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1589,Z2425,Z3403⟩⟩,⟨⟨⟨Z190,Z3733,Z190,Z190⟩,(R u70 Z1099 70),Z1829,(R Z2696 u114 114)⟩,⟨⟨Z495,Z3924,Z495,Z495⟩,Z1378,Z2019,Z2891⟩,⟨⟨(R u70 Z677 70),Z4008,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1510,(R (R Z2328 u105 105) u125 125),Z3293⟩,⟨⟨Z913,Z4090,Z913,Z913⟩,Z1623,Z2473,Z3509⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3784,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1150 71),Z1851,Z2768⟩,⟨⟨Z528,Z3948,Z528,Z528⟩,Z1394,Z2061,Z3052⟩,⟨⟨(R u71 Z727 71),Z4028,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1536,Z2369,Z3309⟩,⟨⟨Z950,Z4124,Z950,Z950⟩,(R u65 Z1673 65),Z2594,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3627,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1002,Z4157,Z1002,Z1002⟩,Z1757,Z2652⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3874,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1212,(R u70 Z1935 70),(R u117 Z2834 117)⟩,⟨⟨(R Z604 u5 5),Z3974,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1422,(R (R Z2219 u105 105) u123 123),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z790,Z4054,Z790,Z790⟩,Z1570,Z2409,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3707,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1063 6),Z1796,Z2678⟩,⟨⟨Z448,Z3902,Z448,Z448⟩,(R (R Z1346 u25 25) u59 59),(R u71 Z1988 71),Z2859⟩,⟨⟨(R u6 Z648 6),Z3990,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1485,(R Z2272 u106 106),Z3245⟩,⟨⟨Z882,Z4075,Z882,Z882⟩,(R Z1609 u64 64),Z2435,Z3432⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3758,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1105,Z1833,(R u117 Z2730 117)⟩,⟨⟨Z506,Z3933,Z506,Z506⟩,Z1382,Z2033,Z2902⟩,⟨⟨(R u7 Z691 7),Z4012,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1514,(R u42 Z2334 42),Z3297⟩,⟨⟨Z926,Z4096,Z926,Z926⟩,Z1629,Z2483,Z3515⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3791,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1156 71),Z1880,(R u117 Z2782 117)⟩,⟨⟨(R Z553 u44 44),Z3952,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1404,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨Z739,Z4032,Z739,Z739⟩,Z1540,(R Z2378 u106 106),Z3315⟩,⟨⟨Z973,Z4130,Z973,Z973⟩,(R u42 Z1698 42),(R (R Z2618 u49 49) u59 59),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3645,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4165,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1773,Z2656⟩,⟨⟨Z368,Z3878,Z368,Z368⟩,(R (R Z1291 u25 25) u58 58),(R u70 Z1944 70),Z2838⟩,⟨⟨Z613,Z3978,Z613,Z613⟩,Z1456,Z2254,Z3158⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4060,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1575,Z2414,Z3376⟩⟩,⟨⟨⟨Z141,Z3713,Z141,Z141⟩,(R u6 Z1074 6),Z1803,Z2682⟩,⟨⟨(R Z473 u106 106),Z3908,(R Z473 u106 106),(R Z473 u106 106)⟩,(R (R Z1370 u89 89) u123 123),(R u71 Z1997 71),(R Z2880 u64 64)⟩,⟨⟨(R u70 Z661 70),Z3996,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1493,Z2304,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z897 u114 114),Z4080,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1615,(R (R Z2456 u44 44) u64 64),Z3439⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3762,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1127 7),Z1839,(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z513,Z3937,Z513,Z513⟩,Z1386,Z2043,Z2908⟩,⟨⟨(R u7 Z704 7),Z4016,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1519,(R u42 Z2341 42),Z3301⟩,⟨⟨Z933,Z4101,Z933,Z933⟩,Z1636,Z2487,Z3564⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3825,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1178,Z1889,Z2793⟩,⟨⟨Z566,Z3956,Z566,Z566⟩,Z1408,Z2170,(R u122 Z3091 122)⟩,⟨⟨Z755,Z4036,Z755,Z755⟩,Z1547,Z2383,Z3319⟩,⟨⟨Z977,Z4136,Z977,Z977⟩,(R u50 (R u42 Z1710 42) 50),Z2639,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z991,Z4143,Z991,Z991⟩,(R (R Z1745 u106 106) u114 114),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z313 71),Z3831,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1196,(R u6 Z1918 6),Z2812⟩,⟨⟨Z576,Z3963,Z576,Z576⟩,Z1413,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3096⟩,⟨⟨Z775,Z4046,Z775,Z775⟩,Z1562,Z2388,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3658,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u117 Z1039 117),Z1780,(R u50 Z2661 50)⟩,⟨⟨(R u65 Z405 65),Z3884,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1312,(R u70 Z1951 70),(R u117 Z2844 117)⟩,⟨⟨Z625,Z3983,Z625,Z625⟩,(R (R Z1477 u89 89) u125 125),Z2259,(R u122 Z3196 122)⟩,⟨⟨Z845,Z4065,Z845,Z845⟩,Z1585,Z2421,Z3386⟩⟩,⟨⟨⟨Z187,Z3721,Z187,Z187⟩,(R u70 Z1091 70),(R Z1825 u44 44),Z2693⟩,⟨⟨Z487,Z3916,Z487,Z487⟩,Z1375,(R u71 Z2004 71),Z2887⟩,⟨⟨(R u70 Z673 70),Z4003,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1505,(R (R Z2325 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z907,Z4087,Z907,Z907⟩,Z1620,Z2464,Z3501⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3780,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),Z1848,(R u50 Z2764 50)⟩,⟨⟨Z525,Z3945,Z525,Z525⟩,Z1391,Z2054,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z721 71),Z4023,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1533,Z2359,Z3306⟩,⟨⟨Z945,Z4111,Z945,Z945⟩,(R u1 Z1653 1),(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3621,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z998,Z4154,Z998,Z998⟩,Z1751,(R u50 Z2649 50)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3868,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1204,(R u6 Z1924 6),Z2824⟩,⟨⟨Z580,Z3971,Z580,Z580⟩,Z1419,Z2203,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z786,Z4050,Z786,Z786⟩,Z1566,Z2394,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3674,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u117 Z1048 117),Z1789,Z2665⟩,⟨⟨Z433,Z3898,Z433,Z433⟩,Z1328,(R u7 Z1976 7),Z2849⟩,⟨⟨Z633,Z3987,Z633,Z633⟩,Z1481,Z2269,Z3211⟩,⟨⟨(R u50 Z863 50),Z4071,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1592,Z2427,Z3410⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3737,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1100 70),Z1830,(R Z2697 u114 114)⟩,⟨⟨Z501,Z3927,Z501,Z501⟩,Z1379,Z2022,Z2892⟩,⟨⟨(R u70 Z679 70),Z4009,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1511,Z2329,Z3294⟩,⟨⟨Z916,Z4092,Z916,Z916⟩,Z1624,Z2477,Z3510⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3786,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1152 71),Z1852,(R u50 Z2771 50)⟩,⟨⟨(R Z550 u44 44),Z3949,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1395,Z2062,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z729 71),Z4029,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1537,Z2371,Z3310⟩,⟨⟨Z951,Z4126,Z951,Z951⟩,(R u65 Z1679 65),(R (R Z2615 u49 49) u59 59),Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3629,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1003,Z4162,Z1003,Z1003⟩,Z1760,Z2653⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3875,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1213,(R u70 Z1938 70),(R u117 Z2835 117)⟩,⟨⟨Z609,Z3975,Z609,Z609⟩,Z1427,(R (R Z2220 u105 105) u123 123),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z792,Z4055,Z792,Z792⟩,Z1571,Z2410,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3708,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1069 6),Z1797,Z2679⟩,⟨⟨Z450,Z3904,Z450,Z450⟩,(R (R Z1348 u25 25) u59 59),(R u71 Z1991 71),Z2862⟩,⟨⟨(R u6 Z650 6),Z3991,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,(R Z2275 u106 106),Z3246⟩,⟨⟨Z892,Z4076,Z892,Z892⟩,(R Z1610 u64 64),Z2437,Z3433⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3759,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1110,Z1835,(R u117 Z2736 117)⟩,⟨⟨Z507,Z3934,Z507,Z507⟩,Z1383,Z2034,Z2904⟩,⟨⟨(R u7 Z697 7),Z4013,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1516,(R u42 Z2335 42),Z3298⟩,⟨⟨Z928,Z4098,Z928,Z928⟩,Z1633,Z2484,Z3517⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3792,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,(R u117 Z1881 117),(R u117 Z2783 117)⟩,⟨⟨Z554,Z3953,Z554,Z554⟩,Z1405,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨Z746,Z4033,Z746,Z746⟩,Z1541,(R Z2380 u106 106),Z3316⟩,⟨⟨Z974,Z4131,Z974,Z974⟩,(R u50 (R u42 Z1701 42) 50),(R Z2619 u59 59),Z3594⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3652,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1032,Z4166,Z1032,Z1032⟩,Z1774,Z2657⟩,⟨⟨(R u1 Z379 1),Z3879,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1292 u25 25) u58 58),(R u70 Z1946 70),Z2839⟩,⟨⟨Z616,Z3979,Z616,Z616⟩,Z1457,Z2255,(R u61 Z3166 61)⟩,⟨⟨(R u65 Z821 65),Z4061,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,Z2416,Z3380⟩⟩,⟨⟨⟨Z161,Z3715,Z161,Z161⟩,(R u6 Z1076 6),(R Z1820 u44 44),Z2683⟩,⟨⟨Z474,Z3910,Z474,Z474⟩,(R (R Z1371 u89 89) u123 123),(R u71 Z1999 71),(R Z2881 u64 64)⟩,⟨⟨(R u70 Z664 70),Z3997,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1494,Z2306,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z898,Z4081,Z898,Z898⟩,Z1616,(R (R Z2458 u44 44) u64 64),Z3441⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3763,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1129 7),Z1841,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z516,Z3938,Z516,Z516⟩,Z1387,Z2045,Z2909⟩,⟨⟨(R u7 Z706 7),Z4017,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1520,(R u42 Z2342 42),Z3302⟩,⟨⟨Z935,Z4104,Z935,Z935⟩,Z1637,(R u50 Z2553 50),Z3566⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3827,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1181,(R u117 Z1890 117),Z2794⟩,⟨⟨Z568,Z3959,Z568,Z568⟩,Z1409,Z2188,(R u122 Z3092 122)⟩,⟨⟨Z758,Z4039,Z758,Z758⟩,Z1552,Z2384,Z3320⟩,⟨⟨Z978,Z4137,Z978,Z978⟩,Z1720,(R (R Z2641 u113 113) u123 123),Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3618,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z992,Z4144,Z992,Z992⟩,Z1746,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3854,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1198,(R u6 Z1920 6),Z2813⟩,⟨⟨Z577,Z3964,Z577,Z577⟩,Z1414,(R (R Z2195 u44 44) u59 59),Z3097⟩,⟨⟨Z777,Z4047,Z777,Z777⟩,Z1563,Z2389,Z3335⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3660,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,Z1783,(R u50 Z2662 50)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3885,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u122 Z1315 122),Z1952,(R u117 Z2845 117)⟩,⟨⟨(R Z627 u69 69),Z3984,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),Z2266,Z3198⟩,⟨⟨(R u50 Z854 50),Z4067,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1586,Z2422,Z3388⟩⟩,⟨⟨⟨Z188,Z3722,Z188,Z188⟩,(R u70 Z1093 70),Z1827,(R Z2694 u114 114)⟩,⟨⟨Z490,Z3920,Z490,Z490⟩,Z1376,Z2005,Z2888⟩,⟨⟨(R u70 Z674 70),Z4004,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1508,(R Z2326 u125 125),Z3291⟩,⟨⟨Z909,Z4088,Z909,Z909⟩,Z1621,Z2465,Z3505⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3782,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),Z1849,(R u50 Z2765 50)⟩,⟨⟨Z526,Z3946,Z526,Z526⟩,Z1392,Z2059,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z723 71),Z4024,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2363,Z3307⟩,⟨⟨Z947,Z4112,Z947,Z947⟩,(R (R Z1661 u41 41) u49 49),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3623,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z999,Z4155,Z999,Z999⟩,Z1752,(R u50 Z2650 50)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3870,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1207,(R u6 Z1925 6),(R Z2832 u53 53)⟩,⟨⟨(R Z601 u5 5),Z3972,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1420,Z2214,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z787,Z4051,Z787,Z787⟩,Z1567,Z2399,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3689,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1051 u69 69),Z1794,Z2666⟩,⟨⟨(R u42 Z437 42),Z3900,(R u42 Z437 42),(R u42 Z437 42)⟩,(R (R Z1344 u25 25) u59 59),(R u7 Z1977 7),Z2850⟩,⟨⟨(R u6 Z644 6),Z3988,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1482,(R Z2270 u106 106),(R u61 Z3227 61)⟩,⟨⟨Z872,Z4073,Z872,Z872⟩,Z1595,Z2430,Z3422⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3749,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1102 70),Z1831,(R Z2699 u114 114)⟩,⟨⟨Z503,Z3928,Z503,Z503⟩,Z1380,Z2025,Z2896⟩,⟨⟨Z682,Z4010,Z682,Z682⟩,Z1512,(R u42 Z2330 42),Z3295⟩,⟨⟨Z919,Z4093,Z919,Z919⟩,Z1627,Z2479,Z3512⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3787,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1153 71),(R (R Z1875 u5 5) u53 53),(R Z2777 u53 53)⟩,⟨⟨(R Z551 u44 44),Z3950,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1402,(R u42 Z2135 42),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z730 71),Z4030,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1538,(R Z2376 u106 106),Z3311⟩,⟨⟨Z952,Z4128,Z952,Z952⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2616 u49 49) u59 59),Z3579⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3642,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1004,Z4163,Z1004,Z1004⟩,Z1763,Z2654⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3876,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1269,(R u70 Z1940 70),(R u117 Z2836 117)⟩,⟨⟨Z610,Z3976,Z610,Z610⟩,Z1428,(R Z2221 u123 123),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u1 Z795 1),Z4057,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1572,Z2411,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3710,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1071 6),Z1798,Z2680⟩,⟨⟨Z459,Z3906,Z459,Z459⟩,Z1354,(R u71 Z1993 71),Z2863⟩,⟨⟨(R u6 Z651 6),Z3992,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,Z2276,Z3247⟩,⟨⟨(R Z895 u114 114),Z4077,(R Z895 u114 114),(R Z895 u114 114)⟩,(R Z1612 u64 64),Z2444,Z3434⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3760,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1116 7),Z1836,(R u117 Z2742 117)⟩,⟨⟨Z510,Z3935,Z510,Z510⟩,Z1384,Z2038,Z2906⟩,⟨⟨(R u7 Z700 7),Z4014,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1517,(R u42 Z2336 42),Z3299⟩,⟨⟨Z929,Z4099,Z929,Z929⟩,Z1634,Z2485,Z3546⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3817,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1172,(R u117 Z1884 117),(R u117 Z2787 117)⟩,⟨⟨Z557,Z3954,Z557,Z557⟩,Z1406,(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u122 Z3089 122)⟩,⟨⟨Z749,Z4034,Z749,Z749⟩,Z1543,(R Z2381 u106 106),Z3317⟩,⟨⟨Z975,Z4132,Z975,Z975⟩,(R u50 Z1705 50),(R (R Z2620 u49 49) u59 59),Z3598⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3653,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u117 Z1034 117),Z4167,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1775,(R u50 Z2658 50)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3881,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R (R Z1293 u25 25) u58 58),(R u70 Z1947 70),Z2840⟩,⟨⟨Z618,Z3980,Z618,Z618⟩,Z1462,Z2256,(R u61 Z3167 61)⟩,⟨⟨(R u65 Z824 65),Z4062,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1578,Z2418,Z3382⟩⟩,⟨⟨⟨Z162,Z3716,Z162,Z162⟩,(R u6 Z1077 6),Z1822,Z2690⟩,⟨⟨Z478,Z3911,Z478,Z478⟩,(R (R Z1372 u89 89) u123 123),(R u71 Z2000 71),Z2882⟩,⟨⟨(R u70 Z667 70),Z3998,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1496,Z2311,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z900,Z4082,Z900,Z900⟩,Z1617,(R (R Z2460 u44 44) u64 64),Z3446⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3775,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1130 7),Z1842,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z519,Z3942,Z519,Z519⟩,Z1388,Z2048,Z2910⟩,⟨⟨(R u71 Z714 71),Z4018,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1522,Z2353,Z3303⟩,⟨⟨Z937,Z4107,Z937,Z937⟩,Z1638,(R u50 Z2560 50),Z3568⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3828,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1184,(R u117 Z1892 117),(R Z2805 u114 114)⟩,⟨⟨Z570,Z3960,Z570,Z570⟩,Z1410,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u122 Z3093 122)⟩,⟨⟨Z760,Z4042,Z760,Z760⟩,Z1553,Z2385,Z3321⟩,⟨⟨Z979,Z4138,Z979,Z979⟩,(R Z1742 u114 114),(R (R Z2642 u113 113) u123 123),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z994,Z4145,Z994,Z994⟩,Z1748,Z2647⟩,⟨⟨Z315,Z3861,Z315,Z315⟩,Z1200,(R u6 Z1921 6),Z2815⟩,⟨⟨Z578,Z3967,Z578,Z578⟩,Z1415,(R (R Z2196 u41 41) u59 59),Z3098⟩,⟨⟨Z781,Z4048,Z781,Z781⟩,Z1564,Z2390,Z3337⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3661,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u117 Z1043 117),Z1784,(R u50 Z2663 50)⟩,⟨⟨Z421,Z3886,Z421,Z421⟩,(R Z1316 u89 89),Z1958,(R u117 Z2846 117)⟩,⟨⟨(R Z628 u69 69),Z3985,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1479 u89 89) u125 125),Z2267,(R u122 Z3201 122)⟩,⟨⟨Z856,Z4068,Z856,Z856⟩,Z1587,Z2424,Z3390⟩⟩,⟨⟨⟨Z189,Z3724,Z189,Z189⟩,(R u70 Z1095 70),Z1828,(R Z2695 u114 114)⟩,⟨⟨Z493,Z3922,Z493,Z493⟩,Z1377,Z2011,Z2890⟩,⟨⟨(R u70 Z676 70),Z4007,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1509,(R (R Z2327 u105 105) u125 125),Z3292⟩,⟨⟨Z911,Z4089,Z911,Z911⟩,Z1622,Z2470,Z3508⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3783,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1148 71),Z1850,(R u50 Z2766 50)⟩,⟨⟨Z527,Z3947,Z527,Z527⟩,Z1393,Z2060,(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩,⟨⟨(R u71 Z726 71),Z4026,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1535,Z2365,Z3308⟩,⟨⟨Z949,Z4123,Z949,Z949⟩,(R u65 Z1670 65),(R (R u50 Z2567 50) u58 58),Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3625,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1001,Z4156,Z1001,Z1001⟩,Z1754,(R u50 Z2651 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3873,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1210,Z1926,(R u117 Z2833 117)⟩,⟨⟨(R Z602 u5 5),Z3973,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1421,(R (R Z2217 u105 105) u123 123),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z789,Z4053,Z789,Z789⟩,Z1569,Z2401,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3696,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1057,Z1795,Z2667⟩,⟨⟨(R u42 Z440 42),Z3901,(R u42 Z440 42),(R u42 Z440 42)⟩,(R (R Z1345 u25 25) u59 59),(R u7 Z1978 7),Z2857⟩,⟨⟨(R u6 Z647 6),Z3989,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1483,(R Z2271 u106 106),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z873,Z4074,Z873,Z873⟩,Z1608,Z2433,Z3424⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3756,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1103 70),Z1832,(R u117 Z2729 117)⟩,⟨⟨Z504,Z3932,Z504,Z504⟩,Z1381,Z2028,Z2901⟩,⟨⟨Z686,Z4011,Z686,Z686⟩,Z1513,Z2332,Z3296⟩,⟨⟨Z925,Z4094,Z925,Z925⟩,Z1628,Z2482,Z3514⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3789,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1155 71),(R (R Z1876 u5 5) u53 53),(R u117 Z2781 117)⟩,⟨⟨(R Z552 u44 44),Z3951,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1403,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z732 71),Z4031,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1539,(R Z2377 u106 106),Z3314⟩,⟨⟨Z972,Z4129,Z972,Z972⟩,Z1693,(R Z2617 u49 49),Z3589⟩⟩⟩,⟨⟨⟨⟨Z35,Z3644,Z35,Z35⟩,⟨(R (R Z1027 u5 5) u53 53),Z4164,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1769,Z2655⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3877,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1283,(R u70 Z1941 70),Z2837⟩,⟨⟨Z612,Z3977,Z612,Z612⟩,(R Z1449 u25 25),(R (R Z2222 u105 105) u123 123),(R u61 (R Z3129 u53 53) 61)⟩,⟨⟨(R u1 Z798 1),Z4059,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1573,Z2412,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3712,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1073 6),Z1799,Z2681⟩,⟨⟨(R Z472 u106 106),Z3907,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1365,(R u71 Z1994 71),Z2875⟩,⟨⟨(R u6 Z653 6),Z3995,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1492,(R Z2298 u41 41),Z3257⟩,⟨⟨(R Z896 u114 114),Z4078,(R Z896 u114 114),(R Z896 u114 114)⟩,(R Z1613 u64 64),Z2450,Z3437⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3761,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1120 7),Z1837,(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z512,Z3936,Z512,Z512⟩,Z1385,Z2042,Z2907⟩,⟨⟨(R u7 Z703 7),Z4015,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1518,(R u42 Z2340 42),Z3300⟩,⟨⟨Z931,Z4100,Z931,Z931⟩,Z1635,Z2486,Z3563⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3823,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1176,(R u117 Z1886 117),(R u117 Z2788 117)⟩,⟨⟨Z560,Z3955,Z560,Z560⟩,Z1407,(R (R (R u42 Z2143 42) u44 44) u58 58),(R u122 Z3090 122)⟩,⟨⟨Z751,Z4035,Z751,Z751⟩,Z1544,Z2382,Z3318⟩,⟨⟨Z976,Z4134,Z976,Z976⟩,(R u50 (R u42 Z1707 42) 50),Z2626,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3654,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,Z1777,(R u50 Z2659 50)⟩,⟨⟨(R u65 Z396 65),Z3882,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1294 u25 25) u58 58),(R u70 Z1949 70),Z2841⟩,⟨⟨Z619,Z3981,Z619,Z619⟩,Z1468,Z2257,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z830 65),Z4063,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1579,Z2419,Z3384⟩⟩,⟨⟨⟨Z163,Z3718,Z163,Z163⟩,(R u70 Z1086 70),(R Z1823 u44 44),Z2691⟩,⟨⟨Z481,Z3912,Z481,Z481⟩,(R Z1373 u123 123),(R u71 Z2002 71),(R Z2884 u64 64)⟩,⟨⟨(R u70 Z668 70),Z3999,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1499,Z2317,(R Z3261 u125 125)⟩,⟨⟨Z902,Z4084,Z902,Z902⟩,Z1618,(R (R Z2461 u44 44) u64 64),Z3472⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3776,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1139 71),Z1846,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z521,Z3943,Z521,Z521⟩,Z1389,Z2049,Z2911⟩,⟨⟨(R u71 Z717 71),Z4019,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1523,Z2357,Z3304⟩,⟨⟨Z939,Z4109,Z939,Z939⟩,Z1639,(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3569⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3829,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1191,(R u117 Z1895 117),Z2806⟩,⟨⟨Z574,Z3961,Z574,Z574⟩,Z1411,(R (R Z2192 u41 41) u44 44),(R u122 Z3094 122)⟩,⟨⟨Z771,Z4044,Z771,Z771⟩,Z1558,Z2386,Z3328⟩,⟨⟨Z984,Z4139,Z984,Z984⟩,(R (R Z1743 u106 106) u114 114),(R Z2643 u113 113),Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
